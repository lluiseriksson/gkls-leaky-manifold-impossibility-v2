#!/usr/bin/env python3
"""Reproducible seeded floating-point diagnostic verification suite for:

  Lluis Eriksson, "Exact Stabilization by Additive GKLS Control Is Impossible
  at a Leaky Boundary: Order-Optimal Accuracy-Rate Bounds and an SSH Control Horizon"
  (AIRR.SCIENCE record ARR-2026-4GJP1XS78A95XS6H, Version 2).

All random ensembles use explicit deterministic seed `SEED = 20261205` with
`numpy.random.default_rng(SEED)`. Every reported diagnostic quantity in Section 9
of the manuscript is generated directly by this script and written to
`data/diagnostic_numerics.json`.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm


SEED = 20261205


def dissipator(L: np.ndarray, X: np.ndarray) -> np.ndarray:
    LdL = L.conj().T @ L
    return L @ X @ L.conj().T - 0.5 * (LdL @ X + X @ LdL)


def gkls_apply(H: np.ndarray, jumps: list[tuple[float, np.ndarray]], X: np.ndarray) -> np.ndarray:
    out = -1j * (H @ X - X @ H)
    for g, J in jumps:
        out = out + g * dissipator(J, X)
    return out


def superop_matrix(H: np.ndarray, jumps: list[tuple[float, np.ndarray]], dim: int) -> np.ndarray:
    """Matrix representation of a GKLS superoperator in column-stacked vec basis."""
    I_d = np.eye(dim, dtype=np.complex128)
    M = -1j * (np.kron(I_d, H) - np.kron(H.T, I_d))
    for g, J in jumps:
        JdJ = J.conj().T @ J
        M += g * (
            np.kron(J.conj(), J)
            - 0.5 * np.kron(I_d, JdJ)
            - 0.5 * np.kron(JdJ.T, I_d)
        )
    return M


def trace_norm(X: np.ndarray) -> float:
    return float(np.sum(np.linalg.svd(X, compute_uv=False)))


def check_boundary_cone_and_ancilla(rng: np.random.Generator) -> dict[str, object]:
    """500 random 4D complex Ginibre GKLS controllers + 200 6D (3x2) ancilla controllers."""
    # Fixed rank-2 coherent target rho on C^4
    rho = np.array([
        [0.6, 0.2 + 0.2j, 0.0, 0.0],
        [0.2 - 0.2j, 0.4, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0],
    ], dtype=np.complex128)
    Q = np.diag([0.0, 0.0, 1.0, 1.0]).astype(np.complex128)

    # Fixed leaky uncontrolled noise L (exact a_L = 13/30 ~ 0.433333... or explicit 4D L)
    H_L = np.array([
        [0.3, 0.2j, 0.1, 0.0],
        [-0.2j, -0.3, 0.0, 0.15],
        [0.1, 0.0, 0.5, 0.1],
        [0.0, 0.15, 0.1, -0.5],
    ], dtype=np.complex128)
    L1 = np.array([
        [0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0],
        [1.0, 0.5, 0.0, 0.0],
        [0.0, 1.0j, 0.0, 0.0],
    ], dtype=np.complex128)
    jumps_L = [(0.25, L1)]
    a_L = float(np.real(np.trace(Q @ gkls_apply(H_L, jumps_L, rho))))

    n_trials = 500
    k_flows = []
    tot_flows = []
    max_imag = 0.0
    for _ in range(n_trials):
        G_h = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
        H_K = 0.5 * (G_h + G_h.conj().T)
        # 2 random Ginibre jumps normalized by Frobenius norm, rates ~ Exp(1)
        jumps_K = []
        for _ in range(2):
            J = rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))
            J = J / np.linalg.norm(J, "fro")
            rate = float(rng.exponential(1.0))
            jumps_K.append((rate, J))
        val_K = np.trace(Q @ gkls_apply(H_K, jumps_K, rho))
        val_tot = np.trace(Q @ gkls_apply(H_L + H_K, jumps_L + jumps_K, rho))
        max_imag = max(max_imag, abs(float(np.imag(val_K))), abs(float(np.imag(val_tot))))
        k_flows.append(float(np.real(val_K)))
        tot_flows.append(float(np.real(val_tot)))

    assert min(k_flows) >= -1e-15
    assert min(tot_flows) >= a_L - 1e-15

    # Ancilla check: 3D system (rank-2 target) x 2D ancilla = 6D entangled Omega
    v1 = np.array([2.0, 0.0, 0.0, 1.0, 0.0, 0.0], dtype=np.complex128) / math.sqrt(5.0)
    v2 = np.array([0.0, 1.0, 1.0j, 0.0, 0.0, 0.0], dtype=np.complex128) / math.sqrt(2.0)
    Omega = 0.6 * np.outer(v1, v1.conj()) + 0.4 * np.outer(v2, v2.conj())
    Q_S = np.diag([0.0, 0.0, 1.0]).astype(np.complex128)
    Q_SA = np.kron(Q_S, np.eye(2, dtype=np.complex128))
    rho_S = Omega.reshape(3, 2, 3, 2).trace(axis1=1, axis2=3)
    J_S = np.array([[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [1.0, 0.5, 0.0]], dtype=np.complex128)
    jumps_S = [(0.75, J_S)]
    H_S = np.zeros((3, 3), dtype=np.complex128)
    a_local = float(np.real(np.trace(Q_S @ gkls_apply(H_S, jumps_S, rho_S))))
    jumps_LSA = [(0.75, np.kron(J_S, np.eye(2, dtype=np.complex128)))]
    anc_flows = []
    for _ in range(200):
        G_h = rng.standard_normal((6, 6)) + 1j * rng.standard_normal((6, 6))
        H_SA = 0.5 * (G_h + G_h.conj().T)
        J_SA = rng.standard_normal((6, 6)) + 1j * rng.standard_normal((6, 6))
        J_SA = J_SA / np.linalg.norm(J_SA, "fro")
        r_SA = float(rng.exponential(1.0))
        val = np.trace(Q_SA @ gkls_apply(H_SA, jumps_LSA + [(r_SA, J_SA)], Omega))
        anc_flows.append(float(np.real(val)))
    assert min(anc_flows) >= a_local - 1e-14

    return {
        "n_4d_trials": n_trials,
        "a_L_4d": a_L,
        "min_a_K_4d": min(k_flows),
        "min_a_L_plus_K_4d": min(tot_flows),
        "max_imag_residual": max_imag,
        "n_ancilla_trials": 200,
        "a_local_3x2": a_local,
        "min_total_flow_3x2": min(anc_flows),
    }


def check_renewal_and_corridor() -> dict[str, object]:
    """Verify Theorem 4.2 renewal identity, Theorem 4.3 global O(kappa^-2) bound, and Prop. 5.1."""
    # 3-level leaky model with intra-code coherence and leakage a = 13/30
    rho = np.array([
        [0.6, 0.2, 0.0],
        [0.2, 0.4, 0.0],
        [0.0, 0.0, 0.0],
    ], dtype=np.complex128)
    Q = np.diag([0.0, 0.0, 1.0]).astype(np.complex128)
    H = np.array([
        [0.0, 0.5, 0.0],
        [0.5, 0.0, 0.0],
        [0.0, 0.0, 1.0],
    ], dtype=np.complex128)
    J1 = np.array([[0, 0, 0], [0, 0, 0], [1, 0, 0]], dtype=np.complex128)
    J2 = np.array([[0, 0, 0], [0, 0, 0], [0, 1, 0]], dtype=np.complex128)
    J3 = np.array([[0, 0, 1], [0, 0, 0], [0, 0, 0]], dtype=np.complex128)
    jumps = [(0.5, J1), (1.0 / 3.0, J2), (0.25, J3)]

    L_mat = superop_matrix(H, jumps, 3)
    L_rho = gkls_apply(H, jumps, rho)
    L2_rho = gkls_apply(H, jumps, L_rho)
    a_val = float(np.real(np.trace(Q @ L_rho)))
    norm_L_rho = trace_norm(L_rho)
    norm_L2_rho = trace_norm(L2_rho)

    # Replacement reset superoperator R_rho(X) = Tr(X) rho - X
    vec_rho = rho.reshape(9, order="F")
    vec_eye = np.eye(3, dtype=np.complex128).reshape(9, order="F")
    R_mat = np.outer(vec_rho, vec_eye.conj()) - np.eye(9, dtype=np.complex128)

    # Initial state sigma_0 != rho
    sigma0 = np.array([[0.2, 0.0, 0.0], [0.0, 0.3, 0.0], [0.0, 0.0, 0.5]], dtype=np.complex128)
    vec_s0 = sigma0.reshape(9, order="F")

    kappa_test = 3.5
    t_test = 1.2
    direct_vec = expm(t_test * (L_mat + kappa_test * R_mat)) @ vec_s0
    # Poisson-age integral entry by entry
    integral_vec = np.zeros(9, dtype=np.complex128)
    for idx in range(9):
        re_val, _ = quad(lambda s: kappa_test * math.exp(-kappa_test * s) * float(np.real((expm(s * L_mat) @ vec_rho)[idx])), 0.0, t_test, epsabs=1e-14, epsrel=1e-14)
        im_val, _ = quad(lambda s: kappa_test * math.exp(-kappa_test * s) * float(np.imag((expm(s * L_mat) @ vec_rho)[idx])), 0.0, t_test, epsabs=1e-14, epsrel=1e-14)
        integral_vec[idx] = re_val + 1j * im_val
    renewal_vec = math.exp(-kappa_test * t_test) * (expm(t_test * L_mat) @ vec_s0) + integral_vec
    renewal_diff_l2 = float(np.linalg.norm(direct_vec - renewal_vec))
    assert renewal_diff_l2 < 1e-13

    # Sweep kappa across [1, 1e4] for minimax error & non-asymptotic remainder bound
    kappas = [1.0, 3.0, 10.0, 30.0, 100.0, 300.0, 1000.0, 3000.0, 10000.0]
    sweep = []
    for k in kappas:
        vec_sig = np.linalg.solve(k * np.eye(9) - L_mat, k * vec_rho)
        sig = vec_sig.reshape((3, 3), order="F")
        td = trace_norm(sig - rho)
        q_k = float(np.real(np.trace(Q @ sig)))
        rem = abs(q_k - a_val / k)
        rem_bound = norm_L2_rho / (2.0 * k * k)
        assert td <= norm_L_rho / k + 1e-13
        assert rem <= rem_bound + 1e-15
        sweep.append({
            "kappa": k,
            "trace_dist": td,
            "upper_bound": norm_L_rho / k,
            "q_kappa": q_k,
            "kappa_q_kappa_minus_a": abs(k * q_k - a_val),
            "nonasymp_rem_bound_times_k": norm_L2_rho / (2.0 * k),
        })

    # Exact two-state check at kappa = 1e4 with lambda = 0.25, mu = 0.1
    lam, mu, kap = 0.25, 0.10, 10000.0
    q2 = lam / (lam + mu + kap)
    two_state_defect = abs(kap * q2 - lam)

    return {
        "a_val": a_val,
        "norm_L_rho": norm_L_rho,
        "norm_L2_rho": norm_L2_rho,
        "renewal_l2_residual": renewal_diff_l2,
        "two_state_kappa_1e4_defect": two_state_defect,
        "sweep": sweep,
    }


def check_ssh_diagonalization(rng: np.random.Generator) -> dict[str, object]:
    """Exact numerical diagonalization of dual-rail SSH up to width ell = 40."""
    results_by_zeta = {}
    for zeta in [0.6, 0.75]:
        t1, t2 = zeta, 1.0
        max_w_err = 0.0
        max_sum_err = 0.0
        max_basis_err = 0.0
        width_records = []
        for ell in range(2, 41):
            d1 = 2 * ell + 1
            H1 = np.zeros((d1, d1), dtype=np.float64)
            for j in range(ell):
                H1[2 * j, 2 * j + 1] = t1
                H1[2 * j + 1, 2 * j] = t1
                H1[2 * j + 2, 2 * j + 1] = t2
                H1[2 * j + 1, 2 * j + 2] = t2
            evals, evecs = np.linalg.eigh(H1)
            idx0 = int(np.argmin(np.abs(evals)))
            assert abs(evals[idx0]) < 1e-13
            psi0 = evecs[:, idx0]
            bulk_vecs = np.delete(evecs, idx0, axis=1)

            w_far_num = float(psi0[2 * ell] ** 2)
            w_far_exact = (1.0 - zeta**2) * (zeta ** (2 * ell)) / (1.0 - zeta ** (2 * ell + 2))
            w_err = abs(w_far_num - w_far_exact)
            max_w_err = max(max_w_err, w_err)

            # Bulk sum rule: sum_k |<k,1| S_ell |0_L>|^2 = w_far * sum_k |u_{ell,k}|^2 = w_far (1 - w_far)
            bulk_site_sq = float(np.sum(bulk_vecs[2 * ell, :] ** 2))
            bulk_sum_num = w_far_num * bulk_site_sq
            bulk_sum_exact = w_far_exact * (1.0 - w_far_exact)
            s_err = abs(bulk_sum_num - bulk_sum_exact)
            max_sum_err = max(max_sum_err, s_err)

            # Haar-random unitary change of bulk eigenbasis (degeneracy-safe test)
            if ell in (6, 12, 20, 30, 40):
                nb = bulk_vecs.shape[1]
                Z = rng.standard_normal((nb, nb)) + 1j * rng.standard_normal((nb, nb))
                U, R = np.linalg.qr(Z)
                U = U @ np.diag(np.sign(np.diag(R)))
                rot_bulk = bulk_vecs @ U
                rot_sum = w_far_num * float(np.sum(np.abs(rot_bulk[2 * ell, :]) ** 2))
                max_basis_err = max(max_basis_err, abs(rot_sum - bulk_sum_exact))

            # Explicit Davies velocity ||L_ell(rho_ell)||_1 vs Proposition 7.3 bound
            # Rail-symmetric bath: G^{(+)}(0) = G^{(-)}(0) = d0 = 1.0, G^{(\pm)}(omega!=0) = g0 * eps_ell
            # with g0 = 1.0, eps_ell = exp(-q * ell) at q = m = -log(zeta)
            m_val = -math.log(zeta)
            eps_val = math.exp(-m_val * ell)  # q = m (soft tail, below threshold 2m)
            # For rho_ell = 0.6|0_L><0_L| + 0.4|1_L><1_L| + 0.2(|0_L><1_L| + |1_L><0_L|):
            # Logical dissipator on 2x2 code space (exact):
            # L_log(rho) = w_far^2 * (D[|1><0|](rho) + D[|0><1|](rho))
            # Bulk crossing (orthogonal sectors): each rail outputs diagonal bulk state of trace p_r w_far(1-w_far)
            # and subtracts 1/2 w_far(1-w_far) {P_r, rho} = w_far(1-w_far) rho on code space!
            rho2 = np.array([[0.6, 0.2], [0.2, 0.4]], dtype=np.float64)
            sig_p = np.array([[0.0, 0.0], [1.0, 0.0]])
            sig_m = np.array([[0.0, 1.0], [0.0, 0.0]])
            log_block = (w_far_exact**2) * (dissipator(sig_p, rho2) + dissipator(sig_m, rho2))
            cross_code_block = -eps_val * bulk_sum_exact * rho2
            # Total trace norm = ||log_block + cross_code_block||_1 + eps_val * bulk_sum_exact (bulk output block)
            vel_norm = trace_norm(log_block + cross_code_block) + eps_val * bulk_sum_exact
            prop73_bound = 4.0 * (w_far_exact**2) + 4.0 * eps_val * bulk_sum_exact
            assert vel_norm <= prop73_bound + 1e-15

            width_records.append({
                "ell": ell,
                "w_far": w_far_exact,
                "w_far_sq": w_far_exact**2,
                "bulk_sum": bulk_sum_exact,
                "vel_norm_q_eq_m": vel_norm,
                "prop73_bound_q_eq_m": prop73_bound,
            })

        assert max_w_err < 1e-14
        assert max_sum_err < 1e-14
        assert max_basis_err < 1e-14
        results_by_zeta[str(zeta)] = {
            "zeta": zeta,
            "m": -math.log(zeta),
            "max_ell": 40,
            "max_w_far_error": max_w_err,
            "max_bulk_sum_error": max_sum_err,
            "max_unitary_basis_error": max_basis_err,
            "width_records": width_records,
        }

    return results_by_zeta


def main() -> None:
    rng = np.random.default_rng(SEED)
    report = {
        "seed": SEED,
        "boundary_cone_and_ancilla": check_boundary_cone_and_ancilla(rng),
        "renewal_and_corridor": check_renewal_and_corridor(),
        "ssh_diagonalization": check_ssh_diagonalization(rng),
    }
    out_dir = Path(__file__).resolve().parents[2] / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "diagnostic_numerics.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"ALL DIAGNOSTIC NUMERICS PASSED -> {out_path}")


if __name__ == "__main__":
    main()
