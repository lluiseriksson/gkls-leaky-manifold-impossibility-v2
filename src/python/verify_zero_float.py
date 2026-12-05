#!/usr/bin/env python3
"""AST-audited zero-float exact rational/symbolic verification suite for:

  Lluis Eriksson, "Exact Stabilization by Additive GKLS Control Is Impossible
  at a Leaky Boundary: Order-Optimal Accuracy-Rate Bounds and an SSH Control Horizon"
  (AIRR.SCIENCE record ARR-2026-4GJP1XS78A95XS6H, Version 2).

Every calculation uses exact SymPy Rationals, Gaussian rationals Q[i], and
symbolic algebra. This module self-audits its own AST to certify zero floating-point
literals, zero float() casts, zero inexact evaluation calls, and zero NumPy/SciPy imports.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path

import sympy as sp
from sympy import I, Matrix, Rational, Symbol, conjugate, eye, simplify, sqrt, zeros


FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "random", "mpmath"}
FORBIDDEN_CALLS = {"float", "evalf", "N"}


def audit_zero_float_ast(source_path: Path) -> dict[str, object]:
    """Verify via AST inspection that source_path contains zero floats or float libs."""
    tree = ast.parse(source_path.read_text(encoding="utf-8"), filename=str(source_path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in FORBIDDEN_IMPORTS:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root_mod = node.module.split(".")[0]
            if root_mod in FORBIDDEN_IMPORTS:
                violations.append(f"line {node.lineno}: forbidden import-from {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden attr call .{node.func.attr}()")
    return {
        "file": source_path.name,
        "zero_float_passed": len(violations) == 0,
        "violations": violations,
    }


def dag(M: Matrix) -> Matrix:
    return M.H


def dissipator(L: Matrix, X: Matrix) -> Matrix:
    LdL = dag(L) * L
    return L * X * dag(L) - Rational(1, 2) * (LdL * X + X * LdL)


def gkls_apply(H: Matrix, jumps: list[tuple[sp.Expr, Matrix]], X: Matrix) -> Matrix:
    out = -I * (H * X - X * H)
    for rate, J in jumps:
        out = out + rate * dissipator(J, X)
    return sp.expand(out)


def kron(A: Matrix, B: Matrix) -> Matrix:
    return sp.kronecker_product(A, B)


def partial_trace_ancilla(Omega: Matrix, d_sys: int, d_anc: int) -> Matrix:
    out = zeros(d_sys, d_sys)
    for a1 in range(d_sys):
        for a2 in range(d_sys):
            s = sp.Integer(0)
            for b in range(d_anc):
                s += Omega[a1 * d_anc + b, a2 * d_anc + b]
            out[a1, a2] = sp.expand(s)
    return out


def verify_lemma_2_1_and_theorem_2_2() -> dict[str, object]:
    """Exact 4D coherent rank-2 target rho with arbitrary Hermitian H and 6 GKLS controllers."""
    # Target rho supported on span{|0>, |1>} with non-trivial coherence
    # rho = [[3/5, (1+i)/5, 0, 0], [(1-i)/5, 2/5, 0, 0], [0,0,0,0], [0,0,0,0]]
    # Eigenvalues of top-left 2x2: trace = 1, det = 6/25 - 2/25 = 4/25 > 0 -> faithful on P!
    rho = Matrix([
        [Rational(3, 5), Rational(1, 5) + Rational(1, 5) * I, 0, 0],
        [Rational(1, 5) - Rational(1, 5) * I, Rational(2, 5), 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ])
    P = Matrix.diag(1, 1, 0, 0)
    Q = eye(4) - P
    assert Q * rho == zeros(4, 4) and rho * Q == zeros(4, 4)
    assert simplify(rho.trace() - 1) == 0
    assert rho == dag(rho)

    # Generic symbolic Hermitian 4x4 Hamiltonian H_sym
    h_vars = [Symbol(f"h{k}", real=True) for k in range(16)]
    H_sym = Matrix([
        [h_vars[0], h_vars[1] + I * h_vars[2], h_vars[3] + I * h_vars[4], h_vars[5] + I * h_vars[6]],
        [h_vars[1] - I * h_vars[2], h_vars[7], h_vars[8] + I * h_vars[9], h_vars[10] + I * h_vars[11]],
        [h_vars[3] - I * h_vars[4], h_vars[8] - I * h_vars[9], h_vars[12], h_vars[13] + I * h_vars[14]],
        [h_vars[5] - I * h_vars[6], h_vars[10] - I * h_vars[11], h_vars[13] - I * h_vars[14], h_vars[15]],
    ])
    ham_flow = simplify((Q * (-I * (H_sym * rho - rho * H_sym))).trace())
    assert ham_flow == 0

    # Fixed leaky uncontrolled generator L with outward jump |2><0| + i|3><1|
    H_L = Matrix([
        [Rational(1, 3), Rational(1, 2) * I, Rational(1, 4), 0],
        [-Rational(1, 2) * I, -Rational(1, 3), 0, Rational(1, 5)],
        [Rational(1, 4), 0, Rational(2, 3), Rational(1, 7)],
        [0, Rational(1, 5), Rational(1, 7), -Rational(2, 3)],
    ])
    L1 = Matrix([
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [1, Rational(1, 2), 0, 0],
        [0, I, 0, 0],
    ])
    L2 = Matrix([
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ])
    jumps_L = [(Rational(2, 5), L1), (Rational(3, 4), L2)]
    a_L = simplify((Q * gkls_apply(H_L, jumps_L, rho)).trace())
    # Direct formula check: sum_j gamma_j Tr[Q L_j rho L_j^dag]
    a_L_formula = simplify(sum(r * (Q * J * rho * dag(J)).trace() for r, J in jumps_L))
    assert a_L == a_L_formula
    assert a_L > 0

    # Six diverse additive GKLS controllers K (pure recovery, counter-pumping, strong Hamiltonian, mixed)
    controllers = [
        ("pure_recovery_2_to_0", zeros(4, 4), [(Rational(50, 1), Matrix([[0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]))]),
        ("full_recovery_Q_to_P", zeros(4, 4), [(Rational(100, 1), L2)]),
        ("strong_hamiltonian", Rational(1000, 1) * H_L, []),
        ("intra_code_dephasing", zeros(4, 4), [(Rational(25, 1), Matrix.diag(1, -1, 0, 0))]),
        ("leaking_controller", zeros(4, 4), [(Rational(3, 7), Matrix([[0, 0, 0, 0], [0, 0, 0, 0], [0, 1, 0, 0], [1, 0, 0, 0]]))]),
        ("mixed_coherent_dissipative", Rational(17, 3) * H_L, [(Rational(40, 1), L2), (Rational(1, 5), L1)]),
    ]
    controller_flows = {}
    for name, H_K, j_K in controllers:
        a_K = simplify((Q * gkls_apply(H_K, j_K, rho)).trace())
        a_tot = simplify((Q * gkls_apply(H_L + H_K, jumps_L + j_K, rho)).trace())
        assert a_K >= 0
        assert a_tot == a_L + a_K
        assert a_tot >= a_L > 0
        assert gkls_apply(H_L + H_K, jumps_L + j_K, rho) != zeros(4, 4)
        controller_flows[name] = {"a_K": str(a_K), "a_L_plus_K": str(a_tot)}

    return {
        "hamiltonian_symbolic_outward_flow": str(ham_flow),
        "a_L": str(a_L),
        "controllers": controller_flows,
    }


def verify_theorem_2_5_ancilla() -> dict[str, object]:
    """Exact 3D system (rank-2 coherent target) x 2D ancilla = 6D entangled joint state."""
    # Construct entangled joint pure-mixture Omega = R R^dag in P x H_A (P = diag(1,1,0))
    # |psi_1> = (2|0,0> + |1,1>)/sqrt(5), |psi_2> = (|0,1> + i|1,0>)/sqrt(2)
    # Omega = (3/5)|psi_1><psi_1| + (2/5)|psi_2><psi_2|  (rational entries!)
    v1 = Matrix([2, 0, 0, 1, 0, 0])  # norm^2 = 5
    v2 = Matrix([0, 1, I, 0, 0, 0])  # norm^2 = 2
    Omega = Rational(3, 25) * (v1 * dag(v1)) + Rational(1, 5) * (v2 * dag(v2))
    assert simplify(Omega.trace() - 1) == 0
    assert Omega == dag(Omega)

    Q_S = Matrix.diag(0, 0, 1)
    Q_SA = kron(Q_S, eye(2))
    assert Q_SA * Omega == zeros(6, 6) and Omega * Q_SA == zeros(6, 6)

    rho_S = partial_trace_ancilla(Omega, 3, 2)
    assert simplify(rho_S.trace() - 1) == 0
    assert Q_S * rho_S == zeros(3, 3)

    # Local system noise L: |2><0| + (1/2)|2><1|
    J_S = Matrix([[0, 0, 0], [0, 0, 0], [1, Rational(1, 2), 0]])
    H_S = Matrix([[0, Rational(1, 3), Rational(1, 5)], [Rational(1, 3), 0, 0], [Rational(1, 5), 0, 1]])
    jumps_S = [(Rational(3, 4), J_S)]
    a_local = simplify((Q_S * gkls_apply(H_S, jumps_S, rho_S)).trace())
    assert a_local > 0

    # Lift L -> L x id_A and add non-local joint Hamiltonian + entangling joint jumps K_SA
    H_LSA = kron(H_S, eye(2))
    jumps_LSA = [(r, kron(J, eye(2))) for r, J in jumps_S]

    # Joint entangling Hamiltonian and joint jump swapping system-ancilla & recovering |2,b> -> |0,b>
    H_SA = zeros(6, 6)
    H_SA[0, 3] = Rational(5, 1) + 2 * I
    H_SA[3, 0] = Rational(5, 1) - 2 * I
    H_SA[1, 4] = Rational(7, 2)
    H_SA[4, 1] = Rational(7, 2)
    J_rec_SA = zeros(6, 6)
    J_rec_SA[0, 4] = 1
    J_rec_SA[1, 5] = 1
    J_ent_SA = zeros(6, 6)
    J_ent_SA[4, 1] = Rational(1, 3)
    J_ent_SA[2, 0] = Rational(1, 2)
    jumps_KSA = [(Rational(20, 1), J_rec_SA), (Rational(2, 5), J_ent_SA)]

    flow_local_lift = simplify((Q_SA * gkls_apply(H_LSA, jumps_LSA, Omega)).trace())
    flow_KSA = simplify((Q_SA * gkls_apply(H_SA, jumps_KSA, Omega)).trace())
    flow_total = simplify((Q_SA * gkls_apply(H_LSA + H_SA, jumps_LSA + jumps_KSA, Omega)).trace())

    assert flow_local_lift == a_local
    assert flow_KSA >= 0
    assert flow_total == a_local + flow_KSA >= a_local > 0
    assert gkls_apply(H_LSA + H_SA, jumps_LSA + jumps_KSA, Omega) != zeros(6, 6)

    # Also verify Theorem 3.5 ancilla block-pinching bound on a perturbed entangled 6D state
    # |psi_eps> = (3|0,0> + 2|1,1> + |2,0>)/sqrt(14) -> q = 1/14, 1-q = 13/14
    v_eps = Matrix([3, 0, 0, 2, 1, 0])
    Omega_eps = Rational(1, 14) * (v_eps * dag(v_eps))
    P_SA = eye(6) - Q_SA
    Omega_in = P_SA * Omega_eps * P_SA
    diff_blk = Omega_eps - Omega_in
    q_eps = simplify((Q_SA * Omega_eps).trace())
    assert q_eps == Rational(1, 14)
    # Exact trace norm of rank-2 Hermitian diff_blk via eigenvalues
    ev_diff = diff_blk.eigenvals()
    td_diff = simplify(sum(mult * sp.Abs(ev) for ev, mult in ev_diff.items()))
    pinch_bound = q_eps + 2 * sqrt(q_eps * (1 - q_eps))
    assert bool(simplify(pinch_bound - td_diff) >= 0)

    return {
        "a_local": str(a_local),
        "flow_local_lift": str(flow_local_lift),
        "flow_KSA": str(flow_KSA),
        "flow_total": str(flow_total),
        "theorem_3_5_pinch_q": str(q_eps),
        "theorem_3_5_pinch_td_le_bound": True,
    }


def verify_lemma_4_1_and_theorems_4_2_4_3() -> dict[str, object]:
    """Exact reset Kraus identity, renewal resolvent stationary state, and global O(kappa^-2) bound."""
    # Lemma 4.1: Exact Kraus decomposition of R_rho(X) = Tr(X) rho - X for mixed rank-2 3D rho
    p = [Rational(2, 3), Rational(1, 3), Rational(0, 1)]
    rho_diag = Matrix.diag(*p)
    X_sym = Matrix(3, 3, lambda i, j: Symbol(f"x_{i}{j}"))
    reset_sum = zeros(3, 3)
    for i in range(3):
        for j in range(3):
            if p[i] != 0:
                Eij = zeros(3, 3)
                Eij[i, j] = 1
                reset_sum += p[i] * dissipator(Eij, X_sym)
    expected_reset = X_sym.trace() * rho_diag - X_sym
    assert simplify(reset_sum - expected_reset) == zeros(3, 3)

    # Theorem 4.3: Exact rational resolvent stationary state sigma_kappa = kappa (kappa I - L)^{-1}(rho)
    # on a 3-level leaky system with intra-code coherent rotation + outward leakage |0>->|2|, |1>->|2|
    rho = Matrix([
        [Rational(3, 5), Rational(1, 5), 0],
        [Rational(1, 5), Rational(2, 5), 0],
        [0, 0, 0],
    ])
    Q = Matrix.diag(0, 0, 1)
    H = Matrix([
        [0, Rational(1, 2), 0],
        [Rational(1, 2), 0, 0],
        [0, 0, 1],
    ])
    J1 = Matrix([[0, 0, 0], [0, 0, 0], [1, 0, 0]])  # |2><0|
    J2 = Matrix([[0, 0, 0], [0, 0, 0], [0, 1, 0]])  # |2><1|
    J3 = Matrix([[0, 0, 1], [0, 0, 0], [0, 0, 0]])  # |0><2|
    jumps = [(Rational(1, 2), J1), (Rational(1, 3), J2), (Rational(1, 4), J3)]

    L_rho = gkls_apply(H, jumps, rho)
    L2_rho = gkls_apply(H, jumps, L_rho)
    a_val = simplify((Q * L_rho).trace())
    assert a_val == Rational(1, 2) * Rational(3, 5) + Rational(1, 3) * Rational(2, 5)  # 13/30

    # Exact trace norm ||L^2(rho)||_1 = sum of |eigenvalues| of Hermitian L2_rho
    assert L2_rho == dag(L2_rho)
    eigs_L2 = L2_rho.eigenvals()
    # Build superoperator 9x9 matrix for L in exact rationals
    basis = []
    for i in range(3):
        for j in range(3):
            E = zeros(3, 3)
            E[i, j] = 1
            basis.append(E)
    L_super = zeros(9, 9)
    for col, E in enumerate(basis):
        LE = gkls_apply(H, jumps, E)
        for row in range(9):
            L_super[row, col] = LE[row // 3, row % 3]

    vec_rho = Matrix([rho[r // 3, r % 3] for r in range(9)])
    kappa = Symbol("kappa", positive=True)
    # Solve (kappa I - L_super) vec_sigma = kappa vec_rho
    vec_sigma = (kappa * eye(9) - L_super).LUsolve(kappa * vec_rho)
    q_kappa = simplify(vec_sigma[8])  # (2,2) entry = Tr(Q sigma_kappa)

    # Check exact Laurent series: q_kappa = a_val / kappa + O(kappa^-2)
    lead_limit = sp.limit(kappa * q_kappa, kappa, sp.oo)
    assert simplify(lead_limit - a_val) == 0

    # Exact upper bound on ||L^2(rho)||_1 via Cauchy-Schwarz <= sqrt(3) * ||L^2(rho)||_F
    # AND exact eigenvalue trace norm (compute squared trace norm / exact symbolic eigenvalues)
    l2_trace_norm = simplify(sum(mult * sp.Abs(ev) for ev, mult in eigs_L2.items()))
    # Verify non-asymptotic Theorem 4.3 bound: |q_kappa - a/kappa| <= ||L^2(rho)||_1 / (2 kappa^2)
    remainder_checks = {}
    for k_val in [10, 50, 100, 1000]:
        k_rat = Rational(k_val, 1)
        diff_val = simplify(sp.Abs(q_kappa.subs(kappa, k_rat) - a_val / k_rat))
        bound_val = simplify(l2_trace_norm / (2 * k_rat**2))
        # Exact inequality check without float: check bound_val - diff_val >= 0 via exact algebraic sign
        assert bool(sp.simplify(bound_val - diff_val) >= 0)
        remainder_checks[str(k_val)] = {
            "exact_diff": str(diff_val),
            "exact_ratio_diff_over_inv_k2": str(simplify(diff_val * k_rat**2)),
        }

    return {
        "reset_kraus_symbolic_identity": True,
        "a_val": str(a_val),
        "q_kappa_exact": str(sp.factor(q_kappa)),
        "limit_kappa_q_kappa": str(lead_limit),
        "remainder_checks": remainder_checks,
    }


def verify_propositions_5_1_5_2() -> dict[str, object]:
    """Exact two-state stationary error, trace distance, and Hamiltonian invariance."""
    lam, mu, kap = sp.symbols("lambda mu kappa", positive=True)
    q_stat = lam / (lam + mu + kap)
    assert simplify(lam * (1 - q_stat) - (mu + kap) * q_stat) == 0
    assert simplify(sp.limit(kap * q_stat, kap, sp.oo) - lam) == 0

    h00, h11, hr, hi = sp.symbols("h00 h11 hr hi", real=True)
    Hc = Matrix([[h00, hr + I * hi], [hr - I * hi, h11]])
    rho0 = Matrix([[1, 0], [0, 0]])
    Q1 = Matrix([[0, 0], [0, 1]])
    ham_flow = simplify((Q1 * (-I * (Hc * rho0 - rho0 * Hc))).trace())
    assert ham_flow == 0
    return {
        "q_stat": str(q_stat),
        "two_state_hamiltonian_flow": str(ham_flow),
    }


def build_exact_ssh_single_rail(ell: int, t1: Rational, t2: Rational) -> tuple[Matrix, Matrix]:
    """Build exact (2*ell+1)x(2*ell+1) single-rail SSH Hamiltonian over Q and exact zero mode.

    Basis order: A_0, B_0, A_1, B_1, ..., B_{ell-1}, A_{ell}  (dimension 2*ell + 1).
    """
    dim = 2 * ell + 1
    H = zeros(dim, dim)
    for j in range(ell):
        a_j = 2 * j
        b_j = 2 * j + 1
        a_next = 2 * j + 2
        H[a_j, b_j] = t1
        H[b_j, a_j] = t1
        H[a_next, b_j] = t2
        H[b_j, a_next] = t2
    zeta = t1 / t2
    # Unnormalized zero mode: (-zeta)^j on A_j, 0 on B_j
    v = zeros(dim, 1)
    for j in range(ell + 1):
        v[2 * j, 0] = (-zeta) ** j
    return H, v


def verify_ssh_exact_identities() -> dict[str, object]:
    """Verify exact SSH zero modes, remote weights, Prop. 7.1 sum rules, and Lamb-shift symmetry."""
    results = []
    for t1, t2 in [(Rational(1, 2), Rational(1, 1)), (Rational(2, 3), Rational(1, 1)), (Rational(3, 5), Rational(1, 1))]:
        zeta = t1 / t2
        for ell in range(1, 7):
            H1, v0 = build_exact_ssh_single_rail(ell, t1, t2)
            # 1. Exact zero-energy eigenstate: H1 v0 = 0
            assert H1 * v0 == zeros(2 * ell + 1, 1)

            # 1b. Exact chiral symmetry Sigma_z H1 Sigma_z = -H1 and bulk gap B^T B - (t2-t1)^2 I >= 0
            sigma_z = Matrix.diag(*[1 if idx % 2 == 0 else -1 for idx in range(2 * ell + 1)])
            assert sigma_z * H1 * sigma_z + H1 == zeros(2 * ell + 1, 2 * ell + 1)
            B = zeros(ell + 1, ell)
            for j in range(ell):
                B[j, j] = t1
                B[j + 1, j] = t2
            gap_mat = B.T * B - (t2 - t1) ** 2 * eye(ell)
            # Verify gap_mat is strictly positive definite (hence sigma_min(B) > t2 - t1) via exact LDL^T pivots
            L_mat, D_mat = gap_mat.LDLdecomposition()
            for j in range(ell):
                assert simplify(D_mat[j, j]) > 0

            # 2. Exact normalization N_ell^2 = (1 - zeta^2)/(1 - zeta^{2*ell+2})
            norm_sq = simplify((dag(v0) * v0)[0, 0])
            N_sq = simplify((1 - zeta**2) / (1 - zeta ** (2 * ell + 2)))
            assert simplify(norm_sq * N_sq - 1) == 0

            # 3. Exact remote site weight w_far at A_ell (index 2*ell)
            w_far_direct = simplify(N_sq * (v0[2 * ell, 0] ** 2))
            w_far_formula = simplify((1 - zeta**2) * (zeta ** (2 * ell)) / (1 - zeta ** (2 * ell + 2)))
            assert w_far_direct == w_far_formula

            # 4. Dual-rail one-particle space (dimension 2*(2*ell+1)):
            # Rail 0 = indices 0..2*ell, Rail 1 = indices (2*ell+1)..(4*ell+1)
            d1 = 2 * ell + 1
            d2 = 2 * d1
            # Logical projectors P = |0_L><0_L| + |1_L><1_L|, Q = I - P
            ket0 = zeros(d2, 1)
            ket1 = zeros(d2, 1)
            for k in range(d1):
                ket0[k, 0] = v0[k, 0]
                ket1[d1 + k, 0] = v0[k, 0]
            P0 = N_sq * (ket0 * dag(ket0))
            P1 = N_sq * (ket1 * dag(ket1))
            P = P0 + P1
            Q = eye(d2) - P
            assert simplify(P * P - P) == zeros(d2, d2)

            # Boundary transfer S_ell = a^\dag_{1,ell} a_{0,ell} = |1, A_ell><0, A_ell|
            S_ell = zeros(d2, d2)
            S_ell[d1 + 2 * ell, 2 * ell] = 1

            # Proposition 7.1 exact logical squared amplitude = w_far^2
            logical_sq = simplify((N_sq * (dag(ket1) * S_ell * ket0)[0, 0]) ** 2)
            assert logical_sq == simplify(w_far_formula**2)

            # Proposition 7.1 exact bulk sum rule: <0_L| S_ell^dag Q S_ell |0_L> = w_far (1 - w_far)
            bulk_sum = simplify(N_sq * (dag(ket0) * dag(S_ell) * Q * S_ell * ket0)[0, 0])
            assert bulk_sum == simplify(w_far_formula * (1 - w_far_formula))

            # Reverse transfer S_ell^dag on |1_L>
            logical_sq_rev = simplify((N_sq * (dag(ket0) * dag(S_ell) * ket1)[0, 0]) ** 2)
            bulk_sum_rev = simplify(N_sq * (dag(ket1) * S_ell * Q * dag(S_ell) * ket1)[0, 0])
            assert logical_sq_rev == simplify(w_far_formula**2)
            assert bulk_sum_rev == simplify(w_far_formula * (1 - w_far_formula))

            # Proposition 7.3 rail-symmetric Lamb shift commutes identically with ANY logical rho_ell
            # On P, sum_omega lambda(omega) (A_omega^{(+)dag} A_omega^{(+)} + A_omega^{(-)dag} A_omega^{(-)}) P
            # equals c_LS * P (scalar on code space) whenever lambda^{(+)} = lambda^{(-)}!
            # Specifically check exact block diagonal P S_ell^dag P S_ell P + P S_ell P S_ell^dag P = w_far^2 P
            # and P S_ell^dag Q S_ell P + P S_ell Q S_ell^dag P = w_far(1 - w_far) P!
            assert simplify(P * dag(S_ell) * P * S_ell * P + P * S_ell * P * dag(S_ell) * P - w_far_formula**2 * P) == zeros(d2, d2)
            assert simplify(P * dag(S_ell) * Q * S_ell * P + P * S_ell * Q * dag(S_ell) * P - w_far_formula * (1 - w_far_formula) * P) == zeros(d2, d2)

            if ell in (1, 3, 6):
                results.append({
                    "zeta": str(zeta),
                    "ell": ell,
                    "w_far": str(w_far_formula),
                    "logical_sq": str(logical_sq),
                    "bulk_sum": str(bulk_sum),
                })

    return {
        "tested_zeta_values": ["1/2", "2/3", "3/5"],
        "tested_widths": [1, 2, 3, 4, 5, 6],
        "all_exact_checks_passed": True,
        "sample_certificates": results,
    }


def main() -> None:
    this_file = Path(__file__).resolve()
    ast_report = audit_zero_float_ast(this_file)
    if not ast_report["zero_float_passed"]:
        raise RuntimeError(f"Zero-float AST audit failed: {ast_report['violations']}")

    report = {
        "ast_audit": ast_report,
        "lemma_2_1_and_theorem_2_2": verify_lemma_2_1_and_theorem_2_2(),
        "theorem_2_5_ancilla": verify_theorem_2_5_ancilla(),
        "lemma_4_1_and_theorems_4_2_4_3": verify_lemma_4_1_and_theorems_4_2_4_3(),
        "propositions_5_1_5_2": verify_propositions_5_1_5_2(),
        "ssh_exact_identities": verify_ssh_exact_identities(),
    }

    out_dir = this_file.parents[2] / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "exact_certificates.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"ALL ZERO-FLOAT EXACT CHECKS PASSED -> {out_path}")


if __name__ == "__main__":
    main()
