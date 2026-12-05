#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-4GJP1XS78A95XS6H (v2).

Reads exact outputs from `data/diagnostic_numerics.json` and writes:
  - figures/fig1_corridor_and_minimax.pdf
  - figures/fig2_ssh_control_horizon.pdf
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


# Okabe-Ito colorblind-safe palette
BLUE = "#0072B2"
VERMILION = "#D55E00"
TEAL = "#009E73"
ORANGE = "#E69F00"
PURPLE = "#CC79A7"
SLATE = "#334155"


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.linewidth": 0.8,
        "lines.linewidth": 1.7,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def make_fig1(data: dict, out_path: Path) -> None:
    rc = data["renewal_and_corridor"]
    a_val = rc["a_val"]
    norm_L_rho = rc["norm_L_rho"]
    norm_L2_rho = rc["norm_L2_rho"]
    sweep = rc["sweep"]

    kappas = np.array([row["kappa"] for row in sweep])
    gammas = 2.0 * kappas  # ||kappa R_rho||_{1->1} <= 2 kappa = Gamma
    tds = np.array([row["trace_dist"] for row in sweep])
    # Conservative induced norm M >= ||L||_{1->1}; compute exact M from 3-level model parameters
    # M <= 2||H||_inf + 2 sum gamma_j ||J_j||^2 = 2*(1.0) + 2*(0.5 + 1/3 + 0.25) = 2 + 13/6 = 25/6
    M_est = 25.0 / 6.0
    lower_band = (2.0 * a_val) / (M_est + gammas)
    upper_band = (2.0 * norm_L_rho) / gammas

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85), constrained_layout=True)

    # Panel (a): Minimax Theta(Gamma^-1) corridor law (Theorem 4.4)
    ax1.fill_between(gammas, lower_band, upper_band, color=BLUE, alpha=0.14, label=r"Minimax band $[2a/(M+\Gamma),\,2\|\mathcal{L}(\rho)\|_1/\Gamma]$")
    ax1.loglog(gammas, upper_band, "--", color=VERMILION, label=r"Poisson-reset upper bound $2\|\mathcal{L}(\rho)\|_1/\Gamma$")
    ax1.loglog(gammas, tds, "o-", color=BLUE, markersize=4.5, label=r"Exact reset stationary error $\|\sigma_{\Gamma/2}-\rho\|_1$")
    ax1.loglog(gammas, lower_band, ":", color=TEAL, linewidth=2.0, label=r"Universal lower bound $2a/(M+\Gamma)$")
    ax1.set_xlabel(r"Controller norm budget $\Gamma$")
    ax1.set_ylabel(r"Long-time trace error $\|\sigma - \rho\|_1$")
    ax1.set_title(r"(a) Order-Optimal Minimax Law $E(\Gamma) = \Theta(\Gamma^{-1})$")
    ax1.grid(True, which="both", linestyle=":", linewidth=0.5, alpha=0.6)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): Non-asymptotic Theorem 4.3 remainder bound & Prop. 5.1 two-state saturation
    rem_k = np.array([row["kappa_q_kappa_minus_a"] for row in sweep])
    bound_k = np.array([row["nonasymp_rem_bound_times_k"] for row in sweep])
    # Exact two-state defect |kappa q_kappa - lambda| = lambda(lambda+mu)/(lambda+mu+kappa)
    lam, mu = 0.25, 0.10
    two_state_def = (lam * (lam + mu)) / (lam + mu + kappas)

    ax2.loglog(kappas, bound_k, "--", color=VERMILION, label=r"Global bound $\|\mathcal{L}^2(\rho)\|_1 / (2\kappa)$ (Thm. 4.3)")
    ax2.loglog(kappas, rem_k, "s-", color=BLUE, markersize=4.5, label=r"3-level exact $|\kappa\mathrm{Tr}(Q\sigma_\kappa) - a|$")
    ax2.loglog(kappas, two_state_def, "^-", color=TEAL, markersize=4.2, label=r"2-state exact $|\kappa q_\kappa - \lambda|$ (Prop. 5.1)")
    ax2.set_xlabel(r"Autonomous reset rate $\kappa$")
    ax2.set_ylabel(r"Scaled leakage defect $|\kappa\mathrm{Tr}(Q\sigma_\kappa) - a|$")
    ax2.set_title(r"(b) Global $O(\kappa^{-1})$ Convergence to Outward Flow $a$")
    ax2.grid(True, which="both", linestyle=":", linewidth=0.5, alpha=0.6)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92)

    fig.savefig(out_path, format="pdf")
    plt.close(fig)


def make_fig2(data: dict, out_path: Path) -> None:
    ssh = data["ssh_diagonalization"]["0.6"]
    m_val = ssh["m"]
    recs = ssh["width_records"]
    ells = np.array([r["ell"] for r in recs], dtype=float)
    w_sq = np.array([r["w_far_sq"] for r in recs], dtype=float)
    b_sum = np.array([r["bulk_sum"] for r in recs], dtype=float)
    vel_m = np.array([r["vel_norm_q_eq_m"] for r in recs], dtype=float)
    bnd_m = np.array([r["prop73_bound_q_eq_m"] for r in recs], dtype=float)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.85), constrained_layout=True)

    # Panel (a): Phase diagram in (q/m, g/m)
    x = np.linspace(0.0, 3.2, 400)
    y_thresh = np.maximum(0.0, 2.0 - x)
    ax1.fill_between(x, 0.0, y_thresh, color=VERMILION, alpha=0.16, label=r"Forbidden corridor ($g < 2m - q$, Thm. 7.4)")
    ax1.fill_between(x, y_thresh, 2.6, color=TEAL, alpha=0.13, label=r"Achievable by global reset ($g \geq g_{\min}$, Thm. 7.5)")
    ax1.plot(x, y_thresh, color=SLATE, linewidth=2.2, label=r"Exact horizon $g_{\min}/m = \max\{0,\,2 - q/m\}$")
    ax1.axvline(2.0, color=BLUE, linestyle="--", linewidth=1.2, label=r"Filter threshold $q = 2m$")
    ax1.scatter([0.0, 1.0, 2.0], [2.0, 1.0, 0.0], color=VERMILION, zorder=5, s=36)
    ax1.annotate(r"Fixed tail ($q=0$): $g_{\min}=2m$", xy=(0.05, 2.03), xytext=(0.45, 2.22),
                 arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8), fontsize=8.0)
    ax1.annotate(r"Threshold ($q=2m$): $g_{\min}=0$", xy=(2.0, 0.05), xytext=(1.55, 0.55),
                 arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8), fontsize=8.0)
    ax1.set_xlim(0.0, 3.2)
    ax1.set_ylim(-0.05, 2.55)
    ax1.set_xlabel(r"Normalized spectral filter exponent $q / m$")
    ax1.set_ylabel(r"Normalized controller growth exponent $g / m$")
    ax1.set_title(r"(a) Dual-Rail SSH Autonomous Control Horizon")
    ax1.grid(True, linestyle=":", linewidth=0.5, alpha=0.6)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.6)

    # Panel (b): Exact SSH microscopic scaling through ell = 40 (zeta = 0.6)
    ax2.semilogy(ells, b_sum, "-", color=ORANGE, label=r"Unfiltered bulk sum $w_{\mathrm{far}}(1-w_{\mathrm{far}}) \sim e^{-2m\ell}$")
    ax2.semilogy(ells, bnd_m, "--", color=VERMILION, label=r"Prop. 7.3 bound ($q=m$): $4w_{\mathrm{far}}^2 + 4\varepsilon_\ell w_{\mathrm{far}}(1-w_{\mathrm{far}})$")
    ax2.semilogy(ells, vel_m, "o", color=BLUE, markersize=3.2, markevery=2, label=r"Exact $\|\mathcal{L}_\ell(\rho_\ell)\|_1$ ($q=m$, no mode factor)")
    ax2.semilogy(ells, w_sq, "-", color=TEAL, label=r"Ideal logical scale $w_{\mathrm{far}}^2 \sim e^{-4m\ell}$")
    ax2.set_xlabel(r"SSH membrane width $\ell$ ($\zeta = 0.6$, $m = -\log \zeta \approx 0.511$)")
    ax2.set_ylabel(r"Microscopic rate / trace-norm scale")
    ax2.set_title(r"(b) Microscopic SSH Scaling ($\ell \leq 40$, Prop. 7.1–7.3)")
    ax2.grid(True, which="both", linestyle=":", linewidth=0.5, alpha=0.6)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.4)

    fig.savefig(out_path, format="pdf")
    plt.close(fig)


def main() -> None:
    configure_style()
    repo_root = Path(__file__).resolve().parents[2]
    data_path = repo_root / "data" / "diagnostic_numerics.json"
    data = json.loads(data_path.read_text(encoding="utf-8"))
    fig_dir = repo_root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    make_fig1(data, fig_dir / "fig1_corridor_and_minimax.pdf")
    make_fig2(data, fig_dir / "fig2_ssh_control_horizon.pdf")
    print(f"FIGURES GENERATED -> {fig_dir}")


if __name__ == "__main__":
    main()
