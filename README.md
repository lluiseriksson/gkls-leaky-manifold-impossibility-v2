# Exact Stabilization by Additive GKLS Control Is Impossible at a Leaky Boundary (v2)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Canonical AIRR Record:** <https://airr.science/papers/ARR-2026-4GJP1XS78A95XS6H/> (`v2`, 5 December 2026)  
**Repository & Release Tag:** <https://github.com/lluiseriksson/gkls-leaky-manifold-impossibility-v2> (`v1.0.10`)

## Overview

This repository provides the complete source manuscript (`paper.tex`, `references.bib`, compiled `paper.pdf`), standalone zero-Mathlib **Lean 4.36.0** formalization, AST-audited zero-float **SymPy** verifier, deterministic seeded numerical diagnostics, and vector PDF figures for Version 2 of `ARR-2026-4GJP1XS78A95XS6H`.

### Main Results Verified
1. **Additive & Ancilla-Assisted No-Cancellation (Lemma 2.1, Theorem 2.2, Corollary 2.4, Theorem 2.5):** If an uncontrolled GKLS generator $\mathcal{L}$ has positive outward support flow $a = \operatorname{Tr}[Q\mathcal{L}(\rho)] > 0$ at a rank-deficient target $\rho$, no additive GKLS controller $\mathcal{K}_t$ (even time-dependent or coupled to an arbitrary finite-dimensional ancilla when adverse noise acts locally as $\mathcal{L} \otimes \mathrm{id}_A$) can cancel $a$ or hold $\rho$ stationary.
2. **Dynamic Corridor & Finite Escape Time (Theorem 3.2, Corollaries 3.3–3.4):** Under $\Vert\mathcal{L}\Vert_{1\to 1} \le M$ and $\operatorname{ess\,sup}_t \Vert\mathcal{K}_t\Vert_{1\to 1} \le \Gamma$, every admissible trajectory obeys $\limsup_{t\to\infty}\Vert\sigma_t - \rho\Vert_1 \ge 2a/(M + \Gamma)$ without assuming stationarity, with explicit exit-time bound $t_{\mathrm{exit}} \le \delta / (2a - (M+\Gamma)\delta)$.
3. **Order-Optimal Minimax Law & Global Remainder (Lemma 4.1, Theorems 4.2–4.4):** Autonomous Poisson resetting $\kappa\mathcal{R}_\rho$ achieves $\sup_{t\ge 0}\Vert\mathcal{S}_t^{(\kappa)}(\rho) - \rho\Vert_1 \le \Vert\mathcal{L}(\rho)\Vert_1 / \kappa$ and satisfies the global non-asymptotic bound $|\operatorname{Tr}[Q\sigma_\kappa] - a/\kappa| \le \Vert\mathcal{L}^2(\rho)\Vert_1 / (2\kappa^2)$ for all $\kappa > 0$, establishing $E(\Gamma) = \Theta(\Gamma^{-1})$.
4. **Dual-Rail SSH Autonomous Control Horizon (Propositions 7.1–7.3, Theorems 7.4–7.5, Corollaries 7.6–7.7):** Self-contained degeneracy-safe microscopic derivation with explicit Lamb shift showing $g_{\min} = \max\{0, 2m - q\}$.

## Reproducing All Verification Artifacts

### 1. Standalone Lean 4.36.0 Formalization (Zero Mathlib)
```bash
cd src/lean
lean -DwarningAsError=true -o GKLSLeakyManifoldV2.olean GKLSLeakyManifoldV2.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```
All 15 theorems compile with `0` warnings, `0` `sorry`, `0` `native_decide`, and depend solely on standard Lean core axioms `[propext, Classical.choice, Quot.sound]`.

### 2. Zero-Float Exact SymPy Verifier, Diagnostics, Figures, and Pytest
```bash
python3 src/python/verify_zero_float.py
python3 src/python/diagnostic_numerics.py
python3 src/python/generate_figures.py
pytest -W error -v src/python/test_gkls_v2.py
```

## Licensing
- Manuscript (`paper.pdf`, `paper.tex`, `paper.md`, `references.bib`, `figures/`): **CC-BY-4.0**
- Verification code and Lean 4 proofs (`src/`): **MIT**
- Metadata and derived JSON certificates (`data/`): **CC0-1.0**
