# Verification Report — ARR-2026-4GJP1XS78A95XS6H (v2)

- **Manuscript:** *Exact Stabilization by Additive GKLS Control Is Impossible at a Leaky Boundary: Order-Optimal Accuracy-Rate Bounds and a Conditional Secular-Davies SSH Control Horizon*
- **Author:** Lluis Eriksson (`Independent Researcher, Östersund, Sweden`, `editor@airr.science`)
- **Canonical AIRR Record:** <https://airr.science/papers/ARR-2026-4GJP1XS78A95XS6H/>
- **Code & Proofs Repository:** <https://github.com/lluiseriksson/gkls-leaky-manifold-impossibility-v2> (`v1.0.10`)

## 1. Standalone Lean 4.36.0 Audit (L2)

Compiled on Lean `4.36.0` with `lean -DwarningAsError=true` (zero Mathlib, zero external dependencies):
- `src/lean/GKLSLeakyManifoldV2.lean`: exit code `0`, `0` warnings, `0` `sorry`, `0` `native_decide`.
- `src/lean/AuditAxioms.lean`: all 15 exported theorems depend strictly on standard Lean core axioms `[propext, Classical.choice, Quot.sound]`:
  1. `GKLSLeakyManifoldV2.Mat.lemma_2_1_outward_flow_formula`
  2. `GKLSLeakyManifoldV2.Mat.lemma_2_1_outward_flow_nonneg`
  3. `GKLSLeakyManifoldV2.Mat.theorem_2_2_exact_no_cancellation`
  4. `GKLSLeakyManifoldV2.Mat.corollary_2_4_code_space_non_invariant`
  5. `GKLSLeakyManifoldV2.Mat.theorem_2_5_ancilla_no_cancellation`
  6. `GKLSLeakyManifoldV2.Mat.lemma_4_1_reset_generator_is_gkls`
  7. `GKLSLeakyManifoldV2.corollary_3_3_stationary_corridor`
  8. `GKLSLeakyManifoldV2.theorem_3_2_corridor_duration_cap`
  9. `GKLSLeakyManifoldV2.corollary_3_4_finite_escape_time`
  10. `GKLSLeakyManifoldV2.theorem_3_5_ancilla_corridor_algebra`
  11. `GKLSLeakyManifoldV2.proposition_5_1_two_state_stationary`
  12. `GKLSLeakyManifoldV2.proposition_5_2_two_state_hamiltonian_zero`
  13. `GKLSLeakyManifoldV2.ssh_geometric_normalization`
  14. `GKLSLeakyManifoldV2.proposition_7_1_ssh_sum_rules`
  15. `GKLSLeakyManifoldV2.theorems_7_4_and_7_5_ssh_threshold`

## 2. AST-Audited Zero-Float Exact SymPy Verifier

- `src/python/verify_zero_float.py`: self-audited AST reports `zero_float_passed: true`, `violations: []`.
- Verified exact rational/symbolic identities archived in `data/exact_certificates.json`:
  - 16-parameter symbolic Hermitian $4\times 4$ Hamiltonian outward flow $= 0$; six additive GKLS controllers preserve $a_{\mathcal{L}+\mathcal{K}} \ge 13/25$.
  - $3\times 2$ entangled ancilla verification: $a_{\mathrm{local}} = 57/100$, $a_{\mathcal{K}_{SA}} = 2/225$, total $521/900 > 57/100$.
  - Exact symbolic Kraus decomposition of $\mathcal{R}_\rho$, exact rational resolvent $q_\kappa$, and exact algebraic check of the global bound $|\operatorname{Tr}[Q\sigma_\kappa] - a/\kappa| \le \|\mathcal{L}^2(\rho)\|_1 / (2\kappa^2)$ at $\kappa \in \{10, 50, 100, 1000\}$.
  - Exact dual-rail SSH Hamiltonians over $\mathbb{Q}$ for $\zeta \in \{1/2, 2/3, 3/5\}$ and $\ell \in \{1,\dots,6\}$: zero modes, sum rules, and rail-symmetric Lamb-shift proportionality.

## 3. Seeded Numerical Diagnostics & Pytest

- `src/python/diagnostic_numerics.py` (`SEED = 20261205`):
  - 500 random 4D Ginibre GKLS trials (`min_a_K = 3.09e-3`, `max_imag_residual = 4.54e-17`); 200 random 6D ($3\times 2$) ancilla trials (`min_total_flow = 0.57003 > 0.57`).
  - Renewal identity residual `3.62e-16`; at $\kappa = 10^4$, scaled defect `3.0276e-5 <= 3.0278e-5`.
  - SSH diagonalization through $\ell = 40$ ($\zeta = 0.6, 0.75$): worst $w_{\mathrm{far}}$ error $\le 8.33\times 10^{-17}$, worst sum-rule residual $\le 1.39\times 10^{-16}$, worst Haar-unitary bulk-basis residual $\le 1.73\times 10^{-17}$.
- `pytest -W error -v src/python/test_gkls_v2.py`: `8 passed`, `0` warnings.

## 4. Presentation & Citation Integrity

- Page-1 bold vertical left-margin AIRR branding stamp applied via `stamp_airr_pdf.py` and verified by `check_pdf_presentation.py` (`0` presentation errors).
- All 18 references cited inline in `paper.tex` via BibTeX (`references.bib`), with companion author works linked to canonical `https://airr.science/papers/<ARR_ID>/` URLs.
