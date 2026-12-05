"""Pytest verification suite (`pytest -W error`) for ARR-2026-4GJP1XS78A95XS6H (v2)."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest


REPO_ROOT = Path(__file__).resolve().parents[2]
PY_DIR = REPO_ROOT / "src" / "python"
DATA_DIR = REPO_ROOT / "data"
FIG_DIR = REPO_ROOT / "figures"

sys.path.insert(0, str(PY_DIR))
import verify_zero_float as vzf  # noqa: E402
import diagnostic_numerics as dn  # noqa: E402


def test_zero_float_ast_audit() -> None:
    res = vzf.audit_zero_float_ast(PY_DIR / "verify_zero_float.py")
    assert res["zero_float_passed"] is True
    assert res["violations"] == []


def test_exact_lemma_2_1_and_theorem_2_2() -> None:
    res = vzf.verify_lemma_2_1_and_theorem_2_2()
    assert res["hamiltonian_symbolic_outward_flow"] == "0"
    assert len(res["controllers"]) == 6


def test_exact_theorem_2_5_ancilla() -> None:
    res = vzf.verify_theorem_2_5_ancilla()
    assert res["a_local"] == res["flow_local_lift"]


def test_exact_lemma_4_1_and_theorems_4_2_4_3() -> None:
    res = vzf.verify_lemma_4_1_and_theorems_4_2_4_3()
    assert res["reset_kraus_symbolic_identity"] is True
    assert res["a_val"] == res["limit_kappa_q_kappa"]
    assert set(res["remainder_checks"].keys()) == {"10", "50", "100", "1000"}


def test_exact_propositions_5_1_5_2() -> None:
    res = vzf.verify_propositions_5_1_5_2()
    assert res["two_state_hamiltonian_flow"] == "0"


def test_exact_ssh_identities() -> None:
    res = vzf.verify_ssh_exact_identities()
    assert res["all_exact_checks_passed"] is True
    assert len(res["sample_certificates"]) == 9


def test_diagnostic_numerics_reproducibility() -> None:
    import numpy as np

    rng = np.random.default_rng(dn.SEED)
    cone = dn.check_boundary_cone_and_ancilla(rng)
    assert cone["min_a_K_4d"] >= 0.0
    assert cone["min_a_L_plus_K_4d"] >= cone["a_L_4d"] - 1e-14
    assert cone["min_total_flow_3x2"] >= cone["a_local_3x2"] - 1e-14

    rc = dn.check_renewal_and_corridor()
    assert rc["renewal_l2_residual"] < 1e-13
    assert rc["two_state_kappa_1e4_defect"] < 1e-5

    ssh = dn.check_ssh_diagonalization(rng)
    for z in ("0.6", "0.75"):
        assert ssh[z]["max_w_far_error"] < 1e-14
        assert ssh[z]["max_bulk_sum_error"] < 1e-14
        assert ssh[z]["max_unitary_basis_error"] < 1e-14


def test_generated_artifacts_exist_and_canonical_links() -> None:
    for fname in ("exact_certificates.json", "diagnostic_numerics.json"):
        p = DATA_DIR / fname
        assert p.is_file(), f"Missing {p}"
        txt = p.read_text(encoding="utf-8")
        json.loads(txt)
    for fig in ("fig1_corridor_and_minimax.pdf", "fig2_ssh_control_horizon.pdf"):
        fp = FIG_DIR / fig
        assert fp.is_file(), f"Missing {fp}"
        assert fp.read_bytes().startswith(b"%PDF-")
