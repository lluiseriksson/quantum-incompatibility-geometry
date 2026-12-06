"""Pytest wrapper for the AST-audited zero-float verification suite of
Exact Quantum Measurement Incompatibility Geometry."""

from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_quantum_incompatibility as vqi


def test_theorem_2_1_clifford_soft_thresholding() -> None:
    res = vqi.verify_theorem_2_1_clifford_soft_thresholding()
    assert "all 3 W_inc regimes" in res["m3_multiphase"]
    assert "32-effect parent POVM" in res["m5_clifford_4x4"]
    assert "strictly 4-compatible" in res["k_compat_hierarchy"]


def test_theorem_3_1_jordan_universal_ratio() -> None:
    res = vqi.verify_theorem_3_1_jordan_universal_ratio()
    assert "actual antipodal" in res["jordan_2x2_angles"]
    assert "gamma=pi/3>pi/4" in res["jordan_d3_d4"]
    assert "R_g/R_r = sqrt(2)-1" in res["universal_ratio"]


def test_theorem_4_1_winc_second_order_transition() -> None:
    res = vqi.verify_theorem_4_1_winc_second_order_transition()
    assert "exact C^0, C^1 continuity" in res["c1_transition"]
    assert "perfect-square" in res["weierstrass_dual"]
    assert "4x4 multi-block lifting" in res["matrix_primal_dual"]


def test_theorem_5_1_planar_mgon_and_spheres() -> None:
    res = vqi.verify_theorem_5_1_planar_mgon_and_spheres()
    assert "dual witness matrices" in res["planar_mgons"]
    assert "3 Pauli > S^1" in res["dimensional_separations"]


def test_theorem_6_1_mub_and_tensor_submultiplicativity() -> None:
    res = vqi.verify_theorem_6_1_mub_and_tensor_submultiplicativity()
    assert "all d^2 dual pairs" in res["mub_d2_d3_d4"]
    assert "M_2 tensor M_2" in res["tensor_submult"]


def test_zero_float_ast_clean() -> None:
    assert vqi.audit_zero_float_ast() == "ZERO_FLOAT_AST_CLEAN"
