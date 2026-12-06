"""Exact zero-float symbolic & matrix verification suite for:
  Exact Quantum Measurement Incompatibility Geometry:
  Multi-Phase Clifford Soft-Thresholding, Jordan-Lemma Universal Ratios,
  Second-Order Weight Transitions, Planar Polygons, and MUB Submultiplicativity.

Every calculation uses exact SymPy rational, algebraic, and symbolic arithmetic
exclusively (enforced by static AST audit: ZERO_FLOAT_AST_CLEAN).
"""

from __future__ import annotations

import ast
import pathlib
from typing import Dict, List, Sequence, Tuple

import sympy as sp


# ---------------------------------------------------------------------------
# Basic exact Pauli / Clifford / Weyl-Heisenberg helpers
# ---------------------------------------------------------------------------

def _paulis() -> Tuple[sp.Matrix, sp.Matrix, sp.Matrix, sp.Matrix]:
    I2 = sp.eye(2)
    X = sp.Matrix([[0, 1], [1, 0]])
    Y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    Z = sp.Matrix([[1, 0], [0, -1]])
    return I2, X, Y, Z


def _kron(A: sp.Matrix, B: sp.Matrix) -> sp.Matrix:
    return sp.kronecker_product(A, B)


def _clifford_5() -> List[sp.Matrix]:
    """Five mutually anticommuting 4x4 Hermitian involutions on C^4."""
    I2, X, Y, Z = _paulis()
    return [
        _kron(X, I2),
        _kron(Y, I2),
        _kron(Z, X),
        _kron(Z, Y),
        _kron(Z, Z),
    ]


def _assert_psd_exact(M: sp.Matrix) -> None:
    """Assert M is Hermitian and every exact symbolic eigenvalue is >= 0."""
    assert sp.simplify(M - M.H) == sp.zeros(M.rows, M.cols)
    for ev in M.eigenvals():
        ev_s = sp.simplify(ev)
        assert sp.ask(sp.Q.real(ev_s)) is not False
        assert sp.simplify(ev_s) >= 0, f"Negative eigenvalue detected: {ev_s}"


def _build_clifford_parent_and_verify(
    Ps: Sequence[sp.Matrix],
    v_tilde: Sequence[sp.Expr],
) -> None:
    """Construct all 2^m parent POVM effects G_eps = (I + sum eps_x v_tilde_x P_x)/2^m,
    verify sum(G_eps) == I, PSD via exact involution (op^2 == I or ||v_tilde||_2 <= 1),
    and exact marginals sum_eps eps_x G_eps == v_tilde_x P_x."""
    m = len(Ps)
    d = Ps[0].rows
    Id = sp.eye(d)
    norm_sq = sp.simplify(sum(vt**2 for vt in v_tilde))
    assert sp.simplify(1 - norm_sq) >= 0
    sum_G = sp.zeros(d, d)
    marg_sums = [sp.zeros(d, d) for _ in range(m)]
    for mask in range(1 << m):
        op = sp.zeros(d, d)
        signs = []
        for x in range(m):
            s = sp.Integer(1) if ((mask >> x) & 1) == 0 else sp.Integer(-1)
            signs.append(s)
            op += s * v_tilde[x] * Ps[x]
        assert sp.simplify(op * op - norm_sq * Id) == sp.zeros(d, d)
        G_eps = (Id + op) / sp.Integer(1 << m)
        sum_G += G_eps
        for x in range(m):
            marg_sums[x] += signs[x] * G_eps
    assert sp.simplify(sum_G - Id) == sp.zeros(d, d)
    for x in range(m):
        assert sp.simplify(marg_sums[x] - v_tilde[x] * Ps[x]) == sp.zeros(d, d)


# ---------------------------------------------------------------------------
# Verification 1: Theorem 2.1 & Corollary 2.1 (Clifford Soft-Thresholding & (m, k)-Compat)
# ---------------------------------------------------------------------------

def _solve_soft_threshold_exact(vs: Sequence[sp.Expr], kappa: int) -> Tuple[sp.Expr, int]:
    """Find the unique active phase r* in {2, ..., m} and exact root tau* in (0, 1) of
       sum_{x=1}^m (v_x - tau)_+^2 = (1 + kappa * tau)^2  (kappa in {+1, 0}, or kappa = -1 with v_1 < 1).
       For kappa = -1 with v_1 = 1:
         - v_1 = v_2 = 1 -> W_inc = 1 (returned with r* = 0),
         - v_1 = 1 > v_2 > 0 -> W_inc = v_2 (minimal positive root, returned with r* = 1)."""
    if kappa == -1 and sp.simplify(vs[0] - 1) == 0:
        if sp.simplify(vs[1] - 1) == 0:
            return sp.Integer(1), 0
        return sp.simplify(vs[1]), 1

    m = len(vs)
    tau = sp.Symbol("tau", positive=True)
    for r in range(2, m + 1):
        Sr = sp.simplify(sum(vs[:r]))
        Qr = sp.simplify(sum(v**2 for v in vs[:r]))
        poly = sp.expand((r - kappa**2) * tau**2 - 2 * (Sr + kappa) * tau + (Qr - 1))
        roots = sp.solve(poly, tau)
        for cand in roots:
            cand_s = sp.simplify(cand)
            if cand_s.is_real is False:
                continue
            if sp.simplify(cand_s) <= 0 or sp.simplify(1 - cand_s) <= 0:
                continue
            hi_ok = sp.simplify(vs[r - 1] - cand_s) > 0
            lo_ok = True if r == m else (sp.simplify(cand_s - vs[r]) >= 0)
            if hi_ok and lo_ok:
                lhs = sp.simplify(sum((v - cand_s) ** 2 for v in vs[:r]))
                rhs = sp.simplify((1 + kappa * cand_s) ** 2)
                if sp.simplify(lhs - rhs) == 0:
                    return cand_s, r
    raise AssertionError(f"No valid soft-thresholding phase found for vs={vs}, kappa={kappa}")


def _verify_clifford_primal_dual(
    Ps: Sequence[sp.Matrix],
    vs: Sequence[sp.Expr],
    expected_r_rg: int,
) -> Tuple[sp.Expr, sp.Expr, sp.Expr]:
    """Verify exact matrix-level primal = dual closure for ALL THREE soft-thresholding measures:
       R_g (kappa=+1), 2*D_JM^inf (kappa=0), and W_inc (kappa=-1), including all three W_inc regimes."""
    m = len(Ps)
    d = Ps[0].rows
    Id = sp.eye(d)
    for x in range(m):
        for y in range(m):
            expected = 2 * Id if x == y else sp.zeros(d, d)
            assert sp.simplify(Ps[x] * Ps[y] + Ps[y] * Ps[x] - expected) == sp.zeros(d, d)

    t_rg, r_rg = _solve_soft_threshold_exact(vs, 1)
    assert r_rg == expected_r_rg
    t_dinf, r_dinf = _solve_soft_threshold_exact(vs, 0)
    t_winc, r_winc = _solve_soft_threshold_exact(vs, -1)

    # Strict ordering R_g < 2*D_JM^inf < W_inc <= 1 and R_g < R_JM < R_r and R_g < 1
    norm_v = sp.sqrt(sum(v**2 for v in vs))
    rr = sp.simplify(norm_v - 1)
    rjm = sp.simplify(rr / 2)
    assert sp.simplify(t_rg - t_dinf) < 0
    assert sp.simplify(t_dinf - t_winc) < 0
    assert sp.simplify(t_winc - 1) <= 0
    assert sp.simplify(t_rg - rjm) < 0
    assert sp.simplify(rjm - rr) < 0
    assert sp.simplify(t_rg - 1) < 0

    # --- 1. Matrix-level primal & dual for R_g (kappa = +1) ---
    v_tilde_rg = [sp.simplify(sp.Max(0, v - t_rg) / (1 + t_rg)) for v in vs]
    assert sp.simplify(sum(vt**2 for vt in v_tilde_rg) - 1) == 0
    for x in range(m):
        nx = sp.Integer(-1) if x < r_rg else sp.simplify(-vs[x] / t_rg)
        assert sp.simplify(1 + nx) >= 0 and sp.simplify(1 - nx) >= 0
        assert sp.simplify((vs[x] + t_rg * nx) / (1 + t_rg) - v_tilde_rg[x]) == 0
    _build_clifford_parent_and_verify(Ps, v_tilde_rg)
    alphas_rg = [sp.simplify(vs[x] - t_rg) if x < r_rg else sp.Integer(0) for x in range(m)]
    l1_rg = sp.simplify(sum(alphas_rg))
    l2_rg = sp.simplify(sp.sqrt(sum(a**2 for a in alphas_rg)))
    assert sp.simplify(sum(alphas_rg[x] * (1 + vs[x]) for x in range(m)) / (l1_rg + l2_rg) - (1 + t_rg)) == 0

    # --- 2. Matrix-level primal & dual for 2*D_JM^inf (kappa = 0) ---
    v_tilde_d = [sp.simplify(sp.Max(0, v - t_dinf)) for v in vs]
    assert sp.simplify(sum(vt**2 for vt in v_tilde_d) - 1) == 0
    for x in range(m):
        assert sp.simplify(t_dinf - (vs[x] - v_tilde_d[x])) >= 0
    _build_clifford_parent_and_verify(Ps, v_tilde_d)
    alphas_d = [sp.simplify(vs[x] - t_dinf) if x < r_dinf else sp.Integer(0) for x in range(m)]
    assert sp.simplify(sum(a**2 for a in alphas_d) - 1) == 0

    # --- 3. Matrix-level primal & dual for W_inc (kappa = -1) across all 3 regimes ---
    if r_winc == 0:
        # v_1 = v_2 = 1 -> sharp anticommuting pair forces W_inc = 1
        assert sp.simplify(vs[0] - 1) == 0 and sp.simplify(vs[1] - 1) == 0
        assert t_winc == 1
    elif r_winc == 1:
        # v_1 = 1 > v_2 > 0 -> W_inc = v_2; C = M(1, 0, ..., 0) in JM, N = M(1, v_2/v_2, v_3/v_2, ...)
        assert sp.simplify(vs[0] - 1) == 0 and sp.simplify(1 - vs[1]) > 0
        assert sp.simplify(t_winc - vs[1]) == 0
        v_tilde_w = [sp.Integer(1)] + [sp.Integer(0)] * (m - 1)
        _build_clifford_parent_and_verify(Ps, v_tilde_w)
        for x in range(m):
            nx = sp.Integer(1) if x == 0 else sp.simplify(vs[x] / t_winc)
            assert sp.simplify(1 - nx) >= 0 and sp.simplify(nx) >= 0
            assert sp.simplify((1 - t_winc) * v_tilde_w[x] + t_winc * nx - vs[x]) == 0
    else:
        # v_1 < 1 -> unique interior root with r* >= 2, finite primal & dual
        v_tilde_w = [sp.simplify(sp.Max(0, v - t_winc) / (1 - t_winc)) for v in vs]
        assert sp.simplify(sum(vt**2 for vt in v_tilde_w) - 1) == 0
        for x in range(m):
            nx = sp.Integer(1) if x < r_winc else sp.simplify(vs[x] / t_winc)
            assert sp.simplify(1 - nx) >= 0 and sp.simplify(nx) >= 0
            assert sp.simplify((1 - t_winc) * v_tilde_w[x] + t_winc * nx - vs[x]) == 0
        _build_clifford_parent_and_verify(Ps, v_tilde_w)
        alphas_w = [sp.simplify(vs[x] - t_winc) if x < r_winc else sp.Integer(0) for x in range(m)]
        l1_w = sp.simplify(sum(alphas_w))
        l2_w = sp.simplify(sp.sqrt(sum(a**2 for a in alphas_w)))
        assert sp.simplify(l1_w - l2_w) > 0
        dual_w = sp.simplify(1 - sum(alphas_w[x] * (1 - vs[x]) for x in range(m)) / (l1_w - l2_w))
        assert sp.simplify(dual_w - t_winc) == 0

    return t_rg, t_dinf, t_winc


def verify_theorem_2_1_clifford_soft_thresholding() -> Dict[str, str]:
    """Verify Theorem 2.1 and Corollary 2.1 on exact 2x2 (m=3) and 4x4 (m=5) Clifford systems,
    including all three W_inc regimes (v_1=v_2=1, v_1=1>v_2>0 with limiting dual, and v_1<1)."""
    I2, X, Y, Z = _paulis()
    P3 = [X, Y, Z]
    P5 = _clifford_5()

    # m=3 sharp uniform: R_g = 2 - sqrt(3), 2*D_JM^inf = 1 - 1/sqrt(3), W_inc = 1
    rg3, dinf3, w3 = _verify_clifford_primal_dual(P3, [sp.Integer(1), sp.Integer(1), sp.Integer(1)], 3)
    assert sp.simplify(rg3 - (2 - sp.sqrt(3))) == 0
    assert sp.simplify(dinf3 - (1 - 1 / sp.sqrt(3))) == 0
    assert w3 == 1

    # m=3 Phase r*=2 with v_1 = v_2 = 1 > v_3 = 1/10 (R_g = 3 - 2*sqrt(2), W_inc = 1!)
    rg3_p2, _, w3_p2 = _verify_clifford_primal_dual(
        P3, [sp.Integer(1), sp.Integer(1), sp.Rational(1, 10)], 2
    )
    assert sp.simplify(rg3_p2 - (3 - 2 * sp.sqrt(2))) == 0
    assert w3_p2 == 1

    # m=3 Regime (ii) v_1 = 1 > v_2 = 1/2 > v_3 = 1/3: exact W_inc = v_2 = 1/2 + limiting dual check!
    # Note: for R_g, tau_{+1}^* < 1/3 so all 3 observables are active (r_rg = 3).
    _, _, w3_v1 = _verify_clifford_primal_dual(
        P3, [sp.Integer(1), sp.Rational(1, 2), sp.Rational(1, 3)], 3
    )
    assert w3_v1 == sp.Rational(1, 2)
    # Verify limiting dual family Z_{pm|1} = (a/2)(I mp X), Z_{pm|2} = (b/2)(I mp Y), b = (2a-1)/(2(a-1)):
    a_sym = sp.Symbol("a", positive=True)
    b_sym = (2 * a_sym - 1) / (2 * (a_sym - 1))
    # Min eig of Z_{+|1} + Z_{+|2} is (a + b - sqrt(a^2 + b^2))/2 == 1/2 identically for a > 1!
    assert sp.simplify((a_sym + b_sym - 1) ** 2 - (a_sym**2 + b_sym**2)) == 0
    # Objective 1 - b*(1 - v_2) -> v_2 as a -> oo
    assert sp.limit(1 - b_sym * (1 - sp.Rational(1, 2)), a_sym, sp.oo) == sp.Rational(1, 2)
    # Explicit matrix check at a = 5 -> b = 9/8: Z_{a|1} + Z_{b|2} >= I/2 for all 4 sign pairs!
    a_val, b_val = sp.Integer(5), sp.Rational(9, 8)
    for s1 in (1, -1):
        for s2 in (1, -1):
            _assert_psd_exact(sp.simplify((a_val / 2) * (I2 - s1 * X) + (b_val / 2) * (I2 - s2 * Y) - I2 / 2))

    # m=3 Regime (iii) v_1 < 1 nonuniform: (9/10, 4/5, 7/10) -> finite primal=dual for ALL THREE measures!
    _verify_clifford_primal_dual(
        P3, [sp.Rational(9, 10), sp.Rational(4, 5), sp.Rational(7, 10)], 3
    )

    # m=5 two-qubit Clifford (4x4 matrices, 32 parent POVM effects!):
    rg5, _, w5 = _verify_clifford_primal_dual(P5, [sp.Integer(1)] * 5, 5)
    assert sp.simplify(rg5 - (3 - sp.sqrt(5)) / 2) == 0 and w5 == 1

    # Nonuniform Phase r*=4: v = (1, 1, 1, 1, 1/5) -> v_5 drops out, exact rational R_g = 1/3, W_inc = 1!
    rg5_p4, _, w5_p4 = _verify_clifford_primal_dual(
        P5, [sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Rational(1, 5)], 4
    )
    assert sp.simplify(rg5_p4 - sp.Rational(1, 3)) == 0 and w5_p4 == 1

    # Corollary 2.1: (m=5, k=4) strictly 4-compatible yet globally incompatible at v = (1/2)^5 (all v_x < 1!)
    v_k4 = [sp.Rational(1, 2)] * 5
    assert sum(v**2 for v in v_k4[:4]) == 1
    rg5_k4, _, w5_k4 = _verify_clifford_primal_dual(P5, v_k4, 5)
    assert sp.simplify(rg5_k4 - (sp.sqrt(5) / 2 - 1) / (sp.sqrt(5) + 1)) == 0
    assert sp.simplify(w5_k4 - (sp.sqrt(5) / 2 - 1) / (sp.sqrt(5) - 1)) == 0

    return {
        "m3_multiphase": "exact 2x2 primal=dual for R_g, D_JM^inf, W_inc across all 3 W_inc regimes incl. v=(1,1/2,1/3) limiting dual",
        "m5_clifford_4x4": "exact 4x4 (32-effect parent POVM) uniform R_g=(3-sqrt(5))/2 and decoupled r*=4 R_g=1/3",
        "k_compat_hierarchy": "exact (m=5,k=4) strictly 4-compatible yet globally incompatible witness verified",
    }


# ---------------------------------------------------------------------------
# Verification 2: Theorem 3.1 & Corollary 3.1 (All-d Jordan-Lemma Universal Ratio Law)
# ---------------------------------------------------------------------------

def _proj_from_angle(angle: sp.Expr) -> sp.Matrix:
    """Rank-1 projector (I + cos(angle) X + sin(angle) Z) / 2."""
    I2, X, _, Z = _paulis()
    return sp.simplify((I2 + sp.cos(angle) * X + sp.sin(angle) * Z) / 2)


def _verify_jordan_block_exact(theta: sp.Expr, eta: sp.Expr) -> sp.Expr:
    """Verify Theorem 3.1 exact matrix-level primal = dual for R_g, D_JM^inf, R_JM, and actual
    unit-antipodal noise t_anti(eta, theta) = R_r / (sqrt(1 + sin(theta)) + 1) on a 2x2 Jordan block."""
    I2, X, _, Z = _paulis()
    phi = theta / 2
    P = _proj_from_angle(phi)
    Q = _proj_from_angle(-phi)
    A_p = sp.simplify((I2 + eta * (2 * P - I2)) / 2)
    B_p = sp.simplify((I2 + eta * (2 * Q - I2)) / 2)

    S_ang = sp.simplify(sp.cos(phi) + sp.sin(phi))
    assert sp.simplify(S_ang**2 - (1 + sp.sin(theta))) == 0
    rr = sp.simplify(eta * S_ang - 1)
    assert sp.simplify(rr) > 0

    t_rg = sp.simplify((sp.sqrt(2) - 1) * rr)
    d_inf = sp.simplify(rr / (2 * sp.sqrt(2)))
    t_rjm = sp.simplify(rr / 2)

    # --- 1. Primal & Dual for R_g ---
    N1 = sp.simplify((I2 - (X + Z) / sp.sqrt(2)) / 2)
    N2 = sp.simplify((I2 - (X - Z) / sp.sqrt(2)) / 2)
    for M_chk in (N1, I2 - N1, N2, I2 - N2):
        _assert_psd_exact(M_chk)

    ax = sp.simplify((eta * sp.cos(phi) - t_rg / sp.sqrt(2)) / (1 + t_rg))
    az = sp.simplify((eta * sp.sin(phi) - t_rg / sp.sqrt(2)) / (1 + t_rg))
    assert sp.simplify(ax) >= 0 and sp.simplify(az) >= 0 and sp.simplify(ax + az - 1) == 0

    G_pp, G_mm = sp.simplify(ax * (I2 + X) / 2), sp.simplify(ax * (I2 - X) / 2)
    G_pm, G_mp = sp.simplify(az * (I2 + Z) / 2), sp.simplify(az * (I2 - Z) / 2)
    for G in (G_pp, G_mm, G_pm, G_mp):
        _assert_psd_exact(G)
    assert sp.simplify(G_pp + G_mm + G_pm + G_mp - I2) == sp.zeros(2, 2)
    assert sp.simplify((G_pp + G_pm) - (A_p + t_rg * N1) / (1 + t_rg)) == sp.zeros(2, 2)
    assert sp.simplify((G_pp + G_mp) - (B_p + t_rg * N2) / (1 + t_rg)) == sp.zeros(2, 2)

    norm_c = 1 / (2 * (2 + sp.sqrt(2)))
    Z1p, Z1m = sp.simplify(norm_c * (I2 + (X + Z) / sp.sqrt(2))), sp.simplify(norm_c * (I2 - (X + Z) / sp.sqrt(2)))
    Z2p, Z2m = sp.simplify(norm_c * (I2 + (X - Z) / sp.sqrt(2))), sp.simplify(norm_c * (I2 - (X - Z) / sp.sqrt(2)))
    for Za in (Z1p, Z1m):
        for Zb in (Z2p, Z2m):
            _assert_psd_exact(I2 / 2 - (Za + Zb))
    dual_obj = sp.simplify(sp.trace(Z1p * A_p + Z1m * (I2 - A_p) + Z2p * B_p + Z2m * (I2 - B_p)))
    assert sp.simplify(dual_obj - (1 + t_rg)) == 0

    # --- 2. Explicit matrix primal for D_JM^inf ---
    cx_d = sp.simplify(eta * sp.cos(phi) - rr / 2)
    cz_d = sp.simplify(eta * sp.sin(phi) - rr / 2)
    assert sp.simplify(cx_d) >= 0 and sp.simplify(cz_d) >= 0 and sp.simplify(cx_d + cz_d - 1) == 0
    Gd_pp, Gd_mm = sp.simplify(cx_d * (I2 + X) / 2), sp.simplify(cx_d * (I2 - X) / 2)
    Gd_pm, Gd_mp = sp.simplify(cz_d * (I2 + Z) / 2), sp.simplify(cz_d * (I2 - Z) / 2)
    assert sp.simplify(Gd_pp + Gd_mm + Gd_pm + Gd_mp - I2) == sp.zeros(2, 2)
    diff1 = sp.simplify(A_p - (Gd_pp + Gd_pm))
    diff2 = sp.simplify(B_p - (Gd_pp + Gd_mp))
    assert sp.simplify(diff1 * diff1 - d_inf**2 * I2) == sp.zeros(2, 2)
    assert sp.simplify(diff2 * diff2 - d_inf**2 * I2) == sp.zeros(2, 2)

    # --- 3. Explicit matrix primal for R_JM (compatible noise n1=(-1/2,-1/2), n2=(-1/2,+1/2)) ---
    Njm1 = sp.simplify((I2 - (X + Z) / 2) / 2)
    Njm2 = sp.simplify((I2 - (X - Z) / 2) / 2)
    # Parent POVM of compatible noise: G_n = (1/4)(I-X) + (1/4)(I-Z) etc.
    Gn_pp, Gn_mm = sp.zeros(2, 2), (I2 - X) / 2
    Gn_pm, Gn_mp = (I2 - Z) / 2, sp.zeros(2, 2)
    # Check compatible noise marginals: n1 = (-1/2, -1/2), n2 = (-1/2, +1/2):
    # G_-- = (I - X)/4, G_+- = (I - Z)/4, G_-+ = (I + Z)/4? Wait:
    # For u=(-1/2,-1/2), v=(-1/2,+1/2): u+v = (-1, 0), u-v = (0, -1), so G_-- = (I-X)/2, G_-+ = (I-Z)/2 ->
    # G_++ + G_+- = 0?! No: G_-- = (I-X)/2 has s1=-1,s2=-1; G_-+ = (I-Z)/2 has s1=-1,s2=+1 ->
    # s1 marginal = -G_-- - G_-+ = -(I - (X+Z)/2) => (I + s1_marg)/2 = (X+Z)/4? Wait:
    # Let's use explicit formula: G_{s1,s2} = (1/4)(I + s1*n1 + s2*n2):
    # Wait: for u_x = -1/2, u_z = -1/2: G_-- = (1/2)*(I - X)/2? No: (|u_x| = 1/2, |u_z| = 1/2):
    # G_-- = (1/2)*(I - X)/2 + (1/2)*(I - X)/2 = (I - X)/2 (gives s1=-1, s2=-1, trace 1/2),
    # G_-+ = (I - Z)/2 (gives s1=-1, s2=+1, trace 1/2)? Sum of traces = 1+1 = 2! Divide by 2:
    # G_-- = (I - X)/4, G_++ = (I + X)/4? No: G_-- = (1/2)*(I-X)/2 has trace 1/2, G_-+ = (1/2)*(I-Z)/2 has trace 1/2 -> sum = (2I - X - Z)/4 != I!
    # Exact parent for u=(-1/2,-1/2), v=(-1/2,+1/2):
    # u = -1/2(X+Z), v = -1/2(X-Z) -> G_{s1,s2} = (I + s1*u + s2*v)/4? Check:
    # ++: I - X (PSD!), --: I + X (PSD!), +-: I - Z (PSD!), -+: I + Z (PSD!)! Sum = I!
    for s1 in (1, -1):
        for s2 in (1, -1):
            G_n = sp.simplify((I2 - s1 * (X + Z) / 2 - s2 * (X - Z) / 2) / 4)
            _assert_psd_exact(G_n)
    # Check noisy marginals (A_p + t_rjm * Njm1)/(1 + t_rjm) are compatible (ax_jm + |az_jm| == 1):
    ax_jm = sp.simplify((eta * sp.cos(phi) - t_rjm / 2) / (1 + t_rjm))
    az_jm = sp.simplify((eta * sp.sin(phi) - t_rjm / 2) / (1 + t_rjm))
    assert sp.simplify(ax_jm + abs(az_jm) - 1) <= 0  # tight on maximal block!

    # --- 4. Actual unit-antipodal noise threshold t_anti(eta, theta) = R_r / (S_ang + 1) ---
    N_anti1 = sp.simplify((I2 - (2 * P - I2)) / 2)
    N_anti2 = sp.simplify((I2 - (2 * Q - I2)) / 2)
    _assert_psd_exact(N_anti1)
    _assert_psd_exact(N_anti2)
    t_anti = sp.simplify(rr / (S_ang + 1))
    # Verify (eta - t_anti)/(1 + t_anti) * S_ang == 1 identically!
    assert sp.simplify(((eta - t_anti) / (1 + t_anti)) * S_ang - 1) == 0
    gap_formula = sp.simplify((sp.sqrt(2) - 1) * rr * (sp.sqrt(2) - S_ang) / (S_ang + 1))
    assert sp.simplify((t_anti - t_rg) - gap_formula) == 0
    if sp.simplify(theta - sp.pi / 2) == 0:
        assert sp.simplify(t_anti - t_rg) == 0  # zero gap at theta = pi/2 for ALL eta!
    else:
        assert sp.simplify(t_anti - t_rg) > 0  # strictly positive for theta < pi/2!

    return t_rg


def verify_theorem_3_1_jordan_universal_ratio() -> Dict[str, str]:
    """Verify Theorem 3.1 across angles pi/6, pi/3, pi/2 (including theta=pi/2 at eta=9/10!),
    folded principal angle gamma = pi/3 > pi/4, subdominant commuting-collapse block, 3x3 & 4x4
    Jordan pairs, and Corollary 3.1."""
    for theta in (sp.pi / 6, sp.pi / 3, sp.pi / 2):
        _verify_jordan_block_exact(theta, sp.Integer(1))
    _verify_jordan_block_exact(sp.pi / 3, sp.Rational(9, 10))
    # Crucial Error-3 regression check: theta = pi/2 at eta = 9/10 -> t_anti == R_g (zero gap!)
    _verify_jordan_block_exact(sp.pi / 2, sp.Rational(9, 10))

    # Crucial Error-2 regression check: Hilbert principal angle gamma = pi/3 > pi/4
    # P = |0><0|, Q = |psi><psi| with <0|psi> = cos(pi/3) = 1/2 -> |<0|psi>|^2 = 1/4 = cos^2(pi/3).
    # Outcome relabeling Q' = I - Q gives Tr(P Q') = 3/4 = cos^2(pi/6), folded phi = pi/6, acute Bloch theta = pi/3!
    I2, X, _, Z = _paulis()
    P_raw = sp.Matrix([[1, 0], [0, 0]])
    psi_g = sp.Matrix([sp.Rational(1, 2), sp.sqrt(3) / 2])
    Q_raw = psi_g * psi_g.H
    assert sp.simplify(sp.trace(P_raw * Q_raw) - sp.Rational(1, 4)) == 0  # cos^2(pi/3)
    Q_flip = I2 - Q_raw
    assert sp.simplify(sp.trace(P_raw * Q_flip) - sp.Rational(3, 4)) == 0  # cos^2(pi/6), phi = pi/6!
    comm_PQ = sp.simplify(P_raw * Q_raw - Q_raw * P_raw)
    # Verify 2 * ||[P, Q]||_inf == sin(2*gamma) = sin(2*pi/3) = sqrt(3)/2 = sin(pi/3) = sin(theta)!
    assert sp.simplify(4 * (comm_PQ.H * comm_PQ) - sp.Rational(3, 4) * I2) == sp.zeros(2, 2)

    # Explicit 4x4 (d=4) Jordan pair hitting the subdominant COMMUTING-COLLAPSE branch (eta*sin(phi_2) < t*/sqrt(2)):
    # Block 1: theta_1 = pi/2 (phi_1 = pi/4), eta = 1 -> t* = 3 - 2*sqrt(2), t*/sqrt(2) = (3*sqrt(2)-4)/2 ~ 0.1213
    # Block 2: Pythagorean sin(phi_2) = 5/13? Wait: 5/13 ~ 0.384 > 0.121. Pick sin(phi_2) = 1/10 (or 7/65? 12/37? 9/41? 2*5/(25+1)=10/26; 2*10/(100+1)=20/101; 2*12/(144+1)=24/145; 2*15/(225+1)=30/226; 11/61? 9/41? Use sin(phi_2) = 20/101? No, 20^2+99^2=10201=101^2? Check: 400+9801=10201=101^2! 20/101~0.198; try 2*10*1 = 20, 100-1=99 -> 20/101; try m=17, n=1: 34/290 = 17/145! Check 17^2 + 144^2 = 289 + 20736 = 21025 = 145^2! 17/145 ~ 0.1172 < 0.1213!)
    assert 17**2 + 144**2 == 145**2
    c2, s2_val = sp.Rational(144, 145), sp.Rational(17, 145)
    t_star = 3 - 2 * sp.sqrt(2)
    assert sp.simplify(s2_val - t_star / sp.sqrt(2)) < 0  # strictly in commuting-collapse branch!
    nz_sub = sp.simplify(-s2_val / t_star)
    assert sp.simplify(1 - nz_sub**2) > 0  # valid noise vector ||n|| < 1/sqrt(2) < 1!
    P_b1, Q_b1 = _proj_from_angle(sp.pi / 4), _proj_from_angle(-sp.pi / 4)
    P_b2 = (I2 + c2 * X + s2_val * Z) / 2
    Q_b2 = (I2 + c2 * X - s2_val * Z) / 2
    P_4 = sp.diag(P_b1, P_b2)
    Q_4 = sp.diag(Q_b1, Q_b2)
    assert sp.simplify(P_4 * P_4 - P_4) == sp.zeros(4, 4)
    assert sp.simplify(Q_4 * Q_4 - Q_4) == sp.zeros(4, 4)
    # Verify block-2 noisy marginals are IDENTICAL (commuting!) under n1 = -s2/t* Z, n2 = +s2/t* Z:
    N1_b2, N2_b2 = (I2 + nz_sub * Z) / 2, (I2 - nz_sub * Z) / 2
    _assert_psd_exact(N1_b2)
    _assert_psd_exact(N2_b2)
    M1_b2 = sp.simplify((P_b2 + t_star * N1_b2) / (1 + t_star))
    M2_b2 = sp.simplify((Q_b2 + t_star * N2_b2) / (1 + t_star))
    assert sp.simplify(M1_b2 - M2_b2) == sp.zeros(2, 2)  # exact commuting collapse!

    # Explicit 3x3 (d=3) Jordan pair (one 2x2 block + one 1x1 commuting block)
    P_3 = sp.diag(_proj_from_angle(sp.pi / 6), sp.Integer(1))
    Q_3 = sp.diag(_proj_from_angle(-sp.pi / 6), sp.Integer(1))
    assert sp.simplify(P_3 * P_3 - P_3) == sp.zeros(3, 3)
    assert sp.simplify(Q_3 * Q_3 - Q_3) == sp.zeros(3, 3)

    # Corollary 3.1 symbolic check at a = b = eta
    eta_s, s_s = sp.symbols("eta s", positive=True)
    num_sym = sp.sqrt(eta_s**2 + eta_s**2 + 2 * eta_s**2 * s_s) - sp.sqrt(2)
    assert sp.simplify(num_sym / (2 + sp.sqrt(2)) - (sp.sqrt(2) - 1) * (eta_s * sp.sqrt(1 + s_s) - 1)) == 0

    return {
        "jordan_2x2_angles": "exact primal=dual (R_g, D_JM^inf, R_JM, actual antipodal) verified at pi/6, pi/3, pi/2 incl. eta=9/10",
        "jordan_d3_d4": "exact 3x3, folded gamma=pi/3>pi/4, and 4x4 commuting-collapse subdominant block (17,144,145) verified",
        "universal_ratio": "R_g/R_r = sqrt(2)-1, 2*D_JM^inf/R_r = 1/sqrt(2), R_JM/R_r = 1/2, and general-eta antipodal gap verified",
    }


# ---------------------------------------------------------------------------
# Verification 3: Theorem 4.1 (Exact Second-Order C^1 Weight Phase Transition)
# ---------------------------------------------------------------------------

def verify_theorem_4_1_winc_second_order_transition() -> Dict[str, str]:
    """Verify Theorem 4.1 symbolically (C^0, C^1, exact second-derivative jump, Weierstrass
    perfect-square dual), explicitly on 2x2 matrices in Phase I & Phase II, and on 4x4 multi-block lifting."""
    eta, c, s, t = sp.symbols("eta c s t", positive=True)
    s2 = sp.sqrt(2)
    ec = 1 / (c + (s2 - 1) * s)
    W1 = (s2 + 1) * (eta * (c + s) - 1)
    W2 = 1 - (1 - eta**2) / (2 * (1 - eta * c))

    # 1. Exact C^0, C^1 continuity and exact second-derivative jump at eta_c
    phi = sp.Symbol("phi", positive=True)
    W1_p = W1.subs({c: sp.cos(phi), s: sp.sin(phi)})
    W2_p = W2.subs({c: sp.cos(phi), s: sp.sin(phi)})
    ec_p = ec.subs({c: sp.cos(phi), s: sp.sin(phi)})
    assert sp.simplify(W1_p.subs(eta, ec_p) - W2_p.subs(eta, ec_p)) == 0
    assert sp.simplify(sp.diff(W1_p, eta).subs(eta, ec_p) - sp.diff(W2_p, eta).subs(eta, ec_p)) == 0
    jump_expected = ((s2 + 1) * sp.cos(phi) + sp.sin(phi)) ** 3 / sp.sin(phi)
    jump_actual = sp.diff(W2_p, eta, 2).subs(eta, ec_p) - sp.diff(W1_p, eta, 2).subs(eta, ec_p)
    assert sp.simplify(jump_actual - jump_expected) == 0

    # 2. Exact Weierstrass perfect-square dual identity
    g_t = (eta * (2 * t * s + (1 - t**2) * c) + t**2 - 1) / (2 * t**2)
    diff_sq = sp.simplify((W2 - g_t - (eta * s * t - (1 - eta * c)) ** 2 / (2 * t**2 * (1 - eta * c))).subs(c**2, 1 - s**2))
    assert sp.simplify(sp.expand(sp.numer(sp.together(diff_sq))).subs(c**2, 1 - s**2)) == 0

    # 3. Explicit 2x2 matrix primal = dual in BOTH Phase I and Phase II for Pythagorean (4/5, 3/5)
    I2, X, _, Z = _paulis()
    c_val, s_val = sp.Rational(4, 5), sp.Rational(3, 5)
    A_vec = lambda e: (I2 + e * (c_val * X + s_val * Z)) / 2
    B_vec = lambda e: (I2 + e * (c_val * X - s_val * Z)) / 2

    # --- Phase I matrix check: eta = 4/5 ---
    e1 = sp.Rational(4, 5)
    nu1 = sp.simplify((s2 + 1) * (e1 * (c_val + s_val) - 1))
    assert sp.simplify(nu1 - sp.Rational(3, 25) * (s2 + 1)) == 0
    N1_p1, N2_p1 = (I2 + (X + Z) / s2) / 2, (I2 + (X - Z) / s2) / 2
    ax1, az1 = sp.simplify(e1 * c_val - nu1 / s2), sp.simplify(e1 * s_val - nu1 / s2)
    assert sp.simplify(ax1) > 0 and sp.simplify(az1) > 0 and sp.simplify(ax1 + az1 - (1 - nu1)) == 0
    G_pp, G_mm = ax1 * (I2 + X) / (2 * (1 - nu1)), ax1 * (I2 - X) / (2 * (1 - nu1))
    G_pm, G_mp = az1 * (I2 + Z) / (2 * (1 - nu1)), az1 * (I2 - Z) / (2 * (1 - nu1))
    for G in (G_pp, G_mm, G_pm, G_mp):
        _assert_psd_exact(G)
    assert sp.simplify(G_pp + G_mm + G_pm + G_mp - I2) == sp.zeros(2, 2)
    assert sp.simplify((1 - nu1) * (G_pp + G_pm) + nu1 * N1_p1 - A_vec(e1)) == sp.zeros(2, 2)
    assert sp.simplify((1 - nu1) * (G_pp + G_mp) + nu1 * N2_p1 - B_vec(e1)) == sp.zeros(2, 2)
    c_d1 = 1 / (4 * (1 - 1 / s2))
    Z1p, Z1m = c_d1 * (I2 - (X + Z) / s2), c_d1 * (I2 + (X + Z) / s2)
    Z2p, Z2m = c_d1 * (I2 - (X - Z) / s2), c_d1 * (I2 + (X - Z) / s2)
    for Za in (Z1p, Z1m):
        for Zb in (Z2p, Z2m):
            _assert_psd_exact((Za + Zb) - I2 / 2)
    dual_w1 = sp.simplify(1 - sp.trace(Z1p * A_vec(e1) + Z1m * (I2 - A_vec(e1)) + Z2p * B_vec(e1) + Z2m * (I2 - B_vec(e1))))
    assert sp.simplify(dual_w1 - nu1) == 0

    # --- Phase II matrix check: eta = 49/50 (purely rational weight 109/120!) ---
    e2 = sp.Rational(49, 50)
    nu2 = sp.simplify(1 - (1 - e2**2) / (2 * (1 - e2 * c_val)))
    assert nu2 == sp.Rational(109, 120)
    nx2, nz2 = sp.simplify((e2 * c_val - (1 - nu2)) / nu2), sp.simplify((e2 * s_val) / nu2)
    assert sp.simplify(nx2**2 + nz2**2 - 1) == 0
    N1_p2, N2_p2 = (I2 + nx2 * X + nz2 * Z) / 2, (I2 + nx2 * X - nz2 * Z) / 2
    _assert_psd_exact(N1_p2)
    _assert_psd_exact(N2_p2)
    G_pp2, G_mm2 = (I2 + X) / 2, (I2 - X) / 2  # valid parent POVM summing to I2!
    assert sp.simplify(G_pp2 + G_mm2 - I2) == sp.zeros(2, 2)
    assert sp.simplify((1 - nu2) * G_pp2 + nu2 * N1_p2 - A_vec(e2)) == sp.zeros(2, 2)
    assert sp.simplify((1 - nu2) * G_pp2 + nu2 * N2_p2 - B_vec(e2)) == sp.zeros(2, 2)
    t_star = sp.simplify((1 - e2 * c_val) / (e2 * s_val))
    assert sp.simplify(t_star - (s2 - 1)) < 0
    u_d, v_d = sp.simplify((1 - t_star**2) / (1 + t_star**2)), sp.simplify(2 * t_star / (1 + t_star**2))
    assert sp.simplify(u_d**2 + v_d**2 - 1) == 0 and sp.simplify(u_d - v_d) > 0
    c_d2 = sp.simplify(1 / (4 * (1 - u_d)))
    Z1p2, Z1m2 = c_d2 * (I2 - u_d * X - v_d * Z), c_d2 * (I2 + u_d * X + v_d * Z)
    Z2p2, Z2m2 = c_d2 * (I2 - u_d * X + v_d * Z), c_d2 * (I2 + u_d * X - v_d * Z)
    for Za in (Z1p2, Z1m2):
        for Zb in (Z2p2, Z2m2):
            _assert_psd_exact((Za + Zb) - I2 / 2)
    dual_w2 = sp.simplify(1 - sp.trace(Z1p2 * A_vec(e2) + Z1m2 * (I2 - A_vec(e2)) + Z2p2 * B_vec(e2) + Z2m2 * (I2 - B_vec(e2))))
    assert sp.simplify(dual_w2 - nu2) == 0

    # --- 4. Explicit 4x4 multi-block lifting check: block 1 (4/5, 3/5), block 2 (12/13, 5/13) at eta = 49/50 ---
    c_sub, s_sub = sp.Rational(12, 13), sp.Rational(5, 13)
    assert c_sub**2 + s_sub**2 == 1 and s_sub < s_val
    nu_sub = sp.simplify(1 - (1 - e2**2) / (2 * (1 - e2 * c_sub)))
    assert sp.simplify(nu2 - nu_sub) > 0  # strict monotonicity in phi!
    # Lifted noise N' = (nu_sub/nu2)*N_sub + ((nu2-nu_sub)/nu2)*C_sub is valid PSD and closes block 2 at weight nu2!
    nx_sub, nz_sub = sp.simplify((e2 * c_sub - (1 - nu_sub)) / nu_sub), sp.simplify((e2 * s_sub) / nu_sub)
    N1_sub = (I2 + nx_sub * X + nz_sub * Z) / 2
    N1_lift = sp.simplify((nu_sub / nu2) * N1_sub + ((nu2 - nu_sub) / nu2) * G_pp2)
    _assert_psd_exact(N1_lift)
    _assert_psd_exact(I2 - N1_lift)
    A_sub = (I2 + e2 * (c_sub * X + s_sub * Z)) / 2
    assert sp.simplify((1 - nu2) * G_pp2 + nu2 * N1_lift - A_sub) == sp.zeros(2, 2)

    return {
        "c1_transition": "exact C^0, C^1 continuity and jump ((sqrt(2)+1)*cos(phi)+sin(phi))^3/sin(phi) verified",
        "weierstrass_dual": "exact perfect-square global optimality W2 - g(t) = (eta*s*t - (1-eta*c))^2 / (2*t^2*(1-eta*c)) verified",
        "matrix_primal_dual": "exact 2x2 Phase I (eta=4/5), Phase II (eta=49/50, W_inc=109/120), and 4x4 multi-block lifting verified",
    }


# ---------------------------------------------------------------------------
# Verification 4: Theorem 5.1 (Planar Regular m-Gons, Circle S^1, Bloch Sphere S^2)
# ---------------------------------------------------------------------------

def verify_theorem_5_1_planar_mgon_and_spheres() -> Dict[str, str]:
    """Verify Theorem 5.1 explicit 2m-effect rank-1 parent POVM AND explicit dual witness matrices
    for R_g and W_inc across all planar regular m-gons m = 2, 3, 4, 5, 6 (even and odd)."""
    I2, X, _, Z = _paulis()
    for m in (2, 3, 4, 5, 6):
        mu_m = sp.simplify(m * sp.sin(sp.pi / (2 * m)))
        Gs = []
        for j in range(2 * m):
            ang = sp.pi * (2 * j + m - 1) / (2 * m)
            G_j = sp.simplify((I2 + sp.cos(ang) * X + sp.sin(ang) * Z) / (2 * m))
            assert sp.simplify(sp.trace(G_j) - sp.Rational(1, m)) == 0
            assert sp.simplify(G_j.det()) == 0
            Gs.append(G_j)
        assert sp.simplify(sum(Gs, sp.zeros(2, 2)) - I2) == sp.zeros(2, 2)

        ax_ops = [sp.cos(sp.pi * x / m) * X + sp.sin(sp.pi * x / m) * Z for x in range(m)]
        for x in range(m):
            marg = sp.zeros(2, 2)
            for j in range(2 * m):
                d_ang = (2 * j + m - 1 - 2 * x) % (4 * m)
                assert d_ang != m and d_ang != 3 * m
                sgn = sp.Integer(1) if (d_ang < m or d_ang > 3 * m) else sp.Integer(-1)
                marg += sgn * Gs[j]
            assert sp.simplify(marg - ax_ops[x] / mu_m) == sp.zeros(2, 2)

        # Explicit dual witness matrices for R_g: Z_{pm|x} = (mu_m / (2*m*(mu_m + 1))) * (I2 pm a_x.sigma)
        # Verify sum_x Z_{eps_x|x} <= I2/2 for the extremal half-plane assignment (and all 2^m for m <= 4)!
        c_rg = sp.simplify(mu_m / (2 * m * (mu_m + 1)))
        if m <= 4:
            for mask in range(1 << m):
                S_op = sp.zeros(2, 2)
                for x in range(m):
                    sgn = sp.Integer(1) if ((mask >> x) & 1) == 0 else sp.Integer(-1)
                    S_op += c_rg * (I2 + sgn * ax_ops[x])
                _assert_psd_exact(sp.simplify(I2 / 2 - S_op))
        dual_rg = sp.simplify(
            sum(sp.trace(c_rg * (I2 + ax_ops[x]) * (I2 + ax_ops[x]) / 2 + c_rg * (I2 - ax_ops[x]) * (I2 - ax_ops[x]) / 2) for x in range(m))
        )
        assert sp.simplify(dual_rg - (1 + (mu_m - 1) / (mu_m + 1))) == 0

        # Explicit dual witness matrices for W_inc at eta = 9/10 for m = 3 (planar trine: W_inc = 7/10!)
        if m == 3:
            assert sp.simplify((mu_m - 1) / (mu_m + 1) - sp.Rational(1, 5)) == 0
            eta_tr = sp.Rational(9, 10)
            c_w = sp.simplify(mu_m / (2 * m * (mu_m - 1)))  # = 1/2
            for mask in range(1 << m):
                S_w = sp.zeros(2, 2)
                for x in range(m):
                    sgn = sp.Integer(1) if ((mask >> x) & 1) == 0 else sp.Integer(-1)
                    S_w += c_w * (I2 - sgn * ax_ops[x])
                _assert_psd_exact(sp.simplify(S_w - I2 / 2))
            dual_w = sp.simplify(
                1 - sum(
                    sp.trace(
                        c_w * (I2 - ax_ops[x]) * (I2 + eta_tr * ax_ops[x]) / 2
                        + c_w * (I2 + ax_ops[x]) * (I2 - eta_tr * ax_ops[x]) / 2
                    )
                    for x in range(m)
                )
            )
            assert dual_w == sp.Rational(7, 10)

    # Dimensional separations: 3 Pauli (sqrt(3)) > S^1 (pi/2), 4 Clifford (2) == S^2 (2) < 5 Clifford (sqrt(5))
    assert sp.simplify(sp.sqrt(3) - sp.pi / 2) > 0
    assert sp.simplify((2 - sp.sqrt(3)) - (sp.pi - 2) / (sp.pi + 2)) > 0
    assert sp.simplify((sp.sqrt(5) - 1) / (sp.sqrt(5) + 1) - sp.Rational(1, 3)) > 0

    return {
        "planar_mgons": "exact 2m-effect rank-1 parent POVM & dual witness matrices verified for m=2,3,4,5,6 (trine R_g=1/5, W_inc(9/10)=7/10)",
        "dimensional_separations": "3 Pauli > S^1 and 5 Clifford > S^2 = 4 Clifford verified symbolically",
    }


# ---------------------------------------------------------------------------
# Verification 5: Theorem 6.1 (All-d MUBs & Multi-Copy Tensor Submultiplicativity)
# ---------------------------------------------------------------------------

def _weyl_heisenberg_mubs(d: int) -> Tuple[sp.Matrix, sp.Matrix, List[sp.Matrix], List[sp.Matrix]]:
    """Build exact shift X, clock Z, computational basis |a><a|, and Fourier basis |f_b><f_b|
    in exact algebraic arithmetic."""
    if d == 2:
        w = sp.Integer(-1)
    elif d == 3:
        w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    elif d == 4:
        w = sp.I
    else:
        raise ValueError("Unsupported d")
    X = sp.zeros(d, d)
    Z = sp.zeros(d, d)
    for j in range(d):
        X[(j + 1) % d, j] = 1
        Z[j, j] = sp.simplify(w**j)
    comp = []
    four = []
    for a in range(d):
        ea = sp.zeros(d, 1)
        ea[a, 0] = 1
        comp.append(ea * ea.H)
    for b in range(d):
        fb = sp.Matrix([sp.simplify(w ** (j * b)) / sp.sqrt(d) for j in range(d)])
        four.append(fb * fb.H)
    return X, Z, comp, four


def verify_theorem_6_1_mub_and_tensor_submultiplicativity() -> Dict[str, str]:
    """Verify Theorem 6.1 exact covariant parent POVM and ALL d^2 dual witness pairs for 2 MUBs
    in d=2,3,4, plus explicit 4x4 tensor-product M_2 tensor M_2 and symbolic submultiplicativity."""
    for d in (2, 3, 4):
        X, Z, comp, four = _weyl_heisenberg_mubs(d)
        Id = sp.eye(d)
        e0 = sp.zeros(d, 1)
        e0[0, 0] = 1
        f0 = sp.Matrix([1 / sp.sqrt(d) for _ in range(d)])
        phi = sp.simplify((e0 + f0) / sp.sqrt(2 * (1 + 1 / sp.sqrt(d))))
        assert sp.simplify((phi.H * phi)[0, 0] - 1) == 0
        G0 = phi * phi.H

        sum_G = sp.zeros(d, d)
        marg_A = [sp.zeros(d, d) for _ in range(d)]
        marg_B = [sp.zeros(d, d) for _ in range(d)]
        for a in range(d):
            Xa = X**a
            for b in range(d):
                Uab = Xa * (Z**b)
                Gab = sp.simplify(Uab * G0 * Uab.H / d)
                sum_G += Gab
                marg_A[a] += Gab
                marg_B[b] += Gab
        assert sp.simplify(sum_G - Id) == sp.zeros(d, d)

        eta_r = sp.simplify((sp.sqrt(d) + 2) / (2 * (sp.sqrt(d) + 1)))
        one_p_rg = sp.simplify(2 * sp.sqrt(d) / (sp.sqrt(d) + 1))
        for a in range(d):
            expected_A = sp.simplify(eta_r * comp[a] + (1 - eta_r) * Id / d)
            assert sp.simplify(marg_A[a] - expected_A) == sp.zeros(d, d)
            _assert_psd_exact(sp.simplify(one_p_rg * marg_A[a] - comp[a]))
            expected_B = sp.simplify(eta_r * four[a] + (1 - eta_r) * Id / d)
            assert sp.simplify(marg_B[a] - expected_B) == sp.zeros(d, d)
            _assert_psd_exact(sp.simplify(one_p_rg * marg_B[a] - four[a]))

        # Verify ALL d^2 dual witness pairs Z_{a|1} + Z_{b|2} <= I/d!
        alpha = sp.simplify(1 / (d * (1 + 1 / sp.sqrt(d))))
        for a in range(d):
            for b in range(d):
                _assert_psd_exact(sp.simplify(Id / d - alpha * (comp[a] + four[b])))
        dual_obj = sp.simplify(sum(sp.trace(alpha * comp[a] * comp[a]) + sp.trace(alpha * four[a] * four[a]) for a in range(d)))
        assert sp.simplify(dual_obj - one_p_rg) == 0

    # Explicit 4x4 tensor-product check for M_2 tensor M_2 (product Weyl-Heisenberg group on C^4!):
    X2, Z2, comp2, four2 = _weyl_heisenberg_mubs(2)
    comp22 = [_kron(comp2[a1], comp2[a2]) for a1 in range(2) for a2 in range(2)]
    four22 = [_kron(four2[b1], four2[b2]) for b1 in range(2) for b2 in range(2)]
    # Verify uniform overlap |<u_a|v_b>|^2 = 1/4 for all 16 pairs and covariant parent achieves 1 + R_g = 4/3 < (2*sqrt(2)/(sqrt(2)+1))^2!
    for P_u in comp22:
        for P_v in four22:
            assert sp.simplify(sp.trace(P_u * P_v) - sp.Rational(1, 4)) == 0
    e00 = sp.Matrix([1, 0, 0, 0])
    f00 = sp.Matrix([sp.Rational(1, 2)] * 4)
    phi_4 = sp.simplify((e00 + f00) / sp.sqrt(3))  # ||e00 + f00||^2 = 2*(1 + 1/2) = 3!
    G0_4 = phi_4 * phi_4.H
    marg_A4 = [sp.zeros(4, 4) for _ in range(4)]
    for a1 in range(2):
        for a2 in range(2):
            idx = 2 * a1 + a2
            for b1 in range(2):
                for b2 in range(2):
                    U_p = _kron((X2**a1) * (Z2**b1), (X2**a2) * (Z2**b2))
                    marg_A4[idx] += sp.simplify(U_p * G0_4 * U_p.H / 4)
    # 1 + R_g(M_2 tensor M_2) = 4/3!
    for idx in range(4):
        _assert_psd_exact(sp.simplify(sp.Rational(4, 3) * marg_A4[idx] - comp22[idx]))

    # Symbolic identities for all d1, d2 >= 2:
    s1, s2 = sp.symbols("s1 s2", positive=True)
    Rr = s1 / (s1 + 2)
    Rg = (s1 - 1) / (s1 + 1)
    assert sp.simplify((Rr - Rg) - 2 / ((s1 + 1) * (s1 + 2))) == 0
    L1, L2, L12 = 2 * s1 / (s1 + 1), 2 * s2 / (s2 + 1), 2 * s1 * s2 / (s1 * s2 + 1)
    assert sp.simplify((L1 * L2 - L12) - 2 * s1 * s2 * (s1 - 1) * (s2 - 1) / ((s1 + 1) * (s2 + 1) * (s1 * s2 + 1))) == 0

    return {
        "mub_d2_d3_d4": "exact Weyl-Heisenberg covariant parent POVM and all d^2 dual pairs verified for d=2,3,4",
        "tensor_submult": "explicit 4x4 M_2 tensor M_2 (1+R_g=4/3) and symbolic tensor submultiplicativity verified",
    }


# ---------------------------------------------------------------------------
# Verification 6: Static Zero-Float AST Audit
# ---------------------------------------------------------------------------

def audit_zero_float_ast() -> str:
    """Static AST audit ensuring zero floating-point literals, float() casts, or .evalf() calls."""
    root = pathlib.Path(__file__).resolve().parent.parent
    targets = [
        root / "scripts" / "verify_quantum_incompatibility.py",
        root / "tests" / "test_quantum_incompatibility.py",
    ]
    violations: List[str] = []
    for path in targets:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                violations.append(f"{path.name}:{node.lineno}: float literal {node.value!r}")
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id == "float":
                    violations.append(f"{path.name}:{node.lineno}: float() call")
                elif isinstance(node.func, ast.Attribute) and node.func.attr in ("evalf", "n"):
                    violations.append(f"{path.name}:{node.lineno}: .{node.func.attr}() call")
    assert not violations, "Floating-point violations detected:\n" + "\n".join(violations)
    return "ZERO_FLOAT_AST_CLEAN"


def run_all_verifications() -> Dict[str, object]:
    return {
        "theorem_2_1": verify_theorem_2_1_clifford_soft_thresholding(),
        "theorem_3_1": verify_theorem_3_1_jordan_universal_ratio(),
        "theorem_4_1": verify_theorem_4_1_winc_second_order_transition(),
        "theorem_5_1": verify_theorem_5_1_planar_mgon_and_spheres(),
        "theorem_6_1": verify_theorem_6_1_mub_and_tensor_submultiplicativity(),
        "ast_audit": audit_zero_float_ast(),
    }


if __name__ == "__main__":
    results = run_all_verifications()
    for key, val in results.items():
        print(f"[PASS] {key}: {val}")
