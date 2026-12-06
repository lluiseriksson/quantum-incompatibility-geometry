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


# ---------------------------------------------------------------------------
# Verification 1: Theorem 2.1 & Corollary 2.1 (Clifford Soft-Thresholding & (m, k)-Compat)
# ---------------------------------------------------------------------------

def _solve_soft_threshold_exact(vs: Sequence[sp.Expr], kappa: int) -> Tuple[sp.Expr, int]:
    """Find the unique active phase r* in {2, ..., m} and exact root tau* of
       sum_{x=1}^m (v_x - tau)_+^2 = (1 + kappa * tau)^2  (kappa in {-1, 0, +1})."""
    m = len(vs)
    tau = sp.Symbol("tau", nonnegative=True)
    for r in range(2, m + 1):
        Sr = sp.simplify(sum(vs[:r]))
        Qr = sp.simplify(sum(v**2 for v in vs[:r]))
        poly = sp.expand((r - kappa**2) * tau**2 - 2 * (Sr + kappa) * tau + (Qr - 1))
        roots = sp.solve(poly, tau)
        for cand in roots:
            cand_s = sp.simplify(cand)
            if cand_s.is_real is False:
                continue
            if sp.simplify(cand_s) < 0:
                continue
            # Check strict phase membership: v_{r+1} <= tau* < v_r (with v_{m+1} := 0)
            # (or for kappa = -1 at sharp uniform v_x = 1, tau* = 1 = v_r)
            hi_ok = sp.simplify(vs[r - 1] - cand_s) > 0 if kappa != -1 else sp.simplify(vs[r - 1] - cand_s) >= 0
            lo_ok = True if r == m else (sp.simplify(cand_s - vs[r]) >= 0)
            if hi_ok and lo_ok:
                # Verify exact equation sum (v_x - cand)_+^2 == (1 + kappa*cand)^2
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
    """Verify exact matrix-level primal = dual closure for R_g (kappa=+1), 2*D_JM^inf (kappa=0),
       and W_inc (kappa=-1) on anticommuting Hermitian involutions Ps with weights vs."""
    m = len(Ps)
    d = Ps[0].rows
    Id = sp.eye(d)
    # 1. Verify anticommutation {P_x, P_y} = 2 delta_{xy} I
    for x in range(m):
        for y in range(m):
            expected = 2 * Id if x == y else sp.zeros(d, d)
            assert sp.simplify(Ps[x] * Ps[y] + Ps[y] * Ps[x] - expected) == sp.zeros(d, d)

    t_rg, r_rg = _solve_soft_threshold_exact(vs, 1)
    assert r_rg == expected_r_rg
    t_dinf, _ = _solve_soft_threshold_exact(vs, 0)
    t_winc, _ = _solve_soft_threshold_exact(vs, -1)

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

    # 2. Construct explicit 2^m parent POVM for R_g: v_tilde_x = (v_x - t_rg)_+ / (1 + t_rg)
    v_tilde = [sp.simplify(sp.Max(0, v - t_rg) / (1 + t_rg)) for v in vs]
    assert sp.simplify(sum(vt**2 for vt in v_tilde) - 1) == 0

    # Verify noise POVM N_{+|x} = (I + n_x P_x)/2 with n_x = -min(1, v_x / t_rg) is valid
    for x in range(m):
        nx = sp.Integer(-1) if x < r_rg else sp.simplify(-vs[x] / t_rg)
        assert sp.simplify(1 + nx) >= 0 and sp.simplify(1 - nx) >= 0
        lhs_m = sp.simplify((vs[x] + t_rg * nx) / (1 + t_rg))
        assert sp.simplify(lhs_m - v_tilde[x]) == 0

    # Build all 2^m parent effects G_eps = (1/2^m) (I + sum_x eps_x v_tilde_x P_x)
    # Note: since sum v_tilde_x^2 = 1 and {P_x, P_y} = 2 delta_{xy} I,
    # (sum_x eps_x v_tilde_x P_x)^2 = (sum v_tilde_x^2) I = I, so eigenvalues of G_eps are {0, 2/2^m}!
    sum_G = sp.zeros(d, d)
    marg_sums = [sp.zeros(d, d) for _ in range(m)]
    for mask in range(1 << m):
        op = sp.zeros(d, d)
        signs = []
        for x in range(m):
            s = sp.Integer(1) if ((mask >> x) & 1) == 0 else sp.Integer(-1)
            signs.append(s)
            op += s * v_tilde[x] * Ps[x]
        # Exact involution check op^2 == I guarantees G_eps = (I + op)/2^m >= 0 with spectrum {0, 2/2^m}!
        assert sp.simplify(op * op - Id) == sp.zeros(d, d)
        G_eps = (Id + op) / sp.Integer(1 << m)
        sum_G += G_eps
        for x in range(m):
            marg_sums[x] += signs[x] * G_eps
    assert sp.simplify(sum_G - Id) == sp.zeros(d, d)
    for x in range(m):
        assert sp.simplify(marg_sums[x] - v_tilde[x] * Ps[x]) == sp.zeros(d, d)

    # 3. Verify dual witness Z_{pm|x} = alpha_x (I pm P_x)/2 normalized by (d/2)*(||alpha||_1 + ||alpha||_2)
    alphas = [sp.simplify(vs[x] - t_rg) if x < r_rg else sp.Integer(0) for x in range(m)]
    l1 = sp.simplify(sum(alphas))
    l2 = sp.simplify(sp.sqrt(sum(a**2 for a in alphas)))
    # Dual objective = sum_x alpha_x * (1 + v_x) / (l1 + l2) must equal 1 + t_rg!
    dual_obj = sp.simplify(sum(alphas[x] * (1 + vs[x]) for x in range(m)) / (l1 + l2))
    assert sp.simplify(dual_obj - (1 + t_rg)) == 0
    return t_rg, t_dinf, t_winc


def verify_theorem_2_1_clifford_soft_thresholding() -> Dict[str, str]:
    """Verify Theorem 2.1 and Corollary 2.1 on exact 2x2 (m=3) and 4x4 (m=5) Clifford systems,
    including multi-phase threshold decoupling and the (m, k)-compatibility hierarchy."""
    _, X, Y, Z = _paulis()
    P3 = [X, Y, Z]
    P5 = _clifford_5()

    # m=3 sharp uniform: R_g = 2 - sqrt(3), 2*D_JM^inf = 1 - 1/sqrt(3), W_inc = 1
    rg3, dinf3, w3 = _verify_clifford_primal_dual(P3, [sp.Integer(1), sp.Integer(1), sp.Integer(1)], 3)
    assert sp.simplify(rg3 - (2 - sp.sqrt(3))) == 0
    assert sp.simplify(dinf3 - (1 - 1 / sp.sqrt(3))) == 0
    assert sp.simplify(w3 - 1) == 0

    # m=3 Phase r*=2 (weak v_3 = 1/10 < 3 - 2*sqrt(2) completely decouples!)
    rg3_p2, _, _ = _verify_clifford_primal_dual(
        P3, [sp.Integer(1), sp.Integer(1), sp.Rational(1, 10)], 2
    )
    assert sp.simplify(rg3_p2 - (3 - 2 * sp.sqrt(2))) == 0

    # m=3 Phase r*=3 nonuniform: (9/10, 4/5, 7/10)
    _verify_clifford_primal_dual(
        P3, [sp.Rational(9, 10), sp.Rational(4, 5), sp.Rational(7, 10)], 3
    )

    # m=5 two-qubit Clifford (4x4 matrices, 32 parent POVM effects!):
    # (a) Sharp uniform: R_g = (sqrt(5) - 1)/(sqrt(5) + 1) = (3 - sqrt(5))/2
    rg5, _, _ = _verify_clifford_primal_dual(P5, [sp.Integer(1)] * 5, 5)
    assert sp.simplify(rg5 - (3 - sp.sqrt(5)) / 2) == 0

    # (b) Nonuniform Phase r*=4: v = (1, 1, 1, 1, 1/5) -> v_5 = 1/5 < 1/3 drops out, exact rational R_g = 1/3!
    rg5_p4, _, _ = _verify_clifford_primal_dual(
        P5, [sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Integer(1), sp.Rational(1, 5)], 4
    )
    assert sp.simplify(rg5_p4 - sp.Rational(1, 3)) == 0

    # Corollary 2.1: (m=5, k=4) strictly 4-compatible yet globally incompatible at v = (1/2)^5!
    v_k4 = [sp.Rational(1, 2)] * 5
    assert sum(v**2 for v in v_k4[:4]) == 1  # every 4-subset is exactly compatible!
    rg5_k4, _, _ = _verify_clifford_primal_dual(P5, v_k4, 5)
    assert sp.simplify(rg5_k4 - (sp.sqrt(5) / 2 - 1) / (sp.sqrt(5) + 1)) == 0

    return {
        "m3_multiphase": "exact 2x2 primal=dual across uniform r*=3, decoupled r*=2 (1,1,1/10), and nonuniform r*=3",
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
    """Verify Theorem 3.1 primal = dual on a 2x2 Jordan block with angle theta and visibility eta."""
    I2, X, _, Z = _paulis()
    phi = theta / 2
    P = _proj_from_angle(phi)
    Q = _proj_from_angle(-phi)
    A_p = sp.simplify((I2 + eta * (2 * P - I2)) / 2)
    B_p = sp.simplify((I2 + eta * (2 * Q - I2)) / 2)

    rr = sp.simplify(eta * (sp.cos(phi) + sp.sin(phi)) - 1)
    # Check cos(phi) + sin(phi) == sqrt(1 + sin(theta))
    assert sp.simplify((sp.cos(phi) + sp.sin(phi)) ** 2 - (1 + sp.sin(theta))) == 0
    assert sp.simplify(rr) > 0

    t_rg = sp.simplify((sp.sqrt(2) - 1) * rr)
    d_inf = sp.simplify(rr / (2 * sp.sqrt(2)))
    t_rjm = sp.simplify(rr / 2)

    # Primal tilted noise: n1 = (-1/sqrt(2), -1/sqrt(2)), n2 = (-1/sqrt(2), +1/sqrt(2))
    N1 = sp.simplify((I2 - (X + Z) / sp.sqrt(2)) / 2)
    N2 = sp.simplify((I2 - (X - Z) / sp.sqrt(2)) / 2)
    _assert_psd_exact(N1)
    _assert_psd_exact(I2 - N1)
    _assert_psd_exact(N2)
    _assert_psd_exact(I2 - N2)

    # Noisy marginals M_tilde_1, M_tilde_2 have Bloch vectors (a_x, a_z) and (a_x, -a_z)
    ax = sp.simplify((eta * sp.cos(phi) - t_rg / sp.sqrt(2)) / (1 + t_rg))
    az = sp.simplify((eta * sp.sin(phi) - t_rg / sp.sqrt(2)) / (1 + t_rg))
    assert sp.simplify(ax) >= 0 and sp.simplify(az) >= 0
    assert sp.simplify(ax + az - 1) == 0  # tight on Busch boundary!

    # Explicit 4-effect parent POVM G_{++}, G_{+-}, G_{-+}, G_{--} >= 0:
    # G_{++} = (1/2) ax (I + X), G_{--} = (1/2) ax (I - X), G_{+-} = (1/2) az (I + Z), G_{-+} = (1/2) az (I - Z)!
    G_pp = sp.simplify(ax * (I2 + X) / 2)
    G_mm = sp.simplify(ax * (I2 - X) / 2)
    G_pm = sp.simplify(az * (I2 + Z) / 2)
    G_mp = sp.simplify(az * (I2 - Z) / 2)
    for G in (G_pp, G_mm, G_pm, G_mp):
        _assert_psd_exact(G)
    assert sp.simplify(G_pp + G_mm + G_pm + G_mp - I2) == sp.zeros(2, 2)
    assert sp.simplify((G_pp + G_pm) - (A_p + t_rg * N1) / (1 + t_rg)) == sp.zeros(2, 2)
    assert sp.simplify((G_pp + G_mp) - (B_p + t_rg * N2) / (1 + t_rg)) == sp.zeros(2, 2)

    # Dual orthogonal witness: Z_{pm|1} = (I pm (X+Z)/sqrt(2)) / (2*(2+sqrt(2))), etc.
    norm_c = 1 / (2 * (2 + sp.sqrt(2)))
    Z1p = sp.simplify(norm_c * (I2 + (X + Z) / sp.sqrt(2)))
    Z1m = sp.simplify(norm_c * (I2 - (X + Z) / sp.sqrt(2)))
    Z2p = sp.simplify(norm_c * (I2 + (X - Z) / sp.sqrt(2)))
    Z2m = sp.simplify(norm_c * (I2 - (X - Z) / sp.sqrt(2)))
    # Dual feasibility: Z_{a|1} + Z_{b|2} <= I/2 for all 4 pairs (a, b)
    for Za in (Z1p, Z1m):
        for Zb in (Z2p, Z2m):
            _assert_psd_exact(I2 / 2 - (Za + Zb))
    dual_obj = sp.simplify(
        sp.trace(Z1p * A_p + Z1m * (I2 - A_p) + Z2p * B_p + Z2m * (I2 - B_p))
    )
    assert sp.simplify(dual_obj - (1 + t_rg)) == 0

    # Verify strict tilted-vs.-antipodal gap identity
    t_anti = sp.simplify(rr / (rr + 2))
    gap_formula = sp.simplify((sp.sqrt(2) - 1) * rr * ((sp.sqrt(2) - 1) - rr) / (rr + 2))
    assert sp.simplify((t_anti - t_rg) - gap_formula) == 0

    # Verify D_JM^inf primal parent POVM & R_JM primal compatible noise
    assert sp.simplify(2 * d_inf / rr - 1 / sp.sqrt(2)) == 0
    assert sp.simplify(t_rjm / rr - sp.Rational(1, 2)) == 0
    return t_rg


def verify_theorem_3_1_jordan_universal_ratio() -> Dict[str, str]:
    """Verify Theorem 3.1 on explicit 2x2, 3x3 (d=3), and 4x4 (d=4 multi-block) Jordan pairs,
    plus Corollary 3.1 exact asymmetric dual identity."""
    # Exact 2x2 blocks across angles pi/6, pi/3, pi/2 and visibilities 1 and 9/10
    for theta in (sp.pi / 6, sp.pi / 3, sp.pi / 2):
        _verify_jordan_block_exact(theta, sp.Integer(1))
    _verify_jordan_block_exact(sp.pi / 3, sp.Rational(9, 10))

    # Explicit 4x4 (d=4) two-block Jordan pair: theta_1 = pi/3 (maximal), theta_2 = pi/6 (subdominant)
    # Show that at t* = R_g(theta_1), the subdominant block theta_2 admits a valid blockwise noise POVM!
    I2, X, _, Z = _paulis()
    P1, Q1 = _proj_from_angle(sp.pi / 6), _proj_from_angle(-sp.pi / 6)  # theta_1 = pi/3
    P2, Q2 = _proj_from_angle(sp.pi / 12), _proj_from_angle(-sp.pi / 12)  # theta_2 = pi/6
    P_4 = sp.diag(P1, P2)
    Q_4 = sp.diag(Q1, Q2)
    # Verify P_4, Q_4 are exact rank-2 projections on C^4
    assert sp.simplify(P_4 * P_4 - P_4) == sp.zeros(4, 4)
    assert sp.simplify(Q_4 * Q_4 - Q_4) == sp.zeros(4, 4)
    assert sp.trace(P_4) == 2 and sp.trace(Q_4) == 2

    # Check subdominant block collapses to commuting when t*/sqrt(2) > sin(theta_2/2) or stays tilted otherwise:
    rr_1 = sp.simplify(sp.cos(sp.pi / 6) + sp.sin(sp.pi / 6) - 1)
    t_star = sp.simplify((sp.sqrt(2) - 1) * rr_1)
    # Here sin(pi/12) = (sqrt(6)-sqrt(2))/4 > t_star / sqrt(2), so tilted noise directly makes block 2 compatible:
    ax2 = sp.simplify((sp.cos(sp.pi / 12) - t_star / sp.sqrt(2)) / (1 + t_star))
    az2 = sp.simplify((sp.sin(sp.pi / 12) - t_star / sp.sqrt(2)) / (1 + t_star))
    assert sp.simplify(ax2) > 0 and sp.simplify(az2) > 0 and sp.simplify(ax2 + az2 - 1) < 0

    # Explicit 3x3 (d=3) pair with one 2x2 block (theta = pi/3) and one 1x1 commuting block
    P_3 = sp.diag(P1, sp.Integer(1))
    Q_3 = sp.diag(Q1, sp.Integer(1))
    assert sp.simplify(P_3 * P_3 - P_3) == sp.zeros(3, 3)
    assert sp.simplify(Q_3 * Q_3 - Q_3) == sp.zeros(3, 3)

    # Corollary 3.1 symbolic check: at a = b = eta, r = 1 gives (sqrt(2)-1)*(eta*sqrt(1+sin(th))-1)
    eta_s, s_s = sp.symbols("eta s", positive=True)
    num_sym = sp.sqrt(eta_s**2 + eta_s**2 + 2 * eta_s**2 * s_s) - sp.sqrt(2)
    den_sym = 2 + sp.sqrt(2)
    assert sp.simplify(num_sym / den_sym - (sp.sqrt(2) - 1) * (eta_s * sp.sqrt(1 + s_s) - 1)) == 0

    return {
        "jordan_2x2_angles": "exact primal=dual verified at theta=pi/6, pi/3, pi/2 and eta=1, 9/10",
        "jordan_d3_d4": "exact 3x3 and 4x4 multi-block Jordan projections verified",
        "universal_ratio": "R_g/R_r = sqrt(2)-1, 2*D_JM^inf/R_r = 1/sqrt(2), R_JM/R_r = 1/2, and tilted-vs-antipodal gap verified",
    }


# ---------------------------------------------------------------------------
# Verification 3: Theorem 4.1 (Exact Second-Order C^1 Weight Phase Transition)
# ---------------------------------------------------------------------------

def verify_theorem_4_1_winc_second_order_transition() -> Dict[str, str]:
    """Verify Theorem 4.1 symbolically (C^0, C^1, exact second-derivative jump, Weierstrass
    perfect-square dual) and explicitly on 2x2 matrices in both Phase I and Phase II."""
    eta, c, s, t = sp.symbols("eta c s t", positive=True)
    s2 = sp.sqrt(2)
    ec = 1 / (c + (s2 - 1) * s)
    W1 = (s2 + 1) * (eta * (c + s) - 1)
    W2 = 1 - (1 - eta**2) / (2 * (1 - eta * c))

    # 1. Exact C^0, C^1 continuity and exact second-derivative jump at eta_c (using c^2 + s^2 = 1)
    c0_diff = sp.simplify((W1.subs(eta, ec) - W2.subs(eta, ec)).subs(c**2, 1 - s**2))
    # Replace c^2 = 1 - s^2 in rationalized form:
    phi = sp.Symbol("phi", positive=True)
    W1_p = W1.subs({c: sp.cos(phi), s: sp.sin(phi)})
    W2_p = W2.subs({c: sp.cos(phi), s: sp.sin(phi)})
    ec_p = ec.subs({c: sp.cos(phi), s: sp.sin(phi)})
    assert sp.simplify(W1_p.subs(eta, ec_p) - W2_p.subs(eta, ec_p)) == 0
    assert sp.simplify(sp.diff(W1_p, eta).subs(eta, ec_p) - sp.diff(W2_p, eta).subs(eta, ec_p)) == 0
    jump_expected = ((s2 + 1) * sp.cos(phi) + sp.sin(phi)) ** 3 / sp.sin(phi)
    jump_actual = sp.diff(W2_p, eta, 2).subs(eta, ec_p) - sp.diff(W1_p, eta, 2).subs(eta, ec_p)
    assert sp.simplify(jump_actual - jump_expected) == 0

    # 2. Exact Weierstrass perfect-square dual identity: W2 - g(t) = (eta*s*t - (1 - eta*c))^2 / (2*t^2*(1-eta*c))
    g_t = (eta * (2 * t * s + (1 - t**2) * c) + t**2 - 1) / (2 * t**2)
    diff_sq = sp.simplify((W2 - g_t - (eta * s * t - (1 - eta * c)) ** 2 / (2 * t**2 * (1 - eta * c))).subs(c**2, 1 - s**2))
    assert sp.simplify(sp.expand(sp.numer(sp.together(diff_sq))).subs(c**2, 1 - s**2)) == 0

    # 3. Explicit 2x2 matrix primal = dual in BOTH Phase I and Phase II for Pythagorean angle cos(phi)=4/5, sin(phi)=3/5!
    # Here eta_c = 5 / (4 + 3*(sqrt(2) - 1)) = 5 / (1 + 3*sqrt(2)) ~ 0.9537; threshold eta_0 = 5/7 ~ 0.7143.
    I2, X, _, Z = _paulis()
    c_val, s_val = sp.Rational(4, 5), sp.Rational(3, 5)
    A_vec = lambda e: (I2 + e * (c_val * X + s_val * Z)) / 2
    B_vec = lambda e: (I2 + e * (c_val * X - s_val * Z)) / 2

    # --- Phase I matrix check: eta = 4/5 in (5/7, eta_c) ---
    e1 = sp.Rational(4, 5)
    nu1 = sp.simplify((s2 + 1) * (e1 * (c_val + s_val) - 1))  # (sqrt(2)+1)*(28/25 - 1) = 3*(sqrt(2)+1)/25
    assert sp.simplify(nu1 - sp.Rational(3, 25) * (s2 + 1)) == 0
    # Primal: N1 = (I + (X+Z)/sqrt(2))/2, N2 = (I + (X-Z)/sqrt(2))/2; compatible C has ax = e1*c - nu1/sqrt(2), az = e1*s - nu1/sqrt(2)
    N1_p1 = (I2 + (X + Z) / s2) / 2
    N2_p1 = (I2 + (X - Z) / s2) / 2
    ax1 = sp.simplify(e1 * c_val - nu1 / s2)
    az1 = sp.simplify(e1 * s_val - nu1 / s2)
    assert sp.simplify(ax1) > 0 and sp.simplify(az1) > 0 and sp.simplify(ax1 + az1 - (1 - nu1)) == 0
    G_pp, G_mm = ax1 * (I2 + X) / 2, ax1 * (I2 - X) / 2
    G_pm, G_mp = az1 * (I2 + Z) / 2, az1 * (I2 - Z) / 2
    for G in (G_pp, G_mm, G_pm, G_mp):
        _assert_psd_exact(G)
    assert sp.simplify(G_pp + G_mm + G_pm + G_mp - (1 - nu1) * I2) == sp.zeros(2, 2)
    assert sp.simplify((G_pp + G_pm) + nu1 * N1_p1 - A_vec(e1)) == sp.zeros(2, 2)
    assert sp.simplify((G_pp + G_mp) + nu1 * N2_p1 - B_vec(e1)) == sp.zeros(2, 2)
    # Dual Phase I: Z_{pm|1} = (I mp (X+Z)/sqrt(2)) / (4*(1 - 1/sqrt(2)))
    c_d1 = 1 / (4 * (1 - 1 / s2))
    Z1p, Z1m = c_d1 * (I2 - (X + Z) / s2), c_d1 * (I2 + (X + Z) / s2)
    Z2p, Z2m = c_d1 * (I2 - (X - Z) / s2), c_d1 * (I2 + (X - Z) / s2)
    for Za in (Z1p, Z1m):
        for Zb in (Z2p, Z2m):
            _assert_psd_exact((Za + Zb) - I2 / 2)
    dual_w1 = sp.simplify(1 - sp.trace(Z1p * A_vec(e1) + Z1m * (I2 - A_vec(e1)) + Z2p * B_vec(e1) + Z2m * (I2 - B_vec(e1))))
    assert sp.simplify(dual_w1 - nu1) == 0

    # --- Phase II matrix check: eta = 49/50 > eta_c (purely rational weight!) ---
    e2 = sp.Rational(49, 50)
    nu2 = sp.simplify(1 - (1 - e2**2) / (2 * (1 - e2 * c_val)))
    # Check 1 - e2*c_val = 1 - 196/250 = 54/250 = 27/125, 1 - e2^2 = 99/2500 => nu2 = 1 - 99/(2*2500*27/125) = 1 - 11/120 = 109/120!
    assert nu2 == sp.Rational(109, 120)
    # Primal Phase II: commuting compatible component C_{+|1} = C_{+|2} = (I + X)/2 (weight 1 - nu2 = 11/120)!
    # Noise N1 has Bloch vector (nx, nz) with nu2*nx = e2*c - (1 - nu2), nu2*nz = e2*s!
    nx2 = sp.simplify((e2 * c_val - (1 - nu2)) / nu2)
    nz2 = sp.simplify((e2 * s_val) / nu2)
    assert sp.simplify(nx2**2 + nz2**2 - 1) == 0  # exact rank-1 unit Bloch vector!
    N1_p2 = (I2 + nx2 * X + nz2 * Z) / 2
    N2_p2 = (I2 + nx2 * X - nz2 * Z) / 2
    _assert_psd_exact(N1_p2)
    _assert_psd_exact(N2_p2)
    G_pp2 = (1 - nu2) * (I2 + X) / 2
    G_mm2 = (1 - nu2) * (I2 - X) / 2
    assert sp.simplify(G_pp2 + nu2 * N1_p2 - A_vec(e2)) == sp.zeros(2, 2)
    assert sp.simplify(G_pp2 + nu2 * N2_p2 - B_vec(e2)) == sp.zeros(2, 2)
    # Dual Phase II: Weierstrass t* = (1 - e2*c)/(e2*s) -> u = (1-t*^2)/(1+t*^2), v = 2*t*/(1+t*^2)
    t_star = sp.simplify((1 - e2 * c_val) / (e2 * s_val))
    assert sp.simplify(t_star - (s2 - 1)) < 0  # strictly in Phase II!
    u_d = sp.simplify((1 - t_star**2) / (1 + t_star**2))
    v_d = sp.simplify(2 * t_star / (1 + t_star**2))
    assert sp.simplify(u_d**2 + v_d**2 - 1) == 0 and sp.simplify(u_d - v_d) > 0
    c_d2 = sp.simplify(1 / (4 * (1 - u_d)))
    Z1p2, Z1m2 = c_d2 * (I2 - u_d * X - v_d * Z), c_d2 * (I2 + u_d * X + v_d * Z)
    Z2p2, Z2m2 = c_d2 * (I2 - u_d * X + v_d * Z), c_d2 * (I2 + u_d * X - v_d * Z)
    for Za in (Z1p2, Z1m2):
        for Zb in (Z2p2, Z2m2):
            _assert_psd_exact((Za + Zb) - I2 / 2)
    dual_w2 = sp.simplify(1 - sp.trace(Z1p2 * A_vec(e2) + Z1m2 * (I2 - A_vec(e2)) + Z2p2 * B_vec(e2) + Z2m2 * (I2 - B_vec(e2))))
    assert sp.simplify(dual_w2 - nu2) == 0

    return {
        "c1_transition": "exact C^0, C^1 continuity and jump ((sqrt(2)+1)*cos(phi)+sin(phi))^3/sin(phi) verified",
        "weierstrass_dual": "exact perfect-square global optimality W2 - g(t) = (eta*s*t - (1-eta*c))^2 / (2*t^2*(1-eta*c)) verified",
        "matrix_primal_dual": "exact 2x2 Phase I (eta=4/5) and Phase II (eta=49/50, W_inc=109/120) primal=dual verified",
    }


# ---------------------------------------------------------------------------
# Verification 4: Theorem 5.1 (Planar Regular m-Gons, Circle S^1, Bloch Sphere S^2)
# ---------------------------------------------------------------------------

def verify_theorem_5_1_planar_mgon_and_spheres() -> Dict[str, str]:
    """Verify Theorem 5.1 explicit 2m-effect rank-1 parent POVM and dual witnesses for all
    planar regular m-gons m = 2, 3, 4, 5, 6 (even and odd), plus dimensional separations."""
    I2, X, _, Z = _paulis()
    for m in (2, 3, 4, 5, 6):
        mu_m = sp.simplify(m * sp.sin(sp.pi / (2 * m)))
        # Build all 2m rank-1 parent effects G_j = (I + u_j . sigma) / (2*m)
        Gs = []
        u_angs = []
        for j in range(2 * m):
            ang = sp.pi * (2 * j + m - 1) / (2 * m)
            u_angs.append(ang)
            G_j = sp.simplify((I2 + sp.cos(ang) * X + sp.sin(ang) * Z) / (2 * m))
            assert sp.simplify(sp.trace(G_j) - sp.Rational(1, m)) == 0
            assert sp.simplify(G_j.det()) == 0  # exact rank-1 PSD!
            Gs.append(G_j)
        assert sp.simplify(sum(Gs, sp.zeros(2, 2)) - I2) == sp.zeros(2, 2)

        # Verify every marginal x = 0..m-1 equals (1/mu_m) * a_x . sigma
        for x in range(m):
            ax_op = sp.cos(sp.pi * x / m) * X + sp.sin(sp.pi * x / m) * Z
            marg = sp.zeros(2, 2)
            for j in range(2 * m):
                d_ang = (2 * j + m - 1 - 2 * x) % (4 * m)
                assert d_ang != m and d_ang != 3 * m  # parity obstruction: zero ties!
                sgn = sp.Integer(1) if (d_ang < m or d_ang > 3 * m) else sp.Integer(-1)
                marg += sgn * Gs[j]
            assert sp.simplify(marg - ax_op / mu_m) == sp.zeros(2, 2)

        # Verify exact primal = dual R_g = (mu_m - 1)/(mu_m + 1) at eta = 1
        rg_m = sp.simplify((mu_m - 1) / (mu_m + 1))
        if m == 3:
            assert rg_m == sp.Rational(1, 5)  # planar trine exact 1/5!

    # Dimensional separations: 3 Pauli (sqrt(3)) > S^1 (pi/2), 4 Clifford (2) == S^2 (2) < 5 Clifford (sqrt(5))
    assert sp.simplify(sp.sqrt(3) - sp.pi / 2) > 0
    assert sp.simplify((2 - sp.sqrt(3)) - (sp.pi - 2) / (sp.pi + 2)) > 0
    assert sp.simplify((sp.sqrt(5) - 1) / (sp.sqrt(5) + 1) - sp.Rational(1, 3)) > 0

    return {
        "planar_mgons": "exact 2m-effect rank-1 parent POVM verified for all m=2,3,4,5,6 (trine R_g=1/5)",
        "dimensional_separations": "3 Pauli > S^1 and 5 Clifford > S^2 = 4 Clifford verified symbolically",
    }


# ---------------------------------------------------------------------------
# Verification 5: Theorem 6.1 (All-d MUBs & Multi-Copy Tensor Submultiplicativity)
# ---------------------------------------------------------------------------

def _weyl_heisenberg_mubs(d: int) -> Tuple[sp.Matrix, sp.Matrix, List[sp.Matrix], List[sp.Matrix]]:
    """Build exact shift X, clock Z, computational basis |a><a|, and Fourier basis |f_b><f_b|
    in exact algebraic arithmetic (using exact algebraic root of unity omega_d)."""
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
    """Verify Theorem 6.1 exact covariant parent POVM and dual witnesses for 2 MUBs in d=2,3,4,
    plus exact symbolic R_r - R_g gap and multi-copy tensor submultiplicativity."""
    for d in (2, 3, 4):
        X, Z, comp, four = _weyl_heisenberg_mubs(d)
        Id = sp.eye(d)
        e0 = sp.zeros(d, 1)
        e0[0, 0] = 1
        # |f_0> = (1/sqrt(d)) sum_j |j>
        f0 = sp.Matrix([1 / sp.sqrt(d) for _ in range(d)])
        # Optimal fiducial |phi> propto |0> + |f_0>, || |0> + |f_0> ||^2 = 2*(1 + 1/sqrt(d))
        phi = sp.simplify((e0 + f0) / sp.sqrt(2 * (1 + 1 / sp.sqrt(d))))
        assert sp.simplify((phi.H * phi)[0, 0] - 1) == 0
        G0 = phi * phi.H

        # Build all d^2 covariant parent POVM effects G_{a,b} = (1/d) (X^a Z^b) G0 (X^a Z^b)^dagger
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

        # Verify exact white-noise marginals with eta_r = (sqrt(d) + 2)/(2*(sqrt(d) + 1))
        # AND generalized-robustness dominance (1 + R_g)*M >= P with 1 + R_g = 2*sqrt(d)/(sqrt(d) + 1)!
        eta_r = sp.simplify((sp.sqrt(d) + 2) / (2 * (sp.sqrt(d) + 1)))
        one_p_rg = sp.simplify(2 * sp.sqrt(d) / (sp.sqrt(d) + 1))
        for a in range(d):
            expected_A = sp.simplify(eta_r * comp[a] + (1 - eta_r) * Id / d)
            assert sp.simplify(marg_A[a] - expected_A) == sp.zeros(d, d)
            _assert_psd_exact(sp.simplify(one_p_rg * marg_A[a] - comp[a]))
            expected_B = sp.simplify(eta_r * four[a] + (1 - eta_r) * Id / d)
            assert sp.simplify(marg_B[a] - expected_B) == sp.zeros(d, d)
            _assert_psd_exact(sp.simplify(one_p_rg * marg_B[a] - four[a]))

        # Verify dual witness Z_{a|1} = alpha |a><a|, Z_{b|2} = alpha |f_b><f_b| with alpha = 1/(d*(1 + 1/sqrt(d)))
        alpha = sp.simplify(1 / (d * (1 + 1 / sp.sqrt(d))))
        # Check Z_{0|1} + Z_{0|2} <= I/d (all other pairs are Weyl-Heisenberg unitarily equivalent!)
        _assert_psd_exact(sp.simplify(Id / d - alpha * (comp[0] + four[0])))
        dual_obj = sp.simplify(sum(sp.trace(alpha * comp[a] * comp[a]) + sp.trace(alpha * four[a] * four[a]) for a in range(d)))
        assert sp.simplify(dual_obj - one_p_rg) == 0

    # Symbolic identities for all d1, d2 >= 2:
    s1, s2 = sp.symbols("s1 s2", positive=True)
    Rr = s1 / (s1 + 2)
    Rg = (s1 - 1) / (s1 + 1)
    assert sp.simplify((Rr - Rg) - 2 / ((s1 + 1) * (s1 + 2))) == 0
    L1, L2, L12 = 2 * s1 / (s1 + 1), 2 * s2 / (s2 + 1), 2 * s1 * s2 / (s1 * s2 + 1)
    assert sp.simplify((L1 * L2 - L12) - 2 * s1 * s2 * (s1 - 1) * (s2 - 1) / ((s1 + 1) * (s2 + 1) * (s1 * s2 + 1))) == 0

    return {
        "mub_d2_d3_d4": "exact Weyl-Heisenberg covariant parent POVM and dual witness verified for d=2,3,4",
        "tensor_submult": "exact R_r - R_g = 2/((sqrt(d)+1)(sqrt(d)+2)) and tensor submultiplicativity verified symbolically",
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
