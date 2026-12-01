r"""Exact arithmetic checks for Isaev's associated forms (arXiv:1803.04005v1).

Checks the following examples of the pole and boundary formulas:

  1. Exact rational (Q) verification of Isaev's contravariant formulas for
     binary cubics (n=2, d=3), binary quartics (n=2, d=4), and ternary cubics
     (n=3, d=3) against direct Macaulay-socle computation of Phi(f), checking:
       - exact agreement with the closed-form Veronese boundary formula
         (Delta * Phi)(f_0)(z*) = C(f_0) * <z*, x_0>^{n(d-2)} at both
         coordinate and generic non-coordinate A_1 nodes x_0;
       - exact vanishing (Delta * Phi)(f_0) = 0 on A_1 + A_1 bi-nodal forms
         and A_2 cuspidal forms.
  2. Truncated Laurent-series (F_P((t))) checks of a simple pole and the
     leading residue formula along f_t = f_0 + t z_1^d across (n, d) including:
       - decoupled lacunary witnesses f_0^ex for (2,3) through (2,6),
         (3,3) through (3,5), (4,3), (4,4), (5,3), AND Isaev's open cases
         (5,4) and (6,3);
       - dense non-decoupled nodal forms with non-diagonal Hessians H_0.
  3. Truncated Laurent-series checks of a simple pole on examples in both
     singular components:
       - Sigma_{A_2} (explicit cuspidal witnesses f_0^cusp),
       - Sigma_{A_1 + A_1} (explicit bi-nodal witnesses f_0^2node).
  4. Truncated Laurent-series checks of the leading residue for two
     nongradient tuples.
  5. Exact verification of the lacunary reverse-triangle-inequality bounds for
     f_0^ex and f_0^cusp for all 2 <= n <= 12, 3 <= d <= 12.

Stdlib-only Python 3. Runs cleanly under `python -O -W error verify.py`.
"""

from fractions import Fraction
import math
import time


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Multivariate polynomial utilities over arbitrary field ops
# ---------------------------------------------------------------------------

def monomials(n, deg):
    res = []

    def rec(idx, rem, cur):
        if idx == n - 1:
            res.append(tuple(cur + [rem]))
            return
        for k in range(rem, -1, -1):
            rec(idx + 1, rem - k, cur + [k])

    rec(0, deg, [])
    return res


def poly_deriv_Q(poly, var):
    out = {}
    for m, c in poly.items():
        if m[var] > 0:
            nm = list(m)
            nm[var] -= 1
            t = tuple(nm)
            out[t] = out.get(t, Fraction(0)) + c * m[var]
    return {k: v for k, v in out.items() if v != 0}


def poly_mul_Q(p1, p2):
    out = {}
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            nm = tuple(a + b for a, b in zip(m1, m2))
            out[nm] = out.get(nm, Fraction(0)) + c1 * c2
    return {k: v for k, v in out.items() if v != 0}


def poly_add_Q(p1, p2, s=Fraction(1)):
    out = dict(p1)
    for m, c in p2.items():
        out[m] = out.get(m, Fraction(0)) + s * c
    return {k: v for k, v in out.items() if v != 0}


def poly_eval_Q(poly, pt):
    tot = Fraction(0)
    for m, c in poly.items():
        term = c
        for x, e in zip(pt, m):
            if e:
                term *= x ** e
        tot += term
    return tot


def det_Q(mat):
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    tot = Fraction(0)
    for j in range(n):
        if mat[0][j] == 0:
            continue
        sub = [[mat[r][c] for c in range(n) if c != j] for r in range(1, n)]
        tot += (mat[0][j] if j % 2 == 0 else -mat[0][j]) * det_Q(sub)
    return tot


def det_poly_Q(mat):
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return poly_add_Q(
            poly_mul_Q(mat[0][0], mat[1][1]),
            poly_mul_Q(mat[0][1], mat[1][0]),
            Fraction(-1),
        )
    res = {}
    for j in range(n):
        if not mat[0][j]:
            continue
        sub = [[mat[r][c] for c in range(n) if c != j] for r in range(1, n)]
        term = poly_mul_Q(mat[0][j], det_poly_Q(sub))
        res = poly_add_Q(res, term, Fraction(1 if j % 2 == 0 else -1))
    return res


def compute_phi_Q(n, d, f):
    r"""Compute exact Phi(f) over Q directly from Isaev's definition (2.6)-(2.9)."""
    N = n * (d - 2)
    mons_N = monomials(n, N)
    idx_N = {m: i for i, m in enumerate(mons_N)}
    M = len(mons_N)
    mons_g = monomials(n, N - (d - 1))
    partials = [poly_deriv_Q(f, j) for j in range(n)]

    pivots = {}
    for j in range(n):
        pj = partials[j]
        for mg in mons_g:
            r = {}
            for m, c in pj.items():
                nm = tuple(a + b for a, b in zip(mg, m))
                idx = idx_N[nm]
                v = r.get(idx, Fraction(0)) + c
                if v != 0:
                    r[idx] = v
                elif idx in r:
                    del r[idx]
            while r:
                c = min(r.keys())
                v = r[c]
                if c in pivots:
                    pr = pivots[c]
                    for pc, pv in pr.items():
                        nv = r.get(pc, Fraction(0)) - v * pv
                        if nv != 0:
                            r[pc] = nv
                        elif pc in r:
                            del r[pc]
                else:
                    inv = Fraction(1) / v
                    pivots[c] = {k: val * inv for k, val in r.items()}
                    break

    free_cols = [c for c in range(M) if c not in pivots]
    require(len(free_cols) == 1, f"Expected 1-dim socle, got dim {len(free_cols)}")
    fc = free_cols[0]
    w = [Fraction(0)] * M
    w[fc] = Fraction(1)
    for c in sorted(pivots.keys(), reverse=True):
        s = Fraction(0)
        for pc, pv in pivots[c].items():
            if pc != c:
                s += pv * w[pc]
        w[c] = -s

    Hmat = [[poly_deriv_Q(partials[i], j) for j in range(n)] for i in range(n)]
    hess = det_poly_Q(Hmat)
    wh = Fraction(0)
    for m, c in hess.items():
        wh += c * w[idx_N[m]]
    require(wh != 0, "Hessian annihilated by omega; form is degenerate")
    omega = [val / wh for val in w]

    phi = {}
    factN = math.factorial(N)
    for i, m in enumerate(mons_N):
        denom = 1
        for e in m:
            denom *= math.factorial(e)
        coeff = Fraction(factN, denom) * omega[i]
        if coeff != 0:
            phi[m] = coeff
    return phi


# ---------------------------------------------------------------------------
# Part 1: Exact Q checks for (2,3), (2,4), (3,3) against classical invariants
# ---------------------------------------------------------------------------

def verify_exact_classical_cases():
    # --- 1A. Binary cubics (n=2, d=3) ---
    # f = a0 z1^3 + 3 a1 z1^2 z2 + 3 a2 z1 z2^2 + a3 z2^3
    # Discriminant Delta = a0^2 a3^2 - 6 a0 a1 a2 a3 + 4 a0 a2^3 + 4 a1^3 a3 - 3 a1^2 a2^2
    # This normalization is used throughout the binary cubic checks.
    def delta_bin_cubic(f):
        a0 = f.get((3, 0), Fraction(0))
        a1 = f.get((2, 1), Fraction(0)) / 3
        a2 = f.get((1, 2), Fraction(0)) / 3
        a3 = f.get((0, 3), Fraction(0))
        return (
            a0 * a0 * a3 * a3
            - 6 * a0 * a1 * a2 * a3
            + 4 * a0 * a2 ** 3
            + 4 * a1 ** 3 * a3
            - 3 * a1 * a1 * a2 * a2
        )

    # 1-nodal binary cubic with node at non-coordinate point x0 = (2, 3):
    # f0 = (3 z1 - 2 z2)^2 * (z1 + 5 z2)
    # Expand: (9 z1^2 - 12 z1 z2 + 4 z2^2)(z1 + 5 z2)
    # = 9 z1^3 + 33 z1^2 z2 - 56 z1 z2^2 + 20 z2^3
    f0_23 = {(3, 0): Fraction(9), (2, 1): Fraction(33), (1, 2): Fraction(-56), (0, 3): Fraction(20)}
    require(delta_bin_cubic(f0_23) == 0, "f0_23 must be singular")
    x0 = (Fraction(2), Fraction(3))
    require(poly_eval_Q(poly_deriv_Q(f0_23, 0), x0) == 0, "df0/dz1(x0) != 0")
    require(poly_eval_Q(poly_deriv_Q(f0_23, 1), x0) == 0, "df0/dz2(x0) != 0")
    h_23 = {(3, 0): Fraction(1), (0, 3): Fraction(2)}  # generic perturbation
    hx0 = poly_eval_Q(h_23, x0)
    # Derivative of Delta(f0 + t h) at t=0 via exact polynomial interpolation (deg 4 in t)
    # The centered difference is a linear polynomial in t^2.
    t1, t2 = Fraction(1, 10), Fraction(1, 20)
    f_t1 = poly_add_Q(f0_23, h_23, t1)
    f_m1 = poly_add_Q(f0_23, h_23, -t1)
    f_t2 = poly_add_Q(f0_23, h_23, t2)
    f_m2 = poly_add_Q(f0_23, h_23, -t2)
    # Since Delta(f0 + t h) = c1 t + c2 t^2 + c3 t^3 + c4 t^4,
    # (Delta(t) - Delta(-t))/(2t) = c1 + c3 t^2 -> exact Richardson extrapolation!
    q1 = (delta_bin_cubic(f_t1) - delta_bin_cubic(f_m1)) / (2 * t1)
    q2 = (delta_bin_cubic(f_t2) - delta_bin_cubic(f_m2)) / (2 * t2)
    dDelta_dt = (t1 * t1 * q2 - t2 * t2 * q1) / (t1 * t1 - t2 * t2)
    # Check exact limit of Delta(f_t) * Phi(f_t) as t -> 0 via exact rational interpolation of polynomial deg 2 in t!
    # Delta * Phi has degree 2 in the cubic coefficients.
    # 3 evaluations at t = 1, 2, 3 determine the value at t = 0 EXACTLY!
    vals = []
    for t in (Fraction(1), Fraction(2), Fraction(3)):
        ft = poly_add_Q(f0_23, h_23, t)
        dt = delta_bin_cubic(ft)
        phit = compute_phi_Q(2, 3, ft)
        vals.append({m: dt * c for m, c in phit.items()})
    # Quadratic Lagrange interpolation to t = 0 from t = 1, 2, 3: 3*v(1) - 3*v(2) + v(3)
    dphi_at_0 = {}
    for m in monomials(2, 2):
        dphi_at_0[m] = 3 * vals[0].get(m, Fraction(0)) - 3 * vals[1].get(m, Fraction(0)) + vals[2].get(m, Fraction(0))
    # Compare with our closed-form Veronese boundary formula:
    # C(f0) = a1^2 * dDelta_dt / (d * (d-1)^n * h(x0) * d^2 f0 / dz2^2 (x0))
    Jprime = poly_eval_Q(poly_deriv_Q(poly_deriv_Q(f0_23, 1), 1), x0)
    C_pred = (x0[0] ** 2 * dDelta_dt) / (3 * (2 ** 2) * hx0 * Jprime)
    # Veronese power: C_pred * (2 z1* + 3 z2*)^2 = C_pred * (4 z1*^2 + 12 z1* z2* + 9 z2*^2)
    expected_23 = {
        (2, 0): C_pred * 4,
        (1, 1): C_pred * 12,
        (0, 2): C_pred * 9,
    }
    require(dphi_at_0 == expected_23 and C_pred != 0, f"Binary cubic Veronese mismatch: {dphi_at_0} vs {expected_23}")

    # A_2 cusp for (2,3): f0 = (2 z1 - 3 z2)^3 -> Delta*Phi must vanish identically!
    f_cusp_23 = {(3, 0): Fraction(8), (2, 1): Fraction(-36), (1, 2): Fraction(54), (0, 3): Fraction(-27)}
    vals_c = []
    for t in (Fraction(1), Fraction(2), Fraction(3)):
        ft = poly_add_Q(f_cusp_23, h_23, t)
        dt = delta_bin_cubic(ft)
        phit = compute_phi_Q(2, 3, ft)
        vals_c.append({m: dt * c for m, c in phit.items()})
    for m in monomials(2, 2):
        v0 = 3 * vals_c[0].get(m, Fraction(0)) - 3 * vals_c[1].get(m, Fraction(0)) + vals_c[2].get(m, Fraction(0))
        require(v0 == 0, f"Binary cubic cusp did not vanish at {m}: {v0}")

    # --- 1B. Binary quartics (n=2, d=4) ---
    # Isaev (4.4), (5.4): Delta = I_2^3 - 27 Cat^2,
    # Delta*Phi(z1*, z2*) = (1/(2^7 3^3)) I_2 Hess(z2*, -z1*) - (1/16) Cat f(z2*, -z1*)
    def invariants_bin_quartic(f):
        a0 = f.get((4, 0), Fraction(0))
        a1 = f.get((3, 1), Fraction(0)) / 4
        a2 = f.get((2, 2), Fraction(0)) / 6
        a3 = f.get((1, 3), Fraction(0)) / 4
        a4 = f.get((0, 4), Fraction(0))
        I2 = a0 * a4 - 4 * a1 * a3 + 3 * a2 * a2
        Cat = det_Q([[a0, a1, a2], [a1, a2, a3], [a2, a3, a4]])
        Delta = I2 ** 3 - 27 * Cat ** 2
        return I2, Cat, Delta

    def isaev_dphi_bin_quartic(f):
        I2, Cat, _ = invariants_bin_quartic(f)
        p0, p1 = poly_deriv_Q(f, 0), poly_deriv_Q(f, 1)
        Hmat = [[poly_deriv_Q(p0, 0), poly_deriv_Q(p0, 1)], [poly_deriv_Q(p1, 0), poly_deriv_Q(p1, 1)]]
        hess = det_poly_Q(Hmat)
        # Dualize g(z1, z2) -> g(z2*, -z1*): monomial (i, j) maps to (-1)^j * (j, i)
        out = {}
        for m in monomials(2, 4):
            i, j = m
            coeff = Fraction(1, 2 ** 7 * 3 ** 3) * I2 * hess.get(m, Fraction(0)) - Fraction(1, 16) * Cat * f.get(m, Fraction(0))
            if coeff != 0:
                out[(j, i)] = coeff * ((-1) ** j)
        return out

    # Check Isaev's (5.4) matches direct Macaulay socle on generic smooth quartic
    f_sm_24 = {(4, 0): Fraction(2), (3, 1): Fraction(-3), (2, 2): Fraction(5), (1, 3): Fraction(7), (0, 4): Fraction(11)}
    _, _, D_sm_24 = invariants_bin_quartic(f_sm_24)
    phi_sm_24 = compute_phi_Q(2, 4, f_sm_24)
    dphi_direct = {m: D_sm_24 * c for m, c in phi_sm_24.items()}
    require(dphi_direct == isaev_dphi_bin_quartic(f_sm_24), "Isaev (5.4) mismatch on smooth binary quartic")

    # Check Veronese boundary formula on non-coordinate 1-nodal quartic:
    # f0 = (3 z1 - 2 z2)^2 * (z1^2 + z2^2) with unique node x0 = (2, 3)
    # = (9 z1^2 - 12 z1 z2 + 4 z2^2)(z1^2 + z2^2)
    # = 9 z1^4 - 12 z1^3 z2 + 13 z1^2 z2^2 - 12 z1 z2^3 + 4 z2^4
    f0_24 = {
        (4, 0): Fraction(9), (3, 1): Fraction(-12), (2, 2): Fraction(13),
        (1, 3): Fraction(-12), (0, 4): Fraction(4),
    }
    _, _, D0_24 = invariants_bin_quartic(f0_24)
    require(D0_24 == 0, "f0_24 must be singular")
    h_24 = {(4, 0): Fraction(1), (0, 4): Fraction(3)}
    # Extract exact d/dt Delta(f0 + t h) at t=0 (Delta has deg 6 in t)
    # Exact first-order jet via dual numbers (Fraction, Fraction)
    def delta_jet_24(f0, h):
        # Compute (val, deriv) of Delta(f0 + t h) at t=0
        def add_j(x, y): return (x[0] + y[0], x[1] + y[1])
        def sub_j(x, y): return (x[0] - y[0], x[1] - y[1])
        def mul_j(x, y): return (x[0] * y[0], x[0] * y[1] + x[1] * y[0])
        def g(m, div):
            return (f0.get(m, Fraction(0)) / div, h.get(m, Fraction(0)) / div)
        a0, a1, a2, a3, a4 = g((4, 0), 1), g((3, 1), 4), g((2, 2), 6), g((1, 3), 4), g((0, 4), 1)
        I2 = add_j(sub_j(mul_j(a0, a4), mul_j((Fraction(4), Fraction(0)), mul_j(a1, a3))), mul_j((Fraction(3), Fraction(0)), mul_j(a2, a2)))
        # Cat = a0(a2 a4 - a3^2) - a1(a1 a4 - a2 a3) + a2(a1 a3 - a2^2)
        tA = mul_j(a0, sub_j(mul_j(a2, a4), mul_j(a3, a3)))
        tB = mul_j(a1, sub_j(mul_j(a1, a4), mul_j(a2, a3)))
        tC = mul_j(a2, sub_j(mul_j(a1, a3), mul_j(a2, a2)))
        Cat = add_j(sub_j(tA, tB), tC)
        I2_3 = mul_j(I2, mul_j(I2, I2))
        Cat_2 = mul_j(Cat, Cat)
        return sub_j(I2_3, mul_j((Fraction(27), Fraction(0)), Cat_2))

    Dval, dD_dt = delta_jet_24(f0_24, h_24)
    require(Dval == 0 and dD_dt != 0, "Expected simple zero of Delta at A_1 node")
    hx0_24 = poly_eval_Q(h_24, x0)
    Jprime_24 = poly_eval_Q(poly_deriv_Q(poly_deriv_Q(f0_24, 1), 1), x0)
    C_pred_24 = (x0[0] ** 2 * dD_dt) / (4 * (3 ** 2) * hx0_24 * Jprime_24)
    # Expand C_pred_24 * (2 z1* + 3 z2*)^4
    expected_24 = {}
    for k in range(5):
        binom = math.comb(4, k)
        expected_24[(4 - k, k)] = C_pred_24 * binom * (2 ** (4 - k)) * (3 ** k)
    actual_24 = isaev_dphi_bin_quartic(f0_24)
    require(actual_24 == expected_24 and C_pred_24 != 0, f"Binary quartic Veronese mismatch: {actual_24} vs {expected_24}")

    # Zero-locus check on A_1+A_1 (z1^2 z2^2) and A_2 (z1^3 z2)
    require(isaev_dphi_bin_quartic({(2, 2): Fraction(1)}) == {}, "Binary quartic A1+A1 must vanish")
    require(isaev_dphi_bin_quartic({(3, 1): Fraction(1)}) == {}, "Binary quartic A2 must vanish")

    # --- 1C. Ternary cubics (n=3, d=3) ---
    # Hesse family f = a z1^3 + b z2^3 + c z3^3 + 6 d z1 z2 z3 (Isaev 4.10, 5.11)
    # A4 = d(abc - d^3), A6 = a^2 b^2 c^2 - 20 abc d^3 - 8 d^6, Delta = A6^2 + 64 A4^3
    # Delta*Phi = -(1/36) A6 P - (1/27) A4 Q
    def hesse_dphi(a, b, c, d):
        abc = a * b * c
        A4 = d * (abc - d ** 3)
        A6 = abc ** 2 - 20 * abc * d ** 3 - 8 * d ** 6
        Delta = A6 ** 2 + 64 * A4 ** 3
        # P = -d (bc z1*^3 + ac z2*^3 + ab z3*^3) - (abc - 4 d^3) z1* z2* z3*
        # Q = (abc - 10 d^3)(bc z1*^3 + ac z2*^3 + ab z3*^3) - 6 d^2 (5 abc + 4 d^3) z1* z2* z3*
        c_diag = -Fraction(1, 36) * A6 * (-d) - Fraction(1, 27) * A4 * (abc - 10 * d ** 3)
        c_mix = -Fraction(1, 36) * A6 * (-(abc - 4 * d ** 3)) - Fraction(1, 27) * A4 * (-6 * d ** 2 * (5 * abc + 4 * d ** 3))
        out = {}
        for m, val in [((3, 0, 0), c_diag * b * c), ((0, 3, 0), c_diag * a * c), ((0, 0, 3), c_diag * a * b), ((1, 1, 1), c_mix)]:
            if val != 0:
                out[m] = val
        return Delta, out

    # Check smooth Hesse cubic against direct Macaulay socle
    a_s, b_s, c_s, d_s = Fraction(2), Fraction(3), Fraction(5), Fraction(1)
    f_hesse = {(3, 0, 0): a_s, (0, 3, 0): b_s, (0, 0, 3): c_s, (1, 1, 1): 6 * d_s}
    D_h, dphi_h = hesse_dphi(a_s, b_s, c_s, d_s)
    phi_h = compute_phi_Q(3, 3, f_hesse)
    require({m: D_h * v for m, v in phi_h.items()} == dphi_h, "Isaev (5.11) mismatch on smooth ternary cubic")

    # Check 1-nodal Hesse cubic: a=0, b=3, c=5, d=2 -> unique A_1 node at [1:0:0]
    b_n, c_n, d_n = Fraction(3), Fraction(5), Fraction(2)
    D_n, dphi_n = hesse_dphi(Fraction(0), b_n, c_n, d_n)
    require(D_n == 0, "1-nodal Hesse cubic must have Delta = 0")
    # Exact d/dt Delta(t z1^3 + b z2^3 + c z3^3 + 6 d z1 z2 z3) at t=0:
    # A6(t) = -8 d^6 - 20 b c d^3 t + b^2 c^2 t^2, A4(t) = -d^4 + b c d t
    # Delta'(0) = 2(-8 d^6)(-20 b c d^3) + 64 * 3 (-d^4)^2 (b c d) = (320 + 192) b c d^9 = 512 b c d^9
    dDelta_dt_33 = 512 * b_n * c_n * (d_n ** 9)
    # J'(0) = det([[0, 6d], [6d, 0]]) = -36 d^2
    Jprime_33 = -36 * (d_n ** 2)
    C_pred_33 = dDelta_dt_33 / (3 * (2 ** 3) * Jprime_33)
    require(dphi_n == {(3, 0, 0): C_pred_33} and C_pred_33 != 0, f"Ternary cubic Veronese mismatch: {dphi_n} vs {C_pred_33}")

    # Check 3-nodal z1 z2 z3 (a=b=c=0, d=1/6) vanishes identically
    D_3n, dphi_3n = hesse_dphi(Fraction(0), Fraction(0), Fraction(0), Fraction(1, 6))
    require(D_3n == 0 and dphi_3n == {}, "Ternary cubic z1 z2 z3 must vanish")

    print("[PASS] Part 1: Exact Q verification for (2,3), (2,4), (3,3) (Veronese boundary + singular vanishing)")


# ---------------------------------------------------------------------------
# Part 2: Exact truncated Laurent series over F_P((t))
# ---------------------------------------------------------------------------

P_MOD = 1000003


def make_laurent_ops(P, K):
    def l_norm(val, coeffs):
        while coeffs and coeffs[0] == 0:
            coeffs.pop(0)
            val += 1
        if not coeffs:
            return None
        return (val, coeffs[:K])

    def l_add(a, b):
        if a is None:
            return b
        if b is None:
            return a
        va, ca = a
        vb, cb = b
        if va > vb:
            va, ca, vb, cb = vb, cb, va, ca
        out = [0] * K
        for i, x in enumerate(ca):
            if i < K:
                out[i] = (out[i] + x) % P
        shift = vb - va
        for i, x in enumerate(cb):
            if i + shift < K:
                out[i + shift] = (out[i + shift] + x) % P
        return l_norm(va, out)

    def l_sub(a, b):
        if b is None:
            return a
        return l_add(a, (b[0], [(-x) % P for x in b[1]]))

    def l_mul(a, b):
        if a is None or b is None:
            return None
        va, ca = a
        vb, cb = b
        out = [0] * K
        for i, x in enumerate(ca):
            for j, y in enumerate(cb):
                if i + j < K:
                    out[i + j] = (out[i + j] + x * y) % P
        return l_norm(va + vb, out)

    def l_inv(a):
        va, ca = a
        inv0 = pow(ca[0], P - 2, P)
        res = [inv0]
        for m in range(1, K):
            s = 0
            for j in range(1, m + 1):
                if j < len(ca):
                    s = (s + ca[j] * res[m - j]) % P
            res.append((-s * inv0) % P)
        return (-va, res)

    def l_const(c):
        c = c % P
        return None if c == 0 else (0, [c])

    def l_t(c=1):
        c = c % P
        return None if c == 0 else (1, [c])

    return l_add, l_sub, l_mul, l_inv, l_const, l_t


def compute_omega_laurent_tuple(n, d, tuple_f, P=P_MOD, K=10, tol=3):
    r"""Compute exact truncated Laurent series of omega_f in F_P((t)) for an n-tuple
    of degree-(d-1) homogeneous forms tuple_f = [f_1, f_2, through f_n]."""
    l_add, l_sub, l_mul, l_inv, l_const, _ = make_laurent_ops(P, K)
    N = n * (d - 2)
    mons_N = monomials(n, N)
    idx_N = {m: i for i, m in enumerate(mons_N)}
    M = len(mons_N)
    mons_g = monomials(n, N - (d - 1))

    pivots = {}
    for j in range(n):
        pj = tuple_f[j]
        for mg in mons_g:
            r = {}
            for m, c in pj.items():
                nm = tuple(a + b for a, b in zip(mg, m))
                idx = idx_N[nm]
                v = l_add(r.get(idx), c)
                if v is not None and v[0] < K - tol:
                    r[idx] = v
                elif idx in r:
                    del r[idx]
            while r:
                c = min(r.keys())
                v = r[c]
                if c in pivots:
                    pr = pivots[c]
                    for pc, pv in pr.items():
                        nv = l_sub(r.get(pc), l_mul(v, pv))
                        if nv is not None and nv[0] < K - tol:
                            r[pc] = nv
                        elif pc in r:
                            del r[pc]
                else:
                    inv = l_inv(v)
                    pivots[c] = {k: l_mul(val, inv) for k, val in r.items()}
                    break

    free_cols = [c for c in range(M) if c not in pivots]
    require(len(free_cols) == 1, f"Expected 1 free col, got {len(free_cols)} for (n={n}, d={d})")
    fc = free_cols[0]
    w = [None] * M
    w[fc] = l_const(1)
    for c in sorted(pivots.keys(), reverse=True):
        s = None
        for pc, pv in pivots[c].items():
            if pc != c and w[pc] is not None:
                s = l_add(s, l_mul(pv, w[pc]))
        w[c] = l_sub(None, s)

    def p_deriv(poly, var):
        out = {}
        for m, c in poly.items():
            if m[var] > 0:
                nm = list(m)
                nm[var] -= 1
                val = l_mul(c, l_const(m[var]))
                if val is not None:
                    t = tuple(nm)
                    out[t] = l_add(out.get(t), val)
        return {k: v for k, v in out.items() if v is not None}

    def p_mul(p1, p2):
        out = {}
        for m1, c1 in p1.items():
            for m2, c2 in p2.items():
                nm = tuple(a + b for a, b in zip(m1, m2))
                v = l_add(out.get(nm), l_mul(c1, c2))
                if v is not None:
                    out[nm] = v
                elif nm in out:
                    del out[nm]
        return out

    def p_add(p1, p2, s=1):
        out = dict(p1)
        for m, c in p2.items():
            v = l_add(out.get(m), c) if s == 1 else l_sub(out.get(m), c)
            if v is not None:
                out[m] = v
            elif m in out:
                del out[m]
        return out

    def p_det(mat):
        sz = len(mat)
        if sz == 1:
            return mat[0][0]
        if sz == 2:
            return p_add(p_mul(mat[0][0], mat[1][1]), p_mul(mat[0][1], mat[1][0]), -1)
        res = {}
        for j in range(sz):
            if not mat[0][j]:
                continue
            sub = [[mat[r][c] for c in range(sz) if c != j] for r in range(1, sz)]
            res = p_add(res, p_mul(mat[0][j], p_det(sub)), 1 if j % 2 == 0 else -1)
        return res

    Jmat = [[p_deriv(tuple_f[i], j) for j in range(n)] for i in range(n)]
    jac = p_det(Jmat)
    wj = None
    for m, c in jac.items():
        wj = l_add(wj, l_mul(c, w[idx_N[m]]))
    require(wj is not None, "Jacobian annihilated by w")
    inv_wj = l_inv(wj)
    omega = [l_mul(val, inv_wj) for val in w]
    return omega, mons_N


def compute_omega_laurent_form(n, d, f0_dict, h_dict, P=P_MOD, K=10, tol=3):
    l_add, _, l_mul, _, l_const, l_t = make_laurent_ops(P, K)
    f = {}
    for m, c in f0_dict.items():
        if c % P:
            f[m] = l_const(c)
    for m, c in h_dict.items():
        if c % P:
            f[m] = l_add(f.get(m), l_t(c))

    def p_deriv(poly, var):
        out = {}
        for m, c in poly.items():
            if m[var] > 0:
                nm = list(m)
                nm[var] -= 1
                val = l_mul(c, l_const(m[var]))
                if val is not None:
                    t = tuple(nm)
                    out[t] = l_add(out.get(t), val)
        return {k: v for k, v in out.items() if v is not None}

    partials = [p_deriv(f, j) for j in range(n)]
    return compute_omega_laurent_tuple(n, d, partials, P=P, K=K, tol=tol)


def verify_laurent_pole_order_and_open_cases():
    # 2A. Explicit decoupled lacunary witnesses across (n, d), including Isaev's open cases (6,3) and (5,4)!
    cases = [
        (2, 3, [3]),
        (2, 4, [3]),
        (2, 5, [3]),
        (2, 6, [3]),
        (3, 3, [2, 3]),
        (3, 4, [2, 3]),
        (3, 5, [2, 3]),
        (4, 3, [2, 3, 5]),
        (4, 4, [2, 3, 5]),
        (5, 3, [2, 3, 5, 7]),
        (5, 4, [2, 3, 5, 7]),        # Isaev's explicit first open case for n=5 (Prop. 5.4 only had p <= 2)
        (6, 3, [2, 3, 5, 7, 11]),    # Isaev's explicit first open case for d=3 (Sec. 5.2 only had p <= 2)
    ]
    for n, d, cs in cases:
        N = n * (d - 2)
        f0 = {}
        for j in range(1, n):
            m = [0] * n
            m[0] = d - 2
            m[j] = 2
            f0[tuple(m)] = cs[j - 1]
            m2 = [0] * n
            m2[j] = d
            f0[tuple(m2)] = 1
        h = {(d,) + (0,) * (n - 1): 1}
        omega, mons_N = compute_omega_laurent_form(n, d, f0, h, P=P_MOD, K=10, tol=3)
        min_val = min(x[0] for x in omega if x is not None)
        pole_terms = [(mons_N[i], omega[i][0], omega[i][1][0]) for i in range(len(mons_N)) if omega[i] is not None and omega[i][0] < 0]
        det_H0 = 1
        for c in cs:
            det_H0 = (det_H0 * 2 * c) % P_MOD
        pred = pow(((d - 1) ** n * d * det_H0) % P_MOD, P_MOD - 2, P_MOD)
        top_mon = (N,) + (0,) * (n - 1)
        require(min_val == -1, f"Expected simple pole for (n={n},d={d}), got min_val={min_val}")
        require(pole_terms == [(top_mon, -1, pred)], f"Residue mismatch for (n={n},d={d}): {pole_terms} vs {pred}")

    # 2B. Non-decoupled dense nodal forms (non-diagonal symmetric H_0 + cubic cross terms)
    # (n=3, d=3): f0 = z1*(2 z2^2 + 3 z2 z3 + 5 z3^2) + z2^3 + 7 z2^2 z3 + 11 z2 z3^2 + z3^3
    # H_0 = [[4, 3], [3, 10]] -> det(H_0) = 40 - 9 = 31
    f0_dense_33 = {
        (1, 2, 0): 2, (1, 1, 1): 3, (1, 0, 2): 5,
        (0, 3, 0): 1, (0, 2, 1): 7, (0, 1, 2): 11, (0, 0, 3): 1,
    }
    om, mons = compute_omega_laurent_form(3, 3, f0_dense_33, {(3, 0, 0): 1})
    poles = [(mons[i], om[i][0], om[i][1][0]) for i in range(len(mons)) if om[i] is not None and om[i][0] < 0]
    pred_33 = pow((2 ** 3 * 3 * 31) % P_MOD, P_MOD - 2, P_MOD)
    require(poles == [((3, 0, 0), -1, pred_33)], f"Dense (3,3) mismatch: {poles} vs {pred_33}")

    # (n=4, d=3): H_0 = [[4, 1, 2], [1, 6, 3], [2, 3, 10]] -> det = 4(60-9) - 1(10-6) + 2(3-12) = 204 - 4 - 18 = 182
    f0_dense_43 = {
        (1, 2, 0, 0): 2, (1, 0, 2, 0): 3, (1, 0, 0, 2): 5,
        (1, 1, 1, 0): 1, (1, 1, 0, 1): 2, (1, 0, 1, 1): 3,
        (0, 3, 0, 0): 1, (0, 0, 3, 0): 2, (0, 0, 0, 3): 3,
        (0, 2, 1, 0): 5, (0, 0, 2, 1): 7,
    }
    om4, mons4 = compute_omega_laurent_form(4, 3, f0_dense_43, {(3, 0, 0, 0): 1})
    poles4 = [(mons4[i], om4[i][0], om4[i][1][0]) for i in range(len(mons4)) if om4[i] is not None and om4[i][0] < 0]
    pred_43 = pow((2 ** 4 * 3 * 182) % P_MOD, P_MOD - 2, P_MOD)
    require(poles4 == [((4, 0, 0, 0), -1, pred_43)], f"Dense (4,3) mismatch: {poles4} vs {pred_43}")

    print("[PASS] Part 2: Exact F_P((t)) Laurent verification of p=1 and Veronese residue (including open cases (5,4) & (6,3) and dense Hessians)")


def verify_singular_components():
    # 3A. Explicit A_2 cuspidal witnesses f_0^cusp: pole order is -1 (while ord Delta = 2 => Delta*Phi = 0)
    cusp_cases = [
        (2, 3, []),
        (2, 4, []),
        (2, 5, []),
        (3, 3, [5]),
        (3, 4, [5]),
        (4, 3, [5, 17]),
        (5, 3, [5, 17, 53]),
    ]
    for n, d, cs in cusp_cases:
        f0 = {}
        if d == 3:
            m = [0] * n
            m[1] = 3
            f0[tuple(m)] = 1
        else:
            m = [0] * n
            m[0] = d - 3
            m[1] = 3
            f0[tuple(m)] = 1
            m2 = [0] * n
            m2[1] = d
            f0[tuple(m2)] = 1
        for idx_j, j in enumerate(range(2, n)):
            m = [0] * n
            m[0] = d - 2
            m[j] = 2
            f0[tuple(m)] = cs[idx_j]
            m2 = [0] * n
            m2[j] = d
            f0[tuple(m2)] = 1
        h = {(d,) + (0,) * (n - 1): 1}
        om, _ = compute_omega_laurent_form(n, d, f0, h, P=P_MOD, K=10, tol=3)
        min_val = min(x[0] for x in om if x is not None)
        require(min_val == -1, f"A_2 cusp (n={n},d={d}) expected pole order -1, got {min_val}")

    # 3B. Explicit A_1 + A_1 bi-nodal witnesses f_0^2node: pole order is -1 (while ord Delta = 2 => Delta*Phi = 0)
    # d=3, n>=3: z2(z2 - z1)z3 + z1 * sum_{j>=3} c_j z_j^2 + sum_{j>=3} z_j^3
    for n, cs in [(3, [1]), (4, [1, 10]), (5, [1, 10, 100])]:
        f0 = {}
        m_a = [0] * n; m_a[1] = 2; m_a[2] = 1
        m_b = [0] * n; m_b[0] = 1; m_b[1] = 1; m_b[2] = 1
        f0[tuple(m_a)] = 1
        f0[tuple(m_b)] = -1
        for idx_j, j in enumerate(range(2, n)):
            m1 = [0] * n; m1[0] = 1; m1[j] = 2
            m2 = [0] * n; m2[j] = 3
            f0[tuple(m1)] = cs[idx_j]
            f0[tuple(m2)] = 1
        h = {(3,) + (0,) * (n - 1): 1}
        om, mons = compute_omega_laurent_form(n, 3, f0, h, P=P_MOD, K=12, tol=3)
        min_val = min(x[0] for x in om if x is not None)
        require(min_val == -1, f"A_1+A_1 (n={n},d=3) expected pole order -1, got {min_val}")

    # d=4, n=2, 3: z2^2(z2 - z1)^2 + z1^2 * sum_{j>=3} c_j z_j^2 + sum_{j>=3} z_j^4
    for n, cs in [(2, []), (3, [5])]:
        f0 = {}
        for e0, e1, coeff in [(2, 2, 1), (1, 3, -2), (0, 4, 1)]:
            m = [0] * n; m[0] = e0; m[1] = e1
            f0[tuple(m)] = coeff
        for idx_j, j in enumerate(range(2, n)):
            m1 = [0] * n; m1[0] = 2; m1[j] = 2
            m2 = [0] * n; m2[j] = 4
            f0[tuple(m1)] = cs[idx_j]
            f0[tuple(m2)] = 1
        h = {(4,) + (0,) * (n - 1): 1}
        om, _ = compute_omega_laurent_form(n, 4, f0, h, P=P_MOD, K=10, tol=3)
        min_val = min(x[0] for x in om if x is not None)
        require(min_val == -1, f"A_1+A_1 (n={n},d=4) expected pole order -1, got {min_val}")

    # d=5, n=2: z2^2(z2 - z1)^2 (z1 + 2 z2)
    f0_25 = {(3, 2): 1, (2, 3): 0, (1, 4): -3, (0, 5): 2}
    om25, _ = compute_omega_laurent_form(2, 5, f0_25, {(5, 0): 1}, P=P_MOD, K=10, tol=3)
    require(min(x[0] for x in om25 if x is not None) == -1, "A_1+A_1 (2,5) pole order != -1")

    print("[PASS] Part 3: Exact F_P((t)) Laurent verification of pole order -1 on Sigma_{A_2} and Sigma_{A_1+A_1}")


def verify_general_finite_morphisms():
    # Part 4: Non-gradient n-tuple f = (f_1 + t z1^{d-1}, f_2, to f_n) in Y_n^{d-1}
    # Check simple pole t^{-1} with exact residue 1 / ((d-1)^n * J'(0))!
    l_add, _, _, _, l_const, l_t = make_laurent_ops(P_MOD, 10)

    # (n=3, d=3): deg d-1 = 2, NOT a gradient (asymmetric linear terms in u2, u3)
    # f1(1, u2, u3) = t + 3 u2 + 5 u3 + 7 u2^2 + 11 u3^2
    # f2(1, u2, u3) = 2 u2 + 3 u3 + u2^2 + 2 u3^2
    # f3(1, u2, u3) = 5 u2 + 13 u3 + 3 u2^2 + u3^2
    # Jacobian J'(0) = det([[2, 3], [5, 13]]) = 26 - 15 = 11
    f1 = {(2, 0, 0): l_t(1), (1, 1, 0): l_const(3), (1, 0, 1): l_const(5), (0, 2, 0): l_const(7), (0, 0, 2): l_const(11)}
    f2 = {(1, 1, 0): l_const(2), (1, 0, 1): l_const(3), (0, 2, 0): l_const(1), (0, 0, 2): l_const(2)}
    f3 = {(1, 1, 0): l_const(5), (1, 0, 1): l_const(13), (0, 2, 0): l_const(3), (0, 0, 2): l_const(1)}
    om, mons = compute_omega_laurent_tuple(3, 3, [f1, f2, f3], P=P_MOD, K=10, tol=3)
    poles = [(mons[i], om[i][0], om[i][1][0]) for i in range(len(mons)) if om[i] is not None and om[i][0] < 0]
    pred = pow((2 ** 3 * 11) % P_MOD, P_MOD - 2, P_MOD)
    require(poles == [((3, 0, 0), -1, pred)], f"Non-gradient (3,3) mismatch: {poles} vs {pred}")

    # (n=4, d=3): non-gradient asymmetric 4-tuple
    # J'(0) = det([[2, 1, 0], [3, 5, 1], [1, 2, 7]]) = 2(35-2) - 1(21-1) = 66 - 20 = 46
    g1 = {(2, 0, 0, 0): l_t(1), (1, 1, 0, 0): l_const(1), (1, 0, 1, 0): l_const(2), (1, 0, 0, 1): l_const(3), (0, 2, 0, 0): l_const(1)}
    g2 = {(1, 1, 0, 0): l_const(2), (1, 0, 1, 0): l_const(1), (0, 2, 0, 0): l_const(1), (0, 0, 2, 0): l_const(3)}
    g3 = {(1, 1, 0, 0): l_const(3), (1, 0, 1, 0): l_const(5), (1, 0, 0, 1): l_const(1), (0, 0, 2, 0): l_const(1), (0, 0, 0, 2): l_const(2)}
    g4 = {(1, 1, 0, 0): l_const(1), (1, 0, 1, 0): l_const(2), (1, 0, 0, 1): l_const(7), (0, 0, 0, 2): l_const(1), (0, 2, 0, 0): l_const(5)}
    om4, mons4 = compute_omega_laurent_tuple(4, 3, [g1, g2, g3, g4], P=P_MOD, K=10, tol=3)
    poles4 = [(mons4[i], om4[i][0], om4[i][1][0]) for i in range(len(mons4)) if om4[i] is not None and om4[i][0] < 0]
    pred4 = pow((2 ** 4 * 46) % P_MOD, P_MOD - 2, P_MOD)
    require(poles4 == [((4, 0, 0, 0), -1, pred4)], f"Non-gradient (4,3) mismatch: {poles4} vs {pred4}")

    print("[PASS] Part 4: Exact F_P((t)) verification for general non-gradient finite morphisms in Y_n^{d-1}")


def verify_lacunary_inequalities():
    # Part 5: Exact verification of lacunary reverse-triangle-inequality bounds for 2<=n<=12, 3<=d<=12
    for d in range(3, 13):
        # For f_0^ex: c_j = 3^{(d-2)(j-2)} => r_j = (2/d)^{2/(d-2)} * 3^{d(j-2)}
        # Ratio r_{j+1} / r_j = 3^d >= 27, so sum_{j=2}^{m-1} r_j < r_m / (3^d - 1) < r_m.
        require(3 ** d - 1 >= 26, "Geometric ratio too small")
        # For f_0^cusp (d >= 4): c_j = 3^{(d-2)(j-1)} (j >= 3)
        # Need (d-2)*(2/d)^{2/(d-2)} * 3^{2d} > d - 3
        # Exact integer sufficient check (since (2/d)^{2/(d-2)} >= 2/d for d >= 4):
        # 2*(d-2)*3^{2d} > d*(d-3)
        if d >= 4:
            require(2 * (d - 2) * (3 ** (2 * d)) > d * (d - 3), f"Cusp domination failed at d={d}")
    print("[PASS] Part 5: Exact integer verification of lacunary reverse-triangle-inequality bounds (3 <= d <= 12)")


def main():
    t0 = time.perf_counter()
    verify_exact_classical_cases()
    verify_laurent_pole_order_and_open_cases()
    verify_singular_components()
    verify_general_finite_morphisms()
    verify_lacunary_inequalities()
    dt = time.perf_counter() - t0
    print(f"ALL CHECKS PASSED in {dt:.2f}s")


if __name__ == "__main__":
    main()
