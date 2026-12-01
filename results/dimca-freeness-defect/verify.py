r"""Exact verifier for the disproof of Dimca's Conjecture 3.8 (ARXM-30031, arXiv:2312.07591v2).

Counterexample pair over Z of degree d = 7 with identical pure-ADE isolated
singularities (3 x D_8, zero moduli, total Tjurina number tau = 24):
    C_1 : f_1(x, y, z) = z (x^3 - x y^2 + z^3) (x^3 - x y^2 + 2 z^3) = 0
    C_2 : f_2(x, y, z) = x y z (x^3 z + y^3 x + z^3 y) = 0

Verifies over exact Q / Z arithmetic (stdlib only, no bare asserts, no floats):
  1. Exact degree-7 expansions and symmetry of f_1 and f_2.
  2. Smoothness of every irreducible component (including explicit algebraic
     Nullstellensatz certificate 28 x^3 y^3 z^3 in J_{Q_4} for the Klein quartic)
     and membership of the 3 Q-rational singular points of each curve.
  3. Exact biholomorphic equivalence of every singular germ of C_1 and C_2 to the
     simple ADE normal form D_8: u (w^2 - u^6) = 0, plus exact local Tjurina ring
     dimension tau(D_8) = 8 and ideal containment m^8 subset (f_p, f_{p,s}, f_{p,t}).
  4. Explicit integer Jacobian syzygies rho_1 in D_0(f_1)_2 and rho_2 in D_0(f_2)_4,
     exact Z/7Z weight-graded block proof that D_0(f_2)_q = 0 for q = 1, 2, 3
     (checking a fixed sample determinant -49 and exact full-column Q-ranks of the
     weight-graded blocks), and full-matrix Q-rank checks
     confirming mdr(f_1) = 2 and mdr(f_2) = 4.
  5. Exact Hilbert functions over Q of M(f_i), S/I_{f_i}, and N(f_i) = I_{f_i}/J_{f_i}
     for k = 0..15, Castelnuovo-Mumford regularity bounds proving N(f_1)_k = 0
     for k >= 12 and N(f_2)_k = 0 for k >= 10, and cross-check against Dimca's
     Theorem 2.3 (thmN): nu(C_1) = 4 != 3 = nu(C_2).
"""

from fractions import Fraction
import math
import sys


def require(cond, msg):
    r"""Raise RuntimeError if cond is false (safe under python -O)."""
    if not cond:
        raise RuntimeError(f"Verification failed: {msg}")


# ---------------------------------------------------------------------------
# Exact multivariate polynomial arithmetic over Z / Q
# ---------------------------------------------------------------------------

def poly_clean(p):
    r"""Remove zero entries from a dict-represented polynomial."""
    return {k: v for k, v in p.items() if v != 0}


def poly_add(a, b, scale=1):
    r"""Compute a + scale * b."""
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, 0) + scale * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def poly_mul(a, b):
    r"""Multiply two dict-represented polynomials (3-tuples or 2-tuples)."""
    res = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            res[k] = res.get(k, 0) + va * vb
    return poly_clean(res)


def poly_pow(a, e):
    r"""Raise polynomial a to nonnegative integer power e."""
    if not a:
        return {}
    ndim = len(next(iter(a)))
    res = {(0,) * ndim: 1}
    base = dict(a)
    n = e
    while n > 0:
        if n & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        n >>= 1
    return res


def poly_diff(a, var):
    r"""Partial derivative with respect to coordinate index var."""
    res = {}
    for k, v in a.items():
        exp = k[var]
        if exp:
            nk = list(k)
            nk[var] = exp - 1
            res[tuple(nk)] = v * exp
    return poly_clean(res)


def poly_eval(a, pt):
    r"""Evaluate polynomial at tuple pt."""
    total = 0
    for k, v in a.items():
        term = v
        for x, e in zip(pt, k):
            if e:
                term *= x ** e
        total += term
    return total


def poly_homog_deg(a):
    r"""Return homogeneous degree of nonzero polynomial a, requiring homogeneity."""
    require(bool(a), "Zero polynomial has no homogeneous degree")
    degs = {sum(k) for k in a}
    require(len(degs) == 1, f"Polynomial is not homogeneous: degrees={degs}")
    return next(iter(degs))


def mons3(d):
    r"""All degree-d monomial exponent triples in lexicographic order."""
    return [(i, j, d - i - j) for i in range(d + 1) for j in range(d + 1 - i)]


def mons2_upto(dmax):
    r"""All 2-variable monomials (a, b) with a + b <= dmax in total-degree order."""
    return [(a, d - a) for d in range(dmax + 1) for a in range(d + 1)]


# ---------------------------------------------------------------------------
# Exact Q linear algebra
# ---------------------------------------------------------------------------

def matrix_rank_Q(rows):
    r"""Exact rank over Q via Gauss-Jordan elimination."""
    if not rows:
        return 0
    ncols = len(rows[0])
    mat = [[Fraction(x) for x in r] for r in rows]
    m = len(mat)
    rk = 0
    for c in range(ncols):
        piv = None
        for i in range(rk, m):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != rk:
            mat[rk], mat[piv] = mat[piv], mat[rk]
        pv = mat[rk][c]
        if pv != 1:
            mat[rk] = [x / pv for x in mat[rk]]
        for i in range(rk + 1, m):
            fac = mat[i][c]
            if fac != 0:
                row_r = mat[rk]
                row_i = mat[i]
                for k in range(c, ncols):
                    row_i[k] -= fac * row_r[k]
        rk += 1
    return rk


def det_3x3(m):
    r"""Exact determinant of a 3x3 matrix."""
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def syzygy_matrix_Q(f, d, q):
    r"""Build exact integer matrix of (a,b,c) |-> a*f_x + b*f_y + c*f_z in degree q."""
    fx, fy, fz = poly_diff(f, 0), poly_diff(f, 1), poly_diff(f, 2)
    mq = mons3(q)
    mt = mons3(q + d - 1)
    t_idx = {m: i for i, m in enumerate(mt)}
    rows = [[0] * len(mt) for _ in range(3 * len(mq))]
    row_i = 0
    for deriv in (fx, fy, fz):
        for m in mq:
            row = rows[row_i]
            for dm, dc in deriv.items():
                row[t_idx[(m[0] + dm[0], m[1] + dm[1], m[2] + dm[2])]] += dc
            row_i += 1
    return rows, len(mq), len(mt)


def dim_D0_and_Mf_Q(f, d, q):
    r"""Compute exact (dim D_0(f)_q, dim M(f)_{q+d-1}) over Q."""
    rows, nmq, nmt = syzygy_matrix_Q(f, d, q)
    rk = matrix_rank_Q(rows)
    return 3 * nmq - rk, nmt - rk


# ---------------------------------------------------------------------------
# Local Tjurina ring over Q[[s, t]]
# ---------------------------------------------------------------------------

def binom_expand(const, deg):
    r"""Coefficients of (const + s)^deg for powers s^0 .. s^deg."""
    res = [1]
    for _ in range(deg):
        nres = [0] * (len(res) + 1)
        for i, c in enumerate(res):
            nres[i] += c * const
            nres[i + 1] += c
        res = nres
    return res


def local_tjurina_engine(gens, max_deg=9):
    r"""Compute exact Q-basis of Q[[s,t]]/(gens) and certify m^8 subset (gens).

    Uses sparse exact Fraction row reduction on monomials of total degree <= max_deg.
    Requires that every monomial of degree 8 lies in the truncated ideal span,
    which by Nakayama's lemma proves m^8 subset (gens) in Q[[s,t]] and hence
    that the finite-dimensional quotient Q[[s,t]]/(gens) is computed with zero
    truncation error.
    """
    all_m = mons2_upto(max_deg)
    m_idx = {m: i for i, m in enumerate(all_m)}
    n_tot = len(all_m)
    pivots = {}

    def add_vec(vec):
        v = {k: Fraction(c) for k, c in vec.items() if c != 0}
        while v:
            c = min(v)
            if c in pivots:
                pv = pivots[c]
                fac = v[c]
                for k, val in pv.items():
                    nv = v.get(k, Fraction(0)) - fac * val
                    if nv != 0:
                        v[k] = nv
                    elif k in v:
                        del v[k]
            else:
                inv = Fraction(1) / v[c]
                pivots[c] = {k: val * inv for k, val in v.items()}
                return

    for g in gens:
        for (a, b) in all_m:
            vec = {}
            for (ga, gb), gc in g.items():
                if a + ga + b + gb <= max_deg:
                    idx = m_idx[(a + ga, b + gb)]
                    vec[idx] = vec.get(idx, 0) + gc
            if vec:
                add_vec(vec)

    free_cols = [i for i in range(n_tot) if i not in pivots]
    free_mons = [all_m[i] for i in free_cols]

    # Certify m^8 subset (gens) in Q[s,t]/m^{max_deg+1} (here max_deg = 9 >= 8).
    # In fact we check that EVERY monomial of degree 8 (and 9) is a pivot column
    # whose reduced row has ZERO support in degrees <= 7 (i.e. lies in the ideal
    # modulo m^{max_deg+1}). Since free_mons all have degree <= 6, every monomial
    # of degree 8 reduces to 0 mod (gens) + m^{max_deg+1}. By Nakayama's lemma,
    # m^8 subset (gens) + m^9 => m^8 subset (gens) in Q[[s,t]]!
    max_free_deg = max(a + b for (a, b) in free_mons)
    require(max_free_deg <= 6, f"Expected max basis degree <= 6, got {max_free_deg}")

    # Back-substitute pivots so each pivot row expresses e_c in terms of free_cols only
    # (for verifying m^8 subset (gens) + m^{max_deg+1} directly).
    for a in range(9):
        b = 8 - a
        col = m_idx[(a, b)]
        require(col in pivots, f"Degree-8 monomial s^{a} t^{b} not eliminated")
        # Check that reducing s^a t^b gives the zero vector in free_cols
        v = {col: Fraction(1)}
        for c in sorted(pivots):
            if c in v:
                fac = v[c]
                for k, val in pivots[c].items():
                    nv = v.get(k, Fraction(0)) - fac * val
                    if nv != 0:
                        v[k] = nv
                    elif k in v:
                        del v[k]
        require(
            all(v.get(fc, Fraction(0)) == 0 for fc in free_cols),
            f"Degree-8 monomial s^{a} t^{b} has nonzero residue mod ideal",
        )

    def reduce_poly(p2):
        v = {}
        for (a, b), c in p2.items():
            if a + b <= max_deg and c != 0:
                idx = m_idx[(a, b)]
                v[idx] = v.get(idx, Fraction(0)) + Fraction(c)
        for c in sorted(pivots):
            if c in v:
                fac = v[c]
                for k, val in pivots[c].items():
                    nv = v.get(k, Fraction(0)) - fac * val
                    if nv != 0:
                        v[k] = nv
                    elif k in v:
                        del v[k]
        return [v.get(fc, Fraction(0)) for fc in free_cols]

    return free_mons, reduce_poly


# ---------------------------------------------------------------------------
# Main verification stages
# ---------------------------------------------------------------------------

def main():
    r"""Run all exact algebraic verifications for C_1 and C_2."""
    # 1. Define f_1 and f_2 over Z
    L = {(0, 0, 1): 1}
    K1 = {(3, 0, 0): 1, (1, 2, 0): -1, (0, 0, 3): 1}
    K2 = {(3, 0, 0): 1, (1, 2, 0): -1, (0, 0, 3): 2}
    f1 = poly_mul(L, poly_mul(K1, K2))

    Q4 = {(3, 0, 1): 1, (1, 3, 0): 1, (0, 1, 3): 1}
    xyz = {(1, 1, 1): 1}
    f2 = poly_mul(xyz, Q4)

    require(poly_homog_deg(f1) == 7, "deg(f1) != 7")
    require(poly_homog_deg(f2) == 7, "deg(f2) != 7")
    require(
        f2 == {(4, 1, 2): 1, (2, 4, 1): 1, (1, 2, 4): 1},
        "f2 monomial expansion mismatch",
    )
    # Check cyclic symmetry of f_2: f_2(y, z, x) == f_2(x, y, z)
    f2_cyc = {(k[2], k[0], k[1]): v for k, v in f2.items()}
    require(f2_cyc == f2, "f2 is not cyclically symmetric")

    # 2. Smoothness of components & exact singular locus certificates
    # 2a. Klein quartic Q4 smoothness certificate:
    #     (y^3 - Q4_x)(z^3 - Q4_y)(x^3 - Q4_z) == -27 x^3 y^3 z^3,
    #     hence 28 x^3 y^3 z^3 = Q4_x*A + Q4_y*B + Q4_z*C in J_{Q4}.
    q4x, q4y, q4z = poly_diff(Q4, 0), poly_diff(Q4, 1), poly_diff(Q4, 2)
    t1 = poly_add({(0, 3, 0): 1}, q4x, -1)  # -3 x^2 z
    t2 = poly_add({(0, 0, 3): 1}, q4y, -1)  # -3 y^2 x
    t3 = poly_add({(3, 0, 0): 1}, q4z, -1)  # -3 z^2 y
    prod = poly_mul(poly_mul(t1, t2), t3)
    require(prod == {(3, 3, 3): -27}, "Klein smoothness identity failed")
    # Explicitly write 28 x^3 y^3 z^3 as an element of (q4x, q4y, q4z):
    # x^3 y^3 z^3 - (y^3 - q4x)(z^3 - q4y)(x^3 - q4z) = 28 x^3 y^3 z^3
    # = q4x * (z^3 x^3) + q4y * (y^3 - q4x) * x^3 + q4z * (y^3 - q4x) * (z^3 - q4y)
    comb = poly_add(
        poly_mul(q4x, {(3, 0, 3): 1}),
        poly_add(
            poly_mul(q4y, poly_mul(t1, {(3, 0, 0): 1})),
            poly_mul(q4z, poly_mul(t1, t2)),
        ),
    )
    require(comb == {(3, 3, 3): 28}, "Explicit Nullstellensatz certificate for Q4 failed")

    # 2b. Smoothness of K1 and K2:
    #     K_c = x^3 - x y^2 + c z^3 (c in {1, 2}).
    #     K_c,x = 3x^2 - y^2, K_c,y = -2xy, K_c,z = 3c z^2.
    #     Explicit Nullstellensatz certificates:
    #       6 x^3 = 2 x (3x^2 - y^2) - y (-2xy)
    #       2 y^3 = -2 y (3x^2 - y^2) - 3 x (-2xy)
    for c_val, Kc in [(1, K1), (2, K2)]:
        kx, ky, kz = poly_diff(Kc, 0), poly_diff(Kc, 1), poly_diff(Kc, 2)
        cert_x = poly_add(poly_mul({(1, 0, 0): 2}, kx), poly_mul({(0, 1, 0): -1}, ky))
        cert_y = poly_add(poly_mul({(0, 1, 0): -2}, kx), poly_mul({(1, 0, 0): -3}, ky))
        require(cert_x == {(3, 0, 0): 6}, f"K{c_val} x^3 certificate failed")
        require(cert_y == {(0, 3, 0): 2}, f"K{c_val} y^3 certificate failed")
        require(kz == {(0, 0, 2): 3 * c_val}, f"K{c_val} z^2 certificate failed")

    # Check gradients vanish at the 3 singular points of C_1 and C_2
    pts1 = [(0, 1, 0), (1, 1, 0), (1, -1, 0)]
    pts2 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for pt in pts1:
        require(poly_eval(f1, pt) == 0, f"f1({pt}) != 0")
        for v in range(3):
            require(poly_eval(poly_diff(f1, v), pt) == 0, f"grad f1({pt}) != 0")
    for pt in pts2:
        require(poly_eval(f2, pt) == 0, f"f2({pt}) != 0")
        for v in range(3):
            require(poly_eval(poly_diff(f2, v), pt) == 0, f"grad f2({pt}) != 0")

    # 3. Exact biholomorphic equivalence to D_8: u (w^2 - u^6) = 0
    # 3a. Local expansions of C_1 at p1=(0:1:0), p2=(1:1:0), p3=(1:-1:0)
    def to_local_C1(F, pt_idx):
        res = {}
        for (a, b, c), coeff in F.items():
            if pt_idx == 0:  # x=s, y=1, z=t
                res[(a, c)] = res.get((a, c), 0) + coeff
            elif pt_idx == 1:  # x=1, y=1+s, z=t
                for i, bc in enumerate(binom_expand(1, b)):
                    res[(i, c)] = res.get((i, c), 0) + coeff * bc
            else:  # x=1, y=-1+s, z=t
                for i, bc in enumerate(binom_expand(-1, b)):
                    res[(i, c)] = res.get((i, c), 0) + coeff * bc
        return poly_clean(res)

    for idx in range(3):
        floc = to_local_C1(f1, idx)
        k1loc = to_local_C1(K1, idx)
        # u = t, w = 2*K1_loc + t^3 => 4*f1_loc = 4*t*K1*(K1 + t^3) = u*(w^2 - u^6)
        u_poly = {(0, 1): 1}
        w_poly = poly_add(poly_mul({(0, 0): 2}, k1loc), {(0, 3): 1})
        # Check Jacobian at (0, 0): du = dt, dw = 2*(dK1/ds)(0,0)*ds + ...
        dw_ds0 = poly_eval(poly_diff(w_poly, 0), (0, 0))
        require(dw_ds0 != 0, f"C1 chart {idx} Jacobian vanishes")
        rhs = poly_mul(u_poly, poly_add(poly_pow(w_poly, 2), poly_pow(u_poly, 6), -1))
        lhs = poly_mul({(0, 0): 4}, floc)
        require(lhs == rhs, f"C1 exact D8 normal form identity failed at p{idx+1}")

    # 3b. Local identity for C_2 at (0:0:1) (z=1):
    #     4 (1 + x y^2) f_2(x, y, 1) == x (2 (1 + x y^2) y + x^3)^2 - x^7
    f2_loc = {(4, 1): 1, (2, 4): 1, (1, 2): 1}
    one_plus = {(0, 0): 1, (1, 2): 1}
    lhs2 = poly_mul(poly_mul({(0, 0): 4}, one_plus), f2_loc)
    inner = poly_add(poly_mul(poly_mul({(0, 0): 2}, one_plus), {(0, 1): 1}), {(3, 0): 1})
    rhs2 = poly_add(poly_mul({(1, 0): 1}, poly_pow(inner, 2)), {(7, 0): -1})
    require(lhs2 == rhs2, "C2 exact D8 clearing-denominators identity failed")
    # Polynomial contact normal form used in the Lean file (no roots needed):
    #   E * F = U (W^2 - U^6), E = 4(1 + s t^2), U = s, W = 2(1 + s t^2) t + s^3,
    #   Jacobian of (U, W) at 0 is det [[1, 0], [0, 2]] = 2, E(0) = 4.
    W2 = inner
    require(poly_eval(W2, (0, 0)) == 0, "C2 W(0) != 0")
    jac2 = (poly_eval(poly_diff({(1, 0): 1}, 0), (0, 0)) * poly_eval(poly_diff(W2, 1), (0, 0))
            - poly_eval(poly_diff({(1, 0): 1}, 1), (0, 0)) * poly_eval(poly_diff(W2, 0), (0, 0)))
    require(jac2 == 2, f"C2 chart Jacobian {jac2} != 2")
    # The three charts of C_2 used in Lean give the same local equation:
    #   f_2(1, s, t), f_2(t, 1, s), f_2(s, t, 1).
    for chart in ((lambda s, t: (1, s, t)), (lambda s, t: (t, 1, s)), (lambda s, t: (s, t, 1))):
        loc = {}
        for (a, b, c), v in f2.items():
            ex = [0, 0]
            for e, slot in zip((a, b, c), chart("s", "t")):
                if slot == "s":
                    ex[0] += e
                elif slot == "t":
                    ex[1] += e
            loc[tuple(ex)] = loc.get(tuple(ex), 0) + v
        require(poly_clean(loc) == f2_loc, "C2 chart local equation mismatch")

    # 4. Local Tjurina rings over Q[[s, t]]: dim = 8 and m^8 subset J_{f, p}
    reds1 = []
    for idx in range(3):
        fl = to_local_C1(f1, idx)
        basis, red = local_tjurina_engine([fl, poly_diff(fl, 0), poly_diff(fl, 1)], max_deg=9)
        require(len(basis) == 8, f"C1 tau(p{idx+1}) = {len(basis)} != 8")
        reds1.append(red)

    basis2, red2 = local_tjurina_engine(
        [f2_loc, poly_diff(f2_loc, 0), poly_diff(f2_loc, 1)], max_deg=9
    )
    require(len(basis2) == 8, f"C2 tau((0:0:1)) = {len(basis2)} != 8")
    tau_C1 = 3 * 8
    tau_C2 = 3 * 8
    require(tau_C1 == 24 and tau_C2 == 24, "Total Tjurina number mismatch")

    # 5. Explicit Jacobian syzygies and Z/7Z block proof for D_0(f_2)
    # 5a. Explicit degree-2 syzygy of f_1: rho_1 = (2xy, 3x^2 - y^2, 0)
    f1x, f1y, f1z = poly_diff(f1, 0), poly_diff(f1, 1), poly_diff(f1, 2)
    rho1_a = {(1, 1, 0): 2}
    rho1_b = {(2, 0, 0): 3, (0, 2, 0): -1}
    syz1_check = poly_add(poly_mul(rho1_a, f1x), poly_mul(rho1_b, f1y))
    require(syz1_check == {}, "rho_1 is not in D_0(f_1)_2")

    # 5b. Explicit degree-4 syzygy of f_2: rho_2 = (-x^4 - 2 x y z^2, y^2 z^2, 2 x^3 z)
    f2x, f2y, f2z = poly_diff(f2, 0), poly_diff(f2, 1), poly_diff(f2, 2)
    rho2_a = {(4, 0, 0): -1, (1, 1, 2): -2}
    rho2_b = {(0, 2, 2): 1}
    rho2_c = {(3, 0, 1): 2}
    syz2_check = poly_add(
        poly_add(poly_mul(rho2_a, f2x), poly_mul(rho2_b, f2y)),
        poly_mul(rho2_c, f2z),
    )
    require(syz2_check == {}, "rho_2 is not in D_0(f_2)_4")

    # 5c. Exact Z/7Z weight-graded block verification for D_0(f_2)_q (q = 1, 2, 3)
    circ = [[1, 2, 4], [2, 4, 1], [4, 1, 2]]
    require(det_3x3(circ) == -49, "Circulant 3x3 determinant != -49")

    def wt7(m):
        return (m[0] + 2 * m[1] + 4 * m[2]) % 7

    for m in f2:
        require(wt7(m) == 0, f"f2 monomial {m} does not have weight 0 mod 7")

    derivs2 = (f2x, f2y, f2z)
    for q in (1, 2, 3):
        total_vars = 0
        for r in range(7):
            vars_r = []
            for di, w_req in ((0, (r + 1) % 7), (1, (r + 2) % 7), (2, (r + 4) % 7)):
                for m in mons3(q):
                    if wt7(m) == w_req:
                        vars_r.append((di, m))
            targs_r = [m for m in mons3(q + 6) if wt7(m) == r]
            t_idx = {m: i for i, m in enumerate(targs_r)}
            rows_r = [[0] * len(targs_r) for _ in range(len(vars_r))]
            for j, (di, m) in enumerate(vars_r):
                for dm, dc in derivs2[di].items():
                    tm = (m[0] + dm[0], m[1] + dm[1], m[2] + dm[2])
                    rows_r[j][t_idx[tm]] += dc
            rk = matrix_rank_Q(rows_r)
            require(
                rk == len(vars_r),
                f"Z/7Z block (q={q}, r={r}) not full rank: {rk} != {len(vars_r)}",
            )
            total_vars += len(vars_r)
        require(total_vars == 3 * len(mons3(q)), f"Z/7Z partition count mismatch at q={q}")

    # 5d. Full-matrix Q-rank verification of D_0(f_i)_q for q = 1..4
    d0_f1 = [dim_D0_and_Mf_Q(f1, 7, q)[0] for q in range(1, 5)]
    d0_f2 = [dim_D0_and_Mf_Q(f2, 7, q)[0] for q in range(1, 5)]
    require(d0_f1 == [0, 1, 3, 6], f"Unexpected dim D_0(f_1)_{{1..4}} = {d0_f1}")
    require(d0_f2 == [0, 0, 0, 3], f"Unexpected dim D_0(f_2)_{{1..4}} = {d0_f2}")
    mdr_f1 = 2
    mdr_f2 = 4

    # 6. Exact Hilbert functions of M(f_i), S/I_{f_i}, and N(f_i) over Q for k = 0..15
    mf1, si1, nf1 = [], [], []
    mf2, si2, nf2 = [], [], []
    for k in range(16):
        mk = mons3(k)
        # dim M(f_i)_k
        if k < 6:
            m1_k = len(mk)
            m2_k = len(mk)
        else:
            m1_k = dim_D0_and_Mf_Q(f1, 7, k - 6)[1]
            m2_k = dim_D0_and_Mf_Q(f2, 7, k - 6)[1]

        # dim (S/I_{f_1})_k via local Tjurina evaluation at p1, p2, p3
        ev1 = []
        for m in mk:
            vec = []
            for pi in range(3):
                vec.extend(reds1[pi](to_local_C1({m: 1}, pi)))
            ev1.append(vec)
        s1_k = matrix_rank_Q(ev1)

        # dim (S/I_{f_2})_k via cyclic local Tjurina evaluation at (0:0:1), (1:0:0), (0:1:0)
        ev2 = []
        for (a, b, c) in mk:
            ev2.append(red2({(a, b): 1}) + red2({(b, c): 1}) + red2({(c, a): 1}))
        s2_k = matrix_rank_Q(ev2)

        mf1.append(m1_k)
        si1.append(s1_k)
        nf1.append(m1_k - s1_k)
        mf2.append(m2_k)
        si2.append(s2_k)
        nf2.append(m2_k - s2_k)

    expected_nf1 = [0, 0, 0, 0, 1, 3, 4, 4, 4, 4, 3, 1, 0, 0, 0, 0]
    expected_nf2 = [0, 0, 0, 0, 0, 0, 1, 3, 3, 1, 0, 0, 0, 0, 0, 0]
    require(nf1 == expected_nf1, f"Unexpected n(f_1) = {nf1}")
    require(nf2 == expected_nf2, f"Unexpected n(f_2) = {nf2}")

    # Verify Palindromic symmetry n(f)_k = n(f)_{15-k} (T = 3(7-2) = 15)
    for k in range(16):
        require(nf1[k] == nf1[15 - k], f"Symmetry failed for f1 at k={k}")
        require(nf2[k] == nf2[15 - k], f"Symmetry failed for f2 at k={k}")

    # Verify Castelnuovo-Mumford regularity triggers:
    #   C_1: dim(S/I_{f_1})_8 == 24 => 9-regular => I_{f_1, k+1} = S_1 * I_{f_1, k} for k >= 9.
    #        Combined with nf1[12] == 0 => N(f_1)_k == 0 for all k >= 12.
    #   C_2: dim(S/I_{f_2})_6 == 24 => 7-regular => I_{f_2, k+1} = S_1 * I_{f_2, k} for k >= 7.
    #        Combined with nf2[10] == 0 => N(f_2)_k == 0 for all k >= 10.
    require(si1[8] == 24 and nf1[12] == 0, "CM-regularity check failed for C_1")
    require(si2[6] == 24 and nf2[10] == 0, "CM-regularity check failed for C_2")

    nu_C1_direct = max(nf1)
    nu_C2_direct = max(nf2)
    require(nu_C1_direct == 4, f"Expected nu(C_1) = 4, got {nu_C1_direct}")
    require(nu_C2_direct == 3, f"Expected nu(C_2) = 3, got {nu_C2_direct}")

    # Cross-check against Dimca Theorem 2.3 (thmN) for d = 7:
    #   (1) r < d/2 = 3.5: nu = (d-1)^2 - r(d-1-r) - tau
    #   (2) r >= (d-2)/2 = 2.5: nu = ceil(3/4 * (d-1)^2) - tau
    d = 7
    nu_C1_thmN = (d - 1) ** 2 - mdr_f1 * (d - 1 - mdr_f1) - tau_C1
    nu_C2_thmN = math.ceil(Fraction(3, 4) * (d - 1) ** 2) - tau_C2
    require(nu_C1_thmN == nu_C1_direct == 4, "Theorem 2.3 mismatch for C_1")
    require(nu_C2_thmN == nu_C2_direct == 3, "Theorem 2.3 mismatch for C_2")
    require(nu_C1_direct != nu_C2_direct, "nu(C_1) == nu(C_2)")

    print("ALL CHECKS PASSED")
    print(f"  deg(C_1) = deg(C_2) = {d}")
    print(f"  Singularities of C_1 and C_2: 3 x D_8 (pure ADE, zero moduli, tau = {tau_C1})")
    print(f"  mdr(f_1) = {mdr_f1}, dim D_0(f_1)_{{1..4}} = {d0_f1}")
    print(f"  mdr(f_2) = {mdr_f2}, dim D_0(f_2)_{{1..4}} = {d0_f2}")
    print(f"  n(f_1)_{{0..15}} = {nf1}  =>  nu(C_1) = {nu_C1_direct}")
    print(f"  n(f_2)_{{0..15}} = {nf2}  =>  nu(C_2) = {nu_C2_direct}")
    print("  Conclusion: Conjecture 3.8 (conj1G) of arXiv:2312.07591v2 is FALSE.")


if __name__ == "__main__":
    main()
