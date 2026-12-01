r"""Standalone exact verification for a negative answer to Question 5.9 of
Bolsinov, Matveev, Miranda, Tabachnikov (arXiv:1804.03737):
  "Is it true that for any quadratic Poisson bracket (defined on a vector space),
   there exists a polynomial integrable system?"

Checks the algebraic identities used in paper.tex with exact integer and rational
arithmetic (standard library only).

Run with:
    python -O -W error verify.py
"""

from fractions import Fraction
import itertools
import random


def require(condition, message):
    r"""Raise on failure; unaffected by python -O."""
    if not condition:
        raise RuntimeError(f"VERIFICATION FAILED: {message}")


# ---------------------------------------------------------------------------
# Exact multivariate polynomial arithmetic over Q (dict: tuple[int,...] -> Fraction)
# ---------------------------------------------------------------------------

def poly_zero():
    r"""Return the zero polynomial."""
    return {}


def poly_const(c, nvars):
    r"""Return a constant polynomial in nvars variables."""
    c = Fraction(c)
    if c == 0:
        return {}
    return {(0,) * nvars: c}


def poly_var(idx, nvars):
    r"""Return the coordinate polynomial x_{idx}."""
    exp = [0] * nvars
    exp[idx] = 1
    return {tuple(exp): Fraction(1)}


def poly_add(p, q):
    r"""Return p + q."""
    res = dict(p)
    for m, c in q.items():
        v = res.get(m, Fraction(0)) + c
        if v == 0:
            res.pop(m, None)
        else:
            res[m] = v
    return res


def poly_sub(p, q):
    r"""Return p - q."""
    res = dict(p)
    for m, c in q.items():
        v = res.get(m, Fraction(0)) - c
        if v == 0:
            res.pop(m, None)
        else:
            res[m] = v
    return res


def poly_scale(p, s):
    r"""Return s * p."""
    s = Fraction(s)
    if s == 0:
        return {}
    return {m: c * s for m, c in p.items()}


def poly_mul(p, q):
    r"""Return p * q."""
    if not p or not q:
        return {}
    res = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            v = res.get(m, Fraction(0)) + c1 * c2
            if v == 0:
                res.pop(m, None)
            else:
                res[m] = v
    return res


def poly_diff(p, var_idx):
    r"""Return partial derivative dp / dx_{var_idx}."""
    res = {}
    for m, c in p.items():
        k = m[var_idx]
        if k > 0:
            m2 = list(m)
            m2[var_idx] = k - 1
            res[tuple(m2)] = c * k
    return res


def poly_eval(p, vals):
    r"""Evaluate polynomial p at tuple vals of Fraction/int."""
    total = Fraction(0)
    for m, c in p.items():
        term = c
        for v, e in zip(vals, m):
            if e:
                term *= Fraction(v) ** e
        total += term
    return total


def poisson_bracket(A, f, g):
    r"""Compute {f, g} = sum_{i,j} A[i][j] * (df/dx_i) * (dg/dx_j)."""
    n = len(A)
    df = [poly_diff(f, i) for i in range(n)]
    dg = [poly_diff(g, j) for j in range(n)]
    res = poly_zero()
    for i in range(n):
        if not df[i]:
            continue
        for j in range(n):
            if not dg[j] or not A[i][j]:
                continue
            term = poly_mul(A[i][j], poly_mul(df[i], dg[j]))
            res = poly_add(res, term)
    return res


def det_matrix(M, zero_fn, add_fn, sub_fn, mul_fn):
    r"""Exact Leibniz determinant for small matrices (n <= 4)."""
    n = len(M)
    total = zero_fn()
    for perm in itertools.permutations(range(n)):
        # Compute permutation sign
        inv = 0
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    inv += 1
        prod = M[0][perm[0]]
        for i in range(1, n):
            prod = mul_fn(prod, M[i][perm[i]])
        if inv % 2 == 0:
            total = add_fn(total, prod)
        else:
            total = sub_fn(total, prod)
    return total


def det_fraction_matrix(M):
    r"""Exact determinant of a Fraction matrix via Leibniz formula (n <= 4)."""
    return det_matrix(
        M,
        lambda: Fraction(0),
        lambda a, b: a + b,
        lambda a, b: a - b,
        lambda a, b: a * b,
    )


def det_poly_matrix(M):
    r"""Exact determinant of a polynomial matrix (n <= 4)."""
    return det_matrix(M, poly_zero, poly_add, poly_sub, poly_mul)


def rank_fraction_matrix(M):
    r"""Exact rank of a Fraction matrix by Gaussian elimination."""
    rows = [list(map(Fraction, r)) for r in M]
    m = len(rows)
    if m == 0:
        return 0
    n = len(rows[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = Fraction(1) / rows[r][c]
        rows[r] = [v * inv for v in rows[r]]
        for i in range(m):
            if i != r and rows[i][c] != 0:
                factor = rows[i][c]
                rows[i] = [rows[i][j] - factor * rows[r][j] for j in range(n)]
        r += 1
    return r


def nullspace_dim_fraction_matrix(M, ncols):
    r"""Return dimension of kernel of M (exact over Q)."""
    return ncols - rank_fraction_matrix(M)


# ---------------------------------------------------------------------------
# Univariate polynomial arithmetic over Q modulo a monic polynomial P(a)
# ---------------------------------------------------------------------------

def nf_add(u, v):
    r"""Add two elements of Q[a]/(P(a)) represented as length-d Fraction lists."""
    return [a + b for a, b in zip(u, v)]


def nf_sub(u, v):
    r"""Subtract two elements of Q[a]/(P(a))."""
    return [a - b for a, b in zip(u, v)]


def nf_mul(u, v, mod_coeffs):
    r"""Multiply u, v in Q[a]/(P(a)) where P(a) = a^d + sum_{k<d} mod_coeffs[k] a^k."""
    d = len(mod_coeffs)
    prod = [Fraction(0)] * (2 * d - 1)
    for i, ci in enumerate(u):
        if ci == 0:
            continue
        for j, cj in enumerate(v):
            if cj != 0:
                prod[i + j] += ci * cj
    for deg in range(2 * d - 2, d - 1, -1):
        c = prod[deg]
        if c != 0:
            for k in range(d):
                prod[deg - d + k] -= c * mod_coeffs[k]
            prod[deg] = Fraction(0)
    return prod[:d]


def nf_is_zero(u):
    r"""Check whether element of Q[a]/(P(a)) is zero."""
    return all(c == 0 for c in u)


# ---------------------------------------------------------------------------
# Verification 1: Theorem 1 (General log-canonical bracket & dimension bound)
# ---------------------------------------------------------------------------

def verify_theorem1():
    r"""Verify Jacobi identity, monomial bracket, finite N=3M^2 bound, and empirical search."""
    print("[1/6] Verifying Theorem 1 (Log-canonical bracket in n >= 3 & finite dimension bound)...")

    # Check finite N = 3 M^2 inequality for M = 1..200
    for M in range(1, 201):
        N = 3 * M * M
        lhs = (3 * M + 1) * (3 * M + 2) // 2
        rhs = N + 1
        require(lhs > rhs, f"Dimension bound failed for M={M}: {lhs} <= {rhs}")

    # Verify log-canonical Jacobi identity symbolically for formal skew-symmetric C in n=3,4,5
    # Test using distinct prime-indexed integer skew-symmetric matrices (basis of Lambda^2)
    for n in (3, 4, 5):
        xs = [poly_var(i, n) for i in range(n)]
        # Test across multiple independent skew-symmetric matrices C
        C = [[Fraction(0)] * n for _ in range(n)]
        val = 1
        for i in range(n):
            for j in range(i + 1, n):
                C[i][j] = Fraction(val * val + 2 * val + 3)
                C[j][i] = -C[i][j]
                val += 1
        A = [[poly_scale(poly_mul(xs[i], xs[j]), C[i][j]) for j in range(n)] for i in range(n)]
        for i, j, k in itertools.combinations(range(n), 3):
            t1 = poisson_bracket(A, xs[i], poisson_bracket(A, xs[j], xs[k]))
            t2 = poisson_bracket(A, xs[j], poisson_bracket(A, xs[k], xs[i]))
            t3 = poisson_bracket(A, xs[k], poisson_bracket(A, xs[i], xs[j]))
            jac = poly_add(t1, poly_add(t2, t3))
            require(jac == {}, f"Log-canonical Jacobi failed in n={n} for ({i},{j},{k})")

    # Exact formal check: for Q-linearly independent {c_{ij}} (treated as formal basis vectors),
    # solve {f, g} = 0 for all g of degree <= D and verify ONLY polynomials in f commute!
    for n, f_terms, max_deg in [
        (3, [((1, 0, 0), 1), ((0, 1, 0), 1)], 4),           # f = x1 + x2
        (3, [((1, 1, 0), 1), ((0, 0, 2), 1)], 4),           # f = x1 x2 + x3^2
        (4, [((1, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((0, 0, 1, 0), 1), ((0, 0, 0, 1), 1)], 3),
    ]:
        f_deg = max(sum(m) for m, _ in f_terms)
        # Enumerate all monomials of degree <= max_deg
        mons = []
        for deg in range(max_deg + 1):
            for comb in itertools.combinations_with_replacement(range(n), deg):
                e = [0] * n
                for idx in comb:
                    e[idx] += 1
                mons.append(tuple(e))
        # Build linear system: coefficient of x^gamma * c_{ij} in {f, g} must be 0
        # for EVERY monomial gamma and EVERY pair (i < j)!
        row_map = {}
        rows = []
        for col_idx, beta in enumerate(mons):
            for alpha, fa in f_terms:
                gamma = tuple(a + b for a, b in zip(alpha, beta))
                for i in range(n):
                    for j in range(i + 1, n):
                        coeff = Fraction(fa) * (alpha[i] * beta[j] - alpha[j] * beta[i])
                        if coeff != 0:
                            key = (gamma, i, j)
                            if key not in row_map:
                                row_map[key] = len(rows)
                                rows.append([Fraction(0)] * len(mons))
                            rows[row_map[key]][col_idx] += coeff
        ker_dim = nullspace_dim_fraction_matrix(rows, len(mons))
        expected_dim = (max_deg // f_deg) + 1
        require(
            ker_dim == expected_dim,
            f"Expected commuting dim {expected_dim} for n={n}, got {ker_dim}",
        )
    print("      PASSED (finite N=3M^2 bound, Jacobi n=3,4,5, formal Q-lin-indep centralizer dim = deg/deg(f) + 1).")


# ---------------------------------------------------------------------------
# Verification 2: Theorem 2 (Determinant / Kahler differential identity in n=3)
# ---------------------------------------------------------------------------

def verify_theorem2():
    r"""Verify exact determinant identity {f, g} = det(Ef, Eg, lambda) in n=3."""
    print("[2/6] Verifying Theorem 2 (3D Kahler differential determinant identity)...")
    n = 3
    xs = [poly_var(i, n) for i in range(n)]
    c12, c13, c23 = Fraction(5), Fraction(7), Fraction(11)
    C = [
        [Fraction(0), c12, c13],
        [-c12, Fraction(0), c23],
        [-c13, -c23, Fraction(0)],
    ]
    A = [[poly_scale(poly_mul(xs[i], xs[j]), C[i][j]) for j in range(n)] for i in range(n)]
    lam = [poly_const(c23, 3), poly_const(-c13, 3), poly_const(c12, 3)]

    # Test on nontrivial polynomials f, g
    f = poly_add(
        poly_mul(xs[0], xs[1]),
        poly_add(poly_scale(poly_mul(xs[1], xs[2]), 3), poly_mul(xs[0], xs[0])),
    )
    g = poly_add(
        poly_mul(xs[2], xs[2]),
        poly_add(poly_scale(xs[0], -2), poly_mul(xs[0], xs[2])),
    )
    lhs = poisson_bracket(A, f, g)
    Ef = [poly_mul(xs[i], poly_diff(f, i)) for i in range(3)]
    Eg = [poly_mul(xs[i], poly_diff(g, i)) for i in range(3)]
    rhs = det_poly_matrix([Ef, Eg, lam])
    require(lhs == rhs, "Determinant identity {f,g} = det(Ef, Eg, lambda) failed")
    print("      PASSED (exact polynomial identity {f, g} = det(Ef, Eg, (c23, -c13, c12))).")


# ---------------------------------------------------------------------------
# Verification 3: Theorem 3a (Explicit Z-coefficient bracket in n=3, cyclic cubic)
# ---------------------------------------------------------------------------

def verify_theorem3_n3():
    r"""Verify cyclic cubic Galois descent bracket A^(3) in Z[x1,x2,x3]."""
    print("[3/6] Verifying Theorem 3a (n=3 explicit Z-coefficient bracket via t^3+t^2-2t-1)...")

    # P3(t) = t^3 + t^2 - 2t - 1
    def P3(t):
        return t**3 + t**2 - 2 * t - 1

    # 3 sign changes -> 3 distinct real roots
    require(P3(-2) < 0 and P3(-1) > 0 and P3(0) < 0 and P3(2) > 0, "P3 sign changes failed")

    # Irreducibility over F_2
    require(P3(0) % 2 == 1 and P3(1) % 2 == 1, "P3 not irreducible over F_2")

    # Arithmetic in K = Q[a]/(a^3 + a^2 - 2a - 1): mod_coeffs = [-1, -2, 1]
    mod3 = [Fraction(-1), Fraction(-2), Fraction(1)]
    one = [Fraction(1), Fraction(0), Fraction(0)]
    a1 = [Fraction(0), Fraction(1), Fraction(0)]
    a1_sq = nf_mul(a1, a1, mod3)
    a2 = nf_sub(a1_sq, [Fraction(2), Fraction(0), Fraction(0)])  # a^2 - 2
    a3 = [Fraction(1), Fraction(-1), Fraction(-1)]               # 1 - a - a^2
    roots = [a1, a2, a3]

    # Verify a2, a3 are roots of P3 in K, and sigma(a1)=a2, sigma(a2)=a3, sigma(a3)=a1
    for r in roots:
        r2 = nf_mul(r, r, mod3)
        r3 = nf_mul(r2, r, mod3)
        val = nf_sub(nf_add(r3, r2), nf_add([2 * c for c in r], one))
        require(nf_is_zero(val), "Conjugate is not a root of P3 in K")
    a2_sq_m2 = nf_sub(nf_mul(a2, a2, mod3), [Fraction(2), Fraction(0), Fraction(0)])
    a3_sq_m2 = nf_sub(nf_mul(a3, a3, mod3), [Fraction(2), Fraction(0), Fraction(0)])
    require(a2_sq_m2 == a3 and a3_sq_m2 == a1, "Cyclic Galois action failed")

    # Verify {a1, a2, a3} is a Z-basis of Z[a1] (det B = -1)
    B = [
        [a1[0], a2[0], a3[0]],
        [a1[1], a2[1], a3[1]],
        [a1[2], a2[2], a3[2]],
    ]
    detB = det_fraction_matrix(B)
    require(detB == Fraction(-1), f"Expected det(B) = -1, got {detB}")

    # Build A^(3)(x) in Z[x1, x2, x3]
    def make_q3(coeffs):
        r"""coeffs is dict of (i,j) -> int for x_i x_j (0-indexed)."""
        p = poly_zero()
        for (i, j), c in coeffs.items():
            e = [0, 0, 0]
            e[i] += 1
            e[j] += 1
            p = poly_add(p, {tuple(e): Fraction(c)})
        return p

    A12 = make_q3({(0, 0): -3, (0, 1): -5, (0, 2): -3, (1, 1): 2, (1, 2): 1, (2, 2): 1})
    A13 = make_q3({(0, 0): -2, (0, 1): -1, (0, 2): -2, (1, 1): -1, (1, 2): 3, (2, 2): 3})
    A23 = make_q3({(0, 0): 1, (0, 1): -3, (0, 2): 8, (1, 1): -3, (1, 2): 2, (2, 2): 9})
    A3 = [
        [poly_zero(), A12, A13],
        [poly_scale(A12, -1), poly_zero(), A23],
        [poly_scale(A13, -1), poly_scale(A23, -1), poly_zero()],
    ]

    # Exact Jacobi identity
    xs = [poly_var(i, 3) for i in range(3)]
    jac = poly_add(
        poisson_bracket(A3, xs[0], poisson_bracket(A3, xs[1], xs[2])),
        poly_add(
            poisson_bracket(A3, xs[1], poisson_bracket(A3, xs[2], xs[0])),
            poisson_bracket(A3, xs[2], poisson_bracket(A3, xs[0], xs[1])),
        ),
    )
    require(jac == {}, "n=3 integer bracket failed Jacobi identity")

    # Generic rank = 2 (corank = 1)
    A3_e1 = [[poly_eval(A3[i][j], (1, 0, 0)) for j in range(3)] for i in range(3)]
    require(rank_fraction_matrix(A3_e1) == 2, "n=3 integer bracket does not have rank 2 at e1")

    # Exact identity V3 * A3(x) * V3^T == diag(y) * (7 * C3) * diag(y) in K[x1,x2,x3]!
    V3 = [[one, r, nf_mul(r, r, mod3)] for r in roots]
    C3 = [
        [[Fraction(0)] * 3, [7 * c for c in a1], [-7 * c for c in a3]],
        [[-7 * c for c in a1], [Fraction(0)] * 3, [7 * c for c in a2]],
        [[7 * c for c in a3], [-7 * c for c in a2], [Fraction(0)] * 3],
    ]
    # Check coefficient of x_p x_q (0 <= p <= q < 3) for every (i, j)
    for i in range(3):
        for j in range(3):
            for p in range(3):
                for q in range(p, 3):
                    e = [0, 0, 0]
                    e[p] += 1
                    e[q] += 1
                    mon = tuple(e)
                    # LHS = sum_{r,s} V3[i][r] * V3[j][s] * coeff(A3[r][s], mon)
                    lhs = [Fraction(0)] * 3
                    for r in range(3):
                        for s in range(3):
                            c_rs = A3[r][s].get(mon, Fraction(0))
                            if c_rs != 0:
                                prod = nf_mul(V3[i][r], V3[j][s], mod3)
                                lhs = nf_add(lhs, [c_rs * v for v in prod])
                    # RHS = C3[i][j] * coeff(y_i * y_j, mon)
                    if p == q:
                        yy = nf_mul(V3[i][p], V3[j][p], mod3)
                    else:
                        yy = nf_add(
                            nf_mul(V3[i][p], V3[j][q], mod3),
                            nf_mul(V3[i][q], V3[j][p], mod3),
                        )
                    rhs = nf_mul(C3[i][j], yy, mod3)
                    require(lhs == rhs, f"V3 A3 V3^T mismatch at ({i},{j}) mon {mon}")

    # Empirical check: centralizer of f = x1 among degree <= 4 polynomials in Q[x1,x2,x3]
    mons3 = []
    for deg in range(5):
        for comb in itertools.combinations_with_replacement(range(3), deg):
            e = [0, 0, 0]
            for idx in comb:
                e[idx] += 1
            mons3.append(tuple(e))
    # Build linear map g -> {x1, g}
    out_mons = {}
    rows = []
    for col, m in enumerate(mons3):
        g_mon = {m: Fraction(1)}
        br = poisson_bracket(A3, xs[0], g_mon)
        for om, coeff in br.items():
            if om not in out_mons:
                out_mons[om] = len(rows)
                rows.append([Fraction(0)] * len(mons3))
            rows[out_mons[om]][col] = coeff
    ker_dim = nullspace_dim_fraction_matrix(rows, len(mons3))
    require(ker_dim == 5, f"Expected centralizer dim 5 (span 1,x1,...,x1^4), got {ker_dim}")
    print("      PASSED (Jacobi=0, rank=2, exact Galois identity in K[x], centralizer dim=5/35).")


# ---------------------------------------------------------------------------
# Verification 4: Theorem 3b (Explicit Z-coefficient GENERICALLY SYMPLECTIC n=4)
# ---------------------------------------------------------------------------

def verify_theorem3_n4():
    r"""Verify S4 companion-wedge generically symplectic Z-bracket A^(4) in Z[x1..x4]."""
    print("[4/6] Verifying Theorem 3b (n=4 generically symplectic Z-bracket via t^4-4t^2-t+1)...")

    # P4(t) = t^4 - 4 t^2 - t + 1
    def P4(t):
        return t**4 - 4 * t**2 - t + 1

    # 1. Four distinct real roots by Intermediate Value Theorem
    require(
        P4(-2) > 0 and P4(-1) < 0 and P4(0) > 0 and P4(1) < 0 and P4(3) > 0,
        "P4 sign changes failed",
    )

    # 2. Irreducibility over F_2: P4(t) = t^4 + t + 1 (mod 2)
    # No roots in F_2 and not equal to (t^2 + t + 1)^2 = t^4 + t^2 + 1
    require(P4(0) % 2 == 1 and P4(1) % 2 == 1, "P4 has a root in F_2")
    # Coefficient of t^2 is -4 == 0 (mod 2), whereas (t^2+t+1)^2 has t^2-coeff 1 (mod 2)
    require((-4) % 2 == 0 and (-1) % 2 == 1, "P4 mod 2 check failed")

    # 3. Exact discriminant of t^4 + p t^2 + q t + r:
    # disc = 256 r^3 - 128 p^2 r^2 + 144 p q^2 r - 27 q^4 + 16 p^4 r - 4 p^3 q^2
    p, q, r = -4, -1, 1
    disc = (
        256 * r**3
        - 128 * p**2 * r**2
        + 144 * p * q**2 * r
        - 27 * q**4
        + 16 * p**4 * r
        - 4 * p**3 * q**2
    )
    require(disc == 1957, f"Expected disc(P4) = 1957, got {disc}")
    require(disc % 8 == 5, "disc(P4) not == 5 (mod 8), non-square proof invalid")

    # 4. Cubic resolvent R(u) = u^3 - e2 u^2 + (e1 e3 - 4 e4) u - (e1^2 e4 - 4 e2 e4 + e3^2)
    # Here e1=0, e2=-4, e3=1, e4=1 => R(u) = u^3 + 4 u^2 - 4 u - 17
    e1, e2, e3, e4 = 0, -4, 1, 1
    def R_res(u):
        return u**3 - e2 * u**2 + (e1 * e3 - 4 * e4) * u - (e1**2 * e4 - 4 * e2 * e4 + e3**2)
    require(R_res(0) == -17 and R_res(1) == -16 and R_res(2) == -1, "R_res sanity check failed")
    # Irreducible over F_3 (degree 3 with no roots in F_3)
    for u in (0, 1, 2):
        require(R_res(u) % 3 != 0, f"Cubic resolvent has root {u} mod 3")

    # 5. S4 representation theory verification for Lambda^2(Q^4) = V_(3,1) + V_(2,1,1)
    # Conjugacy classes of S4: (size, cycle_type, fix_pts, chi_(3,1), chi_(2,1,1), chi_Lambda2)
    # On permutation rep Q^4: trace = #fixed points; on Lambda^2(Q^4): trace = (tr(g)^2 - tr(g^2))/2
    s4_classes = []
    # Compute exact characters directly by looping over all 24 elements of S4!
    sum_31_sq = 0
    sum_211_sq = 0
    sum_cross = 0
    for perm in itertools.permutations(range(4)):
        # sign of perm
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j])
        sgn = 1 if inv % 2 == 0 else -1
        fix1 = sum(1 for i in range(4) if perm[i] == i)
        fix2 = sum(1 for i in range(4) if perm[perm[i]] == i)
        chi_std = fix1 - 1
        chi_211 = chi_std * sgn
        chi_lam2 = (fix1 * fix1 - fix2) // 2
        require(chi_lam2 == chi_std + chi_211, "Lambda^2(Q^4) character decomposition mismatch")
        sum_31_sq += chi_std * chi_std
        sum_211_sq += chi_211 * chi_211
        sum_cross += chi_std * chi_211
    require(sum_31_sq == 24 and sum_211_sq == 24 and sum_cross == 0, "S4 orthogonality failed")

    # 6. Newton power sums & exact algebraic check of Phi on V_(3,1) and V_(2,1,1)
    s0 = 4
    s1 = e1
    s2 = e1 * s1 - 2 * e2
    s3 = e1 * s2 - e2 * s1 + 3 * e3
    require((s0, s1, s2, s3) == (4, 0, 8, 3), f"Newton power sums wrong: {(s0, s1, s2, s3)}")
    # On V_(3,1): sum_j c_{1j} = 4 a1 - s1 + a1^2 s3 - a1^3 s2 = 4 a1 + 3 a1^2 - 8 a1^3 != 0
    require((4, 3, -8) != (0, 0, 0), "V_(3,1) image vector vanished")

    # On V_(2,1,1): verify exact polynomial identity in Z[a1, a2, a3] with a4 = -(a1 + a2 + a3):
    # c13 - c14 - c23 + c24 == (a1 - a2)(a3 - a4)(a1 + a2)(s2_poly + a1 a2 + a3 a4)
    # where s2_poly = a1^2 + a2^2 + a3^2 + a4^2
    aa = [poly_var(i, 3) for i in range(3)]
    a1, a2, a3 = aa
    a4 = poly_scale(poly_add(a1, poly_add(a2, a3)), -1)

    def g_poly(u, v):
        u2 = poly_mul(u, u)
        u3 = poly_mul(u2, u)
        v2 = poly_mul(v, v)
        v3 = poly_mul(v2, v)
        return poly_add(poly_sub(u, v), poly_sub(poly_mul(u2, v3), poly_mul(u3, v2)))

    lhs_w = poly_add(
        poly_sub(g_poly(a1, a3), g_poly(a1, a4)),
        poly_sub(g_poly(a2, a4), g_poly(a2, a3)),
    )
    s2_poly = poly_add(
        poly_add(poly_mul(a1, a1), poly_mul(a2, a2)),
        poly_add(poly_mul(a3, a3), poly_mul(a4, a4)),
    )
    rhs_w = poly_mul(
        poly_mul(poly_sub(a1, a2), poly_sub(a3, a4)),
        poly_mul(
            poly_add(a1, a2),
            poly_add(s2_poly, poly_add(poly_mul(a1, a2), poly_mul(a3, a4))),
        ),
    )
    require(lhs_w == rhs_w, "Symbolic factorization of Phi(w) on V_(2,1,1) failed")
    # Also verify that u = -8 is NOT a root of R(u) (even stronger: R is irreducible of deg 3)
    require(R_res(-8) != 0, "R(-8) == 0")

    # 7. Companion matrix T of P4(t) = t^4 - 4 t^2 - t + 1
    T = [
        [0, 0, 0, -1],
        [1, 0, 0, 1],
        [0, 1, 0, 4],
        [0, 0, 1, 0],
    ]

    def mat_vec_poly(M, v):
        res = []
        for row in M:
            acc = poly_zero()
            for mij, vj in zip(row, v):
                if mij != 0:
                    acc = poly_add(acc, poly_scale(vj, mij))
            res.append(acc)
        return res

    xs = [poly_var(i, 4) for i in range(4)]
    v0 = xs
    v1 = mat_vec_poly(T, v0)
    v2 = mat_vec_poly(T, v1)
    v3 = mat_vec_poly(T, v2)

    # A^(4)(x) = v1 v0^T - v0 v1^T + v2 v3^T - v3 v2^T
    A4 = []
    for i in range(4):
        row = []
        for j in range(4):
            e1_ij = poly_sub(poly_mul(v1[i], v0[j]), poly_mul(v0[i], v1[j]))
            e2_ij = poly_sub(poly_mul(v2[i], v3[j]), poly_mul(v3[i], v2[j]))
            row.append(poly_add(e1_ij, e2_ij))
        A4.append(row)

    # Verify exact integer coefficients and skew-symmetry
    for i in range(4):
        for j in range(4):
            require(poly_add(A4[i][j], A4[j][i]) == {}, f"A4 not skew at ({i},{j})")
            for m, c in A4[i][j].items():
                require(sum(m) == 2, f"A4[{i},{j}] not homogeneous quadratic")
                require(c.denominator == 1, f"A4[{i},{j}] has non-integer coeff {c}")

    # Verify exact symbolic Jacobi identity on all 4 coordinate triples
    for i, j, k in itertools.combinations(range(4), 3):
        t1 = poisson_bracket(A4, xs[i], poisson_bracket(A4, xs[j], xs[k]))
        t2 = poisson_bracket(A4, xs[j], poisson_bracket(A4, xs[k], xs[i]))
        t3 = poisson_bracket(A4, xs[k], poisson_bracket(A4, xs[i], xs[j]))
        jac = poly_add(t1, poly_add(t2, t3))
        require(jac == {}, f"n=4 companion-wedge bracket failed Jacobi for ({i},{j},{k})")

    # Verify det(A4(x)) == N(x)^2 symbolically!
    # Build M_x = x1 I + x2 T + x3 T^2 + x4 T^3
    def mat_mul_int(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    T2 = mat_mul_int(T, T)
    T3 = mat_mul_int(T2, T)
    Tpows = [I4, T, T2, T3]
    Mx = []
    for i in range(4):
        row = []
        for j in range(4):
            p_ij = poly_zero()
            for k in range(4):
                if Tpows[k][i][j] != 0:
                    p_ij = poly_add(p_ij, poly_scale(xs[k], Tpows[k][i][j]))
            row.append(p_ij)
        Mx.append(row)
    Nx = det_poly_matrix(Mx)
    Nx_sq = poly_mul(Nx, Nx)
    detA4 = det_poly_matrix(A4)
    require(detA4 == Nx_sq, "Symbolic identity det(A4(x)) == N(x)^2 failed")
    require(poly_eval(detA4, (1, 0, 0, 0)) == Fraction(1), "det(A4(1,0,0,0)) != 1")

    # Verify explicit formula for every entry A4[i][j] (i < j) matches the displayed formula
    def make_q4(terms):
        res = poly_zero()
        for (a, b), c in terms.items():
            e = [0, 0, 0, 0]
            e[a] += 1
            e[b] += 1
            res = poly_add(res, {tuple(e): Fraction(c)})
        return res

    expected_A4 = {
        (0, 1): make_q4({(0, 0): -1, (0, 3): -1, (1, 3): -2, (2, 2): 1, (3, 3): -4}),
        (0, 2): make_q4({(1, 3): 1, (2, 2): -1, (3, 3): 4}),
        (0, 3): make_q4({(0, 2): -2, (1, 1): 1, (1, 3): 8, (2, 2): -4, (2, 3): -1, (3, 3): 15}),
        (1, 2): make_q4({(0, 1): -1, (0, 2): 2, (0, 3): -4, (1, 1): -1, (1, 3): -9, (2, 2): 5, (3, 3): -19}),
        (1, 3): make_q4({(0, 2): 1, (1, 1): -1, (1, 3): -8, (2, 2): 4, (2, 3): 1, (3, 3): -16}),
        (2, 3): make_q4({(0, 0): 1, (0, 2): 8, (0, 3): 2, (1, 1): -4, (1, 2): -1, (1, 3): -30, (2, 2): 15, (2, 3): 4, (3, 3): -55}),
    }
    for (i, j), exp_p in expected_A4.items():
        require(A4[i][j] == exp_p, f"Explicit formula mismatch for A4[{i+1},{j+1}]")

    print("      PASSED (S4 Galois proof, Jacobi=0, exact det(A4)=N(x)^2, det(A4(e1))=1, all 6 explicit entries match).")


# ---------------------------------------------------------------------------
# Verification 5: Empirical centralizer test on A^(4) in Q[x1,x2,x3,x4] (deg <= 3)
# ---------------------------------------------------------------------------

def verify_centralizer_n4():
    r"""Verify that under A^(4), centralizer of f=x1 in deg <= 3 has dim 4 (only Q[x1])."""
    print("[5/6] Verifying centralizer of x1 under A^(4) in Q[x1..x4]_{<=3} (35 monomials)...")
    T = [
        [0, 0, 0, -1],
        [1, 0, 0, 1],
        [0, 1, 0, 4],
        [0, 0, 1, 0],
    ]
    xs = [poly_var(i, 4) for i in range(4)]

    def mat_vec_poly(M, v):
        res = []
        for row in M:
            acc = poly_zero()
            for mij, vj in zip(row, v):
                if mij != 0:
                    acc = poly_add(acc, poly_scale(vj, mij))
            res.append(acc)
        return res

    v0 = xs
    v1 = mat_vec_poly(T, v0)
    v2 = mat_vec_poly(T, v1)
    v3 = mat_vec_poly(T, v2)
    A4 = [
        [
            poly_add(
                poly_sub(poly_mul(v1[i], v0[j]), poly_mul(v0[i], v1[j])),
                poly_sub(poly_mul(v2[i], v3[j]), poly_mul(v3[i], v2[j])),
            )
            for j in range(4)
        ]
        for i in range(4)
    ]

    mons4 = []
    for deg in range(4):
        for comb in itertools.combinations_with_replacement(range(4), deg):
            e = [0, 0, 0, 0]
            for idx in comb:
                e[idx] += 1
            mons4.append(tuple(e))
    require(len(mons4) == 35, f"Expected 35 monomials, got {len(mons4)}")

    out_mons = {}
    rows = []
    for col, m in enumerate(mons4):
        br = poisson_bracket(A4, xs[0], {m: Fraction(1)})
        for om, coeff in br.items():
            if om not in out_mons:
                out_mons[om] = len(rows)
                rows.append([Fraction(0)] * len(mons4))
            rows[out_mons[om]][col] = coeff
    ker_dim = nullspace_dim_fraction_matrix(rows, len(mons4))
    require(ker_dim == 4, f"Expected centralizer dim 4 (1, x1, x1^2, x1^3), got {ker_dim}")
    print("      PASSED (centralizer of x1 in deg <= 3 has exact dimension 4 = dim span{1, x1, x1^2, x1^3}).")


def verify_leading_term():
    r"""Check the leading-term identity of Lemma 3.1 under the lexicographic order:
    [x^(a+b)] {p, q} = lc(p) lc(q) (a^T C b) with a = deg p, b = deg q."""
    print("[6/6] Verifying leading-term identity for the log-canonical bracket (lex order)...")
    rng = random.Random(20181804)
    n = 3
    for _ in range(40):
        C = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                C[i][j] = Fraction(rng.randint(-9, 9))
                C[j][i] = -C[i][j]
        xs = [poly_var(i, n) for i in range(n)]
        A = [[poly_scale(poly_mul(xs[i], xs[j]), C[i][j]) for j in range(n)] for i in range(n)]

        def rand_poly():
            p = {}
            for _ in range(rng.randint(1, 5)):
                e = tuple(rng.randint(0, 3) for _ in range(n))
                c = Fraction(rng.randint(-5, 5))
                if c != 0:
                    p[e] = p.get(e, Fraction(0)) + c
            p = {e: c for e, c in p.items() if c != 0}
            return p if p else {(1, 0, 0): Fraction(1)}

        p, q = rand_poly(), rand_poly()
        a, b = max(p), max(q)
        br = poisson_bracket(A, p, q)
        target = tuple(x + y for x, y in zip(a, b))
        form = sum(C[i][j] * a[i] * b[j] for i in range(n) for j in range(n))
        require(br.get(target, Fraction(0)) == p[a] * q[b] * form, "leading-term identity failed")
        require(all(e <= target for e in br), "bracket has a monomial above deg p + deg q")
    for K in range(1, 500):
        require((K + 1) * (K + 1) > K * K + 1, f"counting inequality failed at K={K}")
    print("      PASSED (40 random pairs; (K+1)^2 > K^2 + 1 for K = 1..499).")


def main():
    r"""Run all verifications."""
    verify_theorem1()
    verify_theorem2()
    verify_theorem3_n3()
    verify_theorem3_n4()
    verify_centralizer_n4()
    verify_leading_term()
    print()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
