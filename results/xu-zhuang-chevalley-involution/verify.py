r"""Standalone stdlib-only verifier for Strike #U77 (ARXM-30105 / arXiv:2601.15576v2).

Checks finite computational certificates for the disproof of Problem 30(3) (Strong graded Chevalley
involution conjecture) of Chenyang Xu and Ziquan Zhuang, "Open problems in
K-stability of Fano varieties" (arXiv:2601.15576v2, Section 3.1, p. 11):
  1. Group theory, automorphism exhaustion (for Gamma_{7,3} and Gamma_{5,4}),
     unitary representation checks, and absence of pseudoreflections on six
     explicit members of the family Gamma_{p,d} = Z/pZ \rtimes_{r0} Z/d^2Z
     (d >= 3, d | (p - 1)), covering both weights r = 2 (odd d, Gamma_{7,3})
     and r = 1 (even d, Gamma_{5,4}).
  2. Exact integer monomial-orbit computation of the bigraded Hilbert series
     (up to degree 12) and exact symbolic polynomial algebra over Z[omega]
     (omega^2 + omega + 1 = 0) for X_{7,3} = C^6 / Gamma_{7,3}, including
     explicit invariants in degrees 2, 4, 5, 6, Poisson brackets with the
     Hamiltonian h = x1*y1 + x2*y2 + x3*y3, and the quaternionic conjugation rho.
  3. Checks of the Dimension 4 positive threshold construction on five explicit
     representatives spanning the four projective classes D_n, A_4, S_4, A_5 in U(2).
  4. Exact permutation-group verification of the centerless simple counterexample
     M_{11} (|M_{11}| = 7920, Z(M_{11}) = 1, non-real 11-cycle classes 11A != 11B).
"""

import cmath
import math
from collections import deque


def require(cond: bool, msg: str) -> None:
    r"""Raise AssertionError when cond is false (safe under python -O)."""
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Exact arithmetic in Z[omega], where omega^2 + omega + 1 = 0
# Represented as pair (a, b) meaning a + b * omega with a, b in int.
# ---------------------------------------------------------------------------

def w_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def w_sub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def w_mul(u, v):
    a, b = u
    c, d = v
    # (a + b w)(c + d w) = ac + (ad + bc) w + bd (-1 - w)
    return (a * c - b * d, a * d + b * c - b * d)


def w_conj(u):
    # conj(a + b w) = a + b w^2 = a + b (-1 - w) = (a - b) - b w
    a, b = u
    return (a - b, -b)


def w_pow(e: int):
    e = e % 3
    if e == 0:
        return (1, 0)
    if e == 1:
        return (0, 1)
    return (-1, -1)


W_ZERO = (0, 0)
W_ONE = (1, 0)


# Polynomials in Z[omega][x0, x1, x2, y0, y1, y2] as dict: 6-tuple -> (a, b)
def poly_clean(p):
    return {k: v for k, v in p.items() if v != W_ZERO}


def poly_add(p, q):
    res = dict(p)
    for k, v in q.items():
        res[k] = w_add(res.get(k, W_ZERO), v)
    return poly_clean(res)


def poly_scale(p, scalar):
    return poly_clean({k: w_mul(v, scalar) for k, v in p.items()})


def poly_mul(p, q):
    res = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = tuple(k1[i] + k2[i] for i in range(6))
            res[k] = w_add(res.get(k, W_ZERO), w_mul(v1, v2))
    return poly_clean(res)


def poly_deriv(p, var_idx: int):
    res = {}
    for k, v in p.items():
        e = k[var_idx]
        if e > 0:
            nk = list(k)
            nk[var_idx] = e - 1
            nk_t = tuple(nk)
            res[nk_t] = w_add(res.get(nk_t, W_ZERO), w_mul((e, 0), v))
    return poly_clean(res)


def poly_poisson(p, q):
    r"""Canonical Poisson bracket {p, q} = sum_{i=0}^2 (dp/dx_i dq/dy_i - dp/dy_i dq/dx_i)."""
    res = {}
    for i in range(3):
        t1 = poly_mul(poly_deriv(p, i), poly_deriv(q, i + 3))
        t2 = poly_mul(poly_deriv(p, i + 3), poly_deriv(q, i))
        res = poly_add(res, poly_add(t1, poly_scale(t2, (-1, 0))))
    return poly_clean(res)


def poly_act_b_73(p):
    r"""Exact action of generator b of Gamma_{7,3} on C[x0,x1,x2,y0,y1,y2].

    b.x0 = w^{-1} x2, b.x1 = x0, b.x2 = x1;
    b.y0 = w y2,      b.y1 = y0, b.y2 = y1.
    """
    res = {}
    for (i0, i1, i2, j0, j1, j2), v in p.items():
        nk = (i1, i2, i0, j1, j2, j0)
        factor = w_pow(-i0 + j0)
        res[nk] = w_add(res.get(nk, W_ZERO), w_mul(v, factor))
    return poly_clean(res)


def poly_is_a_invariant_73(p) -> bool:
    r"""Exact check of a-invariance: -(i0 + 2 i1 + 4 i2) + (j0 + 2 j1 + 4 j2) == 0 mod 7."""
    for (i0, i1, i2, j0, j1, j2) in p:
        exp = (-(i0 + 2 * i1 + 4 * i2) + (j0 + 2 * j1 + 4 * j2)) % 7
        if exp != 0:
            return False
    return True


def poly_rho_73(p):
    r"""Exact C-antilinear quaternionic conjugation rho(x_k) = -y_k, rho(y_k) = x_k."""
    res = {}
    for (i0, i1, i2, j0, j1, j2), v in p.items():
        nk = (j0, j1, j2, i0, i1, i2)
        sign = (-1, 0) if ((i0 + i1 + i2) % 2 == 1) else (1, 0)
        res[nk] = w_add(res.get(nk, W_ZERO), w_mul(w_conj(v), sign))
    return poly_clean(res)


# ---------------------------------------------------------------------------
# Matrix helpers (complex, small dimensions d <= 6)
# ---------------------------------------------------------------------------

def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_pow(A, e: int):
    n = len(A)
    res = [[(1.0 + 0j) if i == j else 0j for j in range(n)] for i in range(n)]
    base = A
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_conj(A):
    return [[x.conjugate() for x in row] for row in A]


def mat_dagger(A):
    n = len(A)
    return [[A[j][i].conjugate() for j in range(n)] for i in range(n)]


def mat_diff(A, B) -> float:
    return max(abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A)))


def mat_id(n: int):
    return [[(1.0 + 0j) if i == j else 0j for j in range(n)] for i in range(n)]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def rank_complex(M, tol: float = 1e-7) -> int:
    r"""Gaussian elimination rank of a square complex matrix."""
    n = len(M)
    A = [list(row) for row in M]
    r = 0
    for col in range(n):
        piv = max(range(r, n), key=lambda i: abs(A[i][col]))
        if abs(A[piv][col]) < tol:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][col]
        for i in range(r + 1, n):
            fac = A[i][col] / pv
            if abs(fac) > tol:
                for j in range(col, n):
                    A[i][j] -= fac * A[r][j]
        r += 1
    return r


# ---------------------------------------------------------------------------
# Section 1: Infinite Counterexample Family Gamma_{p,d}
# ---------------------------------------------------------------------------

def verify_gamma_family_member(p: int, d: int, r0: int, exhaustive_aut: bool = False):
    r"""Verify all group-theoretic and representation-theoretic claims for Gamma_{p,d}."""
    require(d >= 3 and (p - 1) % d == 0, f"Invalid parameters ({p}, {d})")
    for k in range(1, d):
        require(pow(r0, k, p) != 1, f"r0={r0} has order < {d} mod {p}")
    require(pow(r0, d, p) == 1, f"r0={r0} does not satisfy r0^d = 1 mod {p}")

    n_b = d * d
    order = p * n_b

    def g_mul(x, y):
        return ((x[0] + y[0] * pow(r0, x[1], p)) % p, (x[1] + y[1]) % n_b)

    def g_inv(x):
        inv_j = (-x[1]) % n_b
        inv_i = (-x[0] * pow(r0, inv_j, p)) % p
        return (inv_i, inv_j)

    def g_pow(x, e: int):
        res = (0, 0)
        for _ in range(e):
            res = g_mul(res, x)
        return res

    elems = [(i, j) for i in range(p) for j in range(n_b)]
    require(len(elems) == order, "Group order mismatch")

    # Verify inverse law for all elements
    for x in elems:
        require(g_mul(x, g_inv(x)) == (0, 0), f"Inverse failed for {x}")
        require(g_mul(g_inv(x), x) == (0, 0), f"Left inverse failed for {x}")

    # Verify commutator subgroup [G, G] == <a> and center Z(G) == <b^d>
    comm_gens = set()
    for x in elems:
        for y in elems:
            c = g_mul(g_mul(x, y), g_mul(g_inv(x), g_inv(y)))
            comm_gens.add(c)
    expected_comm = {(i, 0) for i in range(p)}
    require(comm_gens == expected_comm, f"[G, G] mismatch for ({p},{d})")

    center = [x for x in elems if all(g_mul(x, y) == g_mul(y, x) for y in [(1, 0), (0, 1)])]
    expected_center = [(0, d * u) for u in range(d)]
    require(set(center) == set(expected_center), f"Z(G) mismatch for ({p},{d})")

    z_elem = (0, d)
    z_inv = g_inv(z_elem)
    require(z_elem != z_inv, "z must have order d >= 3 so z != z^{-1}")

    # Exhaustive automorphism group enumeration when requested
    if exhaustive_aut:
        orders = {}
        for x in elems:
            cur = (0, 0)
            for k in range(1, order + 1):
                cur = g_mul(cur, x)
                if cur == (0, 0):
                    orders[x] = k
                    break
        cand_A = [x for x in elems if orders[x] == p]
        cand_B = [x for x in elems if orders[x] == n_b]
        auts = []
        for A in cand_A:
            Ar = g_pow(A, r0)
            for B in cand_B:
                if g_mul(B, A) == g_mul(Ar, B):
                    # Verify surjectivity
                    gen = set()
                    Ai = (0, 0)
                    for _ in range(p):
                        Bj = (0, 0)
                        for _ in range(n_b):
                            gen.add(g_mul(Ai, Bj))
                            Bj = g_mul(Bj, B)
                        Ai = g_mul(Ai, A)
                    if len(gen) == order:
                        auts.append((A, B))
        expected_aut_size = p * (p - 1) * d
        require(len(auts) == expected_aut_size, f"|Aut| mismatch: {len(auts)} vs {expected_aut_size}")
        for A, B in auts:
            alpha_z = g_pow(B, d)
            require(alpha_z == z_elem, f"Automorphism {(A, B)} did not fix z!")
    else:
        # Verify the arithmetic condition for all s with gcd(s, d^2) = 1 and r0^s = r0 mod p
        valid_s = [s for s in range(1, n_b) if math.gcd(s, n_b) == 1 and pow(r0, s, p) == r0 % p]
        require(len(valid_s) == d, f"Expected {d} valid exponents s, got {len(valid_s)}")
        for s in valid_s:
            require(s % d == 1, f"s={s} not congruent to 1 mod {d}")
            for j in range(p):
                require(g_pow((j, s), d) == z_elem, f"Aut (j={j}, s={s}) failed to fix z")

    # Build explicit d x d unitary representation rho_W
    zp = cmath.exp(2j * math.pi / p)
    zd = cmath.exp(2j * math.pi / d)
    Ma = [[(zp ** pow(r0, i, p)) if i == j else 0j for j in range(d)] for i in range(d)]
    Mb = [[0j] * d for _ in range(d)]
    for i in range(d - 1):
        Mb[i][i + 1] = 1.0 + 0j
    Mb[d - 1][0] = zd

    Id = mat_id(d)
    require(mat_diff(mat_mul(Ma, mat_dagger(Ma)), Id) < 1e-11, "Ma not unitary")
    require(mat_diff(mat_mul(Mb, mat_dagger(Mb)), Id) < 1e-11, "Mb not unitary")
    require(mat_diff(mat_pow(Ma, p), Id) < 1e-11, "Ma^p != I")
    require(mat_diff(mat_pow(Mb, n_b), Id) < 1e-11, "Mb^{d^2} != I")
    require(mat_diff(mat_mul(mat_mul(Mb, Ma), mat_pow(Mb, n_b - 1)), mat_pow(Ma, r0)) < 1e-11,
            "b a b^{-1} != a^{r0}")

    # Verify rho_W(z) = zd * I_d
    Mz = mat_pow(Mb, d)
    zd_Id = [[zd if i == j else 0j for j in range(d)] for i in range(d)]
    require(mat_diff(Mz, zd_Id) < 1e-11, "rho_W(z) != zd * I_d")

    # Precompute powers for fast group iteration
    Ma_pows = [mat_pow(Ma, i) for i in range(p)]
    Mb_pows = [mat_pow(Mb, j) for j in range(n_b)]

    sum_abs2 = 0.0
    sum_sym2_Wstar = 0j
    has_minus_I = False
    neg_Id = [[-Id[r][c] for c in range(d)] for r in range(d)]
    char_table = {}

    for i in range(p):
        for j in range(n_b):
            M = mat_mul(Ma_pows[i], Mb_pows[j])
            tr = mat_trace(M)
            char_table[(i, j)] = tr
            tr2 = mat_trace(mat_mul(M, M))
            sum_abs2 += abs(tr) ** 2
            sum_sym2_Wstar += (tr.conjugate() ** 2 + tr2.conjugate()) / 2.0
            if (i, j) != (0, 0):
                require(abs(tr - d) > 1e-6, f"rho_W not faithful at {(i, j)}")
                # Check no pseudoreflections on V = W + W*:
                # codim_C(V^g) = rank(I - M) + rank(I - conj(M)) = 2 * rank(I - M) >= 2
                I_minus_M = [[Id[r][c] - M[r][c] for c in range(d)] for r in range(d)]
                rk = rank_complex(I_minus_M)
                require(2 * rk >= 2, f"Pseudoreflection found at {(i, j)}")
                if mat_diff(M, neg_Id) < 1e-8:
                    has_minus_I = True

    require(abs(sum_abs2 / order - 1.0) < 1e-8, "rho_W is not irreducible")
    require(abs(sum_sym2_Wstar / order) < 1e-8, "(Sym^2 W*)^G != 0")
    require(has_minus_I == (d % 2 == 0), f"-I_V presence mismatch for d={d}")

    # For exhaustive_aut, directly confirm <chi_{W^alpha}, chi_{W*}> == 0 for every alpha in Aut(G)
    if exhaustive_aut:
        for A, B in auts:
            inner = 0j
            Ai = (0, 0)
            for i in range(p):
                Bj = (0, 0)
                for j in range(n_b):
                    ag = g_mul(Ai, Bj)
                    # <chi_{W^alpha}, chi_{W*}> = (1/|G|) sum chi_W(alpha(g)) * conj(chi_{W*}(g))
                    #                            = (1/|G|) sum chi_W(alpha(g)) * chi_W(g)
                    inner += char_table[ag] * char_table[(i, j)]
                    Bj = g_mul(Bj, B)
                Ai = g_mul(Ai, A)
            require(abs(inner / order) < 1e-6, f"W^alpha ~ W* for alpha={(A, B)}!")

    return {
        "p": p,
        "d": d,
        "r0": r0,
        "order": order,
        "dim_X": 2 * d,
        "weight_r": 1 if has_minus_I else 2,
        "aut_size": p * (p - 1) * d,
    }


# ---------------------------------------------------------------------------
# Section 2: Exact Molien Hilbert series & Symbolic Z[omega] algebra for X_{7,3}
# ---------------------------------------------------------------------------

def verify_x73_invariants_and_poisson():
    r"""Verify Molien bigraded Hilbert series and exact Z[omega] invariants for X_{7,3}."""
    p, d, r0, n_b = 7, 3, 2, 9
    zp = cmath.exp(2j * math.pi / p)
    zd = cmath.exp(2j * math.pi / d)
    Ma = [[(zp ** pow(r0, i, p)) if i == j else 0j for j in range(3)] for i in range(3)]
    # Exact integer monomial-orbit computation of bigraded Hilbert series of R = C[x,y]^{Gamma_{7,3}}
    # Action on coordinates:
    #   a: (x1,x2,x3,y1,y2,y3) -> (z^6 x1, z^5 x2, z^3 x3, z^1 y1, z^2 y2, z^4 y3) (z = e^{2pi i/7})
    #   b: (x1,x2,x3,y1,y2,y3) -> (x2, x3, w x1, y2, y3, w^2 y1) (w = e^{2pi i/3}, dual uses w^2)
    #   z = b^3: multiplies x_j by w and y_j by w^2.
    # A monomial x1^a1 x2^a2 x3^a3 y1^b1 y2^b2 y3^b3 is:
    #   - a-invariant iff (a1 - b1) + 2*(a2 - b2) + 4*(a3 - b3) == 0 (mod 7)
    #   - z-invariant iff (a1 + a2 + a3) - (b1 + b2 + b3) == 0 (mod 3)
    # On the a- and z-invariant monomials, b^3 = id, so b partitions them into 3-orbits
    # (each contributing 1 invariant) and fixed points a1=a2=a3, b1=b2=b3 (invariant iff a1 == b1 mod 3).
    deg_lim = 12
    int_dims = {}
    for deg in range(deg_lim + 1):
        seen_orbits = set()
        for a1 in range(deg + 1):
            for a2 in range(deg + 1 - a1):
                for a3 in range(deg + 1 - a1 - a2):
                    rem = deg - a1 - a2 - a3
                    for b1 in range(rem + 1):
                        for b2 in range(rem + 1 - b1):
                            b3 = rem - b1 - b2
                            if ((a1 - b1) + 2 * (a2 - b2) + 4 * (a3 - b3)) % 7 != 0:
                                continue
                            m = (a1 + a2 + a3) - (b1 + b2 + b3)
                            if m % 3 != 0:
                                continue
                            t0 = (a1, a2, a3, b1, b2, b3)
                            t1 = (a2, a3, a1, b2, b3, b1)
                            t2 = (a3, a1, a2, b3, b1, b2)
                            canon = min(t0, t1, t2)
                            if canon in seen_orbits:
                                continue
                            seen_orbits.add(canon)
                            if t0 == t1:
                                if (a3 - b3) % 3 != 0:
                                    continue
                            int_dims[(deg, m)] = int_dims.get((deg, m), 0) + 1

    # Verify weight symmetry dim R_{d, m} == dim R_{d, -m} for all d <= 12
    for (deg, m), iv in int_dims.items():
        require(int_dims.get((deg, -m), 0) == iv, f"Weight asymmetry at ({deg}, {m})")

    # Verify exact low-degree totals
    expected_totals = {0: 1, 1: 0, 2: 1, 3: 0, 4: 2, 5: 4, 6: 8, 7: 12, 8: 21, 9: 32, 10: 47}
    for deg, exp_tot in expected_totals.items():
        got = sum(v for (dg, _), v in int_dims.items() if dg == deg)
        require(got == exp_tot, f"dim R_{deg} mismatch: got {got}, expected {exp_tot}")

    # Verify primitive grading: R_2 != 0 and R_5 != 0 => gcd(2, 5) = 1
    require(math.gcd(2, 5) == 1 and int_dims[(2, 0)] == 1 and int_dims[(5, 3)] == 2,
            "Primitive grading check failed")

    # Exact symbolic polynomials over Z[omega]
    h = {(1, 0, 0, 1, 0, 0): W_ONE, (0, 1, 0, 0, 1, 0): W_ONE, (0, 0, 1, 0, 0, 1): W_ONE}
    f5_p1 = {(0, 0, 4, 0, 1, 0): W_ONE, (0, 4, 0, 1, 0, 0): W_ONE, (4, 0, 0, 0, 0, 1): w_pow(1)}
    f5_p2 = {(1, 1, 2, 0, 0, 1): W_ONE, (1, 2, 1, 0, 1, 0): w_pow(2), (2, 1, 1, 1, 0, 0): w_pow(1)}
    f5_m1 = {(0, 0, 1, 4, 0, 0): W_ONE, (0, 1, 0, 0, 0, 4): w_pow(1), (1, 0, 0, 0, 4, 0): w_pow(1)}
    f5_m2 = {(0, 0, 1, 1, 1, 2): W_ONE, (0, 1, 0, 1, 2, 1): w_pow(1), (1, 0, 0, 2, 1, 1): w_pow(2)}
    P_plus = {(5, 1, 0, 0, 0, 0): W_ONE, (0, 5, 1, 0, 0, 0): W_ONE, (1, 0, 5, 0, 0, 0): w_pow(1)}
    P_minus = {(0, 0, 0, 5, 1, 0): W_ONE, (0, 0, 0, 0, 5, 1): W_ONE, (0, 0, 0, 1, 0, 5): w_pow(2)}

    polys = [
        ("h", h, 2, 0),
        ("f5_p1", f5_p1, 5, 3),
        ("f5_p2", f5_p2, 5, 3),
        ("f5_m1", f5_m1, 5, -3),
        ("f5_m2", f5_m2, 5, -3),
        ("P_plus", P_plus, 6, 6),
        ("P_minus", P_minus, 6, -6),
    ]

    for name, poly, deg, m_tilde in polys:
        require(poly_is_a_invariant_73(poly), f"{name} is not a-invariant")
        require(poly_act_b_73(poly) == poly, f"{name} is not b-invariant")
        # Check homogeneous degree and T_tilde weight
        for exps in poly:
            require(sum(exps) == deg, f"{name} degree mismatch")
            require(sum(exps[:3]) - sum(exps[3:]) == m_tilde, f"{name} weight mismatch")
        # Check exact Poisson bracket {h, poly} = -m_tilde * poly
        br = poly_poisson(h, poly)
        expected_br = poly_scale(poly, (-m_tilde, 0))
        require(br == expected_br, f"{{h, {name}}} != {-m_tilde} * {name}")
        # Check quaternionic conjugation rho: rho(poly) is Gamma-invariant,
        # rho^2(poly) = (-1)^deg * poly, and rho({h, poly}) = {rho(h), rho(poly)}
        rpoly = poly_rho_73(poly)
        require(poly_is_a_invariant_73(rpoly) and poly_act_b_73(rpoly) == rpoly,
                f"rho({name}) not Gamma-invariant")
        rrpoly = poly_rho_73(rpoly)
        exp_rr = poly_scale(poly, (-1, 0) if deg % 2 == 1 else W_ONE)
        require(rrpoly == exp_rr, f"rho^2({name}) != (-1)^d * {name}")
        require(poly_rho_73(br) == poly_poisson(poly_rho_73(h), rpoly),
                f"rho failed Poisson compatibility on {name}")

    # Check explicit action of rho on h and P_plus
    require(poly_rho_73(h) == poly_scale(h, (-1, 0)), "rho(h) != -h")
    require(poly_rho_73(P_plus) == P_minus, "rho(P_plus) != P_minus")
    require(poly_rho_73(P_minus) == P_plus, "rho(P_minus) != P_plus")


# ---------------------------------------------------------------------------
# Section 3: Dimension 4 Positive Threshold Theorem (D_n, A_4, S_4, A_5 in U(2))
# ---------------------------------------------------------------------------

def verify_dim4_classes():
    r"""Verify explicit non-self-dual representatives of D_n, A_4, S_4, A_5 in U(2)."""
    def gen_group(gens, max_sz: int = 2000):
        I2 = mat_id(2)
        G = [I2]
        q = deque([I2])
        while q:
            x = q.popleft()
            for g in gens:
                y = mat_mul(x, g)
                if not any(mat_diff(y, z) < 1e-8 for z in G):
                    G.append(y)
                    q.append(y)
                    require(len(G) <= max_sz, "Group exceeded safety bound")
        return G

    def check_class(G, B, expect_poisson_involution: bool, label: str):
        Bi = mat_dagger(B)
        require(mat_diff(mat_mul(B, Bi), mat_id(2)) < 1e-11, f"{label}: B not unitary")
        for g in G:
            t = mat_mul(mat_mul(B, mat_conj(g)), Bi)
            require(any(mat_diff(t, h) < 1e-7 for h in G), f"{label}: B conj(g) B^-1 not in G")
        # Confirm W is non-self-dual and irreducible
        has_nonreal = any(abs(mat_trace(g).imag) > 1e-6 for g in G)
        require(has_nonreal, f"{label}: expected non-self-dual example")
        irred_sum = sum(abs(mat_trace(g)) ** 2 for g in G) / len(G)
        require(abs(irred_sum - 1.0) < 1e-6, f"{label}: not irreducible")
        # Check symplectic lift A = [[0, B], [-conj(B), 0]] in Sp(4, C)
        # A^2 = diag(-B*conj(B), -conj(B)*B)
        neg_BBbar = [[-x for x in row] for row in mat_mul(B, mat_conj(B))]
        a2_in_G = any(mat_diff(neg_BBbar, h) < 1e-7 for h in G)
        require(a2_in_G == expect_poisson_involution,
                f"{label}: Poisson involution check mismatch ({a2_in_G} vs {expect_poisson_involution})")
        # Also verify anti-Poisson lift A_anti = [[0, B], [conj(B), 0]] when B*conj(B) in G
        pos_BBbar = mat_mul(B, mat_conj(B))
        anti_a2_in_G = any(mat_diff(pos_BBbar, h) < 1e-7 for h in G)
        require(a2_in_G or anti_a2_in_G, f"{label}: neither Poisson nor anti-Poisson lift is an involution")

    J = [[0j, 1.0 + 0j], [-1.0 + 0j, 0j]]
    D = [[1.0 + 0j, 0j], [0j, -1.0 + 0j]]
    w3 = cmath.exp(2j * math.pi / 3)
    z9 = cmath.exp(2j * math.pi / 9)
    z12 = cmath.exp(2j * math.pi / 12)
    z6 = cmath.exp(2j * math.pi / 6)

    # D_3 (even lift, -I in G)
    g1 = [[w3, 0j], [0j, w3.conjugate()]]
    g2_even = [[0j, w3], [-w3, 0j]]
    check_class(gen_group([g1, g2_even]), D, True, "D_3 (even, -I in G)")

    # D_3 (odd lift, -I not in G): anti-Poisson involution A_anti^2 = I_4 works, Poisson lift has order 4
    g2_odd = [[0j, 1j * w3], [-1j * w3, 0j]]
    check_class(gen_group([g1, g2_odd]), D, False, "D_3 (odd, -I not in G)")

    # A_4 twisted: Q_8 \rtimes C_9 (order 72)
    qi = [[1j, 0j], [0j, -1j]]
    qj = [[0j, 1.0 + 0j], [-1.0 + 0j, 0j]]
    h3 = [[(1 + 1j) / 2, (1 + 1j) / 2], [(-1 + 1j) / 2, (1 - 1j) / 2]]
    sq2 = math.sqrt(2.0)
    s_inv = [[1j / sq2, -1.0 / sq2], [1.0 / sq2, -1j / sq2]]
    g_c = [[z9 * h3[r][c] for c in range(2)] for r in range(2)]
    check_class(gen_group([qi, qj, g_c]), mat_mul(s_inv, J), True, "A_4 twisted (order 72)")

    # S_4 twisted (order 144)
    g_t = [[z12 * s_inv[r][c] for c in range(2)] for r in range(2)]
    check_class(gen_group([qi, qj, h3, g_t]), J, True, "S_4 twisted (order 144)")

    # A_5 twisted (order 360)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    s5 = [[(phi + 1j / phi) / 2.0, 0.5 + 0j], [-0.5 + 0j, (phi - 1j / phi) / 2.0]]
    check_class(gen_group([qi, qj, h3, s5, [[z6, 0j], [0j, z6]]]), J, True, "A_5 twisted (order 360)")


# ---------------------------------------------------------------------------
# Section 4: Centerless Simple Counterexample M_{11} (order 7920)
# ---------------------------------------------------------------------------

def verify_m11_centerless_witness():
    r"""Generate M_{11} <= S_{11} from standard 2 generators and verify key properties."""
    def p_mul(p, q):
        return tuple(p[q[i]] for i in range(11))

    def p_inv(p):
        res = [0] * 11
        for i, v in enumerate(p):
            res[v] = i
        return tuple(res)

    # Standard 2-generator presentation of M_{11} on 0 through 10:
    # g1 = (0,1,2,3,4,5,6,7,8,9,10) (11-cycle)
    # g2 = (2,6,10,7)(3,9,4,5) (order 4)
    g1 = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0)
    g2 = (0, 1, 6, 9, 5, 3, 10, 2, 8, 4, 7)
    id_p = tuple(range(11))

    seen = {id_p}
    q = deque([id_p])
    gens = (g1, g2)
    while q:
        x = q.popleft()
        for g in gens:
            y = p_mul(x, g)
            if y not in seen:
                seen.add(y)
                q.append(y)
    require(len(seen) == 7920, f"|M_11| mismatch: got {len(seen)}")

    # Verify Z(M_{11}) = {1}
    center = [x for x in seen if p_mul(x, g1) == p_mul(g1, x) and p_mul(x, g2) == p_mul(g2, x)]
    require(center == [id_p], f"M_11 center not trivial: {len(center)}")

    # Verify conjugacy class 11A = {x g1 x^{-1}} does NOT contain g1^{-1} (11B)
    g1_inv = p_inv(g1)
    conj_11A = {p_mul(p_mul(x, g1), p_inv(x)) for x in seen}
    require(len(conj_11A) == 720, f"|11A| mismatch: {len(conj_11A)}")
    require(g1_inv not in conj_11A, "g1^{-1} unexpectedly conjugate to g1 in M_{11}!")


def main():
    family_params = [
        (7, 3, 2, True),
        (5, 4, 2, True),
        (13, 3, 3, False),
        (13, 4, 5, False),
        (11, 5, 3, False),
        (19, 3, 7, False),
    ]
    print("[1/4] Verifying infinite counterexample family Gamma_{p,d} = C_p \\rtimes C_{d^2}")
    for p, d, r0, exh in family_params:
        info = verify_gamma_family_member(p, d, r0, exhaustive_aut=exh)
        tag = "exhaustive Aut" if exh else "arithmetic Aut"
        print(f"  OK Gamma_{{{p},{d}}} (r0={r0}): |G|={info['order']}, dim_C X={info['dim_X']}, "
              f"weight r={info['weight_r']}, |Aut|={info['aut_size']} ({tag})")

    print("[2/4] Verifying X_{7,3} bigraded Molien Hilbert series & exact Z[omega] algebra")
    verify_x73_invariants_and_poisson()
    print("  OK Molien symmetry (d <= 12), primitive grading gcd(2,5)=1, Poisson brackets & rho")

    print("[3/4] Verifying Dimension 4 positive threshold across D_n, A_4, S_4, A_5 in U(2)")
    verify_dim4_classes()
    print("  OK All 5 non-self-dual U(2) representatives verified")

    print("[4/4] Verifying centerless simple witness M_{11} (order 7920)")
    verify_m11_centerless_witness()
    print("  OK |M_11|=7920, Z(M_11)=1, |11A|=720, 11B != 11A")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
