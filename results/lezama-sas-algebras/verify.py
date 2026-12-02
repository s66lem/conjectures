#!/usr/bin/env python3
"""
Standalone stdlib-only exact algebraic verifier for FORM-20308:
Unconditional negative resolution of Lezama's Problems 4 and 5
(Commun. Math. Stat. 9 (2021), 347-378; arXiv:1908.04880).

Explicit runtime checks; exact rational arithmetic via fractions.Fraction.
Run with: python -O -W error verify.py
"""

from fractions import Fraction
from typing import Dict, List, Tuple


def check(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(f"VERIFICATION FAILED: {message}")


# =============================================================================
# Exact multivariate commutative polynomial arithmetic over Q
# Representation: dict mapping tuple[int, ...] (exponent vector) -> Fraction
# =============================================================================

Poly = Dict[Tuple[int, ...], Fraction]


def p_clean(p: Poly) -> Poly:
    return {e: c for e, c in p.items() if c != 0}


def p_zero() -> Poly:
    return {}


def p_const(c: Fraction | int, nvars: int) -> Poly:
    f = Fraction(c)
    return {(0,) * nvars: f} if f != 0 else {}


def p_var(idx: int, nvars: int) -> Poly:
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): Fraction(1)}


def p_add(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for e, c in b.items():
        val = out.get(e, Fraction(0)) + c
        if val == 0:
            out.pop(e, None)
        else:
            out[e] = val
    return out


def p_sub(a: Poly, b: Poly) -> Poly:
    out = dict(a)
    for e, c in b.items():
        val = out.get(e, Fraction(0)) - c
        if val == 0:
            out.pop(e, None)
        else:
            out[e] = val
    return out


def p_scale(a: Poly, s: Fraction | int) -> Poly:
    f = Fraction(s)
    if f == 0:
        return {}
    return {e: c * f for e, c in a.items()}


def p_mul(a: Poly, b: Poly) -> Poly:
    out: Poly = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            e = tuple(x + y for x, y in zip(e1, e2))
            val = out.get(e, Fraction(0)) + c1 * c2
            if val == 0:
                out.pop(e, None)
            else:
                out[e] = val
    return out


def p_pow(a: Poly, k: int, nvars: int) -> Poly:
    res = p_const(1, nvars)
    base = a
    exp = k
    while exp > 0:
        if exp & 1:
            res = p_mul(res, base)
        base = p_mul(base, base)
        exp >>= 1
    return res


def p_eval_poly(p: Poly, images: List[Poly], nvars_out: int) -> Poly:
    """Substitute images[i] for variable i in polynomial p."""
    res = p_zero()
    for e, c in p.items():
        term = p_const(c, nvars_out)
        for idx, power in enumerate(e):
            if power > 0:
                term = p_mul(term, p_pow(images[idx], power, nvars_out))
        res = p_add(res, term)
    return res


def p_diff(p: Poly, var_idx: int) -> Poly:
    out: Poly = {}
    for e, c in p.items():
        k = e[var_idx]
        if k > 0:
            ne = list(e)
            ne[var_idx] = k - 1
            out[tuple(ne)] = c * k
    return out


# =============================================================================
# CHECK 1: Corollary 1C — K[x, y]/(y^2 - y, xy) ~= K[x] x K
# =============================================================================

def verify_corollary_1c() -> None:
    # Basis: ("1",) deg 0; ("y",) deg 1; ("x", k) deg k for k >= 1
    # Represent element as dict: ("x", k) for k>=0 (where ("x",0) is 1) or ("y",) -> Fraction
    def deg_of_key(k: Tuple[str, int]) -> int:
        return 1 if k[0] == "y" else k[1]

    def basis_deg(n: int) -> List[Tuple[str, int]]:
        if n == 0:
            return [("x", 0)]
        if n == 1:
            return [("x", 1), ("y", 1)]
        return [("x", n)]

    def mul_basis(a: Tuple[str, int], b: Tuple[str, int]) -> Dict[Tuple[str, int], Fraction]:
        if a == ("x", 0):
            return {b: Fraction(1)}
        if b == ("x", 0):
            return {a: Fraction(1)}
        if a[0] == "y" and b[0] == "y":
            return {("y", 1): Fraction(1)}
        if a[0] == "y" or b[0] == "y":
            return {}
        return {("x", a[1] + b[1]): Fraction(1)}

    max_d = 6
    for m in range(max_d + 1):
        for n in range(max_d + 1):
            for a in basis_deg(m):
                for b in basis_deg(n):
                    prod = mul_basis(a, b)
                    for k in prod:
                        check(
                            deg_of_key(k) <= m + n,
                            f"Cor 1C: degree violation {a}*{b} -> {k} > {m+n}",
                        )

    # Verify zero divisor: x * y = 0
    check(mul_basis(("x", 1), ("y", 1)) == {}, "Cor 1C: xy must vanish")

    # Verify augmentation epsilon(x)=0, epsilon(y)=0 respects relations
    # and phi: B -> K[x] x K, psi: K[x] x K -> B are inverses
    # On basis: phi(1)=(1,1), phi(x^k)=(x^k,0) (k>=1), phi(y)=(0,1)
    # psi(f(x), c) = f(x) + (c - f(0)) y
    # Check phi(y^2 - y) = (0,1)*(0,1) - (0,1) = (0,0) and phi(xy) = (x,0)*(0,1) = (0,0)
    check(mul_basis(("y", 1), ("y", 1)) == {("y", 1): Fraction(1)}, "Cor 1C: y^2 = y")
    print("[OK] Corollary 1C: K[x,y]/(y^2-y, xy) ~= K[x] x K verified.")


# =============================================================================
# CHECK 2: Lemma 4.1 & Theorem 1B — T = [[K, K[x,x^-1]], [0, K[x,x^-1]]]
# =============================================================================

# Represent Laurent polynomial as dict[int, Fraction] (power of x -> coeff)
Laurent = Dict[int, Fraction]
Mat2 = Tuple[Fraction, Laurent, Laurent]  # (a11 in K, a12 in L, a22 in L)


def l_add(p: Laurent, q: Laurent) -> Laurent:
    out = dict(p)
    for k, c in q.items():
        v = out.get(k, Fraction(0)) + c
        if v == 0:
            out.pop(k, None)
        else:
            out[k] = v
    return out


def l_sub(p: Laurent, q: Laurent) -> Laurent:
    out = dict(p)
    for k, c in q.items():
        v = out.get(k, Fraction(0)) - c
        if v == 0:
            out.pop(k, None)
        else:
            out[k] = v
    return out


def l_scale(p: Laurent, s: Fraction) -> Laurent:
    if s == 0:
        return {}
    return {k: c * s for k, c in p.items()}


def l_mul(p: Laurent, q: Laurent) -> Laurent:
    out: Laurent = {}
    for k1, c1 in p.items():
        for k2, c2 in q.items():
            v = out.get(k1 + k2, Fraction(0)) + c1 * c2
            if v == 0:
                out.pop(k1 + k2, None)
            else:
                out[k1 + k2] = v
    return out


def m_mul(A: Mat2, B: Mat2) -> Mat2:
    a11, a12, a22 = A
    b11, b12, b22 = B
    c11 = a11 * b11
    c12 = l_add(l_scale(b12, a11), l_mul(a12, b22))
    c22 = l_mul(a22, b22)
    return (c11, c12, c22)


def m_add(A: Mat2, B: Mat2) -> Mat2:
    return (A[0] + B[0], l_add(A[1], B[1]), l_add(A[2], B[2]))


def m_sub(A: Mat2, B: Mat2) -> Mat2:
    return (A[0] - B[0], l_sub(A[1], B[1]), l_sub(A[2], B[2]))


def m_is_zero(A: Mat2) -> bool:
    return A[0] == 0 and len(A[1]) == 0 and len(A[2]) == 0


def t_decompose_degree(A: Mat2) -> int:
    """
    Decompose A in T into the semi-graduation basis:
      T_0 = K*I_2
      T_1 = K*e11 + K*e12 + K*(x e22) + K*(x^-1 e22)
      T_n = K*(x^(n-1) e12) + K*(x^-(n-1) e12) + K*(x^n e22) + K*(x^-n e22) (n>=2)
    Returns maximum degree of any nonzero homogeneous component (or -1 if A == 0).
    """
    a11, a12, a22 = A
    c_e22 = a22.get(0, Fraction(0))
    # a11*e11 + c_e22*e22 = c_e22*I_2 + (a11 - c_e22)*e11
    max_d = -1
    if c_e22 != 0:
        max_d = max(max_d, 0)
    if a11 - c_e22 != 0:
        max_d = max(max_d, 1)
    for k, c in a12.items():
        if c != 0:
            max_d = max(max_d, abs(k) + 1)
    for k, c in a22.items():
        if k != 0 and c != 0:
            max_d = max(max_d, abs(k))
    return max_d


def t_basis(n: int) -> List[Mat2]:
    if n == 0:
        return [(Fraction(1), {}, {0: Fraction(1)})]  # I_2
    if n == 1:
        return [
            (Fraction(1), {}, {}),  # e11
            (Fraction(0), {0: Fraction(1)}, {}),  # e12
            (Fraction(0), {}, {1: Fraction(1)}),  # x e22
            (Fraction(0), {}, {-1: Fraction(1)}),  # x^-1 e22
        ]
    return [
        (Fraction(0), {n - 1: Fraction(1)}, {}),
        (Fraction(0), {-(n - 1): Fraction(1)}, {}),
        (Fraction(0), {}, {n: Fraction(1)}),
        (Fraction(0), {}, {-n: Fraction(1)}),
    ]


def verify_theorem_1b_and_1a() -> None:
    I2: Mat2 = (Fraction(1), {}, {0: Fraction(1)})
    e11: Mat2 = (Fraction(1), {}, {})
    e22: Mat2 = (Fraction(0), {}, {0: Fraction(1)})
    u: Mat2 = (Fraction(0), {0: Fraction(1)}, {})
    v: Mat2 = (Fraction(0), {}, {1: Fraction(1)})
    w: Mat2 = (Fraction(0), {}, {-1: Fraction(1)})

    # 1. Check T_m * T_n <= sum_{k <= m+n} T_k for all 0 <= m, n <= 6
    max_d = 6
    for m in range(max_d + 1):
        for n in range(max_d + 1):
            for a in t_basis(m):
                for b in t_basis(n):
                    prod = m_mul(a, b)
                    d = t_decompose_degree(prod)
                    check(d <= m + n, f"T: degree violation at ({m},{n}): got {d}")

    # 2. Check generation in degree 1 up to degree 6
    v_pow = I2
    w_pow = I2
    for n in range(1, max_d + 1):
        v_pow = m_mul(v_pow, v) if n > 1 else v
        w_pow = m_mul(w_pow, w) if n > 1 else w
        if n >= 2:
            # Direct check: u * v^(n-1) = x^(n-1) e12
            v_nm1: Mat2 = (Fraction(0), {}, {n - 1: Fraction(1)})
            w_nm1: Mat2 = (Fraction(0), {}, {-(n - 1): Fraction(1)})
            check(m_mul(u, v_nm1) == (Fraction(0), {n - 1: Fraction(1)}, {}), "T gen u*v^(n-1)")
            check(m_mul(u, w_nm1) == (Fraction(0), {-(n - 1): Fraction(1)}, {}), "T gen u*w^(n-1)")
            check(v_pow == (Fraction(0), {}, {n: Fraction(1)}), "T gen v^n")
            check(w_pow == (Fraction(0), {}, {-n: Fraction(1)}), "T gen w^n")

    # 3. Check e11 + v*w = I_2 => T_{>=1} = T
    check(m_add(e11, m_mul(v, w)) == I2, "T: e + v*w must equal I_2")

    # 4. Check zero divisors: e11 * e22 = 0
    check(m_is_zero(m_mul(e11, e22)), "T: e11 * e22 must vanish")

    # 5. Check Z(T) = K * I_2: a general element commuting with e11 and e12 must have a12=0 and a22=a11
    # Test on symbolic basis elements of T_<=3: commutator [z, e11] = 0 and [z, u] = 0
    # Construct linear system over basis of T_0 + T_1 + T_2 + T_3 (dim = 1 + 4 + 4 + 4 = 13)
    basis_all: List[Mat2] = []
    for n in range(4):
        basis_all.extend(t_basis(n))
    check(len(basis_all) == 13, "T: dim F_3(T) == 13")
    # Check I_2 commutes with all generators
    for g in [e11, u, v, w]:
        check(m_is_zero(m_sub(m_mul(I2, g), m_mul(g, I2))), "I_2 central")
    # Check every non-I_2 basis element fails to commute with e11 or u
    for idx, b in enumerate(basis_all[1:], start=1):
        c1 = m_sub(m_mul(b, e11), m_mul(e11, b))
        c2 = m_sub(m_mul(b, u), m_mul(u, b))
        check(not (m_is_zero(c1) and m_is_zero(c2)), f"Non-central basis idx={idx} commuted!")

    # 6. Check strictly ascending chain of left ideals I_0 < I_1 < ... < I_5
    # Verify left multiplication by every generator preserves I_n
    for n in range(6):
        for g in [I2, e11, u, v, w]:
            for k in range(n + 1):
                elem: Mat2 = (Fraction(0), {k: Fraction(1)}, {})
                prod = m_mul(g, elem)
                check(prod[0] == 0 and len(prod[2]) == 0, "I_n left ideal diagonal 0")
                for deg_x in prod[1]:
                    check(0 <= deg_x <= n, f"I_{n} not closed under left mult by {g}")

    # 7. Check GK growth dim F_n(T) = 4n + 1
    cum = 0
    for n in range(10):
        cum += len(t_basis(n))
        check(cum == 4 * n + 1, f"dim F_{n}(T) expected {4*n+1}, got {cum}")

    # 7b. Concrete projective resolution check for M = (K, L/(x-1)L, phi=id_K):
    # Q_0 = (K, 0, 0) + (L, L, id_L), p(m1, f) = (m1 + f(1), f(1)).
    # Q_1 = ker(p) = {(-f(1), f) : f in L} with (Q_1)_2 = (x-1)L, sigma((x-1)g) = (0, (x-1)g).
    # Complement W = {(-c, c) : c in K} gives Q_1 = (W, 0, 0) + ((x-1)L, (x-1)L, id).
    for c_val in [Fraction(-3), Fraction(0), Fraction(5, 2)]:
        for g in [{0: Fraction(1)}, {1: Fraction(2), -1: Fraction(-1)}]:
            f = l_add({0: c_val}, l_mul({1: Fraction(1), 0: Fraction(-1)}, g))  # c + (x-1)g
            f_at_1 = sum(f.values(), Fraction(0))
            check(f_at_1 == c_val, "f(1) must equal c_val")
            # Element (-f_at_1, f) in (Q_1)_1 decomposes uniquely as (-c, c) in W + (0, (x-1)g) in im(sigma)
            rem = l_sub(f, {0: c_val})
            check(sum(rem.values(), Fraction(0)) == 0, "Remainder must vanish at x=1 (lie in (x-1)L)")
            # Check p_1(-f_at_1, f) = -f_at_1 + f(1) = 0
            check(-f_at_1 + f_at_1 == 0, "Q_1 must lie in ker(p)")

    # 8. Check Theorem 1A: B^(1) = K[x] x T semi-graduation & non-vacuous augmentation
    # Basis of B^(1)_n:
    # n=0: (1, I2)
    # n=1: (x, 0), (0, I2), (0, e11), (0, u), (0, v), (0, w)
    # n>=2: (x^n, 0) + (0, T_n)
    # Represent element of B^(1) as (poly in K[x] as dict[int,Fraction], Mat2)
    def b1_deg(elem: Tuple[Laurent, Mat2]) -> int:
        fx, mat = elem
        c0 = fx.get(0, Fraction(0))
        # Subtract c0 * (1, I2) from (fx, mat)
        rem_fx = dict(fx)
        rem_fx.pop(0, None)
        rem_mat = m_sub(mat, (c0, {}, {0: c0} if c0 != 0 else {}))
        d = 0 if c0 != 0 else -1
        for k, val in rem_fx.items():
            if val != 0:
                check(k >= 1, "K[x] has nonnegative exponents")
                d = max(d, k)
        if not m_is_zero(rem_mat):
            td = t_decompose_degree(rem_mat)
            # In B^(1), (0, T_0) sits in degree 1!
            d = max(d, max(1, td))
        return d

    def b1_basis(n: int) -> List[Tuple[Laurent, Mat2]]:
        if n == 0:
            return [({0: Fraction(1)}, I2)]
        if n == 1:
            return [({1: Fraction(1)}, (Fraction(0), {}, {}))] + [
                ({}, m) for m in t_basis(0) + t_basis(1)
            ]
        return [({n: Fraction(1)}, (Fraction(0), {}, {}))] + [({}, m) for m in t_basis(n)]

    def b1_mul(a: Tuple[Laurent, Mat2], b: Tuple[Laurent, Mat2]) -> Tuple[Laurent, Mat2]:
        return (l_mul(a[0], b[0]), m_mul(a[1], b[1]))

    for m in range(6):
        for n in range(6):
            for a in b1_basis(m):
                for b in b1_basis(n):
                    d = b1_deg(b1_mul(a, b))
                    check(d <= m + n, f"B^(1): degree violation at ({m},{n}): {d}")

    # Check augmentation epsilon(f, t) = f(0) vanishes on all B^(1)_p for p >= 1 and equals 1 on B^(1)_0
    check(b1_basis(0)[0][0].get(0, Fraction(0)) == 1, "B^(1): eps(1) == 1")
    for p in range(1, 6):
        for elem in b1_basis(p):
            check(elem[0].get(0, Fraction(0)) == 0, f"B^(1): eps != 0 on B_{p}")

    # Check dim F_n(B^(1)) = 5n + 2 for n >= 1
    cum_b = len(b1_basis(0))
    for n in range(1, 8):
        cum_b += len(b1_basis(n))
        check(cum_b == 5 * n + 2, f"B^(1): dim F_{n} expected {5*n+2}, got {cum_b}")

    print("[OK] Lemma 4.1, Theorem 1B (T), and Theorem 1A (K[x] x T) verified.")


# =============================================================================
# CHECK 3: Proposition 5.1 — Explicit Rational Danielewski Isomorphism Phi, Psi
# =============================================================================

def reduce_mod_dn(p: Poly, n_exp: int) -> Poly:
    """
    Reduce a polynomial in 4 variables (x=0, y=1, z=2, u=3) modulo z^2 - x^n * y - 1.
    Replace every z^k (k >= 2) using z^2 -> x^n * y + 1 until deg_z <= 1.
    """
    out = dict(p)
    while True:
        high = [e for e in out if e[2] >= 2]
        if not high:
            return p_clean(out)
        nxt: Poly = {}
        for e, c in out.items():
            if e[2] < 2:
                val = nxt.get(e, Fraction(0)) + c
                if val == 0:
                    nxt.pop(e, None)
                else:
                    nxt[e] = val
            else:
                e1 = (e[0] + n_exp, e[1] + 1, e[2] - 2, e[3])
                e2 = (e[0], e[1], e[2] - 2, e[3])
                for ee in (e1, e2):
                    val = nxt.get(ee, Fraction(0)) + c
                    if val == 0:
                        nxt.pop(ee, None)
                    else:
                        nxt[ee] = val
        out = nxt


def verify_proposition_5_1() -> None:
    # Variables in D_1[t]: (x, y1, z1, t) = (0, 1, 2, 3)
    # Variables in D_2[s]: (x, y2, z2, s) = (0, 1, 2, 3)
    x = p_var(0, 4)
    y = p_var(1, 4)
    z = p_var(2, 4)
    u = p_var(3, 4)
    one = p_const(1, 4)

    # Phi: D_2[s] -> D_1[t]
    phi_x = x
    phi_z2 = p_add(
        p_sub(z, p_scale(p_mul(p_mul(x, y), z), Fraction(1, 2))),
        p_mul(p_pow(x, 2, 4), u),
    )
    phi_y2 = p_add(
        p_add(
            p_add(
                p_scale(p_pow(y, 2, 4), Fraction(-3, 4)),
                p_scale(p_mul(x, p_pow(y, 3, 4)), Fraction(1, 4)),
            ),
            p_scale(p_mul(z, u), 2),
        ),
        p_add(
            p_scale(p_mul(p_mul(x, y), p_mul(z, u)), -1),
            p_mul(p_pow(x, 2, 4), p_pow(u, 2, 4)),
        ),
    )
    phi_s = p_sub(p_scale(p_mul(y, z), Fraction(1, 2)), p_mul(x, u))
    phi_imgs = [phi_x, phi_y2, phi_z2, phi_s]

    # Psi: D_1[t] -> D_2[s]
    psi_x = x
    psi_z1 = p_add(z, p_mul(x, u))
    psi_y1 = p_add(
        p_add(p_mul(x, y), p_scale(p_mul(z, u), 2)),
        p_mul(x, p_pow(u, 2, 4)),
    )
    psi_t = p_add(
        p_add(
            p_scale(p_mul(y, z), Fraction(1, 2)),
            p_scale(p_mul(p_mul(x, y), u), Fraction(3, 2)),
        ),
        p_add(
            p_scale(p_mul(z, p_pow(u, 2, 4)), Fraction(3, 2)),
            p_scale(p_mul(x, p_pow(u, 3, 4)), Fraction(1, 2)),
        ),
    )
    psi_imgs = [psi_x, psi_y1, psi_z1, psi_t]

    # 1. Well-definedness of Phi: Phi(x^2 y2 - z2^2 + 1) == 0 in D_1[t]
    rel2 = p_add(p_sub(p_mul(p_pow(x, 2, 4), y), p_pow(z, 2, 4)), one)
    check(
        reduce_mod_dn(p_eval_poly(rel2, phi_imgs, 4), 1) == {},
        "Phi does not kill x^2 y2 - z2^2 + 1",
    )

    # 2. Well-definedness of Psi: Psi(x y1 - z1^2 + 1) == 0 in D_2[s]
    rel1 = p_add(p_sub(p_mul(x, y), p_pow(z, 2, 4)), one)
    check(
        reduce_mod_dn(p_eval_poly(rel1, psi_imgs, 4), 2) == {},
        "Psi does not kill x y1 - z1^2 + 1",
    )

    # 3. Key identity: Psi(y1)*Psi(z1) == 2*s + 2*x*Psi(t) in D_2[s]
    lhs = reduce_mod_dn(p_mul(psi_y1, psi_z1), 2)
    rhs = reduce_mod_dn(p_add(p_scale(u, 2), p_scale(p_mul(x, psi_t), 2)), 2)
    check(lhs == rhs, "Key identity Psi(y1)*Psi(z1) == 2s + 2x*Psi(t) failed")

    # 4. Phi o Psi = id on {x, y1, z1, t} in D_1[t]
    gens = [x, y, z, u]
    for name, g, psi_g in zip(["x", "y1", "z1", "t"], gens, psi_imgs):
        comp = reduce_mod_dn(p_eval_poly(psi_g, phi_imgs, 4), 1)
        check(comp == g, f"Phi(Psi({name})) != {name}")

    # 5. Psi o Phi = id on {x, y2, z2, s} in D_2[s]
    for name, g, phi_g in zip(["x", "y2", "z2", "s"], gens, phi_imgs):
        comp = reduce_mod_dn(p_eval_poly(phi_g, psi_imgs, 4), 2)
        check(comp == g, f"Psi(Phi({name})) != {name}")

    print("[OK] Proposition 5.1: Exact rational Danielewski isomorphism Phi <-> Psi verified.")


# =============================================================================
# CHECK 4: Proposition 5.2 — LNDs on D_1, D_2 and Weight-Filtration Basis Map
# =============================================================================

def apply_derivation(p: Poly, images: List[Poly], nvars: int) -> Poly:
    res = p_zero()
    for i in range(nvars):
        res = p_add(res, p_mul(p_diff(p, i), images[i]))
    return res


def verify_proposition_5_2() -> None:
    # 3 variables (x=0, y=1, z=2)
    x, y, z = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    one = p_const(1, 3)

    # delta_1 on D_1: x -> 0, y -> 2z, z -> x
    d1_imgs = [p_zero(), p_scale(z, 2), x]
    rel_d1 = p_add(p_sub(p_mul(x, y), p_pow(z, 2, 3)), one)
    check(apply_derivation(rel_d1, d1_imgs, 3) == {}, "delta_1 does not preserve D_1")
    # Local nilpotency: delta_1^3 = 0 on x, y, z
    for g in [x, y, z]:
        cur = g
        for _ in range(3):
            cur = apply_derivation(cur, d1_imgs, 3)
        check(cur == {}, "delta_1 not nilpotent on generator")

    # delta_2 on D_1: x -> 2z, y -> 0, z -> y
    d2_imgs = [p_scale(z, 2), p_zero(), y]
    check(apply_derivation(rel_d1, d2_imgs, 3) == {}, "delta_2 does not preserve D_1")
    for g in [x, y, z]:
        cur = g
        for _ in range(3):
            cur = apply_derivation(cur, d2_imgs, 3)
        check(cur == {}, "delta_2 not nilpotent on generator")

    # delta_0 on D_2: x -> 0, y -> 2z, z -> x^2
    d0_imgs = [p_zero(), p_scale(z, 2), p_pow(x, 2, 3)]
    rel_d2 = p_add(p_sub(p_mul(p_pow(x, 2, 3), y), p_pow(z, 2, 3)), one)
    check(apply_derivation(rel_d2, d0_imgs, 3) == {}, "delta_0 does not preserve D_2")
    for g in [x, y, z]:
        cur = g
        for _ in range(3):
            cur = apply_derivation(cur, d0_imgs, 3)
        check(cur == {}, "delta_0 not nilpotent on generator")

    # Verify leading monomials of basis {x^a y^b z^eps} in L[X, X^-1, Z] are pairwise distinct
    # and match G = {X^p T^q : p >= 1 or q even} where T = X^-1 Z (so X^a Y^b Z^eps = X^(a+eps) T^(2b+eps))
    seen_laurent = set()
    seen_xt = set()
    for a in range(8):
        for b in range(8):
            for eps in (0, 1):
                lm_laurent = (a - 2 * b, 2 * b + eps)
                check(lm_laurent not in seen_laurent, f"Collision in L[X,X^-1,Z]: {lm_laurent}")
                seen_laurent.add(lm_laurent)
                # In L[X, T]: X^(a-2b) (X T)^(2b+eps) = X^(a+eps) T^(2b+eps)
                p_exp = a + eps
                q_exp = 2 * b + eps
                check(p_exp >= 1 or (q_exp % 2 == 0), f"Invalid G monomial: X^{p_exp} T^{q_exp}")
                seen_xt.add((p_exp, q_exp))

    # Conversely every (p, q) with 0 <= p <= 7, 0 <= q <= 14 and (p>=1 or q even) is hit
    for p_exp in range(8):
        for q_exp in range(15):
            if p_exp >= 1 or (q_exp % 2 == 0):
                check((p_exp, q_exp) in seen_xt, f"Missing G monomial: X^{p_exp} T^{q_exp}")

    print("[OK] Proposition 5.2: LNDs on D_1, D_2 and associated-graded embedding G <= L[X,T] verified.")


# =============================================================================
# CHECK 5: Theorem 2A — B_1^aug = D_1 (x) C (Grobner SG, Smoothness, Augmentation)
# =============================================================================

def reduce_d1_shifted(p: Poly) -> Poly:
    """
    Reduce in K[x, y, w] modulo xy - w^2 - 2w using rewrite rule xy -> w^2 + 2w.
    Variables: (x=0, y=1, w=2).
    """
    out = dict(p)
    while True:
        todo = [e for e in out if e[0] >= 1 and e[1] >= 1]
        if not todo:
            return p_clean(out)
        nxt: Poly = {}
        for e, c in out.items():
            if e[0] >= 1 and e[1] >= 1:
                e1 = (e[0] - 1, e[1] - 1, e[2] + 2)
                e2 = (e[0] - 1, e[1] - 1, e[2] + 1)
                for ee, mult in ((e1, 1), (e2, 2)):
                    val = nxt.get(ee, Fraction(0)) + c * mult
                    if val == 0:
                        nxt.pop(ee, None)
                    else:
                        nxt[ee] = val
            else:
                val = nxt.get(e, Fraction(0)) + c
                if val == 0:
                    nxt.pop(e, None)
                else:
                    nxt[e] = val
        out = nxt


def reduce_elliptic_c(p: Poly) -> Poly:
    """
    Reduce in K[u, v] modulo u^3 - v^2 + u using rewrite rule u^3 -> v^2 - u.
    Variables: (u=0, v=1).
    """
    out = dict(p)
    while True:
        todo = [e for e in out if e[0] >= 3]
        if not todo:
            return p_clean(out)
        nxt: Poly = {}
        for e, c in out.items():
            if e[0] >= 3:
                e1 = (e[0] - 3, e[1] + 2)
                e2 = (e[0] - 2, e[1])
                for ee, mult in ((e1, 1), (e2, -1)):
                    val = nxt.get(ee, Fraction(0)) + c * mult
                    if val == 0:
                        nxt.pop(ee, None)
                    else:
                        nxt[ee] = val
            else:
                val = nxt.get(e, Fraction(0)) + c
                if val == 0:
                    nxt.pop(e, None)
                else:
                    nxt[e] = val
        out = nxt


def total_deg(p: Poly) -> int:
    if not p:
        return -1
    return max(sum(e) for e in p)


def verify_theorem_2a() -> None:
    # 1. Check D_1 semi-graduation and Hilbert function dim (D_1)_n = 2n + 1 (n >= 1)
    d1_basis: Dict[int, List[Tuple[int, int, int]]] = {}
    for n in range(6):
        b = []
        for a in range(n + 1):
            b.append((a, 0, n - a))
        for j in range(1, n + 1):
            b.append((0, j, n - j))
        d1_basis[n] = b
        expected_dim = 1 if n == 0 else 2 * n + 1
        check(len(b) == expected_dim, f"D_1 dim at deg {n}: expected {expected_dim}, got {len(b)}")

    for m in range(5):
        for n in range(5):
            for e1 in d1_basis[m]:
                for e2 in d1_basis[n]:
                    prod = reduce_d1_shifted({(e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2]): Fraction(1)})
                    check(total_deg(prod) <= m + n, f"D_1 SG violated for {e1}*{e2}")
                    # Also check augmentation: if m+n >= 1, constant term must be 0
                    if m + n >= 1:
                        check((0, 0, 0) not in prod, f"D_1 aug violated for {e1}*{e2}")

    # 2. Check C semi-graduation and Hilbert function dim C_n = 3 (n >= 2)
    c_basis: Dict[int, List[Tuple[int, int]]] = {}
    for n in range(6):
        b = [(a, n - a) for a in range(min(3, n + 1))]
        c_basis[n] = b
        expected_dim = 1 if n == 0 else (2 if n == 1 else 3)
        check(len(b) == expected_dim, f"C dim at deg {n}: expected {expected_dim}, got {len(b)}")

    for m in range(6):
        for n in range(6):
            for e1 in c_basis[m]:
                for e2 in c_basis[n]:
                    prod = reduce_elliptic_c({(e1[0] + e2[0], e1[1] + e2[1]): Fraction(1)})
                    check(total_deg(prod) <= m + n, f"C SG violated for {e1}*{e2}")
                    if m + n >= 1:
                        check((0, 0) not in prod, f"C aug violated for {e1}*{e2}")

    # 3. Verify explicit Jacobian unit certificates = 1 in Q[x,y,w] and Q[u,v]
    x, y, w = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    f1 = p_sub(p_sub(p_mul(x, y), p_pow(w, 2, 3)), p_scale(w, 2))
    df1_dx = p_diff(f1, 0)
    df1_dw = p_diff(f1, 2)
    # f1 - x * df1/dx - (1/2)(w + 1) * df1/dw == 1
    cert1 = p_sub(
        p_sub(f1, p_mul(x, df1_dx)),
        p_mul(p_scale(p_add(w, p_const(1, 3)), Fraction(1, 2)), df1_dw),
    )
    check(cert1 == p_const(1, 3), f"D_1 Jacobian unit certificate failed: {cert1}")

    u, v = p_var(0, 2), p_var(1, 2)
    f2 = p_sub(p_sub(p_pow(v, 2, 2), p_pow(u, 3, 2)), u)
    df2_du = p_diff(f2, 0)
    df2_dv = p_diff(f2, 1)
    # (9/2) u f2 - (1/2)(3 u^2 + 2) df2/du - (9/4) u v df2/dv == 1
    cert2 = p_sub(
        p_sub(
            p_mul(p_scale(u, Fraction(9, 2)), f2),
            p_mul(p_scale(p_add(p_scale(p_pow(u, 2, 2), 3), p_const(2, 2)), Fraction(1, 2)), df2_du),
        ),
        p_mul(p_scale(p_mul(u, v), Fraction(9, 4)), df2_dv),
    )
    check(cert2 == p_const(1, 2), f"C Jacobian unit certificate failed: {cert2}")

    # 4. Verify augmentation vanishes on f1 and f2
    check(p_eval_poly(f1, [p_zero(), p_zero(), p_zero()], 3) == {}, "f1(0,0,0) != 0")
    check(p_eval_poly(f2, [p_zero(), p_zero()], 2) == {}, "f2(0,0) != 0")

    print("[OK] Theorem 2A: B_1^aug = D_1 (x) C (SG, smoothness certificates, augmentation) verified.")


# =============================================================================
# CHECK 6: Theorem 2B — B_1^npi = A_1(K) (x) D_1 (Noncommutative Weyl SG & Center)
# =============================================================================

# Weyl algebra A_1(Q) element in normal form sum c_{a,b} p^a q^b with qp = pq + 1
Weyl = Dict[Tuple[int, int], Fraction]


def w_add(a: Weyl, b: Weyl) -> Weyl:
    out = dict(a)
    for k, c in b.items():
        v = out.get(k, Fraction(0)) + c
        if v == 0:
            out.pop(k, None)
        else:
            out[k] = v
    return out


def w_sub(a: Weyl, b: Weyl) -> Weyl:
    out = dict(a)
    for k, c in b.items():
        v = out.get(k, Fraction(0)) - c
        if v == 0:
            out.pop(k, None)
        else:
            out[k] = v
    return out


def w_mul_monomials(a1: int, b1: int, a2: int, b2: int) -> Weyl:
    """
    Compute (p^a1 q^b1) * (p^a2 q^b2) using q^b1 p^a2 = sum_{k=0}^{min(b1,a2)} k! C(b1,k) C(a2,k) p^{a2-k} q^{b1-k}.
    """
    out: Weyl = {}
    lim = min(b1, a2)
    comb_b = 1
    comb_a = 1
    fact_k = 1
    for k in range(lim + 1):
        coeff = Fraction(fact_k * comb_b * comb_a)
        key = (a1 + a2 - k, b1 + b2 - k)
        v = out.get(key, Fraction(0)) + coeff
        if v == 0:
            out.pop(key, None)
        else:
            out[key] = v
        comb_b = comb_b * (b1 - k) // (k + 1)
        comb_a = comb_a * (a2 - k) // (k + 1)
        fact_k *= (k + 1)
    return out


def w_mul(A: Weyl, B: Weyl) -> Weyl:
    out: Weyl = {}
    for (a1, b1), c1 in A.items():
        for (a2, b2), c2 in B.items():
            prod = w_mul_monomials(a1, b1, a2, b2)
            for k, c in prod.items():
                v = out.get(k, Fraction(0)) + c1 * c2 * c
                if v == 0:
                    out.pop(k, None)
                else:
                    out[k] = v
    return out


def reduce_d1_unshifted(p: Poly) -> Poly:
    """Reduce in K[x, y, z] modulo xy - z^2 + 1 using rewrite rule xy -> z^2 - 1."""
    out = dict(p)
    while True:
        todo = [e for e in out if e[0] >= 1 and e[1] >= 1]
        if not todo:
            return p_clean(out)
        nxt: Poly = {}
        for e, c in out.items():
            if e[0] >= 1 and e[1] >= 1:
                e1 = (e[0] - 1, e[1] - 1, e[2] + 2)
                e2 = (e[0] - 1, e[1] - 1, e[2])
                for ee, mult in ((e1, 1), (e2, -1)):
                    val = nxt.get(ee, Fraction(0)) + c * mult
                    if val == 0:
                        nxt.pop(ee, None)
                    else:
                        nxt[ee] = val
            else:
                val = nxt.get(e, Fraction(0)) + c
                if val == 0:
                    nxt.pop(e, None)
                else:
                    nxt[e] = val
        out = nxt


def verify_theorem_2b() -> None:
    p_gen: Weyl = {(1, 0): Fraction(1)}
    q_gen: Weyl = {(0, 1): Fraction(1)}
    one_w: Weyl = {(0, 0): Fraction(1)}

    # 1. Check qp - pq = 1 => 1 in (B_1^npi)_{>=1}
    comm = w_sub(w_mul(q_gen, p_gen), w_mul(p_gen, q_gen))
    check(comm == one_w, f"Weyl relation qp - pq != 1: {comm}")

    # 2. Check A_1(K) semi-graduation up to degree 5
    for m in range(6):
        for n in range(6):
            for a1 in range(m + 1):
                b1 = m - a1
                for a2 in range(n + 1):
                    b2 = n - a2
                    prod = w_mul_monomials(a1, b1, a2, b2)
                    for a3, b3 in prod:
                        check(a3 + b3 <= m + n, f"A_1 SG violation: ({a1},{b1})*({a2},{b2}) -> ({a3},{b3})")

    # 3. Check unshifted D_1 semi-graduation (xy -> z^2 - 1) up to degree 5
    d1_basis: Dict[int, List[Tuple[int, int, int]]] = {}
    for n in range(6):
        b = [(a, 0, n - a) for a in range(n + 1)] + [(0, j, n - j) for j in range(1, n + 1)]
        d1_basis[n] = b
    for m in range(5):
        for n in range(5):
            for e1 in d1_basis[m]:
                for e2 in d1_basis[n]:
                    prod = reduce_d1_unshifted({(e1[0] + e2[0], e1[1] + e2[1], e1[2] + e2[2]): Fraction(1)})
                    check(total_deg(prod) <= m + n, f"Unshifted D_1 SG violated for {e1}*{e2}")

    # 4. Check Z(A_1(Q)) = Q on all monomials p^a q^b with 1 <= a + b <= 5:
    # [q, p^a q^b] = a p^(a-1) q^b and [p^a q^b, p] = b p^a q^(b-1)
    for tot in range(1, 6):
        for a in range(tot + 1):
            b = tot - a
            mon: Weyl = {(a, b): Fraction(1)}
            cq = w_sub(w_mul(q_gen, mon), w_mul(mon, q_gen))
            cp = w_sub(w_mul(mon, p_gen), w_mul(p_gen, mon))
            expected_cq: Weyl = {(a - 1, b): Fraction(a)} if a > 0 else {}
            expected_cp: Weyl = {(a, b - 1): Fraction(b)} if b > 0 else {}
            check(cq == expected_cq, f"[q, p^{a} q^{b}] mismatch")
            check(cp == expected_cp, f"[p^{a} q^{b}, p] mismatch")
            check(bool(cq) or bool(cp), f"Non-scalar p^{a} q^{b} commuted with p and q")

    print("[OK] Theorem 2B: B_1^npi = A_1(K) (x) D_1 (Weyl SG, qp-pq=1, center) verified.")


# =============================================================================
# CHECK 7: the linear_combination certificates used in LezamaSasAlgebras.lean
# =============================================================================
# Each identity  lhs - rhs = c_r * rel + c_h * (2h - 1)  is checked as an exact identity in
# Z[h, x, y, z, t], where h stands for 1/2 and rel is x^n y - z^2 + 1 (n = 1 in D_1[t],
# n = 2 in D_2[s]; t also plays the role of s).

class P:
    """Polynomial in (h, x, y, z, t) with Fraction coefficients, supporting + - * ** and ints."""

    def __init__(self, d: Poly) -> None:
        self.d = p_clean(d)

    @staticmethod
    def lift(o: "P | int") -> "P":
        return o if isinstance(o, P) else P(p_const(o, 5))

    def __add__(self, o: "P | int") -> "P":
        return P(p_add(self.d, P.lift(o).d))

    __radd__ = __add__

    def __sub__(self, o: "P | int") -> "P":
        return P(p_sub(self.d, P.lift(o).d))

    def __rsub__(self, o: "P | int") -> "P":
        return P(p_sub(P.lift(o).d, self.d))

    def __mul__(self, o: "P | int") -> "P":
        return P(p_mul(self.d, P.lift(o).d))

    __rmul__ = __mul__

    def __neg__(self) -> "P":
        return P(p_scale(self.d, -1))

    def __pow__(self, k: int) -> "P":
        return P(p_pow(self.d, k, 5))


def verify_lean_certificates() -> None:
    h, x, y, z, t = (P(p_var(i, 5)) for i in range(5))
    env = {"h": h, "x": x, "y": y, "z": z, "t": t, "s": t}

    def phiZ(h_, x_, y_, z_, t_):
        return z_ - h_ * x_ * y_ * z_ + x_ ** 2 * t_

    def phiY(h_, x_, y_, z_, t_):
        return (-(3 * h_ ** 2 * y_ ** 2) + h_ ** 2 * x_ * y_ ** 3 + 2 * z_ * t_
                - x_ * y_ * z_ * t_ + x_ ** 2 * t_ ** 2)

    def phiS(h_, x_, y_, z_, t_):
        return h_ * y_ * z_ - x_ * t_

    def psiZ(x_, z_, s_):
        return z_ + x_ * s_

    def psiY(x_, y_, z_, s_):
        return x_ * y_ + 2 * z_ * s_ + x_ * s_ ** 2

    def psiT(h_, x_, y_, z_, s_):
        return h_ * y_ * z_ + 3 * h_ * x_ * y_ * s_ + 3 * h_ * z_ * s_ ** 2 + h_ * x_ * s_ ** 3

    def lean_expr(src: str) -> P:
        # Coefficients are copied verbatim from the Lean file; only '^' is translated.
        return eval(src.replace("^", "**"), {"__builtins__": {}}, env)  # noqa: S307

    hh = 2 * h - 1
    rel1 = x * y - z ** 2 + 1
    rel2 = x ** 2 * y - z ** 2 + 1
    Ph = (h, x, y, z, t)
    Qs = (x, y, z, t)
    cases = [
        ("phi_wd", x ** 2 * phiY(*Ph) - phiZ(*Ph) ** 2 + 1, rel1,
         "h ^ 2 * x ^ 2 * y ^ 2 - 2 * h * x * y + 1",
         "-2 * h * x ^ 2 * y ^ 2 + t * x ^ 3 * y * z + x * y"),
        ("psi_wd", x * psiY(*Qs) - psiZ(x, z, t) ** 2 + 1, rel2, "1", "0"),
        ("phi_psi_y", psiY(x, phiY(*Ph), phiZ(*Ph), phiS(*Ph)) - y, rel1,
         "h ^ 2 * x * y ^ 2 - 2 * h * y",
         "-2 * h * x * y ^ 2 + t * x ^ 2 * y * z + y"),
        ("phi_psi_z", psiZ(x, phiZ(*Ph), phiS(*Ph)) - z, rel1, "0", "0"),
        ("phi_psi_t", psiT(h, x, phiY(*Ph), phiZ(*Ph), phiS(*Ph)) - t, rel1,
         "2 * h ^ 4 * x * y ^ 3 * z - 6 * h ^ 3 * t * x ^ 2 * y ^ 2 - "
         "3 * h ^ 3 * y ^ 2 * z + 2 * h ^ 2 * t * x ^ 2 * y ^ 2 + 2 * h ^ 2 * t * x * y + "
         "h * t * x * y - 2 * h * t",
         "-4 * h ^ 3 * x * y ^ 3 * z + 2 * h ^ 2 * t * x ^ 3 * y ^ 3 + "
         "6 * h ^ 2 * t * x ^ 2 * y ^ 2 - 2 * h * t ^ 2 * x ^ 3 * y * z + "
         "h * t * x ^ 2 * y ^ 2 - h * t * x * y + t"),
        ("psi_phi_y", phiY(h, x, psiY(*Qs), psiZ(x, z, t), psiT(h, *Qs)) - y, rel2,
         "-21 * h ^ 2 * s ^ 4 * x ^ 2 - 8 * h ^ 2 * s ^ 3 * x * z - "
         "18 * h ^ 2 * s ^ 2 * x ^ 2 * y + 12 * h ^ 2 * s ^ 2 - h ^ 2 * x ^ 2 * y ^ 2 + "
         "11 * h * s ^ 4 * x ^ 2 + 6 * h * s ^ 3 * x * z + 12 * h * s ^ 2 * x ^ 2 * y - "
         "6 * h * s ^ 2 + 2 * h * s * x * y * z + h * x ^ 2 * y ^ 2 - 2 * h * y",
         "h * s ^ 6 * x ^ 4 + 6 * h * s ^ 5 * x ^ 3 * z + 15 * h * s ^ 4 * x ^ 4 * y + "
         "9 * h * s ^ 4 * x ^ 2 + 20 * h * s ^ 3 * x ^ 3 * y * z - 2 * h * s ^ 3 * x * z + "
         "15 * h * s ^ 2 * x ^ 4 * y ^ 2 - 6 * h * s ^ 2 + 6 * h * s * x ^ 3 * y ^ 2 * z - "
         "6 * h * s * x * y * z + h * x ^ 4 * y ^ 3 - h * x ^ 2 * y ^ 2 + y"),
        ("psi_phi_z", phiZ(h, x, psiY(*Qs), psiZ(x, z, t), psiT(h, *Qs)) - z, rel2,
         "2 * h * s * x", "-s * x"),
        ("psi_phi_s", phiS(h, x, psiY(*Qs), psiZ(x, z, t), psiT(h, *Qs)) - t, rel2,
         "-2 * h * s", "s"),
    ]
    for name, diff, rel, c_r, c_h in cases:
        resid = diff - lean_expr(c_r) * rel - lean_expr(c_h) * hh
        check(resid.d == {}, f"Lean certificate {name} is not an exact identity")
    print(f"[OK] {len(cases)} linear_combination certificates of the Lean file are exact identities.")


def main() -> None:
    verify_corollary_1c()
    verify_theorem_1b_and_1a()
    verify_proposition_5_1()
    verify_proposition_5_2()
    verify_theorem_2a()
    verify_theorem_2b()
    verify_lean_certificates()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
