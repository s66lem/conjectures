"""
Verification of Swisher's supercongruence (C.3) modulo p^{4r}, the Guo-Wang
companion (CC) modulo p^{4r}, and the p = 3 congruences modulo 3^{4r-1}.

Checks 1, 2, 7, 8 use exact Fraction, Q[q] and Z/p^{4r+2}Z arithmetic.
Checks 3-6 expand around a primitive m-th root of unity in F_P[[t]]/(t^6)
for a large prime P = 1 (mod 2m), so a valuation >= s in t is a congruence
modulo Phi_m(q)^s. Run with `python -O -W error verify.py`.
"""

from fractions import Fraction
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def vp_int(n, p):
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(f, p):
    if f == 0:
        return 10**9
    return vp_int(f.numerator, p) - vp_int(f.denominator, p)


def poch_half_ratio(k):
    """Exact rational value of (1/2)_k / k!."""
    r = Fraction(1, 1)
    for j in range(k):
        r *= Fraction(2 * j + 1, 2 * (j + 1))
    return r


def is_prime(n):
    if n < 2:
        return False
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == a:
            return True
        if n % a == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def prime_factors(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def find_prime_and_root(m, start=10**9):
    """Find prime P == 1 (mod 2m) and a primitive m-th root of unity z in F_P."""
    pfs = prime_factors(m)
    k = start // (2 * m) + 1
    while True:
        P = 2 * m * k + 1
        if is_prime(P):
            for g in range(2, 200):
                z = pow(g, (P - 1) // m, P)
                if z != 1 and all(pow(z, m // pf, P) != 1 for pf in pfs):
                    return P, z
        k += 1


# ---------------------------------------------------------------------------
# Truncated Laurent series over F_P in t where q = z * (1 + t), mod t^K
# ---------------------------------------------------------------------------
K_SERIES = 6


def ps_add(a, b, P):
    return [(a[i] + b[i]) % P for i in range(K_SERIES)]


def ps_sub(a, b, P):
    return [(a[i] - b[i]) % P for i in range(K_SERIES)]


def ps_mul(a, b, P):
    c = [0] * K_SERIES
    for i in range(K_SERIES):
        ai = a[i]
        if ai:
            for j in range(K_SERIES - i):
                c[i + j] = (c[i + j] + ai * b[j]) % P
    return c


def ps_inv(a, P):
    check(a[0] % P != 0, "Zero leading coefficient in ps_inv")
    inv0 = pow(a[0], -1, P)
    b = [0] * K_SERIES
    b[0] = inv0
    for i in range(1, K_SERIES):
        s = 0
        for j in range(1, i + 1):
            s = (s + a[j] * b[i - j]) % P
        b[i] = (-s * inv0) % P
    return b


def ps_pow(a, e, P):
    if e < 0:
        return ps_pow(ps_inv(a, P), -e, P)
    res = [1] + [0] * (K_SERIES - 1)
    base = a[:]
    while e:
        if e & 1:
            res = ps_mul(res, base, P)
        base = ps_mul(base, base, P)
        e >>= 1
    return res


def ls_norm(v, c, P):
    c = [x % P for x in c]
    while c[0] == 0:
        v += 1
        c = c[1:] + [0]
        if v > 50:
            return (50, [0] * K_SERIES)
    return (v, c)


def ls_from_ps(c, P):
    return ls_norm(0, c, P)


def ls_mul(A, B, P):
    va, ca = A
    vb, cb = B
    if ca[0] == 0 or cb[0] == 0:
        return (50, [0] * K_SERIES)
    return ls_norm(va + vb, ps_mul(ca, cb, P), P)


def ls_div(A, B, P):
    va, ca = A
    vb, cb = B
    if ca[0] == 0:
        return (50, [0] * K_SERIES)
    return ls_norm(va - vb, ps_mul(ca, ps_inv(cb, P), P), P)


def ls_add(A, B, P):
    va, ca = A
    vb, cb = B
    if ca[0] == 0:
        return B
    if cb[0] == 0:
        return A
    if va > vb:
        va, ca, vb, cb = vb, cb, va, ca
    diff = vb - va
    if diff >= K_SERIES:
        return (va, ca)
    res = ca[:]
    for i in range(diff, K_SERIES):
        res[i] = (res[i] + cb[i - diff]) % P
    return ls_norm(va, res, P)


def ls_sub(A, B, P):
    return ls_add(A, (B[0], [(-x) % P for x in B[1]]), P)


def ls_poch_ratio(k, q_ps, P):
    one = [1] + [0] * (K_SERIES - 1)
    ratio = (0, one[:])
    qk = one[:]
    q2 = ps_mul(q_ps, q_ps, P)
    for _ in range(k):
        nf = ls_from_ps(ps_sub(one, ps_mul(q_ps, qk, P), P), P)
        df = ls_from_ps(ps_sub(one, ps_mul(q2, qk, P), P), P)
        ratio = ls_div(ls_mul(ratio, nf, P), df, P)
        qk = ps_mul(qk, q2, P)
    return ratio


# Dual numbers over Laurent series for exact d/dx at x = 1
def d_mul(X, Y, P):
    return (ls_mul(X[0], Y[0], P), ls_add(ls_mul(X[0], Y[1], P), ls_mul(X[1], Y[0], P), P))


def d_div(X, Y, P):
    v = ls_div(X[0], Y[0], P)
    num = ls_sub(ls_mul(X[1], Y[0], P), ls_mul(X[0], Y[1], P), P)
    return (v, ls_div(num, ls_mul(Y[0], Y[0], P), P))


def d_add(X, Y, P):
    return (ls_add(X[0], Y[0], P), ls_add(X[1], Y[1], P))


def d_sub(X, Y, P):
    return (ls_sub(X[0], Y[0], P), ls_sub(X[1], Y[1], P))


def d_const(A):
    return (A, (50, [0] * K_SERIES))


def d_1mxq(pow_x, exp_q, q_ps, P):
    one = [1] + [0] * (K_SERIES - 1)
    qe = ps_pow(q_ps, exp_q, P)
    v = ls_from_ps(ps_sub(one, qe, P), P)
    dv = ls_from_ps([(-pow_x * c) % P for c in qe], P)
    return (v, dv)


def d_qpoch(pow_x, start_q, k, q_ps, P):
    one = [1] + [0] * (K_SERIES - 1)
    res = ((0, one[:]), (50, [0] * K_SERIES))
    for j in range(k):
        res = d_mul(res, d_1mxq(pow_x, start_q + 2 * j, q_ps, P), P)
    return res


# ---------------------------------------------------------------------------
# Exact rational polynomial arithmetic in Q[q] (stdlib only)
# ---------------------------------------------------------------------------
def poly_trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return poly_trim(res)


def poly_mul(a, b):
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [Fraction(0)]
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    res[i + j] += ai * bj
    return poly_trim(res)


def poly_scale(a, c):
    if c == 0:
        return [Fraction(0)]
    return poly_trim([x * c for x in a])


def poly_pow(a, e):
    res = [Fraction(1)]
    base = a[:]
    while e:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_divmod(a, b):
    b = poly_trim(b[:])
    check(not (len(b) == 1 and b[0] == 0), "Division by zero polynomial")
    rem = poly_trim(a[:])
    deg_b = len(b) - 1
    lc_b = b[-1]
    if len(rem) - 1 < deg_b:
        return [Fraction(0)], rem
    quo = [Fraction(0)] * (len(rem) - deg_b)
    while len(rem) - 1 >= deg_b and not (len(rem) == 1 and rem[0] == 0):
        shift = len(rem) - 1 - deg_b
        coeff = rem[-1] / lc_b
        quo[shift] = coeff
        for i in range(deg_b + 1):
            rem[shift + i] -= coeff * b[i]
        poly_trim(rem)
    return poly_trim(quo), poly_trim(rem)


def poly_qint(m, step=1):
    """[m]_{q^step} = 1 + q^step + ... + q^{(m-1)*step}."""
    res = [Fraction(0)] * ((m - 1) * step + 1)
    for i in range(m):
        res[i * step] = Fraction(1)
    return poly_trim(res)


def poly_phi_pk(p, k):
    """Phi_{p^k}(q) = [p]_{q^{p^{k-1}}}."""
    return poly_qint(p, step=p ** (k - 1))


def poly_qbinom_2k_k(k, step=1):
    """Exact polynomial [2k choose k]_{q^step} in Z[q]."""
    num = [Fraction(1)]
    den = [Fraction(1)]
    for j in range(1, k + 1):
        # 1 - q^{(k+j)*step}
        f1 = [Fraction(0)] * ((k + j) * step + 1)
        f1[0] = Fraction(1)
        f1[-1] = Fraction(-1)
        num = poly_mul(num, f1)
        f2 = [Fraction(0)] * (j * step + 1)
        f2[0] = Fraction(1)
        f2[-1] = Fraction(-1)
        den = poly_mul(den, f2)
    q_poly, r_poly = poly_divmod(num, den)
    check(len(r_poly) == 1 and r_poly[0] == 0, "Non-exact q-binomial division")
    return q_poly


# ---------------------------------------------------------------------------
# CHECK 1: Lemma 1 (Exact x-shifted q-WZ pair & finite summation)
# ---------------------------------------------------------------------------
def qpoch_frac(a, step, k):
    res = Fraction(1, 1)
    cur = a
    for _ in range(k):
        res *= (1 - cur)
        cur *= step
    return res


def F_x_val(n, b, x, q):
    if b < n:
        return Fraction(0, 1)
    q2 = q * q
    return (
        (1 - x * x * (q ** (4 * b + 1))) / (1 - q)
        * (qpoch_frac(x * q, q2, b) / qpoch_frac(x * q2, q2, b)) ** 2
        * (qpoch_frac(x * x * q, q2, b + n) / qpoch_frac(x * x * q2, q2, b + n))
        * (qpoch_frac(q, q2, b - n) / qpoch_frac(q2, q2, b - n))
    )


def G_x_val(n, b, x, q):
    if b <= n:
        return Fraction(0, 1)
    q2 = q * q
    return (
        -(1 + x * (q ** (2 * n + 1))) / ((1 - q) * (1 - x * (q ** (2 * n + 1))))
        * ((1 - x * (q ** (2 * b))) ** 2)
        * (qpoch_frac(x * q, q2, b) / qpoch_frac(x * q2, q2, b)) ** 2
        * (qpoch_frac(x * x * q, q2, b + n) / qpoch_frac(x * x * q2, q2, b + n))
        * (qpoch_frac(q, q2, b - n - 1) / qpoch_frac(q2, q2, b - n - 1))
    )


def verify_check_1():
    for q in (Fraction(2, 3), Fraction(3, 5), Fraction(-2, 7)):
        for x in (Fraction(1, 1), Fraction(5, 7), Fraction(4, 3)):
            for n in range(5):
                for b in range(7):
                    lhs = F_x_val(n + 1, b, x, q) - F_x_val(n, b, x, q)
                    rhs = G_x_val(n, b + 1, x, q) - G_x_val(n, b, x, q)
                    check(lhs == rhs, f"Lemma 1 WZ failed at n={n}, b={b}, x={x}, q={q}")
            for m in (3, 5, 7, 9, 11):
                M = (m - 1) // 2
                k0 = sum((F_x_val(0, b, x, q) for b in range(M + 1)), Fraction(0, 1))
                wz_rhs = F_x_val(M, M, x, q) - sum(
                    (G_x_val(n, M + 1, x, q) for n in range(M)), Fraction(0, 1)
                )
                check(k0 == wz_rhs, f"Lemma 1 sum identity failed at m={m}, x={x}, q={q}")
    print("CHECK 1 PASSED: Exact x-shifted q-WZ pair and finite identity verified.")


# ---------------------------------------------------------------------------
# CHECK 2: Lemma 2 (Jackson's 6phi5 evaluation of M(x; q))
# ---------------------------------------------------------------------------
def verify_check_2():
    for q in (Fraction(2, 3), Fraction(3, 5)):
        q2 = q * q
        for x in (Fraction(1, 1), Fraction(5, 7), Fraction(7, 4)):
            for m in (3, 5, 7, 9, 11):
                M = (m - 1) // 2
                lhs = Fraction(0, 1)
                for b in range(M + 1):
                    term = (
                        (1 - x * x * (q ** (4 * b + 1))) / (1 - q)
                        * (qpoch_frac(x * x * q, q2, b) / qpoch_frac(q2, q2, b))
                        * (qpoch_frac(q, q2, b) / qpoch_frac(x * x * q2, q2, b))
                        * (qpoch_frac(x * x * (q ** (1 + m)), q2, b) / qpoch_frac(q ** (2 - m), q2, b))
                        * (qpoch_frac(q ** (1 - m), q2, b) / qpoch_frac(x * x * (q ** (2 + m)), q2, b))
                    )
                    lhs += term
                rhs = (
                    (1 - x * x * (q ** m)) / (1 - q)
                    * (qpoch_frac(x * x * q, q2, M) / qpoch_frac(x * x * q2, q2, M))
                    * (qpoch_frac(q ** (1 - m), q2, M) / qpoch_frac(q ** (2 - m), q2, M))
                )
                check(lhs == rhs, f"Lemma 2 Jackson 6phi5 failed at m={m}, x={x}, q={q}")
    print("CHECK 2 PASSED: Exact Jackson 6phi5 identity M(x; q) verified.")


# ---------------------------------------------------------------------------
# CHECK 3, 4, 5, 6: Pieces A, B, C, Cyclotomic Sum, Theorems 1 & 2 mod Phi_m^4
# ---------------------------------------------------------------------------
def verify_checks_3_to_6():
    one = [1] + [0] * (K_SERIES - 1)

    for m in (3, 5, 7, 9, 11, 15):
        M = (m - 1) // 2
        P, z = find_prime_and_root(m, 10**9)
        q_ps = [z, z] + [0] * (K_SERIES - 2)
        qm = ps_pow(q_ps, m, P)
        omq = ls_from_ps(ps_sub(one, q_ps, P), P)
        omqm = ls_from_ps(ps_sub(one, qm, P), P)
        m_q = ls_div(omqm, omq, P)
        pref_m = ls_mul(ls_from_ps(ps_pow(q_ps, (1 - m) // 2, P), P), m_q, P)
        basis3 = ls_mul(ls_mul(ls_mul(pref_m, m_q, P), m_q, P), ls_mul(omq, omq, P), P)
        basis2 = ls_mul(ls_mul(omq, pref_m, P), m_q, P)

        # Verify cyclotomic sum: sum_{j=0}^{M-1} z^{j+1}(1+z^{2j+1})/(1-z^{2j+1})^2 == (m^2-1)/24 * z^{-M}
        cyc_sum = 0
        for j in range(M):
            u = pow(z, (2 * j + 1) % m, P)
            term = pow(z, (j + 1) % m, P) * (1 + u) * pow((1 - u) % P, -2, P) % P
            cyc_sum = (cyc_sum + term) % P
        cyc_exp = ((m * m - 1) * pow(24, -1, P) * pow(z, (-M) % m, P)) % P
        check(cyc_sum == cyc_exp, f"Cyclotomic sum failed at m={m}")

        # Verify Lemma 6 derivative checks: M'(1) - Fx'(M,M) == 0 mod Phi_m^3 and (-sum Gx)'
        M_num = d_mul(d_1mxq(2, m, q_ps, P), d_mul(d_qpoch(2, 1, M, q_ps, P), d_qpoch(0, 1 - m, M, q_ps, P), P), P)
        M_den = d_mul(d_const(omq), d_mul(d_qpoch(2, 2, M, q_ps, P), d_qpoch(0, 2 - m, M, q_ps, P), P), P)
        M_x = d_div(M_num, M_den, P)

        p1 = d_div(d_qpoch(1, 1, M, q_ps, P), d_qpoch(1, 2, M, q_ps, P), P)
        p2 = d_div(d_qpoch(2, 1, 2 * M, q_ps, P), d_qpoch(2, 2, 2 * M, q_ps, P), P)
        FxMM = d_mul(d_div(d_1mxq(2, 2 * m - 1, q_ps, P), d_const(omq), P), d_mul(d_mul(p1, p1, P), p2, P), P)
        diff_MFx = ls_sub(M_x[1], FxMM[1], P)
        check(diff_MFx[0] >= 3, f"M'(1) - Fx'(M,M) valuation < 3 at m={m}")

        # Verify (-sum Gx)' with corrected x*q^{2n+1}
        sum_mGx = ((50, [0] * K_SERIES), (50, [0] * K_SERIES))
        r1 = d_div(d_qpoch(1, 1, M + 1, q_ps, P), d_qpoch(1, 2, M + 1, q_ps, P), P)
        r1_sq = d_mul(r1, r1, P)
        f_sq = d_mul(d_1mxq(1, 2 * M + 2, q_ps, P), d_1mxq(1, 2 * M + 2, q_ps, P), P)
        for n in range(M):
            qe = ps_pow(q_ps, 2 * n + 1, P)
            num1 = (ls_from_ps(ps_add(one, qe, P), P), ls_from_ps(qe[:], P))
            den1 = d_mul(d_const(omq), d_1mxq(1, 2 * n + 1, q_ps, P), P)
            r2 = d_div(d_qpoch(2, 1, M + 1 + n, q_ps, P), d_qpoch(2, 2, M + 1 + n, q_ps, P), P)
            r3 = d_div(d_qpoch(0, 1, M - n, q_ps, P), d_qpoch(0, 2, M - n, q_ps, P), P)
            term = d_mul(d_div(num1, den1, P), d_mul(f_sq, d_mul(r1_sq, d_mul(r2, r3, P), P), P), P)
            sum_mGx = d_add(sum_mGx, term, P)
        quot_G = ls_div(sum_mGx[1], basis2, P)
        check(
            quot_G[0] == 0 and quot_G[1][0] == (-(m * m - 1) * pow(6, -1, P)) % P,
            f"(-sum Gx)' failed at m={m}",
        )

        # Verify Piece A (H_{a,t} == 1 mod Phi_m^3), Piece B, Piece C, and Theorem 1 for a = 0..3
        max_a = 3
        pr = [ls_poch_ratio(k, q_ps, P) for k in range(2 * max_a * m + 2 * M + 2)]
        for a in range(max_a + 1):
            # Check H_{a,t}(q^m) == 1 mod Phi_m^3 for every odd t in [1, m-2]
            for t in range(1, m - 1, 2):
                qt = ps_pow(q_ps, t, P)
                H_at = (0, one[:])
                for i in range(a):
                    f1 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, 2 * i, P), qt, P), P), P)
                    f2 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, -(2 * i + 2), P), qt, P), P), P)
                    f3 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, 2 * i + 1, P), qt, P), P), P)
                    f4 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, -(2 * i + 1), P), qt, P), P), P)
                    blk = ls_div(ls_mul(f1, f2, P), ls_mul(f3, f4, P), P)
                    blk2 = ls_mul(blk, blk, P)
                    H_at = ls_mul(H_at, ls_mul(blk2, blk2, P), P)
                g1 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, 2 * a, P), qt, P), P), P)
                g2 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, -(2 * a + 1), P), qt, P), P), P)
                g_rat = ls_div(g1, g2, P)
                H_at = ls_mul(H_at, ls_mul(g_rat, g_rat, P), P)
                h1 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, 4 * a, P), qt, P), P), P)
                h2 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, -(4 * a + 2), P), qt, P), P), P)
                h3 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, 4 * a + 1, P), qt, P), P), P)
                h4 = ls_from_ps(ps_sub(one, ps_mul(ps_pow(qm, -(4 * a + 1), P), qt, P), P), P)
                H_at = ls_mul(H_at, ls_div(ls_mul(h1, h2, P), ls_mul(h3, h4, P), P), P)
                diff_H = ls_sub(H_at, (0, one[:]), P)
                check(diff_H[0] >= 3, f"H_{{a,t}} != 1 mod Phi_m^3 at m={m}, a={a}, t={t}")

            # Verify full Theorem 1 block-a congruence mod Phi_m^4
            S_a = (50, [0] * K_SERIES)
            for b in range(M + 1):
                k = a * m + b
                f = ls_div(ls_from_ps(ps_sub(one, ps_pow(q_ps, 4 * k + 1, P), P), P), omq, P)
                r2 = ls_mul(pr[k], pr[k], P)
                S_a = ls_add(S_a, ls_mul(f, ls_mul(r2, r2, P), P), P)
            fa = ls_div(ls_from_ps(ps_sub(one, ps_pow(qm, 4 * a + 1, P), P), P), omqm, P)
            ra = ls_poch_ratio(a, qm, P)
            ra2 = ls_mul(ra, ra, P)
            rhs_main = ls_mul(pref_m, ls_mul(fa, ls_mul(ra2, ra2, P), P), P)
            coeff_frac = Fraction(m * m - 1, 24) * (4 * a + 1) * (8 * a * a + 4 * a + 1) * (poch_half_ratio(a) ** 4)
            coeff_mod = (coeff_frac.numerator * pow(coeff_frac.denominator, -1, P)) % P
            rhs_corr = (basis3[0], [(c * coeff_mod) % P for c in basis3[1]])
            err = ls_sub(ls_sub(S_a, rhs_main, P), rhs_corr, P)
            check(err[0] >= 4, f"Theorem 1 failed at m={m}, a={a}: err_v={err[0]}")

    # Verify Theorem 2 (both d=2 half-sum and d=1 full-sum) for composite & prime pairs (m, N)
    for m, N in ((3, 3), (3, 5), (5, 3), (5, 5), (7, 3), (9, 3), (3, 9), (5, 7)):
        P, z = find_prime_and_root(m, 10**9)
        q_ps = [z, z] + [0] * (K_SERIES - 2)
        qm = ps_pow(q_ps, m, P)
        omq = ls_from_ps(ps_sub(one, q_ps, P), P)
        omqm = ls_from_ps(ps_sub(one, qm, P), P)
        m_q = ls_div(omqm, omq, P)
        pref_m = ls_mul(ls_from_ps(ps_pow(q_ps, (1 - m) // 2, P), P), m_q, P)
        basis3 = ls_mul(ls_mul(ls_mul(pref_m, m_q, P), m_q, P), ls_mul(omq, omq, P), P)

        for d in (2, 1):
            lim_L = (m * N - 1) // d
            lim_R = (N - 1) // d
            # Compute LHS
            L_sum = (50, [0] * K_SERIES)
            ratio = (0, one[:])
            qk = one[:]
            q2 = ps_mul(q_ps, q_ps, P)
            q4 = ps_mul(q2, q2, P)
            q4k1 = q_ps[:]
            for k in range(lim_L + 1):
                f = ls_div(ls_from_ps(ps_sub(one, q4k1, P), P), omq, P)
                r2 = ls_mul(ratio, ratio, P)
                L_sum = ls_add(L_sum, ls_mul(f, ls_mul(r2, r2, P), P), P)
                if k < lim_L:
                    nf = ls_from_ps(ps_sub(one, ps_mul(q_ps, qk, P), P), P)
                    df = ls_from_ps(ps_sub(one, ps_mul(q2, qk, P), P), P)
                    ratio = ls_div(ls_mul(ratio, nf, P), df, P)
                    qk = ps_mul(qk, q2, P)
                    q4k1 = ps_mul(q4k1, q4, P)
            # Compute RHS main
            R_sum = (50, [0] * K_SERIES)
            ratio = (0, one[:])
            qk = one[:]
            qm2 = ps_mul(qm, qm, P)
            qm4 = ps_mul(qm2, qm2, P)
            qm4k1 = qm[:]
            for a in range(lim_R + 1):
                f = ls_div(ls_from_ps(ps_sub(one, qm4k1, P), P), omqm, P)
                r2 = ls_mul(ratio, ratio, P)
                R_sum = ls_add(R_sum, ls_mul(f, ls_mul(r2, r2, P), P), P)
                if a < lim_R:
                    nf = ls_from_ps(ps_sub(one, ps_mul(qm, qk, P), P), P)
                    df = ls_from_ps(ps_sub(one, ps_mul(qm2, qk, P), P), P)
                    ratio = ls_div(ls_mul(ratio, nf, P), df, P)
                    qk = ps_mul(qk, qm2, P)
                    qm4k1 = ps_mul(qm4k1, qm4, P)
            R_main = ls_mul(pref_m, R_sum, P)
            if d == 2:
                tail = (N ** 4) * (poch_half_ratio((N - 1) // 2) ** 4)
            else:
                tail = ((2 * N) ** 4) * (poch_half_ratio(N) ** 4)
            coeff_frac = Fraction(m * m - 1, 24) * tail
            coeff_mod = (coeff_frac.numerator * pow(coeff_frac.denominator, -1, P)) % P
            R_corr = (basis3[0], [(c * coeff_mod) % P for c in basis3[1]])
            err = ls_sub(ls_sub(L_sum, R_main, P), R_corr, P)
            check(err[0] >= 4, f"Theorem 2 failed at m={m}, N={N}, d={d}: err_v={err[0]}")

    print("CHECKS 3-6 PASSED: Cyclotomic sum, Pieces A/B/C, Theorems 1 & 2 verified mod Phi_m^4.")


# ---------------------------------------------------------------------------
# CHECK 7: Exact polynomial division in Z_{(p)}[q] + backward-induction p-integrality
# ---------------------------------------------------------------------------
def verify_check_7():
    # Part 7a: Exact polynomial divisibility M_r(q)(D_r(q) - R_r(q)) / prod Phi_{p^j}^4 in Z_{(p)}[q]
    def neg_qpoch_poly(k, step=1):
        res = [Fraction(1)]
        for j in range(1, k + 1):
            f = [Fraction(0)] * (j * step + 1)
            f[0] = Fraction(1)
            f[-1] = Fraction(1)
            res = poly_mul(res, f)
        return res

    for p, r, d in ((3, 1, 2), (3, 1, 1), (3, 2, 2), (5, 1, 2), (5, 1, 1)):
        Nr = (p**r - 1) // d
        Nr1 = (p ** (r - 1) - 1) // d
        A_Nr = neg_qpoch_poly(Nr, step=1)
        A_Nr1 = neg_qpoch_poly(Nr1, step=p)
        A_Nr_8 = poly_pow(A_Nr, 8)
        A_Nr1_8 = poly_pow(A_Nr1, 8)

        Lr_poly = [Fraction(0)]
        for k in range(Nr + 1):
            rem = [Fraction(1)]
            for j in range(k + 1, Nr + 1):
                f = [Fraction(0)] * (j + 1)
                f[0] = Fraction(1)
                f[-1] = Fraction(1)
                rem = poly_mul(rem, f)
            term = poly_mul(poly_qint(4 * k + 1, 1), poly_pow(poly_qbinom_2k_k(k, 1), 4))
            term = poly_mul(term, poly_pow(rem, 8))
            Lr_poly = poly_add(Lr_poly, term)

        Lr1_poly = [Fraction(0)]
        for k in range(Nr1 + 1):
            rem = [Fraction(1)]
            for j in range(k + 1, Nr1 + 1):
                f = [Fraction(0)] * (j * p + 1)
                f[0] = Fraction(1)
                f[-1] = Fraction(1)
                rem = poly_mul(rem, f)
            term = poly_mul(poly_qint(4 * k + 1, p), poly_pow(poly_qbinom_2k_k(k, p), 4))
            term = poly_mul(term, poly_pow(rem, 8))
            Lr1_poly = poly_add(Lr1_poly, term)

        sh = (p**r - 1) // 2
        q_sh = [Fraction(0)] * sh + [Fraction(1)]
        q_sh_p = [Fraction(0)] * (sh - (p - 1) // 2) + [Fraction(1)]
        MD = poly_sub(
            poly_mul(poly_mul(q_sh, Lr_poly), A_Nr1_8),
            poly_mul(poly_mul(poly_mul(q_sh_p, poly_qint(p, 1)), Lr1_poly), A_Nr_8),
        )

        # Backward induction for c_j
        alphas = {}
        for j in range(1, r + 1):
            N = p ** (r - j)
            tail = (N**4) * (poch_half_ratio((N - 1) // 2) ** 4) if d == 2 else ((2 * N) ** 4) * (poch_half_ratio(N) ** 4)
            alphas[j] = Fraction(p ** (2 * j) - p ** (2 * j - 2), 24) * tail
        cs = {}
        for j in range(r, 0, -1):
            val = alphas[j] / (p ** (4 * (r - j)))
            for k in range(j + 1, r + 1):
                val -= cs[k] / (p ** (k - j))
            cs[j] = val

        omq2 = [Fraction(1), Fraction(-2), Fraction(1)]  # (1 - q)^2
        MR = [Fraction(0)]
        for j in range(1, r + 1):
            prod_phi = [Fraction(1)]
            for i in range(j + 1, r + 1):
                prod_phi = poly_mul(prod_phi, poly_pow(poly_phi_pk(p, i), 4))
            q_exp = [Fraction(0)] * (sh - (p**j - 1) // 2) + [Fraction(1)]
            term = poly_mul(omq2, q_exp)
            term = poly_mul(term, poly_pow(poly_qint(p**j, 1), 3))
            term = poly_mul(term, prod_phi)
            term = poly_scale(term, cs[j])
            MR = poly_add(MR, term)
        MR = poly_mul(poly_mul(MR, A_Nr_8), A_Nr1_8)

        P_mod = [Fraction(1)]
        for j in range(1, r + 1):
            P_mod = poly_mul(P_mod, poly_pow(poly_phi_pk(p, j), 4))
        quo, rem = poly_divmod(poly_sub(MD, MR), P_mod)
        check(len(rem) == 1 and rem[0] == 0, f"Polynomial division nonzero rem at p={p}, r={r}, d={d}")
        min_vp_q = min(vp_frac(c, p) for c in quo)
        expected_min = -1 if p == 3 else 0
        check(min_vp_q >= expected_min, f"Quotient p-integrality failed at p={p}, r={r}, d={d}: min_vp={min_vp_q}")

    # Part 7b: Verify backward induction v_p(c_j) >= j - 1 (p>=5) and v_3(c_j) >= j - 2 (p=3)
    for p in (3, 5, 7, 11, 13, 17):
        for r in range(1, 5):
            for d in (2, 1):
                alphas = {}
                for j in range(1, r + 1):
                    N = p ** (r - j)
                    # Compute exact rational tail when N <= 200 (larger N skipped in this spot-check)
                    if N <= 200:
                        tail = (N**4) * (poch_half_ratio((N - 1) // 2) ** 4) if d == 2 else ((2 * N) ** 4) * (poch_half_ratio(N) ** 4)
                    else:
                        continue
                    alphas[j] = Fraction(p ** (2 * j) - p ** (2 * j - 2), 24) * tail
                if len(alphas) < r:
                    continue
                cs = {}
                for j in range(r, 0, -1):
                    val = alphas[j] / (p ** (4 * (r - j)))
                    for k in range(j + 1, r + 1):
                        val -= cs[k] / (p ** (k - j))
                    cs[j] = val
                    bound = (j - 2) if p == 3 else (j - 1)
                    check(vp_frac(cs[j], p) >= bound, f"c_j valuation failed at p={p}, r={r}, j={j}, d={d}")

    print("CHECK 7 PASSED: Exact polynomial divisibility in Z_{(p)}[q] and peeling integrality verified.")


# ---------------------------------------------------------------------------
# CHECK 8: Direct exact arithmetic verification of Theorems 3, 4, and 5
# ---------------------------------------------------------------------------
def sum_C_mod_pk(N, p, mod_exp):
    """
    Exact computation of S(N) = sum_{k=0}^N (4k+1) ((1/2)_k / k!)^4 mod p^{mod_exp}.
    Maintains exact p-adic representation t_k = p^v * u (mod p^{mod_exp + extra}).
    Since t_k = (2k choose k)/4^k is p-integral for all odd p, v >= 0 always!
    """
    mod = p ** mod_exp
    # Maintain (1/2)_k / k! = p^e * u mod p^{mod_exp + 20} (extra precision for dividing out p)
    extra = 25
    work_mod = p ** (mod_exp + extra)
    e = 0
    u = 1
    total = 0
    for k in range(N + 1):
        # Add (4k+1) * (p^e * u)^4 mod p^{mod_exp}
        if 4 * e < mod_exp:
            pe4 = p ** (4 * e)
            u4 = pow(u, 4, mod)
            total = (total + (4 * k + 1) * pe4 * u4) % mod
        if k < N:
            num = 2 * k + 1
            den = 2 * (k + 1)
            vn = 0
            while num % p == 0:
                num //= p
                vn += 1
            vd = 0
            while den % p == 0:
                den //= p
                vd += 1
            e += vn - vd
            u = (u * num * pow(den, -1, work_mod)) % work_mod
    return total


def verify_check_8():
    # Exact Fraction verification for small cases
    def C_sum_exact(N):
        s = Fraction(0, 1)
        t = Fraction(1, 1)
        for k in range(N + 1):
            s += (4 * k + 1) * (t**4)
            t *= Fraction(2 * k + 1, 2 * (k + 1))
        return s

    for p, max_r in ((5, 3), (7, 2), (11, 2)):
        for d in (2, 1):
            prev = Fraction(1, 1)
            for r in range(1, max_r + 1):
                N = (p**r - 1) // d
                if N > 150:
                    continue
                cur = C_sum_exact(N)
                v = vp_frac(cur - p * prev, p)
                check(v >= 4 * r, f"Exact Fraction check failed at p={p}, r={r}, d={d}: v={v}")
                prev = cur

    # Exact modular arithmetic verification for higher p and r (Theorem 3 & Theorem 4)
    test_cases = [
        (5, 4),
        (7, 3),
        (11, 2),
        (13, 2),
        (17, 2),
        (19, 2),
        (23, 2),
        (29, 2),
        (31, 2),
    ]
    for p, max_r in test_cases:
        for d in (2, 1):
            for r in range(1, max_r + 1):
                mod_exp = 4 * r + 2
                s_r = sum_C_mod_pk((p**r - 1) // d, p, mod_exp)
                s_prev = sum_C_mod_pk((p ** (r - 1) - 1) // d, p, mod_exp)
                diff = (s_r - p * s_prev) % (p ** mod_exp)
                v = vp_int(diff, p) if diff != 0 else mod_exp
                check(v >= 4 * r, f"Modular check failed at p={p}, r={r}, d={d}: v={v} < {4*r}")

    # Theorem 5: Sharp p = 3 resolution (holds mod 3^{4r-1}, fails mod 3^{4r}!)
    for d in (2, 1):
        for r in range(1, 6):
            mod_exp = 4 * r + 2
            s_r = sum_C_mod_pk((3**r - 1) // d, 3, mod_exp)
            s_prev = sum_C_mod_pk((3 ** (r - 1) - 1) // d, 3, mod_exp)
            diff = (s_r - 3 * s_prev) % (3 ** mod_exp)
            v = vp_int(diff, 3) if diff != 0 else mod_exp
            check(v >= 4 * r - 1, f"p=3 theorem failed at r={r}, d={d}: v={v} < {4*r-1}")
            if r <= 5:
                # Confirm exact sharpness v_3 == 4r - 1 for half-sum (and check full-sum)
                if d == 2:
                    check(v == 4 * r - 1, f"p=3 half-sum sharpness unexpected at r={r}: v={v}")

    print("CHECK 8 PASSED: Theorems 3 (Swisher C.3), 4 (Guo-Wang CC), and 5 (sharp p=3) verified.")


def verify_check_9():
    # Telescoping (4a+1)(8a^2+4a+1) t_a = (2a+2)^4 t_{a+1} - (2a)^4 t_a and closed forms
    t = [poch_half_ratio(a) ** 4 for a in range(62)]
    for a in range(60):
        lhs = (4 * a + 1) * (8 * a * a + 4 * a + 1) * t[a]
        check(lhs == (2 * a + 2) ** 4 * t[a + 1] - (2 * a) ** 4 * t[a], f"telescope step a={a}")
    for K in range(30):
        s = sum(((4 * a + 1) * (8 * a * a + 4 * a + 1) * t[a] for a in range(K + 1)), Fraction(0))
        check(s == (2 * K + 1) ** 4 * t[K], f"half closed form K={K}")
        check(s == (2 * K + 2) ** 4 * t[K + 1], f"full closed form K={K}")
    # Weights of H_{a,t}: sum c = sum c e = sum c e^2 = 0; prefactor exponent sum = -M
    for a in range(40):
        w = []
        for i in range(a):
            w += [(4, 2 * i), (4, -(2 * i + 2)), (-4, 2 * i + 1), (-4, -(2 * i + 1))]
        w += [(2, 2 * a), (-2, -(2 * a + 1)), (1, 4 * a), (1, -(4 * a + 2)), (-1, 4 * a + 1), (-1, -(4 * a + 1))]
        for k in range(3):
            check(sum(c * e**k for c, e in w) == 0, f"H weight moment {k} at a={a}")
    for M in range(40):
        check(sum(2 * (2 * j + 1) - (2 * M + 1) for j in range(M)) == -M, f"prefactor sum M={M}")
    print("CHECK 9 PASSED: Telescoping closed forms, H_{a,t} weight moments, prefactor exponent sum.")


def main():
    verify_check_1()
    verify_check_2()
    verify_checks_3_to_6()
    verify_check_7()
    verify_check_8()
    verify_check_9()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
