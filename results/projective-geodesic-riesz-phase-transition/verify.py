r"""Standalone stdlib-only verification for the Exact Geodesic Riesz Energy Phase Transition
on All Compact Projective Spaces FP^d.

Main Theorem: For every compact projective space FP^d (F in {R, C, H}, d >= 2, or OP^2)
of real dimension D = m*d (m = dim_R F in {1, 2, 4, 8}), with Jacobi parameters
alpha = D/2 - 1, beta = m/2 - 1, and critical exponent s_c = (D - m)/2 - 1 = alpha - beta - 1:
  - Unconditional odd-degree positivity: c_n(K_s) > 0 for all s in (-1, D) and all odd n >= 1.
  - Sufficiency (strict positivity): c_n(K_s) > 0 for all s in [s_c, D) and all n >= 1.
  - Necessity: for every s in (-1, s_c), c_n(K_s) < 0 for all sufficiently large even n.

Uses ONLY Python 3 standard library (math, fractions, decimal, sys).
Run: python -O -W error verify.py
"""

from decimal import Decimal, getcontext
from fractions import Fraction as Fr
import math
import sys


def require(cond: bool, msg: str, verbose: bool = True) -> None:
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)
    if verbose:
        print("ok  ", msg)


# ------------------------------------------------------------------ High-precision Decimal helpers
def setup_decimal(prec: int = 60) -> None:
    getcontext().prec = prec


def dec_pi() -> Decimal:
    """Compute pi to current Decimal precision via Machin's formula."""
    prec = getcontext().prec
    getcontext().prec = prec + 12

    def atan_inv(n: int) -> Decimal:
        x = Decimal(1) / Decimal(n)
        x2 = x * x
        term = x
        total = x
        k = 1
        while True:
            term = -term * x2
            add = term / Decimal(2 * k + 1)
            if add == 0:
                break
            total += add
            k += 1
        return total

    res = Decimal(16) * atan_inv(5) - Decimal(4) * atan_inv(239)
    getcontext().prec = prec
    return +res


def dec_sin_cos(x: Decimal) -> tuple[Decimal, Decimal]:
    """Compute (sin x, cos x) by Taylor series (suitable for moderate |x|)."""
    prec = getcontext().prec
    getcontext().prec = prec + 12
    x2 = x * x
    s_term = x
    c_term = Decimal(1)
    s_sum = s_term
    c_sum = c_term
    k = 1
    while True:
        c_term = -c_term * x2 / Decimal((2 * k - 1) * (2 * k))
        s_term = -s_term * x2 / Decimal((2 * k) * (2 * k + 1))
        c_sum += c_term
        s_sum += s_term
        if c_term == 0 and s_term == 0:
            break
        k += 1
    getcontext().prec = prec
    return +s_sum, +c_sum


def dec_si_cin(x: Decimal) -> tuple[Decimal, Decimal]:
    """Compute Si(x) = int_0^x sin(t)/t dt and Cin(x) = int_0^x (1 - cos(t))/t dt."""
    prec = getcontext().prec
    getcontext().prec = prec + 16
    x2 = x * x
    # Si(x) = sum_{k>=0} (-1)^k x^{2k+1} / ((2k+1) * (2k+1)!)
    # Cin(x) = sum_{k>=1} (-1)^{k-1} x^{2k} / ((2k) * (2k)!)
    si_sum = x
    cin_sum = Decimal(0)
    pow_term = x  # x^{2k+1} / (2k+1)!
    k = 0
    while True:
        # Even term for Cin: (-1)^k * x^{2k+2} / ((2k+2)*(2k+2)!)
        even_pow = pow_term * x / Decimal(2 * k + 2)
        cin_add = even_pow / Decimal(2 * k + 2)
        cin_sum += cin_add if (k % 2 == 0) else -cin_add
        # Next odd term for Si: (-1)^{k+1} * x^{2k+3} / ((2k+3)*(2k+3)!)
        pow_term = even_pow * x / Decimal(2 * k + 3)
        si_add = pow_term / Decimal(2 * k + 3)
        si_sum += si_add if ((k + 1) % 2 == 0) else -si_add
        if abs(cin_add) < Decimal(10) ** (-(prec + 12)) and abs(si_add) < Decimal(10) ** (-(prec + 12)):
            break
        k += 1
    getcontext().prec = prec
    return +si_sum, +cin_sum


def dec_gamma_quarter() -> tuple[Decimal, Decimal]:
    """Compute Gamma(1/4) and Gamma(3/4) via AGM: Gamma(1/4)^2 = (2*pi)^{3/2} / M(1, sqrt(2))."""
    prec = getcontext().prec
    getcontext().prec = prec + 12
    pi = dec_pi()
    a = Decimal(1)
    b = Decimal(2).sqrt()
    for _ in range(20):
        a, b = (a + b) / Decimal(2), (a * b).sqrt()
        if abs(a - b) < Decimal(10) ** (-(prec + 10)):
            break
    g14 = ((Decimal(2) * pi) ** Decimal("1.5") / a).sqrt()
    g34 = pi * Decimal(2).sqrt() / g14
    getcontext().prec = prec
    return +g14, +g34


def dec_frac(q: Fr) -> Decimal:
    return Decimal(q.numerator) / Decimal(q.denominator)


# ------------------------------------------------------------------ Part 1: Exact Rational Algebraic Identities
def part_1_algebraic_identities() -> None:
    print("== Part 1: Exact rational algebraic identities (Fractions)")

    # 1A & 1B: Exact step-ratio numerator minus denominator Delta(a, b, n, s)
    # Polynomial of degree <= 3 in (a, b, n, s), so agreement on a 5x5x5x5 rational grid
    # proves exact multivariate polynomial identity by Schwartz-Zippel / Lagrange interpolation.
    def num_fn(a: Fr, b: Fr, n: Fr, s: Fr) -> Fr:
        return (n + b + 1) * (n + s / 2) * (n + a + b + Fr(5, 2))

    def den_fn(a: Fr, b: Fr, n: Fr, s: Fr) -> Fr:
        return (n + a + b + 2 - s / 2) * (n + a + 1) * (n - Fr(1, 2))

    grid = [Fr(k, 2) for k in range(-2, 4)]
    for a in grid:
        for b in grid:
            sc = a - b - 1
            for n in grid:
                for delta in grid:
                    s = sc + delta
                    lhs = num_fn(a, b, n, s) - den_fn(a, b, n, s)
                    base0 = (2 * b + 3) * (sc + 1) * (2 * b + sc + 4) / 4
                    slope = n * n + (a + b + 2) * n + (a * (2 * b + 1) + (2 * b + 1) * (b + 3) + 1) / 4
                    rhs = base0 + delta * slope
                    require(lhs == rhs, f"1A/1B identity failed at a={a}, b={b}, n={n}, delta={delta}", verbose=False)
    require(True, "1A/1B Exact Delta(a,b,n,s) = (2b+3)(s_c+1)(2b+s_c+4)/4 + (s-s_c)*[n^2+(a+b+2)n+...] verified on full degree-4 grid")

    # 1C & 1D: Lemma 4 (s = -1/2) factorization identity (degree 8 in u)
    for k in range(-5, 6):
        u = Fr(k, 3)
        p1 = (1 - u) * (1 + u) ** 3 * (1 - u / 2) ** 4
        p2 = (1 - u * u) * ((1 + u) * (1 - u / 2) ** 2) ** 2
        require(p1 == p2, f"1C factorization failed at u={u}", verbose=False)
        require((1 + u) * (1 - u / 2) ** 2 == 1 - Fr(3, 4) * u * u + Fr(1, 4) * u ** 3,
                f"1D polynomial failed at u={u}", verbose=False)
    require(True, "1C/1D Lemma 4 (s=-1/2) polynomial identities verified exactly")

    # 1E & 1F: Lemma 6 exact Phi_x(y, q) decomposition (substitute r = sqrt(q), so q = r^2)
    # Polynomial of degree <= 10 in (r, u), verify on 11x11 grid
    for rk in range(1, 12):
        r = Fr(rk, 13)
        q = r * r
        for uk in range(1, 12):
            u = Fr(uk, 15)
            lhs = Fr(3, 2) * (1 - q * q) + (1 + q) * r * u * (1 - u) - (u * u / q) * (1 - q ** 3 * u * u)
            rhs = ((Fr(3, 2) * (1 - q * q) - (u * u / q) * (1 - q ** 3))
                   + ((u * r - u * u * q * q) + (u * q * r - u ** 3 * q * q)) * (1 - u))
            require(lhs == rhs, f"1E Phi_x decomposition failed at r={r}, u={u}", verbose=False)
        piece = Fr(3, 2) * (1 - q * q) - q * (1 - q ** 3)
        factored = (1 - q) ** 2 * (2 * q * q + 4 * q + 3) / 2
        require(piece == factored, f"1F Piece A-1 identity failed at q={q}", verbose=False)
    require(True, "1E/1F Lemma 6 exact Phi_x(y, q) decomposition and positivity factorization verified")

    # 1G: Lemma 6 exact log-derivative identity for LB(y)
    # d/dy log[y(2y+9/4) / ((y+2)(y+3/2)^{1/2}(2y+3)^{1/4}(y+3/4)^{1/4})]
    # = 1/y + 1/(y+9/8) - 1/(y+2) - 3/4 * 1/(y+3/2) - 1/4 * 1/(y+3/4)
    for k in range(1, 12):
        y = Fr(k, 3)
        lhs = (1 / y + Fr(2, 1) / (2 * y + Fr(9, 4))
               - 1 / (y + 2)
               - Fr(1, 2) / (y + Fr(3, 2))
               - Fr(1, 4) * 2 / (2 * y + 3)
               - Fr(1, 4) / (y + Fr(3, 4)))
        rhs = (Fr(3, 4) * (1 / y - 1 / (y + 2))
               + Fr(1, 4) * (1 / y - 1 / (y + Fr(3, 4)))
               + Fr(3, 4) * (1 / (y + Fr(9, 8)) - 1 / (y + Fr(3, 2)))
               + Fr(1, 4) * (1 / (y + Fr(9, 8)) - 1 / (y + 2)))
        require(lhs == rhs, f"1G log-derivative identity failed at y={y}", verbose=False)
    require(True, "1G Lemma 6 exact d/dy log(LB(y)) = sum of four positive differences verified")

    # 1H: Chu-Vandermonde identity check for Jacobi polynomial beta-integral derivation
    def gen_binom(x: Fr, k: int) -> Fr:
        num = Fr(1)
        for j in range(k):
            num *= (x - j)
        return num / math.factorial(k)

    for n in range(7):
        for a in [Fr(0), Fr(1, 2), Fr(3, 2), Fr(7, 3)]:
            for b in [Fr(-1, 2), Fr(1, 3), Fr(-5, 4), Fr(2)]:
                s = sum((gen_binom(a, n - k) * gen_binom(b, k) for k in range(n + 1)), Fr(0))
                require(s == gen_binom(a + b, n), f"1H Chu-Vandermonde failed for n={n}, a={a}, b={b}", verbose=False)
    require(True, "1H Exact Chu-Vandermonde identity verified for generalized binomials")


# ------------------------------------------------------------------ Part 2: High-Precision Proof Constants
def part_2_proof_constants() -> None:
    print("== Part 2: High-precision proof constants (60-digit Decimal)")
    setup_decimal(60)
    pi = dec_pi()
    e = Decimal(1).exp()
    g14, g34 = dec_gamma_quarter()

    # 2A: Lemma 5a at s = 1/2 (Wendel lower bound) and s = 4
    s12_wendel = Decimal(16) * (Decimal("1.5") ** Decimal("0.75")) / (Decimal(15) * Decimal(5).sqrt())
    require(s12_wendel > Decimal("0.5"), f"2A Lemma 5a Wendel lower bound at s=1/2: {s12_wendel:.10f} > 1/2")
    require(Fr(221184, 1265625) > Fr(1, 16), "2A' Exact rational fourth-power check: 221184/1265625 > 1/16")

    s4_val = (pi ** Decimal("3.5")) / Decimal(64)
    require(s4_val > Decimal("0.5"), f"2B Lemma 5a at s=4: pi^(7/2)/64 = {s4_val:.10f} > 1/2")

    # 2C: Lemma 5b base K=2 and ratio
    b5_base = (pi ** Decimal("1.5")) / Decimal(8)
    require(b5_base > Decimal("0.5"), f"2C Lemma 5b base K=2: pi^(3/2)/8 = {b5_base:.10f} > 1/2")
    b5_ratio = pi * pi * e * Decimal(3).sqrt() / Decimal(40)
    require(b5_ratio > Decimal(1), f"2D Lemma 5b step ratio lower bound: pi^2*e*sqrt(3)/40 = {b5_ratio:.10f} > 1")

    # 2E: Lemma 5c endpoints and ratio
    c5_l2 = Decimal(32 * 35) / (Decimal(3) * (pi ** 4) * Decimal(6).sqrt())
    require(c5_l2 > Decimal("0.5"), f"2E Lemma 5c at l=2, s=4: {c5_l2:.10f} > 1/2")
    c5_m2 = Decimal(1120) / (Decimal(3) * (pi ** 4) * Decimal(8).sqrt())
    require(c5_m2 > Decimal("0.5"), f"2F Lemma 5c at M=2: {c5_m2:.10f} > 1/2")
    c5_ratio = Decimal(99 * 4) / (Decimal(25) * pi * pi) * Decimal("0.8").sqrt()
    require(c5_ratio > Decimal(1), f"2G Lemma 5c step ratio lower bound: {c5_ratio:.10f} > 1")

    # 2H: Lemma 6 universal bound LB(1) > 85*pi/96 > 2
    l6_lb1 = Decimal(85) * pi / (Decimal(48) * (Decimal("8.75") ** Decimal("0.25")))
    l6_simp = Decimal(85) * pi / Decimal(96)
    require(l6_lb1 > l6_simp and l6_simp > Decimal(2),
            f"2H Lemma 6 universal bound: LB(1)={l6_lb1:.10f} > 85*pi/96={l6_simp:.10f} > 2")

    # 2I: Low-dimensional spaces RP^3, CP^2, RP^2
    require(Decimal(3) * pi * pi / Decimal(8) > Decimal(3),
            f"2I Low-dim slope bound: 3*pi^2/8 = {Decimal(3)*pi*pi/Decimal(8):.10f} > 3")
    rp3_val = Decimal(7) * Decimal(6).sqrt() * (pi ** Decimal("1.5")) / Decimal(48)
    cp2_val = Decimal(35) * (Decimal(6) * pi).sqrt() / Decimal(64)
    rp2_val = Decimal(16) * (Decimal(6) ** Decimal("0.25")) * pi.sqrt() * g14 / (Decimal(77) * g34 * g34)
    rp2_elem = Decimal(27) * (Decimal(24) ** Decimal("0.25")) * (pi ** Decimal("1.5")) / Decimal(308)
    require(rp3_val > Decimal(1), f"2J RP^3 exact base g_2(0)*R(2) = {rp3_val:.10f} > 1")
    require(cp2_val > Decimal(1), f"2K CP^2 exact base g_2(0)*R(2) = {cp2_val:.10f} > 1")
    require(rp2_val >= rp2_elem and rp2_elem > Decimal(1),
            f"2L RP^2 exact base g_2(-1/2)*R(2) = {rp2_val:.10f} >= elem {rp2_elem:.10f} > 1")

    # 2M: Lemma 1 Master Trigonometric-Laplace identity numerical check in 60-digit Decimal
    for r_str, th_str in [("0.7", "0.5"), ("2.5", "0.9"), ("5.0", "1.1")]:
        r = Decimal(r_str)
        th = Decimal(th_str)
        lhs = (-r * th).exp()
        sh = ((pi * r / Decimal(2)).exp() - (-pi * r / Decimal(2)).exp()) / Decimal(2)
        total = (Decimal(1) - (-pi * r / Decimal(2)).exp()) / sh
        st, ct = dec_sin_cos(th)
        c2, s2 = ct * ct, st * st
        e_cut = (-pi * r / Decimal(2)).exp()
        a_l = Decimal(1)  # a_l(r) = prod_{j=0}^{l-1}(4j^2 + r^2) / (2l)!
        c2p = Decimal(1)
        s2p = Decimal(1)
        for ell in range(1, 220):
            j = ell - 1
            a_l = a_l * (Decimal(4 * j * j) + r * r) / Decimal((2 * ell - 1) * (2 * ell))
            c2p *= c2
            s2p *= s2
            total += (a_l / sh) * (c2p - e_cut * s2p)
        err = abs(lhs - total)
        require(err < Decimal("1e-25"), f"2M Lemma 1 series r={r_str}, th={th_str}: err={err:.3e}")


# ------------------------------------------------------------------ Part 3: Exact-Recurrence High-Precision c_n(K_s)
def trig_weight(D: int, m: int) -> tuple[str, list[Fr]]:
    """Expand sin^{D-1}(theta) cos^{m-1}(theta) into a exact rational cosine/sine series."""
    poly: dict[int, int] = {0: 1}
    for _ in range(D - 1):
        nxt: dict[int, int] = {}
        for e, c in poly.items():
            nxt[e + 1] = nxt.get(e + 1, 0) + c
            nxt[e - 1] = nxt.get(e - 1, 0) - c
        poly = nxt
    for _ in range(m - 1):
        nxt = {}
        for e, c in poly.items():
            nxt[e + 1] = nxt.get(e + 1, 0) + c
            nxt[e - 1] = nxt.get(e - 1, 0) + c
        poly = nxt
    den = 2 ** (D + m - 2)
    k = (D - 1) % 4
    M = D + m - 2
    out = [Fr(0)] * (M + 1)
    if (D - 1) % 2 == 0:
        sign = 1 if k == 0 else -1
        for j in range(M + 1):
            out[j] = Fr(sign * poly.get(j, 0) * (1 if j == 0 else 2), den)
        return "cos", out
    sign = 1 if k == 1 else -1
    for j in range(1, M + 1):
        out[j] = Fr(sign * 2 * poly.get(j, 0), den)
    return "sin", out


def mul_cos2_frac(kind: str, v: list[Fr]) -> list[Fr]:
    """Multiply a cos(j*theta) or sin(j*theta) rational series by cos(2*theta)."""
    out = [Fr(0)] * (len(v) + 2)
    for j, c in enumerate(v):
        if c == 0:
            continue
        h = c / 2
        out[j + 2] += h
        jj = j - 2
        if jj >= 0:
            out[jj] += h
        elif kind == "cos":
            out[-jj] += h
        elif jj != 0:
            out[-jj] -= h
    return out


def jacobi_trig_rows(m: int, d: int, nmax: int) -> tuple[str, list[list[Fr]]]:
    """Exact rational trigonometric expansion of P_n^{(alpha,beta)}(cos 2theta) sin^{D-1} cos^{m-1}."""
    D = m * d
    a, b = Fr(D, 2) - 1, Fr(m, 2) - 1
    kind, Z0 = trig_weight(D, m)
    rows = [Z0]
    if nmax == 0:
        return kind, rows
    tZ = mul_cos2_frac(kind, Z0)
    A1, c1 = Fr(a + b + 2, 2), a + 1 - Fr(a + b + 2, 2)
    Z1 = [tZ[j] * A1 + (Z0[j] * c1 if j < len(Z0) else Fr(0)) for j in range(len(tZ))]
    rows.append(Z1)
    Zp, Zc = Z0, Z1
    for n in range(1, nmax):
        n2 = 2 * n + a + b
        k1 = 2 * (n + 1) * (n + a + b + 1) * n2
        k2 = (n2 + 1) * (a * a - b * b) / k1
        k3 = n2 * (n2 + 1) * (n2 + 2) / k1
        k4 = 2 * (n + a) * (n + b) * (n2 + 2) / k1
        tZ = mul_cos2_frac(kind, Zc)
        Zn: list[Fr] = []
        for j in range(len(tZ)):
            v = tZ[j] * k3
            if j < len(Zc):
                v += Zc[j] * k2
            if j < len(Zp):
                v -= Zp[j] * k4
            Zn.append(v)
        Zp, Zc = Zc, Zn
        rows.append(Zc)
    return kind, rows


def moments_log_dec(kind: str, J: int) -> list[Decimal]:
    """Compute int_0^{pi/2} (-log theta) {cos,sin}(j*theta) dtheta in high-precision Decimal."""
    pi2 = dec_pi() / Decimal(2)
    lpi2 = pi2.ln()
    res: list[Decimal] = []
    for j in range(J + 1):
        if j == 0:
            res.append(pi2 * (Decimal(1) - lpi2) if kind == "cos" else Decimal(0))
            continue
        x = Decimal(j) * pi2
        si_x, cin_x = dec_si_cin(x)
        if kind == "cos":
            s_val = Decimal(0) if (j % 2 == 0) else (Decimal(1) if (j % 4 == 1) else Decimal(-1))
            res.append((-s_val * lpi2 + si_x) / Decimal(j))
        else:
            c_val = Decimal(0) if (j % 2 == 1) else (Decimal(1) if (j % 4 == 0) else Decimal(-1))
            res.append(((c_val - Decimal(1)) * lpi2 + cin_x) / Decimal(j))
    return res


def moments_posint_dec(kind: str, s_int: int, J: int) -> list[Decimal]:
    """Hadamard-regularized moments of theta^{-s_int} against cos(j*theta) or sin(j*theta)."""
    pi2 = dec_pi() / Decimal(2)
    res: list[Decimal] = []
    for j in range(J + 1):
        if j == 0:
            res.append(Decimal(0))
            continue
        x = Decimal(j) * pi2
        si_x, cin_x = dec_si_cin(x)
        # Complex pair (re, im): I_1 = (-Cin(x), Si(x))
        re_I, im_I = -cin_x, si_x
        e_end = [(Decimal(1), Decimal(0)), (Decimal(0), Decimal(1)),
                 (Decimal(-1), Decimal(0)), (Decimal(0), Decimal(-1))][j % 4]
        for m_ in range(2, s_int + 1):
            # psum = sum_{k=0}^{m_-1} (i*x)^k / k!
            pr, pi_ = Decimal(1), Decimal(0)
            tr, ti = Decimal(1), Decimal(0)
            for k in range(1, m_):
                # multiply (tr, ti) by (0, x) / k => (-ti*x/k, tr*x/k)
                tr, ti = -ti * x / Decimal(k), tr * x / Decimal(k)
                pr += tr
                pi_ += ti
            coeff = -(pi2 ** (1 - m_)) / Decimal(m_ - 1)
            # (i*j)/(m_-1) * (re_I, im_I) = (-j*im_I/(m_-1), j*re_I/(m_-1))
            n_re = coeff * (e_end[0] - pr) - Decimal(j) * im_I / Decimal(m_ - 1)
            n_im = coeff * (e_end[1] - pi_) + Decimal(j) * re_I / Decimal(m_ - 1)
            re_I, im_I = n_re, n_im
        res.append(re_I if kind == "cos" else im_I)
    return res


def moments_lt_one_dec(kind: str, s_frac: Fr, J: int) -> list[Decimal]:
    """Compute int_0^{pi/2} theta^{-s} {cos,sin}(j*theta) dtheta for s < 1 via convergent power series."""
    pi2 = dec_pi() / Decimal(2)
    s_d = dec_frac(s_frac)
    prec = getcontext().prec
    getcontext().prec = prec + 20
    res: list[Decimal] = []
    for j in range(J + 1):
        if j == 0:
            res.append((pi2 ** (Decimal(1) - s_d)) / (Decimal(1) - s_d) if kind == "cos" else Decimal(0))
            continue
        x = Decimal(j) * pi2
        x2 = x * x
        if kind == "cos":
            base = pi2 ** (Decimal(1) - s_d)
            term = Decimal(1)  # (-1)^k x^{2k} / (2k)!
            total = term / (Decimal(1) - s_d)
            k = 1
            while True:
                term = -term * x2 / Decimal((2 * k - 1) * (2 * k))
                add = term / (Decimal(2 * k + 1) - s_d)
                total += add
                if abs(add) < Decimal(10) ** (-(prec + 14)):
                    break
                k += 1
            res.append(+(base * total))
        else:
            base = pi2 ** (Decimal(1) - s_d)
            term = x  # (-1)^k x^{2k+1} / (2k+1)!
            total = term / (Decimal(2) - s_d)
            k = 1
            while True:
                term = -term * x2 / Decimal((2 * k) * (2 * k + 1))
                add = term / (Decimal(2 * k + 2) - s_d)
                total += add
                if abs(add) < Decimal(10) ** (-(prec + 14)):
                    break
                k += 1
            res.append(+(base * total))
    getcontext().prec = prec
    return res


def eval_coeffs_dec(m: int, d: int, s_frac: Fr, nmax: int) -> list[Decimal]:
    """High-precision c_n(K_s) (positive theta-measure multiple) for n = 0..nmax."""
    setup_decimal(80 + 2 * nmax)
    kind, rows = jacobi_trig_rows(m, d, nmax)
    J = max(len(r) for r in rows)
    if s_frac == 0:
        I = moments_log_dec(kind, J)
        sg = Decimal(1)
    elif s_frac.denominator == 1 and s_frac > 0:
        I = moments_posint_dec(kind, int(s_frac), J)
        sg = Decimal(1)
    else:
        require(s_frac < 1, "moments_lt_one_dec requires s < 1")
        I = moments_lt_one_dec(kind, s_frac, J)
        sg = Decimal(1) if s_frac > 0 else Decimal(-1)
    return [sg * sum((dec_frac(v[j]) * I[j] for j in range(len(v)) if v[j] != 0), Decimal(0)) for v in rows]


def part_3_table1_and_threshold() -> None:
    print("== Part 3: High-precision Jacobi-Fourier coefficients (Bilyk-Grabner Table 1 & exact s_c)")

    # 3A: Table 1 exact s = 0 (logarithmic kernel -log theta)
    # Positive spaces: RP^2 (s_c = -1/2), RP^3 (s_c = 0), CP^2 (s_c = 0)
    for name, m, d, nmax in [("RP^2", 1, 2, 16), ("RP^3", 1, 3, 16), ("CP^2", 2, 2, 16)]:
        c = eval_coeffs_dec(m, d, Fr(0), nmax)
        require(all(c[n] > 0 for n in range(1, nmax + 1)),
                f"3A Table 1 {name} at s=0: all c_n(-log theta) > 0 for 1<=n<={nmax} (c_2={c[2]:.4e})")

    # Failing spaces at s = 0 (s_c > 0): RP^4 (c_8 < 0), CP^3 (c_6 < 0), HP^2 (c_10 < 0), OP^2 (c_8 < 0)
    for name, m, d, nmax, nneg in [
        ("RP^4", 1, 4, 10, 8),
        ("CP^3", 2, 3, 8, 6),
        ("HP^2", 4, 2, 12, 10),
        ("OP^2", 8, 2, 10, 8),
    ]:
        c = eval_coeffs_dec(m, d, Fr(0), nmax)
        odd_ok = all(c[n] > 0 for n in range(1, nmax + 1, 2))
        require(odd_ok and c[nneg] < 0,
                f"3B Table 1 {name} at s=0: c_{nneg} = {c[nneg]:.4e} < 0; all odd n<={nmax} positive")

    # 3C: Exact s = s_c positivity across all four division algebras (R, C, H, O)
    for name, m, d, sc, nmax in [
        ("RP^2", 1, 2, Fr(-1, 2), 14),
        ("RP^3", 1, 3, Fr(0), 14),
        ("RP^4", 1, 4, Fr(1, 2), 14),
        ("CP^2", 2, 2, Fr(0), 14),
        ("CP^3", 2, 3, Fr(1), 14),
        ("HP^2", 4, 2, Fr(1), 14),
        ("HP^3", 4, 3, Fr(3), 14),
        ("OP^2", 8, 2, Fr(3), 14),
    ]:
        c = eval_coeffs_dec(m, d, sc, nmax)
        require(all(c[n] > 0 for n in range(1, nmax + 1)),
                f"3C Exact s=s_c={sc} on {name}: all c_n(K_{{s_c}}) > 0 for 1<=n<={nmax}")


if __name__ == "__main__":
    part_1_algebraic_identities()
    part_2_proof_constants()
    part_3_table1_and_threshold()
    print("ALL CHECKS PASSED")
