r"""Verifier for the resolution of Csordas-Forgacs Problem 40.

Claim: for every real s > 0 and every integer m >= 30 the entire function
f_{s,m}(z) = sum_{k>=1} k^s z^k / (k!)^m lies in LP+, with all zeros real,
simple and nonpositive.

Sections 1-6 check every numerical constant used in paper.tex with rigorous
interval arithmetic over exact rationals (fractions.Fraction with outward
rounding); no floating-point value enters these checks. Section 7 is an exact
rational Sturm-sequence check of Jensen polynomials. Section 8 is a
floating-point cross-check of the Abel-Plana identity and of the semicircle
approximation; it is corroboration only and no claim depends on it.

Usage: python -O -W error verify.py
"""

import cmath
import math
import sys
from fractions import Fraction as Fr

PREC = 2 ** 400


def require(cond, msg):
    r"""Fail loudly; avoids bare assert so -O cannot strip checks."""
    if not cond:
        raise RuntimeError("CHECK FAILED: " + msg)


def rdown(x):
    return Fr(math.floor(x * PREC), PREC)


def rup(x):
    return Fr(math.ceil(x * PREC), PREC)


class I:
    r"""Closed interval [lo, hi] with rational endpoints and outward rounding."""

    def __init__(self, lo, hi=None):
        lo = Fr(lo)
        hi = lo if hi is None else Fr(hi)
        if lo > hi:
            raise ValueError("empty interval")
        self.lo, self.hi = lo, hi

    @staticmethod
    def c(x):
        return x if isinstance(x, I) else I(x)

    def __add__(self, o):
        o = I.c(o)
        return I(rdown(self.lo + o.lo), rup(self.hi + o.hi))

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-I.c(o))

    def __rsub__(self, o):
        return I.c(o) - self

    def __mul__(self, o):
        o = I.c(o)
        p = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return I(rdown(min(p)), rup(max(p)))

    __rmul__ = __mul__

    def inv(self):
        require(self.lo > 0 or self.hi < 0, "division by interval containing 0")
        return I(rdown(1 / self.hi), rup(1 / self.lo))

    def __truediv__(self, o):
        return self * I.c(o).inv()

    def __rtruediv__(self, o):
        return I.c(o) * self.inv()

    def __pow__(self, n):
        r = I(1)
        for _ in range(n):
            r = r * self
        return r

    def __lt__(self, o):
        return self.hi < I.c(o).lo

    def __gt__(self, o):
        return self.lo > I.c(o).hi


def exp_point(x):
    r"""Interval containing exp(x) for rational x."""
    x = Fr(x)
    if x < 0:
        return exp_point(-x).inv()
    k = 0
    while x / 2 ** k > Fr(1, 2):
        k += 1
    y = x / 2 ** k
    s, t, n = Fr(0), Fr(1), 0
    while n < 60:
        s += t
        n += 1
        t = t * y / n
    r = I(rdown(s), rup(s + 2 * t))
    for _ in range(k):
        r = r * r
    return r


def exp(x):
    x = I.c(x)
    return I(exp_point(x.lo).lo, exp_point(x.hi).hi)


def _atanh_series(y):
    r"""Interval for atanh(y), 0 <= y <= 1/3."""
    s, p, n = Fr(0), y, 0
    while n < 120:
        s += p / (2 * n + 1)
        p *= y * y
        n += 1
    tail = p / ((2 * n + 1) * (1 - y * y))
    return I(rdown(s), rup(s + tail))


LOG2 = 2 * _atanh_series(Fr(1, 3))


def log_point(x):
    x = Fr(x)
    require(x > 0, "log of nonpositive")
    k = 0
    while x > Fr(4, 3):
        x /= 2
        k += 1
    while x < Fr(2, 3):
        x *= 2
        k -= 1
    y = (x - 1) / (x + 1)
    a = _atanh_series(abs(y))
    a = a if y >= 0 else -a
    return 2 * a + k * LOG2


def log(x):
    x = I.c(x)
    return I(log_point(x.lo).lo, log_point(x.hi).hi)


def _atan_series(y):
    r"""Interval for arctan(y), 0 <= y <= 1/5 (alternating series)."""
    s, p, n = Fr(0), y, 0
    while n < 80:
        s += (-1) ** n * p / (2 * n + 1)
        p *= y * y
        n += 1
    return I(rdown(s - p / (2 * n + 1)), rup(s + p / (2 * n + 1)))


PI = 16 * _atan_series(Fr(1, 5)) - 4 * _atan_series(Fr(1, 239))


def _sin_cos_point(x):
    r"""Intervals for sin(x), cos(x), 0 <= x <= 1 (alternating series)."""
    s, c = Fr(0), Fr(0)
    ts, tc = x, Fr(1)
    for n in range(40):
        s += (-1) ** n * ts
        c += (-1) ** n * tc
        ts = ts * x * x / ((2 * n + 2) * (2 * n + 3))
        tc = tc * x * x / ((2 * n + 1) * (2 * n + 2))
    return I(rdown(s - ts), rup(s + ts)), I(rdown(c - tc), rup(c + tc))


def sin(x):
    r"""sin on a subinterval of [0, 1], where it is increasing."""
    x = I.c(x)
    require(0 <= x.lo and x.hi <= 1, "sin range")
    return I(_sin_cos_point(x.lo)[0].lo, _sin_cos_point(x.hi)[0].hi)


def cos(x):
    r"""cos on a subinterval of [0, 1], where it is decreasing."""
    x = I.c(x)
    require(0 <= x.lo and x.hi <= 1, "cos range")
    return I(_sin_cos_point(x.hi)[1].lo, _sin_cos_point(x.lo)[1].hi)


def sqrt(x):
    x = I.c(x)
    require(x.lo >= 0, "sqrt of negative")

    def lo_root(q):
        n = math.isqrt(math.floor(q * PREC * PREC))
        return Fr(n, PREC)

    def hi_root(q):
        n = math.isqrt(math.ceil(q * PREC * PREC))
        return Fr(n + 1, PREC)

    return I(lo_root(x.lo), hi_root(x.hi))


def arcsin_upper(x):
    r"""Upper bound arcsin(x) <= x / sqrt(1 - x^2) for 0 <= x < 1."""
    x = I.c(x)
    return x / sqrt(1 - x * x)


def tan_half_upper(x):
    r"""tan(x) <= sin(x)/cos(x) on [0, 1]."""
    return sin(x) / cos(x)


def psi(x):
    x = I.c(x)
    return x * log(x) - x + 1


M0, K0 = 30, 10


# ---------------------------------------------------------------- Section 1
def check_lemma1():
    r"""Regime I: tail ratios at R_N = (N + 1/2)^m, 1 <= N <= m/3, m >= 30."""
    worst_small = max(Fr(N + 1, N) * (1 - Fr(1, 2 * N + 2)) ** M0 for N in range(1, 5))
    require(worst_small < Fr(53, 1000), "rho_+ for N <= 4")
    rho_p = exp(Fr(1, 5) - Fr(45, 33))
    rho_m = exp(Fr(-10, 7))
    require(rho_p < Fr(3124, 10000), "rho_+ for N >= 5")
    require(rho_m < Fr(2397, 10000), "rho_-")
    tot = Fr(3124, 10000) / (1 - Fr(3124, 10000)) + Fr(2397, 10000) / (1 - Fr(2397, 10000))
    require(tot < Fr(77, 100), "Lemma 1 total")

    # Exact rational check for m = 30..40, every N <= m/3, uniformly in alpha in [0,1]:
    # (k/N)^alpha <= k/N for k > N and <= 1 for k < N.  Terms k > N + 20 are bounded by the
    # geometric tail with ratio rho_+ <= 0.3124 (Lemma 1 ratio bound).
    worst = Fr(0)
    for m in range(30, 41):
        for N in range(1, m // 3 + 1):
            R = Fr(2 * N + 1, 2)
            acc = Fr(0)
            last = Fr(0)
            for k in range(1, N + 21):
                if k == N:
                    continue
                t = (R ** (k - N) * Fr(math.factorial(N), math.factorial(k))) ** m
                if k > N:
                    t *= Fr(k, N)
                    last = t
                acc += t
            acc += last * Fr(3124, 6876)
            worst = max(worst, acc)
            require(acc < Fr(77, 100), "direct Lemma 1 at m=%d N=%d" % (m, N))
    print("[PASS] Lemma 1: rho_+ <= 0.3124, rho_- <= 0.2397, tail sum < 0.77; "
          "exact rational check m=30..40 all N: max ratio %.6f" % float(worst))


# ---------------------------------------------------------------- Section 2
def check_lemma2():
    r"""Binet kernel: Taylor coefficients of 6x - (6 - x^2) sinh x and grid values."""
    for n in range(1, 80):
        c = Fr(6, math.factorial(2 * n + 1)) - Fr(1, math.factorial(2 * n - 1))
        require(c <= 0, "sinh coefficient n=%d" % n)
    for j in range(1, 201):
        u = Fr(j, 10)
        e = exp(u / 2)
        sh = (e - e.inv()) / 2
        val = 1 / I(u) - (2 * sh).inv()
        require(val > 0, "kernel positive at u=%s" % u)
        require(val < u / 24 + Fr(1, 10 ** 30), "kernel <= u/24 at u=%s" % u)
    print("[PASS] Lemma 2: (6 - x^2) sinh x <= 6x coefficientwise; "
          "0 < 1/u - 1/(2 sinh(u/2)) <= u/24 on u = 0.1..20")


# ---------------------------------------------------------------- Section 3
def check_lemma3():
    r"""Steepest-descent budget at (m, K) = (30, 10) with c0 = cos(2 pi / 30)."""
    c0 = cos(2 * PI / M0)
    require(c0 > Fr(978, 1000), "c0")
    lam = M0 * K0 * c0
    require(lam > Fr(2934, 10), "Lambda")
    pref = sqrt(M0 * K0 / (2 * PI))
    bracket = K0 * c0 - log(K0) - 1 - 1 / (24 * c0) - 1 / (24 * K0 * c0) - 4 * PI * PI / M0 ** 2
    require(bracket > Fr(638, 100), "arc bracket")
    arc = (2 * PI / M0) * sqrt(M0 / (2 * PI * K0)) * exp(-(M0 * bracket))
    require(arc < Fr(1, 10 ** 80), "arc piece")
    pa = 2 * pref * (4 / lam) * exp(-(lam / 32))
    require(pa < Fr(3, 100000), "piece A")
    require(psi(Fr(3, 4)) > Fr(3423, 100000), "psi(3/4)")
    pb1 = pref * Fr(3, 4) * exp(-(Fr(3423, 100000) * M0 * K0 * c0) + M0 / (24 * c0)
                                + M0 / (24 * K0 * c0))
    require(pb1 < Fr(92, 100000), "piece B1")
    require(psi(Fr(5, 4)) > Fr(2892, 100000), "psi(5/4)")
    require(log(Fr(5, 4)) > Fr(2231, 10000), "log(5/4)")
    amp = Fr(K0, 1) / (K0 - Fr(1, 2)) * exp(Fr(3, 24) / c0 * Fr(9, 5))
    require(amp < Fr(133, 100), "B2 amplitude")
    b = Fr(2231, 10000) * lam
    pb2 = pref * Fr(133, 100) * exp(-(Fr(2892, 100000) * lam)) * (Fr(5, 4) / b + 1 / (b * b))
    require(pb2 < Fr(4, 100000), "piece B2")
    pc1 = Fr(50, 27) / (sqrt(2 * PI) * c0 * c0 * sqrt(M0 * K0))
    require(pc1 < Fr(446, 10000), "piece C1")
    lip = 1 / (Fr(3, 4) * c0 - Fr(1, 20)) + 1 / (Fr(9, 2) * c0 * c0)
    require(lip < Fr(16951, 10000), "|L'| bound")
    require(Fr(16951, 10000) * exp(Fr(16951, 40000)) < Fr(259, 100), "A-1 Lipschitz")
    pc2 = Fr(259, 100) * Fr(5, 2) / (sqrt(2 * PI) * c0 * sqrt(M0 * K0))
    require(pc2 < Fr(1525, 10000), "piece C2")
    total = Fr(1, 10 ** 80) + Fr(3, 100000) + Fr(92, 100000) + Fr(4, 100000) + Fr(446, 10000) \
        + Fr(1525, 10000)
    require(total < Fr(1981, 10000), "Lemma 3 total")

    # Corroboration of the monotonicity in (m, K): the same pieces on a grid.
    for m in (30, 31, 33, 36, 45, 60, 90):
        cm = cos(2 * PI / m)
        for K in (Fr(m, 3), Fr(m, 3) + 1, Fr(m, 2), Fr(m), Fr(3 * m)):
            lamg = m * K * cm
            pr = sqrt(m * K / (2 * PI))
            g = (2 * pr * (4 / lamg) * exp(-(lamg / 32))
                 + pr * Fr(3, 4) * exp(-(Fr(3423, 100000) * lamg) + m / (24 * cm) + m / (24 * K * cm))
                 + pr * Fr(133, 100) * exp(-(Fr(2892, 100000) * lamg))
                 * (Fr(5, 4) / (Fr(2231, 10000) * lamg) + 1 / (Fr(2231, 10000) * lamg) ** 2)
                 + Fr(50, 27) / (sqrt(2 * PI) * cm * cm * sqrt(m * K))
                 + Fr(259, 100) * Fr(5, 2) / (sqrt(2 * PI) * cm * sqrt(m * K)))
            require(g < Fr(1981, 10000), "Lemma 3 grid m=%d K=%s" % (m, K))
    print("[PASS] Lemma 3: |J - S|/|S| <= 1e-80 + 3e-5 + 9.2e-4 + 4e-5 + 0.0446 + 0.1525 "
          "< 0.1981 < 0.2 (and on an (m, K) grid)")


# ---------------------------------------------------------------- Section 4
def check_lemma4():
    r"""Abel-Plana remainders R+ and R- at (m, K) = (30, 10)."""
    c1 = cos(PI / M0)
    c3 = cos(3 * PI / M0)
    xm = cos(4 * PI / M0) / (2 * sin(4 * PI / M0))
    require(xm > Fr(112, 100), "x_- > 1.12")
    vert = M0 * (K0 * c1 - log(K0) - Fr(14, 10) - Fr(1, 24) - 1 / (24 * K0 * c1))
    require(vert > 180, "vertical piece exponent")
    xp_frac = cos(2 * PI / M0) / (2 * sin(2 * PI / M0)) / K0
    require(xp_frac < Fr(24, 100), "x_+ <= 0.24 K")
    require(Fr(24, 100) * (1 + log(Fr(100, 24))) < Fr(583, 1000), "x(1+log(K/x)) bound")
    hor = (Fr(24, 100) * K0) ** 2 * Fr(453, 10000) * sqrt(M0 / (2 * PI * K0)) * exp(
        M0 * (Fr(1, 24) + 1 / (24 * K0 * c1) + Fr(583, 1000) * K0 + Fr(1, 4) - K0 * c1))
    require(hor < Fr(1, 10 ** 45), "horizontal piece")
    require(exp(-PI) / (1 - exp(-PI)) < Fr(453, 10000), "e^-pi/(1-e^-pi)")
    require(1 / (1 - exp(-PI)) < Fr(1046, 1000), "1/(1-e^-pi)")

    cp = cos(PI / 10)
    bp = exp(PI / (4 * cp))
    require(bp < Fr(2284, 1000), "B on R+ ray")
    tail_p = exp(-(Fr(386, 1000) * M0 * K0 * cp)) * (3 / (Fr(693, 1000) * M0 * K0 * cp)
                                                       + 1 / (Fr(693, 1000) * M0 * K0 * cp) ** 2)
    require(psi(2) > Fr(386, 1000) and LOG2 > Fr(693, 1000), "psi(2), log 2")
    require(tail_p / sqrt(2 * PI / (M0 * K0)) < Fr(1, 10 ** 6), "R+ ray tail x >= 2")
    fac_p = Fr(1046, 1000) * Fr(2284, 1000) * (2 * sqrt(2 / cp) + Fr(1, 10 ** 6)) \
        * (Fr(K0) / (K0 - Fr(1, 2))) * exp(Fr(M0, 24 * K0) / cos(PI / 30))
    require(fac_p < Fr(830, 100), "R+ prefactor")
    gap_p = M0 * K0 * 2 * sin(PI / M0) ** 2
    require(gap_p > Fr(6555, 1000), "R+ gap")
    rp = Fr(830, 100) * exp(-Fr(6555, 1000)) + Fr(1, 10 ** 45)
    require(rp < Fr(12, 1000), "R+ bound")

    cm = cos(2 * PI / 15)
    bm = exp(PI / (3 * cm))
    require(bm < Fr(3147, 1000), "B on R- ray")
    fac_m = Fr(1046, 1000) * Fr(3147, 1000) * (2 * sqrt(2 / cm) + Fr(1, 10 ** 6)) \
        * (Fr(K0) / (K0 - Fr(1, 2))) * exp(Fr(M0, 24 * K0) / cos(PI / 30))
    require(fac_m < Fr(1166, 100), "R- prefactor")
    gap_m = M0 * K0 * (c1 - c3)
    require(gap_m > Fr(13039, 1000), "R- gap")
    rm = Fr(1166, 100) * exp(-Fr(13039, 1000)) + Fr(1, 10 ** 45)
    require(rm < Fr(3, 100000), "R- bound")
    print("[PASS] Lemma 4: |R+|/|S1| < 0.012, |R-|/|S1| < 3e-5 "
          "(prefactors 8.30, 11.66; gaps 6.555, 13.039)")


# ---------------------------------------------------------------- Section 5
def check_lemma5_6():
    r"""Phase coherence, separated case, budget, Phi' and Phi(K_*)."""
    c0 = cos(2 * PI / M0)
    s1 = sin(PI / M0)
    c1 = cos(PI / M0)
    slope = -(2 * K0 * s1 * c1) + Fr(2, M0) / (2 * K0 - 1) + 2 / (24 * K0 * c0 * c0)
    require(slope < Fr(-198, 100), "d/d delta log|S2/S1|")
    sd = 4 / (2 * M0 * K0 * s1)
    require(sd < Fr(64, 1000), "sin(delta/m) in case A <= 4")
    dm = arcsin_upper(sd)
    require(dm < Fr(65, 1000), "delta/m")
    drift = 4 * tan_half_upper(dm / 2) + 2 * arcsin_upper(Fr(1, 2 * K0)) \
        + 2 * PI / (24 * K0 * c0 * c0)
    require(drift < Fr(27, 100), "phase drift")
    require(drift < PI / 2, "phase drift < pi/2")
    ratio = exp(Fr(-4)) * Fr(21, 19) * exp(Fr(M0, 24 * K0) / c0 + Fr(M0, 24 * K0) / c1)
    require(ratio < Fr(27, 1000), "separated case")
    require((Fr(2, 10) * 2 + Fr(12, 1000) + Fr(3, 100000)) / Fr(97, 100) < Fr(43, 100), "budget")
    phip = M0 * s1 - s1 / (2 * (K0 - Fr(1, 2)) ** 2) - Fr(M0, 24 * K0 ** 2) / (c1 * c1)
    require(phip > Fr(312, 100), "Phi' lower bound")
    excess = PI * Fr(1, 3) + PI / (2 * M0) + PI / M0 + arcsin_upper(Fr(1, 20)) \
        + Fr(M0, 24 * K0) / c1
    require(excess < Fr(140, 100), "Phi(K_*) - N1 pi")
    require(excess < PI, "Phi(K_*) < (N1+1) pi")
    # m sin(pi/m) increases with m, so Phi' > 3.12 for every m >= 30 and K >= m/3.
    prev = I(0)
    for m in range(30, 200):
        v = m * sin(PI / m)
        require(v > prev.lo, "m sin(pi/m) increasing")
        prev = v
    print("[PASS] Lemmas 5-6: slope < -1.98, drift < 0.27 < pi/2, separated ratio < 0.027, "
          "|f-h| < 0.43|h|, Phi' > 3.12, Phi(K_*) < N1 pi + 1.40")


# ---------------------------------------------------------------- Section 6
def check_order_bound():
    r"""(mk)!/(k!)^m <= m^(mk), the multinomial bound giving order <= 1/m."""
    for m in (2, 3, 30):
        for k in range(1, 12):
            require(math.factorial(m * k) <= m ** (m * k) * math.factorial(k) ** m, "multinomial")
    print("[PASS] Claim 1.1: (mk)! <= m^(mk) (k!)^m for m in {2,3,30}, k <= 11")


# ---------------------------------------------------------------- Section 7
def sturm_real_roots(c):
    r"""Number of distinct real roots of the polynomial with exact coefficients c."""
    def trim(p):
        while len(p) > 1 and p[-1] == 0:
            p.pop()
        return p

    def rem(a, b):
        a = a[:]
        while len(a) >= len(b) and any(a):
            q = a[-1] / b[-1]
            sh = len(a) - len(b)
            for i in range(len(b)):
                a[sh + i] -= q * b[i]
            a.pop()
        return trim(a) if a else [Fr(0)]

    p0 = trim([Fr(x) for x in c])
    p1 = trim([i * p0[i] for i in range(1, len(p0))])
    seq = [p0, p1]
    while len(seq[-1]) > 1 or seq[-1][0] != 0:
        r = rem(seq[-2], seq[-1])
        if r == [0]:
            break
        seq.append([-x for x in r])

    def changes(vals):
        s = [v for v in vals if v != 0]
        return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))

    at_pos = [p[-1] for p in seq]
    at_neg = [p[-1] * (-1) ** (len(p) - 1) for p in seq]
    return changes(at_neg) - changes(at_pos)


def check_jensen():
    r"""Jensen polynomials of f_{s,30}(x)/x are real-rooted (necessary for LP+), s = 1, 2, 3."""
    m = 30
    for s in (1, 2, 3):
        gam = [Fr(math.factorial(j) * (j + 1) ** s, math.factorial(j + 1) ** m) for j in range(13)]
        for deg in range(2, 13):
            c = [math.comb(deg, j) * gam[j] for j in range(deg + 1)]
            require(sturm_real_roots(c) == deg, "Jensen s=%d deg=%d" % (s, deg))
    print("[PASS] Exact Sturm: Jensen polynomials of f_{s,30}(x)/x of degree 2..12 have "
          "only real simple roots for s = 1, 2, 3")


# ---------------------------------------------------------------- Section 8
def log_gamma(w):
    shift = 12
    z = w + shift
    iz = 1.0 / z
    iz2 = iz * iz
    lg = ((z - 0.5) * cmath.log(z) - z + 0.5 * math.log(2.0 * math.pi)
          + iz * (1.0 / 12.0 + iz2 * (-1.0 / 360.0 + iz2 * (1.0 / 1260.0 - iz2 / 1680.0))))
    for j in range(shift):
        lg -= cmath.log(w + j)
    return lg


def mu_tilde(v):
    return log_gamma(v + 0.5) - (v * cmath.log(v) - v + 0.5 * math.log(2.0 * math.pi))


def check_numerics():
    r"""Floating-point corroboration: Abel-Plana identity and semicircle approximation."""
    def seg(fn, a, b, n):
        d = (b - a) / n
        return sum(fn(a + (k + 0.5) * d) for k in range(n)) * d

    worst = 0.0
    for m, K, alpha, phi in ((8, 3.5, 0.37, 0.0), (8, 3.5, 0.37, 0.7), (8, 3.5, 0.37, math.pi),
                             (10, 4.2, 0.85, 2.1)):
        z = (K ** m) * cmath.exp(1j * phi)
        fv, t = 0j, z
        for k in range(1, 300):
            if k > 1:
                t *= z / (k ** m)
            fv += (k ** alpha) * t

        def G(v, a=alpha, mm=m, KK=K, p=phi):
            return cmath.exp(a * cmath.log(v - 0.5) - mm * log_gamma(v + 0.5)
                             + mm * (v - 0.5) * math.log(KK) + 1j * p * (v - 0.5))

        th1 = phi / m
        J1 = seg(G, 1.0 + 0j, cmath.exp(1j * th1), 200) \
            + seg(G, cmath.exp(1j * th1), 25.0 * cmath.exp(1j * th1), 3000)
        th2 = (phi - 2.0 * math.pi) / m

        def g2(v):
            return -cmath.exp(-2j * math.pi * v) * G(v)

        J2 = seg(g2, 1.0 + 0j, cmath.exp(1j * th2), 200) \
            + seg(g2, cmath.exp(1j * th2), 25.0 * cmath.exp(1j * th2), 3000)
        thp = (phi + 2.0 * math.pi) / m
        xp = 0.5 / math.tan(thp)

        def gp(v):
            e = cmath.exp(2j * math.pi * v)
            return -e / (1.0 + e) * G(v)

        Rp = seg(gp, 1.0 + 0j, 1.0 + 0.5j, 200) + seg(gp, 1.0 + 0.5j, xp + 0.5j, 300) \
            + seg(gp, xp + 0.5j, 25.0 * cmath.exp(1j * thp), 3000)
        thm = (4.0 * math.pi - phi) / m
        xm = 0.5 / math.tan(thm)

        def gm(v):
            return cmath.exp(-4j * math.pi * v) / (1.0 + cmath.exp(-2j * math.pi * v)) * G(v)

        Rm = seg(gm, 1.0 + 0j, 1.0 - 0.5j, 200) + seg(gm, 1.0 - 0.5j, xm - 0.5j, 300) \
            + seg(gm, xm - 0.5j, 25.0 * cmath.exp(-1j * thm), 3000)
        rel = abs(fv - (J1 + J2 + Rp + Rm)) / abs(fv)
        worst = max(worst, rel)
        require(rel < 1e-8, "Abel-Plana identity")

    def f_scaled(alpha, m, K, phi):
        acc = 0j
        for k in range(1, int(K) + 60):
            lr = alpha * math.log(k) + m * (k * math.log(K) - math.lgamma(k + 1) - K
                                            + 0.5 * math.log(2.0 * math.pi * K))
            if lr > -700.0:
                acc += math.exp(lr) * cmath.exp(1j * phi * k)
        return acc

    def S_scaled(alpha, m, K, theta):
        v = K * cmath.exp(1j * theta)
        return cmath.exp(0.5 * math.log(2.0 * math.pi * K) - 0.5 * math.log(m)
                         - 0.5 * (m - 1) * 1j * theta + alpha * cmath.log(v - 0.5)
                         + m * (v - K) - m * mu_tilde(v))

    def Phi(alpha, m, K):
        v = K * cmath.exp(1j * math.pi / m)
        return (m * v - 0.5 * (m - 1) * cmath.log(v) + alpha * cmath.log(v - 0.5)
                - m * mu_tilde(v)).imag

    worst_s = 0.0
    for m in (30, 31, 40):
        N1 = m // 3
        for alpha in (0.0, 0.5, 1.0):
            for N in (N1 + 1, N1 + 2, 2 * N1):
                Kn = N + 0.5
                for _ in range(12):
                    Kn -= (Phi(alpha, m, Kn) - N * math.pi) / (m * math.sin(math.pi / m))
                require(Kn > N1 + 0.5 and Kn >= m / 3.0, "K_N ordering")
                for j in range(41):
                    ph = math.pi * j / 40.0
                    fv = f_scaled(alpha, m, Kn, ph)
                    hv = S_scaled(alpha, m, Kn, ph / m) + S_scaled(alpha, m, Kn,
                                                                   (ph - 2.0 * math.pi) / m)
                    worst_s = max(worst_s, abs(fv - hv) / abs(hv))
                require(((-1) ** N) * f_scaled(alpha, m, Kn, math.pi).real > 0.0, "sign at -R_N")
    require(worst_s < 0.05, "semicircle approximation")
    print("[PASS] Numerical cross-check: Abel-Plana identity rel. error %.1e; "
          "max |f-h|/|h| on semicircles %.4f (bound used: 0.43)" % (worst, worst_s))


def main():
    check_lemma1()
    check_lemma2()
    check_lemma3()
    check_lemma4()
    check_lemma5_6()
    check_order_bound()
    check_jensen()
    check_numerics()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
