r"""Verifier for INTEGERS 25 (2025) #A100 (F.-Z. Zhao), Conjecture 1.

A_0 = A_1 = 1, (n+1) A_{n+1} = 2(n+1) A_n + 3(n-1) A_{n-1}  (OEIS A005773).
Claim: z_n = Delta^4 A_n > 0 and z_k^2 < z_{k-1} z_{k+1} for every k >= 4,
so {Delta^4 A_n}_{n>=3} is log-convex; it fails at k = 3, so N = 3 is optimal.

Run: python -O -W error verify.py   (stdlib only, no assert).
"""
from fractions import Fraction as Fr
import sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


# --- exact sequence -------------------------------------------------------
NMAX = 3000
A = [1, 1]
for n in range(1, NMAX + 8):
    v = 2 * (n + 1) * A[n] + 3 * (n - 1) * A[n - 1]
    require(v % (n + 1) == 0, "integrality")
    A.append(v // (n + 1))
require(A[:10] == [1, 1, 2, 5, 13, 35, 96, 267, 750, 2123], "A005773 terms")


def diff(s):
    return [s[i + 1] - s[i] for i in range(len(s) - 1)]


D2 = diff(diff(A))
Z = diff(diff(D2))  # Z[n] = Delta^4 A_n

# Step 1: (n+2) Delta^2 A_n = 2(2n+1) A_n.
require(all((n + 2) * D2[n] == 2 * (2 * n + 1) * A[n] for n in range(NMAX)), "Delta^2 identity")

# Step 2: (n+2)(n+3)(n+4) z_n = 4[(4n^3+24n^2+38n+6) A_n + 3(n+2) A_{n+1}].
def zform(n, a0, a1):
    return Fr(4 * ((4 * n**3 + 24 * n**2 + 38 * n + 6) * a0 + 3 * (n + 2) * a1),
              (n + 2) * (n + 3) * (n + 4))


require(all(Z[n] == zform(n, A[n], A[n + 1]) for n in range(NMAX)), "Delta^4 closed form")

# Step 3: polynomial identity z_n z_{n+2} - z_{n+1}^2 = A_n^2 Q_n(x)/D_n, x = A_{n+1}/A_n.
def a_(n):
    return -16 * (n + 2)**2 * (16*n**7 + 384*n**6 + 3832*n**5 + 20496*n**4 + 62725*n**3
                                + 107478*n**2 + 91485*n + 27000)


def b_(n):
    return 32 * (n + 2) * (n + 3) * (16*n**7 + 368*n**6 + 3496*n**5 + 17576*n**4 + 49645*n**3
                                     + 76133*n**2 + 53250*n + 7200)


def c_(n):
    return 48 * n * (n + 3)**2 * (16*n**6 + 320*n**5 + 2536*n**4 + 9968*n**3 + 19597*n**2
                                  + 16226*n + 2340)


def Q(n, x):
    return a_(n) * x * x + b_(n) * x + c_(n)


def Dn(n):
    return (n + 2)**2 * (n + 3)**2 * (n + 4)**2 * (n + 5)**2 * (n + 6)


def step(k, a0, a1):  # (A_k, A_{k+1}) -> (A_{k+1}, A_{k+2}) over Q
    return a1, 2 * a1 + Fr(3 * k, k + 2) * a0


# Polynomial in x of degree 2, rational in n: agreement on a grid of 60 n-values x 4 x-values
# exceeds every degree bound (numerator degree in n is < 40), so this proves the identity.
for n in range(1, 61):
    for x in (Fr(1), Fr(5, 2), Fr(3), Fr(7, 3)):
        s0 = (Fr(1), x)
        s1 = step(n, *s0)
        s2 = step(n + 1, *s1)
        lhs = zform(n, *s0) * zform(n + 2, *s2) - zform(n + 1, *s1) ** 2
        require(lhs * Dn(n) == Q(n, x), "Q identity n=%d x=%s" % (n, x))

# Step 4: ratio bounds mu_n <= x_n <= phi_n, by the induction of NOTES.md section 3.
mu = lambda n: Fr(6 * n, 2 * n + 1)
phi = lambda n: Fr(3 * (2 * n + 1), 2 * (n + 1))
T = lambda n, y: 2 + Fr(3 * (n - 1), n + 1) / y  # x_n = T(n, x_{n-1})
for n in range(2, 400):
    require(T(n, mu(n - 1)) == phi(n), "upper image exact n=%d" % n)
    gap = T(n, phi(n - 1)) - mu(n)
    require(gap == Fr(2 * n - 2, (n + 1) * (2 * n - 1) * (2 * n + 1)), "lower gap n=%d" % n)
require(all(mu(n) <= Fr(A[n + 1], A[n]) <= phi(n) for n in range(NMAX)), "ratio bounds numeric")

# Step 5: endpoint values and positivity certificates.
def poly_eval(cs, t):
    r = 0
    for cc in cs:
        r = r * t + cc
    return r


P_MU = [16, 288, 2488, 13248, 45173, 95888, 119813, 79546, 21540]
P_PHI = [80, 960, 3672, -3120, -84615, -377286, -875171, -1110468, -693180, -151200]
for n in range(1, 200):
    require(Q(n, mu(n)) * (2 * n + 1)**2 == 432 * n * poly_eval(P_MU, n), "Q(mu) n=%d" % n)
    require(Q(n, phi(n)) * (n + 1)**2 == 12 * poly_eval(P_PHI, n), "Q(phi) n=%d" % n)
    require(a_(n) < 0, "concavity n=%d" % n)


def taylor_shift(cs, s):  # coefficients of p(m + s), highest first
    out = [0]
    for cc in cs:
        out = [o * 1 for o in out] + [0]
        # multiply by (m + s): new[i] = out[i] + s*out[i+1] in highest-first layout
        res = [0] * len(out)
        for i in range(len(out) - 1):
            res[i] += out[i]
            res[i + 1] += s * out[i]
        res[-1] += cc
        out = res
    return out[1:]


SH = taylor_shift(P_PHI, 5)
require(SH == [80, 4560, 114072, 1637400, 14769585, 85902339, 315950359, 680125317,
               693874440, 128374200], "shift coefficients")
require(all(cc > 0 for cc in SH), "p(m+5) has positive coefficients")
require(all(poly_eval(SH, m) == poly_eval(P_PHI, m + 5) for m in range(30)), "shift check")
require(poly_eval(P_PHI, 4) < 0, "phi-endpoint certificate genuinely needs n >= 5")


# Lean certificate: 9(2n+1)^2 Q_n(a,b) = C20 U^2 + C11 U V + C02 V^2 with
# U = (2n+1)b - 6na >= 0, V = 3(2n+1)a - 2(n+1)b >= 0 (the two ratio-bound gaps).
Q_MIX = [112, 1792, 13448, 62800, 191411, 361822, 390199, 226716, 95220, 43200]


def Qab(n, a, b):
    return a_(n) * b * b + b_(n) * a * b + c_(n) * a * a


for n in range(0, 50):
    for (a, b) in ((1, 0), (0, 1), (1, 1), (2, 3), (5, -7)):
        U = (2 * n + 1) * b - 6 * n * a
        V = 3 * (2 * n + 1) * a - 2 * (n + 1) * b
        rhs = (48 * (2 * n + 1)**2 * poly_eval(P_PHI, n) * U * U
               + 96 * (2 * n + 1)**2 * poly_eval(Q_MIX, n) * U * V
               + 432 * n * (2 * n + 1)**2 * poly_eval(P_MU, n) * V * V)
        require(9 * (2 * n + 1)**2 * Qab(n, a, b) == rhs, "UV certificate n=%d" % n)
        require(2 * (n + 1) * U + (2 * n + 1) * V == 3 * a, "U,V relation n=%d" % n)
        require((2 * n + 1) * U + 2 * n * V == b, "U,V inversion n=%d" % n)
require(all(cc > 0 for cc in Q_MIX + P_MU), "mixed and V^2 coefficients positive")

# Step 6: small indices and sharpness.
require(all(z > 0 for z in Z[:NMAX]), "positivity")
require(Z[:6] == [2, 6, 16, 46, 131, 376], "first Delta^4 values")
require(Z[4]**2 < Z[3] * Z[5] and Z[5]**2 < Z[4] * Z[6], "k = 4, 5 direct")
require(Z[3]**2 > Z[2] * Z[4], "k = 3 fails (2116 > 2096): N = 3 optimal")
fails = [k for k in range(1, NMAX - 1) if Z[k]**2 >= Z[k - 1] * Z[k + 1]]
require(fails == [1, 3], "log-convexity failures up to %d are exactly k=1,3" % NMAX)

print("{Delta^4 A_n}_{n>=3} log-convex (strict for k>=4); fails at k=3; N=3 optimal.")
print("ALL CHECKS PASSED")
