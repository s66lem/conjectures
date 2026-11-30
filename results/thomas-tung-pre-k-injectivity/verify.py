r"""Checks for the proof of Thomas-Tung Conjecture 6.1 for k >= 4
(ECA 7:1 (2027) #S2R4, arXiv:2606.19796).

Stdlib only. Run: python -O -W error verify.py
Uses require() instead of assert so the checks run under -O.
"""
import random
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm, prod


def require(cond, msg):
    if not cond:
        print("FAIL: " + msg)
        sys.exit(1)


def pre(parts, k):
    """Multiset of products over k-element index sets."""
    return Counter(prod(c) for c in combinations(parts, k))


def e(xs, j):
    return sum(prod(c) for c in combinations(xs, j))


ALPHA = (18, 28, 28, 45)
GAMMA = (20, 21, 36, 42)
L = lcm(*ALPHA, *GAMMA)


def wpad(j):
    return 1260 * j * j + 150127 * j + 20994


def base_data(k):
    """(alpha', gamma', kappa) for k >= 4, as in the Lean file."""
    if k == 4:
        return list(ALPHA), list(GAMMA), L
    j = k - 5
    w = wpad(j)
    pad = [w] + [1] * j
    return list(ALPHA) + pad, list(GAMMA) + pad, L * w


def family(k, u, v):
    al, ga, kap = base_data(k)
    lam = sorted([a * u for a in al] + [(kap // g) * v for g in ga])
    mu = sorted([g * u for g in ga] + [(kap // a) * v for a in al])
    return lam, mu


def coeffs(k):
    al, _, kap = base_data(k)
    return sum(al), sum(kap // a for a in al)


def threshold(k):
    S, T = coeffs(k)
    return S * T + 1


# 1. Base multisets: equal e1, e3, e4; different e2; non-square product.
for j in (1, 3, 4):
    require(e(ALPHA, j) == e(GAMMA, j), f"e{j} mismatch")
require(e(ALPHA, 2) != e(GAMMA, 2), "e2 should differ")
P = prod(ALPHA)
require(P == 635040 and isqrt(P) ** 2 != P, "product must be the non-square 635040")
require(L == 1260 and coeffs(4) == (119, 188) and gcd(119, 188) == 1, "k=4 constants")
require(threshold(4) == 22373, "M_4")

# 2. Padding: lengths, equal sum / product / reciprocal sum, divisibility, coprimality,
#    and the closed forms Sk, Tk = 1 + (187 + 1260 j) Sk used in the Lean file.
for k in range(4, 61):
    al, ga, kap = base_data(k)
    require(len(al) == len(ga) == k, "length")
    require(sum(al) == sum(ga) and prod(al) == prod(ga), "sum/product")
    require(sum(F(1, x) for x in al) == sum(F(1, x) for x in ga), "reciprocal sum")
    require(all(kap % x == 0 for x in al + ga), "kappa divisibility")
    S, T = coeffs(k)
    require(T == sum(kap // g for g in ga), "T symmetric")
    require(gcd(S, T) == 1 and S > 1 and T > 1, f"coprimality at k={k}")
    if k >= 5:
        j, w = k - 5, wpad(k - 5)
        require(S == 119 + j + w and T == 188 * w + 1260 * w * j + 1260, "Sk/Tk closed form")
        require(T == 1 + (187 + 1260 * j) * S, "Tk identity")
        A, B = 119 + j, 188 + 1260 * j
        require(w == A * (B - 1) - L + 1, "wpad = A(B-1) - L + 1")
require(threshold(5) == 83356910917, "M_5")

# 3. Distinctness identity: sum lam^2 - sum mu^2 = 16 u^2 - 40 (w v)^2, never zero.
for k in (4, 5, 7):
    _, _, kap = base_data(k)
    w = kap // L
    require(F(kap * kap, P) == F(5, 2) * w * w, "kappa^2 / P = (5/2) w^2")
    for u, v in [(1, 1), (3, 7), (11, 2), (5, 2)]:
        lam, mu = family(k, u, v)
        lhs = sum(x * x for x in lam) - sum(x * x for x in mu)
        require(lhs == 16 * u * u - 40 * (w * v) ** 2, "square-sum identity")
        require(lam != mu, "lambda == mu")
for a in range(1, 3000):
    b2 = 2 * a * a
    require(b2 % 5 != 0 or isqrt(b2 // 5) ** 2 != b2 // 5, "2a^2 = 5b^2 has a solution")

# 4. Flip map: mu = c / lambda with c = kappa u v, and product lambda = c^k.
for k in (4, 5, 6, 8):
    _, _, kap = base_data(k)
    for u, v in [(1, 1), (2, 3), (7, 4)]:
        lam, mu = family(k, u, v)
        c = kap * u * v
        require(all(c % x == 0 for x in lam), "parts divide c")
        require(sorted(c // x for x in lam) == mu, "flip map")
        require(prod(lam) == c ** k, "product c^k")

# 5. pre_k(lambda) = pre_k(mu) by brute force, equal sizes, length 2k.
rng = random.Random(137)
for k in (4, 5, 6, 7):
    for _ in range(3 if k < 7 else 1):
        u, v = rng.randint(1, 40), rng.randint(1, 40)
        lam, mu = family(k, u, v)
        S, T = coeffs(k)
        require(len(lam) == 2 * k and sum(lam) == sum(mu) == S * u + T * v, "size/length")
        require(pre(lam, k) == pre(mu, k), f"pre_{k} mismatch")
        require(lam != mu, "distinct")


# 6. Every N > S T is S u + T v with u, v >= 1; S T itself is not.
def witness(k, N):
    S, T = coeffs(k)
    for v in range(1, S + 1):
        r = N - T * v
        if r >= S and r % S == 0:
            return family(k, r // S, v)
    return None


for k in (4, 5):
    lo = threshold(k)
    for N in [lo, lo + 1, lo + 2, lo + 997] + [rng.randint(lo, 10 * lo) for _ in range(3)]:
        wt = witness(k, N)
        require(wt is not None, f"no representation k={k} N={N}")
        lam, mu = wt
        require(sum(lam) == sum(mu) == N and lam != mu, "witness size")
        if k == 4:
            require(pre(lam, k) == pre(mu, k), "witness pre_4")
require(witness(4, 22372) is None, "S*T is not representable with u, v >= 1")
for N in range(22373, 22373 + 2000):
    require(witness(4, N) is not None, f"gap at N={N}")

# 7. k = 3: sample length-6 flip pairs (evidence only; k = 3 is not proved).
for lam, c in [((40, 16, 16, 16, 5, 5), 160), ((3, 8, 10, 16, 60, 60), 240),
               ((15, 20, 42, 42, 42, 90), 1260)]:
    mu = tuple(sorted(c // x for x in lam))
    require(prod(lam) == c ** 3 and sum(lam) == sum(mu), "k=3 flip data")
    require(sorted(lam) != list(mu) and pre(lam, 3) == pre(mu, 3), "k=3 flip pre")

print("ALL CHECKS PASSED (k >= 4 proved; M_4 = 22373, M_5 = 83356910917; k = 3 open)")
