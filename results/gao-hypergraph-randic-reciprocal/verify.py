r"""Verification for the disproof of Gao, Discrete Math. Lett. 17 (2026) 7-14, Conjecture 5.1(2).

(R + RR)(H) = sum_{e in E(H)} ( sqrt(P_e) + 1/sqrt(P_e) ),  P_e = prod_{v in e} d_H(v).

Checks
 A. k=2, m=4: exhaustive over connected graphs with 4 edges (<= 5 vertices). The maximiser is
    the paw (degrees 1,2,2,3); every almost-regular 4-vertex graph with 4 edges has value 10.
 B. k=3, m=5: exhaustive over 3-uniform hypergraphs on 5 vertices; the maximiser has degrees
    (1,3,3,4,4) and every almost-regular one is smaller.
 C. Exact rational bounds: G*_{k,n} beats the almost-regular bound for a grid of (k, n), and the
    case split used in PROOF.md (which (k, n) satisfy C(n-1,k-1) >= n+k+1) is as stated.
 D. The real inequalities closing the cases k=2, n=k+1, (3,5), (4,6) and C(n-1,k-1) >= n+k+1
    in PROOF.md, evaluated with exact interval bounds on a grid.
Run: python -O -W error verify.py
"""
import itertools
import math
from fractions import Fraction as F
from math import comb, isqrt


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


SC = 10 ** 12


def sqrt_lo(x):
    return F(isqrt(x * SC * SC), SC)


def sqrt_hi(x):
    return F(isqrt(x * SC * SC) + 1, SC)


def value_float(edges, nv):
    d = [0] * nv
    for e in edges:
        for v in e:
            d[v] += 1
    s = 0.0
    for e in edges:
        p = math.prod(d[v] for v in e)
        s += math.sqrt(p) + 1 / math.sqrt(p)
    return s, d


def connected(edges, nv):
    if len({v for e in edges for v in e}) != nv:
        return False
    seen, changed = set(edges[0]), True
    while changed:
        changed = False
        for e in edges:
            if seen.intersection(e) and not seen.issuperset(e):
                seen.update(e)
                changed = True
    return len(seen) == nv


def exhaustive(k, m, nvs):
    best, best_ar = None, {}
    for nv in nvs:
        for E in itertools.combinations(itertools.combinations(range(nv), k), m):
            if not connected(E, nv):
                continue
            s, d = value_float(E, nv)
            if best is None or s > best[0]:
                best = (s, sorted(d), nv)
            if max(d) - min(d) <= 1:
                best_ar[nv] = max(best_ar.get(nv, 0), s)
    return best, best_ar


# A
best, ar = exhaustive(2, 4, range(2, 6))
require(best[1] == [1, 2, 2, 3] and best[2] == 4, "k=2 m=4 maximiser is the paw")
require(abs(ar[4] - 10) < 1e-12, "4-vertex almost-regular graphs have value 10")
paw_lo = F(5, 2) + 14 / sqrt_hi(6) + 4 / sqrt_hi(3)
require(paw_lo > F(21, 2), "paw value > 21/2")
require(F(2456, 1000) ** 2 > 6 and F(1739, 1000) ** 2 > 3, "sqrt bounds used in Lean")
require(F(57, 10) * F(2456, 1000) < 14 and F(23, 10) * F(1739, 1000) < 4, "paw term bounds")

# B
best, ar = exhaustive(3, 5, [5])
require(best[1] == [1, 3, 3, 4, 4], "k=3 m=5 maximiser on 5 vertices")
require(ar[5] < best[0] - 1, "almost-regular 3-graphs on 5 vertices lose")


# C. exact value of G* (lower bound) versus the almost-regular upper bound
def gstar_lo(k, n):
    D = comb(n - 1, k - 1)
    s = F(0)
    for j in range(k):
        cnt = comb(k - 1, j) * comb(n - k + 1, k - j)
        p = (D + 1) ** j * D ** (k - j)
        s += cnt * (sqrt_lo(p) + 1 / sqrt_hi(p))
    p = (D + 1) ** (k - 1)
    return s + sqrt_lo(p) + 1 / sqrt_hi(p)


def ar_degree_range(k, n):
    m = comb(n, k) + 1
    N, S = n + 1, k * m
    lo = [d for d in range(S + 1) if S < N * (d + 1)][0]
    hi = [d for d in range(S + 1) if N * d < S + N][-1]
    return lo, hi, m


def ub_crude_hi(k, n):
    lo, hi, m = ar_degree_range(k, n)
    return m * (sqrt_hi(hi ** k) + 1 / sqrt_lo(lo ** k))


def ub_two(n):
    D = n - 1
    return F(D ** 3 + 6 * D, 2)


for n in range(3, 40):
    lo, hi, _ = ar_degree_range(2, n)
    require((lo, hi) == (n - 2, n - 1) or (n == 3 and (lo, hi) == (2, 2)), "k=2 degree range")
    require(gstar_lo(2, n) > ub_two(n), f"k=2 n={n}")

for k in range(3, 9):
    for n in range(k + 1, k + 16):
        require(gstar_lo(k, n) > ub_crude_hi(k, n), f"G* beats crude bound k={k} n={n}")

small = [(k, n) for k in range(3, 14) for n in range(k + 2, k + 40)
         if comb(n - 1, k - 1) < n + k + 1]
require(small == [(3, 5), (4, 6)], "regime-one exceptions")
for k in range(3, 14):
    lo, hi, _ = ar_degree_range(k, k + 1)
    require(lo == hi == k, "n=k+1 is k-regular")
require(ar_degree_range(3, 5)[:2] == (5, 6) and ar_degree_range(4, 6)[:2] == (9, 10),
        "degree ranges for (3,5), (4,6)")


# D. the closing inequalities, with s = sqrt(D), t = sqrt(D+1) bounded from below/above
def lb_expr_lo(k, M, D):
    s_lo, s_hi = sqrt_lo(D), sqrt_hi(D)
    t_lo = sqrt_lo(D + 1)
    # lbExpr = M s^(k+1) + s^k (t-s) D (k-1) + s (t^(k-1) + M t^-k + t^(1-k)) >= ...
    gap = (t_lo - s_hi) if t_lo > s_hi else F(0)
    return M * s_lo ** (k + 1) + s_lo ** k * gap * D * (k - 1) + s_lo * t_lo ** (k - 1)


for k in range(4, 30):
    M, D = k + 1, k
    s_hi = sqrt_hi(k)
    ub = (k + 2) * (s_hi ** (k + 1) + s_hi / sqrt_lo(k) ** k)
    require(lb_expr_lo(k, M, D) > ub, f"regular case k={k}")
    require(2 * k * k - 6 * k - 1 >= 1 and (4 * k + 1) * (k + 2) <= k ** 4, "regular polys")

for k in range(3, 12):
    for n in range(k + 2, k + 30):
        D, M = comb(n - 1, k - 1), comb(n, k)
        require(k * M == n * D, "k C(n,k) = n C(n-1,k-1)")
        if D < n + k + 1:
            continue
        require(M >= D, "M >= D")
        if k == 3:
            require(D * (n - 3) ** 2 >= n * n, "k=3 regime-one square bound")
require(all((n + 4) * (n - 3) ** 2 >= n * n for n in range(6, 10 ** 4)), "(n+4)(n-3)^2 >= n^2")
x = F(1)
require(all((4 * x + 1) ** 2 * (x + 1) - (4 * x + 3) ** 2 * x == 1
            for x in map(F, range(0, 50))), "sqrt_gap identity")

# k=2 closing bound (PROOF.md): (D-2)^2/2 - 17/8 + t + 1/t > 0
for D in range(2, 200):
    t = sqrt_lo(D + 1)
    require(F((D - 2) ** 2, 2) - F(17, 8) + t + 1 / sqrt_hi(D + 1) > 0, f"k=2 closing D={D}")

print("ALL CHECKS PASSED")
