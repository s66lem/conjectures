r"""Exact checks for the counterexamples to Goh's Conjecture 4.3 (CDM 21(1) 2026, 142-148)
and to Sahay's closing speculation (arXiv:2603.01018, end of Section 6).

Run: python -O -W error verify.py   (stdlib only, exact integer/rational arithmetic)
"""
from fractions import Fraction
from math import gcd


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


# ---------- 1. Chain (N, <=): alpha(x,y) = a_{y-x}, a = (1+2t)/(1-t), b = (1-t)/(1+2t) ----------
N = 120
a = [1] + [3] * (N - 1)
b = [1] + [-3 * (-2) ** (k - 1) for k in range(1, N)]
for n in range(N):
    require(sum(a[k] * b[n - k] for k in range(n + 1)) == (n == 0), "chain: a*b = 1")
require(all(a) and all(b), "chain: every row of alpha and beta has full support")
g = [1, -1] + [0] * (N - 2)
f = [sum(a[y - x] * g[x] for x in range(y + 1)) for y in range(N)]
require(f == [1, 2] + [0] * (N - 2), "chain: f = d0 + 2 d1")
require([sum(b[y - x] * f[x] for x in range(y + 1)) for y in range(N)] == g, "chain: g = beta f")


# Rational kernels P/Q (Q(0) != 0): g = coefficients of Q gives finitely supported f = P.
def series_div(p, q, n):
    out = []
    for k in range(n):
        s = Fraction(p[k] if k < len(p) else 0)
        s -= sum(q[j] * out[k - j] for j in range(1, min(k, len(q) - 1) + 1))
        out.append(s / q[0])
    return out


for p, q in (([1, 2], [1, -1]), ([1], [1, -2, 1]), ([2, 0, 5], [1, 1, 1]), ([1, -1], [1, 3])):
    ser = series_div(p, q, 60)
    fq = [sum(ser[y - x] * (q[x] if x < len(q) else 0) for x in range(y + 1)) for y in range(60)]
    require(fq == [Fraction(p[k] if k < len(p) else 0) for k in range(60)], "chain: rational kernel")

# ---------- 2. Divisibility lattice, alpha(x,y) = a(y/x), a multiplicative on powers of 2 ----------
M = 4096


def ad(n):
    if n == 1:
        return 1
    return 3 if n & (n - 1) == 0 else 0


divs = [[] for _ in range(M + 1)]
for d in range(1, M + 1):
    for m in range(d, M + 1, d):
        divs[m].append(d)
bd = [0] * (M + 1)
bd[1] = 1
for n in range(2, M + 1):
    bd[n] = -sum(ad(n // d) * bd[d] for d in divs[n] if d < n)
for n in range(1, M + 1):
    k = n.bit_length() - 1
    expect = (-3 * (-2) ** (k - 1) if k else 1) if n & (n - 1) == 0 else 0
    require(bd[n] == expect, "divisibility: Dirichlet inverse of a")
for m in range(1, 65):
    for n in range(1, 65):
        if m * n <= M and gcd(m, n) == 1:
            require(ad(m * n) == ad(m) * ad(n), "divisibility: a multiplicative")
gd = {1: 1, 2: -1}
fd = {y: sum(ad(y // x) * v for x, v in gd.items() if y % x == 0) for y in range(1, M + 1)}
require({y: v for y, v in fd.items() if v} == {1: 1, 2: 2}, "divisibility: f = d1 + 2 d2")
gback = {y: sum(bd[y // x] * v for x, v in fd.items() if y % x == 0 and v) for y in range(1, M + 1)}
require({y: v for y, v in gback.items() if v} == gd, "divisibility: g = beta f")


# ---------- 3. Blown-up chain 0 < A_1 < A_2 < ... with |A_i| = c ----------
def blown(c, L):
    elems = [(0, 0)] + [(i, j) for i in range(1, L + 1) for j in range(c)]

    def le(x, y):
        return x == y or x[0] < y[0]

    mu = {}
    for x in elems:
        for y in sorted((y for y in elems if le(x, y)), key=lambda e: e[0]):
            mu[x, y] = 1 if x == y else -sum(mu[x, z] for z in elems
                                             if le(x, z) and le(z, y) and z != y)
    return elems, le, mu


for c in (2, 3, 4, 5):
    L = 7
    elems, le, mu = blown(c, L)
    for (x, y), v in mu.items():
        n = y[0] - x[0]
        require(v == (1 if n == 0 else -(1 - c) ** (n - 1)), "blown: mu closed form")
        require(v != 0, "blown: mu nonzero on every interval")
    # uniformity of the length typing: rank profile of [x,y] depends only on its length
    for x in elems:
        for y in elems:
            if le(x, y):
                n = y[0] - x[0]
                for d in range(n + 1):
                    cnt = sum(1 for z in elems if le(x, z) and le(z, y) and z[0] - x[0] == d)
                    require(cnt == (1 if d in (0, n) else c), "blown: typing uniform")
    # reduced algebra: f(type 1) = c, f(type 2) = -1; g = zeta * f vanishes on types >= 3
    def fr(x, y):
        if not le(x, y):
            return 0
        return {0: c, 1: -1}.get(y[0] - x[0], 0)

    for x in elems:
        for y in elems:
            if le(x, y):
                gv = sum(fr(z, y) for z in elems if le(x, z) and le(z, y))
                n = y[0] - x[0]
                require(gv == {0: c, 1: c - 1}.get(n, 0), "blown: zeta * f finitely supported")
    # property M fails: f = c*delta_0 - 1_{A_1}
    fb = {e: (c if e[0] == 0 else -1 if e[0] == 1 else 0) for e in elems}
    gb = {y: sum(fb[x] for x in elems if le(x, y)) for y in elems}
    require(all(v == 0 for y, v in gb.items() if y[0] >= 2), "blown: g finite (property M fails)")
    require(gb[(0, 0)] == c and all(gb[(1, j)] == c - 1 for j in range(c)), "blown: g values")

print("ALL CHECKS PASSED: chain and divisibility counterexamples to Goh 4.3; rational kernels "
      "fail UP; blown-up chain c=2..5 has nowhere-zero mu, uniform typing, finite zeta*f, "
      "and fails property M")
