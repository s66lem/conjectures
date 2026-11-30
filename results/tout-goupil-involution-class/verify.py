"""Verify the exact formula and disproof of Tout-Goupil-Al-Ayyoub Conjecture 4.1
(Discrete Math. Lett. 16 (2025) 100-107, doi:10.47443/dml.2025.140).

Checks (no asserts, so `python -O` keeps them):
  1. brute force over involutions agrees with the closed formula for small n, also for a
     second sigma in the class (independence of the representative);
  2. the Frobenius character formula (Murnaghan-Nakayama) agrees with the closed formula,
     independently of the combinatorial derivation, at (6,3), (8,4), (9,4);
  3. the conjectured value differs from the closed formula exactly when a >= 8 and b >= 4
     (a <= 16, b <= 8), with c(8,4) - conj(8,4) = 1470;
  4. the auxiliary identities used in the Lean file: the involution count, the prefactor
     (2b)!/(2 b!) = 2^(b-1) (2b-1)!!, the Lean form of the formula, and
     C(2i,i) vs (2i-1) 2^(i-1).
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial


def fail(msg):
    raise SystemExit("FAIL: " + msg)


def closed(a, b):
    """Proved value: (2b)!/b! * sum_r C(a,2r) C(b,r) C(2r,r) / 2^r."""
    s = sum(Fraction(comb(a, 2 * r) * comb(b, r) * comb(2 * r, r), 2 ** r)
            for r in range(min(b, a // 2) + 1))
    v = Fraction(factorial(2 * b), factorial(b)) * s
    if v.denominator != 1:
        fail("non-integer closed form")
    return int(v)


def conj(a, b):
    """Right side of (14): (2b)!/(2 b!) (2 + a(a-1)b + sum_{i=2}^{floor(a/2)} C(a,2i) C(b,i) (2i-1))."""
    br = 2 + a * (a - 1) * b + sum(comb(a, 2 * i) * comb(b, i) * (2 * i - 1)
                                   for i in range(2, a // 2 + 1))
    v = Fraction(factorial(2 * b), 2 * factorial(b)) * br
    if v.denominator != 1:
        fail("non-integer conjectured value")
    return int(v)


# ---- 1. brute force: c = #{p in C_lam : p^{-1} sigma in C_lam}, lam = (1^a, 2^{2b}) ----
def cycle_type(p):
    seen, t = [False] * len(p), []
    for i in range(len(p)):
        if not seen[i]:
            L, j = 0, i
            while not seen[j]:
                seen[j], j, L = True, p[j], L + 1
            t.append(L)
    return tuple(sorted(t))


def involutions(n, k):
    """All involutions of range(n) with exactly k transpositions."""
    def rec(free, k):
        if k == 0:
            yield []
            return
        if len(free) < 2 * k:
            return
        f, rest = free[0], free[1:]
        if len(rest) >= 2 * k:
            yield from rec(rest, k)
        for idx, g in enumerate(rest):
            for r in rec(rest[:idx] + rest[idx + 1:], k - 1):
                yield [(f, g)] + r
    for pairs in rec(list(range(n)), k):
        p = list(range(n))
        for x, y in pairs:
            p[x], p[y] = y, x
        yield p


def brute(a, b):
    n = a + 4 * b
    sigma = list(range(n))
    for i in range(2 * b):
        sigma[a + 2 * i], sigma[a + 2 * i + 1] = a + 2 * i + 1, a + 2 * i
    lam = cycle_type(sigma)
    # p is an involution, so p^{-1} sigma = p o sigma, i.e. i -> p[sigma[i]]
    return sum(1 for p in involutions(n, 2 * b)
               if cycle_type([p[sigma[i]] for i in range(n)]) == lam)


for (a, b) in [(a, 1) for a in range(9)] + [(a, 2) for a in range(5)] + [(0, 3), (1, 3), (2, 3)]:
    if brute(a, b) != closed(a, b):
        fail(f"brute force != closed form at {(a, b)}")
    if conj(a, b) != closed(a, b):
        fail(f"conjecture should hold at small case {(a, b)}")
print("1. brute force == closed form == conjecture for all n <= 14 test cases")


# ---- 2. Frobenius: c = |C|^2/n! * sum_chi chi(lam)^3 / chi(1) ----
def partitions(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k):
            yield (k,) + p


@lru_cache(maxsize=None)
def mn(shape, mu):
    """Murnaghan-Nakayama: chi^shape at cycle type mu, via beta-sets."""
    if not mu:
        return 1
    k, rest = mu[0], mu[1:]
    L = len(shape)
    beta = [shape[i] + (L - 1 - i) for i in range(L)]
    S, tot = set(beta), 0
    for x in beta:
        y = x - k
        if y >= 0 and y not in S:
            sgn = (-1) ** sum(1 for z in beta if y < z < x)
            nb = sorted([z for z in beta if z != x] + [y], reverse=True)
            new = tuple(v for v in (nb[i] - (len(nb) - 1 - i) for i in range(len(nb))) if v > 0)
            tot += sgn * mn(new, rest)
    return tot


def dim(shape):
    conj_sh = [sum(1 for r in shape if r > j) for j in range(shape[0])]
    h = 1
    for i, r in enumerate(shape):
        for j in range(r):
            h *= (r - j) + (conj_sh[j] - i) - 1
    return factorial(sum(shape)) // h


def frobenius(a, b):
    n = a + 4 * b
    mu = (2,) * (2 * b) + (1,) * a
    csize = factorial(n) // (factorial(a) * factorial(2 * b) * 2 ** (2 * b))
    s = sum(Fraction(mn(lam, mu) ** 3, dim(lam)) for lam in partitions(n))
    v = Fraction(csize ** 2, factorial(n)) * s
    if v.denominator != 1:
        fail("non-integer Frobenius value")
    return int(v)


for (a, b) in [(6, 3), (8, 4), (9, 4)]:
    f = frobenius(a, b)
    if f != closed(a, b):
        fail(f"Frobenius != closed form at {(a, b)}")
    print(f"2. (a,b)={(a, b)}: true c = {f}, conjectured = {conj(a, b)}")

if (frobenius(8, 4), conj(8, 4)) != (1725990, 1724520):
    fail("unexpected values at (8,4)")

# ---- 3. exact failure set ----
for a in range(17):
    for b in range(1, 9):
        if (conj(a, b) != closed(a, b)) != (a >= 8 and b >= 4):
            fail(f"failure-set mismatch at {(a, b)}")
        if a >= 8 and b >= 4 and not closed(a, b) > conj(a, b):
            fail("expected conjecture to undercount")
print("3. conjecture fails iff a >= 8 and b >= 4 (a <= 16, b <= 8); smallest: n = 24, (a,b) = (8,4), gap 1470")


# ---- 1b. a second representative sigma (a random conjugate of the first) ----
def brute_sigma(a, b, sigma):
    n = a + 4 * b
    lam = cycle_type(sigma)
    return sum(1 for p in involutions(n, 2 * b)
               if cycle_type([p[sigma[i]] for i in range(n)]) == lam)


def conjugate(sigma, tau):
    """tau sigma tau^{-1} as a list."""
    inv = [0] * len(tau)
    for i, t in enumerate(tau):
        inv[t] = i
    return [tau[sigma[inv[i]]] for i in range(len(sigma))]


for (a, b) in [(3, 1), (2, 2), (1, 3)]:
    n = a + 4 * b
    base = list(range(n))
    for i in range(2 * b):
        base[a + 2 * i], base[a + 2 * i + 1] = a + 2 * i + 1, a + 2 * i
    tau = [(5 * i + 3) % n for i in range(n)] if n % 5 else [(7 * i + 3) % n for i in range(n)]
    if sorted(tau) != list(range(n)):
        fail("tau is not a permutation")
    if brute_sigma(a, b, conjugate(base, tau)) != closed(a, b):
        fail(f"coefficient depends on sigma at {(a, b)}")
print("1b. coefficient unchanged for a conjugate sigma at (3,1), (2,2), (1,3)")


# ---- 4. identities used in the Lean proof ----
def dfact(n):
    """Nat.doubleFactorial (dfact(0) = dfact(1) = 1)."""
    return 1 if n <= 1 else n * dfact(n - 2)


def lean_formula(a, b):
    return sum(dfact(2 * b - 1) * 2 ** (b - r) * comb(a, 2 * r) * comb(b, r) * comb(2 * r, r)
               for r in range(min(b, a // 2) + 1))


for n in range(9):
    for r in range(n // 2 + 2):
        cnt = sum(1 for _ in involutions(n, r)) if 2 * r <= n else 0
        if cnt != comb(n, 2 * r) * dfact(2 * r - 1):
            fail(f"involution count at n={n}, r={r}")
for b in range(1, 40):
    if factorial(2 * b) % (2 * factorial(b)) or \
            factorial(2 * b) // (2 * factorial(b)) != 2 ** (b - 1) * dfact(2 * b - 1):
        fail(f"prefactor identity at b={b}")
for a in range(25):
    for b in range(0, 12):
        v = lean_formula(a, b)
        if b >= 1 and v != closed(a, b):
            fail(f"Lean form of the formula at {(a, b)}")
        lhs = 2 ** b * v
        rhs = factorial(2 * b) // factorial(b) * sum(
            2 ** (b - r) * comb(a, 2 * r) * comb(b, r) * comb(2 * r, r)
            for r in range(min(b, a // 2) + 1))
        if lhs != rhs:
            fail(f"cleared-denominator form at {(a, b)}")
if lean_formula(0, 0) != 1 or brute(3, 0) != 1:
    fail("b = 0 case")
for i in range(2, 80):
    lhs, rhs = (2 * i - 1) * 2 ** (i - 1), comb(2 * i, i)
    if (i <= 3 and lhs != rhs) or (i >= 4 and not lhs < rhs):
        fail(f"central binomial comparison at i={i}")
print("4. involution count (n <= 8), prefactor (b < 40), Lean formula (a < 25, b < 12), "
      "C(2i,i) vs (2i-1)2^(i-1) (i < 80)")
print("ALL CHECKS PASSED")
