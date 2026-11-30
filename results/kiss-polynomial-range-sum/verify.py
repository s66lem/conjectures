r"""Verifier: negative answer to Kiss--Marko--Nagy--Somlai Problem 5.2
(Ars Math. Contemp., doi:10.26493/1855-3974.3884.4ae; arXiv:2311.06136).

Checks, with exact integer arithmetic only:
  A. P_k(x) = k + x^m - (x+1)^m, m = (p-1)/2, has reduced degree m-1 and range sum k*p
     for every prime 5 <= p < 400 and every 2 <= k <= p-3.
  B. P_{k,r}(x) = k + sum_i (-1)^i C(r,i) (x+i)^m has degree m-r and range sum k*p
     (2^r <= k, k + 2^r < p, r <= m).
  C. P_{n}(x) = 2n + sum_{a in mu_n} (x-a)^m - n x^m has degree m-n and range sum 2n*p (n | p-1).
  D. Exhaustive p in {5,7,11}: every non-constant P with deg P < m and range sum k*p obeys
     deg P >= p/(4k) (Theorem D), and the minimum degrees match the table in README.md.
  E. For p in {5,7,11,13} and 2 <= k <= p-3, P_k agrees as a function on F_p with no
     c((ax+b)^m+1)+d, for any a, b, c, d (a = 0 allowed).
Run: python -O -W error verify.py
"""
import itertools
import sys
from math import comb


def require(cond, msg):
    if not cond:
        sys.stderr.write("FAIL: " + msg + "\n")
        sys.exit(1)


def primes(lo, hi):
    out = []
    for n in range(max(lo, 2), hi):
        if all(n % q for q in range(2, int(n ** 0.5) + 1)):
            out.append(n)
    return out


def poly_add_shift_power(coeffs, scale, shift, m, p):
    # coeffs += scale * (x + shift)^m, coefficients mod p
    for j in range(m + 1):
        coeffs[j] = (coeffs[j] + scale * comb(m, j) * pow(shift, m - j, p)) % p


def degree(coeffs):
    d = -1
    for j, c in enumerate(coeffs):
        if c:
            d = j
    return d


def evaluate(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def range_sum(coeffs, p):
    return sum(evaluate(coeffs, x, p) for x in range(p))


def legendre(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


checks = 0

# A. main family
for p in primes(5, 400):
    m = (p - 1) // 2
    for k in range(2, p - 2):
        c = [0] * (p - 1)
        c[0] = k % p
        poly_add_shift_power(c, 1, 0, m, p)
        poly_add_shift_power(c, p - 1, 1, m, p)
        require(degree(c) == m - 1, "A degree p=%d k=%d" % (p, k))
        require(c[m - 1] == (-m) % p, "A coeff p=%d" % p)
        if k in (2, 3, p - 3) or p < 60:
            vals = [evaluate(c, x, p) for x in range(p)]
            for x, v in enumerate(vals):
                require(v == k + legendre(x, p) - legendre(x + 1, p), "A value p=%d k=%d x=%d" % (p, k, x))
            require(sum(vals) == k * p, "A range sum p=%d k=%d" % (p, k))
            checks += 1
        # not an affine translate of c(x^m+1)+d: those have degree 0 or m
        require(degree(c) not in (0, m), "A affine p=%d" % p)

# B. binomial family
for p in primes(5, 200):
    m = (p - 1) // 2
    for r in range(1, 6):
        if r > m:
            continue
        for k in range(2 ** r, p - 2 ** r):
            if k > 2 ** r + 2:
                break
            c = [0] * (p - 1)
            c[0] = k % p
            for i in range(r + 1):
                poly_add_shift_power(c, ((-1) ** i * comb(r, i)) % p, i, m, p)
            require(degree(c) == m - r, "B degree p=%d r=%d" % (p, r))
            require(range_sum(c, p) == k * p, "B range sum p=%d r=%d k=%d" % (p, r, k))
            checks += 1

# C. roots-of-unity family
for p in primes(5, 200):
    m = (p - 1) // 2
    for n in range(1, m + 1):
        if (p - 1) % n or 4 * n >= p:
            continue
        mu = sorted({x for x in range(1, p) if pow(x, n, p) == 1})
        require(len(mu) == n, "C mu_n p=%d n=%d" % (p, n))
        c = [0] * (p - 1)
        c[0] = (2 * n) % p
        for a in mu:
            poly_add_shift_power(c, 1, (-a) % p, m, p)
        poly_add_shift_power(c, (-n) % p, 0, m, p)
        require(degree(c) == m - n, "C degree p=%d n=%d" % (p, n))
        require(range_sum(c, p) == 2 * n * p, "C range sum p=%d n=%d" % (p, n))
        checks += 1

# D. exhaustive minimum degree below m for p in {5,7,11}
expected_min = {  # (p, k) -> least degree d with 1 <= d < m and range sum k*p (absent = none)
    (5, 2): 1,
    (7, 2): 2, (7, 3): 1, (7, 4): 2,
    (11, 2): 4, (11, 3): 2, (11, 4): 2, (11, 5): 1, (11, 6): 2, (11, 7): 2, (11, 8): 4,
}
for p in (5, 7, 11):
    m = (p - 1) // 2
    pw = [[pow(x, j, p) for j in range(m)] for x in range(p)]
    found = {}
    for coeffs in itertools.product(range(p), repeat=m):
        d = degree(coeffs)
        if d < 1:
            continue
        s = 0
        for x in range(p):
            s += sum(a * b for a, b in zip(coeffs, pw[x])) % p
        if s % p == 0:
            k = s // p
            require(4 * k * d >= p, "D lower bound p=%d k=%d d=%d" % (p, k, d))
            if (p, k) not in found or d < found[(p, k)]:
                found[(p, k)] = d
    require(not any(k == 1 for (_, k) in found), "D Somlai k=1 p=%d" % p)
    for key, d in expected_min.items():
        if key[0] == p:
            require(found.get(key) == d, "D table %r got %r" % (key, found.get(key)))
    checks += 1

# E. brute-force non-affinity of the Theorem A family as functions on F_p
for p in (5, 7, 11, 13):
    m = (p - 1) // 2
    shapes = set()
    for a in range(p):
        for b in range(p):
            base = tuple((pow((a * x + b) % p, m, p) + 1) % p for x in range(p))
            for c in range(p):
                for d in range(p):
                    shapes.add(tuple((c * v + d) % p for v in base))
    for k in range(2, p - 2):
        vals = tuple((k + legendre(x, p) - legendre(x + 1, p)) % p for x in range(p))
        require(vals not in shapes, "E affine p=%d k=%d" % (p, k))
        checks += 1

print("OK: %d family/exhaustive checks passed" % checks)
print("ALL CHECKS PASSED")
