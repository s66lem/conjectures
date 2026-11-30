r"""Verification for Row 67: every psi-quadratic triple is (2^k, 2^k, 2^(k-1)).

Source: S. Dimitrov, "On psi-quadratic k-tuples and their generalizations",
Notes on Number Theory and Discrete Mathematics 32(1) (2026), 162-172,
DOI 10.7546/nntdm.2026.32.1.162-172, Section 4, Question 1.

A triple (a, b, c) of positive integers with a <= b is psi-quadratic if
psi(a)^2 = psi(b)^2 = a^2 + b^2 + c^2, where psi is the Dedekind function.

Checks:
  1. the finite residue facts used in the 2-adic descent (mod 4 and mod 8);
  2. the per-integer lemma used in Step 2, on every n <= N;
  3. the family (2^k, 2^k, 2^(k-1)) for k <= 200;
  4. an exhaustive search over all a <= b <= N confirming no other triples.
Run: python -O -W error verify.py   (stdlib only, no assert statements)
"""
import math
import sys

N = 300000


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def psi_table(n):
    psi = list(range(n + 1))
    is_comp = bytearray(n + 1)
    for p in range(2, n + 1):
        if not is_comp[p]:
            for j in range(2 * p, n + 1, p):
                is_comp[j] = 1
            for j in range(p, n + 1, p):
                psi[j] = psi[j] // p * (p + 1)
    return psi


def psi_direct(n):
    r, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0:
                m //= p
            r = r // p * (p + 1)
        p += 1
    if m > 1:
        r = r // m * (m + 1)
    return r


def v2(x):
    return (x & -x).bit_length() - 1


# 1. Residue facts.
for x in range(4):
    for y in range(4):
        for z in range(4):
            if (x * x + y * y + z * z) % 4 == 0:
                require(x % 2 == 0 and y % 2 == 0 and z % 2 == 0, "mod-4 descent")
for x in range(8):
    for y in range(8):
        for z in range(8):
            if (x * x + y * y + z * z) % 8 == 1:
                require((x % 2) + (y % 2) + (z % 2) == 1, "mod-8 single odd term")

psi = psi_table(N)
for n in (1, 2, 3, 4, 12, 360, 9973, 65536, 299999):
    require(psi[n] == psi_direct(n), "psi sieve vs direct at %d" % n)

# 2. Step-2 lemma: for n = 2^k m (m odd, k >= 1): v2(psi(n)) >= k - 1 + [m > 1];
#    psi(m) is even and >= m + 1 for odd m > 1. Hence v2(n) >= v2(psi(n)) + 1 forces n = 2^k.
for n in range(1, N + 1):
    k, m = v2(n), n >> v2(n)
    if m > 1:
        require(psi[m] % 2 == 0 and psi[m] >= m + 1, "odd m > 1: psi(m) even and > m")
    if k >= 1:
        require(psi[n] == 3 * (1 << (k - 1)) * psi[m], "psi(2^k m) = 3*2^(k-1)*psi(m)")
        require(v2(psi[n]) >= k - 1 + (1 if m > 1 else 0), "2-adic lower bound")
    if k >= v2(psi[n]) + 1:
        require(m == 1, "v2(n) > v2(psi(n)) implies n is a power of 2")

# 3. The family.
for k in range(1, 201):
    a = 1 << k
    V = 3 * (1 << (k - 1))
    if k < 40:
        require(psi_direct(a) == V, "psi(2^k) = 3*2^(k-1)")
    require(V * V == a * a + a * a + (a // 2) ** 2, "family identity k=%d" % k)

# 4. Exhaustive search over all a <= b <= N.
groups = {}
for n in range(1, N + 1):
    groups.setdefault(psi[n], []).append(n)
found = []
for V, ns in groups.items():
    for i in range(len(ns)):
        for j in range(i, len(ns)):
            a, b = ns[i], ns[j]
            r = V * V - a * a - b * b
            if r > 0:
                c = math.isqrt(r)
                if c * c == r:
                    found.append((a, b, c))
found.sort()
expected = [(1 << k, 1 << k, 1 << (k - 1)) for k in range(1, N.bit_length()) if (1 << k) <= N]
require(found == expected, "exhaustive search: %r" % found[:10])

print("ALL CHECKS PASSED (%d triples for a <= b <= %d, all of the form (2^k, 2^k, 2^(k-1)))"
      % (len(found), N))
