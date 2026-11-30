r"""Verification for: the cyclic matroid C3(9) refutes Alfarano-Khathuria-Tinani,
Bull. ICA 104 (2025) 114-152 (arXiv:2107.14214), Problems 4.8 and 4.11.

Standard library only. Run: python -O -W error verify.py
"""
import itertools

def require(cond, *msg):
    if not cond:  # explicit check: -O strips assert
        raise SystemExit(f"FAIL {msg}")


PRIMES = [p for p in range(2, 50) if all(p % d for d in range(2, p))]


def c3(n):
    """Non-bases (3-point lines) of the cyclic configuration C3(n): lines {j, j+1, j+3} mod n."""
    return frozenset(tuple(sorted({j % n, (j + 1) % n, (j + 3) % n})) for j in range(n))


def det(u, v, w, p):
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
            + u[2] * (v[0] * w[1] - v[1] * w[0])) % p


def matroid(vs, p):
    return frozenset(t for t in itertools.combinations(range(len(vs)), 3)
                     if det(*(vs[i] for i in t), p) == 0)


def parallel_free(vs, p):
    for u, v in itertools.combinations(vs, 2):
        cr = ((u[1] * v[2] - u[2] * v[1]) % p, (u[2] * v[0] - u[0] * v[2]) % p, (u[0] * v[1] - u[1] * v[0]) % p)
        if cr == (0, 0, 0):
            return False
    return all(any(x % p for x in v) for v in vs)


def orbit(c, n, p):
    """x^j mod (x^3 + c2 x^2 + c1 x + c0) over F_p, coordinates (1, x, x^2), j = 0..n."""
    v, out = [1, 0, 0], []
    for _ in range(n + 1):
        out.append(tuple(v))
        top = v[2]
        v = [(-top * c[0]) % p, (v[0] - top * c[1]) % p, (v[1] - top * c[2]) % p]
    return out


def check_rep(n, vs, p):
    require(len(vs) == n and parallel_free(vs, p))
    require(matroid(vs, p) == c3(n), (n, p))


# ---- 1. C3(9) is a cyclic rank-3 linear space -------------------------------------------
L9 = c3(9)
require(len(L9) == 9)
require(all(tuple(sorted((x + 1) % 9 for x in t)) in L9 for t in L9))          # j -> j+1 automorphism
require(all(len(set(s) & set(t)) <= 1 for s, t in itertools.combinations(L9, 2)))  # linear space
require((0, 1, 3) in L9 and (0, 1, 2) not in L9 and (0, 1, 4) not in L9)

# ---- 2. Representation over F_5 -----------------------------------------------------------
REP5 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 2), (1, 1, 1), (1, 3, 4), (1, 4, 2), (1, 0, 2)]
check_rep(9, REP5, 5)

# ---- 3. The algebraic obstruction in Z[a,b] -----------------------------------------------
# polynomials in a,b as dicts {(i,j): coeff}


def padd(*ps):
    out = {}
    for q in ps:
        for k, v in q.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def pmul(p, q):
    out = {}
    for (i, j), u in p.items():
        for (k, l), v in q.items():
            out[(i + k, j + l)] = out.get((i + k, j + l), 0) + u * v
    return {k: v for k, v in out.items() if v}


def sc(c, p):
    return {k: c * v for k, v in p.items() if c * v}


A, B, ONE = {(1, 0): 1}, {(0, 1): 1}, {(0, 0): 1}


def xpow_mod(n):
    """x^n mod (x^3 + a x + b) as [c0, c1, c2] over Z[a,b]."""
    v = [ONE, {}, {}]
    for _ in range(n):
        top = v[2]
        v = [sc(-1, pmul(top, B)), padd(v[0], sc(-1, pmul(top, A))), v[1]]
    return v


c0, c1, c2 = xpow_mod(9)
require(c0 == {(3, 1): 1, (0, 3): -1})            # a^3 b - b^3
require(c1 == {(4, 0): 1, (1, 2): -3})            # a^4 - 3 a b^2
require(c2 == {(2, 1): -3})                       # -3 a^2 b
# B^9 g0 = g0 with g0, Bg0, B^2 g0 independent  <=>  c0 = 1, c1 = 0, c2 = 0.
# Certificates (valid in every commutative ring):
#   a^5 b = a b * c1 - (b^2) * c2      and      b (a^3 - b^2) = c0.
require({(5, 1): 1} == padd(pmul(pmul(A, B), c1), sc(-1, pmul(pmul(B, B), c2))))
require(padd(pmul(B, padd(pmul(pmul(A, A), A), sc(-1, pmul(B, B)))), sc(-1, c0)) == {})
# Certificate used in Lean (needs only c1 = c2 = 0):  a^8 = (a^4 + 3 a b^2) c1 - 3 b^3 c2.
require({(8, 0): 1} == padd(pmul(padd(pmul(pmul(A, A), pmul(A, A)), sc(3, pmul(A, pmul(B, B)))), c1),
                            sc(-3, pmul(pmul(B, pmul(B, B)), c2))))
# hence a = 0, and then x^4 = -b x: columns 1 and 4 are parallel.
require(xpow_mod(4) == [{}, sc(-1, B), sc(-1, A)])

# ---- 4. Brute-force sanity: no monic cubic f | x^9 - 1 over F_p (p < 50) gives C3(9) -----
for p in PRIMES:
    for f in itertools.product(range(p), repeat=3):
        if f[0] == 0:
            continue
        vs = orbit(f, 9, p)
        if vs[9] != vs[0]:
            continue
        if f[2] == 0:
            require(f[1] == 0, (p, f))               # the deduction a = 0
        require(matroid(vs[:9], p) != L9)

# ---- 5. Positive controls: C3(10), C3(11) ARE cyclic-code matroids ------------------------
# f = (x-1)(x-z)(x-z^3) with 1 + z + z^3 = 0, z of order n in F_p.
for n, p in [(10, 11), (11, 23)]:
    z = next(g for g in range(2, p) if pow(g, n, p) == 1 and all(pow(g, d, p) != 1 for d in range(1, n))
             and (1 + g + pow(g, 3, p)) % p == 0)
    r = [1, z, pow(z, 3, p)]
    f = ((-r[0] * r[1] * r[2]) % p, (r[0] * r[1] + r[0] * r[2] + r[1] * r[2]) % p, (-sum(r)) % p)
    vs = orbit(f, n, p)
    require(vs[n] == vs[0])
    check_rep(n, vs[:n], p)

# ---- 6. C3(12): representable over F_11, not a cyclic-code matroid ------------------------
REP11 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, 2), (1, 1, 1), (1, 10, 7), (1, 2, 3),
         (1, 9, 10), (1, 6, 5), (1, 5, 6), (1, 0, 6)]
check_rep(12, REP11, 11)
# alpha + beta = -1, alpha beta = e  =>  alpha^4 + beta^4 + 1 = 2 (e - 1)^2  (checked at 7 points)
for e in range(-3, 4):
    s1, s2 = -1, e
    pw = [2, s1]                                   # power sums alpha^k + beta^k
    for k in range(2, 5):
        pw.append(s1 * pw[-1] - s2 * pw[-2])
    require(pw[4] + 1 == 2 * (e - 1) ** 2)
for p in PRIMES:
    for f in itertools.product(range(p), repeat=3):
        if f[0] == 0:
            continue
        vs = orbit(f, 12, p)
        if vs[12] == vs[0]:
            require(matroid(vs[:12], p) != c3(12))

# ---- 7. Infinite family: parallel inflation of C3(9) on Z_{9k}, F_5 representable ---------
for k in (2, 3):
    vs = [REP5[j % 9] for j in range(9 * k)]
    nb = matroid(vs, 5)
    require(all(tuple(sorted((x + 1) % (9 * k) for x in t)) in nb for t in nb))   # still cyclic

# ---- 8. Dual C3(9)*: rank 6, cyclic (bases = complements of bases) ----------------------
BASES9 = [t for t in itertools.combinations(range(9), 3) if t not in L9]
require(len(BASES9) == 84 - 9)
DUAL = {tuple(sorted(set(range(9)) - set(t))) for t in BASES9}
require(all(len(t) == 6 for t in DUAL))
require(all(tuple(sorted((x + 1) % 9 for x in t)) in DUAL for t in DUAL))

print("ALL CHECKS PASSED")
