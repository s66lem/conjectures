r"""Standalone verifier: one chord completes the labelled n-cycle for every n >= 8.

Marotti--Needleman, Consecutive Cycle Sums, arXiv:2610.08889, Section 5.
G(n, c) is the n-cycle with labels 1..n plus the chord {1, c}. G is complete if every
k in [1, T_n] is the label sum of a vertex set inducing a connected subgraph.

Checks (standard library only):
  A. The Boolean certificates evaluated in the Lean file for 8 <= n <= 1039
     (checkY, checkPow, checkLow, checkAll), with the same integer semantics.
  B. Direct exhaustive completeness of G(n, c(n)) for every 8 <= n <= 80 with the chord
     chosen as in the Lean proof, and for sample n handled by the regimes.
  C. The regime inequalities and the two chain polynomials used in the Lean proof.
  D. The proof's witness sets (arc / chord set) checked by BFS for whole n.
  E. The bare cycle is incomplete for 8 <= n <= 200 (Theorem 1 of the paper, sanity check)
     and the elementary witness for n = 2^j, 2^j - 1 (6 <= j <= 22).
  F. No single fixed chord works for every n: each {1, c} with 3 <= c <= 11 fails for some
     n < 150 (for example c = 7 fails at n = 36).
"""
import sys
from collections import deque


def require(cond, msg):
    if not cond:
        print('FAIL:', msg)
        sys.exit(1)


def T(m):
    return m * (m + 1) // 2


def sub(a, b):
    return a - b if a >= b else 0


# ---------- A. Lean certificate semantics ----------
def inVb(c, g):
    if g == 0:
        return True
    for L0 in range(c):
        L = L0 + 1
        x = sub(sub(2 * g // L, L), 1) // 2
        if L * (2 * x + L + 1) == 2 * g and 1 <= x and x + L + 1 <= c:
            return True
    return False


def inYb(c, B, r):
    return any(r <= T(c + j) and T(c + j) <= r + T(c - 1) and inVb(c, T(c + j) - r)
               for j in range(sub(B + 1, c)))


def checkY(c, B):
    return all(inYb(c, B, T(c - 1) + 1 + k) for k in range(sub(sub(T(B), 2), T(c - 1))))


def checkPow(lo, c, B):
    return all((not (lo < 2 ** e and 2 ** e <= T(c - 1))) or inYb(c, B, 2 ** e)
               for e in range(12))


def arcb(n, m, Lmax):
    for L0 in range(min(n, Lmax)):
        L = L0 + 1
        x = sub(sub(2 * m // L, L), 1) // 2
        if L * (2 * x + L + 1) == 2 * m and x + L <= n:
            return True
    return False


def chordb(n, c, m, tm, bm):
    for t in range(tm + 1):
        for j in range(sub(bm + 1, c)):
            s = T(c + j) + sub(T(n), T(sub(n, t)))
            if c + j + t <= n and m <= s and inVb(c, sub(s, m)):
                return True
    return False


def goodb(n, c, m, Lmax, tm, bm):
    return arcb(n, m, Lmax) or chordb(n, c, m, tm, bm)


PAIRS = [(5, 6), (7, 8), (9, 10), (11, 13), (11, 14), (17, 20), (17, 28), (33, 56)]
L2 = [(8, 9, 5, 6), (11, 13, 7, 8), (28, 48, 11, 14), (68, 268, 17, 28), (269, 1039, 33, 56)]
LOW = [(10, 10, 7, 8), (16, 17, 9, 10), (18, 27, 11, 13), (49, 67, 17, 20)]
DIRECT = [(14, 5), (15, 5)]

for c, B in PAIRS:
    require(checkY(c, B), 'checkY %d %d' % (c, B))
for lo, hi, c, B in L2:
    require(checkPow(lo, c, B), 'checkPow %d' % lo)
    require(3 <= c and c + 1 <= B <= lo and hi + T(c - 1) + 2 <= T(B)
            and T(c - 1) <= 2 * lo and T(c - 1) < 4096, 'L2 side conditions %d' % lo)
for lo, hi, c, B in LOW:
    require(3 <= c and c + 1 <= B <= lo and hi + T(c - 1) + 2 <= T(B), 'LOW side %d' % lo)
    for n in range(lo, hi + 1):
        for m in range(n + 1, T(c - 1) + 1):
            require(goodb(n, c, m, 20, 3, 30), 'checkLow n=%d m=%d' % (n, m))
for n, c in DIRECT:
    require(all(goodb(n, c, m, n, n, n) for m in range(1, T(n) + 1)), 'checkAll %d' % n)
covered = set()
for lo, hi, _, _ in L2 + LOW:
    covered.update(range(lo, hi + 1))
covered.update(n for n, _ in DIRECT)
require(covered == set(range(8, 1040)), 'base blocks cover 8..1039')
print('A ok: Lean certificates for 8 <= n <= 1039 (8 (c,B) pairs, 5 L2 blocks, 4 LOW blocks, 2 direct)')


def chord_of(n):
    for lo, hi, c, _ in L2 + LOW:
        if lo <= n <= hi:
            return c
    for m, c in DIRECT:
        if m == n:
            return c
    a = 2
    while T(4 * 4 ** (a + 1)) <= 2 * n:
        a += 1
    m = 2 ** a
    X = m * m
    return 4 * X + 1 if 2 * n < T(8 * X + 3 * m - 1) else 8 * X + 3 * m


# ---------- B. direct exhaustive completeness ----------
def chord_sums(n, c):
    """Bitset of connected-set sums of G(n, c): arcs, and an arc through 1 joined to an
    interval through c by the chord."""
    Tn = T(n)
    bits = 0
    for a in range(1, n + 1):
        for b in range(a, n + 1):
            s = T(b) - T(a - 1)
            bits |= 1 << s
            if 2 <= a and b <= n - 1:
                bits |= 1 << (Tn - s)
    for i in range(1, c):
        acc = 0
        for K in range(c, n + 1):
            for j in range(i + 1, c + 1):
                acc |= 1 << (T(K) - T(j - 1))
            bits |= acc << (Tn - T(K) + T(i))
    return bits


def full(bits, n):
    want = (1 << (T(n) + 1)) - 2
    return bits & want == want


for n in list(range(8, 81)) + [150, 267, 268, 269, 400]:
    c = chord_of(n)
    require(3 <= c <= n - 1 and full(chord_sums(n, c), n), 'direct n=%d c=%d' % (n, c))
print('B ok: G(n, c(n)) complete by exhaustive search for 8..80 and n = 150, 267, 268, 269, 400')

# ---------- C. regimes ----------
for a in range(2, 40):
    m = 2 ** a
    X = m * m
    cO, BO = 4 * X + 1, 8 * X - 2 * m - 2
    cE, BE = 8 * X + 3 * m, 16 * X - 2
    require(T(8 * X + 3 * m - 1) + 2 * T(4 * X) + 2 <= 2 * T(BO), 'chainO a=%d' % a)
    require(T(16 * X) + 2 * T(cE - 1) + 2 <= 2 * T(BE), 'chainE a=%d' % a)
    require(T(cO) + T(3 * X - 1) == 8 * X * X + T(3 * X + 1), 'power witness O a=%d' % a)
    u = 8 * X - m - 1
    require(T(u + 5 * m) + T(u) == 32 * X * X + T(u + 4 * m), 'power witness E a=%d' % a)
    require(cO + 1 <= BO and cE + 1 <= BE, 'c < B a=%d' % a)
require(T(4 * 16) == 2080, 'first regime starts at n = 1040')
for t in range(200):
    m = t + 4
    X = m * m
    y, z = 8 * X + 3 * m - 1, 8 * X - 2 * m - 2
    require(2 * z * (z + 1) - (y * (y + 1) + 2 * 4 * X * (4 * X + 1) + 4)
            == 32 * t ** 4 + 400 * t ** 3 + 1679 * t ** 2 + 2439 * t + 300, 'DO t=%d' % t)
    z = 16 * X - 2
    require(2 * z * (z + 1) - (16 * X * (16 * X + 1) + 2 * y * (y + 1) + 4)
            == 128 * t ** 4 + 1952 * t ** 3 + 11022 * t ** 2 + 27254 * t + 24824, 'DE t=%d' % t)
for a in (2, 3):
    m = 2 ** a
    X = m * m
    for c, B in ((4 * X + 1, 8 * X - 2 * m - 2), (8 * X + 3 * m, 16 * X - 2)):
        require(all(inVb(c, d) for d in range(2, B + 2)), 'interval lemma c=%d' % c)
print('C ok: regime identities and chain polynomials (a < 40), interval lemma for a = 2, 3')


# ---------- D. explicit witnesses by BFS ----------
def connected(S, n, c):
    S = set(S)
    start = next(iter(S))
    seen = {start}
    dq = deque([start])
    while dq:
        v = dq.popleft()
        nb = [v % n + 1, (v - 2) % n + 1] + ([c] if v == 1 else []) + ([1] if v == c else [])
        for w in nb:
            if w in S and w not in seen:
                seen.add(w)
                dq.append(w)
    return len(seen) == len(S)


def witness(n, c, m):
    for L in range(1, n + 1):
        num = 2 * m - L * (L + 1)
        if num >= 0 and num % (2 * L) == 0 and num // (2 * L) + L <= n:
            x = num // (2 * L)
            return list(range(x + 1, x + L + 1))
    for t in range(n + 1):
        V = T(n) - T(n - t)
        for b in range(c, n - t + 1):
            g = T(b) + V - m
            if g < 0:
                continue
            for i in range(1, c):
                for i2 in range(i, c):
                    if T(i2) - T(i) == g:
                        return (list(range(1, i + 1)) + list(range(i2 + 1, b + 1))
                                + list(range(n - t + 1, n + 1)))
    return None


for n in (8, 14, 30, 60):
    c = chord_of(n)
    for m in range(1, T(n) + 1):
        S = witness(n, c, m)
        require(S is not None and sum(S) == m and len(set(S)) == len(S) and connected(S, n, c),
                'witness n=%d m=%d' % (n, m))
print('D ok: arc / chord-set witnesses verified by BFS for n = 8, 14, 30, 60')


# ---------- E. bare cycle ----------
def interval_sum(m, n):
    """m = sum of consecutive labels in [1, n]  iff  2m = L M, opposite parity, L + M <= 2n+1."""
    if m <= 0:
        return False
    k, q = 0, m
    while q % 2 == 0:
        q //= 2
        k += 1
    d = 1
    while d * d <= q:
        if q % d == 0:
            for e in (d, q // d):
                if 2 ** (k + 1) * e + q // e <= 2 * n + 1:
                    return True
        d += 2
    return False


def bare_missing(n, s):
    return 1 <= s < T(n) and not interval_sum(s, n) and not interval_sum(T(n) - s, n)


for n in range(8, 201):
    require(any(bare_missing(n, s) for s in range(1, T(n))), 'bare cycle n=%d' % n)
for j in range(6, 23):
    N = 2 ** j
    for n, tot in ((N, 4 * (N + 1)), (N - 1, 4 * (N - 1))):
        q = next(q for q in range((7 * N // 4 + 8) | 1, 9 * N // 4 - 3, 2)
                 if q % 3 and q % 5 and (tot - q) % 3 and (tot - q) % 5)
        s = (N // 8) * q
        require(T(n) - s == (N // 8) * (tot - q) and bare_missing(n, s), 'family n=%d' % n)
print('E ok: bare cycle incomplete for 8..200; elementary witness for n = 2^j, 2^j - 1, j = 6..22')

# ---------- F. no fixed chord ----------
require(not full(chord_sums(36, 7), 36), 'chord {1,7} at n = 36')
for c in range(3, 12):
    bad = [n for n in range(max(8, c + 1), 150) if not full(chord_sums(n, c), n)]
    require(len(bad) > 0, 'fixed c=%d fails for some n' % c)
    print('   chord {1,%d}: fails at n =' % c, bad[:6], '... largest below 150:', bad[-1])
print('F ok: each fixed chord {1, c}, 3 <= c <= 11, fails for some n < 150')
print('ALL CHECKS PASSED')
