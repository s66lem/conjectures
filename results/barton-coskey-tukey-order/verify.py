r"""Verifier for Strike 170A (Barton-Coskey-Ellis, ADAM 9 (2026) #P3.08, Questions 6.2 and 6.3).

A relation is a 0/1 matrix M (rows = A-, cols = A+), M[x][y] = 1 iff x A y.
  delta(A)      = least number of columns such that every row has a 1 in one of them;
  delta(A^perp) = least number of rows such that every column has a 0 in one of them.
Checks:
  1. Paley relation P19 (x A y iff y - x is a nonzero square mod 19): delta = delta^perp = 4, order 19 < 4!.
     Also the 17 S_3 certificates (common out-neighbour of {0,1,c}) used in the hand/Lean proof.
  2. Blow-up lemma: B(P19) has delta = delta^perp = 5 and order 95 < 5!; B(C3) = C4 has 4, 4.
  3. Self-dual circulant Q20 (D^c = 3D + 1 in Z_20): delta = delta^perp = 4 and an explicit
     isomorphism A^perp -> A; its blow-up is again self-dual (checked for order 100).
  4. n = 3: no relation of order <= 5 has delta = delta^perp = 3 (exhaustive over families).
Run: python -O -W error verify.py
"""
import itertools
import sys


def require(cond, msg):
    if not cond:
        print('FAIL:', msg)
        sys.exit(1)


def masks(M):
    r, s = len(M), len(M[0])
    ones_col = [sum(1 << x for x in range(r) if M[x][y]) for y in range(s)]  # rows with 1 in column y
    zero_row = [sum(1 << y for y in range(s) if not M[x][y]) for x in range(r)]  # cols with 0 in row x
    return ones_col, zero_row


def every_k_have_common(sets, k, full):
    """True iff every k members of `sets` (bitmasks) have nonzero common intersection with `full`."""
    def rec(start, acc, depth):
        if depth == k:
            return True
        for i in range(start, len(sets)):
            a = acc & sets[i]
            if a == 0 or not rec(i + 1, a, depth + 1):
                return False
        return True
    return rec(0, full, 0)


def lower_bounds(M, n):
    """delta(A) >= n and delta(A^perp) >= n."""
    r, s = len(M), len(M[0])
    ones_col, zero_row = masks(M)
    # delta(A) >= n  <=>  every n-1 columns have a common 0-row
    zero_rows_of_col = [sum(1 << x for x in range(r) if not M[x][y]) for y in range(s)]
    a = every_k_have_common(zero_rows_of_col, n - 1, (1 << r) - 1)
    # delta(A^perp) >= n  <=>  every n-1 rows have a common 1-column
    ones_of_row = [sum(1 << y for y in range(s) if M[x][y]) for x in range(r)]
    b = every_k_have_common(ones_of_row, n - 1, (1 << s) - 1)
    return a and b


def dominates(M, cols):
    return all(any(M[x][y] for y in cols) for x in range(len(M)))


def dual_dominates(M, rows):
    return all(any(not M[x][y] for x in rows) for y in range(len(M[0])))


def circulant(N, D):
    return [[1 if (y - x) % N in D else 0 for y in range(N)] for x in range(N)]


def blow(M, p):
    """p x p blocks: (b,b) = J, (b,b+1) = O, all others = M."""
    r, s = len(M), len(M[0])
    B = []
    for b in range(p):
        for x in range(r):
            row = []
            for c in range(p):
                for y in range(s):
                    row.append(1 if c == b else 0 if c == (b + 1) % p else M[x][y])
            B.append(row)
    return B


def dual(M):
    return [[1 - M[x][y] for x in range(len(M))] for y in range(len(M[0]))]


def is_iso(M, N, f, g):
    """(f on rows of M -> rows of N, g on cols of M -> cols of N) bijective and preserves entries."""
    r, s = len(M), len(M[0])
    return (sorted(f) == list(range(r)) and sorted(g) == list(range(s))
            and all(M[x][y] == N[f[x]][g[y]] for x in range(r) for y in range(s)))


# 1. Paley relation mod 19
QR19 = {x * x % 19 for x in range(1, 19)}
require(len(QR19) == 9 and 18 not in QR19, 'QR19 sanity (-1 is a non-residue)')
P19 = circulant(19, QR19)
require(lower_bounds(P19, 4), 'P19 delta, delta^perp >= 4')
require(any(dominates(P19, c) for c in itertools.combinations(range(19), 4)), 'P19 delta <= 4')
require(any(dual_dominates(P19, c) for c in itertools.combinations(range(19), 4)), 'P19 delta^perp <= 4')
# S_3 certificates: for c = 2..18, a vertex w with w - 0, w - 1, w - c all nonzero squares
cert = {}
for c in range(2, 19):
    w = next(w for w in range(19) if all((w - v) % 19 in QR19 for v in (0, 1, c)))
    cert[c] = w
require(len(cert) == 17, 'S_3 certificates')
# affine reduction: every 3-set {a,b,e} maps to {0,1,c} by x -> q(x - a) with q = (b-a)^{-1}, b-a a square
for T in itertools.combinations(range(19), 3):
    ok = False
    for a, b in itertools.permutations(T, 2):
        if (b - a) % 19 in QR19:
            q = pow(b - a, -1, 19)
            img = sorted((q * (v - a)) % 19 for v in T)
            require(img[:2] == [0, 1], 'affine normal form')
            w = (pow(q, -1, 19) * cert[img[2]] + a) % 19
            ok = all((w - v) % 19 in QR19 for v in T)
            break
    require(ok, f'S_3 for {T}')
print('1. P19: delta = delta^perp = 4, order 19 < 24; 17 S_3 certificates + affine reduction OK')

# 2. blow-up lemma
B95 = blow(P19, 5)
require(len(B95) == 95 and len(B95[0]) == 95, 'B(P19) size')
require(lower_bounds(B95, 5), 'B(P19) delta, delta^perp >= 5')
require(dominates(B95, [19 * c for c in range(5)]), 'B(P19) delta <= 5')
require(dual_dominates(B95, [19 * b for b in range(5)]), 'B(P19) delta^perp <= 5')
C3 = [[1, 1, 0, 0, 1, 0], [1, 1, 0, 0, 0, 1], [1, 0, 1, 1, 0, 0],
      [0, 1, 1, 1, 0, 0], [0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 1, 1]]  # paper Figure 7
require(lower_bounds(C3, 3), 'C3 >= 3')
C4 = blow(C3, 4)
require(lower_bounds(C4, 4) and not lower_bounds(C4, 5), 'C4 = B(C3) has delta, delta^perp = 4')
print('2. B(P19): delta = delta^perp = 5, order 95 < 120; B(C3) = C4 OK')

# 3. self-dual circulant of order 20
D20 = {1, 2, 5, 9, 10, 12, 13, 14, 15, 19}
require(set(range(20)) - D20 == {(3 * d + 1) % 20 for d in D20}, 'D20^c = 3 D20 + 1')
Q20 = circulant(20, D20)
require(lower_bounds(Q20, 4) and not lower_bounds(Q20, 5), 'Q20 delta, delta^perp = 4')
require(any(dominates(Q20, c) for c in itertools.combinations(range(20), 4)), 'Q20 delta <= 4')
# A^perp (rows = A+ indexed by y, cols = A- indexed by x) -> A via y -> -7y + 7, x -> -7x
f = [(-7 * y + 7) % 20 for y in range(20)]
g = [(-7 * x) % 20 for x in range(20)]
require(is_iso(dual(Q20), Q20, f, g), 'Q20^perp ~ Q20')
B100 = blow(Q20, 5)
# B^perp -> B: row block c -> c, column block b -> b + 1, inner maps f, g
F = [c * 20 + f[y] for c in range(5) for y in range(20)]
G = [((b + 1) % 5) * 20 + g[x] for b in range(5) for x in range(20)]
require(is_iso(dual(B100), B100, F, G), 'B(Q20)^perp ~ B(Q20)')
print('3. Q20 self-dual, delta = delta^perp = 4, order 20 < 24; B(Q20) self-dual (order 100) OK')

# 4. n = 3 needs order >= 6: no family of <= 5 distinct subsets of [5] that is intersecting with tau >= 3
subs = list(range(1, 32))
pairs = [(1 << i) | (1 << j) for i, j in itertools.combinations(range(5), 2)]
bad = 0
for k in range(1, 6):
    for F3 in itertools.combinations(subs, k):
        if all(a & b for a in F3 for b in F3) and all(any(not (R & Y) for R in F3) for Y in pairs) \
                and all(any(not (R & (1 << i)) for R in F3) for i in range(5)):
            bad += 1
require(bad == 0, 'n = 3 lower bound')
print('4. n = 3: no relation of order <= 5 with delta = delta^perp = 3 OK')
print('ALL CHECKS PASSED')
