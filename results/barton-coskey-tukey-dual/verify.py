r"""Barton-Coskey-Ellis (ADAM 9 (2026) #P3.08), Question 5.1: counterexamples and the threshold delta(A^perp) <= 2.

Relation A given by 0/1 matrix M (rows A-, cols A+; M[r][c] = 1 iff r A c).
delta(A): min #cols such that every row has a 1 in one of them.
delta(A^perp): min #rows such that every col has a 0 in one of them.
Morphism A -> A^perp: f, g : A+ -> A- with  M[f(b)][a] = 1  =>  M[g(a)][b] = 0  for all a, b.
Run: python -O -W error verify.py
"""
import itertools, random


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def delta(M):
    n, m = len(M), len(M[0])
    for k in range(1, m + 1):
        for cs in itertools.combinations(range(m), k):
            if all(any(M[r][c] for c in cs) for r in range(n)):
                return k
    return None


def delta_perp(M):
    n, m = len(M), len(M[0])
    for k in range(1, n + 1):
        for rs in itertools.combinations(range(n), k):
            if all(any(M[r][c] == 0 for r in rs) for c in range(m)):
                return k
    return None


def is_morphism(M, f, g):
    m = len(M[0])
    return all(not (M[f[b]][a] and M[g[a]][b]) for a in range(m) for b in range(m))


def morphism_exists(M):
    """Exact search: exists f such that every S_a = {b : M[f(b)][a]=1} lies in a zero set."""
    n, m = len(M), len(M[0])
    Z = [sum(1 << c for c in range(m) if not M[r][c]) for r in range(n)]
    good = [any(s & ~z == 0 for z in Z) for s in range(1 << m)]
    S = [0] * m

    def dfs(b):
        if b == m:
            return True
        for r in range(n):
            ch = [a for a in range(m) if M[r][a]]
            if all(good[S[a] | (1 << b)] for a in ch):
                for a in ch:
                    S[a] |= 1 << b
                if dfs(b + 1):
                    return True
                for a in ch:
                    S[a] &= ~(1 << b)
        return False
    return dfs(0)


def counting_obstruction(M):
    """Lemma: if every row has more than m/2 ones, there is no morphism A -> A^perp."""
    m = len(M[0])
    return all(2 * sum(row) > m for row in M)


# 1. co-Fano relation: rows = lines, cols = points of PG(2,2), line A point iff point NOT on line.
LINES = [frozenset({i % 7, (i + 1) % 7, (i + 3) % 7}) for i in range(7)]
require(all(len(L & K) == 1 for L, K in itertools.combinations(LINES, 2)), 'Fano lines meet in one point')
COFANO = [[0 if p in L else 1 for p in range(7)] for L in LINES]
require(delta(COFANO) == 3, 'delta(coFano) = 3')
require(delta_perp(COFANO) == 3, 'delta(coFano^perp) = 3')
require(counting_obstruction(COFANO), 'coFano rows have 4 > 7/2 ones')
require(not morphism_exists(COFANO), 'no morphism coFano -> coFano^perp (exact search)')
# sanity: Fano incidence itself (delta = delta_perp = 3) does admit a morphism
FANO = [[1 - x for x in row] for row in COFANO]
require(delta(FANO) == 3 and delta_perp(FANO) == 3 and morphism_exists(FANO), 'Fano admits a morphism')

# 2. Family A_k: cols [m], m = (k-1)^2 + 1, rows = all (k-1)-subsets Z (zero sets).
for k in (3, 4):
    m = (k - 1) ** 2 + 1
    A = [[0 if c in Z else 1 for c in range(m)] for Z in itertools.combinations(range(m), k - 1)]
    require(delta(A) == k, 'delta(A_%d) = %d' % (k, k))
    require(delta_perp(A) == k, 'delta(A_%d^perp) = %d' % (k, k))
    require(counting_obstruction(A), 'A_%d rows have > m/2 ones' % k)
    if k == 3:
        require(not morphism_exists(A), 'no morphism A_3 -> A_3^perp (exact search)')

# 3. Counting lemma vs exact search on random relations (lemma must never claim a false obstruction).
rng = random.Random(197)
for _ in range(1500):
    n, m = rng.randint(1, 6), rng.randint(1, 6)
    M = [[rng.randint(0, 1) for _ in range(m)] for _ in range(n)]
    if counting_obstruction(M):
        require(not morphism_exists(M), 'counting lemma sound')

# 4. Positive result: delta(A^perp) <= 2 always gives an explicit morphism A -> A^perp.
for _ in range(3000):
    n, m = rng.randint(1, 7), rng.randint(1, 7)
    M = [[rng.randint(0, 1) for _ in range(m)] for _ in range(n)]
    dp = delta_perp(M)
    if dp is None or dp > 2:
        continue
    rs = next(rs for rs in itertools.combinations(range(n), dp)
              if all(any(M[r][c] == 0 for r in rs) for c in range(m)))
    r1, r2 = rs[0], rs[-1]
    f = [r1 if M[r1][c] == 0 else r2 for c in range(m)]  # f(b): a row of Y unrelated to b
    g = [r2 if f[c] == r1 else r1 for c in range(m)]      # g(a): the row of Y other than f(a)
    require(is_morphism(M, f, g), 'explicit morphism when delta(A^perp) <= 2')

# 5. A 6x7 counterexample of order 7 that the counting lemma does not cover.
E = [[int(x) for x in s] for s in ('1011010', '0000111', '1100100', '1110011', '0101001', '0011100')]
require(delta(E) == 3 and delta_perp(E) == 3, 'E: delta = delta_perp = 3')
require(not counting_obstruction(E) and not morphism_exists(E), 'E: no morphism, not by counting')

print('ALL CHECKS PASSED')
