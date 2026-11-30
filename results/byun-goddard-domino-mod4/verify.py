r"""Checks for the Byun-Goddard one-hole domino result (BICA 107 (2026) 32-43, arXiv:2502.05918).

Run: python -O -W error verify.py

Coordinates are 1-indexed (row, column). "White" is the majority colour, (row + col) even;
an even white cell has both coordinates even, an odd white cell both odd.
a(r, c; h) is the number of domino tilings of the r x c board with the cell h removed.

Checked:
  1. Theorem B on every even white hole of a quadrant for 3 <= r <= 11, r <= c <= 23 - r, plus
     larger r = c = 3 (mod 4) boards; Theorem A (a/2 = PM(m x n board minus (i, j)) mod 2) and
     a = 2 det(4I - A) (mod 4) on the same boards.
  2. The Temperley split used in the proof, on small boards: a = sum_D N_e(D) N_o(B \ D); N_o is
     always even; N_e(D) odd implies N_o(B \ D) = 2; sum_D N_e(D) = Q (mod 2) (Cauchy-Binet).
  3. Odd white holes: PM = tau(P_p x P_q) (mod 2).
  4. tau(P_p x P_q) odd <=> gcd(p, q) = 1 for p, q <= 25 (F_2 rank), the zigzag-fold even cut for
     gcd > 1, and exact tau for p, q <= 5.
"""
from itertools import combinations
from math import gcd
from fractions import Fraction


def require(cond, *info):
    # explicit check: plain assert is stripped under python -O
    if not cond:
        raise SystemExit(f"FAIL {info}")


def pm(R, C, missing=frozenset()):
    """Perfect matchings of the R x C grid graph minus the cells in `missing` (profile DP)."""
    if C > R:
        return pm(C, R, frozenset((c, r) for r, c in missing))
    dp = {0: 1}
    for r in range(1, R + 1):
        for c in range(1, C + 1):
            bit, nxt = 1 << (c - 1), 1 << c
            nd = {}
            for m, v in dp.items():
                if (r, c) in missing or m & bit:
                    if (r, c) in missing and m & bit:
                        continue
                    key = m & ~bit
                    nd[key] = nd.get(key, 0) + v
                    continue
                if r < R and (r + 1, c) not in missing:
                    nd[m | bit] = nd.get(m | bit, 0) + v
                if c < C and (r, c + 1) not in missing and not m & nxt:
                    nd[m | nxt] = nd.get(m | nxt, 0) + v
            dp = nd
    return dp.get(0, 0)


def det(M):
    """Exact determinant by Fraction elimination."""
    M = [[Fraction(x) for x in row] for row in M]
    n, d = len(M), Fraction(1)
    for i in range(n):
        piv = next((k for k in range(i, n) if M[k][i]), None)
        if piv is None:
            return 0
        if piv != i:
            M[i], M[piv], d = M[piv], M[i], -d
        d *= M[i][i]
        for k in range(i + 1, n):
            f = M[k][i] / M[i][i]
            if f:
                M[k] = [a - f * b for a, b in zip(M[k], M[i])]
    return int(d)


def dirichlet_minus(m, n, h):
    """det(4I - A) on the m x n grid with the vertex h deleted."""
    V = [(i, j) for i in range(1, m + 1) for j in range(1, n + 1) if (i, j) != h]
    idx = {v: k for k, v in enumerate(V)}
    M = [[0] * len(V) for _ in V]
    for (i, j), k in idx.items():
        M[k][k] = 4
        for w in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
            if w in idx:
                M[k][idx[w]] = -1
    return det(M) if V else 1


def predicted_2mod4(r, c, h):
    i, j = h[0] // 2, h[1] // 2
    return r % 4 == 3 and c % 4 == 3 and i % 2 == 1 and j % 2 == 1 and gcd(r + 1, c + 1) == 4


def f2_rank(rows):
    rank, rows = 0, list(rows)
    while rows:
        piv = rows.pop()
        if piv:
            rank += 1
            low = piv & -piv
            rows = [x ^ piv if x & low else x for x in rows]
    return rank


def tree_parity(p, q):
    """tau(P_p x P_q) mod 2: tau is odd iff the Laplacian has F_2-rank |V| - 1."""
    V = [(i, j) for i in range(p) for j in range(q)]
    idx = {v: k for k, v in enumerate(V)}
    rows = []
    for (i, j) in V:
        nb = [w for w in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)) if w in idx]
        x = (len(nb) % 2) << idx[(i, j)]
        for w in nb:
            x ^= 1 << idx[w]
        rows.append(x)
    return int(f2_rank(rows) == len(V) - 1)


def tau(p, q):
    V = [(i, j) for i in range(p) for j in range(q)]
    idx = {v: k for k, v in enumerate(V)}
    L = [[0] * len(V) for _ in V]
    for (i, j), k in idx.items():
        for w in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
            if w in idx:
                L[k][k] += 1
                L[k][idx[w]] -= 1
    return det([row[1:] for row in L[1:]]) if len(V) > 1 else 1


def fold_cut_is_even(p, q, d):
    """x(i, j) = [phi(i) = phi(j)], phi the zigzag fold onto {0..d-1}: a nonconstant even cut."""
    def phi(i):
        t = i % (2 * d)
        return t if t < d else 2 * d - 1 - t
    x = {(i, j): phi(i) == phi(j) for i in range(p) for j in range(q)}
    if len(set(x.values())) < 2:
        return False
    return all(sum(x[w] != x[v] for w in ((v[0] + 1, v[1]), (v[0] - 1, v[1]),
                                          (v[0], v[1] + 1), (v[0], v[1] - 1)) if w in x) % 2 == 0
               for v in x)


def nbrs(x):
    return ((x[0] + 1, x[1]), (x[0] - 1, x[1]), (x[0], x[1] + 1), (x[0], x[1] - 1))


def bij_count(X, D):
    """Number of bijections X -> D along grid adjacency (permanent by subset DP)."""
    X, D = list(X), list(D)
    if len(X) != len(D):
        return 0
    pos = {d: k for k, d in enumerate(D)}
    dp = {0: 1}
    for x in X:
        nd = {}
        cols = [pos[y] for y in nbrs(x) if y in pos]
        for m, v in dp.items():
            for k in cols:
                if not m >> k & 1:
                    nd[m | 1 << k] = nd.get(m | 1 << k, 0) + v
        dp = nd
    return dp.get((1 << len(D)) - 1, 0)


def temperley_split(r, c, h):
    """Checks the decomposition by D = blacks matched to even whites (even white hole h)."""
    cells = [(x, y) for x in range(1, r + 1) for y in range(1, c + 1)]
    Wo = [v for v in cells if v[0] % 2 == 1 and v[1] % 2 == 1]
    U = [v for v in cells if v[0] % 2 == 0 and v[1] % 2 == 0 and v != h]
    B = [v for v in cells if (v[0] + v[1]) % 2 == 1]
    total, sum_ne, n1 = 0, 0, 0
    for D in combinations(B, len(U)):
        ne = bij_count(U, D)
        if ne == 0:
            continue
        rest = [b for b in B if b not in D]
        no = bij_count(Wo, rest)
        require(no % 2 == 0, (r, c, h, D))
        if ne % 2 == 1:
            require(no == 2, (r, c, h, D, no))
            n1 += 1
        total += ne * no
        sum_ne += ne
    a = pm(r, c, frozenset([h]))
    require(total == a, (r, c, h, total, a))
    require(a % 4 == (2 * n1) % 4, (r, c, h))
    # combinatorial Cauchy-Binet mod 2: sum_D N_e(D) = Q, Q = per of the face matrix
    Q = 0
    common = {}
    for u in U:
        for v in U:
            common[(u, v)] = sum(1 for b in B if b in nbrs(u) and b in nbrs(v))
    idx = list(U)
    dp = {0: 1}
    for u in idx:
        nd = {}
        for m, val in dp.items():
            for k, v in enumerate(idx):
                if not m >> k & 1 and common[(u, v)]:
                    nd[m | 1 << k] = nd.get(m | 1 << k, 0) + val * common[(u, v)]
        dp = nd
    Q = dp.get((1 << len(idx)) - 1, 0)
    require((sum_ne - Q) % 2 == 0, (r, c, h, sum_ne, Q))


def main():
    require(pm(2, 2) == 2 and pm(4, 4) == 36 and pm(8, 8) == 12988816)
    require(tau(2, 2) == 4 and tau(3, 3) == 192)
    require(pm(3, 3, frozenset([(2, 2)])) == 2)

    # 1. Theorem B and Theorem A on all even white holes of a quadrant.
    cases = 0
    for r in range(3, 12, 2):
        for c in range(r, 24 - r, 2):
            m, n = (r - 1) // 2, (c - 1) // 2
            for i in range(1, m + 1):
                for j in range(1, n + 1):
                    if 2 * i > (r + 1) // 2 or 2 * j > (c + 1) // 2:
                        continue  # reflections of a quadrant give the same count
                    h = (2 * i, 2 * j)
                    a = pm(r, c, frozenset([h]))
                    require(a % 2 == 0)
                    if m * n <= 30:
                        require((a - 2 * dirichlet_minus(m, n, (i, j))) % 4 == 0, (r, c, h))
                    require((a // 2 - pm(m, n, frozenset([(i, j)]))) % 2 == 0, (r, c, h))
                    require((a % 4 == 2) == predicted_2mod4(r, c, h), (r, c, h, a))
                    cases += 1
    for r, c in ((3, 19), (3, 23), (7, 19), (11, 19), (7, 23), (15, 15)):
        for h in ((2, 2), (2, 4), (4, 2), (6, 6), (2, 6), (4, 4)):
            if h[0] < r and h[1] < c:
                a = pm(r, c, frozenset([h]))
                require((a % 4 == 2) == predicted_2mod4(r, c, h), (r, c, h, a))
                cases += 1
    require(pm(7, 11, frozenset([(2, 2)])) % 4 == 2 and pm(7, 11, frozenset([(2, 6)])) % 4 == 2)

    # 2. The Temperley split on small boards.
    splits = 0
    for r, c in ((3, 3), (3, 5), (3, 7), (5, 5)):
        for x in range(2, r, 2):
            for y in range(2, c, 2):
                temperley_split(r, c, (x, y))
                splits += 1

    # 3. Odd white hole: PM = tau (mod 2).
    for m in range(1, 12, 2):
        for n in range(m, 14, 2):
            t = tree_parity((m + 1) // 2, (n + 1) // 2)
            for i in range(1, m + 1, 2):
                for j in range(1, n + 1, 2):
                    require(pm(m, n, frozenset([(i, j)])) % 2 == t, (m, n, i, j))

    # 4. tau(P_p x P_q) odd <=> gcd(p, q) = 1; the fold construction for gcd > 1.
    for p in range(1, 26):
        for q in range(1, 26):
            require(tree_parity(p, q) == (gcd(p, q) == 1), (p, q))
            d = gcd(p, q)
            if d > 1:
                require(fold_cut_is_even(p, q, d), (p, q))
    for p in range(1, 6):
        for q in range(1, 6):
            require(tau(p, q) % 2 == tree_parity(p, q))

    print(f"{cases} even-white-hole cases, {splits} Temperley splits")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
