r"""Finite check of Curtis-Flagg-Hogben, AJC 96(2) (2026), Question 3.47.

Claim: for every forest T, z-ir(T) = Z-(T) = upper Z-(T) = Z-IR(T) = null(A(T)) = n - 2 nu(T).

All four parameters are computed by brute force from the definitions in the paper
(skew forts, private forts, skew forcing via the colour change rule), independently of the
proof. The script also checks the key identity of the proof, cl(Y) = Lin(Y) on forests, and
that it fails on the triangle. Checks use require() so that `python -O` still verifies.

Usage: python -O -W error verify.py
"""
import random
from fractions import Fraction
from itertools import combinations


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def adj_of(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def popc(x):
    return bin(x).count("1")


def skew_closure(Y, n, adj):
    # skew colour change rule: a vertex with exactly one white neighbour w turns w blue
    full = (1 << n) - 1
    B = Y
    while True:
        W = full & ~B
        new = 0
        for z in range(n):
            x = adj[z] & W
            if x and x & (x - 1) == 0:
                new |= x
        if not new:
            return B
        B |= new


def skew_forts(n, adj):
    # nonempty F such that no vertex (inside or outside F) has exactly one neighbour in F
    return [F for F in range(1, 1 << n) if all(popc(adj[v] & F) != 1 for v in range(n))]


def params(n, adj):
    """(z-ir, Z-, upper Z-, Z-IR) from the definitions."""
    forts = skew_forts(n, adj)
    full = (1 << n) - 1

    def ir(S):
        return all(any(F & S == 1 << u for F in forts) for u in range(n) if S >> u & 1)

    irs = {S for S in range(1 << n) if ir(S)}
    maximal = [S for S in irs if all(S | 1 << v not in irs for v in range(n) if not S >> v & 1)]
    forcing = {S for S in range(1 << n) if skew_closure(S, n, adj) == full}
    minimal = [S for S in forcing if all(S & ~(1 << u) not in forcing for u in range(n) if S >> u & 1)]
    return (min(map(popc, maximal)), min(map(popc, forcing)),
            max(map(popc, minimal)), max(map(popc, maximal)))


def rank(rows, n):
    m = [list(map(Fraction, r)) for r in rows]
    rk = 0
    for c in range(n):
        p = next((i for i in range(rk, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[rk], m[p] = m[p], m[rk]
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c] / m[rk][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[rk])]
        rk += 1
    return rk


def matrix_rows(n, adj):
    return [[1 if adj[a] >> b & 1 else 0 for b in range(n)] for a in range(n)]


def unit(n, v):
    return [1 if i == v else 0 for i in range(n)]


def lin(Y, n, adj):
    # w in Lin(Y) iff every x with Ax = 0 and x|Y = 0 has x_w = 0,
    # iff e_w lies in the row space of A stacked with the unit rows of Y
    base = matrix_rows(n, adj) + [unit(n, y) for y in range(n) if Y >> y & 1]
    r = rank(base, n)
    return sum(1 << w for w in range(n) if rank(base + [unit(n, w)], n) == r)


def matching_number(n, edges):
    for k in range(n // 2, 0, -1):
        for sub in combinations(edges, k):
            if len({v for e in sub for v in e}) == 2 * k:
                return k
    return 0


def is_forest(n, edges):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for a, b in edges:
        ra, rb = find(a), find(b)
        if ra == rb:
            return False
        parent[ra] = rb
    return True


def check_forest(n, edges, rng):
    adj = adj_of(n, edges)
    p = params(n, adj)
    k = n - rank(matrix_rows(n, adj), n)
    require(len(set(p)) == 1 and p[0] == k, f"n={n} edges={edges} params={p} nullity={k}")
    require(k == n - 2 * matching_number(n, edges), f"nullity != n - 2nu for {edges}")
    for _ in range(12):
        Y = rng.randrange(1 << n)
        require(skew_closure(Y, n, adj) == lin(Y, n, adj), f"cl != Lin n={n} {edges} Y={Y}")


def calibrations():
    # Paper, before Remark 3.40: an isolated vertex is a skew fort, so all four
    # parameters of the empty graph on n vertices equal n.
    require(params(4, adj_of(4, [])) == (4, 4, 4, 4), "empty graph calibration")
    # Paper, Remark 3.41: z-ir(K_{n1,...,nt}) = n - 2; here K_{2,3}.
    k23 = [(a, b) for a in range(2) for b in range(2, 5)]
    require(params(5, adj_of(5, k23))[0] == 3, "K_{2,3} calibration")
    # Paper, Theorem 3.42: Z-(G) = Z-IR(G) = n - 2 for H join K2; H = P3, n = 5.
    g = [(0, 1), (1, 2), (3, 4)] + [(h, x) for h in range(3) for x in (3, 4)]
    pp = params(5, adj_of(5, g))
    require(pp[1] == 3 and pp[3] == 3, f"Theorem 3.42 calibration {pp}")
    # P5: the unique skew fort is {v1, v3, v5}, so every parameter is 1.
    require(params(5, adj_of(5, [(i, i + 1) for i in range(4)])) == (1, 1, 1, 1), "P5")
    # Triangle: V is a skew fort, cl(empty) = empty, but ker A = 0 so Lin(empty) = V.
    tri = adj_of(3, [(0, 1), (1, 2), (0, 2)])
    require(skew_closure(0, 3, tri) == 0 and lin(0, 3, tri) == 7, "triangle cl != Lin")


def main():
    rng = random.Random(20261128)
    calibrations()
    count = 0
    for n in range(1, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            if len(edges) < n and is_forest(n, edges):
                check_forest(n, edges, rng)
                count += 1
    for _ in range(150):
        n = rng.randrange(7, 11)
        perm = list(range(n))
        rng.shuffle(perm)
        edges = [(perm[i], perm[rng.randrange(i)]) for i in range(1, n)]
        edges = [e for e in edges if rng.random() > 0.15]
        check_forest(n, edges, rng)
        count += 1
    print(f"{count} forests: z-ir = Z- = upper Z- = Z-IR = nullity = n - 2nu; cl = Lin")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
