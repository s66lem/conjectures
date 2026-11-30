r"""Verifier for Burchett, Utilitas Math. 124 (2025) 53-81, Conjecture 5.1:
gamma_2(B_n) = 2n for every even n >= 2 (B_n = n x n bishop's graph).

Checks (stdlib only):
  1. For n = 2m even, a colour class of B_n is the line graph of the bipartite graph H_m
     (diagonals a in [-(m-1), m-1], antidiagonals b in [0, 2m-1], edge iff
     |a| <= b <= 2m-1-|a|), and (i, j) -> (i, n-1-j) is an automorphism swapping colours
     (n <= 12).
  2. 2-domination of L(H_m) <=> x_a + x_b >= 2 on every edge, x = deg_S (all subsets, m <= 3).
  3. The board squares M1, M2 used in the proof are matchings of H_m of size 2m-1 covering
     every diagonal and missing exactly the antidiagonal 4m-2 (M1) or 0 (M2) (n <= 40).
  4. The two border columns (2n squares) 2-dominate B_n (n <= 40).
  5. Exhaustive: no 2-dominating set of size n-1 in a colour class of B_n (n = 2, 4, 6),
     and gamma_2(B_4) = 8.
Run: python -O -W error verify.py
"""
import itertools
import sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def bishop_adj(n):
    sq = [(i, j) for i in range(n) for j in range(n)]
    return {p: {q for q in sq if q != p and (p[0] - p[1] == q[0] - q[1] or p[0] + p[1] == q[0] + q[1])}
            for p in sq}


def is_k_dom(adj, S, k, universe):
    return all(v in S or len(adj[v] & S) >= k for v in universe)


def H_edges(m):
    return {(a, b) for a in range(-(m - 1), m) for b in range(2 * m) if abs(a) <= b <= 2 * m - 1 - abs(a)}


def to_H(p):
    return ((p[0] - p[1]) // 2, (p[0] + p[1]) // 2)


def check_reduction(n):
    m = n // 2
    adj = bishop_adj(n)
    col0 = [(i, j) for i in range(n) for j in range(n) if (i + j) % 2 == 0]
    phi = {p: to_H(p) for p in col0}
    require(len(set(phi.values())) == len(col0) and set(phi.values()) == H_edges(m), f"colour class = E(H_m), n={n}")
    for p in col0:
        for q in col0:
            if p != q:
                share = phi[p][0] == phi[q][0] or phi[p][1] == phi[q][1]
                require((q in adj[p]) == share, f"line-graph adjacency n={n}")
    for p in adj:
        for q in adj[p]:
            require((q[0] + q[1]) % 2 == (p[0] + p[1]) % 2, "adjacent squares share colour")
    refl = lambda s: (s[0], n - 1 - s[1])
    for p in adj:
        require((p[0] + p[1] + refl(p)[0] + refl(p)[1]) % 2 == 1, "reflection swaps colours")
        for q in adj:
            require((q in adj[p]) == (refl(q) in adj[refl(p)]), "reflection is an automorphism")


def check_x_criterion(m):
    E = sorted(H_edges(m))
    lineadj = {e: {f for f in E if f != e and (f[0] == e[0] or f[1] == e[1])} for e in E}
    for r in range(len(E) + 1):
        for S in itertools.combinations(E, r):
            S = set(S)
            dom = all(e in S or len(lineadj[e] & S) >= 2 for e in E)
            xa = {a: sum(1 for f in S if f[0] == a) for a in range(-(m - 1), m)}
            xb = {b: sum(1 for f in S if f[1] == b) for b in range(2 * m)}
            require(dom == all(xa[a] + xb[b] >= 2 for (a, b) in E), f"x-criterion m={m}")


def check_matchings(n):
    m = n // 2
    k = m - 1
    # Board squares exactly as in the Lean proof (t = 0..k-1 encodes the pair index t+1).
    M1 = [(0, 0)] + [(2 * t + 2, 0) for t in range(k)] + [(2 * k - 1 - 2 * t, 2 * k + 1) for t in range(k)]
    M2 = [(2 * k + 1, 2 * k + 1)] + [(2 * k + 1, 2 * k - 1 - 2 * t) for t in range(k)] + [(0, 2 * t + 2) for t in range(k)]
    E = H_edges(m)
    for M, missed in ((M1, 2 * m - 1), (M2, 0)):
        H = [to_H(p) for p in M]
        require(all((i + j) % 2 == 0 and 0 <= i < n and 0 <= j < n for i, j in M), "colour-0 board squares")
        require(all(e in E for e in H) and len(H) == 2 * m - 1, f"matching edges, n={n}")
        require(len({a for a, _ in H}) == 2 * m - 1, "covers all diagonals")
        bs = {b for _, b in H}
        require(len(bs) == 2 * m - 1 and set(range(2 * m)) - bs == {missed}, "misses one outer antidiagonal")


def upper_set(n):
    return {(i, j) for i in range(n) for j in (0, n - 1)}


def main():
    for n in range(2, 13, 2):
        check_reduction(n)
    for m in (1, 2, 3):
        check_x_criterion(m)
    for n in range(2, 41, 2):
        check_matchings(n)
        S = upper_set(n)
        require(len(S) == 2 * n, f"|S| = 2n, n={n}")
        for v in itertools.product(range(n), repeat=2):
            nb = sum(1 for q in S if q != v and (q[0] - q[1] == v[0] - v[1] or q[0] + q[1] == v[0] + v[1]))
            require(v in S or nb >= 2, f"border columns 2-dominate B_{n}")
    for n in (2, 4, 6):
        adj = bishop_adj(n)
        col0 = [(i, j) for i in range(n) for j in range(n) if (i + j) % 2 == 0]
        for S in itertools.combinations(col0, n - 1):
            require(not is_k_dom(adj, set(S), 2, col0), f"colour class of B_{n} needs >= n")
    adj = bishop_adj(4)
    for S in itertools.combinations(sorted(adj), 7):
        require(not is_k_dom(adj, set(S), 2, adj.keys()), "gamma_2(B_4) > 7")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
