"""Finite checks for the disproof of Berikkyzy-Miller-Sprangel-Walker-Warnberg Conjecture 5.1
(EJGTA 14(2) (2026) 273-290): for k >= 4, T = K_{1,k} is k-peripheral, G = K_2, and
aw(T box G, k) > k.  Stdlib only.  Run: python -O -W error verify.py

Definitions (paper, Sec. 1): a k-AP is a set {v1..vk} of distinct vertices admitting an
ordering with d(v_i, v_{i+1}) = d for all i (d >= 1).  aw(H, k) = least r such that every
exact (surjective) r-colouring of V(H) contains a rainbow k-AP.
"""
from collections import deque
from itertools import permutations


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def product(T, G):
    V = [(x, y) for x in T for y in G]
    adj = {v: [] for v in V}
    for (x, y) in V:
        adj[(x, y)] += [(x2, y) for x2 in T[x]] + [(x, y2) for y2 in G[y]]
    return V, adj


def bfs_dist(V, adj):
    D = {}
    for s in V:
        d = {s: 0}
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if w not in d:
                    d[w] = d[u] + 1
                    q.append(w)
        check(len(d) == len(V), "graph disconnected")
        D[s] = d
    return D


def star(k):
    T = {0: list(range(1, k + 1))}
    for i in range(1, k + 1):
        T[i] = [0]
    return T


K2 = {0: [1], 1: [0]}


def rainbow_ap(V, D, col, k, strict=False):
    """Return a rainbow k-AP (ordered) or None.  strict=True additionally demands
    d(v_i, v_j) = |i-j| d (a genuine AP); every strict AP is a consecutive AP."""
    diam = max(max(D[v].values()) for v in V)
    for d in range(1, diam + 1):
        nbr = {v: [w for w in V if D[v][w] == d] for v in V}

        def dfs(path, used):
            if len(path) == k:
                return path
            for w in nbr[path[-1]]:
                if col[w] in used:
                    continue
                if strict and any(D[p][w] != (len(path) - t) * d for t, p in enumerate(path)):
                    continue
                r = dfs(path + [w], used | {col[w]})
                if r:
                    return r
            return None

        for v in V:
            r = dfs([v], {col[v]})
            if r:
                return r
    return None


def rainbow_ap_bruteforce(V, D, col, k):
    for P in permutations(V, k):
        if len({col[v] for v in P}) == k:
            d = D[P[0]][P[1]]
            if d >= 1 and all(D[P[i]][P[i + 1]] == d for i in range(k - 1)):
                return P
    return None


def colouring_P(k):
    """A = {(0,1),(1,0),(2,0)} -> 1; B = {(0,0)} + {(j,1)} -> 2; (i,0), 3<=i<=k -> i."""
    col = {(0, 1): 1, (1, 0): 1, (2, 0): 1, (0, 0): 2}
    for j in range(1, k + 1):
        col[(j, 1)] = 2
    for i in range(3, k + 1):
        col[(i, 0)] = i
    return col


def canon_colourings(n, r):
    c = [0] * n

    def rec(i, m):
        if n - i < r - m:
            return
        if i == n:
            yield c[:]
            return
        for x in range(min(m + 1, r)):
            c[i] = x
            yield from rec(i + 1, max(m, x + 1))

    yield from rec(0, 0)


def main():
    # Sanity 1: paper's Example 1.2 (P3 box C6, v11 red, v34 blue, rest white) is rainbow-free.
    P3 = {0: [1], 1: [0, 2], 2: [1]}
    C6 = {i: [(i - 1) % 6, (i + 1) % 6] for i in range(6)}
    V, adj = product(P3, C6)
    D = bfs_dist(V, adj)
    col = {v: 0 for v in V}
    col[(0, 0)] = 1
    col[(2, 3)] = 2
    check(rainbow_ap(V, D, col, 3) is None, "Example 1.2 should be rainbow-free")
    # Sanity 2: paper's Thm 3.6 at k=3: aw(K_{1,3} box K2, 3) = 3 (every exact 3-colouring).
    V, adj = product(star(3), K2)
    D = bfs_dist(V, adj)
    cnt = 0
    for c in canon_colourings(len(V), 3):
        cnt += 1
        check(rainbow_ap(V, D, dict(zip(V, c)), 3) is not None, "Thm 3.6 sanity")
    check(cnt == 966, "S(8,3)=966")
    print("sanity: Example 1.2 and Thm 3.6 (K_{1,3} box K2) reproduced")

    for k in range(4, 9):  # general k is the proof; larger k only adds runtime
        T = star(k)
        V, adj = product(T, K2)
        D = bfs_dist(V, adj)
        # K_{1,k} is k-peripheral: k leaves pairwise at distance diam(T) = 2.
        VT, adjT = list(T), T
        DT = bfs_dist(VT, adjT)
        diamT = max(max(DT[v].values()) for v in VT)
        check(diamT == 2 and all(DT[i][j] == 2 for i in range(1, k + 1)
                                 for j in range(1, k + 1) if i != j), "k-peripheral")
        col = colouring_P(k)
        check(set(col) == set(V) and set(col.values()) == set(range(1, k + 1)), "exact k-colouring")
        check(rainbow_ap(V, D, col, k) is None, "rainbow k-AP found for k=%d" % k)
        check(rainbow_ap(V, D, col, k, strict=True) is None, "genuine rainbow AP for k=%d" % k)
        # Proof's two distance facts.
        S = [(i, 0) for i in range(3, k + 1)]
        A = [v for v in V if col[v] == 1]
        B = [v for v in V if col[v] == 2]
        for a in A:
            check(all(D[x][y] == 2 for x in S + [a] for y in S + [a] if x != y), "S+a pairwise 2")
            for b in B:
                check(all(D[b][x] != 2 for x in S + [a]), "b has no Q-vertex at distance 2")
        if k <= 5:
            check(rainbow_ap_bruteforce(V, D, col, k) is None, "brute force k=%d" % k)
        print("k=%2d: K_{1,%d} box K2 (%d vertices): exact %d-colouring, no rainbow %d-AP"
              % (k, k, len(V), k, k))

    # Exact value aw(K_{1,4} box K2, 4) = 5: every exact 5-colouring has a rainbow 4-AP.
    V, adj = product(star(4), K2)
    D = bfs_dist(V, adj)
    cnt = 0
    for c in canon_colourings(len(V), 5):
        cnt += 1
        check(rainbow_ap(V, D, dict(zip(V, c)), 4) is not None, "aw=5 check")
    check(cnt == 42525, "S(10,5)=42525")
    print("aw(K_{1,4} box K2, 4) = 5 (42525 exact 5-colourings up to renaming)")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
