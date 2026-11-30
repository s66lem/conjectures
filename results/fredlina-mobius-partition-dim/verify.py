r"""Verifier for the partition dimension of Mobius ladders and burger graphs.

Source: K. Q. Fredlina, P. E. Putri, E. T. Baskoro, EJGTA 14(2) (2026) 455-469, Problem 1.

Checks (stdlib only):
  1. d(i,j) = min(c, m+1-c) on M_{2m} against BFS (4 <= n <= 80), c the cyclic distance;
  2. the closed-form representation tables used in the Lean proof (Patterns A and A2) against
     BFS and their injectivity within each class, 6 <= m <= 300;
  3. Patterns A / A2 resolve M_n for every even 12 <= n <= 1600, and the n = 10 witness;
  4. exhaustive: M_4, M_6, M_8 have no resolving 3-partition; explicit resolving 4-partitions;
  5. B(4,1): sigma_min = (1 2) gives p = 4, sigma_full = (1 2)(3 4) gives p = 3 (exhaustive),
     the distance tables used in the Lean file, and B(5,1) where the values swap.
Run: python -O -W error verify.py
"""
from collections import deque


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def bfs_from(adj, sources):
    d = [-1] * len(adj)
    q = deque()
    for s in sources:
        d[s] = 0
        q.append(s)
    while q:
        u = q.popleft()
        for v in adj[u]:
            if d[v] < 0:
                d[v] = d[u] + 1
                q.append(v)
    return d


def mobius(n):
    h = n // 2
    return [sorted({(i + 1) % n, (i - 1) % n, (i + h) % n}) for i in range(n)]


def burger(n, sigma):
    """v_i = i, u_i = n + i; edges v_i v_{i+1}, u_i u_{i+1}, v_i u_{sigma(i)} (0-indexed)."""
    adj = [set() for _ in range(2 * n)]
    for i in range(n):
        for a, b in ((i, (i + 1) % n), (n + i, n + (i + 1) % n), (i, n + sigma[i])):
            adj[a].add(b)
            adj[b].add(a)
    return [sorted(s) for s in adj]


def is_resolving(adj, lab, k):
    cls = [[v for v in range(len(adj)) if lab[v] == c] for c in range(k)]
    if any(not c for c in cls):
        return False
    ds = [bfs_from(adj, c) for c in cls]
    reps = [tuple(ds[c][v] for c in range(k)) for v in range(len(adj))]
    return len(set(reps)) == len(reps)


def has_resolving_k(adj, k):
    """Exhaustive over labelings with vertex 0 in class 0 and classes in first-occurrence order."""
    n = len(adj)
    D = [bfs_from(adj, [s]) for s in range(n)]
    lab = [0] * n

    def check():
        cls = [[v for v in range(n) if lab[v] == c] for c in range(k)]
        seen = set()
        for v in range(n):
            r = tuple(min(D[v][x] for x in c) for c in cls)
            if r in seen:
                return False
            seen.add(r)
        return True

    def rec(i, used):
        if i == n:
            return used == k and check()
        for c in range(min(used + 1, k)):
            lab[i] = c
            if rec(i + 1, max(used, c + 1)):
                return True
        return False

    return rec(1, 1)


def cyc(m, a, b):
    x = abs(a - b)
    return min(x, 2 * m - x)


def mdist(m, a, b):
    c = cyc(m, a, b)
    return min(c, m + 1 - c)


def pattern(m):
    return ([0, m], [1, 2]) if m % 2 == 0 else ([0, m - 1, m], [1, 2])


def labels(n, S2, S3):
    lab = [0] * n
    for x in S2:
        lab[x] = 1
    for x in S3:
        lab[x] = 2
    return lab


def closed_form(m, v):
    """(d(v,S2), d(v,S3)) for v in S1, as stated in regionA / regionO of the Lean file."""
    top = m - 1 if m % 2 == 0 else m - 2
    if 3 <= v <= top:
        a = min(v, m - v) if m % 2 == 0 else min(v, m - 1 - v)
        return a, min(v - 2, m + 2 - v)
    if v == m + 1:
        return 1, 1
    require(m + 2 <= v <= 2 * m - 1, "region cover m=%d v=%d" % (m, v))
    return min(v - m, 2 * m - v), min(v - m - 1, 2 * m + 1 - v)


def swaps(n, starts):
    s = list(range(n))
    for a in starts:
        s[a], s[a + 1] = a + 1, a
    return s


TBL_MIN = [[0, 1, 2, 1, 2, 1, 2, 2], [1, 0, 1, 2, 1, 2, 2, 2], [2, 1, 0, 1, 2, 2, 1, 2],
           [1, 2, 1, 0, 2, 2, 2, 1], [2, 1, 2, 2, 0, 1, 2, 1], [1, 2, 2, 2, 1, 0, 1, 2],
           [2, 2, 1, 2, 2, 1, 0, 1], [2, 2, 2, 1, 1, 2, 1, 0]]
TBL_FULL = [[0, 1, 2, 1, 2, 1, 2, 3], [1, 0, 1, 2, 1, 2, 3, 2], [2, 1, 0, 1, 2, 3, 2, 1],
            [1, 2, 1, 0, 3, 2, 1, 2], [2, 1, 2, 3, 0, 1, 2, 1], [1, 2, 3, 2, 1, 0, 1, 2],
            [2, 3, 2, 1, 2, 1, 0, 1], [3, 2, 1, 2, 1, 2, 1, 0]]


def main():
    # 1. distance formula
    for n in range(4, 81, 2):
        m = n // 2
        adj = mobius(n)
        for i in range(n):
            d = bfs_from(adj, [i])
            for j in range(n):
                require(d[j] == mdist(m, i, j), "distance formula n=%d" % n)
    print("[ok] distance formula d = min(c, m+1-c) on M_n, 4 <= n <= 80")

    # 2. closed-form tables and per-class injectivity
    for m in range(6, 301):
        n = 2 * m
        adj = mobius(n)
        S2, S3 = pattern(m)
        d2, d3 = bfs_from(adj, S2), bfs_from(adj, S3)
        S1 = [v for v in range(n) if v not in S2 and v not in S3]
        pairs = []
        for v in S1:
            cf = closed_form(m, v)
            require(cf == (d2[v], d3[v]), "closed form m=%d v=%d" % (m, v))
            pairs.append(cf)
        require(len(set(pairs)) == len(pairs), "S1 injective m=%d" % m)
        bs = [d3[x] for x in S2]
        require(bs == ([1, 2] if m % 2 == 0 else [1, 3, 2]), "S2 values m=%d" % m)
        require([d2[x] for x in S3] == [1, 2], "S3 values m=%d" % m)
    print("[ok] Pattern A / A2 closed forms and injectivity, 6 <= m <= 300")

    # 3. patterns resolve; n = 10 witness; no 2-partitions
    for n in range(12, 1601, 2):
        S2, S3 = pattern(n // 2)
        require(is_resolving(mobius(n), labels(n, S2, S3), 3), "pattern n=%d" % n)
    require(is_resolving(mobius(10), labels(10, [3, 7, 8], [4, 5, 9]), 3), "n=10 witness")
    for n in (4, 6, 8, 10, 12, 14):
        require(not has_resolving_k(mobius(n), 2), "no 2-partition M_%d" % n)
    print("[ok] p(M_n) = 3 for even 10 <= n <= 1600 (upper bound by patterns)")

    # 4. small Mobius ladders
    for n in (4, 6, 8):
        require(not has_resolving_k(mobius(n), 3), "M_%d has no resolving 3-partition" % n)
    require(is_resolving(mobius(4), [0, 1, 2, 3], 4), "M_4 4-partition")
    require(is_resolving(mobius(6), [0, 0, 1, 1, 2, 3], 4), "M_6 4-partition")
    require(is_resolving(mobius(8), [0, 0, 0, 1, 0, 0, 2, 3], 4), "M_8 4-partition")
    print("[ok] p(M_4) = p(M_6) = p(M_8) = 4")

    # 5. burger graphs
    smin4, sfull4 = swaps(4, [0]), swaps(4, [0, 2])
    for s in (smin4, sfull4):
        require(all(abs(s[i] - i) <= 1 for i in range(4)) and s[0] == 1, "admissible sigma")
    bmin, bfull = burger(4, smin4), burger(4, sfull4)
    require([bfs_from(bmin, [v]) for v in range(8)] == TBL_MIN, "table sigma_min")
    require([bfs_from(bfull, [v]) for v in range(8)] == TBL_FULL, "table sigma_full")
    require(all(len(a) == 3 for a in bmin + bfull), "B(4,1) cubic")
    require(not has_resolving_k(bmin, 3), "B(4,1) sigma_min: no 3-partition")
    require(is_resolving(bmin, [0, 0, 0, 0, 0, 1, 2, 3], 4), "B(4,1) sigma_min 4-partition")
    require(is_resolving(bfull, [0, 0, 0, 0, 0, 1, 1, 2], 3), "B(4,1) sigma_full 3-partition")
    require(not has_resolving_k(bfull, 2), "B(4,1) sigma_full: no 2-partition")
    require(has_resolving_k(burger(5, swaps(5, [0])), 3), "B(5,1) sigma_min: p = 3")
    require(not has_resolving_k(burger(5, swaps(5, [0, 2])), 3), "B(5,1) sigma_full: p = 4")
    print("[ok] B(4,1): p = 4 (sigma_min), 3 (sigma_full); B(5,1): 3 (sigma_min), 4 (sigma_full)")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
