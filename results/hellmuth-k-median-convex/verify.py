r"""Verifier for Hellmuth--Thekkumpadan Puthiyaveedu, AMC 25 (2025) #P3.06, Problem 3.

Theorem. Let G be a finite connected graph with a medico vertex mu and let S be a nonempty convex
vertex set (H = G[S]). Let v be a vertex of S closest to mu. Then
  (gate)   v lies in I(mu, w) for every w in S, and
  (medico) v is a medico vertex of H, i.e. |I_H(v, x, y)| = 1 for all x, y in S.
Hence every convex subgraph of a k-median graph is a 1-median graph.

Checks (stdlib only):
  1. exhaustive over all labelled graphs on n <= 6 vertices;
  2. random connected graphs and random bipartite graphs on 7..10 vertices;
  3. the named examples K_{2,3} and Q_3^- (k-median, not median);
  4. for every convex S: distances and intervals in G[S] agree with those in G;
  5. on connected graphs, Definition 3.1 (distinct v, w different from mu) agrees with
     the all-pairs condition used in the proof.
"""
import random
from itertools import combinations


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def bfs_all(n, adj, allowed):
    D = {}
    for s in allowed:
        d = {s: 0}
        fr = [s]
        while fr:
            nf = []
            for u in fr:
                for w in adj[u]:
                    if w in allowed and w not in d:
                        d[w] = d[u] + 1
                        nf.append(w)
            fr = nf
        D[s] = d
    return D


def intervals(D, verts):
    return {(x, y): frozenset(z for z in verts if D[x][z] + D[z][y] == D[x][y]) for x in verts for y in verts}


def is_medico(I, verts, mu):
    return all(len(I[mu, v] & I[mu, w] & I[v, w]) == 1 for v in verts for w in verts)


def is_medico_def31(I, verts, mu):
    """Definition 3.1 literally: only distinct v, w different from mu."""
    return all(len(I[mu, v] & I[mu, w] & I[v, w]) == 1
               for v in verts for w in verts if v != mu and w != mu and v != w)


def convex_sets(n, I):
    def close(S):
        while True:
            T = set(S)
            for a, b in combinations(sorted(S), 2):
                T |= I[a, b]
            if T == S:
                return frozenset(S)
            S = T
    seen = set()
    stack = [close({v}) for v in range(n)]
    seen.update(stack)
    while stack:
        S = stack.pop()
        for v in range(n):
            if v not in S:
                T = close(set(S) | {v})
                if T not in seen:
                    seen.add(T)
                    stack.append(T)
    return seen


stats = {"graphs": 0, "one_median": 0, "nonmedian_kmed": 0, "convex_checks": 0}


def check_graph(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    allv = frozenset(range(n))
    D = bfs_all(n, adj, allv)
    if any(len(D[s]) < n for s in range(n)):
        return  # disconnected graphs have no medico vertex
    stats["graphs"] += 1
    I = intervals(D, range(n))
    med = [mu for mu in range(n) if is_medico(I, range(n), mu)]
    require(med == [mu for mu in range(n) if is_medico_def31(I, range(n), mu)],
            "Definition 3.1 and the all-pairs medico condition differ")
    if not med:
        return
    stats["one_median"] += 1
    if len(med) < n:
        stats["nonmedian_kmed"] += 1
    for S in convex_sets(n, I):
        DH = bfs_all(n, adj, S)
        for x in S:
            for y in S:
                require(DH[x].get(y) == D[x][y], "convex set not isometric")
        IH = intervals(DH, S)
        for x in S:
            for y in S:
                require(IH[x, y] == I[x, y], "interval in G[S] differs from G")
        for mu in med:
            dmin = min(D[mu][s] for s in S)
            closest = [s for s in S if D[mu][s] == dmin]
            require(len(closest) == 1, "closest vertex not unique (gate is unique)")
            v = closest[0]
            require(all(v in I[mu, w] for w in S), "gate property fails")
            require(is_medico(IH, S, v), "closest vertex is not medico in G[S]")
            stats["convex_checks"] += 1


# 1. exhaustive, all labelled graphs n <= 6
for n in range(1, 7):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        check_graph(n, [pairs[i] for i in range(len(pairs)) if mask >> i & 1])

# 2. random graphs
rng = random.Random(161)
for _ in range(1500):
    n = rng.randint(7, 10)
    if rng.random() < 0.5:
        side = [rng.random() < 0.5 for _ in range(n)]
        p = rng.uniform(0.2, 0.6)
        edges = [(a, b) for a, b in combinations(range(n), 2) if side[a] != side[b] and rng.random() < p]
    else:
        p = rng.uniform(0.15, 0.5)
        edges = [(a, b) for a, b in combinations(range(n), 2) if rng.random() < p]
    check_graph(n, edges)

# 3. named examples: K_{2,3} and Q_3 minus a vertex
K23 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
Q3 = [(a, b) for a in range(8) for b in range(a + 1, 8) if bin(a ^ b).count("1") == 1]
Q3m = [(a - 1, b - 1) for a, b in Q3 if a and b]
for n, E, expect in ((5, K23, 2), (7, Q3m, 4)):
    adj = [set() for _ in range(n)]
    for a, b in E:
        adj[a].add(b)
        adj[b].add(a)
    D = bfs_all(n, adj, frozenset(range(n)))
    I = intervals(D, range(n))
    k = sum(is_medico(I, range(n), mu) for mu in range(n))
    require(k == expect, "unexpected medico count %d" % k)
    check_graph(n, E)

require(stats["nonmedian_kmed"] > 100 and stats["convex_checks"] > 10000, "coverage too small")
print("ALL CHECKS PASSED", stats)
