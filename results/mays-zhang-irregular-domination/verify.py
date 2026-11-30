r"""Verification for Strike 207A: every connected graph of diameter >= 4 is an irregular domination graph
(Mays-Zhang, Discrete Math. Lett. 11 (2023) 31-37, Conjecture 4.1 = Contrib. Math. 6 (2022) Problem 5.2).

Construction (H connected, diam H >= 4, n = |V(H)|):
  pick v2, v0 with d_H(v2, v0) >= 4 and h ~ v2; W = V - N_H[h].
  G = H + vertex z adjacent to {h} u W + path h - y_1 - ... - y_{n-1}.
  labels: h -> 1, v0 -> 2, v2 -> 3, N_H(h) - {v2} -> 4..a+3, W - {v0} -> a+5..n+1 (a = deg h - 1).
Claim: S = V(H) is a minimal irregular dominating set of G and G[S] = H.

Checks: all connected graphs of diameter >= 4 on <= 6 vertices (exhaustive, labelled), named families,
a fixed pseudo-random sample up to 18 vertices, and every triple of the
diameter-3 sufficient condition on <= 5 vertices and on the prism C5 x K2. The checker recomputes everything from BFS
distances and the definitions; it does not reuse the proof.
Runs under `python -O -W error` (no assert)."""
import itertools
import random
from collections import deque


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def bfs(adj, s):
    d = {s: 0}
    q = deque([s])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in d:
                d[w] = d[u] + 1
                q.append(w)
    return d


def diameter(adj):
    best = 0
    for v in adj:
        d = bfs(adj, v)
        if len(d) != len(adj):
            return None
        best = max(best, max(d.values()))
    return best


def is_min_irr_dom(G, S, lab):
    """Definition check: distinct positive labels; every vertex of G dominated; each u in S has a private vertex."""
    if len(set(lab[v] for v in S)) != len(S) or min(lab[v] for v in S) < 1:
        return False
    D = {v: bfs(G, v) for v in S}
    if any(len(D[v]) != len(G) for v in S):
        return False
    priv = set()
    for w in G:
        dom = [v for v in S if D[v][w] == lab[v]]
        if not dom:
            return False
        if len(dom) == 1:
            priv.add(dom[0])
    return len(priv) == len(S)


def triples(H):
    """All (h, v2, v0) with h ~ v2, v0 not in N[h], and d(v2, x) >= 3 for x in N[v0] - N(h)."""
    D = {v: bfs(H, v) for v in H}
    for h in H:
        for v2 in H[h]:
            for v0 in H:
                if v0 == h or v0 in H[h]:
                    continue
                if all(D[v2][x] >= 3 for x in [v0] + H[v0] if x not in H[h]):
                    yield h, v2, v0


def construct(H, triple=None):
    S = list(H)
    if triple is None:
        D = {v: bfs(H, v) for v in S}
        v2, v0 = next((a, b) for a in S for b in S if D[a][b] >= 4)
        h = H[v2][0]
    else:
        h, v2, v0 = triple
    Nh = set(H[h])
    W = [v for v in S if v != h and v not in Nh]
    G = {u: list(w) for u, w in H.items()}
    z = ('z',)
    G[z] = [h] + W
    for v in G[z]:
        G[v].append(z)
    prev = h
    for j in range(1, len(S)):
        y = ('y', j)
        G[y] = [prev]
        G[prev].append(y)
        prev = y
    lab = {h: 1, v0: 2, v2: 3}
    rest1 = [v for v in S if v in Nh and v != v2]
    rest2 = [v for v in W if v != v0]
    a = len(rest1)
    for t, v in enumerate(rest1):
        lab[v] = 4 + t
    for t, v in enumerate(rest2):
        lab[v] = a + 5 + t
    return G, S, lab


def induced_equal(G, S, H):
    Sset = set(S)
    return all(set(w for w in G[v] if w in Sset) == set(H[v]) for v in S)


def test(H):
    G, S, lab = construct(H)
    require(induced_equal(G, S, H), 'G[S] != H')
    require(diameter(G) is not None, 'G disconnected')
    require(is_min_irr_dom(G, S, lab), 'not a minimal irregular dominating set: %r' % (H,))


def from_edges(n, edges):
    adj = {v: [] for v in range(n)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


count = 0
# 1. exhaustive labelled graphs, n <= 6
for n in range(5, 7):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        H = from_edges(n, [p for i, p in enumerate(pairs) if mask >> i & 1])
        dm = diameter(H)
        if dm is not None and dm >= 4:
            test(H)
            count += 1
exhaustive = count

# 2. named families
fam = 0
for n in range(5, 14):
    test(from_edges(n, [(i, i + 1) for i in range(n - 1)]))            # paths P_n, n >= 5
    fam += 1
for n in range(8, 16):
    test(from_edges(n, [(i, (i + 1) % n) for i in range(n)]))          # cycles C_n, n >= 8
    fam += 1
for d in (4, 5):
    test({v: [v ^ (1 << j) for j in range(d)] for v in range(1 << d)})  # hypercubes Q4, Q5
    fam += 1
for m in range(2, 6):
    for k in range(5, 8):                                                # grids P_m x P_k (diam >= 4)
        idx = lambda i, j: i * k + j
        E = [(idx(i, j), idx(i, j + 1)) for i in range(m) for j in range(k - 1)] + \
            [(idx(i, j), idx(i + 1, j)) for i in range(m - 1) for j in range(k)]
        test(from_edges(m * k, E))
        fam += 1
for n in range(8, 13):                                                   # prisms C_n x K2, n >= 8
    E = [(i, (i + 1) % n) for i in range(n)] + [(n + i, n + (i + 1) % n) for i in range(n)] + \
        [(i, n + i) for i in range(n)]
    test(from_edges(2 * n, E))
    fam += 1

# 3. deterministic pseudo-random sample (random spanning tree + random chords), n <= 18
rng = random.Random(207)
sample = 0
while sample < 1500:
    n = rng.randint(5, 18)
    p = rng.uniform(0.0, 0.35)
    E = [(rng.randrange(v), v) for v in range(1, n)]
    E += [(u, v) for u, v in itertools.combinations(range(n), 2) if rng.random() < p]
    H = from_edges(n, list(set(tuple(sorted(e)) for e in E)))
    dm = diameter(H)
    if dm is not None and dm >= 4:
        test(H)
        sample += 1

# 4. diameter 3: every triple satisfying the sufficient condition works (n <= 5, all triples);
#    the condition fails for Q3 and holds for the prism C5 x K2, which therefore is an
#    irregular domination graph (contrary to Contrib. Math. 6 (2022) Proposition 4.1)
diam3 = 0
for n in range(4, 6):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        H = from_edges(n, [p for i, p in enumerate(pairs) if mask >> i & 1])
        if diameter(H) == 3:
            for t in triples(H):
                G, S, lab = construct(H, t)
                require(induced_equal(G, S, H) and diameter(G) is not None, 'bad construction')
                require(is_min_irr_dom(G, S, lab), 'triple condition failed: %r %r' % (H, t))
                diam3 += 1
Q3 = {v: [v ^ (1 << j) for j in range(3)] for v in range(8)}
require(diameter(Q3) == 3 and not list(triples(Q3)), 'condition unexpectedly holds for Q3')
# prism C5 x K2: u_i = i, v_i = 5 + i
PR = from_edges(10, [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 1) % 5) for i in range(5)] +
                [(i, 5 + i) for i in range(5)])
require(diameter(PR) == 3, 'prism diameter')
pr_triples = list(triples(PR))
require(len(pr_triples) > 0 and (0, 1, 9) in pr_triples, 'prism triple missing')
for t in pr_triples:
    G, S, lab = construct(PR, t)
    require(induced_equal(G, S, PR) and diameter(G) is not None, 'bad prism construction')
    require(is_min_irr_dom(G, S, lab), 'prism triple failed: %r' % (t,))
# explicit certificate for h = u_0, v2 = u_1, v0 = v_4 (labels as in construct)
G, S, lab = construct(PR, (0, 1, 9))
require(lab == {0: 1, 9: 2, 1: 3, 4: 4, 5: 5, 2: 7, 3: 8, 6: 9, 7: 10, 8: 11}, 'prism labels')

# 5. sanity: the checker rejects a corrupted labeling (swap labels of v0 and v2 in C_8)
H = from_edges(8, [(i, (i + 1) % 8) for i in range(8)])
G, S, lab = construct(H)
bad = dict(lab)
k2 = [v for v in S if lab[v] == 2][0]
k3 = [v for v in S if lab[v] == 3][0]
bad[k2], bad[k3] = 3, 2
require(not is_min_irr_dom(G, S, bad), 'checker accepted a corrupted labeling')

print('exhaustive n<=6 graphs with diam>=4:', exhaustive)
print('named-family graphs:', fam)
print('random graphs (n<=18):', sample)
print('diameter-3 (graph, triple) pairs (n<=5):', diam3)
print('prism C5 x K2 triples verified:', len(pr_triples))
print('ALL CHECKS PASSED')
