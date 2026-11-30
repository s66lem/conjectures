r"""Checks for Bresar-Hedzet-Herrman, DMGT 46 (2026) 257-278, Problems 3 and 4.

Run: python -O -W error verify.py   (standalone, exhaustive where stated, a few seconds)
"""
import itertools


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        require(u != v and v not in adj[u], 'simple graph')
        adj[u].add(v); adj[v].add(u)
    return [sorted(a) for a in adj]


def direct(a, b):
    nb = len(b)
    return [[u * nb + w for u in a[i // nb] for w in b[i % nb]] for i in range(len(a) * nb)]


def closure(adj, r, seeds):
    cnt = [0] * len(adj); inf = set(seeds); st = list(inf)
    while st:
        v = st.pop()
        for u in adj[v]:
            if u not in inf:
                cnt[u] += 1
                if cnt[u] >= r:
                    inf.add(u); st.append(u)
    return inf


def percolates(adj, r, seeds):
    return len(closure(adj, r, seeds)) == len(adj)


def m_exact(adj, r):
    """Exact m(G,r): every percolating set contains all vertices of degree < r."""
    n = len(adj)
    forced = [v for v in range(n) if len(adj[v]) < r]
    rest = [v for v in range(n) if len(adj[v]) >= r]
    for s in range(max(len(forced), 1), n + 1):
        if any(percolates(adj, r, forced + list(c)) for c in itertools.combinations(rest, s - len(forced))):
            return s


def connected(adj):
    return len(adj) > 0 and len(closure(adj, 1, [0])) == len(adj)


# ---------- Problem 4: clique chains, m(G x G, r) = r while m(G, r) grows ----------
def clique_chain(r, t):
    """t copies of K_{r+1}; vertex 1 of copy i joined to vertex 0 of copy i+1."""
    k = r + 1; E = []
    for i in range(t):
        E += [(i * k + x, i * k + y) for x, y in itertools.combinations(range(k), 2)]
        if i:
            E.append(((i - 1) * k + 1, i * k))
    return graph(k * t, E)


def phi_bound(adj, r):
    """Potential lower bound: r|S| - e(S) >= r|V| - |E| for every r-percolating S."""
    n = len(adj); e = sum(map(len, adj)) // 2
    return -(-(r * n - e) // r)


for r, ts in ((2, (2, 3, 4)), (3, (2, 3))):
    for t in ts:
        G = clique_chain(r, t); k = r + 1
        require(min(map(len, G)) == r and connected(G), 'delta = r, connected')
        mG = m_exact(G, r)
        require(mG >= phi_bound(G, r) and mG > r, 'm(G,r) > r')
        require(mG >= (r - 1) * t + 1, 'block bound m >= (r-1)t+1')
        require(r * mG >= t * (r * (r + 1) // 2 - 1) + 1, 'potential form')
        P = direct(G, G)
        # Lemma 1 seeds: (a, p_1..p_r) inside K_{r+1} x K_{r+1} (first copy)
        seeds = [0 * len(G) + j for j in range(r)]
        require(percolates(P, r, seeds), 'r seeds percolate G x G')
        require(not any(percolates(P, r, list(c)) for c in itertools.combinations(range(len(P)), r - 1)), 'm >= r')
        print('P4  r=%d t=%d  m(G,r)=%d  m(GxG,r)=%d' % (r, t, mG, r))
for t in range(1, 6):
    require(m_exact(clique_chain(2, t), 2) == t + 1, 'm(T_t,2) = t+1')

# Theorem 1 check: every connected G (n<=5, labeled) with a triangle and delta>=2,
# every connected H (n<=4) with a triangle: {(a,p),(a,q)} percolates G x H, a in a triangle of G.
def all_graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield graph(n, [pairs[i] for i in range(len(pairs)) if mask >> i & 1])


def a_triangle(adj):
    for x, y, z in itertools.combinations(range(len(adj)), 3):
        if y in adj[x] and z in adj[x] and z in adj[y]:
            return x, y, z


Gs = [g for n in (3, 4, 5) for g in all_graphs(n) if min(map(len, g)) >= 2 and connected(g) and a_triangle(g)]
Hs = [h for n in (3, 4) for h in all_graphs(n) if connected(h) and a_triangle(h)]
cnt = 0
for g in Gs:
    a = a_triangle(g)[0]
    for h in Hs:
        p, q, _ = a_triangle(h)
        nb = len(h)
        require(percolates(direct(g, h), 2, [a * nb + p, a * nb + q]), 'Theorem 1 instance')
        cnt += 1
print('Thm1 instances checked:', cnt)

# r = 3, delta(G) < r: books K_{1,1,b}: m = b, m(B x B, 3) = 3 via {(x,x),(x,y),(w1,x)}
for b in range(3, 8):
    B = graph(b + 2, [(0, 1)] + [(h, i) for h in (0, 1) for i in range(2, b + 2)])
    require(m_exact(B, 3) == b, 'm(book,3) = b')
    N = b + 2
    require(percolates(direct(B, B), 3, [0 * N + 0, 0 * N + 1, 2 * N + 0]), 'book seeds')
print('P4  books K_{1,1,b}, r=3: m(B,3)=b, m(BxB,3)=3 for b=3..7')

# ---------- Problem 3: m(K_{1,k} x H_t, 2) = k(5t-2) + t > m(K_{1,k},2) m(H_t,2) ----------
def H_chain(t):
    """Units: triangle a,b,c; leaves p,q at a; leaf s at b. Connector y_i ~ c_i, c_{i+1}, with leaves u_i, w_i."""
    E = []; cs = []; n = 0
    for _ in range(t):
        a, b, c, p, q, s = range(n, n + 6); n += 6
        E += [(a, b), (b, c), (a, c), (a, p), (a, q), (b, s)]; cs.append(c)
    for i in range(t - 1):
        y, u, w = n, n + 1, n + 2; n += 3
        E += [(y, u), (y, w), (y, cs[i]), (y, cs[i + 1])]
    return graph(n, E), cs


def star(k):
    return graph(k + 1, [(0, i) for i in range(1, k + 1)])


for k, t in ((2, 1), (3, 1), (4, 1), (2, 2), (3, 2), (2, 3)):
    H, cs = H_chain(t); S = star(k)
    require(connected(H) and a_triangle(H), 'H connected, non-bipartite')
    leaves = [v for v in range(len(H)) if len(H[v]) == 1]
    require(len(leaves) == 5 * t - 2 and percolates(H, 2, leaves), 'm(H_t,2) = 5t-2')
    require(percolates(S, 2, list(range(1, k + 1))), 'm(K_1k,2) = k')
    P = direct(S, H); nb = len(H)
    forced = [v for v in range(len(P)) if len(P[v]) < 2]
    require(len(forced) == k * (5 * t - 2), 'forced = leaf x leaf')
    up = forced + [0 * nb + c for c in cs]          # (centre, c_i) for every unit
    require(percolates(P, 2, up), 'upper bound set')
    rest = [v for v in range(len(P)) if len(P[v]) >= 2]
    require(not any(percolates(P, 2, forced + list(c)) for c in itertools.combinations(rest, t - 1)), 'lower bound')
    print('P3  k=%d t=%d  m(K1k x H_t,2)=%d > %d = m(K1k)m(H_t)' % (k, t, len(up), k * (5 * t - 2)))
print('ALL CHECKS PASSED')
