r"""Certificates for the disproof of the signature-3221 half of Dejter's Conjecture 1
(Open J. Discrete Appl. Math. 8(3) (2025); arXiv:2102.06956 Conjecture 12).

Stdlib only. Checks use require() rather than assert, so they also run under python -O.
"""
import itertools
from collections import Counter


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


# ---------- generic graph utilities (adjacency dict of sets) ----------

def add(G, u, v):
    require(u != v, 'loop %r' % (u,))
    G.setdefault(u, set()).add(v)
    G.setdefault(v, set()).add(u)


def edges(G):
    return {frozenset((u, v)) for u in G for v in G[u]}


def four_cycles(G):
    """All 4-cycles, as frozensets of 4 edges."""
    cyc = set()
    for u in G:
        for a, b in itertools.combinations(G[u], 2):
            for w in G[a] & G[b]:
                if w != u:
                    cyc.add(frozenset([frozenset((u, a)), frozenset((a, w)),
                                       frozenset((w, b)), frozenset((b, u))]))
    return cyc


def has_triangle(G):
    return any(G[u] & G[v] for u in G for v in G[u])


def connected(G):
    s = next(iter(G)); seen = {s}; st = [s]
    while st:
        for w in G[st.pop()]:
            if w not in seen:
                seen.add(w); st.append(w)
    return len(seen) == len(G)


def require_3221_egc(G, col, name):
    """G is a connected 4-regular girth-4 girth-regular graph with signature (3,2,2,1), and
    col is a proper 4-edge-colouring in which every 4-cycle (girth cycle) is rainbow."""
    E = edges(G)
    require(connected(G), name + ' connected')
    require(all(len(G[v]) == 4 for v in G), name + ' 4-regular')
    require(not has_triangle(G), name + ' triangle-free')
    C = four_cycles(G)
    require(len(C) > 0, name + ' has 4-cycles, so girth 4')
    cnt = Counter(e for c in C for e in c)
    sig = {tuple(sorted((cnt[frozenset((v, w))] for w in G[v]), reverse=True)) for v in G}
    require(sig == {(3, 2, 2, 1)}, name + ' signature %r' % sig)
    require(set(col) == E and set(col.values()) <= set(range(4)), name + ' colouring domain')
    for v in G:
        require(len({col[frozenset((v, w))] for w in G[v]}) == 4, name + ' proper at %r' % (v,))
    for c in C:
        require(len({col[e] for e in c}) == 4, name + ' rainbow 4-cycle')
    print('%-34s |V|=%3d |E|=%3d  #4-cycles=%3d  signature (3,2,2,1)  egc: OK'
          % (name, len(G), len(E), len(C)))


# ---------- the construction ----------

def gamma(H_ends, side):
    """H_ends: dict (v, c) -> w meaning: the colour-c edge at v goes to w (proper 4-edge-colouring of a
    bipartite 4-regular multigraph, colours in Z4).  Rotation at v is by colour order.
    Returns Gamma = K2 x T(H) on vertices (v, c, l) and its explicit edge-girth colouring."""
    G, col = {}, {}
    def put(x, y, k):
        add(G, x, y); col[frozenset((x, y))] = k % 4
    for (v, c), w in H_ends.items():
        require(H_ends[(w, c)] == v, 'colour-c edge symmetric')
        A = side[v] == 0
        for l in (0, 1):
            put((v, c, l), (w, c, l), c + 2 * l)                                   # outer edge
            put((v, c, l), (v, (c + 1) % 4, l), (c + 3 if l == 0 else c) if A else (c + 2 if l == 0 else c + 1))
        put((v, c, 0), (v, c, 1), c + 1 if A else c + 3)                             # spoke
    return G, col


# 2x2 torus multigraph: row edges coloured 0/2, column edges 1/3.  T(H) is the 16-vertex toroidal
# truncated-square-tiling graph; Gamma has 32 vertices.
H2 = {}
for i, j in itertools.product(range(2), repeat=2):
    for c in range(4):
        H2[((i, j), c)] = ((i + 1) % 2, j) if c % 2 == 0 else (i, (j + 1) % 2)
side2 = {(i, j): (i + j) % 2 for i, j in itertools.product(range(2), repeat=2)}

# K_{4,4}: a_x b_y coloured x+y mod 4 (simple H); Gamma has 64 vertices.
HK = {}
for x, c in itertools.product(range(4), repeat=2):
    HK[(('a', x), c)] = ('b', (c - x) % 4)
    HK[(('b', x), c)] = ('a', (c - x) % 4)
sideK = {(s, x): (0 if s == 'a' else 1) for s in 'ab' for x in range(4)}

# C4 x C4 torus, edge (i,j)-(i+1,j) coloured 2*(i%2), (i,j)-(i,j+1) coloured 1+2*(j%2); Gamma 128 vertices.
HT = {}
for i, j in itertools.product(range(4), repeat=2):
    HT[((i, j), 2 * (i % 2))] = ((i + 1) % 4, j)
    HT[((i, j), 2 * ((i - 1) % 2))] = ((i - 1) % 4, j)
    HT[((i, j), 1 + 2 * (j % 2))] = (i, (j + 1) % 4)
    HT[((i, j), 1 + 2 * ((j - 1) % 2))] = (i, (j - 1) % 4)
sideT = {(i, j): (i + j) % 2 for i, j in itertools.product(range(4), repeat=2)}

for name, H, sd in [('Gamma_32 = K2 x T(2x2 torus)', H2, side2),
                    ('Gamma_64 = K2 x T(K_{4,4})', HK, sideK),
                    ('Gamma_128 = K2 x T(C4 x C4)', HT, sideT)]:
    require(all(sd[v] != sd[w] for (v, c), w in H.items()), name + ' H bipartite')
    G, col = gamma(H, sd)
    require_3221_egc(G, col, name)


# Doubled cycles 2C_{2m} (the Lean family): (i, A) -- (i, B) in colours 0, 2 and (i, A) -- (i+1, B)
# in colours 1, 3.  Parallel edges sit only at opposite colours.
for m in (2, 3, 4, 5):
    HD = {}
    for i in range(m):
        for c in range(4):
            HD[((i, 0), c)] = ((i + c % 2) % m, 1)
            HD[((i, 1), c)] = ((i - c % 2) % m, 0)
    G, col = gamma(HD, {(i, s): s for i in range(m) for s in (0, 1)})
    require_3221_egc(G, col, 'K2 x T(2C_%d)' % (2 * m))


# ---------- Lemma (cube patterns), used in the necessity proof ----------
# Cube Q x K2 with Q = 0-1-2-3-0; colour its 12 edges so that the 6 faces are rainbow and the 3 cube edges at
# each vertex differ.  For each square vertex v record (m0, m1, s, d): missing colour at (v,0), at (v,1),
# spoke colour, and the remaining colour.  Claim: exactly 48 colourings; consecutive records differ by the
# slot permutation sigma or sigma^-1 (sigma a 4-cycle) uniformly per colouring; swapping slots s,d is a
# reflection of that 4-cycle, so <sigma, tau> is dihedral of order 8.
qe = [(v, (v + 1) % 4) for v in range(4)]
EC = [('L', i, e) for i in (0, 1) for e in qe] + [('S', v) for v in range(4)]
def inc(v, i): return [k for k, e in enumerate(EC) if (e[0] == 'L' and e[1] == i and v in e[2]) or e == ('S', v)]
faces = [[EC.index(('L', i, e)) for e in qe] for i in (0, 1)] + \
        [[EC.index(('L', 0, e)), EC.index(('L', 1, e)), EC.index(('S', e[0])), EC.index(('S', e[1]))] for e in qe]
# Every proper, face-rainbow colouring of the 12 cube edges, by backtracking (pruning on partial
# vertex stars and faces); equivalent to filtering all 4^12 colourings.
groups = [inc(v, i) for v in range(4) for i in (0, 1)] + faces
def extend(c):
    if len(c) == 12:
        yield tuple(c); return
    for col in range(4):
        c.append(col)
        if all(len({c[k] for k in g if k < len(c)}) == sum(1 for k in g if k < len(c)) for g in groups):
            yield from extend(c)
        c.pop()
recs = []
for c in extend([]):
    r = []
    for v in range(4):
        m0 = ({0, 1, 2, 3} - {c[k] for k in inc(v, 0)}).pop(); m1 = ({0, 1, 2, 3} - {c[k] for k in inc(v, 1)}).pop()
        s = c[EC.index(('S', v))]; r.append((m0, m1, s, 6 - m0 - m1 - s))
    recs.append(r)
require(len(recs) == 48, 'cube colourings = 48')
sig1, sig2 = (2, 3, 1, 0), (3, 2, 0, 1)
for r in recs:
    steps = {tuple(r[v].index(r[(v + 1) % 4][k]) for k in range(4)) for v in range(4)}
    require(steps in ({sig1}, {sig2}), 'uniform rotation step')
require(len({tuple(r[0]) + (tuple(r[0].index(r[1][k]) for k in range(4)),) for r in recs}) == 48,
      '(first record, orientation) determines the colouring')
compose = lambda p, q: tuple(p[q[k]] for k in range(4))
require(compose(sig1, sig2) == (0, 1, 2, 3), 'sigma2 = sigma1^-1')
tau = (0, 1, 3, 2)
require(compose(compose(tau, sig1), tau) == sig2, 'tau sigma tau = sigma^-1 (dihedral)')
print('cube lemma: 48 rainbow-face colourings; local data = (S4 element, orientation); D4 voltage: OK')
print('ALL CHECKS PASSED')
