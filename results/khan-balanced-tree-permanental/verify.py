r"""Verifier for Khan-Panigrahi-Panda, Bull. ICA 106 (2026) 95-112, Open Problems 5.1-5.3.

Stdlib only. Run: python -O -W error verify.py
Every check raises SystemExit on failure (asserts are stripped by -O).
"""
import itertools
import random
from fractions import Fraction


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


# ---------- integer polynomials (coefficient lists, low degree first) ----------
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def padd(a, b):
    if len(a) < len(b):
        a, b = b, a
    r = list(a)
    for i, y in enumerate(b):
        r[i] += y
    return r


def pnorm(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def ppow(a, e):
    r = [1]
    for _ in range(e):
        r = pmul(r, a)
    return r


def root_mult(p, x0):
    """Multiplicity of the integer root x0 of the integer polynomial p."""
    p = pnorm(p)
    m = 0
    while True:
        # synthetic division by (x - x0)
        n = len(p) - 1
        if n < 1:
            return m
        q = [0] * n
        acc = 0
        for i in range(n, -1, -1):
            acc = acc * x0 + p[i]
            if i > 0:
                q[i - 1] = acc
        if acc != 0:
            return m
        p, m = q, m + 1


def interpolate(xs, ys):
    """Exact Lagrange interpolation -> integer coefficient list."""
    n = len(xs)
    coeffs = [Fraction(0)] * n
    for i in range(n):
        num = [Fraction(1)]
        den = Fraction(1)
        for j in range(n):
            if j != i:
                num = [Fraction(0)] + num
                for k in range(len(num) - 1):
                    num[k] -= xs[j] * num[k + 1]
                den *= xs[i] - xs[j]
        for k in range(n):
            coeffs[k] += ys[i] * num[k] / den
    require(all(c.denominator == 1 for c in coeffs), "non-integer interpolation")
    return pnorm([int(c) for c in coeffs])


# ---------- graphs: adjacency lists ----------
def from_edges(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def leafify(adj, d):
    """Attach d - deg(v) new leaves to every vertex."""
    adj = [list(a) for a in adj]
    for v in range(len(adj)):
        for _ in range(d - len(adj[v])):
            adj.append([v])
            adj[v].append(len(adj) - 1)
    return adj


def edges_of(adj):
    return [(u, v) for u in range(len(adj)) for v in adj[u] if u < v]


def ryser(M):
    n = len(M)
    tot = 0
    for S in range(1, 1 << n):
        cols = [j for j in range(n) if S >> j & 1]
        p = 1
        for i in range(n):
            p *= sum(M[i][j] for j in cols)
        tot += (-1) ** len(cols) * p
    return (-1) ** n * tot


def per_poly_bruteforce(adj):
    """per(xI - Q(G)) by Ryser at n+1 points (small n only)."""
    n = len(adj)
    xs = list(range(n + 1))
    ys = []
    for x in xs:
        M = [[(x - len(adj[i])) if i == j else (-1 if j in adj[i] else 0)
              for j in range(n)] for i in range(n)]
        ys.append(Fraction(ryser(M)))
    return interpolate(xs, ys)


def per_poly_core(adj):
    """per(xI - Q(G)) for any graph via leaf elimination.

    A leaf is either a fixed point (x-1) or in a 2-cycle with its neighbour, so a
    non-leaf vertex v with l(v) leaves gets diagonal entry (x-d_v) + l(v)/(x-1) after
    factoring (x-1)^l(v). K2 components contribute (x-1)^2 + 1.
    """
    n = len(adj)
    leaf = [len(adj[v]) == 1 for v in range(n)]
    k2 = sum(1 for v in range(n) if leaf[v] and leaf[adj[v][0]]) // 2
    core = [v for v in range(n) if not leaf[v]]
    require(all(len(adj[v]) > 0 for v in range(n)), "isolated vertex")
    idx = {v: i for i, v in enumerate(core)}
    nl = {v: sum(1 for w in adj[v] if leaf[w]) for v in core}
    L = sum(nl.values())
    xs = [Fraction(i) for i in range(2, n + 3)]
    ys = []
    for x in xs:
        M = [[Fraction(0)] * len(core) for _ in core]
        for v in core:
            M[idx[v]][idx[v]] = (x - len(adj[v])) + Fraction(nl[v]) / (x - 1)
            for w in adj[v]:
                if not leaf[w]:
                    M[idx[v]][idx[w]] = Fraction(-1)
        val = ryser(M) if core else Fraction(1)
        ys.append(val * (x - 1) ** L * ((x - 1) ** 2 + 1) ** k2)
    return interpolate(xs, ys)


def tree_poly(adj):
    """per(xI - Q(T)) for a tree: sum over matchings M of prod_{v not in M}(x - deg v)."""
    n = len(adj)
    par = [-1] * n
    order = [0]
    seen = [False] * n
    seen[0] = True
    for u in order:
        for w in adj[u]:
            if not seen[w]:
                seen[w] = True
                par[w] = u
                order.append(w)
    require(len(order) == n, "not connected")
    A, B, F = {}, {}, {}  # root free & unmatched, root matched to a child, children product
    for v in reversed(order):
        ch = [w for w in adj[v] if w != par[v]]
        tot = {w: padd(A[w], B[w]) for w in ch}
        f = [1]
        for w in ch:
            f = pmul(f, tot[w])
        F[v] = f
        A[v] = pmul(f, [-len(adj[v]), 1])
        b = [0]
        for w in ch:
            g = F[w]
            for u in ch:
                if u != w:
                    g = pmul(g, tot[u])
            b = padd(b, g)
        B[v] = b
    return pnorm(padd(A[0], B[0]))


def canon(adj):
    """Canonical string of a free tree (AHU at the centre / bicentre)."""
    n = len(adj)
    deg = [len(a) for a in adj]
    layer = [v for v in range(n) if deg[v] <= 1]
    rem = n
    while rem > 2:
        rem -= len(layer)
        nxt = []
        for v in layer:
            for w in adj[v]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        layer = nxt

    def enc(v, p):
        return "(" + "".join(sorted(enc(w, v) for w in adj[v] if w != p)) + ")"
    return min(enc(c, -1) for c in layer)


def free_trees(n):
    """All non-isomorphic trees on n vertices (grow by leaves, dedupe by canon)."""
    level = {canon([[]]): [[]]}
    for _ in range(n - 1):
        new = {}
        for adj in level.values():
            for v in range(len(adj)):
                a = [list(x) for x in adj] + [[v]]
                a[v].append(len(a) - 1)
                new.setdefault(canon(a), a)
        level = new
    return list(level.values())


def balanced(h, d):
    adj = [[]]
    lev = [0]
    for depth in range(h):
        new = []
        for v in lev:
            for _ in range(d if depth == 0 else d - 1):
                adj.append([v])
                adj[v].append(len(adj) - 1)
                new.append(len(adj) - 1)
        lev = new
    return adj


def matching_profile(adj):
    """Counter of (sorted degree multiset of uncovered vertices) over all matchings."""
    E = edges_of(adj)
    res = {}

    def rec(i, cov):
        if i == len(E):
            key = tuple(sorted(len(adj[v]) for v in range(len(adj)) if v not in cov))
            res[key] = res.get(key, 0) + 1
            return
        rec(i + 1, cov)
        a, b = E[i]
        if a not in cov and b not in cov:
            rec(i + 1, cov | {a, b})
    rec(0, frozenset())
    return res


# ======================= 1. formulas =======================
# (a) tree matching formula and leaf-elimination agree with brute-force permanents
for n in range(2, 7):
    for code in itertools.product(range(n), repeat=n - 2):  # Pruefer codes
        deg = [1] * n
        for c in code:
            deg[c] += 1
        edges, code_l = [], list(code)
        for c in code_l:
            leaf = min(v for v in range(n) if deg[v] == 1)
            edges.append((leaf, c))
            deg[leaf] -= 1
            deg[c] -= 1
        u, v = [w for w in range(n) if deg[w] == 1]
        edges.append((u, v))
        T = from_edges(n, edges)
        require(tree_poly(T) == per_poly_bruteforce(T), "tree formula n=%d" % n)
rng = random.Random(148)
for _ in range(40):
    n = rng.randrange(3, 9)
    E = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.4]
    G = from_edges(n, E)
    if any(len(a) == 0 for a in G):
        continue
    P = per_poly_bruteforce(G)
    require(per_poly_core(G) == P, "leaf elimination")
    # (b) degree lemma: x^{n-1}, x^{n-2}, x^{n-3} coefficients
    d = [len(a) for a in G]
    m = len(E)
    S1, S2, S3 = sum(d), sum(t * t for t in d), sum(t ** 3 for t in d)
    e2 = (S1 * S1 - S2) // 2
    e3 = (S1 ** 3 - 3 * S1 * S2 + 2 * S3) // 6
    tri = sum(1 for a, b, c in itertools.combinations(range(n), 3)
              if b in G[a] and c in G[a] and c in G[b])
    require(P[n] == 1 and P[n - 1] == -S1, "c1")
    require(P[n - 2] == e2 + m, "c2")
    require(P[n - 3] == -e3 - 2 * m * m + S2 - 2 * tri, "c3")
print("[1] matching formula, leaf elimination and coefficient formulas OK")

# ======================= 2. Problem 5.3 (known, Botti-Merris 1993) =======================
a11 = from_edges(11, [(0, 1), (0, 2), (0, 5), (0, 6), (1, 7), (2, 3), (2, 4), (7, 8), (7, 10), (8, 9)])
b11 = from_edges(11, [(0, 1), (0, 2), (1, 5), (1, 10), (2, 3), (2, 4), (5, 6), (5, 8), (5, 9), (6, 7)])
require(canon(a11) != canon(b11), "11-pair isomorphic")
require(per_poly_bruteforce(a11) == per_poly_bruteforce(b11), "11-pair polynomials")
for n in range(2, 11):
    polys = [tuple(tree_poly(T)) for T in free_trees(n)]
    require(len(set(polys)) == len(polys), "collision below 11 at n=%d" % n)
print("[2] trees on <=10 vertices are pairwise distinguished; 11-vertex copermanental pair OK")

# ======================= 3. Problem 5.2: negative for every d >= 3 =======================
A13 = from_edges(13, [(0, 1), (0, 8), (1, 2), (1, 6), (2, 3), (2, 5), (3, 4), (6, 7), (8, 9), (8, 12), (9, 10), (10, 11)])
B13 = from_edges(13, [(0, 1), (0, 6), (0, 12), (1, 2), (2, 3), (2, 5), (3, 4), (6, 7), (6, 10), (7, 8), (8, 9), (10, 11)])
require(canon(A13) != canon(B13), "A13 ~ B13")
require(matching_profile(A13) == matching_profile(B13), "degree-refined matching profiles differ")
for d in range(3, 9):
    GA, GB = leafify(A13, d), leafify(B13, d)
    require(all(len(a) in (1, d) for a in GA) and all(len(a) in (1, d) for a in GB), "degrees")
    require(canon(GA) != canon(GB), "leafified pair isomorphic d=%d" % d)
    require(tree_poly(GA) == tree_poly(GB), "leafified polynomials d=%d" % d)
    # P(leafify_d T) is a function of the matching profile of T (Lemma 3)
    u = [-1, 1]
    for T, G in ((A13, GA),):
        tot = [0]
        for key, cnt in matching_profile(T).items():
            uncovered = list(key)
            all_deg = sorted(len(a) for a in T)
            covered = list(all_deg)
            for t in uncovered:
                covered.remove(t)
            term = [cnt]
            for t in uncovered:   # free vertex with l = d - t leaves
                l = d - t
                term = pmul(term, padd(pmul([-d, 1], ppow(u, l)), [l * c for c in ppow(u, l - 1)] if l else [0]))
            for t in covered:
                term = pmul(term, ppow(u, d - t))
            tot = padd(tot, term)
        require(pnorm(tot) == tree_poly(G), "profile formula d=%d" % d)
# smallest d=3 example found by search: 12-vertex internal trees, n=26
A12 = from_edges(12, [(0, 1), (0, 8), (1, 2), (1, 5), (2, 3), (2, 4), (5, 6), (5, 7), (8, 9), (8, 11), (9, 10)])
B12 = from_edges(12, [(0, 1), (0, 6), (0, 10), (1, 2), (1, 5), (2, 3), (2, 4), (6, 7), (7, 8), (7, 9), (10, 11)])
G1, G2 = leafify(A12, 3), leafify(B12, 3)
require(len(G1) == 26 and canon(G1) != canon(G2) and tree_poly(G1) == tree_poly(G2), "n=26 pair")
print("[3] Problem 5.2: copermanental non-isomorphic {1,d}-trees for d=3..8 OK")

# ======================= 4. Theorem 4.9 of the paper is false =======================
# K_{1,3} + H, H = C4 (4 5 6 7) with core vertices 8..12 (as in the Lean file), leaves 13..21.
G49_EDGES = [(0, 1), (0, 2), (0, 3), (4, 5), (5, 6), (6, 7), (7, 4), (5, 9), (6, 10), (7, 8),
             (8, 11), (8, 12), (4, 13), (9, 14), (9, 15), (10, 16), (10, 17), (11, 18), (11, 19),
             (12, 20), (12, 21)]
G = from_edges(22, G49_EDGES)
B33 = balanced(3, 3)
require(sorted(len(a) for a in G) == sorted(len(a) for a in B33), "degree sequences")
comp = {0}
stack = [0]
while stack:
    u = stack.pop()
    for w in G[u]:
        if w not in comp:
            comp.add(w)
            stack.append(w)
require(comp == {0, 1, 2, 3}, "G49 should be disconnected")
PG = per_poly_core(G)
PB = tree_poly(B33)
require(root_mult(PG, 1) == root_mult(PB, 1) == 6, "star degrees")
require(PG != PB, "G49 copermanental with T(3,3)")
print("[4] disconnected G49 with SD(G49) = SD(T(3,3)) = 6 (contradicts Theorem 4.9) OK")

# ======================= 5. Problem 5.1 machinery =======================
def s_poly(j, d):
    """s_{-1}=1, s_0=x-1, s_j=(x-d)s_{j-1}+(d-1)s_{j-2}."""
    a, b = [1], [-1, 1]
    for _ in range(j):
        a, b = b, padd(pmul([-d, 1], b), [(d - 1) * t for t in a])
    return b if j >= 0 else a


def shift(p, s):
    """p(y + s) as polynomial in y."""
    r = [0]
    for k, c in enumerate(p):
        r = padd(r, [c * t for t in ppow([s, 1], k)])
    return pnorm(r)


for d in range(3, 9):
    c = d - 1
    # T_j / T_{j-1}^c = s_j / s_{j-1}, i.e. T_j * s_{j-1} == s_j * T_{j-1}^c
    # (deg T_j grows like c^j, so only small j are checked exactly)
    T_prev2, T_prev = None, [-1, 1]
    for j in range(1, 4 if d <= 4 else 3):
        Tj = padd(pmul([-d, 1], ppow(T_prev, c)),
                  [c * t for t in pmul(ppow(T_prev, c - 1), ppow(T_prev2, c) if T_prev2 else [1])])
        require(pnorm(pmul(Tj, s_poly(j - 1, d))) == pnorm(pmul(s_poly(j, d), ppow(T_prev, c))), "r_j")
        T_prev2, T_prev = T_prev, Tj
    for j in range(0, 12):
        sy = shift(s_poly(j, d), d)  # in y = x - d
        require(len(sy) == j + 2 and sy[j + 1] == 1 and sy[j] == c, "sum of roots of s_j")
print("[5] r_j = s_j/s_{j-1} and root-sum -c (a root off Re x = d) OK")

# exhaustive among {1,d}-trees with the order of T(h,d) (h=3) and among the
# level-0 survivors for T(4,3) (double leafification of 10-vertex trees)
for h, d in ((3, 3), (2, 7)):  # all {1,d}-trees of that order
    B = balanced(h, d)
    PB = tree_poly(B)
    r = sum(1 for a in B if len(a) == d)
    hits = [J for J in free_trees(r) if max([len(a) for a in J] + [0]) <= d
            and tree_poly(leafify(J, d)) == PB]
    require(len(hits) == 1 and canon(leafify(hits[0], d)) == canon(B), "T(%d,%d)" % (h, d))
for h, d in ((4, 3), (3, 4), (3, 5), (3, 6)):  # level-0 survivors leafify^2(J)
    B = balanced(h, d)
    PB = tree_poly(B)
    hits = [J for J in free_trees(len(balanced(h - 2, d))) if max(len(a) for a in J) <= d
            and tree_poly(leafify(leafify(J, d), d)) == PB]
    require(len(hits) == 1 and canon(leafify(leafify(hits[0], d), d)) == canon(B), "T(%d,%d)" % (h, d))
print("[6] T(h,d) unique among the tested trees OK")
print("ALL CHECKS PASSED")
