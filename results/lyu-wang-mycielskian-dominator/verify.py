"""Verifier for the answer to Lyu-Wang-Wang Problem 6.2 (AJC 95(1) (2026) 172-189).

Pure Python, no dependencies.  Checks use explicit raises (not assert) so that
`python -O -W error verify.py` still runs them.
"""
import itertools


def fail(msg):
    raise SystemExit("FAIL: " + msg)


# ---------- graphs: vertex list + adjacency sets ----------
def complete(m):
    return {i: {j for j in range(m) if j != i} for i in range(m)}


def path(n):
    return {i: {j for j in (i - 1, i + 1) if 0 <= j < n} for i in range(n)}


def empty(t):
    return {i: set() for i in range(t)}


def myc(G):
    """Mycielskian as defined in the paper: V u V' u {u}, edges E, xy' for xy in E, x'u."""
    V = sorted(G)
    o = {v: i for i, v in enumerate(V)}
    p = {v: len(V) + i for i, v in enumerate(V)}
    u = 2 * len(V)
    H = {w: set() for w in range(2 * len(V) + 1)}

    def add(a, b):
        H[a].add(b)
        H[b].add(a)

    for x in V:
        for y in G[x]:
            add(o[x], o[y])
            add(o[x], p[y])
        add(p[x], u)
    return H, o, p, u


# ---------- dominator colourings ----------
def is_proper(G, col):
    return all(col[a] != col[b] for a in G for b in G[a])


def classes(col):
    C = {}
    for v, c in col.items():
        C.setdefault(c, set()).add(v)
    return C


def is_dc(G, col):
    """Proper, and every vertex dominates (N[v] contains) some whole colour class."""
    if not is_proper(G, col):
        return False
    C = classes(col)
    return all(any(S <= G[v] | {v} for S in C.values()) for v in G)


def has_P2(G, col, a):
    """Every vertex v dominates a class V_i with i != a and v not in V_i."""
    C = classes(col)
    return all(any(i != a and v not in S and S <= G[v] for i, S in C.items()) for v in G)


def colourings(G, k):
    """All proper colourings with colours in range(k) (backtracking)."""
    V = sorted(G, key=lambda v: -len(G[v]))
    col = {}

    def rec(i):
        if i == len(V):
            yield dict(col)
            return
        v = V[i]
        used = {col[w] for w in G[v] if w in col}
        for c in range(k):
            if c not in used:
                col[v] = c
                yield from rec(i + 1)
                del col[v]

    yield from rec(0)


def chi(G):
    k = 1
    while next(colourings(G, k), None) is None:
        k += 1
    return k


def chi_d(G):
    k = 1
    while not any(is_dc(G, c) for c in colourings(G, k)):
        k += 1
    return k


def lift(G, col, a):
    """Lemma construction: V_i (i != a) kept, V_a u {u}, and V' as one new class."""
    H, o, p, u = myc(G)
    new = max(col.values()) + 1
    c2 = {o[x]: col[x] for x in G}
    c2.update({p[x]: new for x in G})
    c2[u] = a
    return H, c2


# ---------- 1. K3, k = 2: explicit certificate ----------
K3 = complete(3)
if chi_d(K3) != 3:
    fail("chi_d(K3) != 3")
M1, _, _, _ = myc(K3)
M2, _, _, _ = myc(M1)
if len(M2) != 15:
    fail("|mu^2(K3)| != 15")
col = {v: v for v in K3}
H, c = lift(K3, col, 0)
H, c = lift(H, c, 0)
if H != M2:
    fail("lift graph mismatch")
if not is_dc(M2, c) or len(set(c.values())) != 5:
    fail("certificate is not a 5-colour dominator colouring of mu^2(K3)")
print("mu^2(K3): 15 vertices, %d edges, 5-colour DC:" % (sum(map(len, M2.values())) // 2),
      [c[v] for v in sorted(M2)])
if chi(M2) != 5:
    fail("chi(mu^2(K3)) != 5")
print("chi_d(mu^2(K3)) = 5 < chi_d(K3) + 2*2 - 1 = 6   (lower bound of Problem 6.2 fails)")

# ---------- 2. Lemma instances: chi_d(mu^k(K_m)) <= m + k with property P2 ----------
for m in range(3, 7):
    G = complete(m)
    col = {v: v for v in G}
    if not has_P2(G, col, 0):
        fail("base K_%d lacks P2" % m)
    for k in range(1, 5):
        G, col = lift(G, col, 0)
        if not (is_dc(G, col) and has_P2(G, col, 0) and len(set(col.values())) == m + k):
            fail("lemma fails at K_%d, k=%d" % (m, k))
    print("K_%d: lifted P2 dominator colourings verified for k=1..4 (m+k colours)" % m)
# lemma on every labelled graph with at most 4 vertices and every P2 colouring
cnt = 0
for n in (1, 2, 3, 4):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        G = {i: set() for i in range(n)}
        for b, (x, y) in enumerate(pairs):
            if mask >> b & 1:
                G[x].add(y)
                G[y].add(x)
        for colr in colourings(G, n):
            for a in set(colr.values()):
                if has_P2(G, colr, a):
                    H, c2 = lift(G, colr, a)
                    if not (is_dc(H, c2) and has_P2(H, c2, a)):
                        fail("lemma counterexample %r %r %r" % (G, colr, a))
                    cnt += 1
print("lemma checked on %d (graph, colouring, a) triples with n<=4" % cnt)

# ---------- 3. Upper bound chi(G) + 2k fails ----------
P5 = path(5)
MP5, _, _, _ = myc(P5)
if chi(P5) != 2 or chi_d(MP5) != 5:
    fail("P5 values")
print("chi_d(mu(P5)) = 5 > chi(P5) + 2 = 4   (upper bound of Problem 6.2 fails, k=1)")
ME3 = myc(empty(3))[0]
if chi(empty(3)) != 1 or chi_d(ME3) != 5:
    fail("empty-graph k=1 values")
print("chi_d(mu(empty_3)) = 5 >= 2k+2 = 4 > chi + 2k = 3")
for k in (1, 2):
    t = 2 * k + 1
    G = empty(t)
    for _ in range(k):
        G = myc(G)[0]
    # original vertices keep labels 0..t-1 under myc(); they stay isolated
    if any(G[v] for v in range(t)) or len(G) <= t:
        fail("isolated-vertex family")
print("empty graph on 2k+1 vertices (k=1,2): mu^k keeps 2k+1 isolated vertices, so chi_d >= 2k+2 > chi + 2k")


def proj(levels, y):
    """Original vertex under y in mu^k(G), or None for an added root (levels = graph sizes)."""
    for n in reversed(levels):
        if y == 2 * n:
            return None
        if y >= n:
            y -= n
    return y


# 2-packing bound: closed neighbourhoods of the packing vertices 3j stay disjoint in mu^k(P_{6k+9})
for k in (1, 2, 3):
    n = 6 * k + 9
    G, levels = path(n), []
    for _ in range(k):
        levels.append(len(G))
        G = myc(G)[0]
    pack = [3 * j for j in range(2 * k + 3)]
    nbhd = [G[x] | {x} for x in pack]
    for x, N in zip(pack, nbhd):
        if any(proj(levels, y) not in path(n)[x] | {x} for y in N):
            fail("projection lemma fails")
    if any(nbhd[i] & nbhd[j] for i in range(len(pack)) for j in range(i)):
        fail("2-packing neighbourhoods meet in mu^%d(P_%d)" % (k, n))
    if chi(path(n)) != 2:
        fail("chi(P_n) != 2")
    print("mu^%d(P_%d): %d disjoint closed neighbourhoods, so chi_d >= %d > chi + 2k = %d"
          % (k, n, len(pack), len(pack), 2 + 2 * k))
print("ALL CHECKS PASSED")
