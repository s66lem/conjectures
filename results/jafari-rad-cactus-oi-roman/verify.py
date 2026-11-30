r"""Verification: Jafari Rad-Khodkar-Kamarulhaili, AJC 88(3) (2024) 385-397,
Conjecture 6.1 (cactus G != K3 => gamma_oiR(G) <= 11n/12, equality iff G = H4).

Checks:
 1. gamma_oiR(G) = n - d(G), d(G) = max |I|-|S| (I independent, I cap S = {}, I subset N(S)),
    against brute force over {0,1,2}^V on random small graphs.
 2. d(H4) = 1 (so gamma_oiR(H4) = 11) and the port lemma d+(H4, {a1,a2,a3}) = 1, exhaustively.
 3. Chain G_k of k copies of H4 (bridge a3 of copy j -- a1 of copy j+1) is a connected cactus,
    has an OIRDF of weight 11k, and (k = 2) direct exhaustive d(G_2) = 2, i.e. gamma_oiR = 22 = 11n/12
    with G_2 != H4.
 4. The pendant-block and central-triangle inequalities used by the Lean port lemma.
Run: python -O -W error verify.py
"""
import itertools, random, sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def masks(n, edges):
    a = [0] * n
    for u, v in edges:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a


def indep_sets(n, adj):
    out = []

    def rec(i, I, forb):
        out.append(I)
        for v in range(i, n):
            if not (forb >> v) & 1:
                rec(v + 1, I | (1 << v), forb | adj[v] | (1 << v))
    rec(0, 0, 0)
    return out


def min_cover(n, adj, I, need, cap):
    """Min number of vertices outside I whose neighbourhoods cover `need` (subset of I); None if > cap."""
    # exact branch: the lowest uncovered vertex must be covered by one of its neighbours outside I
    if need == 0:
        return 0
    if cap <= 0:
        return None
    low = (need & -need).bit_length() - 1
    best = None
    nb = adj[low] & ~I
    while nb:
        v = (nb & -nb).bit_length() - 1
        nb &= nb - 1
        r = min_cover(n, adj, I, need & ~adj[v], (cap if best is None else best - 1) - 1)
        if r is not None and (best is None or r + 1 < best):
            best = r + 1
    return best


def d_value(n, adj, ports=0):
    """max |I| - |S| where vertices of I outside `ports` need an S-neighbour (ports are pre-covered)."""
    best = 0
    for I in indep_sets(n, adj):
        sz = bin(I).count("1")
        if sz <= best:
            continue
        c = min_cover(n, adj, I, I & ~ports, sz - best - 1)
        if c is not None:
            best = max(best, sz - c)
    return best


def gamma_brute(n, adj):
    best = 2 * n
    for f in itertools.product((0, 1, 2), repeat=n):
        w = sum(f)
        if w >= best:
            continue
        ok = True
        for v in range(n):
            if f[v] == 0:
                nb = [u for u in range(n) if (adj[v] >> u) & 1]
                if any(f[u] == 0 for u in nb) or not any(f[u] == 2 for u in nb):
                    ok = False
                    break
        if ok:
            best = w
    return best


# 1. formula cross-check
rng = random.Random(204)
for _ in range(150):
    n = rng.randint(1, 6)
    p = rng.random()
    E = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p]
    a = masks(n, E)
    require(n - d_value(n, a) == gamma_brute(n, a), f"formula mismatch on {n} {E}")

# 2. H4: central triangle a1 a2 a3 = 0 1 6; bridges a_i - b_i; pendant triangles {b_i, c_i, c'_i}
H4 = [(0, 1), (0, 6), (1, 6), (0, 2), (1, 3), (6, 7),
      (2, 4), (2, 9), (4, 9), (3, 5), (3, 10), (5, 10), (7, 8), (7, 11), (8, 11)]
PORTS = (0, 1, 6)
A4 = masks(12, H4)
require(d_value(12, A4) == 1, "d(H4) != 1")
require(12 - d_value(12, A4) == 11, "gamma_oiR(H4) != 11")  # via check 1 formula
pm = sum(1 << p for p in PORTS)
require(d_value(12, A4, pm) == 1, "port lemma d+(H4, ports) != 1")


# 3. chains
def chain(k):
    E = []
    for j in range(k):
        E += [(u + 12 * j, v + 12 * j) for u, v in H4]
        if j + 1 < k:
            E.append((6 + 12 * j, 0 + 12 * (j + 1)))  # a3 of copy j -- a1 of copy j+1
    return 12 * k, E


def connected(n, adj, skip=None):
    seen, st = 1, [0]
    while st:
        v = st.pop()
        for u in range(n):
            if (adj[v] >> u) & 1 and not (seen >> u) & 1 and {u, v} != skip:
                seen |= 1 << u
                st.append(u)
    return seen == (1 << n) - 1


for k in range(1, 7):
    n, E = chain(k)
    a = masks(n, E)
    require(connected(n, a), "chain disconnected")
    tris = [t for t in itertools.combinations(range(n), 3)
            if all((a[x] >> y) & 1 for x, y in itertools.combinations(t, 2))]
    tri_edges = [frozenset(e) for t in tris for e in itertools.combinations(t, 2)]
    require(len(tris) == 4 * k and len(set(tri_edges)) == len(tri_edges), "triangles not edge-disjoint")
    require(len(E) - n + 1 == len(tris), "cyclomatic number != #triangles")
    for u, v in E:  # every non-triangle edge is a bridge => blocks are K2 or K3: cactus
        if frozenset((u, v)) not in set(tri_edges):
            require(not connected(n, a, {u, v}), "non-triangle edge is not a bridge")
    # witness OIRDF: per copy V2 = {b2}, V0 = {a2, c2} (a2 = 1 is the free port), weight 11k
    f = [1] * n
    for j in range(k):
        f[3 + 12 * j] = 2
        f[1 + 12 * j] = 0
        f[5 + 12 * j] = 0
    for v in range(n):
        if f[v] == 0:
            nb = [u for u in range(n) if (a[v] >> u) & 1]
            require(all(f[u] != 0 for u in nb) and any(f[u] == 2 for u in nb), "witness invalid")
    require(sum(f) == 11 * k and 12 * sum(f) == 11 * n, "witness weight")

for k in (2,):
    n, E = chain(k)
    require(d_value(n, masks(n, E)) == k, f"d(G_{k}) != {k}")
# 4. the two finite lemmas used in the Lean proof (pendant block and central triangle)
F3 = (0, 1, 2)
for a, b, c, d in itertools.product(F3, repeat=4):
    hyp = (not (a == 0 and b == 0) and not (b == 0 and c == 0) and not (b == 0 and d == 0)
           and not (c == 0 and d == 0) and (b != 0 or 2 in (a, c, d))
           and (c != 0 or 2 in (b, d)) and (d != 0 or 2 in (b, c)))
    if hyp:
        require(a + b + c + d >= 4 or (a == 0 and b + c + d >= 3), "part_bound")
for a, b, c in itertools.product(F3, repeat=3):
    if not (a == 0 and b == 0) and not (a == 0 and c == 0) and not (b == 0 and c == 0):
        require(sum(x == 0 for x in (a, b, c)) <= 1, "central_bound")

print("gamma_oiR(H4)=11, port lemma d+=1, G_k cactus with OIRDF weight 11k (k<=6), "
      "gamma_oiR(G_2)=22=11n/12, n=24, G_2 != H4")
print("ALL CHECKS PASSED")
