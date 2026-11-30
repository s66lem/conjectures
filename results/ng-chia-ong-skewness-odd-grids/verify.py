"""Verification for Ng-Chia-Ong, AJC 96(3) (2026) 412-422, Conjectures 1.3 and 2.4.

Theorem: a finite subgraph of the integer lattice Z^d with an odd number p >= 5 of
vertices has no spanning quadrangulation, so it is not mu-skew. Together with the
paper's upper bound sk <= mu + 1, this gives sk = mu + 1 for Q_{k,n} (k odd, n >= 3)
and for P_k x P_m x P_n (k, m, n odd).

Run: python -O -W error verify.py
"""
import itertools
import random

import networkx as nx


def req(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def grid(dims):
    return nx.grid_graph(dim=list(reversed(dims)))  # nodes are tuples in dims order


def mu(G):
    p, q = G.number_of_nodes(), G.number_of_edges()
    return q - 2 * (p - 2)  # Kainen bound, girth 4


# 1. Key lemma: g(b, i) = sum_{l > i} b_l mod 2 puts an odd number of marked edges
#    on every unit square of Z^d.
def g(b, i):
    return sum(b[i + 1:]) % 2


def square_edges(b, i, j):
    ei = tuple(int(t == i) for t in range(len(b)))
    ej = tuple(int(t == j) for t in range(len(b)))
    add = lambda u, v: tuple(x + y for x, y in zip(u, v))
    return [(b, i), (add(b, ej), i), (b, j), (add(b, ei), j)]


for d in range(2, 6):
    for b in itertools.product(range(-2, 3), repeat=d):
        for i, j in itertools.combinations(range(d), 2):
            req(sum(g(v, a) for v, a in square_edges(b, i, j)) % 2 == 1, f"lemma d={d}")


# 2. Paper calibration: the mu formula and mu-skewness when one dimension is even.
def mu_formula_3d(k, m, n):
    return k * m * n - k * m - k * n - m * n + 4


for k, m, n in [(2, 2, 2), (3, 3, 4), (3, 5, 4), (5, 5, 6), (3, 3, 3), (5, 3, 7)]:
    req(mu(grid((k, m, n))) == mu_formula_3d(k, m, n), f"mu formula {k,m,n}")
for k, n in [(2, 3), (3, 3), (4, 3), (3, 4), (5, 3)]:
    req(mu(grid((k,) * n)) == k ** (n - 1) * (n * k - n - 2 * k) + 4, f"Thm 1.2 mu {k,n}")


def cube_faces(c):
    out = []
    for ax in range(3):
        for s in (0, 1):
            out.append(frozenset(tuple(c[t] + dlt[t] for t in range(3))
                                 for dlt in itertools.product((0, 1), repeat=3) if dlt[ax] == s))
    return out


def spanning_quadrangulations(k, m, n, stop):
    """Boundaries of cube sets that are spanning planar subgraphs with 2p-4 edges."""
    cubes = list(itertools.product(range(k - 1), range(m - 1), range(n - 1)))
    p = k * m * n
    F = [cube_faces(c) for c in cubes]
    found = []
    for mask in range(1, 1 << len(cubes)):
        cnt = {}
        for t in range(len(cubes)):
            if mask >> t & 1:
                for f in F[t]:
                    cnt[f] = cnt.get(f, 0) + 1
        bd = [f for f, v in cnt.items() if v == 1]
        if len(bd) != p - 2:
            continue
        E = {(u, v) for f in bd for u, v in itertools.combinations(sorted(f), 2)
             if sum(abs(x - y) for x, y in zip(u, v)) == 1}
        if len(E) != 2 * p - 4:
            continue
        H = nx.Graph(list(E))
        if H.number_of_nodes() == p and nx.is_connected(H) and nx.check_planarity(H)[0]:
            found.append(H)
            if stop:
                break
    return found


# Theorem 2.3(i) calibration: P3 x P3 x P4 is mu-skew (spanning quadrangulation exists).
Q = spanning_quadrangulations(3, 3, 4, stop=True)
req(len(Q) == 1, "P3xP3xP4 should have a spanning quadrangulation")
H = Q[0]
G = grid((3, 3, 4))
req(all(G.has_edge(u, v) for u, v in H.edges()), "subgraph")
req(G.number_of_edges() - H.number_of_edges() == mu(G), "mu deletions")

# 3. Odd boxes: the parity theorem forbids spanning quadrangulations; cube search agrees.
for dims in [(3, 3, 3), (3, 3, 5)]:
    req(spanning_quadrangulations(*dims, stop=True) == [], f"{dims} has none")


# Independent of the cube-set reduction: direct degree-pruned search for P3^3.
# A spanning quadrangulation has min degree >= 3 here (faces are distinct squares), and
# all 8 corners have grid degree 3, so only the 30 non-corner-incident edges may go.
G = grid((3, 3, 3))
corners = {v for v in G if all(x in (0, 2) for x in v)}
deletable = [e for e in G.edges() if not (set(e) & corners)]
req(len(deletable) == 30 and mu(G) == 4, "P3^3 setup")
for Fset in itertools.combinations(deletable, 4):
    H = G.copy()
    H.remove_edges_from(Fset)
    if min(dict(H.degree()).values()) >= 3:
        req(not nx.check_planarity(H)[0], "P3^3 spanning quadrangulation found")

# 4. Upper bound sk <= mu + 1 (paper's Theorem 2.3(ii)) checked on P3^3:
#    find a planar spanning subgraph with 2p - 5 edges by randomized greedy.
rng = random.Random(1)
p = G.number_of_nodes()
best = 0
for _ in range(400):
    E = list(G.edges())
    rng.shuffle(E)
    H = nx.Graph()
    H.add_nodes_from(G)
    for e in E:
        H.add_edge(*e)
        if not nx.check_planarity(H)[0]:
            H.remove_edge(*e)
    best = max(best, H.number_of_edges())
    if best == 2 * p - 5:
        break
req(best == 2 * p - 5, "P3^3 planar subgraph with 2p-5 edges")  # so sk(P3^3) = mu + 1 = 5

# 5. Face-count parity on random closed square surfaces in Z^4 (boundaries mod 2 of
#    random cube sets): the g-count argument says the count is always even.
def cube4_squares(c):
    out = []
    for axes in itertools.combinations(range(4), 3):
        for i, j in itertools.combinations(axes, 2):
            (o,) = [a for a in axes if a not in (i, j)]
            for s in (0, 1):
                b = list(c)
                b[o] += s
                out.append((tuple(b), i, j))
    return out


for _ in range(200):
    cs = {tuple(rng.randrange(3) for _ in range(4)) for _ in range(rng.randrange(1, 15))}
    par = {}
    for c in cs:
        for s in cube4_squares(c):
            par[s] = par.get(s, 0) ^ 1
    S = [s for s, v in par.items() if v]
    req(len(S) % 2 == 0, "closed surface with odd face count")
    req(sum(sum(g(v, a) for v, a in square_edges(*s)) for s in S) % 2 == len(S) % 2, "g")

print("checked: lemma d<=5; paper calibrations; P3^3, P3xP3xP5 not mu-skew; sk(P3^3)=mu+1")
print("ALL CHECKS PASSED")
