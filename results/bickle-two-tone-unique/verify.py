r"""Verifier: counterexamples to Bickle, BICA 103 (2025) Conjecture 3.5.

Conjecture 3.5: a maximal planar graph G with tau_2(G) = 7 has a unique 2-tone 7-coloring.
A 2-tone 7-coloring maps each vertex to a 2-subset of {0..6}; adjacent vertices get disjoint
pairs and vertices at distance 2 get distinct pairs (|f(u) & f(w)| <= 1 for pairs means distinct).

Checks (stdlib only, run with `python -O -W error verify.py`):
  1. G30 (truncated cube with each octagon coned) and G45 are sphere triangulations.
  2. tau_2 = 7: any 2-tone coloring of a triangulation with a degree-5 vertex needs >= 7 colours,
     and explicit 7-colourings are checked.
  3. Exhaustive enumeration: G30 has exactly 2 colourings up to S7; G45 has exactly 2 up to
     S7 x Aut(G45) with Aut(G45) trivial.
  4. Petersen merged-link lemma behind the product rule, and G30 (+) G30 has 4 classes.
"""
import itertools
import sys

G30 = ("bcdef,afghijkc,abkld,aclme,admnopqf,aeqgb,bfqrh,bgrsi,bhstj,bituk,bjulc,ckuvwxmd,dlxne,"
       "emxyo,enyzp,eozrq,eprgf,gqpz{|sh,hr|ti,is|}~vuj,jtvlk,lut~w,lv~yx,lwynm,nxw~}{zo,oy{rp,"
       "rzy}|,r{}ts,t|{y~,t}ywv")
G45 = [[1, 2, 33, 32, 31, 30, 3, 4, 5], [0, 5, 6, 7, 8, 9, 10, 2], [3, 36, 35, 34, 33, 0, 1, 10, 11],
       [4, 0, 30, 37, 36, 2, 11, 12], [5, 0, 3, 12, 13, 14, 15, 16], [1, 0, 4, 16, 6], [7, 1, 5, 16, 17],
       [8, 1, 6, 17, 18], [9, 1, 7, 18, 19], [10, 1, 8, 19, 20], [2, 1, 9, 20, 11],
       [12, 3, 2, 10, 20, 21, 22, 23], [13, 4, 3, 11, 23], [14, 4, 12, 23, 24], [15, 4, 13, 24, 25],
       [16, 4, 14, 25, 17], [6, 5, 4, 15, 17], [18, 7, 6, 16, 15, 25, 26, 27], [19, 8, 7, 17, 27],
       [20, 9, 8, 18, 27, 28, 29, 21], [11, 10, 9, 19, 21], [22, 11, 20, 19, 29], [24, 23, 11, 21, 29],
       [22, 24, 13, 12, 11], [25, 14, 13, 23, 22, 29, 28, 26], [17, 15, 14, 24, 26], [28, 27, 17, 25, 24],
       [26, 28, 19, 18, 17], [29, 19, 27, 26, 24], [21, 19, 28, 24, 22], [31, 39, 38, 37, 3, 0],
       [32, 40, 39, 30, 0], [33, 41, 40, 31, 0], [2, 34, 41, 32, 0], [35, 43, 42, 41, 33, 2],
       [36, 44, 43, 34, 2], [37, 44, 35, 2, 3], [30, 38, 44, 36, 3], [39, 43, 44, 37, 30],
       [40, 42, 43, 38, 30, 31], [41, 42, 39, 31, 32], [34, 42, 40, 32, 33], [43, 39, 40, 41, 34],
       [44, 38, 39, 42, 34, 35], [38, 43, 35, 36, 37]]


def require(cond, msg):
    """Fail loudly; unlike assert this also runs under python -O."""
    if not cond:
        sys.exit("FAIL: " + msg)


def plantri(s):
    return [[ord(ch) - 97 for ch in part] for part in s.split(',')]


def is_sphere_triangulation(rot):
    n = len(rot)
    E = {frozenset((u, v)) for u in range(n) for v in rot[u]}
    require(all(len(set(r)) == len(r) and u not in r for u, r in enumerate(rot)), "loops/multi-edges")
    require(all(u in rot[v] for u in range(n) for v in rot[u]), "asymmetric adjacency")
    seen, faces = set(), 0
    for u in range(n):
        for v in rot[u]:
            if (u, v) in seen:
                continue
            faces += 1
            walk, (a, b) = [], (u, v)
            while (a, b) not in seen:
                seen.add((a, b)); walk.append(a)
                r = rot[b]
                a, b = b, r[(r.index(a) + 1) % len(r)]
            require(len(walk) == 3, "non-triangular face")
    require(n - len(E) + faces == 2, "Euler characteristic != 2")
    return n, len(E)


def dist2_pairs(adj):
    n = len(adj)
    return {(min(u, w), max(u, w)) for v in range(n) for u in adj[v] for w in adj[v]
            if u != w and w not in adj[u]}


PAIRS = [frozenset(p) for p in itertools.combinations(range(7), 2)]


def colourings(adj):
    """All 2-tone 7-colourings normalised on a fixed triangle (vertex 0, u, w) -> {01},{23},{45}."""
    n = len(adj)
    d2 = [set() for _ in range(n)]
    for u, w in dist2_pairs(adj):
        d2[u].add(w); d2[w].add(u)
    u0 = adj[0][0]
    w0 = next(t for t in adj[0] if t in adj[u0])
    order, pos = [0, u0, w0], {0, u0, w0}
    i = 0
    while i < len(order):  # BFS order keeps constraints local
        for t in adj[order[i]]:
            if t not in pos:
                pos.add(t); order.append(t)
        i += 1
    require(len(order) == n, "disconnected")
    col = [None] * n
    col[0], col[u0], col[w0] = frozenset({0, 1}), frozenset({2, 3}), frozenset({4, 5})
    out = []

    def ok(v, p):
        return all(col[t] is None or not (col[t] & p) for t in adj[v]) and \
            all(col[t] is None or col[t] != p for t in d2[v])

    require(all(ok(v, col[v]) for v in (0, u0, w0)), "seed triangle inconsistent")

    def rec(k):
        if k == n:
            out.append(tuple(col)); return
        v = order[k]
        for p in PAIRS:
            if ok(v, p):
                col[v] = p; rec(k + 1); col[v] = None
    rec(3)
    return out


def valid(adj, c):
    return all(not (c[u] & c[v]) for u in range(len(adj)) for v in adj[u]) and \
        all(c[u] != c[w] for u, w in dist2_pairs(adj)) and all(len(p) == 2 for p in c)


S7 = list(itertools.permutations(range(7)))


def canon(c):
    """Least relabelling of c in its S7-orbit.

    Vertex 0 and the first two later vertices whose pairs are disjoint from all earlier chosen
    pairs are determined by c up to relabelling, so it suffices to minimise over the 8 colour
    permutations sending their pairs to {0,1}, {2,3}, {4,5} in order.
    """
    sel = [c[0]]
    for S in c:
        if len(sel) < 3 and all(not (S & T) for T in sel):
            sel.append(S)
    if len(sel) < 3:
        perms = S7
    else:
        rest = [x for x in range(7) if all(x not in T for T in sel)][0]
        perms = []
        for flips in itertools.product((0, 1), repeat=3):
            p = [0] * 7
            for i, (T, f) in enumerate(zip(sel, flips)):
                a, b = sorted(T)
                p[a], p[b] = (2 * i, 2 * i + 1) if not f else (2 * i + 1, 2 * i)
            p[rest] = 6
            perms.append(p)
    return min(tuple(tuple(sorted(p[x] for x in S)) for S in c) for p in perms)


def automorphisms(rot):
    r"""Aut of a 3-connected planar graph = flag-preserving maps of its embedding (Whitney)."""
    n = len(rot)
    E = {(u, v) for u in range(n) for v in rot[u]}
    auts = []
    for (x, y) in E:
        for sgn in (1, -1):
            m = {0: x, rot[0][0]: y}
            stack = [(0, rot[0][0])]
            good = True
            while stack and good:
                a, b = stack.pop()
                fa, fb = m[a], m[b]
                ra, rfa = rot[a], rot[fa]
                if len(ra) != len(rfa):
                    good = False; break
                i0, j0 = ra.index(b), rfa.index(fb)
                for t in range(len(ra)):
                    s, fs = ra[(i0 + t) % len(ra)], rfa[(j0 + sgn * t) % len(rfa)]
                    if s in m:
                        if m[s] != fs:
                            good = False; break
                    else:
                        m[s] = fs; stack.append((s, a))
            if good and len(m) == n and len(set(m.values())) == n and \
                    all((m[u], m[v]) in E for (u, v) in E):
                auts.append(tuple(m[v] for v in range(n)))
    return sorted(set(auts))


def classes_mod_aut(c_list, auts):
    reps = set()
    for c in c_list:
        reps.add(min(canon(tuple(c[a[v]] for v in range(len(c)))) for a in auts))
    return reps


def glue(adjG, triG, adjH, triH):
    """3-sum: identify face triangle triH of H with triG of G (vertex-wise)."""
    nG = len(adjG)
    m, nxt = {}, nG
    for v in range(len(adjH)):
        if v in triH:
            m[v] = triG[triH.index(v)]
        else:
            m[v] = nxt; nxt += 1
    adj = [set(a) for a in adjG] + [set() for _ in range(nxt - nG)]
    for v in range(len(adjH)):
        for u in adjH[v]:
            adj[m[v]].add(m[u])
    return [sorted(a) for a in adj]


def main():
    # 1. structure of G30
    r30 = plantri(G30)
    n, e = is_sphere_triangulation(r30)
    require((n, e) == (30, 84), "G30 size")
    deg = [len(a) for a in r30]
    big = [v for v in range(n) if deg[v] == 8]
    small = [v for v in range(n) if deg[v] == 5]
    require(len(big) == 6 and len(small) == 24, "G30 degrees")
    require(all(not set(r30[a]) & set(big) for a in big), "degree-8 vertices independent")
    require(all(sum(1 for u in r30[v] if deg[u] == 5) == 3 for v in small), "deg-5 part not cubic")
    tri5 = [t for t in itertools.combinations(small, 3) if t[1] in r30[t[0]] and t[2] in r30[t[0]] and t[2] in r30[t[1]]]
    require(len(tri5) == 8 and len(set(sum(map(list, tri5), []))) == 24, "8 disjoint triangles in Q")
    print("G30: sphere triangulation, 24 deg-5 + 6 deg-8; deg-5 part = cubic graph with 8 disjoint "
          "triangles and 6 octagons (truncated cube), each octagon coned to a deg-8 vertex")

    # 2. tau_2 >= 7: a degree-5 vertex v has 5 neighbours pairwise at distance <= 2, adjacent ones
    # disjoint, all disjoint from f(v); with 6 colours they'd be 5 distinct pairs from 4 colours
    # forming a closed walk in K4's disjointness graph (a perfect matching): impossible.
    import_pairs4 = [frozenset(p) for p in itertools.combinations(range(4), 2)]
    five_cycles = [c for c in itertools.permutations(import_pairs4, 5)
                   if all(not (c[i] & c[(i + 1) % 5]) for i in range(5))]
    require(not five_cycles, "C5 2-tone 4-colourable")

    c30 = colourings(r30)
    require(all(valid(r30, c) for c in c30), "invalid colouring")
    cl30 = sorted(min(tuple(tuple(sorted(p[x] for x in S)) for S in r) for p in S7)
                  for r in {canon(c) for c in c30})  # global S7-minimum, as in the Lean data
    a30 = automorphisms(r30)
    print(f"G30: {len(c30)} normalised colourings, {len(cl30)} classes up to S7; |Aut| = {len(a30)}")
    require(len(cl30) == 2 and len(a30) == 48, "G30 counts")
    print("  class A:", ' '.join(''.join(str(x + 1) for x in S) for S in cl30[0]))
    print("  class B:", ' '.join(''.join(str(x + 1) for x in S) for S in cl30[1]))
    require(all(set(deg[u] for u in r30[v]) == {5} for v in big), "octagon links")
    print(f"  up to S7 x Aut: {len(classes_mod_aut(c30, a30))} (an automorphism swaps the two)")

    # 3. G45: trivial automorphism group, two inequivalent colourings
    n45, e45 = is_sphere_triangulation(G45)
    require((n45, e45) == (45, 129), "G45 size")
    require(set(len(a) for a in G45) <= {5, 6, 8, 9}, "G45 degrees")
    c45 = colourings(G45)
    require(all(valid(G45, c) for c in c45), "invalid colouring G45")
    a45 = automorphisms(G45)
    cl45 = classes_mod_aut(c45, a45)
    print(f"G45: {len(c45)} normalised colourings, |Aut| = {len(a45)}, classes up to S7 x Aut = {len(cl45)}")
    require(len(a45) == 1 and len(cl45) == 2, "G45 counts")
    # Aut-free certificate: #(vertex pairs at distance 4 with equal colour pairs) is invariant
    # under colour permutations and graph automorphisms, and differs between the two classes.
    adj45 = [set(a) for a in G45]
    dist = []
    for s in range(n45):
        d, q = {s: 0}, [s]
        for x in q:
            for y in adj45[x]:
                if y not in d:
                    d[y] = d[x] + 1; q.append(y)
        dist.append(d)
    inv = sorted(sum(1 for u in range(n45) for w in range(u + 1, n45) if dist[u][w] == 4 and c[u] == c[w])
                 for c in sorted({canon(x) for x in c45}))
    print(f"  invariant #(dist-4 pairs with equal colour pair) per S7-class: {inv}")
    require(inv == [29, 31], "G45 invariant")
    ordered = sorted(2 * x for x in inv)
    print(f"  ordered pairs (as in the Lean count distPairCount): {ordered}")
    require(ordered == [58, 62], "G45 ordered invariant")

    # 4a. Petersen merged-link lemma: two 5-cycles through edge bc of P(U), U = 5 colours, whose
    # neighbours of b differ and neighbours of c differ, merge to an 8-cycle (distinct vertices).
    U = range(5)
    V = [frozenset(p) for p in itertools.combinations(U, 2)]
    b, c = frozenset({0, 1}), frozenset({2, 3})
    cyc = [w for w in itertools.permutations([v for v in V if v not in (b, c)], 3)
           if not (c & w[0]) and not (w[0] & w[1]) and not (w[1] & w[2]) and not (w[2] & b)]
    merged = [(P, Q) for P in cyc for Q in cyc if P[0] != Q[0] and P[2] != Q[2]]
    require(len(cyc) == 4 and merged and all(len({c, *P, b, *Q}) == 8 for P, Q in merged), "merge lemma")
    print(f"Petersen lemma: {len(cyc)} 5-cycles through an edge, {len(merged)} compatible pairs, all merge to 8-cycles")

    # 4b. product rule on an example: G30 (+) G30 over all-degree-5 face triangles has 2*2 classes
    t = tri5[0]
    adj57 = glue([sorted(a) for a in r30], list(t), [sorted(a) for a in r30], list(tri5[1]))
    require(len(adj57) == 57 and sum(map(len, adj57)) // 2 == 3 * 57 - 6, "G57 size")
    c57 = colourings(adj57)
    cl57 = {canon(x) for x in c57}
    print(f"G30 (+) G30: n = 57, classes up to S7 = {len(cl57)}")
    require(len(cl57) == 4, "product rule example")
    print("ALL CHECKS PASSED")


if __name__ == '__main__':
    main()
