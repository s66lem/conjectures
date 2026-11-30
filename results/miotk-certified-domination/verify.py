r"""Verification for the disproof of Miotk, Discrete Math. Lett. 16 (2025) 29-34, Conjecture 4.1.

Conjecture 4.1: for a tree T, gamma(T) = gamma_cer(T) iff in the DD2 structural decomposition of T
(spanning forest whose components are stars K_{1,n}, n>=2, or subdivided corona trees S(cor(H)))
every component is a star K_{1,n} (n>=2), S(cor(K1)) or S(cor(K2)).

Checks:
 1. The 12-vertex tree T12 has gamma = 4, gamma_cer = 5, and exactly one DD2 decomposition,
    namely {K_{1,2}, S(cor(K2))}: both allowed component types.  ('if' direction fails.)
 2. Exhaustive over all trees with 3 <= n <= 12: T12 is the only tree with gamma < gamma_cer that has
    an all-allowed decomposition (so it is minimal); every tree with gamma = gamma_cer is DD2 and all
    of its decompositions are all-allowed (consistent with the proven 'only if' direction).
 3. Family T(m,a,b) (m>=2, a>=2, b>=1): gamma = a+b+1, gamma_cer = a+b+2 for a parameter grid, with the
    explicit all-allowed decomposition checked.
Stdlib only; runs under python -O -W error.
"""
import itertools


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


# ---------- domination numbers (brute force, bitmasks) ----------
def nbmasks(n, edges):
    nb = [0] * n
    for u, v in edges:
        nb[u] |= 1 << v
        nb[v] |= 1 << u
    return nb


def gammas(n, nb):
    """Return (gamma, gamma_cer) by increasing-size subset enumeration."""
    full = (1 << n) - 1
    g = None
    for k in range(1, n + 1):
        for S in itertools.combinations(range(n), k):
            m = 0
            for v in S:
                m |= 1 << v
            dom = m
            for v in S:
                dom |= nb[v]
            if dom != full:
                continue
            if g is None:
                g = k
            out = full & ~m
            if all((nb[v] & out).bit_count() != 1 for v in S):
                return g, k
    raise SystemExit("unreachable")


# ---------- tree DP for gamma / gamma_cer (used for the larger family members) ----------
def tree_dp(n, adj, cert):
    par = [-1] * n
    order = [0]
    seen = [False] * n
    seen[0] = True
    for v in order:
        for w in adj[v]:
            if not seen[w]:
                seen[w] = True
                par[w] = v
                order.append(w)
    INF = 10 ** 9
    f = [None] * n
    for v in reversed(order):
        cur = {(1, 0): 1, (0, 0): 0}
        for c in adj[v]:
            if c == par[v]:
                continue
            new = {}
            for (a, k), val in cur.items():
                for (b, j), cv in f[c].items():
                    if b == 1:
                        if cert and min(2, j + 1 - a) == 1:
                            continue
                    elif not (j == 1 or a == 1):
                        continue
                    key = (a, min(2, k + 1 - b) if a == 1 else max(k, b))
                    if val + cv < new.get(key, INF):
                        new[key] = val + cv
            cur = new
        f[v] = cur
    return min(val for (a, k), val in f[0].items()
               if not (a == 1 and cert and k == 1) and not (a == 0 and k == 0))


# ---------- DD2 decomposition components ----------
def comp_type(vs, edges):
    """'star' (K_{1,n}, n>=2), 'good' (S(cor(H)), H in {K1,K2}), 'bad' (S(cor(H)), |H|>=3) or None."""
    k = len(vs)
    if k < 3:
        return None
    deg = {v: 0 for v in vs}
    adj = {v: [] for v in vs}
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        adj[u].append(v)
        adj[v].append(u)
    if max(deg.values()) == k - 1:
        return "star"
    col = {vs[0]: 0}
    st = [vs[0]]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in col:
                col[y] = 1 - col[x]
                st.append(y)
    for side in (0, 1):
        sub = [v for v in vs if col[v] == side]
        orig = [v for v in vs if col[v] != side]
        # subdivision side: all degree 2; original side contains a leaf of cor(H)
        if all(deg[v] == 2 for v in sub) and any(deg[v] == 1 for v in orig):
            tadj = {v: [] for v in orig}
            for s in sub:
                a, b = adj[s]
                tadj[a].append(b)
                tadj[b].append(a)
            # T' = cor(H) iff every vertex of T' is a leaf or adjacent to a leaf; H = non-leaves
            if all(deg[v] == 1 or any(deg[w] == 1 for w in tadj[v]) for v in orig):
                H = [v for v in orig if deg[v] >= 2]
                return "good" if len(H) <= 2 else "bad"
    return None


def classify(n, es):
    par = list(range(n))

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for u, v in es:
        par[f(u)] = f(v)
    comps, ce = {}, {}
    for v in range(n):
        comps.setdefault(f(v), []).append(v)
    for u, v in es:
        ce.setdefault(f(u), []).append((u, v))
    types = []
    for r, vs in comps.items():
        t = comp_type(vs, ce.get(r, []))
        if t is None:
            return None
        types.append(t)
    return tuple(sorted(types))


def decompositions(n, edges):
    """Yield the omitted edges and component types for each valid forest."""
    degrees = [0] * n
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1
    # Deleting a leaf edge would create a singleton component.
    fixed = [e for e in edges if min(degrees[v] for v in e) == 1]
    optional = [e for e in edges if min(degrees[v] for v in e) > 1]
    for mask in range(1 << len(optional)):
        kept = fixed.copy()
        omitted = []
        for bit, edge in enumerate(optional):
            (omitted if mask >> bit & 1 else kept).append(edge)
        types = classify(n, kept)
        if types is not None:
            yield tuple(omitted), types


def canon(n, E):
    adj = [[] for _ in range(n)]
    for u, v in E:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(a) for a in adj]
    layer = [v for v in range(n) if deg[v] <= 1]
    left = n
    while left > 2:
        left -= len(layer)
        nxt = []
        for v in layer:
            for w in adj[v]:
                deg[w] -= 1
                if deg[w] == 1:
                    nxt.append(w)
        layer = nxt

    def enc(v, p):
        return "(" + "".join(sorted(enc(w, v) for w in adj[v] if w != p)) + ")"
    if len(layer) == 1:
        return enc(layer[0], -1)
    c, d = layer
    return "|".join(sorted((enc(c, d), enc(d, c))))


def tree_layers(limit):
    """Every tree with at least two vertices can be obtained by adding a leaf."""
    layer = [[]]
    for n in range(2, limit + 1):
        unique = {}
        for edges in layer:
            for v in range(n - 1):
                candidate = edges + [(v, n - 1)]
                unique.setdefault(canon(n, candidate), candidate)
        layer = list(unique.values())
        yield n, layer


# ---------- family T(m,a,b) ----------
def family(m, a, b):
    """Star K_{1,m} centre c=0 with leaves 1..m; S(cor(K2)) with u-s-v, a pendant P2-legs at u,
    b at v; extra edge joining c to the leaf of the first u-leg."""
    E = [(0, i) for i in range(1, m + 1)]
    n = m + 1
    u, s, v = n, n + 1, n + 2
    n += 3
    E += [(u, s), (s, v)]
    first = None
    for h, k in ((u, a), (v, b)):
        for _ in range(k):
            x, l = n, n + 1
            n += 2
            E += [(h, x), (x, l)]
            if first is None:
                first = l
    link = (0, first)
    return n, E, link


def main():
    # 1. minimal counterexample
    T12 = [(0, 1), (1, 2), (3, 4), (4, 5), (3, 6), (6, 7), (3, 8), (8, 9), (5, 10), (10, 11), (9, 1)]
    require(gammas(12, nbmasks(12, T12)) == (4, 5), "T12 gamma/gamma_cer")
    require(list(decompositions(12, T12)) == [(((9, 1),), ("good", "star"))],
            "unique omitted edge and component types")
    print("T12: gamma=4, gamma_cer=5, unique decomposition {K_{1,2}, S(cor(K2))}")

    # 2. exhaustive n <= 12
    counts = [1, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551]
    hits = []
    for n, trees in tree_layers(12):
        if n < 3:
            continue
        cnt = 0
        for E in trees:
            cnt += 1
            g, gc = gammas(n, nbmasks(n, E))
            D = [types for _, types in decompositions(n, E)]
            anygood = any("bad" not in d for d in D)
            allgood = bool(D) and all("bad" not in d for d in D)
            if g == gc:
                require(allgood, "equality tree without all-good decomposition n=%d %r" % (n, E))
            elif anygood:
                hits.append((n, E))
        require(cnt == counts[n], "tree count n=%d got %d" % (n, cnt))
        print("n=%2d trees=%4d counterexamples so far=%d" % (n, cnt, len(hits)))
    require(len(hits) == 1 and hits[0][0] == 12, "exactly one counterexample at n<=12")
    n, E = hits[0]
    require(gammas(n, nbmasks(n, E)) == (4, 5), "exhaustive hit gamma")
    require(canon(12, E) == canon(12, T12), "exhaustive hit is T12")

    # 3. family
    for m in range(2, 6):
        for a in range(2, 6):
            for b in range(1, 5):
                n, E, link = family(m, a, b)
                adj = [[] for _ in range(n)]
                for p, q in E + [link]:
                    adj[p].append(q)
                    adj[q].append(p)
                require(tree_dp(n, adj, False) == a + b + 1, "family gamma %r" % ((m, a, b),))
                require(tree_dp(n, adj, True) == a + b + 2, "family gamma_cer %r" % ((m, a, b),))
                require(classify(n, E) == ("good", "star"), "family decomposition %r" % ((m, a, b),))
                if n <= 14:
                    require(gammas(n, nbmasks(n, E + [link])) == (a + b + 1, a + b + 2), "family brute")
    print("family T(m,a,b), 2<=m<=5, 2<=a<=5, 1<=b<=4: gamma=a+b+1, gamma_cer=a+b+2, decomposition allowed")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
