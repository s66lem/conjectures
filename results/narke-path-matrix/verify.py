"""Path-matrix verifier (stdlib only, exact integer arithmetic).

Disproof of Narke-Malavadkar-Shikare Conjectures 1 and 2 (arXiv:2205.05100v4):
2-connected graphs whose path matrix has more than one positive eigenvalue.

Path matrix: p_uv = max number of internally vertex-disjoint u-v paths (the edge uv,
if present, is one such path), p_uu = 0. Computed by unit-capacity max-flow on the
vertex-split digraph. Positive eigenvalues are counted exactly: P is real symmetric,
so its characteristic polynomial is real-rooted and Descartes' rule of signs is exact.
"""
from collections import deque
import itertools


def req(cond, info=None):
    """Explicit check that survives python -O (asserts would be stripped)."""
    if not cond:
        raise SystemExit("CHECK FAILED: %r" % (info,))


def parse_g6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        bits += [(v >> (5 - i)) & 1 for i in range(6)]
    adj = [set() for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].add(j)
                adj[j].add(i)
            k += 1
    return adj


def max_disjoint(adj, s, t, skip_edge):
    """Max number of internally disjoint s-t paths in G (minus edge st if skip_edge)."""
    n = len(adj)
    # node x -> x_in = 2x, x_out = 2x+1; capacity 1 on x_in->x_out for x != s,t
    cap = {}

    def add(a, b, c):
        cap[(a, b)] = cap.get((a, b), 0) + c
        cap.setdefault((b, a), 0)

    big = n + 5
    for x in range(n):
        add(2 * x, 2 * x + 1, big if x in (s, t) else 1)
        for y in adj[x]:
            if skip_edge and {x, y} == {s, t}:
                continue
            add(2 * x + 1, 2 * y, 1)
    nbr = {}
    for (a, b) in cap:
        nbr.setdefault(a, []).append(b)
    src, snk, flow = 2 * s + 1, 2 * t, 0
    while True:
        par = {src: None}
        q = deque([src])
        while q and snk not in par:
            a = q.popleft()
            for b in nbr.get(a, ()):
                if b not in par and cap[(a, b)] > 0:
                    par[b] = a
                    q.append(b)
        if snk not in par:
            return flow
        b = snk
        while par[b] is not None:
            a = par[b]
            cap[(a, b)] -= 1
            cap[(b, a)] += 1
            b = a
        flow += 1


def path_matrix(adj):
    n = len(adj)
    P = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            k = (1 + max_disjoint(adj, u, v, True)) if v in adj[u] else max_disjoint(adj, u, v, False)
            P[u][v] = P[v][u] = k
    return P


def charpoly(A):
    """Faddeev-LeVerrier; returns coefficients high->low of det(xI - A)."""
    n = len(A)
    c = [0] * (n + 1)
    c[0] = 1
    M = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        for i in range(n):
            M[i][i] += c[k - 1]
        M = [[sum(A[i][l] * M[l][j] for l in range(n))
              for j in range(n)] for i in range(n)]
        tr = sum(M[i][i] for i in range(n))
        req(tr % k == 0)
        c[k] = -tr // k
    return c


def num_positive_roots(c):
    """Exact for real-rooted polynomials (Descartes' rule of signs)."""
    s = [x for x in c if x != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def ppow(p, e):
    r = [1]
    for _ in range(e):
        r = pmul(r, p)
    return r


def join_K2(parts):
    """K2 join disjoint union of cliques of the given sizes. Hubs are vertices 0,1."""
    n = 2 + sum(parts)
    adj = [set() for _ in range(n)]

    def e(a, b):
        adj[a].add(b)
        adj[b].add(a)
    e(0, 1)
    pos = 2
    for q in parts:
        block = list(range(pos, pos + q))
        for a in block:
            e(0, a)
            e(1, a)
        for a, b in itertools.combinations(block, 2):
            e(a, b)
        pos += q
    return adj


def is_biconnected(adj):
    n = len(adj)
    if n < 3:
        return False

    def connected(removed):
        verts = [x for x in range(n) if x != removed]
        seen = {verts[0]}
        st = [verts[0]]
        while st:
            a = st.pop()
            for b in adj[a]:
                if b != removed and b not in seen:
                    seen.add(b)
                    st.append(b)
        return len(seen) == len(verts)
    return connected(None) and all(connected(r) for r in range(n))


def canon(adj):
    """Canonical form via permutations respecting a refined degree partition."""
    n = len(adj)
    key = [(len(adj[x]), tuple(sorted(len(adj[y]) for y in adj[x]))) for x in range(n)]
    classes = {}
    for x in range(n):
        classes.setdefault(key[x], []).append(x)
    order = sorted(classes)
    best = None
    for combo in itertools.product(*(itertools.permutations(classes[k]) for k in order)):
        perm = [x for grp in combo for x in grp]
        pos = {x: i for i, x in enumerate(perm)}
        code = tuple(sorted((min(pos[a], pos[b]), max(pos[a], pos[b])) for a in range(n) for b in adj[a] if a < b))
        if best is None or code < best:
            best = code
    return (tuple(order), best)


def check_split_family():
    """G_m = K2 join (complement of K_m): 2-connected; >1 positive path eigenvalue iff m >= 5."""
    for m in range(1, 13):
        adj = join_K2([1] * m)
        n = m + 2
        req(is_biconnected(adj))
        P = path_matrix(adj)
        for u in range(n):
            for v in range(n):
                if u == v:
                    exp = 0
                elif {u, v} == {0, 1}:
                    exp = n - 1
                else:
                    exp = 2
                req(P[u][v] == exp, (m, u, v, P[u][v], exp))
        cp = charpoly(P)
        exp_cp = pmul(pmul(ppow([1, 2], m - 1), [1, m + 1]), [1, -(3 * m - 1), 2 * (m * m - 4 * m - 1)])
        req(cp == exp_cp, (m, cp, exp_cp))
        npos = num_positive_roots(cp)
        req(npos == (2 if m >= 5 else 1), (m, npos))
        # 2-dim positive-definite certificate on span{e_0+e_1, 1_L}
        x = [1, 1] + [0] * m
        y = [0, 0] + [1] * m

        def form(a, b):
            return sum(a[i] * P[i][j] * b[j] for i in range(n) for j in range(n))
        g = [[form(x, x), form(x, y)], [form(y, x), form(y, y)]]
        req(g == [[2 * (m + 1), 4 * m], [4 * m, 2 * m * (m - 1)]])
        det = g[0][0] * g[1][1] - g[0][1] ** 2
        req(det == 4 * m * (m * m - 4 * m - 1))
        req((det > 0) == (m >= 5))
    print("[ok] split family: path matrices, characteristic polynomials and Gram certificates for m=1..12")


def check_clique_family():
    """G = K2 join tK_q: at least t positive path eigenvalues when q >= 3."""
    for q in range(1, 5):
        for t in range(2, 6 if q <= 2 else 5):
            adj = join_K2([q] * t)
            n = 2 + t * q
            req(is_biconnected(adj))
            P = path_matrix(adj)
            blk = [None, None] + [i for i in range(t) for _ in range(q)]
            for u in range(n):
                for v in range(n):
                    if u == v:
                        exp = 0
                    elif {u, v} == {0, 1}:
                        exp = n - 1
                    elif u < 2 or v < 2 or blk[u] == blk[v]:
                        exp = q + 1
                    else:
                        exp = 2
                    req(P[u][v] == exp, (q, t, u, v))
            cp = charpoly(P)
            T = (n - 1) + (q * q - 1 + 2 * q * (t - 1))
            D = (n - 1) * (q * q - 1 + 2 * q * (t - 1)) - 2 * t * q * (q + 1) ** 2
            exp_cp = pmul(pmul(pmul(ppow([1, q + 1], t * (q - 1)), [1, n - 1]),
                               ppow([1, -(q * q - 2 * q - 1)], t - 1)), [1, -T, D])
            req(cp == exp_cp, (q, t))
            npos = num_positive_roots(cp)
            req(npos == (t - 1 if q >= 3 else 0) + 1 + (1 if D > 0 else 0), (q, t, npos))
            if q >= 3:
                req(npos >= t)
    print("[ok] clique family: path matrices and characteristic polynomials for q=1..4; positive count >= t for q=3,4 and t=2..4")


def extend(adj, mask):
    """Attach a new labeled vertex to an arbitrary subset of older vertices."""
    n = len(adj)
    neighbors = {i for i in range(n) if mask & (1 << i)}
    return [old | ({n} if i in neighbors else set()) for i, old in enumerate(adj)] + [neighbors]


def check_exhaustive():
    # Restriction to the first n-1 vertices and relabeling prove inductively
    # that one-vertex extensions exhaust the isomorphism classes.
    representatives = [[]]
    failures = set()
    for n in range(1, 8):
        unique = {}
        for base in representatives:
            for mask in range(1 << (n - 1)):
                graph = extend(base, mask)
                # Only the final level can discard graphs before extension.
                if n == 7 and not is_biconnected(graph):
                    continue
                key = canon(graph)
                if key not in unique:
                    unique[key] = graph
        representatives = list(unique.values())
        count = 0
        for key, graph in unique.items():
            if not is_biconnected(graph):
                continue
            count += 1
            positive = num_positive_roots(charpoly(path_matrix(graph)))
            if positive != 1:
                req(n == 7 and positive == 2, (n, key, positive))
                failures.add(key)
        req(count == [0, 0, 0, 1, 3, 10, 56, 468][n], (n, count))
    req(failures == {canon(join_K2([1] * 5)), canon(parse_g6("FQjVo"))})
    print("[ok] exhaustive orders 3..7: 1, 3, 10, 56, 468 two-connected classes;")
    print("     no counterexample through order 6; exactly two at order 7, each with two positive eigenvalues")


if __name__ == "__main__":
    check_split_family()
    check_clique_family()
    check_exhaustive()
    print("ALL CHECKS PASSED")
