r"""Finite checks for Bozeman's tree cover conjecture (AJC 92 (2025) 96-115, Conjecture 3.3).

Theorem checked: a connected graph on n vertices with girth >= g (g >= 3) has a partition
into at most ceil(n/(g-1)) vertex sets each inducing a tree; g = 4 is Conjecture 3.3.
The partition is the normal-spanning-tree cutting construction from PROOF.md.

Checks use require() rather than assert so that `python -O` keeps them.
"""
import itertools
import random
import sys
from functools import lru_cache


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(a, b):
    return -(-a // b)


def is_connected(n, adj, verts=None):
    verts = set(range(n)) if verts is None else set(verts)
    if not verts:
        return True
    start = next(iter(verts))
    seen = {start}
    stack = [start]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w in verts and w not in seen:
                seen.add(w)
                stack.append(w)
    return seen == verts


def girth(n, adj):
    best = None
    for s in range(n):
        dist = {s: 0}
        par = {s: -1}
        queue = [s]
        for v in queue:
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    par[w] = v
                    queue.append(w)
                elif par[v] != w:
                    c = dist[v] + dist[w] + 1
                    if best is None or c < best:
                        best = c
    return best  # None for forests


def induces_tree(adj, part):
    part = set(part)
    edges = sum(1 for v in part for w in adj[v] if w in part) // 2
    return edges == len(part) - 1 and is_connected(len(adj), adj, part)


def normal_spanning_tree(n, adj, root):
    """Iterative DFS. Returns parent, depth; every edge joins tree-comparable vertices."""
    parent = {root: None}
    depth = {root: 0}
    stack = [(root, iter(sorted(adj[root])))]
    while stack:
        v, it = stack[-1]
        for w in it:
            if w not in parent:
                parent[w] = v
                depth[w] = depth[v] + 1
                stack.append((w, iter(sorted(adj[w]))))
                break
        else:
            stack.pop()
    return parent, depth


def ancestors(parent, v):
    out = []
    while v is not None:
        out.append(v)
        v = parent[v]
    return out


def check_normal(n, adj, parent):
    anc = {v: set(ancestors(parent, v)) for v in range(n)}
    for v in range(n):
        for w in adj[v]:
            require(v in anc[w] or w in anc[v], "DFS tree not normal")


def tree_partition(n, adj, g, root=0):
    """Cut construction: parts are subtrees of height <= g-2 of a normal spanning tree."""
    h = g - 2
    parent, depth = normal_spanning_tree(n, adj, root)
    check_normal(n, adj, parent)
    children = {v: [] for v in range(n)}
    for v, p in parent.items():
        if p is not None:
            children[p].append(v)
    alive = set(range(n))
    parts = []
    while True:
        d = max(depth[v] for v in alive)
        if d <= h:
            parts.append(set(alive))
            return parts
        leaf = max(sorted(alive), key=lambda v: depth[v])
        u = leaf
        for _ in range(h):
            u = parent[u]
        sub, stack = {u}, [u]
        while stack:
            x = stack.pop()
            for c in children[x]:
                if c in alive:
                    sub.add(c)
                    stack.append(c)
        require(len(sub) >= g - 1, "cut part smaller than g-1")
        parts.append(sub)
        alive -= sub


def check_partition(n, adj, g, root=0):
    parts = tree_partition(n, adj, g, root)
    require(sorted(v for p in parts for v in p) == list(range(n)), "not a partition")
    for p in parts:
        require(induces_tree(adj, p), "part does not induce a tree")
    require(len(parts) <= ceil_div(n, g - 1),
            "too many parts: %d > ceil(%d/%d)" % (len(parts), n, g - 1))
    return len(parts)


def tree_cover_number(n, adj):
    """Exact T(G) by memoised search over induced trees containing the lowest vertex."""
    am = [sum(1 << w for w in adj[v]) for v in range(n)]
    trees = set()

    def grow(t, low):
        if t in trees:
            return
        trees.add(t)
        nb, s = 0, t
        while s:
            b = s & -s
            nb |= am[b.bit_length() - 1]
            s ^= b
        s = nb & ~t
        while s:
            b = s & -s
            s ^= b
            i = b.bit_length() - 1
            if i > low and bin(am[i] & t).count("1") == 1:
                grow(t | b, low)

    for i in range(n):
        grow(1 << i, i)
    by_low = {}
    for t in trees:
        by_low.setdefault((t & -t).bit_length() - 1, []).append(t)

    @lru_cache(maxsize=None)
    def f(s):
        if s == 0:
            return 0
        low = (s & -s).bit_length() - 1
        return min(1 + f(s & ~t) for t in by_low[low] if t & s == t)

    return f((1 << n) - 1)


def adj_from_edges(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def exhaustive(nmax):
    """All labelled graphs on n <= nmax vertices: algorithm bound and exact T(G) bound."""
    tri_free_max = {}
    for n in range(1, nmax + 1):
        pairs = list(itertools.combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            adj = adj_from_edges(n, edges)
            if not is_connected(n, adj):
                continue
            gi = girth(n, adj)
            gmax = n + 1 if gi is None else gi
            t = tree_cover_number(n, adj)
            for g in range(3, gmax + 1):
                check_partition(n, adj, g)
                require(t <= ceil_div(n, g - 1), "exact T exceeds bound")
            if gi is None or gi >= 4:
                tri_free_max[n] = max(tri_free_max.get(n, 0), t)
    for n, t in tri_free_max.items():
        require(n < 4 or t == ceil_div(n, 3), "triangle-free max T(n) != ceil(n/3) at n=%d" % n)
    return tri_free_max


def random_girth_graph(n, g, rng, extra):
    """Random spanning tree plus random edges that keep girth >= g."""
    edges = [(rng.randrange(i), i) for i in range(1, n)]
    adj = adj_from_edges(n, edges)
    for _ in range(extra):
        a, b = rng.sample(range(n), 2)
        if b in adj[a]:
            continue
        dist = {a: 0}
        queue = [a]
        for v in queue:
            if dist[v] >= g - 2:
                continue
            for w in adj[v]:
                if w not in dist:
                    dist[w] = dist[v] + 1
                    queue.append(w)
        if b in dist and dist[b] <= g - 2:
            continue
        adj[a].add(b)
        adj[b].add(a)
    return adj


def bouquet(g, k, s):
    """k cycles C_g sharing vertex 0, plus a pendant path of s vertices at 0."""
    edges, nxt = [], 1
    for _ in range(k):
        cyc = [0] + list(range(nxt, nxt + g - 1))
        nxt += g - 1
        edges += [(cyc[i], cyc[(i + 1) % g]) for i in range(g)]
    prev = 0
    for _ in range(s):
        edges.append((prev, nxt))
        prev, nxt = nxt, nxt + 1
    return nxt, adj_from_edges(nxt, edges)


def main():
    rng = random.Random(131)
    mx = exhaustive(6)
    print("exhaustive n<=6: bound holds for every g <= girth; triangle-free max T =", mx)

    count = 0
    for g in range(3, 8):
        for _ in range(300):
            n = rng.randrange(2, 90)
            adj = random_girth_graph(n, g, rng, rng.randrange(0, 3 * n))
            gi = girth(n, adj)
            require(gi is None or gi >= g, "generator broke girth")
            check_partition(n, adj, g, root=rng.randrange(n))
            count += 1
    print("random: %d graphs (g=3..7, n<90) partitioned within ceil(n/(g-1))" % count)

    for g in range(3, 8):
        for k in range(0, 4):
            for s in range(0, g - 1):
                n, adj = bouquet(g, k, s)
                if n > 18 or n < 1:
                    continue
                gi = girth(n, adj)
                require(not k or gi == g, "bouquet girth")
                t = tree_cover_number(n, adj)
                require(t == ceil_div(n, g - 1),
                        "bouquet not sharp g=%d k=%d s=%d: T=%d" % (g, k, s, t))
                check_partition(n, adj, g)
    print("sharpness: bouquets of C_g (+ pendant path) attain T = ceil(n/(g-1)) for n <= 18")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
