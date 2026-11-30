r"""Standalone checks for the disproof of Conjecture 4.3 (arXiv Conjecture 10) of Imrich,
Kalinowski, Lehner, Pilsniak and Stawiski, Ars Math. Contemp., doi:10.26493/1855-3974.3485.2c5,
arXiv:2506.14402.

1. Brute force on all trees with n <= 9 vertices: T is 2-distinguishable iff mu(x) <= a(T_x, x)
   for every vertex w and neighbour x (Theorem 2; for finite trees this is Conjecture 4.3).
2. The Polat-Sabidussi product formula a(T, w) = 2 prod binom(a(x), mu(x)) agrees with brute force
   on every rooting of every tree with n <= 9. It is then used on the truncations Y_N, T_N.
3. Truncations of the counterexample: a(Y_N, x) = 2 (brute force N <= 2, formula N <= 6);
   a(T_N, w) = 0; the finite clause of the conjecture holds on every lobe of T_N that contains no
   copy root (exactly the finite lobes of T); T_1 has no distinguishing set.

Stdlib only. Run: python -O -W error verify.py
"""
import sys
from math import comb


def require(cond, msg):
    if not cond:
        sys.exit("FAIL: " + msg)


def automorphisms(adj, fixed=()):
    """All automorphisms of a small graph (dict v -> set) fixing each vertex in `fixed`."""
    vs = sorted(adj)
    out = []
    img = {v: v for v in fixed}
    used = set(img.values())
    order = list(fixed) + [v for v in vs if v not in fixed]

    def bt(i):
        if i == len(order):
            out.append(dict(img))
            return
        v = order[i]
        if v in img:
            if all(img[v] in adj[img[u]] for u in adj[v] if u in img and order.index(u) < i):
                bt(i + 1)
            return
        for c in vs:
            if c in used or len(adj[c]) != len(adj[v]):
                continue
            ok = True
            for u in adj[v]:
                if u in img and order.index(u) < i and img[u] not in adj[c]:
                    ok = False
                    break
            if ok:
                for u in vs:
                    if u in img and order.index(u) < i and u not in adj[v] and img[u] in adj[c]:
                        ok = False
                        break
            if ok:
                img[v] = c
                used.add(c)
                bt(i + 1)
                del img[v]
                used.discard(c)

    bt(0)
    return out


def distinguishing_count(adj, fixed=()):
    """(number of distinguishing subsets, |Aut|); a = count / |Aut| since the action is regular."""
    auts = [g for g in automorphisms(adj, fixed) if any(g[v] != v for v in g)]
    vs = sorted(adj)
    cnt = 0
    for mask in range(1 << len(vs)):
        s = {vs[i] for i in range(len(vs)) if mask >> i & 1}
        if all({g[v] for v in s} != s for g in auts):
            cnt += 1
    return cnt, len(auts) + 1


def lobe(adj, w, x):
    """Component of T - wx containing x, as an adjacency dict."""
    seen, stack = {x}, [x]
    while stack:
        u = stack.pop()
        for y in adj[u]:
            if y not in seen and not (u == x and y == w):
                seen.add(y)
                stack.append(y)
    return {u: adj[u] & seen for u in seen}


def canon(adj, r, parent=None):
    return "(" + "".join(sorted(canon(adj, c, r) for c in adj[r] if c != parent)) + ")"


def mu(adj, w, x):
    cx = canon(adj, x, w)
    return sum(canon(adj, y, w) == cx for y in adj[w])


def a_formula(adj, r, parent=None, memo=None):
    """Polat-Sabidussi Theorem 2.1 for finite rooted trees."""
    memo = {} if memo is None else memo
    key = canon(adj, r, parent)
    if key in memo:
        return memo[key]
    classes = {}
    for c in adj[r]:
        if c != parent:
            classes.setdefault(canon(adj, c, r), []).append(c)
    val = 2
    for cs in classes.values():
        val *= comb(a_formula(adj, cs[0], r, memo), len(cs))
    memo[key] = val
    return val


def trees(nmax):
    """Non-isomorphic free trees by leaf extension, deduplicated by centre canonical form."""
    def free_canon(adj):
        best = None
        for r in adj:
            c = canon(adj, r)
            best = c if best is None or c < best else best
        return best
    level = {free_canon({0: set()}): {0: set()}}
    yield {0: set()}
    for n in range(2, nmax + 1):
        nxt = {}
        for t in level.values():
            for v in t:
                u = {k: set(s) for k, s in t.items()}
                u[n - 1] = {v}
                u[v].add(n - 1)
                nxt.setdefault(free_canon(u), u)
        level = nxt
        yield from level.values()


def part1_and_2():
    ntrees = 0
    for t in trees(9):
        ntrees += 1
        cnt, _ = distinguishing_count(t)
        two_dist = cnt > 0
        cond = True
        for w in t:
            for x in t[w]:
                L = lobe(t, w, x)
                c, g = distinguishing_count(L, (x,))
                require(c % g == 0, "regular action")
                a = c // g
                require(a % 2 == 0, "finite rooted a even")
                require(a == a_formula(L, x), "formula vs brute force")
                if mu(t, w, x) > a:
                    cond = False
        require(two_dist == cond, "corrected characterisation on tree %r" % t)
        for r in t:  # formula on every rooting of the whole tree as well
            c, g = distinguishing_count(t, (r,))
            require(c // g == a_formula(t, r), "formula on rooted tree")
    require(ntrees == 1 + 1 + 1 + 2 + 3 + 6 + 11 + 23 + 47, "tree count n<=9")
    return ntrees


def build_T(N, copies):
    """w = 0 joined to `copies` roots x_i; x_i carries, for n = 1..N, 2^n pendant paths on n vertices."""
    adj = {0: set()}
    nxt = 1
    roots = []

    def add(u, v):
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    for _ in range(copies):
        x = nxt
        nxt += 1
        roots.append(x)
        add(0, x)
        for n in range(1, N + 1):
            for _ in range(2 ** n):
                prev = x
                for _ in range(n):
                    add(prev, nxt)
                    prev = nxt
                    nxt += 1
    return adj, roots


def part3():
    for N in (1, 2):
        Y, (x,) = build_T(N, 1)
        del Y[0]
        Y[x].discard(0)
        c, g = distinguishing_count(Y, (x,))
        require(c // g == 2, "brute a(Y_%d)=2" % N)
    for N in range(1, 7):
        T, roots = build_T(N, 3)
        Y = lobe(T, 0, roots[0])
        require(a_formula(Y, roots[0]) == 2, "a(Y_N)=2")
        require(a_formula(T, 0) == 0, "a(T_N,w)=0")
        for w in T:
            for x in T[w]:
                L = lobe(T, w, x)
                if any(r in L for r in roots):
                    continue  # infinite in the limit: mu <= |V(T)| = aleph_0 < 2^aleph_0
                require(mu(T, w, x) <= a_formula(L, x), "finite clause on T_%d" % N)
    # T_1 brute force: not 2-distinguishable (10 vertices)
    T, _ = build_T(1, 3)
    require(distinguishing_count(T)[0] == 0, "T_1 not 2-distinguishable")


if __name__ == "__main__":
    n = part1_and_2()
    part3()
    print("%d trees with n<=9 match the corrected characterisation; product formula validated" % n)
    print("a(Y_N)=2, a(T_N,w)=0, finite clause holds on truncations, T_1 not 2-distinguishable")
    print("ALL CHECKS PASSED")
