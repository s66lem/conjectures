r"""Verification for Row 68: Chartrand-Salehi-Zhang, Discrete Math. Lett. 17 (2026) 37-44, Problem 3.1.

Claim: every triple (a,b,c) with 2 <= a <= b <= c that is not excluded by Theorem 1.3 of the paper
(i.e. b >= a+1 when a <= 4) is realizable as (gamma_t, gamma_pt, Gamma_pt) of a connected graph.
In particular the four triples (3,4,4), (3,4,5), (4,5,5), (4,5,6) and all triples with
5 <= a <= b <= 2a-2 (and indeed all 5 <= a <= b <= c) are realizable, so the answer to Problem 3.1 is "No".

Checks (stdlib only, safe under python -O):
  1. explicit witnesses for the four exceptional triples, by full 2^n enumeration;
  2. the constructions O, H, Ev, E2, R8, J used in the proof, by exhaustive enumeration over all
     supersets of the support vertices (every total dominating set contains every support vertex);
     the pruned evaluator is cross-checked against full enumeration on small graphs;
  3. a dispatcher construct(a,b,c) covering a grid of parameters.
"""
import sys


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


class Graph:
    def __init__(self):
        self.n = 0
        self.E = []

    def v(self):
        self.n += 1
        return self.n - 1

    def e(self, u, w):
        require(u != w and (u, w) not in self.E and (w, u) not in self.E, "bad edge")
        self.E.append((u, w))

    def leaf(self, u):
        self.e(u, self.v())

    def blade(self, u):
        p, q = self.v(), self.v()
        self.e(u, p)
        self.e(u, q)
        self.e(p, q)

    def adj(self):
        a = [0] * self.n
        for u, w in self.E:
            a[u] |= 1 << w
            a[w] |= 1 << u
        return a


def connected(g):
    a = g.adj()
    seen, stack = 1, [0]
    while stack:
        u = stack.pop()
        new = a[u] & ~seen
        seen |= new
        stack += [w for w in range(g.n) if new >> w & 1]
    return seen == (1 << g.n) - 1


def triple(g, prune=True):
    r"""(gamma_t, gamma_pt, Gamma_pt); gamma_pt = None if no pt-dominating set exists."""
    a = g.adj()
    n = g.n
    edges = g.E
    forced = 0
    if prune:
        for v in range(n):
            if a[v].bit_count() == 1:
                forced |= a[v]
    free = [v for v in range(n) if not forced >> v & 1]
    gt, gp, Gp = None, None, None
    for mask in range(1 << len(free)):
        S = forced
        for i, v in enumerate(free):
            if mask >> i & 1:
                S |= 1 << v
        c = [(a[v] & S).bit_count() for v in range(n)]
        if 0 in c:
            continue
        s = S.bit_count()
        if gt is None or s < gt:
            gt = s
        if all(c[u] != c[w] for u, w in edges):
            if gp is None or s < gp:
                gp = s
            if Gp is None or s > Gp:
                Gp = s
    return gt, gp, Gp


def from_edges(n, E):
    g = Graph()
    g.n = n
    for u, w in E:
        g.e(u, w)
    return g


EXC = {
    (3, 4, 4): (8, [(0, 4), (1, 4), (2, 4), (0, 5), (1, 5), (3, 5), (0, 6), (2, 6), (3, 6), (0, 7), (4, 7), (5, 7), (6, 7)]),
    (3, 4, 5): (9, [(0, 4), (1, 4), (0, 5), (2, 5), (0, 6), (1, 6), (2, 6), (0, 7), (3, 7), (4, 7), (5, 7), (0, 8), (3, 8),
                    (4, 8), (5, 8), (6, 8)]),
    (4, 5, 5): (8, [(0, 4), (1, 5), (0, 6), (1, 6), (2, 6), (0, 7), (1, 7), (3, 7), (6, 7)]),
    (4, 5, 6): (8, [(0, 4), (1, 4), (0, 5), (2, 5), (1, 6), (2, 6), (3, 6), (3, 7), (4, 7), (5, 7)]),
}


def block(k, zB, hub=None, g=None):
    r"""K_{k-1,k} with parts A (k-1) and B (k); a leaf on every core vertex except A[hub];
    t ~ B; z ~ (A minus A[hub]) + B[:zB]."""
    g = g or Graph()
    A = [g.v() for _ in range(k - 1)]
    B = [g.v() for _ in range(k)]
    for x in A:
        for m in B:
            g.e(x, m)
    for u in A + B:
        if hub is None or u != A[hub]:
            g.leaf(u)
    t = g.v()
    for m in B:
        g.e(t, m)
    z = g.v()
    for x in A:
        if hub is None or x != A[hub]:
            g.e(z, x)
    for m in B[:zB]:
        g.e(z, m)
    return g, A, B, t, z


def O(k):
    return block(k, 2)[0]


def H(k, p, q):
    g, A, B, t, z = block(k, 3, hub=0)
    for _ in range(p):
        g.blade(A[0])
    for _ in range(q):
        g.leaf(A[0])
    return g


def Ev(k, p, q):
    g, A, B, t, z = block(k, 3)
    h = g.v()
    for u in A + B + [t]:
        g.e(h, u)
    for _ in range(p):
        g.blade(h)
    for _ in range(q):
        g.leaf(h)
    return g


def E2():
    r"""a = 6 rigid graph: Ev(3,0,1) plus y ~ A + B + t + h."""
    g, A, B, t, z = block(3, 3)
    h = g.v()
    for u in A + B + [t]:
        g.e(h, u)
    g.leaf(h)
    y = g.v()
    for u in A + B + [t, h]:
        g.e(y, u)
    return g


def R8():
    r"""a = 8 rigid graph: core on 8 vertices, a leaf at each, extras y1 ~ {0,1,5,6}, y2 ~ {0,1,2,5,7}."""
    core = [(0, 5), (1, 5), (2, 5), (0, 6), (3, 6), (4, 6), (1, 7), (2, 7), (3, 7), (4, 7)]
    g = Graph()
    F = [g.v() for _ in range(8)]
    for u, w in core:
        g.e(u, w)
    for u in F:
        g.leaf(u)
    for nb in ([0, 1, 5, 6], [0, 1, 2, 5, 7]):
        y = g.v()
        for u in nb:
            g.e(y, u)
    return g


def J(k1, k2):
    r"""O(k1) and O(k2) joined by the edge t1 z2 (requires k1 != k2 + 1)."""
    g, A1, B1, t1, z1 = block(k1, 2)
    g, A2, B2, t2, z2 = block(k2, 2, g=g)
    g.e(t1, z2)
    return g


def construct(a, b, c):
    if a <= 4:
        n, E = EXC[(a, b, c)]
        return from_edges(n, E)
    if b == a and c == a:
        if a % 2:
            return O((a + 1) // 2)
        if a == 6:
            return E2()
        if a == 8:
            return R8()
        return J(3, (a - 4) // 2)
    p, q = b - a, c - b
    return H((a + 1) // 2, p, q) if a % 2 else Ev(a // 2, p, q)


def main():
    for key, (n, E) in EXC.items():
        g = from_edges(n, E)
        require(connected(g), "exceptional witness disconnected %s" % (key,))
        full = triple(g, prune=False)
        require(full == key, "exceptional %s gives %s" % (key, full))
        require(triple(g) == full, "pruning mismatch on %s" % (key,))
    for g in (O(3), H(3, 1, 0), H(3, 0, 1)):
        require(triple(g) == triple(g, prune=False), "pruning mismatch on family graph")
    print("exceptional triples (3,4,4) (3,4,5) (4,5,5) (4,5,6): realized")

    checked = 0
    for a in range(5, 13):
        g = construct(a, a, a)
        require(connected(g), "disconnected (%d,%d,%d)" % (a, a, a))
        require(triple(g) == (a, a, a), "(%d,%d,%d) gives %s" % (a, a, a, triple(g)))
        checked += 1
    for a in range(5, 9):
        for p in range(0, 4):
            for q in range(0, 3):
                if p + q == 0:
                    continue
                g = construct(a, a + p, a + p + q)
                require(connected(g), "disconnected")
                got = triple(g)
                require(got == (a, a + p, a + p + q), "(%d,%d,%d) gives %s" % (a, a + p, a + p + q, got))
                checked += 1
    for k1, k2 in ((3, 3), (3, 4), (4, 4)):
        g = J(k1, k2)
        a = 2 * k1 + 2 * k2 - 2
        require(triple(g) == (a, a, a), "J(%d,%d)" % (k1, k2))
        checked += 1
    print("constructions verified on %d parameter triples" % checked)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
