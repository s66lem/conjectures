r"""Verifier for Erskine-Griggs-Lewis-Tuite, Problem 6.9 (Ars Math. Contemp. 26 (2026) #P3.09).

Claim: for d >= 0, b in {d, d+1}, 5 <= r <= 9 the graph ring(B0, K^b, C, F_r, K^d) (K = K5 - e,
F_r = C_r(1,2) - {0,1}) is simple, 4-regular, has no cut vertex, has order 10 + 5(b+d) + r, and
has no pair of avoiding Eulerian circuits from s = alpha(B0). These orders are all n >= 15.

The graph is built with the labelling of the Lean file (RStep below), which is checked to be
isomorphic to the block-ring description. Checks:
 1. structure: simple, 4-regular, order, Hamiltonian cycle 0..n-1, no cut vertex (d <= 3);
 2. isomorphism with ring(B0, K^b, C, F_r, K^d) built from blocks (d <= 3);
 3. the four two-edge cuts used in the proof have the stated boundary edges (d <= 3);
 4. K5 - e rigidity lemma, exhaustively;
 5. random Eulerian circuits: visits to each cut set form one interval of length 2|S|;
 6. timing 9 + 10(b-d) - 2r in [-9, 9] and coverage of every n in 15..2000;
 7. exhaustive joint search: no avoiding pair at s for n = 15, 16, 20; positive control C10(2,3).
Run: python -O -W error verify.py
"""
import itertools
import random
import sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def rstep(K, r, u, v):
    """Directed edge relation of the Lean file (ringGraphK K r)."""
    return ((v == u + 1 and v < K + r) or (u == 0 and v == K + r - 1 and 0 < v)
            or (v < K and v == u + 2 and u % 5 <= 2) or (v < K and v == u + 3 and u % 5 <= 1)
            or (K + 1 <= u and u + 4 <= K + r and v == u + 2)
            or (5 <= r and u == K and v == K + r - 2) or (5 <= r and u == K and v == K + r - 3)
            or (5 <= r and u == K + 1 and v == K + r - 1)
            or (5 <= r and u == K + 2 and v == K + r - 1))


def lean_graph(b, d, r):
    K = 10 + 5 * (b + d)
    n = K + r
    adj = {u: set() for u in range(n)}
    for u in range(n):
        for v in range(n):
            if u != v and (rstep(K, r, u, v) or rstep(K, r, v, u)):
                adj[u].add(v)
    return n, adj


def block_ring(b, d, r):
    """ring(B0, K^b, C, F_r, K^d) from blocks; vertices (block index, local label)."""
    def k5e():
        return [(i, j) for i, j in itertools.combinations(range(5), 2) if (i, j) != (0, 1)], 0, 1

    def filler():
        es = {frozenset((i, (i + g) % r)) for i in range(r) for g in (1, 2)}
        es.discard(frozenset((0, 1)))
        return [tuple(e) for e in es], 0, 1
    blocks = [k5e()] + [k5e() for _ in range(b)] + [k5e(), filler()] + [k5e() for _ in range(d)]
    adj = {}
    for bi, (es, _, _) in enumerate(blocks):
        for x, y in es:
            adj.setdefault((bi, x), set()).add((bi, y))
            adj.setdefault((bi, y), set()).add((bi, x))
    for bi in range(len(blocks)):
        u = (bi, blocks[bi][2])
        v = ((bi + 1) % len(blocks), blocks[(bi + 1) % len(blocks)][1])
        adj[u].add(v)
        adj[v].add(u)
    return adj


def relabel(b, d, r):
    """Map from Lean labels to (block index, local label) of block_ring."""
    K = 10 + 5 * (b + d)
    k5 = {0: 0, 1: 2, 2: 3, 3: 4, 4: 1}  # Lean alpha=0, omega=4; block alpha=0, omega=1
    f = {}
    for j in range(K // 5):
        # Lean block j: K^d for j < d, B0 at d, K^b, then C; block_ring order B0, K^b, C, F, K^d
        bi = j - d if j >= d else b + 3 + j
        for i in range(5):
            f[5 * j + i] = (bi, k5[i])
    for i in range(r):
        f[K + i] = (b + 2, 0 if i == 0 else (1 if i == r - 1 else i + 1))
    return f


def connected(verts, adj):
    verts = set(verts)
    if not verts:
        return True
    start = next(iter(verts))
    seen, stack = {start}, [start]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y in verts and y not in seen:
                seen.add(y)
                stack.append(y)
    return seen == verts


def params(dmax):
    for d in range(dmax + 1):
        for b in (d, d + 1):
            for r in range(5, 10):
                yield b, d, r


def boundary(adj, S):
    return {(u, v) for u in S for v in adj[u] if v not in S}


def cut_sets(b, d, r):
    K = 10 + 5 * (b + d)
    n = K + r
    P = n - 1 if d == 0 else 5 * d - 1
    s = 5 * d
    out = {
        "T": ({u for u in range(n) if not 5 * d <= u < 5 * d + 5}, {(P, s), (s + 5, s + 4)}),
        "T'": ({u for u in range(n) if not 5 * d <= u < K - 5}, {(P, s), (K - 5, K - 6)}),
        "S_R": ({u for u in range(n) if not 5 * d <= u < K}, {(P, s), (K, K - 1)}),
        "C": ({u for u in range(n) if K - 5 <= u < K}, {(K - 5, K - 6), (K - 1, K)}),
    }
    return out


def euler_random(adj, s, rng):
    """Random Eulerian circuit from s (Hierholzer with shuffled neighbours)."""
    used = set()
    nbrs = {u: sorted(adj[u]) for u in adj}
    for u in nbrs:
        rng.shuffle(nbrs[u])
    stack, circ = [s], []
    while stack:
        u = stack[-1]
        for v in nbrs[u]:
            e = frozenset((u, v))
            if e not in used:
                used.add(e)
                stack.append(v)
                break
        else:
            circ.append(stack.pop())
    return circ[::-1]


def avoiding_pair_exists(adj, s):
    """Exhaustive synchronous search for two avoiding Eulerian circuits from s."""
    edges = sorted({tuple(sorted((u, v))) for u in adj for v in adj[u]})
    eid = {e: i for i, e in enumerate(edges)}
    inc = {u: [(v, eid[tuple(sorted((u, v)))]) for v in sorted(adj[u])] for u in adj}
    m = len(edges)
    full = (1 << m) - 1
    fail = set()

    def traversable(p, used):
        un = full & ~used
        if not un:
            return True
        seen, stack, got = {p}, [p], 0
        while stack:
            x = stack.pop()
            for y, e in inc[x]:
                if (un >> e) & 1:
                    got |= 1 << e
                    if y not in seen:
                        seen.add(y)
                        stack.append(y)
        return got == un

    def dfs(t, p1, p2, u1, u2):
        if t == m:
            return True
        key = (p1, p2, u1, u2)
        if key in fail:
            return False
        for q1, e1 in inc[p1]:
            if (u1 >> e1) & 1:
                continue
            n1 = u1 | (1 << e1)
            if t + 1 < m and not traversable(q1, n1):
                continue
            for q2, e2 in inc[p2]:
                if (u2 >> e2) & 1 or (t == 0 and e2 <= e1):
                    continue
                if t + 1 < m and (q1 == q2 or q2 in adj[q1]):
                    continue
                n2 = u2 | (1 << e2)
                if t + 1 < m and not traversable(q2, n2):
                    continue
                if dfs(t + 1, q1, q2, n1, n2):
                    return True
        fail.add(key)
        return False

    return dfs(0, s, s, 0, 0)


def main():
    for b, d, r in params(3):
        n, adj = lean_graph(b, d, r)
        require(n == 10 + 5 * (b + d) + r, "order")
        require(all(u not in adj[u] for u in adj), "loopless")
        require(all(len(adj[u]) == 4 for u in adj), f"4-regular G({b},{d},{r})")
        require(all((u + 1) % n in adj[u] for u in range(n)), "Hamiltonian cycle 0..n-1")
        require(connected(range(n), adj), "connected")
        require(all(connected([w for w in range(n) if w != v], adj) for v in range(n)),
                "no cut vertex")
        ring = block_ring(b, d, r)
        f = relabel(b, d, r)
        require(sorted(f.values()) == sorted(ring), "relabel is a bijection")
        require(all({f[v] for v in adj[u]} == ring[f[u]] for u in adj), "isomorphism")
        require(f[5 * d] == (0, 0), "s = alpha(B0)")
        for name, (S, bd) in cut_sets(b, d, r).items():
            require(boundary(adj, S) == bd, f"boundary of {name} in G({b},{d},{r})")
    print("structure, isomorphism with ring(B0,K^b,C,F_r,K^d), cut boundaries ok: d <= 3")

    k5 = {(i, j) for i in range(5) for j in range(5) if i != j and {i, j} != {0, 4}}
    for i, i2, j, j2 in itertools.product(range(5), repeat=4):
        if (i, i2) in k5 and (j, j2) in k5 and i != j and (i, j) not in k5:
            require(i2 == j2 or (i2, j2) in k5, "K5-e rigidity")
    print("K5-e rigidity ok")

    rng = random.Random(172)
    for b, d, r in params(2):
        n, adj = lean_graph(b, d, r)
        s = 5 * d
        sets = cut_sets(b, d, r)
        for _ in range(20):
            c = euler_random(adj, s, rng)
            m = len(c) - 1
            require(m == 2 * n and c[0] == c[-1] == s, "Euler circuit length 2n")
            for S, _ in sets.values():
                times = [t for t in range(m + 1) if c[t] in S]
                require(times == list(range(times[0], times[0] + 2 * len(S))),
                        "two-edge cut visit is one interval of length 2|S|")
    print("two-edge cut lemma ok on random Eulerian circuits (d <= 2)")

    for d in range(200):
        for b in (d, d + 1):
            for r in range(5, 10):
                x, y = 10 * b + 10, 10 * d + 2 * r + 1
                require(-9 <= x - y <= 9, "timing window")
    orders = {10 + 5 * (b + d) + r for b, d, r in params(400)}
    require(min(orders) == 15 and all(n in orders for n in range(15, 2001)), "coverage")
    print("timing + coverage ok: every n in 15..2000")

    for b, d, r in ((0, 0, 5), (0, 0, 6), (1, 0, 5)):
        n, adj = lean_graph(b, d, r)
        require(not avoiding_pair_exists(adj, 5 * d), f"G({b},{d},{r}) avoiding pair at s")
        print(f"exhaustive: G({b},{d},{r}) (n={n}) has no avoiding pair at s")
    circ = {u: {(u + g) % 10 for g in (2, 3, -2, -3)} for u in range(10)}
    require(avoiding_pair_exists(circ, 0), "positive control C10(2,3)")
    print("positive control ok: C10(2,3) has avoiding circuits at 0")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
