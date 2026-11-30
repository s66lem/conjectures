r"""Verification for Erskine-Griggs-Lewis-Tuite, Ars Math. Contemp. 26 (2026) #P3.09, Problem 6.8.

Theorem. Gamma(a,b,c) (n-cycle u A v B w C u plus triangle chords uv, vw, wu; a,b,c >= 1 internal
vertices) is doubly Eulerian iff a, b, c are even, min >= 4 and max - min <= 2.

Checks (explicit `require`, so they survive `python -O`):
  1. exhaustive brute force over all Gamma(a,b,c) with n <= N_BRUTE, all parities;
  2. the explicit circuit pairs of the proof (start u, start A_i with i < a/2, start A_{a/2})
     are avoiding for every (a,b,c) in the region with max <= M_TABLE, by direct simulation;
  3. the three exceptional graphs (2,2,2), (2,2,4), (2,4,4) are not doubly Eulerian (Lemma N2),
     and the joint search from the start vertices used in the Lean file dies before time m;
  4. the closed-form label sequences wU1, wU2, wA1, wA2, wH1, wH2 of the Lean file are Eulerian
     circuits (all 1 <= a, b, c <= 12) and avoiding in the region.
"""
import itertools

N_BRUTE = 39
M_TABLE = 40


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def gamma(a, b, c):
    """Return (adj, m, name) for Gamma(a,b,c). Vertex names: 'u','v','w', ('A',i), ('B',i), ('C',i)."""
    adj = {}

    def add(p, q):
        adj.setdefault(p, []).append(q)
        adj.setdefault(q, []).append(p)

    m = 0
    for x, y, X, k in (('u', 'v', 'A', a), ('v', 'w', 'B', b), ('w', 'u', 'C', c)):
        seq = [x] + [(X, i) for i in range(1, k + 1)] + [y]
        for p, q in zip(seq, seq[1:]):
            add(p, q); m += 1
        add(x, y); m += 1  # chord
    return adj, m


def circuits(adj, m, s):
    out, used, walk = [], set(), [s]

    def dfs(v):
        if len(walk) == m + 1:
            if v == s:
                out.append(tuple(walk))
            return
        for w in adj[v]:
            e = frozenset((v, w))
            if e not in used:
                used.add(e); walk.append(w)
                dfs(w)
                walk.pop(); used.discard(e)
    dfs(s)
    return out


def avoiding(c1, c2, adj):
    if len(c1) != len(c2) or c1[0] != c2[0] or c1[-1] != c2[-1]:
        return False
    for x, y in zip(c1[1:-1], c2[1:-1]):
        if x == y or y in adj[x]:
            return False
    return True


def is_eulerian_circuit(walk, adj, m, s):
    if walk[0] != s or walk[-1] != s or len(walk) != m + 1:
        return False
    es = [frozenset(p) for p in zip(walk, walk[1:])]
    if any(q not in adj[p] for p, q in zip(walk, walk[1:])):
        return False
    return len(set(es)) == m


def doubly(a, b, c):
    adj, m = gamma(a, b, c)
    for s in adj:
        cs = circuits(adj, m, s)
        if not any(avoiding(cs[i], cs[j], adj) for i in range(len(cs)) for j in range(i + 1, len(cs))):
            return False
    return True


def predicted(a, b, c):
    t = (a, b, c)
    return all(x % 2 == 0 for x in t) and min(t) >= 4 and max(t) - min(t) <= 2


# ---------- explicit constructions from the proof ----------
SEG = {  # super-edge -> (endpoint1, endpoint2, path letter or None for chord)
    'A': ('u', 'v', 'A'), 'B': ('v', 'w', 'B'), 'C': ('w', 'u', 'C'),
    'al': ('u', 'v', None), 'be': ('v', 'w', None), 'ga': ('w', 'u', None),
}


def traverse(a, b, c, x, name):
    """Vertex list (excluding x) when traversing super-edge `name` starting from branch vertex x."""
    p, q, X = SEG[name]
    y = q if x == p else p
    require(x in (p, q), f"{name} not incident to {x}")
    if X is None:
        return [y], y
    k = {'A': a, 'B': b, 'C': c}[X]
    inner = [(X, i) for i in range(1, k + 1)]
    if x != p:
        inner.reverse()
    return inner + [y], y


def build(a, b, c, start, first, seq, last_to):
    """start: branch vertex or ('A', i). first: branch vertex the walker heads to along A (if interior).
    seq: super-edges between branch vertices. Returns the walk."""
    if isinstance(start, str):
        walk, cur = [start], start
    else:
        i = start[1]
        walk = [start]
        if first == 'u':
            walk += [('A', j) for j in range(i - 1, 0, -1)] + ['u']
        else:
            walk += [('A', j) for j in range(i + 1, a + 1)] + ['v']
        cur = first
    for nm in seq:
        vs, cur = traverse(a, b, c, cur, nm)
        walk += vs
    if not isinstance(start, str):
        i = start[1]
        require(cur == last_to, "trail ends at wrong branch vertex")
        if cur == 'u':
            walk += [('A', j) for j in range(1, i + 1)]
        else:
            walk += [('A', j) for j in range(a, i - 1, -1)]
    return walk


def table_pairs(a, b, c):
    """Yield (start, W1, W2) for the explicit pairs of the proof."""
    h = a // 2
    yield 'u', build(a, b, c, 'u', None, ['A', 'B', 'C', 'al', 'be', 'ga'], None), \
        build(a, b, c, 'u', None, ['al', 'be', 'ga', 'A', 'B', 'C'], None)
    for i in range(1, h):  # A_i, 1 <= i <= h-1
        s = ('A', i)
        yield s, build(a, b, c, s, 'v', ['B', 'ga', 'C', 'be', 'al'], 'u'), \
            build(a, b, c, s, 'u', ['al', 'B', 'ga', 'C', 'be'], 'v')
    s = ('A', h)
    yield s, build(a, b, c, s, 'u', ['C', 'B', 'al', 'ga', 'be'], 'v'), \
        build(a, b, c, s, 'v', ['al', 'ga', 'B', 'be', 'C'], 'u')


# ---------- closed forms used in the Lean file (labels: u=0, A=1..a, v=a+1, B, w=a+b+2, C) ----------
def lab_adj(a, b, c, x, y):
    n = a + b + c + 3

    def st(x, y):
        return (y == x + 1 or (x == n - 1 and y == 0) or (x == 0 and y == a + 1)
                or (x == a + 1 and y == a + b + 2) or (x == a + b + 2 and y == 0))
    return st(x, y) or st(y, x)


def wU1(a, b, c, t):
    n = a + b + c + 3
    return t if t < n else 0 if t == n else a + 1 if t == n + 1 else a + b + 2 if t == n + 2 else 0


def wU2(a, b, c, t):
    return 0 if t == 0 else a + 1 if t == 1 else a + b + 2 if t == 2 else t - 3 if t < a + b + c + 6 else 0


def wA1(a, b, c, i, t):
    if t <= a + b + 2 - i:
        return i + t
    if t == a + b + 3 - i:
        return 0
    if t <= a + b + c + 4 - i:
        return 2 * a + 2 * b + c + 6 - i - t
    if t == a + b + c + 5 - i:
        return a + 1
    return t + i - (a + b + c + 6)


def wA2(a, b, c, i, t):
    if t <= i:
        return i - t
    if t == i + 1:
        return a + 1
    if t <= i + b + 2:
        return a + t - i
    if t == i + b + 3:
        return 0
    if t <= i + b + c + 4:
        return a + 2 * b + c + 6 + i - t
    return a + b + c + i + 6 - t


def wH1(a, b, c, h, t):
    if t <= h:
        return h - t
    if t <= h + b + c + 2:
        return a + b + c + h + 3 - t
    if t == h + b + c + 3:
        return 0
    if t == h + b + c + 4:
        return a + b + 2
    return a + b + c + h + 6 - t


def wH2(a, b, c, h, t):
    if t <= h + 1:
        return h + t
    if t == h + 2:
        return 0
    if t == h + 3:
        return a + b + 2
    if t <= h + b + 4:
        return a + b + h + 5 - t
    if t == h + b + 5:
        return a + b + 2
    if t <= h + b + c + 5:
        return a + t - h - 3
    return t - (h + b + c + 6)


def lab_euler(a, b, c, f, s):
    n = a + b + c + 3
    m = n + 3
    w = [f(t) for t in range(m + 1)]
    if w[0] != s or w[m] != s or any(not 0 <= x < n for x in w):
        return False
    if any(not lab_adj(a, b, c, w[t], w[t + 1]) for t in range(m)):
        return False
    return len({frozenset((w[t], w[t + 1])) for t in range(m)}) == m


def lab_avoid(a, b, c, f, g):
    return all(f(t) != g(t) and not lab_adj(a, b, c, f(t), g(t)) for t in range(1, a + b + c + 6))


def joint_search_dies(a, b, c, s):
    """Level sizes of the joint trail search used by `level` in the Lean file; True if level m is empty."""
    n = a + b + c + 3
    m = n + 3
    nb = {x: [y for y in range(n) if lab_adj(a, b, c, x, y)] for x in range(n)}
    level = [((s,), (s,), frozenset(), frozenset())]
    for t in range(m):
        new = []
        for P, Q, EP, EQ in level:
            for x2 in nb[P[-1]]:
                e = frozenset((P[-1], x2))
                if e in EP:
                    continue
                for y2 in nb[Q[-1]]:
                    f = frozenset((Q[-1], y2))
                    if f in EQ:
                        continue
                    if t + 1 < m:
                        if x2 == y2 or lab_adj(a, b, c, x2, y2):
                            continue
                    elif x2 != s or y2 != s:
                        continue
                    new.append((P + (x2,), Q + (y2,), EP | {e}, EQ | {f}))
        level = new
    return not level


def region(M):
    for a, b, c in itertools.product(range(4, M + 1, 2), repeat=3):
        if max(a, b, c) - min(a, b, c) <= 2:
            yield a, b, c


def main():
    # 1. exhaustive brute force
    cnt = 0
    for n in range(6, N_BRUTE + 1):
        for a in range(1, n):
            for b in range(1, n):
                c = n - 3 - a - b
                if c < 1 or not (a <= b and a <= c):  # rotations/reflections preserve the predicate
                    continue
                require(doubly(a, b, c) == predicted(a, b, c), f"brute mismatch at {(a, b, c)}")
                cnt += 1
    print(f"[1] brute force: {cnt} graphs Gamma(a,b,c), n <= {N_BRUTE}, all agree with the theorem")

    # 2. explicit tables (start u and all A_i, i <= a/2; the rest follow by symmetry of the region)
    cnt = 0
    for a, b, c in region(M_TABLE):
        adj, m = gamma(a, b, c)
        for s, w1, w2 in table_pairs(a, b, c):
            require(is_eulerian_circuit(w1, adj, m, s), f"W1 not Eulerian {(a, b, c, s)}")
            require(is_eulerian_circuit(w2, adj, m, s), f"W2 not Eulerian {(a, b, c, s)}")
            require(avoiding(w1, w2, adj), f"table pair not avoiding {(a, b, c, s)}")
            cnt += 1
    print(f"[2] explicit tables: {cnt} start-vertex instances avoiding, region max <= {M_TABLE}")

    # region is closed under the 6 symmetries (rotation (a,b,c)->(b,c,a), reflection (a,b,c)->(a,c,b))
    R = set(region(M_TABLE))
    require(all((b, c, a) in R and (a, c, b) in R for a, b, c in R), "region not symmetric")

    # 3. exceptional graphs (Lemma N2)
    for t in ((2, 2, 2), (2, 2, 4), (2, 4, 4)):
        require(not doubly(*t), f"{t} unexpectedly doubly Eulerian")
    for t, s in (((2, 2, 2), 1), ((2, 2, 4), 8), ((2, 4, 4), 5)):
        require(joint_search_dies(*t, s), f"joint search from {s} survives for {t}")
    print("[3] Gamma(2,2,2), Gamma(2,2,4), Gamma(2,4,4) are not doubly Eulerian; "
          "searches from labels 1, 8, 5 are empty")

    # 4. closed forms of the Lean file
    cnt = 0
    for a, b, c in itertools.product(range(1, 13), repeat=3):
        require(lab_euler(a, b, c, lambda t: wU1(a, b, c, t), 0), f"wU1 {(a, b, c)}")
        require(lab_euler(a, b, c, lambda t: wU2(a, b, c, t), 0), f"wU2 {(a, b, c)}")
        for i in range(1, a + 1):
            require(lab_euler(a, b, c, lambda t: wA1(a, b, c, i, t), i), f"wA1 {(a, b, c, i)}")
            require(lab_euler(a, b, c, lambda t: wA2(a, b, c, i, t), i), f"wA2 {(a, b, c, i)}")
        if a % 2 == 0:
            h = a // 2
            require(lab_euler(a, b, c, lambda t: wH1(a, b, c, h, t), h), f"wH1 {(a, b, c)}")
            require(lab_euler(a, b, c, lambda t: wH2(a, b, c, h, t), h), f"wH2 {(a, b, c)}")
        if predicted(a, b, c):
            require(lab_avoid(a, b, c, lambda t: wU1(a, b, c, t), lambda t: wU2(a, b, c, t)), "U pair")
            for i in range(1, a // 2):
                require(lab_avoid(a, b, c, lambda t: wA1(a, b, c, i, t), lambda t: wA2(a, b, c, i, t)),
                        f"A pair {(a, b, c, i)}")
            require(lab_avoid(a, b, c, lambda t: wH1(a, b, c, a // 2, t), lambda t: wH2(a, b, c, a // 2, t)),
                    f"H pair {(a, b, c)}")
            cnt += 1
    print(f"[4] Lean closed forms: Eulerian for all 1 <= a, b, c <= 12; avoiding on {cnt} region triples")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
