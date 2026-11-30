r"""Verification for Czap, Contrib. Math. 10 (2024) 20-24, Problem 2.1.

Claim: every connected outerplane graph with only triangular internal faces has an odd facial
total-coloring with at most 11 colors (so no such graph needs 12), and 11 is attained.

Checks (standard library only; runs under `python -O -W error`):
  1. Model check. The Lean file describes an outerplane map by its outer corners (p, c, q) and its
     internal triangles, generated from K2 by two operations: a pendant vertex in an outer corner
     and an ear on an outer dart. For n <= 6 the generated maps are compared, up to isomorphism and
     reflection, with all genus-0 rotation systems of connected simple graphs in which one face
     contains every vertex and every other face has length 3.
  2. Lower bounds: exhaustive search shows the bowtie and two triangles joined by a bridge have no
     odd facial total-coloring with 10 colors and do have one with 11.
  3. The upper-bound procedure of PROOF.md (the one formalized in Lean) is run on every generated
     map with n <= 8 from random 6-colorings that are proper and rainbow on internal triangles.
     Its output is checked to be an odd facial total-coloring with at most 11 colors.
"""
import itertools
import random
import sys


def require(cond, msg):
    if not cond:
        print('FAIL:', msg)
        sys.exit(1)


def E(a, b):
    return ('e', frozenset((a, b)))


def V(a):
    return ('v', a)


# ---------- corner-list model (mirrors the Lean definitions) ----------
K2 = (2, ((1, 0, 1), (0, 1, 0)), ())


def ops(M):
    n, C, T = M
    x = n
    for i, (p, u, q) in enumerate(C):
        rest = C[:i] + C[i + 1:]
        yield (n + 1, ((p, u, x), (u, x, u), (x, u, q)) + rest, T)
        for j, (a2, b2, q2) in enumerate(C):
            if j != i and a2 == u and b2 == q:
                rest2 = tuple(c for k, c in enumerate(C) if k not in (i, j))
                yield (n + 1, ((p, u, x), (u, x, q), (x, q, q2)) + rest2, ((u, q, x),) + T)


def rotation(M):
    n, C, T = M
    succ = {c: {} for c in range(n)}
    for (p, c, q) in C:
        succ[c][p] = q
    for (a, b, x) in T:
        succ[a][x] = b
        succ[b][a] = x
        succ[x][b] = a
    rot = {}
    for c in range(n):
        s = succ[c]
        start = next(iter(s))
        r, y = [start], s[start]
        while y != start:
            r.append(y)
            y = s[y]
        require(len(r) == len(s), 'rotation is a single cycle')
        rot[c] = r
    return rot


def faces(rot):
    seen, fs = set(), []
    for v in rot:
        for u in rot[v]:
            if (v, u) in seen:
                continue
            f, d = [], (v, u)
            while d not in seen:
                seen.add(d)
                f.append(d)
                a, b = d
                r = rot[b]
                d = (b, r[(r.index(a) + 1) % len(r)])
            fs.append(f)
    return fs


def canon(rot):
    best = None
    for mirror in (False, True):
        R = {v: (r[::-1] if mirror else r) for v, r in rot.items()}
        for v in R:
            for u in R[v]:
                lab, order, code, start, i = {v: 0}, [v], [], {v: u}, 0
                while i < len(order):
                    x = order[i]
                    r = R[x]
                    k = r.index(start[x])
                    row = []
                    for y in r[k:] + r[:k]:
                        if y not in lab:
                            lab[y] = len(order)
                            order.append(y)
                            start[y] = x
                        row.append(lab[y])
                    code.append(tuple(row))
                    i += 1
                c = tuple(code)
                if best is None or c < best:
                    best = c
    return best


def gen_maps(N):
    level = {canon(rotation(K2)): K2}
    out = {2: list(level.values())}
    for n in range(3, N + 1):
        nxt = {}
        for M in level.values():
            for M2 in ops(M):
                nxt.setdefault(canon(rotation(M2)), M2)
        level = nxt
        out[n] = list(nxt.values())
    return out


def check_model(M):
    """The corner list is one closed walk that is a face of the rotation; triangles are faces."""
    n, C, T = M
    rot = rotation(M)
    fs = faces(rot)
    darts = {(c, q) for (p, c, q) in C}
    outer = [f for f in fs if set(f) == darts]
    require(len(outer) == 1 and len(outer[0]) == len(C), 'outer corners form one face')
    require(sorted(sorted(set(a for a, _ in f)) for f in fs if f is not outer[0])
            == sorted(sorted(t) for t in T), 'triangles are the other faces')
    m = sum(len(r) for r in rot.values()) // 2
    require(n - m + len(fs) == 2, 'genus 0')


def brute_maps(n):
    """All outerplane maps with triangular internal faces on n labelled vertices, by canon."""
    pairs = list(itertools.combinations(range(n), 2))
    found = set()
    for mask in range(1 << len(pairs)):
        es = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        if len(es) > 2 * n - 3 or len(es) < n - 1:
            continue
        nb = {v: [] for v in range(n)}
        for a, b in es:
            nb[a].append(b)
            nb[b].append(a)
        seen, st = {0}, [0]
        while st:
            for y in nb[st.pop()]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        if len(seen) != n:
            continue
        choices = [[[nb[v][0]] + list(p) for p in itertools.permutations(nb[v][1:])] for v in range(n)]
        for rs in itertools.product(*choices):
            rot = dict(enumerate(rs))
            fs = faces(rot)
            if n - len(es) + len(fs) != 2:
                continue
            big = [f for f in fs if len(f) != 3]
            if len(big) > 1:
                continue
            o = big[0] if big else fs[0]
            if {a for a, _ in o} != set(range(n)):
                continue
            found.add(canon(rot))
    return found


# ---------- coloring structure ----------
def structure(M):
    n, C, T = M
    edges = {frozenset((c, q)) for (p, c, q) in C}
    for (a, b, c) in T:
        edges |= {frozenset((a, b)), frozenset((b, c)), frozenset((c, a))}
    O = {V(c) for (p, c, q) in C} | {E(c, q) for (p, c, q) in C}
    tris = [frozenset({V(a), V(b), V(c), E(a, b), E(b, c), E(c, a)}) for (a, b, c) in T]
    dep = set()
    for ed in edges:
        a, b = tuple(ed)
        dep |= {frozenset((V(a), V(b))), frozenset((V(a), ('e', ed))), frozenset((V(b), ('e', ed)))}
    for (p, c, q) in C:
        if frozenset((p, c)) != frozenset((c, q)):
            dep.add(frozenset((E(p, c), E(c, q))))
    for t in tris:
        for x, y in itertools.combinations(t, 2):
            dep.add(frozenset((x, y)))
    els = sorted({V(v) for v in range(n)} | {('e', ed) for ed in edges}, key=repr)
    return els, edges, O, tris, dep


def is_odd(S, col):
    els, edges, O, tris, dep = S
    if any(col[x] == col[y] for x, y in map(tuple, dep)):
        return False
    for f in tris + [O]:
        cnt = {}
        for x in f:
            cnt[col[x]] = cnt.get(col[x], 0) + 1
        if any(k % 2 == 0 for k in cnt.values()):
            return False
    return True


def nice_coloring(S, rng):
    els, edges, O, tris, dep = S
    nb = {x: set() for x in els}
    for x, y in map(tuple, dep):
        nb[x].add(y)
        nb[y].add(x)
    order = sorted(els, key=lambda x: (min([i for i, t in enumerate(tris) if x in t] or [len(tris)]),
                                       rng.random()))
    col = {}

    def bt(k):
        if k == len(order):
            return True
        x = order[k]
        cs = list(range(6))
        rng.shuffle(cs)
        for c in cs:
            if all(col.get(y) != c for y in nb[x]):
                col[x] = c
                if bt(k + 1):
                    return True
        col.pop(x, None)
        return False
    require(bt(0), 'nice 6-coloring exists')
    return col


def counts(O, col):
    cnt = {}
    for x in O:
        cnt[col[x]] = cnt.get(col[x], 0) + 1
    return cnt


def procedure(M, col):
    """PROOF.md upper-bound argument; returns (coloring, branch)."""
    n, C, T = M
    S = els, edges, O, tris, dep = structure(M)
    col = dict(col)
    D = lambda x, y: frozenset((x, y)) in dep
    bad = lambda: sorted(c for c, k in counts(O, col).items() if k % 2 == 0)
    K, branch = 6, 'step0'
    if len(bad()) == 6:
        N = len(O)
        require(N >= 12 and N % 2 == 0, 'six bad colours force N >= 12 even')
        nbrs = {v: {w for ed in edges if v in ed for w in ed if w != v} for v in range(n)}
        intri = {v: [set(t) for t in T if v in t] for v in range(n)}
        pend = [v for v in range(n) if len(nbrs[v]) == 1 and not intri[v]]
        ears = [v for v in range(n) if len(nbrs[v]) == 2 and len(intri[v]) == 1
                and intri[v][0] == nbrs[v] | {v}]
        if pend:
            p = pend[0]
            u = next(iter(nbrs[p]))
            col[V(p)] = min(set(range(6)) - {col[V(p)], col[V(u)], col[E(p, u)]})
            branch = 'pendant'
        else:
            chord = [v for v in ears if E(*sorted(nbrs[v])) not in O]
            pairs = [(v, w) for v, w in itertools.combinations(ears, 2) if w not in nbrs[v]]
            require(pairs, 'two non-adjacent ears')
            if chord:
                v = chord[0]
                v1, v2 = sorted(nbrs[v])
                kappa = col[E(v1, v2)]
                col[E(v1, v2)] = 6
                col[V(v)] = kappa
                K, branch = 7, 'chord-ear'
            else:
                v, w = pairs[0]
                v1, v2 = sorted(nbrs[v])
                w1, w2 = sorted(nbrs[w])
                out = [y for y in range(n) if y not in {v, v1, v2, w, w1, w2}]
                require(out, 'no-outside-vertex case is impossible when six colours are bad')
                y = V(out[0])
                g = col[y]
                Ev, Ew = [V(v), E(v, v1), E(v, v2)], [V(w), E(w, w1), E(w, w2)]
                if col[V(v)] != g:
                    xw = next(z for z in Ew if col[z] not in (g, col[V(v)]))
                    trip = [V(v), xw, y]
                elif col[V(w)] != g:
                    xv = next(z for z in Ev if col[z] not in (g, col[V(w)]))
                    trip = [xv, V(w), y]
                else:
                    trip = next([a, b, y] for a in Ev[1:] for b in Ew[1:]
                                if col[a] != col[b] and not D(a, b))
                for x, z in itertools.combinations(trip, 2):
                    require(not D(x, z), 'triple independent')
                require(len({col[x] for x in trip}) == 3 and all(x in O for x in trip), 'triple ok')
                for x in trip:
                    col[x] = 6
                K, branch = 7, 'triple'
        require(all(not D(x, y) or col[x] != col[y] for x, y in itertools.combinations(els, 2)),
                'still nice after the six-bad step')
    for c in bad():
        x = next(x for x in sorted(O, key=repr) if col[x] == c)
        col[x] = K
        K += 1
    return col, branch


def pendant_at(M, i):
    n, C, T = M
    p, u, q = C[i]
    return (n + 1, ((p, u, n), (u, n, u), (n, u, q)) + C[:i] + C[i + 1:], T)


def ear_at(M, i):
    n, C, T = M
    p, u, q = C[i]
    j = next(j for j, c in enumerate(C) if c[0] == u and c[1] == q)
    rest = tuple(c for k, c in enumerate(C) if k not in (i, j))
    return (n + 1, ((p, u, n), (u, n, q), (n, q, C[j][2])) + rest, ((u, q, n),) + T)


def star(k):
    """Vertex 0 with k bridges 0-a_i, and a triangle a_i p_i q_i at each a_i."""
    M, a = K2, [1]
    at = lambda M, c: next(i for i, x in enumerate(M[1]) if x[1] == c)
    for _ in range(k - 1):
        M = pendant_at(M, at(M, 0))
        a.append(M[0] - 1)
    for ai in a:
        M = pendant_at(M, at(M, ai))
        p = M[0] - 1
        M = ear_at(M, next(i for i, x in enumerate(M[1]) if x[1] == ai and x[2] == p))
    return M


def exists_coloring(S, k):
    els, edges, O, tris, dep = S
    nb = {x: set() for x in els}
    for x, y in map(tuple, dep):
        nb[x].add(y)
        nb[y].add(x)
    order = sorted(els, key=lambda x: (min([i for i, t in enumerate(tris) if x in t] or [len(tris)]),
                                       repr(x)))
    col = {}

    def bt(i, used):
        if i == len(order):
            return is_odd(S, col)
        x = order[i]
        for c in range(min(used + 1, k)):
            if all(col.get(y) != c for y in nb[x]):
                col[x] = c
                if bt(i + 1, max(used, c + 1)):
                    return True
        col.pop(x, None)
        return False
    return bt(0, 0)


def main():
    maps = gen_maps(8)
    require([len(maps[n]) for n in range(2, 9)] == [1, 2, 4, 10, 31, 106, 424], 'map counts')
    for n in range(2, 9):
        for M in maps[n]:
            check_model(M)
    for n in range(2, 7):
        require(brute_maps(n) == {canon(rotation(M)) for M in maps[n]}, 'model = brute force, n=%d' % n)
    print('model: generated maps = all outerplane maps with triangular internal faces, n <= 6;'
          ' counts n=2..8:', [len(maps[n]) for n in range(2, 9)])

    bowtie = (5, ((1, 0, 4), (0, 4, 3), (4, 3, 0), (3, 0, 2), (0, 2, 1), (2, 1, 0)),
              ((0, 3, 4), (0, 1, 2)))
    bridge = (6, ((1, 0, 3), (0, 3, 5), (3, 5, 4), (5, 4, 3), (4, 3, 0), (3, 0, 2), (0, 2, 1),
                  (2, 1, 0)), ((3, 4, 5), (0, 1, 2)))
    for name, M in (('bowtie', bowtie), ('triangle-bridge-triangle', bridge)):
        check_model(M)
        require(canon(rotation(M)) in {canon(rotation(G)) for G in maps[M[0]]}, name + ' generated')
        S = structure(M)
        require(not exists_coloring(S, 10), name + ' has no 10-coloring')
        require(exists_coloring(S, 11), name + ' has an 11-coloring')
    print('lower bounds: bowtie and triangle-bridge-triangle need exactly 11 colours')

    rng = random.Random(159)
    stats = {}
    def triple_type(M):
        # no pendant vertex and every ear's opposite edge on the outer face
        n, C, T = M
        els, edges, O, tris, dep = structure(M)
        nb = {v: {w for ed in edges if v in ed for w in ed if w != v} for v in range(n)}
        if any(len(nb[v]) == 1 for v in range(n)):
            return False
        ears = [v for v in range(n) if len(nb[v]) == 2 and frozenset(nb[v]) in edges
                and sum(v in t for t in T) == 1]
        return all(E(*nb[v]) in O for v in ears)

    for n in range(2, 9):
        for M in maps[n]:
            S = structure(M)
            for _ in range(400 if triple_type(M) else 8 if n >= 7 else 30):
                col, br = procedure(M, nice_coloring(S, rng))
                stats[br] = stats.get(br, 0) + 1
                require(is_odd(S, col), 'final colouring is odd facial')
                require(len(set(col[x] for x in S[0])) <= 11, 'at most 11 colours')
    print('upper-bound procedure on all %d maps (n <= 8):' % sum(len(v) for v in maps.values()),
          dict(sorted(stats.items())))
    # For n <= 8, no map without pendant vertices or chord ears has a 6-coloring with all six
    # colours bad, so the triple branch is exercised on five triangles hung by bridges on one vertex.
    M = star(5)
    check_model(M)
    S = structure(M)
    for _ in range(1500):
        col = nice_coloring(S, rng)
        cnt = counts(S[2], col)
        if len(cnt) == 6 and all(k % 2 == 0 for k in cnt.values()):
            col, br = procedure(M, col)
            stats[br] = stats.get(br, 0) + 1
            require(is_odd(S, col) and len(set(col[x] for x in S[0])) <= 11, 'triple branch output')
    print('with the 16-vertex star of bridged triangles:', dict(sorted(stats.items())))
    require(all(stats.get(b, 0) > 0 for b in ('step0', 'pendant', 'chord-ear', 'triple')),
            'every branch exercised')
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
