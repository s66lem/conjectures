r"""Standalone verifier for Ferland, toughness of directed tori (stdlib only, -O safe).

Ferland, "Toughness of directed graphs", JCMCC 125 (2025) 271-275.
(1) tau(C_n [] C_m) = m/(n + m^2 - 2m) for n >= m >= 2 (conjectured after Thm 3.5): exhaustive check on small tori,
    tightness of Ferland's set S on larger tori, and the two structural lemmas used in the proof.
(2) Conjecture 4.2 is false: for n >= 4 and ceil(n/2) <= m <= n-2 the directed n-cycle plus extra arcs beats every
    (n, m)-graph (which is disconnected, tau = 0).
"""
import itertools
from fractions import Fraction


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def scc_count(out, inn, S):
    """Number of strong components of the subdigraph induced on bitmask S."""
    cnt = 0
    rest = S
    while rest:
        v = (rest & -rest).bit_length() - 1
        f = fr = 1 << v
        while fr:
            u = (fr & -fr).bit_length() - 1
            fr &= fr - 1
            nb = out[u] & S & ~f
            f |= nb
            fr |= nb
        b = fr = 1 << v
        while fr:
            u = (fr & -fr).bit_length() - 1
            fr &= fr - 1
            nb = inn[u] & S & ~b
            b |= nb
            fr |= nb
        rest &= ~(f & b)
        cnt += 1
    return cnt


def adjacency(N, arcs):
    out = [0] * N
    inn = [0] * N
    for u, v in arcs:
        out[u] |= 1 << v
        inn[v] |= 1 << u
    return out, inn


def tau(N, arcs):
    """Exact toughness; None if there is no separating set."""
    out, inn = adjacency(N, arcs)
    full = (1 << N) - 1
    best = None
    for S in range(full + 1):
        w = scc_count(out, inn, full & ~S)
        if w > 1:
            t = Fraction(bin(S).count('1'), w)
            if best is None or t < best:
                best = t
    return best


def torus(n, m):
    """C_n [] C_m: vertex (i, j) -> index i*m + j; arcs (i,j)->(i+1,j) and (i,j)->(i,j+1)."""
    idx = lambda i, j: (i % n) * m + (j % m)
    arcs = []
    for i in range(n):
        for j in range(m):
            arcs.append((idx(i, j), idx(i + 1, j)))
            arcs.append((idx(i, j), idx(i, j + 1)))
    return n * m, arcs, idx


def target(n, m):
    return Fraction(m, n + m * m - 2 * m)


# (1a) exhaustive toughness of small tori
small = [(n, m) for m in range(2, 5) for n in range(m, 9) if n * m <= 16]
for n, m in small:
    N, A, _ = torus(n, m)
    t = tau(N, A)
    require(t == target(n, m), f'tau(C{n}[]C{m}) = {t} != {target(n, m)}')
print(f'(1a) tau(C_n[]C_m) = m/(n+m^2-2m) exhaustively for {len(small)} tori:', small)

# (1b) Ferland's anti-diagonal set S (0-indexed: (i, m-1-i)) gives |S| = m and omega = n + m^2 - 2m
cnt = 0
for m in range(2, 11):
    for n in range(m, 13):
        N, A, idx = torus(n, m)
        out, inn = adjacency(N, A)
        S = sum(1 << idx(i, m - 1 - i) for i in range(m))
        w = scc_count(out, inn, ((1 << N) - 1) & ~S)
        require(w == n + m * m - 2 * m, f'anti-diagonal omega wrong for n={n}, m={m}: {w}')
        cnt += 1
print(f'(1b) anti-diagonal S attains m/(n+m^2-2m) on {cnt} tori (2<=m<=10, m<=n<=12)')

# (1c) Lemma A: every directed cycle of C_n[]C_m has length >= min(n, m).
# Shortest closed walk through (0,0) = shortest nonzero (a, b) with n|a, m|b, length a+b; BFS on the torus confirms.
for m in range(2, 8):
    for n in range(m, 10):
        N, A, idx = torus(n, m)
        out, _ = adjacency(N, A)
        dist = {}
        frontier = [(v, 1) for v in range(N) if out[0] >> v & 1]
        girth = None
        seen = set()
        while frontier and girth is None:
            nxt = []
            for v, d in frontier:
                if v == 0:
                    girth = d
                    break
                if v in seen:
                    continue
                seen.add(v)
                nxt.extend((u, d + 1) for u in range(N) if out[v] >> u & 1)
            frontier = nxt
        require(girth == m, f'girth of C{n}[]C{m} is {girth}, expected {m}')
print('(1c) directed girth of C_n[]C_m equals m for 2<=m<=7, m<=n<=9')

# (1d) Lemma B (key counting step, all S on small tori): every vertex that is a singleton strong component of T-S
# lies in I x J (rows and columns meeting S); if |S| < m, all components except one are singletons.
for n, m in [(3, 3), (4, 3), (4, 4), (5, 3)]:
    N, A, idx = torus(n, m)
    out, inn = adjacency(N, A)
    full = (1 << N) - 1
    for S in range(1, full):
        s = bin(S).count('1')
        rest = full & ~S
        rows = {v // m for v in range(N) if S >> v & 1}
        cols = {v % m for v in range(N) if S >> v & 1}
        comps = []
        r = rest
        while r:
            v = (r & -r).bit_length() - 1
            f = fr = 1 << v
            while fr:
                u = (fr & -fr).bit_length() - 1; fr &= fr - 1
                nb = out[u] & rest & ~f; f |= nb; fr |= nb
            b = fr = 1 << v
            while fr:
                u = (fr & -fr).bit_length() - 1; fr &= fr - 1
                nb = inn[u] & rest & ~b; b |= nb; fr |= nb
            comps.append(f & b)
            r &= ~(f & b)
        singles = [c for c in comps if c & (c - 1) == 0]
        for c in singles:
            v = c.bit_length() - 1
            require(v // m in rows and v % m in cols, 'singleton outside I x J')
        for c in comps:
            if c & (c - 1):
                require(bin(c).count('1') >= m, 'non-singleton component smaller than m')
        if s < m:
            require(len(comps) - len(singles) == 1, 'more than one non-singleton component with |S| < m')
        if len(comps) > 1:
            require(m * len(comps) <= s * (n + m * m - 2 * m), 'bound m*omega <= |S|(n+m^2-2m) violated')
print('(1d) Lemma B and the bound m*omega <= |S|(n+m^2-2m) hold for every S on C3[]C3, C4[]C3, C4[]C4, C5[]C3')

# (2) Conjecture 4.2 counterexamples
def graph_tau(n, edges):
    return tau(n, [(u, v) for u, v in edges] + [(v, u) for u, v in edges])

for n in range(4, 7):
    pairs = list(itertools.combinations(range(n), 2))
    for m in range((n + 1) // 2, n - 1):
        best_graph = max((graph_tau(n, E) or 0) for E in itertools.combinations(pairs, m))
        require(best_graph == 0, f'some ({n},{m})-graph has positive toughness')
        # directed n-cycle plus 2m - n chords i -> i+2 (a simple digraph with exactly 2m arcs)
        arcs = [(i, (i + 1) % n) for i in range(n)] + [(i, (i + 2) % n) for i in range(2 * m - n)]
        require(len(set(arcs)) == 2 * m, 'arc count')
        t = tau(n, arcs)
        require(t is not None and t > 0, f'digraph with {2*m} arcs on {n} vertices has tau {t}')
        if 2 * m == n:
            require(t == Fraction(1, n - 1), 'tau of directed cycle')
        print(f'(2) n={n}, m={m}: max graph toughness 0 < tau(digraph, {2*m} arcs) = {t}')
for n in range(4, 13):
    t = tau(n, [(i, (i + 1) % n) for i in range(n)])
    require(t == Fraction(1, n - 1), f'tau(directed C_{n}) = {t}')
print('(2) tau(directed C_n) = 1/(n-1) for 4<=n<=12')
print('ALL CHECKS PASSED')
