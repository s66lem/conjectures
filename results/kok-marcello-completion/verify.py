r"""Verification for J. Kok, "Marcello's completion of graphs", Open J. Discrete Appl. Math.
8(3) (2025) 48-58, Conjecture 1 (arXiv:2507.02015, Conjecture 5.1).

Run: python -O -W error verify.py   (standard library only; checks use require(), not assert)
Graphs on vertices 0..n-1 are lists of neighbour bitmasks.
"""
import itertools
import random
from collections import deque


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def pc(x):
    return bin(x).count('1')


def from_edges(n, edges):
    a = [0] * n
    for u, v in edges:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a


def missing(n, a):
    full = (1 << n) - 1
    return [full & ~a[v] & ~(1 << v) for v in range(n)]


def caps(n, a):
    # Definition 1: only vertices with 0 < deg < n-1 act, each adding <= deg edges.
    return [pc(x) if 0 < pc(x) < n - 1 else 0 for x in a]


def miss_edges(n, a):
    m = missing(n, a)
    return [(u, v) for u in range(n) for v in range(u + 1, n) if m[u] >> v & 1]


def S_value(n, a):
    return sum(caps(n, a)) + sum(map(pc, a)) // 2


def is_complete(n, a):
    return all(pc(x) == n - 1 for x in a)


def connected(n, a):
    seen, st = 1, [0]
    while st:
        v = st.pop()
        nb = a[v] & ~seen
        seen |= nb
        st += [u for u in range(n) if nb >> u & 1]
    return seen == (1 << n) - 1


def hakimi(n, emask, cap):
    """Return a violating set U (e(U) > cap(U)) or None; emask = edge graph masks."""
    e = [0] * (1 << n)
    c = [0] * (1 << n)
    for U in range(1, 1 << n):
        v = (U & -U).bit_length() - 1
        R = U & ~(1 << v)
        e[U] = e[R] + pc(emask[v] & R)
        c[U] = c[R] + cap[v]
        if e[U] > c[U]:
            return U
    return None


def brute_assignable(n, edges, cap):
    """Independent of Hakimi: can every edge be given to an endpoint within capacities?"""
    load = [0] * n

    def go(i):
        if i == len(edges):
            return True
        for x in edges[i]:
            if load[x] < cap[x]:
                load[x] += 1
                if go(i + 1):
                    return True
                load[x] -= 1
        return False
    return go(0)


def literal_round_outcomes(n, a):
    """All graphs reachable by one global iteration of Definition 1, simulated literally:
    pick an unprocessed vertex of X (any order), add at most deg_{G_{i-1}} edges from it to
    current non-neighbours; stop when X is exhausted (early exits only cut this short)."""
    cap = caps(n, a)
    X = [v for v in range(n) if cap[v] > 0]
    out = set()
    seen = set()

    def go(h, rem):
        key = (tuple(h), rem)
        if key in seen:
            return
        seen.add(key)
        out.add(tuple(h))
        for v in X:
            if not rem >> v & 1:
                continue
            full = (1 << n) - 1
            non = [u for u in range(n) if (full & ~h[v] & ~(1 << v)) >> u & 1]
            for r in range(0, min(cap[v], len(non)) + 1):
                for S in itertools.combinations(non, r):
                    h2 = list(h)
                    for u in S:
                        h2[v] |= 1 << u
                        h2[u] |= 1 << v
                    go(h2, rem & ~(1 << v))
    go(list(a), sum(1 << v for v in X))
    return out


def assignment_outcomes(n, a):
    cap = caps(n, a)
    E = miss_edges(n, a)
    out = set()
    for r in range(len(E) + 1):
        for F in itertools.combinations(E, r):
            if brute_assignable(n, list(F), cap):
                b = list(a)
                for u, v in F:
                    b[u] |= 1 << v
                    b[v] |= 1 << u
                out.add(tuple(b))
    return out


def max_round(n, a, rng):
    """A maximum feasible F (augmenting paths, random edge order); returns (G1, owner)."""
    cap = caps(n, a)
    E = miss_edges(n, a)
    rng.shuffle(E)
    owner = {}
    held = [[] for _ in range(n)]
    for e in E:
        # BFS for a vertex with spare capacity; moving an edge held by x to its other end.
        par = {}
        dq = deque()
        for x in e:
            if x not in par:
                par[x] = None
                dq.append(x)
        end = None
        while dq:
            x = dq.popleft()
            if len(held[x]) < cap[x]:
                end = x
                break
            for f in held[x]:
                y = f[0] if f[1] == x else f[1]
                if y not in par:
                    par[y] = (x, f)
                    dq.append(y)
        if end is None:
            continue
        x = end
        while par[x] is not None:
            px, f = par[x]
            held[px].remove(f)
            held[x].append(f)
            owner[f] = x
            x = px
        held[x].append(e)
        owner[e] = x
    b = list(a)
    for (u, v) in owner:
        b[u] |= 1 << v
        b[v] |= 1 << u
    return b, owner


def deficiency(n, a):
    m = missing(n, a)
    c = caps(n, a)
    best = 0
    e = [0] * (1 << n)
    cc = [0] * (1 << n)
    for U in range(1, 1 << n):
        v = (U & -U).bit_length() - 1
        R = U & ~(1 << v)
        e[U] = e[R] + pc(m[v] & R)
        cc[U] = cc[R] + c[v]
        best = max(best, e[U] - cc[U])
    return best


def mu_le1(n, a):
    return is_complete(n, a) or hakimi(n, missing(n, a), caps(n, a)) is None


# ---------------------------------------------------------------- 1. model and Theorem 1
for n in range(3, 6):
    E_all = [(u, v) for u in range(n) for v in range(u + 1, n)]
    for mask in range(1 << len(E_all)):
        a = from_edges(n, [E_all[i] for i in range(len(E_all)) if mask >> i & 1])
        if is_complete(n, a):
            continue
        L = literal_round_outcomes(n, a)
        require(L == assignment_outcomes(n, a), f'model mismatch n={n} mask={mask}')
        full = tuple([(1 << n) - 1 & ~(1 << v) for v in range(n)])
        require((full in L) == mu_le1(n, a), f'Theorem 1 mismatch n={n} mask={mask}')
print('1. Definition 1 == bounded-indegree assignment model; mu=1 <=> Hakimi condition (all graphs n<=5)')

for n in (6,):
    E_all = [(u, v) for u in range(n) for v in range(u + 1, n)]
    for mask in range(1 << len(E_all)):
        a = from_edges(n, [E_all[i] for i in range(len(E_all)) if mask >> i & 1])
        if is_complete(n, a):
            continue
        require(brute_assignable(n, miss_edges(n, a), caps(n, a)) == mu_le1(n, a), f'Hakimi n=6 {mask}')
print('   Hakimi == brute-force assignment for all 32768 labelled graphs on 6 vertices')

# ---------------------------------------------------------------- 2. Conjecture 1(a) is false
n = 7
G7 = from_edges(n, [(0, 4), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (3, 6), (4, 6)])
deg = list(map(pc, G7))
require(connected(n, G7) and not is_complete(n, G7), 'G7 connected non-complete')
require(deg.count(1) == 1, 'G7 one pendant')
require(S_value(n, G7) == 24 and 24 > 21, 'G7 premise S=24>21')
U = 0b0111111
m7 = missing(n, G7)
eU = sum(pc(m7[v] & U) for v in range(n) if U >> v & 1) // 2
cU = sum(caps(n, G7)[v] for v in range(n) if U >> v & 1)
require((eU, cU) == (12, 11), 'G7 Hakimi witness 12 > 11')
require(not brute_assignable(n, miss_edges(n, G7), caps(n, G7)), 'G7 brute: no completing round')
print('2. Conj 1(a) counterexample G7 (n=7, |E|=8): S=24>21, connected, 1 pendant, mu(G7)!=1 (12>11)')


def family(n):
    """famGraph n of the Lean file: I = {0..5} independent, Q = {6..n-1} a clique,
    0,1,2 joined to 6,7 and 3,4,5 joined to 8,9."""
    edges = [(u, v) for u in range(6, n) for v in range(u + 1, n)]
    edges += [(i, q) for i in range(3) for q in (6, 7)] + [(i, q) for i in range(3, 6) for q in (8, 9)]
    return from_edges(n, edges)


fam_ns = []
for n in range(10, 81):
    a = family(n)
    require(a is not None, f'family exists n={n}')
    N = n * (n - 1) // 2
    deg = list(map(pc, a))
    require(connected(n, a) and min(deg) >= 2 and max(deg) < n - 1, f'family shape n={n}')
    require(S_value(n, a) > N, f'family premise n={n}')
    m = missing(n, a)
    U = (1 << 6) - 1
    eU = sum(pc(m[v] & U) for v in range(6)) // 2
    require((eU, sum(deg[:6])) == (15, 12), f'family witness n={n}')
    if n <= 13:
        b, _ = max_round(n, a, random.Random(n))
        require(mu_le1(n, b), f'family two rounds n={n}')
    fam_ns.append(n)
print(f'   pendant-free family (Lean famGraph): S > C(n,2), 15 > 12 at I, n = {fam_ns[0]}..{fam_ns[-1]}; 2 rounds for n <= 13')

# ---------------------------------------------------------------- 3. Conjecture 1(b) holds (Theorem 3)
rng = random.Random(153)


def check_thm3(n, a):
    """For S >= N: a maximum round leaves R inside a max-deficiency set and G1 has mu <= 1."""
    b, _ = max_round(n, a, rng)
    left = len(miss_edges(n, b))
    require(left == deficiency(n, a), 'max round leaves exactly delta edges')
    require(mu_le1(n, b), f'Theorem 3 fails n={n} {a}')


cnt = 0
for n in range(3, 7):
    E_all = [(u, v) for u in range(n) for v in range(u + 1, n)]
    for mask in range(1 << len(E_all)):
        a = from_edges(n, [E_all[i] for i in range(len(E_all)) if mask >> i & 1])
        if is_complete(n, a) or S_value(n, a) < n * (n - 1) // 2:
            continue
        check_thm3(n, a)
        cnt += 1
for _ in range(1500):
    n = rng.randint(7, 11)
    N = n * (n - 1) // 2
    kind = rng.random()
    if kind < 0.5:
        p = rng.uniform(0.25, 0.6)
        E = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p]
    else:  # dense core + sparse low-degree part, the shape that creates deficiency
        k = rng.randint(2, n - 2)
        E = [(u, v) for u in range(k) for v in range(u + 1, k) if rng.random() < 0.9]
        E += [(u, v) for u in range(k, n) for v in range(n) if v != u and rng.random() < 0.12]
        E = list({(min(e), max(e)) for e in E})
    a = from_edges(n, E)
    if is_complete(n, a) or S_value(n, a) < N:
        continue
    check_thm3(n, a)
    cnt += 1
print(f'3. Theorem 3 (S>=N => mu<=2) certified by an explicit 2-round completion on {cnt} graphs')

# equality case with mu = 2 (Conj 1(b) sharp)
n = 9
G9 = from_edges(n, [(0, 6), (0, 8)] + [(i, j) for i in range(1, 6) for j in (7, 8)])
require(connected(n, G9) and list(map(pc, G9)).count(1) == 1, 'G9 shape')
require(S_value(n, G9) == 36, 'G9 equality')
require(not mu_le1(n, G9), 'G9 mu != 1')
b, _ = max_round(n, G9, rng)
require(mu_le1(n, b), 'G9 mu <= 2')
G7eq = from_edges(7, [(i, (i + 1) % 7) for i in range(7)])  # C_7
require(S_value(7, G7eq) == 21 and mu_le1(7, G7eq), 'C7 equality with mu=1')
print('   equality cases: C7 has mu=1, G9 (n=9, one pendant) has mu=2; both values occur')

# ---------------------------------------------------------------- 4. the numeric lemma behind Theorem 3
# For k>=0, w=n-k>=1, 1<=y<=w, D3 = min(3k(n-1), Q), Q = w^2-wk+k^2-w-k:
#   y<=2k+1  or  D3 <= y(n-1)  or  D3 <= 3y(n-y).
for n in range(2, 501):
    for k in range(0, n):
        w = n - k
        Q = w * w - w * k + k * k - w - k
        D3 = min(3 * k * (n - 1), Q)
        for y in range(1, w + 1):
            require(y <= 2 * k + 1 or D3 <= y * (n - 1) or D3 <= 3 * y * (n - y), f'lemma n={n} k={k} y={y}')
for k in range(0, 60):
    for w in range(1, 6 * k + 8):
        for y in range(2 * k + 2, w + 1):
            ok = (3 * k <= y or k * (w + k - 1) <= y * (w + k - y)
                  or w * w - w * k + k * k - w - k <= 3 * y * (w + k - y))
            require(ok, f'split_cases k={k} w={w} y={y}')
print('4. three-case inequality lemma (n <= 500) and the Lean split_cases form (k < 60) verified')
print('ALL CHECKS PASSED')
