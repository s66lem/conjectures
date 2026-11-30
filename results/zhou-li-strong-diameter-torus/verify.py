r"""Zhou-Li (JCMCC 125 (2025) 165-184) Conjectures 4.1 and 4.3: SDIAM(C_n [] C_m) and
SDIAM(C_n x C_m) (strong product) are at least nm + 1.

The numberings below are the ones in lean/Conjectures/ZhouLiStrongDiameterTorus.lean
(snakeIdx, spiralIdx, ex34). For each one the script checks the hypotheses of the general
lemma (Hamiltonian path, non-adjacent ends, two back edges giving the cut condition), builds the
back-arc orientation, and checks independently that it is strong and that every v -> u return
walk needs at least two non-path arcs, so sd(u, v) >= N + 1.  For C_3 [] C_4 and C_3 x C_4 the
strong distance is also computed by brute force over all pairs of simple paths.

Run: python -O -W error verify.py  (standard library only).
"""
import itertools
from collections import deque


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def torus(n, m, strong):
    adj = {(i, j): set() for i in range(n) for j in range(m)}
    steps = [(0, 1), (1, 0)] + ([(1, 1), (1, -1)] if strong else [])
    for (i, j) in list(adj):
        for di, dj in steps:
            w = ((i + di) % n, (j + dj) % m)
            if w != (i, j):
                adj[(i, j)].add(w)
                adj[w].add((i, j))
    return adj


def snake_col(m, r, c):
    if r == 0:
        return m - 1 if c == 0 else c - 1
    return c if r % 2 == 1 else m - 1 - c


def spiral_col(m, r, c):
    return c + r if c + r < m else c + r - m


def snake_idx(n, m):
    return {(r, c): r * m + snake_col(m, r, c) for r in range(n) for c in range(m)}


def spiral_idx(n, m):
    return {(r, c): r * m + spiral_col(m, r, c) for r in range(n) for c in range(m)}


EX34 = [[0, 1, 6, 7], [2, 3, 8, 9], [4, 5, 11, 10]]


def ex34_idx():
    return {(r, c): EX34[r][c] for r in range(3) for c in range(4)}


def swap(idx):
    return {(c, r): k for (r, c), k in idx.items()}


def strong_idx(n, m):
    """Case split of strongTorus_good; None when n = m is odd."""
    if n % 2 == 0 and m >= 4:
        return snake_idx(n, m)
    if m % 2 == 0 and n >= 4:
        return swap(snake_idx(m, n))
    if n + 2 <= m:
        return spiral_idx(n, m)
    if m + 2 <= n:
        return swap(spiral_idx(m, n))
    if (n, m) == (3, 4):
        return ex34_idx()
    if (n, m) == (4, 3):
        return swap(ex34_idx())
    return None


def check(adj, idx):
    """Lemma hypotheses and conclusion; returns the orientation and the ends."""
    N = len(adj)
    require(sorted(idx.values()) == list(range(N)), 'numbering not a bijection onto 0..N-1')
    P = sorted(adj, key=idx.get)
    require(all(P[k + 1] in adj[P[k]] for k in range(N - 1)), 'not a path')
    u, v = P[0], P[-1]
    require(v not in adj[u], 'ends adjacent')
    # back edges used by cut_of_back: a ~ u with idx a >= 2, v ~ b with idx b <= idx a, idx b + 2 <= N - 1
    ka = max(idx[a] for a in adj[u])
    require(ka >= 2, 'no back edge at p_0')
    require(any(idx[b] <= ka and idx[b] + 2 <= N - 1 for b in adj[v]), 'no back edge at p_{N-1}')
    out = {x: [y for y in adj[x] if idx[y] == idx[x] + 1 or idx[y] + 1 < idx[x]] for x in adj}
    require(sum(map(len, out.values())) * 2 == sum(map(len, adj.values())), 'not an orientation')

    def reach(s, nb):
        seen = {s}
        todo = [s]
        for x in todo:
            for y in nb[x]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return seen

    inn = {x: [] for x in adj}
    for x in adj:
        for y in out[x]:
            inn[y].append(x)
    require(len(reach(u, out)) == N and len(reach(u, inn)) == N, 'orientation not strong')
    # every arc leaving a prefix {idx <= k} is the path arc
    require(all(idx[y] <= idx[x] + 1 for x in adj for y in out[x]), 'forward arc skips')
    # beta = least number of non-path arcs on a v -> u walk (0-1 BFS)
    dist = {x: N + 5 for x in adj}
    dist[v] = 0
    dq = deque([v])
    while dq:
        x = dq.popleft()
        for y in out[x]:
            w = 0 if idx[y] == idx[x] + 1 else 1
            if dist[x] + w < dist[y]:
                dist[y] = dist[x] + w
                (dq.appendleft if w == 0 else dq.append)(y)
    require(dist[u] >= 2, 'return uses fewer than two non-path arcs')
    return out, u, v


def exact_sd(out, u, v):
    """min |A(P) u A(Q)| over simple u -> v paths P and v -> u paths Q."""
    def paths(s, t):
        res = []
        stack = [(s, (s,))]
        while stack:
            x, p = stack.pop()
            if x == t:
                res.append(frozenset(zip(p, p[1:])))
                continue
            for y in out[x]:
                if y not in p:
                    stack.append((y, p + (y,)))
        return res
    return min(len(a | b) for a in paths(u, v) for b in paths(v, u))


def main():
    cart = strong = 0
    open_cases = []
    for n, m in itertools.product(range(3, 11), repeat=2):
        check(torus(n, m, False), snake_idx(n, m))
        cart += 1
        idx = strong_idx(n, m)
        if idx is None:
            require(n == m and n % 2 == 1, 'unexpected uncovered case')
            open_cases.append((n, m))
            continue
        check(torus(n, m, True), idx)
        strong += 1
    print('Cartesian, snake: %d pairs 3<=n,m<=10 give SDIAM >= nm+1' % cart)
    print('strong, case split: %d pairs give SDIAM >= nm+1; not covered (n=m odd): %s'
          % (strong, open_cases))
    for strong_p, idx in ((False, snake_idx(3, 4)), (True, ex34_idx())):
        out, u, v = check(torus(3, 4, strong_p), idx)
        sd = exact_sd(out, u, v)
        require(sd == 13, 'C3xC4 exact sd')
        print('C_3 %s C_4: brute-force sd(%s, %s) = %d > 12 = mn'
              % ('strong' if strong_p else 'box', u, v, sd))
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
