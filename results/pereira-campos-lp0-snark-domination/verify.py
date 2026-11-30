r"""Standalone verifier: disproof of Pereira-Campos Conjecture 3.1 (Ars Math. Contemp. 25 (2025) #P3.01).

Conjecture 3.1: every LP0-snark G on 7k + sigma vertices, 0 < sigma <= floor(k/3), satisfies
gamma(G) = 2k - mu, where mu is the maximum number of disjoint copies of G_T^3 (50 vertices).

Family G_j (j >= 1): k = 6j + 7 blocks B_0..B_{k-1} (Petersen minus a path p-q-r), all link edges
parallel (x_i v_{i+1}, y_i u_{i+1}), central graph = K_2 on {w_{2m}, w_{2m+1}} for 2m + 1 < k - 3
and one K_{1,3} (link vertex h) on {w_{k-3}, w_{k-2}, w_{k-1}}; sigma = 1, n = 7k + 1.

Checks:
  1. the block is the Petersen graph minus a 3-vertex path (explicit isomorphism with K(5,2));
  2. block lemma over all 3^8 internal colourings => G_j is not 3-edge-colourable for odd k;
  3. G_j is simple, cubic, connected, bridgeless; the central graph satisfies the LP0 conditions;
  4. the explicit set D_j is an independent dominating set of size 11j + 13 = 2k - (j + 1);
  5. any mu with 50 mu <= 7k + 1 gives |D_j| + floor((4j + 24)/25) <= 2k - mu (j = 1..2000);
  6. exact gamma(G_1) = i(G_1) = 24 by a frontier dynamic programme (supplementary).

Run: python -O -W error verify.py
"""
import itertools
import sys

U, V, X, Y, W, S, T = range(7)
NAME = 'uvxywst'
BLOCK_EDGES = [(W, S), (W, T), (V, X), (V, T), (X, S), (S, U), (T, Y), (U, Y)]
GT3_ORDER = 7 * 7 + 1


def require(cond, msg):
    if not cond:
        print('FAIL:', msg)
        sys.exit(1)


def check_block_is_petersen_minus_path():
    """Restore p, q, r (path p-q-r, p~u,v, q~w, r~x,y) and map onto 2-subsets of {0..4}."""
    P, Q, R = 7, 8, 9
    edges = BLOCK_EDGES + [(P, U), (P, V), (Q, W), (R, X), (R, Y), (P, Q), (Q, R)]
    label = {U: (0, 1), V: (0, 2), X: (1, 3), Y: (2, 3), W: (0, 3), S: (2, 4), T: (1, 4),
             P: (3, 4), Q: (1, 2), R: (0, 4)}
    require(len(set(label.values())) == 10, 'labels are 10 distinct 2-subsets')
    eset = {frozenset(e) for e in edges}
    for a in range(10):
        for b in range(10):
            if a != b:
                disjoint = not set(label[a]) & set(label[b])
                require((frozenset((a, b)) in eset) == disjoint, 'Kneser adjacency %d %d' % (a, b))
    print('block: restored graph = K(5,2) = Petersen; block = Petersen minus path p-q-r')


def block_lemma():
    """Every proper 3-edge-colouring of B with its 5 dangling edges: exactly one of {u,v}, {x,y}
    is monochromatic."""
    count = 0
    for col in itertools.product(range(3), repeat=8):
        inc = {a: [] for a in range(7)}
        for (a, b), c in zip(BLOCK_EDGES, col):
            inc[a].append(c)
            inc[b].append(c)
        if any(len(set(l)) != len(l) for l in inc.values()):
            continue
        d = {a: ({0, 1, 2} - set(inc[a])).pop() for a in (U, V, X, Y, W)}
        count += 1
        require((d[U] == d[V]) != (d[X] == d[Y]), 'block lemma fails for %r' % (col,))
    require(count > 0, 'block has colourings')
    return count


def build(j):
    k = 6 * j + 7
    vid = lambda i, a: 7 * (i % k) + a
    E = []
    for i in range(k):
        E += [(vid(i, a), vid(i, b)) for a, b in BLOCK_EDGES]
        E += [(vid(i, X), vid(i + 1, V)), (vid(i, Y), vid(i + 1, U))]
    central = [(2 * m, 2 * m + 1) for m in range(3 * j + 2)]
    for a, b in central:
        E.append((vid(a, W), vid(b, W)))
    h = 7 * k
    E += [(h, vid(k - 3 + t, W)) for t in range(3)]
    return k, 7 * k + 1, E, central


def in_D(j, v):
    """Membership predicate `inD` of the Lean file."""
    k = 6 * j + 7
    if v == 7 * k:
        return True
    i, a = divmod(v, 7)
    if a == W:
        return (i % 3 == 0 and i < 6 * j + 6) or (i % 6 == 5 and i < 6 * j + 4)
    if a in (U, V):
        return i % 3 == 1
    if a in (X, Y):
        return i % 3 == 2 or i == 6 * j + 6
    return False


def ds_map(j):
    """Enumeration `dsMap` of the Lean file (indices (Fin (2j+2) x Fin 5) + Fin j + Fin 3)."""
    k = 6 * j + 7
    out = []
    for a in range(2 * j + 2):
        out += [7 * (3 * a) + W, 7 * (3 * a + 1) + U, 7 * (3 * a + 1) + V,
                7 * (3 * a + 2) + X, 7 * (3 * a + 2) + Y]
    out += [7 * (6 * b + 5) + W for b in range(j)]
    out += [7 * (6 * j + 6) + X, 7 * (6 * j + 6) + Y, 7 * k]
    return out


def nbrs(n, E):
    N = [set() for _ in range(n)]
    for a, b in E:
        N[a].add(b)
        N[b].add(a)
    return N


def connected(n, E, skip=None):
    N = [[] for _ in range(n)]
    for idx, (a, b) in enumerate(E):
        if idx != skip:
            N[a].append(b)
            N[b].append(a)
    seen = {0}
    st = [0]
    while st:
        v = st.pop()
        for u in N[v]:
            if u not in seen:
                seen.add(u)
                st.append(u)
    return len(seen) == n


def check_lp0_central(j, central):
    k = 6 * j + 7
    deg = [0] * k
    for a, b in central:
        deg[a] += 1
        deg[b] += 1
        require(b == (a + 1) % k, 'K_2 pairs join consecutive blocks')
    for t in range(3):
        deg[k - 3 + t] += 1
    require(all(d == 1 for d in deg), 'every z_i has degree 1 in the central graph')
    sigma = 1
    require(0 < sigma <= k // 3, 'sigma range')


def gamma_dp(n, E, order, indep=False):
    N = nbrs(n, E)
    pos = {v: i for i, v in enumerate(order)}
    last = [max([pos[v]] + [pos[u] for u in N[v]]) for v in range(n)]
    frontier, states = [], {(): 0}
    for i, v in enumerate(order):
        new = {}
        for key, sz in states.items():
            st = dict(zip(frontier, key))
            for ins in (0, 1):
                if ins and indep and any(st.get(u) == 0 for u in N[v]):
                    continue
                s2 = dict(st)
                if ins:
                    s2[v] = 0
                    for u in N[v]:
                        if s2.get(u) == 2:
                            s2[u] = 1
                else:
                    s2[v] = 1 if any(s2.get(u) == 0 for u in N[v]) else 2
                k2 = tuple(s2[u] for u in frontier + [v])
                if new.get(k2, 10 ** 9) > sz + ins:
                    new[k2] = sz + ins
        frontier = frontier + [v]
        keep = [t for t, u in enumerate(frontier) if last[u] > i]
        drop = [t for t, u in enumerate(frontier) if last[u] <= i]
        states = {}
        for key, sz in new.items():
            if any(key[t] == 2 for t in drop):
                continue
            k2 = tuple(key[t] for t in keep)
            if states.get(k2, 10 ** 9) > sz:
                states[k2] = sz
        frontier = [frontier[t] for t in keep]
    return states[()]


def main():
    check_block_is_petersen_minus_path()
    nc = block_lemma()
    print('block lemma: exactly one link pair monochromatic in all %d block colourings' % nc)
    for j in range(1, 7):
        k, n, E, central = build(j)
        require(len(set(map(frozenset, E))) == len(E) and all(a != b for a, b in E), 'simple graph')
        N = nbrs(n, E)
        require(all(len(N[v]) == 3 for v in range(n)), 'cubic')
        require(connected(n, E), 'connected')
        require(all(connected(n, E, skip=e) for e in range(len(E))), 'bridgeless')
        require(k % 2 == 1, 'k odd => not 3-edge-colourable (block lemma + alternation)')
        check_lp0_central(j, central)
        require(n == 7 * k + 1, 'n = 7k + sigma')
        D = sorted(set(ds_map(j)))
        require(len(ds_map(j)) == len(D), 'dsMap injective')
        require(D == [v for v in range(n) if in_D(j, v)], 'image of dsMap = inD')
        Ds = set(D)
        require(all(v in Ds or N[v] & Ds for v in range(n)), 'D dominates')
        require(all(not (N[v] & Ds) for v in D), 'D independent')
        require(len(D) == 11 * j + 13 == 2 * k - (j + 1), 'size of D')
        mu_max = n // GT3_ORDER
        require(len(D) < 2 * k - mu_max, 'gamma <= |D| < 2k - mu for every admissible mu')
        print('j=%d k=%d n=%d |D|=%d  2k=%d  mu<=%d  => gamma <= %d < %d <= 2k-mu'
              % (j, k, n, len(D), 2 * k, mu_max, len(D), 2 * k - mu_max))
    for j in range(1, 2001):
        k = 6 * j + 7
        for mu in range(0, (7 * k + 1) // 50 + 1):
            require(11 * j + 13 + (4 * j + 24) // 25 <= 2 * k - mu, 'gap bound j=%d mu=%d' % (j, mu))
        require((4 * j + 24) // 25 == -(-4 * j // 25) >= 1, 'gap = ceil(4j/25) >= 1')
    print('gap: |D_j| + ceil(4j/25) <= 2k - mu for all 50 mu <= 7k+1, j = 1..2000')
    k, n, E, _ = build(1)
    order = []
    for i in range(k):
        order += [7 * i + a for a in (U, V, S, T, W, X, Y)]
        if i == k - 3:
            order.append(7 * k)
    g = gamma_dp(n, E, order)
    ind = gamma_dp(n, E, order, indep=True)
    require(g == 24 and ind == 24, 'exact gamma = i = 24 for k=13')
    print('k=13: exact gamma = i = 24 (frontier DP); conjecture predicts 26 - mu >= 25')
    D = sorted(ds_map(1))
    print('D(k=13) =', ' '.join('h' if v == 7 * k else '%s%d' % (NAME[v % 7], v // 7) for v in D))
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
