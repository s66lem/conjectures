"""Verification for the second gonality of crown graphs (Cenek et al., AJC 96(3) 395-411, p. 403).

Run: python -O -W error verify.py
Vertices of Cr_{2n}: u_i = i, w_i = n + i (0 <= i < n); u_i ~ w_j iff i != j.
"""
import itertools
import random
import sys


def check(cond, msg):
    # explicit check: asserts vanish under -O
    if not cond:
        sys.exit("FAIL: " + msg)


def crown(n):
    adj = [[] for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                adj[i].append(n + j)
                adj[n + j].append(i)
    return adj


def cycle(k):
    return [[(v - 1) % k, (v + 1) % k] for v in range(k)]


def reduce_at(D, q, adj):
    """q-reduced divisor equivalent to effective D (Dhar)."""
    D = list(D)
    V = len(D)
    while True:
        burned = [False] * V
        burned[q] = True
        stack, cnt = [q], [0] * V
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if not burned[y]:
                    cnt[y] += 1
                    if cnt[y] > D[y]:
                        burned[y] = True
                        stack.append(y)
        if all(burned):
            return D
        for x in range(V):
            if not burned[x]:
                for y in adj[x]:
                    if burned[y]:
                        D[x] -= 1
                        D[y] += 1


def equiv(D1, D2, adj):
    return reduce_at(D1, 0, adj) == reduce_at(D2, 0, adj)


def rank_ge(D, r, adj):
    """rank(D) >= r for effective D, by recursion over debt placements."""
    if r == 0:
        return True
    for v in range(len(D)):
        Dv = reduce_at(D, v, adj)
        if Dv[v] < 1:
            return False
        Dv[v] -= 1
        if not rank_ge(Dv, r - 1, adj):
            return False
    return True


def gon(adj, r):
    V = len(adj)
    d = 1
    while True:
        for c in itertools.combinations_with_replacement(range(V), d):
            D = [0] * V
            for v in c:
                D[v] += 1
            if rank_ge(D, r, adj):
                return d
        d += 1


def alpha2(adj):
    V = len(adj)
    dist = []
    for s in range(V):
        dd = [-1] * V
        dd[s] = 0
        q = [s]
        for x in q:
            for y in adj[x]:
                if dd[y] < 0:
                    dd[y] = dd[x] + 1
                    q.append(y)
        dist.append(dd)
    best = 0
    for k in range(1, V + 1):
        if any(all(dist[a][b] > 2 for a, b in itertools.combinations(S, 2))
               for S in itertools.combinations(range(V), k)):
            best = k
        else:
            break
    return best


def certified(D, E, adj):
    """True if D - E is NOT equivalent to an effective divisor, via the
    max-legal-set certificate: prune V minus {D<E}; empty result => no legal set."""
    W = {v for v in range(len(D)) if D[v] >= E[v]}
    if len(W) == len(D):
        return False
    changed = True
    while changed:
        changed = False
        for v in list(W):
            if D[v] - E[v] < sum(1 for y in adj[v] if y not in W):
                W.discard(v)
                changed = True
    return not W


def normalize(D, n, adj):
    """Proof step: fire a vertex with >= n-1 chips or an adjacent pair with
    >= n-2 chips each while possible; sum of squares must strictly drop."""
    D = list(D)
    while True:
        S = next(([v] for v in range(2 * n) if D[v] >= n - 1), None)
        if S is None:
            S = next(([x, y] for x in range(n) for y in adj[x]
                      if D[x] >= n - 2 and D[y] >= n - 2), None)
        if S is None:
            return D
        before = sum(x * x for x in D)
        for v in S:
            for y in adj[v]:
                if y not in S:
                    D[v] -= 1
                    D[y] += 1
        check(min(D) >= 0 and sum(x * x for x in D) < before, "potential drop")


def proof_pipeline(D, n, adj):
    """Lower-bound argument for n >= 5 applied to one effective divisor of degree 2n-3."""
    N = normalize(D, n, adj)
    check(equiv(N, D, adj), "normalization keeps class")
    for side in (range(n), range(n, 2 * n)):
        z = [v for v in side if N[v] == 0]
        if len(z) >= 2:
            E = [0] * (2 * n)
            E[z[0]] = E[z[1]] = 1
            return certified(N, E, adj)
    return False


def lean_n4_table():
    """Mirror of `cube_table` in the Lean file: every column-sorted normalized degree-5
    divisor on Cr8 is certified by the debt (0,0)+(0,2) or (0,0)+(1,2) via pruning."""
    n = 4
    adj = crown(n)
    idx = lambda s, i: s * n + i
    pairs = [(idx(0, 0), idx(0, 2)), (idx(0, 0), idx(1, 2))]
    surv = 0
    for c in itertools.combinations_with_replacement(range(9), 4):
        D = [0] * 8
        for i, ci in enumerate(c):
            D[idx(0, i)], D[idx(1, i)] = ci // 3, ci % 3
        if sum(D) != 5 or any(D[x] >= 2 and D[y] >= 2 for x in range(8) for y in adj[x]):
            continue
        surv += 1
        check(any(certified(D, [int(v == p) + int(v == q) for v in range(8)], adj)
                  for p, q in pairs), "n=4 sorted table")
    check(surv == 34, "34 sorted survivors")
    # orbits of normalized degree-5 divisors under Aut (index permutations and side swap)
    orbits = set()
    for vals in itertools.product(range(3), repeat=8):
        if sum(vals) != 5 or any(vals[x] == 2 and vals[y] == 2 for x in range(8) for y in adj[x]):
            continue
        cols = lambda sw: tuple(sorted((vals[idx(sw, i)], vals[idx(1 - sw, i)]) for i in range(n)))
        orbits.add(min(cols(0), cols(1)))
    check(len(orbits) == 17, "17 orbits")
    print(f"n=4 Lean table: {surv} sorted normalized divisors certified by 2 debts; {len(orbits)} Aut-orbits")


def lean_n3_table():
    """Mirror of `crownD3_check`: firing vectors for D = u0+u1+u2 on Cr6 and every debt x+y."""
    table = [[0,2,2,2,1,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,1,0,1,1],[0,1,1,1,0,0],[0,1,1,1,0,0],
             [0,0,0,0,0,0],[2,0,2,1,2,1],[0,0,0,0,0,0],[1,0,1,0,1,0],[1,1,1,1,0,1],[1,0,1,0,1,0],
             [0,0,0,0,0,0],[0,0,0,0,0,0],[2,2,0,1,1,2],[1,1,0,0,0,1],[1,1,0,0,0,1],[1,1,1,1,1,0],
             [1,1,1,0,1,1],[1,0,1,0,1,0],[1,1,0,0,0,1],[1,1,1,0,1,1],[1,1,0,0,0,1],[1,0,1,0,1,0],
             [0,1,1,1,0,0],[1,1,1,1,0,1],[1,1,0,0,0,1],[1,1,0,0,0,1],[1,1,1,1,0,1],[0,1,1,1,0,0],
             [0,1,1,1,0,0],[1,0,1,0,1,0],[1,1,1,1,1,0],[1,0,1,0,1,0],[0,1,1,1,0,0],[1,1,1,1,1,0]]
    adj = crown(3)
    D = [1, 1, 1, 0, 0, 0]
    for x in range(6):
        for y in range(6):
            f = table[6 * x + y]
            for v in range(6):
                lap = sum(f[v] - f[u] for u in adj[v])
                check(D[v] - (v == x) - (v == y) - lap >= 0, "n=3 table")
    print("n=3 Lean table: rank(u0+u1+u2) >= 2 on Cr6 via 36 firing vectors")


def main():
    # Calibration from the paper.
    check(gon(cycle(4), 2) == 3, "gon2(C4) = 3")
    check(alpha2(cycle(4)) == 1, "alpha2(C4) = 1")
    check(gon(crown(5), 2) == 8, "gon2(Cr10) = 8 (Thm 3.3)")
    print("calibration: gon2(C4)=3, gon2(Cr10)=8 ok")

    # alpha_2 and the conjectured value.
    for n in range(3, 7):
        check(alpha2(crown(n)) == 2, "alpha2(Cr_2n) = 2")
    # n = 3: Cr6 = C6 and the bound 2n-2 = 4 is not attained.
    check(gon(crown(3), 2) == 3, "gon2(Cr6) = 3")
    for n in (4, 5):
        check(gon(crown(n), 2) == 2 * n - 2, "exhaustive gon2")
    print("alpha2 = 2 (n=3..6); gon2(Cr6)=3 < 4; gon2(Cr8)=6, gon2(Cr10)=8 exhaustive")

    # Upper bound: explicit members of |(n-1)(u1+w1)| cover every degree-2 debt.
    for n in range(3, 11):
        adj = crown(n)
        V = 2 * n

        def div(pairs):
            D = [0] * V
            for v, c in pairs:
                D[v] += c
            return D
        u, w = (lambda i: i), (lambda i: n + i)
        A = div([(u(0), n - 1), (w(0), n - 1)])
        fam = [A,
               div([(u(k), 1) for k in range(1, n)] + [(w(k), 1) for k in range(1, n)]),
               div([(u(0), n - 1)] + [(u(k), 1) for k in range(1, n)]),
               div([(w(0), n - 1)] + [(w(k), 1) for k in range(1, n)])]
        for k in range(1, n):
            fam.append(div([(u(k), n - 1), (w(0), n - 2), (w(k), 1)]))
            fam.append(div([(w(k), n - 1), (u(0), n - 2), (u(k), 1)]))
        for F in fam:
            check(equiv(F, A, adj), "family member equivalent")
        for x, y in itertools.combinations_with_replacement(range(V), 2):
            E = div([(x, 1), (y, 1)])
            check(any(all(F[v] >= E[v] for v in range(V)) for F in fam), "cover E")
        if n <= 7:
            check(rank_ge(A, 2, adj), "rank >= 2 directly")
    print("upper bound: rank((n-1)(u1+w1)) >= 2 via explicit cover, n=3..10")

    # Boundary lemma: |d S| = a(n-1-b) + b(n-1-a) + 2m.
    for n in range(5, 61):
        for a in range(n + 1):
            for b in range(n + 1):
                if (a, b) in ((0, 0), (n, n)):
                    continue
                for m in range(max(0, a + b - n), min(a, b) + 1):
                    if a * (n - 1 - b) + b * (n - 1 - a) + 2 * m <= 2 * n - 3:
                        check((a, b, m) in ((1, 0, 0), (0, 1, 0), (1, 1, 0), (n - 1, n, n - 1),
                                            (n, n - 1, n - 1), (n - 1, n - 1, n - 2)),
                              "boundary lemma")
    # Formula check against brute force for small n.
    for n in (4, 5):
        adj = crown(n)
        for mask in range(1, 2 ** (2 * n) - 1):
            S = {v for v in range(2 * n) if mask >> v & 1}
            a = sum(1 for v in S if v < n)
            b = len(S) - a
            m = sum(1 for i in range(n) if i in S and n + i in S)
            cut = sum(1 for v in S for y in adj[v] if y not in S)
            check(cut == a * (n - 1 - b) + b * (n - 1 - a) + 2 * m, "cut formula")
    print("boundary lemma ok n=5..60; cut formula ok n=4,5")

    # Lower bound pipeline: exhaustive n=5, sampled n=6..12.
    def effective(n, d):
        for c in itertools.combinations_with_replacement(range(2 * n), d):
            D = [0] * (2 * n)
            for v in c:
                D[v] += 1
            yield D
    adj = crown(5)
    cnt = 0
    for D in effective(5, 7):
        check(proof_pipeline(D, 5, adj), "pipeline n=5")
        cnt += 1
    print(f"proof pipeline: all {cnt} effective degree-7 divisors on Cr10 certified")
    rng = random.Random(127)
    for n in range(6, 13):
        adj = crown(n)
        for _ in range(300):
            D = [0] * (2 * n)
            for _ in range(2 * n - 3):
                D[rng.randrange(2 * n)] += 1
            check(proof_pipeline(D, n, adj), "pipeline sample")
    print("proof pipeline: 300 random divisors each for n=6..12 certified")

    # n = 4 (cube Q3): after normalization every effective degree-5 divisor has a certifying degree-2 debt.
    adj = crown(4)
    cnt = 0
    for D0 in effective(4, 5):
        D = normalize(D0, 4, adj)
        check(equiv(D, D0, adj), "n=4 normalization keeps class")
        ok = any(certified(D, [int(v == x) + int(v == y) for v in range(8)], adj)
                 for x, y in itertools.combinations_with_replacement(range(8), 2))
        check(ok, "n=4 certificate")
        cnt += 1
    print(f"n=4: all {cnt} effective degree-5 divisors on Cr8 have rank <= 1 (certificates)")
    lean_n4_table()
    lean_n3_table()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
