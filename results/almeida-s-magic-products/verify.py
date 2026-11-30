r"""Verification for M. Almeida, BICA 106 (2026) 59-81, Problems 2.8 and 2.15.

Run: python -O -W error verify.py   (pure stdlib, about 1 s)

Checks
 1. Reduction (exact rational linear algebra): for small (n,r), the solution space of
    {A l = lam * 1} for G = K(n,r) box C4 / K(n,r) x C4 equals the space cut out by the
    pair/row (resp. block) conditions used in NOTES.md.
 2. Explicit zero-signed-sum partitions (n = 3 via closed-form Skolem / hooked Skolem
    sequences, n = 5 tables in both parities of r, 4-block extension) for many (n,r).
 3. Full graph check: the resulting labelings of K(n,r) box C4 are S-magic with constant
    h(n(r-1)+2) for h = h_min and h_min + 5; K(n,r) x C4 labelings with constant (r-1)a.
 4. Exhaustive minimality for tiny cases: h_min - 1 is infeasible (n,r) in {(3,2),(3,3),(5,2)}.
"""
from fractions import Fraction
import itertools, sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


# ---------------------------------------------------------------- graphs
def kr_vertices(n, r):
    return [(i, p) for p in range(r) for i in range(n)]


def cart_c4(n, r):
    V = [(i, p, m) for (i, p) in kr_vertices(n, r) for m in range(4)]
    idx = {v: k for k, v in enumerate(V)}
    adj = [[] for _ in V]
    for (i, p, m) in V:
        for (j, q, mm) in V:
            if mm == m and q != p:
                adj[idx[(i, p, m)]].append(idx[(j, q, mm)])
            if (j, q) == (i, p) and (mm - m) % 4 in (1, 3):
                adj[idx[(i, p, m)]].append(idx[(j, q, mm)])
    return V, idx, adj


def direct_c4(n, r):
    V = [(i, p, m) for (i, p) in kr_vertices(n, r) for m in range(4)]
    idx = {v: k for k, v in enumerate(V)}
    adj = [[] for _ in V]
    for (i, p, m) in V:
        for (j, q, mm) in V:
            if q != p and (mm - m) % 4 in (1, 3):
                adj[idx[(i, p, m)]].append(idx[(j, q, mm)])
    return V, idx, adj


def is_s_magic(adj, lab):
    if len(set(lab)) != len(lab) or min(lab) < 1:
        return None
    w = {sum(lab[u] for u in a) for a in adj}
    return w.pop() if len(w) == 1 else None


# ---------------------------------------------------------------- exact linear algebra
def rref_rank(rows, ncols):
    M = [list(map(Fraction, r)) for r in rows]
    rank, col = 0, 0
    while rank < len(M) and col < ncols:
        piv = next((k for k in range(rank, len(M)) if M[k][col] != 0), None)
        if piv is None:
            col += 1
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for k in range(len(M)):
            if k != rank and M[k][col] != 0:
                f = M[k][col]
                M[k] = [a - f * b for a, b in zip(M[k], M[rank])]
        rank += 1
        col += 1
    return rank


def same_space(eqA, eqB, ncols):
    ra, rb = rref_rank(eqA, ncols), rref_rank(eqB, ncols)
    return ra == rb == rref_rank(eqA + eqB, ncols)


def check_reduction():
    # variables: labels l_v (N of them), then lam, then a (auxiliary constant)
    for n, r in [(3, 2), (3, 3), (5, 2), (4, 2)]:
        V, idx, adj = cart_c4(n, r)
        N = len(V)
        nc = N + 2
        eqA = []
        for v in range(N):  # A l - lam = 0
            row = [0] * nc
            for u in adj[v]:
                row[u] += 1
            row[N] = -1
            eqA.append(row)
        # project out the auxiliary a: add a = l(i,0,0)+l(i,0,2) to both systems
        def pair(i, p, m1, m2):
            row = [0] * nc
            row[idx[(i, p, m1)]] += 1
            row[idx[(i, p, m2)]] += 1
            row[N + 1] = -1
            return row
        defa = [pair(0, 0, 0, 2)]
        eqB = []
        for (i, p) in kr_vertices(n, r):
            eqB.append(pair(i, p, 0, 2))
            eqB.append(pair(i, p, 1, 3))
        for p in range(r):
            for m in range(4):
                row = [0] * nc
                for i in range(n):
                    row[idx[(i, p, m)]] += 2
                row[N + 1] = -n
                eqB.append(row)
        row = [0] * nc
        row[N] = 2
        row[N + 1] = -(n * (r - 1) + 2)
        eqB.append(row)
        require(same_space(eqA + defa, eqB, nc), f"cartesian reduction n={n} r={r}")
    for n, r in [(2, 2), (3, 2), (2, 3)]:
        V, idx, adj = direct_c4(n, r)
        N = len(V)
        nc = N + 2
        eqA = []
        for v in range(N):
            row = [0] * nc
            for u in adj[v]:
                row[u] += 1
            row[N] = -1
            eqA.append(row)
        def block(p, par):
            row = [0] * nc
            for i in range(n):
                for m in (par, par + 2):
                    row[idx[(i, p, m)]] += 1
            row[N + 1] = -1
            return row
        defa = [block(0, 0)]
        eqB = [block(p, par) for p in range(r) for par in (0, 1)]
        row = [0] * nc
        row[N] = 1
        row[N + 1] = -(r - 1)
        eqB.append(row)
        require(same_space(eqA + defa, eqB, nc), f"direct reduction n={n} r={r}")


# ---------------------------------------------------------------- constructions
# A group is a list of (sign, value); balanced <=> sum sign*value == 0.

def base5_even(r):
    """n = 5, r = 2u: rows t = 0..3, j = 0..u-1; first 3 - t % 2 entries positive."""
    u = r // 2
    T = [[lambda j: 2*j + 1, lambda j: 10*u + j + 1, lambda j: 15*u - j, lambda j: 12*u + j + 1, lambda j: 13*u + j + 1],
         [lambda j: 2*j + 2, lambda j: 18*u + j + 1, lambda j: 4*u + j + 1, lambda j: 5*u + j + 1, lambda j: 9*u + j + 1],
         [lambda j: 2*u + 2*j + 1, lambda j: 11*u + j + 1, lambda j: 18*u - j, lambda j: 15*u + j + 1, lambda j: 16*u + j + 1],
         [lambda j: 2*u + 2*j + 2, lambda j: 19*u + j + 1, lambda j: 6*u + j + 1, lambda j: 7*u + j + 1, lambda j: 8*u + j + 1]]
    return [[(1 if c < 3 - t % 2 else -1, T[t][c](j)) for c in range(5)] for t in range(4) for j in range(u)]


def base5_odd(r):
    """n = 5, r odd: rows t = 0..1, j = 0..r-1; first 2 entries positive; 3r + 1 unused."""
    T = [[lambda j: 3*r + 2*j + 2, lambda j: 7*r + j + 2, lambda j: j + 1, lambda j: 2*r + j + 1, lambda j: 8*r + j + 2],
         [lambda j: 3*r + 2*j + 3, lambda j: 9*r + j + 2, lambda j: r + j + 1, lambda j: 5*r + j + 2, lambda j: 6*r + j + 2]]
    return [[(1 if c < 2 else -1, T[t][c](j)) for c in range(5)] for t in range(2) for j in range(r)]


def askol(s, d):
    """Skolem sequence of order 4s: pair (a_d, a_d + d), d = 1..4s, tiles [1, 8s]."""
    if d % 2 == 0:
        return 4*s + (4*s + 2 - d) // 2 - 1
    if d == 1:
        return s
    if d == 2*s - 1:
        return 2*s
    if d == 4*s - 1:
        return 2*s + 1
    if d >= 2*s + 1:
        return (4*s - 1 - d) // 2
    return s + (2*s - 1 - d) // 2 + 1


def ahook(k, d):
    """O'Keefe hooked Skolem sequence of order 4k+2: pairs tile [1, 8k+3] u {8k+5}."""
    if d == 4*k + 2:
        return 4*k + 3
    if d % 2 == 0:
        return (4*k + 2 - d) // 2
    if d == 1:
        return 7*k + 3
    if d == 2*k + 1:
        return 4*k + 2
    if d == 4*k + 1:
        return 2*k + 1
    if d >= 2*k + 3:
        return 4*k + 3 + (4*k + 1 - d) // 2
    return 5*k + 2 + (2*k + 1 - d) // 2


def check_skolem():
    for s in range(1, 51):
        m = 4 * s
        cells = sorted([askol(s, d) for d in range(1, m + 1)] + [askol(s, d) + d for d in range(1, m + 1)])
        require(cells == list(range(1, 2*m + 1)), f"skolem s={s}")
    for k in range(1, 51):
        m = 4 * k + 2
        cells = sorted([ahook(k, d) for d in range(1, m + 1)] + [ahook(k, d) + d for d in range(1, m + 1)])
        require(cells == list(range(1, 2*m)) + [2*m + 1], f"hooked skolem k={k}")


def base3(r):
    m = 2 * r
    A = (lambda d: askol(r // 2, d)) if r % 2 == 0 else (lambda d: ahook((r - 1) // 2, d))
    return [[(1, d), (1, A(d) + m), (-1, A(d) + d + m)] for d in range(1, m + 1)]


def construction(n, r):
    """2r balanced n-sets with distinct values in [1, h_min - 1]: base n0 in {3, 5}, then 4-blocks."""
    n0 = 3 if n % 4 == 3 else 5
    G = base3(r) if n0 == 3 else (base5_even(r) if r % 2 == 0 else base5_odd(r))
    y = 2 * n0 * r + (r % 2) + 1
    for _ in range((n - n0) // 4):
        for g in G:
            g += [(1, y), (-1, y + 1), (-1, y + 2), (1, y + 3)]
            y += 4
    return G


def hmin(n, r):
    return 2 * n * r + 1 if r % 2 == 0 else 2 * n * r + 2


def check_construction(n, r):
    G = construction(n, r)
    require(len(G) == 2 * r and all(len(g) == n for g in G), f"shape n={n} r={r}")
    vals = [v for g in G for _, v in g]
    require(len(set(vals)) == 2 * n * r and min(vals) >= 1 and max(vals) <= hmin(n, r) - 1,
            f"range n={n} r={r}")
    require(all(sum(s * v for s, v in g) == 0 for g in G), f"balance n={n} r={r}")
    return G


def label_cartesian(n, r, h):
    G = construction(n, r)
    V, idx, adj = cart_c4(n, r)
    lab = [0] * len(V)
    for p in range(r):
        for half, (m1, m2) in enumerate([(0, 2), (1, 3)]):
            g = G[2 * p + half]
            for i, (s, e) in enumerate(g):
                lab[idx[(i, p, m1)]] = h + s * e
                lab[idx[(i, p, m2)]] = h - s * e
    return adj, lab


def label_direct(n, r, k):
    N = 4 * r * n
    pairs = [(t, N + 1 - t) for t in range(1, 2 * r * n + 1)]
    blocks = [[] for _ in range(2 * r)]
    for t, pr in enumerate(pairs):
        blocks[t % (2 * r)].append(list(pr))
    for b in blocks:  # block j holds pair j (t = j+1 <= 2r), whose top element is among the 2r largest
        b[0][1] += k
    V, idx, adj = direct_c4(n, r)
    lab = [0] * len(V)
    for p in range(r):
        for par in (0, 1):
            flat = [x for pr in blocks[2 * p + par] for x in pr]
            spots = [(i, p, m) for i in range(n) for m in (par, par + 2)]
            for v, x in zip(spots, flat):
                lab[idx[v]] = x
    return adj, lab


def balanced(vals):
    t = sum(vals)
    if t % 2:
        return False
    reach = 1
    for x in vals:
        reach |= reach << x
    return (reach >> (t // 2)) & 1 == 1


def feasible(n, groups, pool):
    pool = sorted(pool, reverse=True)
    def rec(rem, k):
        if k == 0:
            return not rem
        x, rest = rem[0], rem[1:]
        for c in itertools.combinations(rest, n - 1):
            if balanced((x,) + c) and rec([y for y in rest if y not in c], k - 1):
                return True
        return False
    return rec(pool, groups)


def main():
    check_reduction()
    print("reduction: Cartesian and direct S-magic conditions match (exact rank)")

    check_skolem()
    print("skolem: closed-form Skolem (m = 4s) and hooked Skolem (m = 4k+2) sequences, s, k = 1..50")
    cnt = 0
    for n in (3, 5, 7, 9, 11, 13, 15):
        for r in range(2, 41):
            check_construction(n, r)
            cnt += 1
    print(f"constructions: {cnt} (n,r) pairs balanced, distinct, inside [1, h_min-1]")

    gcnt = 0
    for n, r in [(3, 2), (3, 3), (5, 2), (5, 3), (7, 2), (7, 3), (9, 2), (11, 3), (3, 4), (5, 5)]:
        for h in (hmin(n, r), hmin(n, r) + 5):
            adj, lab = label_cartesian(n, r, h)
            lam = is_s_magic(adj, lab)
            require(lam == h * (n * (r - 1) + 2), f"cartesian magic n={n} r={r} h={h}: {lam}")
            gcnt += 1
    for n, r in [(2, 2), (3, 2), (2, 3), (4, 3), (5, 2)]:
        for k in (0, 1, 7):
            adj, lab = label_direct(n, r, k)
            lam = is_s_magic(adj, lab)
            require(lam == (r - 1) * (n * (4 * r * n + 1) + k), f"direct magic n={n} r={r} k={k}")
            gcnt += 1
    print(f"graph labelings: {gcnt} S-magic labelings checked with the predicted constants")

    for n, r in [(3, 2), (3, 3), (5, 2)]:
        h = hmin(n, r) - 1
        pools = [p for p in itertools.combinations(range(1, h), 2 * n * r)]
        require(not any(feasible(n, 2 * r, list(p)) for p in pools), f"minimality n={n} r={r}")
    print("minimality: h_min - 1 infeasible for (3,2), (3,3), (5,2)")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
