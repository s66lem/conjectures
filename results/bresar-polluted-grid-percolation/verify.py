r"""Standalone checks for the negative answer to the Section 4 open problem of
Bresar, Hedzet, Henning, Australas. J. Combin. 96(1) (2026) 27-37 (arXiv:2506.18345).

Question: is m_k^max(P_m [] P_n, 2) = m(P_m [] P_n, 2) + k for k <= ceil((m-2)(n-2)/2)?

Checked here (coordinates are 0-indexed, matching the Lean file):
  * m(P_m [] P_n, 2) = ceil((m+n)/2) for 1 <= m, n <= 5, by brute force, and the Lean seed
    construction percolates and has the right size for 1 <= m, n <= 14.
  * The perimeter identity 4|S| = per(H) + 2e(S) + 2*sum(d_t - 2) on random instances.
  * 7x7, k=8: m(G-A,2) = 16 > 15 (lower bound via the plus gadget, upper witness).
  * 8x6, k=7: m(G-A,2) = 15 > 14 (T gadget).
  * 7 x (6p+1), k=8p: the Lean family satisfies every hypothesis of the gadget bound, so
    m(G-A,2) >= m(G,2) + k + p, for p = 1..8 (p = 1 is the 7x7 instance).
Run: python -O -W error verify.py
"""
import itertools
import random
import sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def grid(m, n):
    return {(x, y) for x in range(m) for y in range(n)}


def nb(v):
    x, y = v
    return ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))


def deg(v, X):
    return sum(u in X for u in nb(v))


def per(X):
    return sum(4 - deg(v, X) for v in X)


def edges(X):
    return sum(deg(v, X) for v in X) // 2


def closure(S, H):
    X = set(S)
    changed = True
    while changed:
        changed = False
        for v in H - X:
            if deg(v, X) >= 2:
                X.add(v)
                changed = True
    return X


def percolates(S, H):
    return set(S) <= H and closure(S, H) == H


def ceil_div(a, b):
    return -(-a // b)


def interior(v, m, n):
    return 0 < v[0] < m - 1 and 0 < v[1] < n - 1


def independent(A):
    return all(u not in A for v in A for u in nb(v))


def min_perc(H, start=0):
    """Smallest percolating set size of H, by exhaustive search from size `start`."""
    Hl = sorted(H)
    forced = [v for v in Hl if deg(v, H) <= 1]
    rest = [v for v in Hl if v not in forced]
    for s in range(max(start, len(forced)), len(Hl) + 1):
        for c in itertools.combinations(rest, s - len(forced)):
            if percolates(set(forced) | set(c), H):
                return s
    return len(Hl)


def seed_set(m, n):
    """The Lean `seedSet` (m <= n) and its transpose for m > n."""
    if m > n:
        return {(j, i) for (i, j) in seed_set(n, m)}
    s = (m + n + 1) // 2
    out = set()
    for t in range(s):
        out.add((t, t) if t < m else (0, min(2 * t - m + 1, n - 1)))
    return out


def check_grid_formula():
    for m in range(1, 6):
        for n in range(1, 6):
            G = grid(m, n)
            require(per(G) == 2 * (m + n), "per(G) = 2(m+n)")
            require(min_perc(G) == (m + n + 1) // 2, "m(P_m x P_n) for %dx%d" % (m, n))
    for m in range(1, 15):
        for n in range(1, 15):
            S = seed_set(m, n)
            require(len(S) <= (m + n + 1) // 2 and percolates(S, grid(m, n)), "seedSet")


def check_identity(trials=300, seed=7):
    r"""4|S| - 2e(S) - 2*sum(d-2) = per(closure) for sequential infection."""
    rnd = random.Random(seed)
    for _ in range(trials):
        m, n = rnd.randint(2, 7), rnd.randint(2, 7)
        H = {v for v in grid(m, n) if rnd.random() < 0.85}
        S = {v for v in H if rnd.random() < 0.4}
        X, loss = set(S), 0
        while True:
            cand = [v for v in H - X if deg(v, X) >= 2]
            if not cand:
                break
            v = rnd.choice(cand)
            loss += deg(v, X) - 2
            X.add(v)
        require(X == closure(S, H), "closure is order independent")
        require(4 * len(S) - 2 * edges(S) - 2 * loss == per(X), "perimeter identity")


def leaf_nbrs(A, w, m, n):
    """Lean `leafNbrs`: neighbours u of w outside A whose only neighbour outside A is w."""
    G = grid(m, n)
    out = []
    for u in nb(w):
        if u in G and u not in A:
            if all(z == w for z in nb(u) if z in G and z not in A):
                out.append(u)
    return out


def gadget_lower(m, n, A, W, ell):
    """Hypotheses and value of the Lean `polluted_gadget_bound`."""
    require(all(interior(a, m, n) for a in A) and independent(A), "A interior, independent")
    H = grid(m, n) - A
    require(per(H) == 2 * (m + n) + 4 * len(A), "per(G-A) = 2(m+n) + 4|A|")
    for w in W:
        require(w not in A and len(leaf_nbrs(A, w, m, n)) >= ell, "gadget centre")
    return ceil_div(2 * (m + n) + 4 * len(A) + (2 * ell - 4) * len(W), 4)


def rounds_to_fill(H, S):
    X, r = set(S), 0
    while True:
        new = {v for v in H - X if deg(v, X) >= 2}
        if not new:
            return r, X == H
        X |= new
        r += 1


def main():
    check_grid_formula()
    check_identity()

    # 7x7, k = 8: ring around (3,3).
    A = {(5, 3), (1, 3), (3, 5), (3, 1), (4, 4), (4, 2), (2, 4), (2, 2)}
    S = {(0, 0), (0, 4), (0, 6), (1, 2), (2, 0), (2, 3), (2, 5), (3, 2), (3, 4), (4, 1),
         (4, 3), (4, 5), (5, 2), (5, 6), (6, 0), (6, 4)}
    require(len(A) == 8 and 8 <= ceil_div(5 * 5, 2), "7x7 k range")
    lb = gadget_lower(7, 7, A, [(3, 3)], 4)
    H = grid(7, 7) - A
    require(lb == 16 and len(S) == 16 and percolates(S, H), "7x7 value 16")
    require(rounds_to_fill(H, S) == (5, True), "7x7 witness fills in 5 rounds (Lean S77_rounds)")
    require((7 + 7 + 1) // 2 + 8 == 15, "7x7 m(G)+k")
    print("7x7, k=8: m(G-A,2) = 16 > m(G,2)+k = 15")

    # 8x6, k = 7: T gadget at (3,2).
    A = {(5, 2), (4, 3), (4, 1), (1, 2), (2, 3), (2, 1), (3, 4)}
    S = {(0, 0), (0, 4), (1, 1), (1, 3), (2, 2), (2, 4), (3, 0), (3, 3), (3, 5), (4, 2),
         (5, 0), (5, 3), (5, 5), (6, 2), (7, 1)}
    require(len(A) == 7 and 7 <= ceil_div(6 * 4, 2), "8x6 k range")
    lb = gadget_lower(8, 6, A, [(3, 2)], 3)
    H = grid(8, 6) - A
    require(lb == 15 and len(S) == 15 and percolates(S, H), "8x6 value 15")
    require(rounds_to_fill(H, S) == (4, True), "8x6 witness fills in 4 rounds (Lean S86_rounds)")
    require((8 + 6 + 1) // 2 + 7 == 14, "8x6 m(G)+k")
    print("8x6, k=7: m(G-A,2) = 15 > m(G,2)+k = 14")

    # Family 7 x (6p+1): Lean famRow / famA / famW.
    def fam_row(i, r):
        return ((r == 3 and i in (1, 5)) or (r in (1, 5) and i == 3)
                or (r in (2, 4) and i in (2, 4)))

    for p in range(1, 9):
        m, n = 7, 6 * p + 1
        A = {(i, j) for i in range(m) for j in range(n) if fam_row(i, j % 6)}
        W = [(i, j) for i in range(m) for j in range(n) if i == 3 and j % 6 == 3]
        require(len(A) == 8 * p and len(W) == p, "family sizes")
        require(8 * p <= ceil_div((m - 2) * (n - 2), 2), "family k range")
        for w in W:
            require(len(leaf_nbrs(A, w, m, n)) == 4, "all four arms are leaves")
        lb = gadget_lower(m, n, A, W, 4)
        require(lb == (m + n + 1) // 2 + 8 * p + p == 12 * p + 4, "family bound")
    print("7 x (6p+1), k=8p, p=1..8: m(G-A,2) >= m(G,2) + k + p")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
