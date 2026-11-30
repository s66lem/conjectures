r"""Verifier: svtla(P_n) for all n (Pawar-Singh-Bagga, Bull. ICA 103 (2025) 82-113, Problem 2.5).

Claim: svtla(P_n) = 3 for every n >= 3 except n = 7, and svtla(P_7) = 4.

A labeling of P_n (vertices v_1..v_n, edges e_i = v_i v_{i+1}) is a pair of lists
a = (f(v_1),...,f(v_n)), a permutation of 1..n, and b = (f(e_1),...,f(e_{n-1})), a permutation of n+1..2n-1.
w(v_i) = sum of labels of the neighbours of v_i plus labels of the edges at v_i.

Checks:
 1. explicit labelings with 3 weights for n in SMALL;
 2. families F0, F1, F2, F3 (n = 0,1,2,3 mod 4) valid for every n in their class up to NMAX;
 3. exhaustive search: P_7 has no labeling with <= 3 weights; an explicit P_7 labeling with 4 weights;
 4. lower bound: for n >= 4 the weights of v_1, v_2, v_3 are pairwise distinct (checked exhaustively n <= 7;
    PROOF.md gives the general argument).
Stdlib only. Run: python -O -W error verify.py
"""
import sys

NMAX = 1200


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def weights(a, b):
    n = len(a)
    w = []
    for i in range(n):
        s = 0
        if i > 0:
            s += a[i - 1] + b[i - 1]
        if i < n - 1:
            s += a[i + 1] + b[i]
        w.append(s)
    return w


def check(a, b):
    """Return number of distinct weights if (a,b) is a super vertex total local antimagic labeling, else None."""
    n = len(a)
    if sorted(a) != list(range(1, n + 1)) or sorted(b) != list(range(n + 1, 2 * n)):
        return None
    w = weights(a, b)
    if any(w[i] == w[i + 1] for i in range(n - 1)):
        return None
    return len(set(w))


# ---------- families ----------
def mid(n, L, R, d, e, s, t, va, vb):
    """va/vb: dict position -> (c, k) meaning label c*n + k; positions not listed use the periodic middle
    a_i = i + d[i%4] + t, b_i = 2n - i + e[i%4] + s. Negative keys -j mean position n - j (1-based)."""
    a = []
    for i in range(1, n + 1):
        key = i if i in va else (i - n if (i - n) in va else None)
        a.append(va[key][0] * n + va[key][1] if key is not None else i + d[i % 4] + t)
    b = []
    for i in range(1, n):
        key = i if i in vb else (i - n if (i - n) in vb else None)
        b.append(vb[key][0] * n + vb[key][1] if key is not None else 2 * n - i + e[i % 4] + s)
    return a, b


def F0(n):  # n = 0 mod 4, n >= 4: the paper's labeling with f(e_i) = 2n - i, no exceptional positions
    return mid(n, 0, 0, (-1, 0, 0, 1), (0, 0, 0, 0), 0, 0, {}, {})


def F1(n):  # n = 1 mod 4, n >= 9
    va = {1: (0, 1), 2: (1, -3), 3: (1, -1), 4: (0, 2), -3: (1, -2), -2: (0, 4), -1: (0, 3), 0: (1, 0)}
    vb = {1: (1, 3), 2: (2, -1), 3: (1, 2), 4: (2, -4), -4: (1, 4), -3: (2, -2), -2: (1, 1), -1: (2, -3)}
    return mid(n, 4, 4, (-2, 0, 1, 1), (0, 0, 0, 0), 0, 0, va, vb)


def F2(n):  # n = 2 mod 4, n >= 10
    va = {1: (1, -4), 2: (0, 1), 3: (1, 0), 4: (1, -3), -3: (1, -1), -2: (1, -2), -1: (0, 2), 0: (0, 4)}
    vb = {1: (1, 2), 2: (1, 6), 3: (2, -2), 4: (1, 3), -4: (1, 5), -3: (1, 4), -2: (2, -1), -1: (1, 1)}
    return mid(n, 4, 4, (-2, -2, -1, 1), (2, 2, 2, 2), 0, 0, va, vb)


def F3(n):  # n = 3 mod 4, n >= N3 (see FAMILIES); endpoint weight 3n - 2 also occurs at an interior vertex
    va = {1: (0, 5), 2: (1, 0), 3: (1, -6), 4: (1, -7), 5: (1, -2), 6: (0, 2),
          -6: (1, -3), -5: (1, -4), -4: (0, 3), -3: (0, 1), -2: (1, -5), -1: (1, -1), 0: (0, 4)}
    vb = {1: (2, -2), 2: (1, 3), 3: (1, 6), 4: (1, 2), 5: (1, 1), 6: (2, -3),
          -7: (1, 5), -6: (1, 7), -5: (2, -5), -4: (1, 8), -3: (2, -4), -2: (1, 4), -1: (2, -1)}
    return mid(n, 6, 7, (0, 1, -1, 0), (-1, -1, -1, -1), 2, -1, va, vb)


# (residue, first n, family, expected weight set as (coef, const) pairs: {c*n + k})
FAMILIES = [(0, 4, F0, ((2, 1), (4, 0), (4, 2))), (1, 9, F1, ((2, 0), (4, 0), (4, 2))),
            (2, 10, F2, ((1, 3), (4, 2), (4, 4))), (3, 15, F3, ((3, -2), (4, 0), (4, 2)))]

SMALL = {
    3: ([1, 2, 3], [4, 5]),
    4: ([1, 3, 2, 4], [5, 7, 6]),
    5: ([1, 4, 2, 5, 3], [7, 9, 8, 6]),
    6: ([1, 6, 2, 3, 4, 5], [8, 11, 7, 9, 10]),
    11: ([1, 11, 9, 3, 5, 2, 8, 4, 6, 10, 7], [19, 15, 18, 12, 13, 21, 17, 16, 14, 20]),
    15: ([3, 11, 14, 15, 5, 8, 4, 1, 13, 2, 12, 7, 6, 10, 9],
         [25, 18, 21, 20, 22, 29, 27, 16, 17, 23, 28, 19, 24, 26]),
    19: ([18, 19, 6, 2, 15, 4, 8, 7, 9, 10, 12, 11, 13, 14, 17, 3, 5, 16, 1],
         [32, 22, 33, 24, 21, 34, 31, 30, 29, 28, 27, 26, 25, 23, 36, 20, 37, 35]),
    23: ([19, 18, 3, 1, 20, 22, 8, 7, 9, 10, 12, 11, 13, 14, 16, 15, 17, 2, 4, 5, 23, 21, 6],
         [43, 29, 44, 27, 42, 24, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 45, 28, 26, 41, 25, 40]),
}
P7_FOUR = ([1, 3, 6, 4, 5, 2, 7], [8, 12, 13, 10, 11, 9])


def min_weights_exhaustive(n, K):
    """Exhaustive DFS: does P_n have a labeling with <= K distinct weights? Returns a witness or None."""
    a = [0] * n
    b = [0] * (n - 1)
    w = [0] * n
    usedV = [False] * (n + 1)
    usedE = [False] * (2 * n)
    vals = []

    def rec(i):  # assign b[i-1] (edge e_i) and a[i] (vertex v_{i+1}); then w of v_i is complete
        if i == n:
            x = a[n - 2] + b[n - 2]
            if x == w[n - 2]:
                return None
            if x not in vals and len(vals) >= K:
                return None
            w[n - 1] = x
            return (a[:], b[:])
        for e in range(n + 1, 2 * n):
            if usedE[e]:
                continue
            usedE[e] = True
            b[i - 1] = e
            base = e if i == 1 else a[i - 2] + b[i - 2] + e
            for v in range(1, n + 1):
                if usedV[v]:
                    continue
                x = base + v
                if i > 1 and x == w[i - 2]:
                    continue
                new = x not in vals
                if new and len(vals) >= K:
                    continue
                if new:
                    vals.append(x)
                usedV[v] = True
                a[i] = v
                w[i - 1] = x
                r = rec(i + 1)
                usedV[v] = False
                if new:
                    vals.pop()
                if r:
                    return r
            usedE[e] = False
        return None

    for v in range(1, n + 1):
        usedV[v] = True
        a[0] = v
        r = rec(1)
        usedV[v] = False
        if r:
            return r
    return None


def main():
    # 1. small explicit labelings
    for n, (a, b) in SMALL.items():
        require(check(a, b) == 3, "small n=%d" % n)
    print("explicit 3-weight labelings OK for n in", sorted(SMALL))

    # 2. families
    covered = set(SMALL)
    for r, n0, F, ws in FAMILIES:
        for n in range(n0, NMAX + 1, 4):
            a, b = F(n)
            require(check(a, b) == 3, "family r=%d n=%d" % (r, n))
            require(set(weights(a, b)) == {c * n + k for c, k in ws}, "weight set r=%d n=%d" % (r, n))
            covered.add(n)
        print("family n=%d mod 4 OK for %d <= n <= %d" % (r, n0, NMAX))
    missing = [n for n in range(3, NMAX + 1) if n not in covered and n != 7]
    print("n in [3, %d] without a 3-weight labeling in this file:" % NMAX, missing[:20], "..." if len(missing) > 20 else "")

    # 3. n = 7
    require(check(*P7_FOUR) == 4, "P7 four-weight labeling")
    require(min_weights_exhaustive(7, 3) is None, "P7 has a 3-weight labeling?")
    print("P_7: exhaustive search finds no labeling with <= 3 weights; explicit 4-weight labeling OK")

    # 4. lower bound 3 for n >= 4 (exhaustive for small n; general proof in PROOF.md)
    for n in range(4, 8):
        require(min_weights_exhaustive(n, 2) is None, "n=%d has a 2-weight labeling?" % n)
    print("no labeling with <= 2 weights for 4 <= n <= 7")
    return missing


if __name__ == "__main__":
    m = main()
    require(not m, "some n has no 3-weight labeling here")
    print("RESULT: svtla(P_n) = 3 for 3 <= n <= %d, n != 7; svtla(P_7) = 4" % NMAX)
    print("ALL CHECKS PASSED")
