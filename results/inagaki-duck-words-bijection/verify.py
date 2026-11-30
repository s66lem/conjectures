r"""Standalone check for the Duck-word / peaks involution (Inagaki-Pramatarova, ECA 6:2 (2026)
#S2R14, Open Problem 6.1; arXiv:2510.14956).

Words use letters 1..d (1, 2, 3 = X, Y, Z). A ballot word has every letter n times and every prefix
satisfies #1 >= #2 >= ... >= #d. peaks(w) = number of maximal runs of 1; xy = #factors "12";
xx = #factors "11". An (n, i)-Duck word is a d = 3 ballot word with exactly i letters 2 not
immediately preceded by 1.

Checks:
  1. phi (the (A, J) -> ([1, n-1] \ J, [1, n-1] \ A) involution) on all words for d = 2 (n <= 8),
     d = 3 (n <= 6), d = 4 (n <= 4): phi(w) is a ballot word, phi is an involution, the skeleton and
     Q are preserved, xy(phi w) = xx(w) + 1 and xx(phi w) + 1 = xy(w).
  2. Exact DP: Duck(n, i) = N_{3, i+1, n} for n <= 11 and the d = 4 analogue for n <= 5.
  3. Paper Tables 3 and 4, A338403 row 7, Narayana symmetry for d = 2, and the n = 1 indexing check.
Stdlib only.
"""
import sys
from collections import Counter


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def ballot_words(d, n):
    out = []
    cnt = [0] * (d + 1)
    w = []

    def rec():
        if len(w) == d * n:
            out.append(tuple(w))
            return
        for a in range(1, d + 1):
            if cnt[a] < n and (a == 1 or cnt[a] < cnt[a - 1]):
                cnt[a] += 1
                w.append(a)
                rec()
                w.pop()
                cnt[a] -= 1

    rec()
    return out


def factor(w, s):
    return sum(1 for i in range(len(w) - 1) if (w[i], w[i + 1]) == s)


def peaks(w):
    return sum(1 for i in range(len(w)) if w[i] == 1 and (i + 1 == len(w) or w[i + 1] != 1))


def duck(w):
    return sum(1 for i in range(len(w)) if w[i] == 2 and (i == 0 or w[i - 1] != 1))


def decompose(w):
    """Skeleton v (letters >= 2) and gaps g[t] = number of 1s immediately before v[t]."""
    v, g, run = [], [], 0
    for a in w:
        if a == 1:
            run += 1
        else:
            v.append(a)
            g.append(run)
            run = 0
    require(run == 0, "ballot word ends with 1")
    return tuple(v), g


def compose(v, g):
    w = []
    for a, k in zip(v, g):
        w.extend([1] * k)
        w.append(a)
    return tuple(w)


def triple(w, n):
    """(v, Q, A, J) as in the Lean file: T = gap positions, B = cumulative sums at T."""
    v, g = decompose(w)
    ypos = [t for t, a in enumerate(v) if a == 2]
    yidx = {t: j for j, t in enumerate(ypos)}
    cum, B, T = 0, set(), set()
    for t, k in enumerate(g):
        cum += k
        if k > 0:
            T.add(t)
            B.add(cum)
    Q = {t for t in T if v[t] != 2}
    A = B - {n}
    J = {yidx[t] for t in T if t in yidx} - {0}
    return v, Q, A, J


def untriple(v, Q, A, J, n):
    ypos = [t for t, a in enumerate(v) if a == 2]
    T = sorted({0} | Q | {ypos[j] for j in J})
    xs = sorted(A | {n})
    require(len(T) == len(xs), "|T| = |B|")
    g = [0] * len(v)
    prev = 0
    for t, x in zip(T, xs):
        g[t] = x - prev
        prev = x
    return compose(v, g)


def valid(v, Q, A, J, n):
    ypos = [t for t, a in enumerate(v) if a == 2]
    U = set(range(1, n))
    if not (A <= U and J <= U and Q.isdisjoint(ypos) and len(A) == len(J) + len(Q)):
        return False
    for s in range(n):
        q = sum(1 for t in Q if t < ypos[s])
        if len([a for a in A if a <= s]) > len([j for j in J if j <= s]) + q:
            return False
    return True


def phi(w, n):
    v, Q, A, J = triple(w, n)
    U = set(range(1, n))
    return untriple(v, Q, U - J, U - A, n)


def check_phi(d, nmax):
    total = 0
    for n in range(1, nmax + 1):
        W = ballot_words(d, n)
        S = set(W)
        for w in W:
            v, Q, A, J = triple(w, n)
            require(valid(v, Q, A, J, n), "triple of a ballot word is valid: %s" % (w,))
            require(untriple(v, Q, A, J, n) == w, "decomposition is invertible: %s" % (w,))
            require(factor(w, (1, 2)) == len(J) + 1, "xy = |J| + 1")
            require(peaks(w) == len(A) + 1, "peaks = |A| + 1")
            require(peaks(w) == n - factor(w, (1, 1)), "peaks = n - xx")
            u = phi(w, n)
            require(u in S, "phi(w) not a ballot word: d=%d w=%s" % (d, w))
            require(phi(u, n) == w, "phi not an involution: %s" % (w,))
            require(factor(u, (1, 2)) == factor(w, (1, 1)) + 1, "xy(phi w) != xx(w)+1: %s" % (w,))
            require(factor(u, (1, 1)) + 1 == factor(w, (1, 2)), "xx(phi w)+1 != xy(w): %s" % (w,))
            require(peaks(u) == n + 1 - factor(w, (1, 2)), "peaks(phi w) != n+1-xy(w)")
            vu, Qu, _, _ = triple(u, n)
            require(vu == v and Qu == Q, "skeleton or Q changed")
            if d == 3:
                require(duck(w) == n - factor(w, (1, 2)), "duck = n - xy")
        total += len(W)
        # Every valid triple comes from a word (surjectivity of the decomposition).
        if d == 2 or (d == 3 and n <= 4):
            triples = set()
            for w in W:
                v, Q, A, J = triple(w, n)
                triples.add((v, frozenset(Q), frozenset(A), frozenset(J)))
            for v in {tr[0] for tr in triples}:
                cnt = sum(1 for tr in triples if tr[0] == v)
                require(cnt == count_valid(v, n), "valid triples for v = %s" % (v,))
    return total


def subsets(xs):
    xs = list(xs)
    for mask in range(1 << len(xs)):
        yield {xs[i] for i in range(len(xs)) if mask >> i & 1}


def count_valid(v, n):
    ypos = set(t for t, a in enumerate(v) if a == 2)
    others = [t for t in range(len(v)) if t not in ypos]
    U = list(range(1, n))
    return sum(1 for Q in subsets(others) for A in subsets(U) for J in subsets(U)
               if valid(v, Q, A, J, n))


def dp_tables(d, nmax):
    """duck[n][i] = #{xy = n-i}, nar[n][l-1] = #{peaks = l}."""
    duckt, nar = {}, {}
    for n in range(1, nmax + 1):
        layer = {(tuple([0] * d), 0): Counter({(0, 0): 1})}
        for _ in range(d * n):
            nxt = {}
            for (c, last), poly in layer.items():
                for a in range(1, d + 1):
                    if c[a - 1] < n and (a == 1 or c[a - 1] < c[a - 2]):
                        c2 = list(c)
                        c2[a - 1] += 1
                        key = (tuple(c2), a)
                        dxy = 1 if (last == 1 and a == 2) else 0
                        dpk = 1 if (a == 1 and last != 1) else 0
                        tgt = nxt.setdefault(key, Counter())
                        for (p, q), m in poly.items():
                            tgt[(p + dxy, q + dpk)] += m
            layer = nxt
        fin = Counter()
        for poly in layer.values():
            fin.update(poly)
        duckt[n] = [sum(m for (p, q), m in fin.items() if p == n - i) for i in range(n)]
        nar[n] = [sum(m for (p, q), m in fin.items() if q == l) for l in range(1, n + 1)]
        require(sum(m for (p, q), m in fin.items() if q == 0) == 0, "no word with 0 peaks")
    return duckt, nar


def main():
    tot = 0
    for d, nmax in ((2, 8), (3, 6), (4, 4)):
        tot += check_phi(d, nmax)
    print("phi: valid, involutive, v/Q preserved, xy <-> xx+1 on %d words" % tot)

    paper_t3 = {1: [1], 2: [2, 3], 3: [5, 23, 14], 4: [14, 131, 233, 84],
                5: [42, 664, 2339, 2367, 594], 6: [132, 3166, 18520, 36265, 24714, 4719]}
    a338403_r7 = [429, 14545, 127511, 408311, 527757, 266219, 40898]
    paper_t4 = {1: [1], 2: [5, 9], 3: [42, 236, 184], 4: [462, 5354, 12268, 5940],
                5: [6006, 118914, 543119, 737129, 257636]}

    n3 = 11
    duckt, nar = dp_tables(3, n3)
    for n in range(1, n3 + 1):
        require(duckt[n] == nar[n], "Duck(n,i) != N_{3,i+1,n} at n=%d" % n)
    for n, row in paper_t3.items():
        require(nar[n] == row, "Table 3 row %d" % n)
        require(duckt[n] == row, "Duck row %d" % n)
    require(nar[7] == a338403_r7, "A338403 row 7")
    print("d=3: Duck(n,i) = N_{3,i+1,n} for n <= %d; Table 3 and A338403 row 7 reproduced" % n3)

    # Literal indexing l = i fails at n = 1: one (1,0)-Duck word, no path with 0 peaks.
    require(duckt[1][0] == 1, "one (1,0)-Duck word")
    W1 = ballot_words(3, 1)
    require(W1 == [(1, 2, 3)] and duck(W1[0]) == 0 and peaks(W1[0]) == 1, "n = 1 data")

    _, nar2 = dp_tables(2, 12)
    for n in range(1, 13):
        require(nar2[n] == nar2[n][::-1], "Narayana symmetry at n=%d" % n)
    print("d=2: Narayana symmetry for n <= 12")

    duck4, nar4 = dp_tables(4, 5)
    for n in range(1, 6):
        require(duck4[n] == nar4[n], "d=4 analogue at n=%d" % n)
        require(nar4[n] == paper_t4[n], "Table 4 row %d" % n)
    print("d=4: analogue holds for n <= 5; Table 4 reproduced")

    ex = tuple("XYZ".index(c) + 1 for c in "XYXXZYYZXZYZ")
    im = "".join("XYZ"[a - 1] for a in phi(ex, 4))
    require(im == "XYXZYXYZXZYZ", "worked example: got %s" % im)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
