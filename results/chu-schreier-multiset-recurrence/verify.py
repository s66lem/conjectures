r"""Verifier for the recurrence of Schreier-type multisets.

Chu, Geng, King, Miller, Tresch, Vasseur, INTEGERS 26 (2026) #A53, Section 5, Problem 2.

a_n = |A^{(s)}_{p,q,n}|, where A^{(s)}_{p,q,n} is the set of sub-multisets F of
{1^s, ..., (n-1)^s, n} with n in F and q * min F >= p * |F|.

Claim (proved in lean/Conjectures/ChuSchreierMultisetRecurrence.lean): with C the q x q companion
matrix of x^q - y^p (C e_j = e_{j+1}, C e_{q-1} = y^p e_0), S(C) = I + C + ... + C^s and
D(y) = det(I - y S(C)) in Z[y],
    deg D = q + p s,  D(0) = 1,  leading coefficient +-1,
    sum_{k=0}^{q+ps} D_k a_{n-k} = 0   for every n >= q + p s   (a_0 = 0).

Checks:
 1. brute-force multiset counts against the slack-family recursion used in the proof
    (G(n+1, j) = sum_i G(n, j+i) + [n+1 = ceil(p(1+j)/q)], G(n, j+q) = G(n-p, j));
 2. deg D, D(0), lead D, and the recurrence from n = q + ps on (s <= 5, p <= 6, q <= 5);
 3. the start index q + ps is sharp for the polynomial D on most of that grid (reported);
 4. the closed forms for q = 1 and s = 1;
 5. the five printed data sets and conjectured recurrences of Section 5;
 6. the observed (unproved) sharpening: D(1) = 0 iff gcd(s, q) > 1, and then D/(1 - y)
    already annihilates (a_n).

Run: python -O -W error verify.py
"""
import itertools
import sys
from functools import lru_cache
from math import gcd

FAILS = []


def require(cond, msg):
    if not cond:
        FAILS.append(msg)


# ---------- literal counts ----------
def count_brute(s, p, q, n, j=0):
    """Multiplicity vectors (c_1..c_{n-1}) in {0..s}^{n-1}; F = c + {n}.
    Condition: q x >= p (|F| + j) for every x in F (j = 0 is q min F >= p |F|)."""
    if n == 0:
        return 0
    tot = 0
    for c in itertools.product(range(s + 1), repeat=n - 1):
        k = 1 + sum(c)
        m = next((i + 1 for i, x in enumerate(c) if x), n)
        if q * m >= p * (k + j):
            tot += 1
    return tot


def make_G(s, p, q):
    """The slack family via the two recursions proved in Lean (G_rec, G_shift)."""

    @lru_cache(maxsize=None)
    def G(n, j):
        if n == 0:
            return 0
        if j >= q:
            return G(n - p, j - q) if n >= p else 0
        nc = (p * (1 + j) + q - 1) // q
        return sum(G(n - 1, j + i) for i in range(s + 1)) + (1 if n == nc else 0)

    return G


def counts(s, p, q, N):
    G = make_G(s, p, q)
    return [G(n, 0) for n in range(N + 1)]  # index 0 is a_0 = 0


# ---------- polynomial helpers over Z ----------
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def padd(a, b):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] += x
    return r


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    res = [0]
    for j in range(n):
        if M[0][j] == [0]:
            continue
        minor = [row[:j] + row[j + 1:] for row in M[1:]]
        t = pmul(M[0][j], det(minor))
        res = padd(res, t if j % 2 == 0 else [-x for x in t])
    return res


def Dpoly(s, p, q):
    """det(I - y S(C)) with the entry formula of Kmat_apply:
    K[r][c] = [r = c] - sum_{k <= s} [r = (c+k) mod q] y^{1 + p floor((c+k)/q)}."""
    K = [[[0] for _ in range(q)] for _ in range(q)]
    for r in range(q):
        for c in range(q):
            e = [1] if r == c else [0]
            for k in range(s + 1):
                if r == (c + k) % q:
                    t = 1 + p * ((c + k) // q)
                    e = padd(e, [0] * t + [-1])
            K[r][c] = trim(e)
    return trim(det(K))


def residual(a, D, n):
    return sum(D[k] * (a[n - k] if n - k >= 0 else 0) for k in range(len(D)))


def main():
    # 1. literal counts vs the recursion of the proof (including the slack parameter j)
    for s in range(1, 4):
        for p in range(1, 5):
            for q in range(1, 5):
                G = make_G(s, p, q)
                nmax = 7 if s <= 2 else 6
                for n in range(0, nmax + 1):
                    for j in range(0, 2 * q + 2):
                        require(count_brute(s, p, q, n, j) == G(n, j), f"G mismatch {(s, p, q, n, j)}")

    # 2./3. structure of D and the recurrence from n = q + p s
    sharp = 0
    total = 0
    for s in range(1, 6):
        for p in range(1, 7):
            for q in range(1, 6):
                D = Dpoly(s, p, q)
                d = len(D) - 1
                require(d == q + p * s, f"deg D {(s, p, q)}")
                require(D[0] == 1, f"D(0) {(s, p, q)}")
                require(abs(D[-1]) == 1, f"lead D {(s, p, q)}")
                a = counts(s, p, q, d + 25)
                for n in range(d, d + 26):
                    require(residual(a, D, n) == 0, f"recurrence fails {(s, p, q, n)}")
                total += 1
                if residual(a, D, d - 1) != 0:
                    sharp += 1
    require(sharp > 0, "start index never sharp")

    # 4. q = 1 (paper Theorem 1) and s = 1 (Beanland et al.)
    for s in range(1, 6):
        for p in range(1, 7):
            ref = [1] + [0] * (p * s + 1)
            for i in range(s + 1):
                ref[1 + i * p] -= 1
            require(Dpoly(s, p, 1) == trim(ref), f"q=1 formula {(s, p)}")
    for p in range(1, 7):
        for q in range(1, 6):
            ref = [1]
            for _ in range(q):
                ref = pmul(ref, [1, -1])
            ref = padd(ref, [0] * (p + q) + [-1])
            require(Dpoly(1, p, q) == trim(ref), f"s=1 formula {(p, q)}")

    # 5. the five printed data sets and conjectured recurrences (Section 5)
    data = {  # (s,p,q): (a_1, a_2, ..., conjectured a_n = sum_i c_i a_{n-i})
        (2, 1, 2): ([1, 2, 4, 9, 19, 41, 88, 189, 406, 872, 1873, 4023, 8641], [1, 2, 1]),
        (2, 1, 3): ([1, 3, 6, 13, 31, 73, 169, 392, 912, 2121, 4930, 11460, 26642], [3, -3, 4, -2, 1]),
        (2, 1, 4): ([1, 3, 8, 18, 41, 100, 250, 617, 1501, 3643, 8877, 21689, 52984, 129303],
                    [3, -3, 3, 2, 1]),
        (2, 1, 5): ([1, 3, 9, 23, 54, 127, 314, 808, 2090, 5326, 13379, 33460, 83979, 211847],
                    [5, -10, 10, 0, -4, 1, 1]),
        (2, 3, 2): ([0, 1, 1, 2, 3, 5, 8, 14, 24, 40, 66, 110, 185, 311, 521, 871], [1, 0, 0, 2, 1, 1, 1]),
    }
    exact = {(2, 1, 3), (2, 1, 5)}
    for key, (terms, rec) in data.items():
        s, p, q = key
        require(counts(s, p, q, len(terms))[1:] == terms, f"paper data {key}")
        Cp = trim([1] + [-c for c in rec])
        D = Dpoly(s, p, q)
        if key in exact:
            require(D == Cp, f"D should equal conjectured char poly {key}")
        else:
            require(D == trim(pmul([1, -1], Cp)), f"D should equal (1-y) * char poly {key}")

    # 6. observed sharpening (not part of the Lean theorem)
    for s in range(1, 5):
        for p in range(1, 5):
            for q in range(1, 5):
                D = Dpoly(s, p, q)
                require((sum(D) == 0) == (gcd(s, q) > 1), f"D(1)=0 iff gcd(s,q)>1 {(s, p, q)}")
                if sum(D) == 0:
                    Dp = [sum(D[:k + 1]) for k in range(len(D) - 1)]  # D / (1 - y)
                    a = counts(s, p, q, len(D) + 40)
                    for n in range(len(Dp) - 1, len(D) + 41):
                        require(residual(a, Dp, n) == 0, f"D/(1-y) sharpening {(s, p, q, n)}")

    if FAILS:
        print("FAIL:", len(FAILS), "checks failed")
        for f in FAILS[:20]:
            print("  ", f)
        sys.exit(1)
    print(f"start index q+ps sharp for D on {sharp}/{total} grid triples")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
