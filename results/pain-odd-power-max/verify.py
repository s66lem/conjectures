"""Checks for the resolution of the odd-power conjecture in Pain, INTEGERS 26 (2026) #A125.

Theorem: for odd q >= 1 and n >= 2,
    max_{sigma in S_n} sum_k (k - sigma(k))^q = max_{1 <= s <= n//2} F(n, s, q),
    F(n, s, q) = sum_{i=1}^{s} (n - 2i + 1)^q - (n - s) s^q   (value of sigma_{n,s}).
Stdlib only; uses explicit checks so that `python -O` still verifies.
"""
import itertools
from fractions import Fraction as Fr


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def sigma(n, s):
    # (1+s, 2+s, ..., n, s, s-1, ..., 1), paper eq. (3)
    return list(range(1 + s, n + 1)) + list(range(s, 0, -1))


def value(perm, q):
    return sum((k - p) ** q for k, p in enumerate(perm, start=1))


def F(n, s, q):
    return sum((n - 2 * i + 1) ** q for i in range(1, s + 1)) - (n - s) * s ** q


def sr0(n, s, k):
    # 0-based shift-and-reverse map used in the Lean file (srFun)
    return k + s if k < n - s else n - 1 - k


def fam_max(n, q):
    return max(F(n, s, q) for s in range(1, n // 2 + 1))


def A(s, q):
    return s ** q - (s - 1) ** q


def certificate(n, q):
    """Return (s, c) from the proof and check every inequality it uses (exact arithmetic)."""
    vals = [F(n, s, q) for s in range(1, n // 2 + 1)]
    s = 1 + vals.index(max(vals))
    u = n - 2 * s + 1
    a, b = Fr(A(s, q)), Fr(A(s + 1, q))
    psi = lambda t: Fr(t ** q + s ** q, t + s)
    if s + 1 <= n // 2 and u - 2 >= s:
        c = max(a, psi(u - 2))
    else:
        c = a
    h = lambda t: Fr(t) ** q - c * t
    M = c * s - s ** q
    check(a <= c <= b, "c outside [A(s), A(s+1)] for n=%d q=%d" % (n, q))
    # integer maximum of the concave sequence h(-j), j >= 0, sits at j = s
    check(all(h(-j) <= M for j in range(0, n + 1)), "negative part bound n=%d q=%d" % (n, q))
    check(M >= 0, "M < 0")
    check(h(u) >= M, "h(u) < M for n=%d q=%d" % (n, q))
    p_next = max(n - 2 * s - 1, 0)
    check(max(h(p_next), 0) <= M, "h+(p_{s+1}) > M for n=%d q=%d" % (n, q))
    # G_c(s') <= G_c(s) for all s' (the bound used for an arbitrary permutation)
    p = [max(n - 2 * i + 1, 0) for i in range(1, n + 1)]
    G = lambda sp: sum(max(h(p[i]), 0) for i in range(sp)) + (n - sp) * M
    Gs = G(s)
    check(Gs == F(n, s, q), "G_c(s) != F(sigma_{n,s})")
    check(all(G(sp) <= Gs for sp in range(0, n + 1)), "G_c not maximal at s")
    return s, c


def main():
    # 1. paper Tables 1 (q=3) and 2 (q=5), n = 1..12
    t1 = [0, 0, 6, 24, 60, 120, 240, 420, 672, 1008, 1512, 2160]
    t2 = [0, 0, 30, 240, 1020, 3240, 8640, 19740, 40320, 77280, 138600, 234720]
    for n in range(2, 13):
        check(fam_max(n, 3) == t1[n - 1], "Table 1 n=%d" % n)
        check(fam_max(n, 5) == t2[n - 1], "Table 2 n=%d" % n)
        for s in range(1, n // 2 + 1):
            check(value(sigma(n, s), 3) == F(n, s, 3), "eq. (4) n=%d s=%d" % (n, s))

    # 1b. 0-based Lean encoding: srFun is a bijection and has value F(n, s)
    for n in range(1, 30):
        for s in range(0, n + 1):
            img = [sr0(n, s, k) for k in range(n)]
            check(sorted(img) == list(range(n)), "srFun bijective n=%d s=%d" % (n, s))
            for q in (1, 3, 5):
                check(sum((k - img[k]) ** q for k in range(n)) == F(n, s, q), "srFun value n=%d s=%d" % (n, s))

    # 2. brute force over S_n
    for n in range(2, 9):
        perms = list(itertools.permutations(range(1, n + 1)))
        for q in (1, 3, 5, 7, 9):
            check(max(value(pm, q) for pm in perms) == fam_max(n, q), "brute force n=%d q=%d" % (n, q))

    # 3. Lemma: 0 <= t <= s  =>  t^q + s^q <= A(s) (t + s)
    for q in (3, 5, 7, 9, 11):
        for s in range(1, 40):
            for t in range(0, s + 1):
                check(t ** q + s ** q <= A(s, q) * (t + s), "lemma q=%d s=%d t=%d" % (q, s, t))

    # 4. Delta identity: F(n,s)-F(n,s-1) = u^q + s^q - (u+s) A(s), u = n-2s+1 (F(n,0)=0)
    for q in (3, 5, 7):
        for n in range(2, 60):
            for s in range(1, n // 2 + 1):
                u = n - 2 * s + 1
                prev = F(n, s - 1, q) if s > 1 else 0
                check(F(n, s, q) - prev == u ** q + s ** q - (u + s) * A(s, q), "Delta identity")

    # 5. proof certificate for many (n, q)
    count = 0
    for q in (3, 5, 7, 9, 11, 13, 21):
        for n in range(2, 121):
            certificate(n, q)
            count += 1
    print("%d proof certificates verified" % count)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
