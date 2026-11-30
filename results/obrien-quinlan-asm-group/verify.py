r"""Checks for O'Brien-Quinlan Conjecture 8.2 (ELA 41 (2025) 288-303, arXiv:2405.13611).

Exact integer/rational arithmetic, standard library only.
Run: python -O -W error verify.py   (uses require(), not assert).

1. Lemma 3.2 and Theorem 3.3 for every ASM of size <= 7: an idempotent ASM E != I has
   nullity >= 2, and nullity 2 forces E to be E1 or E1^T at five positions (identity elsewhere).
2. The E1 placement used in the Lean file (columns s1 -> e_s4, s5 -> e_s2,
   s3 -> e_s1 - e_s2 + e_s3 - e_s4 + e_s5) is an idempotent ASM of rank k - 2.
3. Theorem 5.4 construction theta(sigma) for n = 1..5: every theta(sigma) is a singular ASM,
   theta is injective and multiplicative.
4. Sizes 6 and 7 (n = 3, 4 with k = n + 3): for every placement of E1 / E1^T, no 2-generated
   subgroup of X_E = {ASM A : EAE = A, rank A = rank E} is a nonabelian group of order n!.
"""
import itertools
import time
from fractions import Fraction
from math import factorial


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def asm_rows(c, k):
    out = []

    def rec(j, s, d):
        if j == k:
            if s == 1:
                out.append(tuple(d))
            return
        d.append(0)
        rec(j + 1, s, d)
        d.pop()
        if s == 0 and c[j] == 0:
            d.append(1)
            rec(j + 1, 1, d)
            d.pop()
        if s == 1 and c[j] == 1:
            d.append(-1)
            rec(j + 1, 0, d)
            d.pop()
    rec(0, 0, [])
    return out


def enum(k, rowgroups=(), colpairs=()):
    """All k x k ASMs whose rows in each rowgroup are equal and whose column pairs are equal."""
    rowfirst = {r: g[0] for g in rowgroups for r in g[1:]}
    res, cache = [], {}

    def rec(i, c, rows):
        if i == k:
            if all(x == 1 for x in c):
                res.append(tuple(rows))
            return
        if i in rowfirst:
            d = rows[rowfirst[i]]
            cands = [d] if all(c[j] + d[j] in (0, 1) for j in range(k)) else []
        else:
            if c not in cache:
                cache[c] = asm_rows(c, k)
            cands = cache[c]
        for d in cands:
            if any(d[a] != d[b] for a, b in colpairs):
                continue
            rec(i + 1, tuple(c[j] + d[j] for j in range(k)), rows + [d])
    rec(0, tuple([0] * k), [])
    return res


def is_asm_vec(v):
    s = 0
    for x in v:
        s += x
        if s not in (0, 1):
            return False
    return s == 1


def is_asm(A):
    k = len(A)
    return all(is_asm_vec(A[i]) for i in range(k)) and \
        all(is_asm_vec([A[i][j] for i in range(k)]) for j in range(k))


def mul(A, B):
    Bt = list(zip(*B))
    return tuple(tuple(sum(a * b for a, b in zip(r, c)) for c in Bt) for r in A)


def rank(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    r, ncol = 0, (len(M[0]) if M else 0)
    for col in range(ncol):
        p = next((i for i in range(r, len(M)) if M[i][col] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col] / M[r][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def T(A):
    return tuple(zip(*A))


def ident(k):
    return tuple(tuple(int(i == j) for j in range(k)) for i in range(k))


E1 = ((0, 0, 1, 0, 0), (0, 1, -1, 0, 1), (0, 0, 1, 0, 0), (1, 0, -1, 1, 0), (0, 0, 1, 0, 0))


def e1ext(k, s):
    """Columns: s1 -> e_s4, s5 -> e_s2, s3 -> e_s1 - e_s2 + e_s3 - e_s4 + e_s5, else e_c."""
    s1, s2, s3, s4, s5 = s
    cols = []
    for c in range(k):
        v = [0] * k
        if c == s1:
            v[s4] = 1
        elif c == s5:
            v[s2] = 1
        elif c == s3:
            for i, sg in ((s1, 1), (s2, -1), (s3, 1), (s4, -1), (s5, 1)):
                v[i] += sg
        else:
            v[c] = 1
        cols.append(v)
    return tuple(tuple(cols[c][r] for c in range(k)) for r in range(k))


def theta(n, sigma, i0=0):
    """Columns T0, B0 -> e_B0; T1, B1 -> e_T1; mid x -> e_{mid sigma(x)}, plus
    e_T0 - e_T1 - e_B0 + e_B1 when sigma(x) = i0."""
    k = n + 4
    T0, T1, B0, B1 = 0, 1, n + 2, n + 3
    cols = []
    for c in range(k):
        v = [0] * k
        if c in (T0, B0):
            v[B0] = 1
        elif c in (T1, B1):
            v[T1] = 1
        else:
            x = c - 2
            v[sigma[x] + 2] += 1
            if sigma[x] == i0:
                v[T0] += 1
                v[T1] -= 1
                v[B0] -= 1
                v[B1] += 1
        cols.append(v)
    return tuple(tuple(cols[c][r] for c in range(k)) for r in range(k))


def X_E(k, s):
    E = e1ext(k, s)
    s1, s2, s3, s4, s5 = s
    r = rank(E)
    # E A = A forces rows s1, s3, s5 equal; A E = A forces columns s1 = s4 and s5 = s2
    X = [A for A in enum(k, [[s1, s3, s5]], [(s1, s4), (s2, s5)]) if rank(A) == r]
    require(E in set(X) and all(mul(E, A) == A == mul(A, E) for A in X), "X_E description")
    return E, X


def subgroups2(E, X):
    """All subgroups of the semigroup X generated by at most two elements."""
    Xs = set(X)
    fin = []
    for A in X:
        P, m = A, 1
        while P != E and P in Xs and m < 400:
            P = mul(P, A)
            m += 1
        if P == E:
            fin.append(A)
    groups = set()
    for a, b in itertools.combinations_with_replacement(fin, 2):
        H, fr, good = {E}, [E], True
        while fr and good:
            nf = []
            for h in fr:
                for g in (a, b):
                    p = mul(h, g)
                    if p not in Xs:
                        good = False
                        break
                    if p not in H:
                        H.add(p)
                        nf.append(p)
                if not good:
                    break
            fr = nf
        if good:
            groups.add(frozenset(H))
    return groups


def main():
    t0 = time.time()
    # 1. Lemma 3.2 and Theorem 3.3
    require(e1ext(5, (0, 1, 2, 3, 4)) == E1, "E1ext(0..4) is E1")
    count = 0
    for k in range(1, 8):
        I = ident(k)
        for A in enum(k):
            if A == I or mul(A, A) != A:
                continue
            nul = k - rank(A)
            require(nul >= 2, "Lemma 3.2 at k=%d" % k)
            if nul == 2:
                count += 1
                ok = any(A == e1ext(k, s) or T(A) == e1ext(k, s)
                         for s in itertools.combinations(range(k), 5))
                require(ok, "Theorem 3.3 at k=%d" % k)
    print("1. Lemma 3.2 and Theorem 3.3 hold for all ASMs of size <= 7 "
          "(%d nullity-2 idempotents)" % count)

    # 2. E1 placements
    for k in range(5, 10):
        for s in itertools.combinations(range(k), 5):
            E = e1ext(k, s)
            require(is_asm(E) and mul(E, E) == E and rank(E) == k - 2, "E1ext k=%d" % k)
    print("2. every E1 placement for k = 5..9 is an idempotent ASM of rank k - 2")

    # 3. Theorem 5.4
    for n in range(1, 6):
        perms = list(itertools.permutations(range(n)))
        th = {p: theta(n, p) for p in perms}
        require(len(set(th.values())) == len(perms), "theta injective n=%d" % n)
        for p in perms:
            M = th[p]
            require(is_asm(M) and rank(M) == n + 2, "theta ASM of rank n+2, n=%d" % n)
            require(M[0] == M[n + 3], "rows T0 and B1 equal")
        for p in perms:
            for q in perms:
                pq = tuple(p[q[x]] for x in range(n))
                require(mul(th[p], th[q]) == th[pq], "theta multiplicative n=%d" % n)
    print("3. Theorem 5.4: theta is an injective homomorphism S_n -> SA_{n+4}, n = 1..5")

    # 4. no S_n in nullity-2 groups of size n + 3, n = 3, 4
    for k in (6, 7):
        n = k - 3
        for s in itertools.combinations(range(k), 5):
            for tr in (False, True):
                E, X = X_E(k, s)
                if tr:
                    E, X = T(E), [T(A) for A in X]
                for H in subgroups2(E, X):
                    require(not (len(H) == factorial(n) and
                                 any(mul(a, b) != mul(b, a) for a in H for b in H)),
                            "S_%d inside SA_%d" % (n, k))
        print("4. size %d: no 2-generated nonabelian group of order %d! in any nullity-2 X_E"
              % (k, n))
    print("elapsed %.1f s" % (time.time() - t0))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
