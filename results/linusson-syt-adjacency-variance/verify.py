r"""Verification of Linusson-Potka-Sulzgruber Conjecture 6.8 (ALCO 3(6) 2020, alco.133).

Checks, by exhaustive enumeration of (shifted) standard Young tableaux:
  A  sum_T C(X_c(T), j) = sum_{lambda/mu vertical strip, |.|=j, cells in cols >= c+1} f^mu   (all lambda, c, j)
  A' shifted: j=1 same form; j=2 with correction  - sum_{r>=c} N_r(lambda)
  B  sum_T X_c X_c' = sum_{z corner, col>=c'+1} sum_{z' corner of lambda-z, col>=c+1} f^(lambda-z-z')   (c<c')
  R  rectangle m x n: E C(X_c, j) = C(m,j) C(n+j-1,j) / C(mn,j)
  V  exact variances: square n^n -> n-1 (H and V); rectangle -> (n-1)(m-1)(n+1)/(mn-1);
     shifted staircase (n-1,...,1) -> n-3 (H and V), via an independent transfer-matrix DP.
Run: python -O -W error verify.py
"""
import itertools
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


# ---------- shapes ----------
def partitions(n, mx=None):
    mx = n if mx is None else mx
    if n == 0:
        yield ()
        return
    for k in range(min(n, mx), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r


def strict_partitions(n, mx=None):
    mx = n if mx is None else mx
    if n == 0:
        yield ()
        return
    for k in range(min(n, mx), 0, -1):
        for r in strict_partitions(n - k, k - 1):
            yield (k,) + r


def start(i, shifted):
    return i if shifted else 0


def valid(mu, shifted):
    r"""mu (zero rows allowed only at the end) is a partition / strict partition."""
    for i in range(len(mu) - 1):
        if mu[i + 1] == 0:
            if any(mu[i + 1:]):
                return False
            continue
        if mu[i] < mu[i + 1] or (shifted and mu[i] == mu[i + 1]):
            return False
    return all(x >= 0 for x in mu)


def norm(mu):
    return tuple(x for x in mu if x)


@lru_cache(None)
def nsyt(lam, shifted):
    lam = norm(lam)
    if not lam:
        return 1
    tot = 0
    for i in range(len(lam)):
        mu = list(lam)
        mu[i] -= 1
        if valid(mu, shifted):
            tot += nsyt(tuple(mu), shifted)
    return tot


def tableaux(lam, shifted):
    r"""All SYT as dicts cell -> entry."""
    m, N, out = len(lam), sum(lam), []

    def rec(sh, T, k):
        if k > N:
            out.append(dict(T))
            return
        for i in range(m):
            if sh[i] < lam[i] and (i == 0 or start(i - 1, shifted) + sh[i - 1] > start(i, shifted) + sh[i]):
                cell = (i, start(i, shifted) + sh[i])
                T[cell] = k
                sh[i] += 1
                rec(sh, T, k + 1)
                sh[i] -= 1
                del T[cell]

    rec([0] * m, {}, 1)
    return out


def width(lam, shifted):
    return max(start(i, shifted) + lam[i] for i in range(len(lam)))


def colX(T, W):
    r"""X[c] = #{(i,c): T(i,c+1) = T(i,c)+1} (horizontal adjacencies with left cell in column c)."""
    X = [0] * W
    for (i, c), v in T.items():
        if T.get((i, c + 1)) == v + 1:
            X[c] += 1
    return X


def vstrip_sum(lam, j, c, shifted):
    tot = 0
    for rows in itertools.combinations(range(len(lam)), j):
        mu = list(lam)
        for r in rows:
            mu[r] -= 1
        if any(start(r, shifted) + mu[r] < c + 1 for r in rows):
            continue
        if valid(mu, shifted):
            tot += nsyt(norm(mu), shifted)
    return tot


def corners(lam, shifted):
    out = []
    for i in range(len(lam)):
        mu = list(lam)
        mu[i] -= 1
        if valid(mu, shifted):
            out.append((i, start(i, shifted) + lam[i] - 1, norm(mu)))
    return out


# ---------- A, A', B ----------
def check_shapes(maxsize, shifted):
    gen = strict_partitions if shifted else partitions
    nA = nB = 0
    for size in range(1, maxsize + 1):
        for lam in gen(size):
            Ts = tableaux(lam, shifted)
            require(len(Ts) == nsyt(lam, shifted), "hook/count mismatch %r" % (lam,))
            W = width(lam, shifted)
            Xs = [colX(T, W) for T in Ts]
            for c in range(W - 1):
                for j in range(1, (3 if shifted else len(lam) + 1)):
                    lhs = sum(comb(x[c], j) for x in Xs)
                    rhs = vstrip_sum(lam, j, c, shifted)
                    if shifted and j == 2:
                        rhs -= sum(1 for T in Ts for r in range(c, len(lam))
                                   if (r + 1, r + 1) in T and T[(r, r + 1)] == T[(r, r)] + 1
                                   and T[(r + 1, r + 1)] == T[(r, r)] + 2)
                    require(lhs == rhs, "A lam=%r c=%d j=%d: %d vs %d" % (lam, c, j, lhs, rhs))
                    nA += 1
                for c2 in range(c + 1, W - 1):
                    lhs = sum(x[c] * x[c2] for x in Xs)
                    rhs = sum(nsyt(mu2, shifted)
                              for (_, col, mu) in corners(lam, shifted) if col >= c2 + 1
                              for (_, col2, mu2) in corners(mu, shifted) if col2 >= c + 1)
                    require(lhs == rhs, "B lam=%r c=%d c'=%d" % (lam, c, c2))
                    nB += 1
    return nA, nB


# ---------- exact distribution of total H / V adjacencies by DP ----------
def adj_dist(rows, shifted, vertical):
    L = len(rows)
    cur = {(tuple([0] * L), None): {0: 1}}
    for _ in range(sum(rows)):
        nxt = {}
        for (sh, last), poly in cur.items():
            for i in range(L):
                if sh[i] >= rows[i]:
                    continue
                c = start(i, shifted) + sh[i]
                if i > 0 and start(i - 1, shifted) + sh[i - 1] <= c:
                    continue
                ns = list(sh)
                ns[i] += 1
                add = 0
                if last is not None:
                    li, lc = last
                    add = int((li == i - 1 and lc == c) if vertical else (li == i and lc == c - 1))
                d = nxt.setdefault((tuple(ns), (i, c)), {})
                for a, v in poly.items():
                    d[a + add] = d.get(a + add, 0) + v
        cur = nxt
    tot = {}
    for poly in cur.values():
        for a, v in poly.items():
            tot[a] = tot.get(a, 0) + v
    return tot


def mean_var(dist):
    f = sum(dist.values())
    m = Fr(sum(a * v for a, v in dist.items()), f)
    return m, Fr(sum(a * a * v for a, v in dist.items()), f) - m * m


def main():
    nA, nB = check_shapes(9, False)
    print("unshifted |lambda|<=9: Thm A cases %d, Lemma B cases %d: OK" % (nA, nB))
    sA, sB = check_shapes(12, True)
    print("shifted   |lambda|<=12: Thm A' (j<=2) cases %d, Lemma B cases %d: OK" % (sA, sB))

    for m in range(1, 6):
        for n in range(2, 6):
            if m * n > 16:
                continue
            Ts = tableaux((n,) * m, False)
            Xs = [colX(T, n) for T in Ts]
            for c in range(n - 1):
                for j in range(m + 1):
                    got = Fr(sum(comb(x[c], j) for x in Xs), len(Ts))
                    require(got == Fr(comb(m, j) * comb(n + j - 1, j), comb(m * n, j)),
                            "R m=%d n=%d c=%d j=%d" % (m, n, c, j))
    print("rectangle factorial moments C(m,j)C(n+j-1,j)/C(mn,j): OK (mn<=16)")

    for m in range(1, 7):
        for n in range(1, 7):
            for vert in (False, True):
                mu, var = mean_var(adj_dist([n] * m, False, vert))
                a, b = (m, n) if vert else (n, m)  # V on m x n == H on n x m
                require(mu == a - 1, "rect mean")
                want = Fr((a - 1) * (b - 1) * (a + 1), a * b - 1) if a * b > 1 else Fr(0)
                require(var == want, "rect var m=%d n=%d vert=%s: %s" % (m, n, vert, var))
    print("rectangle Var = (n-1)(m-1)(n+1)/(mn-1) (H; V by transpose), m,n<=6: OK")
    for n in range(1, 8):
        for vert in (False, True):
            require(mean_var(adj_dist([n] * n, False, vert))[1] == n - 1, "square n=%d" % n)
    print("Conj 6.8 square part: Var = n-1 for n<=7 (H and V): OK")
    for n in range(3, 10):
        for vert in (False, True):
            mu, var = mean_var(adj_dist(list(range(n - 1, 0, -1)), True, vert))
            require(mu == n - 2 and var == n - 3, "staircase n=%d vert=%s var=%s" % (n, vert, var))
    print("Conj 6.8 shifted part: Delta_n=(n-1,...,1), Var = n-3 for 3<=n<=9 (H and V): OK")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
