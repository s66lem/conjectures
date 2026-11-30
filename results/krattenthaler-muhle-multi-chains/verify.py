r"""Verification for Krattenthaler-Muehle, ALCO 5(3) (2022), Conjecture 5.2 (proof in PROOF.md).

A multi-chain V_m <= ... <= V_1 of filters of T_n is encoded by k[i,j] = #{l : (i,j) in V_l}.
Run: python -O -W error verify.py   (stdlib only, single process)
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, floor


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def pairs_of(n):
    return [(i, j) for d in range(1, n) for i in range(1, n - d + 1) for j in [i + d]]


def geometric(k, n, m):
    """Inequality form of (27)+(28) for the encoded chain."""
    return all(min(m, k[a, b] + k[b, c]) <= k[a, c] <= k[a, b] + k[b, c] + 1
               for a, c in pairs_of(n) for b in range(a + 1, c))


def arrays(n, m, t=1):
    """All geometric multi-chains of t-filters (t-filter <=> k[i,j] = 0 for j <= t)."""
    P = pairs_of(n); k = {}; out = []

    def rec(q):
        if q == len(P):
            out.append(dict(k)); return
        i, j = P[q]
        for v in ([0] if j <= t else range(m + 1)):
            k[i, j] = v
            if all(min(m, k[i, b] + k[b, j]) <= v <= k[i, b] + k[b, j] + 1 for b in range(i + 1, j)):
                rec(q + 1)
        del k[i, j]
    rec(0)
    return out


def rowsums(k, n):
    return tuple(sum(k[i, j] for i in range(1, j)) for j in range(1, n + 1))


def dyck_seqs(n, m, t=1):
    """0 = e_1 <= ... <= e_n, e_j <= m(j-1), e_t = 0."""
    out = []

    def rec(seq):
        j = len(seq) + 1
        if j > n:
            out.append(tuple(seq)); return
        lo = seq[-1] if seq else 0
        hi = 0 if j <= t else m * (j - 1)
        for v in range(lo, hi + 1):
            rec(seq + [v])
    rec([])
    return out


def conj52(n, m, t):
    return Fraction(m * t + 1, m * n + 1) * comb((m + 1) * n - t, n - t)


def realize(e, n, m):
    """Real points x_1 > ... > x_n with exactly e_j shadows x_i - c (i < j, 1 <= c <= m) above x_j."""
    x = []
    for j in range(1, n + 1):
        if j == 1:
            x.append(Fraction(0)); continue
        sh = sorted((xi - c for xi in x for c in range(1, m + 1)), reverse=True)
        upper = x[-1] if e[j - 1] == 0 else min(x[-1], sh[e[j - 1] - 1])
        lower = sh[e[j - 1]] if e[j - 1] < len(sh) else upper - 1
        require(lower < upper, 'empty gap in realization')
        x.append((lower + upper) / 2)
    return x


def from_points(x, n, m):
    return {(i, j): min(m, floor(x[i - 1] - x[j - 1])) for i, j in pairs_of(n)}


def upset_ok(k, n, m):
    """Lemma 3: column j is an up-set of the shadow tournament defined by columns < j."""
    for j in range(2, n + 1):
        sh = [(i, c) for i in range(1, j) for c in range(1, m + 1)]

        def above(u, v):  # u = (i,c) strictly above v = (i',c') ("x_i - c > x_i' - c'")
            (i, c), (i2, c2) = u, v
            if i == i2:
                return c < c2
            if i < i2:
                return c - c2 <= 0 or k[i, i2] >= c - c2
            return not above(v, u)
        U = {(i, c) for (i, c) in sh if c <= k[i, j]}
        for u in U:
            for v in sh:
                if v not in U and above(v, u):
                    return False
    return True


def filters(n):
    """All order filters of (T_n, <=), (i,j) <= (k,l) iff k <= i and j <= l."""
    P = pairs_of(n); out = []
    for bits in product((0, 1), repeat=len(P)):
        X = {p for p, b in zip(P, bits) if b}
        if all((k_, l) in X for (i, j) in X for (k_, l) in P if k_ <= i and j <= l):
            out.append(frozenset(X))
    return out


def plus(A, B):
    return {(a[0], b[1]) for a in A for b in B if a[1] == b[0]}


def definition_count(n, m, t):
    """Direct count from Definition 5.1 (sets, not the inequality encoding)."""
    T = frozenset(pairs_of(n)); Tt = {p for p in T if p[1] > t}
    F = [X for X in filters(n) if X <= Tt]
    cnt = 0
    for chain in product(F, repeat=m):  # chain[l-1] = V_l
        if not all(chain[l] <= chain[l - 1] for l in range(1, m)):
            continue
        V = lambda l: T if l == 0 else chain[min(l, m) - 1]
        ok = all(plus(V(i), V(j)) <= V(i + j) for i in range(1, m + 1) for j in range(1, m + 1))
        ok = ok and all(plus(T - V(i), T - V(j)) <= T - V(i + j)
                        for i in range(1, m + 1) for j in range(1, m + 1) if i + j <= m)
        cnt += ok
    return cnt


def main():
    # 1. Inequality encoding agrees with Definition 5.1, including Example 5.3 (n,m,t) = (3,2,2) -> 5.
    require(definition_count(3, 2, 2) == 5, 'Example 5.3')
    for n, m in [(2, 1), (3, 1), (4, 1), (3, 2), (4, 2), (3, 3)]:
        for t in range(1, n + 1):
            require(definition_count(n, m, t) == len(arrays(n, m, t)), f'encoding n={n} m={m} t={t}')
    print('definition 5.1 encoding: OK')

    # 2. Bijection A(n,m) -> m-Dyck sequences, and t-filters <-> e_t = 0.
    for m in (1, 2, 3):
        for n in range(1, 7 if m < 3 else 6):
            A = arrays(n, m)
            E = [rowsums(k, n) for k in A]
            require(all(geometric(k, n, m) for k in A), 'enumerator')
            require(len(set(E)) == len(E), f'injectivity n={n} m={m}')
            require(set(E) == set(dyck_seqs(n, m)), f'image n={n} m={m}')
            require(all(upset_ok(k, n, m) for k in A), f'up-set lemma n={n} m={m}')
            for e in dyck_seqs(n, m):
                k = from_points(realize(e, n, m), n, m)
                require(geometric(k, n, m) and rowsums(k, n) == e, f'realization {e}')
            for t in range(1, n + 1):
                At = arrays(n, m, t)
                require({rowsums(k, n) for k in At} == {e for e in E if e[t - 1] == 0}, f't-restriction n={n} t={t}')
                require(len(At) == conj52(n, m, t), f'Conjecture 5.2 n={n} m={m} t={t}')
    print('bijection, up-set lemma, realization, Conjecture 5.2 (n<=6, m<=3): OK')

    # 3. Raney count of m-Dyck sequences with e_t = 0 (the last step of the proof), larger range.
    for m in (1, 2, 3, 4):
        for n in range(1, 9 if m < 4 else 7):
            for t in range(1, n + 1):
                require(len(dyck_seqs(n, m, t)) == conj52(n, m, t), f'Raney n={n} m={m} t={t}')
    print('ballot/Raney count (n<=8, m<=4): OK')

    # 4. Closed form R(N,r) = r/((m+1)N+r) C((m+1)N+r, N) satisfies the counting recurrence
    #    g(N,r) = g(N,r-1) + g(N-1,r+m), g(0,r) = 1, g(N,0) = 0 (split on f_1 >= 1 vs f_1 = 0).
    R = lambda N, r, m: Fraction(1) if N == 0 else Fraction(r, (m + 1) * N + r) * comb((m + 1) * N + r, N)
    for m in range(1, 7):
        for N in range(1, 30):
            require(R(N, 0, m) == 0, 'R(N,0)')
            for r in range(1, 30):
                require(R(N, r, m) == R(N, r - 1, m) + R(N - 1, r + m, m), f'recurrence m={m} N={N} r={r}')
        for n in range(1, 30):
            for t in range(1, n + 1):
                require(R(n - t, m * t + 1, m) == conj52(n, m, t), 'Raney = Conjecture 5.2 formula')
    print('Raney recurrence and closed-form identity: OK')
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
