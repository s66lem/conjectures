r"""Standalone verifier for flattened Fubini rankings (Barrese-Elder-Harris-Simpson,
ADAM accepted manuscript 1883, arXiv:2504.06466), Conjectures 4.3 and 4.4.

Checks in exact integer/rational arithmetic:
  1. brute-force s(n,m) for n <= 8 from the literal definition, against Table 2 of the paper;
  2. Theorem A (bivariate generating function) against the brute force;
  3. s_{n+1} = A338793(n) for n <= 18, via Hanna's 2^{-(N+1)} form and the q-form;
  4. the literal Conjecture 4.3 fails at n = 2 and the literal Conjecture 4.4 fails at j = 2;
  5. Theorem B: s(2m-1,m) = sum_k E2(m-1,k) 2^k = A112487(m-1), and s(n,m) = 0 for n < 2m-1;
  6. GKP (6.44) for small cases.
Stdlib only; uses require() instead of assert so it runs under python -O.
"""
import itertools
from fractions import Fraction
from math import comb

NB = 8    # brute-force range (Fubini rankings enumerated literally)
NG = 19   # GF truncation degree


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


# ---------- 1. literal brute force ----------
def fubini_rankings(n):
    out = set()
    def comps(n):
        if n == 0:
            yield ()
            return
        for k in range(1, n + 1):
            for c in comps(n - k):
                yield (k,) + c
    for c in comps(n):
        ranks, r = [], 1
        for k in c:
            ranks += [r] * k
            r += k
        out.update(itertools.permutations(ranks))
    return out


def runs(w):
    R = [[w[0]]]
    for v in w[1:]:
        if v > R[-1][-1]:
            R[-1].append(v)
        else:
            R.append([v])
    return R


def flat_runs(w):
    L = [r[0] for r in runs(w)]
    return all(a < b for a, b in zip(L, L[1:]))


brute = {}
for n in range(1, NB + 1):
    for w in fubini_rankings(n):
        if flat_runs(w):
            k = len(runs(w))
            brute[n, k] = brute.get((n, k), 0) + 1
# paper's Table 2 rows n = 1..8
table2 = {5: [1, 24, 10], 6: [1, 64, 92], 7: [1, 162, 554, 82], 8: [1, 400, 2772, 1352]}
for n, row in table2.items():
    require([brute.get((n, k), 0) for k in range(1, len(row) + 1)] == row, f"Table 2 row {n}")
require(sum(v for (n, _), v in brute.items() if n == 2) == 1, "s_2 = 1")


# ---------- bivariate truncated power series in x (deg <= NG), y (deg <= NG) ----------
def zero():
    return [[0] * (NG + 1) for _ in range(NG + 1)]  # P[a][b] = coeff of x^a y^b


def mul(P, Q):
    R = zero()
    for a in range(NG + 1):
        for b in range(NG + 1):
            p = P[a][b]
            if p:
                for c in range(NG + 1 - a):
                    Qc = Q[c]
                    for d in range(NG + 1 - b):
                        if Qc[d]:
                            R[a + c][b + d] += p * Qc[d]
    return R


def inv(P):  # P[0] = 1 (as a y-polynomial); solve R = 1 - sum_{a>=1} P[a] R[.-a] by x-degree
    require(P[0][0] == 1 and not any(P[0][1:]), "unit x-order-0 part")
    R = zero()
    R[0][0] = 1
    for a in range(1, NG + 1):
        acc = [0] * (NG + 1)
        for c in range(1, a + 1):
            Pc, Rr = P[c], R[a - c]
            for b in range(NG + 1):
                if Pc[b]:
                    for d in range(NG + 1 - b):
                        acc[b + d] -= Pc[b] * Rr[d]
        R[a] = acc
    return R


def onex_pow(e, ymono=0, coef=1):  # coef * (1+x)^e * y^ymono
    P = zero()
    for a in range(NG + 1):
        if ymono <= NG:
            P[a][ymono] = coef * comb(e, a)
    return P


def add(P, Q):
    return [[P[a][b] + Q[a][b] for b in range(NG + 1)] for a in range(NG + 1)]


def shift(P, da, db):
    R = zero()
    for a in range(NG + 1 - da):
        for b in range(NG + 1 - db):
            R[a + da][b + db] = P[a][b]
    return R


# ---------- 2. Theorem A ----------
# S(x,y) = 1 + sum_{j>=1} (xy)^j (1+x)^C(j,2) / prod_{q=1}^j (2 - (1+x)^q + x y (1+x)^(q-1))
S = zero()
S[0][0] = 1
for j in range(1, NG + 1):
    T = shift(onex_pow(j * (j - 1) // 2), j, j)
    for q in range(1, j + 1):
        D = add(onex_pow(q, 0, -1), shift(onex_pow(q - 1), 1, 1))
        D[0][0] += 2
        for b in range(NG + 1):
            require(D[0][b] == (1 if b == 0 else 0), "1-w_q has x-order-0 part 1")
        T = mul(T, inv(D))
    S = add(S, T)

for n in range(1, NB + 1):
    for k in range(0, NG + 1):
        require(S[n][k] == brute.get((n, k), 0), f"Theorem A vs brute at (n,k)=({n},{k})")

s = [sum(S[n]) for n in range(NG + 1)]  # univariate s_n


# ---------- 3. Hanna's form, coefficientwise exact ----------
def hanna_coeffs(Nmax):
    """[x^N] sum_n 2^-(n+1) P_n(x), P_n = prod_{i=1}^n (1+x(1+x)^i).
    [x^N]P_n is a polynomial in n of degree <= 2N, so sum_n p(n)/2^(n+1) = sum_k (Delta^k p)(0)."""
    M = 2 * Nmax + 1
    vals = []
    P = [1] + [0] * Nmax
    for n in range(M + 1):
        vals.append(P[:])
        f = [0] * (Nmax + 1)
        f[0] = 1
        for a in range(1, Nmax + 1):
            f[a] = comb(n + 1, a - 1)
        P = [sum(P[i] * f[a - i] for i in range(a + 1)) for a in range(Nmax + 1)]
    out = []
    for N in range(Nmax + 1):
        seq = [v[N] for v in vals]
        tot = 0
        while any(seq):
            tot += seq[0]
            seq = [seq[i + 1] - seq[i] for i in range(len(seq) - 1)]
        out.append(tot)
    return out


A = hanna_coeffs(NG - 1)
oeis = [1, 1, 3, 9, 35, 157, 799, 4525, 28131, 189961, 1381731, 10752725, 89024543]
require(A[:len(oeis)] == oeis, "Hanna form = A338793 data")
require(s[0] == 1 and all(s[n + 1] == A[n] for n in range(NG)), "Theorem A(y=1): s_{n+1} = A338793(n)")

# q-form (Hanna's second formula) equals the same coefficients
def univ(P):
    return [P[a][0] for a in range(NG + 1)]
Q = [0] * (NG + 1)
for j in range(NG + 1):
    T = onex_pow(j * (j + 1) // 2)
    T = shift(T, j, 0)
    for i in range(1, j + 1):
        D = onex_pow(i, 0, -1)
        D[0][0] += 2
        T = mul(T, inv(D))
    Q = [Q[a] + univ(T)[a] for a in range(NG + 1)]
require(Q[:NG] == A, "q-form = Hanna sum form")

# ---------- 4. literal statements fail ----------
require(s[2] == 1 and A[2] == 3, "literal Conj 4.3 fails at n=2")


def E2(n, k):  # A340556 second-order Eulerian numbers
    T = [[1]]
    for m in range(1, n + 1):
        prev = T[-1] + [0, 0]
        row = [prev[kk] * kk + (prev[kk - 1] * (2 * m - kk) if kk else 0) for kk in range(m + 1)]
        T.append(row)
    return T[n][k] if 0 <= k <= n else 0


require([E2(3, k) for k in range(4)] == [0, 1, 8, 6], "E2 table")
lit = lambda j: sum(E2(2 * j + 1, i) * 2 ** i for i in range(j))
require(S[5][1] == 1 and lit(2) == 2, "literal Conj 4.4 fails at j=2")

# ---------- 5. Theorem B ----------
a112487 = [1, 2, 10, 82, 938, 13778, 247210, 5240338, 128149802, 3551246162, 109979486890]
for m in range(1, (NG + 1) // 2 + 1):
    val = sum(E2(m - 1, k) * 2 ** k for k in range(m))
    require(S[2 * m - 1][m] == val, f"Theorem B at m={m}")
    require(m - 1 >= len(a112487) or val == a112487[m - 1], "A112487 data")
    for n in range(1, 2 * m - 1):
        require(S[n][m] == 0, "no flattened ranking with m runs below length 2m-1")


_C1 = [[1]]
for _i in range(1, 401):
    _p = _C1[-1] + [0]
    _C1.append([(_p[kk - 1] if kk else 0) + (_i - 1) * _p[kk] for kk in range(_i + 1)])


def stirling1_unsigned(n, k):
    return _C1[n][k] if 0 <= k <= n else 0


# GKP (6.44) in A340556 indexing, used in the proof of Theorem B
for nn in range(0, 6):
    for xx in range(max(nn, 1), 14):
        require(stirling1_unsigned(xx, xx - nn) == sum(E2(nn, k) * comb(xx + k - 1, 2 * nn) for k in range(nn + 1)),
              "GKP 6.44")

# config-sum route: F_N(m) = sum_{u=1}^N c(u,u-m+1); sum_u c(u,u-m+1)/2^u (truncated, tail-bounded)
for m in range(1, 6):
    U = 400
    approx = sum(Fraction(stirling1_unsigned(u, u - m + 1), 2 ** u) for u in range(1, U + 1) if u - m + 1 >= 0)
    target = S[2 * m - 1][m]
    require(abs(approx - target) < Fraction(1, 10 ** 20), f"Stirling series route m={m}")

print("s_n (n<=11) =", s[:12])
print("ALL CHECKS PASSED")
