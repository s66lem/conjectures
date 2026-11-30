"""Stdlib-only checks for Bickel-Hong Conjecture 1.4 (ELA 42 (2026) 213-238).

Part A: contact order via the paper's Remark 3.1 recipe, exact arithmetic, all labeled graphs
        n<=5 and random graphs n=6..8, t in {0, 1/2, 1/3, 9/10}; compare with 2*ell (t=0) / 2*ell+2.
Part B: the closed-form Wronskian identity W = delta^4 (1-t) w1^4 rho_1c^2 (t>0),
        W = delta^4 w1^2 rho_1c^2 (t=0), checked as power series.
Part C: the bidisk definition applied to the polynomials printed in the paper for Fig. 1.
"""
import random
from collections import deque
from fractions import Fraction as F
from itertools import combinations

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print('FAIL:', msg)


# ---------- univariate polynomials in w1: lists of Fractions, low degree first ----------
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def pmul(p, q):
    if not p or not q:
        return []
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return trim(r)


def psub(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)])


def ord0(p):
    p = trim(p)
    if not p:
        return None
    return next(i for i, c in enumerate(p) if c != 0)


def det(M):
    """Exact determinant of a Fraction matrix."""
    M = [row[:] for row in M]
    n = len(M)
    d = F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c]:
                f = M[r][c] / M[c][c]
                for k in range(c, n):
                    M[r][k] -= f * M[c][k]
    return d


def interp(xs, ys):
    """Lagrange interpolation -> coefficient list."""
    n = len(xs)
    res = [F(0)] * n
    for i in range(n):
        basis = [F(1)]
        den = F(1)
        for j in range(n):
            if j != i:
                basis = pmul(basis, [F(-xs[j]), F(1)]) or [F(0)]
                den *= xs[i] - xs[j]
        for k, c in enumerate(basis):
            res[k] += ys[i] * c / den
    return trim(res)


def poly_det(build, deg):
    """build(x) -> Fraction matrix at w1=x; returns det as polynomial in w1 of degree <= deg."""
    xs = list(range(deg + 1))
    return interp(xs, [det(build(F(x))) for x in xs])


def contact_order(A, t):
    """Remark 3.1 recipe for g = f(-1/w1, w2) (t=0) or f(-1/w1, -1/w2) (t>0).

    Rows 1..n-1 of A - zY are multiplied by w1, row n by w1*w2 (t>0) or w1 (t=0).
    Each determinant is affine in w2 (only row n carries w2), so q = q|_{w2=0} + w2 * coeff.
    Returns (K, a1, a2, b1, b2) after removing a common power of w1.
    """
    n = len(A)

    def scaled(x, lastrow):
        M = [[x * A[i][j] + (1 if i == j else 0) for j in range(n)] for i in range(n - 1)]
        M.append(lastrow(x))
        return M

    if t == 0:
        # A - zY with z1=-1/w1, z2=w2: last diag entry -w2; row n times w1: w1*A_n. - w1*w2 e_n
        L0 = lambda x: [x * A[n - 1][j] for j in range(n)]
        L1 = lambda x: [F(0)] * (n - 1) + [-x]
    else:
        # last diag entry t/w1 + (1-t)/w2; row n times w1*w2: w1*w2*A_n. + (t*w2 + (1-t)*w1) e_n
        L0 = lambda x: [F(0)] * (n - 1) + [(1 - t) * x]
        L1 = lambda x: [x * A[n - 1][j] for j in range(n - 1)] + [F(t)]
    deg = n + 1
    a1 = poly_det(lambda x: scaled(x, L0), deg)
    a2 = poly_det(lambda x: scaled(x, L1), deg)
    # minor (delete row/col 1); its rows 2..n-1 carry factor w1, row n the same factor as above;
    # one factor w1 of the full scaling is missing, so multiply the minor by w1.
    minor = lambda M: [row[1:] for row in M[1:]]
    b1m = poly_det(lambda x: minor(scaled(x, L0)), deg)
    b2m = poly_det(lambda x: minor(scaled(x, L1)), deg)
    b1 = [F(0)] + b1m if b1m else []
    b2 = [F(0)] + b2m if b2m else []
    # remove common w1 power (factors m(w1) with m(0)!=0 do not change the order)
    k = min(o for o in map(ord0, (a1, a2, b1, b2)) if o is not None)
    a1, a2, b1, b2 = (p[k:] for p in (a1, a2, b1, b2))
    W = psub(pmul(a1, b2), pmul(a2, b1))
    return ord0(W), a1, a2, b1, b2


def dist(adj, s, e):
    n = len(adj)
    d = [None] * n
    d[s] = 0
    q = deque([s])
    while q:
        u = q.popleft()
        for v in range(n):
            if adj[u][v] and d[v] is None:
                d[v] = d[u] + 1
                q.append(v)
    return d[e]


def at0(p):
    return p[0] if p else F(0)


TS = [F(0), F(1, 2), F(1, 3), F(9, 10)]


def run_graph(A, tag):
    n = len(A)
    ell = dist(A, 0, n - 1)
    if ell is None:
        return 0
    for t in TS:
        K, a1, a2, b1, b2 = contact_order(A, t)
        want = 2 * ell if t == 0 else 2 * ell + 2
        check(K == want, f'{tag} t={t}: K={K} want {want}')
        # Remark 3.1 hypotheses: r(0,0)=0, r2(0)!=0 (r = q2 - i q1)
        check(at0(a1) == 0 and at0(b1) == 0, f'{tag} t={t}: r(0,0)!=0')
        check(at0(a2) != 0 or at0(b2) != 0, f'{tag} t={t}: r2(0)=0')
    return 1


def graph_from_edges(n, edges):
    A = [[0] * n for _ in range(n)]
    for i, j in edges:
        A[i][j] = A[j][i] = 1
    return A


# ---------- Part A ----------
cases = 0
for n in range(2, 6):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        cases += run_graph(graph_from_edges(n, edges), f'n={n} E={edges}')
rng = random.Random(109)
for n, reps in ((6, 120), (7, 60), (8, 30)):
    pairs = list(combinations(range(n), 2))
    for _ in range(reps):
        p = rng.choice([0.25, 0.4, 0.6])
        edges = [e for e in pairs if rng.random() < p]
        cases += run_graph(graph_from_edges(n, edges), f'n={n} E={edges}')
# long paths and cycles (large ell)
for n in range(2, 10):
    cases += run_graph(graph_from_edges(n, [(i, i + 1) for i in range(n - 1)]), f'path {n}')
    if n >= 3:
        cases += run_graph(graph_from_edges(n, [(i, i + 1) for i in range(n - 1)] + [(0, n - 1)]), f'cycle {n}')
print(f'Part A: {cases} connected (v1,vn) graphs x {len(TS)} t-values checked')


# ---------- Part B: closed form W vs recipe, as power series mod w1^N ----------
def series_inv_apply(A0, vec, N):
    """Coefficients of (I + w1 A0)^{-1} vec up to w1^{N-1}: sum (-w1)^k A0^k vec."""
    out, cur = [], vec[:]
    for k in range(N):
        out.append([(-1) ** k * c for c in cur])
        cur = [sum(A0[i][j] * cur[j] for j in range(len(cur))) for i in range(len(cur))]
    return out


def closed_form_check(A, tag):
    n = len(A)
    ell = dist(A, 0, n - 1)
    if ell is None:
        return
    A0 = [row[:n - 1] for row in A[:n - 1]]
    c = [A[i][n - 1] for i in range(n - 1)]
    N = 2 * n + 8
    rho1c = [F(v[0]) for v in series_inv_apply(A0, c, N)]   # e1^T (I+w1A0)^{-1} c
    # walk-count lemma: ord rho_1c = ell-1 and leading coeff = (-1)^(ell-1) * #geodesics
    check(ord0(rho1c) == ell - 1, f'{tag}: ord rho1c != ell-1')
    for t in TS:
        K, a1, a2, b1, b2 = contact_order(A, t)
        W = psub(pmul(a1, b2), pmul(a2, b1))
        # W = delta^4 * w1^e * lead * rho1c^2 with delta(0)=1: compare order and leading coefficient
        e, lead = (2, F(1)) if t == 0 else (4, 1 - t)
        r2 = pmul(rho1c, rho1c)
        pred_ord = e + ord0(r2)
        check(ord0(W) == pred_ord, f'{tag} t={t}: ord W {ord0(W)} != {pred_ord}')
        check(W[pred_ord] == lead * r2[ord0(r2)], f'{tag} t={t}: leading coeff {W[pred_ord]}')


for n in range(2, 7):
    pairs = list(combinations(range(n), 2))
    for _ in range(40):
        edges = [e for e in pairs if rng.random() < 0.45]
        closed_form_check(graph_from_edges(n, edges), f'B n={n} E={edges}')
print('Part B: closed-form order check done')


# ---------- Part C: bidisk definition on the paper's printed polynomials (Fig. 1, ell=1) ----------
# Gaussian rationals as pairs (re, im)
def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gpoly_mul(p, q):
    r = [(F(0), F(0))] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            x = gmul(a, b)
            r[i + j] = (r[i + j][0] + x[0], r[i + j][1] + x[1])
    return r


def gpow(p, k):
    r = [(F(1), F(0))]
    for _ in range(k):
        r = gpoly_mul(r, p)
    return r


def cayley_numer(coeffs, m):
    """Q(s) = sum c_k (1+is)^k (1-is)^(m-k), so P(z1) = Q(s)/(1-is)^m at z1=(1+is)/(1-is)."""
    up, dn = [(F(1), F(0)), (F(0), F(1))], [(F(1), F(0)), (F(0), F(-1))]
    out = [(F(0), F(0))] * (m + 1)
    for k, ck in enumerate(coeffs):
        term = gpoly_mul(gpow(up, k), gpow(dn, m - k))
        for i, x in enumerate(term):
            out[i] = (out[i][0] + ck * x[0], out[i][1] + ck * x[1])
    return out


def abs2(Q):
    """|Q(s)|^2 for real s as a real polynomial: Q*conj(Q)."""
    Qc = [(a, -b) for a, b in Q]
    return trim([x[0] for x in gpoly_mul(Q, Qc)])


def bidisk_contact(P0, P1, m):
    """P = P0(z1) + z2 P1(z1) real, singular at (1,1). On T, the zero of P~ has |z2| = |P1|/|P0|,
    so 1-|z2|^2 = (|P0|^2-|P1|^2)/|P0|^2; return its order of vanishing in s ~ |1-z1|/2."""
    Q0, Q1 = cayley_numer(P0, m), cayley_numer(P1, m)
    E = psub(abs2(Q0), abs2(Q1))
    return ord0(E) - ord0(abs2(Q0))


def subst_neg(c):
    return [F(ci) * (-1) ** k for k, ci in enumerate(c)]


# (1.2): p = 4 - z2 - z1 z2 - 3 z1^2 z2 + z1^3 z2, boundary zero (-1,1): rotate z1 -> -z1
P0 = [F(4), 0, 0, 0]
P1 = [F(-1), F(-1), F(-3), F(1)]
K0 = bidisk_contact(subst_neg(P0), subst_neg(P1), 3)
check(K0 == 2, f'Part C t=0: K={K0} want 2')
for t in (F(1, 2), F(1, 3), F(9, 10)):
    # printed p^t; boundary zero (-1,-1): rotate both variables (z2 -> -z2 negates P1)
    P0 = [F(4), 4 - 5 * t, -t, -3 * t, t]
    P1 = [-1 + 5 * t, -2 + t, -4 + 3 * t, -2 - t, F(1)]
    Kt = bidisk_contact(subst_neg(P0), [-x for x in subst_neg(P1)], 4)
    check(Kt == 4, f'Part C t={t}: K={Kt} want 4')
    # and the recipe agrees on the Fig. 1 graph (edges 12,23,34,14)
    A = graph_from_edges(4, [(0, 1), (1, 2), (2, 3), (0, 3)])
    check(contact_order(A, t)[0] == 4, f'Part C recipe t={t}')
check(contact_order(graph_from_edges(4, [(0, 1), (1, 2), (2, 3), (0, 3)]), F(0))[0] == 2, 'Part C recipe t=0')
print('Part C: bidisk definition on printed Fig. 1 polynomials done')

if FAIL:
    print(f'{len(FAIL)} CHECKS FAILED')
    raise SystemExit(1)
print('ALL CHECKS PASSED')
