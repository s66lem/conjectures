"""Exact verification for the Question 3.3 construction (Baker-Curtis-Miller-Pungello, ELA 42).

All arithmetic is exact in the Eisenstein integers Z[w], w = exp(2 pi i/3), stored as
pairs (a, b) = a + b w.  Units of modulus 1 are the six elements of norm a^2 - ab + b^2 = 1.
No `assert` is used, so the checks also run under `python -O`.

Checks, for every m in 1..MMAX:
  (G) the gadget C_m is uniform with modulus 1, C 1 = 1, v^T C = v^T, v^T 1 = 1, v unimodular,
      and N = C - 1 v^T satisfies N^m = 0, N^(m-1) != 0  (so C ~ [1] + J_m(0));
  (E) the even gadgets equal the closed form in PROOF.md;
  (S) for a uniform test matrix B, the blow-up X is uniform and an explicit invertible Q
      satisfies X Q = Q (B + b00 J_m(0)) exactly (similarity certificate);
  (I) iterating the blow-up gives A + J_2 + J_3 + J_1 uniform (corollary for any nilpotent).
"""
import sys
from fractions import Fraction

MMAX = 24

# ---------- Eisenstein integer arithmetic ----------
ZERO, ONE = (0, 0), (1, 0)
ZETA, ZETAB = (1, 1), (0, -1)  # exp(i pi/3) = 1 + w, exp(-i pi/3) = -w


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def neg(x):
    return (-x[0], -x[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def norm(x):
    a, b = x
    return a * a - a * b + b * b


def conj(x):  # conj(a + b w) = a + b w^2 = (a - b) - b w
    return (x[0] - x[1], -x[1])


def fail(msg):
    print("FAIL:", msg)
    sys.exit(1)


def matmul(A, B):
    n, k, p = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(p):
            s = ZERO
            for t in range(k):
                if A[i][t] != ZERO and B[t][j] != ZERO:
                    s = add(s, mul(A[i][t], B[t][j]))
            row.append(s)
        out.append(row)
    return out


def iszero(A):
    return all(e == ZERO for row in A for e in row)


def I(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def as_e(x):
    return (x, 0) if isinstance(x, int) else x


def det(A):
    """Exact determinant over Q(w) by Gaussian elimination."""
    n = len(A)
    M = [[(Fraction(e[0]), Fraction(e[1])) for e in row] for row in A]

    def fmul(x, y):
        a, b = x
        c, d = y
        return (a * c - b * d, a * d + b * c - b * d)

    def finv(x):  # 1/x = conj(x)/N(x)
        n_ = x[0] * x[0] - x[0] * x[1] + x[1] * x[1]
        c = (x[0] - x[1], -x[1])
        return (c[0] / n_, c[1] / n_)

    d = (Fraction(1), Fraction(0))
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != (0, 0)), None)
        if piv is None:
            return (Fraction(0), Fraction(0))
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = (-d[0], -d[1])
        d = fmul(d, M[c][c])
        inv = finv(M[c][c])
        for r in range(c + 1, n):
            if M[r][c] != (0, 0):
                f = fmul(M[r][c], inv)
                M[r] = [(M[r][j][0] - fmul(f, M[c][j])[0], M[r][j][1] - fmul(f, M[c][j])[1]) for j in range(n)]
    return d


# ---------- gadgets ----------
L1 = [[ZETA, ZETAB], [ZETA, ZETAB]]          # C_1: eigvecs b = (1,1), a' = (zeta, zetabar)
L1_a, L1_ap = [ZETAB, ZETA], [ZETA, ZETAB]   # gluing row a, left eigenvector a'
L2 = [[as_e(x) for x in r] for r in [[-1, 1, 1], [1, 1, -1], [-1, 1, 1]]]
L2_a, L2_ap = [as_e(x) for x in (1, -1, 1)], [as_e(x) for x in (1, 1, -1)]


def blowup(C, v, L, a, ap):
    """Replace the last index i of gadget C (with C_ii = 1) by the block L (b = all ones)."""
    i = len(C) - 1
    k1 = len(L)
    size = i + k1
    X = [[ZERO] * size for _ in range(size)]
    for r in range(size):
        for s in range(size):
            if r < i and s < i:
                X[r][s] = C[r][s]
            elif r < i:
                X[r][s] = mul(C[r][i], a[s - i])
            elif s < i:
                X[r][s] = C[i][s]
            else:
                X[r][s] = L[r - i][s - i]
    v2 = v[:i] + [mul(v[i], x) for x in ap]
    return X, v2


def gadget(m):
    if m == 1:
        return [row[:] for row in L1], L1_ap[:]
    if m % 2 == 1:
        C, v = gadget(m - 1)
        return blowup(C, v, L1, L1_a, L1_ap)
    C, v = [row[:] for row in L2], L2_ap[:]
    for _ in range(m // 2 - 1):
        C, v = blowup(C, v, L2, L2_a, L2_ap)
    return C, v


def closed_form_even(m):
    def sig(j):
        return (-1) ** (j + 1)
    C = []
    for r in range(m + 1):
        row = []
        for j in range(m + 1):
            flip = (r % 2 == 1 and j == r - 1) or (r % 2 == 0 and j >= min(r + 2, m))
            row.append(as_e(-sig(j) if flip else sig(j)))
        C.append(row)
    v = [as_e((-1) ** (j // 2)) for j in range(m + 1)]
    return C, v


def check_gadget(m, C, v):
    n = m + 1
    if len(C) != n or len(v) != n or any(len(r) != n for r in C):
        fail("size m=%d" % m)
    if any(norm(e) != 1 for row in C for e in row) or any(norm(e) != 1 for e in v):
        fail("not unimodular m=%d" % m)
    one = [[ONE] for _ in range(n)]
    if matmul(C, one) != one:
        fail("C1 != 1, m=%d" % m)
    if matmul([v], C) != [v]:
        fail("vC != v, m=%d" % m)
    s = ZERO
    for e in v:
        s = add(s, e)
    if s != ONE:
        fail("v.1 != 1, m=%d" % m)
    N = [[add(C[r][j], neg(v[j])) for j in range(n)] for r in range(n)]
    P = I(n)
    for k in range(m):
        if k == m - 1 and iszero(P):
            fail("N^(m-1) = 0, m=%d" % m)
        P = matmul(P, N)
    if not iszero(P):
        fail("N^m != 0, m=%d" % m)
    return N


def similarity_check(B, m):
    """Blow up index 0 of uniform B by b00*C_m; certify X ~ B + b00 J_m and uniformity."""
    n0 = len(B)
    C, v = gadget(m)
    N = check_gadget(m, C, v)
    n = m + 1
    b00 = B[0][0]
    # gadget index order: put B's index 0 at gadget index 0; gadget indices 1..m are new.
    size = n0 + m
    gi = [0] + list(range(n0, size))  # global index of gadget index t
    X = [[ZERO] * size for _ in range(size)]
    for r in range(1, n0):
        for s in range(1, n0):
            X[r][s] = B[r][s]
    for t in range(n):
        for s in range(1, n0):
            X[gi[t]][s] = B[0][s]               # u_t B_0s with u = 1
            X[s][gi[t]] = mul(B[s][0], v[t])    # B_s0 v_t
        for t2 in range(n):
            X[gi[t]][gi[t2]] = mul(b00, C[t][t2])
    if any(norm(e) != norm(b00) for row in X for e in row):
        fail("X not uniform (m=%d)" % m)
    # Jordan chain of C: M0 = [1, N^(m-1) y, ..., N y, y], y = e_top - v_top 1
    top = None
    for c in range(n):
        y = [[add(ONE if r == c else ZERO, neg(v[c]))] for r in range(n)]
        Py = y
        for _ in range(m - 1):
            Py = matmul(N, Py)
        if not iszero(Py):
            top = y
            break
    if top is None:
        fail("no chain top m=%d" % m)
    chain = [top]
    for _ in range(m - 1):
        chain.append(matmul(N, chain[-1]))
    cols = [[ONE] * n] + [[c[0] for c in w] for w in reversed(chain)]
    M0 = [[cols[j][r] for j in range(n)] for r in range(n)]
    if det(M0) == (0, 0):
        fail("M0 singular m=%d" % m)
    T = [[ZERO] * n for _ in range(n)]
    T[0][0] = ONE
    for k in range(1, m):
        T[k][k + 1] = ONE
    if matmul(C, M0) != matmul(M0, T):
        fail("C M0 != M0 T m=%d" % m)
    # global similarity Q = I on B's indices 1..n0-1, M0 on gadget indices
    Q = I(size)
    for t in range(n):
        for t2 in range(n):
            Q[gi[t]][gi[t2]] = M0[t][t2]
    # D = B + b00 J_m in global indexing (B on 0..n0-1, b00 J_m on n0..)
    D = [[ZERO] * size for _ in range(size)]
    for r in range(n0):
        for s in range(n0):
            D[r][s] = B[r][s]
    for k in range(1, m):
        D[gi[k]][gi[k + 1]] = b00
    if matmul(X, Q) != matmul(Q, D):
        fail("X Q != Q (B + b00 J_m), m=%d" % m)
    # Q conjugates the scaled block. Scale its chain columns to certify J_m itself.
    # Multiplying all columns by b00^(m-1) clears the inverse powers.
    powers = [ONE]
    for _ in range(m - 1):
        powers.append(mul(powers[-1], b00))
    for j in range(size):
        scalar = powers[-1] if j < n0 else powers[m - 1 - (j - n0)]
        for r in range(size):
            Q[r][j] = mul(Q[r][j], scalar)
    for k in range(1, m):
        D[gi[k]][gi[k + 1]] = ONE
    if matmul(X, Q) != matmul(Q, D):
        fail("scaled chain does not intertwine the Jordan block, m=%d" % m)
    return X


def check_nilpotent_block(m):
    """Check the weighted cyclic change of basis for J_m at modulus 1/|1-zeta^2|."""
    delta = mul(ZETA, ZETA)
    weights = [ONE]
    for _ in range(m - 2):
        weights.append(mul(weights[-1], ZETA))
    product = ONE
    for value in weights:
        product = mul(product, value)
    weights.append(mul(delta, conj(product)))
    transform = I(m)
    geometric = [[ZERO] * m for _ in range(m)]
    for j in range(m):
        transform[(j + 1) % m][j] = neg(weights[j])
        value = ONE
        for t in range(m):
            r = (j + t) % m
            geometric[r][j] = value
            value = mul(value, weights[r])
    denominator = add(ONE, neg(delta))
    if matmul(transform, geometric) != [
        [denominator if i == j else ZERO for j in range(m)] for i in range(m)
    ]:
        fail("invalid cyclic inverse, m=%d" % m)
    shifted = geometric[1:] + [[ZERO] * m]
    if any(norm(entry) != 1 for row in matmul(transform, shifted) for entry in row):
        fail("nonuniform Jordan conjugate, m=%d" % m)


def main():
    for m in range(1, MMAX + 1):
        C, v = gadget(m)
        check_gadget(m, C, v)
        if m % 2 == 0 and (C, v) != closed_form_even(m):
            fail("closed form mismatch m=%d" % m)
        if m >= 2:
            check_nilpotent_block(m)
    print("(G),(E) gadgets C_1..C_%d verified; even ones match the closed form" % MMAX)

    units = [ONE, ZETA, mul(ZETA, ZETA), neg(ONE), neg(ZETA), ZETAB]
    B = [[units[(3 * r * r + 5 * s + r * s + 1) % 6] for s in range(4)] for r in range(4)]
    for m in range(1, 13):
        similarity_check(B, m)
    similarity_check([[ZETAB]], 5)  # order-1 A
    similarity_check([[mul(as_e(3), e) for e in row] for row in B], 4)
    print("(S) scaled and unscaled Jordan similarity certificates for m = 1..12")

    X = B
    for m in (2, 3, 1):
        X = similarity_check(X, m)
    print("(I) iterated blow-up: B + J_2 + J_3 + J_1 apportioned by a uniform %dx%d matrix" % (len(X), len(X)))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
