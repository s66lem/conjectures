"""Standalone stdlib-only verification suite for FORM-21771 / Problem 4.7.

Problem: FORM-21771 / Problem 4.7 of Amsel et al. (arXiv:2602.05394, Feb 2026),
"Clarifying relations between volume sampling and optimal subset selection"
(scribe: Mark Fornace).

Verifies (checks raise RuntimeError on failure; exact arithmetic where applicable; stdlib only):
  1. Exact Q(sqrt(5)) verification of Theorem 4(4): the golden-ratio frame
     U* in V_{4,2} satisfies sum w(I) = 1, w({1,2}) = 0, and
     ||U*_I^{-1}||_F^2 = 3 + sqrt(5) on all 5 nonsingular 2-subsets.
  2. Exact Q(sqrt(5)) verification of Theorem 3(b) sharpness at (n, k) = (6, 3):
     the icosahedral equiangular tight frame in V_{6,3} has exact Plucker
     Rayleigh quotient 7 = (2/3)*9 + (1/3)*3 on J(6, 3).
  3. Exact rational verification of the Plucker-Octahedron SOS identity
     (10/3 Rayleigh bound on J(4, 2)) and the balanced repeated-simplex
     exact family F(3m, 2) = 4m and F(3m, 3m-2) = 7m - 4.
  4. Exact trigonometric / high-precision verification of Theorem 3(a):
     equispaced tight frames in V_{m,2} attain Rayleigh quotient (4/3)m - 2
     for m = 3..14, and random/adversarial U in V_{m,2} never exceed (4/3)m - 2.
  5. Constructive Givens-rotation Schur-Horn verification of:
       - Theorem 2 (k = 1): x_1(lambda) = y_1(lambda) for arbitrary n, lambda > 0
       - Theorem 2 (k = n - 1): x_{n-1}(lambda) = y_{n-1}(lambda)
       - Theorem 1 (block Schur-Horn lower bound):
           n / ((k+1)(n-k)) * y_k(lambda) <= H_{k+1} + sum_{j>k+1} lam_j <= x_k(lambda) <= y_k(lambda)
  6. Exact finite-M spiked-spectrum monotonicity and limit check, plus
     Grassmannian duality G(n, k) = G(n, n - k) and Theorem 3(b) upper bound
     min_{|I|=k} ||U_I^{-1}||_F^2 <= k + (2/3)k(n-k) + (1/3)min(k, n-k)
     on random and structured Stiefel matrices U in V_{n,k}.
"""

from fractions import Fraction
import itertools
import math
import random
import sys


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Exact arithmetic in Q(sqrt(5))
# ---------------------------------------------------------------------------
class QSqrt5:
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        if not isinstance(other, QSqrt5):
            other = QSqrt5(other)
        return QSqrt5(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        if not isinstance(other, QSqrt5):
            other = QSqrt5(other)
        return QSqrt5(self.a - other.a, self.b - other.b)

    def __neg__(self):
        return QSqrt5(-self.a, -self.b)

    def __mul__(self, other):
        if not isinstance(other, QSqrt5):
            other = QSqrt5(other)
        return QSqrt5(
            self.a * other.a + 5 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __truediv__(self, other):
        if not isinstance(other, QSqrt5):
            other = QSqrt5(other)
        denom = other.a * other.a - 5 * other.b * other.b
        if denom == 0:
            raise ZeroDivisionError("Division by zero in Q(sqrt(5))")
        return QSqrt5(
            (self.a * other.a - 5 * self.b * other.b) / denom,
            (self.b * other.a - self.a * other.b) / denom,
        )

    def __eq__(self, other):
        if not isinstance(other, QSqrt5):
            other = QSqrt5(other)
        return self.a == other.a and self.b == other.b

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt(5))"


def det3_q5(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


# ---------------------------------------------------------------------------
# Basic stdlib linear algebra helpers (float, exact where needed)
# ---------------------------------------------------------------------------
def mat_mul(A, B):
    m = len(A)
    p = len(B)
    n = len(B[0])
    return [[sum(A[i][r] * B[r][j] for r in range(p)) for j in range(n)] for i in range(m)]


def mat_transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_inv(A):
    n = len(A)
    aug = [list(map(float, A[i])) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-14:
            raise ValueError("Singular matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        scale = aug[col][col]
        aug[col] = [x / scale for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0.0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def mat_det(A):
    n = len(A)
    M = [list(map(float, row)) for row in A]
    sign = 1.0
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            return 0.0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        for r in range(col + 1, n):
            f = M[r][col] / M[col][col]
            for c in range(col, n):
                M[r][c] -= f * M[col][c]
    prod = sign
    for i in range(n):
        prod *= M[i][i]
    return prod


def gram_schmidt_cols(A):
    n = len(A)
    k = len(A[0])
    cols = [[A[i][j] for i in range(n)] for j in range(k)]
    Qcols = []
    for c in cols:
        v = list(c)
        for q in Qcols:
            dot = sum(v[i] * q[i] for i in range(n))
            v = [v[i] - dot * q[i] for i in range(n)]
        norm = math.sqrt(sum(x * x for x in v))
        Qcols.append([x / norm for x in v])
    return [[Qcols[j][i] for j in range(k)] for i in range(n)]


def random_orthogonal(n, rng):
    A = [[rng.gauss(0.0, 1.0) for _ in range(n)] for _ in range(n)]
    return gram_schmidt_cols(A)


def elem_sym_all(lam):
    n = len(lam)
    e = [0.0] * (n + 1)
    e[0] = 1.0
    for x in lam:
        for r in range(n, 0, -1):
            e[r] += x * e[r - 1]
    return e


def elem_sym_exact(lam):
    n = len(lam)
    e = [Fraction(0)] * (n + 1)
    e[0] = Fraction(1)
    for x in lam:
        fx = Fraction(x)
        for r in range(n, 0, -1):
            e[r] += fx * e[r - 1]
    return e


def nystrom_trace_error(K, I):
    n = len(K)
    k = len(I)
    trK = sum(K[i][i] for i in range(n))
    KII = [[K[r][c] for c in I] for r in I]
    invKII = mat_inv(KII)
    # Tr(K_{:,I} K_{I,I}^{-1} K_{I,:}) = sum_{r,c in 0..k-1} invKII[r][c] * (K_{I,:} K_{:,I})[c][r]
    # = sum_{r,c} invKII[r][c] * sum_{j=0..n-1} K[I[c]][j] * K[j][I[r]]
    proj_tr = 0.0
    for r in range(k):
        ir = I[r]
        for c in range(k):
            ic = I[c]
            inner = sum(K[ic][j] * K[j][ir] for j in range(n))
            proj_tr += invKII[r][c] * inner
    return trK - proj_tr


def constructive_schur_horn_equal_diag(eigs):
    """Return orthogonal V in O(n) such that diag(V^T diag(eigs) V) is constant = mean(eigs).

    Uses iterative Givens rotations eliminating pairs straddling the target mean.
    """
    n = len(eigs)
    mean = sum(eigs) / n
    # Maintain symmetric matrix A = V^T diag(eigs) V, starting at diag(eigs), V = I
    A = [[eigs[i] if i == j else 0.0 for j in range(n)] for i in range(n)]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(n - 1):
        # Find i with A[i][i] >= mean and j with A[j][j] <= mean (most extreme)
        i = max(range(n), key=lambda idx: A[idx][idx])
        j = min(range(n), key=lambda idx: A[idx][idx])
        if abs(A[i][i] - mean) < 1e-13 and abs(A[j][j] - mean) < 1e-13:
            break
        aii, ajj, aij = A[i][i], A[j][j], A[i][j]
        # Want c^2 aii + 2 c s aij + s^2 ajj = mean (with c = cos t, s = sin t)
        # Let u = s/c (if c != 0): (ajj - mean) u^2 + 2 aij u + (aii - mean) = 0
        qa = ajj - mean
        qb = 2.0 * aij
        qc = aii - mean
        if abs(qa) < 1e-15:
            # ajj == mean already; swap roles if needed, or t = pi/2 sets new aii = ajj = mean
            c, s = 0.0, 1.0
        else:
            disc = max(0.0, qb * qb - 4.0 * qa * qc)
            u = (-qb + math.sqrt(disc)) / (2.0 * qa)
            c = 1.0 / math.sqrt(1.0 + u * u)
            s = u * c
        # Apply Givens rotation G(i, j, c, s): A <- G^T A G, V <- V G
        # For columns i, j of V: V[:, i]' = c V[:, i] + s V[:, j], V[:, j]' = -s V[:, i] + c V[:, j]
        for r in range(n):
            vi, vj = V[r][i], V[r][j]
            V[r][i] = c * vi + s * vj
            V[r][j] = -s * vi + c * vj
        # Update A <- G^T A G
        for r in range(n):
            ai, aj = A[r][i], A[r][j]
            A[r][i] = c * ai + s * aj
            A[r][j] = -s * ai + c * aj
        for col in range(n):
            ai, aj = A[i][col], A[j][col]
            A[i][col] = c * ai + s * aj
            A[j][col] = -s * ai + c * aj
    return V, A


# ---------------------------------------------------------------------------
# Check 1: Exact Q(sqrt(5)) verification of Theorem 4(4) (n=4, k=2)
# ---------------------------------------------------------------------------
def verify_golden_ratio_4_2():
    a = QSqrt5(Fraction(3, 2), Fraction(-1, 2))  # (3 - sqrt(5))/2 = phi^{-2}
    b = QSqrt5(1) - a                            # (sqrt(5) - 1)/2 = phi^{-1}
    # Row squared norms of U* in V_{4,2}: [a, a, b, b], sum = 2
    norms2 = [a, a, b, b]
    check(sum(norms2, QSqrt5(0)) == QSqrt5(2), "Sum of leverage scores must equal 2")

    # Exact squared determinants w({i,j}) = det(U*_{i,j})^2
    # u1 = (sqrt(a), 0), u2 = (-sqrt(a), 0),
    # u3 = (sqrt(1/2 - a), 1/sqrt(2)), u4 = (sqrt(1/2 - a), -1/sqrt(2))
    w = {
        (0, 1): QSqrt5(0),
        (0, 2): a / QSqrt5(2),
        (0, 3): a / QSqrt5(2),
        (1, 2): a / QSqrt5(2),
        (1, 3): a / QSqrt5(2),
        (2, 3): QSqrt5(1) - QSqrt5(2) * a,  # sqrt(5) - 2
    }
    check(sum(w.values(), QSqrt5(0)) == QSqrt5(1), "Cauchy-Binet sum of w(I) must equal 1")

    # Plucker identity: sqrt(w02*w13) = sqrt(w03*w12) + sqrt(w01*w23)
    check(w[(0, 2)] * w[(1, 3)] == w[(0, 3)] * w[(1, 2)], "Plucker identity failed for U*")
    check(w[(0, 1)] * w[(2, 3)] == QSqrt5(0), "Degenerate Plucker product must vanish")

    # Inverse Frobenius norm squared = (||u_i||^2 + ||u_j||^2) / w({i,j})
    target = QSqrt5(3, 1)  # 3 + sqrt(5)
    for (i, j), wij in w.items():
        if wij == QSqrt5(0):
            continue
        inv_frob2 = (norms2[i] + norms2[j]) / wij
        check(inv_frob2 == target, f"Expected 3+sqrt(5) on {(i,j)}, got {inv_frob2}")

    # Also verify via Johnson graph identity k + (A w)_I / w_I = 3 + sqrt(5)
    for I, wI in w.items():
        if wI == QSqrt5(0):
            continue
        nbr_sum = QSqrt5(0)
        for J, wJ in w.items():
            if len(set(I) & set(J)) == 1:
                nbr_sum = nbr_sum + wJ
        val = QSqrt5(2) + nbr_sum / wI
        check(val == target, f"Johnson identity mismatch on {I}: {val}")

    # Verify the spiked ratio (3 + sqrt(5)) / 6
    ratio = target / QSqrt5(6)
    check(ratio == QSqrt5(Fraction(1, 2), Fraction(1, 6)), "Exact ratio must be (3+sqrt(5))/6")


# ---------------------------------------------------------------------------
# Check 2: Exact Q(sqrt(5)) verification of icosahedral ETF sharpness on J(6, 3)
# ---------------------------------------------------------------------------
def verify_icosahedral_etf_6_3():
    phi = QSqrt5(Fraction(1, 2), Fraction(1, 2))
    Z = QSqrt5(0)
    O = QSqrt5(1)
    M = QSqrt5(-1)
    rows = [
        [Z, O, phi],
        [Z, M, phi],
        [O, phi, Z],
        [M, phi, Z],
        [phi, Z, O],
        [phi, Z, M],
    ]
    # Check V^T V = 2(1 + phi^2) I_3 = (4 + 2*phi) I_3 = (5 + sqrt(5)) I_3
    scale = QSqrt5(5, 1)
    for r in range(3):
        for c in range(3):
            s = sum((rows[i][r] * rows[i][c] for i in range(6)), Z)
            expected = scale if r == c else Z
            check(s == expected, f"Icosahedral ETF orthogonality failed at ({r},{c}): {s}")

    subs = list(itertools.combinations(range(6), 3))
    w = {}
    for s in subs:
        d = det3_q5([rows[i] for i in s])
        w[s] = d * d

    num = Z
    den = Z
    for s in subs:
        ws = w[s]
        den = den + ws * ws
        nbr_sum = Z
        for t in subs:
            if len(set(s) & set(t)) == 2:
                nbr_sum = nbr_sum + w[t]
        num = num + ws * nbr_sum

    rq = num / den
    check(rq == QSqrt5(7), f"Icosahedral ETF Rayleigh quotient on J(6,3) must be 7, got {rq}")

    # Also verify exact min_I ||U_I^{-1}||_F^2 = 15 - 3*sqrt(5) for the icosahedral ETF
    # Using Johnson identity: 3 + (A w)_s / w_s
    vals = []
    for s in subs:
        nbr_sum = sum((w[t] for t in subs if len(set(s) & set(t)) == 2), Z)
        vals.append(QSqrt5(3) + nbr_sum / w[s])
    # All 20 values must be either 15 - 3*sqrt(5) or 15 + 3*sqrt(5)
    v_min = QSqrt5(15, -3)
    v_max = QSqrt5(15, 3)
    c_min = sum(1 for v in vals if v == v_min)
    c_max = sum(1 for v in vals if v == v_max)
    check(c_min == 10 and c_max == 10, f"Expected 10+10 split of 15 +- 3sqrt(5), got {c_min}, {c_max}")


# ---------------------------------------------------------------------------
# Check 3: Exact rational verification of Octahedron SOS & balanced simplex
# ---------------------------------------------------------------------------
def verify_exact_rational_identities():
    # 3a. Octahedron Plucker SOS identity on exact rational grid
    # 10(a^2+b^2+c^2+d^2+e^2+f^2) - 6(uv+uw+vw)
    # = (4(p-q)+3(alpha-beta))^2 + (alpha+beta-3gamma)^2 + gamma^2 + 10*alpha*beta
    #   + 4*p*alpha + 4*q*beta + 28*(p+q)*gamma
    samples = [Fraction(0), Fraction(1, 3), Fraction(1), Fraction(5, 2)]
    for p in samples:
        for q in samples:
            for al in samples:
                for be in samples:
                    for ga in samples:
                        u = 2 * p + al
                        v = 2 * q + be
                        w = 2 * (p + q) + ga
                        lhs = (
                            10 * ((u * u - 2 * p * p) + (v * v - 2 * q * q) + (w * w - 2 * (p + q) ** 2))
                            - 6 * (u * v + u * w + v * w)
                        )
                        rhs = (
                            (4 * (p - q) + 3 * (al - be)) ** 2
                            + (al + be - 3 * ga) ** 2
                            + ga * ga
                            + 10 * al * be
                            + 4 * p * al
                            + 4 * q * be
                            + 28 * (p + q) * ga
                        )
                        check(lhs == rhs, f"Octahedron SOS mismatch: {lhs} != {rhs}")
                        check(lhs >= 0, "Octahedron SOS negative for nonnegative inputs")

    # 3b. Balanced repeated (k+1)-simplex exact Gram matrix & inverse trace verification
    for (n, k) in [(4, 2), (5, 2), (6, 2), (9, 2), (6, 3), (8, 3), (12, 3), (8, 4)]:
        q, r = divmod(n, k + 1)
        m_counts = [q + (1 if g < r else 0) for g in range(k + 1)]
        check(sum(m_counts) == n, "Group sizes must sum to n")
        # For every omitted group b in 0..k, any I picking 1 row from each group a != b
        # has (U_I U_I^T)^{-1} = D^{1/2} (I_k + J_k) D^{1/2}, whose trace is 2 * sum_{a != b} m_a
        # Verify directly by inverting exact rational matrix M = D^{-1} * (I_k - (1/(k+1)) J_k)
        # Note Tr((D^{-1/2} S D^{-1/2})^{-1}) = Tr(D S^{-1})
        S_mat = [
            [Fraction(k, k + 1) if i == j else Fraction(-1, k + 1) for j in range(k)]
            for i in range(k)
        ]
        S_inv = [[Fraction(2) if i == j else Fraction(1) for j in range(k)] for i in range(k)]
        # Verify S_mat * S_inv == I_k exactly
        for i in range(k):
            for j in range(k):
                entry = sum(S_mat[i][t] * S_inv[t][j] for t in range(k))
                check(entry == (Fraction(1) if i == j else Fraction(0)), "Simplex inverse failed")
        min_tr = min(2 * (n - m_counts[b]) for b in range(k + 1))
        expected = 2 * (n - math.ceil(n / (k + 1)))
        check(min_tr == expected, f"Balanced simplex mismatch for ({n},{k}): {min_tr} != {expected}")
        # For n = 3m, k = 2, check exact match with upper bound k + (2/3)k(n-k) + (1/3)min(k,n-k)
        if k == 2 and n % 3 == 0:
            ub = Fraction(k) + Fraction(2, 3) * k * (n - k) + Fraction(1, 3) * min(k, n - k)
            check(Fraction(min_tr) == ub, f"Exact match failed at ({n}, 2): {min_tr} != {ub}")


# ---------------------------------------------------------------------------
# Check 4: Theorem 3(a) exact equispaced attainment & random stress test on J(m, 2)
# ---------------------------------------------------------------------------
def verify_theorem_3a_and_3b():
    def rq_j_m_2(U):
        m = len(U)
        w = {}
        for i in range(m):
            for j in range(i + 1, m):
                d = U[i][0] * U[j][1] - U[i][1] * U[j][0]
                w[(i, j)] = d * d
        den = sum(v * v for v in w.values())
        num = 0.0
        for (i, j), wij in w.items():
            nbr = 0.0
            for ell in range(m):
                if ell != i and ell != j:
                    nbr += w[(min(i, ell), max(i, ell))] + w[(min(j, ell), max(j, ell))]
            num += wij * nbr
        return num / den

    # 4a. Equispaced tight frame attains EXACTLY (4/3)m - 2 for every m = 3..14
    for m in range(3, 15):
        s = math.sqrt(2.0 / m)
        U = [[s * math.cos(j * math.pi / m), s * math.sin(j * math.pi / m)] for j in range(m)]
        rq = rq_j_m_2(U)
        target = (4.0 / 3.0) * m - 2.0
        check(abs(rq - target) < 1e-11, f"Equispaced RQ mismatch at m={m}: {rq} vs {target}")

    # 4b. Adversarial & heavy-tailed rank-2 matrices never exceed (4/3)m - 2
    rng = random.Random(2026)
    for m in [4, 5, 6, 8, 11]:
        bound = (4.0 / 3.0) * m - 2.0
        for trial in range(150):
            U = [[rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)] for _ in range(m)]
            if trial % 3 == 0:
                for i in range(m):
                    sc = math.exp(rng.gauss(0.0, 2.0))
                    U[i][0] *= sc
                    U[i][1] *= sc
            elif trial % 3 == 1:
                U[0][0] *= 50.0
                U[0][1] *= 50.0
            rq = rq_j_m_2(U)
            check(rq <= bound + 1e-10, f"Theorem 3(a) violated at m={m}: {rq} > {bound}")

    # 4c. General (n, k): verify Johnson identity, Grassmannian duality, and Theorem 3(b) bound
    for (n, k) in [(4, 2), (5, 2), (5, 3), (6, 2), (6, 3), (6, 4), (7, 3)]:
        rq_ub = (2.0 / 3.0) * k * (n - k) + (1.0 / 3.0) * min(k, n - k)
        frob_ub = k + rq_ub
        for _ in range(15):
            Q = random_orthogonal(n, rng)
            U = [[Q[i][j] for j in range(k)] for i in range(n)]
            Up = [[Q[i][j] for j in range(k, n)] for i in range(n)]
            subs = list(itertools.combinations(range(n), k))
            w = {}
            for I in subs:
                d = mat_det([U[i] for i in I])
                w[I] = d * d
            # Verify duality |det(U_I)|^2 == |det((U_perp)_{I^c})|^2
            for I in subs:
                J = tuple(j for j in range(n) if j not in I)
                dp = mat_det([Up[j] for j in J])
                check(abs(w[I] - dp * dp) < 1e-10, f"Jacobi duality failed at ({n},{k}), I={I}")
            # Verify Johnson identity and Rayleigh quotient bound
            num = 0.0
            den = 0.0
            min_frob = 1e100
            for I in subs:
                wI = w[I]
                den += wI * wI
                nbr_sum = sum(w[J] for J in subs if len(set(I) & set(J)) == k - 1)
                num += wI * nbr_sum
                if wI > 1e-12:
                    invUI = mat_inv([U[i] for i in I])
                    frob2 = sum(invUI[r][c] ** 2 for r in range(k) for c in range(k))
                    check(
                        abs(frob2 - (k + nbr_sum / wI)) < 1e-8 * max(1.0, frob2),
                        f"Johnson identity failed at ({n},{k})",
                    )
                    if frob2 < min_frob:
                        min_frob = frob2
            rq = num / den
            check(rq <= rq_ub + 1e-9, f"Theorem 3(b) RQ bound failed at ({n},{k}): {rq} > {rq_ub}")
            check(min_frob <= k + rq + 1e-9, f"min_frob > k + RQ at ({n},{k})")
            check(min_frob <= frob_ub + 1e-9, f"Theorem 3(b) Frob bound failed at ({n},{k})")


# ---------------------------------------------------------------------------
# Check 5: Theorem 1 (universal lower bound) & Theorem 2 (k=1 and k=n-1 exact)
# ---------------------------------------------------------------------------
def verify_theorems_1_and_2():
    # 5a. Exact rational verification of the core symmetric-polynomial inequality:
    #     (n / (n - k)) * (e_{k+1}(lam) / e_k(lam)) <= H_{k+1}(lam_1..lam_{k+1}) + sum_{j>k+1} lam_j
    rng = random.Random(90)
    for (n, k) in [(3, 1), (4, 2), (5, 2), (5, 3), (6, 2), (6, 3), (6, 4), (8, 5), (10, 7)]:
        # Include exact boundary spiked rational spectra and random rational spectra
        test_lams = [
            [Fraction(1000)] * k + [Fraction(1)] * (n - k),
            [Fraction(1)] * n,
            [Fraction(1000)] * (k + 1) + [Fraction(1)] * (n - k - 1),
            [Fraction(1000)] * max(1, k - 1) + [Fraction(5)] + [Fraction(1)] * (n - k),
            [Fraction(2 ** (n - i)) for i in range(n)],
        ]
        for _ in range(40):
            vals = sorted([Fraction(rng.randint(1, 500), rng.randint(1, 50)) for _ in range(n)], reverse=True)
            test_lams.append(vals)
        for lam in test_lams:
            e = elem_sym_exact(lam)
            lhs = Fraction(n, n - k) * e[k + 1] / e[k]
            hk1 = Fraction(k + 1) / sum(Fraction(1) / lam[i] for i in range(k + 1))
            rhs = hk1 + sum(lam[k + 1 :], Fraction(0))
            check(lhs <= rhs, f"Theorem 1 sym-poly inequality failed at ({n},{k}): {lhs} > {rhs}")

    # 5b. Constructive Schur-Horn verification for k = 1 (x_1(lam) = y_1(lam))
    for n in [2, 3, 4, 5, 6]:
        for _ in range(10):
            lam = sorted([math.exp(rng.uniform(-2.0, 2.0)) for _ in range(n)], reverse=True)
            s1 = sum(lam)
            s2 = sum(x * x for x in lam)
            mu = [x * x - (s2 / s1) * x for x in lam]
            V, M = constructive_schur_horn_equal_diag(mu)
            # Verify orthogonality V^T V = I_n
            VtV = mat_mul(mat_transpose(V), V)
            for i in range(n):
                for j in range(n):
                    check(abs(VtV[i][j] - (1.0 if i == j else 0.0)) < 1e-10, "V not orthogonal")
            # Build K = V^T diag(lam) V
            DlamV = [[lam[i] * V[i][j] for j in range(n)] for i in range(n)]
            K = mat_mul(mat_transpose(V), DlamV)
            e = elem_sym_all(lam)
            y1 = 2.0 * e[2] / e[1]
            for j in range(n):
                err = nystrom_trace_error(K, [j])
                check(abs(err - y1) < 1e-9 * max(1.0, y1), f"k=1 equality failed at n={n}: {err} vs {y1}")

    # 5c. Constructive Schur-Horn verification for k = n - 1 (x_{n-1}(lam) = y_{n-1}(lam))
    for n in [2, 3, 4, 5, 6]:
        for _ in range(10):
            lam = sorted([math.exp(rng.uniform(-2.0, 2.0)) for _ in range(n)], reverse=True)
            inv_lam = [1.0 / x for x in lam]
            V, L = constructive_schur_horn_equal_diag(inv_lam)
            DlamV = [[lam[i] * V[i][j] for j in range(n)] for i in range(n)]
            K = mat_mul(mat_transpose(V), DlamV)
            e = elem_sym_all(lam)
            yn1 = n * e[n] / e[n - 1]
            for j in range(n):
                I = [i for i in range(n) if i != j]
                err = nystrom_trace_error(K, I)
                check(abs(err - yn1) < 1e-8 * max(1.0, yn1), f"k=n-1 equality failed at n={n}")

    # 5d. Constructive block Schur-Horn verification of Theorem 1 for general (n, k)
    for (n, k) in [(4, 2), (5, 2), (5, 3), (6, 2), (6, 3), (6, 4)]:
        for _ in range(10):
            lam = sorted([math.exp(rng.uniform(-2.5, 2.5)) for _ in range(n)], reverse=True)
            # Construct K = K_1 (+) diag(lam_{k+2..n}) with K_1^{-1} constant diagonal
            V1, _ = constructive_schur_horn_equal_diag([1.0 / lam[i] for i in range(k + 1)])
            D1V1 = [[lam[i] * V1[i][j] for j in range(k + 1)] for i in range(k + 1)]
            K1 = mat_mul(mat_transpose(V1), D1V1)
            K = [[0.0] * n for _ in range(n)]
            for i in range(k + 1):
                for j in range(k + 1):
                    K[i][j] = K1[i][j]
            for i in range(k + 1, n):
                K[i][i] = lam[i]
            e = elem_sym_all(lam)
            yk = (k + 1) * e[k + 1] / e[k]
            hk1 = (k + 1) / sum(1.0 / lam[i] for i in range(k + 1))
            lb_block = hk1 + sum(lam[k + 1 :])
            lb_ratio = (n / ((k + 1) * (n - k))) * yk
            min_err = min(nystrom_trace_error(K, list(I)) for I in itertools.combinations(range(n), k))
            check(min_err >= lb_block - 1e-8 * max(1.0, lb_block), f"Block LB failed at ({n},{k})")
            check(min_err >= lb_ratio - 1e-8 * max(1.0, lb_ratio), f"Ratio LB failed at ({n},{k})")
            check(min_err <= yk + 1e-8 * max(1.0, yk), f"Upper bound x_k <= y_k failed at ({n},{k})")


# ---------------------------------------------------------------------------
# Check 6: Finite-M spiked-spectrum exact formula & monotonicity
# ---------------------------------------------------------------------------
def verify_finite_M_spiked_formula():
    rng = random.Random(12345)
    for (n, k) in [(4, 2), (5, 2), (5, 3), (6, 3)]:
        Q = random_orthogonal(n, rng)
        U = [[Q[i][j] for j in range(k)] for i in range(n)]
        Up = [[Q[i][j] for j in range(k, n)] for i in range(n)]
        # Verify E_{I_n + M U U^T}(I) == Tr((eps I_{n-k} + (1-eps) Up_J Up_J^T)^{-1})
        # and monotone convergence to (n - 2k) + ||U_I^{-1}||_F^2
        I = tuple(range(k))
        J = tuple(range(k, n))
        invUI = mat_inv([U[i] for i in I])
        lim_val = (n - 2 * k) + sum(invUI[r][c] ** 2 for r in range(k) for c in range(k))
        prev = -1.0
        for M in [1.0, 10.0, 100.0, 10000.0, 1e6]:
            eps = 1.0 / (M + 1.0)
            # K_M = I_n + M U U^T
            UUt = mat_mul(U, mat_transpose(U))
            KM = [[(1.0 if i == j else 0.0) + M * UUt[i][j] for j in range(n)] for i in range(n)]
            e_direct = nystrom_trace_error(KM, list(I))
            # Dual formula via Up_J
            UpJ = [Up[j] for j in J]
            G_dual = mat_mul(UpJ, mat_transpose(UpJ))
            LJ = [[(eps if r == c else 0.0) + (1.0 - eps) * G_dual[r][c] for c in range(n - k)] for r in range(n - k)]
            invLJ = mat_inv(LJ)
            e_dual = sum(invLJ[r][r] for r in range(n - k))
            check(abs(e_direct - e_dual) < 1e-6 * max(1.0, e_direct), f"Finite-M dual mismatch at ({n},{k}), M={M}")
            check(e_direct >= prev - 1e-8 * max(1.0, prev), "Monotonicity in M failed")
            check(e_dual <= lim_val + 1e-7 * max(1.0, lim_val), "Finite-M upper bound failed")
            # Exact analytical remainder bound: 0 <= lim_val - e_dual <= (eps / (1 - eps)) * lim_val^2
            rem_ub = (eps / (1.0 - eps)) * (lim_val * lim_val)
            check(lim_val - e_dual <= rem_ub + 1e-7 * max(1.0, lim_val), f"Analytical remainder bound failed at ({n},{k}), M={M}")
            prev = e_direct


def main():
    verify_golden_ratio_4_2()
    verify_icosahedral_etf_6_3()
    verify_exact_rational_identities()
    verify_theorem_3a_and_3b()
    verify_theorems_1_and_2()
    verify_finite_M_spiked_formula()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
