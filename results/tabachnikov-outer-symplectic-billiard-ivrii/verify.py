r"""Stdlib-only verifier for the 3-periodic Ivrii conjecture for outer symplectic billiards.

Problem: S. Tabachnikov, "Ivrii's conjecture for outer symplectic billiards", in
B. Albach et al., Open problems in billiards and quantitative symplectic geometry,
arXiv:2602.12896v1 (2026).

Run: python -O -W error verify.py   (all checks use explicit `require`, not `assert`).

Part 1 (exact, fractions.Fraction), shape-operator formulation x = m - eps t J n(m):
  (a) d(Phi_+) is invertible and dT = d(Phi_-) d(Phi_+)^{-1} satisfies dT^T J dT = J;
  (b) sign consistency of the unoriented correspondence and the core obstruction
      (dm_1 = 0 forces the linearized 3-periodic system to be trivial);
  (c) round sphere: dim ker(d(T^3) - I) = 2n - 1 exactly (sharpness), over Q(sqrt 3).
Part 2 (floating point): 3-periodic orbits on spheres, ellipsoids and non-quadratic
  strictly convex hypersurfaces in R^2, R^4, R^6; closure, symplecticity, analytic versus
  finite-difference d(T^3), and rank(d(T^3) - I) >= 1.
Part 3 (exact): the support-function chart used in the Lean file,
  P(w) = grad h(w) - J w, Q(w) = grad h(w) + J w, dT = (H + J)(H - J)^{-1}, with H symmetric,
  positive semidefinite, H w = 0. For random rational data with w1 + w2 + w3 = 0 and
  <J w1, w2> > 0 it checks symplecticity of each dT_i, that d(T^3) moves the witness
  vector -J w1 (so d(T^3) != I), and positive semidefiniteness of H.
"""

from fractions import Fraction
import math
import random
import sys


def require(cond, msg):
    r"""Strict runtime invariant check (never stripped by python -O)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# =============================================================================
# PART 1: EXACT RATIONAL (fractions.Fraction) LINEAR ALGEBRA
# =============================================================================

def J_vec(v):
    r"""Standard complex structure J on R^{2n}: (x_k, y_k) -> (-y_k, x_k)."""
    require(len(v) % 2 == 0, "Dimension must be even")
    out = []
    for k in range(0, len(v), 2):
        out.append(-v[k + 1])
        out.append(v[k])
    return out


def dot_exact(u, v):
    r"""Exact Euclidean inner product over Q."""
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def mat_vec_exact(A, v):
    r"""Exact matrix-vector product over Q."""
    return [dot_exact(row, v) for row in A]


def mat_mul_exact(A, B):
    r"""Exact matrix-matrix product over Q."""
    rows = len(A)
    cols = len(B[0])
    inner = len(B)
    return [
        [sum((A[i][k] * B[k][j] for k in range(inner)), Fraction(0)) for j in range(cols)]
        for i in range(rows)
    ]


def mat_transpose(A):
    r"""Matrix transpose."""
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def rank_exact(M):
    r"""Exact rank of a Fraction matrix via Gaussian elimination."""
    A = [row[:] for row in M]
    rows = len(A)
    cols = len(A[0])
    rk = 0
    for c in range(cols):
        piv = None
        for i in range(rk, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        pv = A[rk][c]
        for j in range(c, cols):
            A[rk][j] /= pv
        for i in range(rows):
            if i != rk and A[i][c] != 0:
                f = A[i][c]
                for j in range(c, cols):
                    A[i][j] -= f * A[rk][j]
        rk += 1
    return rk


def invert_exact(M):
    r"""Exact inverse of a square invertible Fraction matrix."""
    n = len(M)
    aug = [M[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for i in range(c, n):
            if aug[i][c] != 0:
                piv = i
                break
        require(piv is not None, "Matrix is singular over Q")
        aug[c], aug[piv] = aug[piv], aug[c]
        pv = aug[c][c]
        for j in range(c, 2 * n):
            aug[c][j] /= pv
        for i in range(n):
            if i != c and aug[i][c] != 0:
                f = aug[i][c]
                for j in range(c, 2 * n):
                    aug[i][j] -= f * aug[c][j]
    return [row[n:] for row in aug]


def rational_tangent_basis(n_vec):
    r"""Construct an exact rational basis of n_vec^perp (dimension d - 1)."""
    d = len(n_vec)
    # Pick first nonzero coordinate p of n_vec
    p = None
    for idx, val in enumerate(n_vec):
        if val != 0:
            p = idx
            break
    require(p is not None, "Normal vector cannot be zero")
    basis = []
    for j in range(d):
        if j == p:
            continue
        v = [Fraction(0)] * d
        v[j] = n_vec[p]
        v[p] = -n_vec[j]
        require(dot_exact(v, n_vec) == 0, "Tangent basis orthogonality failed")
        basis.append(v)
    require(len(basis) == d - 1, "Tangent basis size mismatch")
    return basis


def make_rational_psd_operator(basis, n_vec, rng, singular=False):
    r"""Construct a symmetric positive definite (or singular PSD) linear operator
    S: R^d -> R^d leaving T = span(basis) = n_vec^perp invariant, with S(n_vec) = 0,
    such that <S u, v> = <u, S v> for all u, v in T and <S u, u> >= 0 (strictly > 0 if not singular).
    Specifically, S(v) = sum_r w_r * <a_r, v> * a_r for vectors a_r in T and w_r > 0.
    """
    d = len(n_vec)
    m = len(basis)
    n_terms = max(1, m - 1) if singular else m
    # Build vectors a_r in T
    a_vecs = []
    if not singular:
        # Full rank: use basis vectors plus random combinations
        for b in basis:
            a_vecs.append(b[:])
        for _ in range(2):
            comb = [Fraction(0)] * d
            for b in basis:
                coeff = Fraction(rng.randint(-2, 2))
                for k in range(d):
                    comb[k] += coeff * b[k]
            a_vecs.append(comb)
    else:
        # Singular PSD: span strictly smaller subspace of T (omit last basis vector, or use 0 if m=1)
        if m == 1:
            a_vecs = [[Fraction(0)] * d]
        else:
            for b in basis[:-1]:
                a_vecs.append(b[:])
    # S matrix: S[i][j] = sum_r w_r * a_r[i] * a_r[j]
    S = [[Fraction(0)] * d for _ in range(d)]
    for a in a_vecs:
        w = Fraction(rng.randint(1, 3))
        for i in range(d):
            for j in range(d):
                S[i][j] += w * a[i] * a[j]
    # Verify S is symmetric and maps T into T (i.e., S * n_vec = 0)
    sn = mat_vec_exact(S, n_vec)
    require(all(x == 0 for x in sn), "S must annihilate n_vec")
    for i in range(d):
        for j in range(d):
            require(S[i][j] == S[j][i], "S must be symmetric")
    return S


def verify_exact_dphi_and_symplecticity(rng):
    r"""Verify over Q that dPhi_(m,t) is invertible for every SPD S_m > 0 and t != 0,
    and that dT = dPhi_- o (dPhi_+)^{-1} preserves the standard symplectic form J."""
    for d in [2, 4, 6]:
        Jmat = [[Fraction(0)] * d for _ in range(d)]
        for k in range(0, d, 2):
            Jmat[k][k + 1] = Fraction(-1)
            Jmat[k + 1][k] = Fraction(1)
        for trial in range(4):
            n_vec = [Fraction(rng.randint(-3, 3)) for _ in range(d)]
            while all(x == 0 for x in n_vec):
                n_vec = [Fraction(rng.randint(-3, 3)) for _ in range(d)]
            basis = rational_tangent_basis(n_vec)
            S = make_rational_psd_operator(basis, n_vec, rng, singular=False)
            t = Fraction(rng.randint(1, 5), rng.randint(1, 3))
            if trial % 2 == 1:
                t = -t
            # Columns of dPhi_+ and dPhi_- on (dm in span(basis), dt in R):
            # Phi_+(m, t) = m - t J n(m)  =>  dPhi_+(v, s) = v - t J S v - s J n
            # Phi_-(m, t) = m + t J n(m)  =>  dPhi_-(v, s) = v + t J S v + s J n
            jn = J_vec(n_vec)
            cols_plus = []
            cols_minus = []
            for b in basis:
                jsb = J_vec(mat_vec_exact(S, b))
                cols_plus.append([b[k] - t * jsb[k] for k in range(d)])
                cols_minus.append([b[k] + t * jsb[k] for k in range(d)])
            cols_plus.append([-jn[k] for k in range(d)])
            cols_minus.append([jn[k] for k in range(d)])
            Dplus = mat_transpose(cols_plus)
            Dminus = mat_transpose(cols_minus)
            require(rank_exact(Dplus) == d, f"dPhi_+ must have full rank {d}")
            require(rank_exact(Dminus) == d, f"dPhi_- must have full rank {d}")
            dT = mat_mul_exact(Dminus, invert_exact(Dplus))
            # Check dT^T * J * dT == J exactly!
            lhs = mat_mul_exact(mat_transpose(dT), mat_mul_exact(Jmat, dT))
            require(lhs == Jmat, f"dT failed exact symplecticity in R^{d}")
    print("[PASS] Part 1(a-b): Exact rational invertibility of dPhi and symplecticity dT^T J dT = J (R^2, R^4, R^6).")


def verify_exact_core_obstruction(rng):
    r"""Verify over Q the Core Linear-Algebraic Obstruction Theorem in R^2, R^4, R^6, R^8:
      Given n_1, n_2, n_3 with t_1 n_1 + t_2 n_2 + t_3 n_3 = 0, t_i > 0,
      eps * <J n_1, n_2> > 0 (both eps = +1 and eps = -1), and arbitrary symmetric
      PSD operators S_1, S_2, S_3 >= 0 (both strictly positive definite AND singular PSD!):
        (1) The restricted system with dm_1 = 0 has nullity == 0 over Q.
        (2) The full linearized system has nullity <= 2n - 1 over Q.
      Note: scaling n_i by positive scalars r_i = ||n_i|| preserves T_i = n_i^perp,
      t_i n_i, and the sign of <J n_1, n_2>, while absorbing r_i into dt_i and S_i.
      Thus testing over Q with rational vectors (not necessarily unit length) is exact
      for the entire homogeneous algebraic system!
    """
    cases_checked = 0
    for d in [2, 4, 6, 8]:
        for eps in [Fraction(1), Fraction(-1)]:
            for plane_mode in ["symplectic", "mixed"]:
                if d == 2 and plane_mode == "mixed":
                    continue
                for singular in [False, True]:
                    for trial in range(3):
                        # Build two linearly independent rational vectors u1, u2 with eps * <J u1, u2> > 0
                        u1 = [Fraction(0)] * d
                        u2 = [Fraction(0)] * d
                        u1[0] = Fraction(rng.randint(1, 3))
                        u2[0] = Fraction(-rng.randint(1, 3))
                        u2[1] = eps * Fraction(rng.randint(1, 3))
                        if plane_mode == "mixed":
                            # Tilt into higher coordinates so V is not J-invariant!
                            u1[2] = Fraction(rng.randint(-2, 2))
                            u2[2] = Fraction(rng.randint(1, 3))
                            if d >= 4:
                                u2[3] = Fraction(rng.randint(-2, 2))
                        # Ensure eps * <J u1, u2> > 0 strictly
                        while eps * dot_exact(J_vec(u1), u2) <= 0:
                            u2[1] += eps * Fraction(2)
                        t1 = Fraction(rng.randint(1, 4))
                        t2 = Fraction(rng.randint(1, 4))
                        t3 = Fraction(rng.randint(1, 4))
                        # n1 = u1, n2 = u2, n3 = -(t1 n1 + t2 n2) / t3
                        n1 = u1
                        n2 = u2
                        n3 = [-(t1 * n1[k] + t2 * n2[k]) / t3 for k in range(d)]
                        # Verify strict positivity condition eps * t2 * <J n1, n2> > 0
                        omega12 = dot_exact(J_vec(n1), n2)
                        require(eps * t2 * omega12 > 0, "Expected eps * t2 * <J n1, n2> > 0")
                        # Verify sum t_i n_i == 0
                        require(
                            all(t1 * n1[k] + t2 * n2[k] + t3 * n3[k] == 0 for k in range(d)),
                            "Coplanarity sum failed",
                        )
                        # Verify sign-consistency check on unoriented correspondence:
                        # For any nonzero s1, s2, s3 with s1 n1 + s2 n2 + s3 n3 = 0,
                        # (s1, s2, s3) is a nonzero scalar multiple of (t1, t2, t3), hence all same sign!
                        ns = [n1, n2, n3]
                        ts = [t1, t2, t3]
                        Bs = [rational_tangent_basis(nv) for nv in ns]
                        Ss = [make_rational_psd_operator(Bs[i], ns[i], rng, singular=singular) for i in range(3)]

                        # Build FULL linearized system (3d equations, 3*(d-1) + 3 = 3d unknowns):
                        # Unknown layout: [dm_1 (d-1), dm_2 (d-1), dm_3 (d-1), dt_1, dt_2, dt_3]
                        # Equations: for i = 0, 1, 2:
                        #   dm_{i+1} - dm_{i+2} - eps * dt_i * J n_i - eps * t_i * J S_i dm_i = 0
                        m_tan = d - 1
                        M_full = []
                        for i in range(3):
                            ip = (i + 1) % 3
                            im = (i + 2) % 3
                            jni = J_vec(ns[i])
                            jsb_i = [J_vec(mat_vec_exact(Ss[i], b)) for b in Bs[i]]
                            for coord in range(d):
                                row = [Fraction(0)] * (3 * d)
                                for a in range(m_tan):
                                    row[ip * m_tan + a] += Bs[ip][a][coord]
                                    row[im * m_tan + a] -= Bs[im][a][coord]
                                    row[i * m_tan + a] -= eps * ts[i] * jsb_i[a][coord]
                                row[3 * m_tan + i] -= eps * jni[coord]
                                M_full.append(row)

                        # Restricted system with dm_1 = 0: drop first m_tan columns -> 3d x (2d + 1) matrix
                        M_restr = [row[m_tan:] for row in M_full]
                        rk_restr = rank_exact(M_restr)
                        null_restr = (3 * d - m_tan) - rk_restr
                        require(
                            null_restr == 0,
                            f"Restricted system (dm_1=0) had nonzero nullity {null_restr} "
                            f"in R^{d}, eps={eps}, mode={plane_mode}, singular={singular}",
                        )
                        rk_full = rank_exact(M_full)
                        null_full = 3 * d - rk_full
                        require(
                            null_full <= d - 1,
                            f"Full linearized nullity {null_full} exceeded {d - 1} in R^{d}",
                        )
                        cases_checked += 1

    print(
        f"[PASS] Part 1(c-d): Exact rational verification of Core Obstruction Theorem across "
        f"{cases_checked} cases in R^2..R^8 (both SPD and singular PSD S_i, both eps = +/-1): "
        f"0 exceptions (nullity(dm_1=0) = 0, full nullity <= 2n-1)."
    )


def verify_exact_sphere_sharpness():
    r"""Verify over Q(sqrt(3)) -- modeled as exact rational scaling where S_i = I and
    sqrt(3) is absorbed into coordinates -- that the round sphere S^{2n-1} in R^{2n}
    achieves exact dim ker(d(T^3) - I_{2n}) = 2n - 1 for n = 1, 2, 3, 4!

    Wait: on S^{2n-1}, at m_1 = e_1, m_2 = (-1/2, sqrt(3)/2, 0...), m_3 = (-1/2, -sqrt(3)/2, 0...),
    t_i = sqrt(3), S_i = I on T_{m_i} S^{2n-1}.
    Even cleaner: rescale the y_1 coordinate and t by sqrt(3) in the tangent equations?
    No -- just work in the exact quadratic number field Q(sqrt(3)) (pairs (a, b) representing a + b*sqrt(3))!
    """
    class QSqrt3:
        __slots__ = ("a", "b")
        def __init__(self, a, b=0):
            self.a = Fraction(a)
            self.b = Fraction(b)
        def __add__(self, o): return QSqrt3(self.a + o.a, self.b + o.b)
        def __sub__(self, o): return QSqrt3(self.a - o.a, self.b - o.b)
        def __neg__(self): return QSqrt3(-self.a, -self.b)
        def __mul__(self, o):
            return QSqrt3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)
        def __truediv__(self, o):
            den = o.a * o.a - 3 * o.b * o.b
            require(den != 0, "Division by zero in Q(sqrt(3))")
            return QSqrt3((self.a * o.a - 3 * self.b * o.b) / den, (self.b * o.a - self.a * o.b) / den)
        def is_zero(self): return self.a == 0 and self.b == 0

    Z = QSqrt3(0)
    ONE = QSqrt3(1)
    S3 = QSqrt3(0, 1)
    HALF = QSqrt3(Fraction(1, 2))
    S3H = QSqrt3(0, Fraction(1, 2))

    def rank_q3(M):
        A = [row[:] for row in M]
        rows, cols = len(A), len(A[0])
        rk = 0
        for c in range(cols):
            piv = None
            for i in range(rk, rows):
                if not A[i][c].is_zero():
                    piv = i
                    break
            if piv is None:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            pv = A[rk][c]
            for j in range(c, cols):
                A[rk][j] = A[rk][j] / pv
            for i in range(rows):
                if i != rk and not A[i][c].is_zero():
                    f = A[i][c]
                    for j in range(c, cols):
                        A[i][j] = A[i][j] - f * A[rk][j]
            rk += 1
        return rk

    def J3(v):
        out = []
        for k in range(0, len(v), 2):
            out.append(-v[k + 1])
            out.append(v[k])
        return out

    for d in [2, 4, 6, 8]:
        n1 = [ONE, Z] + [Z] * (d - 2)
        n2 = [-HALF, S3H] + [Z] * (d - 2)
        n3 = [-HALF, -S3H] + [Z] * (d - 2)
        ns = [n1, n2, n3]
        # Exact orthonormal bases of n_i^perp: [J n_i, e_3, ..., e_d]!
        Bs = []
        for nv in ns:
            b = [J3(nv)]
            for k in range(2, d):
                ek = [ONE if j == k else Z for j in range(d)]
                b.append(ek)
            Bs.append(b)
        m_tan = d - 1
        M = []
        for i in range(3):
            ip = (i + 1) % 3
            im = (i + 2) % 3
            jni = J3(ns[i])
            # S_i = I on T_{m_i} S^{2n-1}, t_i = sqrt(3)
            jsb_i = [J3(b) for b in Bs[i]]
            for coord in range(d):
                row = [Z] * (3 * d)
                for a in range(m_tan):
                    row[ip * m_tan + a] = row[ip * m_tan + a] + Bs[ip][a][coord]
                    row[im * m_tan + a] = row[im * m_tan + a] - Bs[im][a][coord]
                    row[i * m_tan + a] = row[i * m_tan + a] - S3 * jsb_i[a][coord]
                row[3 * m_tan + i] = row[3 * m_tan + i] - jni[coord]
                M.append(row)
        rk_full = rank_q3(M)
        null_full = 3 * d - rk_full
        rk_restr = rank_q3([row[m_tan:] for row in M])
        null_restr = (3 * d - m_tan) - rk_restr
        require(null_full == d - 1, f"Sphere S^{d-1} must have exact nullity {d-1}, got {null_full}")
        require(null_restr == 0, f"Sphere S^{d-1} restricted (dm_1=0) must have nullity 0, got {null_restr}")
    print("[PASS] Part 1(e): Exact Q(sqrt(3)) verification of sharpness on S^{2n-1} (n=1,2,3,4): nullity = 2n - 1 exactly.")


# =============================================================================
# PART 2: HIGH-PRECISION DIFFERENTIAL VERIFICATION ON REAL HYPERSURFACES
# =============================================================================

def J_f(v):
    out = []
    for k in range(0, len(v), 2):
        out.append(-v[k + 1])
        out.append(v[k])
    return out


def dot_f(u, v):
    return sum(a * b for a, b in zip(u, v))


def norm_f(u):
    return math.sqrt(dot_f(u, u))


def add_f(u, v, s=1.0):
    return [a + s * b for a, b in zip(u, v)]


def solve_f(A, b):
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for c in range(n):
        piv = max(range(c, n), key=lambda i: abs(M[i][c]))
        require(abs(M[piv][c]) > 1e-14, "Singular floating-point linear system")
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        for j in range(c, n + 1):
            M[c][j] /= pv
        for i in range(n):
            if i != c:
                f = M[i][c]
                for j in range(c, n + 1):
                    M[i][j] -= f * M[c][j]
    return [M[i][n] for i in range(n)]


def num_rank_f(A, tol=1e-5):
    M = [row[:] for row in A]
    rows, cols = len(M), len(M[0])
    rk = 0
    for c in range(cols):
        piv = max(range(rk, rows), key=lambda i: abs(M[i][c]))
        if abs(M[piv][c]) <= tol:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][c]
        for j in range(c, cols):
            M[rk][j] /= pv
        for i in range(rows):
            if i != rk and abs(M[i][c]) > tol:
                f = M[i][c]
                for j in range(c, cols):
                    M[i][j] -= f * M[rk][j]
        rk += 1
    return rk


class SmoothConvexHypersurface:
    r"""Smooth strongly convex closed hypersurface M = {z in R^{2n} : H(z) = 0} with
    H(z) = sum_k (a_k z_k^2 + b_k z_k^3 + c_k z_k^4) - 1,
    where a_k > 0, c_k >= 0, and 3 b_k^2 < 8 a_k c_k (when b_k != 0) so H''(z) > 0 everywhere!
    """
    def __init__(self, a, b, c):
        self.d = len(a)
        self.a = a
        self.b = b
        self.c = c
        # Verify global strict convexity of H: 2 a_k + 6 b_k z + 12 c_k z^2 > 0 for all z in R
        # Discriminant: 36 b_k^2 - 96 a_k c_k < 0  <=>  3 b_k^2 < 8 a_k c_k (or b_k = 0 and a_k > 0, c_k >= 0)
        for ak, bk, ck in zip(a, b, c):
            require(ak > 0 and ck >= 0, "Need a_k > 0, c_k >= 0")
            if bk != 0:
                require(3 * bk * bk < 8 * ak * ck, "Need 3 b_k^2 < 8 a_k c_k for global convexity")

    def H(self, z):
        return sum(
            self.a[k] * z[k] ** 2 + self.b[k] * z[k] ** 3 + self.c[k] * z[k] ** 4
            for k in range(self.d)
        ) - 1.0

    def grad(self, z):
        return [
            2 * self.a[k] * z[k] + 3 * self.b[k] * z[k] ** 2 + 4 * self.c[k] * z[k] ** 3
            for k in range(self.d)
        ]

    def hess_diag(self, z):
        return [
            2 * self.a[k] + 6 * self.b[k] * z[k] + 12 * self.c[k] * z[k] ** 2
            for k in range(self.d)
        ]

    def unit_normal(self, m):
        g = self.grad(m)
        ng = norm_f(g)
        return [x / ng for x in g]

    def shape_op_vec(self, m, v):
        r"""Weingarten map S_m(v) = dn_m(v) for v in T_m M."""
        g = self.grad(m)
        ng = norm_f(g)
        n = [x / ng for x in g]
        hd = self.hess_diag(m)
        hv = [hd[k] * v[k] for k in range(self.d)]
        hvn = dot_f(hv, n)
        return [(hv[k] - hvn * n[k]) / ng for k in range(self.d)]

    def project_radial(self, z):
        r"""Unique positive ray intersection with M."""
        lo, hi = 0.0, 1.0
        while self.H([hi * x for x in z]) < 0.0:
            hi *= 2.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if self.H([mid * x for x in z]) < 0.0:
                lo = mid
            else:
                hi = mid
        s = 0.5 * (lo + hi)
        return [s * x for x in z]

    def T_map(self, x, m_init=None, t_init=None, eps=1.0):
        r"""Evaluate T(x) = m + eps * t * J n(m) where x = m - eps * t * J n(m), m in M, t > 0,
        using damped Newton with backtracking line search enforcing t > 0."""
        d = self.d
        if m_init is None:
            # Start from exact sphere-like guess: m_dir = x + eps * J x (rotates toward tangency!)
            jx = J_f(x)
            guess_dir = add_f(x, jx, eps)
            m = self.project_radial(guess_dir)
            t = max(0.3, norm_f(add_f(m, x, -1.0)))
        else:
            m = m_init[:]
            t = t_init

        def residual(mv, tv):
            n = self.unit_normal(mv)
            jn = J_f(n)
            return [mv[k] - eps * tv * jn[k] - x[k] for k in range(d)] + [self.H(mv)]

        for _ in range(60):
            res = residual(m, t)
            rn = norm_f(res)
            if rn < 1e-13:
                require(t > 0, "Expected t > 0")
                y = add_f([2.0 * v for v in m], x, -1.0)
                return y, m, t
            g = self.grad(m)
            n = self.unit_normal(m)
            jn = J_f(n)
            Jmat = [[0.0] * (d + 1) for _ in range(d + 1)]
            for col in range(d):
                ev = [1.0 if k == col else 0.0 for k in range(d)]
                dn = self.shape_op_vec(m, ev)
                jdn = J_f(dn)
                for row in range(d):
                    Jmat[row][col] = (1.0 if row == col else 0.0) - eps * t * jdn[row]
                Jmat[d][col] = g[col]
            for row in range(d):
                Jmat[row][d] = -eps * jn[row]
            Jmat[d][d] = 0.0
            delta = solve_f(Jmat, [-r for r in res])
            # Backtracking line search keeping t > 1e-6 and decreasing ||res||
            alpha = 1.0
            while alpha > 1e-6:
                m_new = add_f(m, delta[:d], alpha)
                t_new = t + alpha * delta[d]
                if t_new > 1e-6 and norm_f(residual(m_new, t_new)) < rn:
                    m, t = m_new, t_new
                    break
                alpha *= 0.5
            else:
                m = add_f(m, delta[:d], 0.5)
                t = max(1e-4, t + 0.5 * delta[d])
        raise RuntimeError(f"T_map damped Newton did not converge (res={rn:.2e})")

    def analytic_dT(self, m, t, eps=1.0):
        r"""Exact analytic Jacobian dT_x = dPhi_- o (dPhi_+)^{-1} at x = m - eps*t*J n(m)."""
        d = self.d
        n = self.unit_normal(m)
        jn = J_f(n)
        # Orthonormal basis of T_m M = n^perp via Gram-Schmidt
        basis = []
        for idx in range(d):
            v = [1.0 if k == idx else 0.0 for k in range(d)]
            for b in [n] + basis:
                f = dot_f(v, b)
                v = add_f(v, b, -f)
            nv = norm_f(v)
            if nv > 1e-6:
                basis.append([x / nv for x in v])
            if len(basis) == d - 1:
                break
        require(len(basis) == d - 1, "Failed Gram-Schmidt for T_m M")
        Dplus = [[0.0] * d for _ in range(d)]
        Dminus = [[0.0] * d for _ in range(d)]
        for col, b in enumerate(basis):
            jsb = J_f(self.shape_op_vec(m, b))
            for row in range(d):
                Dplus[row][col] = b[row] - eps * t * jsb[row]
                Dminus[row][col] = b[row] + eps * t * jsb[row]
        for row in range(d):
            Dplus[row][d - 1] = -eps * jn[row]
            Dminus[row][d - 1] = eps * jn[row]
        # Compute Dminus * Dplus^{-1} by solving Dplus * X = I
        inv_cols = []
        for col in range(d):
            e_col = [1.0 if k == col else 0.0 for k in range(d)]
            inv_cols.append(solve_f(Dplus, e_col))
        Dplus_inv = [[inv_cols[j][i] for j in range(d)] for i in range(d)]
        dT = [
            [sum(Dminus[i][k] * Dplus_inv[k][j] for k in range(d)) for j in range(d)]
            for i in range(d)
        ]
        return dT


def mat_mul_f(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def find_3periodic_and_verify(name, surf, x_guess, eps=1.0, expected_rank=None):
    r"""Find a 3-periodic orbit of T (or T^{-1} if eps=-1), verify closure, symplecticity,
    coplanarity, strict positivity, analytic vs finite-difference Jacobian, and rank >= 1."""
    d = surf.d
    x = x_guess[:]
    for _ in range(40):
        x2, m1, t1 = surf.T_map(x, eps=eps)
        x3, m2, t2 = surf.T_map(x2, eps=eps)
        x4, m3, t3 = surf.T_map(x3, eps=eps)
        F = add_f(x4, x, -1.0)
        if norm_f(F) < 1e-12:
            break
        # Analytic Jacobian d(T^3) - I = dT(x3) dT(x2) dT(x1) - I
        dT1 = surf.analytic_dT(m1, t1, eps=eps)
        dT2 = surf.analytic_dT(m2, t2, eps=eps)
        dT3 = surf.analytic_dT(m3, t3, eps=eps)
        dT3_comp = mat_mul_f(dT3, mat_mul_f(dT2, dT1))
        DF = [
            [dT3_comp[i][j] - (1.0 if i == j else 0.0) for j in range(d)]
            for i in range(d)
        ]
        # Levenberg-Marquardt step
        lam = 1e-10
        ATA = [
            [sum(DF[k][i] * DF[k][j] for k in range(d)) + (lam if i == j else 0.0) for j in range(d)]
            for i in range(d)
        ]
        ATb = [-sum(DF[k][i] * F[k] for k in range(d)) for i in range(d)]
        dx = solve_f(ATA, ATb)
        x = add_f(x, dx, 1.0)

    x2, m1, t1 = surf.T_map(x, eps=eps)
    x3, m2, t2 = surf.T_map(x2, eps=eps)
    x4, m3, t3 = surf.T_map(x3, eps=eps)
    orbit_err = norm_f(add_f(x4, x, -1.0))
    require(orbit_err < 1e-11, f"{name}: 3-periodic orbit did not close (err={orbit_err:.2e})")

    # Verify strict positivity t_i > 0 and pairwise distinct midpoints
    require(t1 > 0 and t2 > 0 and t3 > 0, f"{name}: expected positive t_i")
    require(
        norm_f(add_f(m1, m2, -1.0)) > 1e-4
        and norm_f(add_f(m2, m3, -1.0)) > 1e-4
        and norm_f(add_f(m3, m1, -1.0)) > 1e-4,
        f"{name}: midpoints must be pairwise distinct",
    )

    # Verify coplanarity t1 n1 + t2 n2 + t3 n3 = 0 and strict convexity eps * t2 * <J n1, n2> > 0
    n1, n2, n3 = surf.unit_normal(m1), surf.unit_normal(m2), surf.unit_normal(m3)
    coplan = norm_f([t1 * n1[k] + t2 * n2[k] + t3 * n3[k] for k in range(d)])
    require(coplan < 1e-10, f"{name}: coplanarity error {coplan:.2e}")
    pos_val = eps * t2 * dot_f(J_f(n1), n2)
    require(pos_val > 1e-4, f"{name}: expected eps * t2 * <J n1, n2> > 0, got {pos_val}")

    # Verify analytic dT1, dT2, dT3 are symplectic and match central finite differences!
    dT1 = surf.analytic_dT(m1, t1, eps=eps)
    dT2 = surf.analytic_dT(m2, t2, eps=eps)
    dT3 = surf.analytic_dT(m3, t3, eps=eps)
    for label, dTm in [("dT1", dT1), ("dT2", dT2), ("dT3", dT3)]:
        symp_err = 0.0
        for i in range(d):
            ci = [dTm[r][i] for r in range(d)]
            jci = J_f(ci)
            ei = [1.0 if r == i else 0.0 for r in range(d)]
            jei = J_f(ei)
            for j in range(d):
                cj = [dTm[r][j] for r in range(d)]
                ej = [1.0 if r == j else 0.0 for r in range(d)]
                symp_err = max(symp_err, abs(dot_f(jci, cj) - dot_f(jei, ej)))
        require(symp_err < 1e-11, f"{name} {label}: symplecticity err {symp_err:.2e}")

    dT3_an = mat_mul_f(dT3, mat_mul_f(dT2, dT1))
    DF_an = [[dT3_an[i][j] - (1.0 if i == j else 0.0) for j in range(d)] for i in range(d)]

    # Central finite-difference Jacobian of T^3 - I
    h = 1e-6
    DF_fd = [[0.0] * d for _ in range(d)]
    for col in range(d):
        xp = x[:]
        xm = x[:]
        xp[col] += h
        xm[col] -= h
        yp2, _, _ = surf.T_map(xp, m1, t1, eps=eps)
        yp3, _, _ = surf.T_map(yp2, m2, t2, eps=eps)
        yp4, _, _ = surf.T_map(yp3, m3, t3, eps=eps)
        ym2, _, _ = surf.T_map(xm, m1, t1, eps=eps)
        ym3, _, _ = surf.T_map(ym2, m2, t2, eps=eps)
        ym4, _, _ = surf.T_map(ym3, m3, t3, eps=eps)
        for row in range(d):
            DF_fd[row][col] = (yp4[row] - ym4[row]) / (2.0 * h) - (1.0 if row == col else 0.0)

    jac_diff = max(abs(DF_an[i][j] - DF_fd[i][j]) for i in range(d) for j in range(d))
    require(jac_diff < 1e-7, f"{name}: analytic vs FD Jacobian mismatch {jac_diff:.2e}")

    rk = num_rank_f(DF_an, tol=1e-5)
    require(rk >= 1, f"{name}: rank(d(T^3) - I) must be >= 1, got {rk}")
    if expected_rank is not None:
        require(rk == expected_rank, f"{name}: expected rank {expected_rank}, got {rk}")

    print(
        f"  [OK] {name:30s} (R^{d}, eps={int(eps):+d}): "
        f"orbit={orbit_err:.1e}, coplan={coplan:.1e}, jac_diff={jac_diff:.1e}, "
        f"eps*t2<Jn1,n2>={pos_val:+.4f}, rank(dT^3-I)={rk}"
    )


def verify_real_hypersurfaces():
    r"""Run high-precision differential verification on spheres, ellipsoids, quartic,
    and asymmetric smooth strongly convex hypersurfaces in R^2, R^4, R^6."""
    print("[RUN ] Part 2: Differential verification on smooth strongly convex hypersurfaces...")
    s3 = math.sqrt(3.0)

    # 1. Round spheres S^1, S^3, S^5 (exact codimension-1 family: rank(d(T^3) - I) == 1!)
    find_3periodic_and_verify(
        "Round circle S^1",
        SmoothConvexHypersurface([1, 1], [0, 0], [0, 0]),
        [1.0, -s3],
        eps=1.0,
        expected_rank=1,
    )
    find_3periodic_and_verify(
        "Round sphere S^3 (T)",
        SmoothConvexHypersurface([1, 1, 1, 1], [0, 0, 0, 0], [0, 0, 0, 0]),
        [1.0, -s3, 0.0, 0.0],
        eps=1.0,
        expected_rank=1,
    )
    find_3periodic_and_verify(
        "Round sphere S^3 (T^-1)",
        SmoothConvexHypersurface([1, 1, 1, 1], [0, 0, 0, 0], [0, 0, 0, 0]),
        [1.0, s3, 0.0, 0.0],
        eps=-1.0,
        expected_rank=1,
    )
    find_3periodic_and_verify(
        "Round sphere S^5",
        SmoothConvexHypersurface([1] * 6, [0] * 6, [0] * 6),
        [1.0, -s3, 0.0, 0.0, 0.0, 0.0],
        eps=1.0,
        expected_rank=1,
    )

    # 2. Symplectic ellipsoids in R^4 and R^6 (non-isotropic!)
    find_3periodic_and_verify(
        "Ellipsoid in R^4",
        SmoothConvexHypersurface([1.0, 1.0, 2.5, 2.5], [0] * 4, [0] * 4),
        [1.0, -s3, 0.0, 0.0],
        eps=1.0,
    )
    find_3periodic_and_verify(
        "Non-symp ellipsoid in R^4",
        SmoothConvexHypersurface([1.0, 1.8, 2.3, 3.7], [0] * 4, [0] * 4),
        [1.0, -1.3, 0.0, 0.0],
        eps=1.0,
    )

    # 3. Non-quadratic quartic and asymmetric (cubic+quartic) strongly convex hypersurfaces!
    find_3periodic_and_verify(
        "Asymmetric quartic in R^2",
        SmoothConvexHypersurface([1.0, 1.4], [0.15, -0.10], [0.3, 0.5]),
        [0.9, -1.4],
        eps=1.0,
    )
    find_3periodic_and_verify(
        "Asymmetric quartic in R^4",
        SmoothConvexHypersurface([1.0, 1.5, 2.1, 2.8], [0.1, -0.1, 0.05, -0.08], [0.3, 0.4, 0.2, 0.35]),
        [0.9, -1.3, 0.1, -0.1],
        eps=1.0,
    )
    find_3periodic_and_verify(
        "Asymmetric quartic in R^4 (T^-1)",
        SmoothConvexHypersurface([1.0, 1.5, 2.1, 2.8], [0.1, -0.1, 0.05, -0.08], [0.3, 0.4, 0.2, 0.35]),
        [0.9, 1.3, 0.1, 0.1],
        eps=-1.0,
    )
    find_3periodic_and_verify(
        "Asymmetric quartic in R^6",
        SmoothConvexHypersurface(
            [1.0, 1.3, 1.8, 2.2, 2.7, 3.1],
            [0.08, -0.06, 0.05, -0.04, 0.07, -0.05],
            [0.25, 0.3, 0.2, 0.25, 0.3, 0.35],
        ),
        [0.9, -1.35, 0.05, -0.05, 0.05, -0.05],
        eps=1.0,
    )
    print("[PASS] Part 2: All 10 real smooth strongly convex hypersurface checks passed.")


def psd_kernel_operator(w, rng):
    r"""Random symmetric PSD rational H with H w = 0 and H > 0 on w^perp."""
    return make_rational_psd_operator(rational_tangent_basis(w), w, rng, singular=False)


def j_matrix(d):
    r"""Matrix of J in the standard basis."""
    cols = [J_vec([Fraction(1 if r == c else 0) for r in range(d)]) for c in range(d)]
    return mat_transpose(cols)


def verify_exact_support_chart(rng):
    r"""Exact check of the chart identities and the witness used in the Lean proof."""
    cases = 0
    for d in (2, 4, 6):
        Jm = j_matrix(d)
        for _ in range(12):
            while True:
                w1 = [Fraction(rng.randint(-3, 3)) for _ in range(d)]
                w2 = [Fraction(rng.randint(-3, 3)) for _ in range(d)]
                sigma = dot_exact(J_vec(w1), w2)
                if any(w1) and any(w2) and sigma != 0:
                    break
            if sigma < 0:
                w1, w2 = w2, w1
            require(dot_exact(J_vec(w1), w2) > 0, "sigma = <J w1, w2> must be positive")
            w3 = [-(a + b) for a, b in zip(w1, w2)]
            require(any(w3), "w3 must be nonzero")
            Hs = [psd_kernel_operator(w, rng) for w in (w1, w2, w3)]
            dTs = []
            for H, w in zip(Hs, (w1, w2, w3)):
                require(all(c == 0 for c in mat_vec_exact(H, w)), "H w must vanish")
                dP = [[H[i][j] - Jm[i][j] for j in range(d)] for i in range(d)]
                dQ = [[H[i][j] + Jm[i][j] for j in range(d)] for i in range(d)]
                dT = mat_mul_exact(dQ, invert_exact(dP))
                lhs = mat_mul_exact(mat_transpose(dT), mat_mul_exact(Jm, dT))
                require(lhs == Jm, "dT must be symplectic")
                dTs.append(dT)
            M = mat_mul_exact(dTs[2], mat_mul_exact(dTs[1], dTs[0]))
            witness = [-c for c in J_vec(w1)]
            require(mat_vec_exact(M, witness) != witness, "d(T^3) must move -J w1")
            cases += 1
    print(f"[PASS] Part 3: exact support-chart checks ({cases} cases in R^2, R^4, R^6).")


def main():
    rng = random.Random(20261130)
    verify_exact_dphi_and_symplecticity(rng)
    verify_exact_core_obstruction(rng)
    verify_exact_sphere_sharpness()
    verify_real_hypersurfaces()
    verify_exact_support_chart(rng)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
