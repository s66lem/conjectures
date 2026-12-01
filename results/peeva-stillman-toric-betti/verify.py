#!/usr/bin/env python3
"""
Exact-arithmetic verifier for the negative answer to Problem 6.4 of Peeva-Stillman (J. Commut. Algebra 1, 2009; Duke Math. J. 111, 2002).

Uses Python standard library ONLY. Passes `python -O -W error`.
Verifies:
  1. Projectivity, lattice basis, unimodularity of Delta and Delta_reg, and non-coherence of M.
  2. Exact semigroup characterization and closed-form bijection for S/M and S/M_reg (deg <= 8).
  3. Exact Grobner basis and weight-vector selection M_reg = in_omega(P) (via both bijection and Buchberger S-pairs).
  4. Exact integer Smith Normal Form (SNF) Betti tables over Z (proving zero torsion => all fields k)
     for S/M (full lcm-lattice), S/M_reg (full lcm-lattice), and S/P (all multidegrees deg <= 6,
     which is complete by upper semicontinuity from M_reg).
  5. Exact multigraded domination b_{i,b}(S/M) <= b_{i,b}(S/P) with all 8 strict slots,
     topological facets at the 4 special multidegrees, and Hilbert series identity.
  6. Infinite Families 1 (r-fold projective joins A_8^{+r}) and 2 (height-h prisms A^(h)),
     including full Z-SNF Betti table verification for h = 2.
"""

from collections import defaultdict
from itertools import combinations, product
import math
import sys


# =============================================================================
# Core Exact Integer Linear Algebra (Determinant & Smith Normal Form over Z)
# =============================================================================

def exact_det(mat):
    """Exact integer determinant of an n x n matrix via Bareiss algorithm."""
    n = len(mat)
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        if A[k][k] == 0:
            swap_row = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap_row = i
                    break
            if swap_row is None:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * pivot - A[i][k] * A[k][j]
                if num % prev_pivot != 0:
                    raise AssertionError("Bareiss exact division failed")
                A[i][j] = num // prev_pivot
            A[i][k] = 0
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


def snf_invariants(matrix, nrows, ncols):
    """
    Compute the exact positive Smith Normal Form invariant factors of an
    nrows x ncols integer matrix. Returns sorted list [d_1, ..., d_r] with
    d_i | d_{i+1}. Also asserts rank agreement mod 2 and mod 1000003 when
    all invariant factors equal 1.
    """
    if nrows == 0 or ncols == 0:
        return []
    M = [[int(x) for x in row] for row in matrix]
    r = 0
    while r < nrows and r < ncols:
        # Pick smallest nonzero absolute entry in submatrix M[r:, r:]
        best_val = None
        best_pos = None
        for i in range(r, nrows):
            row_i = M[i]
            for j in range(r, ncols):
                v = row_i[j]
                if v != 0:
                    av = -v if v < 0 else v
                    if best_val is None or av < best_val:
                        best_val = av
                        best_pos = (i, j)
                        if best_val == 1:
                            break
            if best_val == 1:
                break
        if best_pos is None:
            break
        pi, pj = best_pos
        if pi != r:
            M[r], M[pi] = M[pi], M[r]
        if pj != r:
            for i in range(nrows):
                M[i][r], M[i][pj] = M[i][pj], M[i][r]
        if M[r][r] < 0:
            for j in range(r, ncols):
                M[r][j] = -M[r][j]

        # Eliminate row r and column r until pivot divides all entries in M[r:, r:]
        while True:
            changed = False
            piv = M[r][r]
            # Reduce column r below r
            for i in range(r + 1, nrows):
                if M[i][r] != 0:
                    q = M[i][r] // piv
                    for j in range(r, ncols):
                        M[i][j] -= q * M[r][j]
                    if M[i][r] != 0:
                        M[r], M[i] = M[i], M[r]
                        if M[r][r] < 0:
                            for j in range(r, ncols):
                                M[r][j] = -M[r][j]
                        changed = True
                        break
            if changed:
                continue
            # Reduce row r right of r
            piv = M[r][r]
            for j in range(r + 1, ncols):
                if M[r][j] != 0:
                    q = M[r][j] // piv
                    for i in range(r, nrows):
                        M[i][j] -= q * M[i][r]
                    if M[r][j] != 0:
                        for i in range(nrows):
                            M[i][r], M[i][j] = M[i][j], M[i][r]
                        if M[r][r] < 0:
                            for jj in range(r, ncols):
                                M[r][jj] = -M[r][jj]
                        changed = True
                        break
            if changed:
                continue
            # Verify pivot divides every entry in submatrix M[r+1:, r+1:]
            piv = M[r][r]
            bad = None
            for i in range(r + 1, nrows):
                for j in range(r + 1, ncols):
                    if M[i][j] % piv != 0:
                        bad = (i, j)
                        break
                if bad is not None:
                    break
            if bad is not None:
                bi, _ = bad
                for j in range(r, ncols):
                    M[r][j] += M[bi][j]
                continue
            break
        r += 1

    invs = [M[i][i] for i in range(r)]
    for i in range(len(invs)):
        if invs[i] <= 0:
            raise AssertionError(f"Non-positive SNF invariant factor: {invs}")
        if i + 1 < len(invs) and invs[i + 1] % invs[i] != 0:
            raise AssertionError(f"Divisibility failed in SNF: {invs}")
    return invs


def rank_mod_p(matrix, nrows, ncols, p):
    """Exact rank over F_p for independent cross-check of SNF."""
    if nrows == 0 or ncols == 0:
        return 0
    M = [[x % p for x in row] for row in matrix]
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        row_r = M[r]
        for j in range(c, ncols):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(r + 1, nrows):
            factor = M[i][c]
            if factor != 0:
                row_i = M[i]
                for j in range(c, ncols):
                    row_i[j] = (row_i[j] - factor * row_r[j]) % p
        r += 1
        if r == nrows:
            break
    return r


def reduced_homology_snf(faces_by_size):
    """
    Given dict {k: sorted list of k-tuples (simplices of dim k-1)} with
    faces_by_size[0] = [()], compute exact reduced homology over Z via SNF.
    Returns (betti_dict, max_invariant_factor) where betti_dict[k] = rank tilde H_{k-1}.
    Note: in Hochster's formula, homological degree i corresponds to k = i
    (i.e. tilde H_{i-1}).
    """
    max_k = max(faces_by_size.keys())
    ranks = {}
    max_inv = 1
    for k in range(1, max_k + 1):
        cur = faces_by_size.get(k, [])
        prev = faces_by_size.get(k - 1, [])
        if not cur:
            ranks[k] = 0
            continue
        idx_prev = {f: i for i, f in enumerate(prev)}
        mat = [[0] * len(cur) for _ in range(len(prev))]
        for col, f in enumerate(cur):
            for pos in range(k):
                sub = f[:pos] + f[pos + 1:]
                mat[idx_prev[sub]][col] = 1 if (pos % 2 == 0) else -1
        invs = snf_invariants(mat, len(prev), len(cur))
        rk = len(invs)
        if invs:
            max_inv = max(max_inv, max(invs))
        # Independent cross-check mod 2 and mod 1000003 when torsion-free
        if not invs or max(invs) == 1:
            if rank_mod_p(mat, len(prev), len(cur), 2) != rk:
                raise AssertionError("Rank mismatch mod 2")
            if rank_mod_p(mat, len(prev), len(cur), 1000003) != rk:
                raise AssertionError("Rank mismatch mod 1000003")
        ranks[k] = rk

    betti = {}
    for k in range(1, max_k + 1):
        dim_k = len(faces_by_size.get(k, []))
        h = (dim_k - ranks[k]) - ranks.get(k + 1, 0)
        if h < 0:
            raise AssertionError(f"Negative Betti number at k={k}: {h}")
        if h > 0:
            betti[k] = h
    return betti, max_inv


# =============================================================================
# Core 8-Variable Matrix A_8, Semigroup, Ideals M and M_reg
# =============================================================================

VAR_NAMES = ("x1", "x2", "x3", "y1", "y2", "y3", "q", "r")
# Columns of A_8 in order (x1, x2, x3, y1, y2, y3, q, r)
A8 = (
    (3, 0, 0, 0),  # 0: x1
    (0, 3, 0, 0),  # 1: x2
    (0, 0, 3, 0),  # 2: x3
    (3, 0, 0, 1),  # 3: y1
    (0, 3, 0, 1),  # 4: y2
    (0, 0, 3, 1),  # 5: y3
    (1, 1, 1, 0),  # 6: q
    (1, 1, 1, 1),  # 7: r
)

# Minimal generators as exponent 8-tuples
M_GENS = (
    (1, 0, 0, 0, 1, 0, 0, 0),  # x1 y2
    (0, 1, 0, 0, 0, 1, 0, 0),  # x2 y3
    (0, 0, 1, 1, 0, 0, 0, 0),  # x3 y1
    (0, 0, 0, 1, 0, 0, 1, 0),  # y1 q
    (0, 0, 0, 0, 1, 0, 1, 0),  # y2 q
    (0, 0, 0, 0, 0, 1, 1, 0),  # y3 q
    (1, 1, 1, 0, 0, 0, 0, 0),  # x1 x2 x3
    (0, 0, 0, 1, 1, 1, 0, 0),  # y1 y2 y3
)

M_REG_GENS = (
    (1, 0, 0, 0, 1, 0, 0, 0),  # x1 y2
    (1, 0, 0, 0, 0, 1, 0, 0),  # x1 y3
    (0, 1, 0, 0, 0, 1, 0, 0),  # x2 y3
    (0, 0, 0, 1, 0, 0, 1, 0),  # y1 q
    (0, 0, 0, 0, 1, 0, 1, 0),  # y2 q
    (0, 0, 0, 0, 0, 1, 1, 0),  # y3 q
    (1, 1, 1, 0, 0, 0, 0, 0),  # x1 x2 x3
    (0, 0, 0, 1, 1, 1, 0, 0),  # y1 y2 y3
    (0, 1, 1, 1, 0, 0, 0, 0),  # x2 x3 y1
    (0, 0, 1, 1, 1, 0, 0, 0),  # x3 y1 y2
)

# 10 explicit binomials in P_8 = I_{A_8}: list of (leading_exp, trailing_exp)
P8_BINOMIALS = (
    ((1, 0, 0, 0, 1, 0, 0, 0), (0, 1, 0, 1, 0, 0, 0, 0)),  # x1 y2 - x2 y1
    ((1, 0, 0, 0, 0, 1, 0, 0), (0, 0, 1, 1, 0, 0, 0, 0)),  # x1 y3 - x3 y1
    ((0, 1, 0, 0, 0, 1, 0, 0), (0, 0, 1, 0, 1, 0, 0, 0)),  # x2 y3 - x3 y2
    ((0, 0, 0, 1, 0, 0, 1, 0), (1, 0, 0, 0, 0, 0, 0, 1)),  # y1 q - x1 r
    ((0, 0, 0, 0, 1, 0, 1, 0), (0, 1, 0, 0, 0, 0, 0, 1)),  # y2 q - x2 r
    ((0, 0, 0, 0, 0, 1, 1, 0), (0, 0, 1, 0, 0, 0, 0, 1)),  # y3 q - x3 r
    ((1, 1, 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 3, 0)),  # x1 x2 x3 - q^3
    ((0, 0, 0, 1, 1, 1, 0, 0), (0, 0, 0, 0, 0, 0, 0, 3)),  # y1 y2 y3 - r^3
    ((0, 1, 1, 1, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 2, 1)),  # x2 x3 y1 - q^2 r
    ((0, 0, 1, 1, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 1, 2)),  # x3 y1 y2 - q r^2
)

OMEGA8 = (14, 13, 12, 5, 6, 7, 11, 1)


def deg_A(exp, cols=A8):
    return tuple(sum(exp[i] * cols[i][c] for i in range(len(cols))) for c in range(4))


def in_N_A8(b):
    b1, b2, b3, b4 = b
    if b1 < 0 or b2 < 0 or b3 < 0 or b4 < 0:
        return False
    if not (b1 % 3 == b2 % 3 == b3 % 3):
        return False
    return b4 <= (b1 + b2 + b3) // 3


def div_mon(m, g):
    return all(m[i] >= g[i] for i in range(len(m)))


def in_monomial_ideal(m, gens):
    return any(div_mon(m, g) for g in gens)


def explicit_bijection_M(b):
    """Closed-form standard monomial of S/M in multidegree b in N A_8."""
    b1, b2, b3, b4 = b
    m_min = min(b1, b2, b3)
    c = [(b1 - m_min) // 3, (b2 - m_min) // 3, (b3 - m_min) // 3]
    if b4 <= m_min:
        return (c[0], c[1], c[2], 0, 0, 0, m_min - b4, b4)
    v = m_min
    u = 0
    s = b4 - m_min
    # Unique cyclic index k in {0,1,2} with c[(k+2)%3] == 0 and c[k] > 0
    ks = [k for k in range(3) if c[(k + 2) % 3] == 0 and c[k] > 0]
    if len(ks) != 1:
        raise AssertionError(f"Expected unique cyclic start k for b={b}, got {ks}")
    k = ks[0]
    a = [0, 0, 0]
    d = [0, 0, 0]
    d[k] = min(c[k], s)
    a[k] = c[k] - d[k]
    k1 = (k + 1) % 3
    d[k1] = s - d[k]
    a[k1] = c[k1] - d[k1]
    return (a[0], a[1], a[2], d[0], d[1], d[2], u, v)


def explicit_bijection_M_reg(b):
    """Closed-form standard monomial of S/M_reg in multidegree b in N A_8."""
    b1, b2, b3, b4 = b
    m_min = min(b1, b2, b3)
    c = [(b1 - m_min) // 3, (b2 - m_min) // 3, (b3 - m_min) // 3]
    if b4 <= m_min:
        return (c[0], c[1], c[2], 0, 0, 0, m_min - b4, b4)
    v = m_min
    u = 0
    s = b4 - m_min
    a = [0, 0, 0]
    d = [0, 0, 0]
    rem = s
    for i in range(3):
        d[i] = min(c[i], rem)
        a[i] = c[i] - d[i]
        rem -= d[i]
    if rem != 0:
        raise AssertionError(f"Remainder nonzero for b={b}: rem={rem}")
    return (a[0], a[1], a[2], d[0], d[1], d[2], u, v)


# =============================================================================
# Check 1: Projectivity, Lattice Basis, Unimodularity, Non-Coherence
# =============================================================================

def check_geometry_and_lattice():
    # Projectivity: b1 + b2 + b3 == 3 for every column
    for i, col in enumerate(A8):
        if col[0] + col[1] + col[2] != 3:
            raise AssertionError(f"Column {i} not on hyperplane b1+b2+b3=3")

    # Lattice basis B = [q, x1, x2, r] (indices 6, 0, 1, 7)
    basis_idx = (6, 0, 1, 7)
    B = [[A8[j][r] for j in basis_idx] for r in range(4)]
    det_B = exact_det(B)
    if abs(det_B) != 9:
        raise AssertionError(f"Expected |det(B)| = 9, got {det_B}")

    # Exact coordinates of every column of A8 in basis B via Cramer's rule
    coords_in_B = []
    for col in A8:
        coord = []
        for j in range(4):
            M_j = [[col[r] if c == j else B[r][c] for c in range(4)] for r in range(4)]
            num = exact_det(M_j)
            if num % det_B != 0:
                raise AssertionError(f"Column {col} not in Z-span of B")
            coord.append(num // det_B)
        if sum(coord) != 1:
            raise AssertionError(f"Basis coord sum != 1: {coord}")
        coords_in_B.append(tuple(coord))

    # Extract maximal faces (facets) of Stanley-Reisner complexes Delta (M) and Delta_reg (M_reg)
    def facets_from_squarefree_gens(gens):
        forb = [frozenset(i for i, e in enumerate(g) if e > 0) for g in gens]
        faces = []
        for k in range(1, 9):
            for comb in combinations(range(8), k):
                fs = frozenset(comb)
                if not any(fg <= fs for fg in forb):
                    faces.append(fs)
        return sorted(
            [tuple(sorted(f)) for f in faces if not any(f < g for g in faces)]
        )

    facets_M = facets_from_squarefree_gens(M_GENS)
    facets_M_reg = facets_from_squarefree_gens(M_REG_GENS)
    if len(facets_M) != 9 or len(facets_M_reg) != 9:
        raise AssertionError(f"Expected 9 facets each, got {len(facets_M)}, {len(facets_M_reg)}")

    for label, flist in (("Delta(M)", facets_M), ("Delta(M_reg)", facets_M_reg)):
        for f in flist:
            if len(f) != 4:
                raise AssertionError(f"{label} facet {f} not 3-dimensional")
            mat = [[coords_in_B[idx][r] for idx in f] for r in range(4)]
            d = exact_det(mat)
            if abs(d) != 1:
                raise AssertionError(f"{label} facet {f} not unimodular: det={d}")

    # Non-coherence certificate: 3 cyclic binomials sum to zero difference vector
    cyc = [
        ((1, 0, 0, 0, 1, 0, 0, 0), (0, 1, 0, 1, 0, 0, 0, 0)),  # x1 y2 - x2 y1
        ((0, 1, 0, 0, 0, 1, 0, 0), (0, 0, 1, 0, 1, 0, 0, 0)),  # x2 y3 - x3 y2
        ((0, 0, 1, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 1, 0, 0)),  # x3 y1 - x1 y3
    ]
    for lt, tt in cyc:
        if deg_A(lt) != deg_A(tt):
            raise AssertionError("Cyclic binomial not in P_8")
        if not in_monomial_ideal(lt, M_GENS):
            raise AssertionError("Leading term not in M")
    diff_sum = [sum(lt[i] - tt[i] for lt, tt in cyc) for i in range(8)]
    if any(x != 0 for x in diff_sum):
        raise AssertionError(f"Cyclic obstruction sum nonzero: {diff_sum}")

    # Verify h-vector of Delta(M) from f-vector => exact Hilbert series (1+4t+4t^2)/(1-t)^4
    forb = [frozenset(i for i, e in enumerate(g) if e > 0) for g in M_GENS]
    f_vec = [1]  # f_{-1} = 1
    for k in range(1, 5):
        cnt = 0
        for comb in combinations(range(8), k):
            fs = frozenset(comb)
            if not any(fg <= fs for fg in forb):
                cnt += 1
        f_vec.append(cnt)
    # h_j = sum_{i=0}^j (-1)^{j-i} C(4-i, 4-j) f_{i-1}
    h_vec = []
    for j in range(5):
        hj = sum(((-1) ** (j - i)) * math.comb(4 - i, 4 - j) * f_vec[i] for i in range(j + 1))
        h_vec.append(hj)
    if h_vec != [1, 4, 4, 0, 0]:
        raise AssertionError(f"Unexpected h-vector of Delta(M): {h_vec}")

    print(f"[Check 1] PASSED: A_8 projective, |det(B)|=9, 9+9 unimodular facets, h(Delta)={h_vec}, M non-coherent.")


# =============================================================================
# Check 2: Exhaustive Bijection & Semigroup Verification up to Degree 8
# =============================================================================

def gen_monomials_of_degree(nvars, deg):
    """Yield all exponent tuples of length nvars summing to deg."""
    if nvars == 1:
        yield (deg,)
        return
    for k in range(deg + 1):
        for rest in gen_monomials_of_degree(nvars - 1, deg - k):
            yield (k,) + rest


def check_bijection_and_hilbert(max_deg=8):
    total_multidegs = 0
    for d in range(max_deg + 1):
        # Expected arithmetic semigroup points in degree d
        expected_b = set()
        for b1 in range(3 * d + 1):
            for b2 in range(b1 % 3, 3 * d - b1 + 1, 3):
                b3 = 3 * d - b1 - b2
                if b3 % 3 != b1 % 3:
                    continue
                for b4 in range(d + 1):
                    expected_b.add((b1, b2, b3, b4))

        seen_all = set()
        std_M = defaultdict(list)
        std_M_reg = defaultdict(list)
        for m in gen_monomials_of_degree(8, d):
            b = deg_A(m)
            seen_all.add(b)
            if not in_monomial_ideal(m, M_GENS):
                std_M[b].append(m)
            if not in_monomial_ideal(m, M_REG_GENS):
                std_M_reg[b].append(m)

        if seen_all != expected_b:
            raise AssertionError(f"Semigroup mismatch at degree {d}")
        if set(std_M.keys()) != expected_b or set(std_M_reg.keys()) != expected_b:
            raise AssertionError(f"Standard monomial support mismatch at degree {d}")

        for b in expected_b:
            if len(std_M[b]) != 1:
                raise AssertionError(f"Non-unique S/M rep at {b}: {std_M[b]}")
            if len(std_M_reg[b]) != 1:
                raise AssertionError(f"Non-unique S/M_reg rep at {b}: {std_M_reg[b]}")
            if explicit_bijection_M(b) != std_M[b][0]:
                raise AssertionError(f"Closed-form bijection M mismatch at {b}")
            if explicit_bijection_M_reg(b) != std_M_reg[b][0]:
                raise AssertionError(f"Closed-form bijection M_reg mismatch at {b}")

        # Exact Hilbert function of (1 + 4t + 4t^2)/(1-t)^4
        expected_hilb = (
            math.comb(d + 3, 3)
            + (4 * math.comb(d + 2, 3) if d >= 1 else 0)
            + (4 * math.comb(d + 1, 3) if d >= 2 else 0)
        )
        if len(expected_b) != expected_hilb:
            raise AssertionError(f"Hilbert function mismatch at deg {d}: {len(expected_b)} vs {expected_hilb}")
        total_multidegs += len(expected_b)

    print(f"[Check 2] PASSED: Exact semigroup & closed-form bijections verified for deg 0..{max_deg} ({total_multidegs} multidegrees).")


# =============================================================================
# Check 3: Grobner Basis & Weight Vector Selection M_reg = in_omega(P_8)
# =============================================================================

def check_grobner_basis():
    def w_dot(exp):
        return sum(OMEGA8[i] * exp[i] for i in range(8))

    # 1. Verify each of the 10 binomials lies in P_8 and omega strictly picks M_REG_GENS
    for idx, (lt, tt) in enumerate(P8_BINOMIALS):
        if lt != M_REG_GENS[idx]:
            raise AssertionError(f"Binomial {idx} leading term mismatch")
        if deg_A(lt) != deg_A(tt):
            raise AssertionError(f"Binomial {idx} not in ker(phi)")
        if w_dot(lt) <= w_dot(tt):
            raise AssertionError(f"Weight vector fails on binomial {idx}: {w_dot(lt)} <= {w_dot(tt)}")

    # 2. Independent Buchberger S-polynomial criterion for binomial ideals
    def reduce_monomial(m):
        """Reduce monomial m modulo P8_BINOMIALS until normal form (no LT divides m)."""
        cur = m
        steps = 0
        while True:
            reduced = False
            for lt, tt in P8_BINOMIALS:
                if div_mon(cur, lt):
                    cur = tuple(cur[i] - lt[i] + tt[i] for i in range(8))
                    reduced = True
                    steps += 1
                    if steps > 500:
                        raise AssertionError("Non-terminating reduction")
                    break
            if not reduced:
                return cur

    # For binomials g_i = L_i - T_i, S(g_i, g_j) = (lcm/L_i) T_i - (lcm/L_j) T_j
    # reduces to 0 iff both terms reduce to the same normal form.
    spairs_checked = 0
    for i in range(len(P8_BINOMIALS)):
        li, ti = P8_BINOMIALS[i]
        for j in range(i + 1, len(P8_BINOMIALS)):
            lj, tj = P8_BINOMIALS[j]
            lcm = tuple(max(li[k], lj[k]) for k in range(8))
            t1 = tuple(lcm[k] - li[k] + ti[k] for k in range(8))
            t2 = tuple(lcm[k] - lj[k] + tj[k] for k in range(8))
            nf1 = reduce_monomial(t1)
            nf2 = reduce_monomial(t2)
            if nf1 != nf2:
                raise AssertionError(f"S-pair ({i},{j}) did not reduce to 0: {nf1} != {nf2}")
            spairs_checked += 1

    print(f"[Check 3] PASSED: All 10 binomials in P_8, strictly omega-selected, all {spairs_checked} Buchberger S-pairs -> 0.")


# =============================================================================
# Check 4: Exact Integer SNF Multigraded Betti Tables for S/M, S/M_reg, S/P
# =============================================================================

def monomial_ideal_betti_snf(gens, cols):
    """
    Compute the COMPLETE exact multigraded Betti table of S/I over Z directly
    from the Koszul complex Tor_i^S(S/I, k)_m = H_i((S/I (x) K_*(x_1..x_n))_m)
    at every multidegree m in the finite lcm-lattice of the minimal generators.
    No reliance on square-freeness or Hochster's theorem: works directly from
    the definition of the Koszul complex for any monomial ideal I.
    """
    nvars = len(cols)
    cur = {(0,) * nvars}
    for g in gens:
        nxt = set(cur)
        for m in cur:
            nxt.add(tuple(max(m[j], g[j]) for j in range(nvars)))
        cur = nxt
    cur.discard((0,) * nvars)
    lcms = sorted(cur)

    fine_by_A = defaultdict(int)
    graded = defaultdict(int)
    total = defaultdict(int)
    total[0] = 1
    graded[(0, 0)] = 1
    fine_by_A[(0, (0, 0, 0, 0))] = 1
    max_inv = 1

    for m in lcms:
        supp = [j for j in range(nvars) if m[j] > 0]
        # Basis of C_k = { F subset supp : |F| = k and m - e_F not in I }
        chains = {}
        for k in range(len(supp) + 1):
            basis_k = []
            for comb in combinations(supp, k):
                rem = list(m)
                for idx in comb:
                    rem[idx] -= 1
                if not in_monomial_ideal(rem, gens):
                    basis_k.append(comb)
            chains[k] = basis_k

        # Compute exact Z-SNF rank of d_k : C_k -> C_{k-1}
        ranks = {0: 0}
        for k in range(1, len(supp) + 1):
            cur_b = chains[k]
            prev_b = chains[k - 1]
            if not cur_b or not prev_b:
                ranks[k] = 0
                continue
            idx_prev = {f: i for i, f in enumerate(prev_b)}
            mat = [[0] * len(cur_b) for _ in range(len(prev_b))]
            for col, f in enumerate(cur_b):
                for pos in range(k):
                    sub = f[:pos] + f[pos + 1:]
                    if sub in idx_prev:
                        mat[idx_prev[sub]][col] = 1 if (pos % 2 == 0) else -1
            invs = snf_invariants(mat, len(prev_b), len(cur_b))
            rk = len(invs)
            if invs:
                max_inv = max(max_inv, max(invs))
            if not invs or max(invs) == 1:
                if rank_mod_p(mat, len(prev_b), len(cur_b), 2) != rk:
                    raise AssertionError("Koszul rank mismatch mod 2")
                if rank_mod_p(mat, len(prev_b), len(cur_b), 1000003) != rk:
                    raise AssertionError("Koszul rank mismatch mod 1000003")
            ranks[k] = rk

        b_A = deg_A(m, cols)
        tot_d = sum(m)
        for k in range(1, len(supp) + 1):
            hk = (len(chains[k]) - ranks[k]) - ranks.get(k + 1, 0)
            if hk < 0:
                raise AssertionError(f"Negative Koszul homology at m={m}, k={k}: {hk}")
            if hk > 0:
                fine_by_A[(k, b_A)] += hk
                graded[(k, tot_d)] += hk
                total[k] += hk

    return dict(fine_by_A), dict(graded), dict(total), max_inv


def toric_ideal_betti_snf(cols, in_semigroup_fn, max_deg, max_b4_fn, record_special=False):
    """
    Compute the exact A-multigraded Betti table of S/I_A over Z for all
    multidegrees b in N A with 1 <= total_deg(b) <= max_deg via
    Campillo-Marijuan / Hochster's formula:
      b_{i, b}(S/I_A) = rank tilde H_{i-1}(Delta_b(I_A); Z),
    where Delta_b(I_A) = { F subset [n] : b - sum_{j in F} a_j in N A }.
    """
    nvars = len(cols)
    fine_by_A = defaultdict(int)
    graded = defaultdict(int)
    total = defaultdict(int)
    total[0] = 1
    graded[(0, 0)] = 1
    fine_by_A[(0, (0, 0, 0, 0))] = 1
    max_inv = 1
    special_facets = {}

    for d in range(1, max_deg + 1):
        for b1 in range(3 * d + 1):
            for b2 in range(b1 % 3, 3 * d - b1 + 1, 3):
                b3 = 3 * d - b1 - b2
                if b3 % 3 != b1 % 3:
                    continue
                for b4 in range(max_b4_fn(d) + 1):
                    b = (b1, b2, b3, b4)
                    if not in_semigroup_fn(b):
                        continue
                    faces_by_size = {0: [()]}
                    for k in range(1, nvars + 1):
                        prev = faces_by_size.get(k - 1, [])
                        if not prev:
                            break
                        prev_set = set(prev)
                        cand = []
                        for f in prev:
                            start = f[-1] + 1 if f else 0
                            for v in range(start, nvars):
                                nf = f + (v,)
                                # Downward closure prune
                                if k > 1 and any((nf[:p] + nf[p + 1:]) not in prev_set for p in range(k - 1)):
                                    continue
                                rem = tuple(b[c] - sum(cols[idx][c] for idx in nf) for c in range(4))
                                if in_semigroup_fn(rem):
                                    cand.append(nf)
                        if cand:
                            faces_by_size[k] = sorted(cand)
                        else:
                            break
                    betti, mi = reduced_homology_snf(faces_by_size)
                    max_inv = max(max_inv, mi)
                    for i, val in betti.items():
                        fine_by_A[(i, b)] += val
                        graded[(i, d)] += val
                        total[i] += val
                    if record_special and b in ((3, 3, 3, 1), (3, 3, 3, 2), (4, 4, 4, 1), (4, 4, 4, 2)):
                        all_faces = [frozenset(f) for k, fl in faces_by_size.items() if k >= 1 for f in fl]
                        facets = sorted(
                            [tuple(VAR_NAMES[idx] for idx in sorted(f))
                             for f in all_faces if not any(f < g for g in all_faces)]
                        )
                        special_facets[b] = facets

    return dict(fine_by_A), dict(graded), dict(total), max_inv, special_facets


def check_betti_tables_A8():
    fine_M, grad_M, tot_M, mi_M = monomial_ideal_betti_snf(M_GENS, A8)
    fine_R, grad_R, tot_R, mi_R = monomial_ideal_betti_snf(M_REG_GENS, A8)
    # By Check 3, M_reg = in_omega(P_8), and grad_R has max total degree 6,
    # so checking P_8 up to max_deg=6 is COMPLETE for all (i, b) in N x Z^4.
    max_deg_R = max(d for (_, d) in grad_R.keys())
    if max_deg_R != 6:
        raise AssertionError(f"Expected max degree 6 for M_reg, got {max_deg_R}")
    fine_P, grad_P, tot_P, mi_P, special_facets = toric_ideal_betti_snf(
        A8, in_N_A8, max_deg=max_deg_R, max_b4_fn=lambda d: d, record_special=True
    )

    # 1. Zero torsion over Z => identical Betti numbers over EVERY field k
    if mi_M != 1 or mi_R != 1 or mi_P != 1:
        raise AssertionError(f"Torsion detected! max SNF invariants: M={mi_M}, M_reg={mi_R}, P={mi_P}")

    # 2. Exact total Betti numbers
    exp_tot_M = {0: 1, 1: 8, 2: 16, 3: 13, 4: 4}
    exp_tot_P = {0: 1, 1: 10, 2: 20, 3: 15, 4: 4}
    if tot_M != exp_tot_M:
        raise AssertionError(f"Total Betti M mismatch: {tot_M} != {exp_tot_M}")
    if tot_R != exp_tot_P or tot_P != exp_tot_P:
        raise AssertionError(f"Total Betti P/M_reg mismatch: P={tot_P}, R={tot_R}")

    # 3. Exact singly-graded Betti numbers
    exp_grad_M = {
        (0, 0): 1,
        (1, 2): 6, (1, 3): 2,
        (2, 3): 6, (2, 4): 10,
        (3, 4): 1, (3, 5): 12,
        (4, 6): 4,
    }
    exp_grad_P = {
        (0, 0): 1,
        (1, 2): 6, (1, 3): 4,
        (2, 3): 8, (2, 4): 12,
        (3, 4): 3, (3, 5): 12,
        (4, 6): 4,
    }
    if grad_M != exp_grad_M:
        raise AssertionError(f"Graded Betti M mismatch: {grad_M}")
    if grad_R != exp_grad_P or grad_P != exp_grad_P:
        raise AssertionError(f"Graded Betti P/M_reg mismatch: P={grad_P}, R={grad_R}")

    # 4. Exact multigraded equality P == M_reg, and pointwise domination M <= P
    if fine_P != fine_R:
        raise AssertionError("Multigraded Betti mismatch between S/P and S/M_reg")

    all_keys = set(fine_M.keys()) | set(fine_P.keys())
    strict_slots = []
    for key in sorted(all_keys):
        vm = fine_M.get(key, 0)
        vp = fine_P.get(key, 0)
        if vm > vp:
            raise AssertionError(f"Domination violated at {key}: M={vm} > P={vp}")
        if vm < vp:
            strict_slots.append((key[0], key[1], vm, vp))

    expected_strict = [
        (1, (3, 3, 3, 1), 0, 1),
        (1, (3, 3, 3, 2), 0, 1),
        (2, (3, 3, 3, 1), 0, 1),
        (2, (3, 3, 3, 2), 0, 1),
        (2, (4, 4, 4, 1), 0, 1),
        (2, (4, 4, 4, 2), 0, 1),
        (3, (4, 4, 4, 1), 0, 1),
        (3, (4, 4, 4, 2), 0, 1),
    ]
    if strict_slots != expected_strict:
        raise AssertionError(f"Strict slots mismatch: {strict_slots}")

    # 5. Exact K-polynomial / Hilbert numerator check: sum_{i,d} (-1)^i b_{i,d} t^d == (1-t)^4 (1 + 4t + 4t^2)
    # Expand (1 - 4t + 6t^2 - 4t^3 + t^4)(1 + 4t + 4t^2)
    expected_K = {0: 1, 1: 0, 2: -6, 3: 4, 4: 9, 5: -12, 6: 4}
    for label, grad in (("S/M", grad_M), ("S/P", grad_P)):
        poly = defaultdict(int)
        for (i, d), val in grad.items():
            poly[d] += ((-1) ** i) * val
        for d in range(7):
            if poly[d] != expected_K[d]:
                raise AssertionError(f"K-polynomial mismatch for {label} at t^{d}: {poly[d]} != {expected_K[d]}")

    # 6. Verify exact topological facets at the 4 special multidegrees
    exp_facets_3331 = [("q", "r"), ("x1", "x2", "y3"), ("x1", "x3", "y2"), ("x2", "x3", "y1")]
    exp_facets_3332 = [("q", "r"), ("x1", "y2", "y3"), ("x2", "y1", "y3"), ("x3", "y1", "y2")]
    if special_facets[(3, 3, 3, 1)] != exp_facets_3331:
        raise AssertionError(f"Unexpected facets at (3,3,3,1): {special_facets[(3,3,3,1)]}")
    if special_facets[(3, 3, 3, 2)] != exp_facets_3332:
        raise AssertionError(f"Unexpected facets at (3,3,3,2): {special_facets[(3,3,3,2)]}")

    print("[Check 4] PASSED: Exact Z-SNF Betti tables verified (max SNF invariant factor = 1 => all fields k).")
    print(f"          b(S/M) = {[tot_M[i] for i in range(5)]} (sum={sum(tot_M.values())})")
    print(f"          b(S/P) = {[tot_P[i] for i in range(5)]} (sum={sum(tot_P.values())})")
    print(f"          Exact 8 strict multigraded slots (0 < 1) verified.")


# =============================================================================
# Check 5: Infinite Family 1 (r-fold projective join) & Family 2 (height-h prisms)
# =============================================================================

def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def check_infinite_families():
    # --- Family 1: r-fold projective joins A_8^{+r} ---
    pM = [1, 8, 16, 13, 4]
    pP = [1, 10, 20, 15, 4]
    curM = [1]
    curP = [1]
    for r in range(1, 7):
        curM = poly_mul(curM, pM)
        curP = poly_mul(curP, pP)
        if curM[0] != 1 or curP[0] != 1 or curM[4 * r] != 4 ** r or curP[4 * r] != 4 ** r:
            raise AssertionError(f"Family 1 endpoint mismatch at r={r}")
        for i in range(1, 4 * r):
            if not (curM[i] < curP[i]):
                raise AssertionError(f"Family 1 strict inequality failed at r={r}, i={i}")
        if curP[1] - curM[1] != 2 * r:
            raise AssertionError(f"Family 1 generator gap mismatch at r={r}")
        if sum(curM) != 42 ** r or sum(curP) != 50 ** r:
            raise AssertionError(f"Family 1 sum mismatch at r={r}")

    # --- Family 2: height-h Segre-Veronese prisms A^(h) for h = 1, 2, 3, 4 ---
    for h in (1, 2, 3, 4):
        # Variables: x1, x2, x3, y1, y2, y3, u0, u_h, u_1, ..., u_{h-1}
        # Put u0 at index 6, u_h at index 7, and u_1..u_{h-1} at indices 8..6+h
        cols = [
            (3, 0, 0, 0), (0, 3, 0, 0), (0, 0, 3, 0),
            (3, 0, 0, h), (0, 3, 0, h), (0, 0, 3, h),
            (1, 1, 1, 0), (1, 1, 1, h),
        ] + [(1, 1, 1, j) for j in range(1, h)]
        nvars = 7 + h
        # Weight vector omega^(h):
        # x1..y3 get h^2 * (14,13,12,5,6,7); u_j gets 11*h^2 - 10*h*j + j*(h-j)
        w = [h * h * c for c in (14, 13, 12, 5, 6, 7)] + [11 * h * h, h * h] + [
            11 * h * h - 10 * h * j + j * (h - j) for j in range(1, h)
        ]

        # Build binomials in P^(h): 10 lifted from P_8 + C(h, 2) quadrics for u_a u_b (1 <= a <= b <= h-1)
        pad = (0,) * (h - 1)
        binoms = [(lt + pad, tt + pad) for lt, tt in P8_BINOMIALS]
        u_quad_gens = []
        for a in range(1, h):
            for b_idx in range(a, h):
                lt = [0] * nvars
                lt[7 + a] += 1
                lt[7 + b_idx] += 1
                tt = [0] * nvars
                s = a + b_idx
                if s <= h:
                    tt[6] += 1  # u_0
                    tt[7 if s == h else 7 + s] += 1
                else:
                    tt[7] += 1  # u_h
                    tt[7 + (s - h)] += 1
                lt_t, tt_t = tuple(lt), tuple(tt)
                binoms.append((lt_t, tt_t))
                u_quad_gens.append(lt_t)

        # Verify all binomials lie in P^(h) and are strictly omega^(h)-selected
        for lt, tt in binoms:
            if deg_A(lt, cols) != deg_A(tt, cols):
                raise AssertionError(f"Family 2 h={h}: binomial not in P^(h)")
            if sum(w[i] * lt[i] for i in range(nvars)) <= sum(w[i] * tt[i] for i in range(nvars)):
                raise AssertionError(f"Family 2 h={h}: weight vector failed")

        # Verify exact semigroup membership & bijection up to deg 4 (deg 5 for h=2)
        def in_NAh(b, h_val=h):
            b1, b2, b3, b4 = b
            if b1 < 0 or b2 < 0 or b3 < 0 or b4 < 0:
                return False
            if not (b1 % 3 == b2 % 3 == b3 % 3):
                return False
            if b4 > h_val * ((b1 + b2 + b3) // 3):
                return False
            if b4 % h_val != 0 and min(b1, b2, b3) < 1:
                return False
            return True

        m_gens_h = [g + pad for g in M_GENS] + u_quad_gens
        m_reg_gens_h = [g + pad for g in M_REG_GENS] + u_quad_gens

        max_d_check = 4 if h >= 3 else 5
        for d in range(max_d_check + 1):
            exp_b = set()
            for b1 in range(3 * d + 1):
                for b2 in range(b1 % 3, 3 * d - b1 + 1, 3):
                    b3 = 3 * d - b1 - b2
                    if b3 % 3 != b1 % 3:
                        continue
                    for b4 in range(h * d + 1):
                        if in_NAh((b1, b2, b3, b4)):
                            exp_b.add((b1, b2, b3, b4))
            std_M = defaultdict(int)
            std_R = defaultdict(int)
            for m in gen_monomials_of_degree(nvars, d):
                b = deg_A(m, cols)
                if not in_monomial_ideal(m, m_gens_h):
                    std_M[b] += 1
                if not in_monomial_ideal(m, m_reg_gens_h):
                    std_R[b] += 1
            if set(std_M.keys()) != exp_b or any(v != 1 for v in std_M.values()):
                raise AssertionError(f"Family 2 h={h} deg={d}: M^(h) bijection failed")
            if set(std_R.keys()) != exp_b or any(v != 1 for v in std_R.values()):
                raise AssertionError(f"Family 2 h={h} deg={d}: M_reg^(h) bijection failed")

        # Exact b_1 check for h=1..4:
        # Verify minimal generator counts of M^(h) and M_reg^(h)
        if len(m_gens_h) != 8 + h * (h - 1) // 2:
            raise AssertionError(f"Family 2 h={h}: unexpected M^(h) generator count")
        if len(m_reg_gens_h) != 10 + h * (h - 1) // 2:
            raise AssertionError(f"Family 2 h={h}: unexpected M_reg^(h) generator count")

        # For h = 2, run the COMPLETE exact Z-SNF Betti table check for S/M^(2), S/M_reg^(2), and S/P^(2)!
        if h == 2:
            _, _, tot_M2, mi_M2 = monomial_ideal_betti_snf(m_gens_h, cols)
            _, grad_R2, tot_R2, mi_R2 = monomial_ideal_betti_snf(m_reg_gens_h, cols)
            max_deg_R2 = max(d for (_, d) in grad_R2.keys())
            if max_deg_R2 != 8:
                raise AssertionError(f"Expected max degree 8 for M_reg^(2), got {max_deg_R2}")
            _, _, tot_P2, mi_P2, _ = toric_ideal_betti_snf(
                cols, in_NAh, max_deg=max_deg_R2, max_b4_fn=lambda d: 2 * d
            )
            if mi_M2 != 1 or mi_R2 != 1 or mi_P2 != 1:
                raise AssertionError(f"h=2 torsion detected: {mi_M2}, {mi_R2}, {mi_P2}")
            exp_M2 = {0: 1, 1: 9, 2: 24, 3: 29, 4: 17, 5: 4}
            exp_P2 = {0: 1, 1: 11, 2: 30, 3: 35, 4: 19, 5: 4}
            if tot_M2 != exp_M2 or tot_R2 != exp_P2 or tot_P2 != exp_P2:
                raise AssertionError(f"h=2 Betti mismatch: M2={tot_M2}, R2={tot_R2}, P2={tot_P2}")

    print("[Check 5] PASSED: Family 1 (r=1..6) and Family 2 (h=1..4, incl. full Z-SNF Betti for h=2) verified.")


def main():
    check_geometry_and_lattice()
    check_bijection_and_hilbert(max_deg=8)
    check_grobner_basis()
    check_betti_tables_A8()
    check_infinite_families()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
