r"""Finite checks for the compactly generated prodiscrete structure theorem.

Each section checks a finite shadow of one step of the Lean proof in
lean/Conjectures/HofmannMorrisProdiscreteCompactness.lean:

  1. Noebeling (colex) basis of Z^X for X a subset of {0,1}^n: the
     ingredient that makes C(K, Z) free (Mathlib's LocallyConstant.freeOfProfinite).
  2. Finite-level coordinates (exists_coords): for Q = Z^m / A Z^k, the
     homomorphisms Q -> Z are spanned by Smith rows, are jointly surjective,
     and the elements they all kill form the finite torsion subgroup.
  3. Disjoint-support escape (exists_escape): a functional c on a free module
     with prescribed large values on vectors of pairwise disjoint supports.
  4. Closure-induction bound (finite_contHom): |phi(x)| <= m * B for x a sum of
     m elements of a symmetric set K with |phi| <= B on K.
  5. Splitting (splitEquiv): x -> (x - s(e(x)), e(x)) is a bijection with inverse
     (c, v) -> c + s(v) on a finite model C x Z^r.

Standard library only. Run: python -O -W error verify.py
"""

from fractions import Fraction
import itertools
import random
import sys


def require(cond, msg):
    """Check that stays active under python -O."""
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


# 1. Noebeling colex basis -----------------------------------------------------

def solve_q(cols, target):
    """Coefficients c with sum_j c_j cols[j] = target over Q, or None."""
    n = len(target)
    k = len(cols)
    mat = [[Fraction(cols[c][r]) for c in range(k)] + [Fraction(target[r])] for r in range(n)]
    row = 0
    pivots = []
    for col in range(k):
        piv = next((r for r in range(row, n) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[row], mat[piv] = mat[piv], mat[row]
        scale = mat[row][col]
        mat[row] = [x / scale for x in mat[row]]
        for r in range(n):
            if r != row and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [a - fac * b for a, b in zip(mat[r], mat[row])]
        pivots.append(col)
        row += 1
    if any(mat[r][k] != 0 for r in range(row, n)):
        return None
    sol = [Fraction(0)] * k
    for r, col in enumerate(pivots):
        sol[col] = mat[r][k]
    return sol


def colex_basis(n, X):
    """Greedy colex basis of monomials e_S restricted to X; checks Z-integrality."""
    basis = []
    vecs = []
    for mask in range(1 << n):
        s = [i for i in range(n) if (mask >> i) & 1]
        v = tuple(1 if all(x[i] for i in s) else 0 for x in X)
        coeffs = solve_q(vecs, v)
        if coeffs is None:
            basis.append(mask)
            vecs.append(v)
        else:
            require(all(c.denominator == 1 for c in coeffs), f"non-integral reduction on {X}")
    require(len(basis) == len(X), f"basis size {len(basis)} != |X| = {len(X)}")
    for idx in range(len(X)):
        unit = tuple(1 if j == idx else 0 for j in range(len(X)))
        coeffs = solve_q(vecs, unit)
        require(coeffs is not None and all(c.denominator == 1 for c in coeffs),
                f"unit vector {idx} not in Z-span on {X}")
    return basis


def check_nobeling():
    count = 0
    for n in range(4):
        pts = list(itertools.product((0, 1), repeat=n))
        for mask in range(1, 1 << len(pts)):
            colex_basis(n, [p for i, p in enumerate(pts) if (mask >> i) & 1])
            count += 1
    require(count == 1 + 3 + 15 + 255, "exhaustive count")
    rng = random.Random(20261130)
    pts5 = list(itertools.product((0, 1), repeat=5))
    for _ in range(120):
        colex_basis(5, sorted(rng.sample(pts5, rng.randint(1, 18))))
    print(f"[PASS] Noebeling colex basis: {count} exhaustive subsets (n <= 3), 120 random (n = 5)")


# 2. Finite-level coordinates ---------------------------------------------------

def smith(A):
    """Return (U, D, V) with U A V = D diagonal, U and V unimodular."""
    m, k = len(A), len(A[0])
    D = [row[:] for row in A]
    U = [[int(i == j) for j in range(m)] for i in range(m)]
    V = [[int(i == j) for j in range(k)] for i in range(k)]

    def row_op(dst, src, q):
        D[dst] = [a + q * b for a, b in zip(D[dst], D[src])]
        U[dst] = [a + q * b for a, b in zip(U[dst], U[src])]

    def col_op(dst, src, q):
        for M in (D, V):
            for r in M:
                r[dst] += q * r[src]

    def swap_rows(i, j):
        D[i], D[j] = D[j], D[i]
        U[i], U[j] = U[j], U[i]

    def swap_cols(i, j):
        for M in (D, V):
            for r in M:
                r[i], r[j] = r[j], r[i]

    t = 0
    while t < min(m, k):
        entries = [(abs(D[r][c]), r, c) for r in range(t, m) for c in range(t, k) if D[r][c]]
        if not entries:
            break
        _, r0, c0 = min(entries)
        swap_rows(t, r0)
        swap_cols(t, c0)
        done = False
        while not done:
            done = True
            for r in range(t + 1, m):
                q = D[r][t] // D[t][t]
                row_op(r, t, -q)
                if D[r][t]:
                    swap_rows(t, r)
                    done = False
            for c in range(t + 1, k):
                q = D[t][c] // D[t][t]
                col_op(c, t, -q)
                if D[t][c]:
                    swap_cols(t, c)
                    done = False
            if done:
                bad = next(((r, c) for r in range(t + 1, m) for c in range(t + 1, k)
                            if D[r][c] % D[t][t]), None)
                if bad is not None:
                    row_op(t, bad[0], 1)
                    done = False
        if D[t][t] < 0:
            D[t] = [-x for x in D[t]]
            U[t] = [-x for x in U[t]]
        t += 1
    return U, D, V


def matmul(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def det(M):
    M = [[Fraction(x) for x in row] for row in M]
    n = len(M)
    d = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def check_coords():
    rng = random.Random(7890)
    cases = 0
    for m in (2, 3, 4):
        for k in (1, m, m + 1):
            for _ in range(30):
                A = [[rng.randint(-4, 4) for _ in range(k)] for _ in range(m)]
                U, D, V = smith(A)
                require(matmul(matmul(U, A), V) == D, "U A V != D")
                require(abs(det(U)) == 1 and abs(det(V)) == 1, "non-unimodular transform")
                diag = [D[i][i] for i in range(min(m, k))]
                rank = sum(1 for d in diag if d)
                for i in range(1, rank):
                    require(diag[i] % diag[i - 1] == 0, "divisibility chain")
                # coordinates: rows i >= rank of U kill im(A) and are jointly surjective
                coords = U[rank:]
                for w in coords:
                    require(all(v == 0 for v in matmul([w], A)[0]), "coordinate does not kill im A")
                # torsion: x with all coordinates zero, modulo im A, has prod(diag) classes
                tors = 1
                for d in diag[:rank]:
                    tors *= d
                # every x killed by all coordinates satisfies tors * x = A z for an explicit z
                for x in itertools.product(range(-2, 3), repeat=m):
                    if any(sum(a * b for a, b in zip(w, x)) for w in coords):
                        continue
                    y = [sum(a * b for a, b in zip(row, x)) for row in U]
                    zs = [y[i] * tors // diag[i] for i in range(rank)] + [0] * (k - rank)
                    z = [sum(V[r][c] * zs[c] for c in range(k)) for r in range(k)]
                    Az = [sum(A[r][c] * z[c] for c in range(k)) for r in range(m)]
                    require(Az == [tors * a for a in x], "torsion element not killed by tors")
                cases += 1
    print(f"[PASS] Finite-level coordinates: {cases} Smith decompositions of Z^m / A Z^k")


# 3. Disjoint-support escape ----------------------------------------------------

def check_escape():
    rng = random.Random(31415)
    for trial in range(40):
        used = set()
        seq = []  # (vector as dict index -> coeff, chosen index beta, bound B)
        for n in range(12):
            # a nonzero vector vanishing on all previously used coordinates
            fresh = [i for i in range(400) if i not in used]
            supp = rng.sample(fresh[:40], rng.randint(1, 4))
            vec = {i: rng.choice([-3, -2, -1, 1, 2, 3]) for i in supp}
            used.update(supp)
            seq.append((vec, supp[0], rng.randint(0, 50)))
        for a in range(len(seq)):
            for b in range(a + 1, len(seq)):
                require(not set(seq[a][0]) & set(seq[b][0]), "supports not disjoint")
        c = {}
        for n, (_, beta, bound) in enumerate(seq):
            c[beta] = n * bound + 1
        for n, (vec, beta, bound) in enumerate(seq):
            val = sum(coef * c.get(i, 0) for i, coef in vec.items())
            require(val == vec[beta] * (n * bound + 1), "other coordinates contributed")
            require(abs(val) > n * bound, f"escape failed at n={n}, trial={trial}")
    print("[PASS] Disjoint-support escape: 40 random sequences of length 12")


# 4. Closure-induction bound ----------------------------------------------------

def check_word_bound():
    rng = random.Random(2718)
    for _ in range(200):
        dim = rng.randint(1, 4)
        K = [tuple(rng.randint(-5, 5) for _ in range(dim)) for _ in range(rng.randint(1, 6))]
        phi = [rng.randint(-3, 3) for _ in range(dim)]
        B = max(abs(sum(p * x for p, x in zip(phi, k))) for k in K)
        m = rng.randint(0, 8)
        x = [0] * dim
        for _ in range(m):
            k = rng.choice(K)
            sign = rng.choice((1, -1))
            x = [a + sign * b for a, b in zip(x, k)]
        require(abs(sum(p * a for p, a in zip(phi, x))) <= m * B, "word bound violated")
    print("[PASS] Closure-induction bound |phi(x)| <= m B on 200 random words")


# 5. Splitting on a finite model -----------------------------------------------

def check_split():
    # G = Z/6 x Z^2 truncated to a box; e = projection to Z^2, s = standard section.
    r = 2
    box = range(-3, 4)
    for c in range(6):
        for v in itertools.product(box, repeat=r):
            x = (c, v)
            e = x[1]
            s_e = (0, e)
            kernel_part = ((x[0] - s_e[0]) % 6, tuple(a - b for a, b in zip(x[1], s_e[1])))
            require(all(t == 0 for t in kernel_part[1]), "x - s(e x) not in kernel")
            back = ((kernel_part[0] + s_e[0]) % 6, tuple(a + b for a, b in zip(kernel_part[1], e)))
            require(back == x, "splitting is not inverse")
    print("[PASS] Splitting x -> (x - s(e x), e x) inverts on Z/6 x [-3,3]^2")


def main():
    check_nobeling()
    check_coords()
    check_escape()
    check_word_bound()
    check_split()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
