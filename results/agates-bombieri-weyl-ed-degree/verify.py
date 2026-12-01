r"""Standalone verifier (Python 3 stdlib only) for the Bombieri-Weyl Euclidean
distance degree of the secant variety X_d = sigma_2(v_d(P^1)) of the rational
normal curve in P^d.

Claims checked (d >= 4):
  EDdeg_BW(X_d) = (3 d^2 - 9 d + 2) / 2,
  gEDdeg(X_d)   = (9 d^2 - 39 d + 38) / 2,
  local length at each isotropic base point P_+, P_- equal to mu_d = 3 C(d-2, 2).

Run with:
  python -O -W error verify.py
"""

from __future__ import annotations

import cmath
import math
import random
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Exact rational linear algebra helpers (pure stdlib)
# ---------------------------------------------------------------------------

def frac_rank(mat: list[list[Fraction]]) -> int:
    if not mat:
        return 0
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        pv = A[rank][col]
        for j in range(col, n):
            A[rank][j] /= pv
        for r in range(m):
            if r != rank and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, n):
                    A[r][j] -= fac * A[rank][j]
        rank += 1
    return rank


def frac_nullspace_basis(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]
    piv_cols: list[int] = []
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        pv = A[rank][col]
        for j in range(col, n):
            A[rank][j] /= pv
        for r in range(m):
            if r != rank and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, n):
                    A[r][j] -= fac * A[rank][j]
        piv_cols.append(col)
        rank += 1
    piv_set = set(piv_cols)
    free_cols = [j for j in range(n) if j not in piv_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for r, pc in enumerate(piv_cols):
            vec[pc] = -A[r][fc]
        basis.append(vec)
    return basis


def mod_rank(mat: list[list[int]], p: int) -> int:
    if not mat:
        return 0
    m = len(mat)
    n = len(mat[0])
    A = [[x % p for x in row] for row in mat]
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][col], -1, p)
        for j in range(col, n):
            A[rank][j] = (A[rank][j] * inv) % p
        for r in range(m):
            if r != rank and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, n):
                    A[r][j] = (A[r][j] - fac * A[rank][j]) % p
        rank += 1
    return rank


# ---------------------------------------------------------------------------
# Check 1: Exact Bombieri-Weyl adjoint identity & isotropic pairing
# ---------------------------------------------------------------------------

def bw_inner_frac(f: list[Fraction], g: list[Fraction]) -> Fraction:
    d = len(f) - 1
    require(len(g) == d + 1, "degree mismatch in bw_inner_frac")
    return sum(f[k] * g[k] / Fraction(math.comb(d, k)) for k in range(d + 1))


def poly_mul_frac(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def diff_apply_frac(P: list[Fraction], f: list[Fraction]) -> list[Fraction]:
    """Compute P(d/dx, d/dy) applied to f(x, y) = sum_k f[k] x^{d-k} y^k."""
    m = len(P) - 1
    d = len(f) - 1
    require(m <= d, "operator degree exceeds form degree")
    out = [Fraction(0)] * (d - m + 1)
    for j, cj in enumerate(P):
        # cj * d^m / (dx^{m-j} dy^j)
        if cj == 0:
            continue
        for k, fk in enumerate(f):
            # x^{d-k} y^k -> needs d-k >= m-j and k >= j
            if d - k >= m - j and k >= j:
                coeff = (
                    math.perm(d - k, m - j)
                    * math.perm(k, j)
                )
                out[k - j] += cj * fk * coeff
    return out


def check_1_adjoint_and_isotropic() -> None:
    rng = random.Random(101)
    for d in [4, 5, 6, 7]:
        for m in [2, 4]:
            P = [Fraction(rng.randint(-5, 5)) for _ in range(m + 1)]
            R = [Fraction(rng.randint(-5, 5)) for _ in range(d - m + 1)]
            f = [Fraction(rng.randint(-5, 5)) for _ in range(d + 1)]
            lhs = bw_inner_frac(poly_mul_frac(P, R), f)
            rhs = Fraction(math.factorial(d - m), math.factorial(d)) * bw_inner_frac(
                R, diff_apply_frac(P, f)
            )
            require(lhs == rhs, f"Adjoint identity failed for d={d}, m={m}: {lhs} != {rhs}")

    # Verify isotropic coordinates u = x + i y, v = x - i y:
    # <u^{d-k} v^k, u^{d-j} v^j>_BW = (2^d / C(d, k)) * delta_{k+j, d}
    for d in [4, 5, 6]:
        # Expand u^{d-k} v^k in monomial basis x^{d-r} y^r over Z[i] (pairs of ints)
        basis_uv: list[list[complex]] = []
        for k in range(d + 1):
            poly = [1 + 0j]
            for _ in range(d - k):
                # multiply by (x + i y)
                nxt = [0j] * (len(poly) + 1)
                for idx, val in enumerate(poly):
                    nxt[idx] += val
                    nxt[idx + 1] += val * 1j
                poly = nxt
            for _ in range(k):
                # multiply by (x - i y)
                nxt = [0j] * (len(poly) + 1)
                for idx, val in enumerate(poly):
                    nxt[idx] += val
                    nxt[idx + 1] -= val * 1j
                poly = nxt
            basis_uv.append(poly)
        for k in range(d + 1):
            for j in range(d + 1):
                # Bilinear (NOT Hermitian!) Bombieri-Weyl pairing
                ip = sum(
                    basis_uv[k][r] * basis_uv[j][r] / math.comb(d, r)
                    for r in range(d + 1)
                )
                expected = (2**d) / math.comb(d, k) if (k + j == d) else 0.0
                require(
                    abs(ip - expected) < 1e-11,
                    f"Isotropic pairing mismatch d={d}, k={k}, j={j}: {ip} vs {expected}",
                )
    print("[PASS] Check 1: Exact Bombieri-Weyl adjoint identity & isotropic basis pairing (d=4..7)")


# ---------------------------------------------------------------------------
# Check 2: Exact smoothness & tangent space T_g(X_d) = ker(Q^2(d)) on both orbits
# ---------------------------------------------------------------------------

def cat2_matrix(g: list[Fraction]) -> list[list[Fraction]]:
    """3 x (d-1) second catalecticant matrix: rows = (dx^2, dx dy, dy^2)."""
    d = len(g) - 1
    ops = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    return [diff_apply_frac(op, g) for op in ops]


def det3_frac(M: list[list[Fraction]]) -> Fraction:
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def check_2_tangent_spaces() -> None:
    for d in range(4, 10):
        # Orbit 1: g = x^d + y^d, Q = x*y
        g1 = [Fraction(0)] * (d + 1)
        g1[0] = Fraction(1)
        g1[d] = Fraction(1)
        Q1 = [Fraction(0), Fraction(1), Fraction(0)]

        # Orbit 2: g = x^{d-1} y, Q = y^2
        g2 = [Fraction(0)] * (d + 1)
        g2[1] = Fraction(1)
        Q2 = [Fraction(0), Fraction(0), Fraction(1)]

        for label, g, Q in [("secant x^d+y^d", g1, Q1), ("tangential x^{d-1}y", g2, Q2)]:
            C = cat2_matrix(g)
            require(frac_rank(C) == 2, f"{label} d={d}: rank(Cat_2) != 2")
            # Verify Q is in left kernel of Cat_2(g), i.e., Q(d) g = 0
            Qg = diff_apply_frac(Q, g)
            require(all(x == 0 for x in Qg), f"{label} d={d}: Q(d)g != 0")

            # Compute exact Jacobian rows of 3x3 minors of Cat_2(g + eps * e_k)
            # at eps = 0: linear term of det(C_cols + eps * H_cols)
            cat_basis = [
                cat2_matrix([Fraction(1 if i == k else 0) for i in range(d + 1)])
                for k in range(d + 1)
            ]
            # Pick all triples of columns of Cat_2 (for d <= 9, at most C(8,3)=56 triples)
            jac_rows: list[list[Fraction]] = []
            ncols = d - 1
            for c0 in range(ncols):
                for c1 in range(c0 + 1, ncols):
                    for c2 in range(c1 + 1, ncols):
                        row = []
                        subC = [[C[r][c0], C[r][c1], C[r][c2]] for r in range(3)]
                        for k in range(d + 1):
                            subH = [
                                [cat_basis[k][r][c0], cat_basis[k][r][c1], cat_basis[k][r][c2]]
                                for r in range(3)
                            ]
                            # First-order derivative of det(subC + eps*subH) at eps=0:
                            # sum over replacing one row of subC by corresponding row of subH
                            deriv = Fraction(0)
                            for rr in range(3):
                                tmp = [subC[i][:] for i in range(3)]
                                tmp[rr] = subH[rr][:]
                                deriv += det3_frac(tmp)
                            row.append(deriv)
                        if any(x != 0 for x in row):
                            jac_rows.append(row)

            require(
                frac_rank(jac_rows) == d - 3,
                f"{label} d={d}: Jacobian rank = {frac_rank(jac_rows)} != {d-3}",
            )
            # Verify ker(Jacobian) == ker(Q^2(d))
            Qsq = poly_mul_frac(Q, Q)
            q2_mat = [
                [diff_apply_frac(Qsq, [Fraction(1 if i == k else 0) for i in range(d + 1)])[r]
                 for k in range(d + 1)]
                for r in range(d - 3)
            ]
            require(frac_rank(q2_mat) == d - 3, f"{label} d={d}: rank(Q^2(d)) != {d-3}")
            # Check every basis vector of ker(Q^2(d)) is annihilated by jac_rows
            ns = frac_nullspace_basis(q2_mat)
            require(len(ns) == 4, f"{label} d={d}: dim ker(Q^2(d)) != 4")
            for v in ns:
                for jr in jac_rows:
                    dot = sum(jr[k] * v[k] for k in range(d + 1))
                    require(dot == 0, f"{label} d={d}: ker(Q^2(d)) not in ker(Jac)")
    print("[PASS] Check 2: Smoothness & exact tangent space T_g(X_d) = ker(Q^2(d)) on both orbits (d=4..9)")


# ---------------------------------------------------------------------------
# Check 3: Exact Porteous / Polar degree formulas & Graded Hilbert series
# ---------------------------------------------------------------------------

def check_3_porteous_and_hilbert_series() -> None:
    for d in range(4, 26):
        # Polar degrees from conormal bundle P(E_d) x_{P^2} P^{d-4}:
        p0 = 0
        p1 = 4 * math.comb(d - 2, 2)
        p2 = 2 * (d - 3) * (d - 1)
        p3 = math.comb(d - 1, 2)
        gED_polar = p0 + p1 + p2 + p3
        # Porteous formula: [h^2] (1 - 3h)^{-(d-3)} (1 - h)^{-1}
        # = 1 + 3(d-3) + 9*C(d-2, 2)
        gED_porteous = 1 + 3 * (d - 3) + 9 * math.comb(d - 2, 2)
        gED_closed = (9 * d * d - 39 * d + 38) // 2
        require(
            gED_polar == gED_porteous == gED_closed,
            f"gED mismatch at d={d}: {gED_polar}, {gED_porteous}, {gED_closed}",
        )

        # Graded Hilbert series for d >= 5:
        # H_d(t) = (1 - t^{2d-6} - t^{2d-5} - t^{2d-4} + t^{3d-8} + t^{3d-7}) / ((1-t)(1-t^2))
        if d >= 5:
            degN = 3 * d - 7
            N = [0] * (degN + 1)
            N[0] += 1
            N[2 * d - 6] -= 1
            N[2 * d - 5] -= 1
            N[2 * d - 4] -= 1
            N[3 * d - 8] += 1
            N[3 * d - 7] += 1
            # Exact division by (1 - t)(1 - t^2) = 1 - t - t^2 + t^3
            # Divide N(t) sequentially by (1 - t), then (1 - t^2)
            # Division by (1 - t): prefix sums!
            Q1 = []
            acc = 0
            for coeff in N:
                acc += coeff
                Q1.append(acc)
            require(Q1[-1] == 0, f"N(1) != 0 at d={d}")
            Q1.pop()
            # Division by (1 - t^2): even/odd prefix sums!
            Q2 = [0] * len(Q1)
            for idx, val in enumerate(Q1):
                Q2[idx] = val + (Q2[idx - 2] if idx >= 2 else 0)
            require(Q2[-1] == 0 and Q2[-2] == 0, f"(1-t^2) does not divide Q1 at d={d}")
            H = Q2[:-2]
            require(all(c >= 0 for c in H), f"Negative Hilbert function coeff at d={d}: {H}")
            mu_pred = 3 * math.comb(d - 2, 2)
            require(sum(H) == mu_pred, f"H_d(1)={sum(H)} != {mu_pred} at d={d}")
            bw_closed = (3 * d * d - 9 * d + 2) // 2
            require(gED_closed - 2 * mu_pred == bw_closed, f"BW closed form mismatch at d={d}")
    print("[PASS] Check 3: Exact Porteous / Polar degree formulas & graded Hilbert series (d=4..25)")


# ---------------------------------------------------------------------------
# Check 4 & 5: Exact base locus, weighted homogeneity, Schur complement,
#              and exact Nakayama-certified local colength mu_d (d=4..12)
# ---------------------------------------------------------------------------

def poly_trunc_mul(
    A: dict[tuple[int, int], int],
    B: dict[tuple[int, int], int],
    max_deg: int,
    p: int,
) -> dict[tuple[int, int], int]:
    res: dict[tuple[int, int], int] = {}
    for (i1, j1), v1 in A.items():
        for (i2, j2), v2 in B.items():
            if i1 + j1 + i2 + j2 <= max_deg:
                k = (i1 + i2, j1 + j2)
                res[k] = (res.get(k, 0) + v1 * v2) % p
    return {k: v for k, v in res.items() if v != 0}


def poly_add(
    A: dict[tuple[int, int], int],
    B: dict[tuple[int, int], int],
    p: int,
    sign: int = 1,
) -> dict[tuple[int, int], int]:
    res = dict(A)
    for k, v in B.items():
        res[k] = (res.get(k, 0) + sign * v) % p
    return {k: v for k, v in res.items() if v != 0}


def poly_inv_trunc(
    A: dict[tuple[int, int], int], max_deg: int, p: int
) -> dict[tuple[int, int], int]:
    a0 = A[(0, 0)]
    inv0 = pow(a0, -1, p)
    U = {k: (-v * inv0) % p for k, v in A.items() if k != (0, 0)}
    res = {(0, 0): 1}
    cur = {(0, 0): 1}
    for _ in range(max_deg):
        cur = poly_trunc_mul(cur, U, max_deg, p)
        if not cur:
            break
        res = poly_add(res, cur, p)
    return {k: (v * inv0) % p for k, v in res.items() if (v * inv0) % p != 0}


def ideal_colength_nakayama(
    generators: list[dict[tuple[int, int], int]], max_deg: int, p: int
) -> tuple[int, bool]:
    """Compute exact colength dim F_p[[b, c]] / (generators) with Nakayama certificate."""
    mons = [
        (i, deg - i)
        for deg in range(max_deg + 1)
        for i in range(deg + 1)
    ]
    mon_idx = {m: idx for idx, m in enumerate(mons)}
    pivots: dict[int, dict[int, int]] = {}

    def insert_vec(vec: dict[int, int]) -> None:
        while vec:
            c0 = min(vec.keys())
            if c0 in pivots:
                fac = vec[c0]
                prow = pivots[c0]
                for cc, vv in prow.items():
                    nv = (vec.get(cc, 0) - fac * vv) % p
                    if nv == 0:
                        vec.pop(cc, None)
                    else:
                        vec[cc] = nv
            else:
                inv = pow(vec[c0], -1, p)
                pivots[c0] = {cc: (vv * inv) % p for cc, vv in vec.items()}
                return

    for gen in generators:
        if not gen:
            continue
        min_d = min(i + j for (i, j) in gen.keys())
        for sh_deg in range(0, max_deg - min_d + 1):
            for si in range(sh_deg + 1):
                sj = sh_deg - si
                vec = {
                    mon_idx[(mi + si, mj + sj)]: vv
                    for (mi, mj), vv in gen.items()
                    if mi + si + mj + sj <= max_deg
                }
                insert_vec(vec)

    # Nakayama certificate: every monomial of degree max_deg lies in I + m^{max_deg+1}
    all_hit = all(mon_idx[(i, max_deg - i)] in pivots for i in range(max_deg + 1))
    return len(mons) - len(pivots), all_hit


def det_trunc(
    M: list[list[dict[tuple[int, int], int]]], max_deg: int, p: int
) -> dict[tuple[int, int], int]:
    sz = len(M)
    if sz == 1:
        return M[0][0]
    if sz == 2:
        return poly_add(
            poly_trunc_mul(M[0][0], M[1][1], max_deg, p),
            poly_trunc_mul(M[0][1], M[1][0], max_deg, p),
            p,
            sign=-1,
        )
    if sz == 3:
        res: dict[tuple[int, int], int] = {}
        for col in range(3):
            sub = [[M[r][c2] for c2 in range(3) if c2 != col] for r in [1, 2]]
            term = poly_trunc_mul(M[0][col], det_trunc(sub, max_deg, p), max_deg, p)
            res = poly_add(res, term, p, sign=(1 if col % 2 == 0 else -1))
        return res
    raise RuntimeError(f"Unsupported determinant size {sz}")


def eval_L_numeric_mod(d: int, q_coeffs: list[int], p: int) -> list[list[int]]:
    """Evaluate L(Q) = M_Q^T J_BW M_{Q^2} mod p for Q = [a, b, c]."""
    J = [pow(math.comb(d, k), -1, p) for k in range(d + 1)]
    q2 = [0] * 5
    for i in range(3):
        for j in range(3):
            q2[i + j] = (q2[i + j] + q_coeffs[i] * q_coeffs[j]) % p
    nrows = d - 1
    ncols = d - 3
    L = [[0] * ncols for _ in range(nrows)]
    for i in range(nrows):
        for j in range(ncols):
            s = 0
            for k in range(d + 1):
                qi = k - i
                q2j = d - k - j
                if 0 <= qi <= 2 and 0 <= q2j <= 4:
                    s = (s + q_coeffs[qi] * J[k] * q2[q2j]) % p
            L[i][j] = s
    return L


def check_4_and_5_base_locus_and_mu() -> None:
    primes = [1000003, 1000033]
    for p in primes:
        for d in range(4, 13):
            # 4a: Verify rank(L(Q)) on SO(2)-orbits
            require(
                mod_rank(eval_L_numeric_mod(d, [1, 0, 0], p), p) == max(0, d - 5),
                f"rk L(P_+) mismatch at d={d}",
            )
            require(
                mod_rank(eval_L_numeric_mod(d, [0, 0, 1], p), p) == max(0, d - 5),
                f"rk L(P_-) mismatch at d={d}",
            )
            require(
                mod_rank(eval_L_numeric_mod(d, [0, 1, 0], p), p) == d - 3,
                f"rk L(P_0) != d-3 at d={d}",
            )
            require(
                mod_rank(eval_L_numeric_mod(d, [1, 1, 0], p), p) == d - 3,
                f"rk L(line gamma=0) != d-3 at d={d}",
            )
            for t_val in range(0, 11):
                require(
                    mod_rank(eval_L_numeric_mod(d, [1, t_val, 1], p), p) == d - 3,
                    f"rk L([1,{t_val},1]) != d-3 at d={d}",
                )

            # 4b & 5: Build L(1, b, c) and Aug(1, b, c) in F_p[[b, c]] / m^{max_deg+1}
            max_deg = 2 * d + 4
            rng = random.Random(2026 + 31 * d + p)
            J = [pow(math.comb(d, k), -1, p) for k in range(d + 1)]
            Q = [{(0, 0): 1}, {(1, 0): 1}, {(0, 1): 1}]
            Q2: list[dict[tuple[int, int], int]] = [{} for _ in range(5)]
            for i in range(3):
                for j in range(3):
                    Q2[i + j] = poly_add(
                        Q2[i + j], poly_trunc_mul(Q[i], Q[j], max_deg, p), p
                    )
            nrows = d - 1
            ncols_L = d - 3
            L: list[list[dict[tuple[int, int], int]]] = [
                [{} for _ in range(ncols_L)] for _ in range(nrows)
            ]
            for i in range(nrows):
                for j in range(ncols_L):
                    acc: dict[tuple[int, int], int] = {}
                    for k in range(d + 1):
                        qi = k - i
                        q2j = d - k - j
                        if 0 <= qi <= 2 and 0 <= q2j <= 4:
                            term = poly_trunc_mul(Q[qi], Q2[q2j], max_deg, p)
                            term = {kk: (vv * J[k]) % p for kk, vv in term.items()}
                            acc = poly_add(acc, term, p)
                    L[i][j] = acc
                    # Verify exact weighted homogeneity wt(b)=1, wt(c)=2 => wt = d - i - j
                    target_w = d - i - j
                    if target_w < 0:
                        require(not acc, f"L[{i}][{j}] nonzero below anti-diag at d={d}")
                    else:
                        for (eb, ec) in acc.keys():
                            require(
                                eb + 2 * ec == target_w,
                                f"Weight violation in L[{i}][{j}] at d={d}: ({eb},{ec}) vs {target_w}",
                            )
                    if i + j == d:
                        require(
                            acc == {(0, 0): J[i]},
                            f"Anti-diagonal constant mismatch at d={d}, ({i},{j})",
                        )

            # Verify B(0, 0) == 0 for d >= 6
            if d >= 6:
                for i in range(4):
                    for j in range(2, ncols_L):
                        require((0, 0) not in L[i][j], f"B(0,0) != 0 at d={d}, ({i},{j})")

            # Generic f and rhs
            f = [rng.randrange(1, p) for _ in range(d + 1)]
            rhs: list[dict[tuple[int, int], int]] = [{} for _ in range(nrows)]
            for i in range(nrows):
                acc = {}
                for k in range(d + 1):
                    qi = k - i
                    if 0 <= qi <= 2:
                        val = (J[k] * f[d - k]) % p
                        term = {kk: (vv * val) % p for kk, vv in Q[qi].items()}
                        acc = poly_add(acc, term, p)
                rhs[i] = acc

            Aug = [L[i] + [rhs[i]] for i in range(nrows)]
            active_rows = list(range(nrows))
            active_cols = list(range(ncols_L + 1))
            for j in range(ncols_L - 1, 1, -1):
                piv_r = d - j
                inv_piv = poly_inv_trunc(Aug[piv_r][j], max_deg, p)
                for r in active_rows:
                    if r == piv_r or not Aug[r][j]:
                        continue
                    fac = poly_trunc_mul(Aug[r][j], inv_piv, max_deg, p)
                    for c_idx in active_cols:
                        if Aug[piv_r][c_idx]:
                            Aug[r][c_idx] = poly_add(
                                Aug[r][c_idx],
                                poly_trunc_mul(fac, Aug[piv_r][c_idx], max_deg, p),
                                p,
                                sign=-1,
                            )
                active_rows.remove(piv_r)
                active_cols.remove(j)

            S = [[Aug[r][c_idx] for c_idx in active_cols] for r in active_rows]
            m_s, n_s = len(S), len(S[0])
            require(m_s == n_s + 1, f"Unexpected Schur shape {m_s}x{n_s}")

            # Verify v_i(0,0) == rhs_i(0,0) == J[i]*f[d-i]
            for idx_r, orig_r in enumerate(active_rows):
                require(
                    S[idx_r][-1].get((0, 0), 0) == (J[orig_r] * f[d - orig_r]) % p,
                    f"v_i(0,0) != rhs_i(0,0) at d={d}, i={orig_r}",
                )

            # Colength of full Schur complement S (== local colength of Aug at P_+)
            minors_S = [
                det_trunc([S[r] for r in range(m_s) if r != skip], max_deg, p)
                for skip in range(m_s)
            ]
            mu_full, ok_full = ideal_colength_nakayama(minors_S, max_deg, p)
            mu_pred = 3 * math.comb(d - 2, 2)
            require(ok_full, f"Nakayama failed for Aug at d={d}, p={p}")
            require(
                mu_full == mu_pred,
                f"mu_full={mu_full} != {mu_pred} at d={d}, p={p}",
            )

            # Also verify colength of leading weighted-homogeneous limit M_bot = M_0[1:, :]
            M_bot = [[S[r][c_idx] for c_idx in range(n_s - 1)] for r in range(1, m_s)]
            if d == 4:
                minors_bot = [M_bot[0][0], M_bot[1][0]]
            else:
                minors_bot = [
                    det_trunc([M_bot[r] for r in range(3) if r != skip], max_deg, p)
                    for skip in range(3)
                ]
            mu_bot, ok_bot = ideal_colength_nakayama(minors_bot, max_deg, p)
            require(ok_bot, f"Nakayama failed for M_bot at d={d}, p={p}")
            require(
                mu_bot == mu_pred,
                f"mu_bot={mu_bot} != {mu_pred} at d={d}, p={p}",
            )
    print(
        "[PASS] Check 4 & 5: Base locus, weighted homogeneity, and exact Nakayama-certified "
        "mu_d = 3*C(d-2, 2) for Aug & M_bot (d=4..12, two primes)"
    )


# ---------------------------------------------------------------------------
# Check 6: Pure-algebraic Sylvester resultant check for d=4 (exact over F_p)
#          verifying BOTH gEDdeg(X_4) = 13 and EDdeg_BW(X_4) = 7!
# ---------------------------------------------------------------------------

def poly_mod_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] = (out[i + j] + x * y) % p
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_mod_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        va = a[i] if i < len(a) else 0
        vb = b[i] if i < len(b) else 0
        out[i] = (va - vb) % p
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_mod_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = a[:]
    b = b[:]
    while a and a[-1] == 0:
        a.pop()
    while b and b[-1] == 0:
        b.pop()
    while b:
        # a mod b
        while len(a) >= len(b):
            shift = len(a) - len(b)
            fac = (a[-1] * pow(b[-1], -1, p)) % p
            for i, bv in enumerate(b):
                a[shift + i] = (a[shift + i] - fac * bv) % p
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    if a:
        inv = pow(a[-1], -1, p)
        a = [(x * inv) % p for x in a]
    return a


def sylvester_det_mod(P_rows: list[list[int]], Q_rows: list[list[int]], p: int) -> int:
    """Resultant wrt b of two univariate polynomials in b over F_p."""
    while P_rows and P_rows[-1] == 0:
        P_rows.pop()
    while Q_rows and Q_rows[-1] == 0:
        Q_rows.pop()
    m = len(P_rows) - 1
    n = len(Q_rows) - 1
    if m < 0 or n < 0:
        return 0
    if m == 0:
        return pow(P_rows[0], n, p)
    if n == 0:
        return pow(Q_rows[0], m, p)
    sz = m + n
    M = [[0] * sz for _ in range(sz)]
    for i in range(n):
        for j, v in enumerate(reversed(P_rows)):
            M[i][i + j] = v % p
    for i in range(m):
        for j, v in enumerate(reversed(Q_rows)):
            M[n + i][i + j] = v % p
    # Determinant mod p via Gaussian elimination
    det = 1
    for col in range(sz):
        piv = None
        for r in range(col, sz):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = (-det) % p
        pv = M[col][col]
        det = (det * pv) % p
        inv = pow(pv, -1, p)
        for r in range(col + 1, sz):
            if M[r][col] != 0:
                fac = (M[r][col] * inv) % p
                for j in range(col + 1, sz):
                    M[r][j] = (M[r][j] - fac * M[col][j]) % p
    return det


def lagrange_interp_mod(xs: list[int], ys: list[int], p: int) -> list[int]:
    """Interpolate polynomial of degree < len(xs) over F_p."""
    n = len(xs)
    res = [0] * n
    for i in range(n):
        num = [1]
        den = 1
        for j in range(n):
            if i == j:
                continue
            num = poly_mod_mul(num, [(-xs[j]) % p, 1], p)
            den = (den * (xs[i] - xs[j])) % p
        scale = (ys[i] * pow(den, -1, p)) % p
        for k, v in enumerate(num):
            res[k] = (res[k] + scale * v) % p
    while res and res[-1] == 0:
        res.pop()
    return res


def check_6_exact_global_degree_d4() -> None:
    """Compute exact global degree of D_1(Phi_f) on P^2 for d=4 via Sylvester resultant
    for BOTH generic W (expected 13) and Bombieri-Weyl W_BW (expected 7, after removing P_+, P_-)."""
    p = 1000003
    d = 4
    rng = random.Random(404)
    W_BW = [[0] * 5 for _ in range(5)]
    for k in range(5):
        W_BW[k][k] = pow(math.comb(4, k), -1, p)

    # Generic symmetric W_mid
    R = [[rng.randrange(1, p) for _ in range(5)] for _ in range(5)]
    W_gen = [
        [sum(R[k][i] * R[k][j] for k in range(5)) % p for j in range(5)]
        for i in range(5)
    ]
    f = [rng.randrange(1, p) for _ in range(5)]

    # Use generic affine chart on P^2: Q = [a0 + a1*b + a2*c, b0 + b1*b + b2*c, c0 + c1*b + c2*c]
    # so NO solution (including P_+, P_-) lies at infinity or shares a c-coordinate!
    chart = [
        (rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)),
        (rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)),
        (rng.randrange(1, p), rng.randrange(1, p), rng.randrange(1, p)),
    ]

    def eval_aug_d4(W_mid: list[list[int]], b_val: int, c_val: int) -> tuple[list[int], list[int]]:
        q = [(ch[0] + ch[1] * b_val + ch[2] * c_val) % p for ch in chart]
        q2 = [0] * 5
        for i in range(3):
            for j in range(3):
                q2[i + j] = (q2[i + j] + q[i] * q[j]) % p
        # W_mid * q2 (len 5), W_BW * f (len 5)
        Wq2 = [sum(W_mid[i][j] * q2[j] for j in range(5)) % p for i in range(5)]
        Wf = [(W_BW[i][i] * f[i]) % p for i in range(5)]
        Lcol = [sum(q[k] * Wq2[i + k] for k in range(3)) % p for i in range(3)]
        rhs = [sum(q[k] * Wf[i + k] for k in range(3)) % p for i in range(3)]
        return Lcol, rhs

    for label, W_mid, expected_deg in [("generic", W_gen, 13), ("BW", W_BW, 7)]:
        # Three 2x2 minors m01, m02, m12 have total degree 4 in (b, c).
        # Resultant(m01, m02; b) has degree <= 16 in c; gcd with Resultant(m01, m12; b)
        # equals the exact projection polynomial of D_1(Phi_f) (including base points for BW)!
        n_pts = 20
        xs = list(range(1, n_pts + 1))
        ys_01_02: list[int] = []
        ys_01_12: list[int] = []
        ys_02_12: list[int] = []
        # For each fixed c = x, interpolate m01(b), m02(b), m12(b) of deg <= 4 in b
        b_nodes = [1, 2, 3, 4, 5]
        for cv in xs:
            v01, v02, v12 = [], [], []
            for bv in b_nodes:
                Lcol, rhs = eval_aug_d4(W_mid, bv, cv)
                v01.append((Lcol[0] * rhs[1] - Lcol[1] * rhs[0]) % p)
                v02.append((Lcol[0] * rhs[2] - Lcol[2] * rhs[0]) % p)
                v12.append((Lcol[1] * rhs[2] - Lcol[2] * rhs[1]) % p)
            p01 = lagrange_interp_mod(b_nodes, v01, p)
            p02 = lagrange_interp_mod(b_nodes, v02, p)
            p12 = lagrange_interp_mod(b_nodes, v12, p)
            ys_01_02.append(sylvester_det_mod(p01[:], p02[:], p))
            ys_01_12.append(sylvester_det_mod(p01[:], p12[:], p))
            ys_02_12.append(sylvester_det_mod(p02[:], p12[:], p))
        R1 = lagrange_interp_mod(xs, ys_01_02, p)
        R2 = lagrange_interp_mod(xs, ys_01_12, p)
        R3 = lagrange_interp_mod(xs, ys_02_12, p)
        G = poly_mod_gcd(poly_mod_gcd(R1, R2, p), R3, p)
        total_deg = len(G) - 1
        require(total_deg == 13, f"d=4 {label}: total Porteous degree {total_deg} != 13")
        # Separate squarefree part vs multiple roots (base points P_+, P_- have mult 3!)
        # Derivative of G:
        dG = [(k * G[k]) % p for k in range(1, len(G))]
        while dG and dG[-1] == 0:
            dG.pop()
        mult_part = poly_mod_gcd(G, dG, p)
        deg_mult = len(mult_part) - 1
        if label == "generic":
            require(deg_mult == 0, f"d=4 generic should be squarefree, got deg_mult={deg_mult}")
            eff_deg = total_deg
        else:
            # At P_+ and P_-, each root has multiplicity 3 -> appears with mult 2 in gcd(G, G'),
            # so deg(gcd(G, G')) = 2 + 2 = 4, and removing both base points (mult 3 each) leaves 13 - 6 = 7!
            require(
                deg_mult == 4,
                f"d=4 BW expected two triple roots (deg gcd(G,G')=4), got {deg_mult}",
            )
            # Verify gcd(G, G', G'') has degree 2 (two distinct triple roots!)
            ddG = [(k * dG[k]) % p for k in range(1, len(dG))]
            while ddG and ddG[-1] == 0:
                ddG.pop()
            triple_roots = poly_mod_gcd(mult_part, ddG, p)
            require(len(triple_roots) - 1 == 2, "d=4 BW should have exactly 2 triple roots")
            eff_deg = total_deg - 3 * (len(triple_roots) - 1)
        require(
            eff_deg == expected_deg,
            f"d=4 {label}: effective EDdeg={eff_deg} != {expected_deg}",
        )
    print(
        "[PASS] Check 6: Exact Sylvester resultant over F_p at d=4: "
        "total Porteous degree=13; generic=13 (squarefree); BW=7 (13 - 2*3 at P_+, P_-)"
    )


# ---------------------------------------------------------------------------
# Check 7: Independent DIRECT critical-point verification in original (alpha, beta, s, t)
#          coordinates on X_d^{sm} = {alpha (x+sy)^d + beta (x+ty)^d} for d = 4, 5, 6!
# ---------------------------------------------------------------------------

def solve_linear_complex(A: list[list[complex]], b: list[complex]) -> list[complex] | None:
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-30:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= pv
        for r in range(n):
            if r != col:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def check_7_direct_critical_points() -> None:
    """Independently find all smooth Bombieri-Weyl critical points g = alpha(x+sy)^d + beta(x+ty)^d
    by directly solving the 4 orthogonality equations <f - g, v(s)> = <f - g, v(t)> =
    <f - g, v'(s)> = <f - g, v'(t)> = 0 for d = 4, 5, 6, confirming exact counts 7, 16, 28."""
    for d in [4, 5, 6]:
        expected = (3 * d * d - 9 * d + 2) // 2
        rng = random.Random(900 + d)
        # Generic Kostlan-scaled complex binary form f = sum_k a_k x^{d-k} y^k
        # (so all critical roots (s, t) are well-conditioned near |s|, |t| ~ 1)
        a = [
            complex(rng.uniform(-1.0, 1.0), rng.uniform(-1.0, 1.0)) * math.sqrt(math.comb(d, k))
            for k in range(d + 1)
        ]

        def eval_F(z: complex) -> tuple[complex, complex]:
            val = 0j
            der = 0j
            zp = 1 + 0j
            for k in range(d + 1):
                val += a[k] * zp
                if k >= 1:
                    der += k * a[k] * (z ** (k - 1))
                zp *= z
            return val, der

        def direct_residual(s: complex, t: complex) -> tuple[complex, complex] | None:
            # Solve first two equations for (alpha, beta):
            #   alpha (1+s^2)^d + beta (1+st)^d = F(s)
            #   alpha (1+st)^d  + beta (1+t^2)^d = F(t)
            Fs, Fps = eval_F(s)
            Ft, Fpt = eval_F(t)
            a11 = (1 + s * s) ** d
            a12 = (1 + s * t) ** d
            a22 = (1 + t * t) ** d
            det = a11 * a22 - a12 * a12
            if abs(det) < 1e-30:
                return None
            alpha = (Fs * a22 - Ft * a12) / det
            beta = (a11 * Ft - a12 * Fs) / det
            # Residuals of the other two equations:
            #   <v'(s), g - f> = d * (alpha * s * (1+s^2)^{d-1} + beta * t * (1+st)^{d-1}) - F'(s)
            #   <v'(t), g - f> = d * (alpha * s * (1+st)^{d-1} + beta * t * (1+t^2)^{d-1}) - F'(t)
            r1 = d * (alpha * s * ((1 + s * s) ** (d - 1)) + beta * t * ((1 + s * t) ** (d - 1))) - Fps
            r2 = d * (alpha * s * ((1 + s * t) ** (d - 1)) + beta * t * ((1 + t * t) ** (d - 1))) - Fpt
            return r1, r2

        def solve_alpha_beta(s: complex, t: complex) -> tuple[complex, complex]:
            Fs, _ = eval_F(s)
            Ft, _ = eval_F(t)
            a11 = (1 + s * s) ** d
            a12 = (1 + s * t) ** d
            a22 = (1 + t * t) ** d
            det = a11 * a22 - a12 * a12
            return (Fs * a22 - Ft * a12) / det, (a11 * Ft - a12 * Fs) / det

        # Multi-start complex Newton directly on (s, t)
        sols: list[tuple[complex, complex]] = []
        n_starts = 600 if d == 4 else (1200 if d == 5 else 3500)
        for _ in range(n_starts):
            rad_s = math.exp(rng.uniform(-1.3, 1.3))
            rad_t = math.exp(rng.uniform(-1.3, 1.3))
            s = cmath.rect(rad_s, rng.uniform(0, 2 * math.pi))
            t = cmath.rect(rad_t, rng.uniform(0, 2 * math.pi))
            for _ in range(55):
                res = direct_residual(s, t)
                if res is None:
                    break
                r1, r2 = res
                if abs(r1) + abs(r2) < 1e-12:
                    break
                eps = 1e-7
                res_s = direct_residual(s + eps, t)
                res_t = direct_residual(s, t + eps)
                if res_s is None or res_t is None:
                    break
                J = [
                    [(res_s[0] - r1) / eps, (res_t[0] - r1) / eps],
                    [(res_s[1] - r2) / eps, (res_t[1] - r2) / eps],
                ]
                step = solve_linear_complex(J, [r1, r2])
                if step is None:
                    break
                nrm = math.hypot(abs(step[0]), abs(step[1]))
                if nrm > 0.6:
                    step = [step[0] * 0.6 / nrm, step[1] * 0.6 / nrm]
                s -= step[0]
                t -= step[1]
            res = direct_residual(s, t)
            if res is None:
                continue
            _, Fps_chk = eval_F(s)
            _, Fpt_chk = eval_F(t)
            rel_res = (abs(res[0]) + abs(res[1])) / (1.0 + abs(Fps_chk) + abs(Fpt_chk))
            if rel_res < 1e-10 and abs(s - t) > 1e-3:
                # Verify smooth point (scale-invariant norms of both rank-1 terms > 1e-5)
                alpha, beta = solve_alpha_beta(s, t)
                norm_a = abs(alpha) * ((1.0 + abs(s) ** 2) ** (d / 2.0))
                norm_b = abs(beta) * ((1.0 + abs(t) ** 2) ** (d / 2.0))
                if norm_a < 1e-5 or norm_b < 1e-5:
                    continue
                # Verify full orthogonality directly in S^d C^2 coordinates!
                # g = alpha * (x + s y)^d + beta * (x + t y)^d
                g_vec = [
                    math.comb(d, k) * (alpha * (s**k) + beta * (t**k))
                    for k in range(d + 1)
                ]
                diff = [a[k] - g_vec[k] for k in range(d + 1)]
                # Tangent space T_g X_d spanned by v(s), v(t), v'(s), v'(t)
                vs = [math.comb(d, k) * (s**k) for k in range(d + 1)]
                vt = [math.comb(d, k) * (t**k) for k in range(d + 1)]
                vps = [math.comb(d, k) * k * (s ** (k - 1)) if k >= 1 else 0j for k in range(d + 1)]
                vpt = [math.comb(d, k) * k * (t ** (k - 1)) if k >= 1 else 0j for k in range(d + 1)]
                for tv in (vs, vt, vps, vpt):
                    ip = sum(diff[k] * tv[k] / math.comb(d, k) for k in range(d + 1))
                    tnrm = math.sqrt(sum(abs(tv[k]) ** 2 / math.comb(d, k) for k in range(d + 1)))
                    require(
                        abs(ip) / max(tnrm, 1.0) < 1e-7,
                        f"Direct BW orthogonality failed at d={d}: |ip|/tnrm={abs(ip)/max(tnrm,1.0)}",
                    )
                # Canonicalize unordered pair {s, t}
                pair = (s, t) if (s.real, s.imag) <= (t.real, t.imag) else (t, s)
                is_new = all(
                    abs(pair[0] - q[0]) + abs(pair[1] - q[1]) > 1e-4
                    for q in sols
                )
                if is_new:
                    sols.append(pair)
        require(
            len(sols) == expected,
            f"Direct (alpha,beta,s,t) count at d={d}: found {len(sols)} != {expected}",
        )
        print(f"  d={d}: directly verified all {len(sols)} smooth BW critical points on X_{d}^sm")
    print("[PASS] Check 7: Direct (alpha, beta, s, t) critical-point verification for d=4, 5, 6 (7, 16, 28)")


def check_8_closed_forms_and_known_values() -> None:
    """Explicit Hilbert polynomial H_d (as in the Lean file), Chern-class inverse,
    and agreement with published weighted ED degrees for Theta_n (binomial) weights."""
    for d in range(3, 40):
        a = d - 3
        H = [0] * (3 * a + 3)
        for i in range(a):
            for j in range(2 * a + 1 - i):
                H[2 * i + j] += 1
        # (1 - t)(1 - t^2) H(t)
        prod = [0] * (len(H) + 3)
        for k, h in enumerate(H):
            prod[k] += h
            prod[k + 1] -= h
            prod[k + 2] -= h
            prod[k + 3] += h
        N = [0] * len(prod)
        N[0] += 1
        for e, s in ((2 * a, -1), (2 * a + 1, -1), (2 * a + 2, -1), (3 * a + 1, 1), (3 * a + 2, 1)):
            N[e] += s
        require(prod == N, f"(1-t)(1-t^2) H_d != N_d at d={d}")
        require(sum(H) == 3 * math.comb(d - 2, 2), f"H_d(1) != mu_d at d={d}")
        # [h^2] of 1 / ((1 - 3h)^(d-3) (1 - h))
        c = [1, 0, 0]
        for _ in range(a):
            c = [c[0], c[1] + 3 * c[0], c[2] + 3 * c[1] + 9 * c[0]]
        c = [c[0], c[0] + c[1], c[0] + c[1] + c[2]]
        require(c[2] == 1 + 3 * a + 9 * math.comb(d - 2, 2), f"Porteous coefficient mismatch at d={d}")
    # Ottaviani-Spaenlehauer-Sturmfels, Table 4.1 (Theta_n, r = 2, n = d + 1 = 5..9).
    published = {4: 7, 5: 16, 6: 28, 7: 43, 8: 61}
    for d, val in published.items():
        require((3 * d * d - 9 * d + 2) // 2 == val, f"published value mismatch at d={d}")
    print("[PASS] Check 8: explicit H_d, Chern-class inverse (d=3..39), published values d=4..8")


def main() -> None:
    check_1_adjoint_and_isotropic()
    check_2_tangent_spaces()
    check_3_porteous_and_hilbert_series()
    check_4_and_5_base_locus_and_mu()
    check_6_exact_global_degree_d4()
    check_7_direct_critical_points()
    check_8_closed_forms_and_known_values()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
