r"""Exact verifier for the essential-singularity results on Ruzhansky's affine fibrations
(arXiv:0711.0605v1; see paper.tex).

Checks (stdlib only; exact arithmetic over Q via fractions.Fraction):
  1. psi_{m,r} = x * sum y_j^2 + u^2, u = z - sum y_j w_j + sum s_l^2, on C^{2m+r+2}:
     D^2 psi * v = 0 for v = (u, 0, sum y_j^2, y, 0); grad psi constant on xi + t v;
     the congruence P H_{-x,-x} P^T = block matrix, giving
     det H_{-x,-x} = (-1)^m 2^{2m+2r+1} u^{2m+r}; rows z, w, s proportional to grad u on {u = 0};
     ranks at rational points; exact inversion of grad psi (condition (A2));
     two curves into {v = 0} with distinct limit directions.
     Cases (m, r) = (1,0), (1,1), (1,2), (2,0), (2,1), (3,0).
  2. psi_{1,0} (the four-dimensional example of arXiv:0711.0605) on all of C^4: rank 3 at a point
     with u = 0, y != 0, whose level set contains a second line (Y = -y, X = -x); this branch
     leaves the half-space Re x > 0.
  3. The parabola z + s^2 = 0 contains no line.
  4. The exponential family (u = z - sum y_j w_j + sum E_l, E_l = e^{s_l}) in a differential
     polynomial ring with d E_l / d s_l = E_l: kernel identity, fibre invariance and
     det H_{-x,-x} = (-1)^m 2^{2m+r+1} u^{2m+r} prod E_l.
  5. The seven-dimensional example psi_7 = x y^2 + s v^2 + (z - y w - v t)^2 of
     arXiv:0711.0605v1: the printed kernel vectors are not in ker D^2 psi_7, the corrected ones
     are, grad psi_7 is constant on the corrected 2-planes, rank 5, and the quadric z = v t
     contains no affine 2-plane.
  6. Theorem B arithmetic for 2 <= n <= 30: the bound ceil(n-k+(k-1)/(n-k+1)) <= d <= n-2,
     emptiness for n <= 3 or k <= 2, n = 4 rigidity, and realization of every
     d in [ceil(n/2), n-2] for k = n-1.

Run: python -O -W error verify.py
"""

from __future__ import annotations

from fractions import Fraction
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    r"""Raise AssertionError with msg when cond is False (works under -O)."""
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Exact multivariate polynomial ring Q[x_0 to x_{n-1}]
# ---------------------------------------------------------------------------


class Poly:
    r"""Exact sparse multivariate polynomial over Q (fractions.Fraction)."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: Dict[tuple, Fraction] | None = None) -> None:
        self.nvars = nvars
        cleaned: Dict[tuple, Fraction] = {}
        if terms:
            for mon, coeff in terms.items():
                if coeff != 0:
                    cleaned[mon] = coeff
        self.terms = cleaned

    @classmethod
    def zero(cls, nvars: int) -> "Poly":
        return cls(nvars, {})

    @classmethod
    def const(cls, nvars: int, val: int | Fraction) -> "Poly":
        c = Fraction(val)
        if c == 0:
            return cls.zero(nvars)
        return cls(nvars, {(0,) * nvars: c})

    @classmethod
    def var(cls, nvars: int, idx: int) -> "Poly":
        exps = [0] * nvars
        exps[idx] = 1
        return cls(nvars, {tuple(exps): Fraction(1)})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Poly):
            return False
        return self.nvars == other.nvars and self.terms == other.terms

    def __neg__(self) -> "Poly":
        return Poly(self.nvars, {m: -c for m, c in self.terms.items()})

    def __add__(self, other: "Poly | int | Fraction") -> "Poly":
        if not isinstance(other, Poly):
            other = Poly.const(self.nvars, other)
        require(self.nvars == other.nvars, "Variable count mismatch in Poly.__add__")
        out = dict(self.terms)
        for m, c in other.terms.items():
            nv = out.get(m, Fraction(0)) + c
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
        return Poly(self.nvars, out)

    def __radd__(self, other: int | Fraction) -> "Poly":
        return self.__add__(other)

    def __sub__(self, other: "Poly | int | Fraction") -> "Poly":
        if not isinstance(other, Poly):
            other = Poly.const(self.nvars, other)
        return self + (-other)

    def __rsub__(self, other: int | Fraction) -> "Poly":
        return (-self) + other

    def __mul__(self, other: "Poly | int | Fraction") -> "Poly":
        if not isinstance(other, Poly):
            c = Fraction(other)
            if c == 0:
                return Poly.zero(self.nvars)
            return Poly(self.nvars, {m: coeff * c for m, coeff in self.terms.items()})
        require(self.nvars == other.nvars, "Variable count mismatch in Poly.__mul__")
        if self.is_zero() or other.is_zero():
            return Poly.zero(self.nvars)
        out: Dict[tuple, Fraction] = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                m = tuple(a + b for a, b in zip(m1, m2))
                out[m] = out.get(m, Fraction(0)) + c1 * c2
        return Poly(self.nvars, out)

    def __rmul__(self, other: int | Fraction) -> "Poly":
        return self.__mul__(other)

    def __pow__(self, exp: int) -> "Poly":
        require(exp >= 0, "Negative exponent not supported for Poly")
        res = Poly.const(self.nvars, 1)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def diff(self, idx: int) -> "Poly":
        out: Dict[tuple, Fraction] = {}
        for m, c in self.terms.items():
            deg = m[idx]
            if deg > 0:
                nm = list(m)
                nm[idx] = deg - 1
                out[tuple(nm)] = c * deg
        return Poly(self.nvars, out)

    def eval_point(self, vals: Sequence[Fraction]) -> Fraction:
        require(len(vals) == self.nvars, "Point dimension mismatch in eval_point")
        total = Fraction(0)
        for m, c in self.terms.items():
            term = c
            for v, e in zip(vals, m):
                if e:
                    term *= v ** e
            total += term
        return total

    def compose(self, subs: Sequence["Poly"]) -> "Poly":
        require(len(subs) == self.nvars, "Substitution length mismatch in compose")
        target_nvars = subs[0].nvars
        total = Poly.zero(target_nvars)
        for m, c in self.terms.items():
            term = Poly.const(target_nvars, c)
            for s, e in zip(subs, m):
                if e:
                    term = term * (s ** e)
            total = total + term
        return total


def poly_gradient(p: Poly) -> List[Poly]:
    r"""Return exact symbolic gradient vector of polynomial p."""
    return [p.diff(i) for i in range(p.nvars)]


def poly_hessian(p: Poly) -> List[List[Poly]]:
    r"""Return exact symbolic Hessian matrix of polynomial p."""
    g = poly_gradient(p)
    return [[g[i].diff(j) for j in range(p.nvars)] for i in range(p.nvars)]


def mat_vec_mul_poly(mat: Sequence[Sequence[Poly]], vec: Sequence[Poly]) -> List[Poly]:
    r"""Exact matrix-vector product over Q[x_0 to x_{n-1}]."""
    nvars = vec[0].nvars
    out: List[Poly] = []
    for row in mat:
        acc = Poly.zero(nvars)
        for a, b in zip(row, vec):
            if not a.is_zero() and not b.is_zero():
                acc = acc + a * b
        out.append(acc)
    return out


def mat_mul_poly(a: Sequence[Sequence[Poly]], b: Sequence[Sequence[Poly]]) -> List[List[Poly]]:
    r"""Exact matrix-matrix product over Q[x_0 to x_{n-1}]."""
    rows = len(a)
    inner = len(b)
    cols = len(b[0])
    nvars = a[0][0].nvars
    out = [[Poly.zero(nvars) for _ in range(cols)] for _ in range(rows)]
    for i in range(rows):
        for k in range(inner):
            aik = a[i][k]
            if aik.is_zero():
                continue
            for j in range(cols):
                bkj = b[k][j]
                if not bkj.is_zero():
                    out[i][j] = out[i][j] + aik * bkj
    return out


def mat_transpose_poly(a: Sequence[Sequence[Poly]]) -> List[List[Poly]]:
    r"""Exact matrix transpose."""
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def frac_det_and_rank(mat: Sequence[Sequence[Fraction]]) -> Tuple[Fraction, int]:
    r"""Exact determinant and rank of a square matrix over Q via Gaussian elimination."""
    n = len(mat)
    a = [list(row) for row in mat]
    det = Fraction(1)
    rank = 0
    for col in range(n):
        piv = -1
        for r in range(rank, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv == -1:
            det = Fraction(0)
            continue
        if piv != rank:
            a[rank], a[piv] = a[piv], a[rank]
            det = -det
        pv = a[rank][col]
        det *= pv
        for r in range(rank + 1, n):
            factor = a[r][col] / pv
            if factor != 0:
                for c in range(col, n):
                    a[r][c] -= factor * a[rank][c]
        rank += 1
    if rank < n:
        det = Fraction(0)
    return det, rank


def poly_det_cofactor_small(mat: Sequence[Sequence[Poly]]) -> Poly:
    r"""Exact symbolic determinant via Laplace expansion with memoization (small n <= 6)."""
    n = len(mat)
    nvars = mat[0][0].nvars
    memo: Dict[Tuple[int, int], Poly] = {}

    def rec(row: int, col_mask: int) -> Poly:
        if row == n:
            return Poly.const(nvars, 1)
        key = (row, col_mask)
        if key in memo:
            return memo[key]
        total = Poly.zero(nvars)
        sign = 1
        for c in range(n):
            if not (col_mask & (1 << c)):
                entry = mat[row][c]
                if not entry.is_zero():
                    sub = rec(row + 1, col_mask | (1 << c))
                    if not sub.is_zero():
                        term = entry * sub
                        total = total + term if sign == 1 else total - term
                sign = -sign
        memo[key] = total
        return total

    return rec(0, 0)


# ---------------------------------------------------------------------------
# 1. Exact verification of the polynomial family psi_{m,r}
# ---------------------------------------------------------------------------


def verify_psi_mr(m: int, r: int, full_symbolic_det: bool = False) -> None:
    r"""Verify all structural theorems on psi_{m,r}(x, y, z, w, s)."""
    n = 2 * m + r + 2
    # Variable ordering:
    # 0: x
    # 1 to m: y_1 to y_m
    # m+1: z
    # m+2 to 2m+1: w_1 to w_m
    # 2m+2 to 2m+r+1: s_1 to s_r
    x = Poly.var(n, 0)
    ys = [Poly.var(n, 1 + j) for j in range(m)]
    z = Poly.var(n, m + 1)
    ws = [Poly.var(n, m + 2 + j) for j in range(m)]
    ss = [Poly.var(n, 2 * m + 2 + l) for l in range(r)]

    y_sq = Poly.zero(n)
    for yj in ys:
        y_sq = y_sq + yj * yj

    u = z
    for yj, wj in zip(ys, ws):
        u = u - yj * wj
    for sl in ss:
        u = u + sl * sl

    psi = x * y_sq + u * u
    grad = poly_gradient(psi)
    hess = poly_hessian(psi)

    # Candidate kernel vector v = (u, 0-block, sum y_j^2, y-block, 0-block)
    v = [u] + [Poly.zero(n)] * m + [y_sq] + list(ys) + [Poly.zero(n)] * r
    hv = mat_vec_mul_poly(hess, v)
    require(all(entry.is_zero() for entry in hv), f"H*v != 0 for psi_({m},{r})")

    # Verify symbolic invariance of grad(psi) along the affine line xi + t * v(xi)
    # Introduce one extra variable t at index n.
    n1 = n + 1
    t = Poly.var(n1, n)

    def lift(p: Poly) -> Poly:
        return Poly(n1, {mon + (0,): coeff for mon, coeff in p.terms.items()})

    xi_plus_tv = [Poly.var(n1, i) + t * lift(v[i]) for i in range(n)]
    for i in range(n):
        diff_i = grad[i].compose(xi_plus_tv) - lift(grad[i])
        require(
            diff_i.is_zero(),
            f"grad[{i}] not constant on xi + t*v for psi_({m},{r})",
        )

    # Verify exact block congruence on the (2m+r+1)x(2m+r+1) submatrix H_{-x,-x}.
    # Reorder indices as: [z, w-block, y-block, s-block] (relative to full vars).
    order = (
        [m + 1]
        + [m + 2 + j for j in range(m)]
        + [1 + j for j in range(m)]
        + [2 * m + 2 + l for l in range(r)]
    )
    dim_sub = len(order)
    require(dim_sub == n - 1, "Submatrix dimension mismatch")
    h_sub = [[hess[i][j] for j in order] for i in order]

    # Unimodular row-operation matrix P (det(P) = 1):
    # row 0 (z): unchanged
    # row 1+j (w_j): + y_j * row(z)
    # row 1+m+j (y_j): + w_j * row(z)
    # row 1+2m+l (s_l): - 2*s_l * row(z)
    p_mat = [
        [Poly.const(n, 1 if i == j else 0) for j in range(dim_sub)]
        for i in range(dim_sub)
    ]
    for j in range(m):
        p_mat[1 + j][0] = ys[j]
        p_mat[1 + m + j][0] = ws[j]
    for l in range(r):
        p_mat[1 + 2 * m + l][0] = -2 * ss[l]

    congruent = mat_mul_poly(mat_mul_poly(p_mat, h_sub), mat_transpose_poly(p_mat))

    # Build expected block matrix:
    # [[2, 0, 0, 0], [0, 0, -2u I_m, 0], [0, -2u I_m, 2x I_m, 0], [0, 0, 0, 4u I_r]]
    expected_block = [[Poly.zero(n) for _ in range(dim_sub)] for _ in range(dim_sub)]
    expected_block[0][0] = Poly.const(n, 2)
    for j in range(m):
        expected_block[1 + j][1 + m + j] = -2 * u
        expected_block[1 + m + j][1 + j] = -2 * u
        expected_block[1 + m + j][1 + m + j] = 2 * x
    for l in range(r):
        expected_block[1 + 2 * m + l][1 + 2 * m + l] = 4 * u

    for i in range(dim_sub):
        for j in range(dim_sub):
            require(
                congruent[i][j] == expected_block[i][j],
                f"Block congruence mismatch at ({i},{j}) for psi_({m},{r})",
            )

    # For small n, also independently verify exact symbolic determinant of H_{-x,-x}
    # and det(H) == 0 directly by Laplace expansion.
    if full_symbolic_det:
        det_h_full = poly_det_cofactor_small(hess)
        require(det_h_full.is_zero(), f"det(H) != 0 symbolically for psi_({m},{r})")
        h_minus_x = [[hess[i][j] for j in range(1, n)] for i in range(1, n)]
        det_sub = poly_det_cofactor_small(h_minus_x)
        expected_det = Poly.const(n, ((-1) ** m) * (2 ** (2 * m + 2 * r + 1))) * (
            u ** (2 * m + r)
        )
        require(
            det_sub == expected_det,
            f"Symbolic det(H_-x,-x) mismatch for psi_({m},{r})",
        )

    # Verify rank drop on {u = 0} symbolically:
    # Substitute z = sum(y_j w_j) - sum(s_l^2) into the rows z, w-block, s-block
    # of H, and check that every one of those (m + r + 1) rows is an exact scalar
    # multiple of grad(u).
    z_at_u0 = Poly.zero(n)
    for yj, wj in zip(ys, ws):
        z_at_u0 = z_at_u0 + yj * wj
    for sl in ss:
        z_at_u0 = z_at_u0 - sl * sl
    subs_u0 = [Poly.var(n, i) for i in range(n)]
    subs_u0[m + 1] = z_at_u0

    grad_u = poly_gradient(u)
    grad_u_at_u0 = [entry.compose(subs_u0) for entry in grad_u]
    # Row z: 2 * grad(u)
    for col in range(n):
        require(
            hess[m + 1][col].compose(subs_u0) == 2 * grad_u_at_u0[col],
            f"Row z proportionality at u=0 failed for psi_({m},{r})",
        )
    # Row w_j: -2 * y_j * grad(u)
    for j in range(m):
        for col in range(n):
            require(
                hess[m + 2 + j][col].compose(subs_u0) == (-2 * ys[j]) * grad_u_at_u0[col],
                f"Row w_{j} proportionality at u=0 failed for psi_({m},{r})",
            )
    # Row s_l: 4 * s_l * grad(u)
    for l in range(r):
        for col in range(n):
            require(
                hess[2 * m + 2 + l][col].compose(subs_u0) == (4 * ss[l]) * grad_u_at_u0[col],
                f"Row s_{l} proportionality at u=0 failed for psi_({m},{r})",
            )

    # Exact rational point verification of rank on Omega_{n-1} = {u != 0}
    # and on {u = 0} (including y = 0, u != 0!).
    test_points: List[Tuple[List[Fraction], int]] = []
    # Generic point with u != 0
    pt_gen = (
        [Fraction(3)]
        + [Fraction(j + 2) for j in range(m)]
        + [Fraction(101)]
        + [Fraction(j + 1) for j in range(m)]
        + [Fraction(l + 1) for l in range(r)]
    )
    require(u.eval_point(pt_gen) != 0, "Generic test point should have u != 0")
    test_points.append((pt_gen, n - 1))

    # Special point with y = 0, s = 0, z = 5 => u = 5 != 0 (still rank n-1!)
    pt_y0 = [Fraction(2)] + [Fraction(0)] * m + [Fraction(5)] + [Fraction(1)] * m + [Fraction(0)] * r
    require(u.eval_point(pt_y0) == Fraction(5), "pt_y0 should have u = 5")
    test_points.append((pt_y0, n - 1))

    # Point on {u = 0} with y != 0 (when m + r >= 2, rank must be <= n - 2)
    pt_u0 = list(pt_gen)
    pt_u0[m + 1] = Fraction(0)
    pt_u0[m + 1] = -u.eval_point(pt_u0)
    require(u.eval_point(pt_u0) == 0, "pt_u0 should have u = 0")
    if m + r >= 2:
        mat_u0 = [[hess[i][j].eval_point(pt_u0) for j in range(n)] for i in range(n)]
        _, rk_u0 = frac_det_and_rank(mat_u0)
        require(
            rk_u0 <= n - (m + r) and rk_u0 < n - 1,
            f"Expected rank drop at u=0 for psi_({m},{r}), got {rk_u0}",
        )

    for pt, expected_rk in test_points:
        mat_pt = [[hess[i][j].eval_point(pt) for j in range(n)] for i in range(n)]
        det_pt, rk_pt = frac_det_and_rank(mat_pt)
        require(det_pt == 0, f"det(H) != 0 at rational point for psi_({m},{r})")
        require(
            rk_pt == expected_rk,
            f"Expected rank {expected_rk}, got {rk_pt} for psi_({m},{r})",
        )

        # Verify global (A2) exact recovery at pt:
        # Given c = grad(psi)(pt) with c_z = 2u != 0, solve for (Y, S, W(X), Z(X))
        # and confirm exact match with pt + t * v(pt).
        c_vals = [g.eval_point(pt) for g in grad]
        u_rec = c_vals[m + 1] / 2
        require(u_rec == u.eval_point(pt) and u_rec != 0, "u recovery failed")
        y_rec = [-c_vals[m + 2 + j] / (2 * u_rec) for j in range(m)]
        s_rec = [c_vals[2 * m + 2 + l] / (4 * u_rec) for l in range(r)]
        require(y_rec == pt[1 : m + 1], "Y recovery failed")
        require(s_rec == pt[2 * m + 2 :], "S recovery failed")
        # For arbitrary X_test, check W_rec, Z_rec lie on pt + t * v(pt).
        x_test = pt[0] + Fraction(11, 3) * u_rec
        t_param = Fraction(11, 3)
        w_rec = [
            (2 * x_test * y_rec[j] - c_vals[1 + j]) / (2 * u_rec) for j in range(m)
        ]
        z_rec = (
            u_rec
            + sum(y_rec[j] * w_rec[j] for j in range(m))
            - sum(s_rec[l] ** 2 for l in range(r))
        )
        eta_rec = [x_test] + y_rec + [z_rec] + w_rec + s_rec
        v_pt = [entry.eval_point(pt) for entry in v]
        eta_line = [pt[i] + t_param * v_pt[i] for i in range(n)]
        require(eta_rec == eta_line, f"Global (A2) fiber mismatch for psi_({m},{r})")
        grad_eta = [g.eval_point(eta_rec) for g in grad]
        require(grad_eta == c_vals, f"grad(eta) != grad(xi) for psi_({m},{r})")

    # Verify essential singularity at a point xi0 in Omega_sing = {y = 0, z + sum s_l^2 = 0}:
    # Take two distinct approaches xi_A(eps), xi_B(eps) in Omega_{n-1} converging to xi0
    # and check their limiting projective directions in P^{n-1} are distinct.
    s0 = [Fraction(l + 1) for l in range(r)]
    z0 = -sum(sl * sl for sl in s0)
    w0 = [Fraction(j + 2) for j in range(m)]
    x0 = Fraction(5)
    xi0 = [x0] + [Fraction(0)] * m + [z0] + w0 + s0
    v_at_xi0 = [entry.eval_point(xi0) for entry in v]
    require(all(val == 0 for val in v_at_xi0), f"v(xi0) != 0 on Omega_sing for psi_({m},{r})")

    # Approach A: y_1 = eps, other y_j = 0, z = z0 + (w0[0] + 1)*eps => u = eps != 0
    # Limit of v / eps as eps -> 0: [1, 0-block, 0, 1, 0-block, 0-block]
    # Approach B: y_1 = eps, other y_j = 0, z = z0 + (w0[0] + 2)*eps => u = 2*eps != 0
    # Limit of v / eps as eps -> 0: [2, 0-block, 0, 1, 0-block, 0-block]
    lim_a = [Fraction(1)] + [Fraction(0)] * m + [Fraction(0)] + [Fraction(1)] + [Fraction(0)] * (m - 1) + [Fraction(0)] * r
    lim_b = [Fraction(2)] + [Fraction(0)] * m + [Fraction(0)] + [Fraction(1)] + [Fraction(0)] * (m - 1) + [Fraction(0)] * r
    # Verify exact polynomial approach in 1 variable eps:
    eps = Poly.var(1, 0)
    subs_a = (
        [Poly.const(1, x0)]
        + [eps]
        + [Poly.zero(1)] * (m - 1)
        + [Poly.const(1, z0) + (w0[0] + 1) * eps]
        + [Poly.const(1, wj) for wj in w0]
        + [Poly.const(1, sl) for sl in s0]
    )
    subs_b = list(subs_a)
    subs_b[m + 1] = Poly.const(1, z0) + (w0[0] + 2) * eps
    require(u.compose(subs_a) == eps, "Approach A u(eps) != eps")
    require(u.compose(subs_b) == 2 * eps, "Approach B u(eps) != 2*eps")
    for i in range(n):
        va_i = v[i].compose(subs_a)
        vb_i = v[i].compose(subs_b)
        require(va_i.terms.get((0,), Fraction(0)) == 0, "va_i constant term nonzero")
        require(vb_i.terms.get((0,), Fraction(0)) == 0, "vb_i constant term nonzero")
        require(va_i.terms.get((1,), Fraction(0)) == lim_a[i], "Limit A linear coeff mismatch")
        require(vb_i.terms.get((1,), Fraction(0)) == lim_b[i], "Limit B linear coeff mismatch")
    # Distinct in P^{n-1}: 2x2 minor on coordinates (0, m+2) is 1*1 - 2*1 = -1 != 0.
    require(
        lim_a[0] * lim_b[m + 2] - lim_a[m + 2] * lim_b[0] != 0,
        "Approaches A and B did not produce distinct limits in P^{n-1}",
    )

    # Check Theorem B bound and Ruzhansky's broken Theorem 1 comparison:
    k = n - 1
    d = m + r + 1
    # Exact unrounded lower bound in Theorem B for n-k=1 is 1 + (k-1)/2 = n/2.
    require(2 * d >= n, f"Theorem B violated for psi_({m},{r})")
    if r == 0:
        require(2 * d == n, f"Exact equality in Theorem B expected for r=0, m={m}")
    if m >= 2 and r == 0:
        # Violates Ruzhansky's Theorem 1 (d >= k - 1 = 2m) and dim = n - 2.
        require(d < k - 1 and d < n - 2, f"Expected Theorem 1 violation for m={m}")


# ---------------------------------------------------------------------------
# 2. The four-dimensional example on all of C^4
# ---------------------------------------------------------------------------


def verify_psi10_on_c4() -> None:
    r"""psi = x y^2 + (z - y w)^2: second level-set branch at u = 0, y != 0."""
    x, y, z, w = [Poly.var(4, i) for i in range(4)]
    u = z - y * w
    psi = x * y * y + u * u
    grad = poly_gradient(psi)
    hess = poly_hessian(psi)
    pt = [Fraction(2), Fraction(3), Fraction(15), Fraction(5)]
    require(u.eval_point(pt) == 0, "test point must have u = 0")
    _, rk = frac_det_and_rank([[hess[i][j].eval_point(pt) for j in range(4)] for i in range(4)])
    require(rk == 3, f"expected rank 3 at u = 0, y != 0, got {rk}")
    c = [g.eval_point(pt) for g in grad]
    for big_w in (Fraction(0), Fraction(7), Fraction(-3, 2)):
        eta = [-pt[0], -pt[1], -pt[1] * big_w, big_w]
        require([g.eval_point(eta) for g in grad] == c, "second branch must lie in the level set")
        require(eta[0] < 0, "second branch must leave Re x > 0")
    for t in (Fraction(1), Fraction(-5, 3)):
        eta = [pt[0], pt[1], pt[2] + t * pt[1], pt[3] + t]
        require([g.eval_point(eta) for g in grad] == c, "first branch must lie in the level set")


# ---------------------------------------------------------------------------
# 3. The parabola z + s^2 = 0 contains no line
# ---------------------------------------------------------------------------


def verify_parabola_no_line() -> None:
    r"""(z0 + t vz) + (s0 + t vs)^2 = 0 for all t forces vs = 0 and then vz = 0."""
    z0, vz, s0, vs, t = [Poly.var(5, i) for i in range(5)]
    expr = (z0 + t * vz) + (s0 + t * vs) ** 2
    require(expr.terms.get((0, 0, 0, 2, 2), Fraction(0)) == 1, "t^2 coefficient is vs^2")
    lin = {mon: c for mon, c in expr.terms.items() if mon[4] == 1}
    require(lin == {(0, 1, 0, 0, 1): Fraction(1), (0, 0, 1, 1, 1): Fraction(2)},
            "t coefficient is vz + 2 s0 vs")


# ---------------------------------------------------------------------------
# 4. Exponential family in a differential polynomial ring
# ---------------------------------------------------------------------------


def verify_exponential_family(m: int, r: int) -> None:
    r"""Variables (x, y, z, w, s, E) with d/ds_l = partial_{s_l} + E_l partial_{E_l}."""
    n = 2 * m + r + 2
    nv = n + r
    x = Poly.var(nv, 0)
    ys = [Poly.var(nv, 1 + j) for j in range(m)]
    z = Poly.var(nv, m + 1)
    ws = [Poly.var(nv, m + 2 + j) for j in range(m)]
    es = [Poly.var(nv, n + l) for l in range(r)]

    def d(p: Poly, i: int) -> Poly:
        out = p.diff(i)
        if i >= 2 * m + 2:
            l = i - (2 * m + 2)
            out = out + es[l] * p.diff(n + l)
        return out

    y_sq = Poly.zero(nv)
    for yj in ys:
        y_sq = y_sq + yj * yj
    u = z
    for yj, wj in zip(ys, ws):
        u = u - yj * wj
    for el in es:
        u = u + el
    psi = x * y_sq + u * u
    grad = [d(psi, i) for i in range(n)]
    hess = [[d(grad[i], j) for j in range(n)] for i in range(n)]
    v = [u] + [Poly.zero(nv)] * m + [y_sq] + list(ys) + [Poly.zero(nv)] * r
    require(all(e.is_zero() for e in mat_vec_mul_poly(hess, v)), f"exp H v != 0 ({m},{r})")
    # v has zero s-components, so each E_l is unchanged along xi + t v.
    n1 = nv + 1
    t = Poly.var(n1, nv)

    def lift(p: Poly) -> Poly:
        return Poly(n1, {mon + (0,): c for mon, c in p.terms.items()})

    subs = [Poly.var(n1, i) + t * lift(v[i]) for i in range(n)] + [
        Poly.var(n1, n + l) for l in range(r)
    ]
    for i in range(n):
        require((grad[i].compose(subs) - lift(grad[i])).is_zero(), f"exp fibre ({m},{r})")
    sub = [[hess[i][j] for j in range(1, n)] for i in range(1, n)]
    prod_e = Poly.const(nv, 1)
    for el in es:
        prod_e = prod_e * el
    expected = Poly.const(nv, (-1) ** m * 2 ** (2 * m + r + 1)) * (u ** (2 * m + r)) * prod_e
    require(poly_det_cofactor_small(sub) == expected, f"exp cofactor determinant ({m},{r})")


# ---------------------------------------------------------------------------
# 4. Exact symbolic audit of Ruzhansky's 7D example (arXiv:0711.0605v1, L429-444)
# ---------------------------------------------------------------------------


def verify_ruzhansky_7d_example() -> None:
    r"""Audit psi_7(x,y,z,v,w,s,t) = x*y^2 + s*v^2 + (z - y*w - v*t)^2."""
    # Variables: 0: x, 1: y, 2: z, 3: v, 4: w, 5: s, 6: t
    x, y, z, v_var, w, s, t = [Poly.var(7, i) for i in range(7)]
    u = z - y * w - v_var * t
    psi7 = x * (y ** 2) + s * (v_var ** 2) + u ** 2
    grad7 = poly_gradient(psi7)
    hess7 = poly_hessian(psi7)

    # Ruzhansky's printed vectors on lines 432-433 (cleared of denominators y and v):
    # Printed: (u, 0, 0, y^2, y, 0, 0) and (0, 0, 0, v^2, 0, u, v)
    printed_1 = [u, Poly.zero(7), Poly.zero(7), y ** 2, y, Poly.zero(7), Poly.zero(7)]
    printed_2 = [Poly.zero(7), Poly.zero(7), Poly.zero(7), v_var ** 2, Poly.zero(7), u, v_var]
    hv_p1 = mat_vec_mul_poly(hess7, printed_1)
    hv_p2 = mat_vec_mul_poly(hess7, printed_2)
    require(
        any(not e.is_zero() for e in hv_p1) and any(not e.is_zero() for e in hv_p2),
        "Printed 7D vectors in arXiv:0711.0605v1 L432-433 should NOT lie in ker(D^2 psi_7)",
    )

    # Corrected kernel vectors (swapping coords 2 and 3, i.e., z and v):
    corr_1 = [u, Poly.zero(7), y ** 2, Poly.zero(7), y, Poly.zero(7), Poly.zero(7)]
    corr_2 = [Poly.zero(7), Poly.zero(7), v_var ** 2, Poly.zero(7), Poly.zero(7), u, v_var]
    require(
        all(e.is_zero() for e in mat_vec_mul_poly(hess7, corr_1)),
        "Corrected u1 not in ker(D^2 psi_7)",
    )
    require(
        all(e.is_zero() for e in mat_vec_mul_poly(hess7, corr_2)),
        "Corrected u2 not in ker(D^2 psi_7)",
    )

    # Verify grad(psi_7) is constant on the entire 2-plane xi + a*corr_1 + b*corr_2
    # Variables: 0 to 6 = xi, 7 = a, 8 = b
    a_var, b_var = Poly.var(9, 7), Poly.var(9, 8)

    def lift9(p: Poly) -> Poly:
        return Poly(9, {mon + (0, 0): coeff for mon, coeff in p.terms.items()})

    plane_pt = [
        Poly.var(9, i) + a_var * lift9(corr_1[i]) + b_var * lift9(corr_2[i])
        for i in range(7)
    ]
    for i in range(7):
        require(
            (grad7[i].compose(plane_pt) - lift9(grad7[i])).is_zero(),
            f"grad7[{i}] not constant on affine 2-plane fiber",
        )

    # Verify rank(D^2 psi_7) == 5 at a generic rational point
    pt7 = [Fraction(2), Fraction(3), Fraction(5), Fraction(7), Fraction(11), Fraction(13), Fraction(17)]
    mat7 = [[hess7[i][j].eval_point(pt7) for j in range(7)] for i in range(7)]
    det7, rk7 = frac_det_and_rank(mat7)
    require(det7 == 0 and rk7 == 5, f"Expected rank 5 for psi_7, got {rk7}")

    # The quadric z = v t contains no affine 2-plane. A line with direction (dz, dv, dt) lies in
    # it iff dv dt = 0 and dz = v0 dt + t0 dv; for two directions also dv1 dt2 + dv2 dt1 = 0.
    # The identity (dv1 dt2)^2 = (dv1 dt2)(dv1 dt2 + dv2 dt1) - (dv1 dt1)(dv2 dt2) then forces
    # dv1 dt2 = dv2 dt1 = 0, so the (v, t)-projections are dependent and dz is determined by
    # them: affine subspaces of {z = v t} are at most lines, and those of {y = 0, z = v t} in C^7
    # have dimension at most 1 + 3 = 4 < 5 = n - 2.
    dv1, dt1, dv2, dt2 = [Poly.var(4, i) for i in range(4)]
    a = dv1 * dt2
    ident = a * a - (a * (dv1 * dt2 + dv2 * dt1) - (dv1 * dt1) * (dv2 * dt2))
    require(ident.is_zero(), "quadric 2-plane identity")
    v0, t0, dv, dt, s = [Poly.var(5, i) for i in range(5)]
    line = (v0 + s * dv) * (t0 + s * dt) - (v0 * t0 + s * (v0 * dt + t0 * dv))
    require(line == s * s * dv * dt, "line in z = v t: residual is s^2 dv dt")


# ---------------------------------------------------------------------------
# 5. Combinatorial verification of Theorem B and sharpness for k = n - 1
# ---------------------------------------------------------------------------


def verify_theorem_b_bounds() -> None:
    r"""Verify Theorem B's exact dimension bound, Corollary 1, n=4 rigidity, and sharpness."""
    for n in range(2, 31):
        for k in range(1, n):
            f = n - k  # fiber dimension
            # Exact rational lower bound: d >= f + (k - 1) / (f + 1)
            lb_exact = Fraction(f) + Fraction(k - 1, f + 1)
            # Ceiling of lb_exact
            num, den = lb_exact.numerator, lb_exact.denominator
            lb_ceil = (num + den - 1) // den

            if n <= 3 or k <= 2:
                # Corollary 1: lower bound exceeds n - 2, forcing Omega_sing = empty!
                require(
                    lb_ceil > n - 2,
                    f"Corollary 1 failed at n={n}, k={k}: lb={lb_ceil}, n-2={n-2}",
                )
            else:
                require(
                    lb_ceil <= n - 2,
                    f"Non-empty range expected for n={n}, k={k}: lb={lb_ceil}, n-2={n-2}",
                )

            if n == 4 and k == 3:
                require(
                    lb_exact == Fraction(2) and lb_ceil == 2 and n - 2 == 2,
                    "n=4, k=3 exact flatness rigidity check failed",
                )

            if k == n - 1 and n >= 4:
                # For k = n - 1, lb_exact = n / 2, lb_ceil = ceil(n / 2).
                require(lb_exact == Fraction(n, 2), f"n-k=1 formula mismatch at n={n}")
                require(lb_ceil == (n + 1) // 2, f"ceil(n/2) mismatch at n={n}")
                # Check that every integer d in [ceil(n/2), n - 2] is achieved by
                # psi_m (m = n - 1 - d >= 1) plus a = n - 2m - 2 >= 0 quadratic terms:
                for d in range(lb_ceil, n - 1):
                    m = n - 1 - d
                    a = n - 2 * m - 2
                    require(m >= 1 and a >= 0, f"Construction params invalid: n={n}, d={d}")
                    require(2 * m + 2 + a == n, "Dimension sum mismatch")
                    require(2 * m + 1 + a == k, "Rank sum mismatch")
                    require(m + 1 + a == d, "Singular dimension sum mismatch")


def main() -> None:
    r"""Run all exact verifications."""
    for m, r, full_det in [
        (1, 0, True),
        (1, 1, True),
        (1, 2, True),
        (2, 0, True),
        (2, 1, False),
        (3, 0, False),
    ]:
        verify_psi_mr(m, r, full_symbolic_det=full_det)
        print(f"[PASS] psi_({m},{r}): n={2*m+r+2}, k={2*m+r+1}, dim {{v=0}}={m+r+1}")
    verify_psi10_on_c4()
    print("[PASS] psi_(1,0) on C^4: second level-set branch at u = 0, y != 0 (excluded by Re x > 0)")
    verify_parabola_no_line()
    print("[PASS] parabola z + s^2 = 0 contains no line")
    for m, r in [(1, 1), (1, 2), (2, 1)]:
        verify_exponential_family(m, r)
        print(f"[PASS] exponential family ({m},{r}): kernel, fibres, cofactor determinant")
    verify_ruzhansky_7d_example()
    print("[PASS] seven-dimensional example: printed vectors fail, corrected kernel verified")
    verify_theorem_b_bounds()
    print("[PASS] Theorem B arithmetic for 2 <= n <= 30")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
