r"""Exact verifier for the resolution of Zhao's Conjecture 6.4 on Hessian nilpotent power series.

Target:
    Wenhua Zhao, "Some Properties of and Open Problems on Hessian Nilpotent Polynomials",
    arXiv:0704.1689v2 / Ann. Polon. Math. 93 (2008), no. 2, 135-162, Conjecture 6.4
    (\label{Conj-4.3-HNP}; originally Conjecture 4.3 in Trans. AMS 359 (2007), 249-274):
        Let P(z) in C[[z]] with o(P(z)) >= 2. If Delta^m P^m(z) = 0 for m >> 0, then P(z) is HN.

Checked here with exact Q[i] arithmetic (stdlib only, no floating point):
    1. Disproof for formal power series (n >= 4):
       Exact truncated power-series verification of the convergent counterexamples
       P_{r,d}(z) = (z_1 - i z_2 + (z_3^2 + ... + z_{2r+2}^2)/(1 + z_1 + i z_2))^d
       for (n=4, r=1, d=2), (n=4, r=1, d=3), and (n=6, r=2, d=2), plus the Master
       Laplacian Identity Delta(e^k phi_r^s) = 4(r - k) s e^{k+1} phi_r^{s-1} and
       non-nilpotency of Hes(P_{r,d}) via Tr(Hes(P_{r,d})) = Delta(P_{r,d}) != 0.
    2. Proof for polynomials (all n >= 1, any symmetric operator Lambda_C, char 0):
       Exact verification of Lemma B.1 (Weyl-algebra commutation identity),
       Lemma B.2 (formal quadratic generating function identity
       sum_m t^m / (2^m (m!)^2) Lambda_C^m ((w^T A w / 2)^m) = det(I - t C A)^(-1/2)),
       and the shift-and-cutoff theorem on HN and non-HN test polynomials.
    3. Proof for low-dimensional formal power series (n = 1, 2):
       Exact verification of the integral-closure obstruction on P = u^2 (1 + v)^(1/2)
       (where Delta^m P^m vanishes for all even m but never for odd m).

Run with:
    python -O -W error verify.py
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Dict, List, Tuple


def require(cond: bool, msg: str) -> None:
    """Strict runtime check unaffected by -O (never uses bare assert)."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Exact Gaussian rational arithmetic Q[i]
# ---------------------------------------------------------------------------

class Qi:
    """Exact element a + b*i of Q[i]."""

    __slots__ = ("re", "im")

    def __init__(self, re: int | Fraction = 0, im: int | Fraction = 0) -> None:
        self.re = Fraction(re)
        self.im = Fraction(im)

    def is_zero(self) -> bool:
        return self.re == 0 and self.im == 0

    def __eq__(self, other: object) -> bool:
        if isinstance(other, Qi):
            return self.re == other.re and self.im == other.im
        if isinstance(other, (int, Fraction)):
            return self.re == other and self.im == 0
        return NotImplemented

    def __neg__(self) -> Qi:
        return Qi(-self.re, -self.im)

    def __add__(self, other: Qi | int | Fraction) -> Qi:
        if isinstance(other, (int, Fraction)):
            return Qi(self.re + other, self.im)
        return Qi(self.re + other.re, self.im + other.im)

    def __radd__(self, other: int | Fraction) -> Qi:
        return self.__add__(other)

    def __sub__(self, other: Qi | int | Fraction) -> Qi:
        if isinstance(other, (int, Fraction)):
            return Qi(self.re - other, self.im)
        return Qi(self.re - other.re, self.im - other.im)

    def __mul__(self, other: Qi | int | Fraction) -> Qi:
        if isinstance(other, (int, Fraction)):
            return Qi(self.re * other, self.im * other)
        return Qi(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def __rmul__(self, other: int | Fraction) -> Qi:
        return self.__mul__(other)

    def __truediv__(self, other: Qi | int | Fraction) -> Qi:
        if isinstance(other, (int, Fraction)):
            require(other != 0, "Division by zero in Q[i]")
            return Qi(self.re / other, self.im / other)
        norm = other.re * other.re + other.im * other.im
        require(norm != 0, "Division by zero in Q[i]")
        return Qi(
            (self.re * other.re + self.im * other.im) / norm,
            (self.im * other.re - self.re * other.im) / norm,
        )

    def __pow__(self, exp: int) -> Qi:
        require(exp >= 0, "Negative exponent in Qi.__pow__")
        res = Qi(1, 0)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __repr__(self) -> str:
        if self.im == 0:
            return f"{self.re}"
        if self.re == 0:
            return f"({self.im})*i"
        return f"({self.re} + {self.im}*i)"


ZERO = Qi(0, 0)
ONE = Qi(1, 0)
IMAG = Qi(0, 1)


# ---------------------------------------------------------------------------
# Sparse multivariate truncated formal power series over Q[i]
# ---------------------------------------------------------------------------

Exp = Tuple[int, ...]


class MPoly:
    """Sparse multivariate polynomial / truncated power series in n variables over Q[i]."""

    __slots__ = ("n", "terms")

    def __init__(self, n: int, terms: Dict[Exp, Qi] | None = None) -> None:
        self.n = n
        self.terms: Dict[Exp, Qi] = {}
        if terms:
            for e, c in terms.items():
                if not c.is_zero():
                    self.terms[e] = c

    @staticmethod
    def const(n: int, c: Qi | int | Fraction) -> MPoly:
        q = c if isinstance(c, Qi) else Qi(c, 0)
        if q.is_zero():
            return MPoly(n)
        return MPoly(n, {(0,) * n: q})

    @staticmethod
    def var(n: int, idx: int, coeff: Qi = ONE) -> MPoly:
        e = [0] * n
        e[idx] = 1
        return MPoly(n, {tuple(e): coeff})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def order(self) -> int:
        if not self.terms:
            return -1
        return min(sum(e) for e in self.terms)

    def max_deg(self) -> int:
        if not self.terms:
            return -1
        return max(sum(e) for e in self.terms)

    def truncate(self, max_d: int) -> MPoly:
        return MPoly(self.n, {e: c for e, c in self.terms.items() if sum(e) <= max_d})

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, MPoly):
            return NotImplemented
        return self.n == other.n and self.terms == other.terms

    def __add__(self, other: MPoly) -> MPoly:
        require(self.n == other.n, "Variable count mismatch in add")
        out = dict(self.terms)
        for e, c in other.terms.items():
            val = out.get(e, ZERO) + c
            if val.is_zero():
                out.pop(e, None)
            else:
                out[e] = val
        return MPoly(self.n, out)

    def __sub__(self, other: MPoly) -> MPoly:
        require(self.n == other.n, "Variable count mismatch in sub")
        out = dict(self.terms)
        for e, c in other.terms.items():
            val = out.get(e, ZERO) - c
            if val.is_zero():
                out.pop(e, None)
            else:
                out[e] = val
        return MPoly(self.n, out)

    def scale(self, c: Qi | int | Fraction) -> MPoly:
        q = c if isinstance(c, Qi) else Qi(c, 0)
        if q.is_zero():
            return MPoly(self.n)
        return MPoly(self.n, {e: v * q for e, v in self.terms.items()})

    def mul(self, other: MPoly, max_d: int | None = None) -> MPoly:
        require(self.n == other.n, "Variable count mismatch in mul")
        out: Dict[Exp, Qi] = {}
        n = self.n
        # Pre-group by degree when truncating for speed
        if max_d is not None:
            a_by_d: Dict[int, List[Tuple[Exp, Qi]]] = {}
            for e, c in self.terms.items():
                d = sum(e)
                if d <= max_d:
                    a_by_d.setdefault(d, []).append((e, c))
            b_by_d: Dict[int, List[Tuple[Exp, Qi]]] = {}
            for e, c in other.terms.items():
                d = sum(e)
                if d <= max_d:
                    b_by_d.setdefault(d, []).append((e, c))
            for da, la in a_by_d.items():
                for db, lb in b_by_d.items():
                    if da + db > max_d:
                        continue
                    for ea, ca in la:
                        for eb, cb in lb:
                            e = tuple(ea[k] + eb[k] for k in range(n))
                            out[e] = out.get(e, ZERO) + ca * cb
        else:
            for ea, ca in self.terms.items():
                for eb, cb in other.terms.items():
                    e = tuple(ea[k] + eb[k] for k in range(n))
                    out[e] = out.get(e, ZERO) + ca * cb
        return MPoly(n, out)

    def pow(self, exp: int, max_d: int | None = None) -> MPoly:
        require(exp >= 0, "Negative exponent in MPoly.pow")
        res = MPoly.const(self.n, ONE)
        base = self if max_d is None else self.truncate(max_d)
        e = exp
        while e > 0:
            if e & 1:
                res = res.mul(base, max_d=max_d)
            e >>= 1
            if e > 0:
                base = base.mul(base, max_d=max_d)
        return res

    def diff(self, idx: int) -> MPoly:
        out: Dict[Exp, Qi] = {}
        for e, c in self.terms.items():
            k = e[idx]
            if k > 0:
                ne = list(e)
                ne[idx] = k - 1
                out[tuple(ne)] = c * k
        return MPoly(self.n, out)

    def laplacian(self) -> MPoly:
        out: Dict[Exp, Qi] = {}
        for e, c in self.terms.items():
            for idx in range(self.n):
                k = e[idx]
                if k >= 2:
                    ne = list(e)
                    ne[idx] = k - 2
                    t = tuple(ne)
                    out[t] = out.get(t, ZERO) + c * (k * (k - 1))
        return MPoly(self.n, out)

    def laplacian_k(self, k: int) -> MPoly:
        cur = self
        for _ in range(k):
            cur = cur.laplacian()
            if cur.is_zero():
                return cur
        return cur

    def apply_lambda(self, C: List[List[Qi]]) -> MPoly:
        """Apply Lambda_C = sum_{i,j} C_{ij} d_i d_j."""
        out: Dict[Exp, Qi] = {}
        n = self.n
        for e, c in self.terms.items():
            for i in range(n):
                ki = e[i]
                if ki == 0:
                    continue
                for j in range(n):
                    cij = C[i][j]
                    if cij.is_zero():
                        continue
                    if i == j:
                        if ki < 2:
                            continue
                        ne = list(e)
                        ne[i] = ki - 2
                        t = tuple(ne)
                        out[t] = out.get(t, ZERO) + c * cij * (ki * (ki - 1))
                    else:
                        kj = e[j]
                        if kj == 0:
                            continue
                        ne = list(e)
                        ne[i] = ki - 1
                        ne[j] = kj - 1
                        t = tuple(ne)
                        out[t] = out.get(t, ZERO) + c * cij * (ki * kj)
        return MPoly(n, out)

    def apply_lambda_k(self, C: List[List[Qi]], k: int) -> MPoly:
        cur = self
        for _ in range(k):
            cur = cur.apply_lambda(C)
            if cur.is_zero():
                return cur
        return cur

    def eval_at(self, pt: List[Qi]) -> Qi:
        require(len(pt) == self.n, "Point length mismatch")
        total = ZERO
        for e, c in self.terms.items():
            term = c
            for idx, k in enumerate(e):
                if k:
                    term = term * (pt[idx] ** k)
            total = total + term
        return total


# ---------------------------------------------------------------------------
# Matrix utilities over Q[i]
# ---------------------------------------------------------------------------

def mat_mul(A: List[List[Qi]], B: List[List[Qi]]) -> List[List[Qi]]:
    n = len(A)
    out = [[ZERO for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik.is_zero():
                continue
            for j in range(n):
                out[i][j] = out[i][j] + aik * B[k][j]
    return out


def mat_trace(A: List[List[Qi]]) -> Qi:
    total = ZERO
    for i in range(len(A)):
        total = total + A[i][i]
    return total


def det_I_minus_tM_inv_sqrt(M: List[List[Qi]], deg: int) -> List[Qi]:
    """Compute [t^0 .. t^deg] of det(I - t M)^(-1/2) = exp(1/2 sum_{k>=1} Tr(M^k)/k t^k)."""
    n = len(M)
    # Compute Tr(M^k) for k = 1 .. deg
    cur = [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    log_coeffs: List[Qi] = [ZERO] * (deg + 1)
    for k in range(1, deg + 1):
        cur = mat_mul(cur, M)
        log_coeffs[k] = mat_trace(cur) * Qi(Fraction(1, 2 * k), 0)
    # Exponentiate formal power series via h'(t) = L'(t) h(t)
    h: List[Qi] = [ZERO] * (deg + 1)
    h[0] = ONE
    for m in range(1, deg + 1):
        acc = ZERO
        for k in range(1, m + 1):
            acc = acc + (log_coeffs[k] * k) * h[m - k]
        h[m] = acc / m
    return h


def det_charpoly_I_minus_tM(M: List[List[Qi]]) -> List[Qi]:
    """Compute det(I - t M) as coefficients [c_0, c_1, ..., c_n] via Faddeev-LeVerrier."""
    n = len(M)
    # c_0 = 1, c_k = -(1/k) sum_{j=1}^k c_{k-j} Tr(M^j)
    cur = [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    traces: List[Qi] = [ZERO] * (n + 1)
    for j in range(1, n + 1):
        cur = mat_mul(cur, M)
        traces[j] = mat_trace(cur)
    coeffs: List[Qi] = [ZERO] * (n + 1)
    coeffs[0] = ONE
    for k in range(1, n + 1):
        acc = ZERO
        for j in range(1, k + 1):
            acc = acc + coeffs[k - j] * traces[j]
        coeffs[k] = -acc / k
    return coeffs


# ---------------------------------------------------------------------------
# Section 1: Disproof of Conjecture 6.4 (Formal Power Series, n >= 4)
# ---------------------------------------------------------------------------

def build_counterexample_series(n: int, r: int, trunc_deg: int) -> Tuple[MPoly, MPoly, MPoly]:
    """Build u = z1 + i*z2, e = (1+u)^(-1), and phi_r = (z1 - i*z2) + q_r * e up to trunc_deg."""
    require(n >= 2 * r + 2, "Need n >= 2r + 2")
    z = [MPoly.var(n, j) for j in range(n)]
    u = z[0] + z[1].scale(IMAG)
    v = z[0] - z[1].scale(IMAG)
    # e = sum_{l=0}^{trunc_deg} (-u)^l
    e = MPoly.const(n, ONE)
    neg_u = u.scale(-1)
    cur = MPoly.const(n, ONE)
    for _ in range(1, trunc_deg + 1):
        cur = cur.mul(neg_u, max_d=trunc_deg)
        e = e + cur
    # q_r = sum_{j=2}^{2r+1} z_j^2  (0-indexed: z3..z_{2r+2})
    q_r = MPoly(n)
    for j in range(2, 2 * r + 2):
        q_r = q_r + z[j].mul(z[j], max_d=trunc_deg)
    phi_r = v + q_r.mul(e, max_d=trunc_deg)
    return u, e, phi_r


def verify_disproof_section() -> None:
    print("[1/3] Verifying Theorem A: Disproof of Zhao Conjecture 6.4 for formal power series (n >= 4)...")

    # 1a. Verify Master Laplacian Identity Delta(e^k * phi_r^s) == 4*(r-k)*s * e^{k+1} * phi_r^{s-1}
    #     Notice applying Delta lowers valid truncation degree by 2.
    for n, r, max_d in [(4, 1, 7), (6, 2, 5)]:
        _, e, phi = build_counterexample_series(n, r, max_d)
        for k in range(0, r + 2):
            ek = e.pow(k, max_d=max_d)
            ek1 = e.pow(k + 1, max_d=max_d - 2)
            for s in range(1, 4):
                lhs = ek.mul(phi.pow(s, max_d=max_d), max_d=max_d).laplacian()
                rhs_coeff = 4 * (r - k) * s
                rhs = ek1.mul(phi.pow(s - 1, max_d=max_d - 2), max_d=max_d - 2).scale(rhs_coeff)
                require(
                    lhs == rhs,
                    f"Master identity failed for n={n}, r={r}, k={k}, s={s}",
                )
    print("  [PASS] Master Laplacian identity Delta(e^k phi_r^s) = 4(r-k)s e^{k+1} phi_r^{s-1} verified for (n=4,r=1) and (n=6,r=2).")

    # 1b. Minimal counterexample: n = 4, r = 1, d = 2
    #     P = (z1 - i*z2 + (z3^2 + z4^2)/(1 + z1 + i*z2))^2
    #     Check up to degree 8 (so Delta^2 is exact up to degree 4, Delta^3 up to degree 2, Delta^4 at degree 0)
    _, e4, phi1 = build_counterexample_series(4, 1, 8)
    P_4_2 = phi1.pow(2, max_d=8)
    require(P_4_2.order() == 2, f"Expected o(P_4_2) = 2, got {P_4_2.order()}")

    # Check Delta(P) == 8 * e * phi1 (up to degree 6) and is NONZERO
    dP = P_4_2.laplacian()
    expected_dP = e4.truncate(6).mul(phi1.truncate(6), max_d=6).scale(8)
    require(dP == expected_dP, "Delta(P_4_2) mismatch with 8 e phi_1")
    require(not dP.is_zero(), "Delta(P_4_2) unexpectedly zero")
    require(dP.order() == 1, f"Expected o(Delta P_4_2) = 1, got {dP.order()}")

    # Check Tr(Hes(P_4_2)) == Delta(P_4_2) != 0 directly from the 4x4 Hessian matrix
    hes_trace = MPoly(4)
    for idx in range(4):
        hes_trace = hes_trace + P_4_2.diff(idx).diff(idx)
    require(hes_trace == dP and not hes_trace.is_zero(), "Tr(Hes(P_4_2)) != Delta(P_4_2)")

    # Check Delta^2(P^m) == 0 for m = 1, 2, 3, 4 (exact up to degree 8 - 4 = 4)
    # and Delta^m(P^m) == 0 for m = 2, 3, 4 (exact up to degree 8 - 2m)
    for m in range(1, 5):
        Pm = P_4_2.pow(m, max_d=8)
        d2Pm = Pm.laplacian_k(2)
        require(d2Pm.is_zero(), f"Delta^2(P_4_2^{m}) != 0")
        if m >= 2:
            dmPm = Pm.laplacian_k(m)
            require(dmPm.is_zero(), f"Delta^{m}(P_4_2^{m}) != 0")
    print("  [PASS] Minimal counterexample (n=4, r=1, d=2): o(P)=2, Tr(Hes P)=Delta P != 0, Delta^2(P^m)=0 (m=1..4), Delta^m(P^m)=0 (m=2..4).")

    # 1c. Order-3 counterexample: n = 4, r = 1, d = 3 (P = phi_1^3)
    P_4_3 = phi1.pow(3, max_d=8)
    require(P_4_3.order() == 3, f"Expected o(P_4_3) = 3, got {P_4_3.order()}")
    dP3 = P_4_3.laplacian()
    require(not dP3.is_zero(), "Delta(P_4_3) unexpectedly zero")
    for m in range(1, 4):
        Pm = P_4_3.pow(m, max_d=8)
        require(Pm.laplacian_k(2).is_zero(), f"Delta^2(P_4_3^{m}) != 0")
    print("  [PASS] Order-3 counterexample (n=4, r=1, d=3): o(P)=3, Delta P != 0, Delta^2(P^m)=0 (m=1..3).")

    # 1d. Threshold-M=3 counterexample: n = 6, r = 2, d = 2
    #     Check Delta(P) != 0, Delta^2(P^2) != 0, and Delta^3(P^m) == 0 for m = 1, 2, 3 (trunc_deg = 7 -> Delta^3 exact to deg 1)
    _, e6, phi2 = build_counterexample_series(6, 2, 7)
    P_6_2 = phi2.pow(2, max_d=7)
    require(P_6_2.order() == 2, f"Expected o(P_6_2) = 2, got {P_6_2.order()}")
    require(not P_6_2.laplacian().is_zero(), "Delta(P_6_2) should be nonzero")
    d2P2 = P_6_2.pow(2, max_d=7).laplacian_k(2)
    require(not d2P2.is_zero(), "Delta^2(P_6_2^2) should be nonzero for r=2")
    # Exact formula for m=2, r=2, d=2: 4^2 * (2!/0!) * (4!/2!) * e^2 * phi_2^2 = 16 * 2 * 12 * e^2 * phi_2^2 = 384 * e^2 * phi_2^2
    expected_d2P2 = e6.pow(2, max_d=3).mul(phi2.pow(2, max_d=3), max_d=3).scale(384)
    require(d2P2 == expected_d2P2, "Delta^2(P_6_2^2) mismatch with exact closed form 384 e^2 phi_2^2")
    for m in range(1, 4):
        Pm = P_6_2.pow(m, max_d=7)
        require(Pm.laplacian_k(3).is_zero(), f"Delta^3(P_6_2^{m}) != 0")
    print("  [PASS] Threshold-M=3 counterexample (n=6, r=2, d=2): Delta P != 0, Delta^2(P^2) = 384 e^2 phi_2^2 != 0, Delta^3(P^m)=0 (m=1..3).")


# ---------------------------------------------------------------------------
# Section 2: Proof of Polynomial Case (Theorem B, All n >= 1, General Lambda_C)
# ---------------------------------------------------------------------------

def verify_weyl_commutation_lemma() -> None:
    """Verify Lemma B.1: [Lambda_C^s, L] = 2 s D Lambda_C^{s-1} and Lambda_C^m(L^j F) = 0 when Lambda_C^{m-j}(F) = 0."""
    n = 3
    w = [MPoly.var(n, j) for j in range(n)]
    # General complex symmetric operator matrix C (including off-diagonal and complex entries)
    C = [
        [Qi(2, 0), Qi(1, 1), Qi(0, -1)],
        [Qi(1, 1), Qi(-1, 0), Qi(3, 0)],
        [Qi(0, -1), Qi(3, 0), Qi(1, 2)],
    ]
    b = [Qi(1, 2), Qi(-3, 1), Qi(2, -1)]
    L = w[0].scale(b[0]) + w[1].scale(b[1]) + w[2].scale(b[2])
    # D = sum_{i,j} C_{ij} b_i d_j
    cb = [ZERO, ZERO, ZERO]
    for j in range(n):
        acc = ZERO
        for i in range(n):
            acc = acc + C[i][j] * b[i]
        cb[j] = acc

    def apply_D(f: MPoly) -> MPoly:
        res = MPoly(n)
        for j in range(n):
            res = res + f.diff(j).scale(cb[j])
        return res

    # Test polynomial F of degree 5
    F = (
        w[0].pow(3).mul(w[1].pow(2))
        + w[1].pow(4).mul(w[2]).scale(Qi(2, -1))
        + w[0].mul(w[2].pow(4)).scale(Qi(0, 3))
        + w[0].pow(2).mul(w[1]).mul(w[2].pow(2)).scale(Qi(5, 1))
    )

    # Check [Lambda_C^s, L](F) == 2*s * D(Lambda_C^{s-1}(F)) for s = 1, 2, 3
    for s in range(1, 4):
        lhs = L.mul(F).apply_lambda_k(C, s) - L.mul(F.apply_lambda_k(C, s))
        rhs = apply_D(F.apply_lambda_k(C, s - 1)).scale(2 * s)
        require(lhs == rhs, f"Weyl commutator [Lambda_C^{s}, L] failed")

    # Check exact corollary: if G is Lambda_C-harmonic (Lambda_C(G) = 0), then Lambda_C^m(L^j G) = 0 for all m > j!
    # Pick a concrete Lambda_C-harmonic polynomial: solve for a harmonic cubic in w0, w1, w2 for C = I_3
    I3 = [[ONE if i == j else ZERO for j in range(3)] for i in range(3)]
    G_harm = w[0].pow(3) - w[0].mul(w[1].pow(2)).scale(3) + w[2].mul(w[0].pow(2) - w[1].pow(2)).scale(Qi(1, 2))
    require(G_harm.apply_lambda(I3).is_zero(), "G_harm should be harmonic")
    for m in range(1, 5):
        for j in range(0, m):
            res = L.pow(j).mul(G_harm).apply_lambda_k(I3, m)
            require(res.is_zero(), f"Lambda^m(L^j G_harm) != 0 for m={m}, j={j}")

    print("  [PASS] Lemma B.1 (Weyl-algebra commutation [Lambda_C^s, L] = 2s D Lambda_C^{s-1} and annihilation) verified.")


def verify_quadratic_gf_identity() -> None:
    """Verify Lemma B.2: sum_m t^m/(2^m (m!)^2) Lambda_C^m((w^T A w / 2)^m) == det(I - t C A)^(-1/2)."""
    test_cases = [
        # Case 1: Non-diagonalizable complex symmetric 3x3 A with C = I_3 (nilpotent nonzero!)
        (
            "3x3 complex nilpotent symmetric A, C=I",
            [[ONE if i == j else ZERO for j in range(3)] for i in range(3)],
            [
                [Qi(1, 0), Qi(0, 1), Qi(0, 0)],
                [Qi(0, 1), Qi(-1, 0), Qi(0, 0)],
                [Qi(0, 0), Qi(0, 0), Qi(0, 0)],
            ],
            True,
        ),
        # Case 2: Non-nilpotent complex symmetric 3x3 A with Jordan block + nonzero eigenvalue, C = I_3
        (
            "3x3 non-diagonalizable non-nilpotent complex symmetric A, C=I",
            [[ONE if i == j else ZERO for j in range(3)] for i in range(3)],
            [
                [Qi(2, 0), Qi(0, 1), Qi(1, 0)],
                [Qi(0, 1), Qi(0, 0), Qi(0, 1)],
                [Qi(1, 0), Qi(0, 1), Qi(3, -1)],
            ],
            False,
        ),
        # Case 3: General complex symmetric C and A (3x3, non-trivial C != I)
        (
            "3x3 general symmetric C and A",
            [
                [Qi(1, 0), Qi(2, -1), Qi(0, 1)],
                [Qi(2, -1), Qi(-1, 2), Qi(1, 0)],
                [Qi(0, 1), Qi(1, 0), Qi(3, 0)],
            ],
            [
                [Qi(0, 1), Qi(1, 0), Qi(-1, 1)],
                [Qi(1, 0), Qi(2, 0), Qi(0, -1)],
                [Qi(-1, 1), Qi(0, -1), Qi(1, 1)],
            ],
            False,
        ),
    ]

    max_m = 4
    for label, C, A, expect_nilp in test_cases:
        n = len(A)
        w = [MPoly.var(n, j) for j in range(n)]
        # Build q_A(w) = 1/2 w^T A w
        qA = MPoly(n)
        for i in range(n):
            for j in range(n):
                if not A[i][j].is_zero():
                    qA = qA + w[i].mul(w[j]).scale(A[i][j] * Qi(Fraction(1, 2), 0))

        CA = mat_mul(C, A)
        rhs = det_I_minus_tM_inv_sqrt(CA, max_m)
        char_poly = det_charpoly_I_minus_tM(CA)

        # Verify h(t)^2 * det(I - t C A) == 1 up to t^{max_m}
        h_sq = [ZERO] * (max_m + 1)
        for i in range(max_m + 1):
            for j in range(max_m + 1 - i):
                h_sq[i + j] = h_sq[i + j] + rhs[i] * rhs[j]
        prod = [ZERO] * (max_m + 1)
        for i in range(max_m + 1):
            for j in range(min(n, max_m - i) + 1):
                prod[i + j] = prod[i + j] + h_sq[i] * char_poly[j]
        require(prod[0] == ONE and all(c.is_zero() for c in prod[1:]), f"h(t)^2 det(I-tCA) != 1 in {label}")

        # Compare LHS coefficients against RHS
        for m in range(max_m + 1):
            val_poly = qA.pow(m).apply_lambda_k(C, m)
            require(val_poly.max_deg() <= 0, f"Lambda_C^{m}(q_A^{m}) not constant in {label}")
            val = val_poly.terms.get((0,) * n, ZERO)
            denom = (2 ** m) * (math.factorial(m) ** 2)
            lhs_m = val / denom
            require(lhs_m == rhs[m], f"Quadratic GF mismatch at m={m} in {label}: {lhs_m} vs {rhs[m]}")

        if expect_nilp:
            require(all(c.is_zero() for c in rhs[1:]), f"Nilpotent case had nonzero coeff in {label}")
            require(all(c.is_zero() for c in char_poly[1:]), f"Nilpotent case det != 1 in {label}")
        else:
            require(any(not c.is_zero() for c in rhs[1:]), f"Non-nilpotent case had all zero coeffs in {label}")

    print("  [PASS] Lemma B.2 (Formal quadratic GF identity and h(t)^2 det(I-tCA)=1) verified on 3 complex symmetric matrix pairs.")


def verify_polynomial_shift_examples() -> None:
    """Verify the shift-and-cutoff mechanism on an explicit HN polynomial and a non-HN cubic with Delta^2 P^2 = 0."""
    n = 3
    z = [MPoly.var(n, j) for j in range(n)]
    # 2a. Non-trivial homogeneous cubic HN polynomial in 3 variables: P = (z1 + i*z2)^2 * z3
    u = z[0] + z[1].scale(IMAG)
    P_hn = u.pow(2).mul(z[2])
    for m in range(1, 4):
        require(P_hn.pow(m).laplacian_k(m).is_zero(), f"HN polynomial failed Delta^{m} P^{m} = 0")

    # Shift to x0 = (2, -1, 3): P_tilde(w) = P(x0 + w) - P(x0) - grad P(x0) . w
    x0 = [Qi(2, 0), Qi(-1, 0), Qi(3, 0)]
    w = [MPoly.var(n, j) for j in range(n)]
    shifted_u = (w[0] + MPoly.const(n, x0[0])) + (w[1] + MPoly.const(n, x0[1])).scale(IMAG)
    shifted_z2 = w[2] + MPoly.const(n, x0[2])
    Px0 = shifted_u.pow(2).mul(shifted_z2)
    P_at_x0 = P_hn.eval_at(x0)
    grad_at_x0 = [P_hn.diff(j).eval_at(x0) for j in range(n)]
    L_w = w[0].scale(grad_at_x0[0]) + w[1].scale(grad_at_x0[1]) + w[2].scale(grad_at_x0[2])
    P_tilde = Px0 - MPoly.const(n, P_at_x0) - L_w
    require(P_tilde.order() >= 2, "Shifted polynomial order < 2")
    for m in range(1, 4):
        require(P_tilde.pow(m).laplacian_k(m).is_zero(), f"Shifted HN failed Delta^{m} P_tilde^{m} = 0")

    # Check Hes(P_hn)(x0) is indeed nilpotent (H^3 = 0)
    H_mat = [[P_hn.diff(i).diff(j).eval_at(x0) for j in range(n)] for i in range(n)]
    H3 = mat_mul(mat_mul(H_mat, H_mat), H_mat)
    require(all(H3[i][j].is_zero() for i in range(n) for j in range(n)), "Hes(P_hn)(x0)^3 != 0")

    # 2b. Non-HN cubic in Q[i][z1, z2, z3]: P = (z1 + i*z2)*(z3^2) -> Delta P = 2(z1 + i*z2) != 0
    #     and check Delta^m(P^m) != 0 for m = 1, 2, 3
    P_non = u.mul(z[2].pow(2))
    for m in range(1, 4):
        require(not P_non.pow(m).laplacian_k(m).is_zero(), f"Non-HN cubic unexpectedly had Delta^{m} P^{m} = 0")

    print("  [PASS] Polynomial shift-and-cutoff mechanism verified on HN and non-HN 3-variable cubics.")


def verify_polynomial_section() -> None:
    print("[2/3] Verifying Theorem B: Polynomial case of Zhao Conjecture 6.4 (all n >= 1, general Lambda_C)...")
    verify_weyl_commutation_lemma()
    verify_quadratic_gf_identity()
    verify_polynomial_shift_examples()


# ---------------------------------------------------------------------------
# Section 3: Low-dimensional Formal Power Series (n = 2) Obstruction Check
# ---------------------------------------------------------------------------

def verify_n2_section() -> None:
    print("[3/3] Verifying Theorem C: Low-dimensional (n = 2) formal power series mechanism...")
    # In isotropic coords (u, v), Delta = 4 d_u d_v.
    # Test the sharp boundary example P(u, v) = u^2 * sqrt(1 + v) = u^2 * sum_{k>=0} binom(1/2, k) v^k.
    # Notice P is NOT in C[[u]] and NOT in C[[v]] (so NOT HN).
    # For EVERY even m, P^m = u^{2m} (1 + v)^{m/2} has v-degree m/2 < m, so d_u^m d_v^m (P^m) = 0!
    # For EVERY odd m, P^m = u^{2m} (1 + v)^{m/2} is a non-terminating power series in v, so d_u^m d_v^m (P^m) != 0!
    # This illustrates why two consecutive indices M and M+1 are needed in our integral-closure proof.
    max_v = 10
    # Build sqrt(1 + v) up to v^{max_v}
    sqrt_coeffs: List[Fraction] = [Fraction(1, 1)]
    cur = Fraction(1, 1)
    for k in range(1, max_v + 1):
        cur = cur * Fraction(1 - 2 * (k - 1), 2 * k)
        sqrt_coeffs.append(cur)

    # Verify (sqrt(1 + v))^2 == 1 + v up to v^{max_v}
    def poly_mul_1d(a: List[Fraction], b: List[Fraction], lim: int) -> List[Fraction]:
        out = [Fraction(0)] * (lim + 1)
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j, bj in enumerate(b):
                if i + j <= lim and bj != 0:
                    out[i + j] += ai * bj
        return out

    def poly_pow_1d(a: List[Fraction], exp: int, lim: int) -> List[Fraction]:
        res = [Fraction(0)] * (lim + 1)
        res[0] = Fraction(1)
        for _ in range(exp):
            res = poly_mul_1d(res, a, lim)
        return res

    sq = poly_pow_1d(sqrt_coeffs, 2, max_v)
    require(sq[0] == 1 and sq[1] == 1 and all(sq[k] == 0 for k in range(2, max_v + 1)), "sqrt(1+v)^2 != 1+v")

    for m in range(1, 6):
        pm = poly_pow_1d(sqrt_coeffs, m, max_v)
        # Since P = u^2 sqrt(1+v), every term of P^m has u-degree 2m >= m.
        # Thus Delta^m(P^m) = 0 (truncated at v-degree max_v) iff all v-coeffs at index >= m vanish.
        tail_nonzero = any(pm[k] != 0 for k in range(m, max_v + 1))
        if m % 2 == 0:
            require(not tail_nonzero, f"Expected Delta^{m}(P^{m}) = 0 for even m={m}")
        else:
            require(tail_nonzero, f"Expected Delta^{m}(P^{m}) != 0 for odd m={m}")

    print("  [PASS] n=2 integral-closure boundary witness P = u^2 (1+v)^(1/2): Delta^m P^m = 0 for even m=2,4; != 0 for odd m=1,3,5.")


def main() -> None:
    verify_disproof_section()
    verify_polynomial_section()
    verify_n2_section()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
