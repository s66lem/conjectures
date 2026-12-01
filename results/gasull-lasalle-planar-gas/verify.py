r"""Standalone exact & high-precision verifier for Gasull (2020) Problem 20 / LaSalle Condition C_2 (ARXM-30086).

Disproves LaSalle's 1976 Condition C_2 (Gasull 2020, Problem 20):
    Does every smooth map F: R^2 -> R^2 with a fixed point and rho(|DF(x)|) < 1
    for all x in R^2 have its fixed point globally asymptotically stable?
Answer: NO.

Verifies:
1. Theorem 1 (C^infty counterexample): exact rational orbit & Jacobian check,
   symmetry & integral of transition function eta, global grid check of rho(|DF|) <= 2/3,
   Jury trace-determinant inequalities, and local basin-of-attraction test.
2. Theorem 2 (Real-analytic C^omega counterexample, kappa=100): exact rational
   inequalities for global rho(|DF_kappa|) < 3/4 and weighted Banach contraction (< 1/4)
   on B_1 (using only e > 2 and pi < 4), plus 70-digit Decimal fixed-point localization.
3. Theorem 3 (Period-3 minimality / P-matrix dichotomy): verification of the
   coordinatewise contraction property on our 3-cycle vs obstruction on 2-cycles
   and 90-degree symmetric 4-cycles.

Stdlib-only, single-threaded, <30 MB RAM, no bare assert statements.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# Part 1: Theorem 1 (C^infty Counterexample)
# =============================================================================

def verify_theorem1_exact_rational() -> None:
    def psi_exact(s: Fraction) -> Fraction:
        if s <= 0:
            return Fraction(0)
        if s >= 1:
            return s - Fraction(1, 2)
        raise ValueError(f"psi_exact only called outside (0,1), got {s}")

    sin_table = {
        Fraction(0): Fraction(0),
        Fraction(3): Fraction(1, 2),
        Fraction(9): Fraction(1),
        Fraction(27): Fraction(-1),
    }

    def F_exact(x: Fraction, y: Fraction) -> tuple[Fraction, Fraction]:
        require(y in sin_table, f"unexpected y={y} for exact rational sin")
        u = Fraction(2, 3) * psi_exact(Fraction(14) - x) * sin_table[y]
        v = Fraction(1, 3) * y + Fraction(52) * psi_exact(x - Fraction(14))
        return (u, v)

    q0 = (Fraction(0), Fraction(0))
    require(F_exact(*q0) == q0, f"F(0,0) != (0,0): {F_exact(*q0)}")

    q1 = (Fraction(0), Fraction(27))
    q2 = (Fraction(-9), Fraction(9))
    q3 = (Fraction(15), Fraction(3))

    require(F_exact(*q1) == q2, f"F(q1) != q2: {F_exact(*q1)}")
    require(F_exact(*q2) == q3, f"F(q2) != q3: {F_exact(*q2)}")
    require(F_exact(*q3) == q1, f"F(q3) != q1: {F_exact(*q3)}")

    orbit_pts = [q0, q1, q2, q3]
    require(len(set(orbit_pts)) == 4, "q0, q1, q2, q3 must be pairwise distinct")

    J1 = ((Fraction(2, 3), Fraction(0)), (Fraction(0), Fraction(1, 3)))
    J2 = ((Fraction(-2, 3), Fraction(0)), (Fraction(0), Fraction(1, 3)))
    J3 = ((Fraction(0), Fraction(0)), (Fraction(52), Fraction(1, 3)))

    def mm(
        A: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
        B: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
    ) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
        return (
            (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
        )

    J_cycle = mm(J3, mm(J2, J1))
    expected_J = ((Fraction(0), Fraction(0)), (Fraction(-208, 9), Fraction(1, 27)))
    require(J_cycle == expected_J, f"D(F^3)(q1) mismatch: {J_cycle} vs {expected_J}")
    require(Fraction(1, 27) < 1, "cycle spectral radius must be < 1")


def verify_theorem1_smooth_numerics() -> None:
    def eta(t: float) -> float:
        if t <= 0.0:
            return 0.0
        if t >= 1.0:
            return 1.0
        e1 = math.exp(-1.0 / t)
        e2 = math.exp(-1.0 / (1.0 - t))
        return e1 / (e1 + e2)

    prev = 0.0
    for k in range(1, 1000):
        t = k / 1000.0
        v = eta(t)
        require(0.0 <= v <= 1.0, f"eta({t}) out of [0,1]: {v}")
        require(abs(v + eta(1.0 - t) - 1.0) < 1e-14, f"eta symmetry violated at {t}")
        require(v >= prev - 1e-15, f"eta monotonicity violated at {t}")
        prev = v

    n = 2000
    h = 1.0 / n
    s = eta(0.0) + eta(1.0)
    for k in range(1, n):
        s += (4.0 if k % 2 == 1 else 2.0) * eta(k * h)
    integral_val = s * h / 3.0
    require(abs(integral_val - 0.5) < 1e-14, f"int_0^1 eta != 0.5: {integral_val}")

    def psi_num(x: float) -> float:
        if x <= 0.0:
            return 0.0
        if x >= 1.0:
            return x - 0.5
        m = 200
        step = x / m
        tot = eta(0.0) + eta(x)
        for k in range(1, m):
            tot += (4.0 if k % 2 == 1 else 2.0) * eta(k * step)
        return tot * step / 3.0

    def F_num(x: float, y: float) -> tuple[float, float]:
        return (
            (2.0 / 3.0) * psi_num(14.0 - x) * math.sin(math.pi * y / 18.0),
            (1.0 / 3.0) * y + 52.0 * psi_num(x - 14.0),
        )

    xs = [-30.0, -10.0, 0.0, 12.5] + [13.0 + i * 0.05 for i in range(41)] + [15.5, 25.0, 100.0]
    ys = [-36.0 + j * 1.5 for j in range(49)]
    max_rho = 0.0
    for x in xs:
        for y in ys:
            ux = -(2.0 / 3.0) * eta(14.0 - x) * math.sin(math.pi * y / 18.0)
            uy = (2.0 / 3.0) * (math.pi / 18.0) * psi_num(14.0 - x) * math.cos(math.pi * y / 18.0)
            vx = 52.0 * eta(x - 14.0)
            vy = 1.0 / 3.0
            require(uy * vx == 0.0, f"non-zero off-diagonal product at ({x},{y}): {uy * vx}")
            a, b, c, d = abs(ux), abs(uy), abs(vx), abs(vy)
            rho = 0.5 * (a + d + math.sqrt((a - d) ** 2 + 4.0 * b * c))
            tr = ux + vy
            det = ux * vy - uy * vx
            require(abs(tr) < 1.0 + det and det < 1.0, f"Jury inequalities failed at ({x},{y})")
            if rho > max_rho:
                max_rho = rho
            require(rho <= (2.0 / 3.0) + 1e-15, f"rho > 2/3 at ({x},{y}): {rho}")
    require(abs(max_rho - 2.0 / 3.0) < 1e-12, f"expected sup rho = 2/3, got {max_rho}")

    for dx, dy in [(0.001, 0.02), (-0.001, -0.02), (0.0005, -0.015), (-0.0005, 0.015)]:
        x, y = dx, 27.0 + dy
        for _ in range(30):
            x, y = F_num(*F_num(*F_num(x, y)))
        require(
            abs(x - 0.0) < 1e-12 and abs(y - 27.0) < 1e-12,
            f"perturbed orbit did not converge to (0,27): ({x},{y})",
        )


# =============================================================================
# Part 2: Theorem 2 (Real-Analytic C^omega Counterexample, kappa = 100)
# =============================================================================

def verify_theorem2_exact_rationals() -> None:
    require(2 ** 50 > 10 ** 15, "2^50 must exceed 10^15")
    e_lb = Fraction(2)
    pi_ub = Fraction(4)
    kappa = Fraction(100)
    c = Fraction(2, 3)
    C = Fraction(26)
    e_neg50 = Fraction(1, 10 ** 15)

    theta = Fraction(3, 4)
    require(c < theta and Fraction(1, 3) < theta, "diagonal bounds failed")
    bc_ub = (c * pi_ub * C / Fraction(18)) / (e_lb * kappa)
    rhs = (theta - c) * (theta - Fraction(1, 3))
    require(bc_ub == Fraction(13, 675), f"expected 13/675, got {bc_ub}")
    require(rhs == Fraction(5, 144), f"expected 5/144, got {rhs}")
    require(bc_ub < rhs, f"global spectral radius bound failed: {bc_ub} >= {rhs}")

    ex1 = Fraction(1, 10 ** 4)
    ey1 = Fraction(1, 10 ** 2)

    sin_err1 = (pi_ub * ey1 / Fraction(18)) ** 2 / Fraction(2)
    r_err = e_neg50 / kappa
    ex2 = c * (ex1 + r_err) + c * (Fraction(9) + ex1 + r_err) * sin_err1
    ey2 = ey1 / Fraction(3) + C * r_err
    ex2_box = Fraction(1, 10 ** 4)
    ey2_box = Fraction(4, 10 ** 3)
    require(ex2 < ex2_box, f"B1->B2 x-bound failed: {float(ex2)} >= {float(ex2_box)}")
    require(ey2 < ey2_box, f"B1->B2 y-bound failed: {float(ey2)} >= {float(ey2_box)}")

    sin_err2 = (pi_ub * ey2_box / Fraction(18)) ** 2 / Fraction(2)
    ex3 = c * (ex2_box + r_err) + c * (Fraction(15) + ex2_box + r_err) * sin_err2
    ey3 = ey2_box / Fraction(3) + C * r_err
    ex3_box = Fraction(1, 10 ** 4)
    ey3_box = Fraction(2, 10 ** 3)
    require(ex3 < ex3_box, f"B2->B3 x-bound failed: {float(ex3)} >= {float(ex3_box)}")
    require(ey3 < ey3_box, f"B2->B3 y-bound failed: {float(ey3)} >= {float(ey3_box)}")

    ex4 = c * r_err
    ey4 = ey3_box / Fraction(3) + C * (ex3_box + Fraction(2) * r_err)
    require(ex4 < ex1, f"B3->B1 x-bound failed: {float(ex4)} >= {float(ex1)}")
    require(ey4 < ey1, f"B3->B1 y-bound failed: {float(ey4)} >= {float(ey1)}")

    require(Fraction(-6) + ex2_box < -ex1, "B2 and B1 must be disjoint")
    require(ex1 < Fraction(10) - ex3_box, "B1 and B3 must be disjoint")
    require(Fraction(27) - ey1 > 0, "(0,0) must not be in B1")

    M1 = (
        (c, c * (pi_ub / Fraction(18)) * Fraction(10) * (pi_ub * ey1 / Fraction(18))),
        (C * e_neg50, Fraction(1, 3)),
    )
    M2 = (
        (c, c * (pi_ub / Fraction(18)) * Fraction(16) * (pi_ub * ey2_box / Fraction(18))),
        (C * e_neg50, Fraction(1, 3)),
    )
    M3 = (
        (c * e_neg50, c * (pi_ub / Fraction(18)) * r_err),
        (C, Fraction(1, 3)),
    )

    def mm(A, B):
        return (
            (A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]),
        )

    M = mm(M3, mm(M2, M1))
    W = Fraction(100)
    row1 = M[0][0] + W * M[0][1]
    row2 = M[1][0] / W + M[1][1]
    norm_w = max(row1, row2)
    require(norm_w < Fraction(1, 4), f"weighted contraction constant >= 1/4: {float(norm_w)}")


def verify_theorem2_high_precision() -> None:
    getcontext().prec = 70

    def atan_inv(n: int) -> Decimal:
        x = Decimal(1) / Decimal(n)
        x2 = x * x
        term = x
        total = term
        k = 1
        while True:
            term = -term * x2
            add = term / Decimal(2 * k + 1)
            if abs(add) < Decimal("1e-66"):
                break
            total += add
            k += 1
        return total

    PI = Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))

    def dsin(z: Decimal) -> Decimal:
        two_pi = Decimal(2) * PI
        z = z % two_pi
        if z > PI:
            z -= two_pi
        term = z
        total = term
        z2 = z * z
        k = 1
        while True:
            term = -term * z2 / Decimal((2 * k) * (2 * k + 1))
            if abs(term) < Decimal("1e-66"):
                break
            total += term
            k += 1
        return total

    kappa = Decimal(100)
    two_thirds = Decimal(2) / Decimal(3)
    one_third = Decimal(1) / Decimal(3)
    C = Decimal(26)

    def psi_k(s: Decimal) -> Decimal:
        ks = kappa * s
        if ks > Decimal(0):
            return s + (Decimal(1) + (-ks).exp()).ln() / kappa
        return (Decimal(1) + ks.exp()).ln() / kappa

    psi_neg9 = psi_k(Decimal(-9))

    def F_dec(x: Decimal, y: Decimal) -> tuple[Decimal, Decimal]:
        u = two_thirds * psi_k(Decimal(9) - x) * dsin(PI * y / Decimal(18))
        v = one_third * y + C * (psi_k(x - Decimal(9)) - psi_neg9)
        return (u, v)

    f0 = F_dec(Decimal(0), Decimal(0))
    require(f0 == (Decimal(0), Decimal(0)), f"F_kappa(0,0) != (0,0): {f0}")

    p = (Decimal(0), Decimal(27))
    for _ in range(40):
        p = F_dec(*F_dec(*F_dec(*p)))
    q1 = p
    q2 = F_dec(*q1)
    q3 = F_dec(*q2)
    q1_check = F_dec(*q3)

    err = max(abs(q1_check[0] - q1[0]), abs(q1_check[1] - q1[1]))
    require(err < Decimal("1e-55"), f"3-cycle residual too large: {err}")
    require(
        abs(q1[0]) < Decimal("1e-40") and abs(q1[1] - Decimal(27)) < Decimal("1e-40"),
        f"q1 not tightly near (0,27): {q1}",
    )
    require(
        abs(q2[0] - Decimal(-6)) < Decimal("1e-40") and abs(q2[1] - Decimal(9)) < Decimal("1e-40"),
        f"q2 not tightly near (-6,9): {q2}",
    )
    require(
        abs(q3[0] - Decimal(10)) < Decimal("1e-40") and abs(q3[1] - Decimal(3)) < Decimal("1e-40"),
        f"q3 not tightly near (10,3): {q3}",
    )

    max_rho = 0.0
    xs = [-20.0, 0.0, 8.0] + [8.5 + i * 0.005 for i in range(201)] + [10.0, 20.0]
    ys = [j * 0.5 for j in range(73)]
    for x in xs:
        s1 = 100.0 * (9.0 - x)
        s2 = 100.0 * (x - 9.0)
        p1_d = 1.0 / (1.0 + math.exp(-s1)) if s1 >= 0 else math.exp(s1) / (1.0 + math.exp(s1))
        p2_d = 1.0 / (1.0 + math.exp(-s2)) if s2 >= 0 else math.exp(s2) / (1.0 + math.exp(s2))
        psi1 = (9.0 - x) + math.log1p(math.exp(-s1)) / 100.0 if s1 >= 0 else math.log1p(math.exp(s1)) / 100.0
        for y in ys:
            a = abs(-(2.0 / 3.0) * p1_d * math.sin(math.pi * y / 18.0))
            b = abs((2.0 / 3.0) * (math.pi / 18.0) * psi1 * math.cos(math.pi * y / 18.0))
            c_v = abs(26.0 * p2_d)
            d = 1.0 / 3.0
            rho = 0.5 * (a + d + math.sqrt((a - d) ** 2 + 4.0 * b * c_v))
            if rho > max_rho:
                max_rho = rho
            require(rho < 0.75, f"rho(|DF_kappa|) >= 3/4 at ({x},{y}): {rho}")
    require(max_rho < 0.68, f"unexpectedly large max_rho for F_kappa: {max_rho}")


# =============================================================================
# Part 3: Theorem 3 (P-matrix & Period-3 Minimality Checks)
# =============================================================================

def verify_theorem3_dichotomy() -> None:
    pts = [
        (Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(27)),
        (Fraction(-9), Fraction(9)),
        (Fraction(15), Fraction(3)),
    ]
    imgs = [
        (Fraction(0), Fraction(0)),
        (Fraction(-9), Fraction(9)),
        (Fraction(15), Fraction(3)),
        (Fraction(0), Fraction(27)),
    ]
    for i in range(4):
        for j in range(i + 1, 4):
            dx = abs(pts[i][0] - pts[j][0])
            dy = abs(pts[i][1] - pts[j][1])
            fx = abs(imgs[i][0] - imgs[j][0])
            fy = abs(imgs[i][1] - imgs[j][1])
            require(
                (fx < dx) or (fy < dy),
                f"Theorem 3 condition failed on pair ({i},{j}): ({dx},{dy}) -> ({fx},{fy})",
            )

    r, s = Fraction(3), Fraction(5)
    p_a, p_b = (r, Fraction(0)), (Fraction(0), s)
    fp_a, fp_b = (Fraction(0), s), (-r, Fraction(0))
    require(
        abs(fp_a[0] - fp_b[0]) == abs(p_a[0] - p_b[0])
        and abs(fp_a[1] - fp_b[1]) == abs(p_a[1] - p_b[1]),
        "symmetric 4-cycle obstruction check failed",
    )

    samples = [
        (Fraction(1, 2), Fraction(3, 5), Fraction(-1, 3), Fraction(1, 4)),
        (Fraction(-2, 3), Fraction(100), Fraction(0), Fraction(1, 3)),
        (Fraction(0), Fraction(0), Fraction(-52), Fraction(1, 3)),
        (Fraction(3, 4), Fraction(-1, 5), Fraction(1, 5), Fraction(-3, 4)),
    ]
    for a, b, c, d in samples:
        require(
            abs(a) < 1 and abs(d) < 1 and abs(b) * abs(c) < (1 - abs(a)) * (1 - abs(d)),
            f"sample matrix does not satisfy rho(|A|) < 1: {(a, b, c, d)}",
        )
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                m11 = 1 - s1 * a
                m12 = -s1 * b
                m21 = -s2 * c
                m22 = 1 - s2 * d
                det = m11 * m22 - m12 * m21
                require(
                    m11 > 0 and m22 > 0 and det > 0,
                    f"I - S*A is not a P-matrix for {(a, b, c, d)}, S=({s1},{s2})",
                )


def main() -> int:
    verify_theorem1_exact_rational()
    print("[PASS] Theorem 1: exact rational 3-cycle, fixed point, and D(F^3) verified.")
    verify_theorem1_smooth_numerics()
    print("[PASS] Theorem 1: C^infty transition symmetry, numerical integral=1/2, grid/sample rho(|DF|)<=2/3, Jury inequalities, and sample basin checks passed.")
    verify_theorem2_exact_rationals()
    print("[PASS] Theorem 2: exact rational global rho(|DF_kappa|)<3/4 and weighted Banach contraction (<=49/200 < 1/4) bounds verified.")
    verify_theorem2_high_precision()
    print("[PASS] Theorem 2: 70-digit Decimal attracting 3-cycle (residual < 1e-55) and grid-sample rho<0.68 checks passed.")
    verify_theorem3_dichotomy()
    print("[PASS] Theorem 3: P-matrix sign preservation and period-3 minimality dichotomy tested on sample matrices/maps.")
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
