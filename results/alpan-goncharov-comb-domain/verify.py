"""
Numerical and exact checks for the comb-domain answer to Alpan-Goncharov Problem 9.

1. An exact rational asymmetric admissible polynomial of degree 4 and its real fibres.
2. Finite comb T-set approximants (N = 1, 2, 3 slits) whose gap masses equal
   q_k = (2^k - 1) / 2^(k+1), computed by an independent contour integral.
3. The counting, angle-separation and local escape bounds of Theorem 1, the quadratic
   symmetry of Theorem 2, the slit-index identity and the comb-set asymmetry of Theorem 3.

Run with:  python -O -W error verify.py
"""

from fractions import Fraction
import cmath
import math


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# 1. Exact rational-arithmetic verification of an asymmetric degree-4 admissible
#    polynomial (N=1 comb model, q_1 = 1/4) and Rolle/admissibility property (*)
# ---------------------------------------------------------------------------
def verify_exact_rational_admissible_model() -> None:
    # P'(x) = 4c (x + r) x (x - 1), P(0) = 1, P(1) = -1 gives 4c = 24 / (2r + 1) and
    # P(-r) = 1 - 2 r^3 (r + 2) / (2r + 1); r = 1 is the Chebyshev case, r = 6/5 gives
    # P(-6/5) = -4787/2125 < -1 (one slit, asymmetric).
    r = Fraction(6, 5)
    four_c = Fraction(24, 1) / (2 * r + 1)

    def P_exact(x: Fraction) -> Fraction:
        return Fraction(1, 1) + four_c * (
            x**4 / 4 + (r - 1) * x**3 / 3 - r * x**2 / 2
        )

    def P_prime(x: Fraction) -> Fraction:
        return four_c * (x + r) * x * (x - 1)

    y1, y2, y3 = -r, Fraction(0, 1), Fraction(1, 1)
    check(P_prime(y1) == 0 and P_prime(y2) == 0 and P_prime(y3) == 0, "critical points")
    check(P_exact(y2) == Fraction(1, 1), "P(y2) == 1")
    check(P_exact(y3) == Fraction(-1, 1), "P(y3) == -1")
    check(P_exact(y1) == Fraction(-4787, 2125) < Fraction(-1, 1), "P(y1) < -1 (slit)")

    # Verify 4 simple real zeros by sign changes at -3, y1, y2, y3, +3
    pts = [Fraction(-3, 1), y1, y2, y3, Fraction(3, 1)]
    vals = [P_exact(x) for x in pts]
    check(vals[0] > 0 and vals[1] < 0 and vals[2] > 0 and vals[3] < 0 and vals[4] > 0,
          "4 strictly alternating sign changes => 4 simple real zeros")

    # Verify property (*) on a rational grid of t in [-1, 1]: all 4 roots are real
    # (for t in (-1, 1), P(x) - t has 4 strictly alternating sign changes on pts).
    for num in range(-9, 10):
        t = Fraction(num, 10)
        shifted = [v - t for v in vals]
        check(
            shifted[0] > 0 and shifted[1] < 0 and shifted[2] > 0
            and shifted[3] < 0 and shifted[4] > 0,
            f"all 4 preimages of t={t} are real",
        )


# ---------------------------------------------------------------------------
# 2. Finite-comb T-set approximants K^(N) for N = 1, 2, 3 slits
#    at exact rational abscissae q_k = (2^k - 1) / 2^(k+1), using exact
#    Gauss-Legendre integration of P'(t) = D*c*prod(t - y_j) (zero monomial
#    cancellation) and independent contour-integral verification of mu_K.
# ---------------------------------------------------------------------------
def gauss_legendre_nodes_weights(n: int) -> tuple[list[float], list[float]]:
    """Compute n-point Gauss-Legendre nodes & weights on [-1, 1] (exact for deg <= 2n-1)."""
    nodes: list[float] = []
    weights: list[float] = []
    for k in range(1, n + 1):
        # Initial guess (Tricomi / standard asymptotic)
        x = math.cos(math.pi * (k - 0.25) / (n + 0.5))
        for _ in range(30):
            p0, p1 = 1.0, x
            for j in range(2, n + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = n * (x * p1 - p0) / (x * x - 1.0)
            dx = -p1 / dp
            x += dx
            if abs(dx) < 1e-16:
                break
        p0, p1 = 1.0, x
        for j in range(2, n + 1):
            p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
        dp = n * (x * p1 - p0) / (x * x - 1.0)
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes.append(x)
        weights.append(w)
    return nodes, weights


GL_NODES, GL_WEIGHTS = gauss_legendre_nodes_weights(12)  # exact for deg <= 23


def eval_P_real(y: list[float], c: float, D: int, x: float) -> float:
    """Exact evaluation of P(x) = 1 + D*c*int_{-1}^x prod_j (t - y_j) dt via GL quadrature."""
    half = 0.5 * (x + 1.0)
    mid = 0.5 * (x - 1.0)
    acc = 0.0
    for xi, wi in zip(GL_NODES, GL_WEIGHTS):
        t = mid + half * xi
        prod = 1.0
        for yj in y:
            prod *= (t - yj)
        acc += wi * prod
    return 1.0 + D * c * half * acc


def eval_P_and_deriv_complex(y: list[float], c: float, D: int, z: complex) -> tuple[complex, complex]:
    """Exact evaluation of P(z) and P'(z) in C via GL integration along [-1, z]."""
    half = 0.5 * (z + 1.0)
    mid = 0.5 * (z - 1.0)
    acc = 0.0j
    for xi, wi in zip(GL_NODES, GL_WEIGHTS):
        t = mid + half * xi
        prod = 1.0 + 0.0j
        for yj in y:
            prod *= (t - yj)
        acc += wi * prod
    pval = 1.0 + D * c * half * acc
    dp = complex(D * c, 0.0)
    for yj in y:
        dp *= (z - yj)
    return pval, dp


def solve_comb_tset(N: int, heights: list[float]) -> tuple[int, list[float], float, list[tuple[int, Fraction, float, float, float]]]:
    D = 2 ** (N + 1)
    targets = [(-1) ** j * 1.0 for j in range(1, D)]
    slit_indices: dict[int, int] = {}
    for k in range(1, N + 1):
        j = (2 ** (N - k)) * (2**k - 1)
        targets[j - 1] = ((-1) ** j) * math.cosh(D * heights[k - 1])
        slit_indices[k] = j

    y = [-math.cos(j * math.pi / D) for j in range(1, D)]
    c = float(2 ** (D - 1))

    base_targets = [(-1) ** j * 1.0 for j in range(1, D)]
    steps = 12
    for step in range(1, steps + 1):
        s = step / steps
        cur_targets = [base_targets[i] + s * (targets[i] - base_targets[i]) for i in range(D - 1)]
        for _ in range(30):
            p_at_y = [eval_P_real(y, c, D, y[j]) for j in range(D - 1)]
            p_at_1 = eval_P_real(y, c, D, 1.0)
            res = [p_at_y[j] - cur_targets[j] for j in range(D - 1)]
            res.append(p_at_1 - 1.0)
            if max(abs(r) for r in res) < 1e-13:
                break
            nvar = D
            J = [[0.0] * nvar for _ in range(nvar)]
            # Exact analytical Jacobian integrated by GL quadrature:
            # d/dy_col [ P(x) ] = -D * c * int_{-1}^x prod_{m != col} (t - y_m) dt
            eval_pts = y + [1.0]
            for row, x_end in enumerate(eval_pts):
                half = 0.5 * (x_end + 1.0)
                mid = 0.5 * (x_end - 1.0)
                row_acc = [0.0] * (D - 1)
                for xi, wi in zip(GL_NODES, GL_WEIGHTS):
                    t = mid + half * xi
                    diffs = [t - yj for yj in y]
                    # Prefix & suffix products for O(D) exact leave-one-out products
                    pref = [1.0] * (D - 1)
                    for m in range(1, D - 1):
                        pref[m] = pref[m - 1] * diffs[m - 1]
                    suff = 1.0
                    for m in range(D - 2, -1, -1):
                        row_acc[m] += wi * pref[m] * suff
                        suff *= diffs[m]
                scale = -D * c * half
                for col in range(D - 1):
                    J[row][col] = scale * row_acc[col]
            for row in range(D - 1):
                J[row][D - 1] = (p_at_y[row] - 1.0) / c
            J[D - 1][D - 1] = (p_at_1 - 1.0) / c

            # Gaussian elimination with partial pivoting
            M = [J[r] + [-res[r]] for r in range(nvar)]
            for col in range(nvar):
                piv = max(range(col, nvar), key=lambda r: abs(M[r][col]))
                M[col], M[piv] = M[piv], M[col]
                for r in range(col + 1, nvar):
                    fac = M[r][col] / M[col][col]
                    for k2 in range(col, nvar + 1):
                        M[r][k2] -= fac * M[col][k2]
            dx = [0.0] * nvar
            for r in range(nvar - 1, -1, -1):
                s2 = M[r][nvar] - sum(M[r][k2] * dx[k2] for k2 in range(r + 1, nvar))
                dx[r] = s2 / M[r][r]
            for j in range(D - 1):
                y[j] += dx[j]
            c += dx[D - 1]

    # Verify machine-precision Newton residuals and strict ordering of critical points
    for j in range(D - 1):
        check(abs(eval_P_real(y, c, D, y[j]) - targets[j]) < 1e-12, f"critical value residual N={N}, j={j+1}")
    check(abs(eval_P_real(y, c, D, 1.0) - 1.0) < 1e-12, f"P(1)=1 residual N={N}")
    check(-1.0 < y[0] and y[-1] < 1.0, f"critical points inside (-1,1) N={N}")
    for j in range(D - 2):
        check(y[j] < y[j + 1], f"strict ordering y[{j}] < y[{j+1}]")

    def bisect_root(lo: float, hi: float, val: float) -> float:
        flo = eval_P_real(y, c, D, lo) - val
        for _ in range(90):
            mid = 0.5 * (lo + hi)
            fmid = eval_P_real(y, c, D, mid) - val
            if (flo <= 0.0 and fmid <= 0.0) or (flo >= 0.0 and fmid >= 0.0):
                lo, flo = mid, fmid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    gaps: list[tuple[int, Fraction, float, float, float]] = []
    for k in range(1, N + 1):
        j = slit_indices[k]
        sgn = float((-1) ** j)
        left_b = -1.0 if j == 1 else y[j - 2]
        right_b = 1.0 if j == D - 1 else y[j]
        b_k = bisect_root(left_b, y[j - 1], sgn)
        a_k1 = bisect_root(y[j - 1], right_b, sgn)
        check(b_k < y[j - 1] < a_k1, f"gap ordering N={N}, k={k}")
        gaps.append((k, Fraction(2**k - 1, 2 ** (k + 1)), b_k, a_k1, y[j - 1]))
    return D, y, c, gaps


def contour_measure_left_of(D: int, y: list[float], c: float, c_gap: float, c_left: float = -1.5, n_pts: int = 2048) -> float:
    """
    Independently compute mu_K([-1, c_gap]) via the exact contour integral from Step 5:
        mu_K([-1, c_gap]) = (1 / (2*pi*i)) * oint_Gamma (2 * d g / dz) dz,
    where for a T-set K = P^{-1}([-1, 1]) of degree D,
        2 * d g / dz = (1 / D) * P'(z) / sqrt(P(z)^2 - 1).
    """
    center = 0.5 * (c_left + c_gap)
    rx = 0.5 * (c_gap - c_left)
    ry = max(0.35, 0.4 * rx)

    z0 = complex(c_left, 0.0)
    p0, _ = eval_P_and_deriv_complex(y, c, D, z0)
    check(p0.real > 1.0, "P(c_left) > 1")
    sq_prev = complex(math.sqrt(p0.real * p0.real - 1.0), 0.0)

    total = 0.0j
    dtheta = 2.0 * math.pi / n_pts
    for m in range(n_pts):
        th = math.pi + (m + 0.5) * dtheta
        z = complex(center + rx * math.cos(th), ry * math.sin(th))
        dz_dth = complex(-rx * math.sin(th), ry * math.cos(th))
        pval, dpval = eval_P_and_deriv_complex(y, c, D, z)
        sq = cmath.sqrt(pval * pval - 1.0)
        if (sq.real * sq_prev.real + sq.imag * sq_prev.imag) < 0.0:
            sq = -sq
        sq_prev = sq
        integrand = (dpval / (D * sq)) * dz_dth
        total += integrand * dtheta

    val = total / (2.0j * math.pi)
    check(abs(val.imag) < 1e-10, f"contour integral imaginary part {val.imag}")
    return val.real


def verify_comb_approximants() -> None:
    heights = [0.08 * (2.0 ** (-k)) for k in range(1, 10)]
    prev_gap1 = None
    for N in (1, 2, 3):
        D, y, c, gaps = solve_comb_tset(N, heights)
        for k, qk_exact, b_k, a_k1, c_k in gaps:
            mu_val = contour_measure_left_of(D, y, c, c_k)
            err = abs(mu_val - float(qk_exact))
            check(err < 1e-11, f"N={N}, k={k}: contour mu={mu_val} vs exact {qk_exact} (err={err})")

        total_mu = contour_measure_left_of(D, y, c, 1.5)
        check(abs(total_mu - 1.0) < 1e-11, f"N={N}: total mass {total_mu} != 1")

        right_start = gaps[-1][3]
        check(1.0 - right_start > 1.0, f"N={N}: solid right interval [{right_start}, 1] length > 1")

        if prev_gap1 is not None:
            check(abs(gaps[0][2] - prev_gap1[0]) < 1e-3 and abs(gaps[0][3] - prev_gap1[1]) < 1e-3,
                  f"gap 1 convergence at N={N}")
        prev_gap1 = (gaps[0][2], gaps[0][3])


# ---------------------------------------------------------------------------
# 3. Exact combinatorial & geometric verification of Theorems 1 and 2
# ---------------------------------------------------------------------------
def verify_theorem_1_and_2_bounds() -> None:
    # (a) Verify Riemann-Hurwitz + Pigeonhole forcing for all 1 <= m <= 25 and D > 2*m:
    #     If sum_{i=1}^m (e_i - 1) = D*k - m <= D - 1 with k >= 1, then k = 1 and max(e_i) >= 3.
    for m in range(1, 26):
        for D in range(2 * m + 1, 2 * m + 20):
            # Check k >= 2 violates D*k - m <= D - 1
            for k in range(2, m + 2):
                check(D * k - m > D - 1, f"RH bound failed for m={m}, D={D}, k={k}")
            # For k = 1, pigeonhole lower bound ceil(D / m) >= 3
            max_e_lower = (D + m - 1) // m
            check(max_e_lower >= 3, f"Pigeonhole bound failed for m={m}, D={D}")

    # (b) Verify exact angle-separation lemma for all 3 <= e <= 60:
    #     For every rotation theta in [0, 2*pi), max_{0 <= l < e} |sin(theta + 2*pi*l/e)| >= sin(pi / (2*e)).
    for e in range(3, 61):
        bound = math.sin(math.pi / (2.0 * e))
        # Sample rotations over one period 2*pi/e.
        for s in range(2000):
            theta = (2.0 * math.pi / e) * (s / 2000.0)
            mx = max(abs(math.sin(theta + 2.0 * math.pi * l / e)) for l in range(e))
            check(mx >= bound - 1e-15, f"Angle bound failed for e={e}, theta={theta}: {mx} < {bound}")

    # (c) Direct verification of local non-real preimage escape for explicit degree-D polynomials
    #     with ramification index e >= 3 at x0 in R: P(z) = (z - x0)^e * (1 + a*(z - x0)) + y0.
    for e in (3, 4, 5, 7):
        x0 = 0.25
        for eps in (1e-6, -1e-6):
            # Roots of (z - x0)^e = eps (and perturbed (z - x0)^e * (1 + 0.3*(z - x0)) = eps)
            r0 = abs(eps) ** (1.0 / e)
            ang0 = 0.0 if eps > 0 else math.pi
            found_nonreal = False
            for l in range(e):
                z = x0 + r0 * cmath.exp(1j * (ang0 + 2.0 * math.pi * l) / e)
                # Polish root of (z - x0)^e * (1 + 0.3*(z - x0)) - eps = 0 by Newton
                for _ in range(12):
                    u = z - x0
                    f = (u**e) * (1.0 + 0.3 * u) - eps
                    df = e * (u ** (e - 1)) * (1.0 + 0.3 * u) + 0.3 * (u**e)
                    z -= f / df
                u = z - x0
                check(abs((u**e) * (1.0 + 0.3 * u) - eps) < 1e-14, f"Newton root accuracy e={e}")
                if abs(z.imag) > 0.5 * r0 * math.sin(math.pi / (2.0 * e)):
                    found_nonreal = True
            check(found_nonreal, f"Non-real preimage escape failed for e={e}, eps={eps}")

    # (d) Verify Theorem 2(2): for any quadratic f1(x) = c1*(x - x_star)^2 + y_star,
    #     f1(2*x_star - x) == f1(x) identically in exact rational arithmetic.
    for c1 in (Fraction(3, 2), Fraction(-7, 4)):
        for x_star in (Fraction(0, 1), Fraction(5, 11)):
            for y_star in (Fraction(-1, 3), Fraction(2, 1)):
                for x in (Fraction(-2, 1), Fraction(1, 7), Fraction(9, 5)):
                    lhs = c1 * ((2 * x_star - x) - x_star) ** 2 + y_star
                    rhs = c1 * (x - x_star) ** 2 + y_star
                    check(lhs == rhs, "Quadratic reflection symmetry identity")


# ---------------------------------------------------------------------------
# 4. Lean-matching statements: half-angle bound, real fibres via all complex roots,
#    slit-index identity, comb-set asymmetry
# ---------------------------------------------------------------------------
def durand_kerner(coeffs: list[complex], iters: int = 500) -> list[complex]:
    """All complex roots of a monic polynomial given by coefficients (highest first)."""
    n = len(coeffs) - 1
    roots = [(0.4 + 0.9j) ** k for k in range(n)]
    for _ in range(iters):
        new = []
        for i, zi in enumerate(roots):
            val = 0j
            for c in coeffs:
                val = val * zi + c
            den = 1.0 + 0j
            for j, zj in enumerate(roots):
                if j != i:
                    den *= zi - zj
            new.append(zi - val / den)
        roots = new
    return roots


def verify_lean_matching_statements() -> None:
    # sin(phi) <= |sin(theta)| + |sin(theta + phi)|, hence max over l in {0, 1} >= sin(2 pi/e)/2.
    for e in range(3, 41):
        bound = math.sin(2.0 * math.pi / e) / 2.0
        check(bound > 0.0, f"sin(2 pi/e) > 0 for e={e}")
        for s in range(1000):
            th = 2.0 * math.pi * s / 1000.0
            mx = max(abs(math.sin(th)), abs(math.sin(th + 2.0 * math.pi / e)))
            check(mx >= bound - 1e-15, f"half-angle bound e={e}, theta={th}")

    # Real fibres: P(x) = 1 + 4c (x^4/4 + (r-1)x^3/3 - r x^2/2), r = 6/5; for t in [-1, 1]
    # all four complex roots of P - t are real (including the endpoints t = +-1).
    r = Fraction(6, 5)
    four_c = Fraction(24, 1) / (2 * r + 1)
    lead = four_c / 4
    a3 = four_c * (r - 1) / 3 / lead
    a2 = -four_c * r / 2 / lead
    for num in range(-20, 21):
        t = Fraction(num, 20)
        a0 = (1 - t) / lead
        roots = durand_kerner([1.0, float(a3), float(a2), 0.0, float(a0)])
        for z in roots:
            val = (((z + float(a3)) * z + float(a2)) * z) * z + float(a0)
            check(abs(val) < 1e-9, f"root accuracy t={t}")
            check(abs(z.imag) < 1e-4, f"fibre over t={t} is real: {z}")

    # In the degree 2^(N+1) approximant, j = 2^(N-k)(2^k - 1) gives j / 2^(N+1) = q_k.
    for n_slits in range(1, 30):
        for k in range(1, n_slits + 1):
            j = 2 ** (n_slits - k) * (2**k - 1)
            check(Fraction(j, 2 ** (n_slits + 1)) == Fraction(2**k - 1, 2 ** (k + 1)),
                  f"slit index identity N={n_slits}, k={k}")
            check(Fraction(2**k - 1, 2 ** (k + 1)) == Fraction(1, 2) - Fraction(1, 2 ** (k + 1)),
                  "q_k = 1/2 - 2^-(k+1)")

    # Comb set with a_k = -2^(1-k), b_k = -(3/4) 2^(1-k), x_* = 0, beta = 1: the gap midpoint c
    # is outside K while its reflection -c lies in [0, 1].
    def in_comb(x: Fraction, kmax: int = 200) -> bool:
        if 0 <= x <= 1:
            return True
        return any(-Fraction(2, 2**k) <= x <= -Fraction(3, 2 * 2**k) for k in range(1, kmax))
    for k in range(1, 40):
        bk = -Fraction(3, 2 * 2**k)
        ak1 = -Fraction(2, 2 ** (k + 1))
        check(bk < ak1, f"gap ordering k={k}")
        c = (bk + ak1) / 2
        check(not in_comb(c) and in_comb(-c), f"asymmetry witness k={k}")


def main() -> None:
    verify_exact_rational_admissible_model()
    verify_comb_approximants()
    verify_theorem_1_and_2_bounds()
    verify_lean_matching_statements()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
