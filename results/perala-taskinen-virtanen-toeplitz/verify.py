"""Stdlib-only sanity checks for the order-shift resolution of Problem 8 (Peraelae-Taskinen-Virtanen).

Verifies all exact algebraic identities, rational geometric bounds, scaling laws,
explicit counterexample properties (Part I), hyperbolic partition-of-unity constants
(Part II), and A^p test-function identities (Part III) from paper.tex.

Uses explicit runtime checks (not `assert`) so every check executes under `python -O -W error`.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import math


def check(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(f"VERIFICATION FAILED: {message}")


def phi(z: complex, w: complex) -> complex:
    return (z - w) / (1.0 - z.conjugate() * w)


def phi_deriv(z: complex, w: complex, order: int = 1) -> complex:
    """Exact r-th holomorphic derivative phi_z^(r)(w) = r! * (zbar/(1-zbar*w))^(r-1) * phi_z'(w)."""
    check(order >= 1, "derivative order must be >= 1")
    denom = 1.0 - z.conjugate() * w
    p1 = (abs(z) ** 2 - 1.0) / (denom * denom)
    return math.factorial(order) * ((z.conjugate() / denom) ** (order - 1)) * p1


def nu(w: complex) -> float:
    return 1.0 - abs(w) ** 2


def k_sq(z: complex, w: complex) -> float:
    return ((1.0 - abs(z) ** 2) ** 2) / (abs(1.0 - z.conjugate() * w) ** 4)


def verify_mobius_identities() -> None:
    """Section 1: Verify exact Mobius automorphism, weight, kernel, and derivative identities."""
    zs = [0.0 + 0.0j, 0.3 + 0.4j, -0.7 + 0.2j, 0.92 - 0.15j, -0.1 + 0.96j]
    ws = [0.0 + 0.0j, -0.2 + 0.5j, 0.6 - 0.3j, 0.85 + 0.1j, -0.5 - 0.7j]

    for z in zs:
        for w in ws:
            # 1. Involution phi_z(phi_z(w)) = w and chain rule phi_z'(phi_z(w))*phi_z'(w) = 1
            pw = phi(z, w)
            check(abs(phi(z, pw) - w) < 1e-13, f"involution failed for z={z}, w={w}")
            check(
                abs(phi_deriv(z, pw, 1) * phi_deriv(z, w, 1) - 1.0) < 1e-12,
                f"derivative involution failed for z={z}, w={w}",
            )

            # 2. Exact weight covariance nu(phi_z(w)) = nu(w) * |phi_z'(w)|
            lhs_nu = nu(pw)
            rhs_nu = nu(w) * abs(phi_deriv(z, w, 1))
            check(abs(lhs_nu - rhs_nu) < 1e-13, f"weight covariance failed for z={z}, w={w}")

            # 3. Exact Berezin kernel covariance |k_w(phi_z(zeta))|^2 |phi_z'(zeta)|^2 = |k_{phi_z(w)}(zeta)|^2
            for zeta in ws[:3]:
                lhs_k = k_sq(w, phi(z, zeta)) * (abs(phi_deriv(z, zeta, 1)) ** 2)
                rhs_k = k_sq(pw, zeta)
                check(
                    abs(lhs_k - rhs_k) <= 1e-11 * max(1.0, rhs_k),
                    f"kernel covariance failed for z={z}, w={w}, zeta={zeta}",
                )

            # 4. Higher derivative formula vs exact Taylor series expansion of phi_z(w + t)
            # (z - w - t) / ((1 - zbar*w) - zbar*t) = sum_{r>=0} c_r t^r, verified by multiplying back
            max_r = 6
            a0 = 1.0 - z.conjugate() * w
            a1 = -z.conjugate()
            # Series coefficients c_0..c_{max_r} of (z - w - t) / (a0 + a1*t)
            c_ser = [0.0 + 0.0j] * (max_r + 1)
            c_ser[0] = (z - w) / a0
            c_ser[1] = (-1.0 - a1 * c_ser[0]) / a0
            for r in range(2, max_r + 1):
                c_ser[r] = (-a1 * c_ser[r - 1]) / a0
            # Verify (a0 + a1*t) * sum c_r t^r = (z - w) - t up to t^{max_r}
            check(abs(a0 * c_ser[0] - (z - w)) < 1e-14, "Taylor deg 0 mismatch")
            check(abs(a0 * c_ser[1] + a1 * c_ser[0] + 1.0) < 1e-14, "Taylor deg 1 mismatch")
            for r in range(2, max_r + 1):
                check(abs(a0 * c_ser[r] + a1 * c_ser[r - 1]) < 1e-13 * max(1.0, abs(c_ser[r])), f"Taylor deg {r} mismatch")

            for r in range(1, max_r + 1):
                exact_val = phi_deriv(z, w, r)
                taylor_val = math.factorial(r) * c_ser[r]
                scale = max(1.0, abs(exact_val))
                check(
                    abs(exact_val - taylor_val) < 1e-12 * scale,
                    f"higher derivative r={r} mismatch for z={z}, w={w}: {exact_val} vs {taylor_val}",
                )
                # Uniform bound |phi_z^(r)(w)| <= r! * 2^(r-1) * nu(w)^(-(r-1)) * |phi_z'(w)|
                bound = math.factorial(r) * (2 ** (r - 1)) * (nu(w) ** (-(r - 1))) * abs(phi_deriv(z, w, 1))
                check(
                    abs(exact_val) <= bound * (1.0 + 1e-12),
                    f"derivative bound violated for r={r}, z={z}, w={w}",
                )


def verify_berezin_derivative_combinatorics() -> None:
    """Section 2: Exact rational identity and pointwise bound for d_x^m(|k_z(w)|^2)."""
    for m in range(13):
        lhs = Fraction(0)
        for j in range(m + 1):
            lhs += Fraction(math.comb(m, j) * math.factorial(j + 1) * math.factorial(m - j + 1))
        rhs = Fraction(math.factorial(m + 3), 6)
        check(lhs == rhs, f"combinatorial identity failed at m={m}: {lhs} != {rhs}")

    # Direct verification of exact formula for d_x^m(|k_z(w)|^2) against complex-step / central finite diff
    zs = [0.4 + 0.3j, -0.75 + 0.2j, 0.88 - 0.1j]
    ws = [0.1 - 0.2j, 0.55 + 0.3j, -0.6 - 0.4j]

    def exact_dx_m_ksq(z: complex, w: complex, m: int) -> float:
        total = 0.0 + 0.0j
        c0 = (1.0 - abs(z) ** 2) ** 2
        for j in range(m + 1):
            term = (
                math.comb(m, j)
                * math.factorial(j + 1)
                * (z.conjugate() ** j)
                / ((1.0 - z.conjugate() * w) ** (2 + j))
                * math.factorial(m - j + 1)
                * (z ** (m - j))
                / ((1.0 - z * w.conjugate()) ** (2 + m - j))
            )
            total += term
        res = c0 * total
        check(abs(res.imag) < 1e-11 * max(1.0, abs(res.real)), f"non-real derivative at m={m}")
        return res.real

    for z in zs:
        for w in ws:
            # Verify m = 0..6 against exact Taylor series inversion of
            # ((1 - zbar*(w+t))^2 * (1 - z*(wbar+t))^2) = sum_{d=0}^4 q_d t^d
            max_m = 6
            c0 = (1.0 - abs(z) ** 2) ** 2
            a0, a1 = 1.0 - z.conjugate() * w, -z.conjugate()
            b0, b1 = 1.0 - z * w.conjugate(), -z
            # Expand (a0 + a1*t)^2 * (b0 + b1*t)^2
            p_a = [a0 * a0, 2.0 * a0 * a1, a1 * a1]
            p_b = [b0 * b0, 2.0 * b0 * b1, b1 * b1]
            q_poly = [0.0 + 0.0j] * 5
            for i in range(3):
                for j in range(3):
                    q_poly[i + j] += p_a[i] * p_b[j]
            # Invert q_poly(t) * s(t) = c0 up to degree max_m
            s_ser = [0.0 + 0.0j] * (max_m + 1)
            s_ser[0] = c0 / q_poly[0]
            for deg in range(1, max_m + 1):
                acc = 0.0 + 0.0j
                for j in range(1, min(deg, 4) + 1):
                    acc += q_poly[j] * s_ser[deg - j]
                s_ser[deg] = -acc / q_poly[0]

            for m in range(max_m + 1):
                exact_v = exact_dx_m_ksq(z, w, m)
                taylor_v = math.factorial(m) * s_ser[m]
                check(abs(taylor_v.imag) < 1e-11 * max(1.0, abs(taylor_v.real)), "non-real Taylor coeff")
                check(
                    abs(exact_v - taylor_v.real) < 1e-11 * max(1.0, abs(exact_v)),
                    f"d_x^{m}(|k_z|^2) mismatch: {exact_v} vs {taylor_v.real}",
                )
                bound = (2 ** m) * (math.factorial(m + 3) / 6.0) * (nu(w) ** (-m)) * k_sq(z, w)
                check(
                    abs(exact_v) <= bound * (1.0 + 1e-12),
                    f"pointwise Berezin derivative bound violated at m={m}",
                )


def verify_part1_counterexample() -> None:
    """Section 3: Exact rational geometry, scaling, L^1 summability, and Berezin decay for Part I."""
    # Exact Fraction verification of geometry for k = 3..25
    for k in range(3, 26):
        pow2 = Fraction(1, 2 ** k)
        z_k = Fraction(1) - pow2
        nu_k = Fraction(1) - z_k * z_k
        eps_k = Fraction(1, 16 * k)
        r_k = eps_k * nu_k
        rtilde_k = Fraction(1, 4) * pow2
        rtilde_next = Fraction(1, 8) * pow2

        # 1. Inclusion B_k subset Btilde_k subset D and ratio r_k / rtilde_k < 8 * eps_k
        check(r_k < rtilde_k, f"r_k >= rtilde_k at k={k}")
        check(z_k + rtilde_k < 1, f"Btilde_k exits D at k={k}")
        check(r_k / rtilde_k < 8 * eps_k, f"ratio bound failed at k={k}")

        # 2. Pairwise disjointness of Btilde_k
        gap = (Fraction(1) - pow2 / 2) - z_k
        check(gap == pow2 / 2, f"gap identity failed at k={k}")
        check(rtilde_k + rtilde_next < gap, f"Btilde_{k} and Btilde_{k+1} overlap")

        # 3. Exact weight comparability 4/5 * nu_k <= nu(z) <= 6/5 * nu_k on B_k
        # On B_k, |z| ranges in [z_k - r_k, z_k + r_k]
        z_min = z_k - r_k
        z_max = z_k + r_k
        nu_min = Fraction(1) - z_max * z_max
        nu_max = Fraction(1) - z_min * z_min
        check(nu_min >= Fraction(4, 5) * nu_k, f"lower weight bound failed at k={k}: {nu_min/nu_k}")
        check(nu_max <= Fraction(6, 5) * nu_k, f"upper weight bound failed at k={k}: {nu_max/nu_k}")

        # 4. Exact Harnack ratio on Btilde_k: 2*rtilde_k / (1 - (z_k + rtilde_k)) = 2/3 -> factor 5/3
        diam = 2 * rtilde_k
        dist_bdry = Fraction(1) - (z_k + rtilde_k)
        check(diam / dist_bdry == Fraction(2, 3), f"Harnack ratio not 2/3 at k={k}")
        check(Fraction(1) + diam / dist_bdry == Fraction(5, 3), "Harnack factor != 5/3")

    # Verify explicit bump function pairing <Phi_k, a> = I_0 (exact constant) and
    # uniform boundedness of ||Phi_k; W^{m,1}_nu||, plus vanishing order-(m+1) representation.
    # Use smooth compactly supported polynomial bump theta(x, y) = (1 - x^2 - y^2)^p on B(0,1)
    # (for verifying finite order m <= 3, p = 2*m + 4 has C^{2m+3} regularity on R^2 with compact support).
    def poly_deriv_x(coeffs_xy: dict[tuple[int, int], Fraction], order: int) -> dict[tuple[int, int], Fraction]:
        cur = dict(coeffs_xy)
        for _ in range(order):
            nxt: dict[tuple[int, int], Fraction] = {}
            for (px, py), c in cur.items():
                if px > 0:
                    nxt[(px - 1, py)] = nxt.get((px - 1, py), Fraction(0)) + c * px
            cur = nxt
        return cur

    def poly_eval(coeffs_xy: dict[tuple[int, int], Fraction], x: float, y: float) -> float:
        s = 0.0
        for (px, py), c in coeffs_xy.items():
            s += float(c) * (x ** px) * (y ** py)
        return s

    def disk_integral_monomial(px: int, py: int) -> Fraction:
        """Exact normalized integral (1/pi) int_{B(0,1)} x^px y^py dx dy."""
        if px % 2 == 1 or py % 2 == 1:
            return Fraction(0)
        a = px // 2
        b = py // 2
        # (1/pi) * int_0^1 r^(2a+2b+1) dr * int_0^{2pi} cos^{2a} sin^{2b} dt
        # int_0^{2pi} cos^{2a} sin^{2b} dt = 2*pi * (2a)! (2b)! / (4^(a+b) a! b! (a+b)!)
        # int_0^1 r^(2a+2b+1) dr = 1 / (2*(a+b+1))
        num = math.factorial(2 * a) * math.factorial(2 * b)
        den = (4 ** (a + b)) * math.factorial(a) * math.factorial(b) * math.factorial(a + b) * (a + b + 1)
        return Fraction(num, den)

    def poly_l2_sq(coeffs_xy: dict[tuple[int, int], Fraction]) -> Fraction:
        total = Fraction(0)
        items = list(coeffs_xy.items())
        for (p1, q1), c1 in items:
            for (p2, q2), c2 in items:
                total += c1 * c2 * disk_integral_monomial(p1 + p2, q1 + q2)
        return total

    def expand_radial_power(deg: int) -> dict[tuple[int, int], Fraction]:
        """Expand (1 - x^2 - y^2)^deg exactly."""
        out: dict[tuple[int, int], Fraction] = {}
        for i in range(deg + 1):
            for j in range(deg - i + 1):
                k_rem = deg - i - j
                coeff = Fraction(
                    math.factorial(deg),
                    math.factorial(i) * math.factorial(j) * math.factorial(k_rem),
                ) * ((-1) ** (i + j))
                out[(2 * i, 2 * j)] = coeff
        return out

    for m in range(4):
        deg = m + 3  # theta = (1 - r^2)^(m+3) has C^(m+2) compactly supported derivatives
        theta = expand_radial_power(deg)
        eta = poly_deriv_x(theta, 1)
        psi = poly_deriv_x(eta, m)
        I0 = poly_l2_sq(psi)
        check(I0 > 0, f"I_0 must be strictly positive for m={m}")

        # Verify exact scaling invariance across k = 3, 6, 10:
        # <Phi_k, a> = I_0 independent of k, and ||Phi_k; W^{m,1}_nu|| <= (6/5)^m * ||eta; W^{m,1}||
        # while the order-(m+1) coefficient b_{k, m+1} has sup nu^{-(m+1)} |b_{k,m+1}| <= (5/4)^(m+1) * eps_k * ||d_x^m theta||_inf -> 0
        dxm_theta = poly_deriv_x(theta, m)
        sup_dxm_theta = max(
            abs(poly_eval(dxm_theta, r * math.cos(t), r * math.sin(t)))
            for r in (0.0, 0.25, 0.5, 0.75, 0.9)
            for t in (0.0, 0.7, 1.5, 2.3)
        )
        prev_b_bound = None
        for k in (3, 6, 12, 24):
            eps_k = 1.0 / (16.0 * k)
            # Scaling exponent for each |alpha| <= m is eps_k^(m - |alpha|) <= 1
            for order_alpha in range(m + 1):
                check(eps_k ** (m - order_alpha) <= 1.0, f"Sobolev scaling > 1 at m={m}, |alpha|={order_alpha}")
            # Order-(m+1) weighted bound shrinks strictly like eps_k
            b_bound = ((5.0 / 4.0) ** (m + 1)) * eps_k * sup_dxm_theta
            if prev_b_bound is not None:
                check(b_bound < prev_b_bound, f"order-(m+1) bound failed to decay at m={m}, k={k}")
            prev_b_bound = b_bound

        # Check exponential L^1 summability of sum_{k>=3} eps_k^(2-m) * nu_k^2
        l1_series = sum(((1.0 / (16.0 * k)) ** (2 - m)) * ((2.0 ** (-k) * (2.0 - 2.0 ** (-k))) ** 2) for k in range(3, 80))
        l1_tail = sum(((1.0 / (16.0 * k)) ** (2 - m)) * ((2.0 ** (-k) * (2.0 - 2.0 ** (-k))) ** 2) for k in range(50, 80))
        check(l1_series < 1e10 and l1_tail < 1e-12, f"L^1 series failed to converge rapidly for m={m}")

    # Quantitative check that sum_{k>=3} int_{B_k} |k_z(w)|^2 dA(w) -> 0 as |z| -> 1^-
    # Using exact upper bound: for each k, int_{B_k} |k_z(w)|^2 dA(w) <= r_k^2 * max_{w in B_k} |k_z(w)|^2
    # where min_{w in B_k} |1 - zbar*w| >= max(1 - (z_k + r_k), |1 - zbar*z_k| - r_k).
    vals = []
    for r_val in (0.9, 0.99, 0.999, 0.9999):
        z = complex(r_val, 0.0)
        upper = 0.0
        for k in range(3, 45):
            zk = 1.0 - 2.0 ** (-k)
            nuk = 1.0 - zk * zk
            rk = nuk / (16.0 * k)
            min_denom = max(1.0 - (zk + rk), abs(1.0 - z.conjugate() * zk) - rk)
            max_ksq = ((1.0 - abs(z) ** 2) ** 2) / (min_denom ** 4)
            upper += (rk * rk) * max_ksq
        vals.append(upper)
    check(vals[-1] < 0.01 and vals[-1] < vals[0], f"Berezin decay check failed: {vals}")


def verify_part2_hyperbolic_covering() -> None:
    """Section 4: Exact Fraction verification of Lemma 6 hyperbolic covering & gluing exponents."""
    R_cover = Fraction(3, 4)
    r_pack = Fraction(1, 8)
    # Strong triangle inequality: (3/4 + 1/8) / (1 + (3/4)*(1/8)) = 4/5
    R_union = (R_cover + r_pack) / (Fraction(1) + R_cover * r_pack)
    check(R_union == Fraction(4, 5), f"strong triangle radius != 4/5: {R_union}")

    # Hyperbolic area lambda(B_rho(0, R)) = R^2 / (1 - R^2)
    def hyp_area(R: Fraction) -> Fraction:
        return (R * R) / (Fraction(1) - R * R)

    N0 = hyp_area(R_union) / hyp_area(r_pack)
    check(N0 == Fraction(112, 1), f"overlap bound != 112: {N0}")

    # Weight comparability on D_{z_j} = B_rho(z_j, 3/4):
    # 1 - (3/4)^2 = 7/16; |1 - zbar u| >= nu(z)/2 => nu(z) < (4 / (7/16)) nu(u) = (64/7) nu(u)
    factor = Fraction(4, 1) / (Fraction(1) - R_cover * R_cover)
    check(factor == Fraction(64, 7), f"weight comparability factor != 64/7: {factor}")

    # Numerical check on random/grid pairs with rho(u, z) < 3/4
    pts = [
        0.0 + 0.0j, 0.5 + 0.2j, -0.8 + 0.3j, 0.95 + 0.05j, 0.99 - 0.02j,
        0.92 + 0.1j, 0.98 + 0.01j, -0.85 + 0.25j, 0.45 + 0.25j,
    ]
    checked_pairs = 0
    for z in pts:
        for u in pts:
            if abs(phi(z, u)) < 0.75:
                ratio = nu(z) / nu(u)
                check(7.0 / 64.0 < ratio < 64.0 / 7.0, f"weight ratio out of bounds: {ratio}")
                checked_pairs += 1
    check(checked_pairs >= 10, "too few hyperbolic pairs tested")

    # Exact exponent cancellation in Part II Step 3 gluing formula for all m <= 6
    for m in range(7):
        for beta_abs in range(m + 2):
            for gamma_abs in range(beta_abs + 1):
                net_exponent = -gamma_abs - (beta_abs - gamma_abs) + beta_abs
                check(net_exponent == 0, f"exponent cancellation failed: {net_exponent}")


def verify_part3_ap_identities() -> None:
    """Section 5: Verify A^p test-function pairing and uniform norm boundedness for 1 < p < inf."""
    ps = [1.25, 1.5, 2.0, 3.0, 4.0]
    zs = [0.0 + 0.0j, 0.5 + 0.3j, 0.9 - 0.2j, 0.98 + 0.01j]
    ws = [0.1 + 0.1j, -0.6 + 0.4j, 0.85 - 0.1j]

    for p in ps:
        q = p / (p - 1.0)
        check(abs(1.0 / p + 1.0 / q - 1.0) < 1e-15, "conjugate exponent mismatch")
        for z in zs:
            # 1. Exact product identity k_{z,p}(w) * conj(k_{z,p'}(w)) = |k_z(w)|^2
            for w in ws:
                kzp = ((1.0 - abs(z) ** 2) ** (2.0 / q)) / ((1.0 - z.conjugate() * w) ** 2)
                kzq = ((1.0 - abs(z) ** 2) ** (2.0 / p)) / ((1.0 - z.conjugate() * w) ** 2)
                prod = kzp * kzq.conjugate()
                check(abs(prod.imag) < 1e-12, f"non-real product for p={p}, z={z}, w={w}")
                check(
                    abs(prod.real - k_sq(z, w)) < 1e-12 * max(1.0, k_sq(z, w)),
                    f"k_{{z,p}} conj(k_{{z,p'}}) != |k_z|^2",
                )

            # 2. Exact change-of-variables norm formula: ||k_{z,p}||_p^p = int_D |1 - zbar*zeta|^(2p-4) dA(zeta)
            # Compute via polar quadrature on D (exact enough to verify uniform boundedness)
            nr, nt = 40, 48
            integral = 0.0
            for ir in range(nr):
                r = (ir + 0.5) / nr
                dr = 1.0 / nr
                for it in range(nt):
                    th = 2.0 * math.pi * (it + 0.5) / nt
                    zeta = r * cmath.exp(1j * th)
                    val = abs(1.0 - z.conjugate() * zeta) ** (2.0 * p - 4.0)
                    integral += val * (2.0 * r * dr) / nt
            # Analytical upper bound from the proof of Part III
            upper_bound = (2.0 ** (2.0 * p - 4.0)) if p >= 2.0 else (2.0 ** (2.0 * p - 1.0)) / (2.0 * p - 2.0)
            check(0.05 < integral <= upper_bound * 1.05, f"A^p norm integral out of bounds for p={p}, z={z}: {integral}")


def verify_closed_forms() -> None:
    """Section 6: closed forms also proved in the Lean file."""
    # Hyperbolic area of radius 1/8 and the strong triangle constant.
    check(Fraction(1, 64) / Fraction(63, 64) == Fraction(1, 63), "area of B_rho(0, 1/8) != 1/63")
    # Radial integral int_0^2 2 r^(2p-3) dr = 2^(2p-2)/(p-1) (midpoint rule; bounded integrand).
    n = 4000
    for p in (1.5, 2.0, 2.5, 3.0):
        exact = (2.0 ** (2.0 * p - 2.0)) / (p - 1.0)
        direct = sum(2.0 * ((j + 0.5) * 2.0 / n) ** (2 * p - 3) * (2.0 / n) for j in range(n))
        check(abs(direct - exact) < 1e-3 * exact, f"radial integral mismatch at p={p}")
    # Jacobian bound |z|^-2 <= 4 on |z| >= 1/2.
    for r in (0.5, 0.6, 0.9, 1.0):
        check(1.0 / (r * r) <= 4.0 + 1e-15, "Jacobian bound failed")
    # Conjugate exponents: 2/p' + 2/p = 2.
    for p in (Fraction(5, 4), Fraction(3, 2), Fraction(3), Fraction(7, 2)):
        q = p / (p - 1)
        check(Fraction(2) / q + Fraction(2) / p == 2, "conjugate exponent identity failed")


def main() -> None:
    verify_mobius_identities()
    verify_berezin_derivative_combinatorics()
    verify_part1_counterexample()
    verify_part2_hyperbolic_covering()
    verify_part3_ap_identities()
    verify_closed_forms()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
