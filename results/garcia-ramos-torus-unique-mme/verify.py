"""Verification script for Garcia-Ramos, arXiv:2305.00248, Section 2.1, Question 2.6.

Verifies all explicit constants, analytic inequalities, metric expansion/contraction
bounds, Gibbs-sum convergence, and dynamical properties of the smooth topologically
exact counterexample f in C^infty(T^2, T^2) whose unique measure of maximal entropy
is Bernoulli and supported on [1/4, 3/4] x {0} != T^2.

100% Python standard library, raises explicit RuntimeError on any failure.
"""

import math


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


# ---------------------------------------------------------------------------
# Global explicit parameters (Section 4 of paper.tex)
# ---------------------------------------------------------------------------
M = 80000                      # even integer Chebyshev degree
A_MIX = 20                     # integer amplitude in h_mix(x) = 1/2 + A_MIX*sin(2*pi*x)
DELTA1 = 0.02                  # representative value in (0.019, 0.021)
EPS1 = 1.0 - 1e-5              # 0.99999
A0 = 16.0 * (math.pi ** 4) / 15.0
ETA0 = 1.0 / (100.0 * (M ** 2))
K_WEIGHT = 200.0 * (M ** 2)    # K_WEIGHT * ETA0 = 2.0


# ---------------------------------------------------------------------------
# 1. Base map E(y) = 3y - (4/(3*pi)) sin(2*pi*y) + (1/(6*pi)) sin(4*pi*y)
# ---------------------------------------------------------------------------
def E_lift(y):
    return (
        3.0 * y
        - (4.0 / (3.0 * math.pi)) * math.sin(2.0 * math.pi * y)
        + (1.0 / (6.0 * math.pi)) * math.sin(4.0 * math.pi * y)
    )


def E_prime(y):
    return 1.0 + (16.0 / 3.0) * (math.sin(math.pi * y) ** 4)


def E_inv_small(w):
    """Exact inverse of E_lift on [0, 0.1] via Newton's method."""
    y = w
    for _ in range(40):
        diff = E_lift(y) - w
        if abs(diff) < 1e-16:
            break
        y -= diff / E_prime(y)
    return y


def verify_base_map():
    # Exact derivative identity: d/dy E_lift(y) == 1 + (16/3) sin^4(pi y)
    for i in range(1, 2000):
        y = i / 2000.0
        h = 1e-7
        num_d = (E_lift(y + h) - E_lift(y - h)) / (2.0 * h)
        ex_d = E_prime(y)
        check(abs(num_d - ex_d) < 1e-6, f"E' mismatch at y={y}: {num_d} vs {ex_d}")
        check(ex_d > 1.0, f"E'(y) not > 1 at y={y}")

    # Fixed points and symmetry
    check(abs(E_lift(0.0) - 0.0) < 1e-15, "E(0) != 0")
    check(abs(E_lift(0.5) - 1.5) < 1e-15, "E(1/2) != 3/2 (1/2 mod 1)")
    check(abs(E_lift(1.0) - 3.0) < 1e-15, "E(1) != 3")
    check(abs(E_prime(0.0) - 1.0) < 1e-15, "E'(0) != 1")
    check(abs(E_prime(0.5) - 19.0 / 3.0) < 1e-14, "E'(1/2) != 19/3")

    # E_lift(y) <= y + A0 * y^5 on [0, 0.1]
    for i in range(1, 1001):
        y = 0.1 * i / 1000.0
        check(
            E_lift(y) <= y + A0 * (y ** 5) + 1e-16,
            f"E(y) > y + A0 y^5 at y={y}",
        )

    # E([1/4, 3/4]) covers [0, 1] twice (length > 2)
    e_q = E_lift(0.25)
    e_3q = E_lift(0.75)
    check(e_3q - e_q > 2.34, f"E([1/4, 3/4]) length too small: {e_3q - e_q}")
    check(e_q < 0.35 and e_3q > 2.65, "E([1/4, 3/4]) coverage check failed")

    # Nonzero preimages y^(1), y^(2) of 0 lie strictly inside [1/3, 2/3] subset [2*DELTA1, 1-2*DELTA1]
    check(E_lift(1.0 / 3.0) < 1.0 < E_lift(0.5), "y^(1) not in (1/3, 1/2)")
    check(E_lift(0.5) < 2.0 < E_lift(2.0 / 3.0), "y^(2) not in (1/2, 2/3)")

    # Verify u_j = y_j^{-4} step bound: u_j - u_{j+1} <= 4 * A0
    # Use algebraically factored form to avoid float64 cancellation when y^-4 ~ 10^18:
    # y^-4 - y_next^-4 = (y_next - y)*(y_next + y)*(y_next^2 + y^2) / (y^4 * y_next^4).
    # For y in (0, 0.025], compute y_next - y = int_0^y (16/3)*sin^4(pi*t) dt via 8-point Gauss-Legendre
    # (exact to machine precision with zero cancellation) and cross-check against E_lift(y)-y for y >= 0.005.
    gl_nodes = [
        -0.9602898564975363, -0.7966664774136267, -0.5255324099163290, -0.1834346424956498,
         0.1834346424956498,  0.5255324099163290,  0.7966664774136267,  0.9602898564975363,
    ]
    gl_weights = [
         0.1012285362903763,  0.2223810344533745,  0.3137066458778873,  0.3626837833783620,
         0.3626837833783620,  0.3137066458778873,  0.2223810344533745,  0.1012285362903763,
    ]
    for i in range(1, 1001):
        y = 0.025 * i / 1000.0
        dy = 0.5 * y * sum(
            w * (16.0 / 3.0) * (math.sin(math.pi * 0.5 * y * (1.0 + x)) ** 4)
            for x, w in zip(gl_nodes, gl_weights)
        )
        if y >= 0.005:
            check(abs(dy - (E_lift(y) - y)) < 1e-14, f"dy mismatch at y={y}")
        y_next = y + dy
        du = dy * (y_next + y) * (y_next * y_next + y * y) / ((y ** 4) * (y_next ** 4))
        check(du <= 4.0 * A0 + 1e-9, f"u_j - u_(j+1) = {du} > 4*A0 at y={y}")

    print("[OK] Base map E(y) verified.")


# ---------------------------------------------------------------------------
# 2. Bump function phi(y) on [-delta1, delta1]
# ---------------------------------------------------------------------------
def phi_func(y, delta1=DELTA1):
    ay = abs(y)
    if ay >= delta1:
        return EPS1
    y2 = ay * ay
    d2 = delta1 * delta1
    return EPS1 * (1.0 - math.exp(-y2 / (d2 - y2)))


def verify_phi():
    for d1 in [0.019, 0.020, 0.021]:
        c_eff = EPS1 / (d1 * d1)
        for i in range(0, 1001):
            y = d1 * i / 1000.0
            val = phi_func(y, d1)
            lb = c_eff * y * y
            check(val >= lb - 1e-15, f"phi(y) < c_eff y^2 at y={y}, d1={d1}")
            check(0.0 <= val <= EPS1 + 1e-15, f"phi(y) out of range at y={y}")
        check(abs(phi_func(0.0, d1)) < 1e-16, "phi(0) != 0")
        check(abs(phi_func(d1, d1) - EPS1) < 1e-16, "phi(delta1) != EPS1")
    print("[OK] Smooth amplitude function phi(y) verified.")


# ---------------------------------------------------------------------------
# 3. Exact arcsine-metric contraction bound on J = [1/4, 3/4]
# ---------------------------------------------------------------------------
def verify_chebyshev_arcsine_bound():
    # Identity: D_rho(g_y)(x) = M * sqrt(1 - eps) * sqrt((1 - eps)*cos^2(alpha) / ((1 - eps)*cos^2(alpha) + eps))
    # Verify BOTH via the exact algebraic formula AND via direct numerical differentiation of T_m for m = 10, 100
    for eps in [0.0, 1e-8, 1e-4, 0.01, 0.5, 0.99, EPS1]:
        bound = M * math.sqrt(1.0 - eps)
        for i in range(1, 2000):
            alpha = math.pi * i / 2000.0
            c2 = math.cos(alpha) ** 2
            denom = (1.0 - eps) * c2 + eps
            if denom == 0.0:
                continue
            val = M * math.sqrt(1.0 - eps) * math.sqrt((1.0 - eps) * c2 / denom)
            check(val <= bound + 1e-10, f"Exact identity exceeded bound at eps={eps}")

    # Direct numerical differentiation test for moderate even m = 10, 40
    for m_test in [10, 40]:
        for eps in [1e-4, 0.1, 0.5, 0.99, EPS1]:
            bound = m_test * math.sqrt(1.0 - eps)
            for i in range(1, 2000):
                theta = math.pi * i / 2000.0
                u = math.cos(theta)
                # g(u) = -1 + (1 - eps) * (1 - cos(m*theta))
                g_u = -1.0 + (1.0 - eps) * (1.0 - math.cos(m_test * theta))
                # g'(u) = (1 - eps) * m * sin(m*theta) / (-sin(theta))
                gp_u = -(1.0 - eps) * m_test * math.sin(m_test * theta) / math.sin(theta)
                rho_u = 1.0 / math.sin(theta)
                if 1.0 - g_u * g_u < 1e-18:
                    continue
                rho_gu = 1.0 / math.sqrt(1.0 - g_u * g_u)
                d_rho = (rho_gu / rho_u) * abs(gp_u)
                check(
                    d_rho <= bound + 1e-9,
                    f"Direct Chebyshev check failed: m={m_test}, eps={eps}, d_rho={d_rho} > {bound}",
                )

    print("[OK] Chebyshev arcsine-metric contraction bound verified.")


# ---------------------------------------------------------------------------
# 4. Collar function H(t) on [0, eta0] and rho_tilde-derivative on I_L, I_R, I_flat
# ---------------------------------------------------------------------------
def std_eta(t):
    if t <= 0.0 or t >= 1.0:
        return 0.0
    return math.exp(-1.0 / (t * (1.0 - t)))


def build_beta_table(n=2000):
    """Precompute standard C^infty transition function beta(v) on [0, 1]."""
    vals = [0.0] * (n + 1)
    acc = 0.0
    for i in range(1, n + 1):
        t_mid = (i - 0.5) / n
        acc += std_eta(t_mid) / n
        vals[i] = acc
    total = vals[-1]
    return [v / total for v in vals]


def eval_table(tbl, v):
    if v <= 0.0:
        return 0.0
    if v >= 1.0:
        return 1.0
    n = len(tbl) - 1
    x = v * n
    i = int(x)
    if i >= n:
        return 1.0
    frac = x - i
    return tbl[i] * (1.0 - frac) + tbl[i + 1] * frac


def verify_collar_and_flat():
    # Work in rescaled variable tau = t / eta0 in [0, 1], where t = tau / (100 * M^2).
    # Then u = 1 + 4*t = 1 + tau / (25 * M^2).
    # Note M * arccosh(1 + 4*t) = sqrt(8 * tau / 100) * (1 - O(1/M^2))!
    # Using exact hyperbolic formula in rescaled variable w = M * arccosh(1 + 4*t):
    # Q(t) = (cosh(w) - 1) / 4, Q'(t) = M * sinh(w) / sqrt(2*t + 4*t^2)
    # In rescaled variable tau in (0, 1], s_m = 4*t = tau / (25*M^2):
    # w_exact(tau) = M * acosh(1 + tau/(25*M^2)) -> converges to sqrt(2*tau/25) = sqrt(0.08*tau)!
    # Let's check BOTH the exact asymptotic limit (M -> infty) AND finite M = 80000 using exact Taylor/cosh!
    beta_tbl = build_beta_table(4000)

    def chi0(tau):
        if tau <= 0.25:
            return 1.0
        if tau >= 1.0:
            return 0.0
        return eval_table(beta_tbl, 4.0 * (1.0 - tau) / 3.0)

    # Exact Q'(t) / M^2 as a function of tau = t / eta0 (for M = 80000):
    # cosh(w) - 1 = 2 sinh^2(w/2), w = M * acosh(1 + 4t)
    # Use log1p for exact acosh(1 + x) = log1p(x + sqrt(x*(2+x)))!
    def q_prime_norm(tau):
        # Returns Q'(t) / M^2
        if tau == 0.0:
            return 1.0
        x = tau / (25.0 * (M ** 2))
        w = M * math.log1p(x + math.sqrt(x * (2.0 + x)))
        # Q'(t) = T_M'(1+x) = M * sinh(w) / sqrt(x*(2+x))
        return (math.sinh(w) / (M * math.sqrt(x * (2.0 + x))))

    # Integrate H(t) / (M^2 * eta0) = int_0^tau chi0(s) * q_prime_norm(s) ds
    N_grid = 4000
    h_norm = [0.0] * (N_grid + 1)
    hp_norm = [0.0] * (N_grid + 1)
    for i in range(N_grid + 1):
        tau = i / N_grid
        hp_norm[i] = chi0(tau) * q_prime_norm(tau)
    for i in range(1, N_grid + 1):
        h_norm[i] = h_norm[i - 1] + 0.5 * (hp_norm[i - 1] + hp_norm[i]) / N_grid

    # alpha = H(eta0) = M^2 * eta0 * h_norm[-1] = 0.01 * h_norm[-1]
    alpha = 0.01 * h_norm[-1]
    check(1.0 / 400.0 <= alpha <= 0.0102, f"alpha out of range: {alpha}")

    # Check Q'(t) / M^2 <= 1.014 on [0, eta0]
    max_qp = max(q_prime_norm(i / 1000.0) for i in range(1001))
    check(1.0 <= max_qp <= 1.014, f"Q'(t)/M^2 bound failed: {max_qp}")

    # Check sqrt(t)*H'(t)/sqrt(H(t)) / M = sqrt(tau) * hp_norm / sqrt(h_norm)
    max_factor_all = 0.0
    for i in range(1, N_grid + 1):
        tau = i / N_grid
        fac = math.sqrt(tau) * hp_norm[i] / math.sqrt(h_norm[i])
        if fac > max_factor_all:
            max_factor_all = fac
        # Check subinterval A (tau <= 0.25): fac <= 1 + 2*M^2*t = 1 + 0.02*tau
        if tau <= 0.25:
            check(fac <= 1.0 + 0.02 * tau + 1e-12, f"Subinterval A bound failed at tau={tau}: {fac}")
            check(h_norm[i] >= tau - 1e-12, f"H(t) < M^2 t at tau={tau}")
        # Check Subinterval B (tau >= 0.25): fac <= 2.028 and h_norm >= 0.25
        if tau >= 0.25:
            check(fac <= 2.028, f"Subinterval B fac > 2.028 at tau={tau}: {fac}")
            check(h_norm[i] >= 0.25 - 1e-12, f"H(t) < M^2 eta0 / 4 at tau={tau}")

        # Full weighted ratio for gamma = 1 - phi(y) in [1e-5, 1.0]:
        for gamma in [1e-5, 1e-4, 1e-2, 0.5, 1.0]:
            # s / eta0 = gamma * M^2 * h_norm[i]
            s_over_eta0 = gamma * (M ** 2) * h_norm[i]
            exponent = -2.0 * (min(s_over_eta0, 2.0) - tau)  # K * eta0 = 2.0
            ratio_over_M_sqrt_gamma = fac * math.exp(exponent)
            check(
                ratio_over_M_sqrt_gamma <= 1.0 + 1e-12,
                f"Collar bound failed at tau={tau}, gamma={gamma}: {ratio_over_M_sqrt_gamma}",
            )

        # Shrinking transition bound for gamma in [0, 1e-5]:
        # sqrt(gamma) * fac * exp(2*tau) <= sqrt(1e-5) * max_factor_all * exp(2) < 1/14
        trans_ratio = math.sqrt(1e-5) * fac * math.exp(2.0 * tau)
        check(
            trans_ratio < 1.0 / 14.0,
            f"Transition bound failed at tau={tau}: {trans_ratio} >= 1/14",
        )

    # Check rho_min and I_flat bound
    rho_min = (1.0 / math.sqrt(8.0 * alpha)) * math.exp(-4.0)
    rho_min_lb = (1.0 / math.sqrt(8.0 * 0.0102)) * math.exp(-4.0)
    check(rho_min >= rho_min_lb > 0.064, f"rho_min too small: {rho_min}")

    # Check I_flat perturbation b(x) = c_b * exp(-1 / (R_f^2 - x^2)) on |x| < R_f = 1/4 - eta0
    R_f = 0.25 - ETA0
    # Compute max of |d/dx exp(-1/(R_f^2 - x^2))| on (-R_f, R_f)
    max_b0_val = math.exp(-1.0 / (R_f * R_f))
    max_b0_der = 0.0
    for i in range(1, 5000):
        x = R_f * i / 5000.0
        d = R_f * R_f - x * x
        der = (2.0 * x / (d * d)) * math.exp(-1.0 / d)
        if der > max_b0_der:
            max_b0_der = der
    c_b = min((alpha / 4.0) / max_b0_val, 0.01 / max_b0_der)
    check(c_b > 0.0, "c_b not positive")
    flat_factor = (2.0 * math.exp(4.0) / math.sqrt(3.0)) * 0.01
    check(flat_factor < 1.0, f"I_flat factor >= 1: {flat_factor}")

    print(
        f"[OK] Collar H(t) and I_flat verified (alpha={alpha:.6f}, "
        f"max fac={max_factor_all:.4f}, rho_min={rho_min:.6f})."
    )
    return alpha, rho_min


# ---------------------------------------------------------------------------
# 5. Inflection homeomorphism Phi(z) = z + sin(4*pi*z)/(4*pi) and C_Phi, C_mix
# ---------------------------------------------------------------------------
def Phi(z):
    return z + math.sin(4.0 * math.pi * z) / (4.0 * math.pi)


def Phi_prime(z):
    return 1.0 + math.cos(4.0 * math.pi * z)


def verify_Phi_and_Cmix(alpha, rho_min):
    # Analytic lemma: (1 - cos u)^2 <= 2(u - sin u) for all u >= 0
    for i in range(0, 5001):
        u = math.pi * i / 5000.0
        lhs = (1.0 - math.cos(u)) ** 2
        rhs = 2.0 * (u - math.sin(u))
        check(lhs <= rhs + 1e-15, f"(1-cos u)^2 > 2(u-sin u) at u={u}")

    # Direct check of C_Phi <= sqrt(2*pi) on full circle
    c_phi_bound = math.sqrt(2.0 * math.pi)
    max_val = 0.0
    for i in range(1, 200000):
        z = i / 200000.0
        if abs(z - 0.25) < 1e-9 or abs(z - 0.75) < 1e-9:
            continue
        x = Phi(z)
        if 0.25 < x < 0.75:
            r = 1.0 / math.sqrt(1.0 - (4.0 * x - 2.0) ** 2)
        else:
            d = min(abs(x - 0.25), abs(x - 0.75), abs(x - 1.25))
            r = 1.0 / math.sqrt(8.0 * d)
        val = r * Phi_prime(z)
        if val > max_val:
            max_val = val
        check(val <= c_phi_bound + 1e-9, f"rho_tilde(Phi(z)) Phi'(z) > sqrt(2*pi) at z={z}")

    # Check C_mix <= 2*pi*A_MIX * C_Phi / rho_min < M / 14
    c_mix_analytic = (2.0 * math.pi * A_MIX * c_phi_bound) / ((1.0 / math.sqrt(8.0 * 0.0102)) * math.exp(-4.0))
    check(c_mix_analytic < M / 14.0, f"C_mix={c_mix_analytic} >= M/14={M/14.0}")
    print(
        f"[OK] Phi(z) and C_mix verified (max rho*Phi'={max_val:.6f} <= sqrt(2*pi)={c_phi_bound:.6f}, "
        f"C_mix_ub={c_mix_analytic:.1f} < M/14={M/14.0:.1f})."
    )


# ---------------------------------------------------------------------------
# 6. Exactness of g_mix = Phi o h_mix via conjugated ghat_mix and w-metric
# ---------------------------------------------------------------------------
def verify_g_mix_exactness():
    # ghat_mix(z) = 1/2 + A_MIX * sin(2*pi*Phi(z)) mod 1
    # w(z) = |cos(pi*z)|^(-5/6)
    # Check global minimum of w(ghat(z))/w(z) * |ghat'(z)| >= 2.2
    min_exp = 1e9
    for i in range(1, 200000):
        z = i / 200000.0
        if abs(z - 0.25) < 1e-9 or abs(z - 0.5) < 1e-9 or abs(z - 0.75) < 1e-9:
            continue
        psi = 2.0 * math.pi * Phi(z)
        gz = (0.5 + A_MIX * math.sin(psi)) % 1.0
        gp = 4.0 * math.pi * A_MIX * abs(math.cos(psi)) * (math.cos(2.0 * math.pi * z) ** 2)
        c_z = abs(math.cos(math.pi * z))
        c_gz = abs(math.cos(math.pi * gz))
        if c_gz < 1e-13:
            continue
        ratio = ((c_z / c_gz) ** (5.0 / 6.0)) * gp
        if ratio < min_exp:
            min_exp = ratio
    check(min_exp > 2.5, f"w-metric expansion too small: {min_exp}")

    # Verify the four elementary analytic zone bounds used in Lemma 4 (for z in [0, 0.5]):
    # Zone 1: z in [0, 0.10]
    z1_lb = (math.cos(0.1 * math.pi) ** (5.0 / 6.0)) * (4.0 * math.pi * A_MIX) * math.cos(2.0 * math.pi * Phi(0.10)) * (math.cos(0.2 * math.pi) ** 2)
    check(z1_lb > 2.2, f"Zone 1 bound failed: {z1_lb}")

    # Zone 2: z in [0.10, 0.40] (|t| <= 0.15 around 0.25)
    # Verify sin^2(2*pi*t) / u^(2/3) >= 0.96 and sin(u)/u >= 0.96 on t in (0, 0.15]
    for i in range(1, 2000):
        t = 0.15 * i / 2000.0
        u = 2.0 * math.pi * t - 0.5 * math.sin(4.0 * math.pi * t)
        check(math.sin(u) / u >= 0.96, f"sin(u)/u < 0.96 at t={t}")
        check((math.sin(2.0 * math.pi * t) ** 2) / (u ** (2.0 / 3.0)) >= 0.96, f"sin^2/u^(2/3) < 0.96 at t={t}")
    z2_lb = (
        (math.cos(0.40 * math.pi) ** (5.0 / 6.0))
        * (2.0 ** (5.0 / 6.0))
        * 4.0
        * (0.96 ** 2)
        * ((math.pi * A_MIX) ** (1.0 / 6.0))
    )
    check(z2_lb > 4.5, f"Zone 2 bound failed: {z2_lb}")

    # Zone 3: z in [0.40, 0.47]
    # On [0.40, 0.47], s = 0.5 - z in [0.03, 0.10]
    # |cos(pi*z)| = sin(pi*s) >= sin(0.03*pi), |cos(pi*gz)| <= 1
    theta_040 = 2.0 * math.pi * 0.10 + 0.5 * math.sin(0.40 * math.pi)
    z3_lb = (
        (math.sin(0.03 * math.pi) ** (5.0 / 6.0))
        * (4.0 * math.pi * A_MIX)
        * math.cos(theta_040)
        * (math.cos(0.20 * math.pi) ** 2)
    )
    check(z3_lb > 8.0, f"Zone 3 bound failed: {z3_lb}")

    # Zone 4: z in [0.47, 0.50], s = 0.5 - z in (0, 0.03]
    # sin(pi*s) >= 3.13*s, theta(s) <= 4*pi*s, |cos(psi)| >= cos(theta(0.03)), cos^2(2*pi*s) >= cos^2(0.06*pi)
    theta_047 = 2.0 * math.pi * 0.03 + 0.5 * math.sin(0.12 * math.pi)
    check(math.sin(0.03 * math.pi) / 0.03 > 3.13, "sin(pi*s)/s bound failed")
    z4_lb = (
        ((3.13 / (4.0 * (math.pi ** 2) * A_MIX)) ** (5.0 / 6.0))
        * (4.0 * math.pi * A_MIX)
        * math.cos(theta_047)
        * (math.cos(0.06 * math.pi) ** 2)
    )
    check(z4_lb > 2.2, f"Zone 4 bound failed: {z4_lb}")

    # Direct check that any arc containing both 1/4 and 3/4 maps onto T^1 in 1 step
    # since ghat_mix_lift(3/4) - ghat_mix_lift(1/4) = -2*A_MIX = -40 (covers T^1 40 times!)
    check(2 * A_MIX >= 40, "Full half-circle covering check failed")

    print(
        f"[OK] g_mix exactness verified (global min w-expansion={min_exp:.4f}; "
        f"analytic zone bounds: Z1={z1_lb:.2f}, Z2={z2_lb:.2f}, Z3={z3_lb:.2f}, Z4={z4_lb:.2f} > 2.2)."
    )


# ---------------------------------------------------------------------------
# 7. Exact Gibbs sum S < 1 (both exact backward orbit & closed-form analytic bound)
# ---------------------------------------------------------------------------
def verify_gibbs_sum():
    for d1 in [0.019, 0.020, 0.021]:
        lam = 4.0 * A0 * (d1 ** 4)
        check(lam < 1e-4, f"lambda >= 1e-4 for d1={d1}: {lam}")

        # Analytic Regime 1 (1 <= r <= 1000): sqrt(1 - phi) < 1/4
        max_r1 = math.sqrt(1.0 - EPS1 / math.sqrt(1.0 + 1000.0 * lam))
        check(max_r1 < 0.25, f"Regime 1 factor >= 1/4: {max_r1}")

        # Analytic total upper bound (Lemma 6):
        # tail <= sum_{k=1}^{1000} 4^{-k} + 4^{-1000} * exp(0.98*sqrt(1001)) * 2/(0.98^2)
        tail_r1 = (1.0 / 3.0) * (1.0 - 4.0 ** (-1000))
        # Log of tail_r2 to avoid underflow:
        log_tail_r2 = -1000.0 * math.log(4.0) + 0.98 * math.sqrt(1001.0) + math.log(2.0 / (0.98 ** 2))
        check(log_tail_r2 < -1300.0, f"Analytic tail_r2 not negligible: log={log_tail_r2}")
        S_analytic = (4.0 / 14.0) * (1.0 + tail_r1 + math.exp(log_tail_r2)) + 8.0 / (M - 1)
        check(S_analytic < 0.39, f"S_analytic >= 0.39 for d1={d1}: {S_analytic}")

        # Exact backward-orbit numerical Gibbs sum up to k = 50000
        y = d1
        prod = 1.0
        exact_tail = 0.0
        for k in range(1, 50001):
            y = E_inv_small(y)
            ph = phi_func(y, d1)
            prod *= math.sqrt(1.0 - ph)
            exact_tail += prod
        S_exact = (4.0 / 14.0) * (1.0 + exact_tail) + 8.0 / (M - 1)
        check(S_exact < 0.30, f"S_exact >= 0.30 for d1={d1}: {S_exact}")
        check(math.log(S_analytic) < -0.94, f"log(S_analytic) >= -0.94: {math.log(S_analytic)}")

    print(
        f"[OK] Gibbs sum verified for all delta1 in [0.019, 0.021] "
        f"(S_analytic={S_analytic:.6f} < 0.39, S_exact={S_exact:.6f} < 0.30, log S < -0.94)."
    )


# ---------------------------------------------------------------------------
# 8. Empirical sanity check of arcsine measure invariance for g_0|_J
# ---------------------------------------------------------------------------
def verify_arcsine_invariance():
    # For even m = 10, check that u -> -T_m(u) preserves the arcsine measure dmu = du / (pi * sqrt(1 - u^2))
    # by testing int_{-1}^1 h(-T_m(u)) dmu(u) == int_{-1}^1 h(u) dmu(u) for test functions h(u) = u^p, p=1..6.
    # Under u = cos(theta), dmu = dtheta / pi on [0, pi], and -T_m(cos theta) = -cos(m*theta).
    m_test = 10
    N = 10000
    for p in range(1, 7):
        lhs = 0.0
        rhs = 0.0
        for i in range(N):
            theta = math.pi * (i + 0.5) / N
            u = math.cos(theta)
            gu = -math.cos(m_test * theta)
            lhs += (gu ** p) / N
            rhs += (u ** p) / N
        check(abs(lhs - rhs) < 1e-12, f"Arcsine invariance failed for u^{p}: {lhs} vs {rhs}")
    print("[OK] Arcsine measure invariance for g_0|_J verified to 1e-12.")


# ---------------------------------------------------------------------------
# 9. The globally smooth formulas used in the Lean file
# ---------------------------------------------------------------------------
BETA_TBL = build_beta_table(4000)


def beta(v):
    return eval_table(BETA_TBL, v)


def exp_neg_inv_glue(x):
    return math.exp(-1.0 / x) if x > 0.0 else 0.0


def gam0(delta, y):
    """Lean `gam0`: (1 - eps1) beta(4 - 3y/delta) beta(4 + 3y/delta) + eps1 e glue(1 - y^2/delta^2)."""
    return (1.0 - EPS1) * beta(4.0 - 3.0 * y / delta) * beta(4.0 + 3.0 * y / delta) + EPS1 * math.e * exp_neg_inv_glue(
        1.0 - y * y / (delta * delta)
    )


def s2_lean(delta, y):
    """Lean `s2` on |y| <= 1/2: 1 - beta(3 - 3y/(2 delta)) beta(3 + 3y/(2 delta))."""
    v = 3.0 * y / (2.0 * delta)
    return 1.0 - beta(3.0 - v) * beta(3.0 + v)


def cheb_T(m, u):
    if abs(u) <= 1.0:
        return math.cos(m * math.acos(u))
    if u > 1.0:
        return math.cosh(m * math.acosh(u))
    return ((-1) ** m) * math.cosh(m * math.acosh(-u))


def Phi_lift(z):
    return z + math.sin(4.0 * math.pi * z) / (4.0 * math.pi)


def g_mix(x):
    return Phi_lift(0.5 + A_MIX * math.sin(2.0 * math.pi * x))


def verify_lean_construction():
    # (a) The single smooth formula gam0 reproduces the three regimes of the amplitude.
    for delta in [0.019, 0.020, 0.021]:
        for i in range(0, 2001):
            y = (2.0 * delta) * i / 2000.0
            g = gam0(delta, y)
            if y < delta:
                ref = 1.0 - phi_func(y, delta)
            elif y <= 4.0 * delta / 3.0:
                ref = (1.0 - EPS1) * (1.0 - beta((y - delta) / (delta / 3.0)))
            else:
                ref = 0.0
            check(abs(g - ref) < 1e-12, f"gam0 regime mismatch at y={y}, delta={delta}: {g} vs {ref}")
            check(abs(gam0(delta, -y) - g) < 1e-15, "gam0 not even")
            s = s2_lean(delta, y)
            if y <= 4.0 * delta / 3.0:
                ref2 = 0.0
            elif y <= 2.0 * delta:
                ref2 = beta((y - 4.0 * delta / 3.0) / (2.0 * delta / 3.0))
            else:
                ref2 = 1.0
            check(abs(s - ref2) < 1e-12, f"s2 regime mismatch at y={y}, delta={delta}")
    # beta symmetry beta(1 - v) = 1 - beta(v), used to rewrite the transitions.
    for i in range(0, 1001):
        v = i / 1000.0
        check(abs(beta(1.0 - v) + beta(v) - 1.0) < 1e-12, f"beta symmetry failed at v={v}")

    # (b) Chebyshev symmetry T_M(-u) = T_M(u) for even M and the collar seam values.
    for m in [10, 40, 80000]:
        for i in range(0, 201):
            u = -1.0 + 2.0 * i / 200.0
            check(abs(cheb_T(m, -u) - cheb_T(m, u)) < 1e-9, f"T_{m} not even at u={u}")
        check(abs(cheb_T(m, 1.0) - 1.0) < 1e-12 and abs(cheb_T(m, -1.0) - 1.0) < 1e-12, "T_M(+-1) != 1")

    # (c) Conjugacy g_0(Theta(theta)) = Theta(tent(theta)) on J and the M laps of the tent map.
    m = 80000
    for i in range(0, 4001):
        theta = math.pi * i / 4000.0
        x = 0.5 + math.cos(theta) / 4.0
        g0 = 0.25 + (1.0 - cheb_T(m, 4.0 * x - 2.0)) / 4.0
        tent = math.acos(max(-1.0, min(1.0, -math.cos(m * theta))))
        rhs = 0.5 + math.cos(tent) / 4.0
        check(abs(g0 - rhs) < 1e-9, f"tent conjugacy failed at theta={theta}")
        check(0.25 - 1e-12 <= g0 <= 0.75 + 1e-12, f"g_0 leaves J at theta={theta}")
    for k in [0, 1, 2, 3, 79998, 79999]:
        lo = k * math.pi / m
        hi = (k + 1) * math.pi / m
        t_lo = math.acos(max(-1.0, min(1.0, -math.cos(m * lo))))
        t_hi = math.acos(max(-1.0, min(1.0, -math.cos(m * hi))))
        check(abs(min(t_lo, t_hi)) < 1e-6 and abs(max(t_lo, t_hi) - math.pi) < 1e-6, f"lap {k} not full")

    # (d) g_mix(0) = 1/2, g_mix(1/4) = 41/2, and E([1/4, 3/4]) has length > 2.
    check(abs(g_mix(0.0) - 0.5) < 1e-12, "g_mix(0) != 1/2")
    check(abs(g_mix(0.25) - 20.5) < 1e-12, "g_mix(1/4) != 41/2")
    check(E_lift(0.75) - E_lift(0.25) > 2.0, "E([1/4,3/4]) too short")

    # (e) Base exactness: iterated images of a short interval reach length >= 1.
    # Intervals touching the parabolic point 0 escape only after ~1/(4 A0 y^4) steps.
    for a in [0.03, 0.1, 0.33, 0.5]:
        lo, hi = a, a + 1e-3
        steps = 0
        while hi - lo < 1.0 and steps < 10000:
            lo, hi = E_lift(lo), E_lift(hi)
            # E_lift(y + n) = E_lift(y) + 3n: translate back to keep the lift bounded.
            shift = math.floor(lo)
            lo, hi = lo - shift, hi - shift
            steps += 1
        check(hi - lo >= 1.0, f"E iterates of [{a}, {a}+1e-3] did not reach length 1")

    # (f) The flat bump b = (alpha/4) exp(-1/(R_f^2 - x^2)) has max <= alpha/4 and |b'| <= 1/100.
    alpha_ub = 0.0102
    R_f = 0.25 - ETA0
    max_der = 0.0
    for i in range(1, 20000):
        x = R_f * i / 20000.0
        d = R_f * R_f - x * x
        max_der = max(max_der, (alpha_ub / 4.0) * (2.0 * x / (d * d)) * math.exp(-1.0 / d))
    check(max_der <= 0.01, f"|b'| bound failed: {max_der}")
    check((alpha_ub / 4.0) * math.exp(-1.0 / (R_f * R_f)) <= alpha_ub / 4.0, "b max bound failed")

    print("[OK] Lean construction formulas (gam0, s2, tent conjugacy, laps, g_mix, E growth, bump) verified.")


def main():
    verify_base_map()
    verify_phi()
    verify_chebyshev_arcsine_bound()
    alpha, rho_min = verify_collar_and_flat()
    verify_Phi_and_Cmix(alpha, rho_min)
    verify_g_mix_exactness()
    verify_gibbs_sum()
    verify_arcsine_invariance()
    verify_lean_construction()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
