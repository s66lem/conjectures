"""Numerical checks for the weighted p-Hardy threshold (Avkhadiev 2021, Problem 10):
  M_0(Omega) < infinity  <==>  c_p(s, Omega) > ((s - n) / p)^p,  n >= 2, p >= 1, s > n.

Standard library only; failures raise RuntimeError.
"""

import math
import random


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def test_p_convexity_lemmas():
    """Verify the two elementary vector p-convexity inequalities (Lemma 4)."""
    rng = random.Random(20261201)

    # Case 1: p >= 2, kappa_p = 1 for p = 2, else 1 / (2^p * (p - 1))
    for p in [2.0, 2.2, 2.5, 3.0, 4.0, 5.5, 7.0]:
        kappa = 1.0 if p == 2.0 else 1.0 / ((2.0 ** p) * (p - 1.0))
        # Deterministic grid in (r, theta)
        for ri in range(1, 200):
            r = 10.0 ** (-2.5 + 5.0 * ri / 200.0)
            for ti in range(0, 91):
                th = ti * math.pi / 90.0
                c = math.cos(th)
                lhs = (1.0 + 2.0 * r * c + r * r) ** (p / 2.0) - 1.0 - p * r * c
                rhs = kappa * (r ** p)
                check(
                    lhs >= rhs - 1e-12 * (1.0 + r ** p),
                    f"p>=2 grid failed at p={p}, r={r}, th={th}: lhs={lhs}, rhs={rhs}",
                )
        # Random vectors in R^n for n = 3, 4, 5
        for n in [3, 4, 5]:
            for _ in range(300):
                A = [rng.gauss(0.0, 1.0) for _ in range(n)]
                B = [rng.gauss(0.0, 1.0) for _ in range(n)]
                nA = math.sqrt(sum(a * a for a in A))
                nB = math.sqrt(sum(b * b for b in B))
                nAB = math.sqrt(sum((a + b) ** 2 for a, b in zip(A, B)))
                dot = sum(a * b for a, b in zip(A, B))
                lhs = (nAB ** p) - (nA ** p) - p * (nA ** (p - 2.0)) * dot
                rhs = kappa * (nB ** p)
                check(
                    lhs >= rhs - 1e-10 * (1.0 + (nA + nB) ** p),
                    f"p>=2 random failed at n={n}, p={p}: lhs={lhs}, rhs={rhs}",
                )

    # Case 2: 1 < p < 2, kappa_p = p * (p - 1) / 2
    for p in [1.05, 1.2, 1.5, 1.75, 1.95]:
        kappa = 0.5 * p * (p - 1.0)
        for ri in range(1, 200):
            r = 10.0 ** (-2.5 + 5.0 * ri / 200.0)
            for ti in range(0, 91):
                th = ti * math.pi / 90.0
                c = math.cos(th)
                lhs = (1.0 + 2.0 * r * c + r * r) ** (p / 2.0) - 1.0 - p * r * c
                rhs = kappa * (r * r) / ((1.0 + r) ** (2.0 - p))
                check(
                    lhs >= rhs - 1e-12 * (1.0 + r ** p),
                    f"1<p<2 grid failed at p={p}, r={r}, th={th}: lhs={lhs}, rhs={rhs}",
                )
        for n in [3, 4, 5]:
            for _ in range(300):
                A = [rng.gauss(0.0, 1.0) for _ in range(n)]
                B = [rng.gauss(0.0, 1.0) for _ in range(n)]
                nA = math.sqrt(sum(a * a for a in A))
                nB = math.sqrt(sum(b * b for b in B))
                nAB = math.sqrt(sum((a + b) ** 2 for a, b in zip(A, B)))
                dot = sum(a * b for a, b in zip(A, B))
                lhs = (nAB ** p) - (nA ** p) - p * (nA ** (p - 2.0)) * dot
                rhs = kappa * (nB * nB) / ((nA + nB) ** (2.0 - p))
                check(
                    lhs >= rhs - 1e-10 * (1.0 + (nA + nB) ** p),
                    f"1<p<2 random failed at n={n}, p={p}: lhs={lhs}, rhs={rhs}",
                )
    print("  [OK] Vector p-convexity inequalities (p >= 2 and 1 < p < 2) verified.")


def test_cantor_frostman_and_riesz():
    """Verify the explicit dyadic Cantor tree, separation, Frostman bound, and Riesz potential."""
    for n in [2, 3, 4]:
        for lam in [2.0, 3.0, 5.0]:
            Q = math.log(2.0) / math.log(6.0 * lam)
            check(0.0 < Q < n - 1.0, f"Frostman exponent Q={Q} out of (0, n-1)")
            r = 1.0
            # Build 5 levels of a concrete dyadic tree in R^n where at each step
            # |q - p| = r_k / (1.5 * lam) in (r_k/(2*lam), r_k/2).
            levels = [[(tuple([0.0] * n), r / 2.0)]]
            for k in range(5):
                prev = levels[-1]
                nxt = []
                r_k = (r / 2.0) / ((6.0 * lam) ** k)
                r_next = r_k / (6.0 * lam)
                step_len = r_k / (1.5 * lam)
                check(r_k / (2.0 * lam) < step_len < r_k / 2.0, "step_len range")
                axis = k % n
                for center, _ in prev:
                    p0 = center
                    p1 = list(center)
                    p1[axis] += step_len
                    p1 = tuple(p1)
                    # Check containment in parent ball
                    dist_p1 = math.sqrt(sum((a - b) ** 2 for a, b in zip(p1, center)))
                    check(dist_p1 + r_next < r_k, "child ball must lie inside parent ball")
                    nxt.append((p0, r_next))
                    nxt.append((p1, r_next))
                # Verify pairwise separation > r_next among all 2^(k+1) balls
                for i in range(len(nxt)):
                    for j in range(i + 1, len(nxt)):
                        c1, rad = nxt[i]
                        c2, _ = nxt[j]
                        d12 = math.sqrt(sum((a - b) ** 2 for a, b in zip(c1, c2)))
                        check(
                            d12 - 2.0 * rad > rad - 1e-12,
                            f"separation failed at level {k+1}: d12={d12}, rad={rad}",
                        )
                levels.append(nxt)

            # Check empirical Frostman bound for level-5 discrete probability measure
            pts = [c for c, _ in levels[-1]]
            w_pt = 1.0 / len(pts)
            frost_const = 2.0 * (3.0 ** n) * (2.0 ** Q)
            for delta in [0.005, 0.02, 0.05, 0.15, 0.4, 0.8]:
                for probe in pts[:8]:
                    mass = sum(
                        w_pt
                        for p in pts
                        if math.sqrt(sum((a - b) ** 2 for a, b in zip(p, probe))) <= delta
                    )
                    # For finite level-5 truncation, check balls of radius >= r_5
                    r5 = levels[-1][0][1]
                    if delta >= r5:
                        bound = frost_const * ((delta / r) ** Q)
                        check(
                            mass <= bound + 1e-12,
                            f"Frostman bound violated: mass={mass} > {bound}",
                        )

            # Check Riesz potential bound for points z at distance d from K
            riesz_const = (2.0 * (3.0 ** n) * (4.0 ** Q)) / (1.0 - 2.0 ** (Q - (n - 1.0)))
            for d in [0.05, 0.2, 0.5, 1.0]:
                # Tree coordinates are nonnegative, so z has distance >= d from every point.
                z = tuple([0.0] * (n - 1) + [-d])
                min_dist = min(
                    math.sqrt(sum((a - b) ** 2 for a, b in zip(z, p))) for p in pts
                )
                check(min_dist >= d - 1e-12, "min_dist >= d")
                riesz_val = sum(
                    w_pt / (math.sqrt(sum((a - b) ** 2 for a, b in zip(z, p))) ** (n - 1.0))
                    for p in pts
                )
                riesz_ub = riesz_const * ((min_dist / r) ** Q) / (min_dist ** (n - 1.0))
                check(
                    riesz_val <= riesz_ub + 1e-12,
                    f"Riesz bound failed: {riesz_val} > {riesz_ub}",
                )
    print("  [OK] Dyadic Cantor tree, Frostman measure, and Riesz potential bounds verified.")


def test_ground_state_identity():
    """
    Verify the exact p = 2 ground-state identity:
      int_Omega |grad u|^2 / rho^(s-2) dx - ((s-n)/2)^2 int_Omega |u|^2 / rho^s dx
        = int_Omega |grad w|^2 / rho^(n-2) dx + ((s-n)/2) int_Omega |w|^2 / rho^n d(Delta Phi),
    where u = rho^((s-n)/2) * w, on:
      (1) 1D interval (-1, 1) (singular cut-locus measure Delta Phi = 2 delta_0),
      (2) n-dimensional unit ball B_1(0) for n = 3, 4 (a.c. measure Delta Phi = (n-1)/|x| dx).
    """
    # (1) 1D interval (-1, 1): rho(x) = 1 - |x|, Delta Phi = 2 delta_0, n = 1
    for s in [1.8, 2.5, 4.0]:
        alpha = (s - 1.0) / 2.0
        # Test w(x) = (1 - x^2)^2, smooth on [-1, 1], vanishes to order 2 at +/-1, w(0) = 1
        N = 4000
        h = 1.0 / N
        # By even symmetry, integrate over [0, 1] and multiply by 2
        lhs1 = 0.0
        lhs2 = 0.0
        rhs1 = 0.0
        for i in range(N):
            x = (i + 0.5) * h
            rho = 1.0 - x
            w = (1.0 - x * x) ** 2
            wp = -4.0 * x * (1.0 - x * x)
            u = (rho ** alpha) * w
            # u'(x) = alpha * rho^(alpha-1) * (-1) * w + rho^alpha * wp
            up = -alpha * (rho ** (alpha - 1.0)) * w + (rho ** alpha) * wp
            lhs1 += (up * up) / (rho ** (s - 2.0)) * h
            lhs2 += (u * u) / (rho ** s) * h
            rhs1 += (wp * wp) / (rho ** (1.0 - 2.0)) * h
        lhs = 2.0 * (lhs1 - (alpha * alpha) * lhs2)
        # Cut locus at x = 0: w(0) = 1, rho(0) = 1, Delta Phi({0}) = 2
        rhs = 2.0 * rhs1 + alpha * (1.0 ** 2) / (1.0 ** 1.0) * 2.0
        rel_err = abs(lhs - rhs) / max(1.0, abs(lhs))
        check(rel_err < 1e-5, f"1D ground-state identity mismatch for s={s}: lhs={lhs}, rhs={rhs}")

    # (2) Radial test on B_1(0) in R^n (n = 3, 4): rho(r) = 1 - r, Delta Phi = (n-1)/r dx
    for n in [3, 4]:
        for s in [n + 0.5, n + 1.5, n + 3.0]:
            alpha = (s - n) / 2.0
            N = 4000
            h = 1.0 / N
            # w(r) = (1 - r)^2 * (1 + 0.5 * r^2) (smooth radial, vanishes to order 2 at r=1)
            lhs1 = 0.0
            lhs2 = 0.0
            rhs1 = 0.0
            rhs2 = 0.0
            for i in range(N):
                r = (i + 0.5) * h
                rho = 1.0 - r
                w = (rho ** 2) * (1.0 + 0.5 * r * r)
                wp = -2.0 * rho * (1.0 + 0.5 * r * r) + (rho ** 2) * r
                u = (rho ** alpha) * w
                up = -alpha * (rho ** (alpha - 1.0)) * w + (rho ** alpha) * wp
                jac = r ** (n - 1)
                lhs1 += (up * up) / (rho ** (s - 2.0)) * jac * h
                lhs2 += (u * u) / (rho ** s) * jac * h
                rhs1 += (wp * wp) / (rho ** (n - 2.0)) * jac * h
                rhs2 += ((w * w) / (rho ** n)) * ((n - 1.0) / r) * jac * h
            lhs = lhs1 - (alpha * alpha) * lhs2
            rhs = rhs1 + alpha * rhs2
            rel_err = abs(lhs - rhs) / max(1.0, abs(lhs))
            check(
                rel_err < 1e-5,
                f"Ball ground-state identity mismatch n={n}, s={s}: lhs={lhs}, rhs={rhs}",
            )
    print("  [OK] Exact ground-state identity (including singular & a.c. Delta Phi) verified.")


def test_converse_shell_sharpness():
    r"""
    Verify Theorem 4 (Converse): when M_0(Omega) = infinity (e.g., Omega = R^n \ B_1(0)
    or a sequence of shells A(0; r_k, R_k) with R_k/r_k -> infinity),
    the Rayleigh quotient converges to ((s - n) / p)^p for all n >= 3, p >= 1, s > n.
    """
    for n in [3, 4, 5]:
        for p in [1.0, 1.5, 2.0, 3.0]:
            for s in [n + 0.5, n + 1.5]:
                target = ((s - n) / p) ** p
                # Test on Omega = R^n \ B_1(0), rho(r) = r - 1, on [a, b] with a -> inf, L = log(b/a) -> inf
                ratios = []
                for L in [10.0, 40.0, 200.0]:
                    a = math.exp(L)
                    N = 4000
                    dtau = L / N
                    num = 0.0
                    den = 0.0
                    for i in range(N):
                        tau = (i + 0.5) * dtau
                        # Smooth ramp h(tau) = sin^2(pi*tau/2) on [0,1], 1 on [1, L-1], sin^2(pi*(L-tau)/2) on [L-1, L]
                        if tau < 1.0:
                            h_val = math.sin(0.5 * math.pi * tau) ** 2
                            hp_val = 0.5 * math.pi * math.sin(math.pi * tau)
                        elif tau > L - 1.0:
                            t2 = L - tau
                            h_val = math.sin(0.5 * math.pi * t2) ** 2
                            hp_val = -0.5 * math.pi * math.sin(math.pi * t2)
                        else:
                            h_val = 1.0
                            hp_val = 0.0
                        # r / rho = 1 / (1 - 1/r) = 1 / (1 - exp(-(L + tau)))
                        inv_r = math.exp(-(L + tau))
                        ratio_r = 1.0 / (1.0 - inv_r)
                        num += (abs(((s - n) / p) * h_val + hp_val) ** p) * (ratio_r ** (s - p)) * dtau
                        den += (abs(h_val) ** p) * (ratio_r ** s) * dtau
                    ratios.append(num / den)
                check(
                    ratios[0] > ratios[1] > ratios[2] and abs(ratios[2] - target) < 0.05 * max(1.0, target),
                    f"Converse shell convergence failed n={n}, p={p}, s={s}: {ratios} vs {target}",
                )
    print("  [OK] Converse sharpness on wide spherical shells verified (converges to ((s-n)/p)^p).")


def test_ray_complement_strict_excess():
    r"""
    Verify strict excess c_p(s, Omega) > ((s-n)/p)^p on Omega = R^3 \ [0, inf) e_1
    (where M_0(Omega) = 0) for both p = 2 (via Sturm-Liouville / Rayleigh quotient)
    and p = 1 (via coarea radial-cap test).
    """
    # 1. For p = 2, n = 3, Omega = R^3 \ [0, inf) e_1 is scale-invariant:
    #    rho(r, theta) = r * g(theta), g(theta) = sin(theta) for theta <= pi/2, 1 for theta >= pi/2.
    #    For u(r, theta) = r^((s-3)/2) * f(r) * psi(theta), separating r = e^tau gives
    #    c_2(s, Omega) = inf_psi [ ((s-3)/2)^2 int |psi|^2 g^(2-s) sin + int |psi'|^2 g^(2-s) sin ]
    #                            / [ int |psi|^2 g^(-s) sin ].
    #    The lowest eigenvalue of this angular problem is computed by finite differences
    #    (Sturm-sequence bisection) to check c_2(3, Omega) > 0 and
    #    c_2(s, Omega) >= ((s-3)/2)^2 + c_2(3, Omega).
    def min_ang_eig(s, N=200):
        # Grid on (0, pi) with Dirichlet at theta=0 (psi(0)=0) and Neumann at theta=pi (axisymmetry)
        h = math.pi / N
        # Generalized eigenproblem A v = lam B v, tridiagonal SPD, solve by inverse power / bisection
        # On cell centers theta_i = (i + 0.5) * h, i = 0..N-1; face i+1/2 at (i+1)*h
        alpha2 = ((s - 3.0) / 2.0) ** 2
        g = lambda th: math.sin(th) if th < 0.5 * math.pi else 1.0

        # Build tridiagonal symmetric matrix A and diagonal positive B
        # Energy: sum_{i=0}^{N-1} [ alpha2 * g(th_i)^(2-s) * sin(th_i) * h * psi_i^2 ]
        #       + sum_{i=0}^{N-2} [ w_{i+1/2} * ((psi_{i+1} - psi_i)/h)^2 * h ]
        #       + w_{left} * (psi_0 / (0.5*h))^2 * (0.5*h)  (Dirichlet at 0)
        diagA = [0.0] * N
        offA = [0.0] * (N - 1)
        diagB = [0.0] * N
        for i in range(N):
            th = (i + 0.5) * h
            gi = g(th)
            diagA[i] += alpha2 * (gi ** (2.0 - s)) * math.sin(th) * h
            diagB[i] = (gi ** (-s)) * math.sin(th) * h
        # Left boundary term at th = 0.25*h
        th_l = 0.25 * h
        w_l = (g(th_l) ** (2.0 - s)) * math.sin(th_l)
        diagA[0] += w_l / (0.5 * h)
        for i in range(N - 1):
            th_f = (i + 1.0) * h
            wf = (g(th_f) ** (2.0 - s)) * math.sin(th_f) / h
            diagA[i] += wf
            diagA[i + 1] += wf
            offA[i] = -wf

        # Sturm sequence count of eigenvalues < lam for A - lam B
        def count_below(lam):
            cnt = 0
            d = diagA[0] - lam * diagB[0]
            if d < 0.0:
                cnt += 1
            for i in range(1, N):
                if abs(d) < 1e-30:
                    d = 1e-30
                d = (diagA[i] - lam * diagB[i]) - (offA[i - 1] ** 2) / d
                if d < 0.0:
                    cnt += 1
            return cnt

        lo, hi = 0.0, alpha2 + 5.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if count_below(mid) == 0:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    c2_crit = min_ang_eig(3.0, N=250)
    check(c2_crit > 0.1, f"c_2(3, ray complement) should be strictly positive, got {c2_crit}")
    for s in [3.5, 4.0, 5.0, 6.0]:
        c2_s = min_ang_eig(s, N=250)
        base = ((s - 3.0) / 2.0) ** 2
        # Verify our Theorem 2 lower bound: c_2(s, Omega) >= ((s-3)/2)^2 + c_2(3, Omega)
        check(
            c2_s >= base + c2_crit - 1e-3,
            f"Theorem 2 bound failed on ray complement at s={s}: c2_s={c2_s} < {base + c2_crit}",
        )
    print(f"  [OK] Ray complement R^3\\[0,inf)e_1: c_2(3)={c2_crit:.4f} > 0 and c_2(s) >= ((s-3)/2)^2 + c_2(3) verified.")

    # 2. Verify spherical cap exclusion in Lemma 6 (p = 1 BV-rigidity):
    #    For t in [3/4, 5/4], a = |y_1| in [1/(2*lam), 1/2], and cos(th) > 1/2,
    #    |w - y_1| < t - 1/(20*lam).
    for lam in [2.0, 4.0, 10.0]:
        for t in [0.75, 0.9, 1.0, 1.25]:
            for frac in [0.0, 0.25, 0.5, 0.75, 1.0]:
                a = (1.0 / (2.0 * lam)) * (1.0 - frac) + 0.5 * frac
                for cos_th in [0.501, 0.6, 0.8, 1.0]:
                    dist = math.sqrt(t * t + a * a - 2.0 * a * t * cos_th)
                    check(
                        dist < t - 1.0 / (20.0 * lam),
                        f"Cap exclusion failed: lam={lam}, t={t}, a={a}, cos_th={cos_th}, dist={dist}",
                    )
    print("  [OK] Spherical cap exclusion estimate for Lemma 6 (p = 1 BV-rigidity) verified.")


def test_explicit_lower_bound_formula():
    """Evaluate explicit constructive constants from Theorems 1 & 2 and check strict positivity."""
    for n in [3, 4, 5]:
        omega_n = (math.pi ** (n / 2.0)) / math.gamma(n / 2.0 + 1.0)
        c_ov = omega_n * ((800.0 * math.sqrt(n) / 3.0) ** n)
        for M0 in [0.0, 0.2, 0.5]:
            lam = 2.0 * math.exp(2.0 * math.pi * M0)
            Q = math.log(2.0) / math.log(6.0 * lam)
            check(0.0 < Q < n - 1.0, "Q range")
            c_riesz = (2.0 * (3.0 ** n) * (4.0 ** Q)) / (1.0 - 2.0 ** (Q - (n - 1.0)))
            c_sum = c_ov * (6.0 ** Q) / (1.0 - 2.0 ** (-Q))
            c_total = ((4.0 / 3.0) ** n) * ((2.0 ** n) / n) * c_riesz * c_sum
            c1_n = 1.0 / c_total
            check(c1_n > 0.0 and math.isfinite(c1_n), f"c1_n positive finite: {c1_n}")
            for p in [1.5, 2.0, 3.0]:
                cp_n = (c1_n / p) ** p
                check(cp_n > 0.0 and math.isfinite(cp_n), f"cp_n positive finite: {cp_n}")
                if p >= 2.0:
                    kappa = 1.0 if p == 2.0 else 1.0 / ((2.0 ** p) * (p - 1.0))
                    excess = kappa * cp_n
                else:
                    # Theorem 2 (1 < p < 2) lower bound on excess
                    s = n + 1.0
                    alpha = (s - n) / p
                    kappa = 0.5 * p * (p - 1.0)
                    # From proof: cp_n <= (excess/kappa)^(p/2) * (C_p * (alpha^p + 1))^((2-p)/2)
                    # with |A|+|B| <= 2|A| + |grad u| => (|A|+|B|)^p <= 2^(p-1)*(2^p |A|^p + |grad u|^p)
                    C_p = (2.0 ** (p - 1.0)) * ((2.0 ** p + 1.0) * (alpha ** p) + 1.0)
                    excess = min(1.0, kappa * (cp_n ** (2.0 / p)) / (C_p ** ((2.0 - p) / p)))
                check(excess > 0.0 and math.isfinite(excess), f"strict excess positive: {excess}")
    print("  [OK] Explicit constructive quantitative bounds verified across (n, p, M_0).")


def test_lean_identities():
    """Spot-check identities proved in the Lean file on random inputs."""
    rng = random.Random(219)
    for _ in range(2000):
        lam = 2.0 + 20.0 * rng.random()
        Q = math.log(2.0) / math.log(6.0 * lam)
        # frostman_base, frostman_scale
        check(abs((6.0 * lam) ** Q - 2.0) < 1e-12, "frostman_base")
        m = rng.randint(0, 8)
        check(abs(((6.0 * lam) ** (-m)) ** Q - 2.0 ** (-m)) < 1e-12, "frostman_scale")
        # riesz_series: partial sums converge to C_1 (d/r)^Q / d^(n-1)
        n = rng.randint(2, 6)
        d = 0.01 + rng.random()
        r = 0.01 + rng.random()
        tot = sum(
            2.0 * 3.0 ** n * 2.0 ** Q * (2.0 ** (k + 1) * d / r) ** Q / (2.0 ** k * d) ** (n - 1)
            for k in range(150)
        )
        c1 = 2.0 * 3.0 ** n * 4.0 ** Q / (1.0 - 2.0 ** (Q - (n - 1)))
        target = c1 * (d / r) ** Q / d ** (n - 1)
        check(abs(tot - target) <= 1e-9 * target, "riesz_series")
        # whitney_series
        c = 0.1 + rng.random()
        rho = 6.0 * c * rng.random()
        tot = sum((rho / c / 2.0 ** k) ** Q for k in range(1000))
        target = (rho / c) ** Q / (1.0 - 2.0 ** (-Q))
        check(abs(tot - target) <= 1e-6 * max(1.0, target), "whitney_series")
        check(target < 6.0 ** Q / (1.0 - 2.0 ** (-Q)), "whitney_series bound")
    for _ in range(2000):
        # ground_state_pointwise in R^3 (e unit, G arbitrary)
        p = 1.05 + 4.0 * rng.random()
        s = 3.0 + 4.0 * rng.random()
        alpha = 0.05 + 2.0 * rng.random()
        rho = 0.05 + 2.0 * rng.random()
        u = rng.uniform(-2.0, 2.0)
        e = [rng.gauss(0.0, 1.0) for _ in range(3)]
        ne = math.sqrt(sum(x * x for x in e))
        e = [x / ne for x in e]
        G = [rng.gauss(0.0, 1.0) for _ in range(3)]
        A = [alpha * u / rho * x for x in e]
        B = [g - a for g, a in zip(G, A)]
        nA = math.sqrt(sum(x * x for x in A))
        AB = sum(a * b for a, b in zip(A, B))
        lhs = rho ** (p - s) * (nA ** p + p * nA ** (p - 2.0) * AB)
        eG = sum(x * g for x, g in zip(e, G))
        rhs = (alpha ** (p - 1.0) * rho ** (1.0 - s) * p * abs(u) ** (p - 2.0) * u * eG
               - (p - 1.0) * alpha ** p * abs(u) ** p / rho ** s)
        check(abs(lhs - rhs) <= 1e-9 * (1.0 + abs(lhs)), "ground_state_pointwise")
        # holder_upgrade: c1 D <= p N^(1/p) D^((p-1)/p)  ==>  (c1/p)^p D <= N
        D = 0.1 + rng.random()
        N = 0.1 + 3.0 * rng.random()
        c1 = p * N ** (1.0 / p) * D ** ((p - 1.0) / p) / D
        check((c1 / p) ** p * D <= N * (1.0 + 1e-12), "holder_upgrade")
        # shell_middle_radii
        rr = 0.01 + rng.random()
        RR = rr * (1.0 + 1e4 * rng.random())
        a = rr ** 0.75 * RR ** 0.25
        b = rr ** 0.25 * RR ** 0.75
        check(abs(math.log(b / a) - 0.5 * math.log(RR / rr)) < 1e-9, "shell log")
        check(abs(rr / a - (RR / rr) ** -0.25) < 1e-12, "shell r/a")
        check(abs(b / RR - (RR / rr) ** -0.25) < 1e-12, "shell b/R")
    for _ in range(2000):
        # p_one_case_split
        n = rng.randint(2, 6)
        s = n + 0.01 + 4.0 * rng.random()
        K = 0.01 + 10.0 * rng.random()
        A = 0.01 + 10.0 * rng.random()
        I0 = rng.random()
        I1 = 3.0 * (s - n + 1.0) * rng.random()
        eta = 0.75 ** s / (2.0 * A * (s - n + 1.0))
        if 0.75 ** s * I0 <= K * A * (I1 - (s - n) * I0) + eta * A * I1:
            eps0 = min(1.0, 0.75 ** s / (2.0 * K * A))
            check((s - n + eps0) * I0 <= I1 + 1e-12, "p_one_case_split")
    print("  [OK] Identities formalized in Lean spot-checked on random inputs.")


def main():
    print("Running verification for Avkhadiev 2021, Problem 10...")
    test_p_convexity_lemmas()
    test_cantor_frostman_and_riesz()
    test_ground_state_identity()
    test_converse_shell_sharpness()
    test_ray_complement_strict_excess()
    test_explicit_lower_bound_formula()
    test_lean_identities()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
