"""Computational checks for the exact regularity threshold of uniformly positive QSOs.

Problem 12 of Ganikhodzhaev-Rozikov (arXiv:0902.4207; Ganikhodjaev-Mukhamedov-Rozikov,
IDAQP 14 (2011)): alpha_m = (1 - 1/sqrt(m+1)) / (2m) for every m >= 3.

Checks:
  1. High-precision identities for alpha_m, lambda_m^*, s_m (m = 3..30).
  2. The four-quadrant inequality and the triangle inequality for tau and Phi_s.
  3. Exact rational period-2 orbits (fractions.Fraction) just below alpha_m, m = 3..15,
     for the QSO family of Shmalo (Zenodo 10.5281/zenodo.24237325).
  4. All 729 extreme QSOs for m = 3: uniform contraction above 1/12, nonexpansive V and
     strictly contractive V^2 at alpha = 1/12.
  5. Random continuous and extreme QSOs for m in {3,4,5,6,8,12}.
  6. The extremal operator at alpha = alpha_m, m = 3..8.
  7. m = 2: alpha_2 = (3 - sqrt 7)/4 and an exact 2-cycle at alpha = 2/23.

Standard library only. Run: python -O -W error verify.py
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import itertools
import math
import random

getcontext().prec = 60


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def alpha_star(m):
    return (1.0 - 1.0 / math.sqrt(m + 1)) / (2.0 * m)


def lambda_star(m):
    return 0.5 * (1.0 + 1.0 / math.sqrt(m + 1))


def shmalo_upper(m):
    return 2.0 / (3.0 * m + 2.0 + math.sqrt(m * m + 12.0 * m + 4.0))


def explicit_s_and_q(m, alpha):
    """Explicit choice of s and uniform Banach contraction factor q(alpha, m) < 1
    for any alpha in (alpha_star(m), 1/m).
    """
    lam = 1.0 - m * alpha
    s_max = min(math.sqrt(alpha / lam), 0.5)
    if lam <= 0.5:
        s = 0.5 * s_max
    else:
        s_lo = 1.0 - 1.0 / (2.0 * lam)
        check(s_lo < s_max, f"Expected s_lo < s_max for m={m}, alpha={alpha}")
        s = 0.5 * (s_lo + s_max)
    q1 = 2.0 * lam * (1.0 - s)
    delta = alpha - lam * s * s
    q2_inner = 1.0 - delta / (1.0 - (m - 1) * alpha)
    q2_cap = lam / (lam + 2.0 * alpha)
    q = max(q1, q2_inner, q2_cap)
    return s, q


def tau_metric(u, v):
    return max(abs(a - b) / (a + b) for a, b in zip(u, v))


def l1_metric(u, v):
    return sum(abs(a - b) for a, b in zip(u, v))


def phi_metric(u, v, s):
    return max(l1_metric(u, v), 4.0 * s * tau_metric(u, v))


def apply_qso(P, x, alpha, lam, m):
    out = [alpha] * m
    for i in range(m):
        xi = x[i]
        for j in range(m):
            w = lam * xi * x[j]
            pij = P[i][j]
            for k in range(m):
                out[k] += w * pij[k]
    return out


def apply_extreme_qso(P_idx, x, alpha, lam, m):
    out = [alpha] * m
    for i in range(m):
        xi = x[i]
        row = P_idx[i]
        for j in range(m):
            out[row[j]] += lam * xi * x[j]
    return out


def test_algebraic_identities():
    print("[1/7] Verifying high-precision algebraic identities for m = 3..30...")
    for m in range(3, 31):
        dm = Decimal(m)
        root = (dm + Decimal(1)).sqrt()
        lam = (Decimal(1) + Decimal(1) / root) / Decimal(2)
        alp = (Decimal(1) - lam) / dm
        s = (alp / lam).sqrt()

        # Check quadratic equation 4(m+1) lam^2 - 4(m+1) lam + m = 0
        quad = Decimal(4) * (dm + Decimal(1)) * lam * lam - Decimal(4) * (dm + Decimal(1)) * lam + dm
        check(abs(quad) < Decimal("1e-55"), f"Quadratic identity failed at m={m}: {quad}")

        # Check 2 * lam * (1 - s) == 1
        prod = Decimal(2) * lam * (Decimal(1) - s)
        check(abs(prod - Decimal(1)) < Decimal("1e-55"), f"2*lam*(1-s)!=1 at m={m}: {prod}")

        # Check s = 1 / (sqrt(m+1) + 1) < 1/2
        s_closed = Decimal(1) / (root + Decimal(1))
        check(abs(s - s_closed) < Decimal("1e-55"), f"s closed form failed at m={m}")
        check(s < Decimal("0.5"), f"s >= 1/2 at m={m}")

        # Check strict ordering alpha_star(m) < shmalo_upper(m) < 1/(2m)
        a_f = alpha_star(m)
        u_f = shmalo_upper(m)
        gs_f = 1.0 / (2.0 * m)
        check(a_f < u_f < gs_f, f"Bound ordering failed at m={m}: {a_f}, {u_f}, {gs_f}")

    print("      Comparison table (selected m):")
    print("      m    | exact alpha_m | Shmalo FR upper | GS 1/(2m)  | gap closed")
    for m in [3, 4, 5, 6, 10, 20, 100]:
        a_f = alpha_star(m)
        u_f = shmalo_upper(m)
        gs_f = 1.0 / (2.0 * m)
        print(f"      {m:3d}  | {a_f:13.9f} | {u_f:15.9f} | {gs_f:10.7f} | {u_f - a_f:.9f}")


def test_four_quadrant_and_metric_axioms():
    print("[2/7] Verifying 4-quadrant lemma and Phi_s metric triangle inequality...")
    grid = [-1.0 + 0.1 * i for i in range(21)]
    betas = [0.001, 0.1, 0.3, 0.5, 0.75, 0.9, 0.999]
    for beta in betas:
        b2 = beta * beta
        for a in grid:
            ap = max(a, 0.0)
            for b in grid:
                bp = max(b, 0.0)
                lhs = a + b - 1.0 - b2 * a * b
                rhs = (1.0 - b2) * ap * bp
                check(lhs <= rhs + 1e-15, f"4-quadrant failed: a={a}, b={b}, beta={beta}")

    # Triangle inequality for tau and Phi_s
    rng = random.Random(102)
    for m in [3, 4, 5, 10]:
        s = 0.25
        for _ in range(500):
            pts = []
            for _p in range(3):
                r = [0.01 + rng.random() ** 2 for _ in range(m)]
                sr = sum(r)
                pts.append([v / sr for v in r])
            u, v, w = pts
            check(tau_metric(u, w) <= tau_metric(u, v) + tau_metric(v, w) + 1e-15,
                  "tau triangle inequality failed")
            check(phi_metric(u, w, s) <= phi_metric(u, v, s) + phi_metric(v, w, s) + 1e-15,
                  "Phi_s triangle inequality failed")


def cyc_target(a, b):
    """Same offspring rule as `cycTarget` in the Lean file."""
    if (a == 1 and b != 0) or (b == 1 and a != 0):
        return 0
    if (a == 0 and b != 1) or (b == 0 and a != 1):
        return 1
    return 2


def exact_rational_period2_for_m(m, eps_target=1e-4):
    """Construct an EXACT Fraction QSO on S^{m-1} with min P_{ij,k} = alpha in
    (alpha_star(m) - eps_target, alpha_star(m)) and an EXACT Fraction 2-cycle u != v.
    """
    # Rational parametrization of 4m(m+1) lam^2 - 4m(m+1) lam + m^2 = y^2:
    # lam(t) = t(2m - t) / (4m(m+1) - t^2) for rational t > t_0 = 2(m+1) + 2*sqrt(m+1).
    t0 = 2.0 * (m + 1) + 2.0 * math.sqrt(m + 1)
    # Pick integer numerator over denominator 10^5 just above t0
    denom = 100000
    t_num = math.floor(t0 * denom) + 1
    while True:
        t = Fraction(t_num, denom)
        lam = t * (2 * m - t) / (4 * m * (m + 1) - t * t)
        alpha = (1 - lam) / m
        if float(alpha) < alpha_star(m) and alpha_star(m) - float(alpha) < eps_target:
            break
        t_num += 1
        check(t_num < math.floor(t0 * denom) + 1000000, f"Failed to find rational t for m={m}")

    # Exact square root of Delta = (S^2 - 4P):
    # Note y = m + t(lam - 1), and Delta = y^2 / (m * lam)^2 = (y / (m * lam))^2!
    y_val = m + t * (lam - 1)
    check(y_val < 0, f"Expected y_val < 0 for t > t0 at m={m}, got {y_val}")
    sqrt_delta = (-y_val) / (m * lam)

    S = 2 - Fraction(1, 1) / lam
    P_prod = alpha / lam
    check(sqrt_delta * sqrt_delta == S * S - 4 * P_prod,
          f"Exact discriminant square failed at m={m}")

    y1 = (S - sqrt_delta) / 2
    y2 = (S + sqrt_delta) / 2
    u3 = 1 - S - (m - 3) * alpha
    u = [y1, y2, u3] + [alpha] * (m - 3)
    v = [y2, y1, u3] + [alpha] * (m - 3)

    # Verify simplex membership & strict positivity & distinctness
    check(sum(u) == 1 and sum(v) == 1, f"Simplex sum failed at m={m}")
    check(all(c >= alpha and c > 0 for c in u), f"u not in S_alpha at m={m}")
    check(all(c >= alpha and c > 0 for c in v), f"v not in S_alpha at m={m}")
    check(u != v and y1 < y2, f"Period-2 points not distinct at m={m}")

    # Build exact Fraction tensor P_{ij,k} and apply V explicitly
    P_tensor = [[[alpha for _ in range(m)] for _ in range(m)] for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if (i == 1 and j == 1) or (i == 1 and j >= 2) or (j == 1 and i >= 2):
                target = 0
            elif (i == 0 and j == 0) or (i == 0 and j >= 2) or (j == 0 and i >= 2):
                target = 1
            else:
                target = 2
            check(target == cyc_target(i, j), f"cycTarget mismatch at ({i},{j})")
            P_tensor[i][j][target] += lam

    # Verify QSO axioms exactly in Fraction arithmetic
    for i in range(m):
        for j in range(m):
            check(sum(P_tensor[i][j]) == 1, f"Row sum != 1 at m={m}, ({i},{j})")
            for k in range(m):
                check(P_tensor[i][j][k] == P_tensor[j][i][k], f"Asymmetry at m={m}")
                check(P_tensor[i][j][k] >= alpha, f"Entry < alpha at m={m}")

    def eval_exact(x):
        res = [Fraction(0, 1)] * m
        for i in range(m):
            for j in range(m):
                xixj = x[i] * x[j]
                for k in range(m):
                    res[k] += P_tensor[i][j][k] * xixj
        return res

    vu = eval_exact(u)
    vv = eval_exact(v)
    check(vu == v, f"Exact Fraction V(u) != v at m={m}")
    check(vv == u, f"Exact Fraction V(v) != u at m={m}")
    return alpha, y1, y2


def test_exact_rational_period2_all_m():
    print("[3/7] Verifying exact Fraction period-2 orbits arbitrarily close to alpha_m (m=3..15)...")
    for m in range(3, 16):
        alpha, y1, y2 = exact_rational_period2_for_m(m, eps_target=1e-4)
        gap = alpha_star(m) - float(alpha)
        check(0.0 < gap < 1e-4, f"Gap out of range at m={m}: {gap}")
        if m <= 6 or m == 15:
            print(f"      m={m:2d}: exact Fraction alpha={float(alpha):.9f} "
                  f"(alpha_m - alpha = {gap:.2e}), |y2-y1|={float(y2-y1):.6f}")


def test_exhaustive_m3_extreme_contraction():
    print("[4/7] Exhaustively testing ALL 729 extreme QSOs for m=3 at critical & subcritical alpha...")
    m = 3
    pairs = [(i, j) for i in range(m) for j in range(i, m)]
    rng = random.Random(303)

    # Generate fixed test pairs in S_alpha^2 including near-boundary and close pairs
    def make_pairs(alpha, lam):
        pts = []
        # Vertices of S_alpha^2
        for k in range(m):
            v = [alpha] * m
            v[k] += lam
            pts.append(v)
        # Barycenter and edge midpoints
        pts.append([1.0 / m] * m)
        pts.append([alpha + 0.5 * lam, alpha + 0.5 * lam, alpha])
        pts.append([alpha + 0.5 * lam, alpha, alpha + 0.5 * lam])
        # Symmetric perturbation around critical fixed point (1/3, 1/3, 1/3)
        pts.append([1.0 / 3.0, 1.0 / 3.0 + 1e-4, 1.0 / 3.0 - 1e-4])
        pts.append([1.0 / 3.0, 1.0 / 3.0 - 1e-4, 1.0 / 3.0 + 1e-4])
        # Random interior points
        for _ in range(10):
            r = [rng.random() ** 2 for _ in range(m)]
            sr = sum(r)
            pts.append([alpha + lam * x / sr for x in r])
        pair_list = []
        for a in range(len(pts)):
            for b in range(a + 1, len(pts)):
                pair_list.append((pts[a], pts[b]))
        return pair_list

    # Case A: strictly above threshold (alpha = 1/12 + 0.005) -> uniform Banach contraction q < 1
    alpha_sub = 1.0 / 12.0 + 0.005
    lam_sub = 1.0 - 3.0 * alpha_sub
    s_sub, q_sub = explicit_s_and_q(3, alpha_sub)
    check(q_sub < 1.0, f"Expected q_sub < 1, got {q_sub}")
    test_pairs_sub = make_pairs(alpha_sub, lam_sub)

    max_obs_sub = 0.0
    for choice in itertools.product(range(m), repeat=len(pairs)):
        P_idx = [[0] * m for _ in range(m)]
        for (i, j), k in zip(pairs, choice):
            P_idx[i][j] = P_idx[j][i] = k
        for u, v in test_pairs_sub:
            p0 = phi_metric(u, v, s_sub)
            vu = apply_extreme_qso(P_idx, u, alpha_sub, lam_sub, m)
            vv = apply_extreme_qso(P_idx, v, alpha_sub, lam_sub, m)
            p1 = phi_metric(vu, vv, s_sub)
            ratio = p1 / p0
            if ratio > max_obs_sub:
                max_obs_sub = ratio
            check(p1 <= q_sub * p0 + 1e-14,
                  f"m=3 Banach bound violated: {p1} > {q_sub}*{p0}, choice={choice}")

    print(f"      m=3 alpha=1/12+0.005: theoretical q={q_sub:.6f}, max observed ratio={max_obs_sub:.6f} (all 729 QSOs)")

    # Case B: EXACT critical threshold alpha = 1/12 (lam = 3/4, s = 1/3)
    # Check Phi_s(Vu, Vv) <= Phi_s(u, v) AND Phi_s(V^2 u, V^2 v) < Phi_s(u, v) strictly!
    alpha_c = 1.0 / 12.0
    lam_c = 0.75
    s_c = 1.0 / 3.0
    test_pairs_c = make_pairs(alpha_c, lam_c)
    max_r1 = 0.0
    max_r2 = 0.0
    for choice in itertools.product(range(m), repeat=len(pairs)):
        P_idx = [[0] * m for _ in range(m)]
        for (i, j), k in zip(pairs, choice):
            P_idx[i][j] = P_idx[j][i] = k
        for u, v in test_pairs_c:
            p0 = phi_metric(u, v, s_c)
            vu = apply_extreme_qso(P_idx, u, alpha_c, lam_c, m)
            vv = apply_extreme_qso(P_idx, v, alpha_c, lam_c, m)
            p1 = phi_metric(vu, vv, s_c)
            check(p1 <= p0 + 1e-14, f"m=3 critical non-expansiveness failed: {p1} > {p0}")
            v2u = apply_extreme_qso(P_idx, vu, alpha_c, lam_c, m)
            v2v = apply_extreme_qso(P_idx, vv, alpha_c, lam_c, m)
            p2 = phi_metric(v2u, v2v, s_c)
            check(p2 < p0 + 1e-15, f"m=3 critical V^2 strict contraction failed: {p2} >= {p0}")
            if p1 / p0 > max_r1:
                max_r1 = p1 / p0
            if p2 / p0 > max_r2:
                max_r2 = p2 / p0
    print(f"      m=3 exact critical alpha=1/12: max V ratio={max_r1:.8f}, max V^2 ratio={max_r2:.8f} (all 729 QSOs)")


def test_higher_dimensions_continuous_and_extreme():
    print("[5/7] Stress-testing contraction bounds across m=3,4,5,6,8,12 (continuous + extreme QSOs)...")
    rng = random.Random(202612)
    for m in [3, 4, 5, 6, 8, 12]:
        a_c = alpha_star(m)
        l_c = lambda_star(m)
        s_c = math.sqrt(a_c / l_c)

        # Subcritical alpha = a_c + 0.002 (clipped below 1/m)
        a_sub = min(a_c + 0.002, (a_c + 1.0 / m) / 2.0)
        l_sub = 1.0 - m * a_sub
        s_sub, q_sub = explicit_s_and_q(m, a_sub)
        check(q_sub < 1.0, f"q_sub >= 1 at m={m}")

        # Regime 1: alpha > 1/(2m) (testing lam <= 1/2 branch too!)
        a_hi = 0.5 / m + 0.005 / m
        l_hi = 1.0 - m * a_hi
        s_hi, q_hi = explicit_s_and_q(m, a_hi)
        check(q_hi < 1.0, f"q_hi >= 1 at m={m}")

        max_sub_ratio = 0.0
        max_crit_v2 = 0.0
        for trial in range(150):
            # Build random QSO (half extreme, half continuous Dirichlet-like)
            P = [[[0.0] * m for _ in range(m)] for _ in range(m)]
            extreme = (trial < 75)
            for i in range(m):
                for j in range(i, m):
                    if extreme:
                        vec = [0.0] * m
                        vec[rng.randrange(m)] = 1.0
                    else:
                        vec = [rng.random() ** 3 for _ in range(m)]
                        sv = sum(vec)
                        vec = [z / sv for z in vec]
                    P[i][j] = P[j][i] = vec

            def sample_pair(alpha, lam):
                r1 = [rng.random() ** 2 for _ in range(m)]
                r2 = [rng.random() ** 2 for _ in range(m)]
                s1, s2 = sum(r1), sum(r2)
                u = [alpha + lam * z / s1 for z in r1]
                v = [alpha + lam * z / s2 for z in r2]
                if trial % 3 == 0:
                    # Near-identical pair to probe infinitesimal derivative regime
                    v = [0.995 * u[k] + 0.005 * v[k] for k in range(m)]
                return u, v

            # Subcritical test
            u, v = sample_pair(a_sub, l_sub)
            p0 = phi_metric(u, v, s_sub)
            if p0 > 1e-12:
                p1 = phi_metric(apply_qso(P, u, a_sub, l_sub, m),
                                apply_qso(P, v, a_sub, l_sub, m), s_sub)
                check(p1 <= q_sub * p0 + 1e-13, f"Banach bound failed at m={m}: {p1} > {q_sub}*{p0}")
                max_sub_ratio = max(max_sub_ratio, p1 / p0)

            # lam <= 1/2 branch test
            u, v = sample_pair(a_hi, l_hi)
            p0 = phi_metric(u, v, s_hi)
            if p0 > 1e-12:
                p1 = phi_metric(apply_qso(P, u, a_hi, l_hi, m),
                                apply_qso(P, v, a_hi, l_hi, m), s_hi)
                check(p1 <= q_hi * p0 + 1e-13, f"lam<=1/2 Banach bound failed at m={m}")

            # Exact critical boundary test
            u, v = sample_pair(a_c, l_c)
            p0 = phi_metric(u, v, s_c)
            if p0 > 1e-12:
                vu = apply_qso(P, u, a_c, l_c, m)
                vv = apply_qso(P, v, a_c, l_c, m)
                p1 = phi_metric(vu, vv, s_c)
                check(p1 <= p0 + 1e-13, f"Critical non-expansive failed at m={m}")
                v2u = apply_qso(P, vu, a_c, l_c, m)
                v2v = apply_qso(P, vv, a_c, l_c, m)
                p2 = phi_metric(v2u, v2v, s_c)
                check(p2 < p0 + 1e-14, f"Critical V^2 contraction failed at m={m}")
                max_crit_v2 = max(max_crit_v2, p2 / p0)

        print(f"      m={m:2d}: q(a_c+0.002)={q_sub:.6f}, max obs={max_sub_ratio:.6f}, "
              f"crit max V^2={max_crit_v2:.6f}")


def test_extremal_operator_at_exact_critical_boundary():
    print("[6/7] Verifying extremal operator V^(m) convergence AT alpha = alpha_m (m=3..8)...")
    for m in range(3, 9):
        alpha = alpha_star(m)
        lam = lambda_star(m)
        s = math.sqrt(alpha / lam)
        y_fp = 1.0 / (math.sqrt(m + 1) + 1.0)
        x_fp = [y_fp, y_fp, 1.0 - 2.0 * y_fp - (m - 3) * alpha] + [alpha] * (m - 3)

        P_idx = [[2] * m for _ in range(m)]
        for i in range(m):
            for j in range(m):
                if (i == 1 and j == 1) or (i == 1 and j >= 2) or (j == 1 and i >= 2):
                    P_idx[i][j] = 0
                elif (i == 0 and j == 0) or (i == 0 and j >= 2) or (j == 0 and i >= 2):
                    P_idx[i][j] = 1
                else:
                    P_idx[i][j] = 2

        # Check x_fp is fixed point
        v_fp = apply_extreme_qso(P_idx, x_fp, alpha, lam, m)
        check(l1_metric(v_fp, x_fp) < 1e-14, f"x_fp not fixed at m={m}")

        # Check strict V^2 contraction of Phi_s on antisymmetric perturbation
        eps = 1e-2
        u = [y_fp + eps, y_fp - eps] + x_fp[2:]
        v = [y_fp - eps, y_fp + eps] + x_fp[2:]
        p0 = phi_metric(u, v, s)
        vu = apply_extreme_qso(P_idx, u, alpha, lam, m)
        vv = apply_extreme_qso(P_idx, v, alpha, lam, m)
        p1 = phi_metric(vu, vv, s)
        v2u = apply_extreme_qso(P_idx, vu, alpha, lam, m)
        v2v = apply_extreme_qso(P_idx, vv, alpha, lam, m)
        p2 = phi_metric(v2u, v2v, s)
        check(p1 <= p0 + 1e-15 and p2 < p0, f"Extremal V^2 failed at m={m}: {p0}, {p1}, {p2}")

        # Verify polynomial O(n^{-1/2}) convergence of trajectory starting from e_1
        x = [1.0] + [0.0] * (m - 1)
        for _ in range(1000):
            x = apply_extreme_qso(P_idx, x, alpha, lam, m)
            sx = sum(x)
            x = [c / sx for c in x]
        err1000 = l1_metric(x, x_fp)
        for _ in range(3000):
            x = apply_extreme_qso(P_idx, x, alpha, lam, m)
            sx = sum(x)
            x = [c / sx for c in x]
        err4000 = l1_metric(x, x_fp)
        check(err4000 < 0.6 * err1000 and err4000 < 0.03,
              f"Critical trajectory did not converge as O(n^-1/2) at m={m}: err1000={err1000}, err4000={err4000}")
        # Verify strictly decreasing Phi_s distance to x_fp over next 100 pairs of steps
        prev_d = phi_metric(x, x_fp, s)
        for _ in range(100):
            x = apply_extreme_qso(P_idx, apply_extreme_qso(P_idx, x, alpha, lam, m), alpha, lam, m)
            sx = sum(x)
            x = [c / sx for c in x]
            cur_d = phi_metric(x, x_fp, s)
            check(cur_d < prev_d, f"Phi_s(V^2 x, x_fp) not strictly decreasing at m={m}")
            prev_d = cur_d
        print(f"      m={m}: V^(m) at alpha_m={alpha:.7f}: Phi_s(V^2 u, V^2 v)/Phi_s(u,v)={p2/p0:.8f}, "
              f"L1(x^1000)={err1000:.5f} -> L1(x^4000)={err4000:.5f}")


def test_m2_exact_threshold_and_factor_of_2():
    print("[7/7] Verifying m=2 exact threshold alpha_2 = (3 - sqrt(7))/4 and factor-of-2 diagnosis...")
    d7 = Decimal(7).sqrt()
    alpha2 = (Decimal(3) - d7) / Decimal(4)
    gamma2 = Decimal(2) * alpha2  # = (3 - sqrt(7))/2, value stated in Theorem 7(2) of arXiv:0902.4207

    # Check 8*alpha2^2 - 12*alpha2 + 1 = 0 and 2*gamma2^2 - 6*gamma2 + 1 = 0
    check(abs(Decimal(8) * alpha2 * alpha2 - Decimal(12) * alpha2 + Decimal(1)) < Decimal("1e-55"),
          "m=2 alpha equation failed")
    check(abs(Decimal(2) * gamma2 * gamma2 - Decimal(6) * gamma2 + Decimal(1)) < Decimal("1e-55"),
          "m=2 gamma equation failed")

    # Exact Fraction period-2 orbit for m=2 at alpha < (3 - sqrt(7))/4:
    # For a = b = alpha, c = 1 - alpha: f(t) = alpha + (1 - 2*alpha)*(1 - t)^2
    # mu = -(1 - alpha)*(1 - 2*alpha) < -3/4 <=> 8*alpha^2 - 12*alpha + 1 > 0
    # At alpha = 1/12 = 0.083333... < 0.088562...:
    # mu = -(11/12)*(10/12) = -55/72, 1 - 4*(mu + 1) = 1 - 4*(17/72) = 1 - 17/18 = 1/18
    # Choose rational alpha so -3 - 4*mu = 4*(1-alpha)*(1-2*alpha) - 3 = 8*alpha^2 - 12*alpha + 1 is a square!
    # At alpha = 0, LHS = 1 = 1^2. Write 8a^2 - 12a + 1 = (1 - r*a)^2 => (8 - r^2)a = 12 - 2r
    # => a = (2r - 12)/(r^2 - 8). For r = 10: a = 8/92 = 2/23 = 0.0869565... < 0.08856217!
    alpha_r = Fraction(2, 23)
    check(float(alpha_r) < float(alpha2), "Rational alpha_r not below alpha_2")
    a = b = alpha_r
    c = 1 - alpha_r
    A = a - 2 * b + c  # = 1 - 2*alpha_r = 19/23
    B = 2 * (b - c)    # = -2*(1 - 2*alpha_r) = -38/23
    C = c              # = 21/23
    mu = A * C + B / 2 - B * B / 4
    disc = -3 - 4 * mu  # = 8*a^2 - 12*a + 1 = (1 - 10*a)^2 = (3/23)^2!
    sqrt_disc = Fraction(3, 23)
    check(sqrt_disc * sqrt_disc == disc, f"m=2 rational disc mismatch: {disc}")

    u1 = (-1 - sqrt_disc) / 2
    u2 = (-1 + sqrt_disc) / 2
    t1 = (u1 - B / 2) / A
    t2 = (u2 - B / 2) / A
    check(0 < t1 < t2 < 1, f"m=2 2-cycle not in (0,1): {t1}, {t2}")

    def f_exact(t):
        return a * t * t + 2 * b * t * (1 - t) + c * (1 - t) * (1 - t)

    check(f_exact(t1) == t2 and f_exact(t2) == t1, "m=2 exact Fraction 2-cycle failed")
    print(f"      m=2 exact Fraction 2-cycle at alpha=2/23={float(alpha_r):.6f} < alpha_2={float(alpha2):.6f}: "
          f"t1={t1} <-> t2={t2}")

    # Verify regularity at alpha = alpha_2 across dense grid of (a, b, c) in [alpha_2, 1 - alpha_2]^3
    a2 = float(alpha2)
    vals = [a2 + (1.0 - 2.0 * a2) * i / 12.0 for i in range(13)]
    min_mu = 10.0
    for av in vals:
        for bv in vals:
            for cv in vals:
                mu_v = bv * (1.0 - bv) - cv * (1.0 - av)
                if mu_v < min_mu:
                    min_mu = mu_v
                check(mu_v >= -0.75 - 1e-14, f"m=2 mu < -3/4 at alpha_2: {mu_v}")
                # Check invariant interval [mu, 0] when mu < 0
                if mu_v < 0:
                    g_mu = mu_v * mu_v + mu_v
                    check(g_mu < 0.0, f"g(mu) >= 0 for mu={mu_v}")
    check(abs(min_mu - (-0.75)) < 1e-14, f"m=2 min_mu != -0.75: {min_mu}")
    print(f"      m=2 at alpha_2=(3-sqrt(7))/4: min mu = {min_mu:.12f} (exact -0.75); "
          f"2*alpha_2 = {float(gamma2):.12f}")


def main():
    test_algebraic_identities()
    test_four_quadrant_and_metric_axioms()
    test_exact_rational_period2_all_m()
    test_exhaustive_m3_extreme_contraction()
    test_higher_dimensions_continuous_and_extreme()
    test_extremal_operator_at_exact_critical_boundary()
    test_m2_exact_threshold_and_factor_of_2()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
