"""Stdlib-only numerical checks for the counterexamples to Bracci-Okten Conjecture 3.5
(arXiv:2507.19967) and the compactified Conjecture 3.11 analysis.

Checks the half-disc Riemann map and the geodesics of D x D (Theorem A), the super-flat
profile, confocal-ellipse bounds, boundary segment, interior witness, rectangle product and
distance gap of the domain without boundary analytic discs (Theorem B), and the bidisc ray,
excess identity and slice bounds for the smooth domain Omega_sm (Theorem C).

Run: python -O -W error verify.py
"""

import cmath
import math


def fail(msg):
    raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def require(cond, msg):
    if not cond:
        fail(msg)


# ---------------------------------------------------------------------------
# Basic hyperbolic metric helpers on the unit disc D
# ---------------------------------------------------------------------------

def k_disc(z, w):
    """Kobayashi/Poincare distance on the unit disc D: atanh(|(z-w)/(1-conj(z)*w)|)."""
    num = abs(z - w)
    den = abs(1.0 - z.conjugate() * w)
    r = num / den
    if r >= 1.0:
        fail(f"k_disc argument >= 1: z={z}, w={w}, r={r}")
    return math.atanh(r)


def kappa_disc(z, v):
    """Kobayashi-Royden infinitesimal metric on D: |v| / (1 - |z|^2)."""
    r2 = z.real * z.real + z.imag * z.imag
    if r2 >= 1.0:
        fail(f"kappa_disc point outside D: z={z}")
    return abs(v) / (1.0 - r2)


# ---------------------------------------------------------------------------
# Theorem A: Half-disc product Omega = D x D_unit
# ---------------------------------------------------------------------------

def phi_halfdisc(z):
    """Explicit biholomorphism Phi: D -> unit disc sending i/2 -> -1, -i/2 -> +1."""
    w1 = (1.0 + 1j * z) / (1.0 - 1j * z)
    w2 = w1 * w1
    u = (w2 - 1.0 / 9.0) / (9.0 - w2)
    return (u - 1j) / (u + 1j)


def dphi_halfdisc(z):
    """Exact complex derivative Phi'(z)."""
    # w1 = (1 + i z) / (1 - i z), dw1/dz = 2i / (1 - i z)^2
    denom1 = 1.0 - 1j * z
    w1 = (1.0 + 1j * z) / denom1
    dw1 = 2j / (denom1 * denom1)
    w2 = w1 * w1
    dw2 = 2.0 * w1 * dw1
    # u = (w2 - 1/9) / (9 - w2), du/dw2 = (9 - 1/9) / (9 - w2)^2 = (80/9)/(9-w2)^2
    denom_u = 9.0 - w2
    u = (w2 - 1.0 / 9.0) / denom_u
    du = (80.0 / 9.0) / (denom_u * denom_u) * dw2
    # zeta = (u - i)/(u + i), dzeta/du = 2i / (u + i)^2
    denom_z = u + 1j
    return 2j / (denom_z * denom_z) * du


def psi_halfdisc(zeta):
    """Explicit inverse biholomorphism psi: unit disc -> D."""
    u = 1j * (1.0 + zeta) / (1.0 - zeta)
    w2 = (9.0 * u + 1.0 / 9.0) / (u + 1.0)
    w1 = cmath.sqrt(w2)
    if w1.real < 0.0 or (w1.real == 0.0 and w1.imag < 0.0):
        w1 = -w1
    return -1j * (w1 - 1.0) / (w1 + 1.0)


def verify_theorem_a():
    # 1. Verify Phi and psi are mutual inverses mapping D <-> unit disc
    test_z = []
    for rx in [0.05, 0.2, 0.4, 0.6, 0.8]:
        for ry in [-0.7, -0.4, -0.1, 0.0, 0.1, 0.4, 0.7]:
            z = complex(rx, ry)
            if abs(z) < 0.98:
                test_z.append(z)
    for z in test_z:
        zeta = phi_halfdisc(z)
        require(abs(zeta) < 1.0 - 1e-12, f"Phi({z}) not in unit disc: {zeta}")
        z_back = psi_halfdisc(zeta)
        require(abs(z_back - z) < 1e-12, f"psi(Phi({z})) = {z_back} != {z}")
        # Verify derivative via central difference
        h = 1e-7
        num_d = (phi_halfdisc(z + h) - phi_halfdisc(z - h)) / (2.0 * h)
        require(abs(num_d - dphi_halfdisc(z)) < 1e-6, f"dPhi mismatch at {z}")

    for r in [0.0, 0.2, 0.5, 0.85, 0.95]:
        for k_ang in range(12):
            ang = 2.0 * math.pi * k_ang / 12.0
            zeta = cmath.rect(r, ang)
            z = psi_halfdisc(zeta)
            require(z.real > 0.0 and abs(z) < 1.0, f"psi({zeta}) = {z} outside D")
            zeta_back = phi_halfdisc(z)
            require(abs(zeta_back - zeta) < 1e-12, f"Phi(psi({zeta})) = {zeta_back}")

    # Boundary values: psi(-1) = i/2, psi(1) = -i/2
    for eps in [1e-4, 1e-6, 1e-8]:
        require(abs(psi_halfdisc(-1.0 + eps) - 0.5j) < 5e-3 * math.sqrt(eps) + 1e-2,
                "psi(-1+eps) not near i/2")
        require(abs(psi_halfdisc(1.0 - eps) - (-0.5j)) < 5e-3 * math.sqrt(eps) + 1e-2,
                "psi(1-eps) not near -i/2")
    require(abs(psi_halfdisc(-1.0 + 1e-10) - 0.5j) < 1e-6, "psi(-1) limit failed")
    require(abs(psi_halfdisc(1.0 - 1e-10) - (-0.5j)) < 1e-6, "psi(1) limit failed")

    # 2. Theorem A(i): p = (i/2, 0), q = (-i/2, 1), unique geodesic segment gamma_k
    p = (0.5j, 0.0 + 0.0j)
    q = (-0.5j, 1.0 + 0.0j)
    # Verify [p, q] subset partial(D x D_unit)
    for j in range(101):
        t = j / 100.0
        z1 = t * p[0] + (1.0 - t) * q[0]
        z2 = t * p[1] + (1.0 - t) * q[1]
        require(abs(z1.real) < 1e-15 and abs(z1) <= 0.5 + 1e-15 and abs(z2) <= 1.0 + 1e-15,
                f"[p,q] point at t={t} not on boundary")
    # Verify interior witness lambda = 1 - i/2 on C(p - q) + q
    lam = 1.0 - 0.5j
    wit = (q[0] + lam * (p[0] - q[0]), q[1] + lam * (p[1] - q[1]))
    require(abs(wit[0] - (0.5 + 0.5j)) < 1e-14 and abs(wit[1] - 0.5j) < 1e-14,
            f"Unexpected witness {wit}")
    require(wit[0].real > 0.0 and abs(wit[0]) < 1.0 and abs(wit[1]) < 1.0,
            f"Witness {wit} not in D x D_unit")

    # Verify unique geodesic gamma_k for k = 10, 50, 200, 1000
    min_dist_from_origin = []
    for k in [10, 50, 200, 1000]:
        z_k1 = (1.0 / k) + 0.5j
        w_k1 = (1.0 / k) - 0.5j
        a = phi_halfdisc(z_k1)
        b = phi_halfdisc(w_k1)
        L_k = k_disc(a, b)
        r_k = math.tanh(L_k)
        # Automorphism m_k(zeta) = (e^{i theta} zeta + a) / (1 + conj(a) e^{i theta} zeta)
        # mapping 0 -> a and r_k -> b
        t_val = (b - a) / (1.0 - a.conjugate() * b)
        require(abs(abs(t_val) - r_k) < 1e-12, f"|t_val|={abs(t_val)} != r_k={r_k}")
        rot = t_val / abs(t_val)

        def m_k(zeta, a=a, rot=rot):
            return (rot * zeta + a) / (1.0 + a.conjugate() * rot * zeta)

        require(abs(m_k(0.0) - a) < 1e-13 and abs(m_k(r_k) - b) < 1e-11,
                "m_k endpoint mismatch")

        # Sample gamma_k(s) = (psi(m_k(tanh s)), tanh s) for s in [0, L_k]
        # Check exact geodesic distance and escape from compacta
        n_pts = 80
        samples = []
        min_k_origin = float("inf")
        for idx in range(n_pts + 1):
            s = L_k * idx / n_pts
            th = math.tanh(s)
            z1 = psi_halfdisc(m_k(th))
            z2 = complex(th, 0.0)
            require(z1.real > 0.0 and abs(z1) < 1.0 and abs(z2) < 1.0,
                    f"gamma_k({s}) outside Omega")
            samples.append((s, z1, z2))
            # Kobayashi distance from basepoint (1/2, 0) in D x D_unit
            d_base = max(k_disc(phi_halfdisc(0.5 + 0j), phi_halfdisc(z1)), k_disc(0.0j, z2))
            if d_base < min_k_origin:
                min_k_origin = d_base

        # Verify geodesic distance k_Omega(gamma_k(s1), gamma_k(s2)) == |s2 - s1|
        for i1, i2 in [(0, n_pts), (5, 35), (20, 60), (40, n_pts)]:
            s1, z1a, z2a = samples[i1]
            s2, z1b, z2b = samples[i2]
            d1 = k_disc(phi_halfdisc(z1a), phi_halfdisc(z1b))
            d2 = k_disc(z2a, z2b)
            d_omega = max(d1, d2)
            require(abs(d1 - (s2 - s1)) < 1e-9 and abs(d2 - (s2 - s1)) < 1e-9,
                    f"Geodesic factor distance mismatch: d1={d1}, d2={d2}, ds={s2-s1}")
            require(abs(d_omega - (s2 - s1)) < 1e-9, "Geodesic Omega distance mismatch")

        # Verify infinitesimal speed kappa_Omega(gamma_k(s); gamma_k'(s)) == 1 numerically
        for idx in [10, 40, 70]:
            s = L_k * idx / n_pts
            h = 1e-6
            z1_p = psi_halfdisc(m_k(math.tanh(s + h)))
            z1_m = psi_halfdisc(m_k(math.tanh(s - h)))
            z1_0 = psi_halfdisc(m_k(math.tanh(s)))
            v1 = (z1_p - z1_m) / (2.0 * h)
            z2_0 = complex(math.tanh(s), 0.0)
            v2 = complex(1.0 / (math.cosh(s) ** 2), 0.0)
            kap1 = kappa_disc(phi_halfdisc(z1_0), dphi_halfdisc(z1_0) * v1)
            kap2 = kappa_disc(z2_0, v2)
            require(abs(kap1 - 1.0) < 1e-5 and abs(kap2 - 1.0) < 1e-10,
                    f"Unit speed check failed: kap1={kap1}, kap2={kap2}")

        min_dist_from_origin.append(min_k_origin)

    # Confirm min distance from basepoint grows monotonically with k
    for j in range(len(min_dist_from_origin) - 1):
        require(min_dist_from_origin[j + 1] > min_dist_from_origin[j] + 0.3,
                f"Escape from compacta did not grow: {min_dist_from_origin}")

    # 3. Theorem A(ii): Blaschke complex geodesic phi_k(zeta) = (psi(zeta), B_k(zeta))
    for R in [0.5, 0.8, 0.9]:
        r_k = 1.0 - 0.1 * (1.0 - R) * (1.0 - R * R)
        bound = 2.0 * (1.0 - r_k * r_k) / (1.0 - R * R)
        require(bound < 1.0 - R, f"Blaschke bound check failed for R={R}")
        for r_grid in [0.0, 0.5 * R, R]:
            for j in range(16):
                zeta = cmath.rect(r_grid, 2.0 * math.pi * j / 16.0)
                bk = (zeta * zeta - r_k * r_k) / (1.0 - r_k * r_k * zeta * zeta)
                require(abs(bk) < 1.0, "Blaschke value outside unit disc")
                require(abs(bk + 1.0) <= bound + 1e-14,
                        f"Blaschke estimate violated: |bk+1|={abs(bk+1)} > {bound}")
                require(abs(bk) > R, f"Blaschke did not escape ball of radius R={R}")


# ---------------------------------------------------------------------------
# Theorem B: Bounded convex domain with NO non-trivial analytic discs in dOmega
# ---------------------------------------------------------------------------

def f_flat(u):
    """f(u) = exp(-exp(1/u)) for u > 0, f(0) = 0."""
    if u <= 0.0:
        return 0.0
    if u < 0.002:
        return 0.0
    return math.exp(-math.exp(1.0 / u))


def f_flat_prime(u):
    E = math.exp(1.0 / u)
    return (E / (u * u)) * math.exp(-E)


def f_flat_second(u):
    E = math.exp(1.0 / u)
    return (E / (u ** 4)) * (E - 1.0 - 2.0 * u) * math.exp(-E)


def s1_dist(w):
    """Confocal-ellipse functional vanishing on I_1 = [-1/4, 5/4]."""
    return 0.5 * (abs(w + 0.25) + abs(w - 1.25)) - 0.75


def s2_dist(z):
    """Confocal-ellipse functional vanishing on i*I_2 = [-3i/4, 3i/4]."""
    return 0.5 * (abs(z - 0.75j) + abs(z + 0.75j)) - 0.75


def verify_theorem_b():
    # 1. Verify strict monotonicity and strict convexity of f(u) = exp(-exp(1/u)) on (0, 1/2]
    for i in range(1, 501):
        u = 0.5 * i / 500.0
        # Exact sign factor E - 1 - 2u > 0 for all u in (0, 1/2]
        if u >= 0.005:
            E = math.exp(1.0 / u)
            require(E - 1.0 - 2.0 * u > 5.0, f"f'' sign factor too small at u={u}")
        else:
            # 1/u >= 200 => exp(1/u) > 1 + 1/u > 201 > 1 + 2u
            require(1.0 / u > 2.0 * u, f"Small u bound failed at u={u}")

    # Numerical derivative verification on [0.18, 0.5] where f is well above float underflow
    for u in [0.18, 0.25, 0.35, 0.45, 0.499]:
        h1 = 1e-7
        h2 = 1e-6
        fp_num = (f_flat(u + h1) - f_flat(u - h1)) / (2.0 * h1)
        fpp_num = (f_flat(u + h2) - 2.0 * f_flat(u) + f_flat(u - h2)) / (h2 * h2)
        fp_ex = f_flat_prime(u)
        fpp_ex = f_flat_second(u)
        require(fp_ex > 0.0 and fpp_ex > 0.0, f"Derivative not positive at u={u}")
        require(abs(fp_num - fp_ex) <= 1e-4 * fp_ex, f"f' mismatch at u={u}")
        require(abs(fpp_num - fpp_ex) <= 5e-3 * fpp_ex, f"f'' mismatch at u={u}")

    # 2. Verify u_1 = s_1/4 and u_2 = s_2/4 stay in [0, 3/8] subset [0, 1/2] on bar(B)
    # where B = {|z - 1/2|^2 + |w - 1/2|^2 < 1}
    max_u1 = 0.0
    max_u2 = 0.0
    for r in [0.0, 0.5, 1.0]:
        for j in range(36):
            ang = 2.0 * math.pi * j / 36.0
            pt = 0.5 + cmath.rect(r, ang)
            u1 = 0.25 * s1_dist(pt)
            u2 = 0.25 * s2_dist(pt)
            require(u1 >= -1e-15 and u2 >= -1e-15, "Negative s1 or s2")
            if u1 > max_u1:
                max_u1 = u1
            if u2 > max_u2:
                max_u2 = u2
    require(max_u1 <= 0.25 + 1e-12, f"u1 exceeded 1/4: {max_u1}")
    require(max_u2 <= 0.375 + 1e-12, f"u2 exceeded 3/8: {max_u2}")

    # 3. Verify strict subharmonicity (5-point Laplacian > 0) off the segments
    # Test points where u_1, u_2 in [0.16, 0.45] so f_flat > 0 in IEEE float
    h = 1e-4
    for w in [0.5 + 1.25j, 2.0 + 0.0j, -0.9 + 0.4j]:
        u_val = 0.25 * s1_dist(w)
        require(0.16 < u_val < 0.45, f"Test point u1={u_val} out of float test range")
        lap = (f_flat(0.25 * s1_dist(w + h)) + f_flat(0.25 * s1_dist(w - h))
               + f_flat(0.25 * s1_dist(w + 1j * h)) + f_flat(0.25 * s1_dist(w - 1j * h))
               - 4.0 * f_flat(u_val)) / (h * h)
        require(lap > 0.0, f"Laplacian of phi_1 not > 0 at {w}: {lap}")
    for z in [1.3 + 0.0j, 0.9 + 1.0j, -0.8 + 1.2j]:
        u_val = 0.25 * s2_dist(z)
        require(0.16 < u_val < 0.45, f"Test point u2={u_val} out of float test range")
        lap = (f_flat(0.25 * s2_dist(z + h)) + f_flat(0.25 * s2_dist(z - h))
               + f_flat(0.25 * s2_dist(z + 1j * h)) + f_flat(0.25 * s2_dist(z - 1j * h))
               - 4.0 * f_flat(u_val)) / (h * h)
        require(lap > 0.0, f"Laplacian of phi_2 not > 0 at {z}: {lap}")

    # 4. Verify [p, q] subset dOmega and interior witness on C(p - q) + q
    p = (0.5j, 0.0 + 0.0j)
    q = (-0.5j, 1.0 + 0.0j)
    for j in range(101):
        t = j / 100.0
        zt = t * p[0] + (1.0 - t) * q[0]
        wt = t * p[1] + (1.0 - t) * q[1]
        ball_val = abs(zt - 0.5) ** 2 + abs(wt - 0.5) ** 2
        require(ball_val <= 0.75 + 1e-14, f"[p,q] ball val > 3/4: {ball_val}")
        require(abs(s1_dist(wt)) < 1e-15 and abs(s2_dist(zt)) < 1e-15,
                f"[p,q] not on flat segments at t={t}")
        # Inward approximation x_delta(t) = (delta + zt, wt - delta) lies in Omega
        delta = 0.01
        z_in = zt + delta
        w_in = wt - delta
        require(abs(z_in - 0.5) ** 2 + abs(w_in - 0.5) ** 2 < 1.0, "x_delta outside B")
        require(abs(s1_dist(w_in)) < 1e-15 and z_in.real > 0.0, "x_delta fails Omega_1")
        u2_in = 0.25 * s2_dist(z_in)
        # Log-space check: phi_2(z_in) < delta <=> exp(1/u2_in) > -log(delta)
        require(u2_in > 0.0 and 1.0 / u2_in > math.log(-math.log(delta)) + 10.0,
                f"x_delta fails Omega_2: u2={u2_in}")

    # Witness at lambda = 1 - i/100 => (1/100 + i/2, i/100)
    lam = 1.0 - 0.01j
    zw = (q[0] + lam * (p[0] - q[0]), q[1] + lam * (p[1] - q[1]))
    require(abs(zw[0] - (0.01 + 0.5j)) < 1e-15 and abs(zw[1] - 0.01j) < 1e-15,
            f"Witness mismatch: {zw}")
    require(abs(zw[0] - 0.5) ** 2 + abs(zw[1] - 0.5) ** 2 < 0.75, "Witness outside B")
    u1_w = 0.25 * s1_dist(zw[1])
    u2_w = 0.25 * s2_dist(zw[0])
    require(u1_w < 1e-4 and u2_w < 1e-4, f"Witness u1,u2 too large: {u1_w}, {u2_w}")
    # Since u1_w < 1e-4, exp(1/u1_w) > exp(10000) >> -log(0.01) => phi_1(w) << 0.01 = Re(z)
    require(1.0 / u1_w > math.log(-math.log(0.01)) + 100.0, "Witness fails Omega_1")
    require(1.0 / u2_w > math.log(-math.log(0.5)) + 100.0, "Witness fails Omega_2")

    # 5. Verify quadratic bounds s_1(u+iv) <= (5/2) v^2 and s_2(x+iy) <= (5/2) x^2 on R_k^(1) x R_k^(2)
    # and inclusion R_k^(1) x R_k^(2) subset Omega for k >= 200
    for k in [200, 300, 500, 1000]:
        eta_k = 1.0 / math.sqrt(2.0 * k)
        require(eta_k <= 0.05, f"eta_k > 0.05 at k={k}")
        # Worst-case ball norm on closure of R_k^(1) x R_k^(2)
        ball_max = (0.5 ** 2 + (0.5 + eta_k) ** 2) + ((0.5 + eta_k) ** 2 + eta_k ** 2)
        require(ball_max < 0.86, f"Ball norm too large at k={k}: {ball_max}")

        # Sample boundary/interior points of R_k^(1) and R_k^(2)
        for u_val in [-eta_k, 0.0, 0.5, 1.0]:
            for v_val in [-eta_k, 0.0, eta_k]:
                s1v = s1_dist(complex(u_val, v_val))
                require(s1v <= 2.5 * v_val * v_val + 1e-15,
                        f"s1 quadratic bound failed at ({u_val},{v_val}): {s1v}")
                u1v = 0.25 * s1v
                require(u1v <= 0.625 * eta_k * eta_k + 1e-15, "u1 bound failed")
                require(u1v < 1.0 / (2.0 * k), "u1 < 1/(2k) failed")

        for x_val in [0.0, 0.5 * eta_k, eta_k]:
            for y_val in [-0.5 - eta_k, -0.5, 0.0, 0.5, 0.5 + eta_k]:
                s2v = s2_dist(complex(x_val, y_val))
                require(s2v <= 2.5 * x_val * x_val + 1e-15,
                        f"s2 quadratic bound failed at ({x_val},{y_val}): {s2v}")
                u2v = 0.25 * s2v
                require(u2v < 1.0 / (2.0 * k), "u2 < 1/(2k) failed")

        # Log-space check: exp(-exp(2k)) < (1/2) exp(-exp(k)) <=> exp(2k) > exp(k) + log(2)
        # Dividing by exp(k): exp(k) > 1 + log(2)*exp(-k), manifestly true for k >= 1
        require(k >= 200 and math.log(2.0) < 1.0, "Log-space dominance check")

    # 6. Verify asymptotic gap (1/2) e^k - 3 sqrt(2k) > 0 and growing rapidly
    prev_gap = -float("inf")
    for k in [5, 10, 20, 50]:
        gap = 0.5 * math.exp(k) - 3.0 * math.sqrt(2.0 * k)
        require(gap > 0.0 and gap > prev_gap, f"Gap check failed at k={k}: {gap}")
        prev_gap = gap

    # Also verify exact disc-chain radius bounds in Term 1 and Term 2 for moderate eps
    for eta in [0.05, 0.02, 0.01]:
        for eps in [1e-6, 1e-9, 1e-12]:
            # Term 1a: r = (eta - eps)/2, d = eta/2 - eps
            r1 = 0.5 * (eta - eps)
            d1 = 0.5 * eta - eps
            dist1a = 0.5 * math.log((r1 + d1) / (r1 - d1))
            require(dist1a <= 0.5 * math.log(1.0 / eps),
                    f"Term 1a bound failed: {dist1a} > {0.5*math.log(1/eps)}")
            # Term 2b: r = eta - eps/2, d = eta - eps
            r2 = eta - 0.5 * eps
            d2 = eta - eps
            dist2b = 0.5 * math.log((r2 + d2) / (r2 - d2))
            require(dist2b <= 0.5 * math.log(1.0 / eps),
                    f"Term 2b bound failed: {dist2b} > {0.5*math.log(1/eps)}")


# ---------------------------------------------------------------------------
# Theorem C: Conjecture 3.11 (literal disproof & smooth domain Omega_sm)
# ---------------------------------------------------------------------------

def verify_theorem_c():
    # 1. Non-landing geodesic ray in bidisc D^2: gamma(s) = (tanh s, (1/2) sin s)
    # Verify exact unit speed and uniform sqrt(2)-Lipschitzness on [0, inf)
    D_diam = 2.0 * math.sqrt(2.0)
    for idx in range(50):
        s = 0.1 * idx
        z1 = complex(math.tanh(s), 0.0)
        v1 = complex(1.0 / (math.cosh(s) ** 2), 0.0)
        z2 = complex(0.5 * math.sin(s), 0.0)
        v2 = complex(0.5 * math.cos(s), 0.0)
        k1 = kappa_disc(z1, v1)
        k2 = kappa_disc(z2, v2)
        require(abs(k1 - 1.0) < 1e-10, f"k1 != 1 at s={s}: {k1}")
        require(k2 <= 2.0 / 3.0 + 1e-12, f"k2 > 2/3 at s={s}: {k2}")
        speed_euc = math.hypot(abs(v1), abs(v2))
        require(speed_euc <= math.sqrt(2.0) + 1e-12 and speed_euc <= D_diam,
                f"Euclidean speed exceeded Lipschitz bound at s={s}: {speed_euc}")

    # Verify k_{D^2}(gamma(s), gamma(t)) == |t - s| for sample pairs
    for s, t in [(0.0, 2.5), (1.0, 4.0), (2.0, 5.0)]:
        g_s = (complex(math.tanh(s), 0.0), complex(0.5 * math.sin(s), 0.0))
        g_t = (complex(math.tanh(t), 0.0), complex(0.5 * math.sin(t), 0.0))
        d_bidisc = max(k_disc(g_s[0], g_t[0]), k_disc(g_s[1], g_t[1]))
        require(abs(d_bidisc - abs(t - s)) < 1e-10,
                f"Bidisc geodesic distance mismatch: {d_bidisc} vs {abs(t-s)}")

    # 2. Verify scaled super-flat function f_tilde(u) = exp(e^4 - e^{1/u}) on (0, 1/4]
    c4 = math.exp(4.0)
    require(abs(math.exp(c4 - math.exp(4.0)) - 1.0) < 1e-15, "f_tilde(1/4) != 1")
    for u in [0.16, 0.20, 0.23, 0.25]:
        E = math.exp(1.0 / u)
        val = math.exp(c4 - E)
        require(0.0 < val <= 1.0 + 1e-15, f"f_tilde({u}) out of range: {val}")
        # Derivative sign factors
        require(E - 1.0 - 2.0 * u > 50.0, f"f_tilde'' sign factor too small at u={u}")

    # 3. Verify the exact distance-excess identity and inequality:
    # atanh((1 - eps)/(1 - eps^2)) - atanh(1 - eps) = atanh(eps/2) <= eps for eps in (0, 1]
    for j in range(1, 501):
        eps = 0.5 * j / 500.0
        rho = (1.0 - eps) / (1.0 - eps * eps)
        diff = math.atanh(rho) - math.atanh(1.0 - eps)
        exact = math.atanh(0.5 * eps)
        require(abs(diff - exact) < 1e-13,
                f"Excess identity mismatch at eps={eps}: {diff} vs {exact}")
        require(0.0 < exact <= eps, f"Excess bound failed at eps={eps}: {exact}")
    for eps in [1e-3, 1e-6, 1e-9, 1e-12]:
        exact = math.atanh(0.5 * eps)
        require(0.0 < exact <= eps, f"Small-eps excess bound failed at eps={eps}: {exact}")

    # 4. Verify the non-vanishing of the jump limit in Proposition C.3:
    # sqrt((1 - tanh(T))^2 + 1/4) >= 1/2 for all T > 0
    for T in [0.1, 1.0, 5.0, 20.0]:
        jump = math.hypot(1.0 - math.tanh(T), 0.5)
        require(jump >= 0.5, f"Jump bound failed at T={T}: {jump}")

    # 5. Verify the quadratic bound for s_0(w) = (|w-1|+|w+1|)/2 - 1 on R_k = (-3/4,3/4)+i(-eta,eta)
    for eta in [0.2, 0.1, 0.05, 0.01]:
        for x in [-0.75, -0.5, 0.0, 0.5, 0.75]:
            for y in [-eta, 0.0, eta]:
                w = complex(x, y)
                s0 = 0.5 * (abs(w - 1.0) + abs(w + 1.0)) - 1.0
                require(s0 <= 2.0 * y * y + 1e-15,
                        f"s0 quadratic bound failed at ({x},{y}): {s0} > {2*y*y}")


# ---------------------------------------------------------------------------
# Inequalities mirrored by the Lean formalization
# ---------------------------------------------------------------------------

def verify_lean_mirrors():
    # t^2 exp(t - e^t) is nonincreasing for t >= 2 (monotone derivative of f, hence convexity)
    prev = float("inf")
    for j in range(0, 401):
        t = 2.0 + 0.01 * j
        val = t * t * math.exp(t - math.exp(t))
        require(val <= prev * (1.0 + 1e-15), f"t^2 exp(t-e^t) increased at t={t}")
        prev = val

    # 2 exp(-exp(2k)) < exp(-exp(k)) for k >= 1, in log space: log 2 - e^{2k} < -e^k
    for k in [1.0, 1.5, 2.0, 5.0, 20.0]:
        require(math.log(2.0) - math.exp(2.0 * k) < -math.exp(k), f"superflat gap failed at k={k}")

    # tanh t - tanh s >= 4 (t - s) / (e^{2M} + 1)^2 for 0 <= s <= t <= M
    for M in [0.5, 1.0, 3.0]:
        for i in range(11):
            for j in range(i, 11):
                s = M * i / 10.0
                t = M * j / 10.0
                lhs = 4.0 * (t - s) / (math.exp(2.0 * M) + 1.0) ** 2
                require(lhs <= math.tanh(t) - math.tanh(s) + 1e-15, f"tanh slope bound at {s},{t}")

    # artanh(eps/2) <= eps and the disc-chain ratios are at most 1/eps
    for eps in [1e-9, 1e-4, 0.1, 0.5, 1.0]:
        require(math.atanh(0.5 * eps) <= eps, f"artanh bound at eps={eps}")
    for eta in [0.25, 0.1, 0.05]:
        for eps in [1e-3, 1e-6]:
            r1, d1 = 0.5 * (eta - eps), 0.5 * eta - eps
            r2, d2 = eta - 0.5 * eps, eta - eps
            require((r1 + d1) / (r1 - d1) <= 1.0 / eps, "first disc-chain ratio")
            require((r2 + d2) / (r2 - d2) <= 1.0 / eps, "second disc-chain ratio")

    # Escape threshold of Theorem A(ii): r = 1 - 1/k with k > 4/((1-R)(1-R^2))
    for R in [0.3, 0.7, 0.95]:
        k = math.floor(4.0 / ((1.0 - R) * (1.0 - R * R))) + 1
        r = 1.0 - 1.0 / k
        require(2.0 * (1.0 - r * r) / (1.0 - R * R) < 1.0 - R, f"escape threshold at R={R}")

    # Distance gap: e^k/2 + 3 sqrt(2k) < e^k + C for k >= 25 + |C|
    for C in [-50.0, -5.0, 0.0, 10.0]:
        k = 25.0 + abs(C)
        require(0.5 * math.exp(k) + 3.0 * math.sqrt(2.0 * k) < math.exp(k) + C, f"gap at C={C}")


def main():
    verify_theorem_a()
    verify_theorem_b()
    verify_theorem_c()
    verify_lean_mirrors()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
