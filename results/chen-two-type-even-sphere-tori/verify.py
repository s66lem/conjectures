"""Independent stdlib-only verifier for Bang-Yen Chen's Problem 7 (ARXM-30171).

Verifies the explicit family of compact, embedded, mass-symmetric, orthogonal
2-type tori lying fully in S^8(1) subset E^9, the continuous deformations lying
fully in S^10(1) subset E^11 and S^12(1) subset E^13, and the closed forms used in
lean/Conjectures/ChenTwoTypeEvenSphereTori.lean (shape operator, normal
derivative of H', first normal space at sn = 0, Gauss curvature).

Run with:
    python -O -W error verify.py
"""

from fractions import Fraction
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic over Q (Fraction), variable s = sn^2(t, k)
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a, b):
    return poly_add(a, [-c for c in b])


def poly_scale(a, c):
    c = Fraction(c)
    if c == 0:
        return []
    return poly_trim([x * c for x in a])


def poly_mul(a, b):
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return poly_trim(res)


def poly_eval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_diff(p):
    return poly_trim([p[i] * i for i in range(1, len(p))])


# ---------------------------------------------------------------------------
# Exact symbolic verification for general rational (q, u, w)
# ---------------------------------------------------------------------------

def family_params(q, u=Fraction(0), w=Fraction(0)):
    q = Fraction(q)
    u = Fraction(u)
    w = Fraction(w)
    check(q > 1, "q must satisfy q > 1")
    check(0 <= u < q / (2 * q + 1), "u out of valid range")
    check(0 <= w < 3 * (q + 1) ** 2 / ((2 * q + 1) * (q + 2)), "w out of valid range")

    k2 = (q * q - 1) / (q * (q + 2))
    R = (q * q + q + 1) / (q * (q + 2))
    check(R * R == 1 - k2 + k2 * k2, "R^2 != 1 - k^2 + k^4")

    E_high = 6 * (q + 1) / (q + 2)
    c_high = (q + 2) / (3 * (q + 1))

    # Unit weights for n=1: a_sn*s + a_cn*(1-s) + a_dn*(1 - k^2 s) = 1
    a_dn = u
    a_cn = 1 - u
    a_sn = 1 - u + k2 * u

    # Unit weights for n=2: b0*(s-c_high)^2 + b1*(1-s)(1-k^2 s) + b2*s(1-k^2 s) + b3*s(1-s) = 1
    b0 = 9 * ((q * q - 1) ** 2 + q * (2 * q + 1) * (q + 2) * w) / ((q + 2) ** 2 * (2 * q + 1) ** 2)
    b1 = q * (q + 2) * (3 * (q + 1) ** 2 - (2 * q + 1) * w) / ((q + 1) ** 2 * (2 * q + 1) ** 2)
    b2 = q * (3 * (q + 1) ** 2 - q * (q + 2) * w) / ((q + 1) ** 2 * (q + 2))
    b3 = w

    check(a_sn > 0 and a_cn > 0 and a_dn >= 0, "n=1 weights positivity")
    check(b0 > 0 and b1 > 0 and b2 > 0 and b3 >= 0, "n=2 weights positivity")

    # Energies Ep_unit > 0 and Eq_unit < 0
    Ep = (q - (2 * q + 1) * u) / (q * (q + 2))
    Eq = ((2 * q + 1) * (q + 2) * w - 3 * (q + 1) ** 2) / ((q + 1) ** 2 * (q + 2))
    check(Ep > 0 and Eq < 0, "Opposite-sign Neumann energies required")

    rho = -Eq / Ep
    cp2 = rho / (rho + 1)
    cq2 = Fraction(1) / (rho + 1)
    lam_p = 2 * (rho + 1) / (rho + 3)
    lam_q = 6 * (rho + 1) / (rho + 3)

    check(cp2 + cq2 == 1, "c_p^2 + c_q^2 != 1")
    check(cp2 * lam_p + cq2 * lam_q == 2, "c_p^2 lam_p + c_q^2 lam_q != 2")
    check(cp2 * Ep + cq2 * Eq == 0, "Neumann energy balance failed")
    check(0 < lam_p < 2 < lam_q, "Eigenvalue ordering 0 < lam_p < 2 < lam_q failed")
    check(lam_q == 3 * lam_p, "lam_q != 3 lam_p")

    return {
        "q": q, "u": u, "w": w, "k2": k2, "R": R,
        "E_high": E_high, "c_high": c_high,
        "a_sn": a_sn, "a_cn": a_cn, "a_dn": a_dn,
        "b0": b0, "b1": b1, "b2": b2, "b3": b3,
        "Ep": Ep, "Eq": Eq, "cp2": cp2, "cq2": cq2,
        "lam_p": lam_p, "lam_q": lam_q,
        "A_theta": q * (q + 2),
    }


def verify_exact_algebraic(q, u=Fraction(0), w=Fraction(0)):
    p = family_params(q, u, w)
    q = p["q"]
    k2 = p["k2"]
    E_high = p["E_high"]
    c_high = p["c_high"]
    lam_p, lam_q = p["lam_p"], p["lam_q"]
    cp2, cq2 = p["cp2"], p["cq2"]
    A = p["A_theta"]

    # Polynomial building blocks in s = sn^2(t)
    one = [Fraction(1)]
    s_poly = [Fraction(0), Fraction(1)]
    cn2 = [Fraction(1), Fraction(-1)]
    dn2 = [Fraction(1), -k2]
    s_minus_c = [-c_high, Fraction(1)]

    # Conformal factor y(s) = (E_high - 6 k^2 s) / lam_q
    y_poly = poly_scale([E_high, -6 * k2], Fraction(1) / lam_q)
    check(poly_eval(y_poly, Fraction(0)) > 0, "y(0) <= 0")
    check(poly_eval(y_poly, Fraction(1)) > 0, "y(1) <= 0")

    # 1. Sphere identities |x_p|^2 = cp2 and |x_q|^2 = cq2
    norm_xp2 = poly_scale(
        poly_add(
            poly_add(poly_scale(s_poly, p["a_sn"]), poly_scale(cn2, p["a_cn"])),
            poly_scale(dn2, p["a_dn"]),
        ),
        cp2,
    )
    check(poly_sub(norm_xp2, [cp2]) == [], f"|x_p|^2 != cp2 for q={q}")

    norm_xq2 = poly_scale(
        poly_add(
            poly_add(
                poly_scale(poly_mul(s_minus_c, s_minus_c), p["b0"]),
                poly_scale(poly_mul(cn2, dn2), p["b1"]),
            ),
            poly_add(
                poly_scale(poly_mul(s_poly, dn2), p["b2"]),
                poly_scale(poly_mul(s_poly, cn2), p["b3"]),
            ),
        ),
        cq2,
    )
    check(poly_sub(norm_xq2, [cq2]) == [], f"|x_q|^2 != cq2 for q={q}")

    # 2. Induced metric g_thth = A * y(s)
    # Angular frequencies:
    # n=1: sn -> 1, cn -> q, dn -> q+1
    # n=2: phi_high -> 0, cn*dn -> 2q+1, sn*dn -> q+2, sn*cn -> q-1
    g_thth_p = poly_scale(
        poly_add(
            poly_add(poly_scale(s_poly, p["a_sn"] * 1), poly_scale(cn2, p["a_cn"] * q * q)),
            poly_scale(dn2, p["a_dn"] * (q + 1) ** 2),
        ),
        cp2,
    )
    g_thth_q = poly_scale(
        poly_add(
            poly_add(
                poly_scale(poly_mul(cn2, dn2), p["b1"] * (2 * q + 1) ** 2),
                poly_scale(poly_mul(s_poly, dn2), p["b2"] * (q + 2) ** 2),
            ),
            poly_scale(poly_mul(s_poly, cn2), p["b3"] * (q - 1) ** 2),
        ),
        cq2,
    )
    g_thth = poly_add(g_thth_p, g_thth_q)
    check(poly_sub(g_thth, poly_scale(y_poly, A)) == [], f"g_thth != A*y for q={q}")

    # 3. Induced metric g_tt = y(s)
    # (sn')^2 = cn^2 dn^2
    # (cn')^2 = sn^2 dn^2
    # (dn')^2 = k^4 sn^2 cn^2
    # ((sn^2 - c)')^2 = 4 sn^2 cn^2 dn^2
    # ((cn dn)')^2 = sn^2 (1 + k^2 - 2 k^2 s)^2
    # ((sn dn)')^2 = cn^2 (1 - 2 k^2 s)^2
    # ((sn cn)')^2 = dn^2 (1 - 2 s)^2
    d_sn2 = poly_mul(cn2, dn2)
    d_cn2 = poly_mul(s_poly, dn2)
    d_dn2 = poly_scale(poly_mul(s_poly, cn2), k2 * k2)
    d_phi0_2 = poly_scale(poly_mul(s_poly, poly_mul(cn2, dn2)), 4)
    fac_cndn = [1 + k2, -2 * k2]
    d_cndn2 = poly_mul(s_poly, poly_mul(fac_cndn, fac_cndn))
    fac_sndn = [Fraction(1), -2 * k2]
    d_sndn2 = poly_mul(cn2, poly_mul(fac_sndn, fac_sndn))
    fac_sncn = [Fraction(1), Fraction(-2)]
    d_sncn2 = poly_mul(dn2, poly_mul(fac_sncn, fac_sncn))

    g_tt_p = poly_scale(
        poly_add(
            poly_add(poly_scale(d_sn2, p["a_sn"]), poly_scale(d_cn2, p["a_cn"])),
            poly_scale(d_dn2, p["a_dn"]),
        ),
        cp2,
    )
    g_tt_q = poly_scale(
        poly_add(
            poly_add(poly_scale(d_phi0_2, p["b0"]), poly_scale(d_cndn2, p["b1"])),
            poly_add(poly_scale(d_sndn2, p["b2"]), poly_scale(d_sncn2, p["b3"])),
        ),
        cq2,
    )
    g_tt = poly_add(g_tt_p, g_tt_q)
    check(poly_sub(g_tt, y_poly) == [], f"g_tt != y for q={q}")

    # 4. Exact Lame ODE / Laplace-Beltrami eigenvalue identities for all 7 basis modes:
    # For a mode f(t) cos(m theta), Delta_g(f cos(m theta)) = lam f cos(m theta)
    # <=> -f'' + (m^2 / A) f = lam * y(s) * f
    # <=> (-f'' + n(n+1) k^2 s f) / f = lam * y(0) - m^2 / A  (constant E_j!)
    # Check each of the 7 exact identities:
    # n=1:
    #   -sn'' + 2 k^2 s sn = (1 + k^2) sn
    #   -cn'' + 2 k^2 s cn = 1 * cn
    #   -dn'' + 2 k^2 s dn = k^2 * dn
    lam_p_y0 = lam_p * poly_eval(y_poly, Fraction(0))
    check(lam_p_y0 - Fraction(1) / A == 1 + k2, "sn eigenvalue mismatch")
    check(lam_p_y0 - q * q / A == 1, "cn eigenvalue mismatch")
    check(lam_p_y0 - (q + 1) ** 2 / A == k2, "dn eigenvalue mismatch")

    # n=2:
    # Check -phi_0'' + 6 k^2 s phi_0 = E_high phi_0 where phi_0 = s - c_high!
    # Recall s'' = (1/2) d/ds (4 s (1-s) (1 - k^2 s))
    P_s = poly_scale(poly_mul(s_poly, poly_mul(cn2, dn2)), 4)
    s_dd = poly_scale(poly_diff(P_s), Fraction(1, 2))
    lhs_phi0 = poly_add(poly_scale(s_dd, -1), poly_scale(poly_mul(s_poly, s_minus_c), 6 * k2))
    rhs_phi0 = poly_scale(s_minus_c, E_high)
    check(poly_sub(lhs_phi0, rhs_phi0) == [], "phi_high Lame ODE failed")
    lam_q_y0 = lam_q * poly_eval(y_poly, Fraction(0))
    check(lam_q_y0 == E_high, "phi_high eigenvalue mismatch")

    # Check cn*dn, sn*dn, sn*cn exact Lame eigenvalues:
    # (cn dn)'' = (-(1+k^2) + 6 k^2 s) cn dn => E = 1 + k^2
    # (sn dn)'' = (-(1+4k^2) + 6 k^2 s) sn dn => E = 1 + 4 k^2
    # (sn cn)'' = (-(4+k^2) + 6 k^2 s) sn cn => E = 4 + k^2
    check(lam_q_y0 - (2 * q + 1) ** 2 / A == 1 + k2, "cn*dn eigenvalue mismatch")
    check(lam_q_y0 - (q + 2) ** 2 / A == 1 + 4 * k2, "sn*dn eigenvalue mismatch")
    check(lam_q_y0 - (q - 1) ** 2 / A == 4 + k2, "sn*cn eigenvalue mismatch")

    # 5. Exact Gauss curvature K(s) = -(y_s * s'' * y - y_s^2 * P_s) / (2 y^3)
    # Check numerator and denominator at s=0 and s=1 for u=w=0 (S^8 family):
    if u == 0 and w == 0:
        y_s = poly_diff(y_poly)
        num_K = poly_sub(poly_mul(poly_mul(y_s, y_s), P_s), poly_mul(poly_mul(y_s, s_dd), y_poly))
        K0 = poly_eval(num_K, Fraction(0)) / (2 * poly_eval(y_poly, Fraction(0)) ** 3)
        K1 = poly_eval(num_K, Fraction(1)) / (2 * poly_eval(y_poly, Fraction(1)) ** 3)
        K0_expected = 2 * (q - 1) * (q + 2) / (3 * q * (q + 1))
        K1_expected = -2 * (q - 1) * (2 * q + 1) / (3 * (q + 1))
        check(K0 == K0_expected, f"K(0) mismatch: {K0} vs {K0_expected}")
        check(K1 == K1_expected, f"K(1) mismatch: {K1} vs {K1_expected}")
        check(K0 > 0 and K1 < 0, "K does not change sign")

        # Non-stationarity: |(x_p)_t|^2 - |(x_p)_v|^2 = 2 * cp2 * Ep != 0
        check(2 * cp2 * p["Ep"] == Fraction(3, 2) / (q + 2), "Non-stationarity gap mismatch")

        # Mean curvature squared: |H|^2 = (lam_p^2 cp2 + lam_q^2 cq2)/4 = 4/3, |H'|^2 = 1/3
        H2 = (lam_p * lam_p * cp2 + lam_q * lam_q * cq2) / 4
        check(H2 == Fraction(4, 3), f"|H|^2 != 4/3: {H2}")
        check(H2 - 1 == Fraction(1, 3), "|H'|^2 != 1/3")

    return p


# ---------------------------------------------------------------------------
# Pure-stdlib Jacobi elliptic functions via AGM (15-digit accuracy)
# ---------------------------------------------------------------------------

def agm_data(k):
    a = [1.0]
    b = [math.sqrt(1.0 - k * k)]
    c = [k]
    while abs(c[-1]) > 1e-16:
        an = 0.5 * (a[-1] + b[-1])
        bn = math.sqrt(a[-1] * b[-1])
        cn = 0.5 * (a[-1] - b[-1])
        a.append(an)
        b.append(bn)
        c.append(cn)
    K_val = math.pi / (2.0 * a[-1])
    return a, b, c, K_val


def jacobi_elliptic(t, k, cache=None):
    if cache is None:
        a, b, c, K_val = agm_data(k)
    else:
        a, b, c, K_val = cache
    N = len(a) - 1
    phi = (2.0 ** N) * a[N] * t
    for n in range(N, 0, -1):
        val = (c[n] / a[n]) * math.sin(phi)
        if val > 1.0:
            val = 1.0
        elif val < -1.0:
            val = -1.0
        phi = 0.5 * (phi + math.asin(val))
    sn = math.sin(phi)
    cn = math.cos(phi)
    dn = math.sqrt(max(0.0, 1.0 - k * k * sn * sn))
    return sn, cn, dn


# ---------------------------------------------------------------------------
# Numerical differential-geometry & global topology/embedding verifier
# ---------------------------------------------------------------------------

def eval_immersion(t, th, p, agm_cache):
    q = float(p["q"])
    k = math.sqrt(float(p["k2"]))
    c_high = float(p["c_high"])
    sn, cn, dn = jacobi_elliptic(t, k, agm_cache)

    cp = math.sqrt(float(p["cp2"]))
    cq = math.sqrt(float(p["cq2"]))

    xp = []
    # sn mode (freq 1)
    amp = cp * math.sqrt(float(p["a_sn"]))
    xp.extend([amp * sn * math.cos(th), amp * sn * math.sin(th)])
    # cn mode (freq q)
    amp = cp * math.sqrt(float(p["a_cn"]))
    xp.extend([amp * cn * math.cos(q * th), amp * cn * math.sin(q * th)])
    # dn mode (freq q+1), if u > 0
    if p["a_dn"] > 0:
        amp = cp * math.sqrt(float(p["a_dn"]))
        xp.extend([amp * dn * math.cos((q + 1.0) * th), amp * dn * math.sin((q + 1.0) * th)])

    xq = []
    # phi_high mode (freq 0)
    amp = cq * math.sqrt(float(p["b0"]))
    xq.append(amp * (sn * sn - c_high))
    # cn*dn mode (freq 2q+1)
    amp = cq * math.sqrt(float(p["b1"]))
    xq.extend([amp * cn * dn * math.cos((2.0 * q + 1.0) * th), amp * cn * dn * math.sin((2.0 * q + 1.0) * th)])
    # sn*dn mode (freq q+2)
    amp = cq * math.sqrt(float(p["b2"]))
    xq.extend([amp * sn * dn * math.cos((q + 2.0) * th), amp * sn * dn * math.sin((q + 2.0) * th)])
    # sn*cn mode (freq q-1), if w > 0
    if p["b3"] > 0:
        amp = cq * math.sqrt(float(p["b3"]))
        xq.extend([amp * sn * cn * math.cos((q - 1.0) * th), amp * sn * cn * math.sin((q - 1.0) * th)])

    return xp, xq


def gaussian_det(M):
    n = len(M)
    A = [row[:] for row in M]
    det = 1.0
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < 1e-14:
            return 0.0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            for c in range(col, n):
                A[r][c] -= fac * A[col][c]
    return det


def verify_numeric_surface(label, q_int, u=Fraction(0), w=Fraction(0), check_embed=True):
    p = verify_exact_algebraic(Fraction(q_int), u, w)
    k = math.sqrt(float(p["k2"]))
    agm_cache = agm_data(k)
    K_per = agm_cache[3]
    A_th = float(p["A_theta"])
    lam_p = float(p["lam_p"])
    lam_q = float(p["lam_q"])
    E_high = float(p["E_high"])
    k2 = float(p["k2"])

    def y_val(t):
        sn, _, _ = jacobi_elliptic(t, k, agm_cache)
        return (E_high - 6.0 * k2 * sn * sn) / lam_q

    # 1. Verify Jacobi elliptic accuracy at sample points
    for idx in range(1, 8):
        tt = idx * K_per / 3.7
        sn, cn, dn = jacobi_elliptic(tt, k, agm_cache)
        check(abs(sn * sn + cn * cn - 1.0) < 1e-14, f"{label}: sn^2+cn^2 != 1")
        check(abs(k2 * sn * sn + dn * dn - 1.0) < 1e-14, f"{label}: k^2 sn^2+dn^2 != 1")

    # 2. Independent finite-difference metric and Laplacian checks on a grid
    # Separate optimal step sizes for 4th-order 1st and 2nd central stencils,
    # scaled by max angular frequency (2q+1) in the theta direction.
    h1_t = 1e-3
    h2_t = 3e-3
    freq_scale = 2.0 * q_int + 1.0
    h1_th = 1e-3 / freq_scale
    h2_th = 3e-3 / freq_scale
    max_norm_err = 0.0
    max_metric_err = 0.0
    max_lap_err = 0.0

    # 4th-order central stencils for 1st and 2nd derivatives
    def fd1(fn, z, h):
        return (-fn(z + 2 * h) + 8 * fn(z + h) - 8 * fn(z - h) + fn(z - 2 * h)) / (12.0 * h)

    def fd2(fn, z, h):
        return (-fn(z + 2 * h) + 16 * fn(z + h) - 30 * fn(z) + 16 * fn(z - h) - fn(z - 2 * h)) / (12.0 * h * h)

    dim_p = 4 + (2 if u > 0 else 0)
    dim_q = 5 + (2 if w > 0 else 0)
    dim_tot = dim_p + dim_q

    sample_pts = [
        (0.17 * K_per, 0.41),
        (0.83 * K_per, 1.73),
        (1.49 * K_per, 2.91),
        (2.31 * K_per, 4.12),
        (3.67 * K_per, 5.55),
    ]
    for tt, th in sample_pts:
        xp0, xq0 = eval_immersion(tt, th, p, agm_cache)
        x0 = xp0 + xq0
        check(len(xp0) == dim_p and len(xq0) == dim_q, f"{label}: dimension mismatch")
        norm_err = abs(sum(c * c for c in x0) - 1.0)
        max_norm_err = max(max_norm_err, norm_err)

        # Compute derivatives numerically
        xt = []
        xth = []
        xtt = []
        xthth = []
        for j in range(dim_tot):
            def f_t(z, jj=j):
                a, b = eval_immersion(z, th, p, agm_cache)
                return (a + b)[jj]

            def f_th(z, jj=j):
                a, b = eval_immersion(tt, z, p, agm_cache)
                return (a + b)[jj]

            xt.append(fd1(f_t, tt, h1_t))
            xth.append(fd1(f_th, th, h1_th))
            xtt.append(fd2(f_t, tt, h2_t))
            xthth.append(fd2(f_th, th, h2_th))

        g_tt = sum(c * c for c in xt)
        g_tth = sum(a * b for a, b in zip(xt, xth))
        g_thth = sum(c * c for c in xth)
        yv = y_val(tt)
        max_metric_err = max(
            max_metric_err,
            abs(g_tt - yv) / yv,
            abs(g_tth) / (math.sqrt(A_th) * yv),
            abs(g_thth - A_th * yv) / (A_th * yv),
        )

        # Laplace-Beltrami Delta_g f = -(f_tt + f_thth / A_th) / y
        for j in range(dim_tot):
            lap_j = -(xtt[j] + xthth[j] / A_th) / yv
            target = (lam_p if j < dim_p else lam_q) * x0[j]
            max_lap_err = max(max_lap_err, abs(lap_j - target))

    check(max_norm_err < 1e-14, f"{label}: |x|^2 error {max_norm_err}")
    check(max_metric_err < 1e-10, f"{label}: metric error {max_metric_err}")
    check(max_lap_err < 1e-7, f"{label}: Laplacian error {max_lap_err}")

    # 3. Quadrature over T^2: center of mass = 0, Gauss-Bonnet int K dA = 0, fullness Gram matrix
    Nt = 64
    Nth = 64
    dt = 4.0 * K_per / Nt
    dth = 2.0 * math.pi / Nth
    area = 0.0
    com = [0.0] * dim_tot
    gb_int = 0.0
    # Gram matrix of [1, x_1, ..., x_N] with respect to dA_g
    M = dim_tot + 1
    G = [[0.0] * M for _ in range(M)]

    sqrt_A = math.sqrt(A_th)
    for it in range(Nt):
        tt = it * dt
        yv = y_val(tt)
        # Numeric d^2/dt^2 (ln y) for independent Gauss-Bonnet check
        d2_lny = fd2(lambda z: math.log(y_val(z)), tt, h2_t)
        K_num = -d2_lny / (2.0 * yv)
        dA_row = yv * sqrt_A * dt * dth
        area += dA_row * Nth
        gb_int += K_num * dA_row * Nth
        for ith in range(Nth):
            th = ith * dth
            xp, xq = eval_immersion(tt, th, p, agm_cache)
            vec = [1.0] + xp + xq
            for j in range(dim_tot):
                com[j] += vec[j + 1] * dA_row
            for r in range(M):
                vr = vec[r] * dA_row
                for c in range(r, M):
                    G[r][c] += vr * vec[c]

    for r in range(M):
        for c in range(r):
            G[r][c] = G[c][r]

    max_com = max(abs(c) / area for c in com)
    check(max_com < 1e-13, f"{label}: center of mass not zero ({max_com})")
    check(abs(gb_int) < 1e-7, f"{label}: Gauss-Bonnet integral != 0 ({gb_int})")

    # Verify fullness: Gram matrix of {1, x_1, ..., x_N} is strictly positive definite (det > 0)
    # Normalize rows/cols by diagonal for numerical conditioning
    G_norm = [[G[r][c] / math.sqrt(G[r][r] * G[c][c]) for c in range(M)] for r in range(M)]
    det_G = gaussian_det(G_norm)
    check(det_G > 1e-6, f"{label}: Gram matrix degenerate (det={det_G}), not full!")

    # 4. Periodicity and global embeddedness check
    t_test, th_test = 0.73 * K_per, 1.19
    xp_a, xq_a = eval_immersion(t_test, th_test, p, agm_cache)
    xp_b, xq_b = eval_immersion(t_test + 4.0 * K_per, th_test, p, agm_cache)
    xp_c, xq_c = eval_immersion(t_test, th_test + 2.0 * math.pi, p, agm_cache)
    per_t_err = max(abs(a - b) for a, b in zip(xp_a + xq_a, xp_b + xq_b))
    per_th_err = max(abs(a - b) for a, b in zip(xp_a + xq_a, xp_c + xq_c))
    check(per_t_err < 1e-13 and per_th_err < 1e-13, f"{label}: periodicity failed")

    # Check half-shift (t + 2K, th + pi) deck transformation behavior:
    xp_h, xq_h = eval_immersion(t_test + 2.0 * K_per, th_test + math.pi, p, agm_cache)
    half_dist = math.sqrt(sum((a - b) ** 2 for a, b in zip(xp_a + xq_a, xp_h + xq_h)))
    if q_int % 2 == 0:
        check(half_dist > 0.1, f"{label}: unexpected half-shift identification for even q={q_int}")
    else:
        check(half_dist < 1e-13, f"{label}: missing half-shift deck symmetry for odd q={q_int}")

    # Brute-force grid injectivity sanity check on fundamental domain:
    # For even q: [0, 4K) x [0, 2pi); for odd q: [0, 2K) x [0, 2pi) (fundamental domain of T^2/<(2K,pi)>)
    min_dist = None
    if check_embed:
        Gt = 24
        Gth = 24
        t_span = 4.0 * K_per if q_int % 2 == 0 else 2.0 * K_per
        pts = []
        for it in range(Gt):
            for ith in range(Gth):
                xp, xq = eval_immersion(it * t_span / Gt, ith * 2.0 * math.pi / Gth, p, agm_cache)
                pts.append(xp + xq)
        md2 = 1e9
        npts = len(pts)
        for i in range(npts):
            pi = pts[i]
            for j in range(i + 1, npts):
                pj = pts[j]
                d2 = sum((a - b) * (a - b) for a, b in zip(pi, pj))
                if d2 < md2:
                    md2 = d2
        min_dist = math.sqrt(md2)
        check(min_dist > 1e-3, f"{label}: self-intersection detected (min_dist={min_dist})")

    print(
        f"[OK] {label:24s} | S^{dim_tot - 1}(1) subset E^{dim_tot:2d} | "
        f"|x|^2 err={max_norm_err:.1e} | g err={max_metric_err:.1e} | "
        f"Lap err={max_lap_err:.1e} | CoM={max_com:.1e} | GB={abs(gb_int):.1e} | "
        f"det(G_norm)={det_G:.3f} | min_dist={min_dist if min_dist is not None else 0:.3f}"
    )


def verify_lean_closed_forms():
    """Exact checks of the closed forms proved in the Lean file, for many rational q > 1.

    Every quantity below is even in cn and dn, so it is a rational function of
    sigma = sn^2 with C2 = cn^2 = 1 - sigma and D2 = dn^2 = 1 - k^2 sigma.  Each
    identity is checked at 9 values of sigma, more than the degree of the
    polynomials involved, so agreement is an identity in sigma.
    """
    qs = [Fraction(n) for n in range(2, 13)] + [Fraction(3, 2), Fraction(7, 3), Fraction(11, 4)]
    sigmas = [Fraction(j, 8) for j in range(9)]
    count = 0
    for q in qs:
        k2 = (q * q - 1) / (q * (q + 2))
        c0 = (q + 2) / (3 * (q + 1))
        A = q * (q + 2)
        Ap2 = Fraction(3, 4)
        B02 = (3 * (q * q - 1) / (2 * (q + 2) * (2 * q + 1))) ** 2
        B12 = 3 * q * (q + 2) / (4 * (2 * q + 1) ** 2)
        B22 = 3 * q / (4 * (q + 2))
        gam = 3 * (q + 1) / (2 * q * (q + 2))
        for sg in sigmas:
            C2 = 1 - sg
            D2 = 1 - k2 * sg
            yq = gam * (q - (q - 1) * sg)
            ep = 2 * (q + 1) / (q + 2) - 2 * k2 * sg
            check(4 * yq == 3 * ep, "4 y_q != 3 ep")
            # even products of profiles with their second derivatives
            s_R2s = -sg * D2 - k2 * sg * C2
            c_R2c = -C2 * D2 + k2 * sg * C2
            R2p = 2 * (C2 * D2 - sg * D2 - k2 * sg * C2)
            cd_R2cd = -C2 * D2 * D2 - k2 * C2 * C2 * D2 + 4 * k2 * sg * C2 * D2
            sd_R2sd = -sg * D2 * D2 - 4 * k2 * sg * C2 * D2 + k2 * sg * sg * D2
            # second fundamental form along H' = x_p/3 - x_q
            Ltt = Ap2 * (s_R2s + c_R2c) / 3 - (B02 * (sg - c0) * R2p + B12 * cd_R2cd + B22 * sd_R2sd)
            check(Ltt == yq / 3 - 1 / (q + 2), "<x_tt, H'> mismatch")
            Lthth = -Ap2 * (sg + q * q * C2) / 3 + B12 * (2 * q + 1) ** 2 * C2 * D2 + B22 * (q + 2) ** 2 * sg * D2
            check(Lthth == A * yq / 3 + q, "<x_thth, H'> mismatch")
            check(Ltt / yq - Fraction(1, 3) == -1 / ((q + 2) * yq), "traceless A_H' (t) mismatch")
            check(Lthth / (A * yq) - Fraction(1, 3) == 1 / ((q + 2) * yq), "traceless A_H' (theta) mismatch")
            # |d_t H'|^2 and <d_t H', x_t>
            xt_q2 = B02 * 4 * sg * C2 * D2 + B12 * sg * (D2 + k2 * C2) ** 2 + B22 * C2 * (D2 - k2 * sg) ** 2
            xt_p2 = Ap2 * (C2 * D2 + sg * D2)
            W = xt_p2 / 9 + xt_q2
            P = xt_p2 / 3 - xt_q2
            check(xt_p2 + xt_q2 == yq, "E != y_q")
            h1 = q * q - (q * q - 1) * sg
            h2 = q * (q + 2) - (q * q - 1) * sg
            check(W * yq - P * P == h1 * h2 / (q * q * (q + 2) ** 2), "|nabla^perp H'|^2 numerator mismatch")
            check(h1 > 0 and h2 > 0, "nabla^perp H' vanishes")
            # Gauss curvature: ((y')^2 - y y'')/(2 y^3) with y' = -gam (q-1) 2 s c d
            y1sq = (gam * (q - 1)) ** 2 * 4 * sg * C2 * D2
            y2 = -gam * (q - 1) * R2p
            K = (y1sq - yq * y2) / (2 * yq ** 3)
            Kc = Fraction(2, 3) - 4 * q * q / (3 * (q + 1) * (q - (q - 1) * sg) ** 3)
            check(K == Kc, "Gauss curvature closed form mismatch")
            count += 1
        # sn = 0: first normal space
        E0 = gam * q
        G0 = A * E0
        eta2 = Ap2 + B22 * (q + 2) ** 2
        tt = Ap2 + 4 * B02 + B12 * (1 + k2) ** 2
        thth = Ap2 * q ** 4 + B12 * (2 * q + 1) ** 4
        ttthth = Ap2 * q * q + B12 * (2 * q + 1) ** 2 * (1 + k2)
        check(eta2 == 3 * (q + 1) ** 2 / 4, "|x_t theta|^2 at sn = 0")
        g11 = tt - E0 * E0
        g22 = thth - G0 * G0
        g12 = ttthth - E0 * G0
        check(g11 == 3 * (q - 1) ** 2 * (q + 1) / (2 * q * (q + 2) ** 2), "g11 at sn = 0")
        check(g22 == 3 * q * (q + 1) ** 3 / 2, "g22 at sn = 0")
        check(g12 == 3 * (q - 1) * (q + 1) / (2 * (q + 2)), "g12 at sn = 0")
        det = eta2 * (g11 * g22 - g12 * g12)
        check(det == 27 * q * (q - 1) ** 2 * (q + 1) ** 4 / (16 * (q + 2)), "Gram determinant at sn = 0")
        check(det > 0, "dim N_1 < 3 at sn = 0")
        # extremes of K
        check(Fraction(2, 3) - 4 / (3 * q * (q + 1)) == 2 * (q - 1) * (q + 2) / (3 * q * (q + 1)), "K_max")
        check(Fraction(2, 3) - 4 * q * q / (3 * (q + 1)) == -2 * (q - 1) * (2 * q + 1) / (3 * (q + 1)), "K_min")
    print(f"[OK] Lean closed forms (A_H', nabla^perp H', N_1 Gram, Gauss curvature) checked exactly at {count} (q, sn^2) points.")

def main():
    # 1. Exact rational polynomial verification across an infinite family of q > 1 in S^8(1)
    q_list = [
        Fraction(2), Fraction(3), Fraction(4), Fraction(5), Fraction(6),
        Fraction(7), Fraction(8), Fraction(10), Fraction(17),
        Fraction(3, 2), Fraction(5, 2), Fraction(7, 3), Fraction(11, 4),
    ]
    prev_K1 = None
    for q in q_list:
        verify_exact_algebraic(q)
    # Check strict monotonicity of min K = K(1) across integers q = 2..20
    for q_int in range(2, 21):
        q = Fraction(q_int)
        K1 = -2 * (q - 1) * (2 * q + 1) / (3 * (q + 1))
        if prev_K1 is not None:
            check(K1 < prev_K1, f"K(1) not strictly decreasing at q={q_int}")
        prev_K1 = K1
    print(f"[OK] Exact polynomial verification passed for {len(q_list)} rational S^8(1) tori + strict K(1) monotonicity (q=2..20).")

    # 2. Exact rational polynomial verification for S^10(1) and S^12(1) continuous families
    deforms = [
        (Fraction(2), Fraction(1, 5), Fraction(0)),
        (Fraction(2), Fraction(3, 10), Fraction(0)),
        (Fraction(2), Fraction(0), Fraction(1, 4)),
        (Fraction(2), Fraction(1, 5), Fraction(1, 4)),
        (Fraction(3), Fraction(1, 4), Fraction(0)),
        (Fraction(3), Fraction(0), Fraction(1, 2)),
        (Fraction(3), Fraction(1, 4), Fraction(1, 2)),
        (Fraction(4), Fraction(1, 3), Fraction(3, 5)),
    ]
    for q, u, w in deforms:
        verify_exact_algebraic(q, u, w)
    print(f"[OK] Exact polynomial verification passed for {len(deforms)} S^10(1)/S^12(1) deformed tori.")

    # 3. High-precision independent numerical verification (metric, Laplacian, CoM, Gauss-Bonnet, fullness, embedding)
    verify_numeric_surface("S^8 (q=2, even)", 2)
    verify_numeric_surface("S^8 (q=3, odd quotient)", 3)
    verify_numeric_surface("S^8 (q=4, even)", 4)
    verify_numeric_surface("S^8 (q=5, odd quotient)", 5)
    verify_numeric_surface("S^10a (q=2, u=1/5)", 2, u=Fraction(1, 5))
    verify_numeric_surface("S^10b (q=3, w=1/2)", 3, w=Fraction(1, 2))
    verify_numeric_surface("S^12 (q=2, u=1/5, w=1/4)", 2, u=Fraction(1, 5), w=Fraction(1, 4))
    verify_numeric_surface("S^12 (q=3, u=1/4, w=1/2)", 3, u=Fraction(1, 4), w=Fraction(1, 2))

    # 4. Exact checks of the closed forms stated in the Lean file
    verify_lean_closed_forms()

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
