"""Numerical checks for positive-density Lieb-Thirring inequalities (Frank, arXiv:2007.09326).

Python standard library only; failures raise RuntimeError.
Run with: python -O -W error verify.py
"""

import cmath
import math
import time


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def L_cl(gamma, d):
    """Exact semiclassical Lieb-Thirring constant L_{gamma, d}^{cl}."""
    return math.gamma(gamma + 1.0) / (
        ((4.0 * math.pi) ** (0.5 * d)) * math.gamma(gamma + 1.0 + 0.5 * d)
    )


def eigvals_hermitian(M):
    """Jacobi eigenvalue algorithm for Hermitian matrices (pure stdlib).

    Accepts a list of lists of real or complex numbers.
    Returns sorted real eigenvalues.
    """
    n = len(M)
    A = [[complex(M[i][j]) for j in range(n)] for i in range(n)]
    max_sweeps = 60
    for _ in range(max_sweeps):
        off_norm = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                off_norm += abs(A[i][j]) ** 2
        if off_norm < 1e-22:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                mag = abs(apq)
                if mag < 1e-14:
                    continue
                app = A[p][p].real
                aqq = A[q][q].real
                phase = apq / mag  # |phase| = 1, apq = mag * phase
                tau = (aqq - app) / (2.0 * mag)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                # Unitary Givens on (p, q):
                # U = [[c, s*phase], [-s*conj(phase), c]] so U^H A U zeros (p, q)
                sp = s * phase
                spc = s * phase.conjugate()
                A[p][p] = complex(app - t * mag, 0.0)
                A[q][q] = complex(aqq + t * mag, 0.0)
                A[p][q] = 0.0j
                A[q][p] = 0.0j
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        nrp = c * arp - spc * arq
                        nrq = sp * arp + c * arq
                        A[r][p] = nrp
                        A[p][r] = nrp.conjugate()
                        A[r][q] = nrq
                        A[q][r] = nrq.conjugate()
    return sorted(A[i][i].real for i in range(n))


def eigvals_sym_real(M):
    """Fast cyclic Jacobi eigenvalue algorithm for real symmetric matrices."""
    n = len(M)
    A = [[float(M[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(60):
        off = 0.0
        for i in range(n):
            row = A[i]
            for j in range(i + 1, n):
                off += row[j] * row[j]
        if off < 1e-22:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-14:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        nrp = c * arp - s * arq
                        nrq = s * arp + c * arq
                        A[r][p] = nrp
                        A[p][r] = nrp
                        A[r][q] = nrq
                        A[q][r] = nrq
    return sorted(A[i][i] for i in range(n))


def rk4_jost_abs(V_fn, R, k, steps=600):
    """Compute |a(k)| for -u'' + V(x)u = k^2 u with supp(V) subset [-R, R]."""
    h = -2.0 * R / steps
    x = R
    u = cmath.exp(1j * k * x)
    v = 1j * k * u
    for _ in range(steps):
        w1 = V_fn(x)
        xm = x + 0.5 * h
        wm = V_fn(xm)
        xn = x + h
        wn = V_fn(xn)
        du1, dv1 = v, -(k * k - w1) * u
        u2, v2 = u + 0.5 * h * du1, v + 0.5 * h * dv1
        du2, dv2 = v2, -(k * k - wm) * u2
        u3, v3 = u + 0.5 * h * du2, v + 0.5 * h * dv2
        du3, dv3 = v3, -(k * k - wm) * u3
        u4, v4 = u + h * du3, v + h * dv3
        du4, dv4 = v4, -(k * k - wn) * u4
        u += (h / 6.0) * (du1 + 2.0 * du2 + 2.0 * du3 + du4)
        v += (h / 6.0) * (dv1 + 2.0 * dv2 + 2.0 * dv3 + dv4)
        x = xn
    a = 0.5 * (u + v / (1j * k)) * cmath.exp(-1j * k * x)
    return a


def dft_1d(vals):
    """Direct 1D DFT: F[m] = (1/N) sum_j vals[j] exp(-2pi i m j / N)."""
    n = len(vals)
    out = [0.0j] * n
    two_pi_over_n = 2.0 * math.pi / n
    for m in range(n):
        s = 0.0j
        for j in range(n):
            ang = -two_pi_over_n * m * j
            s += vals[j] * complex(math.cos(ang), math.sin(ang))
        out[m] = s / n
    return out


def compute_E_1d_bloch(V_fn, mu, gamma, L=24.0, M_max=22, n_bloch=6):
    """Bloch-averaged continuum evaluation of E_{gamma,1}(V; mu) in pure stdlib."""
    N = 2 * M_max + 1
    dx = L / N
    xs = [-0.5 * L + j * dx for j in range(N)]
    vs = [V_fn(x) for x in xs]
    vf = dft_1d(vs)
    ms = list(range(-M_max, M_max + 1))
    # Build Fourier-space Toeplitz potential matrix Vmat[a][b] = vf[(ms[a]-ms[b]) % N]
    Vmat = [[vf[(ms[a] - ms[b]) % N] for b in range(N)] for a in range(N)]
    acc = 0.0
    for r in range(n_bloch):
        q = (r + 0.5) * (2.0 * math.pi / L) / n_bloch
        k2s = [(2.0 * math.pi * m / L + q) ** 2 for m in ms]
        H = [[Vmat[a][b] for b in range(N)] for a in range(N)]
        for a in range(N):
            H[a][a] += k2s[a]
        eigs = eigvals_hermitian(H)
        t1 = sum(max(0.0, mu - e) ** gamma for e in eigs)
        t0 = sum(max(0.0, mu - k2) ** gamma for k2 in k2s)
        diag = sum(max(0.0, mu - k2) ** (gamma - 1.0) for k2 in k2s) / N
        lin = gamma * diag * sum(vs)
        acc += t1 - t0 + lin
    int_v2 = dx * sum(v * v for v in vs)
    psi_int = dx * sum(
        max(0.0, mu - v) ** (gamma + 0.5)
        - mu ** (gamma + 0.5)
        + (gamma + 0.5) * (mu ** (gamma - 0.5)) * v
        for v in vs
    )
    return acc / n_bloch, int_v2, psi_int


def test_1_exact_buslaev_faddeev_identity():
    """Verify exact 1D positive-density Buslaev-Faddeev identity at gamma=3/2."""
    print("[1/8] Checking exact 1D positive-density Buslaev-Faddeev identity (gamma=3/2)...")
    # 1a. Reflectionless N-soliton V = -N(N+1) sech^2: bound states -j^2 (j = 1..N),
    # xi(k^2) = -(2/pi) sum_j atan(j/k), int V = -2N(N+1), int V^2 = (4/3) N^2 (N+1)^2.
    for N_sol in [1, 2, 3]:
        for mu in [0.5, 1.0, 2.5]:
            kF = math.sqrt(mu)
            # E = sum_j ((mu + j^2)^(3/2) - mu^(3/2)) - 3 int_0^kF k (mu - k^2)^(1/2) xi(k^2) dk
            #     + (3/8) mu int V   (midpoint rule on (0, kF)).
            M_int = 4000
            dk = kF / M_int
            cont = 0.0
            for i in range(M_int):
                k = (i + 0.5) * dk
                xi = -(2.0 / math.pi) * sum(math.atan(j / k) for j in range(1, N_sol + 1))
                cont += -3.0 * k * math.sqrt(mu - k * k) * xi * dk
            disc = sum((mu + j * j) ** 1.5 - mu ** 1.5 for j in range(1, N_sol + 1))
            int_V = -2.0 * N_sol * (N_sol + 1)
            lin = (3.0 / 8.0) * mu * int_V
            E_val = disc + cont + lin
            rhs = (3.0 / 16.0) * (4.0 / 3.0) * (N_sol * (N_sol + 1)) ** 2
            check(abs(E_val - rhs) < 1e-5, f"N={N_sol}, mu={mu}: E={E_val} vs rhs={rhs}")

    # 1b. Non-reflectionless potentials (including V > mu!) via Bloch solver + RK4 scattering
    mu = 1.0
    cases = [
        ("attractive", lambda x: -2.0 * math.exp(-x * x), 5.0),
        ("repulsive_gt_mu", lambda x: 3.0 * math.exp(-x * x), 5.0),
        ("sign_changing", lambda x: 2.0 * x * math.exp(-x * x), 5.0),
    ]
    for name, fn, R in cases:
        E_val, int_v2, psi_int = compute_E_1d_bloch(fn, mu=mu, gamma=1.5, L=22.0, M_max=20, n_bloch=6)
        Nt = 45
        tmax = 2.4
        dt = tmax / Nt
        scat = 0.0
        for i in range(Nt):
            t = (i + 0.5) * dt
            k = math.cosh(t)
            ak = abs(rk4_jost_abs(fn, R, k, steps=400))
            scat += (3.0 / math.pi) * k * (math.sinh(t) ** 2) * math.log(max(1.0, ak)) * dt
        rhs_v2 = (3.0 / 16.0) * int_v2
        rhs_psi = (3.0 / 16.0) * psi_int
        check(
            abs((E_val + scat) - rhs_v2) < 0.015,
            f"BF identity mismatch for {name}: E+scat={E_val+scat} vs {rhs_v2}",
        )
        check(
            E_val <= rhs_psi * 1.005,
            f"Semiclassical LT bound violated for {name}: E={E_val} > rhs_psi={rhs_psi}",
        )
        if name == "repulsive_gt_mu":
            check(
                rhs_psi < rhs_v2 - 0.5,
                f"Expected strict improvement from truncation on V>mu: {rhs_psi} vs {rhs_v2}",
            )
    print("  PASS: Buslaev-Faddeev identity and truncation bound verified.")


def test_2_adiabatic_vanishing():
    """Verify Lemma A: Bremmer upper bound and adiabatic vanishing R_L -> 0."""
    print("[2/8] Checking Lemma A (adiabatic vanishing R_L -> 0 & Bremmer bound)...")

    def chi_smooth(y):
        a = abs(y)
        if a <= 1.0:
            return 1.0
        if a >= 2.0:
            return 0.0
        t = a - 1.0
        return 1.0 - (10.0 * t ** 3 - 15.0 * t ** 4 + 6.0 * t ** 5)

    c = 1.0
    RL_vals = []
    for L in [2.0, 4.0, 8.0]:
        fn = lambda x, L_=L: -c * chi_smooth(x / L_)
        ks = [0.05 + i * 0.08 for i in range(30)]
        dk = 0.08
        val = 0.0
        for k in ks:
            ak = abs(rk4_jost_abs(fn, 2.0 * L, k, steps=int(40 * L)))
            la = math.log(max(1.0, ak))
            bremmer_bound = 0.5 * math.log(1.0 + c / (k * k))
            check(
                la <= bremmer_bound + 1e-6,
                f"Bremmer bound violated at L={L}, k={k}: {la} > {bremmer_bound}",
            )
            val += (3.0 / math.pi) * k * k * la * dk
        RL_vals.append(val)
    check(
        RL_vals[0] > RL_vals[1] > RL_vals[2] and RL_vals[2] < 3e-3,
        f"R_L did not decay as expected: {RL_vals}",
    )
    print(f"  PASS: Bremmer bound holds; R_L decays {RL_vals[0]:.4e} -> {RL_vals[1]:.4e} -> {RL_vals[2]:.4e}.")


def test_3_matrix_valued_1d_background():
    """Verify Theorem 1: 2x2 matrix-valued 1D LT with M0 = diag(m1, m2) (open & closed channels)."""
    print("[3/8] Checking Theorem 1 (2x2 matrix-valued 1D positive-density LT with M0)...")
    mu = 1.0
    L = 18.0
    M_max = 12
    N = 2 * M_max + 1
    dx = L / N
    xs = [-0.5 * L + j * dx for j in range(N)]
    ms = list(range(-M_max, M_max + 1))

    def eval_2x2(m1, m2, V_fn, n_bloch=5):
        v11 = [V_fn(x)[0] for x in xs]
        v12 = [V_fn(x)[1] for x in xs]
        v22 = [V_fn(x)[2] for x in xs]
        vf11 = dft_1d(v11)
        vf12 = dft_1d(v12)
        vf22 = dft_1d(v22)
        V11 = [[vf11[(ms[a] - ms[b]) % N] for b in range(N)] for a in range(N)]
        V12 = [[vf12[(ms[a] - ms[b]) % N] for b in range(N)] for a in range(N)]
        V22 = [[vf22[(ms[a] - ms[b]) % N] for b in range(N)] for a in range(N)]
        # Exact RHS
        rhs_int = 0.0
        for j in range(N):
            a = m1 + v11[j] - mu
            d_ = m2 + v22[j] - mu
            b = v12[j]
            tr_ = a + d_
            disc = math.sqrt((a - d_) ** 2 + 4.0 * b * b)
            l1 = 0.5 * (tr_ - disc)
            l2 = 0.5 * (tr_ + disc)
            term = max(0.0, -l1) ** 2 + max(0.0, -l2) ** 2
            term -= max(0.0, mu - m1) ** 2 + max(0.0, mu - m2) ** 2
            term += 2.0 * max(0.0, mu - m1) * v11[j] + 2.0 * max(0.0, mu - m2) * v22[j]
            rhs_int += dx * term
        rhs = (3.0 / 16.0) * rhs_int
        acc = 0.0
        for r in range(n_bloch):
            q = (r + 0.5) * (2.0 * math.pi / L) / n_bloch
            k2s = [(2.0 * math.pi * m / L + q) ** 2 for m in ms]
            H = [[0.0j] * (2 * N) for _ in range(2 * N)]
            for a in range(N):
                for b in range(N):
                    H[a][b] = V11[a][b]
                    H[N + a][N + b] = V22[a][b]
                    H[a][N + b] = V12[a][b]
                    H[N + a][b] = V12[b][a].conjugate()
                H[a][a] += k2s[a] + m1
                H[N + a][N + a] += k2s[a] + m2
            eigs = eigvals_hermitian(H)
            eigs0 = [k2 + m1 for k2 in k2s] + [k2 + m2 for k2 in k2s]
            t1 = sum(max(0.0, mu - e) ** 1.5 for e in eigs)
            t0 = sum(max(0.0, mu - e0) ** 1.5 for e0 in eigs0)
            d1 = sum(max(0.0, mu - (k2 + m1)) ** 0.5 for k2 in k2s) / N
            d2 = sum(max(0.0, mu - (k2 + m2)) ** 0.5 for k2 in k2s) / N
            lin = 1.5 * (d1 * sum(v11) + d2 * sum(v22))
            acc += t1 - t0 + lin
        return acc / n_bloch, rhs

    tests = [
        ("two_open", 0.0, 0.3, lambda x: (-1.3 * math.exp(-0.7 * x * x), 0.7 * math.exp(-0.5 * x * x), -2.0 * math.exp(-0.7 * x * x))),
        ("open_closed_offdiag", 0.0, 2.0, lambda x: (0.0, 1.5 * math.exp(-x * x), 0.0)),
        ("open_closed_feshbach", 0.0, 1.5, lambda x: (0.0, 0.4 * math.exp(-x * x), -1.2 / (math.cosh(x) ** 2))),
        ("open_closed_repulsive", 0.2, 2.5, lambda x: (1.5 * math.exp(-x * x), 2.0 * math.exp(-x * x), 1.0 * math.exp(-x * x))),
    ]
    for name, m1, m2, fn in tests:
        lhs, rhs = eval_2x2(m1, m2, fn)
        check(lhs >= -1e-6 and rhs > 0.0, f"Invalid sign for {name}: lhs={lhs}, rhs={rhs}")
        check(lhs <= rhs * 1.005, f"Theorem 1 violated for {name}: lhs={lhs} > rhs={rhs}")
    print("  PASS: All 2x2 matrix-valued cases (open & closed channels) satisfy ratio <= 1.")


def test_4_constants_and_2d():
    """Verify Aizenman-Lieb & Laptev-Weidl constant identities + 2D scalar gamma=3/2, 2."""
    print("[4/8] Checking lifting constant identities & 2D scalar positive-density LT...")
    # 4a. Exact algebraic constant identities
    for d in [1, 2, 3, 4, 5, 10]:
        if d >= 2:
            prod = L_cl(1.5, 1) * L_cl(2.0, d - 1)
            target = L_cl(1.5, d)
            check(
                abs(prod - target) < 1e-14,
                f"Dimensional lifting constant mismatch d={d}: {prod} vs {target}",
            )
        for gamma in [1.6, 2.0, 2.5, 3.0, 4.2]:
            # Beta ratio: B(3/2 + 1 + d/2, gamma - 3/2) / B(3/2 + 1, gamma - 3/2)
            def beta(x, y):
                return math.gamma(x) * math.gamma(y) / math.gamma(x + y)
            lifted = L_cl(1.5, d) * beta(2.5 + 0.5 * d, gamma - 1.5) / beta(2.5, gamma - 1.5)
            target = L_cl(gamma, d)
            check(
                abs(lifted - target) < 1e-14,
                f"Aizenman-Lieb constant mismatch d={d}, gamma={gamma}: {lifted} vs {target}",
            )
            # Check linear term coefficient identity:
            # gamma * (2pi)^{-d} int_{|p|^2 < mu} (mu - |p|^2)^{gamma-1} dp = L_{gamma,d}^{cl} * (gamma+d/2) * mu^{gamma+d/2-1}
            # Exact ball integral: (2pi)^{-d} * (2 pi^{d/2} / Gamma(d/2)) * (1/2) * B(d/2, gamma)
            lhs_lin_coeff = (
                gamma
                * (1.0 / ((2.0 * math.pi) ** d))
                * (math.pi ** (0.5 * d) / math.gamma(0.5 * d))
                * beta(0.5 * d, gamma)
            )
            rhs_lin_coeff = L_cl(gamma, d) * (gamma + 0.5 * d)
            check(
                abs(lhs_lin_coeff - rhs_lin_coeff) < 1e-14,
                f"Linear term coefficient mismatch d={d}, gamma={gamma}: {lhs_lin_coeff} vs {rhs_lin_coeff}",
            )

    # 4b. 2D scalar positive-density LT test (pure stdlib, 2D Fourier grid N x N with N=5 -> 25x25!)
    # Use L=10, M=3 -> N=7 (49x49 Hermitian matrix), n_bloch=2x2
    L = 10.0
    M = 3
    N = 2 * M + 1
    dx = L / N
    xs = [-0.5 * L + j * dx for j in range(N)]
    ms = list(range(-M, M + 1))
    mu = 1.0

    def test_2d_pot(V_fn, gamma):
        V = [[V_fn(xs[i], xs[j]) for j in range(N)] for i in range(N)]
        # 2D DFT via separable 1D DFTs
        row_ft = [dft_1d(V[i]) for i in range(N)]
        Vf = [[0.0j] * N for _ in range(N)]
        for j in range(N):
            col = [row_ft[i][j] for i in range(N)]
            cft = dft_1d(col)
            for i in range(N):
                Vf[i][j] = cft[i]
        # Build N^2 x N^2 Toeplitz matrix
        N2 = N * N
        pairs = [(a, b) for a in range(N) for b in range(N)]
        Vmat = [[0.0j] * N2 for _ in range(N2)]
        for p_idx, (a1, b1) in enumerate(pairs):
            for q_idx, (a2, b2) in enumerate(pairs):
                Vmat[p_idx][q_idx] = Vf[(ms[a1] - ms[a2]) % N][(ms[b1] - ms[b2]) % N]
        acc = 0.0
        n_bloch = 2
        sum_V = sum(V[i][j] for i in range(N) for j in range(N))
        for rx in range(n_bloch):
            qx = (rx + 0.5) * (2.0 * math.pi / L) / n_bloch
            for ry in range(n_bloch):
                qy = (ry + 0.5) * (2.0 * math.pi / L) / n_bloch
                k2s = [
                    (2.0 * math.pi * ms[a] / L + qx) ** 2
                    + (2.0 * math.pi * ms[b] / L + qy) ** 2
                    for a, b in pairs
                ]
                H = [[Vmat[p][q] for q in range(N2)] for p in range(N2)]
                for p in range(N2):
                    H[p][p] += k2s[p]
                eigs = eigvals_hermitian(H)
                t1 = sum(max(0.0, mu - e) ** gamma for e in eigs)
                t0 = sum(max(0.0, mu - k2) ** gamma for k2 in k2s)
                diag = sum(max(0.0, mu - k2) ** (gamma - 1.0) for k2 in k2s) / N2
                lin = gamma * diag * sum_V
                acc += t1 - t0 + lin
        lhs = acc / (n_bloch * n_bloch)
        rhs = L_cl(gamma, 2) * (dx * dx) * sum(
            max(0.0, mu - V[i][j]) ** (gamma + 1.0)
            - mu ** (gamma + 1.0)
            + (gamma + 1.0) * (mu ** gamma) * V[i][j]
            for i in range(N)
            for j in range(N)
        )
        return lhs, rhs

    for name, fn in [
        ("2D_attr", lambda x, y: -2.0 * math.exp(-(x * x + y * y))),
        ("2D_rep_gt_mu", lambda x, y: 3.0 * math.exp(-(x * x + y * y))),
        ("2D_sign_chg", lambda x, y: 2.0 * x * math.exp(-(x * x + y * y))),
    ]:
        for gamma in [1.5, 2.0]:
            lhs, rhs = test_2d_pot(fn, gamma)
            check(lhs <= rhs * 1.005, f"2D LT violated ({name}, g={gamma}): {lhs} > {rhs}")
    print("  PASS: Exact lifting constants and 2D scalar bounds (gamma=3/2, 2) verified.")


def test_5_prufer_spectral_shift_bound():
    """Verify exact Prüfer-average identity -xi(k^2) = (1/pi^2) int_0^pi Delta(alpha) dalpha <= (1/(pi k)) int |W|."""
    print("[5/8] Checking Prüfer-average spectral shift identity and upper bound...")
    W_fn = lambda x: -3.0 * math.exp(-(x - 2.0) ** 2) - 3.0 * math.exp(-(x + 2.0) ** 2)
    R = 6.0
    Nx = 500
    hx = 2.0 * R / Nx
    int_W = sum(abs(W_fn(-R + (i + 0.5) * hx)) * hx for i in range(Nx))
    for k in [0.15, 0.5, 1.2, 2.5]:
        a = rk4_jost_abs(W_fn, R, k, steps=Nx)
        N_alpha = 32
        avg_delta = 0.0
        for j in range(N_alpha):
            alpha = (j + 0.5) * math.pi / N_alpha
            th = alpha
            x = -R
            for _ in range(Nx):
                w1 = -W_fn(x)
                wm = -W_fn(x + 0.5 * hx)
                wn = -W_fn(x + hx)
                k1 = k + (w1 / k) * (math.sin(th) ** 2)
                k2 = k + (wm / k) * (math.sin(th + 0.5 * hx * k1) ** 2)
                k3 = k + (wm / k) * (math.sin(th + 0.5 * hx * k2) ** 2)
                k4 = k + (wn / k) * (math.sin(th + hx * k3) ** 2)
                th += (hx / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
                x += hx
            delta = th - alpha - 2.0 * k * R
            check(0.0 <= delta <= int_W / k + 1e-6, f"Prüfer bound violated: delta={delta}")
            avg_delta += delta / N_alpha
        neg_xi = avg_delta / math.pi
        # Track the exact continuous unwrapped branch of arg a_t(k) along t in [0, 1]
        n_hom = 24
        arg_a_unwrapped = 0.0
        prev_a = 1.0 + 0.0j
        for h_idx in range(1, n_hom + 1):
            t_cur = h_idx / n_hom
            a_cur = rk4_jost_abs(lambda x, tc=t_cur: tc * W_fn(x), R, k, steps=Nx)
            arg_a_unwrapped += cmath.phase(a_cur / prev_a)
            prev_a = a_cur
        unwrapped_err = abs(avg_delta - (-arg_a_unwrapped))
        check(unwrapped_err < 2e-4, f"Unwrapped Prüfer branch mismatch at k={k}: {avg_delta} vs {-arg_a_unwrapped}")
        check(neg_xi <= int_W / (math.pi * k) + 1e-9, f"Spectral shift bound failed at k={k}")
    print("  PASS: Prüfer-average identity and upper bound verified on double-well potential.")


def test_6_lindhard_threshold_and_breakdown():
    """Verify exact chi_{gamma,1}(2)/chi_{gamma,1}(0) = 1/(2(gamma-1)) & explicit breakdown for 1 < gamma < 3/2."""
    print("[6/8] Checking exact 1D Lindhard formula & breakdown of semiclassical constant for 1 < gamma < 3/2...")
    # 6a. Verify integral identity chi_{gamma,1}(2) / chi_{gamma,1}(0) = 1/(2(gamma-1))
    for gamma in [1.1, 1.2, 1.25, 1.4, 1.5, 2.0, 3.0]:
        nu = gamma - 1.0
        N_int = 4000
        du = 1.0 / N_int
        # Split int_0^1 (1-t)^(gamma-1) t^(gamma-2) dt at t=1/2:
        # On [0, 1/2] substitute t = u^(1/nu) / 2, so t^(nu-1) dt = (0.5^nu / nu) du.
        beta_int = 0.0
        half_pow = 0.5 ** nu
        for i in range(N_int):
            u = (i + 0.5) * du
            t1 = 0.5 * (u ** (1.0 / nu))
            beta_int += ((1.0 - t1) ** (gamma - 1.0)) * (half_pow / nu) * du
            t2 = 0.5 + 0.5 * u
            beta_int += ((1.0 - t2) ** (gamma - 1.0)) * (t2 ** (gamma - 2.0)) * 0.5 * du
        chi_2 = (gamma * (2.0 ** (2.0 * gamma - 2.0)) / (4.0 * math.pi)) * beta_int
        chi_0 = L_cl(gamma, 1) * (gamma + 0.5) * (gamma - 0.5)
        ratio = chi_2 / chi_0
        expected = 1.0 / (2.0 * (gamma - 1.0))
        check(
            abs(ratio - expected) < 1e-5,
            f"Lindhard ratio mismatch at gamma={gamma}: {ratio} vs {expected}",
        )

    # 6b. Explicit Schrödinger operator counterexample to semiclassical constant for 1 < gamma < 3/2
    sigma = 6.0
    eps = 0.015
    fn = lambda x: eps * math.cos(2.0 * x) * math.exp(-x * x / (2.0 * sigma * sigma))
    for gamma in [1.15, 1.25]:
        E_val, _, psi_int = compute_E_1d_bloch(fn, mu=1.0, gamma=gamma, L=44.0, M_max=40, n_bloch=4)
        rhs_cl = L_cl(gamma, 1) * psi_int
        ratio = E_val / rhs_cl
        check(
            ratio > 1.25,
            f"Expected strict violation of semiclassical constant at gamma={gamma}, got ratio={ratio}",
        )
    print("  PASS: Exact Lindhard ratio 1/(2(gamma-1)) and strict breakdown for 1 < gamma < 3/2 verified.")


def test_7_integrated_log_kernel_and_convex_splitting():
    """Verify explicit Holder upper bound on J_gamma(s) and pointwise splitting bounds in Theorem 3(a)."""
    print("[7/8] Checking explicit bound on J_gamma(s) and Theorem 3(a) pointwise inequalities...")
    # 7a. Explicit bound on J_gamma(s) for gamma in (1, 3/2)
    for gamma in [1.1, 1.2, 1.3, 1.4]:
        alpha = 2.0 - gamma
        p = 2.0 / (1.0 + alpha)
        q = 2.0 / (1.0 - alpha)
        # Explicit Holder bound: 2/(gamma-1) + 3 * ((1+alpha)/(1-alpha))^(1/p) * (2 * int_0^1 (log(10/u))^q du)^(1/q)
        # Compute I_q = int_0^1 (log(10/u))^q du via u = e^{-y}: int_0^inf (log 10 + y)^q e^{-y} dy
        # Even simpler upper bound: (log 10 + y)^q <= 2^q ((log 10)^q + y^q), integral = 2^q ((log 10)^q + Gamma(q+1))
        I_q_ub = (2.0 ** q) * ((math.log(10.0) ** q) + math.gamma(q + 1.0))
        explicit_ub = max(
            2.5 / (gamma - 1.0),
            2.0 / (gamma - 1.0) + 3.0 * (((1.0 + alpha) / (1.0 - alpha)) ** (1.0 / p)) * ((2.0 * I_q_ub) ** (1.0 / q)),
        )
        for s in [0.05, 0.5, 1.0, 1.8, 2.0, 2.2, 3.5, 6.0, 15.0]:
            # Substitute 1 - t = u^(1/(gamma-1)) to remove the endpoint singularity at t = 1.
            nu = gamma - 1.0
            N_int = 1500
            du = 1.0 / N_int
            val = 0.0
            for i in range(N_int):
                u = (i + 0.5) * du
                one_minus_t = u ** (1.0 / nu)
                t = 1.0 - one_minus_t
                if abs(2.0 * t - s) < 1e-12:
                    continue
                # (1-t^2)^(gamma-2) dt = (1+t)^(gamma-2) (1/nu) du.
                integrand = ((1.0 + t) ** (gamma - 2.0)) * (1.0 / nu) * ((t + s) / s) * math.log((2.0 * t + s) / abs(2.0 * t - s))
                val += integrand * du
            check(
                val <= explicit_ub,
                f"J_gamma({s})={val} exceeded explicit bound {explicit_ub} for gamma={gamma}",
            )

    # 7b. Pointwise inequalities for V = V_small + V_big (mu = 1, V <= 1)
    for gamma in [1.1, 1.25, 1.4]:
        p_exp = gamma + 0.5
        # On [-1, 1]: psi(v) >= c_small * v^2, where psi(v) = (1-v)^p - 1 + p*v
        # psi''(v) = p (p-1) (1-v)^(p-2) >= p (p-1) 2^(p-2) on [-1, 1] since p < 2.
        c_small = 0.5 * p_exp * (p_exp - 1.0) * (2.0 ** (p_exp - 2.0))
        for k_i in range(-100, 101):
            v = k_i / 100.0
            psi = ((1.0 - v) ** p_exp) - 1.0 + p_exp * v
            check(psi + 1e-12 >= c_small * v * v, f"Small-v lower bound failed at g={gamma}, v={v}")
        # On v < -1: set t = -v - 1 > 0, w = 2*t = |2*V_big|.
        # Check w^p + w <= C_big * psi(-1 - t) for all t > 0!
        psi_at_minus1 = (2.0 ** p_exp) - 1.0 - p_exp
        check(psi_at_minus1 > 0.0, f"psi(-1) not positive at g={gamma}")
        # Lower bound psi(-1 - t) >= psi(-1) (w^p + w) / (2^p + 2) for the sampled t.
        c_big_inv = psi_at_minus1 / (2.0 ** p_exp + 2.0)
        for t in [0.001, 0.05, 0.5, 1.0, 2.0, 10.0, 100.0, 1000.0]:
            w = 2.0 * t
            psi = ((2.0 + t) ** p_exp) - 1.0 - p_exp * (1.0 + t)
            check(
                c_big_inv * (w ** p_exp + w) <= psi + 1e-12,
                f"Large-negative bound failed at g={gamma}, t={t}: {c_big_inv*(w**p_exp+w)} > {psi}",
            )
            # Young interpolation w^(3/2) <= w + w^p (1 < 3/2 < p).
            check(
                w ** 1.5 <= w + (w ** p_exp) + 1e-12,
                f"Young bound w^(3/2) <= w + w^p failed at g={gamma}, w={w}",
            )
    print("  PASS: Explicit Holder bound on J_gamma(s) and all Theorem 3(a) pointwise bounds verified.")


def test_8_lean_identities():
    """Closed-form identities stated in FrankPositiveDensityLiebThirring.lean."""
    print("[8/8] Checking closed-form identities used in the Lean formalization...")

    def beta(x, y):
        return math.gamma(x) * math.gamma(y) / math.gamma(x + y)

    def close(a, b, tol=1e-12):
        return abs(a - b) <= tol * max(1.0, abs(a), abs(b))

    check(close(L_cl(1.5, 1), 3.0 / 16.0), "Lcl(3/2, 1) != 3/16")
    for e in [0.0, 1.0, 2.0, 3.5, 7.0]:
        check(close(L_cl(1.5, 1) * L_cl(2.0, e), L_cl(1.5, e + 1.0)), f"dim_step_constant e={e}")
    for a in [0.3, 0.5, 1.0, 1.7, 3.2]:
        dup = math.gamma(a) * 2.0 ** (1.0 - 2.0 * a) * math.sqrt(math.pi) / math.gamma(a + 0.5)
        check(close(beta(a, a), dup), f"betaR_self_dup a={a}")
        check(close(beta(a, a + 1.0), beta(a, a) / 2.0), f"betaR_self_succ a={a}")
    for g in [1.05, 1.2, 1.5, 2.0, 3.3]:
        # phase_space_one_dim and linear_coeff_one_dim via the Beta closed forms
        ps = (2.0 ** (2.0 * g + 1.0)) * beta(g + 1.0, g + 1.0) / (2.0 * math.pi)
        check(close(ps, L_cl(g, 1)), f"phase_space_one_dim g={g}")
        mu = 1.7
        lin = g * mu ** (g - 0.5) * (2.0 ** (2.0 * g - 1.0)) * beta(g, g) / (2.0 * math.pi)
        check(close(lin, L_cl(g, 1) * (g + 0.5) * mu ** (g - 0.5)), f"linear_coeff g={g}")
        chi2 = g * 2.0 ** (2.0 * g - 2.0) * beta(g - 1.0, g) / (4.0 * math.pi)
        chi0 = g * (g - 1.0) * 2.0 ** (2.0 * g - 3.0) * beta(g - 1.0, g - 1.0) / (2.0 * math.pi)
        check(close(chi0, L_cl(g, 1) * (g + 0.5) * (g - 0.5)), f"chiZero_closed g={g}")
        check(close(chi2 / chi0, 1.0 / (2.0 * (g - 1.0))), f"chi_two_div_chiZero g={g}")
        check(close(1.0 / beta(2.0, g - 1.0), g * (g - 1.0)), f"flls_weight g={g}")
        ratio = beta(2.5, g - 1.0) / beta(2.0, g - 1.0)
        check(close(ratio, 3.0 * math.sqrt(math.pi) * math.gamma(g + 1.0) / (4.0 * math.gamma(g + 1.5))),
              f"flls_beta_ratio g={g}")
        pr = 2.0 * g * (2.0 ** (2.0 * g - 1.0)) * beta(g, g) / (2.0 * math.pi)
        check(close(pr, math.gamma(g + 1.0) / (math.sqrt(math.pi) * math.gamma(g + 0.5))),
              f"prufer_jacobian_constant g={g}")
    for g0, g, d in [(1.5, 2.0, 1.0), (1.5, 3.7, 2.0), (1.5, 1.6, 5.0), (0.5, 2.0, 3.0)]:
        lifted = L_cl(g0, d) * beta(g0 + d / 2.0 + 1.0, g - g0) / beta(g0 + 1.0, g - g0)
        check(close(lifted, L_cl(g, d)), f"lift_constant g0={g0} g={g} d={d}")
    # lift_density_identity: midpoint quadrature of the weighted base density.
    for t, y, mu, a in [(1.5, 0.75, 1.0, -0.6), (2.0, 1.3, 2.0, 0.4), (1.5, 2.0, 1.0, 3.0)]:
        e0 = min(a, 0.0) - 0.5
        n = 200000
        h = (mu - e0) / n
        acc = 0.0
        for i in range(n):
            nu = e0 + (i + 0.5) * h
            nup = max(nu, 0.0)
            dens = max(nu - a, 0.0) ** t - nup ** t + t * nup ** (t - 1.0) * a
            acc += (mu - nu) ** (y - 1.0) * dens * h
        s_ = t + y
        psi = max(mu - a, 0.0) ** s_ - mu ** s_ + s_ * mu ** (s_ - 1.0) * a
        check(abs(acc - beta(t + 1.0, y) * psi) < 2e-4 * max(1.0, abs(psi)),
              f"lift_density_identity t={t} y={y} a={a}: {acc} vs {beta(t + 1.0, y) * psi}")
    # Pointwise inequalities of the log-free assembly on a grid, 1 < p < 2.
    for g in [1.05, 1.2, 1.35, 1.49]:
        p = g + 0.5
        c_sm = p * (p - 1.0) * 2.0 ** (p - 2.0) / 2.0
        delta = 2.0 ** p - 1.0 - p
        kappa = 1.0 - 2.0 ** (1.0 - p)
        big_k = 2.0 / delta + (2.0 ** p + 2.0) / kappa

        def psi1(v):
            return max(1.0 - v, 0.0) ** p - 1.0 + p * v

        for i in range(-4000, 1001):
            u = i / 1000.0
            v1 = max(u, -1.0)
            w = abs(2.0 * min(u + 1.0, 0.0))
            check(c_sm * v1 * v1 <= psi1(u) + 1e-12, f"sq_V1_bound g={g} u={u}")
            check(psi1(2.0 * v1) <= 2.0 * p * v1 * v1 + 1e-12, f"psi_V1_bound g={g} u={u}")
            check(w ** p + w <= big_k * psi1(u) + 1e-9, f"W_bound g={g} u={u}")
            check(abs(psi1(u + 0.5) - psi1(min(u + 0.5, 1.0)) - p * max(u - 0.5, 0.0)) < 1e-12,
                  f"psi_split_one g={g} u={u}")
    print("  PASS: Lean closed forms (constants, Beta lifting, Lindhard ratio, splitting bounds) verified.")


def main():
    t0 = time.time()
    test_1_exact_buslaev_faddeev_identity()
    test_2_adiabatic_vanishing()
    test_3_matrix_valued_1d_background()
    test_4_constants_and_2d()
    test_5_prufer_spectral_shift_bound()
    test_6_lindhard_threshold_and_breakdown()
    test_7_integrated_log_kernel_and_convex_splitting()
    test_8_lean_identities()
    dt = time.time() - t0
    print(f"\nALL CHECKS PASSED ({dt:.2f}s)")


if __name__ == "__main__":
    main()
