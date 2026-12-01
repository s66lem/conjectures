"""Stdlib-only checks for the Hofmann problem result (see paper.tex).

1. Exact rational identities (fractions.Fraction):
   - B^(H) J^k on monomials s^m (k <= 4) against the formula of Lemma 7.1;
   - Gram matrix of A = B^(H) J against the decomposition A = R - M S* T_1;
   - B^(H) C* = D_1 B^(H) on monomials;
   - weight bounds 1/k! <= (j+k)^k/(j)_k <= (1+k)^k (Lemma 7.2);
   - rank count of Proposition 5.1 and the count identity of Proposition 6.1.
2. Analytic lemmas (floating point):
   - Hilbert-matrix Schur sums, the Mellin-Fourier kernel identity for 1/(j+k-1);
   - |Gamma(1/2+i xi)|^2 = pi/cosh(pi xi) via the Euler product;
   - sampling lemma (Lemma 4.2): error <= 5 e^{-L};
   - cell bound |E_j| <= (25/24)/(j-1/2), window bounds (W1), (W2);
   - numeric constants used in Propositions 5.1 and 6.1.
3. Pure-stdlib Jacobi eigensolver:
   - interlacing sigma_{i+2}(T_1) <= sigma_i(A) <= 2 sigma_{i-1}(T_1) on finite sections;
   - -ln(sigma_i)/sqrt(i) increasing toward pi sqrt(alpha) for a continuous phase-space model.

Run: python -O -W error verify.py
"""
import cmath
from fractions import Fraction
import math


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def rising(j: int, k: int) -> int:
    out = 1
    for q in range(k):
        out *= j + q
    return out


def test_exact_identities() -> None:
    fact = [math.factorial(n) for n in range(30)]
    # [B J^k s^m]_j = m!/((m+k)! (j+m+k)); formula: sum_r (-1)^r/(j)_{r+1} [B J^{k-1-r} s^m]_1
    # + (-1)^k/(j)_k [B s^m]_{j+k}.
    def bjk(k: int, m: int, j: int) -> Fraction:
        return Fraction(fact[m], fact[m + k] * (j + m + k))

    for k in range(1, 5):
        for j in range(1, 9):
            w = Fraction((j + k) ** k, rising(j, k))
            check(Fraction(1, fact[k]) <= w <= (1 + k) ** k, f"weight k={k} j={j}")
            check(j ** k <= rising(j, k) <= j ** k * fact[k], f"rising k={k} j={j}")
            for m in range(7):
                rhs = sum(Fraction((-1) ** r, rising(j, r + 1)) * bjk(k - 1 - r, m, 1)
                          for r in range(k))
                rhs += Fraction((-1) ** k, rising(j, k)) * Fraction(1, j + k + m)
                check(bjk(k, m, j) == rhs, f"B J^k formula k={k} j={j} m={m}")

    # Gram matrix of A: (A A*)_{jk} = int_0^1 (1-s^j)(1-s^k)/(jk) ds.
    for j in range(1, 12):
        for k in range(1, 12):
            direct = Fraction(1, j * k) * (1 - Fraction(1, j + 1) - Fraction(1, k + 1)
                                           + Fraction(1, j + k + 1))
            decomp = (Fraction(1, j * k) - Fraction(1, j * k * (k + 1))
                      - Fraction(1, j * (j + 1) * k) + Fraction(1, j * k * (j + k + 1)))
            check(direct == decomp, f"Gram identity ({j},{k})")

    # B C* = D_1 B on s^m: (C* s^m)(t) = (1 - t^m)/m.
    for j in range(1, 15):
        for m in range(1, 15):
            lhs = (Fraction(1, j) - Fraction(1, j + m)) / m
            check(lhs == Fraction(1, j * (j + m)), f"Cesaro identity j={j} m={m}")

    # Rank count of Proposition 5.1 (exact in Fraction with pi replaced by a rational symbol
    # value; the identity is polynomial in 1/pi, so a rational stand-in suffices).
    for pi_s in (Fraction(22, 7), Fraction(355, 113)):
        for alpha in (Fraction(1, 3), Fraction(1), Fraction(5, 2)):
            for M in (2, 3, 7):
                for L, d in ((Fraction(10), Fraction(1, 4)), (Fraction(37, 2), Fraction(1, 3))):
                    delta_u = L / (2 * alpha * M)
                    total = Fraction(1)
                    for m in range(M):
                        xi = L * (M - m) / (M * pi_s)
                        h = pi_s / ((1 + d) * xi)
                        w0 = 4 * L / (d * xi)
                        total += (delta_u + 2 * w0) / h + 3
                    closed = ((1 + d) * (1 + Fraction(1, M)) * L ** 2 / (4 * alpha * pi_s ** 2)
                              + 8 * (1 + d) * M * L / (pi_s * d) + 3 * M + 1)
                    check(total == closed, "upper rank count")
                    # lower count identity
                    eps = Fraction(1, 20)
                    lhs = sum((1 - 6 * eps) * delta_u / pi_s * (L / (pi_s * M)) * (q + 1 - eps)
                              for q in range(M - 2))
                    rhs = ((1 - 6 * eps) * (M - 2) * (M - 1 - 2 * eps) / M ** 2
                           * L ** 2 / (4 * alpha * pi_s ** 2))
                    check(lhs == rhs, "lower count identity")


def gamma_half_abs2(xi: float, terms: int = 200000) -> float:
    # |Gamma(1/2 + i xi)|^2 / Gamma(1/2)^2 = prod_n (1 + xi^2/(n+1/2)^2)^{-1}
    prod = 1.0
    for n in range(terms):
        prod /= 1.0 + xi * xi / (n + 0.5) ** 2
    return math.pi * prod


def test_analytic() -> None:
    # Schur sums for the Hilbert matrix with p_k = (k - 1/2)^{-1/2}.
    for j in range(1, 40):
        a = j - 0.5
        part = sum(1.0 / ((j + k - 1.0) * math.sqrt(k - 0.5)) for k in range(1, 4000))
        check(part < math.pi / math.sqrt(a), f"Schur sum j={j}")

    # 1/(j+k-1) = (2 pi)^{-1} (x_j x_k)^{-1/2} int pi sech(pi xi) e^{-i xi (u_j - u_k)} d xi.
    xmax, nq = 12.0, 2400
    dxi = 2 * xmax / nq
    nodes = [-xmax + (r + 0.5) * dxi for r in range(nq)]
    wts = [0.5 / math.cosh(math.pi * x) * dxi for x in nodes]
    for j in (1, 2, 5, 13, 27):
        for k in (1, 3, 7, 19, 31):
            du = math.log(j - 0.5) - math.log(k - 0.5)
            val = sum(w * math.cos(x * du) for w, x in zip(wts, nodes))
            val /= math.sqrt((j - 0.5) * (k - 0.5))
            check(abs(val - 1.0 / (j + k - 1.0)) < 1e-11, f"Mellin kernel ({j},{k})")

    # Lemma 3.1.
    for xi in (0.0, 0.3, 1.0, 2.5):
        g2 = gamma_half_abs2(xi)
        exact = math.pi / math.cosh(math.pi * xi)
        check(abs(g2 - exact) < 1e-4 * exact, f"Gamma modulus xi={xi}")
        check(math.pi * math.exp(-math.pi * xi) <= exact <= 2 * math.pi * math.exp(-math.pi * xi),
              f"sech bounds xi={xi}")

    # Lemma 4.2.
    for (du, big_xi, d, L) in [(4.0, 3.0, 0.25, 10.0), (6.0, 5.0, 0.2, 14.0), (3.0, 4.0, 0.3, 18.0)]:
        h = math.pi / ((1 + d) * big_xi)
        omega = (1 + d / 2) * big_xi
        gam = d * d * big_xi * big_xi / (8 * L)
        w0 = 4 * L / (d * big_xi)
        check(abs((d * big_xi / 2) ** 2 / (2 * gam) - L) < 1e-9, "passband exponent")
        check(abs(gam * w0 * w0 - 2 * L) < 1e-9, "gamma W^2 = 2L")
        rr = math.ceil((du / 2 + w0) / h)
        worst = 0.0
        for iv in range(11):
            v = -du / 2 + du * iv / 10
            ks = []
            for r in range(-rr, rr + 1):
                t = v - r * h
                kt = omega / math.pi if abs(t) < 1e-15 else (
                    math.sin(omega * t) / (math.pi * t) * math.exp(-gam * t * t / 2))
                ks.append((r, h * kt))
            for ix in range(11):
                xi = -big_xi + 2 * big_xi * ix / 10
                approx = sum(wt * cmath.exp(-1j * xi * r * h) for r, wt in ks)
                worst = max(worst, abs(cmath.exp(-1j * xi * v) - approx))
        check(worst <= 5 * math.exp(-L), f"sampling L={L}: {worst}")
    check(sum(math.exp(-l * l * 2.0) for l in range(1, 50)) <= 1.5 * math.exp(-2.0), "alias sum")

    # Cell bound and window bounds (gamma = 1).
    for j in range(2, 2000):
        ej = math.log(j / (j - 1.0))
        check(1.0 / (j - 0.5) < ej <= 25.0 / 24.0 / (j - 0.5), f"cell bound j={j}")
        check(j <= 4.0 / 3.0 * (j - 0.5), f"j <= 4/3 x_j at j={j}")
    left, right, eps_du = 10.0, 30.0, 3.0

    def window(u: float) -> float:
        s = math.sqrt(0.5)
        return 0.5 * (math.erf(s * (u - left)) - math.erf(s * (u - right)))

    for k in range(21):
        u = left + eps_du + (right - left - 2 * eps_du) * k / 20
        check(1 - window(u) <= math.exp(-eps_du ** 2 / 2), "(W1)")
    for dd in (0.5, 1.0, 2.0, 4.0):
        for u in (left - dd, right + dd):
            check(window(u) <= 0.5 * math.exp(-dd * dd / 2), "(W2)")

    # Constants: Proposition 5.1 assembly and Corollary 5.2 polynomial bounds.
    check((math.sqrt(2 / math.pi) + 5 / math.sqrt(2) * math.exp(-5)) ** 2 < 0.7, "assembly")
    check(2 * (1 + 3 / 72) <= 2 * 25 / 24 + 1e-15, "25/24")
    for alpha in (0.25, 1.0, 3.0):
        for t in [2 + 0.25 * s for s in range(60)]:
            M = math.ceil(t)
            lhs = ((1 + 1 / t) * (1 + 1 / M) * t ** 6 / (4 * alpha * math.pi ** 2)
                   + 8 * (1 + 1 / t) * M * t ** 4 / math.pi + 3 * M + 1)
            rhs = (t ** 6 / (4 * alpha * math.pi ** 2)
                   + (3 / (4 * alpha * math.pi ** 2) + 18 / math.pi + 1) * t ** 5)
            check(lhs <= rhs, f"rank count bound t={t}")


def jacobi_eigenvalues(a_in: list, tol: float = 1e-15, sweeps: int = 100) -> list:
    n = len(a_in)
    a = [row[:] for row in a_in]
    for _ in range(sweeps):
        off = sum(a[p][q] ** 2 for p in range(n - 1) for q in range(p + 1, n))
        if off <= tol * tol:
            break
        thresh = 0.2 * math.sqrt(off) / (n * n) if n > 1 else 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) <= thresh:
                    continue
                tau = (a[q][q] - a[p][p]) / (2 * apq)
                t = (1 if tau >= 0 else -1) / (abs(tau) + math.hypot(1.0, tau))
                c = 1 / math.hypot(1.0, t)
                s = t * c
                a[p][p] -= t * apq
                a[q][q] += t * apq
                a[p][q] = a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
    return sorted((a[i][i] for i in range(n)), reverse=True)


def test_eigen() -> None:
    n = 28
    g_a = [[(1 - 1 / (j + 1) - 1 / (k + 1) + 1 / (j + k + 1)) / (j * k) for k in range(1, n + 1)]
           for j in range(1, n + 1)]
    g_t = [[1 / (j * k * (j + k - 1)) for k in range(1, n + 2)] for j in range(1, n + 2)]
    sa = [math.sqrt(max(x, 0.0)) for x in jacobi_eigenvalues(g_a)]
    st = [math.sqrt(max(x, 0.0)) for x in jacobi_eigenvalues(g_t)]
    for i in range(2, 9):
        check(st[i + 1] <= sa[i - 1] * (1 + 1e-9), f"interlacing lower i={i}")
        check(sa[i - 1] <= 2 * st[i - 2] * (1 + 1e-9), f"interlacing upper i={i}")

    # Continuous model e^{-alpha(u+v)} / (2 cosh((u-v)/2)) on [0, U].
    for alpha, umax in ((0.5, 24.0), (1.0, 14.0)):
        grid = 56
        du = umax / grid
        us = [(q + 0.5) * du for q in range(grid)]
        ker = [[math.exp(-alpha * (u + v)) / (2 * math.cosh((u - v) / 2)) * du for v in us]
               for u in us]
        ev = jacobi_eigenvalues(ker, tol=1e-14)
        target = math.pi * math.sqrt(alpha)
        ratios = [-0.5 * math.log(ev[i - 1]) / math.sqrt(i) for i in range(1, 13)]
        check(all(b > a for a, b in zip(ratios, ratios[1:])), f"monotone alpha={alpha}")
        check(0.80 * target < ratios[-1] < target, f"ratio alpha={alpha}: {ratios[-1] / target}")


def main() -> None:
    test_exact_identities()
    test_analytic()
    test_eigen()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
