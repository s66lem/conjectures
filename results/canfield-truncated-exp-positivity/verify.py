r"""Exact checks for Canfield-Helton-Hughes Conjecture 3.2 (CDM 21(1) (2026) 227-244, arXiv:2409.01489).

B_r(x) = e^x - sum_{k<r} x^k/k!,  c_n(a) = [x^n] e^{-a x} B_r(x).
Theorem: c_n(a) >= 0 for all n iff a <= 1/(r+1).  At a = 1/(r+1): c_n = 0 for n < r, c_{r+1} = 0;
for r >= 2 every other c_n (n >= r) is > 0; for r = 1 (2 sinh(x/2)) c_n = 0 iff n is even.
Bridge: c_{r+m}(a) = J_m(1-a) / ((r-1)! m!),  J_m(b) = int_0^1 s^(r-1) (b-s)^m ds.
Stdlib only; exact Fraction arithmetic; uses require() so it is valid under python -O.
"""
from fractions import Fraction as F
from math import comb, exp, factorial

RMAX, MMAX = 25, 45


def require(cond, msg=""):
    if not cond:
        raise SystemExit(f"FAIL {msg}")


def cauchy(r, n, a):
    """Coefficient of x^n in the product of the two series, computed term by term."""
    e = [F((-a) ** i, factorial(i)) for i in range(n + 1)]
    b = [F(0) if j < r else F(1, factorial(j)) for j in range(n + 1)]
    return sum(e[n - j] * b[j] for j in range(n + 1))


def c(r, n, a):
    """Closed Cauchy sum over k in [r, n] (the Lean `coeff_mul_eq_sum`)."""
    return sum(F((-a) ** (n - k)) / (factorial(n - k) * factorial(k)) for k in range(r, n + 1))


def J(r, m, b):
    """Exact polynomial integral int_0^1 s^(r-1) (b-s)^m ds."""
    return sum(comb(m, j) * b ** (m - j) * F((-1) ** j, r + j) for j in range(m + 1))


def beta(p, q):
    """int_0^1 s^p (1-s)^q ds by expanding (1-s)^q."""
    return sum(comb(q, j) * F((-1) ** j, p + j + 1) for j in range(q + 1))


def main():
    # Beta integral used by the Lean `beta_nat`.
    for p in range(12):
        for q in range(12):
            require(beta(p, q) == F(factorial(p) * factorial(q), factorial(p + q + 1)), ("beta", p, q))
    # e^{-ax} * e^{ax} = 1 as power series.
    for a in (F(1, 3), F(-2, 5)):
        for n in range(15):
            s = sum(F((-a) ** i, factorial(i)) * F(a ** (n - i), factorial(n - i)) for i in range(n + 1))
            require(s == (1 if n == 0 else 0), ("expinv", a, n))
    # Taylor series of the real function e^{-ax} B_r(x) at x = 0.7 (floating point, 60 terms).
    x = 0.7
    for r in range(1, 7):
        for a in (1 / (r + 1), 0.9):
            f = exp(-a * x) * (exp(x) - sum(x ** k / factorial(k) for k in range(r)))
            s = sum(float(c(r, n, F(a))) * x ** n for n in range(60))
            require(abs(f - s) < 1e-12, ("taylor", r, a))
    for r in range(1, RMAX + 1):
        a = F(1, r + 1)
        for n in range(r):
            require(c(r, n, a) == 0 and cauchy(r, n, a) == 0, ("low", r, n))
        for m in range(MMAX + 1):
            v = c(r, r + m, a)
            require(v == cauchy(r, r + m, a), ("cauchy", r, m))
            require(v == J(r, m, 1 - a) / (factorial(r - 1) * factorial(m)), ("bridge", r, m))
            if r == 1:
                ok = (v == 0) if m % 2 else (v > 0)
            else:
                ok = (v == 0) if m == 1 else (v > 0)
            require(ok, ("sign", r, m, v))
            for eps in (F(1, 7 * (r + 1)), F(3)):
                require(c(r, r + m, a - eps) >= 0, ("mono", r, m, eps))
        require(c(r, r, a) == F(1, factorial(r)), ("lead", r))
        for eps in (F(1, 10 ** 6), F(1, 3)):
            v = c(r, r + 1, a + eps)
            require(v < 0 and v == (1 - (a + eps) * (r + 1)) / factorial(r + 1), ("sharp", r, eps))
        # mean zero: int_0^1 s^(r-1) (mu - s) ds = 0 at mu = r/(r+1)
        require(J(r, 1, 1 - a) == 0, ("mean", r))
    print(f"Conj 3.2 exact for r<={RMAX}, x^r..x^(r+{MMAX}); sign pattern, bridge, "
          f"sharp threshold a=1/(r+1) confirmed")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
