# Nonnegativity of $e^{-ax}B_r(x)$ and the sharp threshold $a \le \frac{1}{r+1}$ (Canfield–Helton–Hughes, CDM 21(1), Conjecture 3.2)

## Status

- **Problem:** Conjecture 3.2 of E. R. Canfield, J. W. Helton and J. A. Hughes, *Uniform convergence of an asymptotic approximation to associated Stirling numbers*, *Contributions to Discrete Mathematics* **21**(1) (2026), 227–244, [arXiv:2409.01489](https://arxiv.org/abs/2409.01489): "For each integer $r \ge 1$, the power series (about $0$) of $e^{-x/(r+1)} B_r(x)$ has all nonnegative coefficients", where $B_r(x) = e^x - \sum_{k=0}^{r-1} x^k/k!$.
- **Outcome:** **Proved**, with the sharp threshold: for $r \ge 1$ and real $a$, all coefficients of $e^{-ax}B_r(x)$ are nonnegative if and only if $a \le \frac{1}{r+1}$. At $a = \frac{1}{r+1}$ the sign pattern is determined exactly.
- **Lean 4 formalization:** [`lean/Conjectures/CanfieldTruncatedExpPositivity.lean`](../../lean/Conjectures/CanfieldTruncatedExpPositivity.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only).
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact rational arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Statement

Let $c_n(a) = [x^n]\,e^{-ax}B_r(x) = \sum_{k=r}^{n} (-a)^{n-k}/((n-k)!\,k!)$. For $r \ge 1$:

1. $c_n(a) \ge 0$ for all $n$ if and only if $a \le \frac{1}{r+1}$.
2. At $a = \frac{1}{r+1}$: $c_n = 0$ for $n < r$ and for $n = r + 1$. For $r \ge 2$, $c_n > 0$ for all other $n \ge r$. For $r = 1$ the series is $2\sinh(x/2)$: $c_n = 0$ for even $n$ and $c_n > 0$ for odd $n$.

The proof writes $c_{r+m}(a) = \int_0^1 s^{r-1}(1 - a - s)^m\,ds \,/\, ((r-1)!\,m!)$. For odd $m$ at $a = \frac{1}{r+1}$ this integral is, up to the factor $r$, the negative of the $m$-th central moment of $\mathrm{Beta}(r, 1)$, and a reflection argument shows it is nonnegative. See [`PROOF.md`](PROOF.md).

## Lean definitions

- `expNegSeries a : PowerSeries ℝ` has coefficients `(-a)^n / n!`. `expNegSeries_eq_rescale` identifies it with `PowerSeries.rescale (-a) (PowerSeries.exp ℝ)`, and `expNegSeries_mul_expNegSeries_neg` proves `expNegSeries a * expNegSeries (-a) = 1`.
- `B_r r : PowerSeries ℝ` has coefficients `if n < r then 0 else 1 / n!`. `B_r_eq` proves `B_r r = PowerSeries.exp ℝ - ∑ k ∈ range r, monomial k (1 / k!)`.

## Lean theorems

| Theorem | Statement |
|---|---|
| `coeff_mul_eq_sum` | `coeff n (expNegSeries a * B_r r) = ∑ k ∈ Ico r (n + 1), (-a)^(n - k) / ((n - k)! * k!)`. |
| `beta_nat` | `∫ s in 0..1, s^p * (1 - s)^q = p! * q! / (p + q + 1)!`. |
| `coeff_eq_integral` | For `1 ≤ r`: `coeff (r + m) (expNegSeries a * B_r r) = (∫ s in 0..1, s^(r - 1) * (1 - a - s)^m) / ((r - 1)! * m!)`. |
| `canfield_conjecture_3_2` | For `1 ≤ r` and all `n`: `0 ≤ coeff n (expNegSeries (1 / (r + 1)) * B_r r)`. |
| `critical_sign_pattern` | For `1 ≤ r` at `a = 1/(r+1)`: zero for `n < r` and `n = r + 1`; if `r = 1`, zero for even `n` and positive for odd `n`; if `2 ≤ r`, positive for `r ≤ n`, `n ≠ r + 1`. |
| `sharp_threshold_iff` | For `1 ≤ r`: `(∀ n, 0 ≤ coeff n (expNegSeries a * B_r r)) ↔ a ≤ 1 / (r + 1)`. |

In this Mathlib version the coefficient map is written `PowerSeries.coeff n` (the ring is implicit).

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in about 2 s. For $r \le 25$ and coefficients $x^r, \dots, x^{r+45}$ it checks, in exact rational arithmetic, the Cauchy product, the integral identity, the sign pattern at $a = \frac{1}{r+1}$, nonnegativity for two smaller values of $a$, and negativity of $c_{r+1}$ above the threshold. It also checks the Beta integral for $p, q < 12$, the identity $e^{-ax}e^{ax} = 1$, and the Taylor series against the real function at $x = 0.7$ for $r \le 6$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-28)

arXiv has only v1 of the source paper, and the CDM 2026 version still states Conjecture 3.2 as open. Searches of arXiv, Zenodo, GitHub and the web found no resolution. A related known fact: M. Skorski, *Bernstein-type bounds for beta distribution*, Mod. Stoch. Theory Appl. (2023), [arXiv:2101.02094](https://arxiv.org/abs/2101.02094), Corollary 3, states that the odd central moments of $\mathrm{Beta}(\alpha, \beta)$ have the sign of $\beta - \alpha$. Combined with the integral identity above, this gives the nonnegativity at $a = \frac{1}{r+1}$. Our proof is self-contained and does not use that result. The CDM paper does not mention the reduction to Beta moments or the sharp threshold.
