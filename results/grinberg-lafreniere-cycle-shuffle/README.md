# A Lower Bound for the Random-to-Below Strong Stationary Time: Grinberg–Lafrenière Conjecture 15.8

**Problem:** Conjecture 15.8 of D. Grinberg and N. Lafrenière, *The one-sided cycle shuffles in the
symmetric group algebra*, Algebraic Combinatorics **7**(2) (2024) 275–326,
[doi:10.5802/alco.346](https://doi.org/10.5802/alco.346)
([arXiv:2212.06274v4](https://arxiv.org/abs/2212.06274), §15.3).

**Status:** **Proved** for every $n \ge 2$. Formalized in Lean 4 with standard axioms only.

## Problem

For the random-to-below shuffle on $n$ cards, the strong stationary time $\tau$ satisfies
(Theorem 15.2 of the paper)
$$E(\tau) = \sum_{i=2}^n \frac{n}{i\,(H_n - H_{i-1})}, \qquad H_k = \sum_{j=1}^k \frac1j,$$
and the authors prove $E(\tau) \le n\log n + n\log\log n + n\log 2 + 1$.

> **Conjecture 15.8.** Let $n \ge 2$. Then
> $E(\tau) = \sum_{i=2}^n \frac{n}{i(H_n - H_{i-1})} \ge n\log n + n\log(\log n)$,
> where $\log$ is the natural logarithm.

## Result

**Theorem.** For every $n \ge 2$, $E(\tau) \ge n\log n + n\log\log n$. Together with Theorem 15.2,
$n\log n + n\log\log n \le E(\tau) \le n\log n + n\log\log n + n\log 2 + 1$.

Proof outline ([PROOF.md](PROOF.md)), with $x_i = H_n - H_{i-1}$ and $a = H_n - 1$:

1. $-\log(1-t) \le t + t^2/(2(1-t))$ for $0 \le t < 1$ gives
   $\frac{1}{i x_i} \ge \log x_i - \log x_{i+1} - \frac12\bigl(\frac{1}{i x_{i+1}} - \frac{1}{i x_i}\bigr)$.
2. Summing with Abel summation gives
   $E(\tau)/n \ge 1 + \log(na) - \frac12\bigl(1 + \frac{1}{n-1} - \frac{1}{2a} + T\bigr)$,
   with $T = \sum_{i=3}^{n-1} \frac{1}{i(i-1)x_i}$.
3. $x_i \ge (n+1-i)/n$ and partial fractions give $T \le \frac12 - \frac{1}{n-1} + \frac{2a}{n}$.
4. With $\log n - \frac12 < a \le \log n$ (Euler–Mascheroni bounds in Mathlib), $\log n \ge 3$ and
   $\log n / n \le 13/100$, the bound for $n \ge 25$ follows with margin $\ge 0.05$.
5. For $2 \le n \le 24$, the exact rational value of $E(\tau)/n$ exceeds certified rational upper bounds
   for $\log n + \log\log n$. Each certificate has the form $x \le (1 + q/256)^{256} \le e^q$.

## Lean 4

[`GrinbergLafreniereCycleShuffle.lean`](../../lean/Conjectures/GrinbergLafreniereCycleShuffle.lean),
namespace `GrinbergLafreniereCycleShuffle`.

Definitions: `H k = ∑ j ∈ Icc 1 k, 1 / j` (with `H_eq_harmonic : H k = harmonic k`),
`E_tau n = ∑ i ∈ Icc 2 n, n / (i * (H n - H (i - 1)))`, and `Snorm n = E_tau n / n` written as a sum.

| Theorem | Statement |
|---|---|
| `H_eq_harmonic` | `H k = (harmonic k : ℝ)` |
| `core_log_bound` | `0 ≤ t → t < 1 → -log (1 - t) ≤ t + t^2 / (2 (1 - t))` |
| `abel_bound` | the telescoped and Abel-summed lower bound of step 2 |
| `T_bound` | `T ≤ 1/2 - 1/m + 2 (1/(m+1)) (H (m+1) - 1)` (step 3, `n = m + 1`) |
| `tail` | `24 ≤ m → log (m+1) + log log (m+1) ≤ Snorm (m+1)` |
| `finite_range` | `2 ≤ n → n < 25 → log n + log log n ≤ Snorm n` |
| `grinberg_lafreniere_conjecture_15_8_normalized` | `2 ≤ n → log n + log log n ≤ ∑ i ∈ Icc 2 n, 1 / (i (H n - H (i-1)))` |
| `grinberg_lafreniere_conjecture_15_8` | `∀ n, 2 ≤ n → n log n + n log log n ≤ E_tau n` |

The finite range evaluates the rational sum `Sq n` and the certificate inequalities with
`decide +kernel`. The analytic inputs are Mathlib's logarithm series, harmonic-number and
Euler–Mascheroni bounds, and the bound $e < 2.7182818286$.

## Verification

`python -O -W error verify.py` (stdlib only, about 5 s) checks the finite-range certificates with exact
fractions, the tail constants, the finite-sum identities used in step 3, and every inequality of the
proof chain in floating point for $25 \le n \le 3000$.
