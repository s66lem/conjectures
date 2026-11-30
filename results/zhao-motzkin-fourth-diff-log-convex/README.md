# Fourth differences of A005773 are log-convex from $n=3$

F.-Z. Zhao, *The log-behavior of some sequences related to a linear recurrence sequence*,
INTEGERS **25** (2025) #A100,
[doi:10.5281/zenodo.17535297](https://doi.org/10.5281/zenodo.17535297):

> Let $\{A_n\}_{n\ge0}$ satisfy $(n+1)A_{n+1}=2(n+1)A_n+3(n-1)A_{n-1}$, $A_0=A_1=1$.
> **Conjecture 1.** There exists a positive integer $N$ such that $\{\Delta^4A_n\}_{n\ge N}$
> is log-convex.

$A_n$ is OEIS A005773, $\Delta$ is the forward difference, and a positive sequence
$\{z_n\}$ is log-convex if $z_n^2\le z_{n-1}z_{n+1}$ for each $n\ge1$.

**Result.** Conjecture 1 is true with $N=3$, and $N=3$ is the least admissible value. Every
$\Delta^4A_n$ is positive, $z_k^2<z_{k-1}z_{k+1}$ holds strictly for every $k\ge4$
(where $z_n=\Delta^4A_n$), and $z_3^2=46^2=2116>2096=16\cdot131=z_2z_4$.

The proof uses the closed form
$(n+2)(n+3)(n+4)\Delta^4A_n=4[(4n^3+24n^2+38n+6)A_n+3(n+2)A_{n+1}]$, the ratio bounds
$6n/(2n+1)\le A_{n+1}/A_n\le3(2n+1)/(2n+2)$, and an exact identity that writes the
log-convexity gap as a positive combination of $U^2$, $UV$ and $V^2$, where $U,V\ge0$ are the
two ratio-bound gaps. The cases $k=4,5$ are direct. Details are in [`PROOF.md`](PROOF.md) and
the [preprint](paper.pdf).

**Prior work.** Hou and Zhang ([arXiv:1609.07840](https://arxiv.org/abs/1609.07840)) give
criteria for asymptotic log-convexity of P-recursive sequences. Their framework does not give
an explicit or sharp threshold such as $N=3$, and we found no application of it to
$\Delta^4A_n$. The atlas-lean project formalizes Theorems 1–4 of Zhao's paper but not
Conjecture 1.

## Lean theorems

All results are in
[`ZhaoMotzkinFourthDiffLogConvex.lean`](../../lean/Conjectures/ZhaoMotzkinFourthDiffLogConvex.lean)
(namespace `ZhaoMotzkinFourthDiff`) and depend only on `propext`, `Classical.choice` and
`Quot.sound`.

- `A : ℕ → ℚ` is defined by `A 0 = A 1 = 1`,
  `A (n + 2) = 2 * A (n + 1) + 3 * n * A n / (n + 2)`.
- `z n := (fwdDiff 1)^[4] A n`, using Mathlib's `fwdDiff 1 f n = f (n + 1) - f n`.
- `IsLogConvexFrom f N := ∀ k ≥ N + 1, f k ^ 2 ≤ f (k - 1) * f (k + 1)`.
  `IsStrictLogConvexFrom` is the same with `<`.

| Theorem | Statement |
|---|---|
| `A_rec_paper` | `∀ n ≥ 1, (n+1) A(n+1) = 2(n+1) A n + 3(n-1) A(n-1)` (the paper's recurrence) |
| `A_rec` | `(n+2) A(n+2) = 2(n+2) A(n+1) + 3n A n` for all `n` |
| `A_pos` | `∀ n, 0 < A n` |
| `fwdDiff_one_apply`, `z_eq` | `z n = A(n+4) - 4A(n+3) + 6A(n+2) - 4A(n+1) + A n` |
| `second_diff_formula` | `(n+2) Δ²A n = 2(2n+1) A n` |
| `ratio_bounds` | `6n/(2n+1) ≤ A(n+1)/A n ≤ 3(2n+1)/(2n+2)` for all `n` |
| `zform` | `(n+2)(n+3)(n+4) z n = 4((4n³+24n²+38n+6) A n + 3(n+2) A(n+1))` |
| `z_pos` | `∀ n, 0 < z n` |
| `gap_identity` | `D_n (z n z(n+2) - z(n+1)²) = Q_n(A n, A(n+1))` |
| `z_strictly_log_convex_from_three` | `∀ n ≥ 3, z(n+1)² < z n · z(n+2)` |
| `z_strictly_log_convex_from_three'` | `∀ k ≥ 4, z k² < z(k-1) · z(k+1)` |
| `z_not_log_convex_at_two` | `z 3 ^ 2 > z 2 * z 4` |
| `z_isLogConvexFrom_three`, `z_not_isLogConvexFrom_two` | `IsLogConvexFrom z 3`, `¬ IsLogConvexFrom z 2` |
| `zhao_conjecture_1` | `∃ N, 0 < N ∧ ∀ n ≥ N, z(n+1)² ≤ z n · z(n+2)` |
| `zhao_conjecture_1_isLogConvex` | `∃ N, 0 < N ∧ (∀ n, 0 < z n) ∧ IsLogConvexFrom z N` |
| `zhao_conjecture_1_sharp` | `(∀ n ≥ N, z(n+1)² ≤ z n · z(n+2)) ↔ 3 ≤ N` |
| `zhao_conjecture_1_sharp'` | `IsLogConvexFrom z N ↔ 3 ≤ N` |

Every step is proved by `linear_combination`, `ring`, `linarith` and `positivity` on explicit
polynomial certificates. Small values `A 2, …, A 10` and `z 0, …, z 6` come from the
recurrence by `linarith` and `norm_num`. No `decide` or `native_decide` is used.

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors, warnings or messages.
- **Python.** `python -O -W error verify.py` uses only the standard library and runs in about
  a second. It checks every identity and certificate above, the ratio bounds and
  log-convexity numerically for $n<3000$, and that the only failures of
  $z_k^2\le z_{k-1}z_{k+1}$ with $k<2999$ are $k=1$ and $k=3$.

Zenodo DOI pending.
