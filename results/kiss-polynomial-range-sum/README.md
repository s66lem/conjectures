# Polynomials of small range sum (Kiss–Markó–Nagy–Somlai, Problem 5.2)

## Status

- **Problem:** Problem 5.2 of G. Kiss, Á. Markó, Z. L. Nagy, G. Somlai, *On polynomials of small range sum*, *Ars Mathematica Contemporanea* (accepted July 2026), doi:[10.26493/1855-3974.3884.4ae](https://doi.org/10.26493/1855-3974.3884.4ae), arXiv:[2311.06136](https://arxiv.org/abs/2311.06136).
- **Outcome:** **Disproved** for every $k \ge 2$. Theorems B–D add degree bounds for range sum $kp$.
- **Lean 4 formalization:** [`lean/Conjectures/KissPolynomialRangeSum.lean`](../../lean/Conjectures/KissPolynomialRangeSum.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Statement

For a prime $p$ and $P \in \mathbb{F}_p[x]$, $[P(x)] \in \{0, \dots, p-1\}$ is the representative of $P(x)$, and the range sum is $\sum_{x \in \mathbb{F}_p} [P(x)]$. Write $m = (p-1)/2$ and $\chi$ for the quadratic character.

> **Problem 5.2.** Fix a positive integer $k > 1$. Suppose that $\sum_{x \in \mathbb{F}_p} [P(x)] = k \cdot p$ for a polynomial $P$ over $\mathbb{F}_p$. Is it true that apart from finitely many primes $p$, either $P$ is an affine translate of $c \cdot (x^{(p-1)/2} + 1) + d$ for some constants $c, d$, or $\deg(P) > (p-1)/2$ holds?

**Theorem A.** Let $k \ge 2$ and $p \ge \max(5, k+3)$ prime. Then $P_k(x) = k + x^m - (x+1)^m$ has range sum $kp$ and degree $m - 1$, and no choice of $a, b, c, d \in \mathbb{F}_p$ (even $a = 0$) gives $P_k(x) = c((ax+b)^m + 1) + d$ for all $x \in \mathbb{F}_p$. Hence the answer to Problem 5.2 is negative for every $k \ge 2$.

The values are $[P_k(x)] = k + \chi(x) - \chi(x+1)$. The paper's examples at $p = 5$ and $p = 7$ are the first members of this family.

**Theorem B.** If $2^r \le k$ and $k + 2^r < p$, then $k + \sum_{i=0}^{r} (-1)^i \binom{r}{i}(x+i)^m$ has range sum $kp$ and degree exactly $m - r$. So for $2 \le k$, $2k < p$ there is a polynomial of degree $m - \lfloor \log_2 k \rfloor$ with range sum $kp$.

**Theorem C.** If $n \ge 1$, $n \mid p - 1$ and $4n < p$, then $2n + \sum_{a \in \mu_n} (x-a)^m - n x^m$ has range sum $2np$ and degree exactly $m - n$.

**Theorem D.** If $\deg P > 0$ and the range sum is $kp$ with $k \ge 1$, then $p \le 4k \deg P$.

Least degree $d$ with $1 \le d < m$ and range sum $kp$ (exhaustive search; $p \le 11$ is rechecked in `verify.py`):

| $p$ | $k=2$ | $k=3$ | $k=4$ |
|---|---|---|---|
| 5 | 1 | – | – |
| 7 | 2 | 1 | 2 |
| 11 | 4 | 2 | 2 |
| 13 | 4 | 3 | 2 |
| 17 | 6 | 4 | not run |

Problem 5.1 of the paper is not addressed here.

## Proof idea

Euler's criterion gives $y^m = \chi(y)$, so these polynomials take the values of short signed sums of shifted Legendre symbols. These values are integers in $[0, p)$, and the shifted character sums vanish, which gives the range sum. Degrees come from finite differences: $\sum_i (-1)^i \binom{r}{i} i^j = 0$ for $j < r$, and power sums over $\mu_n$ vanish below $n$. Non-affinity: an affine translate has $x^m$-coefficient $ca^m$ and is otherwise constant. Theorem D counts roots of $\prod_{s < 2k}(P - s)$. See [`PROOF.md`](PROOF.md).

## Lean definitions

- `rangeSum P = ∑ x : ZMod p, (P.eval x).val`.
- `IsAffineLegendreTranslate p P`: `∃ a b c d, a ≠ 0 ∧ ∀ x, P.eval x = c * ((a * x + b) ^ ((p - 1) / 2) + 1) + d`. This is equality as functions on $\mathbb{F}_p$, implied by polynomial equality (`isAffineLegendreTranslate_of_eq`).
- `Problem52 k`: `∃ N, ∀ p ≥ N, p.Prime → ∀ P, rangeSum P = k * p → IsAffineLegendreTranslate p P ∨ (p - 1) / 2 < P.natDegree`.
- `ctrPoly p k = C k + X ^ ((p-1)/2) - (X + 1) ^ ((p-1)/2)`; `binomPoly p k r = C k + ∑ i ∈ range (r+1), C ((-1)^i * r.choose i) * (X + C i) ^ ((p-1)/2)`; `rootPoly p n = C (2n) + ∑ a ∈ nthRootsFinset n 1, (X - C a) ^ ((p-1)/2) - C n * X ^ ((p-1)/2)`.

## Lean theorems

| Theorem | Statement |
|---|---|
| `theorem_A` | `2 ≤ k`, `max 5 (k+3) ≤ p`: `rangeSum (ctrPoly p k) = k * p`, `natDegree = (p-1)/2 - 1`, `natDegree ≤ (p-1)/2`, `¬ IsAffineLegendreTranslate p (ctrPoly p k)`, and no `a b c d` (any `a`) match it as functions. |
| `kiss_problem_5_2_false` | `2 ≤ k → ¬ Problem52 k`. |
| `kiss_problem_5_2_false_all` | `¬ ∀ k, 1 < k → Problem52 k`. |
| `exceptional_primes_infinite` | for `2 ≤ k`, the primes with a non-affine `P`, `rangeSum P = k * p`, `natDegree P ≤ (p-1)/2` form an infinite set. |
| `theorem_B` | `2^r ≤ k`, `k + 2^r < p`: `rangeSum (binomPoly p k r) = k * p` and `natDegree = (p-1)/2 - r`. |
| `minDeg_le` | `2 ≤ k`, `2k < p`: some `P` has `rangeSum P = k * p`, `natDegree P = (p-1)/2 - Nat.log 2 k > 0`. |
| `theorem_C` | `1 ≤ n`, `n ∣ p - 1`, `4n < p`: `rangeSum (rootPoly p n) = 2 * n * p` and `natDegree = (p-1)/2 - n`. |
| `theorem_D` | `0 < k`, `0 < natDegree P`, `rangeSum P = k * p`: `p ≤ 4 * k * natDegree P`. |
| `theorem_D_reduced` | the same with `natDegree P < p` in place of `0 < k`. |

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in about 12 seconds. It checks Theorem A for primes $5 \le p < 400$, Theorems B and C for $p < 200$, Theorem D and the table by exhaustive search for $p \in \{5, 7, 11\}$, and non-affinity of $P_k$ as a function by brute force for $p \le 13$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior work

The follow-ups arXiv:2409.16437 and arXiv:2409.03413 and the references Kiss–Somlai (arXiv:2109.13992) and Somlai (arXiv:2212.12823) treat range sum $p$. Ledger, Zenodo, arXiv and GitHub searches (2026-11-29) found no treatment of the family $k + \chi(x) - \chi(x+1)$ or of Problem 5.2.
