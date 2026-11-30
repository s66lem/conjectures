# Last letter of 123-avoiding Jacobi permutations (Henke–Hoffman–Stephens–Yuan–Zhuang, Problem 9.1)

## Status

- **Problem:** Problem 9.1 of A. G. Henke, K. R. Hoffman, D. H. Stephens, Y. Yuan, Y. Zhuang, *Restricted Jacobi permutations*, *Enumerative Combinatorics and Applications* **7:1** (2027) #S2R2, DOI [`10.54550/ECA2027V7S1R2`](https://doi.org/10.54550/ECA2027V7S1R2), arXiv [`2509.11494`](https://arxiv.org/abs/2509.11494): "Determine the distribution of last over $J_n(123)$." Section 6.2 of the paper states that no formula was known.
- **Outcome:** **Resolved.** Let $F(x) = \sum_n j_n(123)\,x^n$ and $a(n, \ell) = \#\{\sigma \in J_n(123) : \sigma_n = \ell\}$. Then $(1 - x^2F^2)(F - 1) = xF$, $a(n, 1) = j_{n-1}(123)$ for $n \ge 1$, and for $\ell \ge 2$
  $$\sum_{n} a(n, \ell)\, x^n = x^2 F^{3-\ell} (F - 1)^{\ell - 1}.$$
  Equivalently $\sum_{n,\ell} a(n,\ell)\,x^n t^\ell = xtF + x^2t^2F^2(F-1)/(F - t(F-1))$. By Lagrange inversion, for $2 \le \ell \le n - 1$ and $M = n - \ell + 1$, $a(n, \ell) = \frac{2}{M}[u^{M-2}]\,(1 + (\ell-2)u^2)(1 + u - u^2)^M(1 - u^2)^{-(n+1)}$, and $a(n, n) = 0$ for $n \ge 2$.
- **Lean 4 formalization:** [`lean/Conjectures/Jacobi123LastLetter.lean`](../../lean/Conjectures/Jacobi123LastLetter.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

Row $n = 12$, $\ell = 1, \dots, 12$: $4600, 3982, 2354, 1230, 580, 248, 96, 34, 11, 2, 1, 0$.

## Definitions (as in the paper, §1)

For a letter $x$ of a word $w = u\,x\,v$, $\rho(x)$ is the maximal prefix of $v$ whose letters all exceed $x$. A permutation is *Jacobi* if $|\rho(x)|$ is even for every letter $x$. $J_n(123)$ is the set of $123$-avoiding Jacobi permutations of $[n]$, and $\mathrm{last}(\sigma) = \sigma_n$.

In Lean, `word σ` is the list `σ(0), …, σ(n-1)` of a permutation `σ : Equiv.Perm (Fin n)` (values `0, …, n-1`). `IsJacobi w` is `∀ u x v, w = u ++ x :: v → Even (rho x v).length` with `rho x v = v.takeWhile (x < ·)`. `Avoids123 w` says no `[a, b, c] <+ w` has `a < b < c`. `J123 n` filters `Finset.univ : Finset (Equiv.Perm (Fin n))` by both properties, `j n = (J123 n).card`, and `a n ℓ` counts `σ ∈ J123 n` with `σ(n-1) + 1 = ℓ`. The theorems `example_jacobi` and `example_not_jacobi` check the paper's examples $416972$ (Jacobi) and $417926$ (not Jacobi).

## Lean theorems

| Theorem | Statement |
|---|---|
| `F_functional_eq` | `(1 - X^2 * F^2) * (F - 1) = X * F` in `PowerSeries ℤ`, where `F = mk (fun n => (j n : ℤ))`. |
| `F_eq` | `F = 1 + X * F + X^2 * F^2 * (F - 1)`. |
| `a_last_one` | `1 ≤ n → a n 1 = j (n - 1)`. |
| `A_ell_gf` | `2 ≤ ℓ → A ℓ * F^(ℓ - 2) = X^2 * F * (F - 1)^(ℓ - 1)`, where `A ℓ = mk (fun n => (a n ℓ : ℤ))`. |
| `A_ell_closed` | `2 ≤ ℓ → A ℓ = X^2 * F^2 * (1 - invOfUnit F 1)^(ℓ - 1)`, i.e. $x^2F^{3-\ell}(F-1)^{\ell-1}$. |
| `J_app_zero`, `cap_app_zero` | Appending a new minimum: $\tau \oplus 1 \in J(123)$ iff $\tau \in J(123)$, and $\kappa$ increases by $1$. |
| `J_app2`, `cap_app2` | Appending a descent $m\,\ell$ with $\ell \ge 2$: the result is in $J_{n+2}(123)$ iff $\tau \in J_n(123)$ and $m \le \kappa(\tau) + 2$; then $\kappa = \ell - 1$. |
| `decomp2`, `card_last_zero`, `card_last_pos` | Every word of $J(123)$ arises uniquely in one of these two ways; the resulting counts of the last letter. |
| `main` | $N(n, c) = [x^n]\,q^c$ for $q = 1 - F^{-1}$, and $q = x + x^2qF^2$. |

Here $\kappa(\tau)$ (`cap`) is the least ascent top of $\tau$ minus $1$ (0-based: the least ascent top), or $n$ if $\tau$ is decreasing, and $N(n, c)$ (`Ncnt`) counts $\tau \in J_n(123)$ with $\kappa(\tau) = c$.

**Scope of the formalization.** Parts 1–3 of the theorem in [`PROOF.md`](PROOF.md) are formalized. The Lean proof uses the right-to-left decomposition of `PROOF.md` §1–3, not the paper's bijection to Dyck paths with odd descent runs; that bijection appears only as a remark (§5). The closed binomial-sum formula (§4) relies on Lagrange inversion, which is not in Mathlib; it is proved on paper and checked numerically in `verify.py` for $n \le 13$.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in about 10 s. It checks the definitions by brute force over $S_n$ ($n \le 9$), the decomposition lemmas used in Lean and $N(n, c) = [x^n]q^c$ ($n \le 11$), and the functional equation, the formula for $A_\ell$ and the closed form against exhaustive counts ($n \le 13$).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-28)

arXiv, Zenodo and GitHub searches for Jacobi permutations found only the source paper and Lin–Wen–Yan, arXiv [`2608.11771`](https://arxiv.org/abs/2608.11771), which proves the paper's Conjectures 9.1–9.3 and Problem 9.3 but does not treat $\mathrm{last}$ on $J_n(123)$. Problem 9.2 (doubly Jacobi permutations in $J_n$) remains open.
