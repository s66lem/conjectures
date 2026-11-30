# Resolutions of Open Problems 36, 20, and 19 of Głąb and Prus-Wiśniowski

## Status

- **Problems:** Open Problems 36, 20, and 19 of S. Głąb and F. Prus-Wiśniowski, *Achievement sets -- current results and open problems* ([arXiv:2512.17285v1](https://arxiv.org/abs/2512.17285), December 2025; catalog entry `ARXM-30078`).
  - **Problem 36 (Kula, 2023):** "Do there exist fast convergent sequences $(x_n)$ such that the adjoint Cantorval $\widehat{E(x_n)}$ is achievable?" (The authors conjectured a negative answer.)
  - **Problem 20:** "Do there exist two achievable Cantorvals $E(x_n)$ and $E(y_n)$ such that their union $E(x_n) \cup E(y_n)$ is a closed interval?"
  - **Problem 19:** "Is the boundary of any achievable Cantorval an achievable set?"
- **Outcome:** All three problems resolved completely by explicit multigeometric constructions:
  - **Problem 36: YES (conjecture disproved).** The fast convergent $2$-periodic sequence $(126, 12; \tfrac{1}{14})$ (unit-interval dissection ratios $a_{2j-1} = \tfrac{16}{23}$, $a_{2j} = \tfrac{3}{49}$) satisfies $\widehat{E(126, 12; \tfrac{1}{14})} = E(42, 35, 28, 21, 12; \tfrac{1}{14})$.
  - **Problem 20: YES.** The two multigeometric Cantorvals $E_1 = E(8, 5, 4, 3, 3; \tfrac{1}{9})$ and $E_2 = E(7, 6, 5, 4, 1; \tfrac{1}{9})$ satisfy $E_1 \cup E_2 = [0, \tfrac{23}{8}]$.
  - **Problem 19: NO.** The multigeometric Cantorval $E = E(6, 5, 4, 3; \tfrac{1}{8})$ has topological boundary $\mathrm{Fr}(E)$ that is not the achievement set of any real sequence.
- **Lean 4 formalization:** [`lean/Conjectures/GlabPrusWisniowskiAdjointCantorvals.lean`](../../lean/Conjectures/GlabPrusWisniowskiAdjointCantorvals.lean) (Lean `v4.33.1` + Mathlib; axioms `propext`, `Classical.choice`, `Quot.sound` only).
- **Python verification:** [`verify.py`](verify.py) (stdlib `fractions.Fraction`, exact rational arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statements

**Theorem 1 (Problem 36).** Let $x_{2j-1} = 126 \cdot 14^{-(j-1)}$ and $x_{2j} = 12 \cdot 14^{-(j-1)}$ ($j \ge 1$), with unit-interval normalization $x'_n = \frac{13}{1932} x_n$. Then $(x_n)$ and $(x'_n)$ are fast convergent, with periodic dissection ratios $a_{2j-1} = \frac{16}{23}$ and $a_{2j} = \frac{3}{49}$, and
$$\widehat{E(126, 12;\, \tfrac{1}{14})} = E(42, 35, 28, 21, 12;\, \tfrac{1}{14}).$$
On $[0, 1]$, $\widehat{E(x'_n)}$ equals the $j \ge 0$ multigeometric achievement set of $(\frac{13}{46}, \frac{65}{276}, \frac{13}{69}, \frac{13}{92}, \frac{13}{161}; \frac{1}{14})$.

**Theorem 2 (Problem 20).** Both $E_1 = E(8, 5, 4, 3, 3; \frac{1}{9})$ and $E_2 = E(7, 6, 5, 4, 1; \frac{1}{9})$ are achievable Cantorvals, and $E_1 \cup E_2 = [0, \frac{23}{8}]$ ($[0, \frac{207}{8}]$ in $j \ge 0$ scaling).

**Theorem 3 (Problem 19).** $E = E(6, 5, 4, 3; \frac{1}{8})$ is an achievable multigeometric Cantorval whose boundary $\mathrm{Fr}(E)$ is not equal to $E(z_n)$ for any real sequence $(z_n)$.

## Lean definitions

All declarations live in `namespace GlabPrusWisniowskiAdjointCantorvals`:

- `achievementSet x`: `{y | ∃ ε : ℕ → Bool, HasSum (fun n => if ε n then x n else 0) y}`.
- `tailSum x n`: `∑' i, x (n + i)`.
- `IsFastConvergent x`: positive, strictly antitone, summable, with `tailSum x (n + 1) < x n` for all `n`.
- `dissectionRatio x n`: `(x n - tailSum x (n + 1)) / tailSum x n`.
- `centralCantorGap x n`: union $G_{n+1}$ of the $2^n$ open intervals removed at step $n + 1$.
- `adjointCantorval x`: `achievementSet x ∪ ⋃ k, centralCantorGap x (2 * k)`.
- `multigeometricSeq0 k q` / `multigeometricSeq k q`: multigeometric sequences in $j \ge 0$ and `GPW5.tex` $j \ge 1$ indexing.
- `IsBoundedGap A a b` and `IsCantorval A`: verbatim topological definition of an $M$-Cantorval from `GPW5.tex` §1 (compact, nonempty, nonempty interior, at least one bounded gap, and every gap endpoint — including `sInf A` and `sSup A` — is an accumulation point of both other bounded gaps and nontrivial closed intervals contained in `A`).

## Lean theorems

| Theorem | Statement |
|---|---|
| `isCantorval_not_multiInterval`, `isCantorval_infinite` | Every Cantorval is infinite and not a finite union of closed intervals. |
| `centralCantor_partition`, `adjointCantorval_eq_sdiff` | For fast convergent `x`, `[0, r₀] = E(x) ∪ ⋃ n, G_{n+1}` and `Ĉ = [0, r₀] \ ⋃ k, G_{2k+2}`. |
| `problem36_fastConvergent`, `problem36_gpw_fastConvergent`, `problem36_unit_fastConvergent` | Fast convergence of `x36_0`, `x36`, and `x36_unit` (with `tailSum x36_unit 0 = 1`). |
| `problem36_dissectionRatios` | Periodic dissection ratios `16/23` and `3/49` for `x36_unit`. |
| `problem36_adjoint_eq_multigeometric0`, `problem36_adjoint_eq_multigeometric`, `problem36_unit_adjoint_eq` | Exact set equalities for Problem 36 in $j \ge 0$, $j \ge 1$, and $[0, 1]$ scalings. |
| `problem36_exists_achievable_adjointCantorval`, `problem36_adjoint_isCantorval` | Refutation of Kula's/GPW's closing conjecture and Cantorval certification. |
| `problem20_E1_isCantorval`, `problem20_E2_isCantorval` | Both $E_1$ and $E_2$ satisfy `IsCantorval`. |
| `problem20_union_eq_Icc0`, `problem20_union_eq_Icc`, `problem20_exists_cantorvals_union_interval` | Exact interval union $E_1 \cup E_2 = [0, \frac{23}{8}]$ and existence theorem. |
| `problem19_E_isCantorval` | $E(6, 5, 4, 3; \frac{1}{8})$ satisfies `IsCantorval`. |
| `problem19_frontier_not_achievable0`, `problem19_frontier_not_achievable`, `problem19_exists_cantorval_nonachievable_frontier` | `frontier E ≠ achievementSet z` for every real sequence `z : ℕ → ℝ`. |

## Files

- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): self-contained preprint.
- [`verify.py`](verify.py): `python -O -W error verify.py` checks all exact rational identities, subsum sets, invariant intervals, coverage inequalities, reflection asymmetry, and finite-depth interval approximations up to depth 4, printing `ALL CHECKS PASSED`.

## Prior art (checked 2026-11-30)

Checks across `unsolvedscience.org` (`ARXM-30078` open; PR #411 covers only Problems 9, 24, 32), local ledger and repository, GitHub, Zenodo, arXiv, OpenAlex, and Metriq PRISM found no resolution of Problems 36, 20, or 19. Earlier published work covers the geometric case of Problem 36 (Bartoszewicz et al., 2018) and the Guthrie–Nymann example for Problem 19 (whose boundary is achievable).
