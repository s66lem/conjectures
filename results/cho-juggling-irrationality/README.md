# Multiplex juggling card sequences: Problems 6.1–6.3 (Cho–Kim–Kim–Lee, ECA 6:2 #S2R12)

## Status

- **Problems:** Section 6 of Y. Cho, J. Kim, J. S. Kim, N. Lee, *Enumeration of multiplex juggling card sequences using generalized $q$-derivatives*, *Enumerative Combinatorics and Applications* **6:2** (2026) #S2R12, [arXiv:2402.09903](https://arxiv.org/abs/2402.09903):
  - Problem 6.1: is $\sum_{b,k,\ell} J(b,k,\ell)x^by^kz^\ell$ rational?
  - Problem 6.2: find $\sum_b J_0(b,k,\ell)x^b$.
  - Problem 6.3: is $\sum_{b,k,\ell} J_0(b,k,\ell)x^by^kz^\ell$ rational?
- **Outcome:**
  - Problems 6.1 and 6.3 are answered **no**. Neither trivariate series is rational, and neither is its $\ell = 1$ slice $\sum_{b,k} J(b,k,1)x^by^k$ or $\sum_{b,k} J_0(b,k,1)x^by^k$.
  - Problem 6.2 is solved for $\ell = 1$:
  $$\sum_{b\ge0}J_0(b,k,1)x^b=\frac{1}{(1-x-\dots-x^k)\prod_{i=1}^k(1-x^i)}.$$
- **Lean 4 formalization:** [`lean/Conjectures/ChoJugglingIrrationality.lean`](../../lean/Conjectures/ChoJugglingIrrationality.lean). It uses Lean `v4.33.1` with Mathlib and only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `native_decide`.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf), built from [`paper.tex`](paper.tex). Zenodo DOI pending.

## Idea

Let $D_k=1-x-\dots-x^k$ and let $\rho_k\in(0,1]$ be its positive root. The $\rho_k$ are pairwise distinct.

1. **Cards as matchings.** A card with arrival composition $\alpha$ and departure composition $\beta$ is counted by $M(\alpha,(b)\beta)$, where $M$ counts order-preserving dominated matchings. This gives exact recursions for both $\ell = 1$ slices:
   - $\big(\sum_bJ_0(b,k,1)x^b\big)\,D_k\prod_{i\le k}(1-x^i)=1$;
   - $\big(\sum_bJ(b,k,1)x^b\big)\,D_k^{k+1}=N_k$, with $N_k(\rho_k)=1$.
2. **Common denominator.** If the bivariate series were rational, peeling off the lowest-order coefficients would give one nonzero $h\in\mathbb R[x]$ with $h^{k+1}F_k\in\mathbb R[x]$ for every $k$. Here $F_k$ is the $y^k$ slice.
3. **Contradiction.** Evaluating at $\rho_k$ forces $h(\rho_k)=0$ for all $k\ge1$, so $h=0$.

The trivariate case reduces to the bivariate one by the same coefficient-extraction step in $z$. No analysis is used.

## Lean definitions

- **Cards and counts.** `Card b k` is Definition 2.2. Its fields are the compositions `arr` and `dep` (lists of positive parts at most `k` with sum `b`) and a map `f : Fin arr.length → Fin (dep.length + 1)`, where value `0` is the ground vertex. The map must be `StrictMono` and satisfy `arr[i] ≤ dep[f i - 1]` whenever `f i ≠ 0`. `CardSeq b k ℓ` is Definition 2.5. `J b k ℓ` is `Nat.card (CardSeq b k ℓ)`. `J0 b k ℓ` also requires the departure composition of the last card to equal the arrival composition of the first.
- **Series.** `Jtri`/`J0tri : MvPowerSeries (Fin 3) ℝ` have coefficient $J(b,k,\ell)$ at $x^by^kz^\ell$, with `X 2 = x`, `X 1 = y`, `X 0 = z`. `Jbi`/`J0bi : MvPowerSeries (Fin 2) ℝ` are the $\ell = 1$ slices.
- **Rationality.** `IsRationalMv G` means `∃ P Q : MvPolynomial σ ℝ, Q ≠ 0 ∧ ↑Q * G = ↑P`.

## Lean theorems

| Theorem | Statement |
|---|---|
| `J0_ell1_gf` | `(1 - ∑ i ∈ range k, X^(i+1)) * (∏ i ∈ range k, (1 - X^(i+1))) * PowerSeries.mk (fun b => (J0 b k 1 : ℤ)) = 1` |
| `J_bivar_not_rational` | `¬ IsRationalMv Jbi` |
| `J_trivar_not_rational` | `¬ IsRationalMv Jtri` (Problem 6.1) |
| `J0_bivar_not_rational` | `¬ IsRationalMv J0bi` |
| `J0_trivar_not_rational` | `¬ IsRationalMv J0tri` (Problem 6.3) |

The main intermediate lemmas are the following.

- `card_emb` and `card_fits` connect the `Fin`-based definition to the list recursion `M`.
- `J_one` and `J0_one` give the $\ell = 1$ counts.
- `Y_cons` is the deficit recursion.
- `Gd_mul_pow` and `Np_eval` give $G_dD_k^{d+1}=N_d$ with $N_d(\rho)=1$.
- `elim` and `stage` carry out the coefficient extraction through `MvPowerSeries.finSuccEquiv`.
- `exists_root` and `root_unique` handle the roots $\rho_k$.

## Files

- [`PROOF.md`](PROOF.md): complete proof.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in a few seconds. It checks:
  - a brute force of Definition 2.2 against the paper's Theorem 3.5, OEIS A003480 and A370304, and the recursion `M`;
  - Theorem 2 for $k\le4$;
  - that $F_kD_k^{k+1}$ is a polynomial with value $1$ at $\rho_k$ for $k\le5$;
  - the monotonicity of $\rho_k$;
  - the sandwich $\#\mathrm{Comp}_k(b)\le J_0\le J\le(b+1)^k\#\mathrm{Comp}_k(b)$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-28)

- **Searched:** the project ledger, Zenodo, arXiv, GitHub (code and issues, including the trureturing repository) and the web.
- **Found:** only the source paper and the earlier work of Butler, Choi, Kim and Seo. No treatment of Problems 6.1–6.3 turned up.
