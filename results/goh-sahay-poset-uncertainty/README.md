# Uncertainty principles on posets: Goh's Conjecture 4.3 and Sahay's §6 speculation

## Status

- **Problem 1:** Conjecture 4.3 of M. K. Goh, *An uncertainty principle for Möbius inversion on posets*, *Contributions to Discrete Mathematics* **21**(1) (2026), 142–148 ([arXiv:2302.02466](https://arxiv.org/abs/2302.02466)): for a locally finite join-semilattice with bottom element and mutually inverse incidence functions $\alpha, \beta$, the uncertainty principle holds with respect to $(\alpha, \beta)$ if and only if every row $S_x = \{y : \alpha(x, y) \ne 0\}$ and $T_x = \{y : \beta(x, y) \ne 0\}$ is infinite.
- **Outcome 1:** **Disproved** (the "if" direction; "only if" is Goh's Prop. 4.2). Counterexamples on the chain $(\mathbb N, \le)$ and on Goh's divisibility lattice with a multiplicative kernel. On the chain, the uncertainty principle for a shift-invariant kernel $a(t)$ holds iff $a$ is irrational.
- **Problem 2:** The closing speculation of A. Sahay, *A note on the Möbius uncertainty principle for posets*, [arXiv:2603.01018](https://arxiv.org/abs/2603.01018), end of §6: a poset with a surjective typing has the reduced uncertainty property R iff $\mu_P$ is not finitely supported on types.
- **Outcome 2:** **Disproved** by the binomial poset $\hat 0 < A_1 < A_2 < \cdots$ with $|A_i| = c \ge 2$. For binomial posets in general, R holds iff $Z(t) = \sum t^n/B(n)$ is irrational (proof only, not formalized).
- **Also:** for locally finite join-semilattices with $\hat 0$, Möbius property M holds iff every element has infinitely many upper covers. The equivalence of M with infinite Möbius rows is Sahay's Theorem 1.10; the covering condition and the short proof are new.
- **Lean 4 formalization:** [`lean/Conjectures/GohSahayPosetUncertainty.lean`](../../lean/Conjectures/GohSahayPosetUncertainty.lean) (Lean `v4.33.1` + Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)) · Zenodo DOI pending.

## Counterexamples

1. **Chain.** On $(\mathbb N, \le)$ take $\alpha(x, y) = a_{y-x}$, $\beta(x, y) = b_{y-x}$ with $a = (1 + 2t)/(1 - t) = (1, 3, 3, \dots)$ and $b = (1 - t)/(1 + 2t)$, $b_k = -3(-2)^{k-1}$. All coefficients are nonzero, so all rows are infinite, yet $g = \delta_0 - \delta_1$ gives $f = \alpha g = \delta_0 + 2\delta_1$.
2. **Divisibility.** On $(\mathbb Z_{>0}, \mid)$ take $\alpha(x, y) = a(y/x)$ with $a$ multiplicative, $a(1) = 1$, $a(2^k) = 3$ and $a = 0$ off powers of $2$. Then $\beta(x, y) = b(y/x)$ with $b(2^k) = -3(-2)^{k-1}$, all rows contain $\{x 2^k\}$, and $g = \delta_1 - \delta_2$ gives $f = \delta_1 + 2\delta_2$.
3. **Sahay.** In $\hat 0 < A_1 < A_2 < \cdots$ ($|A_i| = c \ge 2$, type = length $+ 1$), $\mu(x, y) = -(1 - c)^{n-1}$ on every interval of length $n \ge 1$, so $\mu$ is not finitely supported; but $f(\text{type } 1) = c$, $f(\text{type } 2) = -1$ has $\zeta * f$ supported on types $1, 2$. As functions on the poset, $f = c\,\delta_{\hat 0} - 1_{A_1}$ has $g(y) = \sum_{w \le y} f(w)$ zero above level $1$, so the poset has Sahay's property G but not M.

## Lean definitions

Incidence functions are plain functions `P → P → K`. `conv α β x y = ∑ z ∈ Icc x y, α x z * β z y`, `delta`, `IsInversePair α β` (`conv α β = delta ∧ conv β α = delta`), `IsIncidence α` (zero off `≤`), and `rowSupport α x = {y | α x y ≠ 0}`. Goh's transform is `transform α g y = ∑ x ∈ Icc ⊥ y, α x y * g x`. `AdheresUP α β` is Goh's two-sided definition; `SatisfiesUP α` is the one-kernel form (equivalent for inverse pairs, `adheresUP_iff_satisfiesUP`). `GohConjecture43` quantifies over all `P : Type` with `[SemilatticeSup P] [OrderBot P] [LocallyFiniteOrder P]` and complex-valued `α, β`. `PropertyM K P` is Sahay's property M.

For Sahay: `TypeDep t f` (type-dependent and zero off intervals), `IsTyping K t` (type `0` exactly off intervals; type-dependent functions closed under `conv`), `suppR t f`, `zetaMul f x y = ∑ z ∈ Icc x y, f z y`, `PropertyR K t` (no nonzero type-dependent `f` has both `suppR t f` and `suppR t (zetaMul f)` finite), and `SahayConjecture K`, which uses Mathlib's `IncidenceAlgebra.mu`. The chain is `ℕ` with `toep a x y = [t^{y-x}] a`; the divisibility lattice is the structure `DivPNat` ordered by divisibility; the blown-up chain is the inductive type `Blown c` with `btype x y = lev y - lev x + 1` on intervals.

## Lean theorems

| Theorem | Statement |
|---|---|
| `goh_conjecture_4_3_false` | `¬ GohConjecture43`. |
| `goh_conjecture_4_3_false_chain` | The chain kernels are incidence functions and inverse, all rows are infinite, `transform (toep aChain) gChain = fChain`, `transform (toep bChain) fChain = gChain`, both supports are finite, and `¬ AdheresUP`. |
| `goh_conjecture_4_3_false_divisibility` | The same on `DivPNat` with `aDiv = divKernel Achain`, `g = δ₁ - δ₂`, `f = δ₁ + 2δ₂`. `pk_mul` shows the kernel function is multiplicative. |
| `chain_up_iff_irrational` | For `a : PowerSeries K` over any commutative ring, `SatisfiesUP (toep a) ↔ ¬ IsRationalSeries a`. |
| `moebius_up_iff_inf_upper_covers` | For a locally finite join-semilattice with `⊥` and `K` nontrivial, `PropertyM K P ↔ ∀ x, {z | x ⋖ z}.Infinite`. |
| `blown_mu` | `IncidenceAlgebra.mu K x y = muB c K (lev y - lev x)` for `x ≤ y`, i.e. `1` or `-(1 - c)^{n-1}`. |
| `blown_sahay_counterexample` | For `c ≥ 2` and `K` a field of characteristic `0`: `btype` is a surjective typing, `suppR` of `μ` is infinite, and `fR` witnesses `¬ PropertyR`. |
| `sahay_conjecture_false` | `¬ SahayConjecture K` for every field `K` of characteristic `0`. |
| `blown_propertyG_not_propertyM` | Every Möbius row of `Blown c` is infinite, but `¬ PropertyM K (Blown c)`. |

Not formalized: Theorem 3 of [`PROOF.md`](PROOF.md) (general binomial posets, which relies on Stanley's isomorphism $R \cong K[[t]]$) and the equivalence of property M with infinite Möbius rows (Sahay's Theorem 1.10; a short proof is in `PROOF.md`).

## Files

- [`PROOF.md`](PROOF.md): complete proofs.
- [`verify.py`](verify.py): `python -O -W error verify.py` prints `ALL CHECKS PASSED` in a few seconds. It checks the chain inverse pair and supports to length 120, four rational kernels, the Dirichlet inverse and multiplicativity on divisibility up to 4096, and for the blown-up chain with $c = 2, \dots, 5$ and 7 levels the Möbius closed form, the uniformity of the typing, the finite support of $\zeta * f$ and the failure of property M.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-28)

Sahay (arXiv:2603.01018) proves the Möbius case of Goh's conjecture on lattices (his Conjecture 1.9 / Theorem 1.10) and disproves the general-poset Möbius Conjecture 1.6 (Theorem 1.7). He does not treat general pairs $(\alpha, \beta)$, and his §6 speculation is left open. Ledger, Zenodo, arXiv keyword and GitHub searches found no other work on Goh's Conjecture 4.3 or on Sahay's speculation.
