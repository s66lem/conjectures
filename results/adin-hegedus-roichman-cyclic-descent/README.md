# Rotation-Invariant Cyclic Descent Images of Conjugacy Classes: Adin–Hegedüs–Roichman Conjecture 7.12

**Problem:** Conjecture 7.12 of R. M. Adin, P. Hegedüs, Y. Roichman, *Higher Lie characters and cyclic descent extension on conjugacy classes*, Algebraic Combinatorics **6**(6) (2023) 1557–1591, [doi:10.5802/alco.323](https://doi.org/10.5802/alco.323), [arXiv:1909.04460](https://arxiv.org/abs/1909.04460).

**Status:** **Proved.** Formalized in Lean 4 with standard axioms only.

## Problem

For $\pi \in S_n$, Cellini's cyclic descent set is $\mathrm{cDes}(\pi) = \{1 \le i \le n : \pi(i) > \pi(i+1)\}$ with $\pi(n+1) = \pi(1)$. Cyclic rotation acts on subsets of $[n]$ by $D \mapsto D + 1 \pmod n$.

> **Conjecture 7.12.** For $n > 1$, the image of Cellini's cyclic descent map on a conjugacy class $C$ is invariant under cyclic rotation if and only if $n \in \{3, 4\}$ and $C$ is the conjugacy class of $(n-1)$-cycles.

The paper proves the cases $C = (r^s)$ (Proposition 7.10) and $C = (k, 1^{n-k})$ (Proposition 7.11).

## Result

**Theorem.** For $n \ge 2$, $\{\mathrm{cDes}(\sigma) : \sigma \in C\}$ is closed under rotation iff $n = 3$ and $C$ is the class of transpositions, or $n = 4$ and $C$ is the class of 3-cycles. In both exceptional cases the image is the set of all 2-subsets of $[n]$.

Proof outline ([PROOF.md](PROOF.md), 0-indexed positions):

1. Every class with $\ell$ nontrivial cycles contains a permutation increasing on the positions $[0, \ell)$ and $[\ell, n)$. It is built by inserting points one at a time, adding the cycles from the longest to the shortest. Its cyclic descent set is $\{\ell - 1\}$ or $\{\ell - 1, n - 1\}$.
2. If the image contains a singleton, rotation closure reaches $\{n - 1\}$, which is the descent set of the identity only.
3. If $\mathrm{cDes}(\sigma) \subseteq \{d - 1, n - 2\}$, then $\sigma$ has at most $d$ nontrivial cycles. On a finite image, closure under $+1$ gives closure under $-1$, so $\{\ell - 1, n - 1\}$ forces $\{\ell - 2, n - 2\}$, which is impossible for $\ell \ge 2$.
4. For $\ell = 1$ the rotation $\{0, 1\}$ forces at most one fixed point, so $C$ is the class of $(n-1)$-cycles. For $n \ge 5$ the permutation $[n-2, 2, 0, 1, 3, \dots, n-3, n-1]$ has descent set $\{0, 1, n - 1\}$, and no cycle has descent set $\{0, n-2, n-1\}$.

## Lean 4

[`AdinHegedusRoichmanCyclicDescent.lean`](../../lean/Conjectures/AdinHegedusRoichmanCyclicDescent.lean), namespace `AdinHegedusRoichmanCyclicDescent`.

Positions are `Fin n`, 0-indexed: `i ∈ cdes σ ↔ σ (finRotate n i) < σ i`. `rot D` is `D.map (finRotate n)`, `cdesImage π` is `{cdes σ | IsConj π σ}`, and `RotClosed π` says `cdesImage π` is closed under `rot`.

| Theorem | Statement |
|---|---|
| `exists_grass` | every class contains `σ` increasing on `[0, ℓ)` and `[ℓ, n)`, `ℓ = card π.cycleType` |
| `eq_one_of_cdes` | no cyclic descent other than `n - 1` implies `σ = 1` |
| `card_cycleType_le` | `cdes σ ⊆ {d-1, n-2}`, `1 ≤ d ≤ n-2` implies `card σ.cycleType ≤ d` |
| `card_support_ge` | `0 ∈ cdes σ ⊆ {0, 1}` implies `n - 1 ≤ #σ.support` |
| `not_isCycle_of_cdes` | `cdes σ = {0, n-2, n-1}` implies `¬ σ.IsCycle` (`n ≥ 4`) |
| `cycleType_wit`, `mem_cdes_wit` | the witness `wit n` has cycle type `{n-1}` and `cdes = {0, 1, n-1}` (`n ≥ 5`) |
| `back_closed` | closure under `rot` gives closure under its inverse on a finite set |
| `closed3`, `closed4` | the two exceptional classes are closed (`decide`) |
| `adin_hegedus_roichman_conjecture_7_12` | `2 ≤ n → (RotClosed π ↔ (n = 3 ∧ π.IsSwap) ∨ (n = 4 ∧ π.IsThreeCycle))` |

## Verification

* [`verify.py`](verify.py) (`python -O -W error verify.py`, stdlib, under 5 s): the conjecture by brute force for $n \le 8$; the insertion construction for all 913 classes with $n \le 16$; the cycle bound for $n \le 9$; the three fibre lemmas for $n \le 8$; the witness for $5 \le n \le 13$.
* Lean: `lake env lean` with 0 errors, 0 warnings, 0 info; `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.

## Files

* [`PROOF.md`](PROOF.md): full proof.
* [`verify.py`](verify.py): independent finite checks.
* [`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf): write-up.
