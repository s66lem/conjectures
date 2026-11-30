# Super edge-magic deficiency of 2C₄ ∪ Cₙ for n ≡ 0, 4 (mod 16)

**Source.** A. A. G. Ngurah, R. Simanjuntak, E. T. Baskoro, *On (super) edge-magic deficiency of some
classes of graphs*, Electron. J. Graph Theory Appl. 13(1) (2025) 43–56, doi:10.5614/ejgta.2025.13.1.4,
§3, p. 50.

> **Open Problem 1.** Determine the exact value of μ_s(2C₄ ∪ Cₙ) when n ≡ 0, 4 (mod 16). Further, for
> l ≡ 2 (mod 4) and m ≡ 1 (mod 2), find the upper bound of the μ_s(lC₄(2r+1) ∪ mCₙ(2r+1)) when
> n ≡ 0 (mod 4).

The paper's Theorem 3.3 gives μ_s(2C₄ ∪ Cₙ) ≤ 2 for 4 < n ≡ 0, 4 (mod 16).

## Result

**Theorem.** μ_s(2C₄ ∪ Cₙ) = 1 for every n ≡ 0, 4 (mod 16) with n > 4.

With Theorem 3.3 this determines μ_s(2C₄ ∪ Cₙ) for all n ≥ 4: 0 for odd n, 1 for n ≡ 0 (mod 4), and +∞ for
n ≡ 2 (mod 4).

**Scope.** This settles the first sentence of Open Problem 1. The second sentence, an upper bound for
μ_s(lC₄(2r+1) ∪ mCₙ(2r+1)), remains open and is not addressed here.

Proof summary: a 2-regular SEMT graph has odd order, so 2C₄ ∪ Cₙ (order n + 8) is not SEMT for even n.
For the upper bound, a row/column grid labeling reduces SEMT of 2C₄ ∪ Cₙ ∪ K₁ to two covering conditions on a
sequence γ of length n/2; two explicit families of γ cover n = 16R + 32 and n = 16R + 36, and n = 16, 20 are
explicit. Full proof: [PROOF.md](PROOF.md). Paper: [paper.pdf](paper.pdf).

## Lean 4

File: [`lean/Conjectures/NgurahSuperEdgeMagicDeficiency.lean`](../../lean/Conjectures/NgurahSuperEdgeMagicDeficiency.lean)
(namespace `NgurahSuperEdgeMagicDeficiency`). Standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`); the finite cases use `decide +kernel`.

| Statement | Lean |
|---|---|
| Definitions (paper §1) | `IsSEMT`, `addIsolated`, `semd`, `twoC4UnionCn` |
| Lemma 1.1 | `isSEMT_iff` |
| 2-regular SEMT graphs have odd order | `two_regular_semt_odd_card` |
| 2C₄ ∪ Cₙ not SEMT (even n ≥ 4) | `twoC4UnionCn_not_semt_even` |
| Grid reduction | `grid_semt_of_valid` |
| Families n = 16R + 32, 16R + 36 | `familyZ_semt`, `familyF_semt` |
| n = 16, n = 20 | `semt_16`, `semt_20` |
| 2C₄ ∪ Cₙ ∪ K₁ SEMT | `twoC4UnionCn_plus_K1_semt` |
| Main theorem | `ngurah_open_problem_1 : semd (twoC4UnionCn n) = 1` |

`IsSEMT` uses labels {0, …, p + q − 1}, which differs from the paper's {1, …, p + q} by a shift of 1.
`semd` takes values in `WithTop ℕ`.

## Verification

`python -O -W error verify.py` (stdlib only, about 1.5 s) checks the parity lemma by brute force on small
2-regular graphs, and checks Lemma 1.1 on 2C₄ ∪ Cₙ ∪ K₁ for n = 16, 20 and every family member up to
n = 4000. It prints `ALL CHECKS PASSED`.
