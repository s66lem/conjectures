# Morphisms from a finite relation to its dual: Question 5.1 of Barton–Coskey–Ellis

R. Barton, S. Coskey, P. Ellis, *Tukey morphisms between finite relations*,
Art Discrete Appl. Math. **9** (2026) #P3.08,
doi:[10.26493/2590-9770.1621.bf9](https://doi.org/10.26493/2590-9770.1621.bf9)
([arXiv:2302.02772](https://arxiv.org/abs/2302.02772)), Section 5:

> **Question 5.1.** If $\delta(A)\ge\delta(A^\perp)$, then is it necessarily the case that
> $A\to A^\perp$?

A morphism $A\to B$ is a pair $\varphi^-:B^-\to A^-$, $\varphi^+:A^+\to B^+$ with
$\varphi^-(b)\,A\,a\Rightarrow b\,B\,\varphi^+(a)$. $\delta(A)$ is the least size of a set
$Y\subseteq A^+$ such that every $x\in A^-$ has some $y\in Y$ with $x\,A\,y$. The dual is
$A^\perp=(A^+,A^-,\neg\check A)$, where $c\,A^\perp\,r$ iff not $r\,A\,c$.

**Answer: no.** The implication holds exactly when $\delta(A^\perp)\le2$:

- If $\delta(A^\perp)\le2$, then $A\to A^\perp$, whatever $\delta(A)$ is.
- The co-Fano relation (lines versus points of $PG(2,2)$, a line related to the points off it)
  has $\delta=\delta^\perp=3$ and no morphism to its dual. It has order 7.
- For every $k\ge3$, let $m=(k-1)^2+1$, let the rows be the $(k-1)$-subsets $Z\subseteq[m]$, the
  columns $[m]$, and $Z\,A\,c$ iff $c\notin Z$. Then $\delta(A)=\delta(A^\perp)=k$ and there is no
  morphism $A\to A^\perp$.

The obstruction is a counting lemma: if every row is related to more than half of $A^+$, then
$A\not\to A^\perp$. The proof is in [`PROOF.md`](PROOF.md) and the [preprint](paper.pdf).

The paper classifies relations of order at most 5 and the order-6 relations with
$\delta=\delta^\perp=3$. An exhaustive search over order at most 6 (not part of this package) found
no counterexample, so 7 appears to be the least order; this minimality claim is not formalized.

Related: [`barton-coskey-tukey-order`](../barton-coskey-tukey-order/README.md) answers
Questions 6.2 and 6.3 of the same paper. The two packages are independent, and the Lean files
share no definitions.

## Lean theorems

All results are in
[`BartonCoskeyTukeyDual.lean`](../../lean/Conjectures/BartonCoskeyTukeyDual.lean). They depend
only on `propext`, `Classical.choice` and `Quot.sound`, and no proof uses `native_decide`.
`FinRel` is a relation between two finite types. `TukeyMorphism`, `HasTukeyMorphism`, `dual`,
`IsDominating` and `domNum` (an `sInf` over `ℕ`) follow §1 of the paper. Every relation whose
`domNum` is computed below is shown to have a dominating set.

| Theorem | Statement |
|---|---|
| `no_morphism_to_dual_of_row_majority` | if `A⁻` is nonempty and every row is related to more than half of `A⁺`, then `¬ HasTukeyMorphism A (dual A)` |
| `morphism_to_dual_of_dual_domNum_le_two` | if `dual A` has a dominating set and `domNum (dual A) ≤ 2`, then `HasTukeyMorphism A (dual A)` |
| `coFano_domNum`, `coFano_dual_domNum` | the co-Fano relation on `Fin 7 × Fin 7` has $\delta=\delta^\perp=3$ |
| `coFano_no_morphism_to_dual` | no morphism `coFano → dual coFano` |
| `barton_coskey_ellis_question_5_1_false` | some `A` has dominating sets on both sides, `domNum (dual A) ≤ domNum A` and no morphism `A → A⊥` |
| `familyA_domNum`, `familyA_dual_domNum` | for $k\ge3$, `familyA k` has $\delta=\delta^\perp=k$ |
| `familyA_no_morphism_to_dual` | for $k\ge3$, no morphism `familyA k → dual (familyA k)` |
| `barton_coskey_ellis_question_5_1_threshold` | both statements above: failure at every $k\ge3$ and the implication when $\delta(A^\perp)\le2$ |

The general statements about `subsetRel n j` ($j$-subsets of `Fin n`) are `subsetRel_domNum`,
`subsetRel_dual_domNum` and `subsetRel_no_morphism_to_dual`. The Fano checks use `decide`.

## Verification

- **Lean 4** (v4.33.1, Mathlib): builds with zero errors, warnings or messages.
- **Python.** `python -O -W error verify.py` uses only the standard library and runs in under
  1 s. It checks co-Fano and $A_3$ by exact morphism search, $\delta$ and $\delta^\perp$ for $A_3$
  and $A_4$, the counting lemma against exact search on 1500 random relations, and the
  $\delta(A^\perp)\le2$ construction on random relations. It also checks a $6\times7$
  counterexample that the counting lemma does not cover.

Zenodo DOI pending.
