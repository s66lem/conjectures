# NP-completeness of Type-A (Odd-Majority) and Type-B (Odd-Even) vertex orderings

## Status

- **Problem.** Zsolt Tuza's Problems 7.1 and 7.2 in *Open problems of the 32nd Workshop on Cycles and Colourings* ([arXiv:2411.10046v1, §7](https://arxiv.org/abs/2411.10046v1), `ARXM-30134`), originally raised in Y. Caro and Z. Tuza, *Monochromatic graph decompositions inspired by anti-Ramsey theory and the odd-coloring problem* ([arXiv:2408.04257, §6.2](https://arxiv.org/abs/2408.04257)) as `Odd-Majority Orientation (OMO)` and `Odd-Even Ordering (OEO)`:
  - **Problem 7.1:** Can it be decided in polynomial time whether a graph $G$ admits a Type-A order, or a Type-B order?
  - **Problem 7.2:** If a Type-A or Type-B order exists, can it be found in polynomial time?
- **Outcome.** Both problems are resolved negatively under standard complexity assumptions:
  - Both `TYPE-A ORDER` (OMO) and `TYPE-B ORDER` (OEO) are **$\mathsf{NP}$-complete**; thus neither decision problem is in $\mathsf{P}$ unless $\mathsf{P} = \mathsf{NP}$.
  - Neither a Type-A order nor a Type-B order can be constructed in deterministic polynomial time (even when promised to exist) unless $\mathsf{P} = \mathsf{NP}$ (nor in randomized polynomial time unless $\mathsf{NP} = \mathsf{RP}$).
  - **Sharpenings:** `TYPE-A ORDER` remains $\mathsf{NP}$-complete on **planar bipartite graphs of maximum degree $\Delta \le 5$** (contrasting with `TYPE-B ORDER`, which exists and is linear-time constructible on every bipartite graph), and `TYPE-B ORDER` remains $\mathsf{NP}$-complete on **planar graphs of maximum degree $\Delta \le 6$**. Under the Exponential Time Hypothesis (ETH), neither admits a $2^{o(|V|)}$ algorithm on bounded-degree (bipartite/general) graphs or a $2^{o(\sqrt{|V|})}$ algorithm on planar graphs of the same maximum degrees.
- **Preprint.** [Paper](paper.pdf) · [LaTeX source](paper.tex)

## Summary of proof

A Type-A order is characterized by **backward odd-peeling** (iteratively deleting vertices of degree $0$ or odd), and a Type-B order by the existence of an **independent set $B \subseteq V_{\mathrm{even}}(G)$** such that $G - B$ admits a Type-A order. Introducing *Tagged Type-A orders* (requiring odd backward degree on a specified subset $R \subseteq V$), three pendant gadgets realize the tag set $R$:
- **Pendant-$K_3$** and **Pendant-$C_4$** (preserving bipartiteness and planarity) force every $v \in R$ to have odd backward degree in $H$;
- **Pendant-$K_4$** additionally forces $B = \emptyset$ whenever every untagged vertex has odd degree in $H$, locking Type-B and Type-A orderability together.

From an arbitrary nonempty-clause CNF formula $\Phi$ (and after Tovey's cycle-of-implications splitting into `(2,1)-CNF` for linear size, planarity, and bounded degree), build $(H(\Phi), R)$ with untagged literal-occurrence vertices $u_{j,k}$, tagged clause paths $W_j$ (subdivided to length $2s_j-1$ for bipartiteness), and tagged 2-bridges between every complementary literal pair. Each 2-bridge lies strictly between its two endpoints, adding $+2$ to the later endpoint and forbidding complementary literals from both preceding their clause neighbors, while each clause path forces at least one literal occurrence to precede its clause neighbor. Composing with Pendant-$C_4$ yields the bipartite $\Delta \le 5$ Type-A reduction, and composing with Pendant-$K_4$ yields the simultaneous $\Delta \le 6$ Type-A/Type-B reduction. [Complete proof](PROOF.md)

## Lean formalization

The standalone module [CaroTuzaOddOrderingComplexity.lean](../../lean/Conjectures/CaroTuzaOddOrderingComplexity.lean) (Lean 4.33.1 and Mathlib, namespace `CaroTuzaOddOrderingComplexity`) formally verifies the complete graph-theoretic reduction, characterizations, Tovey reduction, size/degree bounds, and bipartite dichotomy with standard axioms only (`[propext, Classical.choice, Quot.sound]`):

- **Verbatim definitions:** `dMinus`, `dPlus`, `IsTypeAOrder`, `HasTypeAOrder`, `IsTypeBOrder`, `HasTypeBOrder`, `IsTaggedTypeAOrder`, `HasTaggedTypeAOrder`, `IsBipartite`.
- **Structural characterizations & bipartite Type-B:** `hasTypeAOrder_iff_oddPeeling` (Lemma 1), `hasTypeBOrder_iff_indepEvenSink` (Lemma 2), `IsBipartite.hasTypeBOrder` (Caro–Tuza Theorem 3.7(i)).
- **Gadget tagging lemmas (Lemma 3):** `hasTypeAOrder_pendantK3_iff`, `hasTypeAOrder_pendantC4_iff`, `isBipartite_pendantC4Graph`, `hasTypeAOrder_pendantK4_iff`, `isTypeBOrder_pendantK4_imp_isTypeAOrder`, `hasTypeBOrder_pendantK4_iff`.
- **Exact CNF reductions & size bounds:** `satisfiable_iff_hasTypeAOrder_and_hasTypeBOrder`, `satisfiable_iff_hasTypeAOrder_bip`, `card_GTypeBVert_poly`, `card_GBipTypeAVert_poly`, `card_GTypeBVert_linear`, `card_GBipTypeAVert_linear`.
- **Tovey `(2,1)-CNF` reduction & end-to-end bounded-degree theorems:** `toveySplit`, `satisfiable_toveySplit_iff`, `is21CNF_toveySplit`, `totalLiterals_toveySplit_le`, `degree_GBipTypeAGraph_le_five`, `degree_GTypeBGraph_le_six`, `end_to_end_3SAT_to_bipTypeA`, `end_to_end_3SAT_to_typeB`.
- **Bipartite dichotomy witness:** `dichotomyGraph_card` (`18` vertices), `dichotomyGraph_isBipartite`, `dichotomyGraph_hasTypeBOrder`, `dichotomyGraph_not_hasTypeAOrder`.

**Scope of formalization vs. cited complexity theorems.** The entire graph-theoretic reduction, gadget equivalences, Tovey `(2,1)`-SAT splitting, bipartiteness, degree bounds ($\Delta \le 5$ / $\Delta \le 6$), polynomial/linear vertex bounds, and the 18-vertex bipartite dichotomy witness are formally proved in Lean 4. Standard complexity-theoretic theorems used to deduce $\mathsf{NP}$-completeness, search hardness, planar embedding preservation, and ETH lower bounds (Cook–Levin for `3-SAT`, Lichtenstein 1982 and Dahlhaus–Johnson–Papadimitriou–Seymour–Yannakakis 1994 for `PLANAR 3-SAT`, and the Impagliazzo–Paturi–Zane 2001 Sparsification Lemma for ETH) are cited in prose in `PROOF.md` and `paper.tex`.

## Computational verification

From the repository root, run `python -O -W error results/caro-tuza-odd-ordering-complexity/verify.py`. The standard-library verifier checks:
1. Exhaustive equivalence of Tuza's verbatim definitions with Lemmas 1 and 2 on all $2^{10} = 1024$ labeled 5-vertex graphs and 200 random 6-vertex graphs.
2. Exhaustive permutation checks of the Pendant-$K_3$, Pendant-$C_4$, Pendant-$K_4$, and 2-Bridge lemmas.
3. Exact bitmask DP equivalence across 10 SAT and UNSAT CNF formulas (including tautological and repeated-literal clauses).
4. Constructive 4-layer ordering synthesis, reverse assignment extraction, Tovey `(2,1)`-SAT equisatisfiability, bipartiteness, and degree bounds ($\Delta \le 5$, $\Delta \le 6$) across 120 random `3-SAT` formulas.
5. Small obstructions ($K_3, C_4, K_4, K_5, K_5 - e, K_3\text{---}K_3$) and the explicit 18-vertex bipartite dichotomy witness. [Verifier](verify.py)
