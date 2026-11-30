# Ascending Ramsey indexes of 2-galaxies

## Status

- **Problem.** Chatterjee and Zhang conjecture the ascending Ramsey index $AR(H)$ of every 2-galaxy $H=S_x+S_y$ of size $m$ with $\binom{k+1}{2}\le m<\binom{k+2}{2}$, $k\ge4$.
  - R. Chatterjee, P. Zhang, *On Ramsey indexes of graphs*, J. Combin. Math. Combin. Comput. 129 (2026) 3–16, Conjecture 4.1. [doi:10.61091/jcmcc129-01](https://doi.org/10.61091/jcmcc129-01)
  - R. Chatterjee, P. Zhang, *Ramsey chains in galaxies*, Electron. J. Math. 10 (2025) 1–10, Conjectures 4.1 and 4.2 and Question 4.1. [doi:10.47443/ejm.2025.038](https://doi.org/10.47443/ejm.2025.038)
- **Outcome.** **Resolved for all $1\le x\le y$.** With $T_k=k(k+1)/2$ and $m=x+y$, $T_k\le m<T_{k+1}$, $k\ge4$: $AR(S_x+S_y)=k-1$ if $m=T_k$ and $x\le k-2$, and $AR(S_x+S_y)=k$ otherwise. This proves JCMCC Conjecture 4.1 and EJM Conjectures 4.1 and 4.2. For $k\ge8$ and $m\in\{T_k,T_k+1\}$ the colourings that admit a star Ramsey chain of length $k$ are characterized exactly (EJM Question 4.1).
- **Preprint.** [Paper](paper.pdf) · [LaTeX source](paper.tex)

## Summary of proof

A colouring of $S_x+S_y$ is determined, up to the relevant isomorphisms, by its four colour-class sizes at the two centres. A Ramsey chain is a sequence of levels $S_{p_i}+S_{q_i}$ with $p_i+q_i=i$, sorted containment between consecutive levels, and loads within capacities. For $k\ge8$, a packing lemma for $\{1,\dots,k\}$ into four bins (bases $k=8,9,10$ checked exhaustively, then induction) gives star chains outside a few small exceptional patterns. Each exceptional pattern has an explicit chain built from tails $S_{i-1}+S_1$ and subset sums of $\{2,\dots,n\}$ or $\{3,\dots,n\}$. The cases $k\le7$ and two residual families at $k=8,9$ are exhaustive checks. The bound $k-1$ comes from the colouring whose red edges form $2S_1$. [Complete proof](PROOF.md)

## Lean formalization

Lean 4.33.1 with Mathlib. The proof uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `native_decide`; finite tables are checked by `decide +kernel`. `twoGalaxy x y` is `completeBipartiteGraph Unit (Fin x) ⊕g completeBipartiteGraph Unit (Fin y)`. A Ramsey chain (`IsRamseyChain`) is a family of `Subgraph`s that are monochromatic, have `edgeSet.ncard = i`, are pairwise edge-disjoint, and satisfy `(H i).coe.IsContained (H (i+1)).coe`. `ascendingRamseyIndex` is the `sInf` over colourings of the `sSup` of chain lengths. [Lean source](../../lean/Conjectures/ChatterjeeZhangGalaxyRamseyIndex.lean)

- `chatterjee_zhang_twoGalaxy_ramsey_index`: the main theorem.
- `jcmcc_conjecture_4_1`, `ejm_conjecture_4_1`, `ejm_conjecture_4_2`: the three conjectures as stated.
- `ejm_question_4_1_packing`: the star-chain characterization for $k\ge8$, $m\in\{T_k,T_k+1\}$.
- `hasRamseyChain_twoGalaxy_iff`: genuine Ramsey chains are exactly capacity-model chains. `capacities_surj` shows that every capacity vector with $a\le x$, $c\le y$ occurs.
- `ascendingRamseyIndex_le_k`, `ascendingRamseyIndex_le_k_sub_one`: the upper bounds.
- `lemmaP`, `lemmaP0`, `SS_two`, `SS_three`: the packing and gap lemmas.

## Computational verification

From the repository root, run `python -O -W error results/chatterjee-zhang-galaxy-ramsey-index/verify.py`. The standard-library script performs an exhaustive chain DP for $k=4,\dots,7$ and checks the bases of Lemmas P and P0 for $k=8,9,10$. It also checks the gap lemmas, every explicit construction for $k=8,\dots,24$, the residual cases at $k=8,9$, and the star-chain characterization for $k=8,9,10$. [Verifier](verify.py)
