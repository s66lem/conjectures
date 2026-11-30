# Irregular domination graphs of diameter at least 4

## Status

- **Problem.** Mays and Zhang conjecture that every connected graph of diameter 4 or more is an irregular domination graph. [C. Mays, P. Zhang, *Irregular domination trees and forests*, Discrete Math. Lett. 11 (2023) 31–37, Conjecture 4.1](https://doi.org/10.47443/dml.2022.119). The question was first posed in [C. Mays, P. Zhang, *Irregular domination graphs*, Contrib. Math. 6 (2022) 5–14, Problem 5.2](https://doi.org/10.47443/cm.2022.033).
- **Outcome.** **Proved.** A general sufficient condition also covers some graphs of diameter 3, which gives a partial answer to Contrib. Math. Problem 5.1. The condition holds for the prism $C_5\square K_2$. That prism is therefore an irregular domination graph, which contradicts Contrib. Math. 6, Proposition 4.1 and Corollary 4.1.
- **Preprint.** [Paper](paper.pdf) · [LaTeX source](paper.tex)

## Summary of proof

Pick $v_2,v_0$ with $d_H(v_2,v_0)\ge4$ and a neighbour $h$ of $v_2$. Add a hub $z$ adjacent to $h$ and to every non-neighbour of $h$. Also add a pendant path $h-y_1-\dots-y_{n-1}$. Label $h,v_0,v_2$ with $1,2,3$. Label the remaining vertices so that $i(u)=\ell(u)-d_G(u,h)$ is a bijection onto $\{0,\dots,n-1\}$. Then $y_j$ is dominated only by $i^{-1}(j)$, and $h$ is dominated only by $v_0$. Each vertex outside $N[h]$ is dominated by $v_2$ (at distance $3$) or by $v_0$ (at distance $2$ via $z$).

The diameter is used only through the following condition: every $x\in N_H[v_0]\setminus N_H(h)$ has $d_H(v_2,x)\ge3$. Any triple $h\sim v_2$, $v_0\notin N_H[h]$ that satisfies this condition is enough. [Complete proof](PROOF.md)

## Lean formalization

The module uses Lean 4.33.1 and Mathlib. It depends only on `propext`, `Classical.choice` and `Quot.sound`, and it does not use `native_decide`. The definitions follow the papers: `MinIrrDom` (distinct positive labels, domination, private vertices) and `IsIrrDomGraph` (`G.comap ι = H` for a finite connected `G`). [Lean source](../../lean/Conjectures/MaysZhangIrregularDomination.lean)

- `MaysZhangIrregularDomination.mays_zhang_conjecture_4_1`: `H.Connected → 4 ≤ diam H → IsIrrDomGraph H`.
- `MaysZhangIrregularDomination.mays_zhang_problem_5_2`: the same with hypothesis `∃ u v, 4 ≤ H.dist u v`.
- `MaysZhangIrregularDomination.irrDomGraph_of_triple`: the general triple condition.
- `MaysZhangIrregularDomination.prismC5K2_isIrrDomGraph`: the prism $C_5\square K_2$.
- Construction lemmas: `extGraph_connected`, `extGraph_comap`, `extGraph_dist_h`, `extGraph_dist_tail`, `extGraph_dist_v2_W`, `extGraph_dist_v0_W`, and the rank bijection `rank_injective`, `rank_surjective`.

## Computational verification

From the repository root, run `python -O -W error results/mays-zhang-irregular-domination/verify.py`. The standard-library script recomputes all distances by BFS and checks the definitions directly. It covers:

- all labelled connected graphs of diameter at least 4 on 5–6 vertices;
- paths, cycles, $Q_4$, $Q_5$, grids, prisms, and 1500 seeded random graphs on up to 18 vertices;
- every triple of the diameter-3 condition on up to 5 vertices and on $C_5\square K_2$;
- the absence of such a triple in $Q_3$;
- a corrupted labeling, which the checker must reject.

[Verifier](verify.py)
