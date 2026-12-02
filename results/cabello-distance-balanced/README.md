# Making graphs distance-balanced: parameterized and classical complexity

## Status

- **Problem:** S. Cabello, *Making Graphs Distance-Balanced*, in E. D. Demaine, M. T. Hajiaghayi, D. Marx, *09511 Open Problems – Parameterized complexity and approximation algorithms*, Dagstuhl Seminar Proceedings 09511 (2010), p. 6, [doi:10.4230/DagSemProc.09511.3](https://doi.org/10.4230/DagSemProc.09511.3): is adding the minimum number $k$ of edges to make a graph distance-balanced W[1]-hard parameterized by $k$, and what about edge removal? S. Cabello and P. Lukšič, *The complexity of obtaining a distance-balanced graph*, Electron. J. Combin. 18(1) (2011), #P49, Section 4, ask whether this problem (DBEA) is FPT in $k$ and whether the deletion versions are NP-hard.
- **Outcome:** Resolved for addition and deletion; editing (symmetric difference) remains open, as does the parameterized complexity of DBED.
  1. DBEA is W[2]-hard parameterized by $k$, even on regular graphs of diameter 3, and has no $f(k)n^{o(k)}$ algorithm unless ETH fails.
  2. Strong-DBEA and Strong-DBED are FPT: the search space has at most $(2k^2+1)^k$ edge sets.
  3. DBED and Strong-DBED are NP-complete on graphs of diameter 2.
- **Credit:** Lemma 2.1 and the diameter-2/diameter-3 results for DBEA are due to Cabello and Lukšič; W[2]-completeness of Dominating Set is due to Downey and Fellows, its ETH lower bound to Chen, Huang, Kanj and Xia. The reductions and Theorem 2 are new.
- **Lean 4 formalization:** [`lean/Conjectures/CabelloDistanceBalanced.lean`](../../lean/Conjectures/CabelloDistanceBalanced.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the definitions, the structural lemmas, Theorem 2, and the correctness of both reductions for every graph with the structure of the constructions. See Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

For a connected graph $G$, $\sigma(v)=\sum_u d(u,v)$ and $d_r(v)=|\{u : d(u,v)=r\}|$. $G$ is distance-balanced if $\sigma$ is constant and strongly distance-balanced if each $d_r$ is constant. DBEA / Strong-DBEA ask for at most $k$ added non-edges making $G$ (strongly) distance-balanced; DBED / Strong-DBED ask for at most $k$ deleted edges leaving a connected (strongly) distance-balanced graph.

**Theorem 1.** DBEA is W[2]-hard parameterized by $k$ on regular diameter-3 graphs; no $f(k)n^{o(k)}$ algorithm exists under ETH.

**Theorem 2.** Strong-DBEA and Strong-DBED are solvable in time $O((2k^2+1)^k\, n(n+m))$.

**Theorem 3.** DBED and Strong-DBED are NP-complete on graphs of diameter 2.

## Proof outline

1. **Identity.** For connected $G$: $\sigma(v)+\deg(v)=2(N-1)+\sum_u\max(d(u,v)-2,0)$. With diameter at most 2 this gives Lemma 2.1 (balanced $\iff$ strongly balanced $\iff$ regular).
2. **Theorem 2.** If $|V|>2k$, some vertex is untouched by $F$, so $G\pm F$ is regular of degree $\Delta(G)$ (addition) or $\delta(G)$ (deletion). $F$ lives on the at most $2k$ deficient (surplus) vertices, giving at most $(2k^2+1)^k$ candidates.
3. **Theorem 1.** From Dominating Set $(G_0,k)$ build a $D$-regular diameter-3 graph $H$ in which the only distance-3 pairs are $\{z,S'\cup U\}$ and $\{z'_i,S_i\}$, with a co-matching between selectors $S_i$ and shadows $S'_i$. A dominating set gives the $2k$ edges $zs_{i,a_i}$, $z'_is'_{i,a_i}$. Conversely, balance forces $n_3^{H+F}(v)=\deg_F(v)$ at every vertex; untouched shadows and empty selector slots force one edge from $z$ into each $S_i$ and one from each $z'_i$ into $S'_i$, which exhausts the budget, and the universe vertices then read off a dominating set.
4. **Theorem 3.** From cubic Dominating Set $(G,k)$ build a diameter-2 graph with $\deg z=D+n-k$, $\deg w_0=D+k$, $\deg v=D+1$ on $V$, $D$ elsewhere, and at least $n+1$ common neighbours on every non-adjacent pair. Deleting $w_0u$ ($u\in U$) and $zx$ ($x\notin U$) yields a $D$-regular diameter-2 graph. Conversely, balance forces $\deg_H(v)=D+\mathrm{ex}(v)+\deg_F(v)$, hence $n-k$ edges at $z$ and $k$ at $w_0$ cover all of $F$, and each $x$ cut from $z$ is reached through a $G$-neighbour kept at $z$.

## Scope

Formalized in Lean (namespace `CabelloDistanceBalanced`):

| Declaration | Statement |
|---|---|
| `transmission`, `IsDistanceBalanced`, `layer`, `IsStronglyDistanceBalanced` | Transmission, distance layers, (strongly) distance-balanced graphs (connected). |
| `DBEA`, `StrongDBEA`, `DBED`, `StrongDBED`, `IsDominatingSet`, `HasDominatingSetOfSize` | The four problems and Dominating Set. |
| `excess`, `commonNbrs`, `touched` | $\sum_u (d(v,u)-2)_+$, common neighbours, vertices incident to $F$. |
| `dist_le_two_of_adj_adj`, `exists_adj_adj_of_dist_eq_two`, `three_le_dist`, `dist_anti_of_le`, `dist_le_two_of_close`, `connected_of_close`, `adj_disjoint`, `disjoint_of_adj` | Distance and disjointness facts. |
| `degree_eq_card_filter`, `degree_eq_sum`, `degree_zero_of_untouched`, `untouched_of_degree_zero`, `degree_sup_of_disjoint`, `degree_sdiff_add` | Degrees under adding / deleting edge sets. |
| `sum_ite_ne_eq`, `transmission_add_degree`, `excess_eq_zero_iff`, `excess_eq_card_of_le_three` | $\sigma(v)+\deg(v)=2(N-1)+\mathrm{excess}(v)$; excess $=n_3$ at diameter 3. |
| `card_touched_le`, `exists_untouched`, `exists_common_avoiding` | At most $2\lvert F\rvert$ touched vertices; more than $\lvert F\rvert$ common neighbours survive deleting $F$. |
| `card_filter_eq_of_iff`, `card_filter_eq_of_iff_univ`, `card_filter_eq_one_of_iff`, `card_filter_eq_zero_of_iff` | Counting helpers. |
| `dist_lt_card`, `transmission_eq_sum_layer`, `isDistanceBalanced_of_strong`, `layer_one`, `regular_of_strong`, `strongDBEA_imp_DBEA`, `strongDBED_imp_DBED` | Strongly balanced $\Rightarrow$ balanced and regular. |
| `layer_zero`, `layer_eq_zero_of_diam`, `sum_layer_of_diam`, `transmission_add_degree_of_diam`, `diam_two_isDistanceBalanced_iff`, `diam_two_isStronglyDistanceBalanced_iff`, `diam_two_isDistanceBalanced_iff_strong` | Cabello–Lukšič Lemma 2.1. |
| `add_degree_lock`, `del_degree_lock`, `add_sum_deficit`, `del_sum_surplus`, `not_strongDBEA_of_regular` | Theorem 2 degree locking for $\lvert V\rvert>2k$; regular non-strongly-balanced graphs are NO-instances of Strong-DBEA. |
| `lockBase`, `addPairs`, `addCandidates`, `delBase`, `delPairs`, `delCandidates`, `strongDBEA_iff_candidates`, `strongDBED_iff_candidates` | Theorem 2: each problem is equivalent to a search over an explicit candidate family. |
| `card_powerset_filter_le`, `card_offDiag_sym2_le`, `choose_two_le`, `card_addCandidates_le`, `card_delCandidates_le` | Theorem 2: each family has at most $(2k^2+1)^k$ members. |
| `Act`, `hub`, `shub`, `sel`, `shd`, `elt`, `shub_inj`, `sel_inj`, `shd_inj`, `vertex_cases`, `FarRel` | Vertices of the Theorem 1 gadget and its distance-3 pairs (Lemma 4). |
| `AddFrame`, `addFrame_aux_le_two` | Theorem 1 graph hypotheses: $D$-regular, diameter 3 with exactly the Lemma 4 far pairs, hubs adjacent only to auxiliary vertices, co-matching, domination incidences, $n>m+4k$, $\lvert\mathrm{Aux}\rvert>4k$. |
| `addSol`, `FarSol`, `addSol_adj`, `addSol_hub`, `addSol_shub`, `addSol_sel`, `addSol_shd`, `addSol_elt`, `addSol_aux`, `farSol_symm`, `farSol_hub`, `farSol_shub`, `farSol_sel`, `farSol_shd`, `farSol_elt`, `farSol_aux`, `addSol_disjoint`, `addSol_card`, `addFrame_far_iff` | The $2k$ solution edges and the exact distance-3 pairs of $H+F$. |
| `addFrame_sound`, `addFrame_complete`, `dbea_reduction_correct` | Lemma 5: dominating set of size $\le k$ $\iff$ DBEA$(H,2k)$. |
| `addFrame_not_strong`, `addFrame_not_strongDBEA` | The same $H$ is a NO-instance of Strong-DBEA$(H,2k)$. |
| `DAct`, `zv`, `wv`, `iv`, `iv_inj`, `iv_injective`, `dvertex_cases` | Vertices of the Theorem 3 gadget. |
| `DelFrame` | Theorem 3 graph hypotheses (Lemma 6): degrees, $z,w_0$ complete to $V$, $zw_0\notin E$, common neighbours of $z$ and $V$ lie in $V$, at least $n+1$ common neighbours, $k\le n$, $\lvert\mathrm{Aux}\rvert>2n$. |
| `delSol`, `delSol_adj`, `delSol_w`, `delSol_iv`, `delSol_aux`, `delSol_z` | The $n$ deleted edges. |
| `delFrame_sound`, `delFrame_complete`, `dbed_reduction_correct` | Lemma 7: dominating set of size $\le k$ $\iff$ Strong-DBED$(H,n)$ $\iff$ DBED$(H,n)$. |

Proved in `paper.tex` and checked by `verify.py` only: the padding Lemmas 1–2 and the existence of graphs satisfying `AddFrame` and `DelFrame` (Lemmas 3, 4, 6), the running-time bounds, and the transfer of W[2]-hardness, the ETH lower bound and NP-hardness along the reductions. Hence W[2]-hardness, the ETH bound and NP-completeness themselves are not Lean theorems.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` builds $H(G_0,k)$ for four Dominating Set instances and $H_{\rm del}(G,k)$ for $K_{3,3}$, the prism, the cube ($k=2,3$) and the Petersen graph; checks every `AddFrame` / `DelFrame` field, the solution sets and the rejection of mismatched / non-dominating sets; compares both FPT procedures and the Lean candidate families with exhaustive search (240 instances, family size $\le(2k^2+1)^k$); checks the transmission identity and Lemma 2.1 on 400 random graphs.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
