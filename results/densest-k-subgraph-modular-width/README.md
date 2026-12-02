# Densest k-Subgraph is W[1]-hard parameterized by modular-width

## Status

- **Problem:** *Open Problems in (Hyper)Graph Decomposition*, Dagstuhl Seminar 23331, [arXiv:2310.11812](https://arxiv.org/abs/2310.11812), Section 6.3 (FPT in Decomposition), first open question: is Densest $k$-Subgraph FPT parameterized by modular-width?
- **Outcome:** No, unless FPT = W[1]. A polynomial-time reduction maps a $d$-regular Partitioned Subgraph Isomorphism (PSI) instance with pattern on $q$ vertices to an equivalent Densest $k$-Subgraph instance whose graph is one substitution of $(d+2)q+4$ threshold graphs into a quotient graph, so its modular-width is at most $(d+2)q+4$. With $F=K_q$ this is a parameterized reduction from Multicolored Clique; with cubic $F$ and Marx's lower bound it excludes $f(\mathrm{mw})\,|V|^{o(\mathrm{mw}/\log \mathrm{mw})}$ algorithms under ETH. The same holds for Sparsest $k$-Subgraph.
- **Prior work:** J. Gajarský, M. Lampis, S. Ordyniak, *Parameterized algorithms for modular-width*, IPEC 2013 (modular-width); D. Marx, *Can you beat treewidth?*, Theory of Computing 6 (2010) (ETH lower bound for PSI); K. Pietrzak (2003) and Fellows–Hermelin–Rosamond–Vialette (2009) (Multicolored Clique is W[1]-complete).
- **Lean 4 formalization:** [`lean/Conjectures/DensestKSubgraphModularWidth.lean`](../../lean/Conjectures/DensestKSubgraphModularWidth.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). The graph model, the construction, its equivalence with PSI and the width bound are formalized; complexity-class statements are not. See Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $F$ be a $d$-regular graph on $[q]$ ($d\ge1$) and $G_{\mathrm{in}}$ a graph on $[q]\times[n]$. From $(F,G_{\mathrm{in}})$ one computes $(G,k,T^*)$ such that

1. some $\varphi:[q]\to[n]$ has $(i,\varphi(i))(j,\varphi(j))\in E(G_{\mathrm{in}})$ for every $ij\in E(F)$ iff some set of at most $k$ vertices of $G$ induces at least $T^*$ edges;
2. $G$ is produced by one substitution node of width $(d+2)q+4$ over threshold graphs, which use only introduce, union and join.

## Proof outline

1. Encode host vertices by the even Sidon set $a(t)=2(2pt+(t^2\bmod p))$, $p$ the least prime above $2qn$.
2. Threshold graphs with non-increasing slopes have an explicit densest-$s$ function; chord-interpolated slopes make the residual $2f_T(s)+\kappa s^2-2Bs$ peak exactly at the allowed offsets.
3. The quotient graph has modules $X_i,U_i,Y_e,Z_e$ and four clique modules; a large anchor clique forces every maximizer to contain all clique modules.
4. With the cliques full, twice the edge count equals $2T^*$ minus three families of squares and non-negative residual defects; zero defect gives offsets in the allowed sets and the squares give $a(v_i)+a(v_j)=a(u)+a(w)$ for a host edge $uw$, so the Sidon property recovers a PSI solution.

## Scope

Formalized in Lean (namespace `DensestKSubgraphModularWidth`):

| Declaration | Statement |
|---|---|
| `pairCount`, `pairCount_mono`, `pairCount_insert`, `pairCount_map` | Ordered adjacent pairs inside a set; monotonicity; effect of inserting a vertex; transport along an embedding. |
| `edgeCount`, `two_mul_card_edges_inside`, `two_mul_edgeCount`, `edgeCount_mono` | $\lvert E(G[S])\rvert$ and $2\lvert E(G[S])\rvert$ = ordered adjacent pairs; monotonicity. |
| `DkS`, `dks_iff_exists_card_eq` | Decision version of Densest $k$-Subgraph; Lemma 1 (at most $k$ vs exactly $k$ vertices). |
| `glue`, `substGraph`, `substGraph_adj_same`, `substGraph_adj_ne` | Operations O2/O3 (union, join) and O4 (substitution) with their adjacency. |
| `ModTree`, `ModTree.Vert`, `ModTree.graph`, `ModTree.width`, `ModTree.IsCograph`, `ModTree.width_eq_zero_of_isCograph` | Parse trees over O1–O4, their graphs and width; trees without substitution have width 0. |
| `HasModularWidthAtMost`, `IsCographRealizable`, `hasModularWidthAtMost_of_isCographRealizable` | Modular-width at most $w$; production by O1–O3 up to isomorphism. |
| `glueCongr`, `peel`, `induce_singleton_iso`, `isCographRealizable_induce` | A vertex adjacent to all or none of the others splits an induced subgraph as a join or union; graphs with this property on every vertex set are produced by O1–O3. |
| `thrAdj`, `thresholdGraph`, `threshold_peel_vertex`, `threshold_isCographRealizable`, `threshold_modularWidth_le_two` | Threshold graph $T(L;d)$; Lemma 3: it is produced by O1–O3, so its modular-width is at most 2. |
| `thrVal`, `thrVal_eq`, `thrVal_add` | Twice the densest-$s$ value: $s(s-1)$ for $s\le L$, $L(L-1)+2\sum_{t<s-L}d_t$ otherwise. |
| `pairCount_thrAdj`, `sum_le_sum_range_card`, `phi_le_thrVal`, `pairCount_thrAdj_le`, `pairCount_thrAdj_range` | Edge count of a vertex set of $T(L;d)$; the exchange bound; equality on prefixes. |
| `prefixFin`, `prefixFin_map`, `card_prefixFin`, `pairCount_thresholdGraph`, `pairCount_threshold_le`, `pairCount_threshold_prefix`, `threshold_dks_exact` | Lemma 4 on the graph: every $s$-set has at most $f_T(s)$ edges and the prefix of length $s$ attains it. |
| `part`, `sigma_part`, `card_eq_sum_part`, `blowupVal`, `pairCount_substGraph_sigma`, `pairCount_substGraph_le`, `pairCount_substGraph_prefix` | Edge count of a substitution: module terms plus $\sum_{pp'\in E(H)}s_ps_{p'}$, with equality on prefix sets. |
| `substCongrRight`, `substReindex`, `substGraph_hasModularWidthAtMost` | One substitution of cographs into a quotient on $\iota$ has modular-width at most $\lvert\iota\rvert$. |
| `sidonCode`, `sidonCode_even`, `sidonCode_bounds`, `sidonCode_sidon` | Lemma 2: the code is even, lies in $[2,4p^2]$, and is a Sidon set for $t<p$, $p$ an odd prime. |
| `lastOr`, `chordTail`, `chordSlope`, `half_cast`, `chordTail_le`, `chordSlope_le`, `chordTail_le_head`, `chordTail_antitone`, `chordSlope_antitone` | Chord-interpolation slopes of Lemma 5; they are non-increasing and at most $\kappa N+3$. |
| `tailE`, `tailE_spec`, `fullE`, `fullE_spec`, `le_lastOr_of_pairwise`, `lastOr_mem`, `sort_eq_cons` | Block residual identities $-\kappa(\tau-a_j)(a_{j+1}-\tau)$ and $-(a_1-\tau)(2+\kappa\tau)$; sorted offset lists. |
| `residual`, `chord_residual`, `companion_residual` | Lemma 5: on $[L-\sigma,L+a_r]$ the residual is at most its value at $L+a_1$, with equality exactly at the offsets; the $\kappa=0$ companion case. |
| `Mod`, `Mod.toSum`, `Mod.ofSum`, `Mod.equivSum`, `Mod.sum_univ`, `Mod.card_eq` | Module labels $X_i,U_i,Y_e,Z_e$ and the four clique modules; $2q+2m+4$ of them. |
| `PE`, `sum_adj_eq_sum_pe`, `sum_pe_endpoints`, `two_mul_card_pe`, `sum_ite_or_eq` | Edges of $F$ as pairs $i<j$; handshake identities for a $d$-regular $F$; $2m=dq$. |
| `RedData`, `RedData.Valid` | Reduction data ($F$, $d$, $A$, offset sets) and the hypotheses on it. |
| `RedData.m`, `RedData.C`, `RedData.slack`, `RedData.LX`, `RedData.LY`, `RedData.LZ`, `RedData.LU`, `RedData.C1`, `RedData.C2`, `RedData.C3`, `RedData.BX`, `RedData.BY`, `RedData.QX`, `RedData.QY`, `RedData.QZ`, `RedData.topX`, `RedData.topY`, `RedData.botX`, `RedData.botY`, `RedData.Nrest`, `RedData.Qanc`, `RedData.Qtot`, `RedData.kcore`, `RedData.k` | Parameters of the construction ($N_X=A$, $N_Y=N_Z=N_U=C=C_0=3A$). |
| `RedData.MI`, `RedData.nonAdj`, `RedData.nonAdj_symm`, `RedData.nonAdj_irrefl`, `RedData.quot` | The quotient graph $H$ (complement of the listed non-adjacent pairs). |
| `RedData.Lm`, `RedData.Nm`, `RedData.dm`, `RedData.kappaM`, `RedData.Bm`, `RedData.peak0`, `RedData.wClass`, `RedData.V`, `RedData.module`, `RedData.redGraph` | Module data, module graphs and the reduction graph $G=H[G_p]$. |
| `RedData.Rtwo`, `RedData.Mtwo`, `RedData.Dtwo`, `RedData.Tstar`, `RedData.SQ`, `RedData.nrow` | Residuals, $2T^*$, $T^*=\lceil 2T^*/2\rceil$, the squares of $(\star)$, non-neighbour weights. |
| `RedData.LZ_ge`, `RedData.LZ_ge_diff`, `RedData.LXYZ`, `RedData.LU_add`, `RedData.LU_ge`, `RedData.C3_eq_C2`, `RedData.LX_ge`, `RedData.LY_ge`, `RedData.BX_lt`, `RedData.BY_lt`, `RedData.C2_pos`, `RedData.QX_pos`, `RedData.QY_pos`, `RedData.QZ_pos`, `RedData.QX_cast`, `RedData.QY_cast`, `RedData.QZ_cast`, `RedData.Lm_pos` | Arithmetic of the parameters, including $C_2=C_3$ and positivity of the helper cliques. |
| `RedData.sortX`, `RedData.sortY`, `RedData.topX_le`, `RedData.topY_le`, `RedData.le_topX`, `RedData.le_topY`, `RedData.dm_spec` | Offset lists; module sizes; slopes are non-increasing and bounded by the clique size. |
| `RedData.residual_X`, `RedData.residual_Y`, `RedData.residual_U`, `RedData.residual_Z` | Lemma 5 applied to each core module, with the equality cases. |
| `RedData.cross_eq`, `RedData.nrow_X`, `RedData.nrow_U`, `RedData.nrow_Y`, `RedData.nrow_Z`, `RedData.nrow_W`, `RedData.sum_XX`, `RedData.sum_XY`, `RedData.key_identity` | The exact sum-of-squares identity $(\star)$. |
| `RedData.card_filter_fst`, `RedData.card_core`, `RedData.card_W`, `RedData.card_Wrest`, `RedData.card_V`, `RedData.kcore_le`, `RedData.Nrest_le`, `RedData.k_le_card`, `RedData.core_lower` | Vertex counts, $\lvert V(G)\rvert=Q_{\mathrm{tot}}+N_{\mathrm{rest}}$, $k\le\lvert V(G)\rvert$, and the feasible range $s_p\ge L_p-\sigma$. |
| `RedData.adj_W`, `RedData.not_adj_core_anc`, `RedData.fin3_cases`, `RedData.anchor_full` | Lemma 6: every maximizing $k$-set contains the four clique modules. |
| `RedData.blowup_identity`, `RedData.SQ_nonneg`, `RedData.dks_imp`, `RedData.imp_dks`, `RedData.dks_iff` | Soundness and completeness: DkS holds iff offsets $x_i\in S_{X_i}$, $y_e\in S_{Y_e}$ with $x_i+x_j+y_e=C$ exist. |
| `RedData.modularWidth_le` | The reduction graph has modular-width at most $(d+2)q+4$. |
| `PSI`, `label`, `label_le`, `label_inj`, `psiPrime`, `psiPrime_spec`, `code` | Partitioned Subgraph Isomorphism; labels $1,\dots,qn$; the least prime above $2qn$; host-vertex codes. |
| `psiData`, `code_bounds`, `psiData_valid`, `code_sidon`, `psi_iff_offsets` | The reduction data of a PSI instance and its validity; PSI iff allowed offsets exist. |
| `psi_iff_dks`, `psiData_modularWidth`, `psi_reduction` | Theorem 1, parts 1–2: PSI iff DkS on the constructed graph, which has modular-width at most $(d+2)q+4$; empty edge classes map to a fixed no-instance. |
| `edgeCount_compl_add` | $2\lvert E(\overline G[S])\rvert+2\lvert E(G[S])\rvert=\lvert S\rvert(\lvert S\rvert-1)$ (Corollary 4 edge identity). |

Proved in `paper.tex` only: W[1]-hardness and the ETH lower bound (transfer through Multicolored Clique and Marx's theorem), the running-time statements (polynomial construction time, the $O((k+1)^{\mathrm{mw}}\lvert V\rvert)$ dynamic program), the polynomial bound on $\lvert V(G)\rvert$ beyond the exact formula, and invariance of modular-width under complementation.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the Sidon property, threshold cographs against brute force, the full reduction on Multicolored Clique and cubic PSI instances (residual peaks, the identity $(\star)$ on random tuples, $T^*$ on yes-instances, $<T^*$ on no-instances), the XP dynamic program, and the Lean slope recursion and conventions.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
