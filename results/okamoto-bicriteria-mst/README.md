# Okamoto's bicriteria minimum spanning tree problem in time $O^*(1.7765^{|E|})$

## Status

- **Problem:** Y. Okamoto, in F. V. Fomin et al., *Open Problems — Moderately Exponential Time Algorithms*, Dagstuhl Seminar Proceedings 08431 (2008), p. 7, [doi:10.4230/DagSemProc.08431.3](https://doi.org/10.4230/DagSemProc.08431.3): decide whether a connected graph $G=(V,E)$ with edge costs $c_1,c_2$ has a spanning tree $T$ with $c_1(T)\le b_1$ and $c_2(T)\le b_2$, in time $O^*(c^{|E|})$ for some $c<2$. Catalog entry `FORM-20398`.
- **Prior bound:** F. Majchrzak, *Spanning Trees per Edge: A Sharp Bound and a Question of Kenyon*, Zenodo [10.5281/zenodo.24504455](https://doi.org/10.5281/zenodo.24504455) (24 Nov 2026; v2 [10.5281/zenodo.24523144](https://doi.org/10.5281/zenodo.24523144), 25 Nov 2026) proves $\tau(G)<(27/8)^{|E|/2}\approx1.83712^{|E|}$ for every multigraph. With polynomial-delay spanning-tree enumeration this already answers Okamoto's question with $c\approx1.8372$ in polynomial space (the deposit does not mention the problem). No algorithm that lists all spanning trees beats $\sqrt{27/8}$, McKay's rate for 4-regular graphs of large girth.
- **Outcome:** Resolved with $c=1.7765<\sqrt{27/8}$: a deterministic $O^*(1.7765^{|E|})$-time, exponential-space algorithm.
- **Lean 4 formalization:** [`lean/Conjectures/OkamotoBicriteriaMst.lean`](../../lean/Conjectures/OkamotoBicriteriaMst.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the problem model, leaf exactness, the measure-and-conquer bound and all branching inequalities; see Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact integer and 50-digit decimal arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

**Theorem.** For a connected multigraph $G$ with $m$ edges, real costs $c_1,c_2$ and real budgets $b_1,b_2$, a feasible spanning tree (or a proof that none exists) can be found deterministically in time and space $O^*(1.7765^{m})$; the same holds for $\min\{c_1(T):c_2(T)\le b_2\}$.

## Proof outline

1. **Branching** on a vertex $v$ of minimum degree $d\le6$ with neighbours $u_1,\dots,u_t$ and parallel bundles $E_i$ ($|E_i|=m_i$): pendant edges are contracted; for $t=1$ delete $v$ and defer $E_G(v)$; for $t\ge2$ branch into $G-v$ (defer $E_G(v)$) and into $G_I$ for every $|I|\ge2$ (contract $\{v\}\cup\{u_i:i\in I\}$, fix single edges, defer bundles). Spanning trees of $G$ split, cost-additively, into the leaves' products (Lemma 2).
2. **Leaves** ($\delta\ge7$ or one vertex): split the deferred lists so both sides have size $<6\sqrt{AB}$ or $\le A$ ($A=\tau(G')$, $B$ the product of list sizes), sort, and sweep the two-dimensional dominance order. Time is $O^*(T_1+T_2)$ with $T_1=\sum\tau(G')$ and $T_2=\sum\sqrt{\tau(G')B}$.
3. **Measure and conquer:** $T_1\le\prod_v\omega_1(\deg v)$ and $T_2\le(\prod_v\psi_2(\deg v))^{1/2}$ with the weights in the table below; leaves use the Kirchhoff–Hadamard bound $\tau(G)\le\prod_v\deg v$ (Lemma 1). Neighbour degrees $\ge10$ reduce to a single class (Lemma 4), leaving 2884 configurations up to order; the largest branching numbers are $0.997954$ ($T_1$) and $0.998813$ ($T_2$), both at $d=4$, $m=(1,1,1,1)$, $a=(4,4,4,4)$.
4. **Edge counts:** $\omega_1(d)^2\le1.7437^d$ and $\psi_2(d)\le1.7765^d$ for all $d$, and $\sum_v\deg v=2m$, so $T_1\le1.7437^m$ and $T_2\le1.7765^m$.

| $d$ | 0, 1 | 2 | 3 | 4 | 5 | 6 | $d\ge7$ |
|---|---|---|---|---|---|---|---|
| $10^5\omega_1(d)$ | 100000 | 154007 | 220916 | 304048 | 401194 | 491639 | $10^5d$ |
| $10^5\psi_2(d)$ | 100000 | 247598 | 528535 | 995899 | 1769169 | 2864080 | $785712\,d$ |

In logarithmic form $W_1=\log_2\omega_1$ and $W_2=\tfrac12\log_2\psi_2$ are the potentials $(0.6230,1.1435,1.6043,2.0043,2.2976)$ and $(0.6540,1.2010,1.6580,2.0725,2.4200)$ for $d=2,\dots,6$, with tails $\log_2 d$ and $\tfrac12\log_2d+1.4870$.

The paper also gives an elementary bound $\tau(G)\le1.9178^{|E|}$ (Proposition 6.1) from the same recursion; it is weaker than Majchrzak's bound.

## Scope

Formalized in Lean (namespace `OkamotoBicriteriaMst`):

| Declaration | Statement |
|---|---|
| `Multigraph`, `Multigraph.Joined`, `Multigraph.IsSpanningTree`, `BicriteriaMST` | Multigraphs with parallel edges and loops; spanning trees as connected edge sets with $\lvert V\rvert-1$ edges; Okamoto's decision problem with costs in $\mathbb R^2$ ordered componentwise. |
| `paretoFront`, `paretoFront_subset`, `exists_paretoFront_le`, `feasible_add_iff`, `feasible_pareto_iff`, `paretoFront_add_subset` | Pareto fronts of finite cost sets; feasibility of a Minkowski sum is unchanged under Pareto pruning, and Pareto points of a sum are sums of Pareto points. |
| `feasible_add_iff_sweep`, `bicriteria_iff_leaves` | Correctness of the dominance sweep; if the spanning-tree cost vectors are the union of the leaves' Minkowski sums, the problem is decided by the sweep at the leaves. |
| `balanced_split_sq_lt` | Balancing of the meet-in-the-middle split: $y\le x<k^2y\Rightarrow x^2<k^2xy$. |
| `measure_and_conquer` | The measure-and-conquer induction principle. |
| `scale`, `omega1`, `psi2`, `omega1_tail`, `psi2_tail`, `omega1_mono`, `psi2_mono` | The weight tables (over $10^5$), their linear tails and monotonicity. |
| `leaf_dominance`, `single_neighbour_branch`, `drop_le`, `contract_trunc` | $\omega_1(d),\psi_2(d)\ge d$ for $d\ge7$; the $t=1$ branching factors are $<1$; the two inequalities of Lemma 4 (deletion factors $\le1$; lowering a degree $\ge10$ to $10$ does not decrease a contraction term). |
| `omega1_sq_le_nat`, `psi2_le_nat`, `omega1_le_gamma1`, `psi2_le_gamma2` | $\omega_1(d)^2\le1.7437^d$ and $\psi_2(d)\le1.7765^d$ for every $d$. |
| `Multigraph.deg`, `Multigraph.nonLoops`, `sum_deg`, `potential1_le`, `potential2_le` | Handshaking lemma; $\prod_v\omega_1(\deg v)\le1.7437^{\lvert E\rvert}$ and $(\prod_v\psi_2(\deg v))^{1/2}\le1.7765^{\lvert E\rvert}$ for every multigraph. |
| `gamma2_lt_sqrt_27_8`, `gamma2_pow5_lt_mckay5` | $1.7437<1.7765<\sqrt{27/8}$ and $1.7765^5<4^8/15^3$ (McKay's 5-regular rate). |
| `dropW`, `extendIn`, `extendOut`, `subsetData`, `branchTerms`, `branchDenom`, `phi1`, `phi2`, `ValidConfig` | Branching numbers $\Phi_1$, $\Phi_2$ of a neighbourhood configuration over a common integer denominator. |
| `subsetData_perm`, `phi_perm` | $\Phi_1$, $\Phi_2$ are invariant under reordering the neighbours. |
| `sqrtGrow`, `sqrtNewton`, `sqrtUp`, `check1`, `check2`, `code`, `cands`, `gen`, `certOK`, `certOK_two`, `certOK_three`, `certOK_four`, `certOK_five`, `certOK_six`, `mem_gen` | The integer certificate, its kernel evaluation (`decide +kernel`) for $d=2,\dots,6$, and completeness of the sorted enumeration. |
| `branching_certified` | $\Phi_1<1$ and $\Phi_2<1$ for every configuration with $2\le d\le6$ and $t\ge2$. |

Proved in `paper.tex` and checked by `verify.py` only: the spanning-tree partition (Lemma 2) and the Kirchhoff–Hadamard bound (Lemma 1); the running-time accounting of the recursion and leaf solver (enumeration, sorting, number of nodes); the reduction from actual neighbour degrees to degree classes beyond the two inequalities in `contract_trunc` and `drop_le`; the induction tying the graph recursion to `measure_and_conquer`; Proposition 6.1.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the integer certificate exactly as in Lean on all 2884 sorted and 57573 ordered configurations, completeness of the sorted enumeration, the weight tables against the logarithmic potentials, the truncation on actual degrees up to 16 ($d\le4$), the logarithmic analysis and Proposition 6.1 in 50-digit decimals, McKay's constants, and the full algorithm against brute force on 113 instances (including a non-supported Pareto-optimal instance, the identity $\sum_{\text{leaves}}\tau(G')B=\tau(G)$ and the potential bounds).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
