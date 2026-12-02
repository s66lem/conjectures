# Maximal distance minimizers with the same energetic points

## Status

- **Problem:** Y. Teplitskaya, *Open problems on Steiner trees and maximal distance minimizers* ([arXiv:2511.18217](https://arxiv.org/abs/2511.18217), 2025). Question 1.6: for fixed $M\subset\mathbb R^d$ and $r>0$, does the set $G_\Sigma$ of energetic points determine an $r$-minimizer $\Sigma$? Question 2.8: if a compact totally disconnected $\mathcal A\subset\mathbb R^d$ has at least two Steiner trees $S,T$, can $S$ be a maximal distance minimizer? The remark after Question 2.8 says the answer is negative in the plane when $S$ or $T$ is full; the cited result (Basok–Cherkashin–Teplitskaya, [arXiv:2212.01903](https://arxiv.org/abs/2212.01903), v2 Corollary 2.16 / v1 Corollary 2.13) covers only $n$-point sets $M$ for $n$ terminals.
- **Outcome:** Question 1.6: **no**, in every dimension $d\ge2$. Question 2.8: **yes** for every finite $\mathcal A$ (including the unit square, whose Steiner trees are full), and for an infinite planar example.
- **Lean 4 formalization:** [`lean/Conjectures/TeplitskayaMaximalDistanceMinimizers.lean`](../../lean/Conjectures/TeplitskayaMaximalDistanceMinimizers.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It covers the metric and algebraic steps listed under Scope, not the full minimality statements.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $p_1,\dots,p_4$ be the corners of the unit square in $\mathbb R^2\times\{0\}\subset\mathbb R^d$, $\mathcal S_1,\mathcal S_2$ its two Steiner trees (length $1+\sqrt3$), $u_i,v_i$ their outgoing unit directions at $p_i$, and $M_8(r)=\{p_i-ru_i,\ p_i-rv_i\}$.

**Theorem 1.** For $d\ge2$ and $0<r<(2-\sqrt3)/24$, the $r$-minimizers for $M_8(r)$ are exactly $\mathcal S_1$ and $\mathcal S_2$, and both have energetic set $\{p_1,p_2,p_3,p_4\}$, for Teplitskaya's definition and for the local-removal definition.

**Theorem 2.** (1) Two $r$-minimizers with the same energetic set of size $\le3$ coincide. (2) If $\mathcal S_1,\mathcal S_2$ are both $r$-minimizers for a finite $M$, then $|M|\ge8$.

**Theorem 3.** For every finite $\mathcal A\subset\mathbb R^d$ there is $r_0>0$ such that for $0<r<r_0$ and every compact $M$ between an explicit finite set $M_{\mathrm{fin}}(\mathcal A,r)$ and $\bigcup_i\partial B_r(p_i)$, the $r$-minimizers for $M$ are exactly the Steiner trees of $\mathcal A$.

**Theorem 4.** With $q_0=(-\frac1{100},-\frac1{100})$ and any infinite compact totally disconnected $K\subset[q_0,p_1]$ containing $q_0,p_1$, the set $\{p_1,\dots,p_4\}\cup K$ has exactly the two Steiner trees $\mathcal S_k\cup[q_0,p_1]$, and both are $r$-minimizers for a nine-point set for small $r$.

## Proof outline

1. Each point of $M_8(r)$ touches the square, hence each tree, only at its corner (Lemma 1: $|z-p_i+ru_i|^2=|z-p_i|^2+2r\langle u_i,z-p_i\rangle+r^2$). This gives admissibility and the energetic sets.
2. A competitor of length $\le1+\sqrt3$ contains points $z_i,w_i$ in the contact balls; a Steiner tree $T$ through them is no longer. By the four-point splitting of trees, the subtree through the $z_i$ (or the $w_i$) has one of three pairings. The matching pairing is calibrated by the $u_i$ (or $v_i$) and forces $z_i=p_i$; the crossing pairing is too long; the remaining mixed case is too long by a calibration plus a detour of length $\ge r$, or by leg and hub bounds, using $r<(2-\sqrt3)/24$.
3. $|M|\ge8$: the four corner contact sets are disjoint, and a single contact direction $\nu\ne u_i$ admits $w=u_i-\nu$, which shortens the tree while keeping coverage.
4. Theorem 3: Hausdorff limits and Gołąb's theorem give convergence to a Steiner tree; an Eilenberg-inequality surgery gives single crossing points on every edge; a vertex calibration with the vectors $w_i(S)$ and a forest-leaf rigidity argument give $\Sigma=S$.

## Scope

Formalized in Lean (namespace `TeplitskayaMaximalDistanceMinimizers`), in a real inner product space `E` with an orthonormal pair `Frame E` (`stdFrame d` gives one in `EuclideanSpace ℝ (Fin (d + 2))`):

| Declarations | Statement |
|---|---|
| `inner_le_dist`, `sq_dist_foot`, `dist_foot`, `ball_support`, `ball_support_dir`, `contact`, `inner_nonpos_of_ball`, `eq_of_ball_inner_zero` | Lemma 1 and the contact inequality. |
| `five_path_calibration`, `tripod_calibration`, `calibrated_split` | Calibration of two-hub trees and tripods; the length bound with equality only at the tangency points. |
| `eq_of_subset_of_hausdorff_le` | Lemma 2: a closed nonempty $T\subseteq S$, $S$ connected, $\mathcal H^1(S)\le\mathcal H^1(T)<\infty$ implies $S=T$ (Mathlib `μH[1]`, any metric space). |
| `inner_pt`, `pt_sub`, `pt_add`, `pt_smul`, `pt_zero`, `norm_pt`, `dist_pt`, `pt_inj`, `segment_pt`, `sqrt_eq_of_sq`, `sqrt3_sq`, `sqrt2_sq`, `sqrt3_bounds`, `sqrt2_bounds`, `seg_sq`, `cornerDir_of` | Coordinates in the plane of the frame. |
| `cornerDir_u1`, `cornerDir_u2`, `cornerDir_u3`, `cornerDir_u4`, `cornerDir_v1`, `cornerDir_v2`, `cornerDir_v3`, `cornerDir_v4`, `St1_sq`, `St2_sq`, `corners_sub_St1`, `corners_sub_St2` | The eight directions are unit and point into the square; both trees lie in the square and contain the corners. |
| `sB_mem_St2`, `sB_not_mem_St1`, `St1_ne_St2`, `St_polygon_lengths` | $\mathcal S_1\ne\mathcal S_2$; both have polygonal length $1+\sqrt3$. |
| `foot_covered`, `M8_covered`, `energeticBall_eq`, `energeticLoc_eq`, `equal_energetic_sets` | Both trees cover $M_8(r)$ and have energetic set $\{p_1,\dots,p_4\}$ under `energeticBall` (Teplitskaya's definition) and `energeticLoc` (local removal, in its finite-$M$ form), for every $r>0$. |
| `u14_norm`, `v12_norm`, `u_sum`, `v_sum`, `u_value`, `v_value`, `split_bound_u`, `split_bound_v` | Cases 1 and 2. |
| `corner_dists`, `cross_bound`, `detour_bound`, `leg_bound`, `hub_bound` | Cases 3, 4a and 4b, with the hypothesis $r<(2-\sqrt3)/24$ where needed. |
| `separating_direction`, `shortening`, `perturbed_cover`, `contactSet_disjoint`, `u_ne_v`, `eight_le_card` | The steps of Theorem 2(2). |
| `rigidity`, `bent_norm_le_one` | Linear independence and the bound $\lvert w_i\rvert\le1$ used in Theorem 3. |
| `tail_facts`, `tail_calibration`, `tail_margins` | Theorem 4: the tail calibration for the pairing $14\vert 23$ and the numerical margins. |

Proved in `paper.tex` only: existence and finiteness of Steiner trees and the shortest-tree reduction of a competitor continuum; the four-point splitting of trees and the case analysis assembling the Lean bounds into Theorem 1; the equivalence of `energeticLoc` with the local-removal definition for finite $M$ and compact $\Sigma$; Theorem 2(1), which uses the regularity results of Paolini–Stepanov and Gordeev–Teplitskaya; the global perturbation argument of Theorem 2(2); the compactness, Gołąb, Eilenberg and boundary-bumping steps of Theorem 3; the diagonal-reflection case and Steiner-set containment of Theorem 4.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the identities of the construction in exact $\mathbb Q(\sqrt3)$ arithmetic, the energetic sets on sampled trees, all case margins at $r=(2-\sqrt3)/24$, the calibration bounds on 20000 random configurations in $\mathbb R^3$, the minimum of two-hub trees through the contact balls, the single-contact shortening, and all 15 full topologies of the five-terminal example.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
