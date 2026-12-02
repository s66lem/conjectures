# Volume sampling versus optimal column subset selection

## Status

- **Problem:** N. Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, [arXiv:2602.05394](https://arxiv.org/abs/2602.05394), Problem 4.7 (scribe M. Fornace): prove tightness bounds between the worst-case optimal column-subset trace error $x_k(\lambda)$ and the volume-sampling value $y_k(\lambda)=(k+1)e_{k+1}(\lambda)/e_k(\lambda)$.
- **Outcome:** two-sided bound $\frac{n}{(k+1)(n-k)}y_k\le x_k\le y_k$ for all $(n,k,\lambda)$; $x_k\equiv y_k$ exactly for $k\in\{1,n-1\}$ and $\inf_\lambda x_k/y_k\le\frac23+\frac2{3(k+1)}\le\frac89$ for $2\le k\le n-2$; Johnson-graph Rayleigh bound $\frac23k(n-k)+\frac13\min(k,n-k)$ for the Stiefel minimax problem; $F(3m,2)=4m$, $F(3m,3m-2)=7m-4$, $F(4,2)=3+\sqrt5$.
- **Lean 4 formalization:** [`lean/Conjectures/VolumeSamplingRayleigh.lean`](../../lean/Conjectures/VolumeSamplingRayleigh.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). Covers the items listed under Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

For $K\succ0$ and $|I|=k$ let $E_K(I)=\mathrm{Tr}(K-K_{:,I}K_{I,I}^{-1}K_{I,:})$, $x_k(\lambda)=\max_{V\in O(n)}\min_{|I|=k}E_{V^\top\mathrm{diag}(\lambda)V}(I)$, $y_k(\lambda)$ the $k$-DPP expectation of $E_K$ at $K=\mathrm{diag}(\lambda)$, $H_{k+1}=(k+1)/\sum_{i\le k+1}\lambda_i^{-1}$, and $F(n,k)=\max_{U^\top U=I_k}\min_{|I|=k}\lVert U_I^{-1}\rVert_F^2$, $G=F-k$.

1. **Theorem 1.** $\frac{n}{(k+1)(n-k)}y_k\le H_{k+1}+\sum_{j\ge k+2}\lambda_j\le x_k\le y_k$.
2. **Theorem 2.** $x_k\equiv y_k$ on $\mathbb R^n_{>0}$ iff $k\in\{1,n-1\}$.
3. **Theorem 3.** (a) $w_U^\top A_{J(m,2)}w_U\le(\frac43m-2)\lVert w_U\rVert^2$ for rank-two $U\in\mathbb R^{m\times2}$, $w_U(I)=\det(U_I)^2$, with equality for the equispaced frame. (b) $\min_I\lVert U_I^{-1}\rVert_F^2\le k+\frac23k(n-k)+\frac13\min(k,n-k)$ for $U\in V_{n,k}$, and $G(n,k)=G(n,n-k)$.
4. **Theorem 4.** For the spiked spectra $\lambda^{(M+1)}$, $x_k/y_k\to\frac{(n-k)+G(n,k)}{(k+1)(n-k)}$; the ratio bound above; $F(n,k)\ge2(n-\lceil n/(k+1)\rceil)$; $F(4,2)=3+\sqrt5$.

## Prior work

- $x_{n-1}=y_{n-1}$: noted by Amsel et al. via Schur–Horn on $K^{-1}$.
- $x_1=y_1$: F. Zampaglione, [doi:10.5281/zenodo.24409674](https://doi.org/10.5281/zenodo.24409674), Note 3 (same Schur–Horn argument on $K^2-cK$).
- $y_k=(k+1)e_{k+1}/e_k$: Guruswami–Sinop (SODA 2012). The bound $k(n-k+1)$: Deshpande–Rademacher (FOCS 2010), Avron–Boutsidis (SIMAX 2013).

New here: the lower bound of Theorem 1, the interior separation in Theorem 2, the Rayleigh bound of Theorem 3, and the exact values in Theorem 4.

## Proof outline

1. Schur complements: $E_K(I)=\mathrm{Tr}((L_{J,J})^{-1})\ge\sum_{j\in J}L_{jj}^{-1}$, $L=K^{-1}$; Cauchy–Binet gives $x_k\le y_k$.
2. Lemma 2 by induction on $n$ with Pascal's rule, splitting at $H_{k+1}=(k+1)\lambda_n$; a block Schur–Horn construction then gives Theorem 1.
3. $k=1$: a Schur–Horn witness with $(K^2)_{jj}=\frac{s_2}{s_1}K_{jj}$ makes every singleton error equal to $y_1$.
4. Theorem 3(a): $GL_2$ normalization to quartic isotropy, Bessel's inequality for $\mathbf 1$ against $x^2\pm y^2$, and $(\alpha+\beta)^2\le\frac43(\alpha^2+3\beta^2)$; (b) by averaging over $J(n-k+2,2)$ subgraphs and Jacobi duality.
5. $F(4,2)$: on the octahedron $J(4,2)$, if every nonsingular pair exceeded $3+\sqrt5$ then $P_r^2<P_s^2+P_t^2$ for all three Plücker products, contradicting $P_1-P_2+P_3=0$; the golden-ratio frame attains the bound.

## Scope

Formalized in Lean (namespace `VolumeSamplingRayleigh`). Index sets for $E_K$ are `Finset (Fin n)`; for $F(n,k)$ they are strictly increasing maps `Fin k → Fin n`, with singular submatrices excluded from the minimum.

| Declarations | Statement |
|---|---|
| `elemSym`, `sum_erase_eq_sum_sdiff`, `elemSym_insert`, `elemSym_pos`, `elemSym_nonneg` | $e_k$ over a finset, the double-counting bijection, Pascal's rule, positivity. |
| `sum_prod_mul_sum_sdiff`, `sum_inv_mul_prod`, `sum_range_card_le_sum` | $\sum_I(\prod_I\lambda)(\sum_{i\notin I}\lambda_i)=(k+1)e_{k+1}$; $\sum_T(\sum_T\lambda^{-1})\prod_T\lambda=(\lvert s\rvert-j)e_j$; the rearrangement bound. |
| `harmonicTop`, `lemma2_step`, `lemma2_mul_of_antitone`, `lemma2` | $H_{k+1}$ and Lemma 2 (inductive step, multiplied form, stated form). |
| `inv_apply_self_ge`, `sum_inv_diag_le_trace_inv` | $(A^{-1})_{aa}\ge A_{aa}^{-1}$ and its trace form for positive definite $A$ (Lemma 1(2) after Lemma 1(1)). |
| `nystromError`, `dppExpect`, `yk`, `minError`, `xk` | $E_K(I)$, the $k$-DPP expectation, $y_k$, $\min_{\lvert I\rvert=k}E_K(I)$, $x_k$. |
| `inv_diagonal_of_ne`, `trace_proj`, `nystromError_diagonal`, `det_submatrix_diagonal`, `yk_eq` | $E_{\mathrm{diag}(\lambda)}(I)=\sum_{i\notin I}\lambda_i$ and $y_k=(k+1)e_{k+1}/e_k$. |
| `elemSym_one`, `two_mul_elemSym_two`, `yk_one_eq`, `nystromError_singleton` | $e_1$, $2e_2=e_1^2-\sum\lambda_i^2$, $y_1=(e_1^2-\sum\lambda_i^2)/e_1$, $E_K(\{j\})=\mathrm{Tr}K-(K^2)_{jj}/K_{jj}$. |
| `conj_trace`, `conj_mul_self`, `conj_apply_self`, `conj_apply_self_pos`, `sum_diag_mul_nystromError_singleton` | Facts about $K=V^\top\mathrm{diag}(\lambda)V$ and $\sum_jK_{jj}E_K(\{j\})=e_1^2-\sum\lambda_i^2$. |
| `minError_le`, `minError_conj_one_le`, `xk_one_le_yk_one`, `xk_one_eq_yk_one_of_witness` | $x_1\le y_1$, and $x_1=y_1$ given a Schur–Horn witness (hypothesis). |
| `pairWeight`, `sum_pairWeight`, `sum_sum_pairWeight_sq`, `bessel_two`, `rayleigh_two_real`, `johnson_two_rayleigh` | Theorem 3(a) for frames in the normalized form, in ordered-pair coordinates. |
| `spiked_ratio_bound` | Theorem 4(2) arithmetic, given the Theorem 3(b) bound on $G$. |
| `stiefel`, `invFrobSq`, `minInvFrob`, `stiefelConst`, `invFrobSq_nonneg`, `invFrobSq_fin_two`, `strictMono_pair`, `det_submatrix_pair`, `invFrobSq_pair`, `minInvFrob_le`, `pair_lt_of_lt_minInvFrob` | $V_{n,k}$, $\lVert A^{-1}\rVert_F^2$, the inner minimum, $F(n,k)$, and the $2\times2$ formulas. |
| `octQ`, `octahedron_core`, `octahedron_upper`, `minInvFrob_le_of_mem_stiefel_four_two` | $F(4,2)\le3+\sqrt5$. |
| `frame`, `frame_mem`, `le_invFrobSq_frame`, `stiefelConst_four_two`, `spiked_ratio_four_two` | The golden-ratio frame, $F(4,2)=3+\sqrt5$, and the spiked ratio $(3+\sqrt5)/6$. |

Proved in `paper.tex` only: the Schur–Horn theorem; Lemma 1(1) and the Cauchy–Binet step giving $x_k\le y_k$ for general $k$; the block construction of Theorem 1; the $GL_2$ normalization, the identification of the ordered-pair sums with $A_{J(m,2)}$, the averaging over $J(n-k+2,2)$ subgraphs and Jacobi duality in Theorem 3; attainment and compactness; the spiked-limit analysis and the balanced-simplex family of Theorem 4.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the $(4,2)$ extremizer and the icosahedral frame at $(6,3)$ in exact $\mathbb Q(\sqrt5)$ arithmetic, the balanced-simplex values and an octahedron sum-of-squares identity in rational arithmetic, Theorem 3 numerically, Lemma 2 exactly on rational spectra, Schur–Horn witnesses built by Givens rotations for Theorems 1 and 2, and the finite-$M$ formula of Theorem 4(1).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
