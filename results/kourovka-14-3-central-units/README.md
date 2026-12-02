# Kourovka Notebook Problem 14.3: central units that are not a central element times a symmetric unit

## Status

- **Problem:** R. Zh. Aleev, *Unsolved Problems in Group Theory. The Kourovka Notebook*, Problem 14.3 (14th issue, 1999; unchanged in No. 18, 2014): is every central unit of the integral group ring of a finite group the product of a central element of the group and a symmetric central unit? A unit is symmetric if it is fixed by the antiinvolution $\sum a_g g\mapsto\sum a_g g^{-1}$.
- **Outcome:** Negative. An explicit counterexample of order $257\cdot 2^{14}=4\,210\,688$.
- **Lean 4 formalization:** [`lean/Conjectures/Kourovka143CentralUnits.lean`](../../lean/Conjectures/Kourovka143CentralUnits.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). It proves the complete counterexample; see Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).
- **Prior work:** Bakshi, Maheshwary and Passi ([arXiv:1805.08965](https://arxiv.org/abs/1805.08965), Theorem 13(ii)) proved that every central unit $u$ satisfies $u^*=gu$ for some $g\in Z(G)$. The research notes in the GitHub repository `JUrban/kour1` (`research/14.3-reduction.md`, `research/14.3-central-product.md`, September 2026) record that $u=gw$ with $w^*=w$ exactly when this $g$ is a square in $Z(G)$, and settle $2$-groups, nilpotent groups and groups with a normal Sylow $2$-subgroup; they do not construct a counterexample.

## Statement

Let $H=(C_4\times C_2\times C_2)\rtimes(C_2\times C_2)$ of order $64$ ($Z(H)=\langle z_H\rangle$), $G_1=C_{257}\rtimes Q_{257}$ of order $131\,584$ with $xax^{-1}=a^9$, $p_0^2=x^{128}$, $p_0xp_0^{-1}=x^{129}$ ($Z(G_1)=\langle z\rangle$, $z=x^{128}$), and $G=(G_1\times H)/\langle(z,z_H)\rangle$.

**Theorem.** $Z(G)=\{1,z\}$, and there are explicit $u,v\in\mathbb Z[G]$ with $uv=vu=1$, $u$ central and $u^*=zu$. Hence $u\ne gw$ for every $g\in Z(G)$ and every central unit $w$ with $w^*=w$ (otherwise $u^*=g^{-2}u=u$).

## Proof outline

1. $u=U_0+U_1\widehat C$, where $\widehat C$ is the class sum of $g_H$ in $\mathbb Z[H]$, $U_0,U_1\in\mathbb Z[G_1]$, $zU_1=-U_1$; $v=V_0+V_1\widehat C$ likewise. The coefficients come from Fourier inversion of prescribed unit eigenvalues built from $(1+\sqrt2)^{64}$, $-(16+\sqrt{257})^2$ and a cyclotomic unit $\epsilon$ of the quartic subfield of $\mathbb Q(\zeta_{257})$.
2. $\widehat C^2=4z_H+(1+z_H)\cdot2(u_H+v_H+u_Hv_H)$, so $uv=U_0V_0-4U_1V_1+(U_0V_1+U_1V_0)\widehat C$.
3. $U_0,U_1,V_0,V_1$ lie in the commutative subring spanned by $w_k\,x^{16j+64t}p_0^t$, where $w_0=1$ and $w_{k+1}$ is the sum of $a^r$ over the $k$-th coset of the fourth powers in $\mathbb F_{257}^\times$. Its structure constants $N$ (cyclotomic numbers of order $4$) are obtained by counting at one representative of each orbit of the fourth powers.
4. In this subring $U_0V_0-4U_1V_1=1$ and $U_0V_1+U_1V_0=0$ become identities between integer tables on $\{0,\dots,4\}\times(\mathbb Z/16\times\mathbb Z/2)$.
5. Centrality, $U_0^*=zU_0$, $U_1^*=U_1$, $\widehat C^*=z_H\widehat C$ are likewise table identities.
6. The paper also proves that $z$ has a square root $g_2\in Z(P)$ for $P\in\mathrm{Syl}_2(G)$, that no counterexample exists when $g_2$ lies in a normal abelian $2$-subgroup, and that odd-prime blocks on which $z$ acts by $-1$ are not self-dual.

## Scope

Formalized in Lean (namespace `Kourovka143CentralUnits`). Mathlib has no `Star` instance on `MonoidAlgebra`; `instStarMonoidAlgebra` defines `star` as the canonical antiinvolution (`star_coeff`: the coefficient of `star f` at `g` is that of `f` at `g⁻¹`).

| Declaration | Statement |
|---|---|
| `instStarMonoidAlgebra`, `star_def`, `star_coeff`, `cstar_single`, `cstar_add`, `cstar_zero`, `starHom`, `cstar_mul`, `cstar_one`, `cstar_lsum`, `cstar_map` | The canonical antiinvolution of $\mathbb Z[M]$: additive, $(fg)^*=g^*f^*$, compatible with maps induced by group homomorphisms. |
| `star_of_factor` | If $w$ is central and $w^*=w$, then $(gw)^*=g^{-2}(gw)$. |
| `commute_of_single`, `mem_center_of_single`, `single_mul_one_one`, `single_pow_one` | Commuting with all $g\in M$ implies centrality in $\mathbb Z[M]$; products and powers of basis elements. |
| `lsum`, `lsum_nil`, `lsum_cons`, `lsum_append`, `lsum_perm`, `single_mul_lsum`, `lsum_mul_single`, `lsum_mul_lsum` | Sums of lists of group elements in $\mathbb Z[M]$. |
| `h128`, `h128_add`, `h128_mul_h128`, `h128_zero`, `h128_mul_128`, `h128_eq_zero`, `h128_mul_cases`, `zmod2_add_self`, `ep`, `nine_pow_256`, `ep_add`, `ep_zero`, `ep_128`, `ep_one`, `ep_h128_mul`, `ep_h128`, `ep_eq_one`, `eq_nine_mul` | Arithmetic in $\mathbb Z/256$, $\mathbb Z/2$ and $\mathbb F_{257}$ for the group law of $G_1$; $9^s=1$ iff $s\in\{0,128\}$. |
| `G1`, `instMulG1`, `instOneG1`, `G1_invS`, `instInvG1`, `G1_mul_r`, `G1_mul_s`, `G1_mul_t`, `G1_one_r`, `G1_one_s`, `G1_one_t`, `G1_inv_r`, `G1_inv_s`, `G1_inv_t`, `G1_mul_assoc`, `G1_one_mul`, `G1_inv_mul_cancel`, `instGroupG1`, `G1_equivProd`, `instFintypeG1`, `card_G1` | $G_1=C_{257}\rtimes Q_{257}$ as a Mathlib group on $a^rx^sp_0^t$; $\lvert G_1\rvert=131584$. |
| `a1`, `x1`, `p0`, `z1`, `z1_mul_z1`, `z1_comm`, `z1_ne_one`, `z1_inv`, `G1_center`, `G1_center_iff` | Generators; $Z(G_1)=\{1,z\}$ (already forced by commuting with $a$ and $x$). |
| `pi4`, `h2`, `pi4_add`, `pi4_h2`, `h2_add`, `h2_zero`, `pi4_zero`, `H`, `instMulH`, `instOneH`, `instInvH`, `H_mul_a`, `H_mul_b`, `H_mul_c`, `H_mul_d`, `H_mul_e`, `H_mul_assoc`, `H_one_mul`, `H_inv_mul_cancel`, `instGroupH`, `H_equivProd`, `instFintypeH`, `card_H` | $H$ as a Mathlib group on $g^au^bv^cy^dw^e$; $\lvert H\rvert=64$. |
| `gH`, `uH`, `vH`, `zH`, `gH_sq`, `zH_mul_zH`, `zH_ne_one`, `zH_comm`, `H_center`, `H_center_iff` | $g_H^2=z_H$; $Z(H)=\{1,z_H\}$. |
| `Tl`, `Tl_eq_class`, `Tl_disjoint`, `Cg`, `Tl_conj`, `Cg_commute`, `Cg_mem_center`, `Tl_inv`, `Cg_star`, `Lp`, `Lr`, `Tl_sq`, `Cg_sq`, `lsum_pairs`, `Cg_sq_identity`, `H_class_sum_identities` | The class $C$ of $g_H$ (size $4$, disjoint from $\{1,z_H\}$ and $z_HC$); $\widehat C$ central, $\widehat C^*=z_H\widehat C$, $\widehat C^2=4z_H+(1+z_H)\sum_{g\in Lp}g$, $(1-z_H)\widehat C^2=-4(1-z_H)$. |
| `fact_prime_257`, `cls`, `clsN`, `cls_eq_clsN`, `cls_eq_zero`, `cls_mul_of_pow`, `cls_neg`, `sigF`, `cls_nine`, `cls_200`, `sigF_inj`, `S`, `mem_S`, `S_zero` | The cosets $S_k$ of the fourth powers in $\mathbb F_{257}^\times$ (and $S_0=\{0\}$); invariance under fourth powers and $-1$; $r\mapsto 9r$ swaps $S_1\leftrightarrow S_2$, $S_3\leftrightarrow S_4$. |
| `N`, `rep`, `repInv`, `cnt`, `cnt_rep`, `cnt_mul`, `rep_decomp`, `cls_rep`, `cnt_eq` | Structure constants: $\#\{r\in S_k: c-r\in S_{k'}\}=N_{kk'}(\mathrm{cls}\,c)$, checked at orbit representatives and transported. |
| `ar`, `A`, `sq`, `qm`, `ar_mul_ar`, `ar_zero`, `ar_inv`, `sq_add`, `qm_add`, `qm_zero`, `qm_neg`, `qm_ar`, `ar_qm`, `ep_sq_pow`, `ep_sq_neg`, `x1_ar`, `xqF`, `x1_qm`, `zq`, `z1_eq`, `p0_eq` | $a^r$, the embedding $\mathbb Z/16\times\mathbb Z/2\to G_1$, $(j,t)\mapsto x^{16j+64t}p_0^t$, and the conjugation rules. |
| `w`, `e`, `E`, `conv`, `sum_S_reindex`, `single_mul_w`, `w_mul_single`, `qm_comm_w`, `x1_comm_w`, `w_mul`, `e_mul`, `sum_perm5`, `E_mul` | $w_kw_{k'}=\sum_mN_{kk'm}w_m$, $e_{kq}=w_k\,\mathrm{qm}(q)$, and $E(c)E(d)=E(c\ast d)$ for the linear map $E$ from tables to $\mathbb Z[G_1]$. |
| `E_add`, `E_smul`, `E_sub`, `E_zero`, `delta`, `w_zero`, `E_delta`, `single_qm_mul_e`, `e_mul_single_qm`, `single_qm_mul_E`, `E_mul_single_qm`, `cstar_w`, `cstar_e`, `cstar_E` | Linearity, $E(\delta)=1$, multiplication by $\mathrm{qm}(q)$ (in particular by $z$) and $E(c)^*$ as table operations. |
| `x1_mul_e`, `sigE`, `xqE`, `x1_comm_E`, `Ahat`, `sum_w`, `single_ar_mul_Ahat`, `Ahat_mul_single_ar`, `a1_eq`, `a1_comm_e`, `a1_comm_slice`, `a1_comm_E`, `qm_comm_E`, `a1_pow`, `x1_pow`, `G1_decomp`, `central_of_E` | Table conditions under which $E(c)$ is central in $\mathbb Z[G_1]$. |
| `tU0`, `tU1`, `tV0`, `tV1`, `ofT`, `U0`, `U1`, `V0`, `V1` | The explicit slices. |
| `model_prod0`, `model_prod1`, `model_x`, `U0_central`, `U1_central`, `V0_central`, `V1_central`, `U_prod0`, `U_prod1` | $U_0V_0-4U_1V_1=1$, $U_0V_1+U_1V_0=0$, and centrality, in $\mathbb Z[G_1]$. |
| `slice_star_z`, `slice_star`, `slice_odd`, `U0_star`, `V0_star`, `U1_star`, `V1_star`, `U1_odd`, `V1_odd` | $U_0^*=zU_0$, $V_0^*=zV_0$, $U_1^*=U_1$, $V_1^*=V_1$, $U_1(1+z)=V_1(1+z)=0$. |
| `G1_coeff_E`, `U0_coeff_witness` | Coefficients of $E(c)$; $U_0$ has coefficient $3059502038974549870337=(1+X)/514$ at $x^{64}$ and $0$ at $x^{-64}=zx^{64}$. |
| `pellX`, `pellY`, `pell_pow`, `pell_identities`, `sqrt257_unit`, `l4mul`, `epsC`, `epsInvC`, `eps_mul_epsInv`, `eps_congruences`, `table_closed_forms` | $(1+\sqrt2)^{64}=X+Y\sqrt2$ in $\mathbb Z[\sqrt2]$ with $X^2-2Y^2=1$ and the congruences mod $257$ and $64$; $16^2-257=-1$, $513^2-257\cdot32^2=1$; $\epsilon\epsilon^{-1}=1$ in the quartic field (multiplication derived from $N$) and the congruences of $\epsilon$; sample table entries in closed form. |
| `zz`, `zz_mul_zz`, `zz_comm`, `zz_inv`, `Nsub`, `mem_Nsub`, `Nsub_normal`, `Gc`, `instFiniteGc`, `instFintypeGc`, `card_Nsub`, `card_Gc` | $G=(G_1\times H)/\langle(z,z_H)\rangle$ as a Mathlib quotient group; $\lvert G\rvert=4210688$. |
| `phi`, `psi`, `phi_mul_psi`, `phi_psi_comm`, `phi_z1`, `phi_injective`, `psi_injective`, `Gc_decomp`, `zG`, `zG_ne_one`, `zG_mul_zG`, `Gc_center_iff` | The embeddings of $G_1$ and $H$; $Z(G)=\{1,z\}$ with $z\ne1$, $z^2=1$. |
| `Phi`, `Psi`, `Phi_single`, `Psi_single`, `Phi_Psi_comm`, `Psi_zH`, `PhiW_Cg_sq` | The induced maps $\mathbb Z[G_1],\mathbb Z[H]\to\mathbb Z[G]$; $W(1+z)=0\Rightarrow W\widehat C^2=-4W$. |
| `uu`, `vv`, `central_of_slices`, `uu_mem_center`, `vv_mem_center`, `uu_mul_vv`, `vv_mul_uu`, `uUnit`, `uu_star`, `uu_not_symmetric`, `uu_not_factor` | $u,v$ central, $uv=vu=1$, $u^*=zu$, neither $u$ nor $zu$ symmetric, and $u\ne gw$ for $g\in Z(G)$, $w$ a symmetric central unit. |
| `kourovka_14_3_counterexample` | `∃ (G : Type) (_ : Group G) (_ : Fintype G) (u : (MonoidAlgebra ℤ G)ˣ), u.1 ∈ Subring.center _ ∧ ∀ g ∈ Subgroup.center G, ∀ w : (MonoidAlgebra ℤ G)ˣ, w.1 ∈ Subring.center _ → star w.1 = w.1 → u.1 ≠ single g 1 * w.1`. |

Proved in `paper.tex` only: Proposition 2.1 (every central unit has $u^*=z^{-1}u$, by Kronecker and Berman–Higman), Theorem 2.2 (Sylow $2$-centre and transfer), Theorem 2.3 (odd-prime self-dual blocks), and the character-theoretic derivation of $u$. The Lean proof of the counterexample does not use them.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the group laws of $H$ and $G_1$, $Z(H)$, $Z(G_1)$, the class sum identities, the arithmetic of $(1+\sqrt2)^{64}$, $(16+\sqrt{257})^2$ and $\epsilon$, integrality, centrality, $u^*=zu$, $uv=vu=1$ by exact convolution in $\mathbb Z[G_1]$, the coefficient witness, and that the tables `N`, `tU0`–`tV1` in the Lean file equal the coset counts and slices it constructs, together with the table identities proved in Lean.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
