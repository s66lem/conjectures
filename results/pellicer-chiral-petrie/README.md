# Pellicer: chiral $4k$-polytopes with unequal left and right Petrie paths

## Status

- **Problem:** D. Pellicer, *Developments and open problems on chiral polytopes*, Ars Math. Contemp. **5** (2012), 333–354, Problem 10 (p. 342); catalog ID `FORM-20142`. Find chiral $4k$-polytopes ($k\ge2$) whose left and right Petrie paths have different lengths, or prove that none exist.
- **Outcome:** They exist for every $k\ge1$, both infinite (type $\{3^{4k-2},\infty\}$, right Petrie paths finite, left Petrie paths infinite) and finite (type $\{3^{4k-2},p\}$, $4\le p<\infty$). Explicit finite examples: rank 4, type $\{3,3,30\}$, lengths $20\ne24$; rank 8, type $\{3^6,240\}$, lengths $2^6 3^3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot37$ and $2^6 3^3\cdot5\cdot7\cdot11\cdot13\cdot19\cdot23\cdot37\cdot53$.
- **Lean 4 formalization:** [`lean/Conjectures/PellicerChiralPetrie.lean`](../../lean/Conjectures/PellicerChiralPetrie.lean) (Lean `v4.33.1` + Mathlib; 188 public theorems, each depending only on axioms among `propext`, `Classical.choice`, `Quot.sound`). It covers the general construction and the rank-4 example; see the scope section.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $d\ge4$, $t=(d-3,d-2)$, $Q$ a group and $\psi_0,\dots,\psi_{d-1}\in Q$ with $\psi_{t(j)}\psi_j=1$. On $A_d\times Q$ put $\sigma_i(a,q)=(\rho_{i-1}\rho_i a,q)$ for $i\le d-2$ and $\sigma_{d-1}(a,q)=(\rho_{d-2}at,\psi_{a^{-1}(d-1)}q)$, and $\Gamma=\langle\sigma_1,\dots,\sigma_{d-1}\rangle$.

1. $\Gamma$ satisfies the string rotation relations and the intersection condition $\Gamma_I\cap\Gamma_J=\Gamma_{I\cap J}$ for all $I,J$.
2. $\mathrm{ord}(\sigma_i)=3$ for $i\le d-2$, and $\sigma_{d-1}^N=1$ iff $N$ is even and $(\psi_{t(u)}\psi_v)^{N/2}=1$ for all $u\ne v$.
3. For even $d$, $\pi_L^d(a,q)=(a,\Psi_L(a)q)$ and $\pi_R^d(a,q)=(a,\Psi_L(\rho_0a)q)$ with $\Psi_L(a)=\psi_{j_{d-1}}\cdots\psi_{j_0}$, $j_s=t^s(a^{-1}(d-1-s))$; hence $\mathrm{ord}(\pi_L)=d\,\mathrm{lcm}_{a\in A_d}\mathrm{ord}\,\Psi_L(a)$ and $\mathrm{ord}(\pi_R)=d\,\mathrm{lcm}_{a\notin A_d}\mathrm{ord}\,\Psi_L(a)$.
4. With $H_0=\langle\psi_1,\dots,\psi_{d-1}\rangle$: if $\pi_L^r$ (resp. $\pi_R^r$) fixes the base vertex then $d\mid r$ and $\Psi_L(a)^{r/d}\in H_0$ (resp. $\Psi_L(\rho_0a)^{r/d}\in H_0$) for all $a\in A_d$ with $a(0)=0$.

For $d=4k$, a parity lemma in $C_2^{*(d-2)}*\mathbb Z$ separates the conjugacy classes of $\Psi_L(a)$ for even and odd $a$; a $C'(1/8)$ quotient over $A*B$ killing $(\psi_0b_a)^{20}$ for odd $a$ gives the infinite examples, and quasiconvex separability gives the finite ones.

## Proof outline

- Normal form: every element of $\Gamma$ is $[w,\chi]:(a,q)\mapsto(w a t^{\varepsilon(w)},\chi(a)q)$, with $w$ unique. The generators $\tau_{i,j}$ are $[\rho_{i-1}\rho_j,1]$ or $[\rho_{i-1},\chi_{\rm top}]$.
- Intersection condition: the $S_d$-parts of $\Gamma_K$ are the standard parabolic subgroups (block-preserving permutations, by bubble sort), every such permutation lifts, and the kernel part of $\Gamma_K$ lies in $\Gamma_{\{m+1,\dots,d-1\}}$ for the largest missing index $m$. The last step uses the decomposition $\Gamma_{\hat m}=AB\cup A\eta B$ with commuting $A=\Gamma_{\{0,\dots,m-1\}}$, $B=\Gamma_{\{m+1,\dots,d-1\}}$ and $\eta=[\rho_{m-1}\rho_{d-2},1]$, plus a parity argument.
- Petrie formulas: $L(\pi_L)=\rho_0\cdots\rho_{d-2}$ is the $d$-cycle $x\mapsto x+1$, and $L(\pi_R)=\rho_0L(\pi_L)\rho_0$.
- Chirality: an automorphism as in Pellicer's (2.6) swaps $\pi_L,\pi_R$ and fixes $\Gamma_{\{2,\dots,d-1\}}$, so unequal edge-walk lengths imply chirality.

## Scope

**Formalized in Lean** (public declarations by part):

| Part | Declarations | Content |
|---|---|---|
| Setup | `rho`, `tw`, `act`, `mk`, `sigma`, `tau`, `Gamma`, `Admissible`, `sigma_apply`, `sigma_top_apply`, `mk_mul`, `mk_inv`, `mk_inj`, `mk_eq_one_iff`, `tau_eq_lam`, `tau_top`, `Gamma_induction`, `Gamma_shape` | Generators $\sigma_i$, normal form and its uniqueness, $\tau_{i,j}$ in normal form. |
| Parabolics of $S_d$ | `young_mem_W`, `mem_W_iff`, `W_inf` | $W_K$ equals the block-preserving permutations; $W_I\cap W_J=W_{I\cap J}$. |
| Theorem 1(1) | `string_relations`, `exists_lift`, `Gamma_young`, `Gamma_top_fixed`, `decomp_mul`, `decomp_inv`, `kernel_hat`, `kernel_mem`, `intersection_condition` | String relations (Pellicer's (2.4)) and the intersection condition (2.5) for all $d\ge4$, all $Q$, all $I,J\subseteq\mathbb N$. |
| Theorem 1(2) | `sigma_orderOf`, `sigma_top_pow_eq_one_iff`, `sigma_top_sq_ne_one`, `exists_alt_two` | Schläfli type, including the exact characterization of $p_{d-1}$. |
| Theorem 1(3) | `piL_eq`, `piR_eq`, `piL_pow_d`, `piR_pow_d`, `piL_pow_d_apply`, `piR_pow_d_apply`, `piL_pow_eq_one_iff`, `piR_pow_eq_one_iff` | Petrie scheme formulas and order formulas, even $d=2r+4$. |
| Theorem 1(4) | `H0`, `Gamma_zero_fixed`, `vertex_obstruction_L`, `vertex_obstruction_R` | The $H_0$-obstruction to vertex returns. |
| Periods, chirality | `period`, `pow_mem_iff_period_dvd`, `period_bot`, `vertex_edge_stabilizer`, `nested_periods`, `IsReflection`, `isReflection_swaps`, `isReflection_ell`, `isReflection_orderOf`, `not_isReflection_of_ell_ne` | $v\mid\ell\mid\mathrm{ord}$; Petrie edge-walk stabilizer $=\Gamma_{\{2,\dots,d-1\}}$; an automorphism (2.6) forces $\ell_L=\ell_R$ and $\mathrm{ord}(\pi_L)=\mathrm{ord}(\pi_R)$. |
| Rank 4 | `psi4_admissible`, `mem_A4list`, `d4_orderOf_piL`, `d4_orderOf_piR`, `d4_vL`, `d4_vR`, `d4_ellL`, `d4_ellR`, `d4_schlafli_three`, `d4_schlafli_last`, `d4_chiral` | $A_4\times A_5$: type $\{3,3,30\}$, $v_L=\ell_L=\mathrm{ord}(\pi_L)=20$, $v_R=\ell_R=\mathrm{ord}(\pi_R)=24$, chiral. |
| Rank 8 | `psi8_admissible`, `d8_sigma_top_sq_ne_one`, `d8_vL_dvd`, `d8_vR_dvd`, `d8_ellL_dvd`, `d8_ellR_dvd`, `d8_chiral_of_not_dvd` | The $S_{56}$ example: admissibility, $\sigma_7^2\ne1$, $8\cdot17\mid v_L\mid\ell_L$, $8\cdot53\mid v_R\mid\ell_R$, and chirality assuming $17\nmid\mathrm{ord}(\pi_R)$. |

Finite computations use `decide +kernel` (kernel reduction, no extra axioms).

**Verified by `verify.py`, not in Lean:** the exhaustive order computation over all $8!$ permutations for the rank-8 example ($\mathrm{ord}(\pi_L)$, $\mathrm{ord}(\pi_R)$, $p_7=240$, hence $17\nmid\mathrm{ord}(\pi_R)$, the hypothesis of `d8_chiral_of_not_dvd`), and the trap-orbit bound giving $v=\ell=\mathrm{ord}$ on both sides.

**Proved in `paper.tex` only:** the Schulte–Weiss correspondence between groups satisfying (2.4), (2.5) and chiral or orientably regular polytopes; the parity separation lemma (Lemma 4.1; checked exhaustively for $d\in\{4,6,8\}$ in `verify.py`); the $C'(1/8)$ condition and the non-membership $w_0^s\notin B$ (Theorem 2, via Lyndon–Schupp); hyperbolicity, quasiconvexity and separability of $B$ (Theorem 3, via Pankrat'ev, Hruska, Martin–Steenbock, Agol and Haglund–Wise).

**Not claimed:** an explicit bound on $|\bar Q|$ for the finite examples with $k\ge3$; Problems 9 and 11 of the same survey.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the Theorem 1 identities for $d\in\{4,8,12\}$, all 256 intersection conditions on $A_4\times S_3$, the parity lemma for $d\in\{4,6,8\}$ and the small-cancellation length bounds, the rank-4 example (type, orders, edge-walk lengths, vertex-return bounds) and the rank-8 example (type, orders over all of $S_8$, trap-orbit bounds, prime witnesses $17$ and $53$).
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art

A literature check (arXiv API phrase searches for left/right Petrie paths and chiral polytopes of rank 8, DataCite records of Zenodo, MathOverflow, citing work on higher-rank chiral polytopes such as Conder–Hubard–O'Reilly-Regueiro 2024, and the problem catalog's pull requests; December 2026) found no earlier resolution of Problem 10. The appendix of Pellicer's 2025 monograph *Abstract Chiral Polytopes* was not accessible.
