# Yasuda: the two definitions of the w-function in the wild McKay correspondence

## Status

- **Problem:** T. Yasuda, *Open problems in the wild McKay correspondence and related fields*, arXiv:2107.07073v1, Section 7, Problem 7.3 (catalog ID `ARXM-30115`): do the Wood–Yasuda weight $w^{WY}$ (arXiv:1309.2879, Def. 3.7) and Yasuda's modified weight $w^{Yas}$ (arXiv:1412.5260, Def. 8.1) coincide? If not, construct a counterexample.
- **Outcome:** No. The smallest counterexample is $\sigma=-1$ on $\mathbb A^1_{\mathbb Z_2}$ with $M=\mathbb Q_2(\sqrt2)$: $w^{WY}(M)=-1/2$, $w^{Yas}(M)=1/2$. In general $w^{Yas}-w^{WY}\ge0$ is the dimension of the cokernel of the reduction map from the tuning module to $(V_k)^{H_0}$. Equal-characteristic and mixed-characteristic coincidence criteria are proved.
- **Lean 4 formalization:** [`lean/Conjectures/YasudaWildMcKayWFunction.lean`](../../lean/Conjectures/YasudaWildMcKayWFunction.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). See the coverage section for scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Setting

$K$ is a complete discretely valued field with perfect residue field $k$ of characteristic $p$, $G$ acts faithfully on $V=\mathbb A^n_{\mathcal O_K}$ via $\rho\colon G\to GL_n(\mathcal O_K)$, $M$ is a $G$-étale $K$-algebra, $\Xi_M$ its tuning module, $H_0$ the stabilizer of a geometric connected component $\mathrm{Spec}\,L$, and

$$w^{WY}(M)=\mathrm{codim}\,(V_k)^{H_0}-\mathbf v_V(M),\qquad w^{Yas}(M)=\dim\eta_k^{-1}(o)-\mathbf v_V(M).$$

For linear $V$ the untwisting morphism is $u^*(x_i)=\sum_j\phi_j(x_i)y_j$ on $\mathbb A^n_{\mathcal O_M,y}$ (arXiv:1412.5260, Def. 6.3, 6.15), so on each reduced component of the special fibre $\eta_k$ is the linear map $y\mapsto\sum_j y_j\bar\psi_j$.

## Results

**Theorem 1.** $\Delta_V(M)=w^{Yas}(M)-w^{WY}(M)=\dim\mathrm{coker}(\Xi_L\to(V_{k'})^{H_0})=\dim\ker\big(H^1(H_0,\mathfrak m_L^n)\to H^1(H_0,\mathcal O_L^n)\big)$, so $0\le\Delta_V\le\dim(V_k)^{H_0}$. If $V(\mathcal O_K)^P\to(V_k)^P$ is onto for the Sylow subgroup $P$ of $H_0$, then $\Delta_V(M)=0$; this covers the three cases of arXiv:1412.5260, Lemma 8.3.

**Theorem 2 (counterexamples), $G=\mathbb Z/p$, $\bar\rho$ trivial.**
- (A) $K=\mathbb Q_2$, $\rho(\sigma)=-I_n$: $\Delta_V=n$ on $\mathbb Q_2(\sqrt d)$, $d\in\{2,-2,6,-6\}$; $\Delta_V=0$ for $d\in\{1,5,-1,3\}$. For $n=2$ the mass sums $\tfrac12\sum_M 2^{w(M)}$ are $6$ for $w^{Yas}$ and $3$ for $w^{WY}$.
- (B) $K=\mathbb Q_p(\zeta_p)$, $\rho(\sigma)=\mathrm{diag}(\zeta_p,\zeta_p^{-1})^{\oplus r}$, $L=K(\varpi^{1/p})$: $\Delta_V(L)=2r$.
- (C) $K=k((t))$, $\rho(\sigma)=\begin{pmatrix}1&t^s\\0&1\end{pmatrix}^{\oplus r}$, $L_m: z^p-z=t^{-m}$ ($p\nmid m$): $\Delta_V(L_m)=0$ for $m<ps$ and $r$ for $m>ps$.

**Theorem 3 ($K=k((t))$).** $w^{Yas}\equiv w^{WY}$ on $G\text{-}\mathrm{Et}(K)$ iff $V(\mathcal O_K)^P\to(V_k)^P$ is onto for every $p$-subgroup $P\le G$ (iff each $\mathrm{coker}\,\Phi_P$ is torsion free). For deep enough totally ramified $P$-extensions $\Delta_V$ equals the dimension of that cokernel.

**Theorem 4.** For $G=(\mathbb Z/2)^2$ acting on $\mathbb A^3_{\mathbb F_4[[t]]}$ by $T(1,0)$, $T(\omega,t)$ ($T(u,c)$ = identity with first row $(1,u,c)$), invariant reduction is onto for every proper subgroup, but $\Delta_V(L)=1$ for $L: z_1^2+z_1=t^{-5},\ z_2^2+z_2=t^{-7}$ ($\mathbf v_V=5$, $w^{WY}=-4$, $w^{Yas}=-3$).

**Theorem 5 ($K/\mathbb Q_p$ finite, $G=\mathbb Z/p$, companion matrix of $1+x+\dots+x^{p-1}$).** $V(\mathcal O_K)^G=0\ne(V_k)^G$, yet $\Delta_V(L)=1$ iff the jump of $L$ is $pe/(p-1)$; hence $w^{Yas}\equiv w^{WY}$ iff $\zeta_p\notin K$.

## Lean coverage

| Declaration | Statement |
|---|---|
| `wWY`, `wYas`, `discrepancy_eq_finrank_quotient`, `discrepancy_nonneg`, `discrepancy_le_finrank_fixed`, `discrepancy_eq_zero_iff` | For $f\colon Y\to W$ with $\dim Y=\dim W$ and $\mathrm{range}\,f\le F$: $w^{Yas}(\dim\ker f)-w^{WY}(\dim W,\dim F)=\dim F/\mathrm{range}\,f\in[0,\dim F]$, zero iff $\mathrm{range}\,f=F$. |
| `invariant_lift_of_normal_complement` | Theorem 1 lifting step: $H=PC$, $P$ normal, $\#C$ a unit; an equivariant map onto on $P$-invariants is onto on $H$-invariants. |
| `val_sum_eq_inf`, `nonneg_val_sum_iff`, `injOn_of_distinct_residues`, `artinSchreier_residues_injOn` | Valuation of a sum with distinct term valuations (for `AddValuation L (WithTop ℤ)`); integrality criterion; residues $-jm \bmod p$ distinct. |
| `antiInvariant_iff`, `red2`, `red2_eq_zero_iff`, `ker_red2`, `residueField2`, `red2_antiInvariant`, `etaRed`, `etaRed_eq_zero_of_antiInvariant`, `signFixed_eq_top`, `familyA_ramified_delta` | Case (A) in $\mathbb Z[\sqrt2]$: anti-invariants lie in $(\sqrt2)$, $\mathbb Z[\sqrt2]/(\sqrt2)\cong\mathbb F_2$, $(V_{\mathbb F_2})^G=\mathbb F_2^n$, $\Delta=n$ for every anti-invariant basis. |
| `redI`, `redI_sqrtd`, `unitBasis_antiInvariant`, `etaRed_unit`, `familyA_unit_delta`, `familyA_weights`, `massSums` | Case (A) in $\mathbb Z[\sqrt{-1}]$: $\Delta=0$; weights $\pm1$ and mass sums $6$, $3$. |
| `trans3`, `trans3_mul`, `trans3_zero`, `trans3_det`, `trans3_injective`, `rho_sq`, `rho_comm`, `rho_distinct` | Theorem 4 matrices over any commutative ring with $2=0$, $\omega^2+\omega+1=0$: commuting involutions in $SL_3$, faithful. |
| `trans3_fixed_iff`, `fixedG_iff`, `fixedG_domain`, `e3_fixed_residue`, `e3_not_lifted`, `cyclic_lift` | $V(\mathcal O_K)^G=\mathcal O_Ke_1$; $e_3\in(V_k)^G$ has no lift; every nontrivial cyclic subgroup lifts. |
| `xi_bc_iff`, `xi_bc_reduce`, `thm4_valuation_bounds`, `thm4_residues`, `thm4_weights` | The two divisibility conditions on $(b,c)$ cut out $\langle(t^2,t(\omega+t)),(0,t^3)\rangle$, so $b,c\in t\mathcal O_K$; valuation bookkeeping; $w^{WY}=-4$, $w^{Yas}=-3$. |
| `dShift`, `dShift_eq_zero_iff`, `dShift_val_pos`, `familyC_block_delta`, `artinSchreier_equivariance` | Case (C): $d=0\iff m<ps$, $p(s+d)>m$, per-block $\Delta=[m>ps]$. |
| `cyc`, `cyc_mulVec_last`, `cyc_mulVec_lt`, `cyc_fixed_iff`, `cyc_fixed_charZero`, `cyc_fixed_charP` | Fixed vectors of the companion matrix over any commutative ring: constants $c$ with $pc=0$. |
| `trace_unit_iff`, `trace_threshold`, `jump_dvd_iff`, `hensel_binomial_bound`, `plateau_val` | Theorem 5 trace step for an abstract trace map; $\lfloor((p-1)(t+1)+1)/p\rfloor\le e\iff(p-1)t<pe$; integrality of $pe/(p-1)$; Hensel and Theorem 3 inequalities. |

**Not formalized** (proved in `paper.tex`): the untwisting construction and the linear description of $\eta_k$; unramified base change; the cohomological form of Theorem 1; lengths and $\mathbf v_V$; completions of $\mathbb Z[\sqrt d]$; the Kummer and Artin–Schreier fields and their valuations (only the resulting integrality conditions are formalized); Smith normal form, the existence of deep $P$-extensions (Shafarevich, Herbrand) and the ramification steps of Theorem 3; Hilbert's different formula, local class field theory and Hensel's lemma in Theorem 5.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks case (A) for $n\le4$ with the mass sums, case (B) for $p\le11$, the cyclotomic case over $\mathbb Q_3$ and the trace threshold for $p\le7$, case (C) for $p\le5$, $s,r\le3$, $m\le19$ (including a direct solve of $\sigma(v)=\rho(\sigma)v$ over truncated power series), and Theorem 4.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art

Yasuda (arXiv:1412.5260, Lemma 8.3) proved coincidence when $p\nmid\#G$, for actions defined over $k$ in equal characteristic, and for permutation actions. T. Yamamoto (arXiv:2107.03511) treats a different problem on the $v$-function. No example where the two weights differ was previously known (arXiv:2107.07073, Section 7).
