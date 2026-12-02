# Exact regularity threshold for uniformly positive quadratic stochastic operators

## Status

- **Problem:** R. N. Ganikhodzhaev, U. A. Rozikov, *Quadratic stochastic operators: results and open problems*, [arXiv:0902.4207v2](https://arxiv.org/abs/0902.4207), Problem 12; also R. Ganikhodjaev, F. Mukhamedov, U. Rozikov, IDAQP 14(2) (2011) 279–335, [doi:10.1142/S0219025711004365](https://doi.org/10.1142/S0219025711004365). Find the least $\alpha_m$ such that $P_{ij,k}>\alpha_m$ implies regularity of the QSO on $S^{m-1}$, for $m\ge3$.
- **Outcome:** Resolved. $\alpha_m=\frac{1}{2m}\bigl(1-\frac{1}{\sqrt{m+1}}\bigr)$ for every $m\ge3$; the threshold value itself still gives regularity.
- **Prior work:** Ganikhodzhaev–Sarymsakov (1988): $\alpha_m\le\frac1{2m}$. Y. Shmalo, [doi:10.5281/zenodo.24237325](https://doi.org/10.5281/zenodo.24237325) (2026): $\alpha_2=\frac14(3-\sqrt7)$, the lower bound $\alpha_m\ge\frac1{2m}(1-\frac1{\sqrt{m+1}})$ via a period-2 family (used here), and a non-matching upper bound. New here: the matching upper bound, including the closed case.
- **Lean 4 formalization:** [`lean/Conjectures/GanikhodjaevQsoRegularityThreshold.lean`](../../lean/Conjectures/GanikhodjaevQsoRegularityThreshold.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). Sufficiency and necessity for $m\ge3$ are fully formalized; see Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

$V(x)_k=\sum_{i,j}P_{ij,k}x_ix_j$ with $P_{ij,k}\ge0$, $P_{ij,k}=P_{ji,k}$, $\sum_kP_{ij,k}=1$; $V$ is regular if $\lim_nV^n(x)$ exists for all $x\in S^{m-1}$. Put $\lambda=1-m\alpha$, $\lambda_m^*=\frac12(1+\frac1{\sqrt{m+1}})$, $s_m=\frac1{\sqrt{m+1}+1}$, and
$$\Phi_s(u,v)=\max\Bigl(\|u-v\|_1,\ 4s\max_k\frac{|u_k-v_k|}{u_k+v_k}\Bigr).$$

**Theorem.** Let $m\ge3$.
1. If $\alpha_m<\alpha\le\frac1m$ and all $P_{ij,k}\ge\alpha$, then $V$ maps $S^{m-1}$ into $S_\alpha=\{x:x_k\ge\alpha\}$ and $\Phi_{s_m}(Vu,Vv)\le q\,\Phi_{s_m}(u,v)$ on $S_\alpha$ with $q=\max\bigl(2\lambda(1-s_m),\,1-\frac{\alpha-\lambda s_m^2}{1-(m-1)\alpha},\,\frac{\lambda}{\lambda+2\alpha}\bigr)<1$.
2. If all $P_{ij,k}\ge\alpha_m$, then $V$ is $\Phi_{s_m}$-nonexpansive and $V^2$ strictly contractive on $S_{\alpha_m}$; $V$ has a unique fixed point in $S^{m-1}$ attracting every trajectory.
3. For $0<\alpha<\alpha_m$ the QSO $P_{ij,k}=\alpha+\lambda[k=t(i,j)]$ of Shmalo has $\min P=\alpha$ and a period-2 orbit, so it is not regular.

Parts 1–2 hold for every $m\ge1$. For $m=2$ they give regularity above $\frac14(1-\frac1{\sqrt3})<\frac12(3-\sqrt7)$, so the value $\alpha_2=\frac12(3-\sqrt7)$ in Theorem 7(2) of the source is not the least threshold; the exact value $\frac14(3-\sqrt7)$ is Shmalo's.

## Proof outline

1. $V(x)_k=\alpha+\sum Q_{ij,k}x_ix_j$ with $Q=P-\alpha\ge0$, $\sum_kQ_{ij,k}=\lambda$.
2. $\Phi_s$ is a metric (triangle inequality for $|a-c|/(a+c)$ by clearing denominators), continuous on $S_\alpha$, and $\ell^1\le\Phi_s\le(1+2s/\alpha)\ell^1$.
3. With $\beta=\Phi_s(u,v)/(4s)$: $|u_i-v_i|\le\beta(u_i+v_i)$ and $\|u-v\|_1\le4s\beta$. Pair inequalities $|a+b|\le|a|+|b|-2(a^+b^-+a^-b^+)$ and $a+b-1-\beta^2ab\le(1-\beta^2)a^+b^+$ on $[-1,1]^2$ give the $\ell^1$ bound $2\lambda(1-s)\Phi_s$ and the Thompson bound.
4. At $s=s_m$: $\lambda_m^*s_m^2=\alpha_m$ and $2\lambda_m^*(1-s_m)=1$, so $\alpha\ge\alpha_m$ gives $q\le1$ and, via the strict cases, strict contraction of $V^2$; an Edelstein-type argument on the compact set $S_\alpha$ gives convergence.
5. Below $\alpha_m$, $(m+1)(2\lambda-1)^2>1$ makes the discriminant of $\lambda t^2-(2\lambda-1)t+\alpha$ positive; its roots give the 2-cycle $(y_1,y_2,c,\alpha,\dots)\leftrightarrow(y_2,y_1,c,\alpha,\dots)$.

## Scope

Formalized in Lean (namespace `GanikhodjaevQsoRegularityThreshold`; indices are 0-based, `m = n + 3` in the necessity part):

| Declaration | Statement |
|---|---|
| `simplex`, `simplexAlpha`, `IsHeredity`, `qso`, `IsRegular` | $S^{m-1}$, $S_\alpha$, coefficients with $P_{ij,k}\ge\alpha$ (QSO: `IsHeredity 0`), $V$, regularity. |
| `sum_sum_mul`, `simplexAlpha_subset`, `isHeredity_mono`, `mul_le_one_of_isHeredity` | Double-sum factorization; $S_\alpha\subseteq S^{m-1}$ for $\alpha\ge0$; monotonicity in $\alpha$; $m\alpha\le1$. |
| `qso_sum`, `alpha_le_qso`, `qso_mem_simplexAlpha`, `qso_mem_simplex`, `qso_pos` | $V$ maps $S^{m-1}$ into $S_\alpha$ (into $S^{m-1}$ for a QSO; positive interior for $\alpha>0$). |
| `le_one_sub_of_mem`, `iterate_mem`, `continuous_qso`, `isCompact_simplexAlpha` | $x_k\le1-(m-1)\alpha$ on $S_\alpha$; $S_\alpha$ invariant; $V$ continuous; $S_\alpha$ compact. |
| `alphaStar`, `lambdaStar`, `sStar`, `sqrt_facts`, `alphaStar_eq` | $\alpha_m$, $\lambda_m^*$, $s_m$; $\alpha_m=1/(2\sqrt{m+1}(\sqrt{m+1}+1))$. |
| `alphaStar_pos`, `one_sub_mul_alphaStar`, `lambdaStar_mul_sStar_sq`, `two_mul_lambdaStar_mul`, `lambdaStar_quadratic` | $\alpha_m>0$; $1-m\alpha_m=\lambda_m^*$; $\lambda_m^*s_m^2=\alpha_m$; $2\lambda_m^*(1-s_m)=1$; $4(m+1)\lambda^{*2}-4(m+1)\lambda^*+m=0$. |
| `alphaStar_lt_half`, `sStar_pos`, `sStar_le_half`, `alphaStar_three` | $\alpha_m<\frac1{2m}$; $0<s_m\le\frac12$; $\alpha_3=\frac1{12}$. |
| `alphaTwo`, `alphaTwo_root`, `alphaStar_two_lt` | $\alpha_2=\frac14(3-\sqrt7)$ is a root of $8\alpha^2-12\alpha+1$; $\frac14(1-\frac1{\sqrt3})<\frac12(3-\sqrt7)$. |
| `ratio`, `tau`, `l1`, `phi` | $\frac{\lvert a-b\rvert}{a+b}$, $\tau$, $\ell^1$, $\Phi_s$. |
| `ratio_comm`, `ratio_self`, `ratio_triangle`, `ratio_le_of_bounds` | Symmetry, vanishing, triangle inequality; $\frac{\lvert a-b\rvert}{a+b}\le\frac{U-L}{U+L}$ on $[L,U]$. |
| `ratio_le_tau`, `tau_nonneg`, `tau_le_iff`, `tau_lt_iff`, `tau_comm`, `tau_self`, `tau_triangle` | $\tau$ as a maximum; metric axioms of $\tau$. |
| `l1_nonneg`, `l1_comm`, `l1_self`, `l1_triangle`, `abs_le_l1`, `l1_pos`, `dist_le_l1` | $\ell^1$ facts; sup-distance $\le\ell^1$. |
| `l1_le_phi`, `tau_le_phi`, `phi_nonneg`, `phi_comm`, `phi_self`, `phi_pos`, `phi_eq_zero_iff`, `phi_triangle`, `phi_le_l1` | $\Phi_s$ is a metric on the positive orthant, equivalent to $\ell^1$ on $S_\alpha$. |
| `continuousOn_max_of`, `continuousOn_tau`, `continuousOn_ratio`, `continuousOn_phi` | Continuity of $\Phi_s$ on $S_\alpha\times S_\alpha$. |
| `pp`, `np`, `pp_nonneg`, `pp_of_nonneg`, `pp_of_nonpos`, `np_of_nonneg`, `np_of_nonpos`, `pp_sub_np`, `pp_add_np`, `sum_pp_np` | Positive/negative parts; $\sum d^\pm=\ell/2$ when $\sum d=0$. |
| `four_quadrant`, `pair_l1`, `pair_l1_strict` | The pointwise pair inequalities (Lemma 2 of the paper). |
| `sum_bound_eq`, `sum_pair_l1`, `sum_pair_l1_strict` | $\beta\sum_{i,j}\lvert u_iu_j-v_iv_j\rvert\le2\beta\ell-\ell^2/2$, strict if $u\ne v$ in the open ball. |
| `qso_sub_eq`, `qso_add_eq`, `row_sum_sub`, `l1_qso_le` | $V(u)_k\mp V(v)_k$ in terms of $Q$; $\ell(Vu,Vv)\le\lambda\sum\lvert u_iu_j-v_iv_j\rvert$. |
| `thompson_one_side`, `coord_le_beta`, `coord_lt_beta`, `beta_eq` | One-sided Thompson estimate; $\lvert u_i-v_i\rvert\le\beta(u_i+v_i)$. |
| `l1_contraction`, `l1_contraction_strict` | $\ell(Vu,Vv)\le2\lambda(1-s)\Phi_s(u,v)$ and its strict form (Lemma 3). |
| `qTau`, `qConst`, `qTau_nonneg`, `qConst_nonneg`, `scaled_tau_le`, `scaled_tau_lt` | Contraction factors. |
| `tau_contraction`, `phi_contraction` | Thompson estimate (Lemma 4); $\Phi_s(Vu,Vv)\le q\,\Phi_s(u,v)$. |
| `qConst_le_one`, `qConst_lt_one`, `phi_qso_le_self`, `phi_qso_sq_lt` | $q\le1$ (resp. $<1$); nonexpansive $V$; strictly contractive $V^2$. |
| `tendsto_of_sq_strict` | Edelstein-type convergence on a compact set. |
| `threshold_params`, `threshold_params_strict` | $\lambda s_m^2\le\alpha$, $2\lambda(1-s_m)\le1$ for $\alpha\ge\alpha_m$ (strict for $\alpha>\alpha_m$). |
| `uniform_contraction`, `geometric_rate` | Theorem part 1: uniform factor $q<1$ for $\alpha>\alpha_m$; geometric convergence. |
| `regular_of_alphaStar_le`, `isRegular_of_alphaStar_le` | Theorem part 2 (all $m\ge1$, $\alpha\ge\alpha_m$): unique attracting fixed point; regularity. |
| `theorem7_two_not_least` | For $m=2$ some $a<\frac12(3-\sqrt7)$ already forces regularity. |
| `not_regular_of_two_cycle` | A period-2 orbit $u\ne v$ excludes regularity. |
| `cycTarget`, `cycTarget_comm`, `cycTarget_le`, `cycTarget_zero_zero`, `cycTarget_zero_one`, `cycTarget_one_zero`, `cycTarget_one_one`, `cycTarget_zero_A`, `cycTarget_one_A`, `cycTarget_A_zero`, `cycTarget_A_one`, `cycTarget_A_A` | Offspring map of Shmalo's family and its values. |
| `cycP`, `sum_indicator`, `cycP_isHeredity` | The family $P_{ij,k}=\alpha+\lambda[k=t(i,j)]$ satisfies `IsHeredity α`. |
| `cycVec`, `sum_split`, `cycVec_zero`, `cycVec_one`, `cycVec_two`, `cycVec_rest`, `cycVec_sA`, `cycVec_sum`, `cycVec_nonneg` | Orbit points $(a,b,c,\alpha,\dots,\alpha)$. |
| `cycSum`, `qso_cycP`, `cycSum_zero`, `cycSum_one`, `cycSum_ge_three`, `qso_cycVec` | Coordinates of $V$ for the family; $V(a,b,c,\alpha,\dots)=(b,a,c,\alpha,\dots)$ under $\lambda(a+b)=2\lambda-1$, $\lambda ab=\alpha$. |
| `not_regular_below` | Theorem part 3: for $0<\alpha<\alpha_m$, $m\ge3$, explicit non-regular QSO with $\min P=\alpha$ and a 2-cycle in $S_\alpha$. |
| `exists_not_regular_above`, `alphaStar_isLeast` | For $a<\alpha_m$ a non-regular QSO with all $P>a$; $\alpha_m$ is the least threshold (`IsLeast`). |

Proved in `paper.tex` and checked by `verify.py` only: the exact value $\alpha_2=\frac14(3-\sqrt7)$ for $m=2$ (Shmalo's result; Lean proves only the root identity and that $\frac12(3-\sqrt7)$ is not least), and the $m=2$ 2-cycle example at $\alpha=\frac2{23}$.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the identities for $\alpha_m,\lambda_m^*,s_m$ to 60 digits ($m\le30$); the pair and triangle inequalities on grids; exact rational 2-cycles within $10^{-4}$ of $\alpha_m$ for $3\le m\le15$ using the Lean offspring map; contraction bounds on all 729 extreme QSOs for $m=3$ at $\alpha=\frac1{12}+0.005$ and $\alpha=\frac1{12}$; random QSOs for $m\le12$; the extremal operator at $\alpha_m$; and the $m=2$ example in exact arithmetic.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
