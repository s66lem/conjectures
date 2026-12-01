# Bombieri–Weyl ED degree of the secant variety of a rational normal curve

## Status

- **Problem:** *Geometry of tensors: open problems and research directions* (AGATES kickoff workshop, arXiv:2304.10570), Part 2, Problem 14: determine $\mathrm{EDdeg}(\sigma_2(v_d(\mathbb P^1)))$ for the Bombieri–Weyl (Frobenius) inner product.
- **Outcome:** Solved. For every $d\ge4$, $\mathrm{EDdeg}_{\mathrm{BW}}(\sigma_2(v_d(\mathbb P^1)))=(3d^2-9d+2)/2$.
- **Lean 4 formalization:** [`lean/Conjectures/AgatesBombieriWeylEDDegree.lean`](../../lean/Conjectures/AgatesBombieriWeylEDDegree.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on a subset of `propext`, `Classical.choice`, `Quot.sound`). The Lean file covers the algebraic and combinatorial ingredients, not the geometric reduction; see Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $X_d=\sigma_2(v_d(\mathbb P^1))\subset\mathbb P^d$ and let $\mu_d=3\binom{d-2}{2}$. For $d\ge4$:

- $\mathrm{EDdeg}_{\mathrm{BW}}(X_d)=\frac{3d^2-9d+2}{2}$: $7,16,28,43,61,82,106,\dots$ for $d=4,5,6,\dots$;
- $\mathrm{gEDdeg}(X_d)=\frac{9d^2-39d+38}{2}$ (generic inner product; known, see Prior art);
- the defect $3(d-2)(d-3)=2\mu_d$ is concentrated at the two isotropic quadrics $(x\pm iy)^2$, each of local length $\mu_d$.

## Proof outline

1. With $u=x+iy$, $v=x-iy$ the Bombieri–Weyl Gram matrix is anti-diagonal. A smooth point $g$ has a unique quadric $Q$ with $Q(\partial)g=0$ and $T_g\widehat X_d=(Q^2S^{d-4})^\perp$, so critical points are solutions of $L(Q)R=\rho_f(Q)$ with $L=M_Q^{T}JM_{Q^2}$.
2. The maximal minors of $[L\mid\rho_f]$ define a finite subscheme of $\mathbb P^2=\mathbb P(S^2\mathbb C^2)$ of Porteous degree $[h^2](1-3h)^{-(d-3)}(1-h)^{-1}=\frac{9d^2-39d+38}{2}$. It is reduced away from the two points $[u^2]$, $[v^2]$ where $L$ drops rank, and these are the only such points.
3. At $[u^2]$, $L$ is weighted homogeneous for $\mathrm{wt}(b,c)=(1,2)$. A weighted degeneration reduces the local ring to $\mathbb C[[b,c]]/I_2(M_{\mathrm{bot}})$. A strict-convexity argument shows this ring is finite, and the graded Hilbert–Burch resolution gives its length $3\binom{d-2}{2}$.

## Scope

| Lean declaration | Statement |
|---|---|
| `polar1`, `polar2`, `polar3`, `gEDdeg`, `porteousDeg`, `mu`, `bwEDdeg` | The polar degrees, their sum, the Porteous count, $\mu_d$, and $\mathrm{gEDdeg}-2\mu_d$. |
| `choose_two_aux` | $2\binom m2+m=m^2$. |
| `porteousDeg_eq_gEDdeg` | Porteous count equals $\delta_1+\delta_2+\delta_3$ ($d\ge3$). |
| `two_mul_gEDdeg`, `two_mul_mu`, `two_mul_mu_le_gEDdeg`, `two_mul_bwEDdeg`, `gEDdeg_sub_bwEDdeg` | $2\,\mathrm{gEDdeg}=9d^2-39d+38$, $2\mu_d=3(d-2)(d-3)$, $2\,\mathrm{bwEDdeg}=3d^2-9d+2$, defect $=2\mu_d$. |
| `bwEDdeg_table`, `gEDdeg_table` | Values for $d=3,\dots,12$. |
| `one_sub_three_X_pow`, `porteous_chern_inverse` | $1+(3(d-3)+1)h+\mathrm{porteousDeg}(d)\,h^2$ inverts $(1-3h)^{d-3}(1-h)$ modulo $h^3$. |
| `hilbertNum`, `hilbertPoly`, `hilbert_series_identity`, `sum_range_sub_aux`, `hilbertPoly_eval_one` | $(1-t)(1-t^2)H_d=N_d$ for the explicit $H_d=\sum_{i<d-3}\sum_{j\le 2(d-3)-i}t^{2i+j}$, and $H_d(1)=\mu_d$. |
| `qc`, `q2c`, `bwWeight`, `Lent`, `rhs` | Entries of $L(Q)=M_Q^{T}JM_{Q^2}$ and $\rho_f=M_Q^{T}Jf$ in the chart $Q=u^2+buv+cv^2$. |
| `qc_scale`, `q2c_scale`, `Lent_weighted_homogeneous` | $L_{ij}(tb,t^2c)=t^{d-i-j}L_{ij}(b,c)$. |
| `Lent_eq_zero_of_lt`, `Lent_antidiag` | $L_{ij}=0$ for $i+j>d$; $L_{ij}=\binom di^{-1}$ for $i+j=d$. |
| `Lent_origin_eq_zero_of_lt`, `Lent_origin_rank_drop`, `rhs_origin` | At $[u^2]$: $L_{ij}=0$ for $i+j<d$ (so columns $0,1$ vanish and the rank drops), and $\rho_i=\binom di^{-1}f_{d-i}$. |
| `Lent_four_one`, `Lent_four_two`, `d4_isolated` | For $d=4$: $L_{10}=b(b^2+8c)/6$, $L_{20}=\frac23(b^2+2c)$, common zero only at $0$. |
| `base_locus_distinct_roots` | The distinct-root case of the base-locus theorem. |
| `isolated_case_c_zero`, `isolated_case_double_root`, `isolated_case_distinct_roots`, `eq_of_normSq_eq` | The three cases of the isolatedness theorem for $M_{\mathrm{bot}}$, including the strict-convexity step. |
| `apolar_coeff_identity` | The monomial identity behind the apolar adjoint formula. |

**Not formalized** (proved in `paper.tex`, checked numerically in `verify.py`): the catalecticant description of $X_d$ and its tangent spaces; the reduction to the degeneracy locus and the reduction of the kernel argument to the three cases; Porteous's formula and generic smoothness; the Schur-complement elimination and row reduction; the Hilbert–Burch theorem, Cohen–Macaulayness and the flatness argument identifying $\mu_d$ with $H_d(1)$; the polar-degree integrals.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks with exact arithmetic the apolar identity and the isotropic pairing, the tangent spaces on both orbits ($4\le d\le9$), the rank pattern and weights of $L$ and the colength $\mu_d$ of the full and limit ideals over two primes ($4\le d\le12$), the total degree $13$ and the two triple points for $d=4$ via resultants, the explicit $H_d$ and the Chern-class inverse ($3\le d\le39$), and agreement with published values. It also finds all $7,16,28$ critical points for $d=4,5,6$ by direct Newton solves in the parametrization $\alpha(x+sy)^d+\beta(x+ty)^d$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint with complete proofs.

## Prior art

Ottaviani–Spaenlehauer–Sturmfels (SIAM J. Matrix Anal. Appl. 35 (2014), Theorem 3.7, Corollary 3.9) proved $\mathrm{gEDdeg}(X_d)=(9d^2-39d+38)/2$. Their Table 4.1 lists the Bombieri–Weyl values $7,16,28,43,61$ for $d=4,\dots,8$ (weights $\Theta_n$, $n=d+1$), computed by Gröbner bases. arXiv:2306.13464 also gives $7$ for $d=4$, and arXiv:2610.06538 lists the general secant case as open. All of these values agree with the formula here. A search found no closed formula for all $d$.

## Notes on the source argument

The proof follows the source argument. The changes are editorial:

- The generic ED degree is attributed to Ottaviani–Spaenlehauer–Sturmfels, and the published small-$d$ values are cited.
- The weighted family in the degeneration step is stated with the identity relating its minors to those of $\widetilde T$ at $(tb,t^2c)$. The flatness step uses this identity.
- The use of the Draisma–Horobeț–Ottaviani–Sturmfels–Thomas sum formula is stated with its transversality hypothesis, which holds for a general inner product.
- The isolatedness case with distinct roots is written in the variables $A=2r_1$, $B=2r_2$, $S=r_1+r_2$, which avoids dividing by $r_1$. This is the form that is formalized.
