# Almost conjugate finite subgroups of Sp(3), G₂ and SU(3)

## Status

- **Problem:** E. A. Lauret and B. Linowitz, *The spectral geometry of hyperbolic and spherical manifolds: analogies and open problems*, New York J. Math. 30 (2024), 682–721 ([arXiv:2305.10950](https://arxiv.org/abs/2305.10950)), Question 7.5: are there almost conjugate, non-conjugate subgroups in $\mathrm{SU}(3)$ (resp. $\mathrm{Sp}(2)\simeq\mathrm{Spin}(5)$, $\mathrm{Sp}(3)$, $G_2$)? Theorem 1.16 of the paper leaves $\mathrm{SU}(3)$, $\mathrm{Sp}(2)$, $G_2$ as possible exceptions; its proof for $\mathrm{Sp}(n)$ covers $n\ge4$.
- **Outcome:** $\mathrm{Sp}(3)$: yes (Theorem A). $G_2$: yes (Theorem B). $\mathrm{SU}(3)$: no (Theorem C). $\mathrm{Sp}(2)$: open.
- **Lean 4 formalization:** [`lean/Conjectures/LauretLinowitzIsospectral.lean`](../../lean/Conjectures/LauretLinowitzIsospectral.lean) (Lean `v4.33.1` + Mathlib; every public theorem depends only on `propext`, `Classical.choice`, `Quot.sound`). Theorem A is formalized completely; for Theorems B and C see Scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Finite subgroups $H_1,H_2\le K$ are almost conjugate in $K$ if some bijection $\varphi\colon H_1\to H_2$ has $\varphi(h)$ conjugate to $h$ in $K$ for every $h$.

**Theorem A.** In $\mathrm{Sp}(3)$, $H_1=\{\mathrm{diag}(z_1,z_2,z_1z_2):z_i\in\langle i\rangle\}\cong C_4\times C_4$ and $H_2=\{\mathrm{diag}(q,q\varepsilon,\varepsilon):q\in Q_8,\varepsilon=\pm1\}\cong Q_8\times C_2$ are almost conjugate and not isomorphic.

**Theorem B.** In the subgroup $N=2^3\cdot\mathrm{GL}_3(\mathbb F_2)\subset G_2$ of monomial octonion automorphisms, the preimages of a point stabilizer and a plane stabilizer ($\cong S_4$), of their $A_4$ and of their normal $V_4$ give almost conjugate pairs of orders 192, 96, 32 with centres of orders $(1,2)$, $(1,2)$, $(4,2)$.

**Theorem C.** Almost conjugate finite subgroups of $\mathrm{SU}(3)$ are conjugate in $\mathrm{SU}(3)$.

Since $\mathrm{Sp}(3)$ and $G_2$ are simply connected and the pairs are non-isomorphic, the quotients by a bi-invariant metric are strongly isospectral and not homotopy equivalent (Lauret–Linowitz, Proposition 7.4). Theorem C excludes this construction for $\mathrm{SU}(3)$; it does not decide whether $\mathrm{SU}(3)$ covers isospectral non-isometric manifolds by other means.

## Proof outline

1. **A.** Each element of $Q_8$ is conjugate in $\mathrm{Sp}(1)$ to $1$, $-1$ or $i$ by $1$, $j$, $\omega^{\pm1}$, $\omega^{\pm1}i$ with $\omega=\frac12(1+i+j+k)$; block permutation matrices permute diagonal entries. Both groups have class counts $1,3,6,6$ on the types $(1,1,1)$, $(-1,-1,1)$, $(i,i,1)$, $(-1,i,i)$.
2. **B.** Almost conjugacy lifts along any surjection $N\to Q$ by conjugating fibres with lifts of conjugators. $\mathrm{GL}_3(\mathbb F_2)$ has one class for each order $1,2,3,4$, so subgroups with equal order counts in $\{1,2,3,4\}$ have almost conjugate preimages. Non-isomorphism is read off from centres and commutator subgroups.
3. **C.** The Schur norm $\frac1{|H|}\sum|\mathrm{tr}\,h|^2$ separates abelian ($3,5,9$), reducible non-abelian ($2$) and irreducible ($1$) subgroups. Abelian: $H=\langle g,T[d]\rangle$ and Weyl conjugation. Reducible: the parities of $T_r=\frac1{|H|}\sum|\mathrm{tr}(h^r)|^2\equiv\gamma_r(\bar H)$ recover $\bar H$, then $S_{m/2}$, $U_1$, $S_6$ recover the twist. Irreducible: monomial Classes C/D are recovered from their torus parts and separated by trace-zero counts; each of the eight primitive groups is a single $\mathrm{SU}(3)$-class.

## Scope

Formalized in Lean (namespace `LauretLinowitzIsospectral`):

| Declaration | Statement |
|---|---|
| `AlmostConj`, `isConj_of_semiconj`, `exists_equiv_of_fiber_card`, `card_fiber_eq_count`, `fiber_card_eq_of_map_eq`, `almostConj_map` | Definition; equal fibre counts give a fibre-preserving bijection; almost conjugacy is preserved by injective homomorphisms. |
| `Sp1`, `Sp3`, `Q8`, `qI`, `qJ`, `qW`, `qWinv`, `ipow`, `qval`, `iotaH`, `iota` | `Sp3 = unitary (Matrix (Fin 3) (Fin 3) ℍ[ℝ])`; the embedding `QuaternionGroup 2 →* Sp(1)`. |
| `qI_re`, `qI_imI`, `qI_imJ`, `qI_imK`, `qJ_re`, `qJ_imI`, `qJ_imJ`, `qJ_imK`, `qW_re`, `qW_imI`, `qW_imJ`, `qW_imK`, `qWinv_re`, `qWinv_imI`, `qWinv_imJ`, `qWinv_imK` | Components of $i$, $j$, $\omega=\frac12(1+i+j+k)$, $\omega^{-1}$. |
| `qI_mul_qI`, `qJ_mul_qJ`, `qI_mul_qJ`, `qI_pow_four`, `unit_mem`, `qI_mem`, `qJ_mem`, `qW_mem`, `qWinv_mem`, `ipow_add`, `ipow_zero`, `ipow_one`, `ipow_two`, `ipow_three`, `ipow_mul_qJ`, `iotaH_mem`, `iota_coe`, `q8_cases`, `iota_injective` | Quaternion identities; `iota` is an injective homomorphism. |
| `canonQ`, `sp1_isConj`, `iota_isConj_canonQ` | Each element of $Q_8$ is $\mathrm{Sp}(1)$-conjugate to $1$, $-1$ or $i$. |
| `diag_mem`, `diagHom`, `diagHom_injective`, `permMat`, `permMat_mem`, `permMat_mul_diagonal`, `diagHom_isConj_perm`, `diagHom_isConj_of_forall`, `embQ8`, `embQ8_injective`, `embQ8_isConj_of_perm`, `S3list`, `cnt`, `kappa`, `embQ8_isConj_of_kappa` | $\mathrm{Sp}(1)^3\le\mathrm{Sp}(3)$; block permutations lie in $\mathrm{Sp}(3)$; entrywise conjugation and permutation give $\mathrm{Sp}(3)$-conjugacy (the "if" direction of Lemma A.1). |
| `D1`, `D2`, `T1`, `T2`, `sgn`, `sgn_mul`, `sgn_comm`, `sgn_injective`, `T1_injective`, `T2_injective`, `H1`, `H2`, `H1equiv`, `H2equiv`, `H1_iso`, `H2_iso`, `H1_card`, `H2_card`, `H1_comm`, `H2_not_comm`, `H1_not_iso_H2`, `H1_not_conj_H2` | $H_1\cong C_4\times C_4$, $H_2\cong Q_8\times C_2$, both of order 16; $H_1$ abelian, $H_2$ not; not isomorphic; not conjugate in $\mathrm{Sp}(3)$. |
| `kappa_multiset_eq`, `kappa_good1`, `kappa_good2`, `sp3_almost_conjugate`, `sp3_answer_yes` | Theorem A. |
| `conj_inv_conj`, `conj_conj_inv`, `almostConj_comap`, `almostConj_of_orders`, `lemmaB1_GL3F2`, `lemmaB1_in_ambient` | Lemma B.1: lifting along a surjection; the order-count criterion; the $\mathrm{GL}_3(\mathbb F_2)$ form with the class uniqueness for orders $1,2,3,4$ as a hypothesis; passage to an ambient group. |
| `pair_cases`, `sum_sq_of_sum_mul_eq_one`, `schur_norm_abelian`, `schur_norm_separation` | Step 1: if $\sum m_id_i=3$ then $\sum m_i^2\in\{3,5,9\}$, $=2$ or $=1$ according to the dimensions, and the cases are exhaustive. |
| `weylP`, `weylQ`, `weylP_mem`, `weylQ_mem`, `weylP_mul_diagonal`, `weylQ_mul_diagonal`, `closure_sup_map_conj` | Step 2: $P,Q\in\mathrm{SU}(3)$ permute diagonal entries; $w\langle g_1,K\rangle w^{-1}=\langle g_2,K\rangle$ when $wg_1w^{-1}=g_2$ and $w$ normalizes $K$. |
| `norm_add_sq_eq`, `adams_parity_identity`, `adams_parity` | Lemma C.1 given the integrality $c_r\in\mathbb Z$: $T_r=2+\gamma_r+2c_r$, hence $T_r\equiv\gamma_r\pmod 2$ when $\gamma_r\in\mathbb Z$. |
| `not_two_mul_add_eq_zero`, `torus_trace_zero`, `classC_classD_disjoint` | A trace-zero element of the maximal torus has distinct cube roots of unity as entries; the Class C/D order inequality. |

Proved in `paper.tex` and checked by `verify.py` only: the uniqueness of the $\mathrm{GL}_3(\mathbb F_2)$ classes of orders $1,2,3,4$; the octonion model of $N\subset G_2$ and the centre and commutator computations of Theorem B; the representation-theoretic inputs of Theorem C (Schur orthogonality, $c_r\in\mathbb Z$, the closed forms of $\gamma_r$, the structure $H=\langle g,T[d]\rangle$ of finite subgroups of the torus, the classification of Class B subgroups and their twists, Classes C and D, Blichfeldt's classification and the uniqueness of the eight primitive classes); and the geometric consequences via Lauret–Linowitz Proposition 7.4. The "only if" direction of Lemma A.1 is not needed and not formalized. $\mathrm{Sp}(2)\simeq\mathrm{Spin}(5)$ is open; the existence of non-Sunada isospectral quotients of $\mathrm{SU}(3)$ is not addressed.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the rational $\mathrm{Sp}(1)$ conjugators and the $Q_8$ model used in Lean; Theorem A in $6\times6$ complex form (orders, closure, symplecticity, characteristic-polynomial and canonical-class multisets, centres); the octonion model, $|N|=1344$, the three $G_2$ pairs and their invariants; and for $\mathrm{SU}(3)$ the $3\cdot A_6$ characters and automorphisms, the other primitive groups, Hessian trace-zero counts, Class D extensions, and the Class B invariants for all Class B subgroups up to order 480.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art

A search of arXiv, Zenodo and MathOverflow (December 2026) found no resolution of Question 7.5 for any of the four groups; the MathOverflow question by Lauret on almost conjugate subgroups of compact simple Lie groups had no answers. Larsen's work on element-conjugate homomorphisms concerns a stronger notion.
