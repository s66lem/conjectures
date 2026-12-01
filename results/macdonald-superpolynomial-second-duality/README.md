# Second duality for Macdonald superpolynomials

## Status

- **Problem:** L. Alarie-Vézina, O. Blondeau-Fournier, P. Desrosiers, L. Lapointe, P. Mathieu, *Symmetric functions in superspace: a compendium of results and open problems*, [arXiv:1903.07777v1](https://arxiv.org/abs/1903.07777), Section 4.6.2, conjecture at `Comp_supersym.tex` L2499–2522 (originally from O. Blondeau-Fournier's 2015 thesis; catalog ID `ARXP-30070`): $\widehat\rho_{q,t}(P_\Lambda(q,t)) = t^{|\Lambda'^{a}|}\,Q_{\Lambda'}(t,q)$.
- **Outcome:** **Proved with a sign correction.** The identity holds with the factor $(-1)^{\binom m2}$, where $m$ is the fermionic degree. As printed, without the sign, it fails for every $\Lambda$ with $m\equiv 2,3 \pmod 4$. The smallest case is $\Lambda=(1,0;)$.
- **Lean 4 formalization:** [`lean/Conjectures/MacdonaldSuperpolynomialSecondDuality.lean`](../../lean/Conjectures/MacdonaldSuperpolynomialSecondDuality.lean) (Lean `v4.33.1` + Mathlib, about 2500 lines, no `sorry`). Every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`. The [hypotheses section](#hypotheses-of-the-lean-theorems) gives the exact scope.
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic over $\mathbb Q(q,t)$ and $\mathbb Q$).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Conventions follow arXiv:1903.07777v1. $\langle p_\Lambda,p_\Omega\rangle_{q,t}=(-1)^{\binom m2}z_\Lambda(q,t)\delta_{\Lambda\Omega}$, $b_\Lambda=(-1)^{\binom m2}\langle P_\Lambda,P_\Lambda\rangle_{q,t}^{-1}$, $Q_\Lambda=b_\Lambda P_\Lambda$, and $\widehat\rho_{q,t}$ acts on power sums as in Eq. (4.94) of the compendium. Let $(q,t)$ be generic.

**Theorem 1.** For every superpartition $\Lambda$ of fermionic degree $m$:

$$\widehat\rho_{q,t}(P_\Lambda(q,t)) = (-1)^{\binom m2}\, t^{|\Lambda'^{a}|}\, Q_{\Lambda'}(t,q),\qquad \widehat\rho_{q,t}(Q_\Lambda(q,t)) = (-1)^{\binom m2}\, q^{-|\Lambda^{a}|}\, P_{\Lambda'}(t,q).$$

**Proposition (refutation of the printed form).** Take $\Lambda=(1,0;)$. Then $\mathrm{SPar}(1|2)=\{\Lambda\}$ and $P_\Lambda=\tilde p_1\tilde p_0$. Also $\langle P_\Lambda,P_\Lambda\rangle_{t,q}=-t$, so $t\,Q_\Lambda(t,q)=+\tilde p_1\tilde p_0$. But $\widehat\rho_{q,t}(\tilde p_1\tilde p_0)=-\tilde p_1\tilde p_0$.

**Lemmas.**
- $\widehat\rho_{q,t}(g_\Lambda(q,t))=q^{-|\Lambda^{a}|}e_\Lambda$, and $\widehat\rho_{t,q}\circ\widehat\rho_{q,t}=\mathrm{id}$.
- $\widehat\rho_{q,t}(e_\Lambda)=t^{|\Lambda^{a}|}g_\Lambda(t,q)$.
- $\widehat\rho_{q,t}=\widehat\omega_{q,t}\circ \mathsf T_{q^{-1}}^{\perp_{q,t}}$.

**Corollary 2.** $b_\Lambda(q^{-1},t^{-1})/b_\Lambda(q,t)=q^{|\Lambda|+|\Lambda^{a}|}\,t^{|\Lambda'^{a}|-|\Lambda|}$.

## Proof outline

1. Write $\widehat\rho_{q,t}(\tilde p_r)=\sum_a(-1)^a\tilde p_a[u^{r-a}]\beta_q(u)$ with $\beta_q=\exp\sum_k(-1)^{k-1}(1-q^k)u^kp_k/k$. Applying $\widehat\rho_{q,t}$ to the generating series $G(y,\phi;q,t)$ gives $E(y,0)+\phi\sum_n(q^{-1}y)^n\tilde e_n$, which is Lemma 1. The two exponentials cancel under $\widehat\rho_{t,q}\circ\widehat\rho_{q,t}$, which gives the involution.
2. $\widehat\omega_{q,t}$ is diagonal on $p_\Lambda$. It is adjoint between $\langle\cdot,\cdot\rangle_{t,q}$ and $\langle\cdot,\cdot\rangle_{q,t}$, and $\widehat\omega_{t^{-1},q^{-1}}\widehat\omega_{q,t}=(q/t)^n$ on degree $n$. Comparing on the basis $g_\Lambda(q,t)$ gives Lemma 4.
3. First duality: expand $P_\Lambda$ in $e_{\Omega'}$, which is triangular by the elementary–monomial triangularity. Conjugation reverses dominance. The $\widehat\omega_{q,t}P_\Lambda$ are orthogonal for $\langle\cdot,\cdot\rangle_{t^{-1},q^{-1}}$. Downward induction then forces $\widehat\omega_{q,t}P_\Lambda\propto Q_{\Lambda'}(t^{-1},q^{-1})$, with the constant read off at $m_{\Lambda'}$.
4. Theorem 1: Lemma 4, adjointness, first duality, and parameter inversion show that $\widehat\rho_{q,t}P_\Lambda$ pairs to zero with every $P_\Gamma(t,q)$ for $\Gamma\ne\Lambda'$. Pairing with $m_{\Lambda'}$ through the $e$-expansion and Lemma 2 gives the constant $(-1)^{\binom m2}t^{|\Lambda'^{a}|}$. Comparing this constant with the pairing formula gives Corollary 2.

## Hypotheses of the Lean theorems

The base ring is formalized from scratch. $\mathsf A=\bigwedge(\mathbb N\to_0F)\otimes_F F[X_0,X_1,\dots]$ over any field $F$ of characteristic 0. The odd generators are the $\tilde p_r$ and $X_k=p_{k+1}$; $\widehat\rho_{q,t}$ and $\widehat\omega_{q,t}$ are algebra automorphisms; the scalar product is defined in the power-sum basis. "Generic" means $q,t\neq0$ and $q,t$ are not roots of unity; the indeterminates of $\mathbb Q(q,t)$ satisfy this.

Theorem 1, Corollary 2 and the sign failure are proved for a structure `MacdonaldSector q t n m`. It packages, for one sector $\mathsf A[n|m]$ and the orbit $\{(q,t),(t,q),(q^{-1},t^{-1}),(t^{-1},q^{-1})\}$:

| Field | Content | Source |
|---|---|---|
| `mB`, `mB_span`, `mB_dual` | a spanning family $m_\Lambda$ of $\mathsf A[n\vert m]$ with $\langle g_\Gamma(x,y),m_\Omega\rangle_{x,y}=(-1)^{\binom m2}\delta_{\Gamma\Omega}$ | Cauchy duality, compendium Eq. (4.78) |
| `elem_tri` | $e_{\Lambda'}=(-1)^{\binom m2}m_\Lambda+\sum_{\Omega<\Lambda}a_{\Lambda\Omega}m_\Omega$ | Lemma 5 of `paper.tex` |
| `P_tri`, `P_orth` | $P_\Lambda(x,y)=m_\Lambda+$ lower terms, and the $P_\Lambda(x,y)$ are pairwise orthogonal | definition of $P_\Lambda$ (existence: [BF2]) |
| `P_inv` | $\mathsf T_xP_\Lambda(x,y)=x^{\lvert\Lambda^{a}\rvert}P_\Lambda(x^{-1},y^{-1})$ | parameter inversion, compendium Eq. (4.70) |

The first duality ([BF2, Thm 18]) is **not** a hypothesis. It is derived as `MacdonaldSector.firstDuality`. Lemma 4 is likewise derived (`lemma4`, `rhoHat_eq_omegaHat_TqAdj`). In this formalization, $\mathsf T_c$ is defined on $\mathsf A[n|m]$ as diagonal in the basis `mB`. `verify.py` checks every field for $m\le4$ (Cauchy duality for $m\le3$).

## Lean coverage

| Declaration | Statement |
|---|---|
| `SA`, `pt`, `pB`, `bA`, `ip`, `zW` | ring $\mathsf A$, generators, power-sum basis, $(q,t)$-scalar product |
| `subst`, `rhoHat`, `omegaHat`, `beta`, `expS` | automorphisms; $\exp$ of power series via the log-derivative recursion |
| `rhoHat_gT`, `rhoHat_gE`, `rhoHat_gB` | Lemma 1 |
| `rhoHat_involutive`, `rhoHat_rhoHat`, `rhoHat_eT`, `rhoHat_eB` | Lemma 2 |
| `omegaHat_adjoint`, `omegaHat_adjoint_inv`, `omegaHat_inv_comp`, `omegaHat_gB` | Lemma 3 and $\widehat\omega(g_\Lambda)=e_\Lambda$ |
| `SPar`, `SPar.conj`, `SPar.conj_conj`, `SPar.spars`, `SPar.conj_lt_conj` | superpartitions as diagram pairs; conjugation reverses dominance |
| `Asec`, `gB_mem`, `eB_mem`, `mul_mem_Asec` | bigrading |
| `MacdonaldSector.lemma4`, `MacdonaldSector.rhoHat_eq_omegaHat_TqAdj` | Lemma 4 |
| `MacdonaldSector.firstDuality` | first duality |
| `MacdonaldSector.secondDuality_P`, `MacdonaldSector.secondDuality_Q` | Theorem 1 |
| `MacdonaldSector.normInversion` | Corollary 2 |
| `MacdonaldSector.signlessFails`, `fsign_eq_neg_one` | printed form fails for every $\Lambda$ with $m\equiv2,3\pmod4$ |
| `refutation_explicit`, `refutationSector`, `L10` | explicit computation at $\Lambda=(1,0;)$ |

Not formalized (proved in `paper.tex`, checked in `verify.py`): Lemma 5 (combinatorial triangularity of $e_{\Lambda'}$), Cauchy duality, existence of $P_\Lambda$, and parameter inversion. These are the `MacdonaldSector` fields.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py`. It checks Theorem 1, both forms, and Corollary 2 symbolically over $\mathbb Q(q,t)$ for 16 superpartitions. It checks every lemma, Theorem 1, Corollary 2 and the hook-length norm formula for 102 superpartitions ($m\le4$) at two rational points. It also runs a Grassmann-coordinate check with $N=4$ and a check that the Lean definitions match the compendium formulas.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art

Checked in November 2026: arXiv and full text of later papers by Lapointe, Blondeau-Fournier, Mathieu, Desrosiers, González, Concha, Galakhov–Morozov–Tselousov and Hattori–Yagi–Yanagida (2015–2026), MathOverflow, and the problem catalog. González–Lapointe (arXiv:1808.04941) treats only the first duality. No proof, counterexample or sign correction of the second duality was found.
