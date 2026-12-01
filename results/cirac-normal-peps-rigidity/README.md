# Cirac–Garre-Rubio–Pérez-García Question 12: approximately equal normal PEPS

## Status

- **Problem:** Question 12 of J. I. Cirac, J. Garre-Rubio, D. Pérez-García, *Mathematical open problems in Projected Entangled Pair States*, [arXiv:1903.09439v2](https://arxiv.org/abs/1903.09439v2) (Rev. Mat. Complut. 32 (2019) 579–599), Section 3.1, source lines 1258–1264 (catalog ID `ARXP-30027`): if $\lVert \Psi_{\mathcal A}(L) - \Psi_{\mathcal B}(L) \rVert_2 \le \epsilon$ for all $L \ge L_0$, is there a local relation between $\mathcal A$ and $\mathcal B$? The authors note that no results were known and suggest the normal case as a first step.
- **Outcome:** For normal PEPS in every dimension $n \ge 1$: non-equivalent tensors have exponentially (volume-law) orthogonal normalized states, so a normalized bound $\epsilon < \sqrt 2$ along any sequence $L_j \to \infty$ forces local gauge equivalence up to a scalar $\lambda$; $\sqrt 2$ is sharp. In 2D the residual phase $\lambda/\lvert\lambda\rvert = e^{i\theta}$ satisfies $\theta = 0$ when $\epsilon < 2\sin(\pi/5) = \sqrt{(5-\sqrt5)/2}$ and $\theta \in \{0, 2\pi/5, 8\pi/5\}$ when $\epsilon < \sqrt 2$, with $2\sin(\pi/5)$ attained. For general PEPS the answer is negative: $\mathcal A = \mathcal B \oplus c\,\mathcal C$ with arbitrary $\mathcal C$ satisfies the bound with $\epsilon = 2^{-L^n}$; deciding the condition is undecidable in 2D.
- **Lean 4 formalization:** [`lean/Conjectures/CiracNormalPEPSRigidity.lean`](../../lean/Conjectures/CiracNormalPEPSRigidity.lean) (Lean `v4.33.1` + Mathlib; standard axioms `propext`, `Classical.choice`, `Quot.sound` only). It covers the linear-algebra core of Theorem 1, the thresholds of Theorem 2, the phase rigidity in full, and the counterexamples of Theorem 3(a). The tensor-network geometry and the fundamental theorem of normal PEPS are proved in the paper or cited (see below).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

$\mathcal A \in \mathbb C^d \otimes (\mathbb C^D)^{\otimes 2n}$ is a translation-invariant PEPS tensor on the torus $T_L^n = (\mathbb Z/L)^n$, $\Gamma_R(\mathcal A)$ the boundary-to-bulk map of a region $R$, $\mathcal G_R(\mathcal A)$ its image, and $\mathcal A$ is normal if $\Gamma_{[1,m]^n}(\mathcal A)$ is injective for some $m$ (least such $m$: $i(\mathcal A)$). Let $m_0 = \max(i(\mathcal A), i(\mathcal B))$, $k = 3m_0$, $M = \Gamma_{[1,k]^n}(\mathcal B)$.

**Theorem 1.** For normal $\mathcal A, \mathcal B$ exactly one holds: (i) $\mathcal A$ and $\mathcal B$ are locally gauge-equivalent up to $\lambda \in \mathbb C^\times$; (ii) $\mathcal G_k(\mathcal B) \not\subseteq \mathcal G_k(\mathcal A)$, and for any unit $v \in \mathcal G_k(\mathcal A)^\perp$ with $M^\dagger v \ne 0$,
$$c_0 = \frac{\sigma_{\min}(M)^{4n}\,\lVert M^\dagger v\rVert^2}{D^{2nk^{n-1}}\,\sigma_{\max}(M)^{4n+2}} \in (0,1], \qquad \bigl\lvert\langle \widehat\Psi_{\mathcal A}(L), \widehat\Psi_{\mathcal B}(L)\rangle\bigr\rvert \le (1-c_0)^{\lfloor L/(3k)\rfloor^n/2} \quad (L \ge 3k).$$

**Theorem 2.** (a) If $\lVert \widehat\Psi_{\mathcal A}(L_j) - \widehat\Psi_{\mathcal B}(L_j)\rVert \le \epsilon < \sqrt 2$ along $L_j \to \infty$, then (i) holds; product states $\lvert 0\rangle^{\otimes L^n}$, $\lvert 1\rangle^{\otimes L^n}$ show $\sqrt 2$ is sharp. (b) In 2D, if the bound holds for all $L \ge L_0$ and $e^{i\theta} = \lambda/\lvert\lambda\rvert$, $\theta \in [0, 2\pi)$: $\epsilon < 2\sin(\pi/5)$ forces $\theta = 0$; $\epsilon < \sqrt 2$ forces $\theta \in \{0, 2\pi/5, 8\pi/5\}$; for $\theta \in \{2\pi/5, 8\pi/5\}$, $\sup_{L \ge L_0} \lvert e^{i\theta L^2} - 1\rvert = 2\sin(\pi/5)$. (c) If $\lVert \Psi_{\mathcal A}(L) - \Psi_{\mathcal B}(L)\rVert \le \epsilon$ for $L \ge L_0$ and $\max(\lVert\Psi_{\mathcal A}(L)\rVert, \lVert\Psi_{\mathcal B}(L)\rVert) \ge \epsilon + \delta$ infinitely often, then (i) holds with $\lvert\lambda\rvert = 1$; in 2D, if moreover $\lVert \Psi_{\mathcal B}(L)\rVert > \epsilon/(2\sin(\pi/5))$ for every $L \ge L_0$, then $\lambda = 1$.

**Theorem 3.** (a) For any tensors $\mathcal B, \mathcal C$ (any bond dimensions) there is an explicit $c > 0$ with $\lVert \Psi_{\mathcal B \oplus c\mathcal C}(L) - \Psi_{\mathcal B}(L)\rVert \le 2^{-L^n}$ for all $L \ge 1$; for $\mathcal B = \lvert s_0\rangle$ and $\mathcal C(s_0) = 0$ the normalized distance is also $\le 2^{-L^n}$. (b) In 2D, deciding $\exists L_0\, \forall L \ge L_0: \lVert\Psi_{\mathcal A}(L) - \Psi_{\mathcal B}(L)\rVert \le \epsilon$ for rational tensors is undecidable (reduction from the periodic domino problem).

Theorem 2(c) differs from the source notes: the 2D clause $\lambda = 1$ is stated with the norm lower bound along the whole tail. Under only $\limsup_L \lVert\Psi_{\mathcal B}(L)\rVert > \epsilon/(2\sin(\pi/5))$ the argument does not go through, because the large-norm sizes and the sizes with $\lvert e^{i\theta L^2} - 1\rvert \ge 2\sin(\pi/5)$ need not overlap.

## Proof outline

1. **Star conditioning.** For a central $k$-cube $C$ with its $2n$ face neighbours, every state $(O_{\mathrm{ext}} \otimes I)\Psi_{\mathcal B}(L)$ has the form $\sum \phi\, (M \otimes M_N)(\cdot \otimes \Phi_{\mathrm{in}})$ with $\Phi_{\mathrm{in}}$ the inner Bell pairs. Parseval over the inner bonds and the singular-value bounds give $\lVert (P_C \otimes I)\Psi\rVert^2 \le (1-c_0)\lVert\Psi\rVert^2$ for the projection $P$ onto $\mathcal G_k(\mathcal A)$.
2. **Volume law.** Pack $r = \lfloor L/(3k)\rfloor^n$ disjoint stars; apply step 1 once per star (projections on other centres act outside the star). $\Psi_{\mathcal A}(L)$ is fixed by all $P_{C_j}$, so Cauchy–Schwarz gives the bound.
3. **Equivalence branch.** If $\mathcal G_k(\mathcal B) \subseteq \mathcal G_k(\mathcal A)$, the intersection property and parent-Hamiltonian uniqueness give $\Psi_{\mathcal B}(L) = c_L \Psi_{\mathcal A}(L)$ for $L \ge 5m_0$, and the fundamental theorem of Molnár et al. (2018) gives the gauge equivalence.
4. **Thresholds.** $\lVert x - y\rVert^2 = 2 - 2\,\mathrm{Re}\langle x, y\rangle$ for unit vectors; in branch (i) the distance is $\lvert e^{i\theta L^n} - 1\rvert$.
5. **Phase rigidity.** $\lvert e^{i\theta L^2} - 1\rvert < \sqrt 2$ means $\lVert \alpha L^2\rVert_{\mathbb R/\mathbb Z} < 1/4$ with $\alpha = \theta/2\pi$. For $\alpha = p/q$, the differences $y(x+1) - y(x) \equiv p(2x+1) \pmod q$ of the centred residues give a contradiction for even $q$ and $q \equiv 3 \pmod 4$, force $4p \equiv \pm 1$ for $q \equiv 1 \pmod 4$, and a square $t^2 \in (q/4, 3q/4)$ excludes $q \ge 9$. For irrational $\alpha$, Dirichlet approximation gives $L$ with $\alpha(2L+1)$ near $1/2 + \mathbb Z$, and the four values at $L-1, \dots, L+2$ force $4\alpha$ near $\mathbb Z$, a contradiction.
6. **Counterexamples.** On the connected torus the bond labels of $\mathcal B \oplus \mathcal C$ do not mix, so $\Psi_{\mathcal B \oplus c\mathcal C} = \Psi_{\mathcal B} + c^{L^n}\Psi_{\mathcal C}$, and $\lvert\Psi_{\mathcal C}(\sigma)\rvert \le (D_C^n m)^{L^n}$ with $m = \sum \lvert \mathcal C_{s,o,i}\rvert$.

## Lean coverage

| Declaration | Statement |
|---|---|
| `rational_core`, `rational_case` | $\lVert p x^2/q\rVert < 1/4$ for all $x$ (with $\gcd(p,q) = 1$) forces $q = 1$ or $q = 5$, $p \equiv \pm 1$. |
| `density_half`, `local_config`, `irrational_case` | Irrational $\alpha$: $\lVert\alpha L^2\rVert < 1/4$ cannot hold on a tail. |
| `phase_rigidity_sqrt_two`, `phase_rigidity_golden` | $\theta \in [0,2\pi)$, $\lvert e^{i\theta L^2} - 1\rvert < \sqrt 2$ on a tail $\Rightarrow \theta \in \{0, 2\pi/5, 8\pi/5\}$; $< 2\sin(\pi/5)$ $\Rightarrow \theta = 0$. |
| `phase_sup_golden`, `two_sin_pi_div_five`, `two_sin_pi_div_five_lt_sqrt_two` | For $\theta \in \{2\pi/5, 8\pi/5\}$ the supremum over every tail is $2\sin(\pi/5) = \sqrt{(5-\sqrt5)/2} < \sqrt 2$. |
| `star_conditioning`, `starConst` | Lemma 4 for any exterior tensor, with $c_0 = s^2\lVert M^\dagger v\rVert^2/(S_c^2 S^2 \lvert\iota\rvert)$; $s, S$ bound the neighbour map, $S_c$ the central map, $\lvert\iota\rvert$ counts inner bond configurations. |
| `starConst_pos`, `starConst_le_one`, `exists_witness` | $c_0 \in (0,1]$; a column of $M$ outside $\mathrm{range}\,P$ yields the unit witness $v \in \ker P$ with $M^\dagger v \ne 0$. |
| `volume_law`, `volume_law_overlap`, `volume_law_orthogonality` | $r$ disjoint stars: $\lVert P^{\otimes r}\Psi_{\mathcal B}\rVert^2 \le (1-c_0)^r\lVert\Psi_{\mathcal B}\rVert^2$ and $\lvert\langle\Psi_{\mathcal A},\Psi_{\mathcal B}\rangle\rvert \le (1-c_0)^{r/2}\lVert\Psi_{\mathcal A}\rVert\lVert\Psi_{\mathcal B}\rVert$, with $r = \lfloor L/(3k)\rfloor^n$. |
| `kron_lower`, `kron_upper`, `seam_contraction_lower`, `nsq_bell` | Singular-value bounds multiply under a Kronecker product of two maps (iterating gives $s = \sigma_{\min}(M)^{2n}$, $S = \sigma_{\max}(M)^{2n}$ for $M^{\otimes 2n}$; the iteration is not stated in Lean); seam contraction with a Bell pair is injective (Lemma 1(2) core). |
| `sqrt_two_threshold`, `sqrt_two_rigidity`, `unit_dist_sq_ge` | Theorem 2(a): volume-law overlaps force $\liminf \lVert\widehat\Psi_{\mathcal A} - \widehat\Psi_{\mathcal B}\rVert \ge \sqrt 2$. |
| `sqrt_two_sharp`, `pepsState_prodTensor` | Product states $\lvert s_0\rangle^{\otimes L^n}$, $\lvert s_1\rangle^{\otimes L^n}$: unit, orthogonal, distance $\sqrt 2$ for every $L$. |
| `unnormalized_dist_ge`, `abs_scalar_eq_one`, `scalar_eq_one_2d` | Theorem 2(c) estimates: $\lVert f-g\rVert^2 \ge (1-\rho)(\lVert f\rVert^2 + \lVert g\rVert^2)$; $\lvert\lambda\rvert = 1$; $\lambda = 1$ in 2D under the tail norm bound. |
| `unit_phase_golden`, `unit_phase_sqrt_two`, `unit_eq_exp` | Phase rigidity for unit scalars $z$ with $\lVert z^{L^2} - 1\rVert$ bounded on a tail. |
| `pepsState`, `torus_const`, `pepsState_dsum`, `pepsState_smul`, `norm_pepsState_le` | Translation-invariant PEPS on $(\mathbb Z/L)^n$; torus connectivity; $\Psi_{\mathcal B\oplus\mathcal C} = \Psi_{\mathcal B} + \Psi_{\mathcal C}$; scaling; entrywise bound. |
| `direct_sum_close`, `direct_sum_close_normalized`, `normalized_perturb` | Theorem 3(a), unnormalized and normalized, for all $L \ge 1$. |

Not formalized (proved in `paper.tex` or cited):

- The decomposition of $\Psi_{\mathcal B}(L)$ on $T_L^n$ into $r$ disjoint stars with an exterior tensor (associativity of contraction, Eq. (2)). In Lean the $r$-star states are `starsState` with an arbitrary exterior tensor, and `pepsState` is the torus state; the bridge between them is in the paper.
- Monotonicity of injectivity (Lemma 1(1)), non-vanishing on tori (Lemma 1(3)), the intersection property (Lemma 2) and parent-Hamiltonian uniqueness (Lemma 3).
- The fundamental theorem of normal PEPS (Molnár, Garre-Rubio, Pérez-García, Schuch, Cirac, New J. Phys. 20 (2018) 113017, Theorem 1), used for branch (i) of Theorem 1.
- Theorem 3(b): the reduction is in the paper; undecidability of periodic tilings is Gurevich–Koryakov (1972).
- Non-normality of $\mathcal B \oplus c\mathcal C$.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the star bound and torus overlap decay for an explicit 1D MPS pair ($c_0 \approx 8.76 \times 10^{-3}$, $L \le 24$) and 2D PEPS pair (exact contractions on $T_3^2, \dots, T_6^2$), the gauge phase, the Gauss-sum classification for $q \le 23$, the torus cover of Lemma 3, Wang-tile counts, a brute-force torus contraction confirming $\Psi_{\mathcal B\oplus\mathcal C} = \Psi_{\mathcal B} + \Psi_{\mathcal C}$ and the $2^{-L^n}$ bounds with the Lean choice of $c$, and an exhaustive check of the rational-case classification for $q \le 300$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

The source states that no results were known. arXiv searches (normal/injective PEPS with approximate, orthogonal, fidelity, overlap; approximate fundamental theorem) found no resolution. Acuaviva et al. (arXiv:2209.14358) treat exact equality via orbit closures; Molnár et al. (arXiv:1804.04964) treat exact equality on one large torus. Neither addresses the $\ell_2$ approximation condition.
