# Ivrii's conjecture for 3-periodic outer symplectic billiards

## Status

- **Problem:** S. Tabachnikov, contribution to B. Albach et al., *Open problems in billiards and quantitative symplectic geometry*, [arXiv:2602.12896v1](https://arxiv.org/abs/2602.12896v1) (2026), paragraph "Ivrii's conjecture for outer symplectic billiards" (catalog ID `ARXM-30066`): "prove Ivrii's conjecture for 3-periodic multidimensional outer symplectic billiards with respect to a strictly convex closed hypersurface."
- **Outcome:** **Resolved affirmatively for all $C^2$ strongly convex (positively curved) closed hypersurfaces in every dimension $2n \ge 2$.** Under the standard positive-curvature hypothesis ($C^2$ boundary with strictly positive definite second fundamental form, under which $T$ is a global $C^1$ symplectomorphism; weakly curved strictly convex hypersurfaces with vanishing-curvature points such as $x^4+y^4=1$ lie outside this $C^2$ scope), the set of 3-periodic points of $T$ has Lebesgue (Liouville) measure zero and empty interior. The same holds for non-backtracking 3-periodic orbits of the exterior unoriented correspondence $G$, and codimension one is attained by the round sphere.
- **Lean 4 formalization:** [`lean/Conjectures/TabachnikovOuterSymplecticBilliardIvrii.lean`](../../lean/Conjectures/TabachnikovOuterSymplecticBilliardIvrii.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, no `native_decide`).
- **Python verification:** [`verify.py`](verify.py) (stdlib only).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $(\mathbb{R}^{2n}, \omega)$ carry the standard structure $\omega(u, v) = \langle J u, v \rangle$ with $J^2 = -I$, $J^T = -J$. Let $K$ be a compact convex body whose support function $h$ is $C^2$ on $\mathbb{R}^{2n} \setminus \{0\}$ with $D^2 h(w)$ positive definite on $w^\perp$ (equivalently, $M = \partial K$ is $C^2$ with positive definite Weingarten map). Write $\gamma = \nabla h$, so $\gamma(u)$ is the point of $M$ with outward normal $u$. The outer symplectic billiard map $T : \mathbb{R}^{2n} \setminus K \to \mathbb{R}^{2n} \setminus K$ sends $\gamma(u) - \tau J u$ to $\gamma(u) + \tau J u$ for $|u| = 1$, $\tau > 0$.

**Theorem 1 (the map).** $T$ is a $C^1$ bijection of $\mathbb{R}^{2n} \setminus K$ with $C^1$ inverse (the map for $-J$), $dT = (H + J)(H - J)^{-1}$ in the chart $w \mapsto \gamma(w) - J w$ with $H = D^2 h(w)$, and $T^* \omega = \omega$.

**Theorem 2 (non-degeneracy).** At every 3-periodic point $x$, $d(T^3)_x \ne I$; equivalently $\dim \ker(d(T^3)_x - I) \le 2n - 1$.

**Theorem 3 (Ivrii, period 3).** $\mathcal{P}_3(T) = \{x \notin K : T^3 x = x\}$ has Lebesgue measure zero and empty interior.

**Theorem 4 (unoriented correspondence).** Every non-backtracking 3-periodic orbit of the correspondence $G$ (midpoint on $M$, chord along the characteristic line $\mathbb{R} J n$) is a 3-periodic orbit of $T$, traversed forwards or backwards. Hence its starting points also form a null set with empty interior.

**Proposition 5 (sharpness).** For the unit sphere, $\mathcal{P}_3(T) = \{|x| = 2\}$.

## Proof outline

1. **Chart.** $P(w) = \gamma(w) - J w$ and $Q(w) = \gamma(w) + J w$ for $w \ne 0$. $H = D\gamma(w)$ is symmetric, $H w = 0$, and $H \ge 0$ with kernel $\mathbb{R} w$. Hence $dP = H - J$ is invertible ($\langle H v, v \rangle = \langle J v, v \rangle = 0$ forces $v \in \mathbb{R} w$, then $J v = 0$). $P$ is injective (two chords from one point give $\langle J w', w \rangle < 0 < \langle J w', w \rangle$ by strict convexity), its image is open (inverse function theorem), relatively closed in $K^c$ (compactness), and $K^c$ is connected, so $P(\{w \ne 0\}) = K^c$. Symplecticity: $\omega(dQ\,a, dQ\,b) - \omega(dP\,a, dP\,b) = 2(\langle H a, b \rangle - \langle a, H b \rangle) = 0$.
2. **Obstruction.** For an orbit $x_i = P(w_i)$, $Q(w_i) = P(w_{i+1})$, summing gives $w_1 + w_2 + w_3 = 0$, and strict convexity at $\gamma(w_1)$ gives $\sigma = \langle J w_1, w_2 \rangle > 0$. If $d(T^3) = I$, follow the vector $-J w_1 = dP(w_1)$ around the orbit: with $(H_2 - J) a_2 = J w_1$, pairing the linearized equations with $w_2$, $w_3$, $a_2$ gives $\langle H_2 a_2, a_2 \rangle = -\sigma < 0$, contradicting $H_2 \ge 0$.
3. **Null set.** $F(x) = T^3 x - x$ vanishes on $\mathcal{P}_3$ and has nonzero derivative there. At a Lebesgue density point $x$ of $\mathcal{P}_3$, pick $v$ with $dF_x v \ne 0$; density gives points $x + r q \in \mathcal{P}_3$ with $q$ near $v$ and $r \to 0^+$, contradicting $|F(x + r q)| \ge r |dF_x q| / 2$. Empty interior: on an open subset $T^3 = \mathrm{id}$ would force $d(T^3) = I$.
4. **Correspondence.** With chords $x_{i+1} - x_i = \tau_i J u_i$, the midpoint differences give $\sum \tau_i u_i = 0$ and three strict convexity inequalities; these force $\tau_1, \tau_2, \tau_3$ to share a sign, so the orbit is one of $T$ or of $T^{-1}$.
5. **Sphere.** $T x = \frac{2 - |x|^2}{|x|^2} x + \frac{2\sqrt{|x|^2 - 1}}{|x|^2} J x$ acts as a rotation in the complex line of $x$; $T^3 x = x$ iff the rotation angle is $2\pi/3$ iff $|x| = 2$.

## Lean definitions and theorems

- `Table E`: complex structure `J` and support function `h` with gradient `γ` (`HasGradientAt`), `γ` of class `C¹` on `{0}ᶜ`, positive homogeneity, and positive definite Hessian on `w⊥`.
- `K`, `P`, `Q`, `T` (`Q ∘ invFunOn P {0}ᶜ`), `P3`, `IsSupportNormal`, `G`, `P3G`, `rev` (orientation `-J`), `stdJ n` (standard `J` on `EuclideanSpace ℝ (Fin (2 * n))`), `sphereTable n`.

| Theorem | Statement |
|---|---|
| `Table.frontier_K` | `frontier K = γ '' {0}ᶜ`. |
| `Table.image_P`, `Table.T_bijOn`, `Table.T_spec` | `P` maps `{0}ᶜ` onto `Kᶜ`; `T` is a bijection of `Kᶜ` with inverse `rev.T`; intrinsic description via supporting normals. |
| `Table.contDiffAt_T`, `Table.fderiv_T`, `Table.T_symplectic` | `T` is `C¹`, `dT ∘ (H - J) = H + J`, and `ω (dT a) (dT b) = ω a b`. |
| `Table.T3_deriv_ne_id`, `Table.fderiv_T3_ne_id`, `Table.finrank_ker_lt` | `d(T³) ≠ I` and `dim ker (d(T³) - I) < dim E` at every 3-periodic point. |
| `measure_zero_of_deriv_ne_zero` | A set on which `F = 0` with nonzero derivative is Haar-null. |
| `Table.measure_P3`, `Table.interior_P3` | `μ P3 = 0` for every Haar measure `μ`; `interior P3 = ∅`. |
| `Table.P3G_subset`, `Table.measure_P3G`, `Table.interior_P3G` | Sign consistency and the same conclusions for `G`. |
| `ivrii_three_periodic` | On `EuclideanSpace ℝ (Fin (2 * n))`, `n ≥ 1`: `volume P3 = 0`, `interior P3 = ∅`, and likewise for `P3G`. |
| `sphereTable_P3` | For the unit sphere, `P3 = sphere 0 2`. |

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks over $\mathbb{Q}$ the invertibility and symplecticity of the linearized maps, the core obstruction (including degenerate $S_i \ge 0$), sphere sharpness over $\mathbb{Q}(\sqrt{3})$, the support-chart identities used in Lean, and numerically computes 3-periodic orbits with $\mathrm{rank}(d(T^3) - I) \ge 1$ across ten test cases on eight distinct strongly convex hypersurfaces in $\mathbb{R}^2$, $\mathbb{R}^4$, $\mathbb{R}^6$.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.

## Prior art (checked 2026-11-30)

Checks of the problem ledger, local results, competitor repositories, GitHub, arXiv and Zenodo found no solution to the higher-dimensional ($2n \ge 4$) outer symplectic billiard problem. Sharipova (arXiv:2402.18782, DCDS 2025, Corollary 2.4) proves measure zero for 3- and 4-periodic planar outer billiards on smooth strongly convex tables (which coincide with outer symplectic billiards in dimension $2$, $n = 1$) and empty interior for higher-dimensional inner symplectic billiards; our proof uniformly covers $n = 1$ and resolves the previously open multidimensional cases $2n \ge 4$. Albers, Chávez Cáliz and Tabachnikov (arXiv:2409.07990) define outer symplectic billiards and do not address Ivrii's conjecture.
