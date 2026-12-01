# Dimca's Conjecture 3.8 fails for two degree-7 curves with three $D_8$ points

## Status

- **Problem:** Conjecture 3.8 (`conj1G`) of A. Dimca, *On free curves and related open problems*, [arXiv:2312.07591v2](https://arxiv.org/abs/2312.07591) (Rev. Roumaine Math. Pures Appl. 69 (2024)); catalog ID `ARXM-30031`: "Let $C:f=0$ be a reduced plane curve in $\mathbb{P}^2$. Then the invariant $\nu(C)$ is determined by the degree of $C$ and the list of the analytic types of the isolated singularities of $C$."
- **Outcome:** **False.** Two reduced curves of degree 7 defined over $\mathbb{Z}$, each with exactly three singular points, all of type $D_8$, have $\nu(C_1) = 4$ and $\nu(C_2) = 3$.
- **Lean 4 formalization:** [`lean/Conjectures/DimcaFreenessDefect.lean`](../../lean/Conjectures/DimcaFreenessDefect.lean) (Lean `v4.33.1` + Mathlib, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- **Python verification:** [`verify.py`](verify.py) (stdlib only, exact arithmetic).
- **Preprint:** [`paper.pdf`](paper.pdf) (from [`paper.tex`](paper.tex)).

## Statement

Let $S = \mathbb{C}[x,y,z]$, $J_f = (f_x, f_y, f_z)$, $D_0(f) = \{(a,b,c) \in S^3 : a f_x + b f_y + c f_z = 0\}$, $\mathrm{mdr}(f) = \min\{q : D_0(f)_q \ne 0\}$, $I_f = J_f : \mathfrak{m}^\infty$, $N(f) = I_f/J_f$ and $\nu(C) = \max_k \dim N(f)_k$ (Section 2 of the paper). Put

$$f_1 = z\,(x^3 - xy^2 + z^3)(x^3 - xy^2 + 2z^3), \qquad f_2 = xyz\,(x^3z + y^3x + z^3y).$$

**Theorem.**

1. $f_1, f_2$ are homogeneous of degree 7 and squarefree. $C_1 = L \cup K_1 \cup K_2$ and $C_2 = L_x \cup L_y \cup L_z \cup Q_4$ (Klein quartic plus its flex triangle), with smooth, pairwise distinct components.
2. $\mathrm{Sing}(C_1) = \{(0:1:0), (1:1:0), (1:-1:0)\}$ and $\mathrm{Sing}(C_2) = \{(1:0:0), (0:1:0), (0:0:1)\}$.
3. Every singular point of $C_1$ and $C_2$ is of type $D_8 : u(w^2 - u^6) = 0$. In an affine chart $(s,t)$ centred at the point, $E \cdot F = U(W^2 - U^6)$ with polynomials $U, W, E$, $U(0) = W(0) = 0$, $\det \partial(U,W)/\partial(s,t)(0) \ne 0$ and $E(0) \ne 0$:
   - $C_1$ (charts $(s,1,t)$, $(1,1+s,t)$, $(1,-1+s,t)$): $E = 4$, $U = t$, $W = 2K_1(\text{chart}) + t^3$.
   - $C_2$ (charts $(1,s,t)$, $(t,1,s)$, $(s,t,1)$, all giving $F = s^4t + s^2t^4 + st^2$): $E = 4(1 + st^2)$, $U = s$, $W = 2(1+st^2)t + s^3$.
4. $\mathrm{mdr}(f_1) = 2$, witnessed by $(2xy,\ 3x^2 - y^2,\ 0)$; $\mathrm{mdr}(f_2) = 4$, witnessed by $(-x^4 - 2xyz^2,\ y^2z^2,\ 2x^3z)$.
5. $\nu(C_1) = 4$ and $\nu(C_2) = 3$.

Both curves have degree 7 and singularities $3 \times D_8$, so Conjecture 3.8 would force $\nu(C_1) = \nu(C_2)$.

## Proof outline

- **Singular loci and reducedness.** The components are smooth by explicit certificates ($6x^3,\ 2y^3,\ 3cz^2 \in J_{K_c}$ and $28x^3y^3z^3 \in J_{Q_4}$). For squarefreeness, an irreducible factor $q$ of $g$ with $g^2 \mid f$ divides $f$ and its gradient, so its zero locus lies in the cone over $\mathrm{Sing}(C)$; by the Nullstellensatz $q \mid z$ (for $f_1$) or $q \mid xy$ (for $f_2$), contradicting $z \nmid f_{1,z}$, $x \nmid f_{2,x}$, $y \nmid f_{2,y}$.
- **$D_8$ normal forms.** $4f_{1,\mathrm{loc}} = t\bigl((2K_1 + t^3)^2 - t^6\bigr)$ and $4(1+st^2)F = s\bigl((2(1+st^2)t + s^3)^2 - s^6\bigr)$. By the inverse function theorem these give biholomorphic equivalences of germs with $u(w^2 - u^6) = 0$.
- **$\mathrm{mdr}$.** The witnesses are checked by expansion. $D_0(f_1)_q = 0$ for $q \le 1$ and $D_0(f_2)_q = 0$ for $q \le 3$ follow from coefficient equations of the syzygy identity; for $f_2$ these split into blocks by the $\mathbb{Z}/7$-weight $i + 2j + 4k$ of $x^iy^jz^k$.
- **$\nu$.** Theorem 2.3 of the paper with $d = 7$ and $\tau = 3\tau(D_8) = 24$ gives $\nu(C_1) = 36 - 2 \cdot 4 - 24 = 4$ (case $r = 2 < 7/2$) and $\nu(C_2) = \lceil 27 \rceil - 24 = 3$ (case $r = 4 \ge 5/2$). Independently, [`verify.py`](verify.py) computes $n(f_i)_k$ for $0 \le k \le 15$ from the Hilbert functions of $M(f_i)$ and $S/I_{f_i}$ (local Tjurina algebras at the six points), giving $(0,0,0,0,1,3,4,4,4,4,3,1,0,\dots)$ and $(0,0,0,0,0,0,1,3,3,1,0,\dots)$, and Castelnuovo–Mumford regularity of the 24-point scheme rules out higher degrees.

## What is formalized

| Lean declaration | Content |
|---|---|
| `D0`, `mdr` | $D_0(f)_q$ as a $\mathbb{C}$-subspace of $S^3$ (degree-$q$ forms) and $\mathrm{mdr}$ as an `sInf`. |
| `jacobianIdeal`, `saturation`, `jacobianModuleDim`, `nu` | $J_f$, $I_f = \bigcup_n (J_f : \mathfrak{m}^n)$, $n(f)_k = \dim_{\mathbb{C}} (I_f)_k / (J_f)_k$, $\nu = \sup_k n(f)_k$. |
| `f₁_isHomogeneous`, `f₂_isHomogeneous`, `f₁_squarefree`, `f₂_squarefree` | Degree 7, reduced. |
| `components_f₁`, `components_f₂` | Factorizations into smooth (`IsSmoothCurve`), pairwise non-associated factors. |
| `sing_f₁`, `sing_f₂` | The cone over the singular locus is the union of the three lines. |
| `d8_p₁` … `d8_q₃` (`HasD8At`, `IsD8Germ`) | Chart with $\det(P, v, w) \ne 0$ and the contact normal form to $D_8$. |
| `D0_f₁_0`, `D0_f₁_1`, `D0_f₂_0` … `D0_f₂_3`, `ρ₁_mem`, `ρ₂_mem`, `mdr_f₁`, `mdr_f₂` | $\mathrm{mdr}(f_1) = 2$, $\mathrm{mdr}(f_2) = 4$. |
| `DimcaThm23`, `nu_f₁`, `nu_f₂`, `nu_ne` | Theorem 2.3 as a hypothesis: $\nu(C_1) = 28 - \tau$, $\nu(C_2) = 27 - \tau$, so $\nu(C_1) \ne \nu(C_2)$ for any common $\tau$. |
| `dimca_conj38_counterexample`, `not_conj38` | Main theorem; given the two `DimcaThm23` hypotheses at any shared $\tau$, Conjecture 3.8 restricted to degree-7 curves with three $D_8$ points is false. |

**Cited, not formalized:**

- Dimca's Theorem 2.3 (`thmN`), passed as the hypothesis `DimcaThm23` for $f_1$ and $f_2$.
- $\tau(D_8) = 8$ (so $\tau(C_1) = \tau(C_2) = 24$). The inequality $\nu(C_1) \ne \nu(C_2)$ only needs $\tau(C_1) = \tau(C_2)$, which holds because $\tau$ is a sum of local analytic invariants.
- The passage from the polynomial contact normal form (`IsD8Germ`, with nonzero Jacobian and $E(0) \ne 0$) to analytic equivalence of germs is the inverse function theorem.
- Irreducibility of the smooth components $K_1, K_2, Q_4$ (smooth plane curves are irreducible); squarefreeness of $f_1, f_2$ is proved directly.

The direct Hilbert-function computation of $\nu$ is checked by [`verify.py`](verify.py), not in Lean.

## Prior art

No refutation or citation of Conjecture 3.8 was found (arXiv, GitHub, Zenodo, competitor repositories; checked 2026-11-30). P. Pokora, *On the Numerical Terao Conjecture*, arXiv:2608.05662, gives degree-9 conic-line arrangements over $\mathbb{Q}(i)$ with weak combinatorics $8A_1 + D_4 + 4X_9$ and $\nu = 0, 1$; it does not discuss the analytic moduli of the $X_9$ points or Conjecture 3.8. The present pair uses only simple singularities and is defined over $\mathbb{Z}$.

## Files

- [`verify.py`](verify.py): `python -O -W error verify.py` checks the expansions and symmetry of $f_1, f_2$, the smoothness certificates, the singular points, the $D_8$ identities and chart Jacobians, local Tjurina numbers $\tau = 8$ with $\mathfrak{m}^8 \subset (F, F_s, F_t)$, the syzygy witnesses and the $\mathbb{Z}/7$ block ranks, $\dim D_0(f_i)_q$ for $q \le 4$, and $n(f_i)_k$ for $k \le 15$ against Theorem 2.3.
- [`paper.tex`](paper.tex) / [`paper.pdf`](paper.pdf): preprint.
