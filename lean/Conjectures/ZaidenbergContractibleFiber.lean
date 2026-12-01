import Mathlib

/-!
# Zaidenberg's Question 2.2: a smooth contractible zero fibre with moving generic fibres

M. Zaidenberg (in *Open problems on open algebraic varieties*, arXiv:alg-geom/9506006v1, p. 17,
Section 2.2) asks: if `p ∈ ℂ[x₁, …, xₙ]` has contractible zero fibre `{p = 0}`, is `p` isotrivial,
i.e. are its generic fibres pairwise isomorphic?

The answer is negative for `n = 4` with `p(x, y, z, t) = x²y + z² + t³ + x(1 + t)`: every fibre
`X_c = p⁻¹(c)` is smooth, `X_0` is contractible, and each algebraic isomorphism class of nonzero
fibres occurs for at most countably many `c`.

## Formalized here

* Part 1 (smoothness): `hasStrictFDerivAt_p` (the derivative of `p` is `dp`), `grad_ne_zero`,
  `range_dp`, `finrank_ker_dp`, `fiber_chart` (every point of every fibre has an implicit-function
  chart straightening `p`, with a 3-dimensional tangent space), and the algebraic Jacobian
  criterion `gradIdeal_eq_top` (the four first-order derivatives of `pPoly` generate the unit ideal of
  `ℂ[x, y, z, t]`, with an explicit certificate).
* Part 2 (fibre decomposition): `uHomeo` (`X_c ∩ {x ≠ 0} ≃ₜ ℂ* × ℂ²`) and `dHomeo`
  (`X_c ∩ {x = 0} ≃ₜ ℂ × C_c` with `C_c = {z² + t³ = c}`).
* Part 3 (the cusp `C_0` and its link): `cusp_mem`, `cusp_injective`, `cusp_surjective`,
  `cusp_inv`, `link_radius`, `link_eq_sphere`.
* Part 4 (the curves `C_c`, `c ≠ 0`): `curve_grad_ne_zero`, `branch_simple`, the Weierstrass
  model `W c : y² = x³ + c` with `W_equation_iff`, `W_disc`, `W_isElliptic`, `W_nonsingular`, and
  `W_j` (`j(C_c) = 0` for every `c`: the curves themselves do not vary, only the position of the
  differential `(1 + t) dt / 2z` does), `scaleEquiv` (`C_1 ≃ C_{s⁶}`) and `pullback_integrand`
  (the pullback of `(1 + t) dt / 2z` is `s⁻¹ α + s β`).
* Part 5 (the residue computation of periods): `exists_lift` (a holomorphic lift of a point of
  `C_c` with `z ≠ 0` into the slice `y = 0` of `X_c`), `lift_deriv`, and `fiber_residue`
  (`∮ -(z(x)/x²) dx = 2πi (1 + t)/(2z₀)`, the `x`-residue of the primitive `η = -z x⁻² dx ∧ dt`
  of the volume form); `period_integrand` combines them.
* Part 6 (the point at infinity of `C_1`): `chart_unique`, `chart_odd`, `alpha_at_infinity`
  (in the chart `v + u³ = v³` the form `α = dT/2Z` is `-du/(1 - 3v²)`), `beta_coeff_even`, and
  `circleIntegral_eq_zero_of_even` (so `β = Tα` has zero residue at infinity).
* Part 7 (the period line and non-isotriviality): `period_line_inj`, `countable_class`,
  `exists_sixth_root`, `uncountable_of_cofinite`, and `uncountably_many_classes`: if every
  isomorphism of nonzero fibres maps the period vector `P_α + s² P_β` to a scalar multiple of an
  integral transform of the other, and `P_α`, `P_β` are linearly independent, then every cofinite
  set of parameters contains an uncountable set of pairwise non-isomorphic nonzero fibres.
* Part 8 (all `n ≥ 4`): `pn`, `hasStrictFDerivAt_pn`, `range_dpn`, `pn_fiber_chart`: the
  polynomial `p(x₁, x₂, x₃, x₄)` on `ℂⁿ` has smooth fibres `X_c × ℂ^{n-4}`.

## Not formalized (proved in `paper.tex`)

Irreducibility of the fibres; contractibility of `X_0` (Thom isomorphisms, the triple sequence,
Hurewicz and Whitehead); `H₃(X_c) ≅ H₁(C_c) ≅ ℤ²` for `c ≠ 0` and uniqueness of the contractible
fibre; genus one of `C_c` (only smoothness, the branch points and `j = 0` are formalized);
regularity of the volume form `Ω_c` and `𝒪(X_c)* = ℂ*`; invariance of the projective period
functional under algebraic isomorphisms (this is the hypothesis `hR` of
`uncountably_many_classes`); the identification of the period of a lifted cycle with the
fibrewise residue (Stokes on the chain `T - B`); linear independence of the periods of `α` and
`β` (residue theorem on the compact curve; only the local expansions are formalized).
For `n ≥ 5` only smoothness is formalized; the paper proves contractibility of the zero fibre of
`pn` and non-contractibility of the others, while pairwise non-isomorphism of the nonzero fibres
`X_c × ℂ^{n-4}` is not claimed (it would require a cancellation statement).
-/

namespace ZaidenbergContractibleFiber

open Complex Metric Set Filter Topology
open scoped Real

noncomputable section

/-! ## Part 1. The polynomial and smoothness of every fibre -/

/-- `p(x, y, z, t) = x²y + z² + t³ + x(1 + t)` with `(x, y, z, t) = (v 0, v 1, v 2, v 3)`. -/
def p (v : Fin 4 → ℂ) : ℂ := v 0 ^ 2 * v 1 + v 2 ^ 2 + v 3 ^ 3 + v 0 * (1 + v 3)

/-- The gradient `(p_x, p_y, p_z, p_t) = (2xy + 1 + t, x², 2z, 3t² + x)`. -/
def grad (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![2 * v 0 * v 1 + 1 + v 3, v 0 ^ 2, 2 * v 2, 3 * v 3 ^ 2 + v 0]

/-- The differential `dp_v(w) = Σᵢ ∂ᵢp(v) wᵢ`. -/
def dp (v : Fin 4 → ℂ) : (Fin 4 → ℂ) →L[ℂ] ℂ := ∑ i, grad v i • ContinuousLinearMap.proj i

theorem dp_apply (v w : Fin 4 → ℂ) : dp v w = ∑ i, grad v i * w i := by
  simp [dp]

theorem hasStrictFDerivAt_p (v : Fin 4 → ℂ) : HasStrictFDerivAt p (dp v) v := by
  have h : ∀ i : Fin 4, HasStrictFDerivAt (fun w : Fin 4 → ℂ => w i)
      (ContinuousLinearMap.proj i : (Fin 4 → ℂ) →L[ℂ] ℂ) v := fun i => hasStrictFDerivAt_apply i v
  have H := (((((h 0).fun_mul (h 0)).fun_mul (h 1)).fun_add ((h 2).fun_mul (h 2))).fun_add
    (((h 3).fun_mul (h 3)).fun_mul (h 3))).fun_add ((h 0).fun_mul ((h 3).const_add 1))
  have hp : p = fun w : Fin 4 → ℂ =>
      w 0 * w 0 * w 1 + w 2 * w 2 + w 3 * w 3 * w 3 + w 0 * (1 + w 3) := by
    funext w
    simp only [p]
    ring
  rw [hp]
  refine H.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [dp_apply, Fin.sum_univ_four, grad]
  ring

/-- The gradient never vanishes: `x² = 0`, `2z = 0`, `3t² + x = 0` force `p_x = 1`. -/
theorem grad_ne_zero (v : Fin 4 → ℂ) : grad v ≠ 0 := by
  intro h
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e0 := congrFun h 0
  simp [grad] at e0 e1 e2 e3
  rw [e1] at e3
  simp at e3
  rw [e1, e3] at e0
  simp at e0

theorem exists_dp_ne_zero (v : Fin 4 → ℂ) : ∃ w, dp v w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (grad_ne_zero v)
  refine ⟨Pi.single i 1, ?_⟩
  rw [dp_apply]
  simpa [Pi.single_apply] using hi

/-- `dp_v` is surjective at every point of `ℂ⁴`, so every fibre `X_c` is smooth. -/
theorem range_dp (v : Fin 4 → ℂ) : (dp v).range = ⊤ := by
  obtain ⟨w, hw⟩ := exists_dp_ne_zero v
  refine LinearMap.range_eq_top.2 fun a => ⟨(a / dp v w) • w, ?_⟩
  simp [hw]

/-- The tangent space `ker dp_v` of the fibre through `v` is 3-dimensional. -/
theorem finrank_ker_dp (v : Fin 4 → ℂ) : Module.finrank ℂ (dp v).ker = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (dp v : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
  have hr : (LinearMap.range (dp v : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)) = ⊤ := range_dp v
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  change Module.finrank ℂ (LinearMap.ker (dp v : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)) = 3
  omega

/-- Every point `v` has a chart `e` (an `OpenPartialHomeomorph` of `ℂ⁴` onto an open subset of
`ℂ × ker dp_v`) whose first coordinate is `p`; so each fibre `X_c` is, near `v`, the slice
`{c} × ker dp_v`, a complex submanifold of dimension 3. -/
theorem fiber_chart (v : Fin 4 → ℂ) :
    ∃ e : OpenPartialHomeomorph (Fin 4 → ℂ) (ℂ × (dp v).ker),
      v ∈ e.source ∧ ∀ w ∈ e.source, (e w).1 = p w :=
  ⟨(hasStrictFDerivAt_p v).implicitToOpenPartialHomeomorph p (dp v) (range_dp v),
    (hasStrictFDerivAt_p v).mem_implicitToOpenPartialHomeomorph_source (range_dp v),
    fun w _ => (hasStrictFDerivAt_p v).implicitToOpenPartialHomeomorph_fst (range_dp v) w⟩

open MvPolynomial in
/-- `p` as an element of `ℂ[x, y, z, t]`. -/
def pPoly : MvPolynomial (Fin 4) ℂ :=
  X 0 * X 0 * X 1 + X 2 * X 2 + X 3 * X 3 * X 3 + X 0 * (1 + X 3)

open MvPolynomial in
theorem eval_pPoly (v : Fin 4 → ℂ) : eval v pPoly = p v := by
  simp [pPoly, p]
  ring

open MvPolynomial in
theorem pderiv_pPoly :
    pderiv 0 pPoly = 2 * X 0 * X 1 + 1 + X 3 ∧ pderiv 1 pPoly = X 0 * X 0 ∧
      pderiv 2 pPoly = 2 * X 2 ∧ pderiv 3 pPoly = 3 * X 3 * X 3 + X 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pPoly, Derivation.leibniz, pderiv_X] <;> ring

open MvPolynomial in
/-- Algebraic Jacobian criterion: the first-order derivatives of `p` generate the unit ideal of
`ℂ[x, y, z, t]`. With `m = 2xy + t`,
`9 = 9(1 - m + m² - m³ + m⁴) p_x - ((t + 10xy) + 9R) p_y - (t + 10xy)(3t² - x) p_t`
where `R = 40t³y² + 80t²xy³ + 80tx²y⁴ + 32x³y⁵`. -/
theorem gradIdeal_eq_top :
    Ideal.span {pderiv 0 pPoly, pderiv 1 pPoly, pderiv 2 pPoly, pderiv 3 pPoly} = ⊤ := by
  obtain ⟨h0, h1, -, h3⟩ := pderiv_pPoly
  set I := Ideal.span {pderiv 0 pPoly, pderiv 1 pPoly, pderiv 2 pPoly, pderiv 3 pPoly}
  have m0 : pderiv 0 pPoly ∈ I := Ideal.subset_span (by simp)
  have m1 : pderiv 1 pPoly ∈ I := Ideal.subset_span (by simp)
  have m3 : pderiv 3 pPoly ∈ I := Ideal.subset_span (by simp)
  set x : MvPolynomial (Fin 4) ℂ := X 0
  set y : MvPolynomial (Fin 4) ℂ := X 1
  set t : MvPolynomial (Fin 4) ℂ := X 3
  set m := 2 * x * y + t
  set R := 40 * t ^ 3 * y ^ 2 + 80 * t ^ 2 * x * y ^ 3 + 80 * t * x ^ 2 * y ^ 4 + 32 * x ^ 3 * y ^ 5
  have key : (9 : MvPolynomial (Fin 4) ℂ) =
      9 * (1 - m + m ^ 2 - m ^ 3 + m ^ 4) * pderiv 0 pPoly
        + (-(t + 10 * x * y) - 9 * R) * pderiv 1 pPoly
        + (-(t + 10 * x * y) * (3 * t ^ 2 - x)) * pderiv 3 pPoly := by
    rw [h0, h1, h3]
    ring
  have h9 : (9 : MvPolynomial (Fin 4) ℂ) ∈ I := by
    rw [key]
    exact I.add_mem (I.add_mem (I.mul_mem_left _ m0) (I.mul_mem_left _ m1)) (I.mul_mem_left _ m3)
  have hu : IsUnit (9 : MvPolynomial (Fin 4) ℂ) := by
    have e : (9 : MvPolynomial (Fin 4) ℂ) = C 9 := (map_ofNat C 9).symm
    rw [e]
    exact (Ne.isUnit (by norm_num : (9 : ℂ) ≠ 0)).map C
  exact Ideal.eq_top_of_isUnit_mem I h9 hu

/-! ## Part 2. The fibre decomposition `X_c = U_c ⊔ D_c` -/

/-- The affine curve `C_c = {z² + t³ = c}`. -/
def C (c : ℂ) : Set (ℂ × ℂ) := {q | q.1 ^ 2 + q.2 ^ 3 = c}

/-- `U_c = X_c ∩ {x ≠ 0}` is homeomorphic to `ℂ* × ℂ²` via `(x, z, t)`; the inverse solves
`p = c` for `y`. -/
def uHomeo (c : ℂ) :
    {v : Fin 4 → ℂ // p v = c ∧ v 0 ≠ 0} ≃ₜ {x : ℂ // x ≠ 0} × ℂ × ℂ where
  toFun v := (⟨v.1 0, v.2.2⟩, v.1 2, v.1 3)
  invFun w := ⟨![w.1.1, (c - w.2.1 ^ 2 - w.2.2 ^ 3 - w.1.1 * (1 + w.2.2)) / w.1.1 ^ 2,
      w.2.1, w.2.2], by
    refine ⟨?_, by simpa using w.1.2⟩
    have hx : (w.1.1 : ℂ) ≠ 0 := w.1.2
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring⟩
  left_inv v := by
    obtain ⟨v, hv, h0⟩ := v
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · have hx : v 0 ^ 2 ≠ 0 := pow_ne_zero 2 h0
      show (c - v 2 ^ 2 - v 3 ^ 3 - v 0 * (1 + v 3)) / v 0 ^ 2 = v 1
      rw [div_eq_iff hx, ← hv]
      simp only [p]
      ring
    · rfl
    · rfl
  right_inv w := by
    obtain ⟨⟨x, hx⟩, z, t⟩ := w
    rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
    · exact (continuous_apply 2).comp continuous_subtype_val
    · exact (continuous_apply 3).comp continuous_subtype_val
  continuous_invFun := by
    have hx : Continuous fun w : {x : ℂ // x ≠ 0} × ℂ × ℂ => w.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have hz : Continuous fun w : {x : ℂ // x ≠ 0} × ℂ × ℂ => w.2.1 :=
      continuous_fst.comp continuous_snd
    have ht : Continuous fun w : {x : ℂ // x ≠ 0} × ℂ × ℂ => w.2.2 :=
      continuous_snd.comp continuous_snd
    have hy : Continuous fun w : {x : ℂ // x ≠ 0} × ℂ × ℂ =>
        (c - w.2.1 ^ 2 - w.2.2 ^ 3 - w.1.1 * (1 + w.2.2)) / w.1.1 ^ 2 :=
      Continuous.div (by fun_prop) (hx.pow 2) fun w => pow_ne_zero 2 w.1.2
    exact Continuous.subtype_mk (hx.matrixVecCons (hy.matrixVecCons
      (hz.matrixVecCons (ht.matrixVecCons continuous_const)))) _

/-- `D_c = X_c ∩ {x = 0}` is homeomorphic to `ℂ_y × C_c`. -/
def dHomeo (c : ℂ) : {v : Fin 4 → ℂ // p v = c ∧ v 0 = 0} ≃ₜ ℂ × C c where
  toFun v := (v.1 1, ⟨(v.1 2, v.1 3), by
    obtain ⟨v, hv, h0⟩ := v
    show v 2 ^ 2 + v 3 ^ 3 = c
    rw [← hv]
    simp only [p, h0]
    ring⟩)
  invFun w := ⟨![0, w.1, w.2.1.1, w.2.1.2], by
    refine ⟨?_, rfl⟩
    have h : w.2.1.1 ^ 2 + w.2.1.2 ^ 3 = c := w.2.2
    show (0 : ℂ) ^ 2 * w.1 + w.2.1.1 ^ 2 + w.2.1.2 ^ 3 + 0 * (1 + w.2.1.2) = c
    linear_combination h⟩
  left_inv v := by
    obtain ⟨v, hv, h0⟩ := v
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0.symm
    · rfl
    · rfl
    · rfl
  right_inv w := by
    obtain ⟨y, ⟨⟨z, t⟩, h⟩⟩ := w
    rfl
  continuous_toFun := by
    refine Continuous.prodMk ((continuous_apply 1).comp continuous_subtype_val) ?_
    exact Continuous.subtype_mk (((continuous_apply 2).comp continuous_subtype_val).prodMk
      ((continuous_apply 3).comp continuous_subtype_val)) _
  continuous_invFun := by
    have hy : Continuous fun w : ℂ × C c => w.1 := continuous_fst
    have hz : Continuous fun w : ℂ × C c => w.2.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous fun w : ℂ × C c => w.2.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact Continuous.subtype_mk (continuous_const.matrixVecCons (hy.matrixVecCons
      (hz.matrixVecCons (ht.matrixVecCons continuous_const)))) _

/-! ## Part 3. The cusp `C_0` and its link -/

/-- The parametrization `u ↦ (u³, -u²)` of the cusp `z² + t³ = 0`. -/
def cusp (u : ℂ) : ℂ × ℂ := (u ^ 3, -u ^ 2)

theorem cusp_mem (u : ℂ) : cusp u ∈ C 0 := by
  show (u ^ 3) ^ 2 + (-u ^ 2) ^ 3 = 0
  ring

theorem cusp_injective : Function.Injective cusp := by
  intro u w h
  simp only [cusp, Prod.mk.injEq, neg_inj] at h
  obtain ⟨h3, h2⟩ := h
  by_cases hu : u = 0
  · subst hu
    have : w ^ 2 = 0 := by rw [← h2]; ring
    exact (pow_eq_zero_iff two_ne_zero).1 this |>.symm
  · have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have e : u * u ^ 2 = w * u ^ 2 := by
      calc u * u ^ 2 = u ^ 3 := by ring
        _ = w ^ 3 := h3
        _ = w * w ^ 2 := by ring
        _ = w * u ^ 2 := by rw [h2]
    exact mul_right_cancel₀ hu2 e

theorem cusp_surjective (q : ℂ × ℂ) (hq : q ∈ C 0) : ∃ u, cusp u = q := by
  obtain ⟨z, t⟩ := q
  change z ^ 2 + t ^ 3 = 0 at hq
  by_cases ht : t = 0
  · subst ht
    have hz : z = 0 := by
      have : z ^ 2 = 0 := by rw [← hq]; ring
      exact (pow_eq_zero_iff two_ne_zero).1 this
    exact ⟨0, by simp [cusp, hz]⟩
  · refine ⟨-z / t, Prod.ext (show (-z / t) ^ 3 = z from ?_) (show -(-z / t) ^ 2 = t from ?_)⟩
    · rw [div_pow, div_eq_iff (pow_ne_zero 3 ht)]
      linear_combination (-z) * hq
    · rw [div_pow, neg_eq_iff_eq_neg, div_eq_iff (pow_ne_zero 2 ht)]
      linear_combination hq

/-- Away from the vertex the parameter is recovered as `u = -z/t`. -/
theorem cusp_inv (u : ℂ) (hu : u ≠ 0) : -(cusp u).1 / (cusp u).2 = u := by
  simp only [cusp]
  field_simp

/-- The radius function `r ↦ r⁶ + r⁴` of the cusp link is strictly increasing on `r ≥ 0`, and each
level `ε² > 0` is attained at exactly one `r > 0`. -/
theorem link_radius (ε : ℝ) (hε : 0 < ε) : ∃! r : ℝ, 0 < r ∧ r ^ 6 + r ^ 4 = ε ^ 2 := by
  set M : ℝ := max 1 ε
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMe : ε ≤ M := le_max_right _ _
  have hcont : ContinuousOn (fun r : ℝ => r ^ 6 + r ^ 4) (Icc 0 M) := by fun_prop
  have hmem : ε ^ 2 ∈ Icc ((fun r : ℝ => r ^ 6 + r ^ 4) 0) ((fun r : ℝ => r ^ 6 + r ^ 4) M) := by
    refine ⟨show (0 : ℝ) ^ 6 + 0 ^ 4 ≤ ε ^ 2 by nlinarith [sq_nonneg ε], ?_⟩
    have h1 : ε ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hε.le hMe 2
    have h2 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
    have h3 : 0 ≤ M ^ 6 := by positivity
    show ε ^ 2 ≤ M ^ 6 + M ^ 4
    linarith
  obtain ⟨r, ⟨hr0, -⟩, hr⟩ := intermediate_value_Icc (by linarith) hcont hmem
  have hr' : r ^ 6 + r ^ 4 = ε ^ 2 := hr
  have hrpos : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · subst h
      have : (0 : ℝ) < ε ^ 2 := by positivity
      rw [← hr'] at this
      norm_num at this
  refine ⟨r, ⟨hrpos, hr'⟩, fun s ⟨hs, hs'⟩ => ?_⟩
  rcases lt_trichotomy s r with h | h | h
  · have := pow_lt_pow_left₀ h hs.le (by norm_num : (6 : ℕ) ≠ 0)
    have := pow_lt_pow_left₀ h hs.le (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  · exact h
  · have := pow_lt_pow_left₀ h hrpos.le (by norm_num : (6 : ℕ) ≠ 0)
    have := pow_lt_pow_left₀ h hrpos.le (by norm_num : (4 : ℕ) ≠ 0)
    linarith

/-- The link of the cusp: the sphere `|z|² + |t|² = ε²` meets `C_0` in the image of one circle
`|u| = r` of the parameter. -/
theorem link_eq_sphere (ε r : ℝ) (hr : 0 < r) (hre : r ^ 6 + r ^ 4 = ε ^ 2) :
    {u : ℂ | ‖(cusp u).1‖ ^ 2 + ‖(cusp u).2‖ ^ 2 = ε ^ 2} = sphere 0 r := by
  ext u
  simp only [cusp, mem_ofPred_eq, mem_sphere_iff_norm, sub_zero, norm_neg, norm_pow]
  constructor
  · intro h
    have hn : 0 ≤ ‖u‖ := norm_nonneg u
    rcases lt_trichotomy ‖u‖ r with k | k | k
    · have := pow_lt_pow_left₀ k hn (by norm_num : (6 : ℕ) ≠ 0)
      have := pow_lt_pow_left₀ k hn (by norm_num : (4 : ℕ) ≠ 0)
      nlinarith
    · exact k
    · have := pow_lt_pow_left₀ k hr.le (by norm_num : (6 : ℕ) ≠ 0)
      have := pow_lt_pow_left₀ k hr.le (by norm_num : (4 : ℕ) ≠ 0)
      nlinarith
  · intro h
    rw [h, ← hre]
    ring

/-! ## Part 4. The curves `C_c` for `c ≠ 0` -/

theorem curve_grad_ne_zero (c : ℂ) (hc : c ≠ 0) (q : ℂ × ℂ) (hq : q ∈ C c) :
    (2 * q.1, 3 * q.2 ^ 2) ≠ (0, 0) := by
  intro h
  have h1 : q.1 = 0 := by simpa using congrArg Prod.fst h
  have h2 : q.2 = 0 := by simpa using congrArg Prod.snd h
  change q.1 ^ 2 + q.2 ^ 3 = c at hq
  rw [h1, h2] at hq
  exact hc (by rw [← hq]; ring)

/-- The projection `t` of `C_c` is branched over the three cube roots of `c`, which are simple. -/
theorem branch_simple (c t : ℂ) (hc : c ≠ 0) (ht : t ^ 3 = c) : 3 * t ^ 2 ≠ 0 := by
  intro h
  apply hc
  rw [← ht]
  have : t ^ 2 = 0 := by linear_combination h / 3
  rw [pow_eq_zero_iff two_ne_zero] at this
  simp [this]

/-- The Weierstrass model `Y² = X³ + c` of `C_c`, via `(X, Y) = (-t, z)`. -/
def W (c : ℂ) : WeierstrassCurve ℂ := ⟨0, 0, 0, 0, c⟩

theorem W_equation_iff (c z t : ℂ) : (W c).toAffine.Equation (-t) z ↔ (z, t) ∈ C c := by
  show _ ↔ z ^ 2 + t ^ 3 = c
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [W]
  constructor <;> intro h <;> linear_combination h

theorem W_disc (c : ℂ) : (W c).Δ = -432 * c ^ 2 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, W]
  ring

theorem W_isElliptic (c : ℂ) (hc : c ≠ 0) : (W c).IsElliptic :=
  ⟨by rw [W_disc]; exact Ne.isUnit (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))⟩

theorem W_nonsingular (c : ℂ) (hc : c ≠ 0) (q : ℂ × ℂ) (hq : q ∈ C c) :
    (W c).toAffine.Nonsingular (-q.2) q.1 := by
  have := W_isElliptic c hc
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.1 ((W_equation_iff c q.1 q.2).2 hq)

theorem W_c4 (c : ℂ) : (W c).c₄ = 0 := by
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, W]

/-- All the curves `C_c`, `c ≠ 0`, have `j = 0`: they are mutually isomorphic, and the moduli of
the fibres `X_c` come from the differential `(1 + t) dt / 2z`, not from the curve. -/
theorem W_j (c : ℂ) [(W c).IsElliptic] : (W c).j = 0 :=
  (W c).j_eq_zero (W_c4 c)

/-- The scaling `(Z, T) ↦ (s³Z, s²T)` identifies `C_1` with `C_{s⁶}`. -/
def scaleEquiv (s : ℂ) (hs : s ≠ 0) : C 1 ≃ C (s ^ 6) where
  toFun q := ⟨(s ^ 3 * q.1.1, s ^ 2 * q.1.2), by
    have h : q.1.1 ^ 2 + q.1.2 ^ 3 = 1 := q.2
    show (s ^ 3 * q.1.1) ^ 2 + (s ^ 2 * q.1.2) ^ 3 = s ^ 6
    linear_combination s ^ 6 * h⟩
  invFun q := ⟨(q.1.1 / s ^ 3, q.1.2 / s ^ 2), by
    have h : q.1.1 ^ 2 + q.1.2 ^ 3 = s ^ 6 := q.2
    show (q.1.1 / s ^ 3) ^ 2 + (q.1.2 / s ^ 2) ^ 3 = 1
    field_simp
    linear_combination h⟩
  left_inv q := by
    apply Subtype.ext
    simp only
    ext <;> field_simp
  right_inv q := by
    apply Subtype.ext
    simp only
    ext <;> field_simp

/-- Pullback of the integrand of `(1 + t) dt / 2z` along `t = s²T(τ)`, `z = s³Z(τ)`:
it is `s⁻¹ T'/(2Z) + s T T'/(2Z)`, i.e. `s⁻¹ α + s β` with `α = dT/2Z`, `β = T dT/2Z`. -/
theorem pullback_integrand (s Z T T' : ℂ) (hs : s ≠ 0) (hZ : Z ≠ 0) :
    (1 + s ^ 2 * T) * (s ^ 2 * T') / (2 * (s ^ 3 * Z)) =
      s⁻¹ * (T' / (2 * Z)) + s * (T * T' / (2 * Z)) := by
  field_simp

/-! ## Part 5. Periods as fibrewise residues -/

/-- Any holomorphic lift `x ↦ (x, 0, Z(x), t)` of a point `(z₀, t)` of `C_c` into `X_c` has
`Z'(0) = -(1 + t)/(2z₀)`. -/
theorem lift_deriv {c t z₀ : ℂ} {Z : ℂ → ℂ} (hZ : DifferentiableAt ℂ Z 0) (h0 : Z 0 = z₀)
    (hz₀ : z₀ ≠ 0) (heq : ∀ᶠ x in 𝓝 0, Z x ^ 2 + t ^ 3 + x * (1 + t) = c) :
    deriv Z 0 = -(1 + t) / (2 * z₀) := by
  have hF : HasDerivAt (fun x => Z x ^ 2 + t ^ 3 + x * (1 + t))
      (↑2 * Z 0 ^ (2 - 1) * deriv Z 0 + 1 * (1 + t)) 0 :=
    ((hZ.hasDerivAt.fun_pow 2).add_const (t ^ 3)).fun_add ((hasDerivAt_id' 0).mul_const (1 + t))
  have hc : HasDerivAt (fun x => Z x ^ 2 + t ^ 3 + x * (1 + t)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) c).congr_of_eventuallyEq heq
  have key := hF.unique hc
  rw [h0] at key
  norm_num at key
  rw [eq_div_iff (mul_ne_zero two_ne_zero hz₀)]
  linear_combination key

/-- A holomorphic lift exists on a closed disc: `Z(x) = z₀ (1 - x(1 + t)/z₀²)^{1/2}`. -/
theorem exists_lift {c t z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hc : z₀ ^ 2 + t ^ 3 = c) :
    ∃ R : ℝ, 0 < R ∧ ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z (closedBall 0 R) ∧ Z 0 = z₀ ∧
      ∀ x ∈ closedBall (0 : ℂ) R, Z x ^ 2 + t ^ 3 + x * (1 + t) = c := by
  have hn : 0 < ‖z₀‖ ^ 2 := by positivity
  set R : ℝ := ‖z₀‖ ^ 2 / (2 * (‖1 + t‖ + 1))
  have hR : 0 < R := by positivity
  set w : ℂ → ℂ := fun x => -(x * (1 + t) / z₀ ^ 2)
  have hw : ∀ x ∈ closedBall (0 : ℂ) R, ‖w x‖ < 1 := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have e : ‖w x‖ = ‖x‖ * ‖1 + t‖ / ‖z₀‖ ^ 2 := by
      simp [w, norm_pow]
    rw [e, div_lt_one hn]
    have h1 : ‖x‖ * ‖1 + t‖ ≤ R * ‖1 + t‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have h2 : R * ‖1 + t‖ < ‖z₀‖ ^ 2 := by
      have hd : 0 < 2 * (‖1 + t‖ + 1) := by positivity
      simp only [R]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
      nlinarith [norm_nonneg (1 + t)]
    linarith
  refine ⟨R, hR, fun x => z₀ * (1 + w x) ^ ((2 : ℕ) : ℂ)⁻¹, ?_, ?_, ?_⟩
  · intro x hx
    have hd : DifferentiableAt ℂ (fun x => 1 + w x) x := by
      simp only [w]
      fun_prop
    exact ((hd.cpow_const (mem_slitPlane_of_norm_lt_one (hw x hx))).const_mul z₀)
      |>.differentiableWithinAt
  · simp [w]
  · intro x _
    have e : ((1 + w x) ^ ((2 : ℕ) : ℂ)⁻¹) ^ 2 = 1 + w x := cpow_nat_inv_pow _ two_ne_zero
    rw [mul_pow, e]
    simp only [w]
    field_simp
    linear_combination hc

/-- The fibrewise residue: integrating `η = -z x⁻² dx ∧ dt` over the circle `|x| = R` of a lift
gives `2πi (1 + t)/(2z₀)`, the integrand of `2πi (1 + t) dt / 2z` on `C_c`. -/
theorem fiber_residue {c t z₀ : ℂ} {Z : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hZ : DifferentiableOn ℂ Z (closedBall 0 R)) (h0 : Z 0 = z₀) (hz₀ : z₀ ≠ 0)
    (heq : ∀ x ∈ closedBall (0 : ℂ) R, Z x ^ 2 + t ^ 3 + x * (1 + t) = c) :
    (∮ x in C(0, R), -(Z x / x ^ 2)) = 2 * π * I * ((1 + t) / (2 * z₀)) := by
  have hball : closedBall (0 : ℂ) R ∈ 𝓝 0 := closedBall_mem_nhds 0 hR
  have hd := lift_deriv (hZ.differentiableAt hball) h0 hz₀ (Filter.eventually_of_mem hball heq)
  have hC := hZ.deriv_eq_smul_circleIntegral hR
  have e : (fun x : ℂ => -(Z x / x ^ 2)) = fun x => (-1 : ℂ) • ((1 / (x - 0) ^ 2) • Z x) := by
    funext x
    simp only [smul_eq_mul, sub_zero]
    ring
  rw [e, circleIntegral.integral_smul, hC, hd]
  simp only [smul_eq_mul]
  ring

/-- For every point `(z₀, t)` of `C_c` with `z₀ ≠ 0` there is a holomorphic lift on a disc, and
its fibrewise residue is `2πi (1 + t)/(2z₀)`. -/
theorem period_integrand {c t z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hc : z₀ ^ 2 + t ^ 3 = c) :
    ∃ R : ℝ, 0 < R ∧ ∃ Z : ℂ → ℂ, Z 0 = z₀ ∧
      (∀ x ∈ closedBall (0 : ℂ) R, p ![x, 0, Z x, t] = c) ∧
      (∮ x in C(0, R), -(Z x / x ^ 2)) = 2 * π * I * ((1 + t) / (2 * z₀)) := by
  obtain ⟨R, hR, Z, hZ, h0, heq⟩ := exists_lift hz₀ hc
  refine ⟨R, hR, Z, h0, fun x hx => ?_, fiber_residue hR hZ h0 hz₀ heq⟩
  rw [← heq x hx]
  simp [p]

/-! ## Part 6. The point at infinity of `C_1` -/

/-- Uniqueness of small solutions of `v - v³ = w` (the chart `v + u³ = v³` at infinity). -/
theorem chart_unique {v₁ v₂ : ℂ} (h₁ : ‖v₁‖ < 1 / 2) (h₂ : ‖v₂‖ < 1 / 2)
    (h : v₁ - v₁ ^ 3 = v₂ - v₂ ^ 3) : v₁ = v₂ := by
  have hf : (v₁ - v₂) * (1 - (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 hf with k | k
  · exact sub_eq_zero.1 k
  · exfalso
    have e : v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2 = 1 := by linear_combination -k
    have hb : ‖v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2‖ < 1 := by
      calc ‖v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2‖ ≤ ‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2 := by
            refine (norm_add_le _ _).trans ?_
            gcongr
            · refine (norm_add_le _ _).trans ?_
              rw [norm_pow, norm_mul]
            · rw [norm_pow]
        _ < 1 := by nlinarith [norm_nonneg v₁, norm_nonneg v₂]
    rw [e, norm_one] at hb
    exact lt_irrefl _ hb

/-- The small branch `V` of `v + u³ = v³` is odd, since `u ↦ -V(-u)` is another small branch. -/
theorem chart_odd {ρ : ℝ} {V : ℂ → ℂ} (hV : ∀ u ∈ ball (0 : ℂ) ρ, V u + u ^ 3 = V u ^ 3)
    (hs : ∀ u ∈ ball (0 : ℂ) ρ, ‖V u‖ < 1 / 2) (u : ℂ) (hu : u ∈ ball (0 : ℂ) ρ) :
    V (-u) = -V u := by
  have hu' : -u ∈ ball (0 : ℂ) ρ := by simpa using hu
  have h1 := hV u hu
  have h2 := hV (-u) hu'
  have hn : ‖-V u‖ < 1 / 2 := by rw [norm_neg]; exact hs u hu
  refine chart_unique (hs (-u) hu') hn ?_
  linear_combination h2 + h1

/-- At infinity, `T = u/V(u)` and `Z = 1/V(u)` on `v + u³ = v³`. The coefficient of
`α = dT/(2Z)` with respect to `du` is `T' V / 2`, and `T' V (1 - 3V²) = -2`; so `α = -du/(1 - 3V²)`,
holomorphic and equal to `-du` at `u = 0`. -/
theorem alpha_at_infinity {V : ℂ → ℂ} {u₀ : ℂ} (hV : DifferentiableAt ℂ V u₀)
    (hrel : ∀ᶠ u in 𝓝 u₀, V u + u ^ 3 = V u ^ 3) (hv : V u₀ ≠ 0) :
    deriv (fun u => u / V u) u₀ * V u₀ * (1 - 3 * V u₀ ^ 2) = -2 := by
  have hF : HasDerivAt (fun u => V u + u ^ 3 - V u ^ 3)
      (deriv V u₀ + ↑3 * u₀ ^ (3 - 1) * 1 - ↑3 * V u₀ ^ (3 - 1) * deriv V u₀) u₀ :=
    (hV.hasDerivAt.fun_add ((hasDerivAt_id' u₀).fun_pow 3)).fun_sub (hV.hasDerivAt.fun_pow 3)
  have hc : HasDerivAt (fun u => V u + u ^ 3 - V u ^ 3) 0 u₀ :=
    (hasDerivAt_const u₀ (0 : ℂ)).congr_of_eventuallyEq
      (hrel.mono fun u hu => by simp only; rw [hu, sub_self])
  have key := hF.unique hc
  norm_num at key
  have hq : HasDerivAt (fun u => u / V u) ((1 * V u₀ - u₀ * deriv V u₀) / V u₀ ^ 2) u₀ :=
    (hasDerivAt_id' u₀).fun_div hV.hasDerivAt hv
  rw [hq.deriv]
  have hd : deriv V u₀ * (1 - 3 * V u₀ ^ 2) = -3 * u₀ ^ 2 := by linear_combination key
  have hrel0 : V u₀ + u₀ ^ 3 = V u₀ ^ 3 := hrel.self_of_nhds
  have hnum : (1 * V u₀ - u₀ * deriv V u₀) * (1 - 3 * V u₀ ^ 2) = -2 * V u₀ := by
    linear_combination (-u₀) * hd + 3 * hrel0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hv)]
  linear_combination V u₀ * hnum

/-- The coefficient `b(u) = -(u/V(u))/(1 - 3V(u)²)` of `β = Tα` is even whenever `V` is odd. -/
theorem beta_coeff_even {V : ℂ → ℂ} (u : ℂ) (hV : V (-u) = -V u) :
    -(-u / V (-u)) / (1 - 3 * V (-u) ^ 2) = -(u / V u) / (1 - 3 * V u ^ 2) := by
  rw [hV, neg_div_neg_eq, neg_sq]

/-- An even function has zero integral over a circle centred at `0`; applied to `β` this is the
vanishing of its residue at infinity. -/
theorem circleIntegral_eq_zero_of_even (f : ℂ → ℂ) (R : ℝ)
    (hf : ∀ u ∈ sphere (0 : ℂ) |R|, f (-u) = f u) : (∮ u in C(0, R), f u) = 0 := by
  set g : ℝ → ℂ := fun θ => circleMap 0 R θ * I * f (circleMap 0 R θ)
  have hint : (∮ u in C(0, R), f u) = ∫ θ in (0 : ℝ)..2 * π, g θ := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul, g]
  have hπ : ∀ θ : ℝ, circleMap 0 R (θ + π) = -circleMap 0 R θ := by
    intro θ
    simp only [circleMap_zero]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hg : ∀ θ, g (θ + π) = -g θ := by
    intro θ
    simp only [g, hπ]
    rw [hf (circleMap 0 R θ) (by simp [norm_circleMap_zero])]
    ring
  have hper : Function.Periodic g (2 * π) := by
    intro θ
    simp only [g]
    rw [periodic_circleMap 0 R θ]
  have e1 : (∫ θ in (0 : ℝ)..2 * π, g (θ + π)) = ∫ θ in (0 : ℝ)..2 * π, g θ := by
    rw [intervalIntegral.integral_comp_add_right (f := g) π, zero_add]
    have := hper.intervalIntegral_add_eq π 0
    rw [add_comm (2 * π) π, this, zero_add]
  have e2 : (∫ θ in (0 : ℝ)..2 * π, g (θ + π)) = -∫ θ in (0 : ℝ)..2 * π, g θ := by
    simp only [hg, intervalIntegral.integral_neg]
  rw [hint]
  have : (∫ θ in (0 : ℝ)..2 * π, g θ) = -∫ θ in (0 : ℝ)..2 * π, g θ := e1.symm.trans e2
  have h2 : (2 : ℂ) * (∫ θ in (0 : ℝ)..2 * π, g θ) = 0 := by linear_combination this
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ## Part 7. The period line and non-isotriviality -/

/-- The period vector `P_α + r P_β` (in a fixed integral basis of `H₁(C_1) ≅ ℤ²`). -/
def periodVec (Pa Pb : Fin 2 → ℂ) (r : ℂ) : Fin 2 → ℂ := Pa + r • Pb

/-- An integral change of basis acting on a period vector. -/
def intAct (g : Matrix (Fin 2) (Fin 2) ℤ) (w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (g.map (Int.cast : ℤ → ℂ)).mulVec w

/-- `r ↦ [P_α + r P_β]` is injective into `ℙ¹` when `P_α`, `P_β` are independent. -/
theorem period_line_inj {Pa Pb : Fin 2 → ℂ} (h : LinearIndependent ℂ ![Pa, Pb]) {r r' μ : ℂ}
    (e : periodVec Pa Pb r = μ • periodVec Pa Pb r') : μ = 1 ∧ r = r' := by
  have h0 : (1 - μ) • Pa + (r - μ * r') • Pb = 0 := by
    simp only [periodVec] at e
    have e' : Pa + r • Pb - μ • (Pa + r' • Pb) = 0 := sub_eq_zero.2 e
    rw [← e']
    module
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ h0
  have hμ : μ = 1 := (sub_eq_zero.1 h1).symm
  refine ⟨hμ, ?_⟩
  rw [hμ, one_mul] at h2
  exact sub_eq_zero.1 h2

theorem periodVec_ne_zero {Pa Pb : Fin 2 → ℂ} (h : LinearIndependent ℂ ![Pa, Pb]) (r : ℂ) :
    periodVec Pa Pb r ≠ 0 := by
  intro e
  have := (LinearIndependent.pair_iff.1 h 1 r (by simpa [periodVec] using e)).1
  exact one_ne_zero this

/-- Fixing `s₀`, the parameters `c = s⁶` whose period line lies in the orbit of the period line
of `s₀` under integral matrices form a countable set. -/
theorem countable_class {Pa Pb : Fin 2 → ℂ} (h : LinearIndependent ℂ ![Pa, Pb]) (s₀ : ℂ) :
    {c : ℂ | ∃ s : ℂ, s ^ 6 = c ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∃ μ : ℂ,
      periodVec Pa Pb (s ^ 2) = μ • intAct g (periodVec Pa Pb (s₀ ^ 2))}.Countable := by
  have hcount : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have hsub : {c : ℂ | ∃ s : ℂ, s ^ 6 = c ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∃ μ : ℂ,
      periodVec Pa Pb (s ^ 2) = μ • intAct g (periodVec Pa Pb (s₀ ^ 2))} ⊆
      ⋃ g : Matrix (Fin 2) (Fin 2) ℤ, {c : ℂ | ∃ s : ℂ, s ^ 6 = c ∧ ∃ μ : ℂ,
        periodVec Pa Pb (s ^ 2) = μ • intAct g (periodVec Pa Pb (s₀ ^ 2))} := by
    rintro c ⟨s, hs, g, μ, e⟩
    exact mem_iUnion.2 ⟨g, s, hs, μ, e⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun g => Set.Subsingleton.countable ?_)
  rintro c₁ ⟨s₁, rfl, μ₁, e₁⟩ c₂ ⟨s₂, rfl, μ₂, e₂⟩
  set w := intAct g (periodVec Pa Pb (s₀ ^ 2))
  have hμ₂ : μ₂ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e₂
    exact periodVec_ne_zero h _ e₂
  have e : periodVec Pa Pb (s₁ ^ 2) = (μ₁ * μ₂⁻¹) • periodVec Pa Pb (s₂ ^ 2) := by
    rw [e₁, e₂, smul_smul, mul_assoc, inv_mul_cancel₀ hμ₂, mul_one]
  have hr := (period_line_inj h e).2
  calc s₁ ^ 6 = (s₁ ^ 2) ^ 3 := by ring
    _ = (s₂ ^ 2) ^ 3 := by rw [hr]
    _ = s₂ ^ 6 := by ring

theorem exists_sixth_root (c : ℂ) (hc : c ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧ s ^ 6 = c := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 6)
  refine ⟨s, ?_, hs⟩
  rintro rfl
  exact hc (by rw [← hs]; ring)

/-- A cofinite set of parameters (e.g. a nonempty Zariski-open subset of `ℂ`) minus `0` is
uncountable. -/
theorem uncountable_of_cofinite (S : Set ℂ) (hS : Sᶜ.Finite) : ¬ (S \ {0}).Countable := by
  intro h
  apply not_countable_complex
  have : (Set.univ : Set ℂ) ⊆ (S \ {0}) ∪ (Sᶜ ∪ {0}) := by
    intro c _
    by_cases hc : c ∈ S
    · by_cases h0 : c = 0
      · exact Or.inr (Or.inr h0)
      · exact Or.inl ⟨hc, h0⟩
    · exact Or.inr (Or.inl hc)
  exact (h.union (hS.countable.union (Set.countable_singleton 0))).mono this

/-- **Non-isotriviality.** Let `R` be an equivalence relation on parameters (algebraic
isomorphism of fibres). Suppose that whenever `X_{s⁶}` and `X_{s'⁶}` are related, the period
vector of `s'` is a scalar multiple of an integral transform of that of `s` (invariance of the
projective period functional), and that `P_α`, `P_β` are linearly independent. Then every
cofinite set of parameters contains an uncountable set of nonzero parameters which are pairwise
unrelated. -/
theorem uncountably_many_classes {Pa Pb : Fin 2 → ℂ} (h : LinearIndependent ℂ ![Pa, Pb])
    (R : Setoid ℂ)
    (hR : ∀ s s' : ℂ, s ≠ 0 → s' ≠ 0 → R (s ^ 6) (s' ^ 6) →
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∃ μ : ℂ,
        periodVec Pa Pb (s' ^ 2) = μ • intAct g (periodVec Pa Pb (s ^ 2)))
    (S : Set ℂ) (hS : Sᶜ.Finite) :
    ∃ T ⊆ S \ {0}, ¬ T.Countable ∧ T.Pairwise fun a b => ¬ R a b := by
  -- each class meets `ℂ*` in a countable set
  have hclass : ∀ c : ℂ, c ≠ 0 → {c' : ℂ | c' ≠ 0 ∧ R c c'}.Countable := by
    intro c hc
    obtain ⟨s₀, hs₀, rfl⟩ := exists_sixth_root c hc
    refine (countable_class h s₀).mono ?_
    rintro c' ⟨hc', hR'⟩
    obtain ⟨s, hs, rfl⟩ := exists_sixth_root c' hc'
    obtain ⟨g, μ, e⟩ := hR s₀ s hs₀ hs hR'
    exact ⟨s, rfl, g, μ, e⟩
  set S' := S \ {0}
  let R' : Setoid S' := R.comap Subtype.val
  set T : Set ℂ := Set.range fun q : Quotient R' => (q.out : S').1
  refine ⟨T, ?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (q.out : S').2
  · intro hT
    apply uncountable_of_cofinite S hS
    have hcov : S' ⊆ ⋃ c ∈ T, {c' : ℂ | c' ≠ 0 ∧ R c c'} := by
      intro c hc
      refine mem_biUnion (x := ((Quotient.mk R' ⟨c, hc⟩).out : S').1) ⟨_, rfl⟩ ⟨hc.2, ?_⟩
      exact Quotient.mk_out (s := R') ⟨c, hc⟩
    refine (hT.biUnion fun c hc => ?_).mono hcov
    obtain ⟨q, rfl⟩ := hc
    exact hclass _ (q.out : S').2.2
  · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hrel
    apply hne
    have : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hrel
    rw [this]

/-! ## Part 8. All `n ≥ 4` -/

/-- Restriction `ℂⁿ → ℂ⁴` to the first four coordinates. -/
def restr (n : ℕ) (hn : 4 ≤ n) : (Fin n → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castLE hn i)

/-- `p(x₁, x₂, x₃, x₄)` as a polynomial on `ℂⁿ`; its fibres are `X_c × ℂ^{n-4}`. -/
def pn (n : ℕ) (hn : 4 ≤ n) (v : Fin n → ℂ) : ℂ := p (restr n hn v)

theorem restr_surjective (n : ℕ) (hn : 4 ≤ n) : Function.Surjective (restr n hn) := by
  intro w
  refine ⟨fun j => if h : (j : ℕ) < 4 then w ⟨j, h⟩ else 0, ?_⟩
  funext i
  simp [restr, i.2]

theorem hasStrictFDerivAt_pn (n : ℕ) (hn : 4 ≤ n) (v : Fin n → ℂ) :
    HasStrictFDerivAt (pn n hn) ((dp (restr n hn v)).comp (restr n hn)) v :=
  (hasStrictFDerivAt_p _).comp v (restr n hn).hasStrictFDerivAt

theorem range_dpn (n : ℕ) (hn : 4 ≤ n) (v : Fin n → ℂ) :
    ((dp (restr n hn v)).comp (restr n hn)).range = ⊤ := by
  refine LinearMap.range_eq_top.2 fun a => ?_
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.1 (range_dp (restr n hn v)) a
  obtain ⟨w', rfl⟩ := restr_surjective n hn w
  exact ⟨w', hw⟩

/-- Every fibre of `pn` is a smooth hypersurface of `ℂⁿ`. -/
theorem pn_fiber_chart (n : ℕ) (hn : 4 ≤ n) (v : Fin n → ℂ) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℂ) (ℂ × ((dp (restr n hn v)).comp (restr n hn)).ker),
      v ∈ e.source ∧ ∀ w ∈ e.source, (e w).1 = pn n hn w :=
  ⟨(hasStrictFDerivAt_pn n hn v).implicitToOpenPartialHomeomorph _ _ (range_dpn n hn v),
    (hasStrictFDerivAt_pn n hn v).mem_implicitToOpenPartialHomeomorph_source (range_dpn n hn v),
    fun w _ =>
      (hasStrictFDerivAt_pn n hn v).implicitToOpenPartialHomeomorph_fst (range_dpn n hn v) w⟩

end

end ZaidenbergContractibleFiber
