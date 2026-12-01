import Mathlib

/-!
# Ivrii's conjecture for 3-periodic outer symplectic billiards

This file formalizes the resolution of the problem posed by S. Tabachnikov in
*Open problems in billiards and quantitative symplectic geometry* (`arXiv:2602.12896v1`,
2026): prove Ivrii's conjecture for 3-periodic multidimensional outer symplectic billiards
with respect to a strictly convex closed hypersurface.

## Setting

* `E` is a finite-dimensional real inner product space with a compatible linear complex
  structure `J` (`J ∘ J = -1`, `⟪J u, J v⟫ = ⟪u, v⟫`), so `ω u v = ⟪J u, v⟫` is a linear
  symplectic form. On `EuclideanSpace ℝ (Fin (2 * n))` the standard such `J` is `stdJ n`.
* The convex body `K` is given by its support function `h`, which is positively
  `1`-homogeneous and `C²` away from `0` with gradient `γ = ∇h` (the inverse Gauss map,
  `γ u` is the boundary point with outward normal `u`). Strict convexity with positive
  definite Weingarten map is encoded by positive definiteness of the Hessian `dγ w` on `w⊥`
  (the Hessian of the support function is the inverse of the Weingarten map there).
* `K = {z | ∀ u, ⟪z, u⟫ ≤ h u}` and `frontier K = γ '' {0}ᶜ`.
* The phase space `Kᶜ` is parametrized by `w ≠ 0` via `P w = γ w - J w`; the outer symplectic
  billiard map is `T = Q ∘ P⁻¹` with `Q w = γ w + J w`. With `w = τ u`, `‖u‖ = 1`, this is
  `γ u - τ J u ↦ γ u + τ J u` (`T_spec`).

## Main results

* `Table.T_bijOn`, `Table.contDiffAt_T`, `Table.hasStrictFDerivAt_T`, `Table.T_symplectic`:
  `T` is a `C¹` bijection of `Kᶜ` with `C¹` inverse `T⁻¹ = rev.T`, derivative
  `dT = (H + J) (H - J)⁻¹`, and `T^* ω = ω`.
* `Table.T3_deriv_ne_id`, `Table.finrank_ker_lt`: at a 3-periodic point, `d(T³) ≠ I`.
* `Table.measure_P3`, `Table.interior_P3`: the 3-periodic set has Haar (Lebesgue) measure
  zero and empty interior.
* `Table.P3G_subset`: every non-backtracking 3-periodic orbit of the unoriented
  correspondence `G` is a 3-periodic orbit of `T`, so `P3G` is also null with empty interior.
* `ivrii_three_periodic`: the statement on `EuclideanSpace ℝ (Fin (2 * n))` with `volume`.
* `sphereTable_P3`: for the unit sphere, `P3 = sphere 0 2`, so codimension one is sharp.
-/

open Set Filter Topology Metric MeasureTheory Function
open scoped RealInnerProductSpace

namespace TabachnikovOuterSymplecticBilliardIvrii

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The real inner product as a continuous bilinear map. -/
def innerCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (innerₗ E) 1 fun x y => by
    rw [one_mul]; exact norm_inner_le_norm (𝕜 := ℝ) x y

omit [FiniteDimensional ℝ E] in
@[simp] lemma innerCLM_apply (x y : E) : innerCLM x y = ⟪x, y⟫ := rfl

/-- An outer symplectic billiard table: a compatible complex structure `J` and the support
function `h` of a strictly convex body with `C²` boundary and positive curvature. -/
structure Table (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- The complex structure; `ω u v = ⟪J u, v⟫`. -/
  J : E →L[ℝ] E
  J_J : ∀ v, J (J v) = -v
  inner_J_J : ∀ u v, ⟪J u, J v⟫ = ⟪u, v⟫
  /-- The support function of the convex body. -/
  h : E → ℝ
  /-- The gradient of `h` (the inverse Gauss map on the unit sphere). -/
  γ : E → E
  hasGradientAt : ∀ w, w ≠ 0 → HasGradientAt h (γ w) w
  γ_smooth : ContDiffOn ℝ 1 γ {0}ᶜ
  homog : ∀ c : ℝ, 0 < c → ∀ w, h (c • w) = c * h w
  hess_pos : ∀ w, w ≠ 0 → ∀ v, v ≠ 0 → ⟪v, w⟫ = 0 → 0 < ⟪fderiv ℝ γ w v, v⟫

namespace Table

variable (t : Table E)

/-- The linear symplectic form `ω u v = ⟪J u, v⟫`. -/
def ω (u v : E) : ℝ := ⟪t.J u, v⟫

/-- The convex body with support function `h`. -/
def K : Set E := {z | ∀ u, ⟪z, u⟫ ≤ t.h u}

/-- The Hessian operator of `h`, i.e. the derivative of `γ = ∇h`. -/
def H (w : E) : E →L[ℝ] E := fderiv ℝ t.γ w

/-- Phase-space chart `P w = γ w - J w` (the starting point of the chord with data `w`). -/
def P (w : E) : E := t.γ w - t.J w

/-- `Q w = γ w + J w` (the end point of the chord with data `w`). -/
def Q (w : E) : E := t.γ w + t.J w

/-- The outer symplectic billiard map `T = Q ∘ P⁻¹` on `Kᶜ`. -/
def T (x : E) : E := t.Q (invFunOn t.P {0}ᶜ x)

/-- Points of period three of `T`. -/
def P3 : Set E := {x | x ∉ t.K ∧ t.T (t.T (t.T x)) = x}

/-- `u` is an outward normal of a supporting hyperplane of `K` at `m ∈ K`. -/
def IsSupportNormal (m u : E) : Prop := m ∈ t.K ∧ ∀ z ∈ t.K, ⟪z - m, u⟫ ≤ 0

/-- The unoriented outer symplectic billiard correspondence: the midpoint `m` of `x, y` lies on
`∂K` with unit outward normal `u`, and `y - x` is a nonzero vector of the characteristic line
`ℝ J u`. -/
def G : Set (E × E) :=
  {p | p.1 ∉ t.K ∧ p.2 ∉ t.K ∧ ∃ u, ‖u‖ = 1 ∧ t.IsSupportNormal ((1 / 2 : ℝ) • (p.1 + p.2)) u ∧
    ∃ τ : ℝ, τ ≠ 0 ∧ p.2 - p.1 = τ • t.J u}

/-- Starting points of non-backtracking 3-periodic orbits of `G`. -/
def P3G : Set E :=
  {x | ∃ y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ (x, y) ∈ t.G ∧ (y, z) ∈ t.G ∧ (z, x) ∈ t.G}

/-- The table with reversed orientation `J ↦ -J`; its billiard map is `T⁻¹`. -/
def rev : Table E where
  J := -t.J
  J_J v := by simp [t.J_J]
  inner_J_J u v := by simp [t.inner_J_J]
  h := t.h
  γ := t.γ
  hasGradientAt := t.hasGradientAt
  γ_smooth := t.γ_smooth
  homog := t.homog
  hess_pos := t.hess_pos

lemma rev_P : t.rev.P = t.Q := by
  funext w; simp [P, Q, rev, sub_neg_eq_add]

lemma rev_Q : t.rev.Q = t.P := by
  funext w; simp [P, Q, rev, sub_eq_add_neg]

lemma rev_K : t.rev.K = t.K := rfl

lemma rev_H : t.rev.H = t.H := rfl

/-! ### The complex structure -/

lemma inner_J_left (u v : E) : ⟪t.J u, v⟫ = -⟪u, t.J v⟫ := by
  have := t.inner_J_J (t.J u) v
  rw [t.J_J, inner_neg_left] at this
  linarith

lemma inner_J_self (u : E) : ⟪t.J u, u⟫ = 0 := by
  have h1 := t.inner_J_left u u
  rw [real_inner_comm (t.J u) u] at h1
  linarith

lemma J_injective {u v : E} (h : t.J u = t.J v) : u = v := by
  have := congrArg t.J h
  rw [t.J_J, t.J_J] at this
  exact neg_injective this

lemma J_eq_zero {u : E} (h : t.J u = 0) : u = 0 :=
  t.J_injective (h.trans (map_zero t.J).symm)

lemma J_ne_zero {u : E} (hu : u ≠ 0) : t.J u ≠ 0 := fun h => hu (t.J_eq_zero h)

lemma norm_J (u : E) : ‖t.J u‖ = ‖u‖ := by
  have := t.inner_J_J u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  have h2 := congrArg Real.sqrt this
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2

/-! ### The support function -/

lemma h_zero : t.h 0 = 0 := by
  have := t.homog 2 two_pos 0
  rw [smul_zero] at this
  linarith

lemma hasFDerivAt_h {w : E} (hw : w ≠ 0) : HasFDerivAt t.h (innerCLM (t.γ w)) w := by
  have e : innerCLM (t.γ w) = InnerProductSpace.toDual ℝ E (t.γ w) := by ext v; rfl
  rw [e]
  exact (t.hasGradientAt w hw).hasFDerivAt

lemma continuousOn_h : ContinuousOn t.h {0}ᶜ := fun _ hw =>
  (t.hasFDerivAt_h hw).continuousAt.continuousWithinAt

lemma contDiffAt_γ {w : E} (hw : w ≠ 0) : ContDiffAt ℝ 1 t.γ w :=
  t.γ_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hw)

lemma hasStrictFDerivAt_γ {w : E} (hw : w ≠ 0) : HasStrictFDerivAt t.γ (t.H w) w :=
  (t.contDiffAt_γ hw).hasStrictFDerivAt one_ne_zero

lemma hasFDerivAt_γ {w : E} (hw : w ≠ 0) : HasFDerivAt t.γ (t.H w) w :=
  (t.hasStrictFDerivAt_γ hw).hasFDerivAt

lemma H_symm {w : E} (hw : w ≠ 0) (v v' : E) : ⟪t.H w v, v'⟫ = ⟪t.H w v', v⟫ := by
  have hf : ∀ᶠ y in 𝓝 w, HasFDerivAt t.h (innerCLM (t.γ y)) y :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hw) fun y hy => t.hasFDerivAt_h hy
  have hx : HasFDerivAt (fun y => innerCLM (t.γ y)) (innerCLM.comp (t.H w)) w :=
    innerCLM.hasFDerivAt.comp w (t.hasFDerivAt_γ hw)
  have := second_derivative_symmetric_of_eventually_of_real hf hx v v'
  simpa using this

lemma γ_smul {c : ℝ} (hc : 0 < c) {w : E} (hw : w ≠ 0) : t.γ (c • w) = t.γ w := by
  have hcw : c • w ≠ 0 := smul_ne_zero hc.ne' hw
  have h1 : HasFDerivAt (fun y => t.h (c • y))
      ((innerCLM (t.γ (c • w))).comp (c • ContinuousLinearMap.id ℝ E)) w :=
    (t.hasFDerivAt_h hcw).comp w ((hasFDerivAt_id w).const_smul c)
  have h2 : HasFDerivAt (fun y => t.h (c • y)) (c • innerCLM (t.γ w)) w := by
    have : (fun y => t.h (c • y)) = fun y => c * t.h y := funext fun y => t.homog c hc y
    rw [this]
    exact (t.hasFDerivAt_h hw).const_mul c
  have h3 := h1.unique h2
  apply ext_inner_right ℝ
  intro v
  have key : c * ⟪t.γ (c • w), v⟫ = c * ⟪t.γ w, v⟫ := by
    have := congrArg (fun L : E →L[ℝ] ℝ => L v) h3
    simpa [real_inner_smul_right] using this
  exact mul_left_cancel₀ hc.ne' key

omit [FiniteDimensional ℝ E] in
lemma hasDerivAt_ray (w : E) : HasDerivAt (fun s : ℝ => s • w) w 1 := by
  simpa using (hasDerivAt_id (1 : ℝ)).smul_const w

/-- Euler's identity for the `1`-homogeneous support function. -/
lemma euler {w : E} (hw : w ≠ 0) : ⟪t.γ w, w⟫ = t.h w := by
  have h1 : HasDerivAt (fun s : ℝ => t.h (s • w)) (⟪t.γ w, w⟫) 1 := by
    have := (t.hasFDerivAt_h hw).comp_hasDerivAt_of_eq (1 : ℝ) (hasDerivAt_ray w) (by simp)
    rw [innerCLM_apply] at this
    exact this
  have h2 : HasDerivAt (fun s : ℝ => t.h (s • w)) (t.h w) 1 := by
    have e : (fun s : ℝ => t.h (s • w)) =ᶠ[𝓝 1] fun s => s * t.h w := by
      filter_upwards [lt_mem_nhds one_pos] with s hs using t.homog s hs w
    exact e.hasDerivAt_iff.2 (by simpa using (hasDerivAt_id (1 : ℝ)).mul_const (t.h w))
  exact h1.unique h2

lemma H_self {w : E} (hw : w ≠ 0) : t.H w w = 0 := by
  have h1 := (t.hasFDerivAt_γ hw).comp_hasDerivAt_of_eq (1 : ℝ) (hasDerivAt_ray w) (by simp)
  have h2 : HasDerivAt (t.γ ∘ fun s : ℝ => s • w) 0 1 := by
    have e : (t.γ ∘ fun s : ℝ => s • w) =ᶠ[𝓝 1] fun _ => t.γ w := by
      filter_upwards [lt_mem_nhds one_pos] with s hs using t.γ_smul hs hw
    exact e.hasDerivAt_iff.2 (hasDerivAt_const _ _)
  exact h1.unique h2

lemma inner_H_right_self {w : E} (hw : w ≠ 0) (v : E) : ⟪t.H w v, w⟫ = 0 := by
  rw [t.H_symm hw, t.H_self hw, inner_zero_left]

omit [FiniteDimensional ℝ E] in
lemma orth_proj {w : E} (hw : w ≠ 0) (v : E) :
    ⟪v - (⟪v, w⟫ / ‖w‖ ^ 2) • w, w⟫ = 0 := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn,
    sub_self]

lemma H_quad_decomp {w : E} (hw : w ≠ 0) (v : E) :
    ⟪t.H w v, v⟫ =
      ⟪t.H w (v - (⟪v, w⟫ / ‖w‖ ^ 2) • w), v - (⟪v, w⟫ / ‖w‖ ^ 2) • w⟫ := by
  have hp : t.H w (v - (⟪v, w⟫ / ‖w‖ ^ 2) • w) = t.H w v := by
    rw [map_sub, map_smul, t.H_self hw, smul_zero, sub_zero]
  rw [hp, inner_sub_right, real_inner_smul_right, t.inner_H_right_self hw, mul_zero, sub_zero]

lemma H_nonneg {w : E} (hw : w ≠ 0) (v : E) : 0 ≤ ⟪t.H w v, v⟫ := by
  rw [t.H_quad_decomp hw v]
  by_cases hp : v - (⟪v, w⟫ / ‖w‖ ^ 2) • w = 0
  · rw [hp, map_zero, inner_zero_left]
  · exact (t.hess_pos w hw _ hp (orth_proj hw v)).le

lemma H_quad_eq_zero {w : E} (hw : w ≠ 0) {v : E} (hv : ⟪t.H w v, v⟫ = 0) :
    v = (⟪v, w⟫ / ‖w‖ ^ 2) • w := by
  rw [t.H_quad_decomp hw v] at hv
  by_contra hne
  exact (t.hess_pos w hw _ (sub_ne_zero.2 hne) (orth_proj hw v)).ne' hv

/-! ### Convexity: `γ w` is the support point in direction `w` -/

lemma support_ineq_segment {w u : E}
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, w + s • (u - w) ≠ 0) : ⟪t.γ w, u⟫ ≤ t.h u := by
  have hw : w ≠ 0 := by simpa using hseg 0 (by simp)
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => w + s • (u - w)) (u - w) s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const (u - w)).const_add w
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => t.h (w + s • (u - w)))
      ⟪t.γ (w + s • (u - w)), u - w⟫ s := by
    intro s hs
    have := (t.hasFDerivAt_h (hseg s hs)).comp_hasDerivAt s (hpath s)
    rw [innerCLM_apply] at this
    exact this
  have hψ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => ⟪t.γ (w + s • (u - w)), u - w⟫)
      ⟪t.H (w + s • (u - w)) (u - w), u - w⟫ s := by
    intro s hs
    have h1 := (t.hasFDerivAt_γ (hseg s hs)).comp_hasDerivAt s (hpath s)
    have h2 := h1.inner ℝ (hasDerivAt_const s (u - w))
    simp only [inner_zero_right, zero_add] at h2
    exact h2
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => t.h (w + s • (u - w)))
    (fun s => ⟪t.γ (w + s • (u - w)), u - w⟫) zero_lt_one
    (fun s hs => (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs => hφ s (Ioo_subset_Icc_self hs))
  have hξIcc : Icc 0 ξ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hξ.2.le
  obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope
    (fun s => ⟪t.γ (w + s • (u - w)), u - w⟫)
    (fun s => ⟪t.H (w + s • (u - w)) (u - w), u - w⟫) hξ.1
    (fun s hs => (hψ s (hξIcc hs)).continuousAt.continuousWithinAt)
    (fun s hs => hψ s (hξIcc (Ioo_subset_Icc_self hs)))
  have hnn : 0 ≤ ⟪t.H (w + η • (u - w)) (u - w), u - w⟫ :=
    t.H_nonneg (hseg η ⟨hη.1.le, (hη.2.trans hξ.2).le⟩) (u - w)
  have h0 : w + (0 : ℝ) • (u - w) = w := by simp
  have h1 : w + (1 : ℝ) • (u - w) = u := by simp
  rw [h0, h1, sub_zero, div_one] at hξeq
  rw [h0, sub_zero] at hηeq
  have hA : 0 ≤ ⟪t.γ (w + ξ • (u - w)), u - w⟫ - ⟪t.γ w, u - w⟫ := by
    have := mul_nonneg hnn hξ.1.le
    rwa [hηeq, div_mul_cancel₀ _ hξ.1.ne'] at this
  rw [hξeq] at hA
  have he := t.euler hw
  rw [inner_sub_right] at hA
  linarith

lemma seg_J_ne {w : E} (hw : w ≠ 0) (σ : ℝ) (hσ : σ ≠ 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, t.J w + s • (σ • w - t.J w) ≠ 0 := by
  intro s _ hs
  have h1 := congrArg (fun z => ⟪z, w⟫) hs
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    t.inner_J_self, inner_zero_left, real_inner_self_eq_norm_sq, zero_add, sub_zero] at h1
  have hn : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
  have hs0 : s = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (mul_ne_zero hσ hn.ne')
  rw [hs0, zero_smul, add_zero] at hs
  exact t.J_ne_zero hw hs

lemma h_add_h_neg {w : E} (hw : w ≠ 0) : 0 ≤ t.h w + t.h (-w) := by
  have s1 := t.seg_J_ne hw 1 one_ne_zero
  have s2 := t.seg_J_ne hw (-1) (by norm_num)
  simp only [one_smul] at s1
  simp only [neg_smul, one_smul] at s2
  have h1 := t.support_ineq_segment s1
  have h2 := t.support_ineq_segment s2
  rw [inner_neg_right] at h2
  linarith

/-- Every `γ w` lies in `K` (gradient inequality for the convex function `h`). -/
lemma γ_mem_K {w : E} (hw : w ≠ 0) : t.γ w ∈ t.K := by
  intro u
  by_cases hseg : ∀ s ∈ Icc (0 : ℝ) 1, w + s • (u - w) ≠ 0
  · exact t.support_ineq_segment hseg
  push Not at hseg
  obtain ⟨s, hs, hs0⟩ := hseg
  have hs_pos : 0 < s := by
    rcases hs.1.eq_or_lt with h | h
    · subst h; simp at hs0; exact absurd hs0 hw
    · exact h
  have hsu : s • u = (s - 1) • w := by
    linear_combination (norm := module) hs0
  have hu : u = ((s - 1) / s) • w := by
    rw [div_eq_inv_mul, mul_smul, ← hsu, inv_smul_smul₀ hs_pos.ne']
  set c := (1 - s) / s with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith [hs.2]) hs_pos.le
  have hu' : u = c • (-w) := by
    rw [hu, smul_neg, ← neg_smul, hc, ← neg_div, neg_sub]
  rcases hc0.eq_or_lt with hc0 | hc0
  · rw [hu', ← hc0, zero_smul, inner_zero_right, t.h_zero]
  · rw [hu', t.homog c hc0, real_inner_smul_right, inner_neg_right, t.euler hw]
    have := t.h_add_h_neg hw
    nlinarith [mul_nonneg hc0.le this]

lemma eq_γ_of_support {z u : E} (hz : z ∈ t.K) (hu : u ≠ 0) (heq : ⟪z, u⟫ = t.h u) :
    z = t.γ u := by
  have hmin : IsLocalMin (fun v => t.h v - innerCLM z v) u := by
    refine Filter.Eventually.of_forall fun v => ?_
    have := hz v
    simp only [innerCLM_apply]
    linarith
  have hd : HasFDerivAt (fun v => t.h v - innerCLM z v) (innerCLM (t.γ u) - innerCLM z) u :=
    (t.hasFDerivAt_h hu).sub (innerCLM z).hasFDerivAt
  have h0 := hmin.hasFDerivAt_eq_zero hd
  apply ext_inner_right ℝ
  intro v
  have := congrArg (fun L : E →L[ℝ] ℝ => L v) h0
  simp only [sub_apply, innerCLM_apply, zero_apply]
    at this
  linarith

lemma inner_lt_of_ne {z u : E} (hz : z ∈ t.K) (hu : u ≠ 0) (hne : z ≠ t.γ u) :
    ⟪z - t.γ u, u⟫ < 0 := by
  have h1 := hz u
  have h2 : ⟪z, u⟫ ≠ t.h u := fun h => hne (t.eq_γ_of_support hz hu h)
  rw [inner_sub_left, t.euler hu]
  exact sub_neg.2 (lt_of_le_of_ne h1 h2)

lemma support_normal_eq {m u : E} (hm : t.IsSupportNormal m u) (hu : u ≠ 0) : m = t.γ u := by
  apply t.eq_γ_of_support hm.1 hu
  have h1 := hm.1 u
  have h2 := hm.2 _ (t.γ_mem_K hu)
  rw [inner_sub_left, t.euler hu] at h2
  linarith

lemma isSupportNormal_γ {w : E} (hw : w ≠ 0) : t.IsSupportNormal (t.γ w) w := by
  refine ⟨t.γ_mem_K hw, fun z hz => ?_⟩
  rw [inner_sub_left, t.euler hw]
  linarith [hz w]

lemma isClosed_K : IsClosed t.K := by
  have : t.K = ⋂ u, {z | ⟪z, u⟫ ≤ t.h u} := by ext z; simp [K]
  rw [this]
  exact isClosed_iInter fun u => isClosed_le (continuous_id.inner continuous_const)
    continuous_const

lemma K_bounded : ∃ C, ∀ z ∈ t.K, ‖z‖ ≤ C := by
  have hsub : sphere (0 : E) 1 ⊆ {0}ᶜ := by
    intro x hx h0
    rw [mem_singleton_iff] at h0
    simp [h0] at hx
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image (t.continuousOn_h.mono hsub)
  refine ⟨max C 0, fun z hz => ?_⟩
  by_cases h0 : z = 0
  · simp [h0]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hu : ‖z‖⁻¹ • z ∈ sphere (0 : E) 1 := by
      simp [norm_smul, hn]
    have h1 := hz (‖z‖⁻¹ • z)
    have h2 : t.h (‖z‖⁻¹ • z) ≤ C := hC ⟨_, hu, rfl⟩
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul] at h1
    exact (h1.trans h2).trans (le_max_left _ _)

lemma γ_ne_add {w : E} (hw : w ≠ 0) : t.γ w + w ∉ t.K := by
  intro hK
  have := hK w
  rw [inner_add_left, t.euler hw, real_inner_self_eq_norm_sq] at this
  have : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
  linarith

/-- The boundary hypersurface `M = ∂K` is the image of the inverse Gauss map. -/
theorem frontier_K [Nontrivial E] : frontier t.K = t.γ '' {0}ᶜ := by
  apply Subset.antisymm
  · intro m hm
    have hmK : m ∈ t.K := t.isClosed_K.frontier_subset hm
    by_contra hne
    have hlt : ∀ u ∈ sphere (0 : E) 1, ⟪m, u⟫ < t.h u := by
      intro u hu
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      exact lt_of_le_of_ne (hmK u) fun h => hne ⟨u, hu0, (t.eq_γ_of_support hmK hu0 h).symm⟩
    have hsub : sphere (0 : E) 1 ⊆ {0}ᶜ := by
      intro x hx h0
      rw [mem_singleton_iff] at h0
      simp [h0] at hx
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hne' : (sphere (0 : E) 1).Nonempty := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne'
      (f := fun u => t.h u - ⟪m, u⟫)
      ((t.continuousOn_h.mono hsub).sub (continuous_const.inner continuous_id).continuousOn)
    have hδ : 0 < t.h u₀ - ⟪m, u₀⟫ := sub_pos.2 (hlt u₀ hu₀)
    have hball : ball m (t.h u₀ - ⟪m, u₀⟫) ⊆ t.K := by
      intro y hy u
      by_cases hu0 : u = 0
      · simp [hu0, t.h_zero]
      have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have hu1 : ‖u‖⁻¹ • u ∈ sphere (0 : E) 1 := by simp [norm_smul, hn.ne']
      have hm1 : t.h u₀ - ⟪m, u₀⟫ ≤ t.h (‖u‖⁻¹ • u) - ⟪m, ‖u‖⁻¹ • u⟫ := hmin hu1
      rw [t.homog _ (inv_pos.2 hn), real_inner_smul_right] at hm1
      have hyd : ⟪y - m, u⟫ ≤ ‖y - m‖ * ‖u‖ := real_inner_le_norm _ _
      have hdist : ‖y - m‖ < t.h u₀ - ⟪m, u₀⟫ := by rwa [← dist_eq_norm]
      have e1 : ⟪y, u⟫ = ⟪m, u⟫ + ⟪y - m, u⟫ := by rw [inner_sub_left]; ring
      have key : ‖u‖ * (‖u‖⁻¹ * t.h u - ‖u‖⁻¹ * ⟪m, u⟫) = t.h u - ⟪m, u⟫ := by
        field_simp
      have h1 := mul_le_mul_of_nonneg_left hm1 hn.le
      have h2 := mul_lt_mul_of_pos_right hdist hn
      rw [key] at h1
      show ⟪y, u⟫ ≤ t.h u
      nlinarith
    have : m ∈ interior t.K :=
      mem_interior.2 ⟨_, hball, isOpen_ball, mem_ball_self hδ⟩
    exact (disjoint_left.1 disjoint_interior_frontier) this hm
  · rintro _ ⟨w, hw, rfl⟩
    rw [t.isClosed_K.frontier_eq]
    refine ⟨t.γ_mem_K hw, fun hint => ?_⟩
    obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hn' : ‖w‖ ≠ 0 := hn.ne'
    obtain ⟨s, hs, hsw⟩ : ∃ s : ℝ, 0 < s ∧ s * ‖w‖ = ε / 2 :=
      ⟨ε / (2 * ‖w‖), div_pos hε (mul_pos two_pos hn), by field_simp⟩
    have hmem : t.γ w + s • w ∈ ball (t.γ w) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      linarith
    have := interior_subset (hεK hmem)
    exact t.γ_ne_add (smul_ne_zero hs.ne' hw) (by rw [t.γ_smul hs hw]; exact this)

/-! ### The chart `P` -/

lemma P_not_mem {w : E} (hw : w ≠ 0) : t.P w ∉ t.K := by
  intro hP
  have heq : ⟪t.P w, w⟫ = t.h w := by
    simp only [P, inner_sub_left, t.euler hw, t.inner_J_self, sub_zero]
  have := t.eq_γ_of_support hP hw heq
  simp only [P, sub_eq_self] at this
  exact t.J_ne_zero hw this

lemma Q_not_mem {w : E} (hw : w ≠ 0) : t.Q w ∉ t.K := by
  rw [← t.rev_P]; exact t.rev.P_not_mem hw

lemma P_injOn : InjOn t.P {0}ᶜ := by
  intro w hw w' hw' heq
  simp only [P] at heq
  by_cases hγ : t.γ w = t.γ w'
  · rw [hγ, sub_right_inj] at heq
    exact t.J_injective heq
  · exfalso
    have hw0 : w ≠ 0 := hw
    have hw0' : w' ≠ 0 := hw'
    have e2 : t.γ w - t.γ w' = t.J w - t.J w' := sub_eq_sub_iff_sub_eq_sub.1 heq
    have e1 : t.γ w' - t.γ w = t.J w' - t.J w := by rw [← neg_sub, e2, neg_sub]
    have h1 := t.inner_lt_of_ne (t.γ_mem_K hw0') hw0 (Ne.symm hγ)
    have h2 := t.inner_lt_of_ne (t.γ_mem_K hw0) hw0' hγ
    rw [e1, inner_sub_left, t.inner_J_self, sub_zero] at h1
    rw [e2, inner_sub_left, t.inner_J_self, sub_zero] at h2
    have h3 := t.inner_J_left w w'
    rw [real_inner_comm (t.J w') w] at h3
    linarith

lemma Q_injOn : InjOn t.Q {0}ᶜ := by rw [← t.rev_P]; exact t.rev.P_injOn

/-- Derivative of `P`. -/
def dP (w : E) : E →L[ℝ] E := t.H w - t.J

/-- Derivative of `Q`. -/
def dQ (w : E) : E →L[ℝ] E := t.H w + t.J

lemma dP_injective {w : E} (hw : w ≠ 0) : Injective (t.dP w) := by
  refine (injective_iff_map_eq_zero (t.dP w)).2 fun v hv => ?_
  simp only [dP, sub_apply] at hv
  have hHJ : t.H w v = t.J v := sub_eq_zero.1 hv
  have hq : ⟪t.H w v, v⟫ = 0 := by rw [hHJ, t.inner_J_self]
  have hv' := t.H_quad_eq_zero hw hq
  have h0 : t.H w v = 0 := by rw [hv', map_smul, t.H_self hw, smul_zero]
  rw [h0] at hHJ
  exact t.J_eq_zero hHJ.symm

/-- The derivative of `P` as a continuous linear equivalence. -/
def dPe {w : E} (hw : w ≠ 0) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo (t.dP w : E →ₗ[ℝ] E) (t.dP_injective hw)).toContinuousLinearEquiv

lemma coe_dPe {w : E} (hw : w ≠ 0) : ((t.dPe hw : E ≃L[ℝ] E) : E →L[ℝ] E) = t.dP w := by
  ext v; rfl

lemma dPe_apply {w : E} (hw : w ≠ 0) (v : E) : t.dPe hw v = t.dP w v := rfl

lemma contDiffAt_P {w : E} (hw : w ≠ 0) : ContDiffAt ℝ 1 t.P w :=
  (t.contDiffAt_γ hw).sub t.J.contDiff.contDiffAt

lemma contDiffAt_Q {w : E} (hw : w ≠ 0) : ContDiffAt ℝ 1 t.Q w :=
  (t.contDiffAt_γ hw).add t.J.contDiff.contDiffAt

lemma hasStrictFDerivAt_P {w : E} (hw : w ≠ 0) : HasStrictFDerivAt t.P (t.dP w) w :=
  (t.hasStrictFDerivAt_γ hw).sub t.J.hasStrictFDerivAt

lemma hasStrictFDerivAt_Q {w : E} (hw : w ≠ 0) : HasStrictFDerivAt t.Q (t.dQ w) w :=
  (t.hasStrictFDerivAt_γ hw).add t.J.hasStrictFDerivAt

lemma hasFDerivAt_Pe {w : E} (hw : w ≠ 0) :
    HasFDerivAt t.P ((t.dPe hw : E ≃L[ℝ] E) : E →L[ℝ] E) w := by
  rw [t.coe_dPe hw]; exact (t.hasStrictFDerivAt_P hw).hasFDerivAt

lemma isOpen_image_P : IsOpen (t.P '' {0}ᶜ) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have hS : HasStrictFDerivAt t.P ((t.dPe hw : E ≃L[ℝ] E) : E →L[ℝ] E) w :=
    (t.contDiffAt_P hw).hasStrictFDerivAt' (t.hasFDerivAt_Pe hw) one_ne_zero
  rw [← hS.map_nhds_eq_of_equiv]
  exact image_mem_map (isOpen_compl_singleton.mem_nhds hw)

lemma mem_image_of_mem_closure {x : E} (hx : x ∉ t.K) (hcl : x ∈ closure (t.P '' {0}ᶜ)) :
    x ∈ t.P '' {0}ᶜ := by
  obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 hcl
  choose w hw hwy using hy
  obtain ⟨C, hC⟩ := t.K_bounded
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto y hyx)
  have hbd : ∀ k, w k ∈ closedBall (0 : E) (C + R) := by
    intro k
    rw [mem_closedBall, dist_zero_right]
    have e : t.J (w k) = t.γ (w k) - y k := by rw [← hwy k]; simp [P]
    have h1 : ‖t.J (w k)‖ ≤ ‖t.γ (w k)‖ + ‖y k‖ := by rw [e]; exact norm_sub_le _ _
    rw [t.norm_J] at h1
    linarith [hC _ (t.γ_mem_K (hw k)), hR _ ⟨k, rfl⟩]
  obtain ⟨w₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E) (C + R)).tendsto_subseq hbd
  have hyφ : Tendsto (y ∘ φ) atTop (𝓝 x) := hyx.comp hφ.tendsto_atTop
  by_cases hw₀ : w₀ = 0
  · exfalso
    apply hx
    have hJ : Tendsto (fun k => t.J (w (φ k))) atTop (𝓝 0) := by
      have := (t.J.continuous.tendsto w₀).comp hlim
      rwa [hw₀, map_zero] at this
    have hγ : Tendsto (fun k => t.γ (w (φ k))) atTop (𝓝 x) := by
      have := hyφ.add hJ
      rw [add_zero] at this
      refine this.congr fun k => ?_
      simp only [comp_apply, ← hwy (φ k), P, sub_add_cancel]
    exact t.isClosed_K.mem_of_tendsto hγ (Eventually.of_forall fun k => t.γ_mem_K (hw _))
  · refine ⟨w₀, hw₀, tendsto_nhds_unique ?_ hyφ⟩
    have := ((t.contDiffAt_P hw₀).continuousAt.tendsto).comp hlim
    refine this.congr fun k => ?_
    simp only [comp_apply, hwy]

variable [Nontrivial E]

lemma one_lt_rank (t : Table E) : 1 < Module.rank ℝ E := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hli : LinearIndependent ℝ ![v, t.J v] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg (fun z => ⟪z, v⟫) hab
    simp only [inner_add_left, real_inner_smul_left, t.inner_J_self, mul_zero, add_zero,
      inner_zero_left] at h1
    have hvv : ⟪v, v⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
    have ha : a = 0 := (mul_eq_zero.1 h1).resolve_right hvv
    subst ha
    rw [zero_smul, zero_add, smul_eq_zero] at hab
    exact ⟨rfl, hab.resolve_right (t.J_ne_zero hv)⟩
  have h2 := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h2
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (by omega : 1 < Module.finrank ℝ E)

lemma isPreconnected_compl_K : IsPreconnected t.Kᶜ := by
  obtain ⟨C, hC⟩ := t.K_bounded
  set R := max C 0 + 1 with hRdef
  have hR : C < R := by rw [hRdef]; linarith [le_max_left C 0]
  have hR0 : 0 < R := by rw [hRdef]; linarith [le_max_right C 0]
  set B : Set E := (fun p : E × ℝ => p.2 • p.1) '' (sphere (0 : E) 1 ×ˢ Ici R)
  have hB : IsPreconnected B :=
    ((isPreconnected_sphere t.one_lt_rank 0 1).prod isPreconnected_Ici).image _
      (continuous_snd.smul continuous_fst).continuousOn
  have hnorm_big : ∀ y : E, R ≤ ‖y‖ → y ∈ B := by
    intro y hy
    have hy0 : ‖y‖ ≠ 0 := by linarith
    refine ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨?_, hy⟩, ?_⟩
    · simp [norm_smul, hy0]
    · simp [smul_smul, mul_inv_cancel₀ hy0]
  have hBK : B ⊆ t.Kᶜ := by
    rintro _ ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩ hK
    have := hC _ hK
    simp only at this
    simp only [mem_sphere_iff_norm, sub_zero] at hu
    simp only [mem_Ici] at hr
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (hR0.le.trans hr)] at this
    linarith
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hbB : R • (‖v‖⁻¹ • v) ∈ B := by
    have e : ‖R • (‖v‖⁻¹ • v)‖ = R := by
      rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv),
        Real.norm_of_nonneg hR0.le, mul_one]
    exact hnorm_big _ e.ge
  refine isPreconnected_of_forall (R • (‖v‖⁻¹ • v)) fun y hy => ?_
  simp only [mem_compl_iff, Table.K, mem_ofPred_eq, not_forall, not_le] at hy
  obtain ⟨u, hu⟩ := hy
  have hu0 : u ≠ 0 := by rintro rfl; simp [t.h_zero] at hu
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set ray : Set E := (fun s : ℝ => y + s • u) '' Ici 0
  have hray : IsPreconnected ray :=
    isPreconnected_Ici.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hrayK : ray ⊆ t.Kᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hK
    have : ⟪y + s • u, u⟫ ≤ t.h u := hK u
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have : 0 ≤ s * ‖u‖ ^ 2 := mul_nonneg hs (by positivity)
    linarith
  set s₀ := (R + ‖y‖) / ‖u‖
  have hs₀ : 0 ≤ s₀ := div_nonneg (by linarith [norm_nonneg y]) (norm_nonneg _)
  have hfar : y + s₀ • u ∈ B := by
    apply hnorm_big
    have h1 : ‖s₀ • u‖ ≤ ‖y + s₀ • u‖ + ‖y‖ := by
      have := norm_sub_le (y + s₀ • u) y
      rwa [add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_of_nonneg hs₀, div_mul_cancel₀ _ hun.ne'] at h1
    linarith
  refine ⟨ray ∪ B, union_subset hrayK hBK, Or.inr hbB, Or.inl ⟨0, by simp, by simp⟩, ?_⟩
  exact IsPreconnected.union _ ⟨s₀, hs₀, rfl⟩ hfar hray hB

/-- The chart `P` maps `{0}ᶜ` onto the phase space `Kᶜ`. -/
theorem image_P : t.P '' {0}ᶜ = t.Kᶜ := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩; exact t.P_not_mem hw
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine IsPreconnected.subset_left_of_subset_union t.isOpen_image_P
      isClosed_closure.isOpen_compl (Disjoint.mono_left subset_closure disjoint_compl_right)
      (fun x hx => ?_) ⟨t.P v, t.P_not_mem hv, v, hv, rfl⟩ t.isPreconnected_compl_K
    by_cases hcl : x ∈ closure (t.P '' {0}ᶜ)
    · exact Or.inl (t.mem_image_of_mem_closure hx hcl)
    · exact Or.inr hcl

lemma exists_P {x : E} (hx : x ∉ t.K) : ∃ w, w ≠ 0 ∧ t.P w = x := by
  have : x ∈ t.P '' {0}ᶜ := by rw [t.image_P]; exact hx
  obtain ⟨w, hw, rfl⟩ := this
  exact ⟨w, hw, rfl⟩

/-! ### The billiard map -/

omit [Nontrivial E] in
lemma T_eq {w : E} (hw : w ≠ 0) : t.T (t.P w) = t.Q w := by
  unfold T
  have hex : ∃ a ∈ ({0}ᶜ : Set E), t.P a = t.P w := ⟨w, hw, rfl⟩
  rw [t.P_injOn (invFunOn_mem hex) hw (invFunOn_eq hex)]

lemma T_not_mem {x : E} (hx : x ∉ t.K) : t.T x ∉ t.K := by
  obtain ⟨w, hw, rfl⟩ := t.exists_P hx
  rw [t.T_eq hw]; exact t.Q_not_mem hw

lemma rev_T_T {x : E} (hx : x ∉ t.K) : t.rev.T (t.T x) = x := by
  obtain ⟨w, hw, rfl⟩ := t.exists_P hx
  rw [t.T_eq hw, ← t.rev_P, t.rev.T_eq hw, t.rev_Q]

lemma T_rev_T {x : E} (hx : x ∉ t.K) : t.T (t.rev.T x) = x := by
  obtain ⟨w, hw, rfl⟩ := t.rev.exists_P hx
  rw [t.rev.T_eq hw, t.rev_Q, t.T_eq hw, t.rev_P]

/-- `T` is a bijection of the phase space `Kᶜ`, with inverse `rev.T`. -/
theorem T_bijOn : BijOn t.T t.Kᶜ t.Kᶜ := by
  refine ⟨fun x hx => t.T_not_mem hx, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · rw [← t.rev_T_T hx, hxy, t.rev_T_T hy]
  · exact ⟨t.rev.T y, t.rev.T_not_mem hy, t.T_rev_T hy⟩

/-- Intrinsic description of `T`: `T x = y` iff `x = m - τ J u`, `y = m + τ J u` where `u` is the
unit outward normal at the boundary point `m` and `τ > 0`. -/
theorem T_spec {x y : E} (hx : x ∉ t.K) :
    t.T x = y ↔ ∃ m u : E, ∃ τ : ℝ, ‖u‖ = 1 ∧ t.IsSupportNormal m u ∧ 0 < τ ∧
      x = m - τ • t.J u ∧ y = m + τ • t.J u := by
  constructor
  · rintro rfl
    obtain ⟨w, hw, rfl⟩ := t.exists_P hx
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hJ : ‖w‖ • t.J (‖w‖⁻¹ • w) = t.J w := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hγ : t.γ w = t.γ (‖w‖⁻¹ • w) := (t.γ_smul (inv_pos.2 hn) hw).symm
    refine ⟨t.γ w, ‖w‖⁻¹ • w, ‖w‖, by simp [norm_smul, hn.ne'], ?_, hn, ?_, ?_⟩
    · rw [hγ]; exact t.isSupportNormal_γ (smul_ne_zero (inv_ne_zero hn.ne') hw)
    · rw [hJ]; rfl
    · rw [t.T_eq hw, hJ]; rfl
  · rintro ⟨m, u, τ, hu, hm, hτ, rfl, rfl⟩
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hm' := t.support_normal_eq hm hu0
    have hw : τ • u ≠ 0 := smul_ne_zero hτ.ne' hu0
    have hP : t.P (τ • u) = m - τ • t.J u := by
      simp only [P, t.γ_smul hτ hu0, map_smul, hm']
    rw [← hP, t.T_eq hw]
    simp only [Q, t.γ_smul hτ hu0, map_smul, hm']

omit [Nontrivial E] in
lemma T_of_chord {x y u : E} {τ : ℝ} (hu : u ≠ 0) (hm : (1 / 2 : ℝ) • (x + y) = t.γ u)
    (hτ : 0 < τ) (hyx : y - x = τ • t.J u) : t.T x = y := by
  have hw : (τ / 2) • u ≠ 0 := smul_ne_zero (half_pos hτ).ne' hu
  have hP : t.P ((τ / 2) • u) = x := by
    simp only [P, t.γ_smul (half_pos hτ) hu, map_smul, ← hm]
    linear_combination (norm := module) ((1 / 2 : ℝ)) • hyx
  rw [← hP, t.T_eq hw]
  simp only [Q, t.γ_smul (half_pos hτ) hu, map_smul, ← hm]
  linear_combination (norm := module) (-(1 / 2 : ℝ)) • hyx

/-! ### Differentiability and symplecticity of `T` -/

omit [Nontrivial E] in
/-- Local structure of `T`: near `P w` it equals `Q ∘ L` with `L` a `C¹` local inverse of `P`. -/
lemma T_local {w : E} (hw : w ≠ 0) : ∃ L : E → E, L (t.P w) = w ∧
    HasStrictFDerivAt L ((t.dPe hw).symm : E →L[ℝ] E) (t.P w) ∧
    ContDiffAt ℝ 1 L (t.P w) ∧ t.T =ᶠ[𝓝 (t.P w)] t.Q ∘ L := by
  have hS : HasStrictFDerivAt t.P ((t.dPe hw : E ≃L[ℝ] E) : E →L[ℝ] E) w :=
    (t.contDiffAt_P hw).hasStrictFDerivAt' (t.hasFDerivAt_Pe hw) one_ne_zero
  refine ⟨hS.localInverse t.P (t.dPe hw) w, hS.localInverse_apply_image, hS.to_localInverse,
    (t.contDiffAt_P hw).to_localInverse (t.hasFDerivAt_Pe hw) one_ne_zero, ?_⟩
  have hLw : hS.localInverse t.P (t.dPe hw) w (t.P w) = w := hS.localInverse_apply_image
  have h1 : ∀ᶠ y in 𝓝 (t.P w), hS.localInverse t.P (t.dPe hw) w y ≠ 0 :=
    hS.localInverse_continuousAt.eventually_mem
      (isOpen_compl_singleton.mem_nhds (by rw [hLw]; exact hw))
  filter_upwards [h1, hS.eventually_right_inverse] with y hy1 hy2
  conv_lhs => rw [← hy2]
  exact t.T_eq hy1

omit [Nontrivial E] in
lemma hasStrictFDerivAt_T {w : E} (hw : w ≠ 0) :
    HasStrictFDerivAt t.T ((t.dQ w).comp ((t.dPe hw).symm : E →L[ℝ] E)) (t.P w) := by
  obtain ⟨L, hLw, hL, -, hT⟩ := t.T_local hw
  have hQ : HasStrictFDerivAt t.Q (t.dQ w) (L (t.P w)) := by
    rw [hLw]; exact t.hasStrictFDerivAt_Q hw
  exact (hQ.comp (t.P w) hL).congr_of_eventuallyEq hT.symm

/-- `T` is `C¹` on the phase space (and so is its inverse `rev.T`). -/
theorem contDiffAt_T {x : E} (hx : x ∉ t.K) : ContDiffAt ℝ 1 t.T x := by
  obtain ⟨w, hw, rfl⟩ := t.exists_P hx
  obtain ⟨L, hLw, -, hL, hT⟩ := t.T_local hw
  have hQ : ContDiffAt ℝ 1 t.Q (L (t.P w)) := by rw [hLw]; exact t.contDiffAt_Q hw
  exact (hQ.comp (t.P w) hL).congr_of_eventuallyEq hT

omit [Nontrivial E] in
lemma deriv_T_dP {w : E} (hw : w ≠ 0) (a : E) :
    (t.dQ w).comp ((t.dPe hw).symm : E →L[ℝ] E) (t.dP w a) = t.dQ w a := by
  rw [ContinuousLinearMap.comp_apply, ← t.dPe_apply hw, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

lemma exists_deriv_T {x : E} (hx : x ∉ t.K) : ∃ w, w ≠ 0 ∧ t.P w = x ∧
    ∃ D : E →L[ℝ] E, HasStrictFDerivAt t.T D x ∧ ∀ a, D (t.dP w a) = t.dQ w a := by
  obtain ⟨w, hw, rfl⟩ := t.exists_P hx
  exact ⟨w, hw, rfl, _, t.hasStrictFDerivAt_T hw, t.deriv_T_dP hw⟩

omit [Nontrivial E] in
/-- Differential of `T`: `dT (dP a) = dQ a`, i.e. `dT = (H + J)(H - J)⁻¹`. -/
theorem fderiv_T {w : E} (hw : w ≠ 0) (a : E) :
    fderiv ℝ t.T (t.P w) (t.dP w a) = t.dQ w a := by
  rw [(t.hasStrictFDerivAt_T hw).hasFDerivAt.fderiv, t.deriv_T_dP hw]

omit [Nontrivial E] in
lemma ω_dQ {w : E} (hw : w ≠ 0) (a b : E) : t.ω (t.dQ w a) (t.dQ w b) = t.ω (t.dP w a) (t.dP w b) := by
  simp only [ω, dQ, dP, add_apply, sub_apply, map_add,
    map_sub, t.J_J, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    t.inner_J_J, inner_neg_left]
  have e1 := t.H_symm hw a b
  have e2 := real_inner_comm (t.H w b) a
  linarith

/-- `T` is a symplectomorphism: `T^* ω = ω`. -/
theorem T_symplectic {x : E} (hx : x ∉ t.K) (a b : E) :
    t.ω (fderiv ℝ t.T x a) (fderiv ℝ t.T x b) = t.ω a b := by
  obtain ⟨w, hw, rfl⟩ := t.exists_P hx
  have ha : a = t.dP w ((t.dPe hw).symm a) := by
    rw [← t.dPe_apply hw, ContinuousLinearEquiv.apply_symm_apply]
  have hb : b = t.dP w ((t.dPe hw).symm b) := by
    rw [← t.dPe_apply hw, ContinuousLinearEquiv.apply_symm_apply]
  rw [ha, hb, t.fderiv_T hw, t.fderiv_T hw, t.ω_dQ hw]

/-! ### The core obstruction at 3-periodic points -/

omit [Nontrivial E] in
/-- Linear-algebraic core: at a 3-periodic orbit with chord data `w₁, w₂, w₃`, there is no
solution of the linearized periodicity equations starting from `δx₁ = dP w₁ w₁ = -J w₁`. -/
lemma core_obstruction {w₁ w₂ w₃ a₂ a₃ : E} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hw₃ : w₃ ≠ 0)
    (o₁ : t.Q w₁ = t.P w₂) (o₂ : t.Q w₂ = t.P w₃) (o₃ : t.Q w₃ = t.P w₁)
    (e₁ : t.dP w₂ a₂ = t.J w₁) (e₂ : t.dP w₃ a₃ = t.dQ w₂ a₂) (e₃ : t.dQ w₃ a₃ = -t.J w₁) :
    False := by
  simp only [P, Q] at o₁ o₂ o₃
  simp only [dP, dQ, sub_apply, add_apply] at e₁ e₂ e₃
  -- the three chord vectors sum to zero
  have hJ : t.J w₁ + t.J w₂ + t.J w₃ = 0 := by
    linear_combination (norm := module) ((1 / 2 : ℝ)) • (o₁ + o₂ + o₃)
  have hsum : w₁ + w₂ + w₃ = 0 := t.J_eq_zero (by rw [map_add, map_add]; exact hJ)
  -- strict convexity at the midpoint `γ w₁`
  have hγ : t.γ w₃ - t.γ w₁ = t.J w₂ := by
    linear_combination (norm := module) o₃ - hJ
  have hne : t.γ w₃ ≠ t.γ w₁ := by
    intro h; rw [h, sub_self] at hγ; exact t.J_ne_zero hw₂ hγ.symm
  have hσ' := t.inner_lt_of_ne (t.γ_mem_K hw₃) hw₁ hne
  rw [hγ] at hσ'
  have hskew := t.inner_J_left w₁ w₂
  rw [real_inner_comm (t.J w₂) w₁] at hskew
  -- scalar identities from the linearized equations
  have i1 := congrArg (fun z => ⟪z, w₂⟫) e₁
  have i2 := congrArg (fun z => ⟪z, a₂⟫) e₁
  have i3 := congrArg (fun z => ⟪z, w₃⟫) e₁
  have i4 := congrArg (fun z => ⟪z, w₃⟫) e₂
  have i5 := congrArg (fun z => ⟪z, w₃⟫) e₃
  have i6 := congrArg (fun z => ⟪t.J a₂, z⟫) hsum
  simp only [inner_sub_left, inner_add_left, inner_neg_left, inner_add_right,
    inner_zero_right] at i1 i2 i3 i4 i5 i6
  rw [t.inner_H_right_self hw₂] at i1
  rw [t.inner_H_right_self hw₃] at i4 i5
  rw [t.inner_J_self] at i2
  have q0 := t.H_nonneg hw₂ a₂
  have s1 := t.inner_J_left w₁ a₂
  have s2 := real_inner_comm (t.J a₂) w₁
  linarith

/-- **Non-degeneracy.** At every 3-periodic point, `d(T³) ≠ I`. -/
theorem T3_deriv_ne_id {x : E} (hx : x ∈ t.P3) : ∃ D : E →L[ℝ] E,
    HasStrictFDerivAt (fun y => t.T (t.T (t.T y))) D x ∧ D ≠ ContinuousLinearMap.id ℝ E := by
  obtain ⟨hxK, hper⟩ := hx
  have hx2 := t.T_not_mem hxK
  have hx3 := t.T_not_mem hx2
  obtain ⟨w₁, hw₁, hP₁, D₁, hD₁, hD₁'⟩ := t.exists_deriv_T hxK
  obtain ⟨w₂, hw₂, hP₂, D₂, hD₂, hD₂'⟩ := t.exists_deriv_T hx2
  obtain ⟨w₃, hw₃, hP₃, D₃, hD₃, hD₃'⟩ := t.exists_deriv_T hx3
  have hD := hD₃.comp x (hD₂.comp x hD₁)
  refine ⟨_, hD, fun hid => ?_⟩
  have o₁ : t.Q w₁ = t.P w₂ := by rw [hP₂, ← hP₁, t.T_eq hw₁]
  have o₂ : t.Q w₂ = t.P w₃ := by rw [hP₃, ← hP₂, t.T_eq hw₂]
  have o₃ : t.Q w₃ = t.P w₁ := by rw [hP₁, ← t.T_eq hw₃, hP₃, hper]
  obtain ⟨a₂, e₁⟩ : ∃ a, t.dP w₂ a = t.J w₁ := ⟨(t.dPe hw₂).symm (t.J w₁), by
    rw [← t.dPe_apply hw₂, ContinuousLinearEquiv.apply_symm_apply]⟩
  obtain ⟨a₃, e₂⟩ : ∃ a, t.dP w₃ a = t.dQ w₂ a₂ := ⟨(t.dPe hw₃).symm (t.dQ w₂ a₂), by
    rw [← t.dPe_apply hw₃, ContinuousLinearEquiv.apply_symm_apply]⟩
  have hδ₁ : t.dP w₁ w₁ = -t.J w₁ := by
    simp [dP, t.H_self hw₁]
  have hδ₂ : t.dQ w₁ w₁ = t.J w₁ := by
    simp [dQ, t.H_self hw₁]
  have e₃ : t.dQ w₃ a₃ = -t.J w₁ := by
    have h := congrArg (fun L : E →L[ℝ] E => L (t.dP w₁ w₁)) hid
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    rw [hD₁', hδ₂, ← e₁, hD₂', ← e₂, hD₃', hδ₁] at h
    exact h
  exact t.core_obstruction hw₁ hw₂ hw₃ o₁ o₂ o₃ e₁ e₂ e₃

theorem fderiv_T3_ne_id {x : E} (hx : x ∈ t.P3) :
    fderiv ℝ (fun y => t.T (t.T (t.T y))) x ≠ ContinuousLinearMap.id ℝ E := by
  obtain ⟨D, hD, hne⟩ := t.T3_deriv_ne_id hx
  rwa [hD.hasFDerivAt.fderiv]

/-- Equivalently, `rank (d(T³) - I) ≥ 1`: the fixed space of `d(T³)` has dimension at most
`dim E - 1`. -/
theorem finrank_ker_lt {x : E} (hx : x ∈ t.P3) :
    Module.finrank ℝ (LinearMap.ker
      ((fderiv ℝ (fun y => t.T (t.T (t.T y))) x - ContinuousLinearMap.id ℝ E : E →L[ℝ] E) :
        E →ₗ[ℝ] E)) < Module.finrank ℝ E := by
  apply Submodule.finrank_lt
  intro htop
  apply t.fderiv_T3_ne_id hx
  have h0 := LinearMap.ker_eq_top.1 htop
  ext v
  simpa [sub_eq_zero] using LinearMap.congr_fun h0 v

end Table

/-! ### Null sets from nonvanishing derivatives -/

/-- A set on which a map vanishes and has a nonzero derivative at every point is Haar-null.
The proof uses the Lebesgue density theorem. -/
theorem measure_zero_of_deriv_ne_zero [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (F : E → E) (s : Set E)
    (hs : ∀ x ∈ s, F x = 0 ∧ ∃ D : E →L[ℝ] E, HasFDerivAt F D x ∧ D ≠ 0) : μ s = 0 := by
  by_contra hμ
  obtain ⟨x, hxs, hx⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hμ (Besicovitch.ae_tendsto_measure_inter_div μ s)
  obtain ⟨hF0, D, hD, hD0⟩ := hs x hxs
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
    by_contra h
    push Not at h
    exact hD0 (ContinuousLinearMap.ext h)
  have hcpos : 0 < ‖D v‖ := norm_pos_iff.2 hv
  obtain ⟨ρ, hρ, hρeq⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * (2 * (‖D‖ + 1)) = ‖D v‖ :=
    ⟨‖D v‖ / (2 * (‖D‖ + 1)), div_pos hcpos (by positivity), div_mul_cancel₀ _ (by positivity)⟩
  have hvρ : 0 < ‖v‖ + ρ := add_pos_of_nonneg_of_pos (norm_nonneg v) hρ
  obtain ⟨ε, hε, hεeq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (4 * (‖v‖ + ρ)) = ‖D v‖ :=
    ⟨‖D v‖ / (4 * (‖v‖ + ρ)), div_pos hcpos (mul_pos four_pos hvρ),
      div_mul_cancel₀ _ (mul_pos four_pos hvρ).ne'⟩
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hD).def hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hlo
  have hev := Measure.eventually_nonempty_inter_smul_of_density_one μ s x hx (ball v ρ)
    measurableSet_ball (measure_ball_pos μ v hρ).ne'
  have hpos : (0 : ℝ) < δ / (‖v‖ + ρ) := div_pos hδ hvρ
  obtain ⟨r, ⟨y, hys, hy⟩, hr⟩ := (hev.and (Ioo_mem_nhdsGT hpos)).exists
  rw [singleton_add] at hy
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hy
  have hFq := (hs _ hys).1
  rw [mem_ball, dist_eq_norm] at hq
  have hqn : ‖q‖ ≤ ‖v‖ + ρ := by
    have := norm_le_insert' q v
    linarith
  have hr0 : 0 < r := hr.1
  have hrq : ‖r • q‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    have h1 : r * ‖q‖ ≤ r * (‖v‖ + ρ) := mul_le_mul_of_nonneg_left hqn hr0.le
    have h2 : r * (‖v‖ + ρ) < δ := by
      have := hr.2
      rwa [lt_div_iff₀ hvρ] at this
    linarith
  have hb := hδb (show dist (r • q) 0 < δ by rwa [dist_zero_right])
  simp only [hFq, hF0, sub_zero, zero_sub, norm_neg, map_smul, norm_smul,
    Real.norm_of_nonneg hr0.le] at hb
  have hDq : ‖D v‖ / 2 ≤ ‖D q‖ := by
    have h1 : ‖D q - D v‖ ≤ ‖D‖ * ‖q - v‖ := by rw [← map_sub]; exact D.le_opNorm _
    have h2 : ‖D v‖ - ‖D q‖ ≤ ‖D q - D v‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have h3 : ‖D‖ * ‖q - v‖ ≤ ‖D‖ * ρ := mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)
    nlinarith [norm_nonneg D]
  have h4 : ‖D q‖ ≤ ε * ‖q‖ := by
    have : r * ‖D q‖ ≤ r * (ε * ‖q‖) := by linarith
    exact le_of_mul_le_mul_left this hr0
  have h5 : ε * ‖q‖ ≤ ε * (‖v‖ + ρ) := mul_le_mul_of_nonneg_left hqn hε.le
  nlinarith

namespace Table

variable (t : Table E) [Nontrivial E]

/-- **Ivrii's conjecture for period three (measure).** The set of 3-periodic points of the outer
symplectic billiard map has Haar (Lebesgue, equivalently Liouville) measure zero. -/
theorem measure_P3 [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ t.P3 = 0 := by
  apply measure_zero_of_deriv_ne_zero μ (fun y => t.T (t.T (t.T y)) - y)
  intro x hx
  refine ⟨sub_eq_zero.2 hx.2, ?_⟩
  obtain ⟨D, hD, hne⟩ := t.T3_deriv_ne_id hx
  exact ⟨D - ContinuousLinearMap.id ℝ E, hD.hasFDerivAt.sub (hasFDerivAt_id x),
    fun h => hne (sub_eq_zero.1 h)⟩

/-- **Ivrii's conjecture for period three (interior).** The 3-periodic set has empty interior. -/
theorem interior_P3 : interior t.P3 = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨D, hD, hDne⟩ := t.T3_deriv_ne_id (interior_subset hx)
  have hev : (fun y => t.T (t.T (t.T y))) =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy using (interior_subset hy).2
  have hid : HasFDerivAt (fun y => t.T (t.T (t.T y))) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq hev
  exact hDne (hD.hasFDerivAt.unique hid)

/-! ### The unoriented correspondence -/

omit [Nontrivial E] in
lemma G_chord {x y : E} (hxy : (x, y) ∈ t.G) : ∃ u, u ≠ 0 ∧
    (1 / 2 : ℝ) • (x + y) = t.γ u ∧ ∃ τ : ℝ, τ ≠ 0 ∧ y - x = τ • t.J u := by
  obtain ⟨-, -, u, hu, hm, τ, hτ, hyx⟩ := hxy
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  exact ⟨u, hu0, t.support_normal_eq hm hu0, τ, hτ, hyx⟩

omit [Nontrivial E] in
/-- **Sign consistency.** Every non-backtracking 3-periodic orbit of the unoriented
correspondence `G` is a 3-periodic orbit of `T` (traversed forwards or backwards). -/
theorem P3G_subset : t.P3G ⊆ t.P3 := by
  rintro x ⟨y, z, hxy, hyz, hzx, g₁, g₂, g₃⟩
  have hxK : x ∉ t.K := g₁.1
  obtain ⟨u₁, hu₁, hm₁, τ₁, hτ₁, hc₁⟩ := t.G_chord g₁
  obtain ⟨u₂, hu₂, hm₂, τ₂, hτ₂, hc₂⟩ := t.G_chord g₂
  obtain ⟨u₃, hu₃, hm₃, τ₃, hτ₃, hc₃⟩ := t.G_chord g₃
  -- the midpoints are pairwise distinct
  have d₁₃ : t.γ u₃ ≠ t.γ u₁ := by
    intro h; apply hyz
    linear_combination (norm := module) (2 : ℝ) • (hm₁ - hm₃ - h)
  have d₂₁ : t.γ u₁ ≠ t.γ u₂ := by
    intro h; apply hzx
    linear_combination (norm := module) (2 : ℝ) • (hm₂ - hm₁ - h)
  have d₃₂ : t.γ u₂ ≠ t.γ u₃ := by
    intro h; apply hxy
    linear_combination (norm := module) (2 : ℝ) • (hm₃ - hm₂ - h)
  have i₁ := t.inner_lt_of_ne (t.γ_mem_K hu₃) hu₁ d₁₃
  have i₂ := t.inner_lt_of_ne (t.γ_mem_K hu₁) hu₂ d₂₁
  have i₃ := t.inner_lt_of_ne (t.γ_mem_K hu₂) hu₃ d₃₂
  have m₁ : t.γ u₃ - t.γ u₁ = (τ₂ / 2) • t.J u₂ := by
    rw [← hm₃, ← hm₁]; linear_combination (norm := module) ((1 / 2 : ℝ)) • hc₂
  have m₂ : t.γ u₁ - t.γ u₂ = (τ₃ / 2) • t.J u₃ := by
    rw [← hm₁, ← hm₂]; linear_combination (norm := module) ((1 / 2 : ℝ)) • hc₃
  have m₃ : t.γ u₂ - t.γ u₃ = (τ₁ / 2) • t.J u₁ := by
    rw [← hm₂, ← hm₃]; linear_combination (norm := module) ((1 / 2 : ℝ)) • hc₁
  rw [m₁, real_inner_smul_left] at i₁
  rw [m₂, real_inner_smul_left] at i₂
  rw [m₃, real_inner_smul_left] at i₃
  have hJsum : t.J (τ₁ • u₁ + τ₂ • u₂ + τ₃ • u₃) = 0 := by
    simp only [map_add, map_smul]
    linear_combination (norm := module) (-1 : ℝ) • (hc₁ + hc₂ + hc₃)
  have hsum := t.J_eq_zero hJsum
  have j₁ := congrArg (fun v => ⟪v, t.J u₁⟫) hsum
  have j₂ := congrArg (fun v => ⟪v, t.J u₂⟫) hsum
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at j₁ j₂
  have z₁ : ⟪u₁, t.J u₁⟫ = 0 := by rw [real_inner_comm]; exact t.inner_J_self u₁
  have z₂ : ⟪u₂, t.J u₂⟫ = 0 := by rw [real_inner_comm]; exact t.inner_J_self u₂
  have f₁ : ⟪u₂, t.J u₁⟫ = -⟪t.J u₂, u₁⟫ := by rw [t.inner_J_left]; ring
  have f₂ : ⟪u₃, t.J u₁⟫ = ⟪t.J u₁, u₃⟫ := real_inner_comm _ _
  have f₃ : ⟪u₁, t.J u₂⟫ = ⟪t.J u₂, u₁⟫ := real_inner_comm _ _
  have f₄ : ⟪u₃, t.J u₂⟫ = -⟪t.J u₃, u₂⟫ := by rw [t.inner_J_left]; ring
  rw [z₁, f₁, f₂] at j₁
  rw [f₃, z₂, f₄] at j₂
  have hA : τ₂ * ⟪t.J u₂, u₁⟫ < 0 := by linarith
  have hC : τ₃ * ⟪t.J u₃, u₂⟫ < 0 := by linarith
  have hB : τ₁ * ⟪t.J u₁, u₃⟫ < 0 := by linarith
  have h3B : τ₃ * ⟪t.J u₁, u₃⟫ < 0 := by linarith
  have h1A : τ₁ * ⟪t.J u₂, u₁⟫ < 0 := by linarith
  have p₁₃ : 0 < τ₁ * τ₃ := by
    nlinarith [mul_pos_of_neg_of_neg hB h3B, sq_nonneg ⟪t.J u₁, u₃⟫]
  have p₁₂ : 0 < τ₁ * τ₂ := by
    nlinarith [mul_pos_of_neg_of_neg h1A hA, sq_nonneg ⟪t.J u₂, u₁⟫]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos p₁₃ with ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩
  · have h₂ : 0 < τ₂ := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos p₁₂ with h | h
      · exact h.2
      · linarith [h.1]
    have T₁ := t.T_of_chord hu₁ hm₁ h₁ hc₁
    have T₂ := t.T_of_chord hu₂ hm₂ h₂ hc₂
    have T₃ := t.T_of_chord hu₃ hm₃ h₃ hc₃
    exact ⟨hxK, by rw [T₁, T₂, T₃]⟩
  · have h₂ : τ₂ < 0 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos p₁₂ with h | h
      · linarith [h.1]
      · exact h.2
    have flip : ∀ {a b u : E} {τ : ℝ}, (1 / 2 : ℝ) • (a + b) = t.γ u → b - a = τ • t.J u →
        (1 / 2 : ℝ) • (b + a) = t.γ u ∧ a - b = (-τ) • t.J u := by
      intro a b u τ h1 h2
      refine ⟨by rw [add_comm]; exact h1, ?_⟩
      rw [neg_smul, ← h2, neg_sub]
    have T₁ := t.T_of_chord hu₁ (flip hm₁ hc₁).1 (neg_pos.2 h₁) (flip hm₁ hc₁).2
    have T₂ := t.T_of_chord hu₂ (flip hm₂ hc₂).1 (neg_pos.2 h₂) (flip hm₂ hc₂).2
    have T₃ := t.T_of_chord hu₃ (flip hm₃ hc₃).1 (neg_pos.2 h₃) (flip hm₃ hc₃).2
    exact ⟨hxK, by rw [T₃, T₂, T₁]⟩

theorem measure_P3G [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ t.P3G = 0 :=
  measure_mono_null t.P3G_subset (t.measure_P3 μ)

theorem interior_P3G : interior t.P3G = ∅ :=
  subset_empty_iff.1 ((interior_mono t.P3G_subset).trans t.interior_P3.subset)

end Table

/-! ### The standard symplectic structure on `ℝ^{2n}` -/

section Standard

variable (n : ℕ)

/-- Splitting `Fin (2n)` into two halves. -/
def halves : Fin (2 * n) ≃ Fin n ⊕ Fin n := (finCongr (two_mul n)).trans finSumFinEquiv.symm

/-- Exchange of the two halves of `Fin (2n)`. -/
def swapIdx (i : Fin (2 * n)) : Fin (2 * n) := (halves n).symm (halves n i).swap

/-- Sign `-1` on the first half and `+1` on the second half. -/
def halfSign (i : Fin (2 * n)) : ℝ := Sum.elim (fun _ => -1) (fun _ => 1) (halves n i)

lemma swapIdx_swapIdx (i : Fin (2 * n)) : swapIdx n (swapIdx n i) = i := by
  simp [swapIdx]

lemma halfSign_mul (i : Fin (2 * n)) : halfSign n i * halfSign n (swapIdx n i) = -1 := by
  simp only [halfSign, swapIdx, Equiv.apply_symm_apply]
  cases halves n i <;> simp

lemma halfSign_sq (i : Fin (2 * n)) : halfSign n i * halfSign n i = 1 := by
  simp only [halfSign]
  cases halves n i <;> simp

/-- The involution `swapIdx` as a permutation. -/
def swapPerm : Equiv.Perm (Fin (2 * n)) :=
  Function.Involutive.toPerm (swapIdx n) (swapIdx_swapIdx n)

lemma swapPerm_apply (i : Fin (2 * n)) : swapPerm n i = swapIdx n i := rfl

/-- The standard complex structure on `EuclideanSpace ℝ (Fin (2n))`:
`(J x)_k = -x_{k+n}`, `(J x)_{k+n} = x_k`. -/
def stdJLin : EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) where
  toFun x := WithLp.toLp 2 fun i => halfSign n i * x (swapIdx n i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The standard complex structure as a continuous linear map. -/
def stdJ : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  LinearMap.toContinuousLinearMap (stdJLin n)

lemma stdJ_apply (x : EuclideanSpace ℝ (Fin (2 * n))) (i : Fin (2 * n)) :
    stdJ n x i = halfSign n i * x (swapIdx n i) := rfl

lemma stdJ_J (v : EuclideanSpace ℝ (Fin (2 * n))) : stdJ n (stdJ n v) = -v := by
  ext i
  rw [stdJ_apply, stdJ_apply, swapIdx_swapIdx, ← mul_assoc, halfSign_mul, PiLp.neg_apply]
  ring

lemma stdJ_inner (u v : EuclideanSpace ℝ (Fin (2 * n))) :
    ⟪stdJ n u, stdJ n v⟫ = ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, stdJ_apply]
  rw [← Equiv.sum_comp (swapPerm n) (fun i => ⟪u i, v i⟫)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [swapPerm_apply, RCLike.inner_apply, conj_trivial]
  linear_combination (u (swapIdx n i) * v (swapIdx n i)) * halfSign_sq n i

end Standard

/-! ### Main theorem on `ℝ^{2n}` -/

/-- **Ivrii's conjecture for 3-periodic outer symplectic billiards** in `ℝ^{2n}`, `n ≥ 1`:
for every strictly convex `C²` table, the 3-periodic set of the outer symplectic billiard map
`T` has Lebesgue (Liouville) measure zero and empty interior, and so does the set of starting
points of non-backtracking 3-periodic orbits of the unoriented correspondence. -/
theorem ivrii_three_periodic (n : ℕ) (hn : 0 < n)
    (t : Table (EuclideanSpace ℝ (Fin (2 * n)))) :
    volume t.P3 = 0 ∧ interior t.P3 = ∅ ∧ volume t.P3G = 0 ∧ interior t.P3G = ∅ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (2 * n))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  exact ⟨t.measure_P3 volume, t.interior_P3, t.measure_P3G volume, t.interior_P3G⟩

/-! ### Sharpness: the round sphere -/

section Sphere

variable {n : ℕ}

lemma hasGradientAt_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {w : F} (hw : w ≠ 0) : HasGradientAt (fun x => ‖x‖) (‖w‖⁻¹ • w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have h1 := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).sqrt hsq
  have e : (fun y : F => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [e] at h1
  refine h1.congr_fderiv ?_
  ext v
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, Real.sqrt_sq (norm_nonneg w)]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

lemma hess_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {w v : F}
    (hw : w ≠ 0) (hv : v ≠ 0) (hvw : ⟪v, w⟫ = 0) :
    0 < ⟪fderiv ℝ (fun x : F => ‖x‖⁻¹ • x) w v, v⟫ := by
  have hc : DifferentiableAt ℝ (fun x : F => ‖x‖⁻¹) w :=
    ((contDiffAt_norm ℝ hw (n := 1)).differentiableAt one_ne_zero).inv (norm_ne_zero_iff.2 hw)
  have hd := hc.hasFDerivAt.smul (hasFDerivAt_id w)
  rw [show (fun x : F => ‖x‖⁻¹ • x) = (fun x : F => ‖x‖⁻¹) • id from rfl, hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, id, inner_add_left,
    real_inner_smul_left, real_inner_comm v w, hvw, mul_zero, add_zero,
    real_inner_self_eq_norm_sq]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hw)) (pow_pos (norm_pos_iff.2 hv) 2)

/-- The outer symplectic billiard table of the unit sphere `S^{2n-1}` (support function `‖·‖`). -/
def sphereTable (n : ℕ) : Table (EuclideanSpace ℝ (Fin (2 * n))) where
  J := stdJ n
  J_J := stdJ_J n
  inner_J_J := stdJ_inner n
  h x := ‖x‖
  γ x := ‖x‖⁻¹ • x
  hasGradientAt _ hw := hasGradientAt_norm hw
  γ_smooth := by
    intro x hx
    have hx' : x ≠ 0 := hx
    exact (((contDiffAt_norm ℝ hx').inv (norm_ne_zero_iff.2 hx')).smul
      contDiffAt_id).contDiffWithinAt
  homog c hc w := by
    show ‖c • w‖ = c * ‖w‖
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  hess_pos _ hw _ hv hvw := hess_norm hw hv hvw

lemma sphereTable_K : (sphereTable n).K = closedBall 0 1 := by
  ext z
  simp only [Table.K, mem_ofPred_eq, mem_closedBall, dist_zero_right]
  show (∀ u, ⟪z, u⟫ ≤ ‖u‖) ↔ ‖z‖ ≤ 1
  constructor
  · intro h
    have := h z
    rw [real_inner_self_eq_norm_sq] at this
    by_contra hz
    push Not at hz
    nlinarith
  · intro hz u
    calc ⟪z, u⟫ ≤ ‖z‖ * ‖u‖ := real_inner_le_norm z u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg u)
      _ = ‖u‖ := one_mul _

/-- First coefficient of the sphere billiard map in the complex line `span {x, J x}`. -/
def sa (r : ℝ) : ℝ := (2 - r ^ 2) / r ^ 2

/-- Second coefficient of the sphere billiard map in the complex line `span {x, J x}`. -/
def sb (r : ℝ) : ℝ := 2 * √(r ^ 2 - 1) / r ^ 2

lemma sa_sq_add_sb_sq {r : ℝ} (hr : 1 < r) : sa r ^ 2 + sb r ^ 2 = 1 := by
  have hs : √(r ^ 2 - 1) ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hr0 : r ^ 2 ≠ 0 := by positivity
  simp only [sa, sb, div_pow, mul_pow, hs]
  field_simp
  ring

lemma stdJ_inner_self (x : EuclideanSpace ℝ (Fin (2 * n))) : ⟪x, stdJ n x⟫ = 0 := by
  have : ⟪stdJ n x, x⟫ = 0 := (sphereTable n).inner_J_self x
  rw [real_inner_comm]; exact this

lemma stdJ_norm (x : EuclideanSpace ℝ (Fin (2 * n))) : ‖stdJ n x‖ = ‖x‖ :=
  (sphereTable n).norm_J x

lemma sphereT_apply {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : 1 < ‖x‖) :
    (sphereTable n).T x = sa ‖x‖ • x + sb ‖x‖ • stdJ n x := by
  have hJx := stdJ_inner_self x
  have hnJ := stdJ_norm x
  have hJJ : stdJ n (stdJ n x) = -x := stdJ_J n x
  simp only [sa, sb]
  have hs2 : √(‖x‖ ^ 2 - 1) ^ 2 = ‖x‖ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hspos : 0 < √(‖x‖ ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  generalize √(‖x‖ ^ 2 - 1) = s at hs2 hspos ⊢
  have hr2 : ‖x‖ ^ 2 = 1 + s ^ 2 := by linarith
  have hq : 0 < 1 + s ^ 2 := by positivity
  have hv2 : ‖x + s • stdJ n x‖ ^ 2 = (1 + s ^ 2) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hJx, norm_smul, Real.norm_of_nonneg hspos.le,
      hnJ, mul_pow, hr2]
    ring
  have hvn : ‖x + s • stdJ n x‖ = 1 + s ^ 2 := by
    have := congrArg Real.sqrt hv2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hq.le] at this
  have hwn : ‖(s / (1 + s ^ 2)) • (x + s • stdJ n x)‖ = s := by
    rw [norm_smul, hvn, Real.norm_of_nonneg (div_nonneg hspos.le hq.le)]
    field_simp
  have hw0 : (s / (1 + s ^ 2)) • (x + s • stdJ n x) ≠ 0 := by
    intro h; rw [h, norm_zero] at hwn; linarith
  have hγ : (sphereTable n).γ ((s / (1 + s ^ 2)) • (x + s • stdJ n x)) =
      (1 + s ^ 2)⁻¹ • (x + s • stdJ n x) := by
    show ‖(s / (1 + s ^ 2)) • (x + s • stdJ n x)‖⁻¹ • ((s / (1 + s ^ 2)) • (x + s • stdJ n x)) = _
    rw [hwn, smul_smul]
    congr 1
    field_simp
  have hP : (sphereTable n).P ((s / (1 + s ^ 2)) • (x + s • stdJ n x)) = x := by
    show (sphereTable n).γ _ - stdJ n _ = x
    rw [hγ, map_smul, map_add, map_smul, hJJ]
    match_scalars <;> field_simp <;> ring
  have hT := (sphereTable n).T_eq hw0
  rw [hP] at hT
  rw [hT]
  show (sphereTable n).γ _ + stdJ n _ = _
  rw [hγ, map_smul, map_add, map_smul, hJJ, hr2]
  match_scalars <;> field_simp <;> ring

lemma norm_comb (x : EuclideanSpace ℝ (Fin (2 * n))) (α β : ℝ) :
    ‖α • x + β • stdJ n x‖ ^ 2 = (α ^ 2 + β ^ 2) * ‖x‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, stdJ_inner_self, norm_smul,
    norm_smul, stdJ_norm]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma sphereT_comb {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : 1 < ‖x‖) {α β : ℝ}
    (hab : α ^ 2 + β ^ 2 = 1) :
    (sphereTable n).T (α • x + β • stdJ n x) =
      (sa ‖x‖ * α - sb ‖x‖ * β) • x + (sa ‖x‖ * β + sb ‖x‖ * α) • stdJ n x := by
  have hn : ‖α • x + β • stdJ n x‖ = ‖x‖ := by
    have := norm_comb x α β
    rw [hab, one_mul] at this
    have := congrArg Real.sqrt this
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  rw [sphereT_apply (by rwa [hn]), hn]
  simp only [map_add, map_smul, stdJ_J]
  module

lemma comb_eq_zero {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : x ≠ 0) {α β : ℝ}
    (h : α • x + β • stdJ n x = 0) : α = 0 ∧ β = 0 := by
  have hJx : ⟪stdJ n x, x⟫ = 0 := by rw [real_inner_comm]; exact stdJ_inner_self x
  have hxJ := stdJ_inner_self x
  have hn : ⟪x, x⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hnJ : ⟪stdJ n x, stdJ n x⟫ ≠ 0 := by rw [stdJ_inner]; exact hn
  have h1 := congrArg (fun z => ⟪z, x⟫) h
  have h2 := congrArg (fun z => ⟪z, stdJ n x⟫) h
  simp only [inner_add_left, real_inner_smul_left, hJx, hxJ, mul_zero, add_zero, zero_add,
    inner_zero_left] at h1 h2
  exact ⟨(mul_eq_zero.1 h1).resolve_right hn, (mul_eq_zero.1 h2).resolve_right hnJ⟩

lemma sphereT3 {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : 1 < ‖x‖) :
    (sphereTable n).T ((sphereTable n).T ((sphereTable n).T x)) =
      (sa ‖x‖ * (sa ‖x‖ * sa ‖x‖ - sb ‖x‖ * sb ‖x‖) -
          sb ‖x‖ * (sa ‖x‖ * sb ‖x‖ + sb ‖x‖ * sa ‖x‖)) • x +
        (sa ‖x‖ * (sa ‖x‖ * sb ‖x‖ + sb ‖x‖ * sa ‖x‖) +
          sb ‖x‖ * (sa ‖x‖ * sa ‖x‖ - sb ‖x‖ * sb ‖x‖)) • stdJ n x := by
  have hab := sa_sq_add_sb_sq hx
  have hab2 : (sa ‖x‖ * sa ‖x‖ - sb ‖x‖ * sb ‖x‖) ^ 2 +
      (sa ‖x‖ * sb ‖x‖ + sb ‖x‖ * sa ‖x‖) ^ 2 = 1 := by
    linear_combination (sa ‖x‖ ^ 2 + sb ‖x‖ ^ 2 + 1) * hab
  rw [sphereT_apply hx, sphereT_comb hx hab, sphereT_comb hx hab2]

/-- **Sharpness.** For the unit sphere `S^{2n-1} ⊂ ℝ^{2n}` the 3-periodic set of `T` is exactly
the sphere of radius `2`, a hypersurface; so codimension one cannot be improved. -/
theorem sphereTable_P3 : (sphereTable n).P3 = sphere 0 2 := by
  ext x
  simp only [Table.P3, sphereTable_K, mem_closedBall, dist_zero_right, not_le,
    mem_sphere_iff_norm, sub_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hper⟩
    rw [sphereT3 hx] at hper
    have hx0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx; linarith
    have hab := sa_sq_add_sb_sq hx
    have hbpos : 0 < sb ‖x‖ :=
      div_pos (mul_pos two_pos (Real.sqrt_pos.2 (by nlinarith))) (by positivity)
    have hsa : sa ‖x‖ = (2 - ‖x‖ ^ 2) / ‖x‖ ^ 2 := rfl
    generalize sa ‖x‖ = a at hper hab hsa
    generalize sb ‖x‖ = b at hper hab hbpos
    have hz : (a * (a * a - b * b) - b * (a * b + b * a) - 1) • x +
        (a * (a * b + b * a) + b * (a * a - b * b)) • stdJ n x = 0 := by
      linear_combination (norm := module) hper
    obtain ⟨hA, hB⟩ := comb_eq_zero hx0 hz
    have h3 : 3 * a ^ 2 - b ^ 2 = 0 := by
      have : b * (3 * a ^ 2 - b ^ 2) = 0 := by linear_combination hB
      exact (mul_eq_zero.1 this).resolve_left hbpos.ne'
    have ha2 : a ^ 2 = 1 / 4 := by linarith
    have hb2 : b ^ 2 = 3 / 4 := by linarith
    have hcub : a * (a ^ 2 - 3 * b ^ 2) = 1 := by linear_combination hA
    rw [ha2, hb2] at hcub
    have ha : a = -1 / 2 := by linarith
    rw [ha] at hsa
    have hr0 : ‖x‖ ^ 2 ≠ 0 := by positivity
    have hr2 : ‖x‖ ^ 2 = 4 := by
      field_simp at hsa
      linarith
    nlinarith [norm_nonneg x]
  · intro h2
    have hx : 1 < ‖x‖ := by rw [h2]; norm_num
    refine ⟨hx, ?_⟩
    rw [sphereT3 hx]
    have hab := sa_sq_add_sb_sq hx
    have ha : sa ‖x‖ = -1 / 2 := by simp only [sa, h2]; norm_num
    generalize sb ‖x‖ = b at hab ⊢
    rw [ha] at hab ⊢
    have hb2 : b ^ 2 = 3 / 4 := by linarith
    have e1 : -1 / 2 * (-1 / 2 * (-1 / 2) - b * b) - b * (-1 / 2 * b + b * (-1 / 2)) = (1 : ℝ) := by
      linear_combination (3 / 2 : ℝ) * hb2
    have e2 : -1 / 2 * (-1 / 2 * b + b * (-1 / 2)) + b * (-1 / 2 * (-1 / 2) - b * b) = (0 : ℝ) := by
      linear_combination (-b) * hb2
    rw [e1, e2, one_smul, zero_smul, add_zero]

end Sphere

end

end TabachnikovOuterSymplecticBilliardIvrii
