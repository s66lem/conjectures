import Mathlib

/-!
# A smooth topologically exact torus endomorphism with a non-fully-supported MME

García-Ramos (arXiv:2305.00248, Section 2.1, Question 2.6) asks whether the measure of maximal
entropy of every smooth topologically mixing map `f ∈ C^∞(𝕋², 𝕋²)` is fully supported. The
counterexample is a skew product `f(x, y) = (g_y(x), E(y))` over a parabolic degree-3 circle map
`E`, whose fiber over `y = 0` restricts to a Chebyshev map on `J = [1/4, 3/4]`.

This file defines the map explicitly through its lift `fLift δ : ℝ × ℝ → ℝ × ℝ` and proves the
construction-level facts: smoothness of the lift, descent to `𝕋² = (ℝ/ℤ)²`, the piecewise
description of the fiber maps, the properties of the base map `E` (including topological
exactness), invariance of `J × {0}`, the conjugacy of `g_0|_J` to the full `M`-branch tent map,
and several analytic inequalities used in the entropy estimates. The ergodic-theoretic steps
(entropy gap, uniqueness of the measure of maximal entropy, Bernoulli property) are proved in the
accompanying paper only.
-/

open Real Set Filter Topology Polynomial
open scoped ContDiff

noncomputable section

namespace GarciaRamosTorusUniqueMME

/-! ### Smooth primitives and periodization -/

/-- The primitive of a smooth function is smooth. -/
theorem contDiff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..x, f t) := by
  have hc : Continuous f := hf.continuous
  have hd : deriv (fun x => ∫ t in a..x, f t) = f := by
    funext x
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨intervalIntegral.differentiable_integral_of_continuous hc, hf⟩

/-- The `1`-periodic extension `y ↦ h (y - round y)`. -/
def per (h : ℝ → ℝ) (y : ℝ) : ℝ := h (y - round y)

theorem per_periodic (h : ℝ → ℝ) : Function.Periodic (per h) 1 := by
  intro y
  unfold per
  rw [round_add_one]
  push_cast
  ring_nf

theorem per_eq_of_abs_lt {h : ℝ → ℝ} {y : ℝ} (n : ℤ) (hy : |y - n| < 1 / 2) :
    per h y = h (y - n) := by
  unfold per
  have : round y = n := by
    rw [round_eq_iff]
    constructor <;> linarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
  rw [this]

theorem per_eq_self {h : ℝ → ℝ} {y : ℝ} (hy : |y| < 1 / 2) : per h y = h y := by
  have := per_eq_of_abs_lt (h := h) 0 (by simpa using hy)
  simpa using this

/-- If `h` vanishes for `|t| ≥ c` and every integer is at distance at least `c` from `y`,
then `per h y = 0`. -/
theorem per_eq_zero {h : ℝ → ℝ} {c y : ℝ} (hsupp : ∀ t, c ≤ |t| → h t = 0)
    (hy : ∀ m : ℤ, c ≤ |y - m|) : per h y = 0 :=
  hsupp _ (hy _)

theorem one_le_abs_intCast_sub {m k : ℤ} (h : m ≠ k) : (1 : ℝ) ≤ |(m : ℝ) - k| := by
  have : (1 : ℤ) ≤ |m - k| := Int.one_le_abs (sub_ne_zero.mpr h)
  exact_mod_cast this

/-- The periodization of a smooth function supported in `(-c, c)`, `c < 1/2`, is smooth. -/
theorem per_contDiff {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {c : ℝ} (hc : c < 1 / 2)
    (hsupp : ∀ t, c ≤ |t| → h t = 0) : ContDiff ℝ ∞ (per h) := by
  rw [contDiff_iff_contDiffAt]
  intro y0
  set k := round y0 with hk
  have hpos : (0 : ℝ) < 1 / 2 - c := by linarith
  have key : per h =ᶠ[𝓝 y0] fun y => h (y - k) := by
    filter_upwards [Metric.ball_mem_nhds y0 hpos] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    unfold per
    by_cases hmk : round y = k
    · rw [hmk]
    · have h1 := one_le_abs_intCast_sub hmk
      have ha : |y - round y| ≤ 1 / 2 := abs_sub_round y
      have hb : |y0 - k| ≤ 1 / 2 := abs_sub_round y0
      have t1 : |((round y : ℤ) : ℝ) - k| ≤ |((round y : ℤ) : ℝ) - y| + |y - k| :=
        abs_sub_le _ _ _
      have t2 : |y - k| ≤ |y - y0| + |y0 - k| := abs_sub_le _ _ _
      have e1 : |((round y : ℤ) : ℝ) - y| = |y - round y| := abs_sub_comm _ _
      rw [hsupp (y - round y) (by linarith), hsupp (y - k) (by linarith)]
  exact (hh.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq key

/-! ### The smooth transition function `β` -/

/-- `η(t) = exp(-1/(t(1-t)))` on `(0,1)`, extended by zero. -/
def etaStd (t : ℝ) : ℝ := expNegInvGlue (t * (1 - t))

theorem etaStd_contDiff : ContDiff ℝ ∞ etaStd :=
  expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))

theorem etaStd_continuous : Continuous etaStd := etaStd_contDiff.continuous

theorem etaStd_nonneg (t : ℝ) : 0 ≤ etaStd t := expNegInvGlue.nonneg _

theorem etaStd_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < etaStd t :=
  expNegInvGlue.pos_of_pos (mul_pos h0 (by linarith))

theorem etaStd_eq_zero_of_nonpos {t : ℝ} (h : t ≤ 0) : etaStd t = 0 :=
  expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (by linarith))

theorem etaStd_eq_zero_of_one_le {t : ℝ} (h : 1 ≤ t) : etaStd t = 0 :=
  expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

theorem etaStd_symm (t : ℝ) : etaStd (1 - t) = etaStd t := by
  unfold etaStd
  ring_nf

/-- Normalizing constant `∫₀¹ η`. -/
def betaZ : ℝ := ∫ t in (0 : ℝ)..1, etaStd t

theorem betaZ_pos : 0 < betaZ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (etaStd_continuous.intervalIntegrable _ _)
    (fun _ hx => etaStd_pos hx.1 hx.2) one_pos

/-- The transition function `β(v) = ∫₀^v η / ∫₀¹ η`. -/
def beta (v : ℝ) : ℝ := (∫ t in (0 : ℝ)..v, etaStd t) / betaZ

theorem beta_contDiff : ContDiff ℝ ∞ beta :=
  (contDiff_primitive etaStd_contDiff 0).div_const _

theorem beta_continuous : Continuous beta := beta_contDiff.continuous

theorem integral_etaStd_of_nonpos {v : ℝ} (hv : v ≤ 0) : ∫ t in (0 : ℝ)..v, etaStd t = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht
    rw [uIcc_of_ge hv] at ht
    exact etaStd_eq_zero_of_nonpos ht.2

theorem beta_eq_zero {v : ℝ} (hv : v ≤ 0) : beta v = 0 := by
  simp [beta, integral_etaStd_of_nonpos hv]

theorem integral_etaStd_split (v : ℝ) :
    ∫ t in (0 : ℝ)..v, etaStd t =
      (∫ t in (0 : ℝ)..1, etaStd t) + ∫ t in (1 : ℝ)..v, etaStd t :=
  (intervalIntegral.integral_add_adjacent_intervals (etaStd_continuous.intervalIntegrable _ _)
    (etaStd_continuous.intervalIntegrable _ _)).symm

theorem beta_eq_one {v : ℝ} (hv : 1 ≤ v) : beta v = 1 := by
  have h2 : ∫ t in (1 : ℝ)..v, etaStd t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hv] at ht
      exact etaStd_eq_zero_of_one_le ht.1
  unfold beta
  rw [integral_etaStd_split, h2, add_zero]
  exact div_self betaZ_pos.ne'

theorem beta_pos {v : ℝ} (hv : 0 < v) : 0 < beta v := by
  unfold beta
  refine div_pos ?_ betaZ_pos
  rcases le_or_gt v 1 with h | h
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (etaStd_continuous.intervalIntegrable _ _)
      (fun t ht => etaStd_pos ht.1 (lt_of_lt_of_le ht.2 h)) hv
  · rw [integral_etaStd_split]
    have h2 : 0 ≤ ∫ t in (1 : ℝ)..v, etaStd t :=
      intervalIntegral.integral_nonneg h.le (fun t _ => etaStd_nonneg t)
    linarith [betaZ_pos, show betaZ = ∫ t in (0 : ℝ)..1, etaStd t from rfl]

theorem beta_symm (v : ℝ) : beta (1 - v) = 1 - beta v := by
  have hsub : ∫ t in (0 : ℝ)..(1 - v), etaStd t = ∫ t in v..1, etaStd t := by
    have := intervalIntegral.integral_comp_sub_left (fun t => etaStd t) (a := v) (b := 1) 1
    simp only [etaStd_symm] at this
    rw [this]
    ring_nf
  have hsplit : ∫ t in v..1, etaStd t =
      (∫ t in (0 : ℝ)..1, etaStd t) - ∫ t in (0 : ℝ)..v, etaStd t := by
    rw [intervalIntegral.integral_interval_sub_left (etaStd_continuous.intervalIntegrable _ _)
      (etaStd_continuous.intervalIntegrable _ _)]
  unfold beta
  rw [hsub, hsplit, sub_div]
  congr 1
  exact div_self betaZ_pos.ne'

theorem beta_lt_one {v : ℝ} (hv : v < 1) : beta v < 1 := by
  have := beta_pos (v := 1 - v) (by linarith)
  rw [beta_symm] at this
  linarith

theorem beta_nonneg (v : ℝ) : 0 ≤ beta v := by
  rcases le_or_gt v 0 with h | h
  · rw [beta_eq_zero h]
  · exact (beta_pos h).le

theorem beta_le_one (v : ℝ) : beta v ≤ 1 := by
  rcases le_or_gt 1 v with h | h
  · rw [beta_eq_one h]
  · exact (beta_lt_one h).le

/-! ### The parabolic degree-3 base map `E` -/

/-- Lift of the base map: `E(y) = 3y - (4/(3π)) sin(2πy) + (1/(6π)) sin(4πy)`. -/
def ELift (y : ℝ) : ℝ := 3 * y - 4 / (3 * π) * sin (2 * π * y) + 1 / (6 * π) * sin (4 * π * y)

theorem sin_two_pi_mul_add_one (y : ℝ) : sin (2 * π * (y + 1)) = sin (2 * π * y) := by
  rw [show 2 * π * (y + 1) = 2 * π * y + 2 * π by ring, sin_add_two_pi]

theorem sin_four_pi_mul_add_one (y : ℝ) : sin (4 * π * (y + 1)) = sin (4 * π * y) := by
  rw [show 4 * π * (y + 1) = 4 * π * y + 2 * π + 2 * π by ring, sin_add_two_pi, sin_add_two_pi]

theorem ELift_add_one (y : ℝ) : ELift (y + 1) = ELift y + 3 := by
  unfold ELift
  rw [sin_two_pi_mul_add_one, sin_four_pi_mul_add_one]
  ring

theorem ELift_add_int (y : ℝ) (n : ℤ) : ELift (y + n) = ELift y + 3 * n := by
  have hper : Function.Periodic (fun x => ELift x - 3 * x) 1 := by
    intro x
    simp only
    rw [ELift_add_one]
    ring
  have := hper.int_mul n y
  simp only [mul_one] at this
  linarith

theorem ELift_neg (y : ℝ) : ELift (-y) = -ELift y := by
  unfold ELift
  rw [show 2 * π * -y = -(2 * π * y) by ring, show 4 * π * -y = -(4 * π * y) by ring,
    sin_neg, sin_neg]
  ring

theorem ELift_zero : ELift 0 = 0 := by simp [ELift]

theorem ELift_half : ELift (1 / 2) = 3 / 2 := by
  unfold ELift
  rw [show 2 * π * (1 / 2) = π by ring, show 4 * π * (1 / 2) = 2 * π by ring, sin_pi,
    sin_two_pi]
  ring

theorem cos_two_pi_mul_eq (y : ℝ) : cos (2 * π * y) = 1 - 2 * sin (π * y) ^ 2 := by
  rw [show 2 * π * y = 2 * (π * y) by ring, cos_two_mul, cos_sq']
  ring

/-- `E'(y) = 1 + (16/3) sin⁴(πy)`. -/
theorem hasDerivAt_ELift (y : ℝ) : HasDerivAt ELift (1 + 16 / 3 * sin (π * y) ^ 4) y := by
  have h1 : HasDerivAt (fun x => sin (2 * π * x)) (cos (2 * π * y) * (2 * π * 1)) y :=
    ((hasDerivAt_id' y).const_mul (2 * π)).sin
  have h2 : HasDerivAt (fun x => sin (4 * π * x)) (cos (4 * π * y) * (4 * π * 1)) y :=
    ((hasDerivAt_id' y).const_mul (4 * π)).sin
  have h := (((hasDerivAt_id' y).const_mul 3).sub (h1.const_mul (4 / (3 * π)))).add
    (h2.const_mul (1 / (6 * π)))
  refine h.congr_deriv ?_
  have hc4 : cos (4 * π * y) = 2 * cos (2 * π * y) ^ 2 - 1 := by
    rw [show 4 * π * y = 2 * (2 * π * y) by ring, cos_two_mul]
  rw [hc4, cos_two_pi_mul_eq]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

theorem deriv_ELift (y : ℝ) : deriv ELift y = 1 + 16 / 3 * sin (π * y) ^ 4 :=
  (hasDerivAt_ELift y).deriv

theorem ELift_differentiable : Differentiable ℝ ELift :=
  fun y => (hasDerivAt_ELift y).differentiableAt

theorem ELift_continuous : Continuous ELift := ELift_differentiable.continuous

theorem ELift_contDiff : ContDiff ℝ ∞ ELift := by
  unfold ELift
  fun_prop

theorem one_le_deriv_ELift (y : ℝ) : 1 ≤ deriv ELift y := by
  rw [deriv_ELift]
  have : 0 ≤ sin (π * y) ^ 4 := by positivity
  linarith

theorem sin_pi_mul_ne_zero {y : ℝ} (hy : ∀ n : ℤ, y ≠ n) : sin (π * y) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  exact hy n (by
    have hπ : π ≠ 0 := pi_ne_zero
    field_simp at hn
    linarith)

theorem one_lt_deriv_ELift {y : ℝ} (hy : ∀ n : ℤ, y ≠ n) : 1 < deriv ELift y := by
  rw [deriv_ELift]
  have : 0 < sin (π * y) ^ 4 := by
    have := sin_pi_mul_ne_zero hy
    positivity
  linarith

theorem deriv_ELift_zero : deriv ELift 0 = 1 := by simp [deriv_ELift]

theorem deriv_ELift_half : deriv ELift (1 / 2) = 19 / 3 := by
  rw [deriv_ELift, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two]
  norm_num

theorem ELift_strictMono : StrictMono ELift :=
  strictMono_of_deriv_pos fun y => lt_of_lt_of_le one_pos (one_le_deriv_ELift y)

/-- The constant `A₀ = 16π⁴/15`. -/
def A0 : ℝ := 16 * π ^ 4 / 15

/-- Parabolic estimate at the fixed point: `E(y) ≤ y + A₀ y⁵` for `y ≥ 0`. -/
theorem ELift_le_parabolic {y : ℝ} (hy : 0 ≤ y) : ELift y ≤ y + A0 * y ^ 5 := by
  have hDd : ∀ x, HasDerivAt (fun x => x + A0 * x ^ 5 - ELift x)
      (1 + A0 * (5 * x ^ 4) - (1 + 16 / 3 * sin (π * x) ^ 4)) x := by
    intro x
    have h5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * x ^ 4) x := by
      simpa using hasDerivAt_pow 5 x
    exact ((hasDerivAt_id' x).add (h5.const_mul A0)).sub (hasDerivAt_ELift x)
  have hmono : Monotone (fun x => x + A0 * x ^ 5 - ELift x) := by
    refine monotone_of_deriv_nonneg (fun x => (hDd x).differentiableAt) (fun x => ?_)
    rw [(hDd x).deriv]
    have h4 : sin (π * x) ^ 4 ≤ (π * x) ^ 4 :=
      calc sin (π * x) ^ 4 = (sin (π * x) ^ 2) ^ 2 := by ring
        _ ≤ ((π * x) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) sin_sq_le_sq 2
        _ = (π * x) ^ 4 := by ring
    have hA : A0 * (5 * x ^ 4) = 16 / 3 * (π * x) ^ 4 := by
      unfold A0
      ring
    linarith
  have := hmono hy
  simp only [ELift_zero] at this
  linarith

theorem ELift_quarter : ELift (1 / 4) = 3 / 4 - 4 / (3 * π) := by
  unfold ELift
  rw [show 2 * π * (1 / 4) = π / 2 by ring, show 4 * π * (1 / 4) = π by ring, sin_pi_div_two,
    sin_pi]
  ring

theorem ELift_three_quarter : ELift (3 / 4) = 9 / 4 + 4 / (3 * π) := by
  unfold ELift
  have h1 : sin (2 * π * (3 / 4)) = -1 := by
    rw [show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  have h2 : sin (4 * π * (3 / 4)) = 0 := by
    rw [show 4 * π * (3 / 4) = ((3 : ℕ) : ℝ) * π by push_cast; ring]
    exact sin_nat_mul_pi 3
  rw [h1, h2]
  ring

/-- `E([1/4, 3/4])` has length greater than `2`, so it covers the circle. -/
theorem ELift_quarter_bounds :
    ELift (1 / 4) < 0.35 ∧ 2.65 < ELift (3 / 4) ∧ 2 < ELift (3 / 4) - ELift (1 / 4) := by
  rw [ELift_quarter, ELift_three_quarter]
  have hπ := pi_pos
  have hl : π < 3.15 := pi_lt_d2
  have key : 0.4 < 4 / (3 * π) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨by linarith, by linarith, by linarith⟩


/-! ### Polynomial helpers -/

theorem poly_contDiff (p : ℝ[X]) : ContDiff ℝ ∞ (fun x => p.eval x) := by
  have := Polynomial.contDiff_aeval (𝕜 := ℝ) p ∞
  simpa [Polynomial.coe_aeval_eq_eval] using this

/-! ### The Chebyshev fiber profile `F` -/

/-- The even Chebyshev degree `M = 80000`. -/
def Mdeg : ℤ := 80000

theorem Mdeg_even : Even Mdeg := ⟨40000, by norm_num [Mdeg]⟩

/-- `T_M`, the Chebyshev polynomial of the first kind of degree `M`. -/
def TM : ℝ[X] := Chebyshev.T ℝ Mdeg

/-- The derivative `T_M'`. -/
def TMD : ℝ[X] := derivative TM

theorem TM_eval_neg (u : ℝ) : TM.eval (-u) = TM.eval u := by
  rw [TM, Chebyshev.T_eval_neg, Int.negOnePow_even _ Mdeg_even]
  simp

theorem TM_eval_one : TM.eval 1 = 1 := Chebyshev.T_eval_one ℝ Mdeg

theorem TM_eval_neg_one : TM.eval (-1) = 1 := by rw [TM_eval_neg, TM_eval_one]

theorem TMD_eval_neg (u : ℝ) : TMD.eval (-u) = -TMD.eval u := by
  have h1 : HasDerivAt (fun v => TM.eval (-v)) (TMD.eval (-u) * -1) u := by
    have := (TM.hasDerivAt (-u)).comp u (hasDerivAt_neg u)
    exact this
  have h2 : (fun v => TM.eval (-v)) = fun v => TM.eval v := funext TM_eval_neg
  rw [h2] at h1
  have := h1.unique (TM.hasDerivAt u)
  simp only [TMD] at this ⊢
  linarith

theorem abs_TM_le_one {u : ℝ} (hu : |u| ≤ 1) : |TM.eval u| ≤ 1 :=
  Chebyshev.abs_eval_T_real_le_one Mdeg hu

/-- `T_M(cos θ) = cos(Mθ)`. -/
theorem TM_cos (θ : ℝ) : TM.eval (cos θ) = cos (80000 * θ) := by
  rw [TM, Chebyshev.T_real_cos]
  norm_num [Mdeg]

/-- Collar width `η₀ = 1/(100 M²)`. -/
def eta0 : ℝ := 1 / (100 * (80000 : ℝ) ^ 2)

theorem eta0_pos : 0 < eta0 := by unfold eta0; positivity

theorem eta0_lt : eta0 < 1 / 1000 := by unfold eta0; norm_num

/-- The polynomial piece `P(x) = (1 - T_M(4x - 2))/4` of `F` on `J = [1/4, 3/4]`. -/
def Pm (x : ℝ) : ℝ := (1 - TM.eval (4 * x - 2)) / 4

/-- `P'(x) = -T_M'(4x - 2)`. -/
def PmD (x : ℝ) : ℝ := -TMD.eval (4 * x - 2)

theorem hasDerivAt_Pm (x : ℝ) : HasDerivAt Pm (PmD x) x := by
  have h : HasDerivAt (fun y => TM.eval (4 * y - 2)) (TMD.eval (4 * x - 2) * 4) x := by
    have := (TM.hasDerivAt (4 * x - 2)).comp x (((hasDerivAt_id' x).const_mul 4).sub_const 2)
    rw [mul_one] at this
    exact this
  have h2 := (h.const_sub 1).div_const 4
  refine h2.congr_deriv ?_
  unfold PmD
  ring

theorem PmD_contDiff : ContDiff ℝ ∞ PmD := by
  unfold PmD
  exact ((poly_contDiff TMD).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).neg

theorem PmD_continuous : Continuous PmD := PmD_contDiff.continuous

theorem Pm_quarter : Pm (1 / 4) = 0 := by
  unfold Pm
  rw [show 4 * (1 / 4 : ℝ) - 2 = -1 by norm_num, TM_eval_neg_one]
  norm_num

theorem Pm_three_quarter : Pm (3 / 4) = 0 := by
  unfold Pm
  rw [show 4 * (3 / 4 : ℝ) - 2 = 1 by norm_num, TM_eval_one]
  norm_num

theorem Pm_mem {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) : Pm x ∈ Icc (0 : ℝ) (1 / 2) := by
  have hu : |4 * x - 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have := abs_le.mp (abs_TM_le_one hu)
  unfold Pm
  constructor <;> linarith [this.1, this.2]

/-- The polynomial `Q(t) = (T_M(1 + 4t) - 1)/4`. -/
def Qc (t : ℝ) : ℝ := (TM.eval (1 + 4 * t) - 1) / 4

/-- `Q'(t) = T_M'(1 + 4t)`. -/
def QD (t : ℝ) : ℝ := TMD.eval (1 + 4 * t)

theorem hasDerivAt_Qc (t : ℝ) : HasDerivAt Qc (QD t) t := by
  have h : HasDerivAt (fun y => TM.eval (1 + 4 * y)) (TMD.eval (1 + 4 * t) * 4) t := by
    have := (TM.hasDerivAt (1 + 4 * t)).comp t (((hasDerivAt_id' t).const_mul 4).const_add 1)
    rw [mul_one] at this
    exact this
  have h2 := (h.sub_const 1).div_const 4
  refine h2.congr_deriv ?_
  unfold QD
  ring

theorem QD_contDiff : ContDiff ℝ ∞ QD := by
  unfold QD
  exact (poly_contDiff TMD).comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem QD_continuous : Continuous QD := QD_contDiff.continuous

/-- The cutoff `χ₀(u) = β(4(1 - u)/3)`: equal to `1` for `u ≤ 1/4` and `0` for `u ≥ 1`. -/
def chi0 (u : ℝ) : ℝ := beta (4 * (1 - u) / 3)

theorem chi0_contDiff : ContDiff ℝ ∞ chi0 :=
  beta_contDiff.comp (((contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const _)

theorem chi0_continuous : Continuous chi0 := chi0_contDiff.continuous

theorem chi0_eq_one {u : ℝ} (hu : u ≤ 1 / 4) : chi0 u = 1 := beta_eq_one (by linarith)

theorem chi0_eq_zero {u : ℝ} (hu : 1 ≤ u) : chi0 u = 0 := beta_eq_zero (by linarith)

theorem chi0_pos {u : ℝ} (hu : u < 1) : 0 < chi0 u := beta_pos (by linarith)

/-- The collar function `H(t) = ∫₀ᵗ χ₀(s/η₀) Q'(s) ds`. -/
def Hc (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, chi0 (s / eta0) * QD s

/-- `α = H(η₀)`. -/
def alpha : ℝ := Hc eta0

theorem collar_integrand_continuous : Continuous fun s => chi0 (s / eta0) * QD s :=
  (chi0_continuous.comp (continuous_id.div_const _)).mul QD_continuous

theorem Hc_eq_Qc {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ eta0 / 4) : Hc t = Qc t := by
  have hQ0 : Qc 0 = 0 := by simp [Qc, TM_eval_one]
  unfold Hc
  rw [intervalIntegral.integral_congr (g := QD)]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_Qc s)
      (QD_continuous.intervalIntegrable _ _), hQ0, sub_zero]
  · intro s hs
    rw [uIcc_of_le ht0] at hs
    have : s / eta0 ≤ 1 / 4 := by
      rw [div_le_iff₀ eta0_pos]
      linarith [hs.2]
    simp [chi0_eq_one this]

theorem Hc_eq_alpha {t : ℝ} (ht : eta0 ≤ t) : Hc t = alpha := by
  have hint := collar_integrand_continuous
  unfold alpha Hc
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := eta0) (hint.intervalIntegrable _ _)
    (hint.intervalIntegrable _ _)]
  have : ∫ s in eta0..t, chi0 (s / eta0) * QD s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le ht] at hs
      have : 1 ≤ s / eta0 := by
        rw [le_div_iff₀ eta0_pos]
        linarith [hs.1]
      simp [chi0_eq_zero this]
  rw [this, add_zero]

/-- Cutoff `κ(x) = χ₀((1/4 - x)/η₀) χ₀((x - 3/4)/η₀)` shaping `F'` on the collars. -/
def kappa (x : ℝ) : ℝ := chi0 ((1 / 4 - x) / eta0) * chi0 ((x - 3 / 4) / eta0)

theorem kappa_contDiff : ContDiff ℝ ∞ kappa := by
  unfold kappa
  exact (chi0_contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
    (chi0_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem div_eta0_le_quarter {a : ℝ} (ha : a ≤ 0) : a / eta0 ≤ 1 / 4 := by
  rw [div_le_iff₀ eta0_pos]
  linarith [eta0_pos]

theorem kappa_eq_one {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 3 / 4) : kappa x = 1 := by
  unfold kappa
  rw [chi0_eq_one (div_eta0_le_quarter (by linarith)),
    chi0_eq_one (div_eta0_le_quarter (by linarith)), one_mul]

theorem kappa_right {s : ℝ} (hs : 0 ≤ s) : kappa (s + 3 / 4) = chi0 (s / eta0) := by
  unfold kappa
  rw [chi0_eq_one (div_eta0_le_quarter (by linarith)), one_mul]
  ring_nf

theorem kappa_left {s : ℝ} (hs : 0 ≤ s) : kappa (1 / 4 - s) = chi0 (s / eta0) := by
  unfold kappa
  rw [chi0_eq_one (u := (1 / 4 - s - 3 / 4) / eta0) (div_eta0_le_quarter (by linarith)), mul_one]
  congr 1
  ring

/-- The smooth profile on `[1/4 - η₀, 3/4 + η₀]`: `F̃(x) = P(1/2) + ∫_{1/2}^x κ P'`. -/
def Ftil (x : ℝ) : ℝ := Pm (1 / 2) + ∫ s in (1 / 2 : ℝ)..x, kappa s * PmD s

theorem Ftil_integrand_continuous : Continuous fun s => kappa s * PmD s :=
  kappa_contDiff.continuous.mul PmD_continuous

theorem Ftil_contDiff : ContDiff ℝ ∞ Ftil :=
  contDiff_const.add (contDiff_primitive (kappa_contDiff.mul PmD_contDiff) _)

theorem Ftil_eq_Pm {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 3 / 4) : Ftil x = Pm x := by
  unfold Ftil
  rw [intervalIntegral.integral_congr (g := PmD)]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_Pm s)
      (PmD_continuous.intervalIntegrable _ _)]
    ring
  · intro s hs
    have hs' : s ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      rcases le_total (1 / 2 : ℝ) x with h | h
      · rw [uIcc_of_le h] at hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [uIcc_of_ge h] at hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp [kappa_eq_one hs'.1 hs'.2]

theorem Ftil_split (a b : ℝ) :
    Ftil b = Ftil a + ∫ s in a..b, kappa s * PmD s := by
  have hint := Ftil_integrand_continuous
  unfold Ftil
  rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals (hint.intervalIntegrable _ _)
    (hint.intervalIntegrable _ _)]

/-- Right collar: `F̃(3/4 + t) = -H(t)` for `t ≥ 0`. -/
theorem Ftil_right {t : ℝ} (ht : 0 ≤ t) : Ftil (3 / 4 + t) = -Hc t := by
  rw [Ftil_split (3 / 4), Ftil_eq_Pm (by norm_num) le_rfl, Pm_three_quarter, zero_add]
  have hsub := intervalIntegral.integral_comp_add_right (fun s => kappa s * PmD s)
    (a := 0) (b := t) (3 / 4 : ℝ)
  simp only [zero_add] at hsub
  rw [add_comm (3 / 4 : ℝ) t, ← hsub, Hc, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le ht] at hs
  rw [kappa_right hs.1]
  unfold PmD QD
  ring_nf

/-- Left collar: `F̃(1/4 - t) = -H(t)` for `t ≥ 0`. -/
theorem Ftil_left {t : ℝ} (ht : 0 ≤ t) : Ftil (1 / 4 - t) = -Hc t := by
  rw [Ftil_split (1 / 4), Ftil_eq_Pm le_rfl (by norm_num), Pm_quarter, zero_add,
    intervalIntegral.integral_symm]
  have hsub := intervalIntegral.integral_comp_sub_left (fun s => kappa s * PmD s)
    (a := 0) (b := t) (1 / 4 : ℝ)
  simp only [sub_zero] at hsub
  rw [← hsub, Hc]
  congr 1
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le ht] at hs
  rw [kappa_left hs.1]
  unfold PmD QD
  rw [show 4 * (1 / 4 - s) - 2 = -(1 + 4 * s) by ring, TMD_eval_neg, neg_neg]

theorem Ftil_add_alpha_eq_zero {t : ℝ} (ht : 1 / 4 + eta0 ≤ |t|) :
    Ftil (t + 1 / 2) + alpha = 0 := by
  rcases le_abs'.mp ht with h | h
  · have := Ftil_left (t := -t - 1 / 4) (by linarith [eta0_pos])
    rw [show 1 / 4 - (-t - 1 / 4) = t + 1 / 2 by ring, Hc_eq_alpha (by linarith)] at this
    linarith
  · have := Ftil_right (t := t - 1 / 4) (by linarith [eta0_pos])
    rw [show 3 / 4 + (t - 1 / 4) = t + 1 / 2 by ring, Hc_eq_alpha (by linarith)] at this
    linarith

/-- Half-width of the flat region: `R_f = 1/4 - η₀`. -/
def Rf : ℝ := 1 / 4 - eta0

/-- The flat bump `b(x) = (α/4) exp(-1/(R_f² - x²))` on `|x| < R_f`, zero elsewhere. -/
def bump (x : ℝ) : ℝ := alpha / 4 * expNegInvGlue (Rf ^ 2 - x ^ 2)

theorem bump_contDiff : ContDiff ℝ ∞ bump := by
  unfold bump
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2)))

theorem bump_eq_zero {x : ℝ} (hx : Rf ≤ |x|) : bump x = 0 := by
  unfold bump
  have hR : 0 ≤ Rf := by unfold Rf; linarith [eta0_lt]
  have : Rf ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hR hx 2
  rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

/-- The global fiber profile `F : ℝ → ℝ` (1-periodic). -/
def Fprof (x : ℝ) : ℝ :=
  -alpha + per (fun t => Ftil (t + 1 / 2) + alpha) (x - 1 / 2) + per bump x

theorem Rf_lt_half : Rf < 1 / 2 := by unfold Rf; linarith [eta0_pos]

theorem Fprof_contDiff : ContDiff ℝ ∞ Fprof := by
  have h1 : ContDiff ℝ ∞ (per fun t => Ftil (t + 1 / 2) + alpha) :=
    per_contDiff ((Ftil_contDiff.comp (contDiff_id.add contDiff_const)).add contDiff_const)
      (c := 1 / 4 + eta0) (by linarith [eta0_lt]) (fun t ht => Ftil_add_alpha_eq_zero ht)
  have h2 : ContDiff ℝ ∞ (per bump) :=
    per_contDiff bump_contDiff Rf_lt_half (fun t ht => bump_eq_zero ht)
  unfold Fprof
  exact (contDiff_const.add (h1.comp (contDiff_id.sub contDiff_const))).add h2

theorem Fprof_periodic : Function.Periodic Fprof 1 := by
  intro x
  unfold Fprof
  rw [show x + 1 - 1 / 2 = (x - 1 / 2) + 1 by ring, per_periodic, per_periodic]

theorem per_bump_eq_zero {x : ℝ} (h1 : 1 / 4 - eta0 ≤ x) (h2 : x ≤ 3 / 4 + eta0) :
    per bump x = 0 := by
  refine per_eq_zero (c := Rf) (fun t ht => bump_eq_zero ht) (fun m => ?_)
  have he0 := eta0_pos
  have he1 := eta0_lt
  unfold Rf
  rcases le_or_gt m 0 with hm | hm
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem per_Ftil_eq {x : ℝ} (h1 : 1 / 4 - eta0 ≤ x) (h2 : x ≤ 3 / 4 + eta0) :
    per (fun t => Ftil (t + 1 / 2) + alpha) (x - 1 / 2) = Ftil x + alpha := by
  rw [per_eq_self]
  · simp only [sub_add_cancel]
  · rw [abs_lt]
    constructor <;> linarith [eta0_lt]

/-- On `J = [1/4, 3/4]`, `F = P`. -/
theorem Fprof_eq_Pm {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 3 / 4) : Fprof x = Pm x := by
  unfold Fprof
  rw [per_Ftil_eq (by linarith [eta0_pos]) (by linarith [eta0_pos]),
    per_bump_eq_zero (by linarith [eta0_pos]) (by linarith [eta0_pos]), Ftil_eq_Pm h1 h2]
  ring

/-- On the right collar `I_R`, `F(3/4 + t) = -H(t)`. -/
theorem Fprof_right {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ eta0) : Fprof (3 / 4 + t) = -Hc t := by
  unfold Fprof
  rw [per_Ftil_eq (by linarith [eta0_pos]) (by linarith),
    per_bump_eq_zero (by linarith [eta0_pos]) (by linarith), Ftil_right h0]
  ring

/-- On the left collar `I_L`, `F(1/4 - t) = -H(t)`. -/
theorem Fprof_left {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ eta0) : Fprof (1 / 4 - t) = -Hc t := by
  unfold Fprof
  rw [per_Ftil_eq (by linarith) (by linarith [eta0_pos]),
    per_bump_eq_zero (by linarith) (by linarith [eta0_pos]), Ftil_left h0]
  ring

/-- On the flat region `|x| ≤ R_f`, `F = -(α - b)`. -/
theorem Fprof_flat {x : ℝ} (hx : |x| ≤ Rf) : Fprof x = -(alpha - bump x) := by
  have hx' := abs_le.mp hx
  have hR := Rf_lt_half
  have hRf : Rf = 1 / 4 - eta0 := rfl
  have hA : per (fun t => Ftil (t + 1 / 2) + alpha) (x - 1 / 2) = 0 := by
    refine per_eq_zero (c := 1 / 4 + eta0) (fun t ht => Ftil_add_alpha_eq_zero ht)
      (fun m => ?_)
    rcases le_or_gt 0 m with hm | hm
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hB : per bump x = bump x := per_eq_self (by rw [abs_lt]; constructor <;> linarith)
  unfold Fprof
  rw [hA, hB]
  ring


/-! ### Distance to the integers -/

theorem le_abs_sub_int {c y : ℝ} (hc : c ≤ 1 / 2) (h1 : c ≤ |y|) (h2 : |y| ≤ 1 / 2) (m : ℤ) :
    c ≤ |y - m| := by
  rcases eq_or_ne m 0 with hm | hm
  · simpa [hm] using h1
  · have h := one_le_abs_intCast_sub (m := m) (k := 0) hm
    simp only [Int.cast_zero, sub_zero] at h
    have := abs_sub_abs_le_abs_sub (m : ℝ) y
    rw [abs_sub_comm (m : ℝ) y] at this
    linarith

/-! ### Cutoffs in the base direction -/

/-- `ε₁ = 1 - 10⁻⁵`. -/
def eps1 : ℝ := 1 - 1 / 100000

/-- The amplitude reduction `φ(y) = ε₁ (1 - exp(-y²/(δ² - y²)))` for `|y| < δ`. -/
def phiAmp (δ y : ℝ) : ℝ := eps1 * (1 - exp (-(y ^ 2) / (δ ^ 2 - y ^ 2)))

/-- The amplitude `γ` near `y = 0`, written with globally smooth pieces. -/
def gam0 (δ y : ℝ) : ℝ :=
  (1 - eps1) * (beta (4 - 3 * y / δ) * beta (4 + 3 * y / δ)) +
    eps1 * exp 1 * expNegInvGlue (1 - y ^ 2 / δ ^ 2)

/-- The `1`-periodic amplitude `γ(y)`. -/
def gam (δ : ℝ) : ℝ → ℝ := per (gam0 δ)

/-- `1 - s₂` near `y = 0`. -/
def sig0 (δ y : ℝ) : ℝ := beta (3 - 3 * y / (2 * δ)) * beta (3 + 3 * y / (2 * δ))

/-- The `1`-periodic transition `s₂(|y|)`. -/
def s2 (δ y : ℝ) : ℝ := 1 - per (sig0 δ) y

theorem gam0_contDiff (δ : ℝ) : ContDiff ℝ ∞ (gam0 δ) := by
  unfold gam0
  have hl : ContDiff ℝ ∞ (fun y : ℝ => 3 * y / δ) := (contDiff_const.mul contDiff_id).div_const _
  refine (contDiff_const.mul ((beta_contDiff.comp (contDiff_const.sub hl)).mul
    (beta_contDiff.comp (contDiff_const.add hl)))).add ?_
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp
    (contDiff_const.sub ((contDiff_id.pow 2).div_const _)))

theorem sig0_contDiff (δ : ℝ) : ContDiff ℝ ∞ (sig0 δ) := by
  unfold sig0
  have hl : ContDiff ℝ ∞ (fun y : ℝ => 3 * y / (2 * δ)) :=
    (contDiff_const.mul contDiff_id).div_const _
  exact (beta_contDiff.comp (contDiff_const.sub hl)).mul
    (beta_contDiff.comp (contDiff_const.add hl))

theorem one_le_sq_div_sq {δ y : ℝ} (hδ : 0 < δ) (h : δ ≤ |y|) : 1 ≤ y ^ 2 / δ ^ 2 := by
  rw [one_le_div (by positivity), ← sq_abs y]
  exact pow_le_pow_left₀ hδ.le h 2

theorem expNegInvGlue_outer {δ y : ℝ} (hδ : 0 < δ) (h : δ ≤ |y|) :
    expNegInvGlue (1 - y ^ 2 / δ ^ 2) = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith [one_le_sq_div_sq hδ h])

theorem gam0_eq_zero {δ y : ℝ} (hδ : 0 < δ) (h : 4 * δ / 3 ≤ |y|) : gam0 δ y = 0 := by
  unfold gam0
  rw [expNegInvGlue_outer hδ (by linarith), mul_zero, add_zero]
  rcases le_abs'.mp h with hy | hy
  · have : 3 * y / δ ≤ -4 := by
      rw [div_le_iff₀ hδ]
      linarith
    rw [beta_eq_zero (v := 4 + 3 * y / δ) (by linarith), mul_zero, mul_zero]
  · have : 4 ≤ 3 * y / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    rw [beta_eq_zero (v := 4 - 3 * y / δ) (by linarith), zero_mul, mul_zero]

theorem sig0_eq_zero {δ y : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ |y|) : sig0 δ y = 0 := by
  unfold sig0
  rcases le_abs'.mp h with hy | hy
  · have : 3 * y / (2 * δ) ≤ -3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [beta_eq_zero (v := 3 + 3 * y / (2 * δ)) (by linarith), mul_zero]
  · have : 3 ≤ 3 * y / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [beta_eq_zero (v := 3 - 3 * y / (2 * δ)) (by linarith), zero_mul]

theorem gam_contDiff {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) : ContDiff ℝ ∞ (gam δ) :=
  per_contDiff (gam0_contDiff δ) (c := 4 * δ / 3) (by linarith) (fun _ h => gam0_eq_zero hδ h)

theorem s2_contDiff {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) : ContDiff ℝ ∞ (s2 δ) :=
  contDiff_const.sub
    (per_contDiff (sig0_contDiff δ) (c := 2 * δ) (by linarith) (fun _ h => sig0_eq_zero hδ h))

theorem gam_periodic (δ : ℝ) : Function.Periodic (gam δ) 1 := per_periodic _

theorem s2_periodic (δ : ℝ) : Function.Periodic (s2 δ) 1 := by
  intro y
  unfold s2
  rw [per_periodic]

/-- For `|y| < δ`, `γ(y) = 1 - φ(y)`. -/
theorem gam_inner {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (hy : |y| < δ) :
    gam δ y = 1 - phiAmp δ y := by
  have hy' := abs_lt.mp hy
  unfold gam
  rw [per_eq_self (by linarith)]
  unfold gam0 phiAmp
  have h1 : 1 ≤ 4 - 3 * y / δ := by
    have : 3 * y / δ ≤ 3 := by
      rw [div_le_iff₀ hδ]
      linarith
    linarith
  have h2 : 1 ≤ 4 + 3 * y / δ := by
    have : -3 ≤ 3 * y / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    linarith
  rw [beta_eq_one h1, beta_eq_one h2]
  have hsq : y ^ 2 < δ ^ 2 := by
    rw [← sq_abs y]
    exact pow_lt_pow_left₀ hy (abs_nonneg y) (by norm_num)
  have hpos : 0 < 1 - y ^ 2 / δ ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hsq
  have hglue : expNegInvGlue (1 - y ^ 2 / δ ^ 2) = exp (-(1 - y ^ 2 / δ ^ 2)⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hpos]
  rw [hglue, mul_assoc, ← exp_add]
  have hne : δ ^ 2 - y ^ 2 ≠ 0 := by linarith
  have hδ2 : δ ^ 2 ≠ 0 := by positivity
  have : 1 + -(1 - y ^ 2 / δ ^ 2)⁻¹ = -(y ^ 2) / (δ ^ 2 - y ^ 2) := by
    field_simp
    ring
  rw [this]
  ring

/-- For `δ ≤ |y| ≤ 4δ/3`, `γ(y) = (1 - ε₁)(1 - s₁(|y|))`, `s₁(v) = β((v - δ)/(δ/3))`. -/
theorem gam_mid {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (h1 : δ ≤ |y|) (h2 : |y| ≤ 4 * δ / 3) :
    gam δ y = (1 - eps1) * (1 - beta ((|y| - δ) / (δ / 3))) := by
  have hy' := abs_le.mp h2
  unfold gam
  rw [per_eq_self (by rw [abs_lt]; constructor <;> linarith)]
  unfold gam0
  rw [expNegInvGlue_outer hδ h1, mul_zero, add_zero]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h1 ⊢
    have hb : 1 ≤ 4 + 3 * y / δ := by
      have : 0 ≤ 3 * y / δ := by positivity
      linarith
    rw [beta_eq_one hb, mul_one, show 4 - 3 * y / δ = 1 - (3 * y / δ - 3) by ring, beta_symm,
      show (y - δ) / (δ / 3) = 3 * y / δ - 3 by field_simp]
  · rw [abs_of_nonpos hy] at h1 ⊢
    have hb : 1 ≤ 4 - 3 * y / δ := by
      have : 3 * y / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      linarith
    rw [beta_eq_one hb, one_mul, show 4 + 3 * y / δ = 1 - (-(3 * y / δ) - 3) by ring, beta_symm,
      show (-y - δ) / (δ / 3) = -(3 * y / δ) - 3 by field_simp]

/-- For `4δ/3 ≤ |y| ≤ 1/2`, `γ(y) = 0`. -/
theorem gam_outer {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (h1 : 4 * δ / 3 ≤ |y|)
    (h2 : |y| ≤ 1 / 2) : gam δ y = 0 :=
  per_eq_zero (fun _ h => gam0_eq_zero hδ h) (le_abs_sub_int (by linarith) h1 h2)

/-- For `|y| ≤ 4δ/3`, `s₂(|y|) = 0`. -/
theorem s2_inner {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (h : |y| ≤ 4 * δ / 3) :
    s2 δ y = 0 := by
  have hy' := abs_le.mp h
  unfold s2
  rw [per_eq_self (by rw [abs_lt]; constructor <;> linarith)]
  unfold sig0
  have h1 : 1 ≤ 3 - 3 * y / (2 * δ) := by
    have : 3 * y / (2 * δ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have h2 : 1 ≤ 3 + 3 * y / (2 * δ) := by
    have : -2 ≤ 3 * y / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  rw [beta_eq_one h1, beta_eq_one h2]
  ring

/-- For `4δ/3 ≤ |y| ≤ 2δ`, `s₂(|y|) = β((|y| - 4δ/3)/(2δ/3))`. -/
theorem s2_mid {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (h1 : 4 * δ / 3 ≤ |y|)
    (h2 : |y| ≤ 2 * δ) : s2 δ y = beta ((|y| - 4 * δ / 3) / (2 * δ / 3)) := by
  have hy' := abs_le.mp h2
  unfold s2
  rw [per_eq_self (by rw [abs_lt]; constructor <;> linarith)]
  unfold sig0
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h1 ⊢
    have hb : 1 ≤ 3 + 3 * y / (2 * δ) := by
      have : 0 ≤ 3 * y / (2 * δ) := by positivity
      linarith
    rw [beta_eq_one hb, mul_one,
      show 3 - 3 * y / (2 * δ) = 1 - (3 * y / (2 * δ) - 2) by ring, beta_symm,
      show (y - 4 * δ / 3) / (2 * δ / 3) = 3 * y / (2 * δ) - 2 by field_simp; ring]
    ring
  · rw [abs_of_nonpos hy] at h1 ⊢
    have hb : 1 ≤ 3 - 3 * y / (2 * δ) := by
      have : 3 * y / (2 * δ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    rw [beta_eq_one hb, one_mul,
      show 3 + 3 * y / (2 * δ) = 1 - (-(3 * y / (2 * δ)) - 2) by ring, beta_symm,
      show (-y - 4 * δ / 3) / (2 * δ / 3) = -(3 * y / (2 * δ)) - 2 by field_simp; ring]
    ring

/-- For `2δ ≤ |y| ≤ 1/2`, `s₂(|y|) = 1`. -/
theorem s2_outer {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (h1 : 2 * δ ≤ |y|)
    (h2 : |y| ≤ 1 / 2) : s2 δ y = 1 := by
  unfold s2
  rw [per_eq_zero (fun _ h => sig0_eq_zero hδ h) (le_abs_sub_int (by linarith) h1 h2)]
  ring

/-! ### The inflection homeomorphism `Φ` and the fiber maps -/

/-- `Φ(z) = z + sin(4πz)/(4π)`. -/
def Phi (z : ℝ) : ℝ := z + sin (4 * π * z) / (4 * π)

theorem Phi_contDiff : ContDiff ℝ ∞ Phi := by
  unfold Phi
  fun_prop

theorem Phi_add_one (z : ℝ) : Phi (z + 1) = Phi z + 1 := by
  unfold Phi
  rw [sin_four_pi_mul_add_one]
  ring

theorem Phi_quarter : Phi (1 / 4) = 1 / 4 := by
  unfold Phi
  rw [show 4 * π * (1 / 4) = π by ring, sin_pi]
  ring

theorem Phi_half : Phi (1 / 2) = 1 / 2 := by
  unfold Phi
  rw [show 4 * π * (1 / 2) = 2 * π by ring, sin_two_pi]
  ring

/-- `Φ'(z) = 1 + cos(4πz) = 2 cos²(2πz)`. -/
theorem hasDerivAt_Phi (z : ℝ) : HasDerivAt Phi (2 * cos (2 * π * z) ^ 2) z := by
  have h1 : HasDerivAt (fun x => sin (4 * π * x)) (cos (4 * π * z) * (4 * π * 1)) z :=
    ((hasDerivAt_id' z).const_mul (4 * π)).sin
  have h := (hasDerivAt_id' z).add (h1.div_const (4 * π))
  refine h.congr_deriv ?_
  rw [show 4 * π * z = 2 * (2 * π * z) by ring, cos_two_mul]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- The amplitude `A = 20` of the mixing fiber map. -/
def Aamp : ℝ := 20

/-- The mixing fiber map `g_mix(x) = Φ(1/2 + A sin(2πx))`. -/
def gMix (x : ℝ) : ℝ := Phi (1 / 2 + Aamp * sin (2 * π * x))

/-- Lift of the fiber family:
`g_y(x) = γ(y) F(x) + Φ(1/4 + s₂(y)(1/4 + A sin(2πx)))`. -/
def gLift (δ x y : ℝ) : ℝ :=
  gam δ y * Fprof x + Phi (1 / 4 + s2 δ y * (1 / 4 + Aamp * sin (2 * π * x)))

/-- Lift of the skew product `f(x, y) = (g_y(x), E(y))`. -/
def fLift (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (gLift δ p.1 p.2, ELift p.2)

/-- The lift of `f` is `C^∞`. -/
theorem fLift_contDiff {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) : ContDiff ℝ ∞ (fLift δ) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have hsin : ContDiff ℝ ∞ (fun p : ℝ × ℝ => sin (2 * π * p.1)) :=
    contDiff_sin.comp (contDiff_const.mul hx)
  have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => gLift δ p.1 p.2) := by
    unfold gLift
    exact (((gam_contDiff hδ hδ').comp hy).mul (Fprof_contDiff.comp hx)).add
      (Phi_contDiff.comp (contDiff_const.add (((s2_contDiff hδ hδ').comp hy).mul
        (contDiff_const.add (contDiff_const.mul hsin)))))
  exact hg.prodMk (ELift_contDiff.comp hy)

theorem gLift_add_one_left (δ x y : ℝ) : gLift δ (x + 1) y = gLift δ x y := by
  unfold gLift
  rw [Fprof_periodic, sin_two_pi_mul_add_one]

theorem gLift_add_one_right (δ x y : ℝ) : gLift δ x (y + 1) = gLift δ x y := by
  unfold gLift
  rw [gam_periodic, s2_periodic]

/-- Regime `|y| < δ`: `g_y(x) = 1/4 + (1 - φ(y)) F(x)`. -/
theorem gLift_inner {δ x y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (hy : |y| < δ) :
    gLift δ x y = 1 / 4 + (1 - phiAmp δ y) * Fprof x := by
  unfold gLift
  rw [gam_inner hδ hδ' hy, s2_inner hδ hδ' (by linarith), zero_mul, add_zero, Phi_quarter]
  ring

/-- Regime `δ ≤ |y| ≤ 4δ/3`: `g_y(x) = 1/4 + (1 - s₁(|y|))(1 - ε₁) F(x)`. -/
theorem gLift_mid {δ x y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (h1 : δ ≤ |y|)
    (h2 : |y| ≤ 4 * δ / 3) :
    gLift δ x y = 1 / 4 + (1 - beta ((|y| - δ) / (δ / 3))) * (1 - eps1) * Fprof x := by
  unfold gLift
  rw [gam_mid hδ hδ' h1 h2, s2_inner hδ hδ' h2, zero_mul, add_zero, Phi_quarter]
  ring

/-- Regime `4δ/3 ≤ |y| ≤ 2δ`: `g_y(x) = Φ(1/4 + s₂(|y|)(1/4 + A sin(2πx)))`. -/
theorem gLift_trans {δ x y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (h1 : 4 * δ / 3 ≤ |y|)
    (h2 : |y| ≤ 2 * δ) :
    gLift δ x y =
      Phi (1 / 4 + beta ((|y| - 4 * δ / 3) / (2 * δ / 3)) * (1 / 4 + Aamp * sin (2 * π * x))) := by
  unfold gLift
  rw [gam_outer hδ hδ' h1 (by linarith), s2_mid hδ hδ' h1 h2, zero_mul, zero_add]

/-- Regime `2δ ≤ |y| ≤ 1/2`: `g_y = g_mix`. -/
theorem gLift_mix {δ x y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (h1 : 2 * δ ≤ |y|)
    (h2 : |y| ≤ 1 / 2) : gLift δ x y = gMix x := by
  unfold gLift gMix
  rw [gam_outer hδ hδ' (by linarith) h2, s2_outer hδ hδ' h1 h2, zero_mul, zero_add]
  congr 1
  ring

/-- The zero fiber: `g_0(x) = 1/4 + F(x)`. -/
theorem gLift_zero {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (x : ℝ) :
    gLift δ x 0 = 1 / 4 + Fprof x := by
  rw [gLift_inner hδ hδ' (by simpa using hδ)]
  simp [phiAmp]

/-! ### The torus map -/

theorem circle_coe_add_int (x : ℝ) (n : ℤ) :
    ((x + n : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  have h : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨n, by simp⟩
  rw [AddCircle.coe_add, h, add_zero]

/-- The base map on the circle. -/
def ECirc : UnitAddCircle → UnitAddCircle :=
  Function.Periodic.lift (f := fun y => ((ELift y : ℝ) : UnitAddCircle)) (c := 1) (by
    intro y
    simp only
    rw [ELift_add_one]
    exact_mod_cast circle_coe_add_int (ELift y) 3)

/-- The fiber map over a lifted base point, on the circle. -/
def gCirc (δ y : ℝ) : UnitAddCircle → UnitAddCircle :=
  Function.Periodic.lift (f := fun x => ((gLift δ x y : ℝ) : UnitAddCircle)) (c := 1) (by
    intro x
    simp only
    rw [gLift_add_one_left])

theorem gCirc_add_one (δ y : ℝ) (q : UnitAddCircle) : gCirc δ (y + 1) q = gCirc δ y q := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    show ((gLift δ x (y + 1) : ℝ) : UnitAddCircle) = ((gLift δ x y : ℝ) : UnitAddCircle)
    rw [gLift_add_one_right]

/-- The skew product `f : 𝕋² → 𝕋²`. -/
def fTorus (δ : ℝ) (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (Function.Periodic.lift (f := fun y => gCirc δ y p.1) (c := 1)
    (fun y => gCirc_add_one δ y p.1) p.2, ECirc p.2)

/-- `f` is induced by its lift: `f(x mod 1, y mod 1) = fLift(x, y) mod 1`. -/
theorem fTorus_coe (δ x y : ℝ) :
    fTorus δ ((x : UnitAddCircle), (y : UnitAddCircle)) =
      (((fLift δ (x, y)).1 : UnitAddCircle), ((fLift δ (x, y)).2 : UnitAddCircle)) :=
  rfl

/-! ### Invariance of `[1/4, 3/4] × {0}` -/

/-- On `J`, `g_0(x) = 1/4 + P(x) ∈ J`. -/
theorem gLift_zero_mem {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8)
    (hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) : gLift δ x 0 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  rw [gLift_zero hδ hδ', Fprof_eq_Pm hx.1 hx.2]
  have := Pm_mem hx
  constructor <;> linarith [this.1, this.2]

/-- `g_0` maps `J` onto `J`. -/
theorem gLift_zero_surj {δ x' : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8)
    (hx' : x' ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ x ∈ Icc (1 / 4 : ℝ) (3 / 4), gLift δ x 0 = x' := by
  set φ := arccos (4 * x' - 2)
  have hc : cos φ = 4 * x' - 2 := cos_arccos (by linarith [hx'.1]) (by linarith [hx'.2])
  set x := 1 / 2 + cos ((π - φ) / 80000) / 4
  have hcb := neg_one_le_cos ((π - φ) / 80000)
  have hcb' := cos_le_one ((π - φ) / 80000)
  have hxd : x = 1 / 2 + cos ((π - φ) / 80000) / 4 := rfl
  have hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith, by linarith⟩
  refine ⟨x, hx, ?_⟩
  rw [gLift_zero hδ hδ', Fprof_eq_Pm hx.1 hx.2]
  unfold Pm
  rw [show 4 * x - 2 = cos ((π - φ) / 80000) by ring, TM_cos,
    show (80000 : ℝ) * ((π - φ) / 80000) = π - φ by ring, cos_pi_sub, hc]
  ring

/-- The segment `[1/4, 3/4] × {0}` in `𝕋²`. -/
def Jseg : Set (UnitAddCircle × UnitAddCircle) :=
  (fun x : ℝ => ((x : UnitAddCircle), ((0 : ℝ) : UnitAddCircle))) '' Icc (1 / 4) (3 / 4)

/-- `f([1/4, 3/4] × {0}) = [1/4, 3/4] × {0}`. -/
theorem fTorus_image_Jseg {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) :
    fTorus δ '' Jseg = Jseg := by
  ext p
  constructor
  · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨gLift δ x 0, gLift_zero_mem hδ hδ' hx, ?_⟩
    rw [fTorus_coe]
    simp [fLift, ELift_zero]
  · rintro ⟨x', hx', rfl⟩
    obtain ⟨x, hx, hgx⟩ := gLift_zero_surj hδ hδ' hx'
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rw [fTorus_coe]
    simp [fLift, ELift_zero, hgx]

/-- The segment is a proper subset of the torus. -/
theorem Jseg_ne_univ : Jseg ≠ univ := by
  intro h
  have hmem : (((0 : ℝ) : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) ∈ Jseg := by
    rw [h]
    exact mem_univ _
  obtain ⟨x, _, hx⟩ := hmem
  have h2 : ((1 / 2 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := (congrArg Prod.snd hx).symm
  rw [AddCircle.coe_zero, AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨n, hn⟩ := h2
  simp only [zsmul_eq_mul, mul_one] at hn
  have h1 : (0 : ℝ) < n := by rw [hn]; norm_num
  have h3 : (n : ℝ) < 1 := by rw [hn]; norm_num
  have h1' : (0 : ℤ) < n := by exact_mod_cast h1
  have h3' : n < (1 : ℤ) := by exact_mod_cast h3
  omega

/-! ### Conjugacy of `g_0|_J` to the full `M`-branch tent map -/

/-- `Θ(θ) = 1/2 + cos(θ)/4`, a homeomorphism `[0, π] → J`. -/
def Theta (θ : ℝ) : ℝ := 1 / 2 + cos θ / 4

/-- The tent map `T̂(θ) = arccos(-cos(Mθ))` on `[0, π]`. -/
def tent (θ : ℝ) : ℝ := arccos (-cos (80000 * θ))

theorem Theta_mem (θ : ℝ) : Theta θ ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have := neg_one_le_cos θ
  have := cos_le_one θ
  unfold Theta
  constructor <;> linarith

/-- `g_0 ∘ Θ = Θ ∘ T̂`. -/
theorem gLift_zero_Theta {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) (θ : ℝ) :
    gLift δ (Theta θ) 0 = Theta (tent θ) := by
  have hm := Theta_mem θ
  rw [gLift_zero hδ hδ', Fprof_eq_Pm hm.1 hm.2]
  unfold Pm Theta tent
  rw [cos_arccos (by linarith [cos_le_one (80000 * θ)]) (by linarith [neg_one_le_cos (80000 * θ)]),
    show 4 * (1 / 2 + cos θ / 4) - 2 = cos θ by ring, TM_cos]
  ring

theorem Theta_injOn : InjOn Theta (Icc 0 π) := by
  intro a ha b hb hab
  unfold Theta at hab
  exact injOn_cos ha hb (by linarith)

theorem tent_mem (θ : ℝ) : tent θ ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩

/-- On each lap, `T̂(θ) = |Mθ - (2i + 1)π|`. -/
theorem tent_lap (θ : ℝ) (i : ℤ) (h : |80000 * θ - (2 * i + 1) * π| ≤ π) :
    tent θ = |80000 * θ - (2 * i + 1) * π| := by
  unfold tent
  have hc : -cos (80000 * θ) = cos (80000 * θ - (2 * i + 1) * π) := by
    rw [show 80000 * θ - (2 * i + 1) * π = (80000 * θ - π) - i * (2 * π) by ring,
      cos_sub_int_mul_two_pi, cos_sub_pi]
  rw [hc, ← cos_abs, arccos_cos (abs_nonneg _) h]

/-- Decreasing laps: `T̂(θ) = (2i + 1)π - Mθ` on `[2iπ/M, (2i + 1)π/M]`. -/
theorem tent_lap_even (i : ℤ) {θ : ℝ} (h1 : 2 * i * π ≤ 80000 * θ)
    (h2 : 80000 * θ ≤ (2 * i + 1) * π) : tent θ = (2 * i + 1) * π - 80000 * θ := by
  rw [tent_lap θ i (by rw [abs_le]; constructor <;> nlinarith [pi_pos]),
    abs_of_nonpos (by linarith)]
  ring

/-- Increasing laps: `T̂(θ) = Mθ - (2i + 1)π` on `[(2i + 1)π/M, (2i + 2)π/M]`. -/
theorem tent_lap_odd (i : ℤ) {θ : ℝ} (h1 : (2 * i + 1) * π ≤ 80000 * θ)
    (h2 : 80000 * θ ≤ (2 * i + 2) * π) : tent θ = 80000 * θ - (2 * i + 1) * π := by
  rw [tent_lap θ i (by rw [abs_le]; constructor <;> nlinarith [pi_pos]),
    abs_of_nonneg (by linarith)]


/-! ### Topological exactness of the base map `E` -/

/-- `G(y) = E(y) - y`, nondecreasing with `G' = (16/3) sin⁴(πy)`. -/
def Gex (y : ℝ) : ℝ := ELift y - y

theorem hasDerivAt_Gex (y : ℝ) : HasDerivAt Gex (16 / 3 * sin (π * y) ^ 4) y :=
  ((hasDerivAt_ELift y).sub (hasDerivAt_id' y)).congr_deriv (by ring)

theorem Gex_continuous : Continuous Gex := ELift_continuous.sub continuous_id

/-- `E` expands every nondegenerate interval strictly: `b - a < E(b) - E(a)`. -/
theorem ELift_sub_lt {a b : ℝ} (hab : a < b) : b - a < ELift b - ELift a := by
  have hmono : Monotone Gex :=
    monotone_of_deriv_nonneg (fun y => (hasDerivAt_Gex y).differentiableAt)
      (fun y => by rw [(hasDerivAt_Gex y).deriv]; positivity)
  by_contra hcon
  rw [not_lt] at hcon
  have hle : Gex b ≤ Gex a := by unfold Gex; linarith
  have hconst : ∀ y ∈ Icc a b, Gex y = Gex a := fun y hy =>
    le_antisymm (le_trans (hmono hy.2) hle) (hmono hy.1)
  obtain ⟨r, hr, har, hrb⟩ := exists_irrational_btwn hab
  have hloc : Gex =ᶠ[𝓝 r] fun _ => Gex a := by
    filter_upwards [Ioo_mem_nhds har hrb] with y hy using hconst y ⟨hy.1.le, hy.2.le⟩
  have h0 : HasDerivAt Gex 0 r := (hasDerivAt_const r (Gex a)).congr_of_eventuallyEq hloc
  have h1 := (hasDerivAt_Gex r).unique h0
  have hs4 : sin (π * r) ^ 4 = 0 := by linarith
  exact sin_pi_mul_ne_zero (fun n hn => hr.ne_int n hn) (pow_eq_zero_iff (by norm_num) |>.mp hs4)

theorem Gex_strictMono : StrictMono Gex := fun a b hab => by
  have := ELift_sub_lt hab
  unfold Gex
  linarith

/-- Uniform expansion gap: for every `L > 0` there is `c > 0` with `G(a + L) - G(a) ≥ c`. -/
theorem exists_gap {L : ℝ} (hL : 0 < L) : ∃ c > 0, ∀ a, c ≤ Gex (a + L) - Gex a := by
  set k : ℝ → ℝ := fun a => Gex (a + L) - Gex a with hk_def
  have hk : Continuous k :=
    (Gex_continuous.comp (continuous_id.add continuous_const)).sub Gex_continuous
  have hper : Function.Periodic k 1 := by
    intro a
    simp only [hk_def, Gex]
    rw [show a + 1 + L = (a + L) + 1 by ring, ELift_add_one, ELift_add_one]
    ring
  obtain ⟨a0, -, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one' ℝ)) hk.continuousOn
  refine ⟨k a0, ?_, fun a => ?_⟩
  · simp only [hk_def]
    linarith [Gex_strictMono (show a0 < a0 + L by linarith)]
  · have hfr : k (a - (⌊a⌋ : ℤ) * 1) = k a := hper.sub_int_mul_eq ⌊a⌋
    rw [mul_one] at hfr
    have hmem : a - ⌊a⌋ ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Int.floor_le a], by linarith [Int.lt_floor_add_one a]⟩
    have h2 : k a0 ≤ k (a - ⌊a⌋) := hmin hmem
    rw [hfr] at h2
    exact h2

/-- Lengths of iterated images grow at least linearly. -/
theorem ELift_iterate_growth {a b : ℝ} (hab : a < b) :
    ∃ c > 0, ∀ n : ℕ, (b - a) + n * c ≤ ELift^[n] b - ELift^[n] a := by
  obtain ⟨c, hc, hgap⟩ := exists_gap (sub_pos.mpr hab)
  refine ⟨c, hc, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hnc : (0 : ℝ) ≤ n * c := by positivity
    have h1 : Gex (ELift^[n] a + (b - a)) ≤ Gex (ELift^[n] b) :=
      Gex_strictMono.monotone (by linarith)
    have h2 := hgap (ELift^[n] a)
    simp only [Gex] at h1 h2
    push_cast
    linarith

theorem exists_Icc_coe_eq (c : ℝ) (z : UnitAddCircle) :
    ∃ x ∈ Icc c (c + 1), (x : UnitAddCircle) = z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨x + ((-⌊x - c⌋ : ℤ) : ℝ), ⟨?_, ?_⟩, circle_coe_add_int x _⟩
    · push_cast
      linarith [Int.floor_le (x - c)]
    · push_cast
      linarith [Int.lt_floor_add_one (x - c)]

theorem ECirc_coe (y : ℝ) : ECirc (y : UnitAddCircle) = ((ELift y : ℝ) : UnitAddCircle) := rfl

theorem ECirc_iterate_coe (n : ℕ) (y : ℝ) :
    ECirc^[n] (y : UnitAddCircle) = ((ELift^[n] y : ℝ) : UnitAddCircle) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ECirc_coe, ih]

theorem circle_coe_continuous : Continuous (fun x : ℝ => (x : UnitAddCircle)) :=
  AddCircle.continuous_mk' 1

/-- `E` is topologically exact on `𝕋¹`. -/
theorem ECirc_exact {U : Set UnitAddCircle} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ECirc^[n] '' U = univ := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hpre : IsOpen ((fun x : ℝ => (x : UnitAddCircle)) ⁻¹' U) :=
    hU.preimage circle_coe_continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre y hz
  have hab : y < y + ε / 2 := by linarith
  obtain ⟨c, hc, hgrow⟩ := ELift_iterate_growth hab
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  refine ⟨N, fun n hn => eq_univ_of_forall fun w => ?_⟩
  have hNc : 1 < N * c := by rwa [div_lt_iff₀ hc] at hN
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 1 ≤ ELift^[n] (y + ε / 2) - ELift^[n] y := by
    have h1 := hgrow n
    have h2 : (N : ℝ) * c ≤ n * c := mul_le_mul_of_nonneg_right hnN hc.le
    linarith
  obtain ⟨t, ht, htw⟩ := exists_Icc_coe_eq (ELift^[n] y) w
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hab.le (ELift_continuous.iterate n).continuousOn
    ⟨ht.1, by linarith [ht.2]⟩
  refine ⟨(s : UnitAddCircle), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  · rw [ECirc_iterate_coe, hst, htw]

/-! ### The band `𝕋¹ × [1/4, 3/4]` -/

theorem gMix_continuous : Continuous gMix := by
  unfold gMix
  exact Phi_contDiff.continuous.comp (continuous_const.add
    (continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))))

theorem gMix_zero : gMix 0 = 1 / 2 := by
  unfold gMix
  rw [mul_zero, sin_zero, mul_zero, add_zero, Phi_half]

theorem gMix_quarter : gMix (1 / 4) = 41 / 2 := by
  unfold gMix Phi Aamp
  rw [show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two,
    show 4 * π * (1 / 2 + 20 * 1) = ((82 : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi]
  norm_num

/-- `g_mix` covers `[1/2, 41/2]` on `[0, 1/4]`; in particular it is onto `𝕋¹`. -/
theorem gMix_cover {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 2)) : ∃ x, gMix x = t := by
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    gMix_continuous.continuousOn (show t ∈ Icc (gMix 0) (gMix (1 / 4)) by
      rw [gMix_zero, gMix_quarter]
      exact ⟨ht.1, by linarith [ht.2]⟩)
  exact ⟨x, hx⟩

/-- On `𝕋¹ × [2δ, 1 - 2δ]` the skew product is the direct product `g_mix × E`. -/
theorem fLift_product {δ x y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8)
    (hy : y ∈ Icc (2 * δ) (1 - 2 * δ)) : fLift δ (x, y) = (gMix x, ELift y) := by
  simp only [fLift, Prod.mk.injEq, and_true]
  rcases le_total y (1 / 2) with h | h
  · exact gLift_mix hδ hδ' (by rw [abs_of_nonneg (by linarith [hy.1])]; exact hy.1)
      (by rw [abs_of_nonneg (by linarith [hy.1])]; exact h)
  · rw [show y = (y - 1) + 1 by ring, gLift_add_one_right]
    exact gLift_mix hδ hδ' (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])
      (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith)

/-- The band `𝕋¹ × [1/4, 3/4]`. -/
def Band : Set (UnitAddCircle × UnitAddCircle) :=
  {p | ∃ x y : ℝ, y ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ p = ((x : UnitAddCircle), (y : UnitAddCircle))}

/-- `f(𝕋¹ × [1/4, 3/4]) = 𝕋²`: the final step of the exactness argument. -/
theorem fTorus_image_Band {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) : fTorus δ '' Band = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨t2, ht2, ht2p⟩ := exists_Icc_coe_eq (ELift (1 / 4)) p.2
  obtain ⟨-, -, hlen⟩ := ELift_quarter_bounds
  obtain ⟨y, hy, hyt⟩ := intermediate_value_Icc (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num)
    ELift_continuous.continuousOn (show t2 ∈ Icc (ELift (1 / 4)) (ELift (3 / 4)) from
      ⟨ht2.1, by linarith [ht2.2]⟩)
  obtain ⟨t1, ht1, ht1p⟩ := exists_Icc_coe_eq (1 / 2) p.1
  obtain ⟨x, hx⟩ := gMix_cover (show t1 ∈ Icc (1 / 2 : ℝ) (3 / 2) by
    exact ⟨ht1.1, by linarith [ht1.2]⟩)
  refine ⟨((x : UnitAddCircle), (y : UnitAddCircle)), ⟨x, y, hy, rfl⟩, ?_⟩
  have hprod := fLift_product (x := x) hδ hδ'
    (show y ∈ Icc (2 * δ) (1 - 2 * δ) from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rw [fTorus_coe, hprod]
  simp only
  rw [hx, hyt, ht1p, ht2p]

/-- `f` is onto `𝕋²`. -/
theorem fTorus_surjective {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 8) :
    Function.Surjective (fTorus δ) := by
  intro p
  have : p ∈ fTorus δ '' Band := by rw [fTorus_image_Band hδ hδ']; exact mem_univ p
  obtain ⟨q, -, hq⟩ := this
  exact ⟨q, hq⟩

/-! ### The `M` laps of the tent map -/

/-- Each lap `[kπ/M, (k+1)π/M]`, `0 ≤ k < M`, is mapped bijectively onto `[0, π]`. -/
theorem tent_bijOn_lap (k : ℕ) :
    BijOn tent (Icc (k * π / 80000) ((k + 1) * π / 80000)) (Icc 0 π) := by
  have hπ := pi_pos
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · -- decreasing lap
    have hf : ∀ θ ∈ Icc ((2 * i : ℕ) * π / 80000) (((2 * i : ℕ) + 1) * π / 80000),
        tent θ = (2 * (i : ℤ) + 1) * π - 80000 * θ := by
      intro θ hθ
      refine tent_lap_even i ?_ ?_
      · have := hθ.1
        push_cast at this ⊢
        linarith
      · have := hθ.2
        push_cast at this ⊢
        linarith
    refine ⟨fun θ _ => tent_mem θ, fun θ₁ h₁ θ₂ h₂ he => ?_, fun φ hφ => ?_⟩
    · rw [hf θ₁ h₁, hf θ₂ h₂] at he
      linarith
    · refine ⟨((2 * i + 1) * π - φ) / 80000, ⟨?_, ?_⟩, ?_⟩
      · push_cast
        linarith [hφ.2]
      · push_cast
        linarith [hφ.1]
      · rw [hf _ ⟨by push_cast; linarith [hφ.2], by push_cast; linarith [hφ.1]⟩]
        push_cast
        ring
  · -- increasing lap
    have hf : ∀ θ ∈ Icc ((2 * i + 1 : ℕ) * π / 80000) (((2 * i + 1 : ℕ) + 1) * π / 80000),
        tent θ = 80000 * θ - (2 * (i : ℤ) + 1) * π := by
      intro θ hθ
      refine tent_lap_odd i ?_ ?_
      · have := hθ.1
        push_cast at this ⊢
        linarith
      · have := hθ.2
        push_cast at this ⊢
        linarith
    refine ⟨fun θ _ => tent_mem θ, fun θ₁ h₁ θ₂ h₂ he => ?_, fun φ hφ => ?_⟩
    · rw [hf θ₁ h₁, hf θ₂ h₂] at he
      linarith
    · refine ⟨(φ + (2 * i + 1) * π) / 80000, ⟨?_, ?_⟩, ?_⟩
      · push_cast
        linarith [hφ.1]
      · push_cast
        linarith [hφ.2]
      · rw [hf _ ⟨by push_cast; linarith [hφ.1], by push_cast; linarith [hφ.2]⟩]
        push_cast
        ring

/-! ### Analytic inequalities used in the entropy estimate -/

/-- Inequality (1): `φ(y) ≥ ε₁ y²/δ²` for `|y| < δ`. -/
theorem phiAmp_ge {δ y : ℝ} (hδ : 0 < δ) (hy : |y| < δ) :
    eps1 * (y ^ 2 / δ ^ 2) ≤ phiAmp δ y := by
  have hsq : y ^ 2 < δ ^ 2 := by
    rw [← sq_abs y]
    exact pow_lt_pow_left₀ hy (abs_nonneg y) (by norm_num)
  set d := δ ^ 2 - y ^ 2 with hd
  have hdpos : 0 < d := by linarith
  have h1 : 1 + y ^ 2 / d ≤ exp (y ^ 2 / d) := by linarith [add_one_le_exp (y ^ 2 / d)]
  have hpos : 0 < 1 + y ^ 2 / d := by positivity
  have h2 : exp (-(y ^ 2) / d) ≤ (1 + y ^ 2 / d)⁻¹ := by
    rw [neg_div, exp_neg]
    exact inv_anti₀ hpos h1
  have h3 : (1 + y ^ 2 / d)⁻¹ = 1 - y ^ 2 / δ ^ 2 := by
    have hδ2 : δ ^ 2 ≠ 0 := by positivity
    field_simp
    rw [hd]
    ring
  have heps : 0 < eps1 := by unfold eps1; norm_num
  unfold phiAmp
  rw [← hd]
  nlinarith

/-- The arcsine-metric identity of Lemma 5: with `u = -1 + γ(1 - cos 2w)`,
`1 - u² = 4γ sin²w (1 - γ + γ cos²w)`. -/
theorem arcsine_identity (γ w : ℝ) :
    1 - (-1 + γ * (1 - cos (2 * w))) ^ 2 =
      4 * γ * sin w ^ 2 * (1 - γ + γ * cos w ^ 2) := by
  rw [cos_two_mul]
  have := sin_sq_add_cos_sq w
  have hs : sin w ^ 2 = 1 - cos w ^ 2 := by linarith
  rw [hs]
  ring

/-- The arcsine-metric contraction of Lemma 5: `γc²/(γc² + 1 - γ) ≤ γ` in polynomial form. -/
theorem arcsine_ratio_le {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc : c ^ 2 ≤ 1) :
    γ * c ^ 2 ≤ γ * (γ * c ^ 2 + (1 - γ)) := by
  have : 0 ≤ γ * ((1 - γ) * (1 - c ^ 2)) := mul_nonneg hγ0 (mul_nonneg (by linarith) (by linarith))
  nlinarith

/-- `(1 - cos u)² ≤ 2(u - sin u)` for `u ≥ 0`, used for `C_Φ ≤ √(2π)`. -/
theorem one_sub_cos_sq_le {u : ℝ} (hu : 0 ≤ u) : (1 - cos u) ^ 2 ≤ 2 * (u - sin u) := by
  have hd : ∀ x, HasDerivAt (fun x => 2 * (x - sin x) - (1 - cos x) ^ 2)
      (2 * (1 - cos x) * (1 - sin x)) x := by
    intro x
    have h1 := ((hasDerivAt_id' x).sub (hasDerivAt_sin x)).const_mul 2
    have h2 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_cos x)).pow 2
    refine (h1.sub h2).congr_deriv ?_
    simp
    ring
  have hmono : Monotone (fun x => 2 * (x - sin x) - (1 - cos x) ^ 2) :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) (fun x => by
      rw [(hd x).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [cos_le_one x]))
        (by linarith [sin_le_one x]))
  have := hmono hu
  simp only [sin_zero, cos_zero, sub_self] at this
  linarith

/-- The parabolic constant: `λ = 4A₀δ⁴ < 10⁻⁴` for `0 ≤ δ ≤ 0.021`. -/
theorem lambda_small {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 0.021) : 4 * A0 * δ ^ 4 < 1 / 10000 := by
  have hπ4 : π ^ 4 < 3.15 ^ 4 := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by norm_num)
  have hA : A0 < 16 * 3.15 ^ 4 / 15 := by unfold A0; linarith
  have hA0 : 0 ≤ A0 := by unfold A0; positivity
  have hδ4 : δ ^ 4 ≤ 0.021 ^ 4 := pow_le_pow_left₀ h0 h1 4
  calc 4 * A0 * δ ^ 4 ≤ 4 * A0 * 0.021 ^ 4 := by gcongr
    _ ≤ 4 * (16 * 3.15 ^ 4 / 15) * 0.021 ^ 4 := by gcongr
    _ < 1 / 10000 := by norm_num

/-- Regime `1 ≤ r ≤ 1000` of Lemma 6: `1 - ε₁/√(1 + λr) < 1/16` when `λ < 10⁻⁴`. -/
theorem regime_one_factor {lam r : ℝ} (hl0 : 0 ≤ lam) (hl : lam < 1 / 10000) (hr0 : 0 ≤ r)
    (hr : r ≤ 1000) : 1 - eps1 / sqrt (1 + lam * r) < 1 / 16 := by
  have hlr : lam * r ≤ 1 / 10 := by nlinarith
  have hs : sqrt (1 + lam * r) ≤ 21 / 20 := by
    rw [sqrt_le_left (by norm_num)]
    nlinarith
  have hpos : 0 < sqrt (1 + lam * r) := sqrt_pos.mpr (by nlinarith)
  have : eps1 / (21 / 20) ≤ eps1 / sqrt (1 + lam * r) :=
    div_le_div_of_nonneg_left (by unfold eps1; norm_num) hpos hs
  have h2 : (15 : ℝ) / 16 < eps1 / (21 / 20) := by unfold eps1; norm_num
  linarith

/-- Numerical assembly of Lemma 6(2): `(4/14)(1 + 0.34) + 8/(M - 1) < 0.39`. -/
theorem gibbs_constant : (4 : ℝ) / 14 * (1 + 34 / 100) + 8 / (80000 - 1) < 39 / 100 := by
  norm_num


/-! ### Periodicity of the lift -/

/-- `fLift(x + 1, y) = fLift(x, y)`. -/
theorem fLift_add_one_left (δ x y : ℝ) : fLift δ (x + 1, y) = fLift δ (x, y) := by
  simp only [fLift, gLift_add_one_left]

/-- `fLift(x, y + 1) = fLift(x, y) + (0, 3)`. -/
theorem fLift_add_one_right (δ x y : ℝ) :
    fLift δ (x, y + 1) = ((fLift δ (x, y)).1, (fLift δ (x, y)).2 + 3) := by
  simp only [fLift, gLift_add_one_right, ELift_add_one]

/-- The zero circle `𝕋¹ × {0}` is forward invariant. -/
theorem fTorus_zero_circle (δ x : ℝ) :
    (fTorus δ ((x : UnitAddCircle), ((0 : ℝ) : UnitAddCircle))).2 = ((0 : ℝ) : UnitAddCircle) := by
  rw [fTorus_coe]
  simp [fLift, ELift_zero]

end GarciaRamosTorusUniqueMME
