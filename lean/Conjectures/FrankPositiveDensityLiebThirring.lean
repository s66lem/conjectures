import Mathlib

/-!
# Positive-density Lieb–Thirring inequalities: semiclassical constants and the 1D threshold

R. L. Frank, *The Lieb–Thirring inequalities: recent results and open problems* (arXiv:2007.09326),
asks (A) whether the optimal constants `L'_{γ,d}` in the positive-density Lieb–Thirring inequality
of Frank–Lewin–Lieb–Seiringer are semiclassical for `γ ≥ 3/2`, and (B) whether in `d = 1` the
inequality holds without the logarithmic correction for `γ > 1`.

This file formalizes the exact, operator-free part of the argument:

* `betaR`, `integral_beta`, `integral_scaled_beta`, `integral_posPart_beta`: real Beta integrals.
* `Lcl`: the semiclassical constant `Γ(γ+1) / ((4π)^{d/2} Γ(γ+1+d/2))`; `Lcl_three_halves_one`,
  `dim_step_constant`, `lift_constant`.
* `phase_space_one_dim`, `linear_coeff_one_dim`: the 1D phase-space integrals defining `Lcl` and
  the linear term `γ Tr((-Δ-μ)_-^{γ-1} V)`.
* `psi`, `liftDensity`, `lift_density_identity`: the pointwise Beta-function lifting identity, and
  `positive_density_lifting` / `aizenman_lieb_lifting`: the positive-density Aizenman–Lieb lifting
  for step potentials, with the trace representation of the operator functional as a hypothesis.
* `semiclassical_induction`: the induction scheme over `d` used for Question A.
* `chi`, `chiZero`, `chi_two_div_chiZero`: the exact Lindhard ratio
  `χ_{γ,1}(2√μ) / χ_{γ,1}(0) = 1 / (2(γ-1))`, so `γ = 3/2` is the semiclassicality threshold in 1D.
* `flls_weight`, `flls_beta_ratio`, the pointwise inequalities of the convex splitting, and
  `log_free_assembly`: assembly of the explicit log-free constant `C_γ` for `1 < γ < 3/2`.

The operator-theoretic inputs (trace-class statements, the Buslaev–Faddeev and Kreĭn trace formulas,
the Laptev–Weidl matrix inequality, the FLLS bound at `γ = 1`, and the Prüfer spectral-shift bound)
are not formalized; they enter only as hypotheses of the abstract assembly theorems.
-/

open MeasureTheory Set
open scoped Real

noncomputable section

namespace FrankPositiveDensityLiebThirring

/-! ## Real Beta integrals -/

/-- The real Beta function `B(x, y) = Γ(x) Γ(y) / Γ(x + y)`. -/
def betaR (x y : ℝ) : ℝ := Real.Gamma x * Real.Gamma y / Real.Gamma (x + y)

theorem betaR_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < betaR x y :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos hy))
    (Real.Gamma_pos_of_pos (add_pos hx hy))

/-- `(x + y) B(x + 1, y) = x B(x, y)`. -/
theorem betaR_succ_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x + y) * betaR (x + 1) y = x * betaR x y := by
  have h3 := (Real.Gamma_pos_of_pos (add_pos hx hy)).ne'
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  unfold betaR
  rw [Real.Gamma_add_one hx.ne', show x + 1 + y = (x + y) + 1 by ring, Real.Gamma_add_one hxy]
  field_simp

/-- `B(x, x + 1) = B(x, x) / 2`. -/
theorem betaR_self_succ {x : ℝ} (hx : 0 < x) : betaR x (x + 1) = betaR x x / 2 := by
  have h2 : x + x ≠ 0 := by positivity
  have h3 := (Real.Gamma_pos_of_pos (add_pos hx hx)).ne'
  unfold betaR
  rw [Real.Gamma_add_one hx.ne', show x + (x + 1) = (x + x) + 1 by ring, Real.Gamma_add_one h2]
  field_simp
  ring

/-- Legendre duplication in Beta form: `B(a, a) = Γ(a) 2^{1-2a} √π / Γ(a + 1/2)`. -/
theorem betaR_self_dup {a : ℝ} (ha : 0 < a) :
    betaR a a = Real.Gamma a * (2 : ℝ) ^ (1 - 2 * a) * √π / Real.Gamma (a + 1 / 2) := by
  have hdup := Real.Gamma_mul_Gamma_add_half a
  have hZ := (Real.Gamma_pos_of_pos (show 0 < 2 * a by linarith)).ne'
  have hW := (Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 by linarith)).ne'
  unfold betaR
  rw [show a + a = 2 * a by ring, div_eq_div_iff hZ hW]
  linear_combination Real.Gamma a * hdup

/-- The real Beta integral `∫₀¹ s^{x-1} (1-s)^{y-1} ds = B(x, y)`. -/
theorem integral_beta {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ s in (0 : ℝ)..1, s ^ (x - 1) * (1 - s) ^ (y - 1) = betaR x y := by
  have hc := Complex.betaIntegral_eq_Gamma_mul_div (x : ℂ) (y : ℂ) (by simpa using hx)
    (by simpa using hy)
  unfold Complex.betaIntegral at hc
  have key : (∫ s in (0 : ℝ)..1, ((s ^ (x - 1) * (1 - s) ^ (y - 1) : ℝ) : ℂ)) =
      ∫ s in (0 : ℝ)..1, (s : ℂ) ^ ((x : ℂ) - 1) * (1 - (s : ℂ)) ^ ((y : ℂ) - 1) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
    show ((s ^ (x - 1) * (1 - s) ^ (y - 1) : ℝ) : ℂ) =
      (s : ℂ) ^ ((x : ℂ) - 1) * (1 - (s : ℂ)) ^ ((y : ℂ) - 1)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hs.1, Complex.ofReal_cpow h1]
    push_cast
    rfl
  apply Complex.ofReal_injective
  have hre : ((∫ s in (0 : ℝ)..1, s ^ (x - 1) * (1 - s) ^ (y - 1) : ℝ) : ℂ) =
      ∫ s in (0 : ℝ)..1, ((s ^ (x - 1) * (1 - s) ^ (y - 1) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal.symm
  rw [hre, key, hc]
  unfold betaR
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_add]

/-- Scaled Beta integral `∫_a^b (ν-a)^{x-1} (b-ν)^{y-1} dν = (b-a)^{x+y-1} B(x, y)`. -/
theorem integral_scaled_beta {a b x y : ℝ} (hab : a < b) (hx : 0 < x) (hy : 0 < y) :
    ∫ ν in a..b, (ν - a) ^ (x - 1) * (b - ν) ^ (y - 1) = (b - a) ^ (x + y - 1) * betaR x y := by
  have hc : 0 < b - a := sub_pos.2 hab
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun ν => (ν - a) ^ (x - 1) * (b - ν) ^ (y - 1)) hc.ne' a
  rw [show (b - a) * 0 + a = a by ring, show (b - a) * 1 + a = b by ring, smul_eq_mul] at h
  have hint : (∫ s in (0 : ℝ)..1, ((b - a) * s + a - a) ^ (x - 1) *
      (b - ((b - a) * s + a)) ^ (y - 1)) = (b - a) ^ (x + y - 2) * betaR x y := by
    rw [← integral_beta hx hy, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    show ((b - a) * s + a - a) ^ (x - 1) * (b - ((b - a) * s + a)) ^ (y - 1) =
      (b - a) ^ (x + y - 2) * (s ^ (x - 1) * (1 - s) ^ (y - 1))
    rw [show (b - a) * s + a - a = (b - a) * s by ring,
      show b - ((b - a) * s + a) = (b - a) * (1 - s) by ring, Real.mul_rpow hc.le hs.1,
      Real.mul_rpow hc.le h1, show x + y - 2 = (x - 1) + (y - 1) by ring, Real.rpow_add hc]
    ring
  rw [hint] at h
  have h2 : ∫ ν in a..b, (ν - a) ^ (x - 1) * (b - ν) ^ (y - 1) =
      (b - a) * ((b - a) ^ (x + y - 2) * betaR x y) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [h2, show x + y - 1 = 1 + (x + y - 2) by ring, Real.rpow_add hc, Real.rpow_one]
  ring

/-- The weight `(b-ν)^{y-1}` is integrable on `[c, b]` for `y > 0`. -/
theorem weight_integrable {b y : ℝ} (hy : 0 < y) (c : ℝ) :
    IntervalIntegrable (fun ν => (b - ν) ^ (y - 1)) volume c b := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - c)
    (show -1 < y - 1 by linarith)).comp_sub_left b
  simpa using h.symm

theorem weighted_integrable {b y c : ℝ} (hy : 0 < y) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun ν => (b - ν) ^ (y - 1) * g ν) volume c b :=
  (weight_integrable hy c).mul_continuousOn hg.continuousOn

/-- An integral over `[a, b]` of a function vanishing on `[a, c]` reduces to `[c, b]`. -/
theorem integral_split_vanish {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IntervalIntegrable f volume a b) (h0 : ∀ x ∈ Icc a c, f x = 0) :
    ∫ x in a..b, f x = ∫ x in c..b, f x := by
  have h1 : IntervalIntegrable f volume a c := hf.mono_set (by
    rw [uIcc_of_le hac, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc le_rfl hcb)
  have h2 : IntervalIntegrable f volume c b := hf.mono_set (by
    rw [uIcc_of_le hcb, uIcc_of_le (hac.trans hcb)]; exact Icc_subset_Icc hac le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h3 : ∫ x in a..c, f x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
      (fun x hx => h0 x (by rwa [uIcc_of_le hac] at hx))]
    simp
  rw [h3, zero_add]

/-- Beta integral with a positive part:
`∫_c^b (b-ν)^{y-1} (ν-a)_+^{x-1} dν = (b-a)^{x+y-1} B(x, y)` for `c ≤ a < b`, `x > 1`. -/
theorem integral_posPart_beta {a b c x y : ℝ} (hca : c ≤ a) (hab : a < b) (hx : 1 < x)
    (hy : 0 < y) :
    ∫ ν in c..b, (b - ν) ^ (y - 1) * (max (ν - a) 0) ^ (x - 1) =
      (b - a) ^ (x + y - 1) * betaR x y := by
  have hcont : Continuous fun ν : ℝ => (max (ν - a) 0) ^ (x - 1) :=
    ((continuous_id.sub continuous_const).max continuous_const).rpow_const
      fun _ => Or.inr (by linarith)
  rw [integral_split_vanish (f := fun ν => (b - ν) ^ (y - 1) * (max (ν - a) 0) ^ (x - 1))
    hca hab.le (weighted_integrable hy hcont) (fun ν hν => by
      show (b - ν) ^ (y - 1) * (max (ν - a) 0) ^ (x - 1) = 0
      rw [max_eq_right (show ν - a ≤ 0 by linarith [hν.2]),
        Real.zero_rpow (show (0 : ℝ) < x - 1 by linarith).ne', mul_zero])]
  rw [← integral_scaled_beta hab (by linarith) hy]
  refine intervalIntegral.integral_congr fun ν hν => ?_
  rw [uIcc_of_le hab.le] at hν
  show (b - ν) ^ (y - 1) * (max (ν - a) 0) ^ (x - 1) = (ν - a) ^ (x - 1) * (b - ν) ^ (y - 1)
  rw [max_eq_left (show (0 : ℝ) ≤ ν - a by linarith [hν.1]), mul_comm]

/-- `∫_{-1}^{1} (1-p²)_+^r dp = 2^{2r+1} B(r+1, r+1)`. -/
theorem integral_sym_beta {r : ℝ} (hr : -1 < r) :
    ∫ p in (-1 : ℝ)..1, (max (1 - p ^ 2) 0) ^ r = (2 : ℝ) ^ (2 * r + 1) * betaR (r + 1) (r + 1) := by
  have hb := integral_scaled_beta (a := -1) (b := 1) (x := r + 1) (y := r + 1) (by norm_num)
    (by linarith) (by linarith)
  rw [show r + 1 - 1 = r by ring, show (1 : ℝ) - -1 = 2 by norm_num,
    show r + 1 + (r + 1) - 1 = 2 * r + 1 by ring] at hb
  rw [← hb]
  refine intervalIntegral.integral_congr fun p hp => ?_
  rw [uIcc_of_le (by norm_num)] at hp
  show (max (1 - p ^ 2) 0) ^ r = (p - -1) ^ r * (1 - p) ^ r
  have h1 : 0 ≤ p - -1 := by linarith [hp.1]
  have h2 : 0 ≤ 1 - p := by linarith [hp.2]
  rw [max_eq_left (show (0 : ℝ) ≤ 1 - p ^ 2 by nlinarith [mul_nonneg h1 h2]),
    ← Real.mul_rpow h1 h2]
  congr 1
  ring

/-- A function vanishing off `[a, b]` has whole-line integral equal to its interval integral. -/
theorem integral_eq_interval_of_vanish {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x, x ∉ Icc a b → f x = 0) : ∫ x, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero h]

theorem integrable_of_vanish {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x, x ∉ Icc a b → f x = 0) : Integrable f := by
  have hs : Function.support f ⊆ Icc a b := fun x hx => by
    by_contra hn
    exact hx (h x hn)
  exact (integrableOn_iff_integrable_of_support_subset hs).1
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hf)

theorem one_lt_sq_of_not_mem {p : ℝ} (hp : p ∉ Icc (-1 : ℝ) 1) : 1 < p ^ 2 := by
  simp only [mem_Icc, not_and_or, not_le] at hp
  rcases hp with h | h <;> nlinarith

/-! ## Semiclassical constants -/

/-- The semiclassical constant `L^cl_{γ,d} = Γ(γ+1) / ((4π)^{d/2} Γ(γ+1+d/2))`. -/
def Lcl (γ d : ℝ) : ℝ := Real.Gamma (γ + 1) / ((4 * π) ^ (d / 2) * Real.Gamma (γ + 1 + d / 2))

theorem Lcl_pos {γ d : ℝ} (hγ : -1 < γ) (hd : 0 ≤ d) : 0 < Lcl γ d :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith)))

theorem four_pi_rpow_half : (4 * π) ^ ((1 : ℝ) / 2) = 2 * √π := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem gamma_five_halves : Real.Gamma (5 / 2) = 3 * √π / 4 := by
  rw [show (5 : ℝ) / 2 = 1 / 2 + 1 + 1 by norm_num, Real.Gamma_add_one (s := 1 / 2 + 1) (by norm_num),
    Real.Gamma_add_one (s := 1 / 2) (by norm_num), Real.Gamma_one_half_eq]
  ring

theorem gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (s := 2) (by norm_num), Real.Gamma_two]
  norm_num

/-- `L^cl_{3/2,1} = 3/16`, the sharp Laptev–Weidl constant. -/
theorem Lcl_three_halves_one : Lcl (3 / 2) 1 = 3 / 16 := by
  have hs : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  unfold Lcl
  rw [show (3 : ℝ) / 2 + 1 = 5 / 2 by norm_num, show (5 : ℝ) / 2 + 1 / 2 = 3 by norm_num,
    gamma_five_halves, four_pi_rpow_half, gamma_three]
  field_simp
  ring

/-- Dimensional lifting of constants: `L^cl_{3/2,1} L^cl_{2,e} = L^cl_{3/2,e+1}`. -/
theorem dim_step_constant {e : ℝ} (he : 0 ≤ e) : Lcl (3 / 2) 1 * Lcl 2 e = Lcl (3 / 2) (e + 1) := by
  have h4 : 0 < 4 * π := by positivity
  have g3 : Real.Gamma (2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have g4 : Real.Gamma (2 + 1 + e / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have p1 : (4 * π) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h4 _).ne'
  have p2 : (4 * π) ^ (e / 2) ≠ 0 := (Real.rpow_pos_of_pos h4 _).ne'
  unfold Lcl
  rw [show (3 : ℝ) / 2 + 1 + 1 / 2 = 2 + 1 by norm_num,
    show (3 : ℝ) / 2 + 1 + (e + 1) / 2 = 2 + 1 + e / 2 by ring,
    show (e + 1) / 2 = 1 / 2 + e / 2 by ring, Real.rpow_add h4]
  field_simp

/-- The constant identity of the dimensional induction: `(3/16) L^cl_{2,d-1} = L^cl_{3/2,d}`. -/
theorem three_sixteenths_mul_Lcl_two {d : ℝ} (hd : 1 ≤ d) :
    3 / 16 * Lcl 2 (d - 1) = Lcl (3 / 2) d := by
  rw [← Lcl_three_halves_one, dim_step_constant (by linarith), sub_add_cancel]

/-- Aizenman–Lieb constant identity:
`L^cl_{γ₀,d} B(γ₀+d/2+1, γ-γ₀) / B(γ₀+1, γ-γ₀) = L^cl_{γ,d}`. -/
theorem lift_constant {γ0 γ d : ℝ} (hγ0 : -1 < γ0) (hγ : γ0 < γ) (hd : 0 ≤ d) :
    Lcl γ0 d * (betaR (γ0 + d / 2 + 1) (γ - γ0) / betaR (γ0 + 1) (γ - γ0)) = Lcl γ d := by
  have g1 := (Real.Gamma_pos_of_pos (show 0 < γ0 + 1 by linarith)).ne'
  have g2 := (Real.Gamma_pos_of_pos (show 0 < γ0 + 1 + d / 2 by linarith)).ne'
  have g3 := (Real.Gamma_pos_of_pos (show 0 < γ - γ0 by linarith)).ne'
  have g4 := (Real.Gamma_pos_of_pos (show 0 < γ + 1 + d / 2 by linarith)).ne'
  have g5 := (Real.Gamma_pos_of_pos (show 0 < γ + 1 by linarith)).ne'
  have h3 : (4 * π) ^ (d / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  unfold Lcl betaR
  rw [show γ0 + d / 2 + 1 + (γ - γ0) = γ + 1 + d / 2 by ring,
    show γ0 + 1 + (γ - γ0) = γ + 1 by ring, show γ0 + d / 2 + 1 = γ0 + 1 + d / 2 by ring]
  generalize Real.Gamma (γ0 + 1) = A at g1 ⊢
  generalize Real.Gamma (γ0 + 1 + d / 2) = B at g2 ⊢
  generalize Real.Gamma (γ - γ0) = C at g3 ⊢
  generalize Real.Gamma (γ + 1 + d / 2) = D at g4 ⊢
  generalize Real.Gamma (γ + 1) = E at g5 ⊢
  generalize (4 * π) ^ (d / 2) = P at h3 ⊢
  field_simp

/-! ## One-dimensional phase-space integrals -/

theorem integral_scale_mu {r μ : ℝ} (hμ : 0 < μ) :
    ∫ p, (max (μ - p ^ 2) 0) ^ r = μ ^ (r + 1 / 2) * ∫ q, (max (1 - q ^ 2) 0) ^ r := by
  have hs : 0 < √μ := Real.sqrt_pos.2 hμ
  have h := Measure.integral_comp_mul_left (fun p => (max (μ - p ^ 2) 0) ^ r) (√μ)
  have e : ∀ x : ℝ, (max (μ - (√μ * x) ^ 2) 0) ^ r = μ ^ r * (max (1 - x ^ 2) 0) ^ r := by
    intro x
    rw [mul_pow, Real.sq_sqrt hμ.le, show μ - μ * x ^ 2 = μ * (1 - x ^ 2) by ring,
      show max (μ * (1 - x ^ 2)) 0 = μ * max (1 - x ^ 2) 0 by
        rw [mul_max_of_nonneg _ _ hμ.le, mul_zero],
      Real.mul_rpow hμ.le (le_max_right _ _)]
  have hc : ∫ x, μ ^ r * (max (1 - x ^ 2) 0) ^ r = ∫ x, (max (μ - (√μ * x) ^ 2) 0) ^ r :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => (e x).symm)
  have h2 : ∫ y, (max (μ - y ^ 2) 0) ^ r = √μ * ∫ x, μ ^ r * (max (1 - x ^ 2) 0) ^ r := by
    rw [hc, h, smul_eq_mul, abs_of_pos (inv_pos.2 hs), ← mul_assoc, mul_inv_cancel₀ hs.ne',
      one_mul]
  rw [h2, integral_const_mul, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hμ,
    show (1 : ℝ) / 2 + r = r + 1 / 2 by ring]

theorem vanish_rpow {r : ℝ} (hr : 0 < r) (p : ℝ) (hp : p ∉ Icc (-1 : ℝ) 1) :
    (max (1 - p ^ 2) 0) ^ r = 0 := by
  rw [max_eq_right (show 1 - p ^ 2 ≤ 0 by linarith [one_lt_sq_of_not_mem hp]),
    Real.zero_rpow hr.ne']

/-- The phase-space integral defining `L^cl_{γ,1}`:
`(2π)⁻¹ ∫_ℝ (p² - 1)_-^γ dp = L^cl_{γ,1}`. -/
theorem phase_space_one_dim {γ : ℝ} (hγ : 0 < γ) :
    (∫ p, (max (1 - p ^ 2) 0) ^ γ) / (2 * π) = Lcl γ 1 := by
  have g2 := (Real.Gamma_pos_of_pos (show 0 < γ + 1 + 1 / 2 by linarith)).ne'
  have hP : (2 : ℝ) ^ (2 * γ + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2 : (2 : ℝ) ^ (1 - 2 * (γ + 1)) = 1 / (2 : ℝ) ^ (2 * γ + 1) := by
    rw [eq_div_iff hP, ← Real.rpow_add two_pos, show 1 - 2 * (γ + 1) + (2 * γ + 1) = 0 by ring,
      Real.rpow_zero]
  rw [integral_eq_interval_of_vanish (by norm_num) (vanish_rpow hγ),
    integral_sym_beta (r := γ) (by linarith), betaR_self_dup (a := γ + 1) (by linarith), h2]
  unfold Lcl
  rw [four_pi_rpow_half]
  have hpi : π = √π * √π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have hs : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  generalize √π = s at hpi hs ⊢
  rw [hpi]
  field_simp

/-- The linear term: `γ (2π)⁻¹ ∫_ℝ (p² - μ)_-^{γ-1} dp = L^cl_{γ,1} (γ + 1/2) μ^{γ-1/2}`. -/
theorem linear_coeff_one_dim {γ μ : ℝ} (hγ : 1 < γ) (hμ : 0 < μ) :
    γ * ((∫ p, (max (μ - p ^ 2) 0) ^ (γ - 1)) / (2 * π)) =
      Lcl γ 1 * (γ + 1 / 2) * μ ^ (γ - 1 / 2) := by
  have g2 := (Real.Gamma_pos_of_pos (show 0 < γ + 1 / 2 by linarith)).ne'
  have hg2 : γ + 1 / 2 ≠ 0 := (show (0 : ℝ) < γ + 1 / 2 by linarith).ne'
  have hP : (2 : ℝ) ^ (2 * (γ - 1) + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2 : (2 : ℝ) ^ (1 - 2 * γ) = 1 / (2 : ℝ) ^ (2 * (γ - 1) + 1) := by
    rw [eq_div_iff hP, ← Real.rpow_add two_pos, show 1 - 2 * γ + (2 * (γ - 1) + 1) = 0 by ring,
      Real.rpow_zero]
  rw [integral_scale_mu (r := γ - 1) hμ,
    integral_eq_interval_of_vanish (by norm_num) (vanish_rpow (r := γ - 1) (by linarith)),
    integral_sym_beta (r := γ - 1) (by linarith), show γ - 1 + 1 = γ by ring,
    betaR_self_dup (a := γ) (by linarith), h2, show γ - 1 + 1 / 2 = γ - 1 / 2 by ring]
  unfold Lcl
  rw [four_pi_rpow_half, Real.Gamma_add_one (show (0 : ℝ) < γ by linarith).ne',
    show γ + 1 + 1 / 2 = (γ + 1 / 2) + 1 by ring,
    Real.Gamma_add_one (show (0 : ℝ) < γ + 1 / 2 by linarith).ne']
  have hpi : π = √π * √π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have hs : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  generalize √π = s at hpi hs ⊢
  rw [hpi]
  field_simp

/-- At `γ = 3/2`: `(3/2) (2π)⁻¹ ∫ (p² - μ)_-^{1/2} dp = 3μ/8`. -/
theorem linear_coeff_three_halves {μ : ℝ} (hμ : 0 < μ) :
    3 / 2 * ((∫ p, (max (μ - p ^ 2) 0) ^ ((3 : ℝ) / 2 - 1)) / (2 * π)) = 3 / 8 * μ := by
  rw [linear_coeff_one_dim (by norm_num) hμ, Lcl_three_halves_one,
    show (3 : ℝ) / 2 - 1 / 2 = 1 by norm_num, Real.rpow_one]
  ring

/-! ## The positive-density densities and the Beta-function lifting identity -/

/-- The semiclassical density `ψ_{γ,d,μ}(v) = (v-μ)_-^s - μ^s + s μ^{s-1} v` with `s = γ + d/2`. -/
def psi (s μ v : ℝ) : ℝ := (max (μ - v) 0) ^ s - μ ^ s + s * μ ^ (s - 1) * v

/-- The semiclassical density of the base functional at background level `ν`; for `ν ≤ 0` it is the
vacuum density `(v-ν)_-^t`. -/
def liftDensity (t ν v : ℝ) : ℝ :=
  (max (ν - v) 0) ^ t - (max ν 0) ^ t + t * (max ν 0) ^ (t - 1) * v

theorem liftDensity_of_pos {t ν v : ℝ} (hν : 0 < ν) : liftDensity t ν v = psi t ν v := by
  unfold liftDensity psi
  rw [max_eq_left hν.le]

theorem liftDensity_of_nonpos {t ν v : ℝ} (ht : 1 < t) (hν : ν ≤ 0) :
    liftDensity t ν v = (max (ν - v) 0) ^ t := by
  unfold liftDensity
  rw [max_eq_right hν, Real.zero_rpow (show (0 : ℝ) < t by linarith).ne',
    Real.zero_rpow (show (0 : ℝ) < t - 1 by linarith).ne']
  ring

/-- At `s = 2` (`γ = 3/2`, `d = 1`): `ψ(v) ≤ v²`, with equality iff `v ≤ μ`. -/
theorem psi_two_le_sq (μ v : ℝ) : psi 2 μ v ≤ v ^ 2 := by
  unfold psi
  rw [Real.rpow_two, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rcases le_total v μ with h | h
  · rw [max_eq_left (show (0 : ℝ) ≤ μ - v by linarith)]; nlinarith
  · rw [max_eq_right (show μ - v ≤ 0 by linarith)]; nlinarith [sq_nonneg (v - μ)]

theorem psi_two_eq_sq {μ v : ℝ} (h : v ≤ μ) : psi 2 μ v = v ^ 2 := by
  unfold psi
  rw [Real.rpow_two, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    max_eq_left (show (0 : ℝ) ≤ μ - v by linarith)]
  ring

theorem continuous_liftDensity {t : ℝ} (ht : 1 ≤ t) (a : ℝ) :
    Continuous fun ν => liftDensity t ν a := by
  unfold liftDensity
  have cA : Continuous fun ν : ℝ => (max (ν - a) 0) ^ t :=
    ((continuous_id.sub continuous_const).max continuous_const).rpow_const
      fun _ => Or.inr (by linarith)
  have cB : Continuous fun ν : ℝ => (max ν 0) ^ t :=
    (continuous_id.max continuous_const).rpow_const fun _ => Or.inr (by linarith)
  have cC : Continuous fun ν : ℝ => (max ν 0) ^ (t - 1) :=
    (continuous_id.max continuous_const).rpow_const fun _ => Or.inr (by linarith)
  exact (cA.sub cB).add ((continuous_const.mul cC).mul continuous_const)

/-- Pointwise Beta-function lifting identity: for `E₀ ≤ min(a, 0)`,
`∫_{E₀}^{μ} (μ-ν)^{y-1} liftDensity_t(ν, a) dν = B(t+1, y) ψ_{t+y}(μ, a)`. -/
theorem lift_density_identity {t y μ a E0 : ℝ} (ht : 1 < t) (hy : 0 < y) (hμ : 0 < μ)
    (hE0 : E0 ≤ 0) (ha : E0 ≤ a) :
    ∫ ν in E0..μ, (μ - ν) ^ (y - 1) * liftDensity t ν a = betaR (t + 1) y * psi (t + y) μ a := by
  have cA : Continuous fun ν : ℝ => (max (ν - a) 0) ^ t :=
    ((continuous_id.sub continuous_const).max continuous_const).rpow_const
      fun _ => Or.inr (by linarith)
  have cB : Continuous fun ν : ℝ => (max ν 0) ^ t :=
    (continuous_id.max continuous_const).rpow_const fun _ => Or.inr (by linarith)
  have cC : Continuous fun ν : ℝ => (max ν 0) ^ (t - 1) :=
    (continuous_id.max continuous_const).rpow_const fun _ => Or.inr (by linarith)
  have iA := weighted_integrable (b := μ) (c := E0) hy cA
  have iB := weighted_integrable (b := μ) (c := E0) hy cB
  have iC := weighted_integrable (b := μ) (c := E0) hy cC
  have hsplit : (fun ν => (μ - ν) ^ (y - 1) * liftDensity t ν a) = fun ν =>
      ((μ - ν) ^ (y - 1) * (max (ν - a) 0) ^ t - (μ - ν) ^ (y - 1) * (max ν 0) ^ t) +
        (t * a) * ((μ - ν) ^ (y - 1) * (max ν 0) ^ (t - 1)) := by
    funext ν
    unfold liftDensity
    ring
  rw [hsplit, intervalIntegral.integral_add (iA.sub iB) (iC.const_mul _),
    intervalIntegral.integral_sub iA iB, intervalIntegral.integral_const_mul]
  have hB : ∫ ν in E0..μ, (μ - ν) ^ (y - 1) * (max ν 0) ^ t = μ ^ (t + y) * betaR (t + 1) y := by
    have h := integral_posPart_beta (a := 0) (b := μ) (c := E0) (x := t + 1) (y := y) hE0 hμ
      (by linarith) hy
    simp only [sub_zero, add_sub_cancel_right] at h
    rw [h, show t + 1 + y - 1 = t + y by ring]
  have hC : ∫ ν in E0..μ, (μ - ν) ^ (y - 1) * (max ν 0) ^ (t - 1) =
      μ ^ (t + y - 1) * betaR t y := by
    have h := integral_posPart_beta (a := 0) (b := μ) (c := E0) (x := t) (y := y) hE0 hμ ht hy
    simp only [sub_zero] at h
    exact h
  have hA : ∫ ν in E0..μ, (μ - ν) ^ (y - 1) * (max (ν - a) 0) ^ t =
      (max (μ - a) 0) ^ (t + y) * betaR (t + 1) y := by
    rcases lt_or_ge a μ with hlt | hge
    · have h := integral_posPart_beta (a := a) (b := μ) (c := E0) (x := t + 1) (y := y) ha hlt
        (by linarith) hy
      simp only [add_sub_cancel_right] at h
      rw [h, max_eq_left (show (0 : ℝ) ≤ μ - a by linarith), show t + 1 + y - 1 = t + y by ring]
    · rw [max_eq_right (show μ - a ≤ 0 by linarith),
        Real.zero_rpow (show (0 : ℝ) < t + y by linarith).ne', zero_mul]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun ν hν => by
        rw [uIcc_of_le (by linarith)] at hν
        show (μ - ν) ^ (y - 1) * (max (ν - a) 0) ^ t = 0
        rw [max_eq_right (show ν - a ≤ 0 by linarith [hν.2]),
          Real.zero_rpow (show (0 : ℝ) < t by linarith).ne', mul_zero])]
      simp
  have hrec := betaR_succ_left (show 0 < t by linarith) hy
  rw [hA, hB, hC]
  unfold psi
  linear_combination (-(a * μ ^ (t + y - 1))) * hrec

theorem lift_weighted_integrable {t y μ E0 : ℝ} (ht : 1 ≤ t) (hy : 0 < y) (a : ℝ) :
    IntervalIntegrable (fun ν => (μ - ν) ^ (y - 1) * liftDensity t ν a) volume E0 μ :=
  weighted_integrable hy (continuous_liftDensity ht a)

/-! ## Positive-density Aizenman–Lieb lifting -/

/-- Positive-density Aizenman–Lieb lifting for a step potential taking the value `v i` on a set of
measure `w i`. `Ebase ν` stands for the base functional `E_{γ₀,d}(V; ν)` and `Eγ` for
`E_{γ,d}(V; μ)`; `hrep` is the Beta-weighted trace representation (proved in the paper from the
spectral theorem on Dirichlet boxes) and `hbase` is the semiclassical bound at exponent `γ₀` for every
background level `ν ∈ [E₀, μ]` (vacuum Lieb–Thirring for `ν ≤ 0`). -/
theorem positive_density_lifting {ι : Type*} (S : Finset ι) (w v : ι → ℝ) {γ0 γ d μ E0 : ℝ} (hγ0 : -1 < γ0) (ht : 1 < γ0 + d / 2)
    (hd : 0 ≤ d) (hγ : γ0 < γ) (hμ : 0 < μ) (hE0 : E0 ≤ 0) (hv : ∀ i ∈ S, E0 ≤ v i)
    (Ebase : ℝ → ℝ) (Eγ : ℝ)
    (hint : IntervalIntegrable (fun ν => (μ - ν) ^ (γ - γ0 - 1) * Ebase ν) volume E0 μ)
    (hrep : Eγ = (∫ ν in E0..μ, (μ - ν) ^ (γ - γ0 - 1) * Ebase ν) / betaR (γ0 + 1) (γ - γ0))
    (hbase : ∀ ν ∈ Icc E0 μ,
      Ebase ν ≤ Lcl γ0 d * ∑ i ∈ S, w i * liftDensity (γ0 + d / 2) ν (v i)) :
    Eγ ≤ Lcl γ d * ∑ i ∈ S, w i * psi (γ + d / 2) μ (v i) := by
  have hy : 0 < γ - γ0 := by linarith
  have hB0 := betaR_pos (show 0 < γ0 + 1 by linarith) hy
  have key : ∀ i ∈ S, ∫ ν in E0..μ, (μ - ν) ^ (γ - γ0 - 1) * liftDensity (γ0 + d / 2) ν (v i) =
      betaR (γ0 + d / 2 + 1) (γ - γ0) * psi (γ + d / 2) μ (v i) := by
    intro i hi
    rw [lift_density_identity ht hy hμ hE0 (hv i hi), show γ0 + d / 2 + (γ - γ0) = γ + d / 2 by ring]
  have intL : ∀ i ∈ S, IntervalIntegrable
      (fun ν => (μ - ν) ^ (γ - γ0 - 1) * liftDensity (γ0 + d / 2) ν (v i)) volume E0 μ :=
    fun i _ => lift_weighted_integrable ht.le hy (v i)
  have hG : IntervalIntegrable (fun ν => (μ - ν) ^ (γ - γ0 - 1) *
      (Lcl γ0 d * ∑ i ∈ S, w i * liftDensity (γ0 + d / 2) ν (v i))) volume E0 μ :=
    weighted_integrable hy (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_liftDensity ht.le (v i))))
  have hGeq : ∫ ν in E0..μ, (μ - ν) ^ (γ - γ0 - 1) *
      (Lcl γ0 d * ∑ i ∈ S, w i * liftDensity (γ0 + d / 2) ν (v i)) =
      ∑ i ∈ S, Lcl γ0 d * w i *
        (betaR (γ0 + d / 2 + 1) (γ - γ0) * psi (γ + d / 2) μ (v i)) := by
    calc ∫ ν in E0..μ, (μ - ν) ^ (γ - γ0 - 1) *
          (Lcl γ0 d * ∑ i ∈ S, w i * liftDensity (γ0 + d / 2) ν (v i))
        = ∫ ν in E0..μ, ∑ i ∈ S, Lcl γ0 d * w i *
            ((μ - ν) ^ (γ - γ0 - 1) * liftDensity (γ0 + d / 2) ν (v i)) :=
          intervalIntegral.integral_congr fun ν _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ S, ∫ ν in E0..μ, Lcl γ0 d * w i *
            ((μ - ν) ^ (γ - γ0 - 1) * liftDensity (γ0 + d / 2) ν (v i)) :=
          intervalIntegral.integral_finsetSum fun i hi => (intL i hi).const_mul _
      _ = ∑ i ∈ S, Lcl γ0 d * w i *
            (betaR (γ0 + d / 2 + 1) (γ - γ0) * psi (γ + d / 2) μ (v i)) :=
          Finset.sum_congr rfl fun i hi => by rw [intervalIntegral.integral_const_mul, key i hi]
  have hmono : ∫ ν in E0..μ, (μ - ν) ^ (γ - γ0 - 1) * Ebase ν ≤
      ∫ ν in E0..μ, (μ - ν) ^ (γ - γ0 - 1) *
        (Lcl γ0 d * ∑ i ∈ S, w i * liftDensity (γ0 + d / 2) ν (v i)) :=
    intervalIntegral.integral_mono_on (by linarith) hint hG fun ν hν =>
      mul_le_mul_of_nonneg_left (hbase ν hν) (Real.rpow_nonneg (by linarith [hν.2]) _)
  rw [hrep, ← lift_constant hγ0 hγ hd, Finset.mul_sum]
  calc (∫ ν in E0..μ, (μ - ν) ^ (γ - γ0 - 1) * Ebase ν) / betaR (γ0 + 1) (γ - γ0)
      ≤ (∑ i ∈ S, Lcl γ0 d * w i *
          (betaR (γ0 + d / 2 + 1) (γ - γ0) * psi (γ + d / 2) μ (v i))) /
          betaR (γ0 + 1) (γ - γ0) := by
        rw [← hGeq, div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hmono (inv_nonneg.2 hB0.le)
    _ = ∑ i ∈ S, Lcl γ0 d * (betaR (γ0 + d / 2 + 1) (γ - γ0) / betaR (γ0 + 1) (γ - γ0)) *
          (w i * psi (γ + d / 2) μ (v i)) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- Aizenman–Lieb lifting from `γ₀ = 3/2` (Question A, Step A): the semiclassical bound at `γ = 3/2`
in dimension `d` implies the semiclassical bound with constant `L^cl_{γ,d}` for every `γ > 3/2`. -/
theorem aizenman_lieb_lifting {ι : Type*} (S : Finset ι) (w v : ι → ℝ) (d : ℕ) {γ μ E0 : ℝ} (hγ : 3 / 2 < γ) (hμ : 0 < μ) (hE0 : E0 ≤ 0)
    (hv : ∀ i ∈ S, E0 ≤ v i) (Ebase : ℝ → ℝ) (Eγ : ℝ)
    (hint : IntervalIntegrable (fun ν => (μ - ν) ^ (γ - 3 / 2 - 1) * Ebase ν) volume E0 μ)
    (hrep : Eγ = (∫ ν in E0..μ, (μ - ν) ^ (γ - 3 / 2 - 1) * Ebase ν) / betaR (3 / 2 + 1) (γ - 3 / 2))
    (hbase : ∀ ν ∈ Icc E0 μ,
      Ebase ν ≤ Lcl (3 / 2) d * ∑ i ∈ S, w i * liftDensity (3 / 2 + (d : ℝ) / 2) ν (v i)) :
    Eγ ≤ Lcl γ d * ∑ i ∈ S, w i * psi (γ + (d : ℝ) / 2) μ (v i) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact positive_density_lifting S w v (by norm_num) (by linarith) hd hγ hμ hE0 hv Ebase Eγ
    hint hrep hbase

/-- The induction over the dimension used for Question A: the base case `(γ, d) = (3/2, 1)`
(Theorem 1), lifting in `γ` (Step A) and the dimensional step at `γ = 3/2` from `γ = 2` in one
dimension lower (Step B) give the semiclassical bound for all `d ≥ 1` and `γ ≥ 3/2`. -/
theorem semiclassical_induction (Holds : ℝ → ℕ → Prop) (base : Holds (3 / 2) 1)
    (lift : ∀ d, 1 ≤ d → Holds (3 / 2) d → ∀ γ, 3 / 2 ≤ γ → Holds γ d)
    (step : ∀ d, 1 ≤ d → Holds 2 d → Holds (3 / 2) (d + 1)) :
    ∀ d, 1 ≤ d → ∀ γ, 3 / 2 ≤ γ → Holds γ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact lift 1 le_rfl base
  | succ n hn ih => exact lift (n + 1) (by omega) (step n hn (ih 2 (by norm_num)))

/-- Vacuum limit of the trace identity for the reflectionless `N`-soliton
`V = -N(N+1) sech²`: `∑_{j ≤ N} j³ = (3/16) ∫ V²` with `∫ V² = (4/3) N² (N+1)²`. -/
theorem soliton_vacuum_identity (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (j : ℝ) ^ 3 = 3 / 16 * (4 / 3 * ((N : ℝ) * (N + 1)) ^ 2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-! ## The exact 1D Lindhard ratio -/

/-- `f_γ'(λ) = -γ (1-λ)_+^{γ-1}` for the Fermi profile `f_γ(λ) = (1-λ)_+^γ` (units `μ = 1`). -/
def fermiDeriv (γ l : ℝ) : ℝ := -γ * (max (1 - l) 0) ^ (γ - 1)

/-- Integrand of the second-order response function `χ_{γ,1}(k)`. -/
def lindhardIntegrand (γ k p : ℝ) : ℝ :=
  (fermiDeriv γ (p ^ 2) - fermiDeriv γ ((p + k) ^ 2)) / (p ^ 2 - (p + k) ^ 2)

/-- The 1D second-order response `χ_{γ,1}(k) = (2π)⁻¹ ∫ (f'(p²) - f'((p+k)²)) / (p² - (p+k)²) dp`
(for `k ≠ 0`; the Fermi momentum is `1`, so `k = 2` is `2k_F`). -/
def chi (γ k : ℝ) : ℝ := (∫ p, lindhardIntegrand γ k p) / (2 * π)

/-- `χ_{γ,1}(0) = (2π)⁻¹ ∫ f_γ''(p²) dp`, the `k → 0` limit of the difference quotient. -/
def chiZero (γ : ℝ) : ℝ :=
  (∫ p in (-1 : ℝ)..1, γ * (γ - 1) * (max (1 - p ^ 2) 0) ^ (γ - 2)) / (2 * π)

/-- One of the two disjointly supported halves of the integrand at `k = 2`. -/
def lindhardHalf (γ p : ℝ) : ℝ := fermiDeriv γ (p ^ 2) / (p ^ 2 - (p + 2) ^ 2)

theorem lindhardIntegrand_two (γ p : ℝ) :
    lindhardIntegrand γ 2 p = lindhardHalf γ p + lindhardHalf γ (-p - 2) := by
  unfold lindhardIntegrand lindhardHalf
  have h1 : (-p - 2) ^ 2 = (p + 2) ^ 2 := by ring
  have h2 : (-p - 2 + 2) ^ 2 = p ^ 2 := by ring
  have h3 : (p + 2) ^ 2 - p ^ 2 = -(p ^ 2 - (p + 2) ^ 2) := by ring
  rw [h1, h2, h3, div_neg, sub_div]
  ring

theorem lindhardHalf_vanish {γ : ℝ} (hγ : 1 < γ) (p : ℝ) (hp : p ∉ Icc (-1 : ℝ) 1) :
    lindhardHalf γ p = 0 := by
  unfold lindhardHalf fermiDeriv
  rw [max_eq_right (show 1 - p ^ 2 ≤ 0 by linarith [one_lt_sq_of_not_mem hp]),
    Real.zero_rpow (show (0 : ℝ) < γ - 1 by linarith).ne']
  simp

theorem lindhardHalf_eq {γ p : ℝ} (hp : p ∈ Ioc (-1 : ℝ) 1) :
    lindhardHalf γ p = γ / 4 * ((p + 1) ^ (γ - 2) * (1 - p) ^ (γ - 1)) := by
  obtain ⟨h1, h2⟩ := hp
  have hp1 : 0 < p + 1 := by linarith
  have hq : 0 ≤ 1 - p := by linarith
  unfold lindhardHalf fermiDeriv
  rw [max_eq_left (show (0 : ℝ) ≤ 1 - p ^ 2 by nlinarith [mul_nonneg hq hp1.le]),
    show 1 - p ^ 2 = (1 - p) * (p + 1) by ring,
    Real.mul_rpow hq hp1.le, show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add_one hp1.ne',
    show p ^ 2 - (p + 2) ^ 2 = -4 * (p + 1) by ring,
    div_eq_iff (mul_ne_zero (by norm_num) hp1.ne')]
  ring


theorem lindhardHalf_intervalIntegrable {γ : ℝ} (hγ : 1 < γ) :
    IntervalIntegrable (lindhardHalf γ) volume (-1) 1 := by
  have h0 : IntervalIntegrable (fun p : ℝ => (p + 1) ^ (γ - 2)) volume (-1) 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2)
      (show -1 < γ - 2 by linarith)).comp_add_right 1
    norm_num at h
    exact h
  have hc : Continuous fun p : ℝ => (1 - p) ^ (γ - 1) :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by linarith)
  have h1 := (h0.mul_continuousOn hc.continuousOn).const_mul (γ / 4)
  rw [intervalIntegrable_iff] at h1 ⊢
  refine h1.congr_fun (fun p hp => ?_) measurableSet_uIoc
  rw [uIoc_of_le (by norm_num)] at hp
  exact (lindhardHalf_eq hp).symm

/-- `χ_{γ,1}(2) = γ 2^{2γ-2} B(γ-1, γ) / (4π)`. -/
theorem chi_two_eq {γ : ℝ} (hγ : 1 < γ) :
    chi γ 2 = γ * (2 : ℝ) ^ (2 * γ - 2) * betaR (γ - 1) γ / (4 * π) := by
  have hII := lindhardHalf_intervalIntegrable hγ
  have hI : Integrable (lindhardHalf γ) :=
    integrable_of_vanish (by norm_num) hII (lindhardHalf_vanish hγ)
  have hI2 : Integrable fun p => lindhardHalf γ (-p - 2) := (hI.comp_sub_right 2).comp_neg
  have hrefl : ∫ p, lindhardHalf γ (-p - 2) = ∫ p, lindhardHalf γ p :=
    (integral_neg_eq_self (fun q => lindhardHalf γ (q - 2)) volume).trans
      (integral_sub_right_eq_self (fun q => lindhardHalf γ q) 2)
  have hval : ∫ p, lindhardHalf γ p = γ / 4 * ((2 : ℝ) ^ (2 * γ - 2) * betaR (γ - 1) γ) := by
    rw [integral_eq_interval_of_vanish (by norm_num) (lindhardHalf_vanish hγ),
      intervalIntegral.integral_congr_ae
        (g := fun p => γ / 4 * ((p + 1) ^ (γ - 2) * (1 - p) ^ (γ - 1)))
        (Filter.Eventually.of_forall fun p hp =>
          lindhardHalf_eq (by rwa [uIoc_of_le (by norm_num)] at hp)),
      intervalIntegral.integral_const_mul]
    have hb := integral_scaled_beta (a := -1) (b := 1) (x := γ - 1) (y := γ) (by norm_num)
      (by linarith) (by linarith)
    rw [show γ - 1 - 1 = γ - 2 by ring, show (1 : ℝ) - -1 = 2 by norm_num,
      show γ - 1 + γ - 1 = 2 * γ - 2 by ring] at hb
    simp only [sub_neg_eq_add] at hb
    rw [hb]
  unfold chi
  rw [integral_congr_ae (Filter.Eventually.of_forall fun p => lindhardIntegrand_two γ p),
    integral_add hI hI2, hrefl, hval]
  ring

/-- `χ_{γ,1}(0) = γ(γ-1) 2^{2γ-3} B(γ-1, γ-1) / (2π)`. -/
theorem chiZero_eq {γ : ℝ} (hγ : 1 < γ) :
    chiZero γ = γ * (γ - 1) * (2 : ℝ) ^ (2 * γ - 3) * betaR (γ - 1) (γ - 1) / (2 * π) := by
  unfold chiZero
  rw [intervalIntegral.integral_const_mul, integral_sym_beta (r := γ - 2) (by linarith),
    show γ - 2 + 1 = γ - 1 by ring, show 2 * (γ - 2) + 1 = 2 * γ - 3 by ring]
  ring

/-- The exact Lindhard ratio at `2k_F`: `χ_{γ,1}(2) / χ_{γ,1}(0) = 1 / (2(γ-1))`. -/
theorem chi_two_div_chiZero {γ : ℝ} (hγ : 1 < γ) : chi γ 2 / chiZero γ = 1 / (2 * (γ - 1)) := by
  have hb : betaR (γ - 1) γ = betaR (γ - 1) (γ - 1) / 2 := by
    have h := betaR_self_succ (show 0 < γ - 1 by linarith)
    rwa [sub_add_cancel] at h
  have h2 : (2 : ℝ) ^ (2 * γ - 2) = 2 * 2 ^ (2 * γ - 3) := by
    rw [show 2 * γ - 2 = 1 + (2 * γ - 3) by ring, Real.rpow_add two_pos, Real.rpow_one]
  have hB := (betaR_pos (show 0 < γ - 1 by linarith) (show 0 < γ - 1 by linarith)).ne'
  have hp : (2 : ℝ) ^ (2 * γ - 3) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hg1 : γ - 1 ≠ 0 := (show (0 : ℝ) < γ - 1 by linarith).ne'
  have hg : γ ≠ 0 := (show (0 : ℝ) < γ by linarith).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [chi_two_eq hγ, chiZero_eq hγ, hb, h2]
  field_simp
  ring

/-- Field identity behind `chiZero_closed`, with the Gamma values and powers as atoms. -/
theorem chiZero_closed_alg (γ G H q s a b : ℝ) (hH : H ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    γ * (γ - 1) * q * (G * (1 / q) * s / H) / (2 * (s * s)) =
      γ * (γ - 1) * G / (2 * s * (a * b * H)) * a * b := by
  field_simp

/-- Closed form `χ_{γ,1}(0) = L^cl_{γ,1} (γ + 1/2)(γ - 1/2)`, the second derivative of the
semiclassical density at `v = 0` times `L^cl_{γ,1}`. -/
theorem chiZero_closed {γ : ℝ} (hγ : 1 < γ) :
    chiZero γ = Lcl γ 1 * (γ + 1 / 2) * (γ - 1 / 2) := by
  have g2 := (Real.Gamma_pos_of_pos (show 0 < γ - 1 / 2 by linarith)).ne'
  have hP : (2 : ℝ) ^ (2 * γ - 3) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2 : (2 : ℝ) ^ (1 - 2 * (γ - 1)) = 1 / (2 : ℝ) ^ (2 * γ - 3) := by
    rw [eq_div_iff hP, ← Real.rpow_add two_pos, show 1 - 2 * (γ - 1) + (2 * γ - 3) = 0 by ring,
      Real.rpow_zero]
  have gA : Real.Gamma (γ + 1) = γ * (γ - 1) * Real.Gamma (γ - 1) := by
    rw [show γ + 1 = (γ - 1 + 1) + 1 by ring,
      Real.Gamma_add_one (show (0 : ℝ) < γ - 1 + 1 by linarith).ne',
      Real.Gamma_add_one (show (0 : ℝ) < γ - 1 by linarith).ne']
    ring
  have gB : Real.Gamma (γ + 1 + 1 / 2) = (γ + 1 / 2) * (γ - 1 / 2) * Real.Gamma (γ - 1 / 2) := by
    rw [show γ + 1 + 1 / 2 = (γ - 1 / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (show (0 : ℝ) < γ - 1 / 2 + 1 by linarith).ne',
      Real.Gamma_add_one (show (0 : ℝ) < γ - 1 / 2 by linarith).ne']
    ring
  have hg1 : γ + 1 / 2 ≠ 0 := (show (0 : ℝ) < γ + 1 / 2 by linarith).ne'
  have hg2 : γ - 1 / 2 ≠ 0 := (show (0 : ℝ) < γ - 1 / 2 by linarith).ne'
  rw [chiZero_eq hγ, betaR_self_dup (a := γ - 1) (by linarith), h2,
    show γ - 1 + 1 / 2 = γ - 1 / 2 by ring]
  unfold Lcl
  rw [four_pi_rpow_half, gA, gB]
  have hpi : π = √π * √π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have hs : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  generalize √π = s at hpi hs ⊢
  rw [hpi]
  exact chiZero_closed_alg γ (Real.Gamma (γ - 1)) (Real.Gamma (γ - 1 / 2)) _ s _ _ g2 hP hs
    hg1 hg2

theorem chiZero_pos {γ : ℝ} (hγ : 1 < γ) : 0 < chiZero γ := by
  rw [chiZero_closed hγ]
  exact mul_pos (mul_pos (Lcl_pos (by linarith) (by norm_num)) (by linarith)) (by linarith)

theorem chi_two_eq_mul {γ : ℝ} (hγ : 1 < γ) : chi γ 2 = 1 / (2 * (γ - 1)) * chiZero γ :=
  (div_eq_iff (chiZero_pos hγ).ne').1 (chi_two_div_chiZero hγ)

/-- For `1 < γ < 3/2` the `2k_F` response exceeds the semiclassical response. -/
theorem lindhard_above_semiclassical {γ : ℝ} (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    chiZero γ < chi γ 2 := by
  have hz := chiZero_pos h1
  have hr : 1 < 1 / (2 * (γ - 1)) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  rw [chi_two_eq_mul h1]
  nlinarith

/-- At `γ = 3/2` the `2k_F` response equals the semiclassical response. -/
theorem lindhard_eq_semiclassical_three_halves : chi (3 / 2) 2 = chiZero (3 / 2) := by
  rw [chi_two_eq_mul (by norm_num)]
  norm_num

theorem lindhard_below_semiclassical {γ : ℝ} (h : 3 / 2 < γ) : chi γ 2 < chiZero γ := by
  have hz := chiZero_pos (show (1 : ℝ) < γ by linarith)
  have hr : 1 / (2 * (γ - 1)) < 1 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  rw [chi_two_eq_mul (by linarith)]
  nlinarith

theorem chiZero_three_halves : chiZero (3 / 2) = 3 / 8 := by
  rw [chiZero_closed (by norm_num), Lcl_three_halves_one]
  norm_num

/-- Exact 1D threshold: if a constant `L` satisfies the second-order consequence
`χ_{γ,1}(2) L^cl_{γ,1} ≤ L χ_{γ,1}(0)` of the positive-density inequality with constant `L`, then
`L ≥ L^cl_{γ,1} / (2(γ-1))`, which exceeds `L^cl_{γ,1}` for `1 < γ < 3/2`. -/
theorem semiclassical_fails_below_threshold {γ L : ℝ} (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (hL : chi γ 2 * Lcl γ 1 ≤ L * chiZero γ) :
    Lcl γ 1 / (2 * (γ - 1)) ≤ L ∧ Lcl γ 1 < L := by
  have hz := chiZero_pos h1
  have hl := Lcl_pos (γ := γ) (d := 1) (by linarith) (by norm_num)
  have hmain : chiZero γ * (Lcl γ 1 / (2 * (γ - 1))) ≤ chiZero γ * L := by
    rw [chi_two_eq_mul h1] at hL
    calc chiZero γ * (Lcl γ 1 / (2 * (γ - 1))) = 1 / (2 * (γ - 1)) * chiZero γ * Lcl γ 1 := by
          ring
      _ ≤ L * chiZero γ := hL
      _ = chiZero γ * L := by ring
  have hle := le_of_mul_le_mul_left hmain hz
  refine ⟨hle, lt_of_lt_of_le ?_ hle⟩
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-! ## Question B: the log-free constant for `1 < γ < 3/2` -/

/-- Normalization of the integrated FLLS bound: `1 / B(2, γ-1) = γ(γ-1)`. -/
theorem flls_weight {γ : ℝ} (hγ : 1 < γ) : 1 / betaR (1 + 1) (γ - 1) = γ * (γ - 1) := by
  have g0 := (Real.Gamma_pos_of_pos (show 0 < γ - 1 by linarith)).ne'
  have hg1 : γ - 1 ≠ 0 := (show (0 : ℝ) < γ - 1 by linarith).ne'
  have hg : γ ≠ 0 := (show (0 : ℝ) < γ by linarith).ne'
  unfold betaR
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, show 2 + (γ - 1) = (γ - 1 + 1) + 1 by ring,
    Real.Gamma_add_one (show (0 : ℝ) < γ - 1 + 1 by linarith).ne',
    Real.Gamma_add_one (show (0 : ℝ) < γ - 1 by linarith).ne']
  field_simp
  ring

/-- The Beta factor of the integrated FLLS bound:
`B(5/2, γ-1) / B(2, γ-1) = 3√π Γ(γ+1) / (4 Γ(γ+3/2))`. -/
theorem flls_beta_ratio {γ : ℝ} (hγ : 1 < γ) :
    betaR (1 + 1 / 2 + 1) (γ - 1) / betaR (1 + 1) (γ - 1) =
      3 * √π * Real.Gamma (γ + 1) / (4 * Real.Gamma (γ + 3 / 2)) := by
  have g0 := (Real.Gamma_pos_of_pos (show 0 < γ - 1 by linarith)).ne'
  have g1 := (Real.Gamma_pos_of_pos (show 0 < γ + 1 by linarith)).ne'
  have g2 := (Real.Gamma_pos_of_pos (show 0 < γ + 3 / 2 by linarith)).ne'
  unfold betaR
  rw [show (1 : ℝ) + 1 / 2 + 1 = 5 / 2 by norm_num, gamma_five_halves,
    show 5 / 2 + (γ - 1) = γ + 3 / 2 by ring, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two,
    show 2 + (γ - 1) = γ + 1 by ring]
  field_simp

/-- The Prüfer step: `(γ/π) ∫_ℝ (1-k²)_+^{γ-1} dk = Γ(γ+1) / (√π Γ(γ+1/2))`; this is the
constant multiplying `∫|W|` after the Jacobian `dλ = 2k dk` cancels the `1/(πk)` bound. -/
theorem prufer_jacobian_constant {γ : ℝ} (hγ : 1 < γ) :
    γ / π * ∫ k, (max (1 - k ^ 2) 0) ^ (γ - 1) =
      Real.Gamma (γ + 1) / (√π * Real.Gamma (γ + 1 / 2)) := by
  have h := linear_coeff_one_dim hγ one_pos
  rw [Real.one_rpow, mul_one] at h
  have g2 := (Real.Gamma_pos_of_pos (show 0 < γ + 1 / 2 by linarith)).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e : γ / π * ∫ k, (max (1 - k ^ 2) 0) ^ (γ - 1) =
      2 * (γ * ((∫ k, (max (1 - k ^ 2) 0) ^ (γ - 1)) / (2 * π))) := by
    field_simp
  rw [e, h]
  unfold Lcl
  rw [four_pi_rpow_half, show γ + 1 + 1 / 2 = (γ + 1 / 2) + 1 by ring,
    Real.Gamma_add_one (show (0 : ℝ) < γ + 1 / 2 by linarith).ne']
  have hg1 : γ + 1 / 2 ≠ 0 := (show (0 : ℝ) < γ + 1 / 2 by linarith).ne'
  have hs : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

/-- `(1-λ)^r ≤ 1 + (-λ)^r` for `λ ≤ 0`, `0 ≤ r ≤ 1` (negative-spectrum splitting). -/
theorem weight_subadditive {l r : ℝ} (hl : l ≤ 0) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - l) ^ r ≤ 1 + (-l) ^ r := by
  have h := Real.rpow_add_le_add_rpow (show (0 : ℝ) ≤ 1 by norm_num) (show 0 ≤ -l by linarith)
    hr0 hr1
  rw [Real.one_rpow, show 1 + -l = 1 - l by ring] at h
  exact h

/-- Young-type interpolation `w^{3/2} ≤ w + w^p` for `w ≥ 0`, `p ≥ 3/2`. -/
theorem young_three_halves {w p : ℝ} (hw : 0 ≤ w) (hp : 3 / 2 ≤ p) :
    w ^ ((3 : ℝ) / 2) ≤ w + w ^ p := by
  have hwp : 0 ≤ w ^ p := Real.rpow_nonneg hw p
  rcases le_total w 1 with h | h
  · rcases eq_or_lt_of_le hw with h0 | h0
    · rw [← h0] at hwp ⊢
      rw [Real.zero_rpow (by norm_num)]
      linarith
    · have h1 := Real.rpow_le_rpow_of_exponent_ge h0 h (show (1 : ℝ) ≤ 3 / 2 by norm_num)
      rw [Real.rpow_one] at h1
      linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_le h hp
    have h2 : (0 : ℝ) ≤ w := hw
    linarith

/-- Small-part coefficient `c_sm = p(p-1)2^{p-2}/2`. -/
def cSm (p : ℝ) : ℝ := p * (p - 1) * (2 : ℝ) ^ (p - 2) / 2

/-- `δ_p = ψ(-1) = 2^p - 1 - p`. -/
def deltaP (p : ℝ) : ℝ := (2 : ℝ) ^ p - 1 - p

/-- `κ_p = 1 - 2^{1-p}`. -/
def kappaP (p : ℝ) : ℝ := 1 - (2 : ℝ) ^ (1 - p)

/-- `K_p = 2/δ_p + (2^p + 2)/κ_p`. -/
def bigK (p : ℝ) : ℝ := 2 / deltaP p + ((2 : ℝ) ^ p + 2) / kappaP p

theorem cSm_pos {p : ℝ} (hp : 1 < p) : 0 < cSm p :=
  div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos two_pos _)) two_pos

theorem deltaP_pos {p : ℝ} (hp : 1 < p) : 0 < deltaP p := by
  have h := one_add_mul_self_lt_rpow_one_add (s := 1) (by norm_num) one_ne_zero hp
  rw [mul_one, show (1 : ℝ) + 1 = 2 by norm_num] at h
  unfold deltaP
  linarith

theorem kappaP_pos {p : ℝ} (hp : 1 < p) : 0 < kappaP p := by
  have h := Real.rpow_lt_one_of_one_lt_of_neg (show (1 : ℝ) < 2 by norm_num)
    (show 1 - p < 0 by linarith)
  unfold kappaP
  linarith

theorem bigK_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ bigK p := by
  have h1 := deltaP_pos hp
  have h2 := kappaP_pos hp
  have h3 : 0 < (2 : ℝ) ^ p + 2 := by positivity
  unfold bigK
  exact add_nonneg (div_pos two_pos h1).le (div_pos h3 h2).le

theorem nonneg_of_deriv_sign {f f' : ℝ → ℝ} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Ioo a 0, f' x ≤ 0) (hpos : ∀ x ∈ Ioo 0 b, 0 ≤ f' x) (h0 : f 0 = 0) :
    ∀ x ∈ Icc a b, 0 ≤ f x := by
  intro x hx
  rcases le_total x 0 with h | h
  · have hanti : AntitoneOn f (Icc a 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a 0) (hf.mono (Icc_subset_Icc le_rfl hb))
        (fun y hy => by
          rw [interior_Icc] at hy
          exact (hd y ⟨hy.1, hy.2.trans_le hb⟩).hasDerivWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          exact hneg y hy)
    have hx' : x ∈ Icc a 0 := ⟨hx.1, h⟩
    have h0' : (0 : ℝ) ∈ Icc a 0 := ⟨ha, le_rfl⟩
    have := hanti hx' h0' h
    linarith
  · have hmono : MonotoneOn f (Icc 0 b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) (hf.mono (Icc_subset_Icc ha le_rfl))
        (fun y hy => by
          rw [interior_Icc] at hy
          exact (hd y ⟨ha.trans_lt hy.1, hy.2⟩).hasDerivWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          exact hpos y hy)
    have hx' : x ∈ Icc 0 b := ⟨h, hx.2⟩
    have h0' : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
    have := hmono h0' hx' h
    linarith

theorem nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f' x)
    (h0 : f 0 = 0) : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf
      (fun x hx => by
        rw [interior_Ici] at hx
        exact (hd x hx).hasDerivWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        exact hpos x hx)
  intro x hx
  have h0' : (0 : ℝ) ∈ Ici 0 := mem_Ici.2 le_rfl
  have := hmono h0' hx hx
  linarith

/-- `ψ(v) = ψ(min(v, 1)) + p (v-1)_+` at `μ = 1` (truncation at `v = 1`). -/
theorem psi_split_one {p : ℝ} (hp : 0 < p) (v : ℝ) :
    psi p 1 v = psi p 1 (min v 1) + p * max (v - 1) 0 := by
  unfold psi
  simp only [Real.one_rpow, mul_one]
  rcases le_total v 1 with h | h
  · rw [min_eq_left h, max_eq_right (show v - 1 ≤ 0 by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (show (0 : ℝ) ≤ v - 1 by linarith),
      max_eq_right (show 1 - v ≤ 0 by linarith), sub_self, max_self, Real.zero_rpow hp.ne']
    ring

theorem psi_deriv_aux {p x : ℝ} (hp1 : 1 < p) :
    HasDerivAt (fun v : ℝ => (1 - v) ^ p) ((-1) * p * (1 - x) ^ (p - 1)) x :=
  ((hasDerivAt_id x).const_sub 1).rpow_const (Or.inr hp1.le)

theorem sq_deriv_aux (c x : ℝ) : HasDerivAt (fun v : ℝ => c * v ^ 2) (c * (2 * x)) x := by
  have h : HasDerivAt (fun v : ℝ => v ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  exact h.const_mul c

/-- Lower bound on the bounded part: `c_sm v² ≤ ψ(v)` for `v ∈ [-1, 1]`, `1 < p < 2`. -/
theorem psi_ge_quad {p v : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hv : v ∈ Icc (-1 : ℝ) 1) :
    cSm p * v ^ 2 ≤ psi p 1 v := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p - 1 := by linarith
  have hq1 : p - 1 ≤ 1 := by linarith
  have hY1 : (2 : ℝ) ^ (p - 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hY0 : 0 < (2 : ℝ) ^ (p - 2) := Real.rpow_pos_of_pos two_pos _
  have hbern : (2 : ℝ) ^ (2 - p) ≤ 1 + (2 - p) := by
    have h := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (p := 2 - p)
      (by linarith) (by linarith)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_one] at h
    exact h
  have hmul : (2 : ℝ) ^ (p - 2) * 2 ^ (2 - p) = 1 := by
    rw [← Real.rpow_add two_pos, show p - 2 + (2 - p) = 0 by ring, Real.rpow_zero]
  have h2p1 : (2 : ℝ) ^ (p - 1) = 2 * 2 ^ (p - 2) := by
    rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add two_pos, Real.rpow_one]
  have hkey : 1 + (p - 1) * 2 ^ (p - 2) ≤ (2 : ℝ) ^ (p - 1) := by
    rw [h2p1]
    nlinarith [mul_le_mul_of_nonneg_left hbern hY0.le]
  have hd : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun v => (1 - v) ^ p - 1 + p * v - cSm p * v ^ 2)
      (-p * (1 - x) ^ (p - 1) + p - 2 * cSm p * x) x := by
    intro x _
    have h2 : HasDerivAt (fun v : ℝ => p * v) (p * 1) x := (hasDerivAt_id x).const_mul p
    exact ((((psi_deriv_aux (x := x) hp1).sub_const 1).add h2).sub (sq_deriv_aux (cSm p) x))
      |>.congr_deriv (by ring)
  have hcont : ContinuousOn (fun v => (1 - v) ^ p - 1 + p * v - cSm p * v ^ 2) (Icc (-1) 1) :=
    (((((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hp0.le).sub
      continuous_const).add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_pow 2))).continuousOn
  have hneg : ∀ x ∈ Ioo (-1 : ℝ) 0, -p * (1 - x) ^ (p - 1) + p - 2 * cSm p * x ≤ 0 := by
    intro x hx
    have ht0 : 0 ≤ -x := by linarith [hx.2]
    have hconc := (Real.concaveOn_rpow hq0.le hq1).2 (show (1 : ℝ) ∈ Ici (0 : ℝ) by norm_num)
      (show (2 : ℝ) ∈ Ici (0 : ℝ) by norm_num) (show (0 : ℝ) ≤ 1 + x by linarith [hx.1]) ht0
      (by ring)
    simp only [smul_eq_mul] at hconc
    rw [Real.one_rpow, show (1 + x) * 1 + -x * 2 = 1 - x by ring] at hconc
    have hk := mul_le_mul_of_nonneg_right hkey ht0
    have hW : 0 ≤ (1 - x) ^ (p - 1) - 1 + (p - 1) * 2 ^ (p - 2) * x := by nlinarith
    unfold cSm
    nlinarith [mul_nonneg hp0.le hW]
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ -p * (1 - x) ^ (p - 1) + p - 2 * cSm p * x := by
    intro x hx
    have hb := rpow_one_add_le_one_add_mul_self (s := -x) (by linarith [hx.2]) hq0.le hq1
    rw [show 1 + -x = 1 - x by ring] at hb
    have hx0 : 0 ≤ (p - 1) * x := mul_nonneg hq0.le hx.1.le
    have hW : 0 ≤ 1 - (1 - x) ^ (p - 1) - (p - 1) * 2 ^ (p - 2) * x := by
      nlinarith [mul_le_mul_of_nonneg_left hY1 hx0]
    unfold cSm
    nlinarith [mul_nonneg hp0.le hW]
  have hmain := nonneg_of_deriv_sign (f := fun v => (1 - v) ^ p - 1 + p * v - cSm p * v ^ 2)
    (by norm_num) (by norm_num) hcont hd hneg hpos (by simp)
  have h : 0 ≤ (1 - v) ^ p - 1 + p * v - cSm p * v ^ 2 := hmain v hv
  unfold psi
  rw [max_eq_left (show (0 : ℝ) ≤ 1 - v by linarith [hv.2])]
  simp only [Real.one_rpow, mul_one]
  linarith

/-- Upper bound `ψ(u) ≤ (p/2) u²` for `u ∈ [-2, 2]`, `1 < p < 2`. -/
theorem psi_le_half_sq {p u : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hu : u ∈ Icc (-2 : ℝ) 2) :
    psi p 1 u ≤ p / 2 * u ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hq1 : p - 1 ≤ 1 := by linarith
  rcases le_total u 1 with h1 | h1
  · have hd : ∀ x ∈ Ioo (-2 : ℝ) 1,
        HasDerivAt (fun u => p / 2 * u ^ 2 - ((1 - u) ^ p - 1 + p * u))
          (p * ((1 - x) ^ (p - 1) - (1 - x))) x := by
      intro x _
      have h2 : HasDerivAt (fun v : ℝ => p * v) (p * 1) x := (hasDerivAt_id x).const_mul p
      exact ((sq_deriv_aux (p / 2) x).sub (((psi_deriv_aux (x := x) hp1).sub_const 1).add h2))
        |>.congr_deriv (by ring)
    have hcont : ContinuousOn (fun u => p / 2 * u ^ 2 - ((1 - u) ^ p - 1 + p * u))
        (Icc (-2) 1) :=
      ((continuous_const.mul (continuous_pow 2)).sub
        ((((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hp0.le).sub
          continuous_const).add (continuous_const.mul continuous_id))).continuousOn
    have hneg : ∀ x ∈ Ioo (-2 : ℝ) 0, p * ((1 - x) ^ (p - 1) - (1 - x)) ≤ 0 := by
      intro x hx
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 - x by linarith [hx.2]) hq1
      rw [Real.rpow_one] at h
      nlinarith
    have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ p * ((1 - x) ^ (p - 1) - (1 - x)) := by
      intro x hx
      have h := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 - x by linarith [hx.2])
        (show 1 - x ≤ 1 by linarith [hx.1]) hq1
      rw [Real.rpow_one] at h
      nlinarith
    have hmain := nonneg_of_deriv_sign
      (f := fun u => p / 2 * u ^ 2 - ((1 - u) ^ p - 1 + p * u))
      (by norm_num) (by norm_num) hcont hd hneg hpos (by simp)
    have h : 0 ≤ p / 2 * u ^ 2 - ((1 - u) ^ p - 1 + p * u) := hmain u ⟨hu.1, h1⟩
    unfold psi
    rw [max_eq_left (show (0 : ℝ) ≤ 1 - u by linarith)]
    simp only [Real.one_rpow, mul_one]
    linarith
  · unfold psi
    rw [max_eq_right (show 1 - u ≤ 0 by linarith), Real.zero_rpow hp0.ne']
    simp only [Real.one_rpow, mul_one]
    nlinarith [mul_nonneg hp0.le (sq_nonneg (u - 1))]

/-- Lower bound on the large-negative part: `δ_p + κ_p t^p ≤ ψ(-1-t)` for `t ≥ 0`. -/
theorem psi_big_lower {p t : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (ht : 0 ≤ t) :
    deltaP p + kappaP p * t ^ p ≤ psi p 1 (-1 - t) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p - 1 := by linarith
  have hA0 : 0 < (2 : ℝ) ^ (1 - p) := Real.rpow_pos_of_pos two_pos _
  have hk0 : 0 ≤ kappaP p := (kappaP_pos hp1).le
  have hAB : (2 : ℝ) ^ (1 - p) * 2 ^ (p - 1) = 1 := by
    rw [← Real.rpow_add two_pos, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt
      (fun t => (2 + t) ^ p - 1 - p * (1 + t) - deltaP p - kappaP p * t ^ p)
      (p * (2 + x) ^ (p - 1) - p - kappaP p * (p * x ^ (p - 1))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (2 + t) ^ p) (1 * p * (2 + x) ^ (p - 1)) x :=
      ((hasDerivAt_id x).const_add 2).rpow_const (Or.inr hp1.le)
    have h2 : HasDerivAt (fun t : ℝ => p * (1 + t)) (p * 1) x :=
      ((hasDerivAt_id x).const_add 1).const_mul p
    have h3 : HasDerivAt (fun t : ℝ => kappaP p * t ^ p) (kappaP p * (p * x ^ (p - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inr hp1.le)).const_mul _
    exact ((((h1.sub_const 1).sub h2).sub_const (deltaP p)).sub h3).congr_deriv (by ring)
  have cA : Continuous fun t : ℝ => (2 + t) ^ p :=
    (continuous_const.add continuous_id).rpow_const fun _ => Or.inr hp0.le
  have cB : Continuous fun t : ℝ => kappaP p * t ^ p :=
    continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hp0.le)
  have hcont : ContinuousOn
      (fun t => (2 + t) ^ p - 1 - p * (1 + t) - deltaP p - kappaP p * t ^ p) (Ici 0) :=
    ((((cA.sub continuous_const).sub (continuous_const.mul (continuous_const.add continuous_id))).sub
      continuous_const).sub cB).continuousOn
  have hpos : ∀ x ∈ Ioi (0 : ℝ),
      0 ≤ p * (2 + x) ^ (p - 1) - p - kappaP p * (p * x ^ (p - 1)) := by
    intro x hx
    have hx' : 0 < x := hx
    have m1 : (2 : ℝ) ^ (p - 1) ≤ (2 + x) ^ (p - 1) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) hq0.le
    have m2 : x ^ (p - 1) ≤ (2 + x) ^ (p - 1) := Real.rpow_le_rpow hx'.le (by linarith) hq0.le
    have m3 := mul_le_mul_of_nonneg_left m1 hA0.le
    have m4 := mul_le_mul_of_nonneg_left m2 hk0
    have hW : 0 ≤ (2 + x) ^ (p - 1) - 1 - kappaP p * x ^ (p - 1) := by
      unfold kappaP at m4 ⊢
      nlinarith
    nlinarith [mul_nonneg hp0.le hW]
  have h0 : (fun t => (2 + t) ^ p - 1 - p * (1 + t) - deltaP p - kappaP p * t ^ p) 0 = 0 := by
    show (2 + 0 : ℝ) ^ p - 1 - p * (1 + 0) - deltaP p - kappaP p * (0 : ℝ) ^ p = 0
    rw [Real.zero_rpow hp0.ne', add_zero, add_zero]
    unfold deltaP
    ring
  have hmain := nonneg_of_deriv_nonneg_Ici hcont hd hpos h0
  have h : 0 ≤ (2 + t) ^ p - 1 - p * (1 + t) - deltaP p - kappaP p * t ^ p := hmain t ht
  unfold psi
  rw [show 1 - (-1 - t) = 2 + t by ring, max_eq_left (show (0 : ℝ) ≤ 2 + t by linarith)]
  simp only [Real.one_rpow, mul_one]
  linarith

theorem psi_neg_one {p : ℝ} : psi p 1 (-1) = deltaP p := by
  unfold psi deltaP
  rw [show (1 : ℝ) - -1 = 2 by norm_num, max_eq_left (show (0 : ℝ) ≤ 2 by norm_num)]
  simp only [Real.one_rpow, mul_one]
  ring

/-- `|W|^p + |W| ≤ K_p ψ(u)` with `|W| = 2(-1-u)` for `u ≤ -1`. -/
theorem psi_big_bound {p u : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hu : u ≤ -1) :
    (2 * (-1 - u)) ^ p + 2 * (-1 - u) ≤ bigK p * psi p 1 u := by
  have ht : 0 ≤ -1 - u := by linarith
  have hlow := psi_big_lower hp1 hp2 ht
  rw [show -1 - (-1 - u) = u by ring] at hlow
  have hδ := deltaP_pos hp1
  have hκ := kappaP_pos hp1
  have hδ' := hδ.ne'
  have hκ' := hκ.ne'
  have hK0 := bigK_nonneg hp1
  generalize -1 - u = t at ht hlow ⊢
  have htp : 0 ≤ t ^ p := Real.rpow_nonneg ht _
  have h2t : 2 * t ≤ 2 + 2 * t ^ p := by
    rcases le_total t 1 with h | h
    · linarith
    · have h' := Real.rpow_le_rpow_of_exponent_le h hp1.le
      rw [Real.rpow_one] at h'
      linarith
  have hsplit : (2 * t) ^ p = 2 ^ p * t ^ p := Real.mul_rpow (by norm_num) ht
  have hK : bigK p * (deltaP p + kappaP p * t ^ p) = 2 + 2 / deltaP p * kappaP p * t ^ p +
      ((2 : ℝ) ^ p + 2) / kappaP p * deltaP p + ((2 : ℝ) ^ p + 2) * t ^ p := by
    unfold bigK
    field_simp
    ring
  have e1 : 0 ≤ 2 / deltaP p * kappaP p * t ^ p :=
    mul_nonneg (mul_nonneg (div_pos two_pos hδ).le hκ.le) htp
  have e2 : 0 ≤ ((2 : ℝ) ^ p + 2) / kappaP p * deltaP p :=
    mul_nonneg (div_pos (by positivity) hκ).le hδ.le
  calc (2 * t) ^ p + 2 * t ≤ 2 + ((2 : ℝ) ^ p + 2) * t ^ p := by rw [hsplit]; linarith
    _ ≤ bigK p * (deltaP p + kappaP p * t ^ p) := by rw [hK]; linarith
    _ ≤ bigK p * psi p 1 u := mul_le_mul_of_nonneg_left hlow hK0

theorem psi_nonneg_of_le_one {p u : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hu : u ≤ 1) :
    0 ≤ psi p 1 u := by
  rcases le_or_gt (-1) u with h | h
  · exact le_trans (mul_nonneg (cSm_pos hp1).le (sq_nonneg u)) (psi_ge_quad hp1 hp2 ⟨h, hu⟩)
  · have h3 := psi_big_lower hp1 hp2 (t := -1 - u) (by linarith)
    rw [show -1 - (-1 - u) = u by ring] at h3
    have h4 : 0 ≤ kappaP p * (-1 - u) ^ p :=
      mul_nonneg (kappaP_pos hp1).le (Real.rpow_nonneg (by linarith) _)
    linarith [deltaP_pos hp1]

theorem sq_V1_bound {p u : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hu : u ≤ 1) :
    cSm p * (max u (-1)) ^ 2 ≤ psi p 1 u := by
  rcases le_or_gt (-1) u with h | h
  · rw [max_eq_left h]
    exact psi_ge_quad hp1 hp2 ⟨h, hu⟩
  · rw [max_eq_right h.le]
    have h1 := psi_ge_quad hp1 hp2 (v := -1) ⟨le_rfl, by norm_num⟩
    rw [psi_neg_one] at h1
    have h3 := psi_big_lower hp1 hp2 (t := -1 - u) (by linarith)
    rw [show -1 - (-1 - u) = u by ring] at h3
    have h4 : 0 ≤ kappaP p * (-1 - u) ^ p :=
      mul_nonneg (kappaP_pos hp1).le (Real.rpow_nonneg (by linarith) _)
    linarith

theorem psi_V1_bound {p u : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hu : u ≤ 1) :
    psi p 1 (2 * max u (-1)) ≤ 2 * p * (max u (-1)) ^ 2 := by
  have hx : 2 * max u (-1) ∈ Icc (-2 : ℝ) 2 :=
    ⟨by linarith [le_max_right u (-1)], by linarith [max_le hu (show (-1 : ℝ) ≤ 1 by norm_num)]⟩
  calc psi p 1 (2 * max u (-1)) ≤ p / 2 * (2 * max u (-1)) ^ 2 := psi_le_half_sq hp1 hp2 hx
    _ = 2 * p * (max u (-1)) ^ 2 := by ring

theorem W_bound {p u : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hu : u ≤ 1) :
    |2 * min (u + 1) 0| ^ p + |2 * min (u + 1) 0| ≤ bigK p * psi p 1 u := by
  rcases le_or_gt (-1) u with h | h
  · rw [min_eq_right (show (0 : ℝ) ≤ u + 1 by linarith), mul_zero, abs_zero,
      Real.zero_rpow (show (0 : ℝ) < p by linarith).ne', add_zero]
    exact mul_nonneg (bigK_nonneg hp1) (psi_nonneg_of_le_one hp1 hp2 hu)
  · rw [min_eq_left (show u + 1 ≤ 0 by linarith), show 2 * (u + 1) = -(2 * (-1 - u)) by ring,
      abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 * (-1 - u) by linarith)]
    exact psi_big_bound hp1 hp2 h.le

/-- The explicit log-free constant
`C_γ = max(L^cl_{γ,1}, (p C₁ + 2A)/c_sm + (C₂/2) K_p)`, `p = γ + 1/2`. -/
def logFreeConst (γ C1 A C2 : ℝ) : ℝ :=
  max (Lcl γ 1) (((γ + 1 / 2) * C1 + 2 * A) / cSm (γ + 1 / 2) + C2 / 2 * bigK (γ + 1 / 2))

/-- Assembly of Theorem 3(1) (no logarithmic correction for `1 < γ < 3/2`) for a step potential
taking the value `v i` on a set of measure `w i`, `μ = 1`. The operator inputs are hypotheses:
`h1` truncation at `V = 1`, `h2` convexity splitting `V = V₁ + V₂`, `h3` the integrated FLLS bound
for `2V₁` (`A = 2γ(γ-1) L'(1) M_γ`), `h4` the vacuum and Prüfer bounds for `W = 2V₂`. -/
theorem log_free_assembly {ι : Type*} (S : Finset ι) (w v : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    {γ C1 A C2 : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 3 / 2) (hC1 : 0 ≤ C1) (hA : 0 ≤ A) (hC2 : 0 ≤ C2)
    (EV Etr E1 E2 : ℝ)
    (h1 : EV ≤ Etr + Lcl γ 1 * (γ + 1 / 2) * ∑ i ∈ S, w i * max (v i - 1) 0)
    (h2 : Etr ≤ E1 / 2 + E2 / 2)
    (h3 : E1 ≤ C1 * ∑ i ∈ S, w i * psi (γ + 1 / 2) 1 (2 * max (min (v i) 1) (-1)) +
      A * ∑ i ∈ S, w i * (2 * max (min (v i) 1) (-1)) ^ 2)
    (h4 : E2 ≤ C2 * ∑ i ∈ S, w i * (|2 * min (min (v i) 1 + 1) 0| ^ (γ + 1 / 2) +
      |2 * min (min (v i) 1 + 1) 0|)) :
    EV ≤ logFreeConst γ C1 A C2 * ∑ i ∈ S, w i * psi (γ + 1 / 2) 1 (v i) := by
  unfold logFreeConst
  have hp1 : 1 < γ + 1 / 2 := by linarith
  have hp2 : γ + 1 / 2 < 2 := by linarith
  generalize γ + 1 / 2 = p at hp1 hp2 h1 h3 h4 ⊢
  have hp0 : 0 < p := by linarith
  have hc := cSm_pos hp1
  have hu : ∀ i ∈ S, min (v i) 1 ≤ 1 := fun i _ => min_le_right _ _
  have hE1 : E1 ≤ (2 * p * C1 + 4 * A) / cSm p * ∑ i ∈ S, w i * psi p 1 (min (v i) 1) := by
    refine h3.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have b1 := psi_V1_bound hp1 hp2 (hu i hi)
    have b2 := sq_V1_bound hp1 hp2 (hu i hi)
    have key : C1 * psi p 1 (2 * max (min (v i) 1) (-1)) +
        A * (2 * max (min (v i) 1) (-1)) ^ 2 ≤
        (2 * p * C1 + 4 * A) / cSm p * psi p 1 (min (v i) 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith [mul_le_mul_of_nonneg_left b1 (mul_nonneg hC1 hc.le),
        mul_le_mul_of_nonneg_left b2 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp0.le)
          hC1), mul_le_mul_of_nonneg_left b2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA)]
    have hk := mul_le_mul_of_nonneg_left key (hw i hi)
    linarith
  have hE2 : E2 ≤ C2 * bigK p * ∑ i ∈ S, w i * psi p 1 (min (v i) 1) := by
    refine h4.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hk := mul_le_mul_of_nonneg_left (W_bound hp1 hp2 (hu i hi)) (hw i hi)
    linarith
  have hsplit : ∑ i ∈ S, w i * psi p 1 (v i) = ∑ i ∈ S, w i * psi p 1 (min (v i) 1) +
      p * ∑ i ∈ S, w i * max (v i - 1) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [psi_split_one hp0 (v i)]
    ring
  have hS0 : 0 ≤ ∑ i ∈ S, w i * psi p 1 (min (v i) 1) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (psi_nonneg_of_le_one hp1 hp2 (hu i hi))
  have hT0 : 0 ≤ ∑ i ∈ S, w i * max (v i - 1) 0 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (le_max_right _ _)
  rw [hsplit]
  generalize ∑ i ∈ S, w i * psi p 1 (min (v i) 1) = S0 at hE1 hE2 hS0 ⊢
  generalize ∑ i ∈ S, w i * max (v i - 1) 0 = T at h1 hT0 ⊢
  have hEV : EV ≤ ((p * C1 + 2 * A) / cSm p + C2 / 2 * bigK p) * S0 + Lcl γ 1 * p * T := by
    have hM : ((p * C1 + 2 * A) / cSm p + C2 / 2 * bigK p) * S0 =
        (2 * p * C1 + 4 * A) / cSm p * S0 / 2 + C2 * bigK p * S0 / 2 := by
      ring
    rw [hM]
    linarith
  have hMmax := le_max_right (Lcl γ 1) ((p * C1 + 2 * A) / cSm p + C2 / 2 * bigK p)
  have hLmax := le_max_left (Lcl γ 1) ((p * C1 + 2 * A) / cSm p + C2 / 2 * bigK p)
  have e1 := mul_le_mul_of_nonneg_right hMmax hS0
  have e2 := mul_le_mul_of_nonneg_right hLmax (mul_nonneg hp0.le hT0)
  nlinarith

end FrankPositiveDensityLiebThirring
