import Mathlib

/-!
# Complex Monge–Ampère domains in dimension two (Coman–Guedj–Zeriahi)

Coman, Guedj and Zeriahi (Math. Z. 259 (2008), §§5.2–5.3) asked whether
`DMA(X, ω) ⊂ E(ω, ω)` on compact Kähler surfaces, and whether the radial potentials
`φ_α = v_p - (1 - g)^α` on `ℙ²` (with `v_p` the logarithmic pole at `p = [1:0:0]` and
`g = log(|z| / ‖(z, w)‖)` on `ℙ¹`) lie in `DMA(ℙ², ω)` for `α ∈ [1/2, 1]`; Dinew–Guedj–Zeriahi
(2016) list these as Questions 5–6.

This file formalizes the real-variable core of the answer:

* the radial profile `Φ_α(y) = ½ log(1 + e^{2y}) - (1 - g(y))^α` in the coordinate `y = log|z|`:
  strict convexity for `0 < α < 1` (so `u_α = -(1 - g)^α` is strictly `ω'`-psh), the mass
  density `Φ_α' ∈ (0, 1)`, total mass `1`, zero atom at `[0:1]` (`u_α ∈ E(ℙ¹, ω')`), and the
  endpoint `α = 1` where all mass sits at `[0:1]`;
* the Dirichlet energy threshold: `∫ |u_α'|²` is finite iff `α < 1/2`
  (`φ_α ∈ DMA_loc` iff `α < 1/2`);
* the `C³` convex smoothing `θ_τ` of `max(0, s)` used for the barrier, with its exact integrals;
* Lemma 3: the Green function annulus bound, the slope bounds, the three-circles estimate,
  the three-term Levi-form expansion and the barrier comparison inequalities of Theorem 2;
* Theorem 1: the pointwise truncation identity and the deduction of
  `(ω + dd^c φ) ∧ ω (B ∩ {φ = -∞}) = 0` from equality of the two Monge–Ampère limits,
  stated for an abstract finite measure;
* Theorem 3: the Legendre transform of the model profile, the direction lemma for points of a
  corner component, convergence to the torus-fixed point and the sign in the necessity step.

The pluripotential background (Bedford–Taylor convergence and comparison, plurifine locality,
quasicontinuity, Siu decomposition, Kiselman's formula and the toric Monge–Ampère
representation) is proved or cited in the accompanying paper.
-/

open Filter Topology MeasureTheory Set

namespace ComanGuedjZeriahiComplexMongeAmpere

noncomputable section

/-! ### The convex smoothing `θ_τ` (Lemma 3(2)) -/

/-- The kernel `ρ₁(a) = (15/16)(1 - a²)²` on `[-1, 1]`. -/
def rho1 (a : ℝ) : ℝ := 15 / 16 * (1 - a ^ 2) ^ 2

/-- `θ₁'(a) = ∫_{-1}^{a} ρ₁` on `[-1, 1]`. -/
def d1poly (a : ℝ) : ℝ := 1 / 2 + 15 / 16 * (a - 2 / 3 * a ^ 3 + 1 / 5 * a ^ 5)

/-- The normalized smoothing on `[-1, 1]`; `θ_τ(s) = τ · Theta (s / τ)` for `|s| ≤ τ`. -/
def Theta (a : ℝ) : ℝ := a * d1poly a + 5 / 32 * (1 - a ^ 2) ^ 3

theorem rho1_nonneg (a : ℝ) : 0 ≤ rho1 a := by
  unfold rho1
  positivity

theorem hasDerivAt_rho1 (a : ℝ) : HasDerivAt rho1 (-(15 / 4) * a * (1 - a ^ 2)) a := by
  have h := (((hasDerivAt_pow 2 a).const_sub 1).fun_pow 2).const_mul (15 / 16 : ℝ)
  refine h.congr_deriv ?_
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring1

theorem rho1_endpoints : rho1 1 = 0 ∧ rho1 (-1) = 0 ∧
    -(15 / 4) * (1 : ℝ) * (1 - 1 ^ 2) = 0 ∧ -(15 / 4) * (-1 : ℝ) * (1 - (-1) ^ 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [rho1]

theorem hasDerivAt_d1poly (a : ℝ) : HasDerivAt d1poly (rho1 a) a := by
  have h := ((((hasDerivAt_id' a).sub ((hasDerivAt_pow 3 a).const_mul (2 / 3 : ℝ))).add
    ((hasDerivAt_pow 5 a).const_mul (1 / 5 : ℝ))).const_mul (15 / 16 : ℝ)).const_add (1 / 2 : ℝ)
  refine h.congr_deriv ?_
  simp only [Nat.reduceSub, Nat.cast_ofNat, rho1]
  ring1

theorem d1poly_eq (a : ℝ) : d1poly a = (1 + a) ^ 3 * (3 * a ^ 2 - 9 * a + 8) / 16 := by
  unfold d1poly
  ring

theorem one_sub_d1poly (a : ℝ) : 1 - d1poly a = (1 - a) ^ 3 * (3 * a ^ 2 + 9 * a + 8) / 16 := by
  unfold d1poly
  ring

theorem d1poly_endpoints : d1poly (-1) = 0 ∧ d1poly 1 = 1 := by
  constructor <;> norm_num [d1poly]

theorem d1poly_mem_Icc {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) : d1poly a ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := ha
  constructor
  · rw [d1poly_eq]
    refine div_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) ?_) (by norm_num)
    nlinarith [sq_nonneg (a - 3 / 2)]
  · have h := one_sub_d1poly a
    have hpos : 0 ≤ (1 - a) ^ 3 * (3 * a ^ 2 + 9 * a + 8) / 16 := by
      refine div_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) ?_) (by norm_num)
      nlinarith [sq_nonneg (a + 3 / 2)]
    linarith

theorem hasDerivAt_Theta (a : ℝ) : HasDerivAt Theta (d1poly a) a := by
  have h := ((hasDerivAt_id' a).mul (hasDerivAt_d1poly a)).add
    ((((hasDerivAt_pow 2 a).const_sub 1).fun_pow 3).const_mul (5 / 32 : ℝ))
  refine h.congr_deriv ?_
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one, rho1]
  ring1

theorem Theta_eq (a : ℝ) : Theta a = (1 + a) ^ 4 * ((a - 2) ^ 2 + 1) / 32 := by
  unfold Theta d1poly
  ring

theorem Theta_sub_self (a : ℝ) : Theta a - a = (1 - a) ^ 4 * ((a + 2) ^ 2 + 1) / 32 := by
  unfold Theta d1poly
  ring

theorem Theta_endpoints : Theta (-1) = 0 ∧ Theta 1 = 1 := by
  constructor <;> norm_num [Theta, d1poly]

theorem Theta_nonneg (a : ℝ) : 0 ≤ Theta a := by
  rw [Theta_eq]
  positivity

theorem self_le_Theta (a : ℝ) : a ≤ Theta a := by
  have h := Theta_sub_self a
  have hpos : 0 ≤ (1 - a) ^ 4 * ((a + 2) ^ 2 + 1) / 32 := by positivity
  linarith

theorem integral_rho1 : ∫ a in (-1 : ℝ)..1, rho1 a = 1 := by
  have hc : Continuous rho1 := by
    show Continuous fun a : ℝ => 15 / 16 * (1 - a ^ 2) ^ 2
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_d1poly x)
    (hc.intervalIntegrable _ _)]
  norm_num [d1poly]

theorem integral_rho1_mul_one_sub_d1poly :
    ∫ a in (-1 : ℝ)..1, rho1 a * (1 - d1poly a) = 1 / 2 := by
  have hF : ∀ x, HasDerivAt (fun y => -(1 - d1poly y) ^ 2 / 2) (rho1 x * (1 - d1poly x)) x := by
    intro x
    have h := ((((hasDerivAt_d1poly x).const_sub 1).fun_pow 2).neg).div_const 2
    refine h.congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring1
  have hc : Continuous fun a => rho1 a * (1 - d1poly a) := by
    simp only [rho1, d1poly]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hc.intervalIntegrable _ _)]
  norm_num [d1poly]

theorem hasDerivAt_theta_scale (s : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun t => t * Theta (s / t)) (5 / 32 * (1 - (s / τ) ^ 2) ^ 3) τ := by
  have hq : HasDerivAt (fun t => s / t) ((0 * τ - s * 1) / τ ^ 2) τ :=
    (hasDerivAt_const τ s).div (hasDerivAt_id' τ) hτ
  have h := (hasDerivAt_id' τ).mul ((hasDerivAt_Theta (s / τ)).comp τ hq)
  refine h.congr_deriv ?_
  have hc : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ
  simp only [Function.comp_apply, Theta]
  linear_combination (-(d1poly (s / τ) * s * τ⁻¹)) * hc

theorem theta_scale_rate_nonneg {s τ : ℝ} (h : (s / τ) ^ 2 ≤ 1) :
    0 ≤ 5 / 32 * (1 - (s / τ) ^ 2) ^ 3 := by
  have : 0 ≤ 1 - (s / τ) ^ 2 := by linarith
  positivity

/-! ### The radial profile of `φ_α` (Theorem 2, specialization) -/

/-- `g = log|z| - ½ log(1 + |z|²)` in the coordinate `y = log|z|`. -/
def gfun (y : ℝ) : ℝ := y - Real.log (1 + Real.exp (2 * y)) / 2

/-- `1 - g`. -/
def wfun (y : ℝ) : ℝ := 1 - gfun y

/-- `Φ_α = ½ log(1 + |z|²) + u_α` with `u_α = -(1 - g)^α`. -/
def Phi (α y : ℝ) : ℝ := Real.log (1 + Real.exp (2 * y)) / 2 - wfun y ^ α

/-- `Φ_α'(y)`: the `(ω' + dd^c u_α)`-mass of the disc `{|z| < e^y}`. -/
def PhiDeriv (α y : ℝ) : ℝ := (Real.exp (2 * y) + α * wfun y ^ (α - 1)) / (1 + Real.exp (2 * y))

/-- `Φ_α''(y)`. -/
def PhiDeriv2 (α y : ℝ) : ℝ :=
  (2 * Real.exp (2 * y) * (1 - α * wfun y ^ (α - 1)) + α * (1 - α) * wfun y ^ (α - 2)) /
    (1 + Real.exp (2 * y)) ^ 2

/-- `u_α'(y) = α (1 - g)^{α - 1} / (1 + e^{2y})`. -/
def uDeriv (α y : ℝ) : ℝ := α * wfun y ^ (α - 1) / (1 + Real.exp (2 * y))

/-- The Dirichlet energy density `(u_α')²` in the variable `t = 1 - y`. -/
def energyDensity (α t : ℝ) : ℝ := (uDeriv α (1 - t)) ^ 2

theorem two_mul_le_log_one_add_exp (y : ℝ) : 2 * y ≤ Real.log (1 + Real.exp (2 * y)) := by
  have h : Real.exp (2 * y) ≤ 1 + Real.exp (2 * y) := by linarith
  calc 2 * y = Real.log (Real.exp (2 * y)) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) h

theorem gfun_nonpos (y : ℝ) : gfun y ≤ 0 := by
  have := two_mul_le_log_one_add_exp y
  unfold gfun
  linarith

theorem one_le_wfun (y : ℝ) : 1 ≤ wfun y := by
  have := gfun_nonpos y
  unfold wfun
  linarith

theorem wfun_pos (y : ℝ) : 0 < wfun y :=
  lt_of_lt_of_le one_pos (one_le_wfun y)

theorem hasDerivAt_log_one_add_exp (y : ℝ) :
    HasDerivAt (fun x => Real.log (1 + Real.exp (2 * x)))
      (2 * Real.exp (2 * y) / (1 + Real.exp (2 * y))) y := by
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 y := by
    simpa using (hasDerivAt_id' y).const_mul (2 : ℝ)
  have hD : HasDerivAt (fun x => 1 + Real.exp (2 * x)) (Real.exp (2 * y) * 2) y :=
    h2.exp.const_add 1
  refine (hD.log (show (1 : ℝ) + Real.exp (2 * y) ≠ 0 by positivity)).congr_deriv ?_
  ring

theorem hasDerivAt_gfun (y : ℝ) : HasDerivAt gfun (1 / (1 + Real.exp (2 * y))) y := by
  have h := (hasDerivAt_id' y).sub ((hasDerivAt_log_one_add_exp y).div_const 2)
  refine h.congr_deriv ?_
  have hne : (1 + Real.exp (2 * y)) ≠ 0 := by positivity
  have hc : 1 / (1 + Real.exp (2 * y)) * (1 + Real.exp (2 * y)) = 1 := one_div_mul_cancel hne
  linear_combination (-1 : ℝ) * hc

theorem hasDerivAt_wfun (y : ℝ) : HasDerivAt wfun (-(1 / (1 + Real.exp (2 * y)))) y :=
  (hasDerivAt_gfun y).const_sub 1

theorem continuous_wfun : Continuous wfun :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_wfun y).continuousAt

theorem hasDerivAt_Phi (α y : ℝ) : HasDerivAt (Phi α) (PhiDeriv α y) y := by
  have h := ((hasDerivAt_log_one_add_exp y).div_const 2).sub
    ((hasDerivAt_wfun y).rpow_const (p := α) (Or.inl (wfun_pos y).ne'))
  refine h.congr_deriv ?_
  unfold PhiDeriv
  ring

theorem hasDerivAt_u (α y : ℝ) : HasDerivAt (fun x => -(wfun x ^ α)) (uDeriv α y) y := by
  have h := ((hasDerivAt_wfun y).rpow_const (p := α) (Or.inl (wfun_pos y).ne')).neg
  refine h.congr_deriv ?_
  unfold uDeriv
  ring

theorem hasDerivAt_PhiDeriv (α y : ℝ) : HasDerivAt (PhiDeriv α) (PhiDeriv2 α y) y := by
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 y := by
    simpa using (hasDerivAt_id' y).const_mul (2 : ℝ)
  have hN := h2.exp.add
    (((hasDerivAt_wfun y).rpow_const (p := α - 1) (Or.inl (wfun_pos y).ne')).const_mul α)
  have hD : HasDerivAt (fun x => 1 + Real.exp (2 * x)) (Real.exp (2 * y) * 2) y :=
    h2.exp.const_add 1
  have hne : (1 + Real.exp (2 * y)) ≠ 0 := by positivity
  refine (hN.div hD hne).congr_deriv ?_
  simp only [Pi.add_apply]
  rw [show α - 1 - 1 = α - 2 by ring]
  unfold PhiDeriv2
  rw [div_left_inj' (pow_ne_zero 2 hne)]
  have hc : 1 / (1 + Real.exp (2 * y)) * (1 + Real.exp (2 * y)) = 1 := one_div_mul_cancel hne
  linear_combination (-(α * (α - 1) * wfun y ^ (α - 2))) * hc

theorem alpha_mul_rpow_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (y : ℝ) :
    α * wfun y ^ (α - 1) ≤ α :=
  mul_le_of_le_one_right h0 (Real.rpow_le_one_of_one_le_of_nonpos (one_le_wfun y) (by linarith))

theorem mass_density_lower {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (y : ℝ) :
    1 - α ≤ 1 - α * wfun y ^ (α - 1) := by
  linarith [alpha_mul_rpow_le h0 h1 y]

theorem PhiDeriv_pos {α : ℝ} (h0 : 0 ≤ α) (y : ℝ) : 0 < PhiDeriv α y := by
  unfold PhiDeriv
  have hW := mul_nonneg h0 (Real.rpow_pos_of_pos (wfun_pos y) (α - 1)).le
  have hE := Real.exp_pos (2 * y)
  exact div_pos (by linarith) (by linarith)

theorem PhiDeriv_lt_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (y : ℝ) : PhiDeriv α y < 1 := by
  unfold PhiDeriv
  have hW := alpha_mul_rpow_le h0 h1.le y
  have hE := Real.exp_pos (2 * y)
  rw [div_lt_one (show (0 : ℝ) < 1 + Real.exp (2 * y) by linarith)]
  linarith

theorem PhiDeriv2_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (y : ℝ) : 0 < PhiDeriv2 α y := by
  unfold PhiDeriv2
  refine div_pos ?_ (by positivity)
  have hA : 0 ≤ 1 - α * wfun y ^ (α - 1) := by linarith [alpha_mul_rpow_le h0.le h1.le y]
  have hB : 0 < α * (1 - α) * wfun y ^ (α - 2) :=
    mul_pos (mul_pos h0 (by linarith)) (Real.rpow_pos_of_pos (wfun_pos y) _)
  have hC : 0 ≤ 2 * Real.exp (2 * y) * (1 - α * wfun y ^ (α - 1)) :=
    mul_nonneg (by positivity) hA
  linarith

theorem deriv_Phi (α : ℝ) : deriv (Phi α) = PhiDeriv α :=
  funext fun y => (hasDerivAt_Phi α y).deriv

theorem strictConvexOn_Phi {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : StrictConvexOn ℝ univ (Phi α) := by
  apply StrictMono.strictConvexOn_univ_of_deriv
  · exact continuous_iff_continuousAt.2 fun y => (hasDerivAt_Phi α y).continuousAt
  · rw [deriv_Phi]
    apply strictMono_of_deriv_pos
    intro y
    rw [(hasDerivAt_PhiDeriv α y).deriv]
    exact PhiDeriv2_pos h0 h1 y

theorem tendsto_wfun_atBot : Tendsto wfun atBot atTop := by
  refine tendsto_atTop_mono (fun y => ?_)
    (tendsto_atTop_add_const_left atBot 1 tendsto_neg_atBot_atTop)
  have h := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.exp (2 * y) by linarith [Real.exp_pos (2 * y)])
  unfold wfun gfun
  linarith

theorem tendsto_PhiDeriv_atBot {α : ℝ} (h1 : α < 1) : Tendsto (PhiDeriv α) atBot (𝓝 0) := by
  have he : Tendsto (fun y : ℝ => Real.exp (2 * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
  have hw : Tendsto (fun y => wfun y ^ (α - 1)) atBot (𝓝 0) := by
    rw [show α - 1 = -(1 - α) by ring]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_wfun_atBot
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (𝓝 1) := tendsto_const_nhds
  have h := (he.add (hw.const_mul α)).div (hone.add he) (by norm_num)
  rw [show ((0 : ℝ) + α * 0) / (1 + 0) = 0 by simp] at h
  exact h

theorem tendsto_PhiDeriv_atTop {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    Tendsto (PhiDeriv α) atTop (𝓝 1) := by
  have he : Tendsto (fun y : ℝ => 1 + Real.exp (2 * y)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos))
  have hlow : Tendsto (fun y : ℝ => 1 - (1 + Real.exp (2 * y))⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp he).const_sub 1
    rw [sub_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun y => ?_)
    (fun y => (PhiDeriv_lt_one h0 h1 y).le)
  have hD : 0 < 1 + Real.exp (2 * y) := by positivity
  have hW := mul_nonneg h0 (Real.rpow_pos_of_pos (wfun_pos y) (α - 1)).le
  show 1 - (1 + Real.exp (2 * y))⁻¹ ≤ PhiDeriv α y
  unfold PhiDeriv
  rw [le_div_iff₀ hD, sub_mul, inv_mul_cancel₀ hD.ne']
  linarith

theorem Phi_one (y : ℝ) : Phi 1 y = y - 1 := by
  unfold Phi wfun gfun
  rw [Real.rpow_one]
  ring

theorem PhiDeriv_one (y : ℝ) : PhiDeriv 1 y = 1 := by
  unfold PhiDeriv
  rw [sub_self, Real.rpow_zero, mul_one, add_comm]
  exact div_self (by positivity)

theorem tendsto_PhiDeriv_one_atBot : Tendsto (PhiDeriv 1) atBot (𝓝 1) := by
  have h : PhiDeriv 1 = fun _ => 1 := funext PhiDeriv_one
  rw [h]
  exact tendsto_const_nhds

/-! ### The Dirichlet energy threshold at `α = 1/2` -/

theorem continuous_uDeriv (α : ℝ) : Continuous (uDeriv α) := by
  have h1 : Continuous fun y => α * wfun y ^ (α - 1) :=
    continuous_const.mul (continuous_wfun.rpow_const fun y => Or.inl (wfun_pos y).ne')
  have h2 : Continuous fun y : ℝ => 1 + Real.exp (2 * y) := by fun_prop
  exact h1.div h2 fun y => (show (1 : ℝ) + Real.exp (2 * y) ≠ 0 by positivity)

theorem continuous_energyDensity (α : ℝ) : Continuous (energyDensity α) := by
  show Continuous fun t => (uDeriv α (1 - t)) ^ 2
  exact ((continuous_uDeriv α).comp (by fun_prop : Continuous fun t : ℝ => 1 - t)).pow 2

theorem energyDensity_bounds {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {t : ℝ} (ht : 1 ≤ t) :
    (α * 2 ^ (α - 1) / 2) ^ 2 * t ^ (2 * α - 2) ≤ energyDensity α t ∧
      energyDensity α t ≤ α ^ 2 * t ^ (2 * α - 2) := by
  have ht0 : 0 < t := by linarith
  have hE0 : 0 < Real.exp (2 * (1 - t)) := Real.exp_pos _
  have hE1 : Real.exp (2 * (1 - t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hL0 : 0 ≤ Real.log (1 + Real.exp (2 * (1 - t))) := Real.log_nonneg (by linarith)
  have hL1 : Real.log (1 + Real.exp (2 * (1 - t))) ≤ Real.exp (2 * (1 - t)) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Real.exp (2 * (1 - t)) by linarith)
    linarith
  have hw : wfun (1 - t) = t + Real.log (1 + Real.exp (2 * (1 - t))) / 2 := by
    unfold wfun gfun
    ring
  have hwlo : t ≤ wfun (1 - t) := by rw [hw]; linarith
  have hwhi : wfun (1 - t) ≤ 2 * t := by rw [hw]; linarith
  have hP : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos ht0 _
  have hup : wfun (1 - t) ^ (α - 1) ≤ t ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos ht0 hwlo (by linarith)
  have hlo : (2 * t) ^ (α - 1) ≤ wfun (1 - t) ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos (wfun_pos _) hwhi (by linarith)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0.le] at hlo
  have h2 : 0 < (2 : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos two_pos _
  have hD : 0 < 1 + Real.exp (2 * (1 - t)) := by linarith
  have hsq : (t ^ (α - 1)) ^ 2 = t ^ (2 * α - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1
    push_cast
    ring
  have hu_up : uDeriv α (1 - t) ≤ α * t ^ (α - 1) := by
    unfold uDeriv
    rw [div_le_iff₀ hD]
    have e1 := mul_le_mul_of_nonneg_left hup h0.le
    have e2 : 0 ≤ α * t ^ (α - 1) * Real.exp (2 * (1 - t)) :=
      mul_nonneg (mul_nonneg h0.le hP.le) hE0.le
    nlinarith
  have hK : 0 < α * 2 ^ (α - 1) / 2 := div_pos (mul_pos h0 h2) two_pos
  have hK0 : 0 ≤ α * 2 ^ (α - 1) / 2 * t ^ (α - 1) := (mul_pos hK hP).le
  have hu_lo : α * 2 ^ (α - 1) / 2 * t ^ (α - 1) ≤ uDeriv α (1 - t) := by
    unfold uDeriv
    rw [le_div_iff₀ hD]
    have e1 := mul_le_mul_of_nonneg_left hlo h0.le
    have e2 : 0 ≤ α * 2 ^ (α - 1) / 2 * t ^ (α - 1) * (1 - Real.exp (2 * (1 - t))) :=
      mul_nonneg hK0 (by linarith)
    nlinarith
  constructor
  · have h := pow_le_pow_left₀ hK0 hu_lo 2
    unfold energyDensity
    calc (α * 2 ^ (α - 1) / 2) ^ 2 * t ^ (2 * α - 2)
        = (α * 2 ^ (α - 1) / 2 * t ^ (α - 1)) ^ 2 := by rw [mul_pow, hsq]
      _ ≤ _ := h
  · have h := pow_le_pow_left₀ (le_trans hK0 hu_lo) hu_up 2
    unfold energyDensity
    calc (uDeriv α (1 - t)) ^ 2 ≤ (α * t ^ (α - 1)) ^ 2 := h
      _ = α ^ 2 * t ^ (2 * α - 2) := by rw [mul_pow, hsq]

theorem dirichlet_integrable_iff {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IntegrableOn (energyDensity α) (Ioi 1) ↔ α < 1 / 2 := by
  have hmeas : AEStronglyMeasurable (energyDensity α) (volume.restrict (Ioi (1 : ℝ))) :=
    (continuous_energyDensity α).aestronglyMeasurable
  have hnn : ∀ t, 0 ≤ energyDensity α t := fun t => sq_nonneg _
  constructor
  · intro h
    have hK : 0 < (α * 2 ^ (α - 1) / 2) ^ 2 :=
      pow_pos (div_pos (mul_pos h0 (Real.rpow_pos_of_pos two_pos _)) two_pos) 2
    have hg : IntegrableOn (fun t : ℝ => t ^ (2 * α - 2)) (Ioi 1) := by
      refine Integrable.mono' (Integrable.div_const h ((α * 2 ^ (α - 1) / 2) ^ 2))
        (measurable_id.pow_const _).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
      have hpos : 0 ≤ t ^ (2 * α - 2) := Real.rpow_nonneg (by linarith) _
      rw [Real.norm_eq_abs, abs_of_nonneg hpos, le_div_iff₀ hK]
      have := (energyDensity_bounds h0 h1 ht1).1
      linarith
    have := (integrableOn_Ioi_rpow_iff one_pos).1 hg
    linarith
  · intro h
    have hg : IntegrableOn (fun t : ℝ => α ^ 2 * t ^ (2 * α - 2)) (Ioi 1) :=
      Integrable.const_mul ((integrableOn_Ioi_rpow_iff one_pos).2 (by linarith)) _
    refine Integrable.mono' hg hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact (energyDensity_bounds h0 h1 (le_of_lt ht)).2

/-! ### Barrier estimates (Lemma 3(1) and Theorem 2, Steps 2–4) -/

theorem green_identity (z ζ : ℂ) :
    Complex.normSq (1 - (starRingEnd ℂ) ζ * z) - Complex.normSq (z - ζ) =
      (1 - Complex.normSq z) * (1 - Complex.normSq ζ) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem green_annulus_bound {z ζ : ℂ} {δ : ℝ} (hz : ‖z‖ ≤ 1 / 2) (hζ1 : 1 - δ ≤ ‖ζ‖)
    (hζ2 : ‖ζ‖ < 1) (hδ : δ < 1 / 4) :
    0 ≤ Real.log (Complex.normSq (1 - (starRingEnd ℂ) ζ * z) / Complex.normSq (z - ζ)) / 2 ∧
      Real.log (Complex.normSq (1 - (starRingEnd ℂ) ζ * z) / Complex.normSq (z - ζ)) / 2 ≤
        16 * δ := by
  have hid := green_identity z ζ
  have hδ0 : 0 < δ := by linarith
  have hnz : Complex.normSq z ≤ 1 / 4 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hnz0 : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  have hnζ1 : Complex.normSq ζ ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have hnζ2 : 1 - Complex.normSq ζ ≤ 2 * δ := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have hsep : 1 / 4 ≤ ‖z - ζ‖ := by
    have := norm_sub_norm_le ζ z
    rw [norm_sub_rev] at this
    linarith
  have hd : 1 / 16 ≤ Complex.normSq (z - ζ) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  have hd0 : 0 < Complex.normSq (z - ζ) := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = (1 - Complex.normSq z) * (1 - Complex.normSq ζ) /
      Complex.normSq (z - ζ) := ⟨_, rfl⟩
  have hratio : Complex.normSq (1 - (starRingEnd ℂ) ζ * z) / Complex.normSq (z - ζ) = 1 + X := by
    have hN : Complex.normSq (1 - (starRingEnd ℂ) ζ * z) =
        Complex.normSq (z - ζ) + (1 - Complex.normSq z) * (1 - Complex.normSq ζ) := by linarith
    rw [hN, add_div, div_self hd0.ne', hX]
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hd0.le
  have hX1 : X ≤ 32 * δ := by
    rw [hX, div_le_iff₀ hd0]
    have e1 := mul_le_mul (by linarith : 1 - Complex.normSq z ≤ 1) hnζ2 (by linarith) zero_le_one
    have e2 := mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 32 * δ)
    linarith
  rw [hratio]
  constructor
  · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + X)
    linarith
  · have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + X)
    linarith

theorem three_circles {M : ℝ → ℝ} {a b A B x : ℝ} (hab : a < b) (hM : ConvexOn ℝ (Icc a b) M)
    (ha : M a ≤ A) (hb : M b ≤ B) (hx : x ∈ Icc a b) :
    (b - a) * M x ≤ (b - x) * A + (x - a) * B := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hs : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) hba.le
  have ht : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) hba.le
  have hc : (b - a) * (b - a)⁻¹ = 1 := mul_inv_cancel₀ hba.ne'
  have hst : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hba.ne']
    ring
  have key := hM.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hs ht hst
  simp only [smul_eq_mul] at key
  have hx' : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
    linear_combination (x : ℝ) * hc
  rw [hx'] at key
  have e1 := mul_le_mul_of_nonneg_left ha hs
  have e2 := mul_le_mul_of_nonneg_left hb ht
  have e3 := mul_le_mul_of_nonneg_left key hba.le
  have e4 : (b - a) * ((b - x) / (b - a) * A + (x - a) / (b - a) * B) =
      (b - x) * A + (x - a) * B := by
    linear_combination ((b - x) * A + (x - a) * B) * hc
  have e5 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hba.le
  have e6 : (b - a) * ((b - x) / (b - a) * M a + (x - a) / (b - a) * M b) ≤
      (b - a) * ((b - x) / (b - a) * A + (x - a) / (b - a) * B) := e5
  linarith

theorem lambdaStar_le {L A b : ℝ} (hb : b < L) (hL : 4 * A + 5 * b ≤ L) :
    (L + A) / (L - b) ≤ 5 / 4 := by
  rw [div_le_iff₀ (sub_pos.2 hb)]
  linarith

theorem slope_le_lambdaStar {L C1 Lp A b : ℝ} (hb : b < L) (hA : -Lp ≤ A) :
    (L + C1 - A) / (L - b) ≤ (L + C1 + Lp) / (L - b) :=
  div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hb).le

theorem barrier_slope_bounds {ε lam t1 t2 : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 16) (hl0 : 0 ≤ lam)
    (hl : lam ≤ 5 / 4) (ht1 : t1 ∈ Icc (0 : ℝ) 1) (ht2 : t2 ∈ Icc (0 : ℝ) 1)
    (hlink : 0 < t2 → t1 = 1) :
    0 ≤ (2 - 4 * ε) * t1 - lam * t2 ∧ (2 - 4 * ε) * t1 - lam * t2 ≤ 2 := by
  obtain ⟨h10, h11⟩ := ht1
  obtain ⟨h20, h21⟩ := ht2
  have p1 := mul_nonneg hl0 h20
  have p2 := mul_nonneg hl0 (sub_nonneg.2 h21)
  have p3 := mul_nonneg (sub_nonneg.2 hl) h20
  rcases h20.eq_or_lt with h | h
  · subst h
    constructor <;> nlinarith
  · have := hlink h
    subst this
    constructor <;> nlinarith

theorem slope_sq_le_four {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) : s ^ 2 ≤ 4 := by
  nlinarith

theorem levi_three_term (f2 a2 G2 P Q t1 t2 : ℝ) :
    ((1 - t1) * f2 + t2 * P) * ((1 - t1) * a2 + t1 * G2 + t2 * Q) - t2 ^ 2 * (P * Q) =
      (1 - t1) * f2 * ((1 - t1) * a2 + t1 * G2) + t2 * ((1 - t1) * a2 + t1 * G2) * P +
        t2 * (1 - t1) * f2 * Q := by
  ring

theorem levi_three_term_nonneg {f2 a2 G2 P Q t1 t2 : ℝ} (hf : 0 ≤ f2) (ha : 0 ≤ a2) (hG : 0 ≤ G2)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ht1 : t1 ∈ Icc (0 : ℝ) 1) (ht2 : 0 ≤ t2) :
    0 ≤ ((1 - t1) * f2 + t2 * P) * ((1 - t1) * a2 + t1 * G2 + t2 * Q) - t2 ^ 2 * (P * Q) := by
  rw [levi_three_term]
  have h1 : 0 ≤ 1 - t1 := by linarith [ht1.2]
  have hH : 0 ≤ (1 - t1) * a2 + t1 * G2 := add_nonneg (mul_nonneg h1 ha) (mul_nonneg ht1.1 hG)
  have e1 := mul_nonneg (mul_nonneg h1 hf) hH
  have e2 := mul_nonneg (mul_nonneg ht2 hH) hP
  have e3 := mul_nonneg (mul_nonneg (mul_nonneg ht2 h1) hf) hQ
  linarith

theorem quadratic_term_bounds {ε r ρ2 : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hρ : 0 ≤ ρ2) :
    -2 * ε ≤ 4 * ε / r ^ 2 * (ρ2 - r ^ 2 / 2) ∧
      (ρ2 ≤ r ^ 2 / 4 → 4 * ε / r ^ 2 * (ρ2 - r ^ 2 / 2) ≤ -ε) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hc : r ^ 2 * (r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hr2.ne'
  have hsplit : 4 * ε / r ^ 2 * (ρ2 - r ^ 2 / 2) = 4 * ε * ρ2 / r ^ 2 - 2 * ε := by
    linear_combination (-(2 * ε)) * hc
  have hq : 0 ≤ 4 * ε * ρ2 / r ^ 2 := div_nonneg (mul_nonneg (by linarith) hρ) hr2.le
  rw [hsplit]
  refine ⟨by linarith, fun h => ?_⟩
  have : 4 * ε * ρ2 / r ^ 2 ≤ ε := by
    rw [div_le_iff₀ hr2]
    nlinarith
  linarith

theorem barrier_interior_reversal {f Φ Pk Gr q ε : ℝ} (hε : 0 < ε) (hdec : f - Φ = Pk + Gr + q)
    (hP : Pk ≤ ε / 4) (hG : Gr ≤ ε / 4) (hq : q ≤ -ε) : f ≤ Φ - ε / 2 ∧ f < Φ := by
  constructor <;> linarith

theorem barrier_exclusion {f Φ Pk Gr q ε a lam ell ψ : ℝ} (hdec : f - Φ = Pk + Gr + q)
    (hP : 0 ≤ Pk) (hG : 0 ≤ Gr) (hq : -2 * ε ≤ q) (ha : 4 * ε + lam * ell ≤ a)
    (hψ : ψ ≤ Φ + ε + lam * ell) : ψ + ε ≤ f + a := by
  linarith

theorem barrier_boundary_dominance {f Φk ε a lam ell ψ G Lj C1 ψtop : ℝ} (hf : f = Φk + 2 * ε)
    (ha : lam * ell ≤ a) (hψ : ψ ≤ Φk + ε + lam * ell) (hG : G = Lj + C1 + 1)
    (hψtop : ψtop ≤ Lj + C1) : ψ + ε ≤ f + a ∧ ψtop + 1 ≤ G := by
  constructor <;> linarith

/-! ### Theorem 1: truncations and the vanishing polar mass -/

theorem truncation_difference (φ v j : ℝ) (hv : v ≤ 0) :
    max φ (-j) - max φ (v - j) = min (-v) (max 0 (-j - φ)) := by
  rcases le_total φ (v - j) with h | h
  · rw [max_eq_right (by linarith : φ ≤ -j), max_eq_right h,
      max_eq_right (by linarith : (0 : ℝ) ≤ -j - φ), min_eq_left (by linarith : -v ≤ -j - φ)]
    ring
  · rcases le_total φ (-j) with h' | h'
    · rw [max_eq_right h', max_eq_left h, max_eq_right (by linarith : (0 : ℝ) ≤ -j - φ),
        min_eq_right (by linarith : -j - φ ≤ -v)]
    · rw [max_eq_left h', max_eq_left h, max_eq_left (by linarith : -j - φ ≤ (0 : ℝ)),
        min_eq_right (by linarith : (0 : ℝ) ≤ -v)]
      ring

theorem truncation_difference_bounds (φ v j : ℝ) (hv : v ≤ 0) :
    0 ≤ max φ (-j) - max φ (v - j) ∧ max φ (-j) - max φ (v - j) ≤ -v := by
  rw [truncation_difference φ v j hv]
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

theorem cutoff_pos_iff {φ s : ℝ} (hs : 0 < s) : 0 < max (φ / s + 1) 0 ↔ -s < φ := by
  rw [lt_max_iff, lt_self_iff_false, or_false, div_add_one hs.ne', div_pos_iff_of_pos_right hs]
  constructor <;> intro h <;> linarith

theorem limit_difference_eq_zero {a b : ℕ → ℝ} {L P : ℝ} (ha : Tendsto a atTop (𝓝 L))
    (hb : Tendsto b atTop (𝓝 L)) (hab : Tendsto (fun j => a j - b j) atTop (𝓝 P)) : P = 0 := by
  have h := ha.sub hb
  rw [sub_self] at h
  exact tendsto_nhds_unique hab h

theorem pairing_of_two_potentials {X : Type*} [MeasurableSpace X] (μ : Measure X) (f k : X → ℝ)
    {ε M : ℝ} (hε : ε ≠ 0) (hint1 : Integrable (fun x => -(ε * f x - M) * k x) μ)
    (hint2 : Integrable (fun x => M * k x) μ) (h1 : ∫ x, -(ε * f x - M) * k x ∂μ = 0)
    (h2 : ∫ x, M * k x ∂μ = 0) : ∫ x, f x * k x ∂μ = 0 := by
  have hfun : (fun x => ε * (f x * k x)) = fun x => M * k x - -(ε * f x - M) * k x := by
    funext x
    ring
  have h3 : ∫ x, ε * (f x * k x) ∂μ = 0 := by
    rw [hfun, integral_sub hint2 hint1, h1, h2, sub_zero]
  rw [integral_const_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_left hε

theorem mass_zero_of_vanishing_pairing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {B : Set X} (hB : MeasurableSet B) {h : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hint : Integrable h μ) (hlow : ∀ x, c * B.indicator 1 x ≤ h x) (hzero : ∫ x, h x ∂μ = 0) :
    μ B = 0 := by
  have hI : Integrable (fun x => c * B.indicator (1 : X → ℝ) x) μ :=
    ((integrable_const (1 : ℝ)).indicator hB).const_mul c
  have hmono : ∫ x, c * B.indicator (1 : X → ℝ) x ∂μ ≤ ∫ x, h x ∂μ := integral_mono hI hint hlow
  rw [integral_const_mul, integral_indicator_one hB, hzero] at hmono
  have hr : μ.real B = 0 := le_antisymm (by nlinarith) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top μ B)).1 hr

theorem polar_mass_zero_of_dma {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {B : Set X} (hB : MeasurableSet B) (f k : X → ℝ) {ε M c : ℝ} (hε : ε ≠ 0) (hc : 0 < c)
    (hint1 : Integrable (fun x => -(ε * f x - M) * k x) μ)
    (hint2 : Integrable (fun x => M * k x) μ) (hint : Integrable (fun x => f x * k x) μ)
    (hlow : ∀ x, c * B.indicator 1 x ≤ f x * k x) {a b₁ b₂ : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb₁ : Tendsto b₁ atTop (𝓝 L)) (hb₂ : Tendsto b₂ atTop (𝓝 L))
    (hf₁ : Tendsto (fun j => a j - b₁ j) atTop (𝓝 (∫ x, -(ε * f x - M) * k x ∂μ)))
    (hf₂ : Tendsto (fun j => a j - b₂ j) atTop (𝓝 (∫ x, M * k x ∂μ))) : μ B = 0 :=
  mass_zero_of_vanishing_pairing μ hB hc hint hlow
    (pairing_of_two_potentials μ f k hε hint1 hint2 (limit_difference_eq_zero ha hb₁ hf₁)
      (limit_difference_eq_zero ha hb₂ hf₂))

/-! ### Theorem 2: assembly on the cone `C_p` -/

theorem theorem2_equivalence {DMA Eu Eww : Prop} (h13 : DMA → Eww) (h23 : Eu ↔ Eww)
    (h21 : Eu → DMA) : (DMA ↔ Eu) ∧ (Eu ↔ Eww) :=
  ⟨⟨fun h => h23.2 (h13 h), h21⟩, h23⟩

theorem conical_convex_comb {P Q : Type*} (vp : P → ℝ) (proj : P → Q) (u1 u2 : Q → ℝ) (t : ℝ) :
    (fun x => (1 - t) * (vp x + u1 (proj x)) + t * (vp x + u2 (proj x))) =
      fun x => vp x + ((1 - t) * u1 (proj x) + t * u2 (proj x)) := by
  funext x
  ring

theorem conical_max {P Q : Type*} (vp : P → ℝ) (proj : P → Q) (u w : Q → ℝ) (x : P) :
    max (vp x + u (proj x)) (vp x + w (proj x)) = vp x + max (u (proj x)) (w (proj x)) :=
  max_add_add_left _ _ _

/-! ### Theorem 3: the toric picture -/

theorem legendre_young {α ts t : ℝ} (h0 : 0 < α) (h1 : α < 1) (hts : 0 < ts) (ht : 0 ≤ t) :
    t ^ α - α * ts ^ (α - 1) * t ≤ (1 - α) * ts ^ α := by
  have key := Real.geom_mean_le_arith_mean2_weighted h0.le (by linarith : 0 ≤ 1 - α)
    (div_nonneg ht hts.le) zero_le_one (by ring : α + (1 - α) = 1)
  simp only [Real.one_rpow, mul_one] at key
  rw [Real.div_rpow ht hts.le] at key
  have hpos : 0 < ts ^ α := Real.rpow_pos_of_pos hts α
  rw [div_le_iff₀ hpos] at key
  rw [Real.rpow_sub_one hts.ne']
  have e : (α * (t / ts) + (1 - α)) * ts ^ α = α * (ts ^ α / ts) * t + (1 - α) * ts ^ α := by
    ring
  linarith

theorem legendre_young_eq {α ts : ℝ} (hts : 0 < ts) :
    ts ^ α - α * ts ^ (α - 1) * ts = (1 - α) * ts ^ α := by
  rw [Real.rpow_sub_one hts.ne', mul_assoc, div_mul_cancel₀ _ hts.ne']
  ring

theorem legendre_critical {α η : ℝ} (h1 : α < 1) (h0 : 0 < α) (hη : 0 < η) :
    α * ((α / η) ^ (1 / (1 - α))) ^ (α - 1) = η := by
  have hne : 1 - α ≠ 0 := by linarith
  have hc : (1 - α) * (1 - α)⁻¹ = 1 := mul_inv_cancel₀ hne
  rw [← Real.rpow_mul (div_pos h0 hη).le]
  have he : 1 / (1 - α) * (α - 1) = -1 := by linear_combination (-1 : ℝ) * hc
  rw [he, Real.rpow_neg_one, inv_div]
  have hα : α * α⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  linear_combination η * hα

theorem legendre_value {α η : ℝ} (h0 : 0 < α) (hη : 0 < η) :
    ((α / η) ^ (1 / (1 - α))) ^ α = α ^ (α / (1 - α)) * η ^ (-(α / (1 - α))) := by
  rw [← Real.rpow_mul (div_pos h0 hη).le, show 1 / (1 - α) * α = α / (1 - α) by ring,
    Real.div_rpow h0.le hη.le, Real.rpow_neg hη.le, div_eq_mul_inv]

theorem model_legendre {α η : ℝ} (h0 : 0 < α) (h1 : α < 1) (hη : 0 < η) :
    (∀ y ≤ 1, η * y + (1 - y) ^ α ≤ η + (1 - α) * (α ^ (α / (1 - α)) * η ^ (-(α / (1 - α))))) ∧
      η * (1 - (α / η) ^ (1 / (1 - α))) + (1 - (1 - (α / η) ^ (1 / (1 - α)))) ^ α =
        η + (1 - α) * (α ^ (α / (1 - α)) * η ^ (-(α / (1 - α)))) := by
  have hts : 0 < (α / η) ^ (1 / (1 - α)) := Real.rpow_pos_of_pos (div_pos h0 hη) _
  have hcrit := legendre_critical h1 h0 hη
  have hval := legendre_value h0 hη
  constructor
  · intro y hy
    have h := legendre_young h0 h1 hts (by linarith : (0 : ℝ) ≤ 1 - y)
    rw [hcrit, hval] at h
    linarith
  · have h := legendre_young_eq (α := α) hts
    rw [hcrit, hval] at h
    rw [sub_sub_cancel, hval]
    linarith

theorem separation_direction {ξ η a b : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (hs : ξ + η < 1)
    (hab : a ≠ 0 ∨ b ≠ 0) (h0 : 0 ≤ a * ξ + b * η) (h2 : b ≤ a * ξ + b * η) : 0 < a ∧ b < a := by
  have ha : 0 < a := by
    by_contra hna
    replace hna := not_lt.mp hna
    rcases le_or_gt b 0 with hb | hb
    · have ha0 : a = 0 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      rcases hab with h | h
      · exact h ha0
      · exact h hb0
    · nlinarith
  refine ⟨ha, ?_⟩
  by_contra hnb
  replace hnb := not_lt.mp hnb
  nlinarith

theorem tendsto_fixed_point {x y : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hxy : Tendsto (fun j => x j - y j) atTop atTop) :
    Tendsto (fun j => Real.exp (-x j)) atTop (𝓝 0) ∧
      Tendsto (fun j => Real.exp (y j - x j)) atTop (𝓝 0) := by
  refine ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp hx, ?_⟩
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hxy).congr fun j => ?_
  simp only [Function.comp_apply, neg_sub]

theorem gradient_unbounded {gx gy vq : ℕ → ℝ} {dx dy C : ℝ} (hvq : Tendsto vq atTop atTop)
    (hsupp : ∀ j, vq j - C ≤ gx j * dx + gy j * dy) :
    Tendsto (fun j => |gx j| + |gy j|) atTop atTop := by
  have hK : 0 < |dx| + |dy| + 1 := by positivity
  refine tendsto_atTop_mono (fun j => ?_)
    ((tendsto_atTop_add_const_right atTop (-C) hvq).atTop_div_const hK)
  have h1 : gx j * dx ≤ |gx j| * (|dx| + |dy| + 1) :=
    calc gx j * dx ≤ |gx j * dx| := le_abs_self _
      _ = |gx j| * |dx| := abs_mul _ _
      _ ≤ |gx j| * (|dx| + |dy| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg dy]) (abs_nonneg _)
  have h2 : gy j * dy ≤ |gy j| * (|dx| + |dy| + 1) :=
    calc gy j * dy ≤ |gy j * dy| := le_abs_self _
      _ = |gy j| * |dy| := abs_mul _ _
      _ ≤ |gy j| * (|dx| + |dy| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg dx]) (abs_nonneg _)
  rw [div_le_iff₀ hK]
  have := hsupp j
  nlinarith

theorem necessity_sign {ν I : Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε) (hν : ∀ m, 0 ≤ ν m)
    (hI : ∀ m, 0 ≤ I m) {k : Fin 3} (hk : 0 < ν k) (hIk : 0 < I k) :
    -ε * ∑ m, ν m * I m < 0 := by
  have hpos : 0 < ∑ m, ν m * I m :=
    Finset.sum_pos' (fun m _ => mul_nonneg (hν m) (hI m)) ⟨k, Finset.mem_univ k, mul_pos hk hIk⟩
  nlinarith

theorem toric_mass_split (c : ℝ) :
    2 * (1 / 2 * 1 * c) = c ∧ 2 * (1 / 2 * (1 - c) * 1) = 1 - c ∧
      2 * (1 / 2 * 1 * c) + 2 * (1 / 2 * (1 - c) * 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ### Theorem 1 on a non-`E(ω, ω)` toric model -/

theorem example_line_integral : ∫ u in (0 : ℝ)..1, u * (1 - 2 * u) = -1 / 6 := by
  have hF : ∀ x, HasDerivAt (fun u : ℝ => u ^ 2 / 2 - 2 * u ^ 3 / 3) (x * (1 - 2 * x)) x := by
    intro x
    have h := ((hasDerivAt_pow 2 x).div_const 2).sub (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)
    refine h.congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring1
  have hc : Continuous fun u : ℝ => u * (1 - 2 * u) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hc.intervalIntegrable _ _)]
  norm_num

theorem example_limit_value (c ε : ℝ) :
    c * (2 * ε * ∫ u in (0 : ℝ)..1, u * (1 - 2 * u)) = -(c * ε) / 3 := by
  rw [example_line_integral]
  ring

end

end ComanGuedjZeriahiComplexMongeAmpere
