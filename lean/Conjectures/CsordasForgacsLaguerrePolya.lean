import Mathlib

/-!
# Csordas–Forgács Problem 40: `sum k^s z^k / (k!)^m` lies in `LP+` for `m >= 30`

G. Csordas and T. Forgács, *Multiplier sequences, classes of generalized Bessel functions and
open problems*, J. Math. Anal. Appl. 433 (2016) 1369–1389, Problem 40: is it true that for every
`s > 0` there is `m` such that `f_{s,m}(z) = sum_{k >= 1} k^s z^k / (k!)^m` lies in the
Laguerre–Pólya class `LP+`?

The answer is yes, uniformly: `f_{s,m}` is in `LP+` for every real `s > 0` and every integer
`m >= 30`, and all of its zeros are real, simple and nonpositive. Equivalently, by the Pólya–Schur
theorem, `(k^s / (k!)^(m-1))_k` is a multiplier sequence for every `s > 0` and `m >= 30`.

## What is proved here

* `f s m` is entire for `s >= 0`, `m >= 1` (`f_differentiable`), and the Euler operator
  `z d/dz` acts on coefficients as `s -> s + 1` (`coeff_add_nat`).
* Regime I of the zero count, for `m >= 30`, `0 <= alpha <= 1` and `1 <= N <= m / 3`, at radius
  `R_N = (N + 1/2)^m`:
  the term `a_N R_N^N` strictly dominates the sum of all other terms (`regimeI_tsum_lt`); on the
  circle `|z| = R_N` this is the Rouché hypothesis `|f(z) - a_N z^N| < |a_N z^N|`
  (`regimeI_rouche`); on the negative axis `(-1)^N f(-R_N) > 0` (`regimeI_sign`); and the real
  function `x -> f(x)` has at least `m / 3` distinct zeros in `(-R_{m/3}, 0]`
  (`regimeI_real_zeros`).
* The Binet-kernel inequality behind the bound `|mu(v)| <= 1 / (24 Re v)` for the symmetric
  Stirling remainder: `(6 - x^2) sinh x <= 6 x` for `x >= 0` (`sinh_kernel_bound`), hence
  `0 < 1/u - 1/(2 sinh(u/2)) <= u/24` for `u > 0` (`binet_kernel_bounds`).
* The complex-number steps of Regime II: phase coherence gives `|S1 + S2| >= |S1|`
  (`norm_le_norm_add_of_re_nonneg`), the separated case gives `|S1 + S2| >= 0.97 |S1|`
  (`norm_add_ge_of_small`), the error budget `0.2 + 0.2 + 0.012 + 0.00003 < 0.43 * 0.97` turns the
  four contour estimates into `|f - h| < 0.43 |h|` (`regimeII_budget`), and the endpoint argument is
  forced to be `N pi` (`arg_lock`).
* Laguerre's theorem for polynomials (via Gauss–Lucas): if all roots of `P` lie in `(-inf, 0]`
  then so do all roots of `X * P'` (`euler_operator_nonpos_roots`).
* The Turán inequalities `gamma_k^2 >= gamma_{k-1} gamma_{k+1}` for `gamma_k = k^s / (k!)^m`, a
  necessary condition for the multiplier-sequence conclusion (`turan_inequality`).
* The target statement (`LPplus`, `UniformAnswer`, `Problem40`) and the implication
  `UniformAnswer -> Problem40`.

## Scope

Not formalized here (proved in `paper.tex`, checked numerically in `verify.py`): the Abel–Plana
representation `f = J1 + J2 + R+ + R-` on the circle `|z| = K^m`; Binet's integral formula for the
symmetric Stirling remainder and the resulting bounds on `mu` and `mu'`; the steepest-descent
estimate `|J - S| <= 0.2 |S|` and the remainder bounds `|R+| <= 0.012 |S1|`,
`|R-| <= 0.00003 |S1|`; the phase function `Phi` and the radii `K_N`; Rouché's theorem and the
argument principle; Hadamard factorization of entire functions of order `< 1`; and the transfer of
`LP+` membership along `z d/dz` for entire functions. In particular `UniformAnswer` is stated but
not proved in Lean.
-/

namespace CsordasForgacsLaguerrePolya

open Finset Real Polynomial

/-! ## Coefficients and the series -/

/-- `coeff s m k = k^s / (k!)^m` for `k >= 1` and `coeff s m 0 = 0` (convention `0^s = 0`). -/
noncomputable def coeff (s : ℝ) (m k : ℕ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) ^ s / (k.factorial : ℝ) ^ m

theorem coeff_zero (s : ℝ) (m : ℕ) : coeff s m 0 = 0 := by simp [coeff]

theorem coeff_of_ne_zero (s : ℝ) (m : ℕ) {k : ℕ} (hk : k ≠ 0) :
    coeff s m k = (k : ℝ) ^ s / (k.factorial : ℝ) ^ m := by simp [coeff, hk]

theorem coeff_nonneg (s : ℝ) (m k : ℕ) : 0 ≤ coeff s m k := by
  unfold coeff
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)

theorem coeff_pos (s : ℝ) (m : ℕ) {k : ℕ} (hk : k ≠ 0) : 0 < coeff s m k := by
  rw [coeff_of_ne_zero s m hk]
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  exact div_pos (Real.rpow_pos_of_pos hk' _) (by positivity)

/-- The Euler operator `z d/dz` multiplies the `k`-th coefficient by `k`: `s -> s + 1`. -/
theorem coeff_succ_exponent (s : ℝ) (m k : ℕ) : coeff (s + 1) m k = k * coeff s m k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff]
  · have hk0 : k ≠ 0 := hk.ne'
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
    rw [coeff_of_ne_zero _ _ hk0, coeff_of_ne_zero _ _ hk0, Real.rpow_add_one hkR]
    ring

/-- `(z d/dz)^n` maps the coefficients of `f_{s,m}` to those of `f_{s+n,m}`. -/
theorem coeff_add_nat (s : ℝ) (m k n : ℕ) : coeff (s + n) m k = (k : ℝ) ^ n * coeff s m k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show s + ((n + 1 : ℕ) : ℝ) = (s + n) + 1 by push_cast; ring, coeff_succ_exponent, ih]
    ring

theorem coeff_le (s : ℝ) (hs : 0 ≤ s) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    coeff s m k ≤ ((2 : ℝ) ^ s) ^ k / (k.factorial : ℝ) := by
  have hfac : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff]
  · rw [coeff_of_ne_zero _ _ hk.ne']
    have h1 : (k : ℝ) ^ s ≤ ((2 : ℝ) ^ s) ^ k := by
      have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
      calc (k : ℝ) ^ s ≤ ((2 : ℝ) ^ k) ^ s := Real.rpow_le_rpow (Nat.cast_nonneg _) hk2 hs
        _ = ((2 : ℝ) ^ s) ^ k := by
          rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
            mul_comm]
    have h2 : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ m := by
      calc (k.factorial : ℝ) = (k.factorial : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hfac hm
    calc (k : ℝ) ^ s / (k.factorial : ℝ) ^ m ≤ ((2 : ℝ) ^ s) ^ k / (k.factorial : ℝ) ^ m :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ ((2 : ℝ) ^ s) ^ k / k.factorial :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2

theorem summable_coeff_mul_pow {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun k => coeff s m k * r ^ k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (coeff_nonneg s m k) (pow_nonneg hr k))
    (fun k => ?_) (Real.summable_pow_div_factorial ((2 : ℝ) ^ s * r))
  calc coeff s m k * r ^ k ≤ ((2 : ℝ) ^ s) ^ k / k.factorial * r ^ k :=
        mul_le_mul_of_nonneg_right (coeff_le s hs hm k) (pow_nonneg hr k)
    _ = ((2 : ℝ) ^ s * r) ^ k / k.factorial := by rw [mul_pow]; ring

/-- `f_{s,m}(z) = sum_{k >= 1} k^s z^k / (k!)^m` on `ℂ`. -/
noncomputable def f (s : ℝ) (m : ℕ) (z : ℂ) : ℂ := ∑' k, (coeff s m k : ℂ) * z ^ k

/-- The restriction of `f_{s,m}` to the real line. -/
noncomputable def fReal (s : ℝ) (m : ℕ) (x : ℝ) : ℝ := ∑' k, coeff s m k * x ^ k

theorem norm_term (s : ℝ) (m k : ℕ) (z : ℂ) :
    ‖(coeff s m k : ℂ) * z ^ k‖ = coeff s m k * ‖z‖ ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (coeff_nonneg s m k)]

theorem summable_norm_terms {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    Summable (fun k => ‖(coeff s m k : ℂ) * z ^ k‖) := by
  simp_rw [norm_term]
  exact summable_coeff_mul_pow hs hm (norm_nonneg z)

/-- The series converges absolutely on `ℂ` and defines an entire function. -/
theorem f_differentiable {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 1 ≤ m) :
    Differentiable ℂ (f s m) := by
  have hrad : (FormalMultilinearSeries.ofScalars ℂ (fun k => (coeff s m k : ℂ))).radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ (fun r => ?_)
    have h := summable_coeff_mul_pow hs hm (r := (r : ℝ)) r.coe_nonneg
    refine h.congr (fun k => ?_)
    simp only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_of_nonneg (coeff_nonneg s m k)]
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ (fun k => (coeff s m k : ℂ))).radius := by
    rw [hrad]; simp
  have hfps :=
    (FormalMultilinearSeries.ofScalars ℂ (fun k => (coeff s m k : ℂ))).hasFPowerSeriesOnBall hpos
  have heq : f s m = (FormalMultilinearSeries.ofScalars ℂ (fun k => (coeff s m k : ℂ))).sum := by
    funext z
    simp only [f, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  intro z
  rw [heq]
  refine (hfps.analyticAt_of_mem ?_).differentiableAt
  rw [hrad]
  exact Metric.mem_eball.mpr (edist_lt_top _ _)

theorem fReal_zero (s : ℝ) (m : ℕ) : fReal s m 0 = 0 := by
  have h : ∀ k, coeff s m k * (0 : ℝ) ^ k = 0 := by
    intro k
    rcases k with _ | k
    · simp [coeff]
    · simp
  simp [fReal, h]

theorem fReal_continuousOn {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (fReal s m) (Set.Icc (-R) R) := by
  show ContinuousOn (fun x => ∑' k, coeff s m k * x ^ k) _
  refine continuousOn_tsum (fun k => (continuous_const.mul (continuous_pow k)).continuousOn)
    (summable_coeff_mul_pow hs hm hR) (fun k x hx => ?_)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (coeff_nonneg s m k), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1, hx.2⟩) k) (coeff_nonneg s m k)

/-! ## Regime I: single-term dominance at `R_N = (N + 1/2)^m`, `1 <= N <= m/3` -/

/-- `T_k = a_k R_N^k` with `R_N = (N + 1/2)^m`. -/
noncomputable def term (α : ℝ) (m N k : ℕ) : ℝ := coeff α m k * (((N : ℝ) + 1 / 2) ^ m) ^ k

theorem term_nonneg (α : ℝ) (m N k : ℕ) : 0 ≤ term α m N k :=
  mul_nonneg (coeff_nonneg α m k) (by positivity)

theorem term_pos (α : ℝ) (m N : ℕ) {k : ℕ} (hk : k ≠ 0) : 0 < term α m N k :=
  mul_pos (coeff_pos α m hk) (by positivity)

theorem term_succ_eq (α : ℝ) (m N : ℕ) {k : ℕ} (hk : k ≠ 0) :
    term α m N (k + 1) =
      (((k : ℝ) + 1) ^ α / (k : ℝ) ^ α) * (((N : ℝ) + 1 / 2) / ((k : ℝ) + 1)) ^ m *
        term α m N k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have _hkα : (k : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hkR α).ne'
  have _hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have _hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold term
  rw [coeff_of_ne_zero _ _ (Nat.succ_ne_zero k), coeff_of_ne_zero _ _ hk, Nat.factorial_succ,
    div_pow]
  push_cast
  generalize (N : ℝ) + 1 / 2 = c
  rw [mul_pow]
  field_simp
  ring

theorem term_succ_le (α : ℝ) (hα1 : α ≤ 1) (m N : ℕ) {k : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) :
    term α m N (k + 1) ≤
      (1 + 1 / (N : ℝ)) * ((2 * (N : ℝ) + 1) / (2 * N + 2)) ^ m * term α m N k := by
  have hk : k ≠ 0 := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have _hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNkR : (N : ℝ) ≤ k := by exact_mod_cast hNk
  rw [term_succ_eq α m N hk]
  have hX : ((k : ℝ) + 1) ^ α / (k : ℝ) ^ α ≤ 1 + 1 / (N : ℝ) := by
    rw [← Real.div_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hkR.le α]
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) / k := by rw [le_div_iff₀ hkR]; linarith
    calc (((k : ℝ) + 1) / k) ^ α ≤ (((k : ℝ) + 1) / k) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 hα1
      _ = 1 + 1 / (k : ℝ) := by rw [Real.rpow_one, add_div, div_self hkR.ne']
      _ ≤ 1 + 1 / (N : ℝ) := by gcongr
  have hY : (((N : ℝ) + 1 / 2) / ((k : ℝ) + 1)) ^ m ≤ ((2 * (N : ℝ) + 1) / (2 * N + 2)) ^ m := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hNkR) (by positivity : (0 : ℝ) ≤ 2 * N + 1)]
  have hX0 : 0 ≤ ((k : ℝ) + 1) ^ α / (k : ℝ) ^ α := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul hX hY (by positivity) (by positivity))
    (term_nonneg α m N k)

theorem term_le_succ (α : ℝ) (hα0 : 0 ≤ α) (m N : ℕ) {k : ℕ} (hkN : k + 1 ≤ N) :
    term α m N k ≤ ((2 * (N : ℝ)) / (2 * N + 1)) ^ m * term α m N (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [term, coeff_zero, zero_mul]
    exact mul_nonneg (by positivity) (term_nonneg α m N 1)
  have hk0 : k ≠ 0 := hk.ne'
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkN' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
  rw [term_succ_eq α m N hk0]
  have hX : 1 ≤ ((k : ℝ) + 1) ^ α / (k : ℝ) ^ α := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hkR α), one_mul]
    exact Real.rpow_le_rpow hkR.le (by linarith) hα0
  have hY : (1 : ℝ) ≤
      ((2 * (N : ℝ)) / (2 * N + 1)) ^ m * (((N : ℝ) + 1 / 2) / ((k : ℝ) + 1)) ^ m := by
    rw [← mul_pow]
    apply one_le_pow₀
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hkN' (by positivity : (0 : ℝ) ≤ 2 * N + 1)]
  have hT := term_nonneg α m N k
  have hprod : 1 ≤ ((2 * (N : ℝ)) / (2 * N + 1)) ^ m * (((N : ℝ) + 1 / 2) / ((k : ℝ) + 1)) ^ m *
      (((k : ℝ) + 1) ^ α / (k : ℝ) ^ α) := by
    have := mul_le_mul hY hX zero_le_one (by positivity)
    linarith
  calc term α m N k = 1 * term α m N k := (one_mul _).symm
    _ ≤ ((2 * (N : ℝ)) / (2 * N + 1)) ^ m * (((N : ℝ) + 1 / 2) / ((k : ℝ) + 1)) ^ m *
        (((k : ℝ) + 1) ^ α / (k : ℝ) ^ α) * term α m N k := mul_le_mul_of_nonneg_right hprod hT
    _ = _ := by ring

theorem exp_bound_right : Real.exp (-(64 / 55)) ≤ 1 / 3 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.add_one_le_exp (9 / 55 : ℝ)
  have h3 : Real.exp (64 / 55) = Real.exp 1 * Real.exp (9 / 55) := by
    rw [← Real.exp_add]; norm_num
  have h4 : (3 : ℝ) ≤ Real.exp (64 / 55) := by
    rw [h3]; nlinarith [Real.exp_pos 1, Real.exp_pos (9 / 55)]
  have h5 : Real.exp (-(64 / 55)) * Real.exp (64 / 55) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-(64 / 55))]

theorem exp_bound_left : Real.exp (-(10 / 7)) ≤ 3 / 10 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 / 7 by norm_num)
  have h5 : Real.exp (-(10 / 7)) * Real.exp (10 / 7) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-(10 / 7))]

/-- `1 - x <= exp(-x)`, raised to the `m`-th power. -/
theorem one_sub_pow_le_exp {x : ℝ} (hx0 : 0 ≤ 1 - x) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m * x)) := by
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ m ≤ Real.exp (-x) ^ m := pow_le_pow_left₀ hx0 h m
    _ = Real.exp (-(m * x)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Right ratio: `T_{k+1} <= T_k / 3` for `k >= N`. -/
theorem rho_right {m N : ℕ} (hm : 30 ≤ m) (hN : 1 ≤ N) (hNm : 3 * N ≤ m) :
    (1 + 1 / (N : ℝ)) * ((2 * (N : ℝ) + 1) / (2 * N + 2)) ^ m ≤ 1 / 3 := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hNmR : 3 * (N : ℝ) ≤ m := by exact_mod_cast hNm
  have hq0 : 0 ≤ (2 * (N : ℝ) + 1) / (2 * N + 2) := by positivity
  rcases le_or_gt N 4 with h4 | h5
  · have h4R : (N : ℝ) ≤ 4 := by exact_mod_cast h4
    have hq : (2 * (N : ℝ) + 1) / (2 * N + 2) ≤ 9 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hpow : ((2 * (N : ℝ) + 1) / (2 * N + 2)) ^ m ≤ (9 / 10 : ℝ) ^ 30 :=
      calc ((2 * (N : ℝ) + 1) / (2 * N + 2)) ^ m ≤ (9 / 10 : ℝ) ^ m := pow_le_pow_left₀ hq0 hq m
        _ ≤ (9 / 10 : ℝ) ^ 30 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hc : 1 + 1 / (N : ℝ) ≤ 2 := by
      have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hNR
      linarith
    have h930 : (9 / 10 : ℝ) ^ 30 ≤ 1 / 6 := by norm_num
    nlinarith [pow_nonneg hq0 m]
  · have h5R : (5 : ℝ) ≤ N := by exact_mod_cast h5
    have hc : 1 + 1 / (N : ℝ) ≤ Real.exp (1 / 5) := by
      have h1 : 1 / (N : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5R
      linarith [Real.add_one_le_exp (1 / (N : ℝ)), Real.exp_le_exp.mpr h1]
    have hq : (2 * (N : ℝ) + 1) / (2 * N + 2) = 1 - 1 / (2 * N + 2) := by
      rw [one_sub_div (by positivity : (2 * (N : ℝ) + 2) ≠ 0)]; congr 1; ring
    have hpow : ((2 * (N : ℝ) + 1) / (2 * N + 2)) ^ m ≤ Real.exp (-(15 / 11)) := by
      rw [hq]
      refine (one_sub_pow_le_exp (by rw [← hq]; exact hq0) m).trans (Real.exp_le_exp.mpr ?_)
      have : (15 : ℝ) / 11 ≤ m * (1 / (2 * N + 2)) := by
        rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    calc (1 + 1 / (N : ℝ)) * ((2 * (N : ℝ) + 1) / (2 * N + 2)) ^ m
        ≤ Real.exp (1 / 5) * Real.exp (-(15 / 11)) :=
          mul_le_mul hc hpow (pow_nonneg hq0 m) (Real.exp_pos _).le
      _ = Real.exp (-(64 / 55)) := by rw [← Real.exp_add]; norm_num
      _ ≤ 1 / 3 := exp_bound_right

/-- Left ratio: `T_k <= (3/10) T_{k+1}` for `k < N`. -/
theorem rho_left {m N : ℕ} (hm : 30 ≤ m) (hNm : 3 * N ≤ m) :
    ((2 * (N : ℝ)) / (2 * N + 1)) ^ m ≤ 3 / 10 := by
  have hmR : (30 : ℝ) ≤ m := by exact_mod_cast hm
  have hNmR : 3 * (N : ℝ) ≤ m := by exact_mod_cast hNm
  have hq : (2 * (N : ℝ)) / (2 * N + 1) = 1 - 1 / (2 * N + 1) := by
    rw [one_sub_div (by positivity : (2 * (N : ℝ) + 1) ≠ 0)]; congr 1; ring
  have hq0 : 0 ≤ 1 - 1 / (2 * (N : ℝ) + 1) := by
    rw [← hq]; positivity
  rw [hq]
  refine (one_sub_pow_le_exp hq0 m).trans ((Real.exp_le_exp.mpr ?_).trans exp_bound_left)
  have : (10 : ℝ) / 7 ≤ m * (1 / (2 * N + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  linarith

theorem term_right_tail {α : ℝ} (hα1 : α ≤ 1) {m N : ℕ} (hm : 30 ≤ m) (hN : 1 ≤ N)
    (hNm : 3 * N ≤ m) (j : ℕ) : term α m N (j + N) ≤ (1 / 3 : ℝ) ^ j * term α m N N := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := term_succ_le α hα1 m N (k := j + N) hN (by omega)
    have hr := rho_right hm hN hNm
    rw [show j + 1 + N = j + N + 1 by omega]
    calc term α m N (j + N + 1)
        ≤ (1 + 1 / (N : ℝ)) * ((2 * (N : ℝ) + 1) / (2 * N + 2)) ^ m * term α m N (j + N) := h
      _ ≤ 1 / 3 * term α m N (j + N) :=
          mul_le_mul_of_nonneg_right hr (term_nonneg α m N _)
      _ ≤ 1 / 3 * ((1 / 3 : ℝ) ^ j * term α m N N) := by gcongr
      _ = (1 / 3 : ℝ) ^ (j + 1) * term α m N N := by ring

theorem term_left_tail {α : ℝ} (hα0 : 0 ≤ α) {m N : ℕ} (hm : 30 ≤ m) (hNm : 3 * N ≤ m) :
    ∀ d, d ≤ N → term α m N (N - d) ≤ (3 / 10 : ℝ) ^ d * term α m N N := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h := term_le_succ α hα0 m N (k := N - (d + 1)) (by omega)
    rw [show N - (d + 1) + 1 = N - d by omega] at h
    have hr := rho_left hm hNm
    calc term α m N (N - (d + 1))
        ≤ ((2 * (N : ℝ)) / (2 * N + 1)) ^ m * term α m N (N - d) := h
      _ ≤ 3 / 10 * term α m N (N - d) := mul_le_mul_of_nonneg_right hr (term_nonneg α m N _)
      _ ≤ 3 / 10 * ((3 / 10 : ℝ) ^ d * term α m N N) := by gcongr; exact ih (by omega)
      _ = (3 / 10 : ℝ) ^ (d + 1) * term α m N N := by ring

theorem summable_term {α : ℝ} (hα0 : 0 ≤ α) {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    Summable (term α m N) :=
  summable_coeff_mul_pow hα0 hm (by positivity)

/-- **Lemma 1 (Regime I).** `sum_{k != N} T_k < T_N`, written as `sum_k T_k < 2 T_N`. -/
theorem regimeI_tsum_lt {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {m N : ℕ} (hm : 30 ≤ m)
    (hN : 1 ≤ N) (hNm : 3 * N ≤ m) :
    ∑' k, term α m N k < 2 * term α m N N := by
  have hsum := summable_term hα0 (by omega : 1 ≤ m) N
  have hTN := term_pos α m N (k := N) (by omega)
  rw [← hsum.sum_add_tsum_nat_add N]
  have hright : ∑' j, term α m N (j + N) ≤ 3 / 2 * term α m N N := by
    have hg : Summable (fun j : ℕ => (1 / 3 : ℝ) ^ j * term α m N N) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    calc ∑' j, term α m N (j + N) ≤ ∑' j : ℕ, (1 / 3 : ℝ) ^ j * term α m N N :=
          ((summable_nat_add_iff N).mpr hsum).tsum_le_tsum
            (fun j => term_right_tail hα1 hm hN hNm j) hg
      _ = 3 / 2 * term α m N N := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hleft : ∑ k ∈ range N, term α m N k ≤ 3 / 7 * term α m N N := by
    calc ∑ k ∈ range N, term α m N k
        ≤ ∑ k ∈ range N, (3 / 10 : ℝ) ^ (N - k) * term α m N N := by
          apply Finset.sum_le_sum
          intro k hk
          have hkN : k < N := Finset.mem_range.mp hk
          have h := term_left_tail hα0 hm hNm (N - k) (by omega)
          rwa [Nat.sub_sub_self hkN.le] at h
      _ = (∑ j ∈ range N, (3 / 10 : ℝ) ^ (j + 1)) * term α m N N := by
          rw [← Finset.sum_mul]
          congr 1
          rw [← Finset.sum_range_reflect (fun j => (3 / 10 : ℝ) ^ (j + 1)) N]
          apply Finset.sum_congr rfl
          intro k hk
          have hkN : k < N := Finset.mem_range.mp hk
          show (3 / 10 : ℝ) ^ (N - k) = (3 / 10 : ℝ) ^ (N - 1 - k + 1)
          congr 1
          omega
      _ ≤ 3 / 7 * term α m N N := by
          refine mul_le_mul_of_nonneg_right ?_ hTN.le
          have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 10) (by norm_num)
          calc ∑ j ∈ range N, (3 / 10 : ℝ) ^ (j + 1)
              = 3 / 10 * ∑ j ∈ range N, (3 / 10 : ℝ) ^ j := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            _ ≤ 3 / 10 * ∑' j : ℕ, (3 / 10 : ℝ) ^ j := by
                gcongr
                exact hg.sum_le_tsum _ (fun j _ => by positivity)
            _ = 3 / 7 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Rouché hypothesis on `|z| = R_N`: `|f(z) - a_N z^N| < |a_N z^N|`. -/
theorem regimeI_rouche {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {m N : ℕ} (hm : 30 ≤ m)
    (hN : 1 ≤ N) (hNm : 3 * N ≤ m) (z : ℂ) (hz : ‖z‖ = ((N : ℝ) + 1 / 2) ^ m) :
    ‖f α m z - (coeff α m N : ℂ) * z ^ N‖ < ‖(coeff α m N : ℂ) * z ^ N‖ := by
  have hm1 : 1 ≤ m := by omega
  have hsum := summable_term hα0 hm1 N
  have hf : HasSum (fun k => (coeff α m k : ℂ) * z ^ k) (f α m z) :=
    (Summable.of_norm (summable_norm_terms hα0 hm1 z)).hasSum
  have hd := hf.sub (hasSum_ite_eq N ((coeff α m N : ℂ) * z ^ N))
  have hg : HasSum (fun k => term α m N k - if k = N then term α m N N else 0)
      (∑' k, term α m N k - term α m N N) :=
    hsum.hasSum.sub (hasSum_ite_eq N (term α m N N))
  have hb : ∀ k, ‖(coeff α m k : ℂ) * z ^ k -
      (if k = N then (coeff α m N : ℂ) * z ^ N else 0)‖ ≤
      term α m N k - if k = N then term α m N N else 0 := by
    intro k
    by_cases hk : k = N
    · subst hk; simp
    · simp only [hk, ↓reduceIte, sub_zero]
      rw [norm_term, hz]
      exact le_rfl
  have h1 := hd.norm_le_of_bounded hg hb
  have h2 := regimeI_tsum_lt hα0 hα1 hm hN hNm
  have h3 : ‖(coeff α m N : ℂ) * z ^ N‖ = term α m N N := by rw [norm_term, hz]; rfl
  rw [h3]
  linarith

/-- `(-1)^N f(-R_N) > 0`. -/
theorem regimeI_sign {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {m N : ℕ} (hm : 30 ≤ m)
    (hN : 1 ≤ N) (hNm : 3 * N ≤ m) :
    0 < (-1 : ℝ) ^ N * fReal α m (-(((N : ℝ) + 1 / 2) ^ m)) := by
  have hm1 : 1 ≤ m := by omega
  have hsum := summable_term hα0 hm1 N
  set u : ℕ → ℝ := fun k => (-1 : ℝ) ^ (N + k) * term α m N k with hu
  have hterm : ∀ k, (-1 : ℝ) ^ N * (coeff α m k * (-(((N : ℝ) + 1 / 2) ^ m)) ^ k) = u k := by
    intro k
    simp only [hu, term]
    rw [neg_pow, pow_add]
    ring
  have husum : Summable u := by
    refine Summable.of_norm_bounded hsum (fun k => ?_)
    simp only [hu]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (term_nonneg α m N k)]
  have hfu : (-1 : ℝ) ^ N * fReal α m (-(((N : ℝ) + 1 / 2) ^ m)) = ∑' k, u k := by
    rw [fReal, ← tsum_mul_left]
    exact tsum_congr hterm
  have hpos : ∀ k, 0 ≤ u k + term α m N k := by
    intro k
    simp only [hu]
    rcases neg_one_pow_eq_or ℝ (N + k) with h | h <;> rw [h] <;>
      linarith [term_nonneg α m N k]
  have hNN : (-1 : ℝ) ^ (N + N) = 1 := by rw [← two_mul, pow_mul]; norm_num
  have huN : u N + term α m N N = 2 * term α m N N := by
    simp only [hu, hNN]
    ring
  have hle : 2 * term α m N N ≤ ∑' k, (u k + term α m N k) := by
    rw [← huN]
    exact (husum.add hsum).le_tsum N (fun k _ => hpos k)
  have hsplit : ∑' k, (u k + term α m N k) = ∑' k, u k + ∑' k, term α m N k :=
    husum.tsum_add hsum
  have h2 := regimeI_tsum_lt hα0 hα1 hm hN hNm
  rw [hfu]
  linarith

theorem exists_zero_of_mul_neg {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) (h : g a * g b < 0) : ∃ x ∈ Set.Ioo a b, g x = 0 := by
  rcases lt_or_gt_of_ne (show g a ≠ 0 by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h)
    with ha | ha
  · have hb : 0 < g b := by
      by_contra hb; have hb' := not_lt.mp hb; nlinarith
    exact intermediate_value_Ioo hab hg ⟨ha, hb⟩
  · have hb : g b < 0 := by
      by_contra hb; have hb' := not_lt.mp hb; nlinarith
    exact intermediate_value_Ioo' hab hg ⟨hb, ha⟩

/-- Regime I radii `R_j = (j + 1/2)^m`. -/
noncomputable def radI (m j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) ^ m

theorem radI_pos (m j : ℕ) : 0 < radI m j := by unfold radI; positivity

theorem radI_mono (m : ℕ) {i j : ℕ} (hij : i ≤ j) : radI m i ≤ radI m j := by
  unfold radI
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact pow_le_pow_left₀ (by positivity) (by linarith) m

theorem radI_lt (m : ℕ) (hm : 1 ≤ m) (j : ℕ) : radI m j < radI m (j + 1) := by
  unfold radI
  push_cast
  exact pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)

/-- Consecutive Regime I radii carry opposite signs, giving a zero in between. -/
theorem regimeI_zero_between {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {m j : ℕ} (hm : 30 ≤ m)
    (hj : 1 ≤ j) (hjm : 3 * (j + 1) ≤ m) :
    ∃ x ∈ Set.Ioo (-radI m (j + 1)) (-radI m j), fReal α m x = 0 := by
  have hm1 : 1 ≤ m := by omega
  have s1 := regimeI_sign hα0 hα1 hm hj (by omega : 3 * j ≤ m)
  have s2 := regimeI_sign hα0 hα1 hm (N := j + 1) (by omega) hjm
  push_cast at s2
  have hlt := radI_lt m hm1 j
  have hcont : ContinuousOn (fReal α m) (Set.Icc (-radI m (j + 1)) (-radI m j)) :=
    (fReal_continuousOn hα0 hm1 (radI_pos m (j + 1)).le).mono
      (Set.Icc_subset_Icc le_rfl (by linarith [radI_pos m j, radI_pos m (j + 1)]))
  refine exists_zero_of_mul_neg (by linarith) hcont ?_
  unfold radI
  push_cast
  rcases neg_one_pow_eq_or ℝ j with h | h
  · rw [pow_succ, h] at s2; rw [h] at s1; nlinarith
  · rw [pow_succ, h] at s2; rw [h] at s1; nlinarith

/-- **Regime I real zeros.** For `m >= 30` and `0 <= alpha <= 1`, `x -> f_{alpha,m}(x)` has at
least `m / 3` distinct zeros in `(-R_{m/3}, 0]`: `0` and one in each `(-R_{j+1}, -R_j)`. -/
theorem regimeI_real_zeros {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {m : ℕ} (hm : 30 ≤ m) :
    ∃ x : Fin (m / 3) → ℝ, StrictAnti x ∧
      ∀ i, -radI m (m / 3) < x i ∧ x i ≤ 0 ∧ fReal α m (x i) = 0 := by
  have hex : ∀ j : ℕ, ∃ y : ℝ, (1 ≤ j → j + 1 ≤ m / 3 →
      (y ∈ Set.Ioo (-radI m (j + 1)) (-radI m j) ∧ fReal α m y = 0)) := by
    intro j
    by_cases h : 1 ≤ j ∧ j + 1 ≤ m / 3
    · obtain ⟨y, hy, hy0⟩ := regimeI_zero_between hα0 hα1 hm h.1 (by omega)
      exact ⟨y, fun _ _ => ⟨hy, hy0⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using hex
  refine ⟨fun i => if (i : ℕ) = 0 then 0 else y i, ?_, ?_⟩
  · intro i i' hii'
    have hii : (i : ℕ) < i' := hii'
    have hi'3 := i'.isLt
    have hi' : 1 ≤ (i' : ℕ) := by omega
    have hy' := hy i' hi' (by omega)
    simp only [show (i' : ℕ) ≠ 0 by omega, ↓reduceIte]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte]
      linarith [hy'.1.2, radI_pos m i']
    · simp only [hi, ↓reduceIte]
      have hyi := hy i (by omega) (by omega)
      have hmono := radI_mono m (show (i : ℕ) + 1 ≤ i' by omega)
      linarith [hy'.1.2, hyi.1.1]
  · intro i
    have hi3 := i.isLt
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte]
      exact ⟨by linarith [radI_pos m (m / 3)], le_rfl, fReal_zero α m⟩
    · simp only [hi, ↓reduceIte]
      have hyi := hy i (by omega) (by omega)
      have hmono := radI_mono m (show (i : ℕ) + 1 ≤ m / 3 by omega)
      exact ⟨by linarith [hyi.1.1], by linarith [hyi.1.2, radI_pos m i], hyi.2⟩

/-! ## Binet kernel inequality (Lemma 2) -/

/-- `(6 - x^2) sinh x <= 6 x` for `x >= 0`, from the Taylor series of `sinh`. -/
theorem sinh_kernel_bound {x : ℝ} (hx : 0 ≤ x) : (6 - x ^ 2) * Real.sinh x ≤ 6 * x := by
  have hs := Real.hasSum_sinh x
  have hs1 := (hasSum_nat_add_iff' 1).mpr hs
  have e1 : ∑ i ∈ range 1, x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) = x := by simp
  rw [e1] at hs1
  have hd := (hs.mul_left (x ^ 2)).sub (hs1.mul_left 6)
  have hnn : ∀ n : ℕ, 0 ≤ x ^ 2 * (x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) -
      6 * (x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ)) := by
    intro n
    have _hF : (0 : ℝ) < ((2 * n + 1).factorial : ℝ) := by positivity
    have hfac : ((2 * (n + 1) + 1).factorial : ℝ) =
        (2 * n + 3) * ((2 * n + 2) * ((2 * n + 1).factorial : ℝ)) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    rw [hfac]
    have hpow : x ^ (2 * (n + 1) + 1) = x ^ 2 * x ^ (2 * n + 1) := by ring
    rw [hpow]
    have key : x ^ 2 * (x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) -
        6 * (x ^ 2 * x ^ (2 * n + 1) /
          ((2 * n + 3) * ((2 * n + 2) * ((2 * n + 1).factorial : ℝ)))) =
        x ^ 2 * x ^ (2 * n + 1) * (4 * (n : ℝ) ^ 2 + 10 * n) /
          ((2 * n + 3) * ((2 * n + 2) * ((2 * n + 1).factorial : ℝ))) := by
      field_simp
      ring
    rw [key]
    positivity
  have h0 : 0 ≤ x ^ 2 * Real.sinh x - 6 * (Real.sinh x - x) :=
    hasSum_le (fun n => hnn n) hasSum_zero hd
  nlinarith

/-- The Binet kernel for `log Gamma(v + 1/2)`: `0 < 1/u - 1/(2 sinh(u/2)) <= u/24` for `u > 0`. -/
theorem binet_kernel_bounds {u : ℝ} (hu : 0 < u) :
    0 < 1 / u - 1 / (2 * Real.sinh (u / 2)) ∧ 1 / u - 1 / (2 * Real.sinh (u / 2)) ≤ u / 24 := by
  have hx : 0 < u / 2 := by positivity
  have hsx : u / 2 < Real.sinh (u / 2) := Real.self_lt_sinh_iff.mpr hx
  have hs : 0 < Real.sinh (u / 2) := Real.sinh_pos_iff.mpr hx
  have hk := sinh_kernel_bound hx.le
  have e : 1 / u - 1 / (2 * Real.sinh (u / 2)) =
      (2 * Real.sinh (u / 2) - u) / (2 * u * Real.sinh (u / 2)) := by
    field_simp
  rw [e]
  constructor
  · apply div_pos <;> nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-! ## Regime II: the complex-number steps -/

/-- If `Re(S1 * conj S2) >= 0` then `|S1| <= |S1 + S2|`. -/
theorem norm_le_norm_add_of_re_nonneg {S1 S2 : ℂ} (h : 0 ≤ (S1 * (starRingEnd ℂ) S2).re) :
    ‖S1‖ ≤ ‖S1 + S2‖ := by
  have e := Complex.normSq_add S1 S2
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at e
  by_contra hc
  have hc' := not_le.mp hc
  nlinarith [mul_self_lt_mul_self (norm_nonneg _) hc', sq_nonneg ‖S2‖]

/-- If `|S2| <= 0.027 |S1|` then `|S1 + S2| >= 0.97 |S1|`. -/
theorem norm_add_ge_of_small {S1 S2 : ℂ} (h : ‖S2‖ ≤ 27 / 1000 * ‖S1‖) :
    97 / 100 * ‖S1‖ ≤ ‖S1 + S2‖ := by
  have h1 : ‖S1‖ ≤ ‖S1 + S2‖ + ‖S2‖ := by
    calc ‖S1‖ = ‖(S1 + S2) + (-S2)‖ := by rw [add_neg_cancel_right]
      _ ≤ ‖S1 + S2‖ + ‖-S2‖ := norm_add_le _ _
      _ = ‖S1 + S2‖ + ‖S2‖ := by rw [norm_neg]
  linarith [norm_nonneg S1]

/-- **Lemma 5(3).** The contour estimates give `|f - (S1 + S2)| < 0.43 |S1 + S2|`. -/
theorem regimeII_budget {fz J1 J2 Rp Rm S1 S2 : ℂ} (hf : fz = J1 + J2 + Rp + Rm)
    (h1 : ‖J1 - S1‖ ≤ 1 / 5 * ‖S1‖) (h2 : ‖J2 - S2‖ ≤ 1 / 5 * ‖S2‖)
    (hp : ‖Rp‖ ≤ 12 / 1000 * ‖S1‖) (hm : ‖Rm‖ ≤ 3 / 100000 * ‖S1‖) (h21 : ‖S2‖ ≤ ‖S1‖)
    (hh : 97 / 100 * ‖S1‖ ≤ ‖S1 + S2‖) (hS : S1 ≠ 0) :
    ‖fz - (S1 + S2)‖ < 43 / 100 * ‖S1 + S2‖ := by
  have hS1 : 0 < ‖S1‖ := norm_pos_iff.mpr hS
  have e : fz - (S1 + S2) = (J1 - S1) + (J2 - S2) + Rp + Rm := by rw [hf]; ring
  have htri : ‖fz - (S1 + S2)‖ ≤ ‖J1 - S1‖ + ‖J2 - S2‖ + ‖Rp‖ + ‖Rm‖ := by
    rw [e]
    calc ‖(J1 - S1) + (J2 - S2) + Rp + Rm‖
        ≤ ‖(J1 - S1) + (J2 - S2) + Rp‖ + ‖Rm‖ := norm_add_le _ _
      _ ≤ ‖(J1 - S1) + (J2 - S2)‖ + ‖Rp‖ + ‖Rm‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖J1 - S1‖ + ‖J2 - S2‖ + ‖Rp‖ + ‖Rm‖ := by gcongr; exact norm_add_le _ _
  linarith

/-- **Step 8.** A real endpoint value whose argument is within `pi/2` of `N pi` has argument
exactly `N pi`. -/
theorem arg_lock {θ η : ℝ} {N k : ℤ} (hθ : θ = N * π + η) (hη : |η| < π / 2)
    (hk : θ = k * π) : k = N := by
  have hpi := Real.pi_pos
  have h : ((k : ℝ) - N) * π = η := by rw [sub_mul]; linarith
  have h2 : |((k : ℝ) - N)| < 1 / 2 := by
    rw [← h, abs_mul, abs_of_pos hpi] at hη
    by_contra hc; have hc' := not_lt.mp hc; nlinarith
  have h3 : |k - N| < 1 := by
    have : |((k - N : ℤ) : ℝ)| < 1 := by push_cast; linarith
    exact_mod_cast this
  have : k - N = 0 := by rw [abs_lt] at h3; omega
  omega

/-! ## Laguerre's theorem for polynomials (Claim 1.2, finite degree) -/

/-- The closed negative real ray in `ℂ`. -/
def negRay : Set ℂ := {z | z.im = 0 ∧ z.re ≤ 0}

theorem convex_negRay : Convex ℝ negRay := by
  intro x hx y hy a b ha hb _hab
  simp only [negRay, Set.mem_ofPred_eq] at hx hy ⊢
  simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, hx.1, hy.1]
  constructor
  · ring
  · nlinarith [hx.2, hy.2]

/-- If every root of `P` lies in `(-inf, 0]`, so does every root of `X * P'`. -/
theorem euler_operator_nonpos_roots (P : ℂ[X]) (hP : 0 < P.degree)
    (hroots : P.rootSet ℂ ⊆ negRay) : (X * derivative P).rootSet ℂ ⊆ negRay := by
  intro z hz
  rw [Polynomial.mem_rootSet] at hz
  obtain ⟨hne, hz⟩ := hz
  rw [map_mul, Polynomial.aeval_X] at hz
  rcases mul_eq_zero.mp hz with h0 | h1
  · subst h0
    simp [negRay]
  · have hP' : derivative P ≠ 0 := by
      intro h; rw [h, mul_zero] at hne; exact hne rfl
    have hmem : z ∈ (derivative P).rootSet ℂ := Polynomial.mem_rootSet.mpr ⟨hP', h1⟩
    exact convexHull_min hroots convex_negRay
      (Polynomial.rootSet_derivative_subset_convexHull_rootSet hP hmem)

/-! ## Turán inequalities -/

/-- `gammaSeq s m k = k! * coeff s (m+1) k = k^s / (k!)^m`: the coefficients of
`f_{s,m+1}` in the normalization `sum gamma_k z^k / k!`. -/
noncomputable def gammaSeq (s : ℝ) (m k : ℕ) : ℝ := (k.factorial : ℝ) * coeff s (m + 1) k

theorem gammaSeq_eq (s : ℝ) (m : ℕ) {k : ℕ} (hk : k ≠ 0) :
    gammaSeq s m k = (k : ℝ) ^ s / (k.factorial : ℝ) ^ m := by
  have _hF : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [gammaSeq, coeff_of_ne_zero _ _ hk, pow_succ]
  field_simp

/-- **Turán inequalities** `gamma_{k+1}^2 >= gamma_k gamma_{k+2}` for `gamma_k = k^s / (k!)^m`. -/
theorem turan_inequality {s : ℝ} (hs : 0 ≤ s) (m k : ℕ) :
    gammaSeq s m k * gammaSeq s m (k + 2) ≤ gammaSeq s m (k + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show gammaSeq s m 0 = 0 by simp [gammaSeq, coeff], zero_mul]
    positivity
  have hk0 : k ≠ 0 := hk.ne'
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [gammaSeq_eq s m hk0, gammaSeq_eq s m (k := k + 2) (by omega),
    gammaSeq_eq s m (k := k + 1) (by omega), div_mul_div_comm, sq, div_mul_div_comm]
  have hF1 : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hF2 : (((k + 2).factorial : ℕ) : ℝ) =
      ((k : ℝ) + 2) * (((k : ℝ) + 1) * (k.factorial : ℝ)) := by
    rw [show k + 2 = (k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  apply div_le_div₀ (by positivity)
  · push_cast
    rw [← Real.mul_rpow (x := (k : ℝ)) (y := (k : ℝ) + 2) hkR.le (by positivity),
      ← Real.mul_rpow (x := (k : ℝ) + 1) (y := (k : ℝ) + 1) (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) hs
  · positivity
  · rw [← mul_pow, ← mul_pow, hF1, hF2]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (sq_nonneg (k.factorial : ℝ))]

/-! ## The target statement -/

/-- Membership in `LP+` (type I, nonnegative coefficients): `phi(z) = c z^p e^{sigma z}
prod_k (1 + y_k z)` with `c >= 0`, `sigma >= 0`, `y_k >= 0` and `sum y_k < infinity`
(a finite product corresponds to `y_k = 0` for large `k`). -/
def LPplus (φ : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∃ p : ℕ, ∃ σ : ℝ, 0 ≤ σ ∧ ∃ y : ℕ → ℝ, (∀ k, 0 ≤ y k) ∧ Summable y ∧
    ∃ P : ℂ → ℂ, (∀ z, HasProd (fun k => 1 + (y k : ℂ) * z) (P z)) ∧
      ∀ z, φ z = c * z ^ p * Complex.exp (σ * z) * P z

/-- Csordas–Forgács Problem 40. -/
def Problem40 : Prop := ∀ s : ℝ, 0 < s → ∃ m : ℕ, 1 ≤ m ∧ LPplus (f s m)

/-- The uniform answer proved in `paper.tex`: every `m >= 30` works for every `s > 0`. -/
def UniformAnswer : Prop := ∀ s : ℝ, 0 < s → ∀ m : ℕ, 30 ≤ m → LPplus (f s m)

theorem uniformAnswer_imp_problem40 (h : UniformAnswer) : Problem40 :=
  fun s hs => ⟨30, by norm_num, h s hs 30 le_rfl⟩

end CsordasForgacsLaguerrePolya
