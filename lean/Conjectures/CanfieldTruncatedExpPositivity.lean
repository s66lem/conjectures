import Mathlib

/-!
# Canfield–Helton–Hughes, Conjecture 3.2 (CDM 21(1) (2026), arXiv:2409.01489)

Let `B_r(x) = e^x - ∑_{k<r} x^k / k!`. Conjecture 3.2 states that for every `r ≥ 1` the power
series of `e^{-x/(r+1)} B_r(x)` has nonnegative coefficients.

We prove, for every `r ≥ 1` and `a : ℝ`:

* `coeff_mul_eq_sum`: the coefficient of `x^n` in `e^{-ax} B_r(x)` is the Cauchy sum
  `∑_{k=r}^{n} (-a)^(n-k) / ((n-k)! k!)`;
* `coeff_eq_integral`: `[x^(r+m)] = (∫_0^1 s^(r-1) (1-a-s)^m ds) / ((r-1)! m!)`;
* `canfield_conjecture_3_2`: all coefficients are nonnegative at `a = 1/(r+1)`;
* `critical_sign_pattern`: the exact zero/positive pattern at `a = 1/(r+1)`;
* `sharp_threshold_iff`: all coefficients are nonnegative iff `a ≤ 1/(r+1)`.

`expNegSeries_eq_rescale` and `B_r_eq` identify the two factors with Mathlib's
`PowerSeries.exp ℝ` (rescaled by `-a`) and `exp ℝ - ∑_{k<r} X^k/k!`.

Proof idea for odd `m` at `a = 1/(r+1)`: with `t = 1/(r+1)` and `h(x) = x^m - t^(m-1) x`,
the mean-zero identity `∫ s^(r-1) (1-t-s) = 0` turns the integral into `∫ s^(r-1) h(1-t-s)`.
Split `[0,1]` at `1-2t` and `1-t` and reflect `[1-t,1]` onto `[1-2t,1-t]` by `s ↦ 2(1-t)-s`.
-/

open Finset
open scoped Nat

namespace CanfieldTruncatedExpPositivity

/-- The power series of `e^{-a x}`. -/
noncomputable def expNegSeries (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (-a) ^ n / (n ! : ℝ)

/-- The power series of `B_r(x) = e^x - ∑_{k<r} x^k / k!`. -/
noncomputable def B_r (r : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n < r then 0 else 1 / (n ! : ℝ)

theorem coeff_expNegSeries (a : ℝ) (n : ℕ) :
    PowerSeries.coeff n (expNegSeries a) = (-a) ^ n / (n ! : ℝ) :=
  PowerSeries.coeff_mk _ _

theorem coeff_B_r (r n : ℕ) :
    PowerSeries.coeff n (B_r r) = if n < r then 0 else 1 / (n ! : ℝ) :=
  PowerSeries.coeff_mk _ _

/-- `expNegSeries a` is Mathlib's exponential series rescaled by `-a`. -/
theorem expNegSeries_eq_rescale (a : ℝ) :
    expNegSeries a = PowerSeries.rescale (-a) (PowerSeries.exp ℝ) := by
  ext n
  simp [coeff_expNegSeries, PowerSeries.coeff_exp, div_eq_mul_inv]

/-- `e^{-ax} e^{ax} = 1`. -/
theorem expNegSeries_mul_expNegSeries_neg (a : ℝ) :
    expNegSeries a * expNegSeries (-a) = 1 := by
  rw [expNegSeries_eq_rescale, expNegSeries_eq_rescale, PowerSeries.exp_mul_exp_eq_exp_add,
    neg_neg, neg_add_cancel, PowerSeries.rescale_zero, RingHom.comp_apply,
    PowerSeries.constantCoeff_exp, map_one]

/-- `expNegSeries (-1)` is Mathlib's exponential series `e^x`. -/
theorem expNegSeries_neg_one : expNegSeries (-1) = PowerSeries.exp ℝ := by
  rw [expNegSeries_eq_rescale, neg_neg, PowerSeries.rescale_one, RingHom.id_apply]

/-- `B_r = e^x - ∑_{k<r} x^k / k!` with Mathlib's exponential series. -/
theorem B_r_eq (r : ℕ) :
    B_r r = PowerSeries.exp ℝ - ∑ k ∈ range r, PowerSeries.monomial k (1 / (k ! : ℝ)) := by
  ext n
  rw [coeff_B_r, map_sub, map_sum]
  simp only [PowerSeries.coeff_monomial, PowerSeries.coeff_exp, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs <;> simp

theorem fact_pos (n : ℕ) : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n

/-- The coefficient of `x^n` in `e^{-ax} B_r(x)` as an explicit Cauchy sum. -/
theorem coeff_mul_eq_sum (a : ℝ) (r n : ℕ) :
    PowerSeries.coeff n (expNegSeries a * B_r r) =
      ∑ k ∈ Ico r (n + 1), (-a) ^ (n - k) / ((n - k)! * k ! : ℝ) := by
  have h1 : PowerSeries.coeff n (expNegSeries a * B_r r) =
      ∑ k ∈ range (n + 1),
        PowerSeries.coeff (n - k) (expNegSeries a) * PowerSeries.coeff k (B_r r) := by
    rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff j (expNegSeries a) * PowerSeries.coeff i (B_r r)) n
  rw [h1, ← Nat.Ico_zero_eq_range]
  simp only [coeff_expNegSeries, coeff_B_r]
  rcases le_or_gt r (n + 1) with h | h
  · rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le r) h,
      Finset.sum_eq_zero (s := Finset.Ico 0 r), zero_add]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [if_neg (show ¬k < r by omega), div_mul_div_comm, mul_one]
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [if_pos hk.2, mul_zero]
  · rw [Finset.Ico_eq_empty_of_le (show n + 1 ≤ r by omega), Finset.sum_empty]
    exact Finset.sum_eq_zero fun k hk => by
      rw [Finset.mem_Ico] at hk
      simp [show k < r by omega]

theorem coeff_eq_zero_of_lt (a : ℝ) {r n : ℕ} (hn : n < r) :
    PowerSeries.coeff n (expNegSeries a * B_r r) = 0 := by
  rw [coeff_mul_eq_sum, Finset.Ico_eq_empty_of_le (show n + 1 ≤ r by omega), Finset.sum_empty]

/-- The coefficient of `x^(r+m)`, reindexed. -/
theorem coeff_add_eq_sum (a : ℝ) (r m : ℕ) :
    PowerSeries.coeff (r + m) (expNegSeries a * B_r r) =
      ∑ j ∈ range (m + 1), (-a) ^ (m - j) / ((m - j)! * (r + j)! : ℝ) := by
  rw [coeff_mul_eq_sum, Finset.sum_Ico_eq_sum_range, show r + m + 1 - r = m + 1 by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show r + m - (r + j) = m - j by omega]

theorem coeff_r_succ (a : ℝ) (r : ℕ) :
    PowerSeries.coeff (r + 1) (expNegSeries a * B_r r) = (1 - a * (r + 1)) / ((r + 1)! : ℝ) := by
  rw [coeff_add_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  have := (fact_pos r).ne'
  norm_num [Nat.factorial_succ]
  field_simp
  ring

/-- Beta integral `∫_0^1 s^p (1-s)^q ds = p! q! / (p+q+1)!`. -/
theorem beta_nat (p q : ℕ) :
    ∫ s in (0 : ℝ)..1, s ^ p * (1 - s) ^ q = (p ! * q ! : ℝ) / ((p + q + 1)! : ℝ) := by
  induction q generalizing p with
  | zero =>
    have := (fact_pos p).ne'
    simp only [pow_zero, mul_one, integral_pow, one_pow, add_zero, Nat.factorial_zero, Nat.cast_one]
    rw [zero_pow (show p + 1 ≠ 0 by omega), sub_zero, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp
  | succ q ih =>
    have e : (fun s : ℝ => s ^ p * (1 - s) ^ (q + 1)) =
        fun s => s ^ p * (1 - s) ^ q - s ^ (p + 1) * (1 - s) ^ q := by
      funext s; ring
    have hi : ∀ a b : ℕ, IntervalIntegrable (fun s : ℝ => s ^ a * (1 - s) ^ b)
        MeasureTheory.volume 0 1 := fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
    rw [e, intervalIntegral.integral_sub (hi p q) (hi (p + 1) q), ih, ih,
      show p + 1 + q + 1 = p + q + 1 + 1 by omega, show p + (q + 1) + 1 = p + q + 1 + 1 by omega,
      Nat.factorial_succ (p + q + 1), Nat.factorial_succ p, Nat.factorial_succ q]
    have := (fact_pos p).ne'
    have := (fact_pos q).ne'
    have := (fact_pos (p + q + 1)).ne'
    push_cast
    field_simp
    ring

/-- Integral representation of the coefficient of `x^(r+m)`. -/
theorem coeff_eq_integral (r : ℕ) (hr : 1 ≤ r) (a : ℝ) (m : ℕ) :
    PowerSeries.coeff (r + m) (expNegSeries a * B_r r) =
      (∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - a - s) ^ m) / ((r - 1)! * m ! : ℝ) := by
  have hint : (∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - a - s) ^ m) =
      ∑ j ∈ range (m + 1),
        (-a) ^ (m - j) * (m.choose j : ℝ) * (((r - 1)! * j ! : ℝ) / ((r + j)! : ℝ)) := by
    have e : (fun s : ℝ => s ^ (r - 1) * (1 - a - s) ^ m) = fun s =>
        ∑ j ∈ range (m + 1), (s ^ (r - 1) * (1 - s) ^ j) * ((-a) ^ (m - j) * (m.choose j : ℝ)) := by
      funext s
      rw [show 1 - a - s = (1 - s) + (-a) by ring, add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_mul_const, beta_nat, show r - 1 + j + 1 = r + j by omega]
      ring
    · exact fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hint, coeff_add_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hc : (m.choose j : ℝ) * j ! * (m - j)! = m ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
  have hc0 : (m.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjm).ne'
  have := (fact_pos (r - 1)).ne'
  have := (fact_pos j).ne'
  have := (fact_pos (m - j)).ne'
  have := (fact_pos (r + j)).ne'
  rw [← hc]
  field_simp

/-! ### Analysis of the integral -/

/-- `h(x) = x^(2k+1) - t^(2k) x`. -/
def hOdd (k : ℕ) (t x : ℝ) : ℝ := x ^ (2 * k + 1) - t ^ (2 * k) * x

theorem hOdd_eq (k : ℕ) (t x : ℝ) : hOdd k t x = x * (x ^ (2 * k) - t ^ (2 * k)) := by
  unfold hOdd; ring

theorem hOdd_neg (k : ℕ) (t x : ℝ) : hOdd k t (-x) = -hOdd k t x := by
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  unfold hOdd
  rw [hodd.neg_pow]
  ring

theorem hOdd_nonneg (k : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : t ≤ x) : 0 ≤ hOdd k t x := by
  rw [hOdd_eq]
  exact mul_nonneg (ht.trans hx) (sub_nonneg.2 (pow_le_pow_left₀ ht hx _))

theorem hOdd_pos (k : ℕ) {t x : ℝ} (ht : 0 < t) (hx : t < x) (hk : 1 ≤ k) : 0 < hOdd k t x := by
  rw [hOdd_eq]
  exact mul_pos (ht.trans hx) (sub_pos.2 (pow_lt_pow_left₀ hx ht.le (by omega)))

theorem hOdd_nonpos (k : ℕ) {t x : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ t) : hOdd k t x ≤ 0 := by
  rw [show hOdd k t x = -(x * (t ^ (2 * k) - x ^ (2 * k))) by rw [hOdd_eq]; ring]
  exact neg_nonpos.2 (mul_nonneg hx0 (sub_nonneg.2 (pow_le_pow_left₀ hx0 hxt _)))

/-- Decomposition of the odd-moment integral using the mean-zero identity and reflection. -/
theorem odd_decomp (r k : ℕ) (t : ℝ)
    (hJ1 : ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - t - s) ^ 1 = 0) :
    ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - t - s) ^ (2 * k + 1) =
      (∫ s in (0 : ℝ)..(1 - 2 * t), s ^ (r - 1) * hOdd k t (1 - t - s)) +
      ∫ s in (1 - 2 * t)..(1 - t),
        (s ^ (r - 1) - (2 * (1 - t) - s) ^ (r - 1)) * hOdd k t (1 - t - s) := by
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun s : ℝ => s ^ (r - 1) * hOdd k t (1 - t - s))
      MeasureTheory.volume x y :=
    fun x y => Continuous.intervalIntegrable (by unfold hOdd; fun_prop) x y
  have h1 : (∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - t - s) ^ (2 * k + 1)) =
      ∫ s in (0 : ℝ)..1, s ^ (r - 1) * hOdd k t (1 - t - s) := by
    have e : (fun s : ℝ => s ^ (r - 1) * hOdd k t (1 - t - s)) = fun s =>
        s ^ (r - 1) * (1 - t - s) ^ (2 * k + 1) - t ^ (2 * k) * (s ^ (r - 1) * (1 - t - s) ^ 1) := by
      funext s; unfold hOdd; ring
    rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hJ1, mul_zero,
      sub_zero]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hrefl : (∫ s in (1 - t)..1, s ^ (r - 1) * hOdd k t (1 - t - s)) =
      ∫ s in (1 - 2 * t)..(1 - t),
        (2 * (1 - t) - s) ^ (r - 1) * hOdd k t (1 - t - (2 * (1 - t) - s)) := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun s : ℝ => s ^ (r - 1) * hOdd k t (1 - t - s)) (2 * (1 - t)),
      show 2 * (1 - t) - (1 - t) = 1 - t by ring, show 2 * (1 - t) - (1 - 2 * t) = 1 by ring]
  have e : (fun s : ℝ => s ^ (r - 1) * hOdd k t (1 - t - s) +
      (2 * (1 - t) - s) ^ (r - 1) * hOdd k t (1 - t - (2 * (1 - t) - s))) =
      fun s => (s ^ (r - 1) - (2 * (1 - t) - s) ^ (r - 1)) * hOdd k t (1 - t - s) := by
    funext s
    rw [show 1 - t - (2 * (1 - t) - s) = -(1 - t - s) by ring, hOdd_neg]
    ring
  have hj : IntervalIntegrable
      (fun s : ℝ => (2 * (1 - t) - s) ^ (r - 1) * hOdd k t (1 - t - (2 * (1 - t) - s)))
      MeasureTheory.volume (1 - 2 * t) (1 - t) :=
    Continuous.intervalIntegrable (by unfold hOdd; fun_prop) _ _
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - 2 * t)) (hi (1 - 2 * t) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1 - 2 * t) (1 - t)) (hi (1 - t) 1),
    hrefl, ← intervalIntegral.integral_add (hi _ _) hj, e]

theorem odd_tail_nonneg (r k : ℕ) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    0 ≤ ∫ s in (1 - 2 * t)..(1 - t),
      (s ^ (r - 1) - (2 * (1 - t) - s) ^ (r - 1)) * hOdd k t (1 - t - s) := by
  refine intervalIntegral.integral_nonneg (by linarith) fun s hs => ?_
  have h1 : s ^ (r - 1) - (2 * (1 - t) - s) ^ (r - 1) ≤ 0 :=
    sub_nonpos.2 (pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) _)
  have h2 : hOdd k t (1 - t - s) ≤ 0 := hOdd_nonpos k (by linarith [hs.2]) (by linarith [hs.1])
  have := mul_nonneg (neg_nonneg.2 h1) (neg_nonneg.2 h2)
  rwa [neg_mul_neg] at this

theorem odd_integral_nonneg (r k : ℕ) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2)
    (hJ1 : ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - t - s) ^ 1 = 0) :
    0 ≤ ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - t - s) ^ (2 * k + 1) := by
  rw [odd_decomp r k t hJ1]
  refine add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun s hs => ?_)
    (odd_tail_nonneg r k ht0 ht)
  exact mul_nonneg (pow_nonneg hs.1 _) (hOdd_nonneg k ht0.le (by linarith [hs.2]))

theorem odd_integral_pos (r k : ℕ) {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 2) (hk : 1 ≤ k)
    (hJ1 : ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - t - s) ^ 1 = 0) :
    0 < ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - t - s) ^ (2 * k + 1) := by
  rw [odd_decomp r k t hJ1]
  refine add_pos_of_pos_of_nonneg
    (intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by unfold hOdd; fun_prop) _ _) (fun s hs => ?_)
      (by linarith)) (odd_tail_nonneg r k ht0 ht.le)
  exact mul_pos (pow_pos hs.1 _) (hOdd_pos k ht0 (by linarith [hs.2]) hk)

theorem odd_integral_r_one (k : ℕ) {t : ℝ} (ht : 1 - 2 * t = 0)
    (hJ1 : ∫ s in (0 : ℝ)..1, s ^ (1 - 1) * (1 - t - s) ^ 1 = 0) :
    ∫ s in (0 : ℝ)..1, s ^ (1 - 1) * (1 - t - s) ^ (2 * k + 1) = 0 := by
  rw [odd_decomp 1 k t hJ1, ht, intervalIntegral.integral_same, zero_add]
  simp

theorem odd_integral_mono (r k : ℕ) {a t : ℝ} (ha : a ≤ t) :
    (∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - t - s) ^ (2 * k + 1)) ≤
      ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - a - s) ^ (2 * k + 1) := by
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
  exact mul_le_mul_of_nonneg_left (hodd.strictMono_pow.monotone (by linarith))
    (pow_nonneg hs.1 _)

theorem even_integral_nonneg (r k : ℕ) (b : ℝ) :
    0 ≤ ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (b - s) ^ (2 * k) :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hs =>
    mul_nonneg (pow_nonneg hs.1 _) ((even_two_mul k).pow_nonneg _)

theorem even_integral_pos (r k : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 < ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (b - s) ^ (2 * k) := by
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun s : ℝ => s ^ (r - 1) * (b - s) ^ (2 * k))
      MeasureTheory.volume x y :=
    fun x y => Continuous.intervalIntegrable (by fun_prop) x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b 1)]
  refine add_pos (intervalIntegral.intervalIntegral_pos_of_pos_on (hi 0 b) (fun s hs => ?_) hb0)
    (intervalIntegral.intervalIntegral_pos_of_pos_on (hi b 1) (fun s hs => ?_) hb1)
  · exact mul_pos (pow_pos hs.1 _) (pow_pos (by linarith [hs.2]) _)
  · exact mul_pos (pow_pos (by linarith [hs.1]) _) ((even_two_mul k).pow_pos (sub_neg.2 hs.1).ne)

/-! ### The critical exponent `a = 1/(r+1)` -/

theorem critical_coeff_r_succ (r : ℕ) :
    PowerSeries.coeff (r + 1) (expNegSeries (1 / (r + 1 : ℝ)) * B_r r) = 0 := by
  rw [coeff_r_succ, one_div_mul_cancel (show (r + 1 : ℝ) ≠ 0 by positivity), sub_self, zero_div]

theorem critical_J1 (r : ℕ) (hr : 1 ≤ r) :
    ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - 1 / (r + 1 : ℝ) - s) ^ 1 = 0 := by
  have h := coeff_eq_integral r hr (1 / (r + 1 : ℝ)) 1
  rw [critical_coeff_r_succ] at h
  exact (div_eq_zero_iff.1 h.symm).resolve_right (mul_pos (fact_pos _) (fact_pos _)).ne'

theorem critical_t_pos (r : ℕ) : 0 < 1 / (r + 1 : ℝ) := by positivity

theorem critical_t_le (r : ℕ) (hr : 1 ≤ r) : 1 / (r + 1 : ℝ) ≤ 1 / 2 := by
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem critical_t_lt (r : ℕ) (hr : 2 ≤ r) : 1 / (r + 1 : ℝ) < 1 / 2 := by
  have : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- All coefficients are nonnegative when `a ≤ 1/(r+1)`. -/
theorem coeff_nonneg_of_le (r : ℕ) (hr : 1 ≤ r) {a : ℝ} (ha : a ≤ 1 / (r + 1 : ℝ)) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (expNegSeries a * B_r r) := by
  rcases lt_or_ge n r with hn | hn
  · exact (coeff_eq_zero_of_lt a hn).ge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [coeff_eq_integral r hr]
  refine div_nonneg ?_ (mul_pos (fact_pos _) (fact_pos _)).le
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact even_integral_nonneg r k (1 - a)
  · exact (odd_integral_nonneg r k (critical_t_pos r) (critical_t_le r hr)
      (critical_J1 r hr)).trans (odd_integral_mono r k ha)

/-- **Canfield–Helton–Hughes, Conjecture 3.2.** For every `r ≥ 1`, all coefficients of the
power series of `e^{-x/(r+1)} B_r(x)` are nonnegative. -/
theorem canfield_conjecture_3_2 (r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (expNegSeries (1 / (r + 1 : ℝ)) * B_r r) :=
  coeff_nonneg_of_le r hr le_rfl n

/-- For `r = 1`, `e^{-x/2}(e^x - 1) = 2 sinh(x/2)`: even coefficients vanish, odd ones are
positive. -/
theorem critical_r_one (n : ℕ) :
    (Even n → PowerSeries.coeff n (expNegSeries (1 / ((1 : ℕ) + 1 : ℝ)) * B_r 1) = 0) ∧
    (Odd n → 0 < PowerSeries.coeff n (expNegSeries (1 / ((1 : ℕ) + 1 : ℝ)) * B_r 1)) := by
  have ht : (1 : ℝ) - 2 * (1 / ((1 : ℕ) + 1 : ℝ)) = 0 := by norm_num
  have hb0 : (0 : ℝ) < 1 - 1 / ((1 : ℕ) + 1 : ℝ) := by norm_num
  have hb1 : (1 : ℝ) - 1 / ((1 : ℕ) + 1 : ℝ) < 1 := by norm_num
  constructor
  · rintro ⟨j, rfl⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact coeff_eq_zero_of_lt _ Nat.one_pos
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [show k + 1 + (k + 1) = 1 + (2 * k + 1) by omega, coeff_eq_integral 1 le_rfl,
      odd_integral_r_one k ht (critical_J1 1 le_rfl), zero_div]
  · rintro ⟨k, rfl⟩
    rw [show 2 * k + 1 = 1 + 2 * k by omega, coeff_eq_integral 1 le_rfl]
    exact div_pos (even_integral_pos 1 k hb0 hb1) (mul_pos (fact_pos _) (fact_pos _))

/-- For `r ≥ 2`, every coefficient of `x^n` with `n ≥ r`, `n ≠ r + 1` is strictly positive. -/
theorem critical_pos (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : r ≤ n) (hn1 : n ≠ r + 1) :
    0 < PowerSeries.coeff n (expNegSeries (1 / (r + 1 : ℝ)) * B_r r) := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [coeff_eq_integral r hr1]
  refine div_pos ?_ (mul_pos (fact_pos _) (fact_pos _))
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have ht := critical_t_le r hr1
    exact even_integral_pos r k (by linarith) (by linarith [critical_t_pos r])
  · exact odd_integral_pos r k (critical_t_pos r) (critical_t_lt r hr) (by omega)
      (critical_J1 r hr1)

/-- **Exact sign pattern at `a = 1/(r+1)`.** -/
theorem critical_sign_pattern (r : ℕ) (hr : 1 ≤ r) :
    (∀ n, n < r → PowerSeries.coeff n (expNegSeries (1 / (r + 1 : ℝ)) * B_r r) = 0) ∧
    PowerSeries.coeff (r + 1) (expNegSeries (1 / (r + 1 : ℝ)) * B_r r) = 0 ∧
    (r = 1 → ∀ n,
      (Even n → PowerSeries.coeff n (expNegSeries (1 / (r + 1 : ℝ)) * B_r r) = 0) ∧
      (Odd n → 0 < PowerSeries.coeff n (expNegSeries (1 / (r + 1 : ℝ)) * B_r r))) ∧
    (2 ≤ r → ∀ n, r ≤ n → n ≠ r + 1 →
      0 < PowerSeries.coeff n (expNegSeries (1 / (r + 1 : ℝ)) * B_r r)) := by
  refine ⟨fun n hn => coeff_eq_zero_of_lt _ hn, critical_coeff_r_succ r, ?_,
    fun h2 => critical_pos r h2⟩
  rintro rfl
  exact critical_r_one

/-- **Sharp threshold.** All coefficients of `e^{-ax} B_r(x)` are nonnegative iff
`a ≤ 1/(r+1)`. -/
theorem sharp_threshold_iff (r : ℕ) (hr : 1 ≤ r) (a : ℝ) :
    (∀ n : ℕ, 0 ≤ PowerSeries.coeff n (expNegSeries a * B_r r)) ↔ a ≤ 1 / (r + 1 : ℝ) := by
  refine ⟨fun h => ?_, fun ha n => coeff_nonneg_of_le r hr ha n⟩
  by_contra hlt
  have h1 : 1 < a * (r + 1) := (div_lt_iff₀ (by positivity)).1 (not_le.1 hlt)
  have h2 := h (r + 1)
  rw [coeff_r_succ] at h2
  have : (1 - a * (r + 1)) / ((r + 1)! : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (fact_pos _)
  linarith

end CanfieldTruncatedExpPositivity
