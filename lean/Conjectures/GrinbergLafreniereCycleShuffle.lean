import Mathlib

/-!
# Grinberg–Lafrenière Conjecture 15.8 (random-to-below shuffle)

D. Grinberg, N. Lafrenière, *The one-sided cycle shuffles in the symmetric group algebra*,
Algebraic Combinatorics 7(2) (2024), doi:10.5802/alco.346, arXiv:2212.06274v4, §15.3.

For the random-to-below shuffle on `n` cards the strong stationary time `τ` satisfies
`E(τ) = ∑_{i=2}^n n / (i (H_n - H_{i-1}))` (Theorem 15.2). Conjecture 15.8 asserts
`E(τ) ≥ n log n + n log log n` for every `n ≥ 2`. This file proves it.

Proof outline (see `results/grinberg-lafreniere-cycle-shuffle/PROOF.md`):
* `core_log_bound`: `-log (1 - t) ≤ t + t² / (2 (1 - t))` for `0 ≤ t < 1`.
* `abel_bound`: telescoping plus Abel summation, with `x_i = H_n - H_{i-1}`.
* `T_bound`: `T ≤ 1/2 - 1/(n-1) + 2 (H_n - 1) / n` from `x_i ≥ (n + 1 - i) / n`.
* `tail`: for `n ≥ 25`, using `log n - 1/2 < H_n - 1 ≤ log n` and `log n / n ≤ 13/100`.
* `finite_range`: `2 ≤ n ≤ 24` by exact rational evaluation and the certificate
  `x ≤ (1 + q/256)^256 ≤ exp q`; the rational sums are evaluated with `decide +kernel`.
-/

namespace GrinbergLafreniereCycleShuffle

open Finset

/-- Harmonic numbers `H k = ∑_{j=1}^k 1/j`. -/
noncomputable def H (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / j

/-- Expected strong stationary time of the random-to-below shuffle (Theorem 15.2). -/
noncomputable def E_tau (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 n, (n : ℝ) / ((i : ℝ) * (H n - H (i - 1)))

/-- `E_tau n / n`. -/
noncomputable def Snorm (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 n, 1 / ((i : ℝ) * (H n - H (i - 1)))

/-- Rational version of `Snorm`, used for the finite range. -/
def Sq (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 2 n, 1 / ((i : ℚ) * (harmonic n - harmonic (i - 1)))

theorem H_eq_harmonic (k : ℕ) : H k = (harmonic k : ℝ) := by
  simp [H, harmonic_eq_sum_Icc]

theorem H_succ (k : ℕ) : H (k + 1) = H k + 1 / ((k : ℝ) + 1) := by
  simp [H_eq_harmonic, harmonic_succ]

theorem H_one : H 1 = 1 := by simp [H]

theorem H_pred (i : ℕ) (hi : 1 ≤ i) : H i = H (i - 1) + 1 / (i : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [H_succ, Nat.add_sub_cancel]
  simp

theorem E_tau_eq (n : ℕ) : E_tau n = n * Snorm n := by
  rw [E_tau, Snorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem Snorm_eq_Sq (n : ℕ) : Snorm n = (Sq n : ℝ) := by
  simp [Snorm, Sq, H_eq_harmonic]

/-! ### The elementary logarithm inequality -/

theorem core_log_bound {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    -Real.log (1 - t) ≤ t + t ^ 2 / (2 * (1 - t)) := by
  have habs : |t| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hf := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hg1 : HasSum (fun n : ℕ => t / 2 * t ^ n) (t / 2 * (1 - t)⁻¹) :=
    (hasSum_geometric_of_lt_one h0 h1).mul_left (t / 2)
  have hg2 : HasSum (fun n : ℕ => if n = 0 then t / 2 else 0) (t / 2) := hasSum_ite_eq 0 (t / 2)
  have hpt : ∀ n : ℕ,
      t ^ (n + 1) / ((n : ℝ) + 1) ≤ t / 2 * t ^ n + (if n = 0 then t / 2 else 0) := by
    intro n
    rcases n with _ | n
    · norm_num
    · rw [if_neg (by omega : n + 1 ≠ 0), add_zero]
      have hp : 0 ≤ t ^ (n + 1 + 1) := pow_nonneg h0 _
      have hc : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have e : t / 2 * t ^ (n + 1) = t ^ (n + 1 + 1) / 2 := by ring
      rw [e]
      exact div_le_div_of_nonneg_left hp (by norm_num) hc
  have hle := hasSum_le hpt hf (hg1.add hg2)
  have hne : (1 : ℝ) - t ≠ 0 := by linarith
  have e : t / 2 * (1 - t)⁻¹ + t / 2 = t + t ^ 2 / (2 * (1 - t)) := by
    field_simp
    ring
  linarith

theorem lemma1 {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    Real.log x - Real.log y ≤ (x - y) / x + (x - y) ^ 2 / (2 * x * y) := by
  have hx : 0 < x := by linarith
  have ht0 : 0 ≤ (x - y) / x := div_nonneg (by linarith) hx.le
  have ht1 : (x - y) / x < 1 := by
    rw [div_lt_one hx]
    linarith
  have h := core_log_bound ht0 ht1
  have e : 1 - (x - y) / x = y / x := by
    rw [sub_div, div_self hx.ne']
    ring
  rw [e, Real.log_div hy.ne' hx.ne'] at h
  have e2 : ((x - y) / x) ^ 2 / (2 * (y / x)) = (x - y) ^ 2 / (2 * x * y) := by
    have := hx.ne'
    have := hy.ne'
    field_simp
  rw [e2] at h
  linarith

theorem step_ineq {i x y : ℝ} (hi : 0 < i) (hy : 0 < y) (hxy : x = y + 1 / i) :
    Real.log x - Real.log y - (1 / y / i - 1 / x / i) / 2 ≤ 1 / (i * x) := by
  have hi' : 0 < 1 / i := one_div_pos.mpr hi
  have hlt : y < x := by linarith
  have hx : 0 < x := by linarith
  have hd : x - y = 1 / i := by linarith
  have hd0 : x - y ≠ 0 := by linarith
  have hi_eq : i = 1 / (x - y) := by rw [hd, one_div_one_div]
  have h := lemma1 hy hlt
  subst hi_eq
  have hx0 := hx.ne'
  have hy0 := hy.ne'
  have e1 : (x - y) / x = 1 / (1 / (x - y) * x) := by
    field_simp
  have e2 : (x - y) ^ 2 / (2 * x * y) = (1 / y / (1 / (x - y)) - 1 / x / (1 / (x - y))) / 2 := by
    field_simp
  linarith

/-! ### Telescoping and Abel summation -/

theorem abel_bound (x : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ i, 2 ≤ i → i < N → x i = x (i + 1) + 1 / (i : ℝ))
    (hpos : ∀ i, 2 ≤ i → i ≤ N → 0 < x i) (m : ℕ) (hm : 2 ≤ m) (hmN : m < N) :
    Real.log (x 2) - Real.log (x (m + 1))
      - (1 / x (m + 1) / (m : ℝ) - 1 / x 2 / 2
        + ∑ i ∈ Finset.Icc 3 m, 1 / x i / ((i : ℝ) * ((i : ℝ) - 1))) / 2
      ≤ ∑ i ∈ Finset.Icc 2 m, 1 / ((i : ℝ) * x i) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have e := hstep 2 le_rfl hmN
    have h := step_ineq (i := ((2 : ℕ) : ℝ)) (x := x 2) (y := x (2 + 1)) (by norm_num)
      (hpos _ (by norm_num) (by omega)) e
    rw [Finset.Icc_self, Finset.sum_singleton,
      Finset.Icc_eq_empty_of_lt (by norm_num : (2 : ℕ) < 3), Finset.sum_empty]
    push_cast at h ⊢
    linarith
  | succ m hm ih =>
    have ih' := ih (by omega)
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h := step_ineq (i := ((m + 1 : ℕ) : ℝ)) (x := x (m + 1)) (y := x (m + 1 + 1))
      (by positivity) (hpos _ (by omega) (by omega)) (hstep (m + 1) (by omega) (by omega))
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1)]
    have hx0 : x (m + 1) ≠ 0 := (hpos _ (by omega) (by omega)).ne'
    have hm0 : (m : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < m).ne'
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have key : 1 / x (m + 1) / (m : ℝ) = 1 / x (m + 1) / ((m + 1 : ℕ) : ℝ)
        + 1 / x (m + 1) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) := by
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
    linarith

/-! ### Harmonic-number estimates -/

theorem H_sub_mul_ge (k : ℕ) (hk : 0 < k) :
    ∀ d : ℕ, (d : ℝ) ≤ (H (k + d) - H k) * ((k : ℝ) + d)
  | 0 => by simp
  | d + 1 => by
    have ih := H_sub_mul_ge k hk d
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hX : 0 ≤ H (k + d) - H k := by
      by_contra hc
      push Not at hc
      have : (H (k + d) - H k) * ((k : ℝ) + d) < 0 := mul_neg_of_neg_of_pos hc (by linarith)
      linarith
    rw [← add_assoc, H_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    have hD : (k : ℝ) + d + 1 ≠ 0 := by positivity
    have e : 1 / ((k : ℝ) + d + 1) * ((k : ℝ) + d + 1) = 1 := by field_simp
    nlinarith [e, hX, ih]

theorem x_lower (n i : ℕ) (h2 : 2 ≤ i) (hin : i ≤ n) :
    (n : ℝ) + 1 - i ≤ (H n - H (i - 1)) * n := by
  have h := H_sub_mul_ge (i - 1) (by omega) (n + 1 - i)
  rw [show i - 1 + (n + 1 - i) = n by omega] at h
  have e2 : ((n + 1 - i : ℕ) : ℝ) = (n : ℝ) + 1 - i := by
    rw [Nat.cast_sub (by omega : i ≤ n + 1), Nat.cast_add, Nat.cast_one]
  have e3 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  rw [e2, e3] at h
  have e4 : (i : ℝ) - 1 + ((n : ℝ) + 1 - i) = n := by ring
  rw [e4] at h
  exact h

theorem x_pos (n i : ℕ) (h2 : 2 ≤ i) (hin : i ≤ n) : 0 < H n - H (i - 1) := by
  have h := x_lower n i h2 hin
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hi : (i : ℝ) ≤ n := by exact_mod_cast hin
  by_contra hc
  push Not at hc
  nlinarith

theorem term_bound {i N z : ℝ} (hi : 1 < i) (hiN : i < N + 1) (hz : N + 1 - i ≤ z * N) :
    1 / z / (i * (i - 1)) ≤ 1 / (i * (i - 1)) + 1 / N * (1 / (i - 1)) + 1 / N * (1 / (N + 1 - i)) := by
  have hN : 0 < N := by linarith
  have hq : 0 < N + 1 - i := by linarith
  have hz0 : 0 < z := by
    by_contra hc
    push Not at hc
    nlinarith
  have hp : 0 < i - 1 := by linarith
  have hi0 : 0 < i := by linarith
  have h1 : 1 / z ≤ N / (N + 1 - i) := by
    rw [div_le_div_iff₀ hz0 hq]
    linarith
  have h2 : 1 / z / (i * (i - 1)) ≤ N / (N + 1 - i) / (i * (i - 1)) :=
    div_le_div_of_nonneg_right h1 (mul_pos hi0 hp).le
  have hN0 := hN.ne'
  have hq0 := hq.ne'
  have hp0 := hp.ne'
  have hi00 := hi0.ne'
  have h3 : 1 / (i * (i - 1)) + 1 / N * (1 / (i - 1)) + 1 / N * (1 / (N + 1 - i))
      - N / (N + 1 - i) / (i * (i - 1)) = 1 / (i * (i - 1) * (N + 1 - i)) := by
    field_simp
    ring
  have h4 : 0 < 1 / (i * (i - 1) * (N + 1 - i)) :=
    div_pos one_pos (mul_pos (mul_pos hi0 hp) hq)
  linarith

theorem sum1 (m : ℕ) (hm : 2 ≤ m) :
    ∑ i ∈ Finset.Icc 3 m, 1 / ((i : ℝ) * ((i : ℝ) - 1)) = 1 / 2 - 1 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (by norm_num : (2 : ℕ) < 3), Finset.sum_empty]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1), ih]
    have hm0 : (m : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      exact (by linarith : (0 : ℝ) < m).ne'
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp
    ring

theorem sum2 (m : ℕ) (hm : 2 ≤ m) :
    ∑ i ∈ Finset.Icc 3 m, 1 / ((i : ℝ) - 1) = H m - 1 - 1 / (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (by norm_num : (2 : ℕ) < 3), Finset.sum_empty,
      show (2 : ℕ) = 1 + 1 from rfl, H_succ, H_one]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1), ih, H_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    ring

theorem sum3 (m : ℕ) :
    ∑ i ∈ Finset.Icc 3 m, 1 / ((m : ℝ) + 1 + 1 - i) = ∑ i ∈ Finset.Icc 3 m, 1 / ((i : ℝ) - 1) := by
  apply Finset.sum_nbij' (fun i => m + 3 - i) (fun i => m + 3 - i)
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    show m + 3 - (m + 3 - a) = a
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    show m + 3 - (m + 3 - a) = a
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    show (1 : ℝ) / ((m : ℝ) + 1 + 1 - a) = 1 / (((m + 3 - a : ℕ) : ℝ) - 1)
    rw [Nat.cast_sub (by omega : a ≤ m + 3)]
    push_cast
    congr 1
    ring

theorem T_bound (m : ℕ) (hm : 2 ≤ m) :
    ∑ i ∈ Finset.Icc 3 m, 1 / (H (m + 1) - H (i - 1)) / ((i : ℝ) * ((i : ℝ) - 1))
      ≤ 1 / 2 - 1 / (m : ℝ) + 2 * (1 / ((m : ℝ) + 1) * (H (m + 1) - 1)) := by
  have h1 : ∀ i ∈ Finset.Icc 3 m,
      1 / (H (m + 1) - H (i - 1)) / ((i : ℝ) * ((i : ℝ) - 1))
        ≤ 1 / ((i : ℝ) * ((i : ℝ) - 1)) + 1 / ((m : ℝ) + 1) * (1 / ((i : ℝ) - 1))
          + 1 / ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1 + 1 - i)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hx := x_lower (m + 1) i (by omega) (by omega)
    have hi3 : (3 : ℝ) ≤ i := by exact_mod_cast hi.1
    have him : (i : ℝ) ≤ m := by exact_mod_cast hi.2
    apply term_bound (i := (i : ℝ)) (N := (m : ℝ) + 1)
    · linarith
    · linarith
    · push_cast at hx
      linarith
  have hs := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum1 m hm, sum3 m, sum2 m hm] at hs
  have hHm : H m ≤ H (m + 1) := by
    rw [H_succ]
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hm0 : 0 < 1 / (m : ℝ) := one_div_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have hle : 1 / ((m : ℝ) + 1) * (H m - 1 - 1 / (m : ℝ))
      ≤ 1 / ((m : ℝ) + 1) * (H (m + 1) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-! ### The tail `n ≥ 25` -/

theorem log_le_cert (x q : ℚ) (hx : 0 < x) (hq : 0 ≤ q) (h : x ≤ (1 + q / 256) ^ 256) :
    Real.log x ≤ q := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have h' : (x : ℝ) ≤ (1 + (q : ℝ) / 256) ^ 256 := by exact_mod_cast h
  rw [Real.log_le_iff_le_exp hx']
  calc (x : ℝ) ≤ (1 + (q : ℝ) / 256) ^ 256 := h'
    _ ≤ (Real.exp ((q : ℝ) / 256)) ^ 256 := by
        apply pow_le_pow_left₀ (by linarith [div_nonneg hq' (by norm_num : (0 : ℝ) ≤ 256)])
        linarith [Real.add_one_le_exp ((q : ℝ) / 256)]
    _ = Real.exp q := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

theorem combine {m a L T R : ℝ}
    (hab : Real.log a - -L - (1 + 1 / m - 1 / a / 2 + T) / 2 ≤ R)
    (hT : T ≤ 1 / 2 - 1 / m + 2 * (1 / (m + 1) * a))
    (hL : 3 ≤ L) (ha1 : L - 1 / 2 ≤ a) (ha2 : a ≤ L) (hLN : L / (m + 1) ≤ 13 / 100)
    (hm1 : 0 < m + 1) :
    L + Real.log L ≤ R + 1 := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have hlog : 1 - L / a ≤ Real.log a - Real.log L := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos ha0 hL0)
    rw [inv_div, Real.log_div ha0.ne' hL0.ne'] at h
    exact h
  have hinv : 0 ≤ 1 / (m + 1) := (one_div_pos.mpr hm1).le
  have hδ : 1 / (m + 1) * a ≤ 13 / 100 := by
    have h1 : 1 / (m + 1) * a ≤ 1 / (m + 1) * L := mul_le_mul_of_nonneg_left ha2 hinv
    have h2 : 1 / (m + 1) * L = L / (m + 1) := by ring
    linarith
  have hfi : 0 ≤ (5 / 4 - 1 / (m + 1) * a) * a - L + 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hδ) (by linarith : (0 : ℝ) ≤ L - 1 / 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 5 / 4 - 1 / (m + 1) * a)
        (by linarith : (0 : ℝ) ≤ a - (L - 1 / 2))]
  have hkey : 0 ≤ 5 / 4 - L / a + 1 / a / 2 / 2 - 1 / (m + 1) * a := by
    have ha00 := ha0.ne'
    have hm10 := hm1.ne'
    have e : 5 / 4 - L / a + 1 / a / 2 / 2 - 1 / (m + 1) * a
        = ((5 / 4 - 1 / (m + 1) * a) * a - L + 1 / 4) / a := by
      field_simp
      ring
    rw [e]
    exact div_nonneg hfi ha0.le
  linarith

theorem exp_three_lt : Real.exp 3 < 25 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
    _ < 25 := by norm_num

theorem tail (m : ℕ) (hm : 24 ≤ m) :
    Real.log ((m : ℝ) + 1) + Real.log (Real.log ((m : ℝ) + 1)) ≤ Snorm (m + 1) := by
  have hm0 : (24 : ℝ) ≤ m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hN25 : (25 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hstep : ∀ i, 2 ≤ i → i < m + 1 →
      H (m + 1) - H (i - 1) = H (m + 1) - H (i + 1 - 1) + 1 / (i : ℝ) := by
    intro i hi _
    rw [Nat.add_sub_cancel, H_pred i (by omega)]
    ring
  have hpos : ∀ i, 2 ≤ i → i ≤ m + 1 → 0 < H (m + 1) - H (i - 1) :=
    fun i hi hin => x_pos (m + 1) i hi hin
  have ab0 : Real.log (H (m + 1) - H 1) - Real.log (H (m + 1) - H m)
      - (1 / (H (m + 1) - H m) / (m : ℝ) - 1 / (H (m + 1) - H 1) / 2
        + ∑ i ∈ Finset.Icc 3 m, 1 / (H (m + 1) - H (i - 1)) / ((i : ℝ) * ((i : ℝ) - 1))) / 2
      ≤ ∑ i ∈ Finset.Icc 2 m, 1 / ((i : ℝ) * (H (m + 1) - H (i - 1))) :=
    abel_bound (fun i => H (m + 1) - H (i - 1)) (m + 1) hstep hpos m (by omega) (by omega)
  have hxn : H (m + 1) - H m = 1 / ((m : ℝ) + 1) := by
    rw [H_succ]
    ring
  rw [H_one, hxn] at ab0
  have e1 : Real.log (1 / ((m : ℝ) + 1)) = -Real.log ((m : ℝ) + 1) := by
    rw [one_div, Real.log_inv]
  have hm00 : (m : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < m).ne'
  have hN00 : (m : ℝ) + 1 ≠ 0 := hN0.ne'
  have e2 : 1 / (1 / ((m : ℝ) + 1)) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
    rw [one_div_one_div, add_div, div_self hm00]
  have hS : Snorm (m + 1)
      = ∑ i ∈ Finset.Icc 2 m, 1 / ((i : ℝ) * (H (m + 1) - H (i - 1))) + 1 := by
    rw [Snorm, Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1)]
    congr 1
    rw [Nat.add_sub_cancel, hxn]
    push_cast
    field_simp
  have hTb := T_bound m (by omega)
  -- harmonic bounds: log n - 1/2 < H n - 1 ≤ log n
  have ha_le : H (m + 1) - 1 ≤ Real.log ((m : ℝ) + 1) := by
    have h := harmonic_le_one_add_log (m + 1)
    rw [← H_eq_harmonic] at h
    push_cast at h
    linarith
  have ha_ge : Real.log ((m : ℝ) + 1) - 1 / 2 ≤ H (m + 1) - 1 := by
    have h1 := Real.one_half_lt_eulerMascheroniConstant
    have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (m + 1)
    rw [Real.eulerMascheroniSeq', if_neg (by omega : m + 1 ≠ 0), ← H_eq_harmonic] at h2
    push_cast at h2
    linarith
  have hL3 : 3 ≤ Real.log ((m : ℝ) + 1) := by
    have h1 := Real.log_lt_log (Real.exp_pos 3) exp_three_lt
    rw [Real.log_exp] at h1
    have h2 : Real.log 25 ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log (by norm_num) hN25
    linarith
  have hLN : Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1) ≤ 13 / 100 := by
    have he : Real.exp 1 ≤ 25 := by
      have h := Real.exp_one_lt_d9
      norm_num at h
      linarith
    have hanti := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr he)
      (Set.mem_Ici.mpr (he.trans hN25)) hN25
    have h25 : Real.log 25 ≤ 13 / 4 := by
      have h := log_le_cert 25 (13 / 4) (by norm_num) (by norm_num) (by norm_num)
      push_cast at h
      exact h
    calc Real.log ((m : ℝ) + 1) / ((m : ℝ) + 1) ≤ Real.log 25 / 25 := hanti
      _ ≤ 13 / 100 := by
        rw [div_le_iff₀ (by norm_num)]
        linarith
  rw [hS]
  exact combine (by linarith [ab0, e1, e2]) hTb hL3 ha_ge ha_le hLN hN0

/-! ### The finite range `2 ≤ n ≤ 24` -/

theorem fin_ok (n : ℕ) (q1 q2 : ℚ) (hn : 3 ≤ n) (c1 : (n : ℚ) ≤ (1 + q1 / 256) ^ 256)
    (c2 : q1 ≤ (1 + q2 / 256) ^ 256) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (h : q1 + q2 < Sq n) :
    Real.log n + Real.log (Real.log n) ≤ (Sq n : ℝ) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have l1 : Real.log n ≤ q1 := by
    have := log_le_cert (n : ℚ) q1 (by exact_mod_cast (by omega : 0 < n)) hq1 c1
    simpa using this
  have hlogpos : 0 < Real.log n := Real.log_pos hn'
  have hq1pos : (0 : ℚ) < q1 := by exact_mod_cast hlogpos.trans_le l1
  have l2 : Real.log q1 ≤ q2 := log_le_cert q1 q2 hq1pos hq2 c2
  have l3 : Real.log (Real.log n) ≤ Real.log q1 := Real.log_le_log hlogpos l1
  have hh : (q1 : ℝ) + q2 < Sq n := by exact_mod_cast h
  linarith

theorem case_two : Real.log ((2 : ℕ) : ℝ) + Real.log (Real.log ((2 : ℕ) : ℝ)) ≤ (Sq 2 : ℝ) := by
  have hS : Sq 2 = 1 := by decide +kernel
  rw [hS]
  push_cast
  have h1 := Real.log_two_lt_d9
  have h2 := Real.log_le_sub_one_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  norm_num at h1
  linarith

theorem finite_range (n : ℕ) (h2 : 2 ≤ n) (h25 : n < 25) :
    Real.log n + Real.log (Real.log n) ≤ Snorm n := by
  rw [Snorm_eq_Sq]
  interval_cases n
  · exact case_two
  · exact fin_ok 3 (111/100) (11/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 4 (7/5) (17/50) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 5 (81/50) (49/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 6 (9/5) (59/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 7 (49/25) (17/25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 8 (209/100) (37/50) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 9 (221/100) (4/5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 10 (58/25) (17/20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 11 (241/100) (89/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 12 (5/2) (23/25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 13 (129/50) (19/20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 14 (133/50) (99/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 15 (273/100) (101/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 16 (279/100) (103/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 17 (57/20) (21/20) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 18 (291/100) (27/25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 19 (297/100) (11/10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 20 (151/50) (111/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 21 (307/100) (113/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 22 (311/100) (57/50) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 23 (79/25) (29/25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact fin_ok 24 (16/5) (117/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)

/-! ### Main theorems -/

/-- Conjecture 15.8, normalized form: `log n + log log n ≤ ∑_{i=2}^n 1 / (i (H_n - H_{i-1}))`. -/
theorem grinberg_lafreniere_conjecture_15_8_normalized (n : ℕ) (hn : 2 ≤ n) :
    Real.log n + Real.log (Real.log n)
      ≤ ∑ i ∈ Finset.Icc 2 n, 1 / ((i : ℝ) * (H n - H (i - 1))) := by
  change Real.log n + Real.log (Real.log n) ≤ Snorm n
  by_cases h : n < 25
  · exact finite_range n hn h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact_mod_cast tail m (by omega)

/-- **Grinberg–Lafrenière Conjecture 15.8.** For every `n ≥ 2`,
`n log n + n log log n ≤ E(τ) = ∑_{i=2}^n n / (i (H_n - H_{i-1}))`. -/
theorem grinberg_lafreniere_conjecture_15_8 :
    ∀ n : ℕ, 2 ≤ n → (n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) ≤ E_tau n := by
  intro n hn
  rw [E_tau_eq, ← mul_add]
  exact mul_le_mul_of_nonneg_left (grinberg_lafreniere_conjecture_15_8_normalized n hn)
    (Nat.cast_nonneg n)

end GrinbergLafreniereCycleShuffle
