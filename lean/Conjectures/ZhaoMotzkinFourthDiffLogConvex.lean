import Mathlib

/-!
# Log-convexity of the fourth differences of A005773 (Zhao, Conjecture 1)

F.-Z. Zhao, *The log-behavior of some sequences related to a linear recurrence sequence*,
INTEGERS 25 (2025) #A100. The sequence is given by `A 0 = A 1 = 1` and
`(n + 1) A (n + 1) = 2 (n + 1) A n + 3 (n - 1) A (n - 1)` for `n ≥ 1` (OEIS A005773).

Conjecture 1 asks for a positive integer `N` such that `{Δ⁴ A n}_{n ≥ N}` is log-convex.
We prove it with `N = 3`, strictly at every index `k ≥ 4`, and show that `N = 3` is the least
admissible value (`z 3 ^ 2 > z 2 * z 4`).

The forward difference is Mathlib's `fwdDiff 1`, so `fwdDiff 1 f n = f (n + 1) - f n`.

Proof outline:
* `ratio_mul_bounds`: `6n A n ≤ (2n+1) A (n+1)` and `2(n+1) A (n+1) ≤ 3(2n+1) A n`.
* `zform`: `(n+2)(n+3)(n+4) z n = 4((4n³+24n²+38n+6) A n + 3(n+2) A (n+1))`.
* `gap_identity`: `D(n) (z n z (n+2) - z (n+1)²) = Q_n(A n, A (n+1))` for an explicit quadratic
  form `Q_n`.
* `Q_pos`: for `n ≥ 5`, `9(2n+1)² Q_n` is a positive combination of `U²`, `UV`, `V²`, where
  `U, V ≥ 0` are the two ratio-bound gaps. The cases `n = 3, 4` are direct computations.
-/

namespace ZhaoMotzkinFourthDiff

/-- A005773, with the recurrence shifted by one so that no natural subtraction occurs. -/
def A : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * A (n + 1) + 3 * n * A n / (n + 2)

/-- The fourth forward difference `Δ⁴ A`. -/
def z (n : ℕ) : ℚ := (fwdDiff 1)^[4] A n

/-- `{f k}_{k ≥ N}` is log-convex: `f k ^ 2 ≤ f (k - 1) * f (k + 1)` for every `k ≥ N + 1`. -/
def IsLogConvexFrom (f : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ k ≥ N + 1, f k ^ 2 ≤ f (k - 1) * f (k + 1)

/-- Strict log-convexity of `{f k}_{k ≥ N}`. -/
def IsStrictLogConvexFrom (f : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ k ≥ N + 1, f k ^ 2 < f (k - 1) * f (k + 1)

theorem isLogConvexFrom_iff (f : ℕ → ℚ) (N : ℕ) :
    IsLogConvexFrom f N ↔ ∀ n ≥ N, f (n + 1) ^ 2 ≤ f n * f (n + 2) := by
  constructor
  · intro h n hn
    have := h (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at this
    exact this
  · intro h k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact h n (by omega)

theorem isStrictLogConvexFrom_iff (f : ℕ → ℚ) (N : ℕ) :
    IsStrictLogConvexFrom f N ↔ ∀ n ≥ N, f (n + 1) ^ 2 < f n * f (n + 2) := by
  constructor
  · intro h n hn
    have := h (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at this
    exact this
  · intro h k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact h n (by omega)

theorem IsStrictLogConvexFrom.isLogConvexFrom {f : ℕ → ℚ} {N : ℕ}
    (h : IsStrictLogConvexFrom f N) : IsLogConvexFrom f N :=
  fun k hk => (h k hk).le

/-! ## The recurrence -/

theorem A_zero : A 0 = 1 := rfl

theorem A_one : A 1 = 1 := rfl

theorem A_succ_succ (n : ℕ) : A (n + 2) = 2 * A (n + 1) + 3 * n * A n / (n + 2) := rfl

/-- The recurrence in the form `(n + 2) A (n + 2) = 2 (n + 2) A (n + 1) + 3 n A n`. -/
theorem A_rec (n : ℕ) :
    ((n : ℚ) + 2) * A (n + 2) = 2 * ((n : ℚ) + 2) * A (n + 1) + 3 * (n : ℚ) * A n := by
  have h : (n : ℚ) + 2 ≠ 0 := by positivity
  rw [A_succ_succ]
  linear_combination (3 * (n : ℚ) * A n) * mul_inv_cancel₀ h

/-- The recurrence exactly as stated in the paper, for `n ≥ 1`. -/
theorem A_rec_paper (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) + 1) * A (n + 1) = 2 * ((n : ℚ) + 1) * A n + 3 * ((n : ℚ) - 1) * A (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show (((k + 1 : ℕ) : ℚ) + 1) * A (k + 2) =
    2 * (((k + 1 : ℕ) : ℚ) + 1) * A (k + 1) + 3 * (((k + 1 : ℕ) : ℚ) - 1) * A k
  push_cast
  linear_combination A_rec k

theorem A_rec_three (n : ℕ) :
    ((n : ℚ) + 3) * A (n + 3) = 2 * ((n : ℚ) + 3) * A (n + 2) + 3 * ((n : ℚ) + 1) * A (n + 1) := by
  have h : (((n + 1 : ℕ) : ℚ) + 2) * A (n + 3) =
      2 * (((n + 1 : ℕ) : ℚ) + 2) * A (n + 2) + 3 * ((n + 1 : ℕ) : ℚ) * A (n + 1) := A_rec (n + 1)
  push_cast at h
  linear_combination h

theorem A_rec_four (n : ℕ) :
    ((n : ℚ) + 4) * A (n + 4) = 2 * ((n : ℚ) + 4) * A (n + 3) + 3 * ((n : ℚ) + 2) * A (n + 2) := by
  have h : (((n + 2 : ℕ) : ℚ) + 2) * A (n + 4) =
      2 * (((n + 2 : ℕ) : ℚ) + 2) * A (n + 3) + 3 * ((n + 2 : ℕ) : ℚ) * A (n + 2) := A_rec (n + 2)
  push_cast at h
  linear_combination h

theorem A_pos_pair (n : ℕ) : 0 < A n ∧ 0 < A (n + 1) := by
  induction n with
  | zero => exact ⟨by rw [A_zero]; norm_num, by show 0 < A 1; rw [A_one]; norm_num⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show 0 < A (k + 2)
    have hk : (0 : ℚ) < (k : ℚ) + 2 := by positivity
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have h1 : 0 < ((k : ℚ) + 2) * A (k + 2) := by
      rw [A_rec k]
      have := mul_pos (mul_pos (by norm_num : (0 : ℚ) < 2) hk) ih.2
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 3) hk0) ih.1.le
      linarith
    have h2 : ((k : ℚ) + 2) * 0 < ((k : ℚ) + 2) * A (k + 2) := by rw [mul_zero]; exact h1
    exact lt_of_mul_lt_mul_left h2 hk.le

theorem A_pos (n : ℕ) : 0 < A n := (A_pos_pair n).1

/-! ## Differences -/

theorem fwdDiff_one_apply (f : ℕ → ℚ) (n : ℕ) : fwdDiff 1 f n = f (n + 1) - f n := rfl

theorem second_diff_formula (n : ℕ) :
    ((n : ℚ) + 2) * (fwdDiff 1)^[2] A n = 2 * (2 * (n : ℚ) + 1) * A n := by
  have h : (fwdDiff 1)^[2] A n = (A (n + 2) - A (n + 1)) - (A (n + 1) - A n) := rfl
  rw [h]
  linear_combination A_rec n

theorem z_eq (n : ℕ) :
    z n = A (n + 4) - 4 * A (n + 3) + 6 * A (n + 2) - 4 * A (n + 1) + A n := by
  show ((((A (n + 4) - A (n + 3)) - (A (n + 3) - A (n + 2))) -
      ((A (n + 3) - A (n + 2)) - (A (n + 2) - A (n + 1)))) -
      (((A (n + 3) - A (n + 2)) - (A (n + 2) - A (n + 1))) -
      ((A (n + 2) - A (n + 1)) - (A (n + 1) - A n)))) = _
  ring

/-! ## Ratio bounds -/

/-- `6n/(2n+1) ≤ A (n+1)/A n ≤ 3(2n+1)/(2n+2)`, cleared of denominators. -/
theorem ratio_mul_bounds (n : ℕ) :
    6 * (n : ℚ) * A n ≤ (2 * (n : ℚ) + 1) * A (n + 1) ∧
      2 * ((n : ℚ) + 1) * A (n + 1) ≤ 3 * (2 * (n : ℚ) + 1) * A n := by
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> norm_num [A_zero, A_one]
  | succ k ih =>
    obtain ⟨hL, hU⟩ := ih
    show 6 * ((k + 1 : ℕ) : ℚ) * A (k + 1) ≤ (2 * ((k + 1 : ℕ) : ℚ) + 1) * A (k + 2) ∧
      2 * (((k + 1 : ℕ) : ℚ) + 1) * A (k + 2) ≤ 3 * (2 * ((k + 1 : ℕ) : ℚ) + 1) * A (k + 1)
    push_cast
    have hr := A_rec k
    constructor
    · have hc : (0 : ℚ) < ((k : ℚ) + 1) * ((k : ℚ) + 2) := by positivity
      have e1 : 0 ≤ (k : ℚ) * ((k : ℚ) + 2) *
          (3 * (2 * (k : ℚ) + 1) * A k - 2 * ((k : ℚ) + 1) * A (k + 1)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hU)
      have e2 : 0 ≤ 3 * (k : ℚ) * A k := mul_nonneg (by positivity) (A_pos k).le
      have e3 : ((k : ℚ) + 1) * ((k : ℚ) + 2) * ((2 * ((k : ℚ) + 1) + 1) * A (k + 2)) -
          ((k : ℚ) + 1) * ((k : ℚ) + 2) * (6 * ((k : ℚ) + 1) * A (k + 1)) =
          (k : ℚ) * ((k : ℚ) + 2) *
            (3 * (2 * (k : ℚ) + 1) * A k - 2 * ((k : ℚ) + 1) * A (k + 1)) +
          3 * (k : ℚ) * A k := by
        linear_combination (((k : ℚ) + 1) * (2 * (k : ℚ) + 3)) * hr
      have key : ((k : ℚ) + 1) * ((k : ℚ) + 2) * (6 * ((k : ℚ) + 1) * A (k + 1)) ≤
          ((k : ℚ) + 1) * ((k : ℚ) + 2) * ((2 * ((k : ℚ) + 1) + 1) * A (k + 2)) := by
        linarith
      linarith [le_of_mul_le_mul_left key hc]
    · linarith

theorem ratio_bounds (n : ℕ) :
    6 * (n : ℚ) / (2 * n + 1) ≤ A (n + 1) / A n ∧
      A (n + 1) / A n ≤ 3 * (2 * (n : ℚ) + 1) / (2 * n + 2) := by
  have hA := A_pos n
  obtain ⟨hL, hU⟩ := ratio_mul_bounds n
  constructor
  · have h : 0 ≤ A (n + 1) / A n - 6 * (n : ℚ) / (2 * n + 1) := by
      rw [div_sub_div _ _ hA.ne' (by positivity : (2 * (n : ℚ) + 1) ≠ 0)]
      apply div_nonneg
      · linarith
      · exact (mul_pos hA (by positivity : (0 : ℚ) < 2 * (n : ℚ) + 1)).le
    linarith
  · have h : 0 ≤ 3 * (2 * (n : ℚ) + 1) / (2 * n + 2) - A (n + 1) / A n := by
      rw [div_sub_div _ _ (by positivity : (2 * (n : ℚ) + 2) ≠ 0) hA.ne']
      apply div_nonneg
      · linarith
      · exact (mul_pos (by positivity : (0 : ℚ) < 2 * (n : ℚ) + 2) hA).le
    linarith

/-! ## Closed form of `Δ⁴ A` and the log-convexity gap -/

/-- `(n+2)(n+3)(n+4) Δ⁴A_n = 4((4n³+24n²+38n+6) A_n + 3(n+2) A_{n+1})`. -/
theorem zform (n : ℕ) :
    ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) * z n =
      4 * ((4 * (n : ℚ) ^ 3 + 24 * (n : ℚ) ^ 2 + 38 * (n : ℚ) + 6) * A n +
        3 * ((n : ℚ) + 2) * A (n + 1)) := by
  rw [z_eq]
  linear_combination (((n : ℚ) + 2) * ((n : ℚ) + 3)) * A_rec_four n +
    (-2 * ((n : ℚ) + 2) * ((n : ℚ) + 4)) * A_rec_three n +
    (((n : ℚ) + 3) * (5 * (n : ℚ) + 14)) * A_rec n

theorem z_pos (n : ℕ) : 0 < z n := by
  have hc : (0 : ℚ) < ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) := by positivity
  have hR : 0 < 4 * ((4 * (n : ℚ) ^ 3 + 24 * (n : ℚ) ^ 2 + 38 * (n : ℚ) + 6) * A n +
      3 * ((n : ℚ) + 2) * A (n + 1)) :=
    mul_pos (by norm_num)
      (add_pos (mul_pos (by positivity) (A_pos n)) (mul_pos (by positivity) (A_pos (n + 1))))
  have h : ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) * 0 <
      ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) * z n := by
    rw [mul_zero, zform]; exact hR
  exact lt_of_mul_lt_mul_left h hc.le

theorem zform_one (n : ℕ) :
    ((n : ℚ) + 2) * (((n : ℚ) + 3) * ((n : ℚ) + 4) * ((n : ℚ) + 5)) * z (n + 1) =
      4 * (((n : ℚ) + 2) *
          (4 * ((n : ℚ) + 1) ^ 3 + 24 * ((n : ℚ) + 1) ^ 2 + 38 * ((n : ℚ) + 1) + 6) * A (n + 1) +
        3 * ((n : ℚ) + 3) * (2 * ((n : ℚ) + 2) * A (n + 1) + 3 * (n : ℚ) * A n)) := by
  have h : (((n + 1 : ℕ) : ℚ) + 2) * (((n + 1 : ℕ) : ℚ) + 3) * (((n + 1 : ℕ) : ℚ) + 4) *
      z (n + 1) = 4 * ((4 * ((n + 1 : ℕ) : ℚ) ^ 3 + 24 * ((n + 1 : ℕ) : ℚ) ^ 2 +
        38 * ((n + 1 : ℕ) : ℚ) + 6) * A (n + 1) + 3 * (((n + 1 : ℕ) : ℚ) + 2) * A (n + 2)) :=
    zform (n + 1)
  push_cast at h
  linear_combination ((n : ℚ) + 2) * h + (12 * ((n : ℚ) + 3)) * A_rec n

theorem zform_two (n : ℕ) :
    ((n : ℚ) + 2) * ((n : ℚ) + 3) * (((n : ℚ) + 4) * ((n : ℚ) + 5) * ((n : ℚ) + 6)) *
        z (n + 2) =
      4 * (((n : ℚ) + 3) *
          (4 * ((n : ℚ) + 2) ^ 3 + 24 * ((n : ℚ) + 2) ^ 2 + 38 * ((n : ℚ) + 2) + 6) *
            (2 * ((n : ℚ) + 2) * A (n + 1) + 3 * (n : ℚ) * A n) +
        3 * ((n : ℚ) + 4) * (2 * ((n : ℚ) + 3) *
            (2 * ((n : ℚ) + 2) * A (n + 1) + 3 * (n : ℚ) * A n) +
          3 * ((n : ℚ) + 1) * ((n : ℚ) + 2) * A (n + 1))) := by
  have h : (((n + 2 : ℕ) : ℚ) + 2) * (((n + 2 : ℕ) : ℚ) + 3) * (((n + 2 : ℕ) : ℚ) + 4) *
      z (n + 2) = 4 * ((4 * ((n + 2 : ℕ) : ℚ) ^ 3 + 24 * ((n + 2 : ℕ) : ℚ) ^ 2 +
        38 * ((n + 2 : ℕ) : ℚ) + 6) * A (n + 2) + 3 * (((n + 2 : ℕ) : ℚ) + 2) * A (n + 3)) :=
    zform (n + 2)
  push_cast at h
  linear_combination (((n : ℚ) + 2) * ((n : ℚ) + 3)) * h +
    (12 * ((n : ℚ) + 4) * ((n : ℚ) + 2)) * A_rec_three n +
    (8 * ((n : ℚ) + 3) * (2 * (n : ℚ) ^ 3 + 24 * (n : ℚ) ^ 2 + 94 * (n : ℚ) + 117)) * A_rec n

/-- Coefficient of `A (n+1)²` in the gap form. -/
def qa (x : ℚ) : ℚ :=
  -16 * (x + 2) ^ 2 * (16 * x ^ 7 + 384 * x ^ 6 + 3832 * x ^ 5 + 20496 * x ^ 4 +
    62725 * x ^ 3 + 107478 * x ^ 2 + 91485 * x + 27000)

/-- Coefficient of `A n * A (n+1)` in the gap form. -/
def qb (x : ℚ) : ℚ :=
  32 * (x + 2) * (x + 3) * (16 * x ^ 7 + 368 * x ^ 6 + 3496 * x ^ 5 + 17576 * x ^ 4 +
    49645 * x ^ 3 + 76133 * x ^ 2 + 53250 * x + 7200)

/-- Coefficient of `A n ^ 2` in the gap form. -/
def qc (x : ℚ) : ℚ :=
  48 * x * (x + 3) ^ 2 * (16 * x ^ 6 + 320 * x ^ 5 + 2536 * x ^ 4 + 9968 * x ^ 3 +
    19597 * x ^ 2 + 16226 * x + 2340)

/-- `(n+2)²(n+3)²(n+4)²(n+5)²(n+6) (z n z (n+2) - z (n+1)²) = Q_n(A n, A (n+1))`. -/
theorem gap_identity (n : ℕ) :
    ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) ^ 2 * ((n : ℚ) + 5) ^ 2 *
        ((n : ℚ) + 6) * (z n * z (n + 2) - z (n + 1) ^ 2) =
      qa n * A (n + 1) ^ 2 + qb n * A n * A (n + 1) + qc n * A n ^ 2 := by
  unfold qa qb qc
  linear_combination
    (((n : ℚ) + 5) * (((n : ℚ) + 2) * ((n : ℚ) + 3) *
      (((n : ℚ) + 4) * ((n : ℚ) + 5) * ((n : ℚ) + 6)) * z (n + 2))) * zform n +
    (((n : ℚ) + 5) * (4 * ((4 * (n : ℚ) ^ 3 + 24 * (n : ℚ) ^ 2 + 38 * (n : ℚ) + 6) * A n +
      3 * ((n : ℚ) + 2) * A (n + 1)))) * zform_two n -
    (((n : ℚ) + 6) * (((n : ℚ) + 2) * (((n : ℚ) + 3) * ((n : ℚ) + 4) * ((n : ℚ) + 5)) *
        z (n + 1) +
      4 * (((n : ℚ) + 2) *
          (4 * ((n : ℚ) + 1) ^ 3 + 24 * ((n : ℚ) + 1) ^ 2 + 38 * ((n : ℚ) + 1) + 6) *
            A (n + 1) +
        3 * ((n : ℚ) + 3) * (2 * ((n : ℚ) + 2) * A (n + 1) + 3 * (n : ℚ) * A n)))) *
      zform_one n

/-! ## Positivity of the gap form for `n ≥ 5` -/

theorem pos_of_uv (C20 C11 C02 U V : ℚ) (h20 : 0 < C20) (h11 : 0 ≤ C11) (h02 : 0 < C02)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hUV : 0 < U ∨ 0 < V) :
    0 < C20 * U ^ 2 + C11 * (U * V) + C02 * V ^ 2 := by
  rcases hUV with h | h
  · have h1 := mul_pos h20 (pow_pos h 2)
    have h2 := mul_nonneg h11 (mul_nonneg hU hV)
    have h3 := mul_nonneg h02.le (pow_nonneg hV 2)
    linarith
  · have h1 := mul_nonneg h20.le (pow_nonneg hU 2)
    have h2 := mul_nonneg h11 (mul_nonneg hU hV)
    have h3 := mul_pos h02 (pow_pos h 2)
    linarith

theorem uv_ne_zero (x a U V : ℚ) (ha : 0 < a) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hrel : 2 * (x + 1) * U + (2 * x + 1) * V = 3 * a) : 0 < U ∨ 0 < V := by
  rcases hU.lt_or_eq with h | h
  · exact Or.inl h
  rcases hV.lt_or_eq with h' | h'
  · exact Or.inr h'
  rw [← h, ← h'] at hrel
  linarith

/-- For `x = m + 5` and `a > 0`, with `U = (2x+1)b - 6xa ≥ 0` and `V = 3(2x+1)a - 2(x+1)b ≥ 0`,
the gap form is positive. -/
theorem Q_pos (m : ℕ) (x a b : ℚ) (hx : x = (m : ℚ) + 5) (ha : 0 < a)
    (hU : 0 ≤ (2 * x + 1) * b - 6 * x * a) (hV : 0 ≤ 3 * (2 * x + 1) * a - 2 * (x + 1) * b) :
    0 < qa x * b ^ 2 + qb x * a * b + qc x * a ^ 2 := by
  have hp : 0 < 80 * x ^ 9 + 960 * x ^ 8 + 3672 * x ^ 7 - 3120 * x ^ 6 - 84615 * x ^ 5 -
      377286 * x ^ 4 - 875171 * x ^ 3 - 1110468 * x ^ 2 - 693180 * x - 151200 := by
    rw [hx]
    have e : 80 * ((m : ℚ) + 5) ^ 9 + 960 * ((m : ℚ) + 5) ^ 8 + 3672 * ((m : ℚ) + 5) ^ 7 -
        3120 * ((m : ℚ) + 5) ^ 6 - 84615 * ((m : ℚ) + 5) ^ 5 - 377286 * ((m : ℚ) + 5) ^ 4 -
        875171 * ((m : ℚ) + 5) ^ 3 - 1110468 * ((m : ℚ) + 5) ^ 2 - 693180 * ((m : ℚ) + 5) -
        151200 =
        80 * (m : ℚ) ^ 9 + 4560 * (m : ℚ) ^ 8 + 114072 * (m : ℚ) ^ 7 + 1637400 * (m : ℚ) ^ 6 +
        14769585 * (m : ℚ) ^ 5 + 85902339 * (m : ℚ) ^ 4 + 315950359 * (m : ℚ) ^ 3 +
        680125317 * (m : ℚ) ^ 2 + 693874440 * (m : ℚ) + 128374200 := by ring
    rw [e]
    positivity
  have h20 : 0 < 48 * (2 * x + 1) ^ 2 * (80 * x ^ 9 + 960 * x ^ 8 + 3672 * x ^ 7 -
      3120 * x ^ 6 - 84615 * x ^ 5 - 377286 * x ^ 4 - 875171 * x ^ 3 - 1110468 * x ^ 2 -
      693180 * x - 151200) := by
    have h1 : (0 : ℚ) < 48 * (2 * x + 1) ^ 2 := by rw [hx]; positivity
    exact mul_pos h1 hp
  have h11 : 0 ≤ 96 * (2 * x + 1) ^ 2 * (112 * x ^ 9 + 1792 * x ^ 8 + 13448 * x ^ 7 +
      62800 * x ^ 6 + 191411 * x ^ 5 + 361822 * x ^ 4 + 390199 * x ^ 3 + 226716 * x ^ 2 +
      95220 * x + 43200) := by
    rw [hx]; positivity
  have h02 : 0 < 432 * x * (2 * x + 1) ^ 2 * (16 * x ^ 8 + 288 * x ^ 7 + 2488 * x ^ 6 +
      13248 * x ^ 5 + 45173 * x ^ 4 + 95888 * x ^ 3 + 119813 * x ^ 2 + 79546 * x + 21540) := by
    rw [hx]; positivity
  have hrel : 2 * (x + 1) * ((2 * x + 1) * b - 6 * x * a) +
      (2 * x + 1) * (3 * (2 * x + 1) * a - 2 * (x + 1) * b) = 3 * a := by ring
  have hS := pos_of_uv _ _ _ _ _ h20 h11 h02 hU hV (uv_ne_zero x a _ _ ha hU hV hrel)
  have e : 9 * (2 * x + 1) ^ 2 * (qa x * b ^ 2 + qb x * a * b + qc x * a ^ 2) =
      48 * (2 * x + 1) ^ 2 * (80 * x ^ 9 + 960 * x ^ 8 + 3672 * x ^ 7 - 3120 * x ^ 6 -
        84615 * x ^ 5 - 377286 * x ^ 4 - 875171 * x ^ 3 - 1110468 * x ^ 2 - 693180 * x -
        151200) * ((2 * x + 1) * b - 6 * x * a) ^ 2 +
      96 * (2 * x + 1) ^ 2 * (112 * x ^ 9 + 1792 * x ^ 8 + 13448 * x ^ 7 + 62800 * x ^ 6 +
        191411 * x ^ 5 + 361822 * x ^ 4 + 390199 * x ^ 3 + 226716 * x ^ 2 + 95220 * x +
        43200) * (((2 * x + 1) * b - 6 * x * a) * (3 * (2 * x + 1) * a - 2 * (x + 1) * b)) +
      432 * x * (2 * x + 1) ^ 2 * (16 * x ^ 8 + 288 * x ^ 7 + 2488 * x ^ 6 + 13248 * x ^ 5 +
        45173 * x ^ 4 + 95888 * x ^ 3 + 119813 * x ^ 2 + 79546 * x + 21540) *
        (3 * (2 * x + 1) * a - 2 * (x + 1) * b) ^ 2 := by
    unfold qa qb qc
    ring
  have h9 : (0 : ℚ) < 9 * (2 * x + 1) ^ 2 := by rw [hx]; positivity
  have h : 9 * (2 * x + 1) ^ 2 * 0 <
      9 * (2 * x + 1) ^ 2 * (qa x * b ^ 2 + qb x * a * b + qc x * a ^ 2) := by
    rw [mul_zero, e]; exact hS
  exact lt_of_mul_lt_mul_left h h9.le

theorem z_log_convex_of_ge_five (n : ℕ) (hn : 5 ≤ n) : z (n + 1) ^ 2 < z n * z (n + 2) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have hx : (n : ℚ) = (m : ℚ) + 5 := by rw [hm]; norm_num
  obtain ⟨hL, hU⟩ := ratio_mul_bounds n
  have hQ := Q_pos m (n : ℚ) (A n) (A (n + 1)) hx (A_pos n) (by linarith) (by linarith)
  have hD : (0 : ℚ) < ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) ^ 2 *
      ((n : ℚ) + 5) ^ 2 * ((n : ℚ) + 6) := by positivity
  have h : ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) ^ 2 * ((n : ℚ) + 5) ^ 2 *
        ((n : ℚ) + 6) * z (n + 1) ^ 2 <
      ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 4) ^ 2 * ((n : ℚ) + 5) ^ 2 *
        ((n : ℚ) + 6) * (z n * z (n + 2)) := by
    rw [← sub_pos, ← mul_sub, gap_identity]
    linarith
  exact lt_of_mul_lt_mul_left h hD.le

/-! ## Small values -/

theorem A_values : A 2 = 2 ∧ A 3 = 5 ∧ A 4 = 13 ∧ A 5 = 35 ∧ A 6 = 96 ∧ A 7 = 267 ∧
    A 8 = 750 ∧ A 9 = 2123 ∧ A 10 = 6046 := by
  have h2 : A 2 = 2 := by
    have h : (((0 : ℕ) : ℚ) + 2) * A 2 = 2 * (((0 : ℕ) : ℚ) + 2) * A 1 + 3 * ((0 : ℕ) : ℚ) * A 0 :=
      A_rec 0
    rw [A_one, A_zero] at h; push_cast at h; linarith
  have h3 : A 3 = 5 := by
    have h : (((1 : ℕ) : ℚ) + 2) * A 3 = 2 * (((1 : ℕ) : ℚ) + 2) * A 2 + 3 * ((1 : ℕ) : ℚ) * A 1 :=
      A_rec 1
    rw [h2, A_one] at h; push_cast at h; linarith
  have h4 : A 4 = 13 := by
    have h : (((2 : ℕ) : ℚ) + 2) * A 4 = 2 * (((2 : ℕ) : ℚ) + 2) * A 3 + 3 * ((2 : ℕ) : ℚ) * A 2 :=
      A_rec 2
    rw [h3, h2] at h; push_cast at h; linarith
  have h5 : A 5 = 35 := by
    have h : (((3 : ℕ) : ℚ) + 2) * A 5 = 2 * (((3 : ℕ) : ℚ) + 2) * A 4 + 3 * ((3 : ℕ) : ℚ) * A 3 :=
      A_rec 3
    rw [h4, h3] at h; push_cast at h; linarith
  have h6 : A 6 = 96 := by
    have h : (((4 : ℕ) : ℚ) + 2) * A 6 = 2 * (((4 : ℕ) : ℚ) + 2) * A 5 + 3 * ((4 : ℕ) : ℚ) * A 4 :=
      A_rec 4
    rw [h5, h4] at h; push_cast at h; linarith
  have h7 : A 7 = 267 := by
    have h : (((5 : ℕ) : ℚ) + 2) * A 7 = 2 * (((5 : ℕ) : ℚ) + 2) * A 6 + 3 * ((5 : ℕ) : ℚ) * A 5 :=
      A_rec 5
    rw [h6, h5] at h; push_cast at h; linarith
  have h8 : A 8 = 750 := by
    have h : (((6 : ℕ) : ℚ) + 2) * A 8 = 2 * (((6 : ℕ) : ℚ) + 2) * A 7 + 3 * ((6 : ℕ) : ℚ) * A 6 :=
      A_rec 6
    rw [h7, h6] at h; push_cast at h; linarith
  have h9 : A 9 = 2123 := by
    have h : (((7 : ℕ) : ℚ) + 2) * A 9 = 2 * (((7 : ℕ) : ℚ) + 2) * A 8 + 3 * ((7 : ℕ) : ℚ) * A 7 :=
      A_rec 7
    rw [h8, h7] at h; push_cast at h; linarith
  have h10 : A 10 = 6046 := by
    have h : (((8 : ℕ) : ℚ) + 2) * A 10 =
        2 * (((8 : ℕ) : ℚ) + 2) * A 9 + 3 * ((8 : ℕ) : ℚ) * A 8 := A_rec 8
    rw [h9, h8] at h; push_cast at h; linarith
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem z_values : z 0 = 2 ∧ z 1 = 6 ∧ z 2 = 16 ∧ z 3 = 46 ∧ z 4 = 131 ∧ z 5 = 376 ∧
    z 6 = 1082 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := A_values
  have e0 : z 0 = A 4 - 4 * A 3 + 6 * A 2 - 4 * A 1 + A 0 := z_eq 0
  have e1 : z 1 = A 5 - 4 * A 4 + 6 * A 3 - 4 * A 2 + A 1 := z_eq 1
  have e2 : z 2 = A 6 - 4 * A 5 + 6 * A 4 - 4 * A 3 + A 2 := z_eq 2
  have e3 : z 3 = A 7 - 4 * A 6 + 6 * A 5 - 4 * A 4 + A 3 := z_eq 3
  have e4 : z 4 = A 8 - 4 * A 7 + 6 * A 6 - 4 * A 5 + A 4 := z_eq 4
  have e5 : z 5 = A 9 - 4 * A 8 + 6 * A 7 - 4 * A 6 + A 5 := z_eq 5
  have e6 : z 6 = A 10 - 4 * A 9 + 6 * A 8 - 4 * A 7 + A 6 := z_eq 6
  rw [A_zero, A_one] at e0
  rw [A_one] at e1
  rw [h2, h3, h4] at e0
  rw [h2, h3, h4, h5] at e1
  rw [h2, h3, h4, h5, h6] at e2
  rw [h3, h4, h5, h6, h7] at e3
  rw [h4, h5, h6, h7, h8] at e4
  rw [h5, h6, h7, h8, h9] at e5
  rw [h6, h7, h8, h9, h10] at e6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]; norm_num
  · rw [e1]; norm_num
  · rw [e2]; norm_num
  · rw [e3]; norm_num
  · rw [e4]; norm_num
  · rw [e5]; norm_num
  · rw [e6]; norm_num

/-! ## Main results -/

/-- Sharpness: `46² = 2116 > 2096 = 16 · 131`, so log-convexity fails at index `3`. -/
theorem z_not_log_convex_at_two : z 3 ^ 2 > z 2 * z 4 := by
  obtain ⟨-, -, h2, h3, h4, -, -⟩ := z_values
  rw [h2, h3, h4]; norm_num

theorem z_strictly_log_convex_from_three (n : ℕ) (hn : 3 ≤ n) :
    z (n + 1) ^ 2 < z n * z (n + 2) := by
  obtain ⟨-, -, -, h3, h4, h5, h6⟩ := z_values
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n
    · show z 4 ^ 2 < z 3 * z 5
      rw [h3, h4, h5]; norm_num
    · show z 5 ^ 2 < z 4 * z 6
      rw [h4, h5, h6]; norm_num
  · exact z_log_convex_of_ge_five n h

theorem z_strictly_log_convex_from_three' (k : ℕ) (hk : 4 ≤ k) :
    z k ^ 2 < z (k - 1) * z (k + 1) :=
  (isStrictLogConvexFrom_iff z 3).2 z_strictly_log_convex_from_three k hk

theorem z_isStrictLogConvexFrom_three : IsStrictLogConvexFrom z 3 :=
  (isStrictLogConvexFrom_iff z 3).2 z_strictly_log_convex_from_three

theorem z_isLogConvexFrom_three : IsLogConvexFrom z 3 :=
  z_isStrictLogConvexFrom_three.isLogConvexFrom

theorem z_not_isLogConvexFrom_two : ¬ IsLogConvexFrom z 2 := by
  intro h
  have := h 3 (by norm_num)
  have h' := z_not_log_convex_at_two
  norm_num at this
  linarith

/-- Zhao's Conjecture 1: there is a positive integer `N` with `{Δ⁴ A n}_{n ≥ N}` log-convex. -/
theorem zhao_conjecture_1 : ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, z (n + 1) ^ 2 ≤ z n * z (n + 2) :=
  ⟨3, by norm_num, fun n hn => (z_strictly_log_convex_from_three n hn).le⟩

/-- Conjecture 1 with the paper's definition: `{Δ⁴ A n}_{n ≥ 3}` is a positive log-convex
sequence. -/
theorem zhao_conjecture_1_isLogConvex :
    ∃ N : ℕ, 0 < N ∧ (∀ n, 0 < z n) ∧ IsLogConvexFrom z N :=
  ⟨3, by norm_num, z_pos, z_isLogConvexFrom_three⟩

/-- `N = 3` is the exact threshold. -/
theorem zhao_conjecture_1_sharp (N : ℕ) :
    (∀ n ≥ N, z (n + 1) ^ 2 ≤ z n * z (n + 2)) ↔ 3 ≤ N := by
  constructor
  · intro h
    by_contra hN
    have h2 : z 3 ^ 2 ≤ z 2 * z 4 := h 2 (by omega)
    have h' := z_not_log_convex_at_two
    linarith
  · intro hN n hn
    exact (z_strictly_log_convex_from_three n (by omega)).le

theorem zhao_conjecture_1_sharp' (N : ℕ) : IsLogConvexFrom z N ↔ 3 ≤ N := by
  rw [isLogConvexFrom_iff]
  exact zhao_conjecture_1_sharp N

end ZhaoMotzkinFourthDiff
