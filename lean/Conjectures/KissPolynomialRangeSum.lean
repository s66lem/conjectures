import Mathlib

/-!
# Polynomials of small range sum: Problem 5.2 of Kiss–Markó–Nagy–Somlai

G. Kiss, Á. Markó, Z. L. Nagy, G. Somlai, *On polynomials of small range sum*,
Ars Math. Contemp. (accepted 2026), doi:10.26493/1855-3974.3884.4ae, arXiv:2311.06136.

For a prime `p` and `P ∈ 𝔽_p[x]`, the range sum is `∑_{x ∈ 𝔽_p} [P(x)]`, where `[y] ∈ {0, …, p-1}`
is the canonical representative (`ZMod.val`).

**Problem 5.2.** Fix `k > 1`. If `∑_x [P(x)] = k p`, is it true that, apart from finitely many
primes `p`, either `P` is an affine translate of `c (x^{(p-1)/2} + 1) + d`, or `deg P > (p-1)/2`?

Write `m = (p-1)/2` and `χ` for the quadratic character (`χ 0 = 0`), so `y^m = χ y` in `𝔽_p`.

* `theorem_A`: for `k ≥ 2` and `p ≥ max 5 (k+3)`, `P = k + x^m - (x+1)^m` has range sum `k p`,
  degree `m - 1`, and is not of the form `c ((a x + b)^m + 1) + d` even as a function on `𝔽_p`
  (for any `a`, including `a = 0`). `kiss_problem_5_2_false` is the negation of Problem 5.2 for
  every `k ≥ 2`; `exceptional_primes_infinite` says the exceptional primes form an infinite set.
* `theorem_B`: `k + ∑_{i ≤ r} (-1)^i C(r,i) (x+i)^m` has range sum `k p` and degree `m - r`
  when `2^r ≤ k` and `k + 2^r < p`; `minDeg_le` takes `r = ⌊log₂ k⌋`.
* `theorem_C`: for `n ∣ p - 1`, `1 ≤ n`, `4 n < p`,
  `2n + ∑_{a ∈ μ_n} (x - a)^m - n x^m` has range sum `2 n p` and degree `m - n`.
* `theorem_D`: a polynomial of positive degree with range sum `k p` (`k ≥ 1`) has
  `p ≤ 4 k deg P`. `theorem_D_reduced` drops `k ≥ 1` for reduced polynomials (`deg P < p`).

All values are integers in `[0, p)`, so `[P(x)]` equals that integer; the character sums
`∑_x χ(x + a)` vanish. Degrees come from binomial coefficients and finite differences.

Problem 5.1 of the paper is not addressed here.
-/

namespace KissPolynomialRangeSum

open Polynomial Finset

/-- The range sum `∑_{x ∈ 𝔽_p} [P(x)]`, with `[y] = y.val ∈ {0, …, p-1}`. -/
def rangeSum {p : ℕ} [NeZero p] (P : Polynomial (ZMod p)) : ℕ :=
  ∑ x : ZMod p, (P.eval x).val

/-- `P` is an affine translate of `c (x^{(p-1)/2} + 1) + d`: there are `a ≠ 0, b, c, d` with
`P(x) = c ((a x + b)^{(p-1)/2} + 1) + d` for all `x ∈ 𝔽_p`. Equality is required only as
functions on `𝔽_p`, so this is implied by polynomial equality (`isAffineLegendreTranslate_of_eq`)
and its negation is the stronger statement. -/
def IsAffineLegendreTranslate (p : ℕ) (P : Polynomial (ZMod p)) : Prop :=
  ∃ a b c d : ZMod p, a ≠ 0 ∧
    ∀ x : ZMod p, P.eval x = c * ((a * x + b) ^ ((p - 1) / 2) + 1) + d

theorem isAffineLegendreTranslate_of_eq {p : ℕ} (P : Polynomial (ZMod p)) (a b c d : ZMod p)
    (ha : a ≠ 0) (h : P = C c * ((C a * X + C b) ^ ((p - 1) / 2) + 1) + C d) :
    IsAffineLegendreTranslate p P :=
  ⟨a, b, c, d, ha, fun x => by simp [h]⟩

/-- The polynomial `k + x^m - (x+1)^m`, `m = (p-1)/2`. -/
noncomputable def ctrPoly (p k : ℕ) : Polynomial (ZMod p) :=
  C (k : ZMod p) + X ^ ((p - 1) / 2) - (X + 1) ^ ((p - 1) / 2)

/-- The polynomial `k + ∑_{i=0}^{r} (-1)^i C(r,i) (x+i)^m`. -/
noncomputable def binomPoly (p k r : ℕ) : Polynomial (ZMod p) :=
  C (k : ZMod p) + ∑ i ∈ range (r + 1),
    C ((-1 : ZMod p) ^ i * (r.choose i : ZMod p)) * (X + C (i : ZMod p)) ^ ((p - 1) / 2)

/-- Literal statement of Problem 5.2 for a fixed `k`. -/
def Problem52 (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ p ≥ N, ∀ _ : Fact p.Prime, ∀ P : Polynomial (ZMod p), rangeSum P = k * p →
    IsAffineLegendreTranslate p P ∨ (p - 1) / 2 < P.natDegree

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-- The root-of-unity polynomial `2n + ∑_{a ∈ μ_n} (x - a)^m - n x^m`. -/
noncomputable def rootPoly (p n : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  C ((2 * n : ℕ) : ZMod p) + ∑ a ∈ nthRootsFinset n (1 : ZMod p), (X - C a) ^ ((p - 1) / 2) -
    C (n : ZMod p) * X ^ ((p - 1) / 2)

/-! ### Generalities -/

lemma odd_p (h2 : p ≠ 2) : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left h2

/-- Euler's criterion: `y^{(p-1)/2} = χ(y)` for every `y ∈ 𝔽_p`, including `y = 0`. -/
lemma pow_half_eq_chi (h2 : p ≠ 2) (y : ZMod p) :
    y ^ ((p - 1) / 2) = ((quadraticChar (ZMod p) y : ℤ) : ZMod p) := by
  have h := quadraticChar_eq_pow_of_char_ne_two' (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact h2) y
  rw [ZMod.card] at h
  rw [h]
  have := odd_p h2
  congr 1
  omega

lemma chi_abs_le (y : ZMod p) : |(quadraticChar (ZMod p) y : ℤ)| ≤ 1 := by
  rcases quadraticChar_isQuadratic (ZMod p) y with h | h | h <;> simp [h]

lemma sum_chi_shift (h2 : p ≠ 2) (a : ZMod p) :
    ∑ x : ZMod p, (quadraticChar (ZMod p) (x + a) : ℤ) = 0 := by
  rw [Fintype.sum_equiv (Equiv.addRight a) (fun x => (quadraticChar (ZMod p) (x + a) : ℤ))
    (fun x => (quadraticChar (ZMod p) x : ℤ)) (fun _ => rfl)]
  exact quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact h2)

/-- If `P(x)` is the image of an integer in `[0, p)` for every `x`, the range sum is the sum
of these integers. -/
lemma rangeSum_eq_of_int (P : Polynomial (ZMod p)) (v : ZMod p → ℤ)
    (hv : ∀ x, P.eval x = (v x : ZMod p)) (h0 : ∀ x, 0 ≤ v x) (h1 : ∀ x, v x < p) :
    (rangeSum P : ℤ) = ∑ x, v x := by
  unfold rangeSum
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hv, ZMod.val_intCast, Int.emod_eq_of_lt (h0 x) (h1 x)]

lemma natCast_ne_zero_of_lt {n : ℕ} (h0 : n ≠ 0) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h) (by omega)

lemma factorial_ne_zero {r : ℕ} (hr : r < p) : ((r.factorial : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
  omega

lemma choose_ne_zero {n j : ℕ} (hn : n < p) (hj : j ≤ n) : ((n.choose j : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h' : p ∣ n.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hj, mul_assoc]
    exact dvd_mul_of_dvd_left h _
  rw [hp.out.dvd_factorial] at h'
  omega

/-! ### Finite differences -/

lemma altSum_eq {R : Type*} [CommRing R] (r j : ℕ) :
    ∑ i ∈ range (r + 1), (-1 : R) ^ i * (r.choose i : R) * (i : R) ^ j =
      (-1) ^ r * Nat.iterate (fwdDiff (1 : R)) r (fun x : R => x ^ j) 0 := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hs : (-1 : R) ^ i = (-1) ^ r * (-1) ^ (r - i) := by
    rw [← pow_add]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show i + d + (i + d - i) = i + 2 * d by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  rw [hs]
  simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul]
  push_cast
  ring

lemma altSum_lt {R : Type*} [CommRing R] {r j : ℕ} (h : j < r) :
    ∑ i ∈ range (r + 1), (-1 : R) ^ i * (r.choose i : R) * (i : R) ^ j = 0 := by
  rw [altSum_eq, fwdDiff_iter_pow_eq_zero_of_lt h]
  simp

lemma altSum_self {R : Type*} [CommRing R] (r : ℕ) :
    ∑ i ∈ range (r + 1), (-1 : R) ^ i * (r.choose i : R) * (i : R) ^ r =
      (-1) ^ r * (r.factorial : R) := by
  rw [altSum_eq, fwdDiff_iter_eq_factorial]
  simp

/-! ### Theorem B -/

lemma binomPoly_coeff (k r t : ℕ) :
    (binomPoly p k r).coeff t = (if t = 0 then (k : ZMod p) else 0) +
      (∑ i ∈ range (r + 1), (-1 : ZMod p) ^ i * (r.choose i : ZMod p) *
        (i : ZMod p) ^ ((p - 1) / 2 - t)) * (((p - 1) / 2).choose t : ZMod p) := by
  simp only [binomPoly, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow,
    Finset.sum_mul, mul_assoc]

lemma binomPoly_eval (h2 : p ≠ 2) (k r : ℕ) (x : ZMod p) :
    (binomPoly p k r).eval x = (((k : ℤ) + ∑ i ∈ range (r + 1), (-1 : ℤ) ^ i * (r.choose i : ℤ) *
      (quadraticChar (ZMod p) (x + (i : ZMod p)) : ℤ) : ℤ) : ZMod p) := by
  simp only [binomPoly, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    pow_half_eq_chi h2]
  push_cast
  rfl

/-- **Theorem B.** For `2^r ≤ k` and `k + 2^r < p`, the polynomial
`k + ∑_{i ≤ r} (-1)^i C(r,i) (x+i)^m` has range sum `k p` and degree exactly `m - r`. -/
theorem theorem_B (k r : ℕ) (hk : 2 ^ r ≤ k) (hkp : k + 2 ^ r < p) :
    rangeSum (binomPoly p k r) = k * p ∧ (binomPoly p k r).natDegree = (p - 1) / 2 - r := by
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have h2 : p ≠ 2 := by omega
  have hodd := odd_p h2
  have hrlt : r < 2 ^ r := Nat.lt_two_pow_self
  have hrm : r < (p - 1) / 2 := by omega
  set m := (p - 1) / 2 with hm
  have hmp : m < p := by omega
  refine ⟨?_, ?_⟩
  · set S : ZMod p → ℤ := fun x => ∑ i ∈ range (r + 1), (-1 : ℤ) ^ i * (r.choose i : ℤ) *
      (quadraticChar (ZMod p) (x + (i : ZMod p)) : ℤ) with hS
    have hb : ∀ x, |S x| ≤ 2 ^ r := by
      intro x
      calc |S x| ≤ ∑ i ∈ range (r + 1), |(-1 : ℤ) ^ i * (r.choose i : ℤ) *
            (quadraticChar (ZMod p) (x + (i : ZMod p)) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range (r + 1), (r.choose i : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
          exact mul_le_of_le_one_right (by positivity) (chi_abs_le _)
        _ = 2 ^ r := by exact_mod_cast Nat.sum_range_choose r
    have hkz : ((2 ^ r : ℕ) : ℤ) ≤ k := by exact_mod_cast hk
    have hkpz : (k : ℤ) + ((2 ^ r : ℕ) : ℤ) < p := by exact_mod_cast hkp
    push_cast at hkz hkpz
    have hsum := rangeSum_eq_of_int (binomPoly p k r) (fun x => (k : ℤ) + S x)
      (fun x => binomPoly_eval h2 k r x)
      (fun x => by have := (abs_le.mp (hb x)).1; linarith)
      (fun x => by have := (abs_le.mp (hb x)).2; linarith)
    have hS0 : ∑ x : ZMod p, S x = 0 := by
      simp only [hS]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, sum_chi_shift h2, mul_zero]
    rw [Finset.sum_add_distrib, hS0, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, add_zero] at hsum
    exact_mod_cast hsum.trans (mul_comm _ _)
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [binomPoly_coeff, if_neg (by omega)]
      by_cases hNm : N ≤ m
      · rw [altSum_lt (by omega : m - N < r)]
        simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < N)]
        simp
    · rw [binomPoly_coeff, if_neg (by omega), show m - (m - r) = r by omega, altSum_self,
        zero_add]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (factorial_ne_zero (by omega))) (choose_ne_zero hmp (by omega))

/-- Consequence of Theorem B with `r = ⌊log₂ k⌋`: for `2 ≤ k` and `2 k < p` there is a
polynomial of positive degree `(p-1)/2 - ⌊log₂ k⌋` with range sum `k p`. -/
theorem minDeg_le (k : ℕ) (hk : 2 ≤ k) (hkp : 2 * k < p) :
    ∃ P : Polynomial (ZMod p), rangeSum P = k * p ∧
      P.natDegree = (p - 1) / 2 - Nat.log 2 k ∧ 0 < P.natDegree := by
  have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨h1, h2⟩ := theorem_B (p := p) k (Nat.log 2 k) hpow (by omega)
  refine ⟨_, h1, h2, ?_⟩
  have hlt : Nat.log 2 k < 2 ^ Nat.log 2 k := Nat.lt_two_pow_self
  rw [h2]
  omega

/-! ### Theorem A -/

lemma ctrPoly_eq_binomPoly (k : ℕ) : ctrPoly p k = binomPoly p k 1 := by
  simp [ctrPoly, binomPoly, Finset.sum_range_succ]
  ring

/-- Any `P` of degree strictly between `0` and `(p-1)/2` agrees with no function
`x ↦ c ((a x + b)^{(p-1)/2} + 1) + d` on `𝔽_p`, for any `a, b, c, d` (including `a = 0`). -/
lemma not_affine_general (P : Polynomial (ZMod p)) (hpos : 0 < P.natDegree)
    (hlt : P.natDegree < (p - 1) / 2) :
    ¬ ∃ a b c d : ZMod p, ∀ x : ZMod p, P.eval x = c * ((a * x + b) ^ ((p - 1) / 2) + 1) + d := by
  rintro ⟨a, b, c, d, h⟩
  set m := (p - 1) / 2 with hm
  have hmp : m < p := by omega
  have hm0 : m ≠ 0 := by omega
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  set R : Polynomial (ZMod p) := C c * ((C a * X + C b) ^ m + 1) + C d with hR
  have hpow : ((C a * X + C b) ^ m).natDegree ≤ m :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left m natDegree_linear_le).trans (by rw [mul_one]))
  have hRdeg : R.natDegree ≤ m :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le c _).trans
      (natDegree_add_le_of_degree_le hpow (by rw [natDegree_one]; exact Nat.zero_le _)))
      (by rw [natDegree_C]; exact Nat.zero_le _)
  have hPR : P = R :=
    eq_of_natDegree_lt_card_of_eval_eq P R (f := id) Function.injective_id
      (fun x => by simp [hR, h]) (by rw [hcard]; exact max_lt (by omega) (by omega))
  have hcoeff : ((C a * X + C b) ^ m).coeff m = a ^ m := by
    have := coeff_pow_of_natDegree_le (p := C a * X + C b) (m := m) (n := 1) natDegree_linear_le
    rw [mul_one] at this
    rw [this]
    simp
  have hRm : R.coeff m = c * a ^ m := by
    simp [hR, coeff_one, coeff_C, hm0, hcoeff]
  have hPm : P.coeff m = 0 := coeff_eq_zero_of_natDegree_lt hlt
  rw [hPR, hRm] at hPm
  have hconst : ∀ x, P.eval x = P.eval 0 := by
    intro x
    rcases mul_eq_zero.mp hPm with hc | ha
    · simp [h, hc]
    · rw [pow_eq_zero_iff hm0] at ha
      simp [h, ha]
  have hPC : P = C (P.eval 0) :=
    eq_of_natDegree_lt_card_of_eval_eq P (C (P.eval 0)) (f := id) Function.injective_id
      (fun x => by simp [hconst x]) (by rw [hcard, natDegree_C]; exact max_lt (by omega) (by omega))
  rw [hPC, natDegree_C] at hpos
  exact lt_irrefl 0 hpos

/-- **Theorem A.** For `k ≥ 2` and every prime `p ≥ max 5 (k + 3)`, `P = k + x^m - (x+1)^m`
(`m = (p-1)/2`) has range sum `k p` and degree `m - 1 ≤ m`, and is not an affine translate of
`c (x^m + 1) + d`, not even as a function with an arbitrary (possibly zero) `a`. -/
theorem theorem_A (k : ℕ) (hk : 2 ≤ k) (hp5 : max 5 (k + 3) ≤ p) :
    rangeSum (ctrPoly p k) = k * p ∧
      (ctrPoly p k).natDegree = (p - 1) / 2 - 1 ∧
      (ctrPoly p k).natDegree ≤ (p - 1) / 2 ∧
      ¬ IsAffineLegendreTranslate p (ctrPoly p k) ∧
      ¬ ∃ a b c d : ZMod p, ∀ x : ZMod p,
        (ctrPoly p k).eval x = c * ((a * x + b) ^ ((p - 1) / 2) + 1) + d := by
  have h5 : 5 ≤ p := le_of_max_le_left hp5
  have hk3 : k + 3 ≤ p := le_of_max_le_right hp5
  obtain ⟨hs, hd⟩ := theorem_B (p := p) k 1 (by omega) (by omega)
  rw [← ctrPoly_eq_binomPoly] at hs hd
  have hgen := not_affine_general (ctrPoly p k) (by rw [hd]; omega) (by rw [hd]; omega)
  refine ⟨hs, hd, by omega, ?_, hgen⟩
  rintro ⟨a, b, c, d, -, h⟩
  exact hgen ⟨a, b, c, d, h⟩

end Prime

/-- **Problem 5.2 is false for every `k ≥ 2`.** -/
theorem kiss_problem_5_2_false (k : ℕ) (hk : 2 ≤ k) : ¬ Problem52 k := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (max N (k + 5))
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨hs, hd, -, hna, -⟩ := theorem_A (p := p) k hk (by omega)
  rcases hN p (by omega) this (ctrPoly p k) hs with h | h
  · exact hna h
  · omega

/-- The literal question of Problem 5.2, quantified over all `k > 1`, has a negative answer. -/
theorem kiss_problem_5_2_false_all : ¬ ∀ k : ℕ, 1 < k → Problem52 k :=
  fun h => kiss_problem_5_2_false 2 le_rfl (h 2 one_lt_two)

/-- For each `k ≥ 2`, infinitely many primes `p` carry a polynomial with range sum `k p` and
degree at most `(p-1)/2` that is not an affine translate of `c (x^{(p-1)/2} + 1) + d`. -/
theorem exceptional_primes_infinite (k : ℕ) (hk : 2 ≤ k) :
    {p : ℕ | ∃ _ : Fact p.Prime, ∃ P : Polynomial (ZMod p), rangeSum P = k * p ∧
      ¬ IsAffineLegendreTranslate p P ∧ P.natDegree ≤ (p - 1) / 2}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (a + k + 5)
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨hs, -, hle, hna, -⟩ := theorem_A (p := p) k hk (by omega)
  exact ⟨p, ⟨this, ctrPoly p k, hs, hna, hle⟩, by omega⟩

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Theorem C -/

lemma exists_primitive {n : ℕ} (hn : n ∣ p - 1) : ∃ ζ : ZMod p, IsPrimitiveRoot ζ n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  obtain ⟨q, hq⟩ := hn
  have h1 : IsPrimitiveRoot g (p - 1) := hg ▸ IsPrimitiveRoot.orderOf g
  have h2 := h1.pow (by have := hp.out.two_le; omega) (show p - 1 = q * n by rw [hq, mul_comm])
  exact ⟨_, IsPrimitiveRoot.coe_units_iff.mpr h2⟩

lemma powSum_mu {n : ℕ} {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) {j : ℕ}
    (hj0 : 0 < j) (hjn : j < n) : ∑ a ∈ nthRootsFinset n (1 : ZMod p), a ^ j = 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hmem : ∀ a : ZMod p, a ∈ nthRootsFinset n (1 : ZMod p) ↔ a ^ n = 1 :=
    fun a => mem_nthRootsFinset hn 1
  have key : ∑ a ∈ nthRootsFinset n (1 : ZMod p), (ζ * a) ^ j =
      ∑ a ∈ nthRootsFinset n (1 : ZMod p), a ^ j := by
    refine Finset.sum_nbij' (ζ * ·) (ζ⁻¹ * ·) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [hmem] at ha ⊢
      rw [mul_pow, hζ.pow_eq_one, ha, one_mul]
    · intro a ha
      rw [hmem] at ha ⊢
      rw [mul_pow, inv_pow, hζ.pow_eq_one, ha, inv_one, one_mul]
    · intro a _
      exact inv_mul_cancel_left₀ hζ0 a
    · intro a _
      exact mul_inv_cancel_left₀ hζ0 a
    · intro a _
      rfl
  simp_rw [mul_pow, ← Finset.mul_sum] at key
  have h' : (ζ ^ j - 1) * ∑ a ∈ nthRootsFinset n (1 : ZMod p), a ^ j = 0 := by
    rw [sub_mul, key, one_mul, sub_self]
  exact (mul_eq_zero.mp h').resolve_left
    (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hj0.ne' hjn))

lemma powSum_mu_self {n : ℕ} {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    ∑ a ∈ nthRootsFinset n (1 : ZMod p), a ^ n = n := by
  rw [Finset.sum_congr rfl fun a ha => (mem_nthRootsFinset hn 1).mp ha, Finset.sum_const,
    hζ.card_nthRootsFinset, nsmul_eq_mul, mul_one]

lemma coeff_X_sub_C_pow' (a : ZMod p) (m t : ℕ) :
    ((X - C a) ^ m).coeff t = (-1) ^ (m - t) * a ^ (m - t) * (m.choose t : ZMod p) := by
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, neg_pow]

lemma rootPoly_coeff (n t : ℕ) :
    (rootPoly p n).coeff t = (if t = 0 then ((2 * n : ℕ) : ZMod p) else 0) +
      (-1) ^ ((p - 1) / 2 - t) * (((p - 1) / 2).choose t : ZMod p) *
        (∑ a ∈ nthRootsFinset n (1 : ZMod p), a ^ ((p - 1) / 2 - t)) -
      (n : ZMod p) * (if t = (p - 1) / 2 then 1 else 0) := by
  simp only [rootPoly, coeff_add, coeff_sub, coeff_C, finsetSum_coeff, coeff_X_sub_C_pow',
    coeff_C_mul, coeff_X_pow]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma rootPoly_eval (h2 : p ≠ 2) (n : ℕ) (x : ZMod p) :
    (rootPoly p n).eval x = (((2 * n : ℕ) : ℤ) + ∑ a ∈ nthRootsFinset n (1 : ZMod p),
      (quadraticChar (ZMod p) (x + -a) : ℤ) - (n : ℤ) * (quadraticChar (ZMod p) x : ℤ) :
        ZMod p) := by
  simp only [rootPoly, eval_add, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    pow_half_eq_chi h2, sub_eq_add_neg x]
  push_cast
  rfl

/-- **Theorem C.** For `n ≥ 1`, `n ∣ p - 1` and `4 n < p`, the polynomial
`2n + ∑_{a ∈ μ_n} (x - a)^m - n x^m` has range sum `2 n p` and degree exactly `m - n`. -/
theorem theorem_C (n : ℕ) (hn : 1 ≤ n) (hdvd : n ∣ p - 1) (h4 : 4 * n < p) :
    rangeSum (rootPoly p n) = 2 * n * p ∧ (rootPoly p n).natDegree = (p - 1) / 2 - n := by
  have h2 : p ≠ 2 := by omega
  have hodd := odd_p h2
  obtain ⟨ζ, hζ⟩ := exists_primitive hdvd
  have hcard := hζ.card_nthRootsFinset
  set μ := nthRootsFinset n (1 : ZMod p) with hμ
  set m := (p - 1) / 2 with hm
  have hnm : n < m := by omega
  have hmp : m < p := by omega
  refine ⟨?_, ?_⟩
  · set S : ZMod p → ℤ := fun x => ∑ a ∈ μ, (quadraticChar (ZMod p) (x + -a) : ℤ) with hS
    have hb : ∀ x, |S x| ≤ n := by
      intro x
      calc |S x| ≤ ∑ a ∈ μ, |(quadraticChar (ZMod p) (x + -a) : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ μ, (1 : ℤ) := Finset.sum_le_sum fun a _ => chi_abs_le _
        _ = n := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    have hc : ∀ x, |(n : ℤ) * (quadraticChar (ZMod p) x : ℤ)| ≤ n := by
      intro x
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (by positivity) (chi_abs_le _)
    have h4z : (4 * n : ℤ) < p := by exact_mod_cast h4
    have hsum := rangeSum_eq_of_int (rootPoly p n)
      (fun x => ((2 * n : ℕ) : ℤ) + S x - (n : ℤ) * (quadraticChar (ZMod p) x : ℤ))
      (fun x => by rw [rootPoly_eval h2 n x]; simp only [hS]; push_cast; ring)
      (fun x => by
        have := (abs_le.mp (hb x)).1; have := (abs_le.mp (hc x)).2; push_cast; linarith)
      (fun x => by
        have := (abs_le.mp (hb x)).2; have := (abs_le.mp (hc x)).1; push_cast; linarith)
    have hS0 : ∑ x : ZMod p, S x = 0 := by
      simp only [hS]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun a _ => sum_chi_shift h2 (-a)
    have hT0 : ∑ x : ZMod p, (n : ℤ) * (quadraticChar (ZMod p) x : ℤ) = 0 := by
      rw [← Finset.mul_sum, quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact h2),
        mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hS0, hT0, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have : (rangeSum (rootPoly p n) : ℤ) = ((2 * n * p : ℕ) : ℤ) := by
      rw [hsum]; push_cast; ring
    exact_mod_cast this
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [rootPoly_coeff, if_neg (by omega)]
      rcases lt_trichotomy N m with hNm | hNm | hNm
      · rw [powSum_mu hζ (by omega) (by omega : 0 < m - N) (by omega), if_neg hNm.ne]
        simp
      · rw [hNm, Nat.sub_self, if_pos rfl, Nat.choose_self]
        simp [hζ.card_nthRootsFinset]
      · rw [Nat.choose_eq_zero_of_lt hNm, if_neg hNm.ne']
        simp
    · rw [rootPoly_coeff, if_neg (by omega), if_neg (by omega), show m - (m - n) = n by omega,
        powSum_mu_self hζ (by omega), zero_add, mul_zero, sub_zero]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (choose_ne_zero hmp (by omega))) (natCast_ne_zero_of_lt (by omega) (by omega))

/-! ### Theorem D -/

/-- **Theorem D.** If `P` has positive degree and range sum `k p` with `k ≥ 1`, then
`p ≤ 4 k deg P`, i.e. `deg P ≥ p / (4k)`. -/
theorem theorem_D (P : Polynomial (ZMod p)) (k : ℕ) (hk : 0 < k) (hP : 0 < P.natDegree)
    (hsum : rangeSum P = k * p) : p ≤ 4 * k * P.natDegree := by
  classical
  set B := (univ : Finset (ZMod p)).filter (fun x => 2 * k ≤ (P.eval x).val) with hB
  set Z := (univ : Finset (ZMod p)).filter (fun x => ¬ 2 * k ≤ (P.eval x).val) with hZ
  have hBZ : #B + #Z = p := by
    rw [hB, hZ, Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  have hBle : k * (2 * #B) ≤ k * p := by
    calc k * (2 * #B) = ∑ _x ∈ B, 2 * k := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ x ∈ B, (P.eval x).val := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x, (P.eval x).val := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = k * p := by rw [← hsum]; rfl
  have hB2 : 2 * #B ≤ p := Nat.le_of_mul_le_mul_left hBle hk
  set Q := ∏ s ∈ range (2 * k), (P - C (s : ZMod p)) with hQ
  have hQ0 : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun s _ h => ?_
    have := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_C] at this
    omega
  have hZsub : Z ⊆ Q.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, hQ, eval_prod]
    refine Finset.prod_eq_zero (i := (P.eval x).val)
      (Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega)) ?_
    rw [eval_sub, eval_C, ZMod.natCast_zmod_val, sub_self]
  have hQdeg : Q.natDegree ≤ 2 * k * P.natDegree := by
    refine (natDegree_prod_le _ _).trans ?_
    simp only [natDegree_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, le_refl]
  have hZ' : #Z ≤ 2 * k * P.natDegree :=
    (Finset.card_le_card hZsub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' Q).trans hQdeg))
  linarith

/-- Theorem D for reduced polynomials (`deg P < p`): `k ≥ 1` is automatic. -/
theorem theorem_D_reduced (P : Polynomial (ZMod p)) (k : ℕ) (hP : 0 < P.natDegree)
    (hdeg : P.natDegree < p) (hsum : rangeSum P = k * p) : p ≤ 4 * k * P.natDegree := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exfalso
    subst hk
    have hz : ∀ x, P.eval x = 0 := by
      intro x
      have h0 : rangeSum P = 0 := by rw [hsum, zero_mul]
      unfold rangeSum at h0
      exact (ZMod.val_eq_zero _).mp
        ((Finset.sum_eq_zero_iff.mp h0) x (Finset.mem_univ x))
    have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := id) Function.injective_id hz
      (by rw [ZMod.card]; exact hdeg)
    rw [this, natDegree_zero] at hP
    exact lt_irrefl 0 hP
  · exact theorem_D P k hk hP hsum

end Prime

end KissPolynomialRangeSum
