import Mathlib

/-!
# Bombieri–Weyl ED degree of the secant variety of the rational normal curve

Let `X_d = σ₂(v_d(ℙ¹)) ⊂ ℙ^d`. The paper `paper.tex` proves
`EDdeg_BW(X_d) = (3d² - 9d + 2)/2` for `d ≥ 4` (AGATES open problem list, Problem 14),
as `gEDdeg(X_d) - 2 μ_d` with `gEDdeg(X_d) = (9d² - 39d + 38)/2` and `μ_d = 3·C(d-2,2)`.

## What is formalized

* Closed forms (`two_mul_gEDdeg`, `two_mul_mu`, `two_mul_bwEDdeg`, `gEDdeg_sub_bwEDdeg`), the
  agreement of the polar-degree sum with the Porteous count (`porteousDeg_eq_gEDdeg`), and the
  truncated inverse of the Chern polynomial `(1-3h)^(d-3) (1-h)` behind the Porteous count
  (`porteous_chern_inverse`).
* The weighted Hilbert series of the limit ideal: `(1-t)(1-t²) H_d(t) = N_d(t)` with an explicit
  `H_d` having coefficients in `ℕ` (`hilbert_series_identity`) and `H_d(1) = μ_d`
  (`hilbertPoly_eval_one`).
* The matrix `L(Q) = M_Qᵀ J_BW M_{Q²}` in the chart `Q = u² + b uv + c v²`:
  weighted homogeneity (`Lent_weighted_homogeneous`), vanishing below the anti-diagonal
  (`Lent_eq_zero_of_lt`), the constant anti-diagonal (`Lent_antidiag`), its value at `P₊`
  (`Lent_origin_eq_zero_of_lt`, `Lent_origin_rank_drop`), the right-hand side at `P₊`
  (`rhs_origin`), and the explicit `d = 4` entries with their isolated common zero
  (`Lent_four_one`, `Lent_four_two`, `d4_isolated`).
* The linear-algebra cores of the base-locus theorem and of the isolatedness theorem:
  `base_locus_distinct_roots`, `isolated_case_c_zero`, `isolated_case_double_root`,
  `isolated_case_distinct_roots` (via the strict-convexity lemma `eq_of_normSq_eq`).
* The monomial identity behind the apolar adjoint formula (`apolar_coeff_identity`).

## Not formalized

The geometric reduction (catalecticant description of `X_d`, its tangent spaces), Porteous's
formula itself, generic smoothness, the Hilbert–Burch theorem and the flatness argument
identifying `μ_d` with the colength of the limit ideal.
-/

namespace AgatesBombieriWeylEDDegree

open Finset Polynomial

/-! ## Closed forms -/

/-- Polar degrees `δ₁, δ₂, δ₃` of `X_d` (`δ₀ = 0`). -/
def polar1 (d : ℕ) : ℕ := 2 * (d - 2) * (d - 3)
def polar2 (d : ℕ) : ℕ := 2 * (d - 1) * (d - 3)
def polar3 (d : ℕ) : ℕ := (d - 1).choose 2

/-- Generic ED degree as the sum of the polar degrees. -/
def gEDdeg (d : ℕ) : ℕ := polar1 d + polar2 d + polar3 d

/-- Degree `[h²] (1-3h)^{-(d-3)} (1-h)^{-1}` of the Porteous degeneracy locus on `ℙ²`. -/
def porteousDeg (d : ℕ) : ℕ := 1 + 3 * (d - 3) + 9 * (d - 2).choose 2

/-- Local length at each of the two isotropic base points. -/
def mu (d : ℕ) : ℕ := 3 * (d - 2).choose 2

/-- Bombieri–Weyl ED degree: Porteous count minus the two base-point contributions. -/
def bwEDdeg (d : ℕ) : ℕ := gEDdeg d - 2 * mu d

theorem choose_two_aux (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    nlinarith [ih]

theorem porteousDeg_eq_gEDdeg (d : ℕ) (hd : 3 ≤ d) : porteousDeg d = gEDdeg d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  have h1 := choose_two_aux (n + 1)
  have h2 := choose_two_aux (n + 2)
  simp only [porteousDeg, gEDdeg, polar1, polar2, polar3,
    show n + 3 - 3 = n by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 1 = n + 2 by omega]
  nlinarith [h1, h2]

theorem two_mul_gEDdeg (d : ℕ) (hd : 3 ≤ d) :
    (2 * gEDdeg d : ℤ) = 9 * d ^ 2 - 39 * d + 38 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  have h2 := choose_two_aux (n + 2)
  have key : 2 * gEDdeg (n + 3) + 39 * (n + 3) = 9 * (n + 3) ^ 2 + 38 := by
    simp only [gEDdeg, polar1, polar2, polar3,
      show n + 3 - 3 = n by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 1 = n + 2 by omega]
    nlinarith [h2]
  have key' : ((2 * gEDdeg (n + 3) + 39 * (n + 3) : ℕ) : ℤ) = ((9 * (n + 3) ^ 2 + 38 : ℕ) : ℤ) := by
    rw [key]
  push_cast at key' ⊢
  linarith

theorem two_mul_mu (d : ℕ) (hd : 2 ≤ d) :
    (2 * mu d : ℤ) = 3 * ((d : ℤ) - 2) * ((d : ℤ) - 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have h := choose_two_aux n
  have key : ((2 * n.choose 2 + n : ℕ) : ℤ) = ((n * n : ℕ) : ℤ) := by rw [h]
  simp only [mu, show n + 2 - 2 = n by omega]
  push_cast at key ⊢
  linear_combination 3 * key

theorem two_mul_mu_le_gEDdeg (d : ℕ) (hd : 3 ≤ d) : 2 * mu d ≤ gEDdeg d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  have h1 := choose_two_aux (n + 1)
  have h2 := choose_two_aux (n + 2)
  simp only [mu, gEDdeg, polar1, polar2, polar3,
    show n + 3 - 3 = n by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 1 = n + 2 by omega]
  nlinarith [h1, h2]

/-- Main closed form: `2 · EDdeg_BW(X_d) = 3d² - 9d + 2`. -/
theorem two_mul_bwEDdeg (d : ℕ) (hd : 3 ≤ d) :
    (2 * bwEDdeg d : ℤ) = 3 * d ^ 2 - 9 * d + 2 := by
  have hle := two_mul_mu_le_gEDdeg d hd
  have hg := two_mul_gEDdeg d hd
  have hm := two_mul_mu d (by omega)
  have hb : ((bwEDdeg d : ℕ) : ℤ) = (gEDdeg d : ℤ) - 2 * (mu d : ℤ) := by
    rw [bwEDdeg, Nat.cast_sub hle, Nat.cast_mul]
    norm_num
  rw [hb]
  linear_combination hg - 2 * hm

/-- The ED defect equals `2 μ_d = 3 (d-2)(d-3)`. -/
theorem gEDdeg_sub_bwEDdeg (d : ℕ) (hd : 3 ≤ d) :
    gEDdeg d - bwEDdeg d = 2 * mu d := by
  have hle := two_mul_mu_le_gEDdeg d hd
  simp only [bwEDdeg]
  omega

theorem bwEDdeg_table :
    (List.range 10).map (fun i => bwEDdeg (i + 3)) = [1, 7, 16, 28, 43, 61, 82, 106, 133, 163] := by
  decide

theorem gEDdeg_table :
    (List.range 10).map (fun i => gEDdeg (i + 3)) = [1, 13, 34, 64, 103, 151, 208, 274, 349, 433] := by
  decide

/-- Truncation of `(1-3X)^m` modulo `X³`. -/
theorem one_sub_three_X_pow (m : ℕ) :
    ∃ q : ℤ[X], (1 - 3 * X) ^ m =
      1 - 3 * (m : ℤ[X]) * X + 9 * ((m.choose 2 : ℕ) : ℤ[X]) * X ^ 2 + X ^ 3 * q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * (1 - 3 * X) - 27 * ((m.choose 2 : ℕ) : ℤ[X]), ?_⟩
    rw [pow_succ, hq, Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast
    ring

/-- `1 + (3(d-3)+1) h + porteousDeg(d) h²` inverts the Chern polynomial
`c(A) = (1-3h)^(d-3) (1-h)` modulo `h³`, so `porteousDeg d = [h²] c(B - A)`. -/
theorem porteous_chern_inverse (d : ℕ) (hd : 3 ≤ d) :
    (X : ℤ[X]) ^ 3 ∣ (1 - 3 * X) ^ (d - 3) * (1 - X) *
      (1 + ((3 * (d - 3) + 1 : ℕ) : ℤ[X]) * X + ((porteousDeg d : ℕ) : ℤ[X]) * X ^ 2) - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  obtain ⟨q, hq⟩ := one_sub_three_X_pow n
  have h := choose_two_aux n
  have hcast : (((2 * n.choose 2 + n : ℕ)) : ℤ[X]) = ((n * n : ℕ) : ℤ[X]) := by rw [h]
  push_cast at hcast
  simp only [porteousDeg, show n + 3 - 3 = n by omega, show n + 3 - 2 = n + 1 by omega]
  rw [hq, Nat.choose_succ_succ', Nat.choose_one_right]
  push_cast
  generalize ((n.choose 2 : ℕ) : ℤ[X]) = C at hcast ⊢
  generalize (n : ℤ[X]) = N at hcast ⊢
  -- Coefficients of `X³, X⁴, X⁵` of the degree-2 truncation times `(1-X)(1 + a₁X + a₂X²)`.
  refine ⟨(-(1 + 3 * N + 9 * (N + C)) - 3 * N * (9 * N + 9 * C) + 9 * C * (3 * N))
    + (3 * N * (1 + 3 * N + 9 * (N + C)) + 9 * C * (9 * N + 9 * C)) * X
    - 9 * C * (1 + 3 * N + 9 * (N + C)) * X ^ 2
    + q * (1 - X) * (1 + (3 * N + 1) * X + (1 + 3 * N + 9 * (N + C)) * X ^ 2), ?_⟩
  linear_combination (9 : ℤ[X]) * X ^ 2 * hcast

/-! ## The weighted Hilbert series of the limit ideal -/

/-- `N_d(t) = 1 - t^{2d-6} - t^{2d-5} - t^{2d-4} + t^{3d-8} + t^{3d-7}`. -/
noncomputable def hilbertNum (d : ℕ) : ℤ[X] :=
  1 - X ^ (2 * d - 6) - X ^ (2 * d - 5) - X ^ (2 * d - 4) + X ^ (3 * d - 8) + X ^ (3 * d - 7)

/-- `H_d(t) = Σ_{i < d-3} Σ_{j < 2(d-3)+1-i} t^{2i+j}`. -/
noncomputable def hilbertPoly (d : ℕ) : ℤ[X] :=
  ∑ i ∈ range (d - 3), ∑ j ∈ range (2 * (d - 3) + 1 - i), X ^ (2 * i + j)

theorem hilbert_series_identity (d : ℕ) (hd : 3 ≤ d) :
    (1 - X) * (1 - X ^ 2) * hilbertPoly d = hilbertNum d := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 3 := ⟨d - 3, by omega⟩
  simp only [hilbertPoly, hilbertNum, show a + 3 - 3 = a by omega,
    show 2 * (a + 3) - 6 = 2 * a by omega, show 2 * (a + 3) - 5 = 2 * a + 1 by omega,
    show 2 * (a + 3) - 4 = 2 * a + 2 by omega, show 3 * (a + 3) - 8 = 3 * a + 1 by omega,
    show 3 * (a + 3) - 7 = 3 * a + 2 by omega]
  have h1 : (1 - X) * ∑ i ∈ range a, ∑ j ∈ range (2 * a + 1 - i), (X : ℤ[X]) ^ (2 * i + j)
      = ∑ i ∈ range a, ((X : ℤ[X]) ^ (2 * i) - X ^ (2 * a + 1 + i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < a := Finset.mem_range.mp hi
    have hs : ∑ j ∈ range (2 * a + 1 - i), (X : ℤ[X]) ^ (2 * i + j)
        = X ^ (2 * i) * ∑ j ∈ range (2 * a + 1 - i), (X : ℤ[X]) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => pow_add _ _ _
    rw [hs, mul_left_comm, mul_neg_geom_sum, mul_sub, mul_one, ← pow_add,
      show 2 * i + (2 * a + 1 - i) = 2 * a + 1 + i by omega]
  have h2 : ∑ i ∈ range a, ((X : ℤ[X]) ^ (2 * i) - X ^ (2 * a + 1 + i))
      = ∑ i ∈ range a, ((X : ℤ[X]) ^ 2) ^ i - X ^ (2 * a + 1) * ∑ i ∈ range a, (X : ℤ[X]) ^ i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => (pow_mul _ _ _)
    · exact Finset.sum_congr rfl fun i _ => (pow_add _ _ _)
  calc (1 - X) * (1 - X ^ 2) * ∑ i ∈ range a, ∑ j ∈ range (2 * a + 1 - i), (X : ℤ[X]) ^ (2 * i + j)
      = (1 - X ^ 2) * ((1 - X) * ∑ i ∈ range a, ∑ j ∈ range (2 * a + 1 - i),
          (X : ℤ[X]) ^ (2 * i + j)) := by ring
    _ = (1 - X ^ 2) * ∑ i ∈ range a, ((X : ℤ[X]) ^ 2) ^ i
          - X ^ (2 * a + 1) * (1 + X) * ((1 - X) * ∑ i ∈ range a, (X : ℤ[X]) ^ i) := by
        rw [h1, h2]; ring
    _ = (1 - ((X : ℤ[X]) ^ 2) ^ a) - X ^ (2 * a + 1) * (1 + X) * (1 - X ^ a) := by
        rw [mul_neg_geom_sum, mul_neg_geom_sum]
    _ = 1 - X ^ (2 * a) - X ^ (2 * a + 1) - X ^ (2 * a + 2) + X ^ (3 * a + 1)
          + X ^ (3 * a + 2) := by ring

theorem sum_range_sub_aux (c : ℕ) :
    ∀ a, a ≤ c → 2 * ∑ i ∈ range a, (c - i) + a * a = a * (2 * c + 1) := by
  intro a
  induction a with
  | zero => intro _; simp
  | succ a ih =>
    intro ha
    have ih' := ih (by omega)
    have hca : c - a + a = c := Nat.sub_add_cancel (by omega)
    rw [Finset.sum_range_succ]
    nlinarith [ih', hca]

theorem hilbertPoly_eval_one (d : ℕ) (hd : 3 ≤ d) :
    (hilbertPoly d).eval 1 = (mu d : ℤ) := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 3 := ⟨d - 3, by omega⟩
  have hs := sum_range_sub_aux (2 * a + 1) a (by omega)
  have hc := choose_two_aux (a + 1)
  have hnat : ∑ i ∈ range a, (2 * a + 1 - i) = 3 * (a + 1).choose 2 := by nlinarith [hs, hc]
  simp only [hilbertPoly, mu, show a + 3 - 3 = a by omega, show a + 3 - 2 = a + 1 by omega,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [← hnat, Nat.cast_sum]

/-! ## The matrix `L(Q)` in the chart `Q = u² + b uv + c v²` -/

variable {K : Type*} [Field K]

/-- Coefficients of `Q = u² + b uv + c v²` indexed by the power of `v`. -/
def qc (b c : K) (m : ℕ) : K :=
  if m = 0 then 1 else if m = 1 then b else if m = 2 then c else 0

/-- Coefficients of `Q²` indexed by the power of `v`. -/
def q2c (b c : K) (n : ℕ) : K := ∑ m ∈ range (n + 1), qc b c m * qc b c (n - m)

/-- Anti-diagonal Bombieri–Weyl Gram entry `C(d,k)⁻¹` in the isotropic basis. -/
def bwWeight (d k : ℕ) : K := ((d.choose k : ℕ) : K)⁻¹

/-- Entry `(i, j)` of `L(Q) = M_Qᵀ J_BW M_{Q²}`. -/
def Lent (d : ℕ) (b c : K) (i j : ℕ) : K :=
  ∑ k ∈ range (d + 1),
    if i ≤ k ∧ k + j ≤ d then qc b c (k - i) * bwWeight d k * q2c b c (d - k - j) else 0

/-- Entry `i` of the right-hand side `M_Qᵀ J_BW f`, with `f` in the basis `u^{d-k} v^k`. -/
def rhs (d : ℕ) (b c : K) (f : ℕ → K) (i : ℕ) : K :=
  ∑ k ∈ range (d + 1), if i ≤ k then qc b c (k - i) * bwWeight d k * f (d - k) else 0

theorem qc_scale (t b c : K) (m : ℕ) : qc (t * b) (t ^ 2 * c) m = t ^ m * qc b c m := by
  unfold qc
  by_cases h0 : m = 0
  · subst h0; simp
  by_cases h1 : m = 1
  · subst h1; simp
  by_cases h2 : m = 2
  · subst h2; simp
  · simp [h0, h1, h2]

theorem q2c_scale (t b c : K) (n : ℕ) : q2c (t * b) (t ^ 2 * c) n = t ^ n * q2c b c n := by
  simp only [q2c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [qc_scale, qc_scale]
  have : t ^ n = t ^ m * t ^ (n - m) := by rw [← pow_add]; congr 1; omega
  rw [this]
  ring

/-- Weighted homogeneity: `wt(b) = 1`, `wt(c) = 2`, `wt(L_{ij}) = d - i - j`. -/
theorem Lent_weighted_homogeneous (d : ℕ) (t b c : K) (i j : ℕ) (h : i + j ≤ d) :
    Lent d (t * b) (t ^ 2 * c) i j = t ^ (d - i - j) * Lent d b c i j := by
  simp only [Lent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [qc_scale, q2c_scale]
    have : t ^ (d - i - j) = t ^ (k - i) * t ^ (d - k - j) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    ring
  · simp

theorem Lent_eq_zero_of_lt (d : ℕ) (b c : K) (i j : ℕ) (h : d < i + j) : Lent d b c i j = 0 := by
  simp only [Lent]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [if_neg (show ¬(i ≤ k ∧ k + j ≤ d) by omega)]

theorem Lent_antidiag (d : ℕ) (b c : K) (i j : ℕ) (h : i + j = d) :
    Lent d b c i j = bwWeight d i := by
  simp only [Lent]
  rw [Finset.sum_eq_single i]
  · rw [if_pos (show i ≤ i ∧ i + j ≤ d by omega), show i - i = 0 by omega,
      show d - i - j = 0 by omega]
    simp [qc, q2c]
  · intro k _ hk
    rw [if_neg (show ¬(i ≤ k ∧ k + j ≤ d) by omega)]
  · intro hi
    exact absurd (Finset.mem_range.mpr (by omega)) hi

/-- At `P₊ = [u²]` (`b = c = 0`) every entry off the anti-diagonal vanishes. -/
theorem Lent_origin_eq_zero_of_lt (d : ℕ) (i j : ℕ) (h : i + j < d) :
    Lent d (0 : K) 0 i j = 0 := by
  have := Lent_weighted_homogeneous d (0 : K) 1 1 i j h.le
  simp only [mul_one] at this
  rw [zero_pow two_ne_zero] at this
  rw [this, zero_pow (show d - i - j ≠ 0 by omega), zero_mul]

/-- At `P₊` the first two columns of the `(d-1) × (d-3)` matrix `L` vanish, so `rank L < d - 3`. -/
theorem Lent_origin_rank_drop (d : ℕ) (i j : ℕ) (hi : i ≤ d - 2) (hj : j ≤ 1) (hd : 4 ≤ d) :
    Lent d (0 : K) 0 i j = 0 :=
  Lent_origin_eq_zero_of_lt d i j (by omega)

theorem rhs_origin (d : ℕ) (f : ℕ → K) (i : ℕ) (hi : i ≤ d) :
    rhs d (0 : K) 0 f i = bwWeight d i * f (d - i) := by
  simp only [rhs]
  rw [Finset.sum_eq_single i]
  · simp [qc]
  · intro k _ hk
    split_ifs with hik
    · have : k - i ≠ 0 := by omega
      simp [qc, this]
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem Lent_four_one (b c : ℂ) : Lent 4 b c 1 0 = b * (b ^ 2 + 8 * c) / 6 := by
  simp [Lent, q2c, qc, bwWeight, Finset.sum_range_succ,
    show Nat.choose 4 1 = 4 by rfl, show Nat.choose 4 2 = 6 by rfl]
  ring

theorem Lent_four_two (b c : ℂ) : Lent 4 b c 2 0 = 2 / 3 * (b ^ 2 + 2 * c) := by
  simp [Lent, q2c, qc, bwWeight, Finset.sum_range_succ, show Nat.choose 4 2 = 6 by rfl]
  ring

/-- For `d = 4` the limit ideal `(M₀[1,0], M₀[2,0])` vanishes only at `P₊`. -/
theorem d4_isolated (b c : ℂ) (h1 : Lent 4 b c 1 0 = 0) (h2 : Lent 4 b c 2 0 = 0) :
    b = 0 ∧ c = 0 := by
  rw [Lent_four_one] at h1
  rw [Lent_four_two] at h2
  have hb3 : b ^ 3 = 0 := by linear_combination (-2 : ℂ) * h1 + 2 * b * h2
  have hb : b = 0 := pow_eq_zero_iff (by norm_num) |>.mp hb3
  subst hb
  refine ⟨rfl, ?_⟩
  linear_combination (3 / 4 : ℂ) * h2

/-! ## Linear-algebra cores of the base-locus and isolatedness theorems -/

/-- Base locus, distinct roots `r₁ ≠ r₂` of `Q`: the two vanishing conditions at `(r₁, 1)`
force `c₁ = c₂ = 0` (here `d = n + 1`). -/
theorem base_locus_distinct_roots (n : ℕ) (r1 r2 c1 c2 : ℂ) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0)
    (h12 : r1 ≠ r2)
    (e1 : c1 * (2 * r1) ^ (n + 1) + c2 * (r1 + r2) ^ (n + 1) = 0)
    (e2 : c1 * (2 * r1) ^ n + c2 * (r1 + r2) ^ n = 0)
    (e3 : c1 * (r1 + r2) ^ (n + 1) + c2 * (2 * r2) ^ (n + 1) = 0) :
    c1 = 0 ∧ c2 = 0 := by
  by_cases hs : r1 + r2 = 0
  · rw [hs, zero_pow (show n + 1 ≠ 0 by omega), mul_zero, add_zero] at e1
    rw [hs, zero_pow (show n + 1 ≠ 0 by omega), mul_zero, zero_add] at e3
    have hc1 : c1 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ (mul_ne_zero two_ne_zero h1))
    have hc2 : c2 = 0 := by
      rcases mul_eq_zero.mp e3 with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ (mul_ne_zero two_ne_zero h2))
    exact ⟨hc1, hc2⟩
  · have key : c1 * (2 * r1) ^ n * (r1 - r2) = 0 := by
      linear_combination e1 - (r1 + r2) * e2
    have hA : (2 * r1) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero h1)
    have hc1 : c1 = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact h'
        · exact absurd h' hA
      · exact absurd (sub_eq_zero.mp h) h12
    subst hc1
    refine ⟨rfl, ?_⟩
    rw [zero_mul, zero_add] at e2
    rcases mul_eq_zero.mp e2 with h | h
    · exact h
    · exact absurd h (pow_ne_zero n hs)

/-- Isolatedness, case `c = 0`, `b ≠ 0` (`d = n + 1 ≥ 2`): `u² ∣ c₀ v^d + c₁ u^d + c₂ (u - bv)^d`
gives `c₂ = c₀ = 0`. -/
theorem isolated_case_c_zero (n : ℕ) (b c0 c2 : ℂ) (hb : b ≠ 0)
    (e0 : c0 + c2 * (-b) ^ (n + 1) = 0) (e1 : ((n : ℂ) + 1) * c2 * (-b) ^ n = 0) :
    c0 = 0 ∧ c2 = 0 := by
  have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hbn : (-b) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hb)
  have hc2 : c2 = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hn
      · exact h'
    · exact absurd h hbn
  subst hc2
  simpa using e0

/-- Isolatedness, double root (`d = n + 2`): with `A = c₁ r^d`, `B = c₂ r^{d-1}` the conditions
`g'(0) = 0` and `2 g''(0) = 0` force `A = B = 0`. -/
theorem isolated_case_double_root (n : ℕ) (A B : ℂ)
    (e1 : ((n : ℂ) + 2) * 2 ^ (n + 1) * A + ((n : ℂ) + 1) * 2 ^ n * B = 0)
    (e2 : ((n : ℂ) + 2) * ((n : ℂ) + 1) * 2 ^ (n + 1) * A + ((n : ℂ) + 1) * n * 2 ^ n * B = 0) :
    A = 0 ∧ B = 0 := by
  have hA' : ((n : ℂ) + 2) * 2 ^ (n + 1) * A = 0 := by linear_combination e2 - (n : ℂ) * e1
  have hn2 : ((n : ℂ) + 2) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hA : A = 0 := by
    rcases mul_eq_zero.mp hA' with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hn2
      · exact absurd h' (pow_ne_zero _ two_ne_zero)
    · exact h
  subst hA
  refine ⟨rfl, ?_⟩
  rw [mul_zero, zero_add] at e1
  rcases mul_eq_zero.mp e1 with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hn1
    · exact absurd h' (pow_ne_zero _ two_ne_zero)
  · exact h

/-- Strict convexity of the Euclidean norm on `ℂ`, in squared form:
`|A| = |S| = |B|` and `2S = A + B` force `A = B`. -/
theorem eq_of_normSq_eq (A B S : ℂ) (hS : 2 * S = A + B)
    (hAS : Complex.normSq A = Complex.normSq S) (hBS : Complex.normSq B = Complex.normSq S) :
    A = B := by
  have par : Complex.normSq (A + B) + Complex.normSq (A - B)
      = 2 * Complex.normSq A + 2 * Complex.normSq B := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im]
    ring
  have h2S : Complex.normSq (A + B) = 4 * Complex.normSq S := by
    rw [← hS, Complex.normSq_mul, Complex.normSq_ofNat]
    norm_num
  have h0 : Complex.normSq (A - B) = 0 := by linarith
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)

/-- Isolatedness, distinct roots (`d = n + 1`, `n ≥ 1`): the conditions
`F_u(r₁,1) = F_u(r₂,1) = F(r₁,1) - F(r₂,1) = 0` force `c₁ = c₂ = 0`. -/
theorem isolated_case_distinct_roots (n : ℕ) (hn : n ≠ 0) (r1 r2 c1 c2 : ℂ)
    (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (h12 : r1 ≠ r2)
    (e1 : c1 * (2 * r1) ^ n + c2 * (r1 + r2) ^ n = 0)
    (e2 : c1 * (r1 + r2) ^ n + c2 * (2 * r2) ^ n = 0)
    (e3 : c1 * ((2 * r1) ^ (n + 1) - (r1 + r2) ^ (n + 1))
      + c2 * ((r1 + r2) ^ (n + 1) - (2 * r2) ^ (n + 1)) = 0) :
    c1 = 0 ∧ c2 = 0 := by
  set A := 2 * r1 with hAdef
  set B := 2 * r2 with hBdef
  set S := r1 + r2 with hSdef
  have hA : A ≠ 0 := mul_ne_zero two_ne_zero h1
  have hB : B ≠ 0 := mul_ne_zero two_ne_zero h2
  have hAB : A ≠ B := fun h => h12 (by
    have : 2 * r1 = 2 * r2 := h
    exact mul_left_cancel₀ two_ne_zero this)
  have h2S : 2 * S = A + B := by simp only [hAdef, hBdef, hSdef]; ring
  have hAn : A ^ n ≠ 0 := pow_ne_zero _ hA
  have hBn : B ^ n ≠ 0 := pow_ne_zero _ hB
  by_cases hc2 : c2 = 0
  · subst hc2
    simp only [zero_mul, add_zero] at e1
    exact ⟨(mul_eq_zero.mp e1).resolve_right hAn, rfl⟩
  exfalso
  -- From `e1`, `c₁ Aⁿ = -c₂ Sⁿ`; then `e2` gives `AⁿBⁿ = S²ⁿ`.
  have hstar : c2 * (A ^ n * B ^ n - S ^ n * S ^ n) = 0 := by
    linear_combination A ^ n * e2 - S ^ n * e1
  have hstar' : A ^ n * B ^ n = S ^ n * S ^ n :=
    sub_eq_zero.mp ((mul_eq_zero.mp hstar).resolve_left hc2)
  -- `e3` then factors as `c₂ Aⁿ (B - A)/2 (Sⁿ - Bⁿ) = 0`.
  have hthird : c2 * (A ^ n * ((B - A) * (S ^ n - B ^ n))) = 0 := by
    linear_combination (2 : ℂ) * A ^ n * e3 - (2 : ℂ) * (A ^ (n + 1) - S ^ (n + 1)) * e1
      + (2 : ℂ) * c2 * S * hstar' - c2 * A ^ n * (S ^ n + B ^ n) * h2S
  have hSB : S ^ n = B ^ n := by
    rcases mul_eq_zero.mp hthird with h | h
    · exact absurd h hc2
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hAn
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd (sub_eq_zero.mp h'').symm hAB
        · exact sub_eq_zero.mp h''
  have hAS : A ^ n = S ^ n := by
    rw [← hSB] at hstar'
    exact mul_right_cancel₀ (by rw [hSB]; exact hBn) hstar'
  have nA : Complex.normSq A = Complex.normSq S := by
    have := congrArg Complex.normSq hAS
    rw [map_pow, map_pow] at this
    exact (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hn).mp this
  have nB : Complex.normSq B = Complex.normSq S := by
    have := congrArg Complex.normSq hSB.symm
    rw [map_pow, map_pow] at this
    exact (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hn).mp this
  exact hAB (eq_of_normSq_eq A B S h2S nA nB)

/-! ## Apolarity -/

/-- Monomial identity behind `⟨P R, f⟩_d = ((d-m)!/d!) ⟨R, P(∂) f⟩_{d-m}` with
`d - m = a + r`, `m = j + e`, `k = j + r`. -/
theorem apolar_coeff_identity (a r j e : ℕ) :
    ((a + r).factorial : ℚ) / (a + r + j + e).factorial *
      (((a + e).factorial * (j + r).factorial : ℕ) / ((a.factorial * r.factorial : ℕ) : ℚ)) *
      (((a + r).choose r : ℕ) : ℚ)⁻¹ = (((a + r + j + e).choose (j + r) : ℕ) : ℚ)⁻¹ := by
  rw [Nat.cast_choose ℚ (show r ≤ a + r by omega),
    Nat.cast_choose ℚ (show j + r ≤ a + r + j + e by omega),
    show a + r - r = a by omega, show a + r + j + e - (j + r) = a + e by omega]
  push_cast
  have h1 : ((a + r).factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((a + r + j + e).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (a.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (r.factorial : ℚ) ≠ 0 := by positivity
  have h5 : ((a + e).factorial : ℚ) ≠ 0 := by positivity
  have h6 : ((j + r).factorial : ℚ) ≠ 0 := by positivity
  field_simp

end AgatesBombieriWeylEDDegree
