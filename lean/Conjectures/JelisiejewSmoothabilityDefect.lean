import Mathlib

/-!
# Jelisiejew, Problem XXXV: the smoothability defect of finite schemes

J. Jelisiejew (*Open problems in deformations of Artinian algebras, Hilbert schemes and
around*, arXiv:2307.08777v2, Problem XXXV) defines, for a finite subscheme `Γ ⊆ 𝔸ⁿ`, the
smoothability defect `δ(Γ)` as the least `deg Γ' - deg Γ` over finite smoothable `Γ' ⊇ Γ`, and
asks whether `δ(Γ) > deg Γ` can happen. The accompanying paper (`paper.tex`) proves that it does
for every degree `d ≥ 25`, by an incidence dimension count on the family `𝒱_{n,s,r}` of local
schemes with `𝔪^{s+1} ⊆ I ⊆ 𝔪^s`, and for Gorenstein schemes for every even `d ≥ 48`.

## Scope

This file proves the algebraic and arithmetic ingredients of those arguments that do not need
Hilbert schemes:

* **Monomial envelope** (`prod_X_pow_mem_flatLimit`, `maxIdeal_pow_le_flatLimit`,
  `gridPoint_injective`): over `k[t]`, the ideal of the `t`-scaled simplex grid
  `{(t c_{a₁}, …, t c_{aₙ}) : Σ aᵢ ≤ s}` specializes at `t = 0` to an ideal containing
  `𝔪^{s+1}`; the grid points are pairwise distinct over `k[t]` when `c` is injective.
* **Ambient independence, separating step** (`exists_perturb_injective`,
  `adjoin_eq_top_of_injective`, `exists_generator`): an element of `Kᴺ` with pairwise distinct
  coordinates generates `Kᴺ` as a `K`-algebra, and such an element is obtained from any element by
  a perturbation `t • c` with `t` in an infinite subfield.
* **Submultiplicativity** (`hull_growth_limit`): if `σ(a + b) ≤ σ(a) σ(b)` and `σ ≥ 1`, then
  `σ(m)^{1/m}` converges (Fekete), with limit at least `d` when `σ(m) ≥ dᵐ`.
* **Fiber bounds** (`fiber_codim_bound`, `gorenstein_socle_bound`): the linear algebra of the
  fibers of the incidence correspondences in Lemmas 3.2 and 4.2 of the paper.
* **Apolarity** (`le_apolarAnn_iff`, `catalecticant_linearIndependent`): `I ⊆ Ann(F)` iff
  `λ_F(I) = 0`, and the catalecticant of `F₀ = Σ yᵢ^{[3]}` has rank `n` over every field.
* **Dimension counts** (`dimCount_lt`, `dimCount_ge`, `exceeds_degree`, `witness_25`,
  `quadratic_lower_bound`, `quadratic_all_degrees`, `fixed_dim_bound`, `gorenstein_dimCount_lt`,
  `gorenstein_exceeds_degree`): for every `j` below the bound `lb n s r` the incidence variety has
  dimension `< dim 𝒱_{n,s,r}`, the bound exceeds `d` for every `d ≥ 25`, and the explicit
  quadratic and fixed-dimension estimates.

Proved in `paper.tex` only: the definitions of the smoothable component and of `δ` through
Hilbert schemes, the split complete-DVR smoothing (Lemma 2.1), freeness of the image module and
the remaining steps of ambient independence and additivity (Lemmas 2.2, 2.3), flatness of the grid
family, semicontinuity (Proposition 2.5), the dimension bound for the punctual smoothable locus
(Lemma 3.1), closedness of the incidence loci and the theorem on dimension of fibers, and the
limit `δ / d^{1 - 1/n} → n (n!)^{-1/n}`.
-/

open Finset Filter Topology

namespace JelisiejewSmoothabilityDefect

/-! ## Binomial bookkeeping

`dimTop n s = dim 𝔪^s / 𝔪^{s+1} = C(n+s-1, n-1)` (for `n ≥ 1`) and `colen n s = dim R / 𝔪^s = C(n+s-1, n)`. -/

/-- `dim_k 𝔪^s / 𝔪^{s+1}` in `k[x₁, …, xₙ]` (for `n ≥ 1`). -/
def dimTop (n s : ℕ) : ℕ := Nat.choose (n + s - 1) (n - 1)

/-- `dim_k k[x₁, …, xₙ] / 𝔪^s`. -/
def colen (n s : ℕ) : ℕ := Nat.choose (n + s - 1) n

/-- `colen n s + dimTop n s = C(n+s, n) = dim_k R / 𝔪^{s+1}`. -/
theorem colen_add_dimTop (n s : ℕ) (hn : 1 ≤ n) :
    colen n s + dimTop n s = Nat.choose (n + s) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : m + 1 + s - 1 = m + s := by omega
  have h2 : m + 1 + s = m + s + 1 := by omega
  rw [h2]
  simp only [colen, dimTop, h1, Nat.add_sub_cancel, Nat.choose_succ_succ']
  ring

/-- The identity `n · T_{s-1} = s · S_s`. -/
theorem mul_colen (n s : ℕ) (hn : 1 ≤ n) : n * colen n s = s * dimTop n s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : m + 1 + s - 1 = m + s := by omega
  have h := Nat.choose_succ_right_eq (m + s) m
  have h3 : m + s - m = s := by omega
  simp only [colen, dimTop, h1, Nat.add_sub_cancel]
  rw [h3] at h
  linarith

theorem choose_two_mul (m : ℕ) : 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at h
  have e1 : m + 2 - 1 = m + 1 := by omega
  rw [e1] at h
  simp only [Nat.factorial, Nat.sub_zero] at h
  linarith

theorem choose_three_mul (n : ℕ) : 6 * Nat.choose (n + 2) 3 = n * (n + 1) * (n + 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at h
  have e1 : n + 2 - 1 = n + 1 := by omega
  have e2 : n + 2 - 2 = n := by omega
  rw [e1, e2] at h
  simp only [Nat.factorial, Nat.sub_zero] at h
  linarith

theorem colen_two (n : ℕ) : colen n 2 = n + 1 := by
  simp only [colen, show n + 2 - 1 = n + 1 by omega, Nat.choose_succ_self_right]

theorem dimTop_two (n : ℕ) (hn : 1 ≤ n) : 2 * dimTop n 2 = n * (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : m + 1 + 2 - 1 = m + 2 := by omega
  simp only [dimTop, h1, Nat.add_sub_cancel]
  rw [Nat.choose_symm_add, choose_two_mul]
  ring

/-! ## The incidence dimension count (Theorem B)

For `[L] ∈ 𝒱_{n,s,r}` (dimension `r (S_s - r)`) and `N = d + j`, the incidence variety of
Lemma 3.2 has dimension at most `n (N - 1) - 1 + r j`. -/

/-- `Δ(n, s, r) = r (S_s - r) - n (T_{s-1} + r - 1) + 1`. -/
def Delta (n s r : ℕ) : ℤ :=
  (r : ℤ) * ((dimTop n s : ℤ) - r) - n * ((colen n s : ℤ) + r - 1) + 1

/-- The lower bound `⌈Δ / (n + r)⌉` (or `0` when `Δ ≤ 0`) of Theorem B. -/
def lb (n s r : ℕ) : ℤ :=
  if Delta n s r ≤ 0 then 0 else (Delta n s r + n + r - 1) / (n + r)

/-- Upper bound of the incidence dimension for defect `j`. -/
def dimCount (n s r : ℕ) (j : ℤ) : ℤ :=
  n * ((colen n s : ℤ) + r + j - 1) - 1 + r * j

theorem lb_nonneg (n s r : ℕ) : 0 ≤ lb n s r := by
  unfold lb
  split_ifs with h
  · exact le_refl 0
  · exact Int.ediv_nonneg (by omega) (by omega)

theorem Delta_le_lb_mul (n s r : ℕ) (hn : 1 ≤ n) : Delta n s r ≤ lb n s r * (n + r) := by
  have hpos : (0 : ℤ) < n + r := by omega
  unfold lb
  split_ifs with h
  · simpa using h
  · have h1 := Int.mul_ediv_add_emod (Delta n s r + n + r - 1) (n + r)
    have h2 := Int.emod_lt_of_pos (Delta n s r + n + r - 1) hpos
    nlinarith

/-- Every defect `j < lb n s r` gives an incidence variety of dimension `< dim 𝒱_{n,s,r}`. -/
theorem dimCount_lt (n s r : ℕ) (hn : 1 ≤ n) (j : ℤ) (hj0 : 0 ≤ j) (hj : j < lb n s r) :
    dimCount n s r j < r * ((dimTop n s : ℤ) - r) := by
  have hpos : (0 : ℤ) < n + r := by omega
  unfold lb at hj
  split_ifs at hj with h
  · omega
  · have h1 : (j + 1) * (n + r) ≤ Delta n s r + n + r - 1 :=
      (Int.le_ediv_iff_mul_le hpos).1 (by omega)
    unfold dimCount
    unfold Delta at h1
    nlinarith

/-- At `j = lb n s r` the count no longer separates: `lb` is the best bound of this method. -/
theorem dimCount_ge (n s r : ℕ) (hn : 1 ≤ n) :
    r * ((dimTop n s : ℤ) - r) ≤ dimCount n s r (lb n s r) := by
  have h := Delta_le_lb_mul n s r hn
  unfold Delta at h
  unfold dimCount
  nlinarith

/-- `lb n s r ≥ Δ / (n + r)`. -/
theorem div_le_lb (n s r : ℕ) (hn : 1 ≤ n) :
    (Delta n s r : ℝ) / (n + r) ≤ lb n s r := by
  have hpos : (0 : ℝ) < n + r := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  rw [div_le_iff₀ hpos]
  exact_mod_cast Delta_le_lb_mul n s r hn

/-- Upper bound of Theorem B: `Γ_L ⊆ V(𝔪^{s+1})` gives `δ ≤ C(n+s, n) - d = S_s - r`. -/
theorem envelope_gap (n s r : ℕ) (hn : 1 ≤ n) (hr : r ≤ dimTop n s) :
    Nat.choose (n + s) n - (colen n s + r) = dimTop n s - r := by
  rw [← colen_add_dimTop n s hn]
  omega

theorem Delta_two (n r : ℕ) (hn : 1 ≤ n) :
    2 * Delta n 2 r = r * ((n : ℤ) * (n + 1) - 2 * r) - 2 * n * (n + r) + 2 := by
  have hS : (2 : ℤ) * dimTop n 2 = n * (n + 1) := by exact_mod_cast dimTop_two n hn
  unfold Delta
  rw [colen_two]
  push_cast
  linear_combination (r : ℤ) * hS

theorem lt_lb_of (n s r : ℕ) (hn : 1 ≤ n) (D : ℤ) (h : (n + r) * D < Delta n s r) :
    D < lb n s r := by
  have hpos : (0 : ℤ) < n + r := by omega
  by_contra hc
  have hc' := not_lt.1 hc
  have h1 := Delta_le_lb_mul n s r hn
  nlinarith

/-- Corollary B1: for every `d ≥ 25` there is `(n, r)` with `n ≥ 3`, `1 ≤ r < S₂`,
`d = T₁ + r`, and `lb n 2 r > d`. -/
theorem exceeds_degree (d : ℕ) (hd : 25 ≤ d) :
    ∃ n r : ℕ, 3 ≤ n ∧ 1 ≤ r ∧ r < dimTop n 2 ∧ colen n 2 + r = d ∧
      (d : ℤ) < lb n 2 r := by
  obtain ⟨m, c, hc, rfl⟩ : ∃ m c, c < 3 ∧ d = 3 * (m + 8) + 1 + c :=
    ⟨(d - 25) / 3, (d - 25) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases c
  · refine ⟨2 * (m + 8), m + 8, by omega, by omega, ?_, by rw [colen_two]; omega, ?_⟩
    · have := dimTop_two (2 * (m + 8)) (by omega); nlinarith
    · apply lt_lb_of _ _ _ (by omega)
      have := Delta_two (2 * (m + 8)) (m + 8) (by omega)
      push_cast at this ⊢
      nlinarith [sq_nonneg (m : ℤ), mul_nonneg (sq_nonneg (m : ℤ)) (Int.natCast_nonneg m)]
  · refine ⟨2 * (m + 8) + 1, m + 8, by omega, by omega, ?_, by rw [colen_two]; omega, ?_⟩
    · have := dimTop_two (2 * (m + 8) + 1) (by omega); nlinarith
    · apply lt_lb_of _ _ _ (by omega)
      have := Delta_two (2 * (m + 8) + 1) (m + 8) (by omega)
      push_cast at this ⊢
      nlinarith [sq_nonneg (m : ℤ), mul_nonneg (sq_nonneg (m : ℤ)) (Int.natCast_nonneg m)]
  · refine ⟨2 * (m + 8) + 1, m + 8 + 1, by omega, by omega, ?_, by rw [colen_two]; omega, ?_⟩
    · have := dimTop_two (2 * (m + 8) + 1) (by omega); nlinarith
    · apply lt_lb_of _ _ _ (by omega)
      have := Delta_two (2 * (m + 8) + 1) (m + 8 + 1) (by omega)
      push_cast at this ⊢
      nlinarith [sq_nonneg (m : ℤ), mul_nonneg (sq_nonneg (m : ℤ)) (Int.natCast_nonneg m)]

theorem le_lb_of (n s r : ℕ) (hn : 1 ≤ n) (D : ℤ) (h : (n + r) * D ≤ 27 * Delta n s r) :
    D ≤ 27 * lb n s r := by
  have hpos : (0 : ℤ) < n + r := by omega
  have h1 := Delta_le_lb_mul n s r hn
  nlinarith

/-- Corollary B2, all degrees: for every `d ≥ 25` some `(n, r)` with `d = T₁ + r` has
`lb n 2 r ≥ (2d² - 27d) / 27`. -/
theorem quadratic_all_degrees (d : ℕ) (hd : 25 ≤ d) :
    ∃ n r : ℕ, 3 ≤ n ∧ 1 ≤ r ∧ r < dimTop n 2 ∧ colen n 2 + r = d ∧
      2 * (d : ℤ) ^ 2 - 27 * d ≤ 27 * lb n 2 r := by
  obtain ⟨m, c, hc, rfl⟩ : ∃ m c, c < 3 ∧ d = 3 * (m + 8) + 1 + c :=
    ⟨(d - 25) / 3, (d - 25) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases c
  · refine ⟨2 * (m + 8), m + 8, by omega, by omega, ?_, by rw [colen_two]; omega, ?_⟩
    · have := dimTop_two (2 * (m + 8)) (by omega); nlinarith
    · apply le_lb_of _ _ _ (by omega)
      have := Delta_two (2 * (m + 8)) (m + 8) (by omega)
      push_cast at this ⊢
      nlinarith [sq_nonneg (m : ℤ), mul_nonneg (sq_nonneg (m : ℤ)) (Int.natCast_nonneg m)]
  · refine ⟨2 * (m + 8) + 1, m + 8, by omega, by omega, ?_, by rw [colen_two]; omega, ?_⟩
    · have := dimTop_two (2 * (m + 8) + 1) (by omega); nlinarith
    · apply le_lb_of _ _ _ (by omega)
      have := Delta_two (2 * (m + 8) + 1) (m + 8) (by omega)
      push_cast at this ⊢
      nlinarith [sq_nonneg (m : ℤ), mul_nonneg (sq_nonneg (m : ℤ)) (Int.natCast_nonneg m)]
  · refine ⟨2 * (m + 8) + 1, m + 8 + 1, by omega, by omega, ?_, by rw [colen_two]; omega, ?_⟩
    · have := dimTop_two (2 * (m + 8) + 1) (by omega); nlinarith
    · apply le_lb_of _ _ _ (by omega)
      have := Delta_two (2 * (m + 8) + 1) (m + 8 + 1) (by omega)
      push_cast at this ⊢
      nlinarith [sq_nonneg (m : ℤ), mul_nonneg (sq_nonneg (m : ℤ)) (Int.natCast_nonneg m)]

theorem lb_eq (n s r : ℕ) (v : ℤ) (hv : Delta n s r = v) (hpos : 0 < v) :
    lb n s r = (v + n + r - 1) / (n + r) := by
  unfold lb
  rw [if_neg (by omega), hv]

/-- The three degree-25 witnesses `(n, r) = (14, 10), (15, 9), (16, 8)`. -/
theorem witness_25 :
    colen 14 2 + 10 = 25 ∧ lb 14 2 10 = 26 ∧
    colen 15 2 + 9 = 25 ∧ lb 15 2 9 = 27 ∧
    colen 16 2 + 8 = 25 ∧ lb 16 2 8 = 27 := by
  have d1 := Delta_two 14 10 (by norm_num)
  have d2 := Delta_two 15 9 (by norm_num)
  have d3 := Delta_two 16 8 (by norm_num)
  norm_num at d1 d2 d3
  refine ⟨by rw [colen_two], ?_, by rw [colen_two], ?_, by rw [colen_two], ?_⟩
  · rw [lb_eq 14 2 10 615 (by omega) (by norm_num)]; norm_num
  · rw [lb_eq 15 2 9 640 (by omega) (by norm_num)]; norm_num
  · rw [lb_eq 16 2 8 641 (by omega) (by norm_num)]; norm_num

/-- Corollary B2: for `d = 3m + 1`, `(n, r) = (2m, m)`, the bound is at least
`2d²/27 - 22d/27 + 20/27 + 1/(d-1)` and the envelope gap is `2m² = 2(d-1)²/9`. -/
theorem quadratic_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    Delta (2 * m) 2 m = 2 * (m : ℤ) ^ 3 - 6 * m ^ 2 + 1 ∧
    dimTop (2 * m) 2 - m = 2 * m ^ 2 ∧
    (2 / 27 : ℝ) * (3 * m + 1) ^ 2 - 22 / 27 * (3 * m + 1) + 20 / 27 + 1 / (3 * m)
      ≤ lb (2 * m) 2 m := by
  have hD := Delta_two (2 * m) m (by omega)
  push_cast at hD
  have hΔ : Delta (2 * m) 2 m = 2 * (m : ℤ) ^ 3 - 6 * m ^ 2 + 1 := by nlinarith
  refine ⟨hΔ, ?_, ?_⟩
  · have := dimTop_two (2 * m) (by omega)
    have h2 : dimTop (2 * m) 2 = 2 * m ^ 2 + m := by nlinarith
    omega
  · have h := div_le_lb (2 * m) 2 m (by omega)
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hcast : (Delta (2 * m) 2 m : ℝ) = 2 * (m : ℝ) ^ 3 - 6 * m ^ 2 + 1 := by
      exact_mod_cast hΔ
    rw [hcast] at h
    push_cast at h
    convert h using 1
    field_simp
    ring

/-- `m³ = 0` envelope: `C(n+1, 2) - r ≤ C(d, 2)` when `d = 1 + n + r`. -/
theorem cube_zero_envelope (n r : ℕ) :
    Nat.choose (n + 1) 2 - r ≤ Nat.choose (1 + n + r) 2 :=
  (Nat.sub_le _ _).trans (Nat.choose_le_choose 2 (by omega))

/-- Proposition 2.6(2): `C(d, n) - d < 2^d` for `d ≥ 1`. -/
theorem envelope_lt_two_pow (d n : ℕ) (hd : 1 ≤ d) : Nat.choose d n - d < 2 ^ d := by
  have := Nat.choose_le_two_pow d n
  have : 0 < 2 ^ d := by positivity
  omega

/-- Proposition 2.6(2): a local algebra with Hilbert function `(1, n, H₂, …, H_s)`, all
`Hⱼ ≥ 1`, has degree at least `n + s`. -/
theorem socle_degree_le (n s : ℕ) (H : ℕ → ℕ) (hH : ∀ j ∈ Icc 2 s, 1 ≤ H j) :
    n + s ≤ 1 + n + ∑ j ∈ Icc 2 s, H j := by
  have h := Finset.card_nsmul_le_sum (Icc 2 s) (fun j => H j) 1 hH
  simp only [Nat.card_Icc, smul_eq_mul, mul_one] at h
  omega

/-- Corollary B3 (fixed `n`): with `r = ⌊√((s+n) S_s)⌋`, `1 ≤ r < S_s` and
`lb n s r > S_s - 2 √((s+n) S_s)`. -/
theorem fixed_dim_bound (n s : ℕ) (hn : 1 ≤ n) (hS : s + n < dimTop n s) :
    1 ≤ Nat.sqrt ((s + n) * dimTop n s) ∧ Nat.sqrt ((s + n) * dimTop n s) < dimTop n s ∧
    (dimTop n s : ℝ) - 2 * Real.sqrt (((s + n) * dimTop n s : ℕ) : ℝ)
      < lb n s (Nat.sqrt ((s + n) * dimTop n s)) := by
  set S := dimTop n s with hSdef
  set P := (s + n) * S with hP
  set r := Nat.sqrt P with hr
  have hP1 : 1 ≤ P := by
    have : 1 ≤ s + n := by omega
    have : 1 ≤ S := by omega
    nlinarith
  refine ⟨Nat.le_sqrt.2 (by simpa using hP1), Nat.sqrt_lt'.2 (by rw [hP]; nlinarith), ?_⟩
  have hnT : (n : ℝ) * colen n s = s * S := by exact_mod_cast mul_colen n s hn
  have hlb := div_le_lb n s r hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n + r := by positivity
  set q := Real.sqrt (P : ℝ) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (by exact_mod_cast hP1)
  have hrq : (r : ℝ) ≤ q := Real.nat_sqrt_le_real_sqrt
  have hqr : q < r + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hqq : q * q = P := Real.mul_self_sqrt (by positivity)
  have hPc : (P : ℝ) = (s + n) * S := by rw [hP]; push_cast; ring
  have hΔ : (Delta n s r : ℝ) = (r + n) * (S - r) - (s + n) * S + n + 1 := by
    unfold Delta
    push_cast
    rw [← hSdef]
    linear_combination (-1 : ℝ) * hnT
  have key : ((S : ℝ) - 2 * q) * (n + r) < Delta n s r := by
    rw [hΔ]
    have h1 : (r : ℝ) * (r + n) ≤ q * (r + n) := mul_le_mul_of_nonneg_right hrq (by positivity)
    have h2 : q * q < q * (r + n) := mul_lt_mul_of_pos_left (by linarith) hq0
    nlinarith
  calc (S : ℝ) - 2 * q < (Delta n s r : ℝ) / (n + r) := by rw [lt_div_iff₀ hpos]; exact key
    _ ≤ lb n s r := hlb

/-! ## Compressed Gorenstein cubics (Theorem C) -/

/-- `Δ_Gor(n) = C(n+2, 3) - n (2n + 1)`. -/
def DeltaGor (n : ℕ) : ℤ := (Nat.choose (n + 2) 3 : ℤ) - n * (2 * n + 1)

/-- `⌈Δ_Gor / (n + 1)⌉`, or `0` when `Δ_Gor ≤ 0`. -/
def lbGor (n : ℕ) : ℤ := if DeltaGor n ≤ 0 then 0 else (DeltaGor n + n) / (n + 1)

/-- For each `j < lbGor n`, the incidence count `n (2n + 1 + j) - 1 + j` is below
`dim U_comp = C(n+2, 3) - 1`. -/
theorem gorenstein_dimCount_lt (n : ℕ) (j : ℤ) (hj0 : 0 ≤ j) (hj : j < lbGor n) :
    (n : ℤ) * (2 * n + 2 + j - 1) - 1 + j < (Nat.choose (n + 2) 3 : ℤ) - 1 := by
  have hpos : (0 : ℤ) < n + 1 := by omega
  unfold lbGor at hj
  split_ifs at hj with h
  · omega
  · have h1 : (j + 1) * (n + 1) ≤ DeltaGor n + n := (Int.le_ediv_iff_mul_le hpos).1 (by omega)
    unfold DeltaGor at h1
    nlinarith

theorem DeltaGor_six (n : ℕ) :
    6 * DeltaGor n = (n : ℤ) * (n + 1) * (n + 2) - 6 * n * (2 * n + 1) := by
  have h : (6 : ℤ) * Nat.choose (n + 2) 3 = n * (n + 1) * (n + 2) := by
    exact_mod_cast choose_three_mul n
  unfold DeltaGor
  linear_combination h

/-- Theorem C: `Δ_Gor / (n + 1) = d²/24 - d + 17/6 - 2/d` with `d = 2n + 2`. -/
theorem gorenstein_formula (n : ℕ) :
    (DeltaGor n : ℝ) / (n + 1) =
      (2 * n + 2 : ℝ) ^ 2 / 24 - (2 * n + 2) + 17 / 6 - 2 / (2 * n + 2) := by
  have h : (6 * DeltaGor n : ℝ) = (n : ℝ) * (n + 1) * (n + 2) - 6 * n * (2 * n + 1) := by
    exact_mod_cast DeltaGor_six n
  have hD : (DeltaGor n : ℝ) = ((n : ℝ) * (n + 1) * (n + 2) - 6 * n * (2 * n + 1)) / 6 := by
    linarith
  rw [hD]
  have : (0 : ℝ) < n + 1 := by positivity
  field_simp
  ring

/-- Theorem C: `lbGor n > 2n + 2 = deg Γ` for every `n ≥ 23`; at `n = 23`, `lbGor = 51`. -/
theorem gorenstein_exceeds_degree (n : ℕ) (hn : 23 ≤ n) :
    6 * (DeltaGor n - (n + 1) * (2 * n + 2)) =
        ((n : ℤ) - 23) ^ 3 + 48 * (n - 23) ^ 2 + 593 * (n - 23) + 402 ∧
      (2 * n + 2 : ℤ) < lbGor n := by
  have h6 := DeltaGor_six n
  have hid : 6 * (DeltaGor n - (n + 1) * (2 * n + 2)) =
      ((n : ℤ) - 23) ^ 3 + 48 * (n - 23) ^ 2 + 593 * (n - 23) + 402 := by
    linear_combination h6
  refine ⟨hid, ?_⟩
  have ht : (0 : ℤ) ≤ n - 23 := by omega
  have hgt : (n + 1 : ℤ) * (2 * n + 2) < DeltaGor n := by nlinarith [pow_nonneg ht 3, sq_nonneg ((n : ℤ) - 23)]
  have hpos : (0 : ℤ) < n + 1 := by omega
  unfold lbGor
  rw [if_neg (by nlinarith)]
  have h1 : (2 * n + 2 + 1) * ((n : ℤ) + 1) ≤ DeltaGor n + n := by nlinarith
  exact Int.lt_iff_add_one_le.2 ((Int.le_ediv_iff_mul_le hpos).2 h1)

theorem lbGor_23 : lbGor 23 = 51 := by
  have h := DeltaGor_six 23
  have hD : DeltaGor 23 = 1219 := by norm_num at h; omega
  unfold lbGor
  rw [hD]
  norm_num

/-! ## Linear algebra of the incidence fibers -/

/-- Lemma 3.2, fiber step: if `K₀ ⊆ V ⊆ W`, `dim W/V = T`, and `dim W/K₀ ≤ T + r + δ`, then
`q = dim V/K₀ ≤ r + δ`, so when `q ≥ r` the Grassmannian of codimension-`r` subspaces of `V/K₀` has dimension
`r (q - r) ≤ r δ` (and the arithmetic bound `r * (q - r) ≤ r * δ` holds in `ℕ` for all `q`). -/
theorem fiber_codim_bound {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (K₀ V : Submodule k W) (hKV : K₀ ≤ V) (T r δ : ℕ)
    (hW : Module.finrank k (W ⧸ K₀) ≤ T + r + δ) (hV : Module.finrank k (W ⧸ V) = T) :
    Module.finrank k (V ⧸ K₀.comap V.subtype) ≤ r + δ ∧
      r * (Module.finrank k (V ⧸ K₀.comap V.subtype) - r) ≤ r * δ := by
  have e1 := K₀.finrank_quotient_add_finrank
  have e2 := V.finrank_quotient_add_finrank
  have e3 := (K₀.comap V.subtype).finrank_quotient_add_finrank
  have e4 := (Submodule.comapSubtypeEquivOfLe hKV).finrank_eq
  have hq : Module.finrank k (V ⧸ K₀.comap V.subtype) ≤ r + δ := by omega
  exact ⟨hq, Nat.mul_le_mul_left r (by omega)⟩

/-- Lemma 4.2, socle step: if `R ↠ A_F` with `H_{A_F} = (1, n, n, 1)` and `dim R ≤ 2n + 2 + δ`,
then `dim 𝔪̄³ ≤ δ + 1`. -/
theorem gorenstein_socle_bound (n δ q₁ q₂ q₃ : ℕ) (hR : 1 + q₁ + q₂ + q₃ ≤ 2 * n + 2 + δ)
    (h₁ : n ≤ q₁) (h₂ : n ≤ q₂) : q₃ ≤ δ + 1 := by
  omega

/-! ## Apolarity (Lemma 4.1) -/

section Apolarity

variable {σ k : Type*} [Field k]

/-- The ideal `{g : λ(g h) = 0 for all h}`. For `λ = λ_F`, `λ_F(g) = F(g₃)`, this is `Ann(F)`
for the contraction action, since `(g ⌟ F)(h) = F((g h)₃) = λ_F(g h)`. -/
def apolarAnn (lam : MvPolynomial σ k →ₗ[k] k) : Ideal (MvPolynomial σ k) where
  carrier := {g | ∀ h, lam (g * h) = 0}
  add_mem' := by
    intro a b ha hb h
    have ha' : ∀ h, lam (a * h) = 0 := ha
    have hb' : ∀ h, lam (b * h) = 0 := hb
    show lam ((a + b) * h) = 0
    rw [add_mul, map_add, ha', hb', add_zero]
  zero_mem' := by
    intro h
    simp
  smul_mem' := by
    intro c g hg h
    have hg' : ∀ h, lam (g * h) = 0 := hg
    show lam (c * g * h) = 0
    rw [mul_comm c g, mul_assoc]
    exact hg' _

/-- Lemma 4.1(3): `I ⊆ Ann(F)` iff `λ_F(I) = 0`. -/
theorem le_apolarAnn_iff (lam : MvPolynomial σ k →ₗ[k] k) (I : Ideal (MvPolynomial σ k)) :
    I ≤ apolarAnn lam ↔ ∀ g ∈ I, lam g = 0 := by
  constructor
  · intro h g hg
    simpa using h hg 1
  · intro h g hg f
    exact h _ (I.mul_mem_right f hg)

/-- `λ_{F₀}` for `F₀ = Σ yᵢ^{[3]}`: the sum of the coefficients of `xᵢ³`. -/
noncomputable def lamCubes (n : ℕ) : MvPolynomial (Fin n) k →ₗ[k] k :=
  ∑ i : Fin n, MvPolynomial.lcoeff k (Finsupp.single i 3)

theorem lamCubes_X_mul_X_sq (n : ℕ) (i j : Fin n) :
    lamCubes n (MvPolynomial.X i * MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) k) =
      if i = j then 1 else 0 := by
  classical
  have hm : (MvPolynomial.X i * MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) k) =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  have hcoef : ∀ l, (Finsupp.single i 1 + Finsupp.single j 2 = Finsupp.single l 3) ↔
      (i = j ∧ l = i) := by
    intro l
    constructor
    · intro h
      have hi := DFunLike.congr_fun h i
      by_cases hji : j = i
      · subst hji
        by_cases hli : l = j
        · exact ⟨rfl, hli⟩
        · simp [Ne.symm hli] at hi
      · simp [Finsupp.single_apply, hji] at hi
        split_ifs at hi
        omega
    · rintro ⟨rfl, rfl⟩
      rw [← Finsupp.single_add]
  rw [hm]
  simp only [lamCubes, LinearMap.sum_apply, MvPolynomial.lcoeff_apply,
    MvPolynomial.coeff_monomial, hcoef]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- Lemma 4.1(2), characteristic-free: the catalecticant `C₁(F₀) : xᵢ ↦ xᵢ ⌟ F₀` has rank `n`,
i.e. the functionals `h ↦ λ_{F₀}(xᵢ h)` are linearly independent over every field. -/
theorem catalecticant_linearIndependent (n : ℕ) :
    LinearIndependent k (fun i : Fin n =>
      (lamCubes n).comp (LinearMap.mulLeft k (MvPolynomial.X i : MvPolynomial (Fin n) k))) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  have h := LinearMap.congr_fun hg (MvPolynomial.X j ^ 2)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, lamCubes_X_mul_X_sq, smul_eq_mul, mul_ite, mul_one, mul_zero,
    LinearMap.zero_apply] at h
  simpa [Finset.sum_ite_eq', hj] using h

end Apolarity

/-! ## Ambient independence: separating perturbation (Lemma 2.2) -/

section Ambient

/-- An element of `Kᴺ` with pairwise distinct coordinates generates `Kᴺ` as a `K`-algebra
(Lagrange interpolation). -/
theorem adjoin_eq_top_of_injective {K : Type*} [Field K] {N : ℕ} (b : Fin N → K)
    (hb : Function.Injective b) : Algebra.adjoin K {b} = ⊤ := by
  classical
  refine eq_top_iff.2 fun f _ => ?_
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨Lagrange.interpolate Finset.univ b f, ?_⟩
  funext j
  have h := Polynomial.aeval_algHom_apply (Pi.evalAlgHom K (fun _ : Fin N => K) j) b
    (Lagrange.interpolate Finset.univ b f)
  simp only [Pi.evalAlgHom_apply, Polynomial.coe_aeval_eq_eval] at h
  change (Polynomial.aeval b) (Lagrange.interpolate Finset.univ b f) j = f j
  rw [← h]
  exact Lagrange.eval_interpolate_at_node f (Set.injOn_of_injective hb) (Finset.mem_univ j)

/-- For `α` injective in an infinite field `k ⊆ K` and `c ≠ 0`, some `a + t α c` (coordinatewise)
has pairwise distinct coordinates. -/
theorem exists_perturb_injective {k K : Type*} [Field k] [Infinite k] [Field K] [Algebra k K]
    {N : ℕ} (a : Fin N → K) (α : Fin N → k) (hα : Function.Injective α) (c : K) (hc : c ≠ 0) :
    ∃ t : k, Function.Injective fun j => a j + algebraMap k K (t * α j) * c := by
  let bad : Fin N × Fin N → Set k := fun p =>
    {t | p.1 ≠ p.2 ∧ a p.1 + algebraMap k K (t * α p.1) * c = a p.2 + algebraMap k K (t * α p.2) * c}
  have hsub : ∀ p, (bad p).Subsingleton := by
    rintro ⟨i, j⟩ t₁ ⟨hij, h₁⟩ t₂ ⟨-, h₂⟩
    simp only [map_mul] at h₁ h₂
    have h3 : algebraMap k K ((t₁ - t₂) * (α i - α j)) * c = 0 := by
      simp only [map_mul, map_sub]
      linear_combination h₁ - h₂
    have h4 := (mul_eq_zero.1 h3).resolve_right hc
    rw [map_eq_zero_iff _ (algebraMap k K).injective] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 (hα.ne hij))
    exact sub_eq_zero.1 h5
  have hfin : (⋃ p, bad p).Finite := Set.finite_iUnion fun p => (hsub p).finite
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  refine ⟨t, fun i j h => ?_⟩
  by_contra hij
  exact ht (Set.mem_iUnion.2 ⟨(i, j), hij, h⟩)

/-- The separating step of Lemma 2.2: for any `a ∈ Kᴺ` and `c ≠ 0`, some `a + t α c` with
`t ∈ k` generates `Kᴺ` as a `K`-algebra. -/
theorem exists_generator {k K : Type*} [Field k] [Infinite k] [Field K] [Algebra k K]
    {N : ℕ} (a : Fin N → K) (α : Fin N → k) (hα : Function.Injective α) (c : K) (hc : c ≠ 0) :
    ∃ t : k, Algebra.adjoin K {fun j => a j + algebraMap k K (t * α j) * c} = ⊤ := by
  obtain ⟨t, ht⟩ := exists_perturb_injective a α hα c hc
  exact ⟨t, adjoin_eq_top_of_injective _ ht⟩

end Ambient

/-! ## Submultiplicativity and Fekete's lemma (Proposition 2.4) -/

/-- If `σ ≥ 1` is submultiplicative then `σ(m)^{1/m}` converges; if moreover `σ(m) ≥ dᵐ` with
`d ≥ 1`, the limit is at least `d`. -/
theorem hull_growth_limit (σ : ℕ → ℕ) (hpos : ∀ m, 1 ≤ σ m)
    (hsub : ∀ a b, σ (a + b) ≤ σ a * σ b) :
    ∃ L : ℝ, Tendsto (fun m : ℕ => Real.log (σ m) / m) atTop (𝓝 L) ∧
      Tendsto (fun m : ℕ => (σ m : ℝ) ^ ((1 : ℝ) / m)) atTop (𝓝 (Real.exp L)) ∧
      ∀ d : ℕ, 1 ≤ d → (∀ m, d ^ m ≤ σ m) → Real.log d ≤ L := by
  have hpos' : ∀ m, (0 : ℝ) < σ m := fun m => by exact_mod_cast hpos m
  have hs : Subadditive fun m => Real.log (σ m) := by
    intro a b
    rw [← Real.log_mul (hpos' a).ne' (hpos' b).ne']
    exact Real.log_le_log (hpos' _) (by exact_mod_cast hsub a b)
  have hbdd : BddBelow (Set.range fun m : ℕ => Real.log (σ m) / m) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpos m)) (Nat.cast_nonneg m)
  have hL := hs.tendsto_lim hbdd
  refine ⟨hs.lim, hL, ?_, ?_⟩
  · have heq : (fun m : ℕ => (σ m : ℝ) ^ ((1 : ℝ) / m)) =
        Real.exp ∘ fun m : ℕ => Real.log (σ m) / m := by
      funext m
      simp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos (hpos' m), mul_one_div]
    rw [heq]
    exact (Real.continuous_exp.tendsto _).comp hL
  · intro d hd hdm
    refine ge_of_tendsto hL (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [le_div_iff₀ hm']
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    calc Real.log d * m = Real.log ((d : ℝ) ^ m) := by rw [Real.log_pow]; ring
      _ ≤ Real.log (σ m) := Real.log_le_log (by positivity) (by exact_mod_cast hdm m)

/-! ## The monomial envelope `V(𝔪^{s+1})` (Proposition 2.6) -/

section Envelope

open Polynomial

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The `t`-scaled grid point `(t c_{a₁}, …, t c_{aₙ})` with coordinates in `k[t]`. -/
noncomputable def gridPoint (c : ℕ → k) (a : Fin n → ℕ) : Fin n → k[X] :=
  fun i => C (c (a i)) * X

/-- `h̃_e(t; x) = ∏ᵢ ∏_{r < eᵢ} (xᵢ - t c_r) ∈ k[t][x₁, …, xₙ]`. -/
noncomputable def scaledGen (c : ℕ → k) (e : Fin n → ℕ) : MvPolynomial (Fin n) k[X] :=
  ∏ i, ∏ r ∈ range (e i), (MvPolynomial.X i - MvPolynomial.C (C (c r) * X))

/-- The ideal over `k[t]` of the scaled simplex grid `{Σ aᵢ ≤ s}`. -/
noncomputable def gridIdeal (c : ℕ → k) (n s : ℕ) : Ideal (MvPolynomial (Fin n) k[X]) :=
  ⨅ (a : Fin n → ℕ) (_ : ∑ i, a i ≤ s), RingHom.ker (MvPolynomial.eval (gridPoint c a))

/-- Its specialization at `t = 0`. -/
noncomputable def flatLimit (c : ℕ → k) (n s : ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  (gridIdeal c n s).map (MvPolynomial.map (evalRingHom 0))

/-- Claim 2: `h̃_e` vanishes at every scaled grid point with `Σ aᵢ < Σ eᵢ`. -/
theorem scaledGen_eval (c : ℕ → k) (e a : Fin n → ℕ) (h : ∑ i, a i < ∑ i, e i) :
    MvPolynomial.eval (gridPoint c a) (scaledGen c e) = 0 := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin n)), a i < e i := by
    by_contra hc
    simp only [Finset.mem_univ, true_and, not_exists, not_lt] at hc
    exact absurd (Finset.sum_le_sum fun i _ => hc i) (not_le.2 h)
  rw [scaledGen, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.2 hi) ?_
  simp [gridPoint]

/-- At `t = 0`, `h̃_e` specializes to the monomial `x^e`. -/
theorem scaledGen_specialize (c : ℕ → k) (e : Fin n → ℕ) :
    MvPolynomial.map (evalRingHom 0) (scaledGen c e) = ∏ i, MvPolynomial.X i ^ e i := by
  simp [scaledGen, map_prod]

theorem mem_gridIdeal (c : ℕ → k) (s : ℕ) (f : MvPolynomial (Fin n) k[X]) :
    f ∈ gridIdeal c n s ↔ ∀ a : Fin n → ℕ, ∑ i, a i ≤ s → MvPolynomial.eval (gridPoint c a) f = 0 := by
  simp [gridIdeal, Submodule.mem_iInf, RingHom.mem_ker]

/-- Every monomial of degree `s + 1` lies in the flat limit of the scaled grid. -/
theorem prod_X_pow_mem_flatLimit (c : ℕ → k) (s : ℕ) (e : Fin n → ℕ) (he : ∑ i, e i = s + 1) :
    ∏ i, MvPolynomial.X i ^ e i ∈ flatLimit c n s := by
  rw [← scaledGen_specialize c e]
  refine Ideal.mem_map_of_mem _ ((mem_gridIdeal c s _).2 fun a ha => ?_)
  exact scaledGen_eval c e a (by omega)

/-- `𝔪^p` is contained in the ideal spanned by the monomials of degree `p`. -/
theorem maxIdeal_pow_le_span (p : ℕ) :
    (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) ^ p ≤
      Ideal.span {f | ∃ e : Fin n → ℕ, ∑ i, e i = p ∧ f = ∏ i, MvPolynomial.X i ^ e i} := by
  classical
  induction p with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ p ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨f, ⟨e, he, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨e + Pi.single j 1, ?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, he]
      simp
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · simp

/-- Proposition 2.6, containment step: `𝔪^{s+1}` lies in the flat limit at `t = 0` of the scaled
simplex grid. -/
theorem maxIdeal_pow_le_flatLimit (c : ℕ → k) (s : ℕ) :
    (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) ^ (s + 1) ≤
      flatLimit c n s := by
  refine (maxIdeal_pow_le_span (s + 1)).trans ?_
  rw [Ideal.span_le]
  rintro _ ⟨e, he, rfl⟩
  exact prod_X_pow_mem_flatLimit c s e he

/-- The scaled grid points are pairwise distinct when `c` is injective. -/
theorem gridPoint_injective (c : ℕ → k) (hc : Function.Injective c) :
    Function.Injective (gridPoint (n := n) c) := by
  intro a b h
  funext i
  have := congrArg (fun p => Polynomial.coeff p 1) (congrFun h i)
  simp only [gridPoint, Polynomial.coeff_C_mul_X] at this
  exact hc this

end Envelope

end JelisiejewSmoothabilityDefect
