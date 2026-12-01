import Mathlib

/-!
# Cirac–Garre-Rubio–Pérez-García Question 12: rigidity of approximately equal normal PEPS

Question 12 of J. I. Cirac, J. Garre-Rubio, D. Pérez-García, *Mathematical open problems in
Projected Entangled Pair States* (arXiv:1903.09439v2, Section 3.1) asks whether
`‖Ψ_𝒜(L) - Ψ_ℬ(L)‖ ≤ ε` for all `L ≥ L₀` forces a local relation between `𝒜` and `ℬ`.

Formalized here:

* Part 1 (`phase_rigidity_sqrt_two`, `phase_rigidity_golden`, `phase_sup_golden`,
  `two_sin_pi_div_five`): for `θ ∈ [0, 2π)`, `‖e^{iθL²} - 1‖ < √2` on a tail forces
  `θ ∈ {0, 2π/5, 8π/5}`, `‖e^{iθL²} - 1‖ < 2 sin(π/5)` on a tail forces `θ = 0`, and for
  `θ ∈ {2π/5, 8π/5}` the supremum over every tail equals `2 sin(π/5) = √((5 - √5)/2)`.
  The rational case is an integer argument (`rational_core`), the irrational case uses
  Dirichlet approximation and a four-point local configuration (`irrational_case`).
* Part 2: coordinate Hilbert spaces (`nsq`, `ovl`), the star conditioning lemma
  (`star_conditioning`) with the explicit constant `starConst`, its range `(0, 1]`
  (`starConst_pos`, `starConst_le_one`), the witness from non-containment (`exists_witness`),
  the iteration over `r` disjoint stars (`volume_law`, `volume_law_overlap`,
  `volume_law_orthogonality` with `r = ⌊L/(3k)⌋ⁿ`), and the Kronecker/seam bounds behind
  Lemma 1(2) (`kron_lower`, `kron_upper`, `seam_contraction_lower`).
* Part 3: the sharp `√2` threshold (`sqrt_two_threshold`, `sqrt_two_rigidity`), the
  unnormalized estimates (`unnormalized_dist_ge`, `abs_scalar_eq_one`, `scalar_eq_one_2d`),
  and unit-scalar forms of Part 1 (`unit_phase_golden`, `unit_phase_sqrt_two`).
* Part 4: the translation-invariant PEPS state on the torus `(ℤ/L)ⁿ` (`pepsState`), torus
  connectivity (`torus_const`), the direct-sum identity (`pepsState_dsum`), sharpness of `√2`
  by product states (`sqrt_two_sharp`), and the non-normal counterexamples
  (`direct_sum_close`, `direct_sum_close_normalized`).

Not formalized (proved in `paper.tex` or cited): the decomposition of a torus PEPS state into
`r` disjoint stars (associativity of tensor contraction), monotonicity of injectivity, the
intersection property and parent-Hamiltonian uniqueness, the fundamental theorem of normal PEPS
(Molnár et al. 2018) used in the equivalence branch, and the reduction from the periodic domino
problem (Gurevich–Koryakov 1972).
-/

namespace CiracNormalPEPSRigidity

noncomputable section

open Real Finset

/-! ## Part 1. Exact 2D phase rigidity -/

/-- `z` lies strictly within distance `q/4` of a multiple of `q`. -/
def NearMul (q z : ℤ) : Prop := ∃ m : ℤ, |4 * (z - m * q)| < q

lemma nearMul_add (q z k : ℤ) (h : NearMul q z) : NearMul q (z + k * q) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m + k, ?_⟩
  have e : 4 * (z + k * q - (m + k) * q) = 4 * (z - m * q) := by ring
  rw [e]; exact hm

/-- A square `t²` strictly between `q/4` and `3q/4` exists once `q ≥ 9`. -/
lemma exists_mid_square (q : ℤ) (hq : 9 ≤ q) : ∃ t : ℤ, q < 4 * t ^ 2 ∧ 4 * t ^ 2 < 3 * q := by
  obtain ⟨Q, rfl⟩ : ∃ Q : ℕ, q = Q := ⟨q.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hQ : 9 ≤ Q := by exact_mod_cast hq
  have hex : ∃ t : ℕ, Q < 4 * t ^ 2 := ⟨Q, by nlinarith⟩
  classical
  set t := Nat.find hex with ht
  have hspec : Q < 4 * t ^ 2 := Nat.find_spec hex
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at hspec; omega
    · exact h
  have hmin : ¬ Q < 4 * (t - 1) ^ 2 := Nat.find_min hex (by omega)
  obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [hu, Nat.add_sub_cancel] at hmin
  rw [not_lt] at hmin
  refine ⟨(t : ℤ), by exact_mod_cast hspec, ?_⟩
  have : 4 * t ^ 2 < 3 * Q := by rw [hu]; nlinarith
  exact_mod_cast this

/-- Integer core of the rational case. -/
theorem rational_core (p q : ℤ) (hq : 0 < q) (hcop : IsCoprime p q)
    (h : ∀ x : ℤ, NearMul q (p * x ^ 2)) :
    q = 1 ∨ (q = 5 ∧ (5 ∣ p - 1 ∨ 5 ∣ p + 1)) := by
  have hy : ∀ x : ℤ, ∃ y : ℤ, q ∣ p * x ^ 2 - y ∧ |4 * y| < q := by
    intro x
    obtain ⟨m, hm⟩ := h x
    exact ⟨p * x ^ 2 - m * q, ⟨m, by ring⟩, hm⟩
  choose y hyd hyb using hy
  have hb : ∀ x, -q < 4 * y x ∧ 4 * y x < q := fun x => abs_lt.mp (hyb x)
  have hdiff : ∀ x, q ∣ (y (x + 1) - y x) - p * (2 * x + 1) := by
    intro x
    have h2 := dvd_sub (hyd x) (hyd (x + 1))
    have e : p * x ^ 2 - y x - (p * (x + 1) ^ 2 - y (x + 1))
        = (y (x + 1) - y x) - p * (2 * x + 1) := by ring
    rwa [e] at h2
  obtain ⟨u, v, huv⟩ := hcop
  rcases Int.even_or_odd q with ⟨h2, hq2⟩ | ⟨h2, hq2⟩
  · -- `q` even: impossible
    exfalso
    subst hq2
    have hup : Odd (u * p) := ⟨-(v * h2), by linear_combination huv⟩
    have hu : Odd u := (Int.odd_mul.mp hup).1
    rcases Int.even_or_odd h2 with ⟨g, hg⟩ | ⟨g, hg⟩
    · -- `h2` even, target `h2 - 1`
      have hodd : Odd (u * (h2 - 1)) := Int.odd_mul.mpr ⟨hu, ⟨g - 1, by omega⟩⟩
      obtain ⟨x, hx⟩ := hodd
      have hd1 : h2 + h2 ∣ p * (2 * x + 1) - (h2 - 1) :=
        ⟨-(v * (h2 - 1)), by linear_combination (-p) * hx + (h2 - 1) * huv⟩
      have hd := dvd_add (hdiff x) hd1
      have e : (y (x + 1) - y x) - p * (2 * x + 1) + (p * (2 * x + 1) - (h2 - 1))
          = (y (x + 1) - y x) - (h2 - 1) := by ring
      rw [e] at hd
      have hb0 := hb x
      have hb1 := hb (x + 1)
      have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega
    · -- `h2` odd, target `h2`
      have hodd : Odd (u * h2) := Int.odd_mul.mpr ⟨hu, ⟨g, hg⟩⟩
      obtain ⟨x, hx⟩ := hodd
      have hd1 : h2 + h2 ∣ p * (2 * x + 1) - h2 :=
        ⟨-(v * h2), by linear_combination (-p) * hx + h2 * huv⟩
      have hd := dvd_add (hdiff x) hd1
      have e : (y (x + 1) - y x) - p * (2 * x + 1) + (p * (2 * x + 1) - h2)
          = (y (x + 1) - y x) - h2 := by ring
      rw [e] at hd
      have hb0 := hb x
      have hb1 := hb (x + 1)
      have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      omega
  · -- `q = 2 h2 + 1` odd
    subst hq2
    rcases eq_or_ne h2 0 with h20 | h20
    · left; omega
    right
    have h2pos : 0 < h2 := by omega
    set x : ℤ := -h2 * u * (h2 - p) with hxdef
    have hd1 : 2 * h2 + 1 ∣ p * (2 * x + 1) - h2 :=
      ⟨(h2 - p) * (v * (2 * h2) - 1), by
        rw [hxdef]; linear_combination (-2 * h2 * (h2 - p)) * huv⟩
    have hd := dvd_add (hdiff x) hd1
    have e : (y (x + 1) - y x) - p * (2 * x + 1) + (p * (2 * x + 1) - h2)
        = (y (x + 1) - y x) - h2 := by ring
    rw [e] at hd
    have hb0 := hb x
    have hb1 := hb (x + 1)
    have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    -- `y (x+1) = g`, `y x = -g`, `h2 = 2 g`
    set g := y (x + 1) with hgdef
    have hh2 : h2 = 2 * g := by omega
    have hyx : y x = -g := by omega
    have hg1 : 1 ≤ g := by omega
    -- the two neighbouring differences
    have hD1 : 2 * h2 + 1 ∣ (y (x + 2) - g) - (h2 + 2 * p) := by
      have h3 := hdiff (x + 1)
      have e3 : x + 1 + 1 = x + 2 := by ring
      rw [e3] at h3
      have := dvd_add h3 hd1
      have e4 : y (x + 2) - y (x + 1) - p * (2 * (x + 1) + 1) + (p * (2 * x + 1) - h2)
          = (y (x + 2) - g) - (h2 + 2 * p) := by rw [hgdef]; ring
      rwa [e4] at this
    have hD2 : 2 * h2 + 1 ∣ (-g - y (x - 1)) - (h2 - 2 * p) := by
      have h3 := hdiff (x - 1)
      have e3 : x - 1 + 1 = x := by ring
      rw [e3, hyx] at h3
      have := dvd_add h3 hd1
      have e4 : -g - y (x - 1) - p * (2 * (x - 1) + 1) + (p * (2 * x + 1) - h2)
          = (-g - y (x - 1)) - (h2 - 2 * p) := by ring
      rwa [e4] at this
    have hb2 := hb (x + 2)
    have hbm := hb (x - 1)
    have hsum := dvd_add hD1 hD2
    have e5 : (y (x + 2) - g) - (h2 + 2 * p) + ((-g - y (x - 1)) - (h2 - 2 * p))
        = ((y (x + 2) - g) + (-g - y (x - 1)) + 1) - (2 * h2 + 1) := by ring
    rw [e5] at hsum
    have hsum' : 2 * h2 + 1 ∣ (y (x + 2) - g) + (-g - y (x - 1)) + 1 := by
      have := dvd_add hsum (dvd_refl (2 * h2 + 1))
      rwa [sub_add_cancel] at this
    have hz := Int.eq_zero_of_abs_lt_dvd hsum' (by rw [abs_lt]; constructor <;> omega)
    -- `D1 ∈ {-1, 0}` gives `q ∣ 4p ∓ 1`
    have h4 : 2 * h2 + 1 ∣ 4 * p - 1 ∨ 2 * h2 + 1 ∣ 4 * p + 1 := by
      have hD1' := dvd_mul_of_dvd_right hD1 (-2)
      rcases (show y (x + 2) - g = 0 ∨ y (x + 2) - g = -1 by omega) with hc | hc
      · left
        have := dvd_add hD1' (dvd_mul_left (2 * h2 + 1) (-1))
        have e6 : -2 * ((y (x + 2) - g) - (h2 + 2 * p)) + -1 * (2 * h2 + 1) = 4 * p - 1 := by
          rw [hc]; ring
        rwa [e6] at this
      · right
        have := dvd_add hD1' (dvd_mul_left (2 * h2 + 1) (-1))
        have e6 : -2 * ((y (x + 2) - g) - (h2 + 2 * p)) + -1 * (2 * h2 + 1) = 4 * p + 1 := by
          rw [hc]; ring
        rwa [e6] at this
    rcases eq_or_lt_of_le hg1 with hg | hg
    · -- `g = 1`, `q = 5`
      refine ⟨by omega, ?_⟩
      have h5 : 2 * h2 + 1 = 5 := by omega
      rw [h5] at h4
      omega
    · -- `g ≥ 2`: a square between `q/4` and `3q/4` gives a contradiction
      exfalso
      obtain ⟨t, ht1, ht2⟩ := exists_mid_square (2 * h2 + 1) (by omega)
      have hyt := hyd (2 * t)
      have hbt := hb (2 * t)
      obtain ⟨T, hT⟩ : ∃ T, T = t ^ 2 := ⟨_, rfl⟩
      rw [← hT] at ht1 ht2
      rcases h4 with h4 | h4
      · have := dvd_sub hyt (dvd_mul_of_dvd_left h4 (t ^ 2))
        have e7 : p * (2 * t) ^ 2 - y (2 * t) - (4 * p - 1) * t ^ 2 = T - y (2 * t) := by
          rw [hT]; ring
        rw [e7] at this
        have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; constructor <;> omega)
        omega
      · have := dvd_sub hyt (dvd_mul_of_dvd_left h4 (t ^ 2))
        have e7 : p * (2 * t) ^ 2 - y (2 * t) - (4 * p + 1) * t ^ 2 = -T - y (2 * t) := by
          rw [hT]; ring
        rw [e7] at this
        have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; constructor <;> omega)
        omega

/-- Rational case: `α = p/q` in lowest terms with `‖α L²‖ < 1/4` for all `L ≥ L₀`. -/
theorem rational_case (p : ℤ) (q : ℕ) (hq : 0 < q) (hcop : IsCoprime p q) (L0 : ℕ)
    (h : ∀ L : ℕ, L0 ≤ L → ∃ m : ℤ, |(p : ℝ) / q * (L : ℝ) ^ 2 - m| < 1 / 4) :
    q = 1 ∨ (q = 5 ∧ (5 ∣ p - 1 ∨ 5 ∣ p + 1)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hN : ∀ L : ℕ, L0 ≤ L → NearMul q (p * (L : ℤ) ^ 2) := by
    intro L hL
    obtain ⟨m, hm⟩ := h L hL
    refine ⟨m, ?_⟩
    have e : ((4 * (p * (L : ℤ) ^ 2 - m * q) : ℤ) : ℝ)
        = 4 * q * ((p : ℝ) / q * (L : ℝ) ^ 2 - m) := by
      push_cast; field_simp
    have h1 : |((4 * (p * (L : ℤ) ^ 2 - m * q) : ℤ) : ℝ)| < q := by
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * q)]
      nlinarith
    have h2 : (((|4 * (p * (L : ℤ) ^ 2 - m * q)| : ℤ)) : ℝ) < ((q : ℤ) : ℝ) := by
      push_cast at h1 ⊢; exact h1
    exact_mod_cast h2
  have hall : ∀ x : ℤ, NearMul q (p * x ^ 2) := by
    intro x
    set k : ℤ := |x| + L0
    have hk : 0 ≤ k := by positivity
    have hqk : k ≤ (q : ℤ) * k := by
      have : (1 : ℤ) ≤ q := by exact_mod_cast hq
      nlinarith
    have hxa : -|x| ≤ x := neg_abs_le x
    have hnn : (L0 : ℤ) ≤ x + q * k := by simp only [k] at hqk ⊢; linarith
    set L := (x + q * k).toNat
    have hL : (L : ℤ) = x + q * k := Int.toNat_of_nonneg (by linarith)
    have hL0 : L0 ≤ L := by omega
    have h1 := hN L hL0
    rw [hL] at h1
    have e : p * (x + q * k) ^ 2 = p * x ^ 2 + (p * (2 * x * k + q * k ^ 2)) * q := by ring
    rw [e] at h1
    have h2 := nearMul_add q _ (-(p * (2 * x * k + q * k ^ 2))) h1
    have e2 : p * x ^ 2 + p * (2 * x * k + q * k ^ 2) * q
        + -(p * (2 * x * k + q * k ^ 2)) * q = p * x ^ 2 := by ring
    rwa [e2] at h2
  rcases rational_core p q (by exact_mod_cast hq) hcop hall with h1 | ⟨h1, h2⟩
  · left; exact_mod_cast h1
  · right; exact ⟨by exact_mod_cast h1, h2⟩

/-- Dirichlet-based density: for irrational `α`, `α(2L+1)` comes within `δ` of `1/2 + ℤ`
for arbitrarily large `L`. -/
lemma density_half (α : ℝ) (hα : Irrational α) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ L : ℕ, N ≤ L ∧ ∃ k : ℤ, |α * (2 * L + 1) - 1 / 2 - k| < δ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 / δ < n := exists_nat_gt (1 / δ)
  have hnR : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnpos : 0 < n := by exact_mod_cast hnR
  obtain ⟨j, k0, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (2 * α) hnpos
  set η : ℝ := (k0 : ℝ) * (2 * α) - j with hη
  have hηδ : |η| < δ := by
    refine lt_of_le_of_lt hjk ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hn
    nlinarith
  have hη0 : η ≠ 0 := by
    intro h0
    have e : α * ((2 : ℤ) : ℝ) * (k0 : ℝ) = j := by push_cast; linarith
    exact ((hα.mul_intCast two_ne_zero).mul_intCast hk0.ne').ne_int j e
  set s : ℝ := α * (2 * N + 1) - 1 / 2 with hs
  have hk0R : ((k0.toNat : ℕ) : ℝ) = (k0 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk0.le
  -- for `t : ℕ` and `L = N + t k₀`, `α(2L+1) - 1/2 - (K + t j) = s + t η - K`
  have key : ∀ (t : ℕ) (K : ℤ), α * (2 * ((N + t * k0.toNat : ℕ) : ℝ) + 1) - 1 / 2
      - ((K + t * j : ℤ) : ℝ) = s + t * η - K := by
    intro t K
    push_cast
    rw [hk0R, hs, hη]
    ring
  rcases lt_or_gt_of_ne hη0 with hneg | hpos
  · -- `η < 0`
    set K : ℤ := ⌊s⌋
    have hKs : (K : ℝ) - s ≤ 0 := by have := Int.floor_le s; linarith
    have hq0 : 0 ≤ ((K : ℝ) - s) / η := div_nonneg_of_nonpos hKs hneg.le
    set t := ⌊((K : ℝ) - s) / η⌋₊
    have ht1 : (t : ℝ) ≤ ((K : ℝ) - s) / η := Nat.floor_le hq0
    have ht2 : ((K : ℝ) - s) / η < t + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff_of_neg hneg] at ht1
    rw [div_lt_iff_of_neg hneg] at ht2
    refine ⟨N + t * k0.toNat, by omega, K + t * j, ?_⟩
    rw [key, abs_lt]
    rw [abs_of_neg hneg] at hηδ
    constructor <;> nlinarith
  · -- `η > 0`
    set K : ℤ := ⌈s⌉
    have hKs : 0 ≤ (K : ℝ) - s := by have := Int.le_ceil s; linarith
    have hq0 : 0 ≤ ((K : ℝ) - s) / η := div_nonneg hKs hpos.le
    set t := ⌊((K : ℝ) - s) / η⌋₊
    have ht1 : (t : ℝ) ≤ ((K : ℝ) - s) / η := Nat.floor_le hq0
    have ht2 : ((K : ℝ) - s) / η < t + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hpos] at ht1
    rw [div_lt_iff₀ hpos] at ht2
    refine ⟨N + t * k0.toNat, by omega, K + t * j, ?_⟩
    rw [key, abs_lt]
    rw [abs_of_pos hpos] at hηδ
    constructor <;> nlinarith

/-- Local four-point configuration: if `‖α(L+i)²‖ < 1/4` for `i = -1,0,1,2` and `α(2L+1)` is
within `δ` of `1/2 + ℤ`, then `4α` is within `4δ` of an integer. -/
lemma local_config (α δ L : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (k mn m₀ m₁ m₂ : ℤ)
    (hk : |α * (2 * L + 1) - 1 / 2 - k| < δ)
    (hmn : |α * (L - 1) ^ 2 - mn| < 1 / 4) (h₀ : |α * L ^ 2 - m₀| < 1 / 4)
    (h₁ : |α * (L + 1) ^ 2 - m₁| < 1 / 4) (h₂ : |α * (L + 2) ^ 2 - m₂| < 1 / 4) :
    ∃ n : ℤ, |4 * α - n| < 4 * δ := by
  rw [abs_lt] at hk hmn h₀ h₁ h₂
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨a1, a2⟩ := hmn
  obtain ⟨b1, b2⟩ := h₀
  obtain ⟨c1, c2⟩ := h₁
  obtain ⟨d1, d2⟩ := h₂
  -- `j₀ = k - m₁ + m₀ ∈ {-1, 0}`
  have e0 : ((k - m₁ + m₀ : ℤ) : ℝ) = (α * (L + 1) ^ 2 - m₁) - (α * L ^ 2 - m₀)
      - (α * (2 * L + 1) - 1 / 2 - k) - 1 / 2 := by push_cast; ring
  have j0a : (-2 : ℝ) < ((k - m₁ + m₀ : ℤ) : ℝ) := by rw [e0]; linarith
  have j0b : ((k - m₁ + m₀ : ℤ) : ℝ) < 1 := by rw [e0]; linarith
  have j0a' : -2 < k - m₁ + m₀ := by exact_mod_cast j0a
  have j0b' : k - m₁ + m₀ < 1 := by exact_mod_cast j0b
  -- `j₁ = k - m₂ + m₁`, `j₂ = k - m₀ + mn`
  have e1 : ((k - m₂ + m₁ : ℤ) : ℝ) = (α * (L + 2) ^ 2 - m₂) - (α * (L + 1) ^ 2 - m₁)
      - (α * (2 * L + 1) - 1 / 2 - k) - 1 / 2 - 2 * α := by push_cast; ring
  have e2 : ((k - m₀ + mn : ℤ) : ℝ) = (α * L ^ 2 - m₀) - (α * (L - 1) ^ 2 - mn)
      - (α * (2 * L + 1) - 1 / 2 - k) - 1 / 2 + 2 * α := by push_cast; ring
  have e12 : ((k - m₂ + m₁ + (k - m₀ + mn) : ℤ) : ℝ)
      = ((k - m₂ + m₁ : ℤ) : ℝ) + ((k - m₀ + mn : ℤ) : ℝ) := by push_cast; ring
  have ej0 : ((k - m₁ + m₀ : ℤ) : ℝ) = (k : ℝ) - m₁ + m₀ := by push_cast; ring
  rcases (show k - m₁ + m₀ = -1 ∨ k - m₁ + m₀ = 0 by omega) with hj0 | hj0
  · have hj0R : (k : ℝ) - m₁ + m₀ = -1 := by rw [← ej0, hj0]; norm_num
    have sa : (-2 : ℝ) < ((k - m₂ + m₁ + (k - m₀ + mn) : ℤ) : ℝ) := by
      rw [e12, e1, e2]; linarith
    have sb : ((k - m₂ + m₁ + (k - m₀ + mn) : ℤ) : ℝ) < 1 := by
      rw [e12, e1, e2]; linarith
    have sa' : -2 < k - m₂ + m₁ + (k - m₀ + mn) := by exact_mod_cast sa
    have sb' : k - m₂ + m₁ + (k - m₀ + mn) < 1 := by exact_mod_cast sb
    rcases (show k - m₂ + m₁ + (k - m₀ + mn) = -1 ∨ k - m₂ + m₁ + (k - m₀ + mn) = 0 by omega)
      with hs | hs
    · have hsR : ((k - m₂ + m₁ : ℤ) : ℝ) + ((k - m₀ + mn : ℤ) : ℝ) = -1 := by
        rw [← e12, hs]; norm_num
      refine ⟨-2 * (k - m₂ + m₁) - 1, ?_⟩
      rw [abs_lt]; push_cast
      constructor <;> linarith
    · have hsR : ((k - m₂ + m₁ : ℤ) : ℝ) + ((k - m₀ + mn : ℤ) : ℝ) = 0 := by
        rw [← e12, hs]; norm_num
      refine ⟨-2 * (k - m₂ + m₁), ?_⟩
      rw [abs_lt]; push_cast
      constructor <;> linarith
  · have hj0R : (k : ℝ) - m₁ + m₀ = 0 := by rw [← ej0, hj0]; norm_num
    have sa : (-3 : ℝ) < ((k - m₂ + m₁ + (k - m₀ + mn) : ℤ) : ℝ) := by
      rw [e12, e1, e2]; linarith
    have sb : ((k - m₂ + m₁ + (k - m₀ + mn) : ℤ) : ℝ) < 0 := by
      rw [e12, e1, e2]; linarith
    have sa' : -3 < k - m₂ + m₁ + (k - m₀ + mn) := by exact_mod_cast sa
    have sb' : k - m₂ + m₁ + (k - m₀ + mn) < 0 := by exact_mod_cast sb
    rcases (show k - m₂ + m₁ + (k - m₀ + mn) = -2 ∨ k - m₂ + m₁ + (k - m₀ + mn) = -1 by omega)
      with hs | hs
    · have hsR : ((k - m₂ + m₁ : ℤ) : ℝ) + ((k - m₀ + mn : ℤ) : ℝ) = -2 := by
        rw [← e12, hs]; norm_num
      refine ⟨-2 * (k - m₂ + m₁) - 2, ?_⟩
      rw [abs_lt]; push_cast
      constructor <;> linarith
    · have hsR : ((k - m₂ + m₁ : ℤ) : ℝ) + ((k - m₀ + mn : ℤ) : ℝ) = -1 := by
        rw [← e12, hs]; norm_num
      refine ⟨-2 * (k - m₂ + m₁) - 1, ?_⟩
      rw [abs_lt]; push_cast
      constructor <;> linarith

/-- Irrational case: `‖α L²‖ < 1/4` cannot hold along a whole tail. -/
theorem irrational_case (α : ℝ) (hα : Irrational α) (L0 : ℕ)
    (h : ∀ L : ℕ, L0 ≤ L → ∃ m : ℤ, |α * (L : ℝ) ^ 2 - m| < 1 / 4) : False := by
  have h4 : Irrational (α * ((4 : ℤ) : ℝ)) := hα.mul_intCast (by norm_num)
  set η0 := |α * ((4 : ℤ) : ℝ) - round (α * ((4 : ℤ) : ℝ))| with hη0def
  have hη0 : 0 < η0 := abs_pos.mpr (sub_ne_zero.mpr (h4.ne_int _))
  have hη0' : η0 ≤ 1 / 2 := abs_sub_round _
  obtain ⟨L, hL, k, hk⟩ := density_half α hα (η0 / 8) (by positivity) (L0 + 1)
  obtain ⟨mn, hmn⟩ := h (L - 1) (by omega)
  obtain ⟨m₀, h₀⟩ := h L (by omega)
  obtain ⟨m₁, h₁⟩ := h (L + 1) (by omega)
  obtain ⟨m₂, h₂⟩ := h (L + 2) (by omega)
  have cm : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [cm] at hmn
  push_cast at h₁ h₂
  obtain ⟨n, hn⟩ := local_config α (η0 / 8) L (by positivity) (by linarith) k mn m₀ m₁ m₂
    hk hmn h₀ h₁ h₂
  have hr := round_le (α * ((4 : ℤ) : ℝ)) n
  rw [← hη0def] at hr
  have e : α * ((4 : ℤ) : ℝ) = 4 * α := by push_cast; ring
  rw [e] at hr
  linarith

/-- `cos x > 0` forces `x/(2π)` within `1/4` of an integer. -/
lemma near_int_of_cos_pos (x : ℝ) (h : 0 < Real.cos x) :
    ∃ m : ℤ, |x / (2 * π) - m| < 1 / 4 := by
  refine ⟨round (x / (2 * π)), ?_⟩
  by_contra hc
  rw [not_lt] at hc
  have h1 := abs_sub_round (x / (2 * π))
  set m := round (x / (2 * π))
  have hpi := Real.pi_pos
  set u := x - m * (2 * π) with hu
  have hcu : Real.cos u = Real.cos x := Real.cos_sub_int_mul_two_pi x m
  have key : x / (2 * π) - m = u / (2 * π) := by rw [hu]; field_simp
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hc h1
  have hu1 : π / 2 ≤ |u| := by rw [le_div_iff₀ (by positivity)] at hc; linarith
  have hu2 : |u| ≤ π := by rw [div_le_iff₀ (by positivity)] at h1; linarith
  rcases abs_cases u with ⟨hu', _⟩ | ⟨hu', _⟩
  · rw [hu'] at hu1 hu2
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hu1 (by linarith)
    linarith
  · rw [hu'] at hu1 hu2
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hu1 (by linarith)
    rw [Real.cos_neg] at this
    linarith

/-- `‖e^{ix} - 1‖ = |2 sin(x/2)|`. -/
lemma phase_norm (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = |2 * Real.sin (x / 2)| := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

lemma cos_eq_one_sub_sin_half (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

lemma cos_pos_of_phase_lt (x : ℝ) (h : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ < √2) :
    0 < Real.cos x := by
  rw [phase_norm] at h
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 : |2 * Real.sin (x / 2)| ^ 2 < 2 := by
    nlinarith [abs_nonneg (2 * Real.sin (x / 2)), Real.sqrt_nonneg 2]
  rw [sq_abs] at h3
  rw [cos_eq_one_sub_sin_half]
  nlinarith

lemma sin_pi_div_five_pos : 0 < Real.sin (π / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

/-- `2 sin(π/5) = √((5 - √5)/2)`. -/
theorem two_sin_pi_div_five : 2 * Real.sin (π / 5) = √((5 - √5) / 2) := by
  have hc := Real.cos_pi_div_five
  have hs := Real.sin_sq_add_cos_sq (π / 5)
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos := sin_pi_div_five_pos
  have hsq : (2 * Real.sin (π / 5)) ^ 2 = (5 - √5) / 2 := by
    rw [hc] at hs; nlinarith
  rw [← hsq, Real.sqrt_sq (by positivity)]

theorem two_sin_pi_div_five_lt_sqrt_two : 2 * Real.sin (π / 5) < √2 := by
  rw [two_sin_pi_div_five]
  apply Real.sqrt_lt_sqrt
  · have : √5 ≤ 5 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  · have : 1 < √5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

/-- Values of `|sin(π N/5)|` when `N mod 5 ∈ {0,1,4}`. -/
lemma abs_sin_pi_mul_div_five (N : ℕ) (hN : N % 5 = 0 ∨ N % 5 = 1 ∨ N % 5 = 4) :
    |Real.sin (π * N / 5)| = if N % 5 = 0 then 0 else Real.sin (π / 5) := by
  have hdiv : (N : ℝ) = (N % 5 : ℕ) + ((N / 5 : ℕ) : ℝ) * 5 := by
    have := Nat.mod_add_div N 5
    have h' : ((N % 5 + 5 * (N / 5) : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢; linarith
  have e : π * N / 5 = π * (N % 5 : ℕ) / 5 + ((N / 5 : ℕ) : ℝ) * π := by
    rw [hdiv]; ring
  rw [e, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hpos := sin_pi_div_five_pos
  rcases hN with h | h | h <;> rw [h] <;> simp
  · exact le_of_lt hpos
  · have : π * 4 / 5 = π - π / 5 := by ring
    rw [this, Real.sin_pi_sub, abs_of_pos hpos]

lemma sq_mod_five (L : ℕ) : L ^ 2 % 5 = 0 ∨ L ^ 2 % 5 = 1 ∨ L ^ 2 % 5 = 4 := by
  have h := Nat.mod_lt L (show 0 < 5 by norm_num)
  rw [Nat.pow_mod]
  interval_cases (L % 5) <;> simp

lemma four_sq_mod_five (L : ℕ) :
    4 * L ^ 2 % 5 = 0 ∨ 4 * L ^ 2 % 5 = 1 ∨ 4 * L ^ 2 % 5 = 4 := by
  have h := Nat.mod_lt L (show 0 < 5 by norm_num)
  rw [Nat.mul_mod, Nat.pow_mod]
  interval_cases (L % 5) <;> simp

/-- For `θ ∈ {2π/5, 8π/5}` the phase distance takes only the values `0` and `2 sin(π/5)`. -/
lemma golden_phase_values (θ : ℝ) (hθ : θ = 2 * π / 5 ∨ θ = 8 * π / 5) (L : ℕ) :
    ‖Complex.exp ((θ * (L : ℝ) ^ 2 : ℝ) * Complex.I) - 1‖
      = if (if θ = 2 * π / 5 then L ^ 2 else 4 * L ^ 2) % 5 = 0 then 0
        else 2 * Real.sin (π / 5) := by
  rw [phase_norm, abs_mul, abs_two]
  rcases hθ with h | h
  · have e : θ * (L : ℝ) ^ 2 / 2 = π * ((L ^ 2 : ℕ) : ℝ) / 5 := by rw [h]; push_cast; ring
    rw [e, abs_sin_pi_mul_div_five _ (sq_mod_five L), if_pos h]
    split_ifs <;> ring
  · have hne : θ ≠ 2 * π / 5 := by
      rw [h]; intro h'; linarith [Real.pi_pos]
    have e : θ * (L : ℝ) ^ 2 / 2 = π * ((4 * L ^ 2 : ℕ) : ℝ) / 5 := by
      rw [h]; push_cast; ring
    rw [e, abs_sin_pi_mul_div_five _ (four_sq_mod_five L), if_neg hne]
    split_ifs <;> ring

lemma golden_phase_le (θ : ℝ) (hθ : θ = 2 * π / 5 ∨ θ = 8 * π / 5) (L : ℕ) :
    ‖Complex.exp ((θ * (L : ℝ) ^ 2 : ℝ) * Complex.I) - 1‖ ≤ 2 * Real.sin (π / 5) := by
  rw [golden_phase_values θ hθ L]
  have := sin_pi_div_five_pos
  split_ifs <;> linarith

lemma golden_phase_attained (θ : ℝ) (hθ : θ = 2 * π / 5 ∨ θ = 8 * π / 5) (t : ℕ) :
    ‖Complex.exp ((θ * ((5 * t + 1 : ℕ) : ℝ) ^ 2 : ℝ) * Complex.I) - 1‖
      = 2 * Real.sin (π / 5) := by
  rw [golden_phase_values θ hθ]
  have h1 : (5 * t + 1) ^ 2 % 5 = 1 := by
    rw [Nat.pow_mod]; simp [Nat.add_mod]
  have h2 : 4 * (5 * t + 1) ^ 2 % 5 = 4 := by
    rw [Nat.mul_mod, Nat.pow_mod]; simp [Nat.add_mod]
  split_ifs with ha hb hb <;> simp_all

/-- **Theorem 2(b), threshold `√2`.** If `‖e^{iθL²} - 1‖ < √2` for every `L ≥ L₀`
(`θ ∈ [0, 2π)`), then `θ ∈ {0, 2π/5, 8π/5}`. -/
theorem phase_rigidity_sqrt_two (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * π) (L0 : ℕ)
    (h : ∀ L : ℕ, L0 ≤ L → ‖Complex.exp ((θ * (L : ℝ) ^ 2 : ℝ) * Complex.I) - 1‖ < √2) :
    θ = 0 ∨ θ = 2 * π / 5 ∨ θ = 8 * π / 5 := by
  have hpi := Real.pi_pos
  set α := θ / (2 * π) with hαdef
  have hθα : θ = 2 * π * α := by rw [hαdef]; field_simp
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α < 1 := by rw [hαdef, div_lt_one (by positivity)]; exact h1
  have hnear : ∀ L : ℕ, L0 ≤ L → ∃ m : ℤ, |α * (L : ℝ) ^ 2 - m| < 1 / 4 := by
    intro L hL
    obtain ⟨m, hm⟩ := near_int_of_cos_pos _ (cos_pos_of_phase_lt _ (h L hL))
    refine ⟨m, ?_⟩
    have e : θ * (L : ℝ) ^ 2 / (2 * π) = α * (L : ℝ) ^ 2 := by rw [hθα]; field_simp
    rwa [e] at hm
  by_cases hirr : Irrational α
  · exact (irrational_case α hirr L0 hnear).elim
  obtain ⟨r, hr⟩ : ∃ r : ℚ, (r : ℝ) = α := by
    simpa [Irrational] using hirr
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using r.reduced
  have hnear' : ∀ L : ℕ, L0 ≤ L → ∃ m : ℤ, |(r.num : ℝ) / (r.den : ℕ) * (L : ℝ) ^ 2 - m| < 1 / 4 := by
    intro L hL
    rw [← Rat.cast_def, hr]
    exact hnear L hL
  have hαr : α = (r.num : ℝ) / (r.den : ℕ) := by rw [← hr, Rat.cast_def]
  rcases rational_case r.num r.den r.den_pos hcop L0 hnear' with hd | ⟨hd, h5⟩
  · left
    rw [hd] at hαr
    simp only [Nat.cast_one, div_one] at hαr
    have hn0 : 0 ≤ r.num := by
      have : (0 : ℝ) ≤ (r.num : ℝ) := by rw [← hαr]; exact hα0
      exact_mod_cast this
    have hn1 : r.num < 1 := by
      have : (r.num : ℝ) < 1 := by rw [← hαr]; exact hα1
      exact_mod_cast this
    have hn : r.num = 0 := by omega
    rw [hθα, hαr, hn]; simp
  · right
    have hαr5 : α = (r.num : ℝ) / 5 := by rw [hαr, hd]; norm_num
    have hn0 : 0 ≤ r.num := by
      have : (0 : ℝ) ≤ (r.num : ℝ) / 5 := by rw [← hαr5]; exact hα0
      have : (0 : ℝ) ≤ (r.num : ℝ) := by linarith
      exact_mod_cast this
    have hn1 : r.num < 5 := by
      have : (r.num : ℝ) / 5 < 1 := by rw [← hαr5]; exact hα1
      have : (r.num : ℝ) < 5 := by linarith
      exact_mod_cast this
    rw [hαr5] at hθα
    have hcases : r.num = 1 ∨ r.num = 4 := by omega
    rcases hcases with hn | hn
    · left; rw [hθα, hn]; push_cast; ring
    · right; rw [hθα, hn]; push_cast; ring

/-- **Theorem 2(b), threshold `2 sin(π/5)`.** If `‖e^{iθL²} - 1‖ < 2 sin(π/5)` for every
`L ≥ L₀` (`θ ∈ [0, 2π)`), then `θ = 0`. -/
theorem phase_rigidity_golden (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 2 * π) (L0 : ℕ)
    (h : ∀ L : ℕ, L0 ≤ L →
      ‖Complex.exp ((θ * (L : ℝ) ^ 2 : ℝ) * Complex.I) - 1‖ < 2 * Real.sin (π / 5)) :
    θ = 0 := by
  have hs := two_sin_pi_div_five_lt_sqrt_two
  rcases phase_rigidity_sqrt_two θ h0 h1 L0 (fun L hL => (h L hL).trans hs) with h' | h' | h'
  · exact h'
  all_goals
    exfalso
    have hL : L0 ≤ 5 * L0 + 1 := by omega
    have := h (5 * L0 + 1) hL
    rw [golden_phase_attained θ (by tauto) L0] at this
    exact lt_irrefl _ this

/-- **Theorem 2(b), sharpness.** For `θ ∈ {2π/5, 8π/5}` and every `L₀`,
`sup_{L ≥ L₀} ‖e^{iθL²} - 1‖ = 2 sin(π/5) = √((5 - √5)/2)`. -/
theorem phase_sup_golden (θ : ℝ) (hθ : θ = 2 * π / 5 ∨ θ = 8 * π / 5) (L0 : ℕ) :
    (⨆ L : {L : ℕ // L0 ≤ L},
        ‖Complex.exp ((θ * ((L : ℕ) : ℝ) ^ 2 : ℝ) * Complex.I) - 1‖)
      = 2 * Real.sin (π / 5) ∧ 2 * Real.sin (π / 5) = √((5 - √5) / 2) := by
  refine ⟨?_, two_sin_pi_div_five⟩
  have : Nonempty {L : ℕ // L0 ≤ L} := ⟨⟨L0, le_refl _⟩⟩
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro L; exact golden_phase_le θ hθ L
  · intro w hw
    refine ⟨⟨5 * L0 + 1, by omega⟩, ?_⟩
    rw [golden_phase_attained θ hθ L0]; exact hw


/-! ## Part 2. Coordinate Hilbert spaces, star conditioning, volume law -/

open Matrix

section Norms

variable {X : Type*} [Fintype X]

/-- Squared `ℓ²` norm of a coordinate vector. -/
def nsq (f : X → ℂ) : ℝ := ∑ x, ‖f x‖ ^ 2

/-- `ℓ²` inner product, conjugate-linear in the first argument. -/
def ovl (f g : X → ℂ) : ℂ := ∑ x, star (f x) * g x

lemma nsq_nonneg (f : X → ℂ) : 0 ≤ nsq f := Finset.sum_nonneg (fun _ _ => by positivity)

lemma ovl_eq_dot (f g : X → ℂ) : ovl f g = star f ⬝ᵥ g := rfl

lemma sq_norm_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma nsq_add (f g : X → ℂ) : nsq (f + g) = nsq f + nsq g + 2 * (ovl f g).re := by
  unfold nsq ovl
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Pi.add_apply, sq_norm_eq_re_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma nsq_sub (f g : X → ℂ) : nsq (f - g) = nsq f + nsq g - 2 * (ovl f g).re := by
  unfold nsq ovl
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Pi.sub_apply, sq_norm_eq_re_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma nsq_smul (c : ℂ) (f : X → ℂ) : nsq (c • f) = ‖c‖ ^ 2 * nsq f := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

lemma ovl_self_re (f : X → ℂ) : (ovl f f).re = nsq f := by
  unfold ovl nsq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [sq_norm_eq_re_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Cauchy–Schwarz for coordinate vectors. -/
lemma ovl_sq_le (f g : X → ℂ) : ‖ovl f g‖ ^ 2 ≤ nsq f * nsq g := by
  have h1 : ‖ovl f g‖ ≤ ∑ x, ‖f x‖ * ‖g x‖ := by
    unfold ovl
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [norm_mul, norm_star]
  calc ‖ovl f g‖ ^ 2 ≤ (∑ x, ‖f x‖ * ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ x, ‖f x‖ ^ 2) * ∑ x, ‖g x‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma ovl_add_right (f g h : X → ℂ) : ovl f (g + h) = ovl f g + ovl f h := by
  unfold ovl; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); rw [Pi.add_apply]; ring

/-- Slice decompositions over a product index. -/
lemma nsq_prod {Y S : Type*} [Fintype Y] [Fintype S] (F : Y × S → ℂ) :
    nsq F = ∑ s, nsq (fun w => F (w, s)) := by
  unfold nsq; rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma ovl_prod {Y S : Type*} [Fintype Y] [Fintype S] (F G : Y × S → ℂ) :
    ovl F G = ∑ s, ovl (fun w => F (w, s)) (fun w => G (w, s)) := by
  unfold ovl; rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma ovl_sum_left {J : Type*} [Fintype J] (a : J → ℂ) (h : J → X → ℂ) (g : X → ℂ) :
    ovl (fun w => ∑ j, a j * h j w) g = ∑ j, star (a j) * ovl (h j) g := by
  unfold ovl
  simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

lemma ovl_sum_right {J : Type*} [Fintype J] (a : J → ℂ) (h : J → X → ℂ) (f : X → ℂ) :
    ovl f (fun w => ∑ j, a j * h j w) = ∑ j, a j * ovl f (h j) := by
  unfold ovl
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

end Norms

section Projection

variable {C : Type*} [Fintype C]

/-- Orthogonality of the range and kernel of an orthogonal projection matrix. -/
lemma proj_orth {p : Matrix C C ℂ} (hp : pᴴ = p) (hpp : p * p = p) (f : C → ℂ) :
    ovl (p *ᵥ f) (f - p *ᵥ f) = 0 := by
  rw [ovl_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hp, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, hpp, sub_self, dotProduct_zero]

/-- Pythagoras for an orthogonal projection matrix. -/
lemma proj_pythagoras {p : Matrix C C ℂ} (hp : pᴴ = p) (hpp : p * p = p) (f : C → ℂ) :
    nsq f = nsq (p *ᵥ f) + nsq (f - p *ᵥ f) := by
  have h := nsq_add (p *ᵥ f) (f - p *ᵥ f)
  rw [proj_orth hp hpp, Complex.zero_re, mul_zero, add_zero, add_sub_cancel] at h
  exact h

/-- A unit vector `v ∈ ker p` controls the part of `f` orthogonal to `range p`. -/
lemma witness_le {p : Matrix C C ℂ} (hp : pᴴ = p) {v : C → ℂ}
    (hv : p *ᵥ v = 0) (hv1 : nsq v = 1) (f : C → ℂ) :
    ‖ovl v f‖ ^ 2 ≤ nsq (f - p *ᵥ f) := by
  have hzero : ovl v (p *ᵥ f) = 0 := by
    rw [ovl_eq_dot, Matrix.dotProduct_mulVec, ← hp, ← Matrix.star_mulVec, hv, star_zero,
      zero_dotProduct]
  have e : ovl v f = ovl v (f - p *ᵥ f) := by
    have := ovl_add_right v (f - p *ᵥ f) (p *ᵥ f)
    rw [sub_add_cancel, hzero, add_zero] at this
    exact this
  rw [e]
  have := ovl_sq_le v (f - p *ᵥ f)
  rwa [hv1, one_mul] at this

end Projection

section Kron

variable {m1 n1 m2 n2 : Type*} [Fintype m1] [Fintype n1] [Fintype m2] [Fintype n2]

omit [Fintype m1] [Fintype m2] in
lemma kron_mulVec_apply (M1 : Matrix m1 n1 ℂ) (M2 : Matrix m2 n2 ℂ) (x : n1 × n2 → ℂ)
    (i : m1 × m2) :
    (Matrix.kroneckerMap (· * ·) M1 M2 *ᵥ x) i
      = (M1 *ᵥ (fun j1 => (M2 *ᵥ (fun j2 => x (j1, j2))) i.2)) i.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j1 _ => Finset.sum_congr rfl (fun j2 _ => ?_))
  ring

/-- Lower singular-value bounds multiply under Kronecker products. -/
theorem kron_lower (M1 : Matrix m1 n1 ℂ) (M2 : Matrix m2 n2 ℂ) (s1 s2 : ℝ)
    (h1 : ∀ x, s1 ^ 2 * nsq x ≤ nsq (M1 *ᵥ x)) (h2 : ∀ x, s2 ^ 2 * nsq x ≤ nsq (M2 *ᵥ x))
    (x : n1 × n2 → ℂ) :
    (s1 * s2) ^ 2 * nsq x ≤ nsq (Matrix.kroneckerMap (· * ·) M1 M2 *ᵥ x) := by
  have e1 : nsq (Matrix.kroneckerMap (· * ·) M1 M2 *ᵥ x)
      = ∑ i2, nsq (M1 *ᵥ (fun j1 => (M2 *ᵥ (fun j2 => x (j1, j2))) i2)) := by
    rw [nsq_prod]
    refine Finset.sum_congr rfl (fun i2 _ => ?_)
    congr 1
    funext i1
    rw [kron_mulVec_apply]
  have e2 : ∑ i2, nsq (fun j1 => (M2 *ᵥ (fun j2 => x (j1, j2))) i2)
      = ∑ j1, nsq (M2 *ᵥ (fun j2 => x (j1, j2))) := by
    unfold nsq; rw [Finset.sum_comm]
  have e3 : nsq x = ∑ j1, nsq (fun j2 => x (j1, j2)) := by
    unfold nsq; rw [Fintype.sum_prod_type]
  rw [e1, e3, mul_pow, mul_assoc, Finset.mul_sum, Finset.mul_sum]
  calc ∑ j1, s1 ^ 2 * (s2 ^ 2 * nsq (fun j2 => x (j1, j2)))
      ≤ ∑ j1, s1 ^ 2 * nsq (M2 *ᵥ (fun j2 => x (j1, j2))) :=
        Finset.sum_le_sum (fun j1 _ => mul_le_mul_of_nonneg_left (h2 _) (sq_nonneg _))
    _ = ∑ i2, s1 ^ 2 * nsq (fun j1 => (M2 *ᵥ (fun j2 => x (j1, j2))) i2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, e2]
    _ ≤ ∑ i2, nsq (M1 *ᵥ (fun j1 => (M2 *ᵥ (fun j2 => x (j1, j2))) i2)) :=
        Finset.sum_le_sum (fun i2 _ => h1 _)

/-- Upper singular-value bounds multiply under Kronecker products. -/
theorem kron_upper (M1 : Matrix m1 n1 ℂ) (M2 : Matrix m2 n2 ℂ) (S1 S2 : ℝ)
    (h1 : ∀ x, nsq (M1 *ᵥ x) ≤ S1 ^ 2 * nsq x) (h2 : ∀ x, nsq (M2 *ᵥ x) ≤ S2 ^ 2 * nsq x)
    (x : n1 × n2 → ℂ) :
    nsq (Matrix.kroneckerMap (· * ·) M1 M2 *ᵥ x) ≤ (S1 * S2) ^ 2 * nsq x := by
  have e1 : nsq (Matrix.kroneckerMap (· * ·) M1 M2 *ᵥ x)
      = ∑ i2, nsq (M1 *ᵥ (fun j1 => (M2 *ᵥ (fun j2 => x (j1, j2))) i2)) := by
    rw [nsq_prod]
    refine Finset.sum_congr rfl (fun i2 _ => ?_)
    congr 1
    funext i1
    rw [kron_mulVec_apply]
  have e2 : ∑ i2, nsq (fun j1 => (M2 *ᵥ (fun j2 => x (j1, j2))) i2)
      = ∑ j1, nsq (M2 *ᵥ (fun j2 => x (j1, j2))) := by
    unfold nsq; rw [Finset.sum_comm]
  have e3 : nsq x = ∑ j1, nsq (fun j2 => x (j1, j2)) := by
    unfold nsq; rw [Fintype.sum_prod_type]
  rw [e1, e3, mul_pow, mul_assoc, Finset.mul_sum, Finset.mul_sum]
  calc ∑ i2, nsq (M1 *ᵥ (fun j1 => (M2 *ᵥ (fun j2 => x (j1, j2))) i2))
      ≤ ∑ i2, S1 ^ 2 * nsq (fun j1 => (M2 *ᵥ (fun j2 => x (j1, j2))) i2) :=
        Finset.sum_le_sum (fun i2 _ => h1 _)
    _ = ∑ j1, S1 ^ 2 * nsq (M2 *ᵥ (fun j2 => x (j1, j2))) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, e2]
    _ ≤ ∑ j1, S1 ^ 2 * (S2 ^ 2 * nsq (fun j2 => x (j1, j2))) :=
        Finset.sum_le_sum (fun j1 _ => mul_le_mul_of_nonneg_left (h2 _) (sq_nonneg _))

end Kron

/-- The Bell pair `∑_b |b⟩|b⟩` on `ℂ^D ⊗ ℂ^D` has squared norm `D`. -/
lemma nsq_bell (D : ℕ) :
    nsq (fun b : Fin D × Fin D => if b.1 = b.2 then (1 : ℂ) else 0) = D := by
  have h : ∀ a b : Fin D, ‖(if a = b then (1 : ℂ) else 0)‖ ^ 2 = if a = b then 1 else 0 := by
    intro a b; split_ifs <;> simp
  unfold nsq
  rw [Fintype.sum_prod_type]
  simp only [h]
  simp

/-- **Lemma 1(2) core (seam contraction).** Let `M1`, `M2` be boundary-to-bulk maps of two
disjoint blocks with `σ_min ≥ s1, s2`, sharing a seam of bond dimension `D` (each block has
exterior legs `E1`, `E2` and one seam leg). Contracting a boundary tensor `X` with the seam Bell
pair gives `‖(M1 ⊗ M2)(X ⊗ Φ)‖² ≥ s1² s2² D ‖X‖²`; so the joint map is injective. -/
theorem seam_contraction_lower {E1 E2 P1 P2 : Type*} [Fintype E1] [Fintype E2] [Fintype P1]
    [Fintype P2] (D : ℕ) (M1 : Matrix P1 (E1 × Fin D) ℂ) (M2 : Matrix P2 (E2 × Fin D) ℂ)
    (s1 s2 : ℝ) (h1 : ∀ x, s1 ^ 2 * nsq x ≤ nsq (M1 *ᵥ x))
    (h2 : ∀ x, s2 ^ 2 * nsq x ≤ nsq (M2 *ᵥ x)) (X : E1 × E2 → ℂ) :
    (s1 * s2) ^ 2 * D * nsq X ≤ nsq (Matrix.kroneckerMap (· * ·) M1 M2 *ᵥ
      (fun j : (E1 × Fin D) × (E2 × Fin D) =>
        X (j.1.1, j.2.1) * (if j.1.2 = j.2.2 then (1 : ℂ) else 0))) := by
  have hn : nsq (fun j : (E1 × Fin D) × (E2 × Fin D) =>
      X (j.1.1, j.2.1) * (if j.1.2 = j.2.2 then (1 : ℂ) else 0)) = nsq X * D := by
    rw [← nsq_bell D]
    unfold nsq
    rw [Fintype.sum_equiv (Equiv.prodProdProdComm E1 (Fin D) E2 (Fin D)) _
      (fun q : (E1 × E2) × (Fin D × Fin D) =>
        ‖X q.1‖ ^ 2 * ‖(if q.2.1 = q.2.2 then (1 : ℂ) else 0)‖ ^ 2) (fun j => by
          simp only [Equiv.prodProdProdComm_apply]; split_ifs <;> simp)]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have := kron_lower M1 M2 s1 s2 h1 h2 (fun j : (E1 × Fin D) × (E2 × Fin D) =>
    X (j.1.1, j.2.1) * (if j.1.2 = j.2.2 then (1 : ℂ) else 0))
  rw [hn] at this
  linarith

section Star

variable {Ext C Nn ι O : Type*} [Fintype Ext] [Fintype C] [Fintype Nn] [Fintype ι] [Fintype O]

/-- A `(2n+1)`-block star in coordinates: the central cube with boundary-to-bulk map `M`
(physical basis `C`, inner bond configurations `ι`), the neighbour cubes with joint map `MN`
(physical basis `Nn`, inner bonds `ι` and outer bonds `O`), contracted along the inner Bell pairs,
and an arbitrary exterior tensor `φ` (exterior basis `Ext`) on the outer bonds. -/
def starState (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) (φ : Ext → O → ℂ) :
    Ext × (C × Nn) → ℂ :=
  fun z => ∑ j : ι × O, φ z.1 j.2 * M z.2.1 j.1 * MN z.2.2 j

/-- The projection `p` acting on the central cube. -/
def projStar (p : Matrix C C ℂ) (Ψ : Ext × (C × Nn) → ℂ) : Ext × (C × Nn) → ℂ :=
  fun z => ∑ c', p z.2.1 c' * Ψ (z.1, (c', z.2.2))

/-- The explicit constant `c₀ = s² ‖M† v‖² / (S_c² S² |ι|)`. With `S_c = σ_max(M)`,
`s = σ_min(M)^{2n}`, `S = σ_max(M)^{2n}` and `|ι| = D^{2n k^{n-1}}` this is
`σ_min(M)^{4n} ‖M† v‖² / (D^{2n k^{n-1}} σ_max(M)^{4n+2})`. -/
noncomputable def starConst (M : Matrix C ι ℂ) (v : C → ℂ) (s S Sc : ℝ) : ℝ :=
  s ^ 2 * nsq (Mᴴ *ᵥ v) / (Sc ^ 2 * S ^ 2 * Fintype.card ι)

lemma nsq_star_slices (Ψ : Ext × (C × Nn) → ℂ) :
    nsq Ψ = ∑ e, ∑ n, nsq (fun c => Ψ (e, (c, n))) := by
  unfold nsq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [Fintype Ext] [Fintype Nn] in
lemma projStar_slice (p : Matrix C C ℂ) (Ψ : Ext × (C × Nn) → ℂ) (e : Ext) (n : Nn) :
    (fun c => projStar p Ψ (e, (c, n))) = p *ᵥ (fun c => Ψ (e, (c, n))) := by
  funext c; rfl

omit [Fintype Ext] in
/-- Per-exterior-configuration bounds behind the star conditioning lemma. -/
lemma star_slice_bounds (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) (p : Matrix C C ℂ)
    (hp : pᴴ = p) (v : C → ℂ) (hv : p *ᵥ v = 0) (hv1 : nsq v = 1)
    (s S Sc : ℝ)
    (hM : ∀ y : ι → ℂ, nsq (M *ᵥ y) ≤ Sc ^ 2 * nsq y)
    (hlo : ∀ x : ι × O → ℂ, s ^ 2 * nsq x ≤ nsq (MN *ᵥ x))
    (hhi : ∀ x : ι × O → ℂ, nsq (MN *ᵥ x) ≤ S ^ 2 * nsq x)
    (φ : Ext → O → ℂ) (e : Ext) :
    s ^ 2 * nsq (Mᴴ *ᵥ v) * nsq (φ e)
        ≤ ∑ n, nsq ((fun c => starState M MN φ (e, (c, n)))
              - p *ᵥ (fun c => starState M MN φ (e, (c, n)))) ∧
      ∑ n, nsq (fun c => starState M MN φ (e, (c, n)))
        ≤ Sc ^ 2 * S ^ 2 * Fintype.card ι * nsq (φ e) := by
  classical
  set w := Mᴴ *ᵥ v with hw
  constructor
  · set x : ι × O → ℂ := fun j => φ e j.2 * star (w j.1) with hx
    have hovl : ∀ n, ovl v (fun c => starState M MN φ (e, (c, n))) = (MN *ᵥ x) n := by
      intro n
      simp only [ovl, starState, Matrix.mulVec, dotProduct, hx, hw, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun c _ => ?_))
      ring
    have hxn : nsq x = nsq w * nsq (φ e) := by
      unfold nsq
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun o _ => ?_))
      simp only [hx, norm_mul, norm_star]; ring
    calc s ^ 2 * nsq w * nsq (φ e) = s ^ 2 * nsq x := by rw [hxn]; ring
      _ ≤ nsq (MN *ᵥ x) := hlo x
      _ = ∑ n, ‖ovl v (fun c => starState M MN φ (e, (c, n)))‖ ^ 2 := by
          unfold nsq; exact Finset.sum_congr rfl (fun n _ => by rw [hovl n])
      _ ≤ _ := Finset.sum_le_sum (fun n _ => witness_le hp hv hv1 _)
  · set y : Nn → ι → ℂ := fun n a => ∑ o, φ e o * MN n (a, o) with hy
    have hyM : ∀ n, (fun c => starState M MN φ (e, (c, n))) = M *ᵥ y n := by
      intro n; funext c
      simp only [starState, Matrix.mulVec, dotProduct, hy, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun o _ => ?_))
      ring
    set X : ι → ι × O → ℂ := fun a j => if j.1 = a then φ e j.2 else 0 with hX
    have hXy : ∀ a n, (MN *ᵥ X a) n = y n a := by
      intro a n
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp only [hX, hy]
        refine Finset.sum_congr rfl (fun o _ => ?_)
        simp [mul_comm]
      · intro b _ hb
        simp [hX, hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hXn : ∀ a, nsq (X a) = nsq (φ e) := by
      intro a
      unfold nsq
      rw [Fintype.sum_prod_type]
      simp only [hX, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero]
      rw [Finset.sum_comm]
      simp
    have hsum : ∑ n, nsq (y n) = ∑ a, nsq (MN *ᵥ X a) := by
      unfold nsq
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun n _ => by rw [hXy]))
    calc ∑ n, nsq (fun c => starState M MN φ (e, (c, n)))
        = ∑ n, nsq (M *ᵥ y n) := Finset.sum_congr rfl (fun n _ => by rw [hyM n])
      _ ≤ ∑ n, Sc ^ 2 * nsq (y n) := Finset.sum_le_sum (fun n _ => hM _)
      _ = Sc ^ 2 * ∑ a, nsq (MN *ᵥ X a) := by rw [← Finset.mul_sum, hsum]
      _ ≤ Sc ^ 2 * ∑ a : ι, S ^ 2 * nsq (φ e) := by
          gcongr with a
          exact (hhi _).trans (le_of_eq (by rw [hXn]))
      _ = Sc ^ 2 * S ^ 2 * Fintype.card ι * nsq (φ e) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Lemma 4 (star conditioning).** For every exterior tensor `φ`, the projection onto
`range p` of the central cube removes at least the fraction `c₀` of the norm. -/
theorem star_conditioning (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) (p : Matrix C C ℂ)
    (hp : pᴴ = p) (hpp : p * p = p) (v : C → ℂ) (hv : p *ᵥ v = 0) (hv1 : nsq v = 1)
    (s S Sc : ℝ)
    (hM : ∀ y : ι → ℂ, nsq (M *ᵥ y) ≤ Sc ^ 2 * nsq y)
    (hlo : ∀ x : ι × O → ℂ, s ^ 2 * nsq x ≤ nsq (MN *ᵥ x))
    (hhi : ∀ x : ι × O → ℂ, nsq (MN *ᵥ x) ≤ S ^ 2 * nsq x)
    (φ : Ext → O → ℂ) :
    nsq (projStar p (starState M MN φ))
      ≤ (1 - starConst M v s S Sc) * nsq (starState M MN φ) := by
  set Ψ := starState M MN φ
  set c0 := starConst M v s S Sc with hc0
  set K := Sc ^ 2 * S ^ 2 * (Fintype.card ι : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hc0n : 0 ≤ c0 := by
    rw [hc0, starConst]; exact div_nonneg (mul_nonneg (sq_nonneg _) (nsq_nonneg _)) hK0
  have hper : ∀ e, c0 * ∑ n, nsq (fun c => Ψ (e, (c, n)))
      ≤ ∑ n, nsq ((fun c => Ψ (e, (c, n))) - p *ᵥ (fun c => Ψ (e, (c, n)))) := by
    intro e
    obtain ⟨hlow, hup⟩ := star_slice_bounds M MN p hp v hv hv1 s S Sc hM hlo hhi φ e
    rcases eq_or_lt_of_le hK0 with hK' | hK'
    · have : c0 = 0 := by rw [hc0, starConst, ← hK, ← hK', div_zero]
      rw [this, zero_mul]
      exact Finset.sum_nonneg (fun _ _ => nsq_nonneg _)
    · calc c0 * ∑ n, nsq (fun c => Ψ (e, (c, n))) ≤ c0 * (K * nsq (φ e)) :=
            mul_le_mul_of_nonneg_left hup hc0n
        _ = s ^ 2 * nsq (Mᴴ *ᵥ v) * nsq (φ e) := by
            rw [hc0, starConst, ← hK]; field_simp
        _ ≤ _ := hlow
  have hpyth : nsq (projStar p Ψ) = nsq Ψ - ∑ e, ∑ n,
      nsq ((fun c => Ψ (e, (c, n))) - p *ᵥ (fun c => Ψ (e, (c, n)))) := by
    rw [nsq_star_slices (projStar p Ψ), nsq_star_slices Ψ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [projStar_slice, proj_pythagoras hp hpp (fun c => Ψ (e, (c, n)))]
    ring
  have htot : c0 * nsq Ψ ≤ ∑ e, ∑ n,
      nsq ((fun c => Ψ (e, (c, n))) - p *ᵥ (fun c => Ψ (e, (c, n)))) := by
    rw [nsq_star_slices Ψ, Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => hper e)
  rw [hpyth]; linarith

/-- `c₀ ≤ 1` whenever the bond index sets are nonempty. -/
lemma starConst_le_one (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) (v : C → ℂ)
    (hv1 : nsq v = 1) (s S Sc : ℝ) (hS : 0 < S) (hSc : 0 < Sc) [Nonempty ι] [Nonempty O]
    (hM : ∀ y : ι → ℂ, nsq (M *ᵥ y) ≤ Sc ^ 2 * nsq y)
    (hlo : ∀ x : ι × O → ℂ, s ^ 2 * nsq x ≤ nsq (MN *ᵥ x))
    (hhi : ∀ x : ι × O → ℂ, nsq (MN *ᵥ x) ≤ S ^ 2 * nsq x) :
    starConst M v s S Sc ≤ 1 := by
  classical
  -- `s² ≤ S²` from a unit test vector
  obtain ⟨j0⟩ : Nonempty (ι × O) := inferInstance
  have hsS : s ^ 2 ≤ S ^ 2 := by
    set x : ι × O → ℂ := fun j => if j = j0 then 1 else 0 with hxdef
    have hx : nsq x = 1 := by
      unfold nsq
      rw [Finset.sum_eq_single j0]
      · simp [hxdef]
      · intro b _ hb; simp [hxdef, hb]
      · intro h; exact absurd (Finset.mem_univ j0) h
    have := (hlo x).trans (hhi x)
    rwa [hx, mul_one, mul_one] at this
  -- `‖M† v‖² ≤ S_c²`
  obtain ⟨w, hw⟩ : ∃ w, w = Mᴴ *ᵥ v := ⟨_, rfl⟩
  unfold starConst
  rw [← hw]
  have hg : nsq w ≤ Sc ^ 2 := by
    have e1 : ovl w w = ovl (M *ᵥ w) v := by
      rw [ovl_eq_dot, ovl_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← hw]
    have h1 : nsq w = (ovl (M *ᵥ w) v).re := by rw [← e1, ovl_self_re]
    have h2 : (ovl (M *ᵥ w) v).re ≤ ‖ovl (M *ᵥ w) v‖ := Complex.re_le_norm _
    have h3 := ovl_sq_le (M *ᵥ w) v
    rw [hv1, mul_one] at h3
    have h4 := hM w
    have hn := nsq_nonneg w
    have hn' := norm_nonneg (ovl (M *ᵥ w) v)
    -- `nsq w ^ 2 ≤ ‖ovl‖² ≤ Sc² nsq w`
    have h5 : nsq w ^ 2 ≤ Sc ^ 2 * nsq w := by nlinarith
    rcases eq_or_lt_of_le hn with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_le_one (by positivity)]
  calc s ^ 2 * nsq w ≤ S ^ 2 * Sc ^ 2 := mul_le_mul hsS hg (nsq_nonneg _) (by positivity)
    _ = Sc ^ 2 * S ^ 2 * 1 := by ring
    _ ≤ Sc ^ 2 * S ^ 2 * Fintype.card ι := by gcongr

lemma starConst_pos (M : Matrix C ι ℂ) (v : C → ℂ) (s S Sc : ℝ) (hs : 0 < s) (hS : 0 < S)
    (hSc : 0 < Sc) [Nonempty ι] (hg : 0 < nsq (Mᴴ *ᵥ v)) : 0 < starConst M v s S Sc := by
  unfold starConst
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  positivity

/-- Non-containment `range M ⊄ range p` yields a unit witness `v ∈ ker p` with `M† v ≠ 0`. -/
lemma exists_witness (M : Matrix C ι ℂ) (p : Matrix C C ℂ) (hp : pᴴ = p) (hpp : p * p = p)
    (a : ι) (ha : p *ᵥ (fun c => M c a) ≠ (fun c => M c a)) :
    ∃ v : C → ℂ, p *ᵥ v = 0 ∧ nsq v = 1 ∧ 0 < nsq (Mᴴ *ᵥ v) := by
  set m : C → ℂ := fun c => M c a
  set u := m - p *ᵥ m with hu
  have hu0 : u ≠ 0 := fun h => ha (by rw [sub_eq_zero] at h; exact h.symm)
  have hpu : p *ᵥ u = 0 := by
    rw [hu, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hpp, sub_self]
  have hnu : 0 < nsq u := by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hu0
    unfold nsq
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hc) 2)
      (Finset.single_le_sum (f := fun x => ‖u x‖ ^ 2) (fun x _ => by positivity)
        (Finset.mem_univ c))
  set r := √(nsq u) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hnu
  refine ⟨((r⁻¹ : ℝ) : ℂ) • u, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hpu, smul_zero]
  · rw [nsq_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_pow,
      hr, Real.sq_sqrt hnu.le, inv_mul_cancel₀ hnu.ne']
  · -- `(M† v)_a = ⟨m, u⟩ / r = r`
    have hmu : ovl m u = (nsq u : ℂ) := by
      have h1 : ovl m u = ovl u u + ovl (p *ᵥ m) u := by
        have : m = u + p *ᵥ m := by rw [hu, sub_add_cancel]
        conv_lhs => rw [this]
        unfold ovl; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        simp only [Pi.add_apply, star_add]; ring
      rw [h1, proj_orth hp hpp m, add_zero]
      apply Complex.ext
      · rw [ovl_self_re, Complex.ofReal_re]
      · unfold ovl nsq
        rw [Complex.im_sum, Complex.ofReal_im]
        refine Finset.sum_eq_zero (fun c _ => ?_)
        simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hcoord : (Mᴴ *ᵥ (((r⁻¹ : ℝ) : ℂ) • u)) a = ((r⁻¹ : ℝ) : ℂ) * ovl m u := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    have hval : ‖(Mᴴ *ᵥ (((r⁻¹ : ℝ) : ℂ) • u)) a‖ = r := by
      rw [hcoord, hmu, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), abs_of_pos hnu]
      rw [← Real.sq_sqrt hnu.le, ← hr]; field_simp
    unfold nsq
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun x => ‖(Mᴴ *ᵥ (((r⁻¹ : ℝ) : ℂ) • u)) x‖ ^ 2) (fun x _ => by positivity)
      (Finset.mem_univ a))
    rw [hval]; positivity

end Star

/-! ### Iteration over `r` pairwise disjoint stars -/

/-- Configurations of an exterior `X` and `r` stars with local basis `S`. -/
def Cfg (X S : Type) : ℕ → Type
  | 0 => X
  | r + 1 => Cfg X S r × S

instance cfgFintype (X S : Type) [Fintype X] [Fintype S] : ∀ r, Fintype (Cfg X S r)
  | 0 => inferInstanceAs (Fintype X)
  | r + 1 => @instFintypeProd (Cfg X S r) S (cfgFintype X S r) _

section Volume

variable {X C Nn ι O : Type} [Fintype X] [Fintype C] [Fintype Nn] [Fintype ι] [Fintype O]

/-- The PEPS-type state on `r` disjoint stars: each star contributes `M` (central cube) and `MN`
(neighbour cubes) contracted along its inner Bell pairs, and `Φ` is an arbitrary tensor of the
exterior physical basis `X` and the `r` outer-bond configurations. -/
def starsState (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) :
    (r : ℕ) → (Cfg X O r → ℂ) → Cfg X (C × Nn) r → ℂ
  | 0, Φ => Φ
  | r + 1, Φ => fun z : Cfg X (C × Nn) r × (C × Nn) =>
      ∑ j : ι × O, M z.2.1 j.1 * MN z.2.2 j *
        starsState M MN r (fun w => Φ ((w, j.2) : Cfg X O r × O)) z.1

/-- `p` applied on every central cube. -/
def projAll (p : Matrix C C ℂ) : (r : ℕ) → (Cfg X (C × Nn) r → ℂ) → Cfg X (C × Nn) r → ℂ
  | 0, Ψ => Ψ
  | r + 1, Ψ => fun z : Cfg X (C × Nn) r × (C × Nn) =>
      ∑ c', p z.2.1 c' *
        projAll p r (fun w => Ψ ((w, (c', z.2.2)) : Cfg X (C × Nn) r × (C × Nn))) z.1

omit [Fintype X] [Fintype Nn] in
lemma projAll_sum (p : Matrix C C ℂ) {J : Type} [Fintype J] :
    ∀ (r : ℕ) (a : J → ℂ) (f : J → Cfg X (C × Nn) r → ℂ) (z : Cfg X (C × Nn) r),
      projAll p r (fun w => ∑ j, a j * f j w) z = ∑ j, a j * projAll p r (f j) z
  | 0, a, f, z => rfl
  | r + 1, a, f, z => by
      change ∑ c', p z.2.1 c' * projAll p r (fun w => ∑ j, a j * f j (w, (c', z.2.2))) z.1
        = ∑ j, a j * ∑ c', p z.2.1 c' * projAll p r (fun w => f j (w, (c', z.2.2))) z.1
      have h : ∀ c', projAll p r (fun w => ∑ j, a j * f j (w, (c', z.2.2))) z.1
          = ∑ j, a j * projAll p r (fun w => f j (w, (c', z.2.2))) z.1 :=
        fun c' => projAll_sum p r a (fun j w => f j (w, (c', z.2.2))) z.1
      simp_rw [h, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun c _ => ?_))
      ring

omit [Fintype X] [Fintype C] [Fintype Nn] in
lemma starsState_sum (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) {J : Type} [Fintype J] :
    ∀ (r : ℕ) (a : J → ℂ) (Φ : J → Cfg X O r → ℂ) (z : Cfg X (C × Nn) r),
      starsState M MN r (fun w => ∑ j, a j * Φ j w) z = ∑ j, a j * starsState M MN r (Φ j) z
  | 0, a, Φ, z => rfl
  | r + 1, a, Φ, z => by
      change ∑ i : ι × O, M z.2.1 i.1 * MN z.2.2 i *
          starsState M MN r (fun w => ∑ j, a j * Φ j (w, i.2)) z.1
        = ∑ j, a j * ∑ i : ι × O, M z.2.1 i.1 * MN z.2.2 i *
          starsState M MN r (fun w => Φ j (w, i.2)) z.1
      have h : ∀ i : ι × O, starsState M MN r (fun w => ∑ j, a j * Φ j (w, i.2)) z.1
          = ∑ j, a j * starsState M MN r (fun w => Φ j (w, i.2)) z.1 :=
        fun i => starsState_sum M MN r a (fun j w => Φ j (w, i.2)) z.1
      simp_rw [h, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      ring

lemma nsq_cfg_succ {S : Type} [Fintype S] (r : ℕ) (f : Cfg X S (r + 1) → ℂ) :
    nsq f = nsq (fun z : Cfg X S r × S => f z) := rfl

lemma ovl_cfg_succ {S : Type} [Fintype S] (r : ℕ) (f g : Cfg X S (r + 1) → ℂ) :
    ovl f g = ovl (fun z : Cfg X S r × S => f z) (fun z : Cfg X S r × S => g z) := rfl

/-- `projAll` is self-adjoint. -/
theorem projAll_selfAdjoint (p : Matrix C C ℂ) (hp : pᴴ = p) :
    ∀ (r : ℕ) (f g : Cfg X (C × Nn) r → ℂ), ovl (projAll p r f) g = ovl f (projAll p r g)
  | 0, f, g => rfl
  | r + 1, f, g => by
      have hpc : ∀ c c', p c' c = star (p c c') := by
        intro c c'
        have := congrFun (congrFun hp c) c'
        rw [Matrix.conjTranspose_apply] at this
        rw [← this, star_star]
      rw [ovl_cfg_succ, ovl_cfg_succ, ovl_prod, ovl_prod]
      change ∑ s : C × Nn, ovl (fun w => ∑ c', p s.1 c' *
            projAll p r (fun u => f (u, (c', s.2))) w) (fun w => g (w, s))
          = ∑ s : C × Nn, ovl (fun w => f (w, s)) (fun w => ∑ c', p s.1 c' *
            projAll p r (fun u => g (u, (c', s.2))) w)
      simp_rw [ovl_sum_left, ovl_sum_right, projAll_selfAdjoint p hp r]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun c' _ => ?_))
      rw [← hpc]

omit [Fintype X] [Fintype Nn] in
/-- If the central map `MA` has range inside `range p`, `projAll` fixes the corresponding state. -/
theorem projAll_fixes (p : Matrix C C ℂ) {ιA OA : Type} [Fintype ιA] [Fintype OA]
    (MA : Matrix C ιA ℂ) (MNA : Matrix Nn (ιA × OA) ℂ) (hA : p * MA = MA) :
    ∀ (r : ℕ) (Φ : Cfg X OA r → ℂ),
      projAll p r (starsState MA MNA r Φ) = starsState MA MNA r Φ
  | 0, Φ => rfl
  | r + 1, Φ => by
      funext z
      change ∑ c', p z.2.1 c' * projAll p r (fun w => ∑ j : ιA × OA, MA c' j.1 * MNA z.2.2 j *
          starsState MA MNA r (fun u => Φ (u, j.2)) w) z.1
        = ∑ j : ιA × OA, MA z.2.1 j.1 * MNA z.2.2 j *
          starsState MA MNA r (fun u => Φ (u, j.2)) z.1
      simp_rw [projAll_sum p r, projAll_fixes p MA MNA hA r, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hcol : ∑ c', p z.2.1 c' * MA c' j.1 = MA z.2.1 j.1 := by
        have := congrFun (congrFun hA z.2.1) j.1
        rwa [Matrix.mul_apply] at this
      rw [← hcol, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      ring

/-- **Theorem 1 core (volume law).** Projecting every one of the `r` central cubes of the
`B`-state onto `range p` contracts the squared norm by `(1 - c₀)^r`. -/
theorem volume_law (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) (p : Matrix C C ℂ)
    (hp : pᴴ = p) (hpp : p * p = p) (v : C → ℂ) (hv : p *ᵥ v = 0) (hv1 : nsq v = 1)
    (s S Sc : ℝ)
    (hM : ∀ y : ι → ℂ, nsq (M *ᵥ y) ≤ Sc ^ 2 * nsq y)
    (hlo : ∀ x : ι × O → ℂ, s ^ 2 * nsq x ≤ nsq (MN *ᵥ x))
    (hhi : ∀ x : ι × O → ℂ, nsq (MN *ᵥ x) ≤ S ^ 2 * nsq x)
    (hc1 : starConst M v s S Sc ≤ 1) :
    ∀ (r : ℕ) (Φ : Cfg X O r → ℂ),
      nsq (projAll p r (starsState M MN r Φ))
        ≤ (1 - starConst M v s S Sc) ^ r * nsq (starsState M MN r Φ)
  | 0, Φ => by simp [projAll]
  | r + 1, Φ => by
      set c0 := starConst M v s S Sc
      set Ψ : Cfg X (C × Nn) r × (C × Nn) → ℂ := fun z => starsState M MN (r + 1) Φ z with hΨ
      set T : Cfg X (C × Nn) r × (C × Nn) → ℂ :=
        fun z => projAll p r (fun w => Ψ (w, z.2)) z.1 with hT
      set φ : Cfg X (C × Nn) r → O → ℂ :=
        fun w o => projAll p r (starsState M MN r (fun u => Φ ((u, o) : Cfg X O r × O))) w
      have h1 : (fun z : Cfg X (C × Nn) r × (C × Nn) => projAll p (r + 1) Ψ z)
          = projStar p T := by funext z; rfl
      have h2 : T = starState M MN φ := by
        funext z
        change projAll p r (fun w => ∑ j : ι × O, M z.2.1 j.1 * MN z.2.2 j *
            starsState M MN r (fun u => Φ (u, j.2)) w) z.1 = _
        rw [projAll_sum p r]
        unfold starState
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      have h3 : ∀ s' : C × Nn, (fun w => Ψ (w, s')) = starsState M MN r
          (fun w => ∑ j : ι × O, M s'.1 j.1 * MN s'.2 j * Φ ((w, j.2) : Cfg X O r × O)) := by
        intro s'; funext w
        rw [starsState_sum M MN r]
        rfl
      have h4 : nsq T = ∑ s', nsq (projAll p r (fun w => Ψ (w, s'))) := by
        rw [nsq_prod]
      have h5 : nsq T ≤ (1 - c0) ^ r * nsq Ψ := by
        rw [h4, nsq_prod Ψ, Finset.mul_sum]
        refine Finset.sum_le_sum (fun s' _ => ?_)
        rw [h3 s']
        exact volume_law M MN p hp hpp v hv hv1 s S Sc hM hlo hhi hc1 r _
      have hstar := star_conditioning M MN p hp hpp v hv hv1 s S Sc hM hlo hhi φ
      rw [← h2, ← h1] at hstar
      rw [nsq_cfg_succ, nsq_cfg_succ]
      calc nsq (fun z : Cfg X (C × Nn) r × (C × Nn) => projAll p (r + 1) Ψ z)
          ≤ (1 - c0) * nsq T := hstar
        _ ≤ (1 - c0) * ((1 - c0) ^ r * nsq Ψ) :=
            mul_le_mul_of_nonneg_left h5 (by linarith)
        _ = (1 - c0) ^ (r + 1) * nsq Ψ := by ring

/-- **Theorem 1(ii) core (volume-law exponential orthogonality).** Let `MA, MNA` be the maps of
`𝒜` and `MB, MNB` those of `ℬ` on the same `r` disjoint stars, `p` the orthogonal projection onto a
subspace containing `range MA`, and `v` a unit vector of `ker p` (so `M_B† v ≠ 0` is the
non-containment witness). Then for all exterior tensors `ΦA, ΦB`,
`|⟨Ψ_A, Ψ_B⟩|² ≤ (1 - c₀)^r ‖Ψ_A‖² ‖Ψ_B‖²`. -/
theorem volume_law_overlap_sq {ιA OA : Type} [Fintype ιA] [Fintype OA]
    (MA : Matrix C ιA ℂ) (MNA : Matrix Nn (ιA × OA) ℂ)
    (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) (p : Matrix C C ℂ)
    (hp : pᴴ = p) (hpp : p * p = p) (hA : p * MA = MA)
    (v : C → ℂ) (hv : p *ᵥ v = 0) (hv1 : nsq v = 1) (s S Sc : ℝ)
    (hM : ∀ y : ι → ℂ, nsq (M *ᵥ y) ≤ Sc ^ 2 * nsq y)
    (hlo : ∀ x : ι × O → ℂ, s ^ 2 * nsq x ≤ nsq (MN *ᵥ x))
    (hhi : ∀ x : ι × O → ℂ, nsq (MN *ᵥ x) ≤ S ^ 2 * nsq x)
    (hc1 : starConst M v s S Sc ≤ 1)
    (r : ℕ) (ΦA : Cfg X OA r → ℂ) (ΦB : Cfg X O r → ℂ) :
    ‖ovl (starsState MA MNA r ΦA) (starsState M MN r ΦB)‖ ^ 2
      ≤ (1 - starConst M v s S Sc) ^ r * nsq (starsState MA MNA r ΦA)
          * nsq (starsState M MN r ΦB) := by
  set ΨA := starsState MA MNA r ΦA
  set ΨB := starsState M MN r ΦB
  have hfix : projAll p r ΨA = ΨA := projAll_fixes p MA MNA hA r ΦA
  have e : ovl ΨA ΨB = ovl ΨA (projAll p r ΨB) := by
    calc ovl ΨA ΨB = ovl (projAll p r ΨA) ΨB := by rw [hfix]
      _ = ovl ΨA (projAll p r ΨB) := projAll_selfAdjoint p hp r _ _
  rw [e]
  have h1 := ovl_sq_le ΨA (projAll p r ΨB)
  have h2 := volume_law M MN p hp hpp v hv hv1 s S Sc hM hlo hhi hc1 r ΦB
  calc _ ≤ nsq ΨA * nsq (projAll p r ΨB) := h1
    _ ≤ nsq ΨA * ((1 - starConst M v s S Sc) ^ r * nsq ΨB) :=
        mul_le_mul_of_nonneg_left h2 (nsq_nonneg _)
    _ = _ := by ring

/-- Normalized form: `|⟨Ψ_A, Ψ_B⟩| ≤ (1 - c₀)^{r/2} ‖Ψ_A‖ ‖Ψ_B‖`; on the torus `r = ⌊L/(3k)⌋^n`. -/
theorem volume_law_overlap {ιA OA : Type} [Fintype ιA] [Fintype OA]
    (MA : Matrix C ιA ℂ) (MNA : Matrix Nn (ιA × OA) ℂ)
    (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) (p : Matrix C C ℂ)
    (hp : pᴴ = p) (hpp : p * p = p) (hA : p * MA = MA)
    (v : C → ℂ) (hv : p *ᵥ v = 0) (hv1 : nsq v = 1) (s S Sc : ℝ)
    (hM : ∀ y : ι → ℂ, nsq (M *ᵥ y) ≤ Sc ^ 2 * nsq y)
    (hlo : ∀ x : ι × O → ℂ, s ^ 2 * nsq x ≤ nsq (MN *ᵥ x))
    (hhi : ∀ x : ι × O → ℂ, nsq (MN *ᵥ x) ≤ S ^ 2 * nsq x)
    (hc1 : starConst M v s S Sc ≤ 1)
    (r : ℕ) (ΦA : Cfg X OA r → ℂ) (ΦB : Cfg X O r → ℂ) :
    ‖ovl (starsState MA MNA r ΦA) (starsState M MN r ΦB)‖
      ≤ (1 - starConst M v s S Sc) ^ ((r : ℝ) / 2) * √(nsq (starsState MA MNA r ΦA))
          * √(nsq (starsState M MN r ΦB)) := by
  have h := volume_law_overlap_sq MA MNA M MN p hp hpp hA v hv hv1 s S Sc hM hlo hhi hc1 r ΦA ΦB
  set c0 := starConst M v s S Sc
  have hb : 0 ≤ 1 - c0 := by linarith
  have hroot : √((1 - c0) ^ r) = (1 - c0) ^ ((r : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb]; ring_nf
  rw [← hroot, ← Real.sqrt_mul (pow_nonneg hb r),
    ← Real.sqrt_mul (mul_nonneg (pow_nonneg hb r) (nsq_nonneg _))]
  rw [← Real.sqrt_sq (norm_nonneg (ovl _ _))]
  exact Real.sqrt_le_sqrt h


/-- **Theorem 1(ii) core, packaged.** If some column of `M_B` leaves `range p ⊇ range M_A`,
there is a unit `v ∈ ker p` such that `c₀ = s² ‖M_B† v‖² / (S_c² S² |ι|)` lies in `(0, 1]`, and
for `r = ⌊L/(3k)⌋ⁿ` disjoint stars all star states obey
`|⟨Ψ_A, Ψ_B⟩| ≤ (1 - c₀)^{r/2} ‖Ψ_A‖ ‖Ψ_B‖`. -/
theorem volume_law_orthogonality {ιA OA : Type} [Fintype ιA] [Fintype OA] [Nonempty ι]
    [Nonempty O] (MA : Matrix C ιA ℂ) (MNA : Matrix Nn (ιA × OA) ℂ)
    (M : Matrix C ι ℂ) (MN : Matrix Nn (ι × O) ℂ) (p : Matrix C C ℂ)
    (hp : pᴴ = p) (hpp : p * p = p) (hA : p * MA = MA)
    (a : ι) (ha : p *ᵥ (fun c => M c a) ≠ (fun c => M c a))
    (s S Sc : ℝ) (hs : 0 < s) (hS : 0 < S) (hSc : 0 < Sc)
    (hM : ∀ y : ι → ℂ, nsq (M *ᵥ y) ≤ Sc ^ 2 * nsq y)
    (hlo : ∀ x : ι × O → ℂ, s ^ 2 * nsq x ≤ nsq (MN *ᵥ x))
    (hhi : ∀ x : ι × O → ℂ, nsq (MN *ᵥ x) ≤ S ^ 2 * nsq x) :
    ∃ v : C → ℂ, p *ᵥ v = 0 ∧ nsq v = 1 ∧ 0 < starConst M v s S Sc ∧
      starConst M v s S Sc ≤ 1 ∧
      ∀ (L k n : ℕ) (ΦA : Cfg X OA ((L / (3 * k)) ^ n) → ℂ)
        (ΦB : Cfg X O ((L / (3 * k)) ^ n) → ℂ),
        ‖ovl (starsState MA MNA ((L / (3 * k)) ^ n) ΦA) (starsState M MN ((L / (3 * k)) ^ n) ΦB)‖
          ≤ (1 - starConst M v s S Sc) ^ ((((L / (3 * k)) ^ n : ℕ) : ℝ) / 2)
            * √(nsq (starsState MA MNA ((L / (3 * k)) ^ n) ΦA))
            * √(nsq (starsState M MN ((L / (3 * k)) ^ n) ΦB)) := by
  obtain ⟨v, hv, hv1, hg⟩ := exists_witness M p hp hpp a ha
  have hc1 := starConst_le_one M MN v hv1 s S Sc hS hSc hM hlo hhi
  refine ⟨v, hv, hv1, starConst_pos M v s S Sc hs hS hSc hg, hc1, fun L k n ΦA ΦB => ?_⟩
  exact volume_law_overlap MA MNA M MN p hp hpp hA v hv hv1 s S Sc hM hlo hhi hc1 _ ΦA ΦB

end Volume

/-! ## Part 3. The sharp `√2` threshold and unnormalized rigidity -/

section Thresholds

variable {X : Type*} [Fintype X]

lemma ovl_comm (f g : X → ℂ) : ovl g f = star (ovl f g) := by
  unfold ovl; rw [star_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [star_mul', star_star, mul_comm]

lemma ovl_add_left (f g h : X → ℂ) : ovl (f + g) h = ovl f h + ovl g h := by
  unfold ovl; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); rw [Pi.add_apply, star_add]; ring

lemma ovl_real_smul_left (t : ℝ) (f g : X → ℂ) : ovl ((t : ℂ) • f) g = (t : ℂ) * ovl f g := by
  unfold ovl; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]; ring

/-- For unit vectors, `‖f - g‖² ≥ 2 - 2 |⟨f, g⟩|`. -/
lemma unit_dist_sq_ge (f g : X → ℂ) (hf : nsq f = 1) (hg : nsq g = 1) :
    2 - 2 * ‖ovl f g‖ ≤ nsq (f - g) := by
  rw [nsq_sub, hf, hg]
  have := Complex.re_le_norm (ovl f g)
  linarith

/-- Normalization `f / ‖f‖`. -/
noncomputable def nrmz (f : X → ℂ) : X → ℂ := (((√(nsq f))⁻¹ : ℝ) : ℂ) • f

/-- **Theorem 2(a).** Let `d_j = ‖Â_j - B̂_j‖`, `o_j = |⟨Â_j, B̂_j⟩|` with `d_j² ≥ 2 - 2 o_j`
(`unit_dist_sq_ge`) and the volume-law bound `o_j ≤ (1 - c₀)^{r_j/2}` with `c₀ ∈ (0, 1]`,
`r_j → ∞`. Then for every `ε < √2` eventually `d_j > ε`; i.e. `liminf d_j ≥ √2`. -/
theorem sqrt_two_threshold (c0 : ℝ) (hc0 : 0 < c0) (hc1 : c0 ≤ 1) (r : ℕ → ℕ)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop) (d o : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hdo : ∀ j, 2 - 2 * o j ≤ d j ^ 2) (ho : ∀ j, o j ≤ (1 - c0) ^ ((r j : ℝ) / 2))
    (ε : ℝ) (hε : ε < √2) : ∀ᶠ j in Filter.atTop, ε < d j := by
  have hlim : Filter.Tendsto (fun j => (1 - c0) ^ ((r j : ℝ) / 2)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_rpow_atTop_of_base_lt_one (1 - c0) (by linarith) (by linarith)
    have h2 : Filter.Tendsto (fun j => (r j : ℝ) / 2) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp hr).atTop_div_const (by norm_num)
    exact h1.comp h2
  rcases lt_or_ge ε 0 with hε0 | hε0
  · exact Filter.Eventually.of_forall (fun j => lt_of_lt_of_le hε0 (hd j))
  have hε2 : ε ^ 2 < 2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hgap : (0 : ℝ) < (2 - ε ^ 2) / 2 := by linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hgap)] with j hj
  have h3 : ε ^ 2 < d j ^ 2 := by linarith [hdo j, ho j]
  exact lt_of_pow_lt_pow_left₀ 2 (hd j) h3

/-- Rigidity form of Theorem 2(a): the bound `d_j ≤ ε < √2` along a tail is impossible in the
volume-law branch. -/
theorem sqrt_two_rigidity (c0 : ℝ) (hc0 : 0 < c0) (hc1 : c0 ≤ 1) (r : ℕ → ℕ)
    (hr : Filter.Tendsto r Filter.atTop Filter.atTop) (d o : ℕ → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hdo : ∀ j, 2 - 2 * o j ≤ d j ^ 2) (ho : ∀ j, o j ≤ (1 - c0) ^ ((r j : ℝ) / 2))
    (ε : ℝ) (hε : ε < √2) (J : ℕ) (hJ : ∀ j, J ≤ j → d j ≤ ε) : False := by
  obtain ⟨j, hj1, hj2⟩ := ((sqrt_two_threshold c0 hc0 hc1 r hr d o hd hdo ho ε hε).and
    (Filter.eventually_ge_atTop J)).exists
  exact absurd (hJ j hj2) (not_le.mpr hj1)

/-- Unnormalized distances in the orthogonality branch:
`‖f - g‖² ≥ (1 - ρ)(‖f‖² + ‖g‖²)` when `|⟨f, g⟩| ≤ ρ ‖f‖ ‖g‖`. -/
lemma unnormalized_dist_ge (f g : X → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : ‖ovl f g‖ ≤ ρ * √(nsq f) * √(nsq g)) :
    (1 - ρ) * (nsq f + nsq g) ≤ nsq (f - g) := by
  rw [nsq_sub]
  have h1 := Complex.re_le_norm (ovl f g)
  have ha := Real.sq_sqrt (nsq_nonneg f)
  have hb := Real.sq_sqrt (nsq_nonneg g)
  have h2 : 2 * (√(nsq f) * √(nsq g)) ≤ nsq f + nsq g := by
    nlinarith [sq_nonneg (√(nsq f) - √(nsq g))]
  nlinarith [mul_le_mul_of_nonneg_left h2 hρ]

/-- **Theorem 2(c), modulus.** If `Ψ_A(L) = z^{L^n} Ψ_B(L)` (gauge branch), `‖Ψ_A - Ψ_B‖ ≤ ε`
for `L ≥ L₀`, and `max(‖Ψ_A(L)‖, ‖Ψ_B(L)‖) ≥ ε + δ` infinitely often, then `|z| = 1`.
Here `b L = ‖Ψ_B(L)‖`, so `‖Ψ_A - Ψ_B‖ = ‖z^{L^n} - 1‖ b L` and `‖Ψ_A‖ = |z|^{L^n} b L`. -/
theorem abs_scalar_eq_one (z : ℂ) (n : ℕ) (hn : 1 ≤ n) (b : ℕ → ℝ) (hb : ∀ L, 0 ≤ b L)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ) (L0 : ℕ)
    (hdist : ∀ L, L0 ≤ L → ‖z ^ (L ^ n) - 1‖ * b L ≤ ε)
    (hbig : ∀ N, ∃ L, N ≤ L ∧ ε + δ ≤ max (‖z‖ ^ (L ^ n) * b L) (b L)) : ‖z‖ = 1 := by
  set ρ := ‖z‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg z
  have hεδ : 0 < ε + δ := by linarith
  rcases lt_trichotomy ρ 1 with hlt | heq | hgt
  · exfalso
    obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one (div_pos hδ hεδ) hlt
    obtain ⟨L, hL, hmax⟩ := hbig (L0 + N1 + 1)
    have hLn : N1 ≤ L ^ n := le_trans (by omega) (Nat.le_self_pow (by omega) L)
    have hpow : ρ ^ (L ^ n) ≤ ρ ^ N1 := pow_le_pow_of_le_one hρ0 hlt.le hLn
    have hpow1 : ρ ^ (L ^ n) ≤ 1 := pow_le_one₀ hρ0 hlt.le
    have hpow0 : 0 ≤ ρ ^ (L ^ n) := pow_nonneg hρ0 _
    have hbL : ε + δ ≤ b L := by
      have : ρ ^ (L ^ n) * b L ≤ b L := by nlinarith [hb L]
      rw [max_eq_right this] at hmax; exact hmax
    have hnorm : 1 - ρ ^ (L ^ n) ≤ ‖z ^ (L ^ n) - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (z ^ (L ^ n))
      rw [norm_one, norm_pow, norm_sub_rev] at this; exact this
    have hd := hdist L (by omega)
    have hsmall : ρ ^ (L ^ n) * (ε + δ) < δ := by
      have := lt_of_le_of_lt hpow hN1
      rwa [lt_div_iff₀ hεδ] at this
    have h1 : (1 - ρ ^ (L ^ n)) * b L ≤ ε :=
      le_trans (mul_le_mul_of_nonneg_right hnorm (hb L)) hd
    have h2 : (1 - ρ ^ (L ^ n)) * (ε + δ) ≤ (1 - ρ ^ (L ^ n)) * b L :=
      mul_le_mul_of_nonneg_left hbL (by linarith)
    nlinarith
  · exact heq
  · exfalso
    obtain ⟨N1, hN1⟩ := pow_unbounded_of_one_lt ((ε + δ) / δ) hgt
    obtain ⟨L, hL, hmax⟩ := hbig (L0 + N1 + 1)
    have hLn : N1 ≤ L ^ n := le_trans (by omega) (Nat.le_self_pow (by omega) L)
    have hpow : ρ ^ N1 ≤ ρ ^ (L ^ n) := pow_le_pow_right₀ hgt.le hLn
    have hpow1 : 1 ≤ ρ ^ (L ^ n) := one_le_pow₀ hgt.le
    have hX : ε + δ ≤ ρ ^ (L ^ n) * b L := by
      have : b L ≤ ρ ^ (L ^ n) * b L := by nlinarith [hb L]
      rw [max_eq_left this] at hmax; exact hmax
    have hnorm : ρ ^ (L ^ n) - 1 ≤ ‖z ^ (L ^ n) - 1‖ := by
      have := norm_sub_norm_le (z ^ (L ^ n)) (1 : ℂ)
      rw [norm_one, norm_pow] at this; exact this
    have hd := hdist L (by omega)
    have hbig' : ε + δ < δ * ρ ^ (L ^ n) := by
      have := lt_of_lt_of_le hN1 hpow
      rw [div_lt_iff₀ hδ] at this; linarith
    have h1 : (ρ ^ (L ^ n) - 1) * b L ≤ ε :=
      le_trans (mul_le_mul_of_nonneg_right hnorm (hb L)) hd
    have h2 : (ρ ^ (L ^ n) - 1) * (ε + δ) ≤ (ρ ^ (L ^ n) - 1) * (ρ ^ (L ^ n) * b L) :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    have h3 : (ρ ^ (L ^ n) - 1) * (ρ ^ (L ^ n) * b L) ≤ ε * ρ ^ (L ^ n) := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ ρ ^ (L ^ n))
      nlinarith
    nlinarith

/-- A unit complex number is `e^{iθ}` with `θ ∈ [0, 2π)`. -/
lemma unit_eq_exp (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * π ∧ z = Complex.exp ((θ : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  have hm := Complex.arg_mem_Ioc z
  have hpi := Real.pi_pos
  rcases le_or_gt 0 (Complex.arg z) with h0 | h0
  · exact ⟨Complex.arg z, h0, by linarith [hm.2], h.symm⟩
  · refine ⟨Complex.arg z + 2 * π, by linarith [hm.1], by linarith, ?_⟩
    have e : ((Complex.arg z + 2 * π : ℝ) : ℂ) * Complex.I
        = (Complex.arg z : ℂ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, h]

lemma exp_pow_sq (θ : ℝ) (L : ℕ) :
    Complex.exp ((θ : ℂ) * Complex.I) ^ (L ^ 2)
      = Complex.exp (((θ * (L : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Unit-scalar form of the `2 sin(π/5)` threshold: if `|z| = 1` and
`‖z^{L²} - 1‖ < 2 sin(π/5)` for all `L ≥ L₀`, then `z = 1`. -/
theorem unit_phase_golden (z : ℂ) (hz : ‖z‖ = 1) (L0 : ℕ)
    (h : ∀ L : ℕ, L0 ≤ L → ‖z ^ (L ^ 2) - 1‖ < 2 * Real.sin (π / 5)) : z = 1 := by
  obtain ⟨θ, h0, h1, rfl⟩ := unit_eq_exp z hz
  have := phase_rigidity_golden θ h0 h1 L0 (fun L hL => by rw [← exp_pow_sq]; exact h L hL)
  rw [this]; simp

/-- Unit-scalar form of the `√2` threshold: `z ∈ {1, e^{2πi/5}, e^{8πi/5}}`. -/
theorem unit_phase_sqrt_two (z : ℂ) (hz : ‖z‖ = 1) (L0 : ℕ)
    (h : ∀ L : ℕ, L0 ≤ L → ‖z ^ (L ^ 2) - 1‖ < √2) :
    z = 1 ∨ z = Complex.exp (((2 * π / 5 : ℝ) : ℂ) * Complex.I)
      ∨ z = Complex.exp (((8 * π / 5 : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨θ, h0, h1, rfl⟩ := unit_eq_exp z hz
  rcases phase_rigidity_sqrt_two θ h0 h1 L0
      (fun L hL => by rw [← exp_pow_sq]; exact h L hL) with h' | h' | h'
  · left; rw [h']; simp
  · right; left; rw [h']
  · right; right; rw [h']

/-- **Theorem 2(c), 2D phase.** If `|z| = 1`, `‖z^{L²} - 1‖ ‖Ψ_B(L)‖ ≤ ε` and
`‖Ψ_B(L)‖ > ε / (2 sin(π/5))` for every `L ≥ L₀`, then `z = 1`. The lower bound on `‖Ψ_B(L)‖`
is needed along the whole tail. -/
theorem scalar_eq_one_2d (z : ℂ) (hz : ‖z‖ = 1) (b : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (L0 : ℕ)
    (hdist : ∀ L, L0 ≤ L → ‖z ^ (L ^ 2) - 1‖ * b L ≤ ε)
    (hbig : ∀ L, L0 ≤ L → ε < 2 * Real.sin (π / 5) * b L) : z = 1 := by
  apply unit_phase_golden z hz L0
  intro L hL
  have h1 := hdist L hL
  have h2 := hbig L hL
  have hs := sin_pi_div_five_pos
  have hbpos : 0 < b L := by
    by_contra hneg; rw [not_lt] at hneg; nlinarith
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2) hbpos.le

end Thresholds

/-! ## Part 4. Translation-invariant PEPS on the torus `(ℤ/L)ⁿ` -/

/-- Sites of the `n`-dimensional torus of side `L`. -/
abbrev Site (n L : ℕ) := Fin n → ZMod L

section Torus

variable {n L : ℕ} [NeZero L]

/-- The neighbour `x - e_a`. -/
def prevSite (x : Site n L) (a : Fin n) : Site n L := Function.update x a (x a - 1)

/-- The PEPS state of a site tensor `A s o i` (`s` physical, `o` the outgoing legs along
`+e_a`, `i` the incoming legs from `-e_a`). Edge `(x, a)` carries one bond label shared by the
outgoing leg of `x` and the incoming leg of `x + e_a`, i.e. it is contracted with the Bell pair
`∑_b |b⟩|b⟩`. -/
def pepsState {P β : Type*} [Fintype β] (A : P → (Fin n → β) → (Fin n → β) → ℂ) (L : ℕ)
    [NeZero L] (σ : Site n L → P) : ℂ :=
  ∑ κ : Site n L × Fin n → β,
    ∏ x : Site n L, A (σ x) (fun a => κ (x, a)) (fun a => κ (prevSite x a, a))

/-- The torus graph is connected: a function invariant under all moves `x ↦ x - e_a` is
constant. -/
lemma torus_const {α : Type*} (f : Site n L → α) (hf : ∀ x a, f (prevSite x a) = f x)
    (x y : Site n L) : f x = f y := by
  have step1 : ∀ (z : Site n L) (a : Fin n) (k : ℕ),
      f (Function.update z a (z a - (k : ZMod L))) = f z := by
    intro z a k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : Function.update z a (z a - ((k + 1 : ℕ) : ZMod L))
          = prevSite (Function.update z a (z a - (k : ZMod L))) a := by
        unfold prevSite
        rw [Function.update_self, Function.update_idem]
        congr 1; push_cast; ring
      rw [e, hf, ih]
  have step2 : ∀ (z : Site n L) (a : Fin n) (t : ZMod L), f (Function.update z a t) = f z := by
    intro z a t
    have h := step1 z a (z a - t).val
    rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at h
  have step3 : ∀ s : Finset (Fin n), f (fun a => if a ∈ s then y a else x a) = f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      have e : (fun a => if a ∈ insert b s then y a else x a)
          = Function.update (fun a => if a ∈ s then y a else x a) b (y b) := by
        funext a
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
      rw [e, step2, ih]
  have := step3 Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this.symm

/-- Rescaling the site tensor by `c` rescales the state by `c^{Lⁿ}`. -/
lemma pepsState_smul {P β : Type*} [Fintype β] (A : P → (Fin n → β) → (Fin n → β) → ℂ)
    (c : ℂ) (σ : Site n L → P) :
    pepsState (fun s o i => c * A s o i) L σ
      = c ^ Fintype.card (Site n L) * pepsState A L σ := by
  unfold pepsState
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun κ _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Crude entrywise bound `|Ψ_A(σ)| ≤ (|β|ⁿ m)^{Lⁿ}`, `m = ∑ |A s o i|`. -/
lemma norm_pepsState_le {P β : Type*} [Fintype P] [Fintype β] [DecidableEq β]
    (A : P → (Fin n → β) → (Fin n → β) → ℂ) (σ : Site n L → P) :
    ‖pepsState A L σ‖
      ≤ ((Fintype.card β : ℝ) ^ n * ∑ s, ∑ o, ∑ i, ‖A s o i‖) ^ Fintype.card (Site n L) := by
  set m : ℝ := ∑ s, ∑ o, ∑ i, ‖A s o i‖
  have hentry : ∀ s o i, ‖A s o i‖ ≤ m := by
    intro s o i
    have h1 : ‖A s o i‖ ≤ ∑ i', ‖A s o i'‖ :=
      Finset.single_le_sum (f := fun i' => ‖A s o i'‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    have h2 : ∑ i', ‖A s o i'‖ ≤ ∑ o', ∑ i', ‖A s o' i'‖ :=
      Finset.single_le_sum (f := fun o' => ∑ i', ‖A s o' i'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ o)
    have h3 : ∑ o', ∑ i', ‖A s o' i'‖ ≤ m :=
      Finset.single_le_sum (f := fun s' => ∑ o', ∑ i', ‖A s' o' i'‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
        (Finset.mem_univ s)
    linarith
  unfold pepsState
  calc ‖∑ κ : Site n L × Fin n → β, ∏ x : Site n L,
        A (σ x) (fun a => κ (x, a)) (fun a => κ (prevSite x a, a))‖
      ≤ ∑ κ : Site n L × Fin n → β, ∏ x : Site n L,
        ‖A (σ x) (fun a => κ (x, a)) (fun a => κ (prevSite x a, a))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun κ _ => ?_)
        rw [norm_prod]
    _ ≤ ∑ _κ : Site n L × Fin n → β, m ^ Fintype.card (Site n L) := by
        refine Finset.sum_le_sum (fun κ _ => ?_)
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun x _ => hentry _ _ _)
    _ = ((Fintype.card β : ℝ) ^ n * m) ^ Fintype.card (Site n L) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_prod, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm n]
        push_cast; ring

end Torus

/-! ### Direct sums, product states, sharpness and the non-normal counterexample -/

section DirectSum

variable {n : ℕ}

/-- Virtual direct sum `B ⊕ C` of two site tensors (`b₁`, `b₂` are unused default labels). -/
def dsum {P β₁ β₂ : Type*} (B : P → (Fin n → β₁) → (Fin n → β₁) → ℂ)
    (C : P → (Fin n → β₂) → (Fin n → β₂) → ℂ) (b₁ : β₁) (b₂ : β₂) :
    P → (Fin n → β₁ ⊕ β₂) → (Fin n → β₁ ⊕ β₂) → ℂ := fun s o i =>
  (if (∀ a, (o a).isLeft = true) ∧ (∀ a, (i a).isLeft = true) then
      B s (fun a => (o a).elim id (fun _ => b₁)) (fun a => (i a).elim id (fun _ => b₁))
    else 0) +
  (if (∀ a, (o a).isRight = true) ∧ (∀ a, (i a).isRight = true) then
      C s (fun a => (o a).elim (fun _ => b₂) id) (fun a => (i a).elim (fun _ => b₂) id)
    else 0)

lemma isLeft_false_of_isRight {α β : Type*} (x : α ⊕ β) (h : x.isRight = true) :
    x.isLeft = false := by cases x <;> simp_all

/-- On the connected torus the bond labels of `B ⊕ C` never mix:
`Ψ_{B ⊕ C}(L) = Ψ_B(L) + Ψ_C(L)`. -/
theorem pepsState_dsum {P β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂] [DecidableEq β₁]
    [DecidableEq β₂] (hn : 0 < n) (B : P → (Fin n → β₁) → (Fin n → β₁) → ℂ)
    (C : P → (Fin n → β₂) → (Fin n → β₂) → ℂ) (b₁ : β₁) (b₂ : β₂) (L : ℕ) [NeZero L]
    (σ : Site n L → P) :
    pepsState (dsum B C b₁ b₂) L σ = pepsState B L σ + pepsState C L σ := by
  classical
  set a0 : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨a0⟩
  set F : (Site n L × Fin n → β₁ ⊕ β₂) → ℂ := fun κ => ∏ x : Site n L,
    dsum B C b₁ b₂ (σ x) (fun a => κ (x, a)) (fun a => κ (prevSite x a, a)) with hF
  set inl' : (Site n L × Fin n → β₁) → (Site n L × Fin n → β₁ ⊕ β₂) :=
    fun κ e => Sum.inl (κ e) with hinl
  set inr' : (Site n L × Fin n → β₂) → (Site n L × Fin n → β₁ ⊕ β₂) :=
    fun κ e => Sum.inr (κ e) with hinr
  have hFl : ∀ κ, F (inl' κ)
      = ∏ x : Site n L, B (σ x) (fun a => κ (x, a)) (fun a => κ (prevSite x a, a)) := by
    intro κ
    refine Finset.prod_congr rfl (fun x _ => ?_)
    simp [dsum, inl']
  have hFr : ∀ κ, F (inr' κ)
      = ∏ x : Site n L, C (σ x) (fun a => κ (x, a)) (fun a => κ (prevSite x a, a)) := by
    intro κ
    refine Finset.prod_congr rfl (fun x _ => ?_)
    simp [dsum, inr']
  have hmixed : ∀ κ, κ ∉ (Finset.univ.image inl' ∪ Finset.univ.image inr') → F κ = 0 := by
    intro κ hκ
    by_contra hF0
    apply hκ
    have hfac : ∀ x, dsum B C b₁ b₂ (σ x) (fun a => κ (x, a)) (fun a => κ (prevSite x a, a))
        ≠ 0 := fun x => (Finset.prod_ne_zero_iff.mp hF0) x (Finset.mem_univ x)
    have hside : ∀ x, ((∀ a, (κ (x, a)).isLeft = true) ∧
          (∀ a, (κ (prevSite x a, a)).isLeft = true)) ∨
        ((∀ a, (κ (x, a)).isRight = true) ∧ (∀ a, (κ (prevSite x a, a)).isRight = true)) := by
      intro x
      by_contra hc
      rw [not_or] at hc
      apply hfac x
      simp only [dsum]
      rw [if_neg hc.1, if_neg hc.2, add_zero]
    have hinv : ∀ x a, (κ (prevSite x a, a0)).isLeft = (κ (x, a0)).isLeft := by
      intro x a
      rcases hside x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
        rcases hside (prevSite x a) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · rw [hy1 a0, hx1 a0]
      · exfalso
        have h1 := hx2 a
        have h2 := hy1 a
        cases hk : κ (prevSite x a, a) <;> simp_all
      · exfalso
        have h1 := hx2 a
        have h2 := hy1 a
        cases hk : κ (prevSite x a, a) <;> simp_all
      · rw [isLeft_false_of_isRight _ (hy1 a0), isLeft_false_of_isRight _ (hx1 a0)]
    have hconst : ∀ x, (κ (x, a0)).isLeft = (κ (0, a0)).isLeft :=
      fun x => torus_const (fun y => (κ (y, a0)).isLeft) hinv x 0
    cases h0 : (κ (0, a0)).isLeft
    · -- every vertex is all-right
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨fun e => (κ e).elim (fun _ => b₂) id, Finset.mem_univ _, ?_⟩
      funext e
      obtain ⟨x, a⟩ := e
      have hr : (κ (x, a)).isRight = true := by
        rcases hside x with ⟨hx1, _⟩ | ⟨hx1, _⟩
        · have := hconst x; rw [hx1 a0, h0] at this; exact absurd this (by simp)
        · exact hx1 a
      cases hk : κ (x, a) <;> simp_all [inr']
    · -- every vertex is all-left
      apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨fun e => (κ e).elim id (fun _ => b₁), Finset.mem_univ _, ?_⟩
      funext e
      obtain ⟨x, a⟩ := e
      have hl : (κ (x, a)).isLeft = true := by
        rcases hside x with ⟨hx1, _⟩ | ⟨hx1, _⟩
        · exact hx1 a
        · have := hconst x
          rw [isLeft_false_of_isRight _ (hx1 a0), h0] at this; exact absurd this (by simp)
      cases hk : κ (x, a) <;> simp_all [inl']
  have hdisj : Disjoint (Finset.univ.image inl') (Finset.univ.image inr') := by
    rw [Finset.disjoint_left]
    intro κ h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨κ1, rfl⟩ := h1
    obtain ⟨κ2, h⟩ := h2
    have := congrFun h (0, a0)
    simp [inl', inr'] at this
  have hinjl : ∀ x ∈ (Finset.univ : Finset (Site n L × Fin n → β₁)),
      ∀ y ∈ (Finset.univ : Finset (Site n L × Fin n → β₁)), inl' x = inl' y → x = y := by
    intro x _ y _ h
    funext e
    have := congrFun h e
    simpa [inl'] using this
  have hinjr : ∀ x ∈ (Finset.univ : Finset (Site n L × Fin n → β₂)),
      ∀ y ∈ (Finset.univ : Finset (Site n L × Fin n → β₂)), inr' x = inr' y → x = y := by
    intro x _ y _ h
    funext e
    have := congrFun h e
    simpa [inr'] using this
  unfold pepsState
  change ∑ κ, F κ = _
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun κ _ hκ => hmixed κ hκ),
    Finset.sum_union hdisj, Finset.sum_image hinjl, Finset.sum_image hinjr]
  congr 1
  · exact Finset.sum_congr rfl (fun κ _ => hFl κ)
  · exact Finset.sum_congr rfl (fun κ _ => hFr κ)

/-- The product tensor `|s₀⟩` with bond dimension one. -/
def prodTensor {P : Type*} [DecidableEq P] (s0 : P) : P → (Fin n → Unit) → (Fin n → Unit) → ℂ :=
  fun s _ _ => if s = s0 then 1 else 0

lemma pepsState_prodTensor {P : Type*} [DecidableEq P] (s0 : P) (L : ℕ) [NeZero L]
    (σ : Site n L → P) :
    pepsState (prodTensor (n := n) s0) L σ = if σ = (fun _ => s0) then 1 else 0 := by
  unfold pepsState prodTensor
  rw [Fintype.sum_unique, Fintype.prod_boole]
  by_cases h : σ = fun _ => s0
  · rw [if_pos h, if_pos (fun x => by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h (funext h'))]

lemma nsq_indicator {Y : Type*} [Fintype Y] [DecidableEq Y] (y0 : Y) :
    nsq (fun y => if y = y0 then (1 : ℂ) else 0) = 1 := by
  unfold nsq
  simp [apply_ite (fun z : ℂ => ‖z‖ ^ 2)]

/-- **Sharpness of `√2` (Theorem 2(a)).** The normal product states `|s₀⟩^{⊗Lⁿ}` and
`|s₁⟩^{⊗Lⁿ}` (`s₀ ≠ s₁`) are unit vectors, orthogonal, at distance exactly `√2` for every `L`. -/
theorem sqrt_two_sharp {P : Type*} [Fintype P] [DecidableEq P] (s0 s1 : P) (h01 : s0 ≠ s1)
    (L : ℕ) [NeZero L] :
    nsq (pepsState (prodTensor (n := n) s0) L) = 1 ∧
      nsq (pepsState (prodTensor (n := n) s1) L) = 1 ∧
      ovl (pepsState (prodTensor (n := n) s0) L) (pepsState (prodTensor (n := n) s1) L) = 0 ∧
      √(nsq (pepsState (prodTensor (n := n) s0) L - pepsState (prodTensor (n := n) s1) L))
        = √2 := by
  have e0 : pepsState (prodTensor (n := n) s0) L = fun σ => if σ = (fun _ => s0) then 1 else 0 :=
    funext (pepsState_prodTensor s0 L)
  have e1 : pepsState (prodTensor (n := n) s1) L = fun σ => if σ = (fun _ => s1) then 1 else 0 :=
    funext (pepsState_prodTensor s1 L)
  have hne : (fun _ : Site n L => s0) ≠ (fun _ => s1) := fun h => h01 (congrFun h 0)
  have h0 : nsq (pepsState (prodTensor (n := n) s0) L) = 1 := by rw [e0]; exact nsq_indicator _
  have h1 : nsq (pepsState (prodTensor (n := n) s1) L) = 1 := by rw [e1]; exact nsq_indicator _
  have ho : ovl (pepsState (prodTensor (n := n) s0) L) (pepsState (prodTensor (n := n) s1) L)
      = 0 := by
    rw [e0, e1]
    unfold ovl
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    dsimp only
    by_cases ha : σ = fun _ => s0
    · rw [ha, if_pos rfl, if_neg hne, mul_zero]
    · rw [if_neg ha, star_zero, zero_mul]
  refine ⟨h0, h1, ho, ?_⟩
  rw [nsq_sub, h0, h1, ho, Complex.zero_re]
  norm_num

lemma ovl_indicator_left {Y : Type*} [Fintype Y] [DecidableEq Y] (y0 : Y) (g : Y → ℂ) :
    ovl (fun y => if y = y0 then (1 : ℂ) else 0) g = g y0 := by
  unfold ovl
  simp

/-- Normalizing `B + R` with `‖B‖ = 1`, `R ⊥ B` moves it by at most `‖R‖`. -/
lemma normalized_perturb {X : Type*} [Fintype X] (B R : X → ℂ) (hB : nsq B = 1)
    (hBR : ovl B R = 0) : nsq (nrmz (B + R) - B) ≤ nsq R := by
  set t := nsq R with ht
  have ht0 : 0 ≤ t := nsq_nonneg R
  have hBR' : ovl R B = 0 := by rw [ovl_comm, hBR, star_zero]
  have hsum : nsq (B + R) = 1 + t := by rw [nsq_add, hB, hBR, Complex.zero_re]; ring
  set u := √(1 + t) with hu
  have hu2 : u ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : 1 ≤ u := by nlinarith
  have hupos : 0 < u := by linarith
  have hA : nrmz (B + R) = ((u⁻¹ : ℝ) : ℂ) • (B + R) := by rw [nrmz, hsum]
  have hnA : nsq (nrmz (B + R)) = 1 := by
    rw [hA, nsq_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hupos),
      hsum, inv_pow, hu2, inv_mul_cancel₀ (by linarith)]
  have hov : (ovl (nrmz (B + R)) B).re = u⁻¹ := by
    rw [hA, ovl_real_smul_left, ovl_add_left, hBR', add_zero, Complex.re_ofReal_mul,
      ovl_self_re, hB, mul_one]
  rw [nsq_sub, hnA, hB, hov]
  have e : u ^ 2 - 1 - (2 - 2 * u⁻¹) = (u - 1) ^ 2 * (u + 2) * u⁻¹ := by
    field_simp; ring
  have : 0 ≤ (u - 1) ^ 2 * (u + 2) * u⁻¹ := by positivity
  linarith

/-- **Theorem 3(a), unnormalized.** For any site tensors `B`, `C` (arbitrary bond dimensions)
there is `c > 0` such that `𝒜 = B ⊕ cC` satisfies `‖Ψ_𝒜(L) - Ψ_B(L)‖ ≤ 2^{-Lⁿ}` for all
`L ≥ 1`. -/
theorem direct_sum_close {P β₁ β₂ : Type*} [Fintype P] [DecidableEq P] [Fintype β₁]
    [Fintype β₂] [DecidableEq β₁] [DecidableEq β₂] (hn : 0 < n)
    (B : P → (Fin n → β₁) → (Fin n → β₁) → ℂ) (C : P → (Fin n → β₂) → (Fin n → β₂) → ℂ)
    (b₁ : β₁) (b₂ : β₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
      pepsState (dsum B (fun s o i => (c : ℂ) * C s o i) b₁ b₂) L - pepsState B L
          = pepsState (fun s o i => (c : ℂ) * C s o i) L ∧
      √(nsq (pepsState (dsum B (fun s o i => (c : ℂ) * C s o i) b₁ b₂) L - pepsState B L))
        ≤ (1 / 2) ^ (L ^ n) := by
  set m : ℝ := ∑ s, ∑ o, ∑ i, ‖C s o i‖
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  set K : ℝ := (Fintype.card β₂ : ℝ) ^ n * m
  have hK0 : 0 ≤ K := by positivity
  set T : ℝ := (Fintype.card P : ℝ) * K
  have hT0 : 0 ≤ T := by positivity
  set c : ℝ := 1 / (2 * (T + 1))
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, fun L _ => ?_⟩
  have hdiff : pepsState (dsum B (fun s o i => (c : ℂ) * C s o i) b₁ b₂) L - pepsState B L
      = pepsState (fun s o i => (c : ℂ) * C s o i) L := by
    funext σ
    rw [Pi.sub_apply, pepsState_dsum hn, add_sub_cancel_left]
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  set N := Fintype.card (Site n L)
  have hN : N = L ^ n := by simp [N]
  have hpt : ∀ σ, ‖pepsState (fun s o i => (c : ℂ) * C s o i) L σ‖ ≤ (c * K) ^ N := by
    intro σ
    rw [pepsState_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc0, mul_pow]
    exact mul_le_mul_of_nonneg_left (norm_pepsState_le C σ) (by positivity)
  have hfac : (Fintype.card P : ℝ) * (c * K) ^ 2 ≤ 1 / 4 := by
    have hP : (Fintype.card P : ℝ) ≤ (Fintype.card P : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos (Fintype.card P) with h | h
      · rw [h]; norm_num
      · have : (1 : ℝ) ≤ Fintype.card P := by exact_mod_cast h
        nlinarith
    have h1 : (Fintype.card P : ℝ) * (c * K) ^ 2 ≤ (T * c) ^ 2 := by
      have : (T * c) ^ 2 = (Fintype.card P : ℝ) ^ 2 * (c * K) ^ 2 := by simp only [T]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right hP (sq_nonneg _)
    have h2 : T * c ≤ 1 / 2 := by
      simp only [c]; rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    have h3 : (T * c) ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    linarith
  have hnsq : nsq (pepsState (fun s o i => (c : ℂ) * C s o i) L) ≤ ((1 / 2) ^ N) ^ 2 := by
    unfold nsq
    calc ∑ σ, ‖pepsState (fun s o i => (c : ℂ) * C s o i) L σ‖ ^ 2
        ≤ ∑ _σ : Site n L → P, ((c * K) ^ N) ^ 2 :=
          Finset.sum_le_sum (fun σ _ => pow_le_pow_left₀ (norm_nonneg _) (hpt σ) 2)
      _ = ((Fintype.card P : ℝ) * (c * K) ^ 2) ^ N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]
          push_cast; ring
      _ ≤ (1 / 4) ^ N := pow_le_pow_left₀ (by positivity) hfac N
      _ = ((1 / 2) ^ N) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← hN]
  calc √(nsq (pepsState (fun s o i => (c : ℂ) * C s o i) L)) ≤ √(((1 / 2) ^ N) ^ 2) :=
        Real.sqrt_le_sqrt hnsq
    _ = (1 / 2) ^ N := Real.sqrt_sq (by positivity)

/-- **Theorem 3(a), normalized.** With `B = |s₀⟩` (a normal product tensor) and any `C` with
`C(s₀) = 0`, the normalized states of `𝒜 = B ⊕ cC` and `B` satisfy
`‖Ψ̂_𝒜(L) - Ψ̂_B(L)‖ ≤ 2^{-Lⁿ}` for all `L ≥ 1`. -/
theorem direct_sum_close_normalized {P β₂ : Type*} [Fintype P] [DecidableEq P] [Fintype β₂]
    [DecidableEq β₂] (hn : 0 < n) (s0 : P) (C : P → (Fin n → β₂) → (Fin n → β₂) → ℂ)
    (hC : ∀ o i, C s0 o i = 0) (b₂ : β₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
      nrmz (pepsState (prodTensor (n := n) s0) L) = pepsState (prodTensor (n := n) s0) L ∧
      √(nsq (nrmz (pepsState (dsum (prodTensor (n := n) s0) (fun s o i => (c : ℂ) * C s o i)
          () b₂) L) - nrmz (pepsState (prodTensor (n := n) s0) L))) ≤ (1 / 2) ^ (L ^ n) := by
  obtain ⟨c, hc0, hc⟩ := direct_sum_close hn (prodTensor (n := n) s0) C () b₂
  refine ⟨c, hc0, fun L _ => ?_⟩
  obtain ⟨hdiff, hbound⟩ := hc L
  set ΨB := pepsState (prodTensor (n := n) s0) L
  set R := pepsState (fun s o i => (c : ℂ) * C s o i) L
  have eB : ΨB = fun σ => if σ = (fun _ => s0) then 1 else 0 :=
    funext (pepsState_prodTensor s0 L)
  have hB1 : nsq ΨB = 1 := by rw [eB]; exact nsq_indicator _
  have hnB : nrmz ΨB = ΨB := by
    rw [nrmz, hB1, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
  have hR0 : R (fun _ => s0) = 0 := by
    change pepsState _ L _ = 0
    unfold pepsState
    refine Finset.sum_eq_zero (fun κ _ => ?_)
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hC])
  have hBR : ovl ΨB R = 0 := by rw [eB, ovl_indicator_left, hR0]
  have hA : pepsState (dsum (prodTensor (n := n) s0) (fun s o i => (c : ℂ) * C s o i) () b₂) L
      = ΨB + R := by rw [← hdiff]; abel
  refine ⟨hnB, ?_⟩
  rw [hA, hnB]
  calc √(nsq (nrmz (ΨB + R) - ΨB)) ≤ √(nsq R) := Real.sqrt_le_sqrt
        (normalized_perturb ΨB R hB1 hBR)
    _ = √(nsq (pepsState (dsum (prodTensor (n := n) s0) (fun s o i => (c : ℂ) * C s o i)
          () b₂) L - ΨB)) := by rw [hdiff]
    _ ≤ _ := hbound

end DirectSum

end

end CiracNormalPEPSRigidity
