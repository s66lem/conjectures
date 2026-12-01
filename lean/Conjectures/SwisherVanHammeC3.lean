import Mathlib

/-!
# Swisher's supercongruence (C.3) for van Hamme's series (C)

For `m ≥ 0` let `S m = ∑_{k=0}^{m} (4k+1) ((1/2)_k / k!)^4`. Swisher's conjecture (C.3) asserts
`S((p^r-1)/2) ≡ p S((p^{r-1}-1)/2) (mod p^{4r})` for primes `p ≥ 5`, and the Guo–Wang companion
asserts the same with upper limits `p^r - 1` and `p^{r-1} - 1`. For `p = 3` the congruences hold
modulo `3^{4r-1}` and fail modulo `3^4` at `r = 1`.

This file contains:
* the exact statements (`SwisherC3`, `GuoWangCC`, `ThreeAdicC3`, `ThreeAdicCC`) with `S` defined
  through the rising factorial `ascPochhammer`, and the identification with central binomials;
* the telescoping identity behind the error terms of the block congruences (`telescope_step`,
  `telescope_sum`, `telescope_half`, `telescope_full`);
* the `x`-shifted `q`-WZ pair and its finite summation (`wz_pair`, `wz_telescope`, `wz_sum`);
* the weight identities, the prefactor exponent sum and the unit-product lemma modulo `δ^3`
  (`numH_sum_c`, `numH_sum_e`, `numH_sum_e2`, `prefactor_exponent_sum`, `unit_product_cancel`,
  `H_cancel`);
* the upper-triangular peeling recursion and its `p`-integrality (`peel_spec`, `peel_isPInt`,
  `peelCoeff_isPInt`);
* the specialisation `q → 1` by division by the monic polynomial `∏ Φ_{p^j}^4` over `ℤ_(p)`
  (`bridge`, `of_certificate`, `swisherC3_of_certificate`, `guoWangCC_of_certificate`,
  `threeAdic_of_certificate`);
* the `r = 1` instances for `p ∈ {3, 5, 7}` and the failure modulo `3^4`.

Jackson's `₆φ₅` sum, the root-of-unity sum, the congruences of Pieces A, B, C and of the block
sums modulo `Φ_m(q)^4` (Theorems 1 and 2 of the accompanying paper), and the construction of the
certificate polynomial from them are proved in the paper and are not formalised here.
-/

open Finset Polynomial

namespace SwisherVanHammeC3

/-! ## `p`-integral rationals -/

/-- `x ∈ ℤ_(p)`: the reduced denominator of `x` is prime to `p`. -/
def IsPInt (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den

/-- The subring `ℤ_(p)` of `ℚ`. -/
def pIntSubring (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {x | IsPInt p x}
  mul_mem' := by
    intro a b ha hb h
    have ha' : ¬ p ∣ a.den := ha
    have hb' : ¬ p ∣ b.den := hb
    exact (hp.out.dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd a b))).elim ha' hb'
  one_mem' := by
    show ¬ p ∣ (1 : ℚ).den
    simpa using hp.out.ne_one
  add_mem' := by
    intro a b ha hb h
    have ha' : ¬ p ∣ a.den := ha
    have hb' : ¬ p ∣ b.den := hb
    exact (hp.out.dvd_mul.mp (dvd_trans h (Rat.add_den_dvd a b))).elim ha' hb'
  zero_mem' := by
    show ¬ p ∣ (0 : ℚ).den
    simpa using hp.out.ne_one
  neg_mem' := by
    intro a ha
    have ha' : ¬ p ∣ a.den := ha
    show ¬ p ∣ (-a).den
    simpa using ha'

theorem mem_pIntSubring (p : ℕ) [Fact p.Prime] (x : ℚ) :
    x ∈ pIntSubring p ↔ IsPInt p x := Iff.rfl

theorem isPInt_intCast (p : ℕ) [hp : Fact p.Prime] (n : ℤ) : IsPInt p (n : ℚ) := by
  show ¬ p ∣ (n : ℚ).den
  simpa using hp.out.ne_one

theorem isPInt_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) : IsPInt p (n : ℚ) := by
  simpa using isPInt_intCast p (n : ℤ)

theorem isPInt_div (p : ℕ) (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) : IsPInt p ((a : ℚ) / b) := by
  intro h
  apply hb
  have h1 := Rat.den_dvd a b
  rw [Rat.divInt_eq_div] at h1
  exact dvd_trans (Int.natCast_dvd_natCast.mpr h) h1

theorem not_isPInt_of_mul (p : ℕ) [hp : Fact p.Prime] (x : ℚ) (a b : ℤ) (h : x * b = a)
    (hb : (p : ℤ) ∣ b) (ha : ¬ (p : ℤ) ∣ a) : ¬ IsPInt p x := by
  intro hx
  have hx' : ¬ p ∣ x.den := hx
  have key : (x.num : ℚ) * b = a * x.den := by
    rw [← Rat.mul_den_eq_num x]
    linear_combination (x.den : ℚ) * h
  have key' : x.num * b = a * (x.den : ℤ) := by exact_mod_cast key
  have hdvd : (p : ℤ) ∣ a * (x.den : ℤ) := key' ▸ dvd_mul_of_dvd_right hb _
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).dvd_or_dvd hdvd with h1 | h1
  · exact ha h1
  · exact hx' (Int.natCast_dvd_natCast.mp h1)

/-! ## The truncated sums `S m` -/

/-- `(1/2)_k / k!`, with `(a)_k` the rising factorial. -/
noncomputable def pochHalf (k : ℕ) : ℚ :=
  (ascPochhammer ℚ k).eval (1 / 2) / (k.factorial : ℚ)

/-- `S m = ∑_{k=0}^{m} (4k+1) ((1/2)_k / k!)^4`. -/
noncomputable def S (m : ℕ) : ℚ :=
  ∑ k ∈ range (m + 1), (4 * (k : ℚ) + 1) * pochHalf k ^ 4

/-- Swisher's conjecture (C.3): `S((p^r-1)/2) ≡ p S((p^{r-1}-1)/2) (mod p^{4r})`. -/
def SwisherC3 (p r : ℕ) : Prop :=
  IsPInt p ((S ((p ^ r - 1) / 2) - p * S ((p ^ (r - 1) - 1) / 2)) / (p : ℚ) ^ (4 * r))

/-- The Guo–Wang companion (CC): `S(p^r-1) ≡ p S(p^{r-1}-1) (mod p^{4r})`. -/
def GuoWangCC (p r : ℕ) : Prop :=
  IsPInt p ((S (p ^ r - 1) - p * S (p ^ (r - 1) - 1)) / (p : ℚ) ^ (4 * r))

/-- The `p = 3` form of (C.3), modulo `3^{4r-1}`. -/
def ThreeAdicC3 (r : ℕ) : Prop :=
  IsPInt 3 ((S ((3 ^ r - 1) / 2) - 3 * S ((3 ^ (r - 1) - 1) / 2)) / (3 : ℚ) ^ (4 * r - 1))

/-- The `p = 3` form of (CC), modulo `3^{4r-1}`. -/
def ThreeAdicCC (r : ℕ) : Prop :=
  IsPInt 3 ((S (3 ^ r - 1) - 3 * S (3 ^ (r - 1) - 1)) / (3 : ℚ) ^ (4 * r - 1))

/-- `∏_{j<k} (2j+1)/(2j+2)`. -/
def halfRatio (k : ℕ) : ℚ := ∏ j ∈ range k, ((2 * (j : ℚ) + 1) / (2 * j + 2))

theorem halfRatio_succ (k : ℕ) :
    halfRatio (k + 1) = halfRatio k * ((2 * (k : ℚ) + 1) / (2 * k + 2)) := by
  unfold halfRatio
  rw [prod_range_succ]

theorem pochHalf_eq_halfRatio (k : ℕ) : pochHalf k = halfRatio k := by
  induction k with
  | zero => simp [pochHalf, halfRatio]
  | succ k ih =>
    rw [halfRatio_succ, ← ih]
    unfold pochHalf
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    have hf : (k.factorial : ℚ) ≠ 0 := by positivity
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    have hk2 : 2 * (k : ℚ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem halfRatio_eq_centralBinom (k : ℕ) :
    halfRatio k = (Nat.centralBinom k : ℚ) / 4 ^ k := by
  induction k with
  | zero => simp [halfRatio]
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h' : ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) =
        2 * (2 * k + 1) * Nat.centralBinom k := by exact_mod_cast h
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    have hc : (Nat.centralBinom (k + 1) : ℚ) = 2 * (2 * k + 1) * Nat.centralBinom k / (k + 1) := by
      rw [eq_div_iff hk]
      linear_combination h'
    rw [halfRatio_succ, ih, hc]
    have hk2 : 2 * (k : ℚ) + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem S_eq (m : ℕ) : S m = ∑ k ∈ range (m + 1), (4 * (k : ℚ) + 1) * halfRatio k ^ 4 := by
  unfold S
  simp only [pochHalf_eq_halfRatio]

theorem not_dvd_four_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    ¬ (p : ℤ) ∣ (4 : ℤ) ^ k := by
  intro h
  have h1 : p ∣ 4 ^ k := by exact_mod_cast h
  have h2 : p ∣ 2 ^ (2 * k) := by rwa [pow_mul]
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))

theorem halfRatio_isPInt (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    IsPInt p (halfRatio k) := by
  rw [halfRatio_eq_centralBinom]
  have := isPInt_div p (Nat.centralBinom k : ℤ) ((4 : ℤ) ^ k) (not_dvd_four_pow p hp hp2 k)
  simpa using this

/-- `S m ∈ ℤ_(p)` for every odd prime `p`. -/
theorem S_isPInt (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) : IsPInt p (S m) := by
  have := Fact.mk hp
  rw [S_eq, ← mem_pIntSubring]
  refine Subring.sum_mem _ (fun k _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ ?_ _))
  · have := isPInt_natCast p (4 * k + 1)
    rw [← mem_pIntSubring] at this
    simpa using this
  · exact halfRatio_isPInt p hp hp2 k

/-! ## Instances with `r = 1` -/

theorem swisherC3_five_one : SwisherC3 5 1 := by
  have h : (S ((5 ^ 1 - 1) / 2) - 5 * S ((5 ^ (1 - 1) - 1) / 2)) / (5 : ℚ) ^ (4 * 1) =
      ((-23 : ℤ) : ℚ) / ((4096 : ℤ) : ℚ) := by
    rw [S_eq, S_eq]
    norm_num [halfRatio, prod_range_succ, sum_range_succ]
  unfold SwisherC3
  simp only [Nat.cast_ofNat]
  rw [h]
  exact isPInt_div 5 _ _ (by norm_num)

theorem guoWangCC_five_one : GuoWangCC 5 1 := by
  have h : (S (5 ^ 1 - 1) - 5 * S (5 ^ (1 - 1) - 1)) / (5 : ℚ) ^ (4 * 1) =
      ((-1413263 : ℤ) : ℚ) / ((268435456 : ℤ) : ℚ) := by
    rw [S_eq, S_eq]
    norm_num [halfRatio, prod_range_succ, sum_range_succ]
  unfold GuoWangCC
  simp only [Nat.cast_ofNat]
  rw [h]
  exact isPInt_div 5 _ _ (by norm_num)

theorem swisherC3_seven_one : SwisherC3 7 1 := by
  have h : (S ((7 ^ 1 - 1) / 2) - 7 * S ((7 ^ (1 - 1) - 1) / 2)) / (7 : ℚ) ^ (4 * 1) =
      ((-147 : ℤ) : ℚ) / ((65536 : ℤ) : ℚ) := by
    rw [S_eq, S_eq]
    norm_num [halfRatio, prod_range_succ, sum_range_succ]
  unfold SwisherC3
  simp only [Nat.cast_ofNat]
  rw [h]
  exact isPInt_div 7 _ _ (by norm_num)

theorem threeAdicC3_one : ThreeAdicC3 1 := by
  have h : (S ((3 ^ 1 - 1) / 2) - 3 * S ((3 ^ (1 - 1) - 1) / 2)) / (3 : ℚ) ^ (4 * 1 - 1) =
      ((-1 : ℤ) : ℚ) / ((16 : ℤ) : ℚ) := by
    rw [S_eq, S_eq]
    norm_num [halfRatio, prod_range_succ, sum_range_succ]
  unfold ThreeAdicC3
  rw [h]
  exact isPInt_div 3 _ _ (by norm_num)

/-- At `p = 3`, `r = 1` the congruence fails modulo `3^4`: `S(1) - 3 S(0) = -27/16`. -/
theorem threeAdic_not_mod_three_pow_four :
    ¬ IsPInt 3 ((S 1 - 3 * S 0) / (3 : ℚ) ^ 4) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : (S 1 - 3 * S 0) / (3 : ℚ) ^ 4 * ((48 : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by
    rw [S_eq, S_eq]
    norm_num [halfRatio, prod_range_succ, sum_range_succ]
  exact not_isPInt_of_mul 3 _ (-1) 48 h (by norm_num) (by norm_num)

/-! ## Telescoping of the error terms -/

/-- `t_a = ((1/2)_a / a!)^4`. -/
def t (a : ℕ) : ℚ := halfRatio a ^ 4

theorem halfRatio_step (a : ℕ) :
    (2 * (a : ℚ) + 1) * halfRatio a = (2 * (a : ℚ) + 2) * halfRatio (a + 1) := by
  have h : (2 * (a : ℚ) + 2) ≠ 0 := by positivity
  have key : (2 * (a : ℚ) + 2) * ((2 * a + 1) / (2 * a + 2)) = 2 * a + 1 := by
    field_simp
  rw [halfRatio_succ]
  linear_combination (-halfRatio a) * key

/-- `(4a+1)(8a^2+4a+1) t_a = (2a+2)^4 t_{a+1} - (2a)^4 t_a`. -/
theorem telescope_step (a : ℕ) :
    (4 * (a : ℚ) + 1) * (8 * a ^ 2 + 4 * a + 1) * t a =
      (2 * (a : ℚ) + 2) ^ 4 * t (a + 1) - (2 * (a : ℚ)) ^ 4 * t a := by
  unfold t
  have h := halfRatio_step a
  have h4 : (2 * (a : ℚ) + 2) ^ 4 * halfRatio (a + 1) ^ 4 =
      (2 * (a : ℚ) + 1) ^ 4 * halfRatio a ^ 4 := by
    rw [← mul_pow, ← mul_pow, h]
  rw [h4]
  ring

/-- `∑_{a=0}^{K} (4a+1)(8a^2+4a+1) t_a = (2K+2)^4 t_{K+1}`. -/
theorem telescope_sum (K : ℕ) :
    ∑ a ∈ range (K + 1), (4 * (a : ℚ) + 1) * (8 * a ^ 2 + 4 * a + 1) * t a =
      (2 * (K : ℚ) + 2) ^ 4 * t (K + 1) := by
  induction K with
  | zero => norm_num [t, halfRatio]
  | succ K ih =>
    rw [sum_range_succ, ih, telescope_step]
    push_cast
    ring

/-- The `d = 2` closed form: for `N = 2K+1`, the sum over `0 ≤ a ≤ (N-1)/2` is `N^4 t_{(N-1)/2}`. -/
theorem telescope_half (K : ℕ) :
    ∑ a ∈ range (K + 1), (4 * (a : ℚ) + 1) * (8 * a ^ 2 + 4 * a + 1) * t a =
      (2 * (K : ℚ) + 1) ^ 4 * t K := by
  rw [telescope_sum]
  unfold t
  rw [← mul_pow, ← mul_pow, ← halfRatio_step]

/-- The `d = 1` closed form: the sum over `0 ≤ a ≤ N-1` is `(2N)^4 t_N`. -/
theorem telescope_full (N : ℕ) (hN : 1 ≤ N) :
    ∑ a ∈ range N, (4 * (a : ℚ) + 1) * (8 * a ^ 2 + 4 * a + 1) * t a =
      (2 * (N : ℚ)) ^ 4 * t N := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  rw [telescope_sum]
  push_cast
  ring

/-- The error coefficients of Pieces B and C add up to the telescoping weight. -/
theorem pieceBC_coefficient (a : ℚ) :
    (4 * a + 1) * (2 * a + 1) ^ 2 + 4 * a ^ 2 * (4 * a + 1) =
      (4 * a + 1) * (8 * a ^ 2 + 4 * a + 1) := by
  ring

/-! ## The `x`-shifted `q`-WZ pair -/

section WZ

variable {K : Type*} [Field K]

/-- `(a; r)_k = ∏_{j<k} (1 - a r^j)`. -/
def poch (a r : K) (k : ℕ) : K := ∏ j ∈ range k, (1 - a * r ^ j)

theorem poch_zero (a r : K) : poch a r 0 = 1 := by simp [poch]

theorem poch_succ (a r : K) (k : ℕ) : poch a r (k + 1) = poch a r k * (1 - a * r ^ k) := by
  unfold poch
  rw [prod_range_succ]

theorem poch_ne_zero (a r : K) (k : ℕ) (h : ∀ j : ℕ, 1 - a * r ^ j ≠ 0) : poch a r k ≠ 0 :=
  prod_ne_zero_iff.mpr (fun j _ => h j)

/-- `F_x(n,b)`; `q ((q^2)^b)^2 = q^{4b+1}`. -/
def wzF (x q : K) (n b : ℕ) : K :=
  if b < n then 0 else
    (1 - x ^ 2 * q * ((q ^ 2) ^ b) ^ 2) / (1 - q) *
      (poch (x * q) (q ^ 2) b / poch (x * q ^ 2) (q ^ 2) b) ^ 2 *
      (poch (x ^ 2 * q) (q ^ 2) (b + n) / poch (x ^ 2 * q ^ 2) (q ^ 2) (b + n)) *
      (poch q (q ^ 2) (b - n) / poch (q ^ 2) (q ^ 2) (b - n))

/-- `G_x(n,b)`. -/
def wzG (x q : K) (n b : ℕ) : K :=
  if b ≤ n then 0 else
    -(1 + x * q * (q ^ 2) ^ n) / ((1 - q) * (1 - x * q * (q ^ 2) ^ n)) *
      (1 - x * (q ^ 2) ^ b) ^ 2 *
      (poch (x * q) (q ^ 2) b / poch (x * q ^ 2) (q ^ 2) b) ^ 2 *
      (poch (x ^ 2 * q) (q ^ 2) (b + n) / poch (x ^ 2 * q ^ 2) (q ^ 2) (b + n)) *
      (poch q (q ^ 2) (b - n - 1) / poch (q ^ 2) (q ^ 2) (b - n - 1))

/-- The rational identity behind `wz_pair` for `b = n`: `u = q^{2n}`, `W = q^{4n}`,
`v = q^{2n+2}`, and `A, B, E, Q` the denominators `1 - x q^2 u`, `1 - x^2 q^2 W`, `1 - x q u`,
`1 - q`. -/
theorem wz_core_diag (x q u W v A B E Q : K) (hA : A ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0)
    (hQ : Q ≠ 0) (eA : 1 - x * q ^ 2 * u = A) (eB : 1 - x ^ 2 * q ^ 2 * W = B)
    (eE : 1 - x * q * u = E) (eQ : 1 - q = Q) (hW : W = u ^ 2) (hv : v = u * q ^ 2) :
    0 - (1 - x ^ 2 * q * u ^ 2) / Q =
      -(1 + x * q * u) / (Q * E) * (1 - x * v) ^ 2 * (E / A) ^ 2 *
        ((1 - x ^ 2 * q * W) / B) - 0 := by
  field_simp
  subst eA eB eE eQ
  subst hW hv
  ring

/-- The rational identity behind `wz_pair` for `b = n + 1 + d`: `u = q^{2b}`,
`W = q^{2(b+n)}`, `N = q^{2n}`, `D = q^{2d}`, `v = q^{2b+2}`, and `A, B, C, E` the
denominators `1 - x q^2 u`, `1 - x^2 q^2 W`, `1 - q^2 D`, `1 - x q N`. -/
theorem wz_core_off (x q u W N D v A B C E : K) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hE : E ≠ 0) (eA : 1 - x * q ^ 2 * u = A) (eB : 1 - x ^ 2 * q ^ 2 * W = B)
    (eC : 1 - q ^ 2 * D = C) (eE : 1 - x * q * N = E)
    (hu : u = N * q ^ 2 * D) (hW : W = N ^ 2 * q ^ 2 * D) (hv : v = N * q ^ 4 * D) :
    (1 - x ^ 2 * q * u ^ 2) * ((1 - x ^ 2 * q * W) / B) -
        (1 - x ^ 2 * q * u ^ 2) * ((1 - q * D) / C) =
      -(1 + x * q * N) / E *
        ((1 - x * v) ^ 2 * ((1 - x * q * u) / A) ^ 2 * ((1 - x ^ 2 * q * W) / B) *
          ((1 - q * D) / C) - (1 - x * u) ^ 2) := by
  field_simp
  subst eA eB eC eE
  subst hu hW hv
  ring

/-- Lemma 1: `F_x(n+1,b) - F_x(n,b) = G_x(n,b+1) - G_x(n,b)` whenever no factor
`1 - q^k`, `1 - x q^k`, `1 - x^2 q^k` (`k ≥ 1`) vanishes. -/
theorem wz_pair (x q : K) (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0)
    (hx : ∀ k : ℕ, 1 - x * q ^ (k + 1) ≠ 0) (hx2 : ∀ k : ℕ, 1 - x ^ 2 * q ^ (k + 1) ≠ 0)
    (n b : ℕ) : wzF x q (n + 1) b - wzF x q n b = wzG x q n (b + 1) - wzG x q n b := by
  have h1q : (1 : K) - q ≠ 0 := by simpa using hq 0
  have hB : ∀ k : ℕ, 1 - x * q ^ 2 * (q ^ 2) ^ k ≠ 0 := by
    intro k
    have h := hx (2 * k + 1)
    rwa [show x * q ^ (2 * k + 1 + 1) = x * q ^ 2 * (q ^ 2) ^ k by ring] at h
  have hC : ∀ k : ℕ, 1 - x ^ 2 * q ^ 2 * (q ^ 2) ^ k ≠ 0 := by
    intro k
    have h := hx2 (2 * k + 1)
    rwa [show x ^ 2 * q ^ (2 * k + 1 + 1) = x ^ 2 * q ^ 2 * (q ^ 2) ^ k by ring] at h
  have hD : ∀ k : ℕ, 1 - q ^ 2 * (q ^ 2) ^ k ≠ 0 := by
    intro k
    have h := hq (2 * k + 1)
    rwa [show q ^ (2 * k + 1 + 1) = q ^ 2 * (q ^ 2) ^ k by ring] at h
  have hA : ∀ k : ℕ, 1 - x * q * (q ^ 2) ^ k ≠ 0 := by
    intro k
    have h := hx (2 * k)
    rwa [show x * q ^ (2 * k + 1) = x * q * (q ^ 2) ^ k by ring] at h
  rcases lt_trichotomy b n with h | h | h
  · simp only [wzF, wzG]
    rw [if_pos (show b < n + 1 by omega), if_pos h, if_pos (show b + 1 ≤ n by omega),
      if_pos (show b ≤ n by omega)]
  · subst h
    simp only [wzF, wzG]
    rw [if_pos (show b < b + 1 by omega), if_neg (show ¬ b < b by omega),
      if_neg (show ¬ b + 1 ≤ b by omega), if_pos (show b ≤ b by omega),
      show b + 1 + b = (b + b) + 1 by omega, show b + 1 - b - 1 = 0 by omega, Nat.sub_self,
      poch_succ (x ^ 2 * q) (q ^ 2) (b + b), poch_succ (x ^ 2 * q ^ 2) (q ^ 2) (b + b),
      poch_succ (x * q) (q ^ 2) b, poch_succ (x * q ^ 2) (q ^ 2) b, poch_zero, poch_zero]
    have hW : (q ^ 2) ^ (b + b) = ((q ^ 2) ^ b) ^ 2 := by ring
    have hv : (q ^ 2) ^ (b + 1) = (q ^ 2) ^ b * q ^ 2 := by ring
    have nA := hB b
    have nB := hC (b + b)
    have nE := hA b
    generalize poch (x * q) (q ^ 2) b = P1
    generalize poch (x * q ^ 2) (q ^ 2) b = P2
    generalize poch (x ^ 2 * q) (q ^ 2) (b + b) = P3
    generalize poch (x ^ 2 * q ^ 2) (q ^ 2) (b + b) = P4
    generalize (q ^ 2) ^ (b + 1) = v at hv ⊢
    generalize (q ^ 2) ^ (b + b) = W at hW nB ⊢
    generalize (q ^ 2) ^ b = u at hW hv nA nE ⊢
    generalize eA : 1 - x * q ^ 2 * u = A at nA ⊢
    generalize eB : 1 - x ^ 2 * q ^ 2 * W = B at nB ⊢
    generalize eE : 1 - x * q * u = E at nE ⊢
    generalize eQ : 1 - q = Q at h1q ⊢
    have core := wz_core_diag x q u W v A B E Q nA nB nE h1q eA eB eE eQ hW hv
    linear_combination ((P1 / P2) ^ 2 * (P3 / P4)) * core
  · obtain ⟨d, rfl⟩ : ∃ d, b = n + 1 + d := ⟨b - n - 1, by omega⟩
    simp only [wzF, wzG]
    rw [if_neg (show ¬ n + 1 + d < n + 1 by omega), if_neg (show ¬ n + 1 + d < n by omega),
      if_neg (show ¬ n + 1 + d + 1 ≤ n by omega), if_neg (show ¬ n + 1 + d ≤ n by omega),
      show n + 1 + d + 1 - n - 1 = d + 1 by omega, show n + 1 + d - n - 1 = d by omega,
      show n + 1 + d - (n + 1) = d by omega, show n + 1 + d - n = d + 1 by omega,
      show n + 1 + d + (n + 1) = (n + 1 + d + n) + 1 by omega,
      show n + 1 + d + 1 + n = (n + 1 + d + n) + 1 by omega,
      poch_succ (x ^ 2 * q) (q ^ 2) (n + 1 + d + n),
      poch_succ (x ^ 2 * q ^ 2) (q ^ 2) (n + 1 + d + n),
      poch_succ (x * q) (q ^ 2) (n + 1 + d), poch_succ (x * q ^ 2) (q ^ 2) (n + 1 + d),
      poch_succ q (q ^ 2) d, poch_succ (q ^ 2) (q ^ 2) d]
    have hu : (q ^ 2) ^ (n + 1 + d) = (q ^ 2) ^ n * q ^ 2 * (q ^ 2) ^ d := by ring
    have hW : (q ^ 2) ^ (n + 1 + d + n) = ((q ^ 2) ^ n) ^ 2 * q ^ 2 * (q ^ 2) ^ d := by ring
    have hv : (q ^ 2) ^ (n + 1 + d + 1) = (q ^ 2) ^ n * q ^ 4 * (q ^ 2) ^ d := by ring
    have nA := hB (n + 1 + d)
    have nB := hC (n + 1 + d + n)
    have nC := hD d
    have nE := hA n
    generalize poch (x * q) (q ^ 2) (n + 1 + d) = P1
    generalize poch (x * q ^ 2) (q ^ 2) (n + 1 + d) = P2
    generalize poch (x ^ 2 * q) (q ^ 2) (n + 1 + d + n) = P3
    generalize poch (x ^ 2 * q ^ 2) (q ^ 2) (n + 1 + d + n) = P4
    generalize poch q (q ^ 2) d = P5
    generalize poch (q ^ 2) (q ^ 2) d = P6
    generalize (q ^ 2) ^ (n + 1 + d + 1) = v at hv ⊢
    generalize (q ^ 2) ^ (n + 1 + d + n) = W at hW nB ⊢
    generalize (q ^ 2) ^ (n + 1 + d) = u at hu nA ⊢
    generalize (q ^ 2) ^ n = N at hu hW hv nE ⊢
    generalize (q ^ 2) ^ d = D at hu hW hv nC ⊢
    generalize eA : 1 - x * q ^ 2 * u = A at nA ⊢
    generalize eB : 1 - x ^ 2 * q ^ 2 * W = B at nB ⊢
    generalize eC : 1 - q ^ 2 * D = C at nC ⊢
    generalize eE : 1 - x * q * N = E at nE ⊢
    generalize eQ : 1 - q = Q at h1q ⊢
    have core := wz_core_off x q u W N D v A B C E nA nB nC nE eA eB eC eE hu hW hv
    linear_combination ((P1 / P2) ^ 2 * (P3 / P4) * (P5 / P6) / Q) * core

/-- Summation of a WZ pair over the triangle `0 ≤ n < M`, `0 ≤ b ≤ M`. -/
theorem wz_telescope {G : Type*} [AddCommGroup G] (F H : ℕ → ℕ → G)
    (hwz : ∀ n b, F (n + 1) b - F n b = H n (b + 1) - H n b) (M : ℕ) :
    ∑ b ∈ range (M + 1), F M b - ∑ b ∈ range (M + 1), F 0 b =
      ∑ n ∈ range M, H n (M + 1) - ∑ n ∈ range M, H n 0 := by
  have h1 : ∀ n, ∑ b ∈ range (M + 1), (F (n + 1) b - F n b) = H n (M + 1) - H n 0 := by
    intro n
    simp_rw [hwz n]
    exact sum_range_sub (fun b => H n b) (M + 1)
  have key := sum_range_sub (fun n => ∑ b ∈ range (M + 1), F n b) M
  rw [← key, ← sum_sub_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  rw [← sum_sub_distrib]
  exact h1 n

/-- Equation (2): `𝒦₀(x;q) = ∑_{b ≤ M} F_x(0,b) = F_x(M,M) - ∑_{n<M} G_x(n,M+1)`. -/
theorem wz_sum (x q : K) (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0)
    (hx : ∀ k : ℕ, 1 - x * q ^ (k + 1) ≠ 0) (hx2 : ∀ k : ℕ, 1 - x ^ 2 * q ^ (k + 1) ≠ 0)
    (M : ℕ) :
    ∑ b ∈ range (M + 1), wzF x q 0 b = wzF x q M M - ∑ n ∈ range M, wzG x q n (M + 1) := by
  have tel := wz_telescope (wzF x q) (wzG x q) (wz_pair x q hq hx hx2) M
  have hF : ∑ b ∈ range (M + 1), wzF x q M b = wzF x q M M := by
    rw [sum_range_succ, sum_eq_zero (fun b hb => by
      simp only [wzF]
      rw [if_pos (mem_range.mp hb)]), zero_add]
  have hG : ∑ n ∈ range M, wzG x q n 0 = 0 :=
    sum_eq_zero (fun n _ => by
      simp only [wzG]
      rw [if_pos (Nat.zero_le n)])
  rw [hF, hG] at tel
  linear_combination -tel

end WZ

/-! ## Piece A: weights, prefactor, and the unit-product lemma modulo `δ^3` -/

/-- `tri e = e(e-1)/2`. -/
def tri (e : ℤ) : ℤ := e * (e - 1) / 2

theorem two_mul_tri (e : ℤ) : 2 * tri e = e * (e - 1) := by
  unfold tri
  have h : (2 : ℤ) ∣ e * (e - 1) := by
    rcases Int.emod_two_eq_zero_or_one e with h | h
    · exact Dvd.dvd.mul_right (by omega) _
    · exact Dvd.dvd.mul_left (by omega) _
  exact Int.mul_ediv_cancel' h

theorem tri_succ (e : ℤ) : tri (e + 1) = tri e + e := by
  have h1 := two_mul_tri (e + 1)
  have h2 := two_mul_tri e
  have h1' : 2 * tri (e + 1) = e ^ 2 + e := by rw [h1]; ring
  have h2' : 2 * tri e = e ^ 2 - e := by rw [h2]; ring
  linarith

theorem tri_pred (e : ℤ) : tri (e - 1) = tri e - (e - 1) := by
  have h := tri_succ (e - 1)
  rw [sub_add_cancel] at h
  linarith

section UnitProduct

variable {R : Type*} [CommRing R]

theorem step_mul (δ β : R) (hδ : δ ^ 3 = 0) (e : ℤ) :
    (1 + (e : R) * β * δ + (tri e : R) * β ^ 2 * δ ^ 2) * (1 + β * δ) =
      1 + ((e + 1 : ℤ) : R) * β * δ + (tri (e + 1) : R) * β ^ 2 * δ ^ 2 := by
  rw [tri_succ]
  push_cast
  linear_combination (tri e : R) * β ^ 3 * hδ

theorem step_inv (δ β : R) (hδ : δ ^ 3 = 0) (e : ℤ) :
    (1 + (e : R) * β * δ + (tri e : R) * β ^ 2 * δ ^ 2) * (1 - β * δ + β ^ 2 * δ ^ 2) =
      1 + ((e - 1 : ℤ) : R) * β * δ + (tri (e - 1) : R) * β ^ 2 * δ ^ 2 := by
  rw [tri_pred]
  push_cast
  linear_combination ((tri e : R) * β ^ 4 * δ - (tri e : R) * β ^ 3 + (e : R) * β ^ 3) * hδ

/-- If `δ^3 = 0` and `U = 1 + βδ`, then `U^e = 1 + eβδ + (e(e-1)/2)β²δ²` for all `e ∈ ℤ`. -/
theorem unit_zpow_val (δ β : R) (hδ : δ ^ 3 = 0) (U : Rˣ) (hU : (U : R) = 1 + β * δ) (e : ℤ) :
    ((U ^ e : Rˣ) : R) = 1 + (e : R) * β * δ + (tri e : R) * β ^ 2 * δ ^ 2 := by
  have hinv : ((U⁻¹ : Rˣ) : R) = 1 - β * δ + β ^ 2 * δ ^ 2 := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hU]
    linear_combination β ^ 3 * hδ
  refine Int.induction_on e ?_ ?_ ?_
  · simp [tri]
  · intro i ih
    rw [zpow_add_one, Units.val_mul, ih, hU]
    exact step_mul δ β hδ _
  · intro i ih
    rw [zpow_sub_one, Units.val_mul, ih, hinv]
    exact step_inv δ β hδ _

theorem isUnit_one_add (δ β : R) (hδ : δ ^ 3 = 0) : IsUnit (1 + β * δ) :=
  IsUnit.of_mul_eq_one (1 - β * δ + β ^ 2 * δ ^ 2) (by linear_combination β ^ 3 * hδ)

/-- The factor `1 - y^e u` as a product of three units. -/
theorem factor_eq (δ u α : R) (hδ : δ ^ 3 = 0) (hα : (1 - u) * α = u) (y V X Y : Rˣ)
    (hy : (y : R) = 1 + 1 * δ) (hV : (V : R) = 1 - u) (hX : (X : R) = 1 + (-α) * δ)
    (hY : (Y : R) = 1 + ((-α - α ^ 2) * δ) * δ) (e : ℤ) :
    1 - ((y ^ e : Rˣ) : R) * u = ((V * X ^ e * Y ^ tri e : Rˣ) : R) := by
  rw [Units.val_mul, Units.val_mul, hV, unit_zpow_val δ 1 hδ y hy e,
    unit_zpow_val δ (-α) hδ X hX e, unit_zpow_val δ ((-α - α ^ 2) * δ) hδ Y hY (tri e)]
  linear_combination ((e : R) * δ + (tri e : R) * δ ^ 2) * hα +
    (α ^ 2 * (α + 1) * (u - 1) * (-(tri e : R) ^ 2 * α * δ +
      (tri e : R) * (tri (tri e) : R) * α ^ 3 * δ ^ 3 +
      (tri e : R) * (tri (tri e) : R) * α ^ 2 * δ ^ 3 + (tri e : R) * (e : R) -
      (tri (tri e) : R) * α ^ 2 * δ ^ 2 * (e : R) - (tri (tri e) : R) * α * δ ^ 2 * (e : R) +
      (tri (tri e) : R) * α * δ + (tri (tri e) : R) * δ)) * hδ

/-- `∏ (1 - y^{e} u)^{c}` over a list of weights `(c, e)`. -/
def facProd (y : Rˣ) (u : R) (L : List (ℕ × ℤ)) : R :=
  (L.map fun w => (1 - ((y ^ w.2 : Rˣ) : R) * u) ^ w.1).prod

/-- `∑ c`. -/
def sc (L : List (ℕ × ℤ)) : ℤ := (L.map fun w => (w.1 : ℤ)).sum
/-- `∑ c e`. -/
def se (L : List (ℕ × ℤ)) : ℤ := (L.map fun w => (w.1 : ℤ) * w.2).sum
/-- `∑ c e^2`. -/
def se2 (L : List (ℕ × ℤ)) : ℤ := (L.map fun w => (w.1 : ℤ) * w.2 ^ 2).sum
/-- `∑ c e(e-1)/2`. -/
def stri (L : List (ℕ × ℤ)) : ℤ := (L.map fun w => (w.1 : ℤ) * tri w.2).sum

theorem two_mul_stri (L : List (ℕ × ℤ)) : 2 * stri L = se2 L - se L := by
  induction L with
  | nil => simp [stri, se2, se]
  | cons w L ih =>
    simp only [stri, se2, se, List.map_cons, List.sum_cons] at ih ⊢
    have h := two_mul_tri w.2
    linear_combination (w.1 : ℤ) * h + ih

theorem facProd_eq (y V X Y : Rˣ) (u : R)
    (hfac : ∀ e : ℤ, 1 - ((y ^ e : Rˣ) : R) * u = ((V * X ^ e * Y ^ tri e : Rˣ) : R))
    (L : List (ℕ × ℤ)) :
    facProd y u L = ((V ^ sc L * X ^ se L * Y ^ stri L : Rˣ) : R) := by
  induction L with
  | nil => simp [facProd, sc, se, stri]
  | cons w L ih =>
    have ih' : (L.map fun w => (1 - ((y ^ w.2 : Rˣ) : R) * u) ^ w.1).prod =
        ((V ^ sc L * X ^ se L * Y ^ stri L : Rˣ) : R) := ih
    simp only [facProd, sc, se, stri, List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih', hfac w.2, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    have hc : ((V * X ^ w.2 * Y ^ tri w.2) ^ w.1 : Rˣ) =
        V ^ (w.1 : ℤ) * X ^ ((w.1 : ℤ) * w.2) * Y ^ ((w.1 : ℤ) * tri w.2) := by
      rw [← zpow_natCast, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm w.2,
        mul_comm (tri w.2)]
    rw [hc, zpow_add, zpow_add, zpow_add]
    simp only [sc, se, stri]
    ac_rfl

/-- Equation (7): if `δ^3 = 0`, `y = 1 + δ` and `1 - u` is a unit, then
`∏ (1 - y^{e} u)^{c}` depends only on `∑ c`, `∑ c e`, `∑ c e^2`. -/
theorem unit_product_cancel (δ u : R) (hδ : δ ^ 3 = 0) (hu : IsUnit (1 - u)) (y : Rˣ)
    (hy : (y : R) = 1 + δ) (L1 L2 : List (ℕ × ℤ)) (h0 : sc L1 = sc L2) (h1 : se L1 = se L2)
    (h2 : se2 L1 = se2 L2) : facProd y u L1 = facProd y u L2 := by
  obtain ⟨V, hV⟩ := hu
  set α : R := u * ((V⁻¹ : Rˣ) : R) with hαdef
  have hα : (1 - u) * α = u := by
    rw [hαdef, ← hV, mul_comm u, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨X, hX⟩ := isUnit_one_add δ (-α) hδ
  obtain ⟨Y, hY⟩ := isUnit_one_add δ ((-α - α ^ 2) * δ) hδ
  have hy' : (y : R) = 1 + 1 * δ := by rw [hy, one_mul]
  have hfac := factor_eq δ u α hδ hα y V X Y hy' hV hX hY
  have h3 : stri L1 = stri L2 := by
    have a1 := two_mul_stri L1
    have a2 := two_mul_stri L2
    omega
  rw [facProd_eq y V X Y u hfac, facProd_eq y V X Y u hfac, h0, h1, h3]

end UnitProduct

/-- Numerator blocks `(1 - y^{2i}u)^4 (1 - y^{-(2i+2)}u)^4`, `i < a`. -/
def numBlk : ℕ → List (ℕ × ℤ)
  | 0 => []
  | i + 1 => numBlk i ++ [(4, 2 * (i : ℤ)), (4, -(2 * (i : ℤ) + 2))]

/-- Denominator blocks `(1 - y^{2i+1}u)^4 (1 - y^{-(2i+1)}u)^4`, `i < a`. -/
def denBlk : ℕ → List (ℕ × ℤ)
  | 0 => []
  | i + 1 => denBlk i ++ [(4, 2 * (i : ℤ) + 1), (4, -(2 * (i : ℤ) + 1))]

/-- Numerator weights of `H_{a,t}`. -/
def numH (a : ℕ) : List (ℕ × ℤ) :=
  numBlk a ++ [(2, 2 * (a : ℤ)), (1, 4 * (a : ℤ)), (1, -(4 * (a : ℤ) + 2))]

/-- Denominator weights of `H_{a,t}`. -/
def denH (a : ℕ) : List (ℕ × ℤ) :=
  denBlk a ++ [(2, -(2 * (a : ℤ) + 1)), (1, 4 * (a : ℤ) + 1), (1, -(4 * (a : ℤ) + 1))]

theorem blk_sums (a : ℕ) :
    sc (numBlk a) = sc (denBlk a) ∧ se (numBlk a) = se (denBlk a) - 8 * a ∧
      se2 (numBlk a) = se2 (denBlk a) + 8 * a := by
  induction a with
  | zero => simp [numBlk, denBlk, sc, se, se2]
  | succ a ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    simp only [numBlk, denBlk, sc, se, se2, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil] at i0 i1 i2 ⊢
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · linear_combination i0
    · linear_combination i1
    · linear_combination i2

theorem numH_sum_c (a : ℕ) : sc (numH a) = sc (denH a) := by
  obtain ⟨i0, -, -⟩ := blk_sums a
  simp only [numH, denH, sc, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at i0 ⊢
  linear_combination i0

theorem numH_sum_e (a : ℕ) : se (numH a) = se (denH a) := by
  obtain ⟨-, i1, -⟩ := blk_sums a
  simp only [numH, denH, se, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at i1 ⊢
  push_cast
  linear_combination i1

theorem numH_sum_e2 (a : ℕ) : se2 (numH a) = se2 (denH a) := by
  obtain ⟨-, -, i2⟩ := blk_sums a
  simp only [numH, denH, se2, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at i2 ⊢
  push_cast
  linear_combination i2

/-- Lemma 3, cancellation step: `H_{a,t}(q^m) ≡ 1 (mod δ^3)`, stated in any ring with
`δ^3 = 0` as equality of the numerator and denominator products of `H_{a,t}`. -/
theorem H_cancel {R : Type*} [CommRing R] (δ u : R) (hδ : δ ^ 3 = 0) (hu : IsUnit (1 - u))
    (y : Rˣ) (hy : (y : R) = 1 + δ) (a : ℕ) :
    facProd y u (numH a) = facProd y u (denH a) :=
  unit_product_cancel δ u hδ hu y hy _ _ (numH_sum_c a) (numH_sum_e a) (numH_sum_e2 a)

/-- The prefactor exponent: `∑_{j<M} (2(2j+1) - (2M+1)) = -M = (1-m)/2`. -/
theorem prefactor_exponent_sum (M : ℕ) :
    ∑ j ∈ range M, (2 * (2 * (j : ℤ) + 1) - (2 * M + 1)) = -(M : ℤ) := by
  have h : ∀ n : ℕ, ∑ j ∈ range n, (2 * (2 * (j : ℤ) + 1)) = 2 * (n : ℤ) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  rw [sum_sub_distrib, h, sum_const, card_range, nsmul_eq_mul]
  ring

/-- The partial-fraction identity of Lemma 4. -/
theorem lemma4_partial_fraction {F : Type*} [Field F] [CharZero F] (u : F) (h1 : 1 - u ≠ 0)
    (h2 : 1 + u ≠ 0) :
    u * (1 + u ^ 2) / (1 - u ^ 2) ^ 2 = (u / (1 - u) ^ 2 + u / (1 + u) ^ 2) / 2 := by
  have h3 : 1 - u ^ 2 ≠ 0 := by
    rw [show (1 : F) - u ^ 2 = (1 - u) * (1 + u) by ring]
    exact mul_ne_zero h1 h2
  field_simp
  ring

/-! ## Upper-triangular peeling -/

/-- Backward solution of the triangular system: with `s = r - j`,
`c'(s) = A(s) - ∑_{t<s} c'(t) / p^{s-t}`. -/
def peel (A : ℕ → ℚ) (p : ℚ) (s : ℕ) : ℚ :=
  A s - ∑ t : Fin s, peel A p t / p ^ (s - (t : ℕ))
termination_by s
decreasing_by exact t.isLt

/-- The recursion (15) solves the system `α_j / p^{4(r-j)} = c_j + ∑_{k>j} c_k / p^{k-j}`. -/
theorem peel_spec (A : ℕ → ℚ) (p : ℚ) (s : ℕ) :
    A s = peel A p s + ∑ t : Fin s, peel A p t / p ^ (s - (t : ℕ)) := by
  rw [peel]
  ring

/-- Backward induction (16): exact `p`-adic bookkeeping, exponent `e + s`. -/
theorem peel_isPInt (p : ℕ) [Fact p.Prime] (A : ℕ → ℚ) (r : ℕ) (e : ℤ)
    (hA : ∀ s < r, IsPInt p (A s * (p : ℚ) ^ (e + s))) :
    ∀ s < r, IsPInt p (peel A p s * (p : ℚ) ^ (e + s)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rw [peel, sub_mul, sum_mul, ← mem_pIntSubring]
    refine Subring.sub_mem _ (hA s hs) (Subring.sum_mem _ (fun t _ => ?_))
    have ht : (t : ℕ) < s := t.isLt
    have hpow : (p : ℚ) ^ (e + s) = (p : ℚ) ^ (e + (t : ℕ)) * (p : ℚ) ^ (s - (t : ℕ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hp0]
      congr 1
      push_cast [Nat.cast_sub ht.le]
      ring
    have hP : (p : ℚ) ^ (s - (t : ℕ)) ≠ 0 := pow_ne_zero _ hp0
    rw [hpow, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hP]
    exact ih t ht (by omega)

/-- `δ_{p,3}`. -/
def deltaP (p : ℕ) : ℕ := if p = 3 then 1 else 0

/-- `τ_{s,d} / p^{4s}`. -/
def tauNorm (p d s : ℕ) : ℚ :=
  if d = 2 then halfRatio ((p ^ s - 1) / 2) ^ 4 else 16 * halfRatio (p ^ s) ^ 4

/-- `α_{r-s} / p^{4s}`, `α_j = (p^{2j} - p^{2j-2})/24 · τ_{r-j,d}`. -/
def peelData (p r d s : ℕ) : ℚ :=
  ((p : ℚ) ^ (2 * (r - s)) - (p : ℚ) ^ (2 * (r - s) - 2)) / 24 * tauNorm p d s

/-- `c_{r-s}`. -/
def peelCoeff (p r d : ℕ) : ℕ → ℚ := peel (peelData p r d) p

theorem twentyfour_dvd (p : ℕ) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) : 24 ∣ p ^ 2 - 1 := by
  have hp : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  have key : p ^ 2 % 24 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, p % 24 = k := ⟨_, rfl⟩
    have hk24 : k < 24 := hk ▸ Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod, hk]
    interval_cases k <;> omega
  omega

theorem coeff24_isPInt (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    IsPInt p (((p : ℚ) ^ 2 - 1) * (p : ℚ) ^ deltaP p / 24) := by
  have := Fact.mk hp
  by_cases h3 : p = 3
  · subst h3
    have h : (((3 : ℕ) : ℚ) ^ 2 - 1) * ((3 : ℕ) : ℚ) ^ deltaP 3 / 24 = ((1 : ℕ) : ℚ) := by
      norm_num [deltaP]
    rw [h]
    exact isPInt_natCast 3 1
  · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hmod3 : p % 3 ≠ 0 := by
      intro h
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have h24 := twentyfour_dvd p hodd hmod3
    have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    have h : ((p : ℚ) ^ 2 - 1) * (p : ℚ) ^ deltaP p / 24 = (((p ^ 2 - 1) / 24 : ℕ) : ℚ) := by
      rw [Nat.cast_div h24 (by norm_num), Nat.cast_sub hp1]
      simp [deltaP, h3]
    rw [h]
    exact isPInt_natCast p _

theorem tauNorm_isPInt (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (d s : ℕ) :
    IsPInt p (tauNorm p d s) := by
  have := Fact.mk hp
  unfold tauNorm
  split_ifs
  · rw [← mem_pIntSubring]
    exact Subring.pow_mem _ (halfRatio_isPInt p hp hp2 _) _
  · rw [← mem_pIntSubring]
    refine Subring.mul_mem _ ?_ (Subring.pow_mem _ (halfRatio_isPInt p hp hp2 _) _)
    simp

/-- `v_p(c_j) ≥ (j-1) - δ_{p,3}` for every `j = r - s`, `1 ≤ j ≤ r`, written as
`c_{r-s} · p^{δ_{p,3} - (r-1-s)} ∈ ℤ_(p)`. -/
theorem peelCoeff_isPInt (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (r d : ℕ) :
    ∀ s < r, IsPInt p (peelCoeff p r d s *
      (p : ℚ) ^ (((deltaP p : ℤ) - r + 1) + s)) := by
  have := Fact.mk hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply peel_isPInt
  intro s hs
  obtain ⟨m, hm⟩ : ∃ m, r - s = m + 1 := ⟨r - s - 1, by omega⟩
  have hexp : ((deltaP p : ℤ) - r + 1) + s = (deltaP p : ℤ) - m := by omega
  have hval : peelData p r d s * (p : ℚ) ^ (((deltaP p : ℤ) - r + 1) + s) =
      (p : ℚ) ^ m * ((((p : ℚ) ^ 2 - 1) * (p : ℚ) ^ deltaP p / 24) * tauNorm p d s) := by
    rw [hexp, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
    unfold peelData
    rw [hm, show 2 * (m + 1) - 2 = 2 * m by omega]
    have hm0 : (p : ℚ) ^ m ≠ 0 := pow_ne_zero _ hp0
    field_simp
    ring
  rw [hval, ← mem_pIntSubring]
  refine Subring.mul_mem _ (Subring.pow_mem _ ?_ _) (Subring.mul_mem _ ?_ ?_)
  · exact isPInt_natCast p p
  · exact coeff24_isPInt p hp hp2
  · exact tauNorm_isPInt p hp hp2 d s

/-! ## Specialisation `q → 1` through monic division over `ℤ_(p)` -/

/-- If `F ∈ ℤ_(p)[q]` is divisible in `ℚ[q]` by `Φ_{p^j}(q)^4` for `j = 1, …, r`, then
`F(1) ∈ p^{4r} ℤ_(p)`. -/
theorem bridge (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (F : ℚ[X])
    (hF : ∀ n, IsPInt p (F.coeff n))
    (hdiv : ∀ j ∈ Icc 1 r, (cyclotomic (p ^ j) ℚ) ^ 4 ∣ F) :
    IsPInt p (F.eval 1 / (p : ℚ) ^ (4 * r)) := by
  set Sp := pIntSubring p
  have hlift : F ∈ Polynomial.lifts (Sp.subtype : Sp →+* ℚ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨F.coeff n, hF n⟩, rfl⟩
  obtain ⟨F', hF'⟩ := (Polynomial.mem_lifts F).mp hlift
  set P' : Sp[X] := ∏ j ∈ Icc 1 r, cyclotomic (p ^ j) Sp ^ 4 with hP'def
  have hP'm : P'.Monic :=
    monic_prod_of_monic _ _ (fun j _ => (cyclotomic.monic _ Sp).pow 4)
  have hmap : P'.map Sp.subtype = ∏ j ∈ Icc 1 r, cyclotomic (p ^ j) ℚ ^ 4 := by
    rw [hP'def, Polynomial.map_prod]
    refine prod_congr rfl (fun j _ => ?_)
    rw [Polynomial.map_pow, map_cyclotomic]
  have hcop : (↑(Icc 1 r) : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun j => cyclotomic (p ^ j) ℚ ^ 4) := by
    intro i _ j _ hij
    exact (cyclotomic.isCoprime_rat
      (fun h => hij (Nat.pow_right_injective hp.out.two_le h))).pow
  have hdvd : (∏ j ∈ Icc 1 r, cyclotomic (p ^ j) ℚ ^ 4) ∣ F :=
    prod_dvd_of_coprime hcop hdiv
  have hdvd' : P' ∣ F' := by
    rw [← Polynomial.map_dvd_map Sp.subtype Subtype.val_injective hP'm, hmap, hF']
    exact hdvd
  obtain ⟨Q, hQ⟩ := hdvd'
  have heval : F.eval 1 = ((P'.eval 1 : Sp) : ℚ) * ((Q.eval 1 : Sp) : ℚ) := by
    rw [← hF', Polynomial.eval_one_map, hQ, Polynomial.eval_mul]
    rfl
  have hP1 : ((P'.eval 1 : Sp) : ℚ) = (p : ℚ) ^ (4 * r) := by
    rw [hP'def, Polynomial.eval_prod]
    have hc : ∀ j ∈ Icc 1 r, (cyclotomic (p ^ j) Sp ^ 4).eval 1 = (p : Sp) ^ 4 := by
      intro j hj
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by have := (mem_Icc.mp hj).1; omega⟩
      rw [Polynomial.eval_pow, eval_one_cyclotomic_prime_pow]
    rw [prod_congr rfl hc, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul]
    simp
  have hp0 : (p : ℚ) ^ (4 * r) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [heval, hP1, mul_div_cancel_left₀ _ hp0]
  exact (Q.eval 1).2

/-- A certificate for the `q → 1` step: a polynomial `F ∈ ℤ_(p)[q]` divisible by every
`Φ_{p^j}^4`, `j ≤ r`, with `F(1) = p^δ u x` for a `p`-adic unit `u`. In the paper
`F = p^δ M_r (D_{r,d} - R_{r,d})`. -/
def Certificate (p r δ : ℕ) (x : ℚ) : Prop :=
  ∃ F : ℚ[X], (∀ n, IsPInt p (F.coeff n)) ∧ (∀ j ∈ Icc 1 r, (cyclotomic (p ^ j) ℚ) ^ 4 ∣ F) ∧
    ∃ u : ℚ, u ≠ 0 ∧ IsPInt p u⁻¹ ∧ F.eval 1 = (p : ℚ) ^ δ * u * x

theorem of_certificate (p r δ : ℕ) (hp : p.Prime) (hδ : δ ≤ 4 * r) (x : ℚ)
    (h : Certificate p r δ x) : IsPInt p (x / (p : ℚ) ^ (4 * r - δ)) := by
  have := Fact.mk hp
  obtain ⟨F, hF, hdiv, u, hu0, hu, hev⟩ := h
  have hb := bridge p r F hF hdiv
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx : x / (p : ℚ) ^ (4 * r - δ) = F.eval 1 / (p : ℚ) ^ (4 * r) * u⁻¹ := by
    rw [hev]
    have h4 : (p : ℚ) ^ (4 * r) = (p : ℚ) ^ δ * (p : ℚ) ^ (4 * r - δ) := by
      rw [← pow_add, Nat.add_sub_cancel' hδ]
    rw [h4]
    have hpd : (p : ℚ) ^ δ ≠ 0 := pow_ne_zero _ hp0
    have hpe : (p : ℚ) ^ (4 * r - δ) ≠ 0 := pow_ne_zero _ hp0
    field_simp
  rw [hx, ← mem_pIntSubring]
  exact Subring.mul_mem _ hb hu

/-- Theorem 2 ⇒ Theorem 3: a certificate with `δ = 0` gives (C.3). -/
theorem swisherC3_of_certificate (p r : ℕ) (hp : p.Prime)
    (h : Certificate p r 0 (S ((p ^ r - 1) / 2) - p * S ((p ^ (r - 1) - 1) / 2))) :
    SwisherC3 p r := by
  have := of_certificate p r 0 hp (Nat.zero_le _) _ h
  simpa [SwisherC3] using this

/-- Theorem 2 ⇒ Theorem 4: a certificate with `δ = 0` gives (CC). -/
theorem guoWangCC_of_certificate (p r : ℕ) (hp : p.Prime)
    (h : Certificate p r 0 (S (p ^ r - 1) - p * S (p ^ (r - 1) - 1))) :
    GuoWangCC p r := by
  have := of_certificate p r 0 hp (Nat.zero_le _) _ h
  simpa [GuoWangCC] using this

/-- Theorem 2 ⇒ Theorem 5: certificates with `δ = 1` at `p = 3` give both `p = 3` forms. -/
theorem threeAdic_of_certificate (r : ℕ) (hr : 1 ≤ r)
    (h2 : Certificate 3 r 1 (S ((3 ^ r - 1) / 2) - 3 * S ((3 ^ (r - 1) - 1) / 2)))
    (h1 : Certificate 3 r 1 (S (3 ^ r - 1) - 3 * S (3 ^ (r - 1) - 1))) :
    ThreeAdicC3 r ∧ ThreeAdicCC r := by
  refine ⟨?_, ?_⟩
  · have := of_certificate 3 r 1 Nat.prime_three (by omega) _ h2
    simpa [ThreeAdicC3] using this
  · have := of_certificate 3 r 1 Nat.prime_three (by omega) _ h1
    simpa [ThreeAdicCC] using this

end SwisherVanHammeC3
