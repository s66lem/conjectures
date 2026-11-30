import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic

/-!
# Complete Classification of Dedekind ψ-Quadratic Triples (Dimitrov, `NNTDM` 32(1), 2026, Question 1)

This file resolves Question 1 of Stoyan Dimitrov, *On ψ-quadratic k-tuples and their
generalizations*, Notes on Number Theory and Discrete Mathematics **32**(1) (2026), 162–172
(DOI `10.7546/nntdm.2026.32.1.162-172`):

> Positive integers `a, b, c` with `a ≤ b` form a *ψ-quadratic triple* if
> `ψ(a)² = ψ(b)² = a² + b² + c²`, where `ψ` is the Dedekind psi function
> `ψ(n) = n ∏_{p ∣ n} (1 + 1/p)`.
>
> **Question 1.** Are there any ψ-quadratic triples other than those of the form
> `(2^k, 2^k, 2^{k-1})`, `k ≥ 1`?

We prove that the answer is **No**:
1. `isPsiQuadraticTriple_iff`: positive integers `a, b, c` (even without assuming `a ≤ b`)
   satisfy `dedekindPsi a ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧ dedekindPsi b ^ 2 = a ^ 2 + b ^ 2 + c ^ 2`
   if and only if `∃ k ≥ 1, a = 2 ^ k ∧ b = 2 ^ k ∧ c = 2 ^ (k - 1)`.
2. `dimitrov_question_1_answer_no`: there is no ψ-quadratic triple with `a ≤ b` outside the
   family `(2^k, 2^k, 2^{k-1})`, `k ≥ 1`.
-/

namespace DimitrovPsiQuadraticTriples

/-- The Dedekind psi function `ψ(n) = ∏_{p ∣ n} p^{v_p(n) - 1} (p + 1)` (with `ψ(1) = 1`). -/
def dedekindPsi (n : ℕ) : ℕ :=
  n.primeFactors.prod fun p => p ^ (n.factorization p - 1) * (p + 1)

/-- Dimitrov's definition (§4, eq. (23)): positive integers `a, b, c` with `a ≤ b` form a
ψ-quadratic triple if `ψ(a)² = ψ(b)² = a² + b² + c²`. -/
def IsPsiQuadraticTriple (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ≤ b ∧
    dedekindPsi a ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
    dedekindPsi b ^ 2 = a ^ 2 + b ^ 2 + c ^ 2

/-! ### Multiplicative and 2-adic properties of `dedekindPsi` -/

lemma dedekindPsi_one : dedekindPsi 1 = 1 := by
  simp [dedekindPsi]

lemma dedekindPsi_pos (n : ℕ) : 0 < dedekindPsi n := by
  unfold dedekindPsi
  apply Finset.prod_pos
  intro p hp
  have hp2 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  exact Nat.mul_pos (Nat.pow_pos hp2) (by omega)

lemma dedekindPsi_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    dedekindPsi (p ^ k) = p ^ (k - 1) * (p + 1) := by
  unfold dedekindPsi
  rw [Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

lemma dedekindPsi_two_pow {k : ℕ} (hk : 1 ≤ k) :
    dedekindPsi (2 ^ k) = 3 * 2 ^ (k - 1) := by
  rw [dedekindPsi_prime_pow Nat.prime_two hk]
  ring

lemma dedekindPsi_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    dedekindPsi (a * b) = dedekindPsi a * dedekindPsi b := by
  unfold dedekindPsi
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnpb : ¬ p ∣ b := fun hpb => by
      have hd : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb
      exact hpPrime.not_dvd_one hd
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnpb, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnpa : ¬ p ∣ a := fun hpa => by
      have hd : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb
      exact hpPrime.not_dvd_one hd
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnpa, zero_add]

lemma dedekindPsi_two_pow_mul_odd {k m : ℕ} (hk : 1 ≤ k) (hm : Odd m) :
    dedekindPsi (2 ^ k * m) = 3 * 2 ^ (k - 1) * dedekindPsi m := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2; rcases hm with ⟨t, rfl⟩; omega)).pow_left k
  rw [dedekindPsi_mul_of_coprime (by positivity) hm0 hcop, dedekindPsi_two_pow hk]

lemma two_dvd_dedekindPsi_of_odd_gt_one {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    2 ∣ dedekindPsi m := by
  set p := m.minFac
  have hpPrime : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hpMem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpPrime, hpm, by omega⟩
  have hpne2 : p ≠ 2 := by
    rintro h2
    have h2m : 2 ∣ m := h2 ▸ hpm
    rcases hm with ⟨t, rfl⟩
    omega
  have hpOdd : p % 2 = 1 := by
    have := hpPrime.two_le
    rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h2p : 2 ∣ p := ⟨r, by omega⟩
      rcases (Nat.dvd_prime hpPrime).mp h2p with h1 | h2
      · omega
      · exact absurd h2.symm hpne2
    · omega
  have h2p1 : 2 ∣ p + 1 := by omega
  have hdvdProd : p ^ (m.factorization p - 1) * (p + 1) ∣ dedekindPsi m :=
    Finset.dvd_prod_of_mem _ hpMem
  exact dvd_trans h2p1 (dvd_trans (dvd_mul_left _ _) hdvdProd)

/-! ### 2-adic descent on `a² + b² + c² = V²` -/

private lemma even_of_four_dvd_sum_three_sq {a b c : ℕ} (h : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have hsq : ∀ x : ℕ, x ^ 2 % 4 = (x % 2) ^ 2 % 4 := fun x => by
    have hx := Nat.mod_lt x (by decide : 0 < 4)
    rw [Nat.pow_mod]
    have hx2 : x % 2 = (x % 4) % 2 := by omega
    rw [hx2]
    interval_cases (x % 4) <;> decide
  have ha := Nat.mod_lt a (by decide : 0 < 2)
  have hb := Nat.mod_lt b (by decide : 0 < 2)
  have hc := Nat.mod_lt c (by decide : 0 < 2)
  have hsum : ((a % 2) ^ 2 % 4 + (b % 2) ^ 2 % 4 + (c % 2) ^ 2 % 4) % 4 = 0 := by
    rw [← hsq a, ← hsq b, ← hsq c]
    omega
  interval_cases ha' : a % 2 <;> interval_cases hb' : b % 2 <;> interval_cases hc' : c % 2 <;>
    simp_all [Nat.dvd_iff_mod_eq_zero]

private lemma not_both_odd_of_sum_three_sq_eq_odd_sq {a b c u : ℕ} (hu : Odd u)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = u ^ 2) : ¬ (Odd a ∧ Odd b) := by
  rintro ⟨ha, hb⟩
  have hoddSq : ∀ x : ℕ, Odd x → x ^ 2 % 8 = 1 := fun x hx => by
    rcases hx with ⟨k, rfl⟩
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [this]
    have hk : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
    rcases hk with ⟨m, hm⟩
    rw [hm]
    omega
  have hu8 := hoddSq u hu
  have ha8 := hoddSq a ha
  have hb8 := hoddSq b hb
  have hc8 : c ^ 2 % 8 = 0 ∨ c ^ 2 % 8 = 1 ∨ c ^ 2 % 8 = 4 := by
    rw [Nat.pow_mod]
    have hlt := Nat.mod_lt c (by decide : 0 < 8)
    interval_cases (c % 8) <;> decide
  have hsum8 : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = u ^ 2 % 8 := congrArg (· % 8) heq
  omega

private lemma two_adic_descent :
    ∀ (e u a b c : ℕ), Odd u → a ^ 2 + b ^ 2 + c ^ 2 = (2 ^ e * u) ^ 2 →
      2 ^ e ∣ a ∧ 2 ^ e ∣ b ∧ 2 ^ e ∣ c ∧
        (2 ^ (e + 1) ∣ a ∨ 2 ^ (e + 1) ∣ b)
  | 0, u, a, b, c, hu, heq => by
    simp only [pow_zero, one_mul, one_dvd, true_and] at heq ⊢
    have hnb := not_both_odd_of_sum_three_sq_eq_odd_sq hu heq
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | ha
    · left; exact ⟨k, by omega⟩
    · rcases Nat.even_or_odd b with ⟨k, hk⟩ | hb
      · right; exact ⟨k, by omega⟩
      · exact False.elim (hnb ⟨ha, hb⟩)
  | e + 1, u, a, b, c, hu, heq => by
    have h4 : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2 := by
      rw [heq]
      refine ⟨(2 ^ e * u) ^ 2, ?_⟩
      ring
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := even_of_four_dvd_sum_three_sq h4
    have heq' : a' ^ 2 + b' ^ 2 + c' ^ 2 = (2 ^ e * u) ^ 2 := by
      have hmul : 4 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = 4 * (2 ^ e * u) ^ 2 := by
        calc
          4 * (a' ^ 2 + b' ^ 2 + c' ^ 2)
              = (2 * a') ^ 2 + (2 * b') ^ 2 + (2 * c') ^ 2 := by ring
          _ = (2 ^ (e + 1) * u) ^ 2 := heq
          _ = 4 * (2 ^ e * u) ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hmul
    obtain ⟨ha', hb', hc', hor⟩ := two_adic_descent e u a' b' c' hu heq'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pow_succ']; exact mul_dvd_mul_left 2 ha'
    · rw [pow_succ']; exact mul_dvd_mul_left 2 hb'
    · rw [pow_succ']; exact mul_dvd_mul_left 2 hc'
    · rcases hor with hda | hdb
      · left; rw [pow_succ']; exact mul_dvd_mul_left 2 hda
      · right; rw [pow_succ']; exact mul_dvd_mul_left 2 hdb

/-! ### Core rigidity lemma and main classification theorem -/

private lemma eq_two_pow_succ_of_two_pow_succ_dvd {x e u : ℕ} (hx : 0 < x) (hu : Odd u)
    (hpsi : dedekindPsi x = 2 ^ e * u) (hdvd : 2 ^ (e + 1) ∣ x) :
    x = 2 ^ (e + 1) ∧ u = 3 := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x ≠ 0)
  have hcop : Nat.Coprime (2 ^ (e + 1)) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2; rcases hm with ⟨t, rfl⟩; omega)).pow_left (e + 1)
  have hdvdPow : 2 ^ (e + 1) ∣ 2 ^ k := hcop.dvd_of_dvd_mul_right hdvd
  have hkge : e + 1 ≤ k := by
    by_contra hlt
    have hklt : k < e + 1 := by omega
    have hle := Nat.le_of_dvd (by positivity) hdvdPow
    have hltPow : 2 ^ k < 2 ^ (e + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) hklt
    omega
  rw [dedekindPsi_two_pow_mul_odd (by omega) hm] at hpsi
  have hsplit : 2 ^ (k - 1) = 2 ^ e * 2 ^ (k - 1 - e) := by
    rw [← pow_add]
    congr 1
    omega
  have huEq : u = 3 * 2 ^ (k - 1 - e) * dedekindPsi m := by
    have hmul : 2 ^ e * (3 * 2 ^ (k - 1 - e) * dedekindPsi m) = 2 ^ e * u := by
      calc
        2 ^ e * (3 * 2 ^ (k - 1 - e) * dedekindPsi m)
            = 3 * (2 ^ e * 2 ^ (k - 1 - e)) * dedekindPsi m := by ring
        _ = 3 * 2 ^ (k - 1) * dedekindPsi m := by rw [← hsplit]
        _ = 2 ^ e * u := hpsi
    exact (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e) hmul).symm
  have hke : k = e + 1 := by
    by_contra hne
    have hpos : 1 ≤ k - 1 - e := by omega
    have h2pow : 2 ∣ 2 ^ (k - 1 - e) := dvd_pow_self 2 (by omega)
    have h2u : 2 ∣ u := by
      rw [huEq]
      exact dvd_trans h2pow (dvd_trans (dvd_mul_left _ 3) (dvd_mul_right _ _))
    rcases hu with ⟨t, rfl⟩
    omega
  have hm1 : m = 1 := by
    have hmpos : 0 < m := by
      rcases hm with ⟨t, rfl⟩; omega
    by_contra hne
    have hmgt : 1 < m := by omega
    have h2m : 2 ∣ dedekindPsi m := two_dvd_dedekindPsi_of_odd_gt_one hm hmgt
    have h2u : 2 ∣ u := by
      rw [huEq]
      exact dvd_mul_of_dvd_right h2m _
    rcases hu with ⟨t, rfl⟩
    omega
  subst hke; subst hm1
  refine ⟨by ring, ?_⟩
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, dedekindPsi_one] at huEq
  exact huEq

private lemma psi_quad_aux {a b c e u : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : Odd u)
    (hpa : dedekindPsi a = 2 ^ e * u) (hpb : dedekindPsi b = 2 ^ e * u)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = (2 ^ e * u) ^ 2)
    (hdb : 2 ^ e ∣ b) (hdc : 2 ^ e ∣ c) (hda : 2 ^ (e + 1) ∣ a) :
    a = 2 ^ (e + 1) ∧ b = 2 ^ (e + 1) ∧ c = 2 ^ e := by
  obtain ⟨haEq, hu3⟩ := eq_two_pow_succ_of_two_pow_succ_dvd ha hu hpa hda
  subst hu3
  rcases hdb with ⟨B, hB⟩
  rcases hdc with ⟨C, hC⟩
  have hBpos : 0 < B := by
    by_contra h0; push Not at h0; have : B = 0 := by omega
    rw [this, mul_zero] at hB; omega
  have hCpos : 0 < C := by
    by_contra h0; push Not at h0; have : C = 0 := by omega
    rw [this, mul_zero] at hC; omega
  have hBC : B ^ 2 + C ^ 2 = 5 := by
    have hmul : (2 ^ e) ^ 2 * (4 + B ^ 2 + C ^ 2) = (2 ^ e) ^ 2 * 9 := by
      calc
        (2 ^ e) ^ 2 * (4 + B ^ 2 + C ^ 2)
            = (2 ^ (e + 1)) ^ 2 + (2 ^ e * B) ^ 2 + (2 ^ e * C) ^ 2 := by ring
        _ = a ^ 2 + b ^ 2 + c ^ 2 := by rw [← haEq, ← hB, ← hC]
        _ = (2 ^ e * 3) ^ 2 := heq
        _ = (2 ^ e) ^ 2 * 9 := by ring
    have h49 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 ^ e) ^ 2) hmul
    omega
  have hBle : B ≤ 2 := by nlinarith
  have hCle : C ≤ 2 := by nlinarith
  have hcases : (B = 2 ∧ C = 1) ∨ (B = 1 ∧ C = 2) := by
    interval_cases B <;> interval_cases C <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨haEq, ?_, ?_⟩
    · rw [hB]; ring
    · rw [hC, mul_one]
  · rw [hB, mul_one] at hpb
    cases e with
    | zero =>
      simp [dedekindPsi_one] at hpb
    | succ e' =>
      rw [dedekindPsi_two_pow (by omega)] at hpb
      have : 2 ^ (e' + 1) = 2 * 2 ^ e' := by ring
      have hpos : 0 < 2 ^ e' := by positivity
      simp only [Nat.add_sub_cancel] at hpb
      omega

/-- **Theorem 1 (Complete Classification of ψ-Quadratic Triples, unordered):**
Positive integers `a, b, c` satisfy `ψ(a)² = ψ(b)² = a² + b² + c²` if and only if
`(a, b, c) = (2^k, 2^k, 2^{k-1})` for some `k ≥ 1`. -/
theorem psi_quadratic_triple_classification (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (dedekindPsi a ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      dedekindPsi b ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) ↔
    ∃ k : ℕ, 1 ≤ k ∧ a = 2 ^ k ∧ b = 2 ^ k ∧ c = 2 ^ (k - 1) := by
  constructor
  · rintro ⟨hpa2, hpb2⟩
    set V := dedekindPsi a
    have hVpos : 0 < V := dedekindPsi_pos a
    have hpbEq : dedekindPsi b = V := by
      have hsq : dedekindPsi b ^ 2 = V ^ 2 := by omega
      nlinarith
    obtain ⟨e, u, hu, hVu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : V ≠ 0)
    have hpa : dedekindPsi a = 2 ^ e * u := hVu
    have hpb : dedekindPsi b = 2 ^ e * u := hpbEq.trans hVu
    have heq : a ^ 2 + b ^ 2 + c ^ 2 = (2 ^ e * u) ^ 2 := by rw [← hVu, hpa2]
    obtain ⟨hda, hdb, hdc, hsucc⟩ := two_adic_descent e u a b c hu heq
    rcases hsucc with hda' | hdb'
    · obtain ⟨h1, h2, h3⟩ := psi_quad_aux ha hb hc hu hpa hpb heq hdb hdc hda'
      exact ⟨e + 1, by omega, h1, h2, by simpa using h3⟩
    · have heq' : b ^ 2 + a ^ 2 + c ^ 2 = (2 ^ e * u) ^ 2 := by linarith
      obtain ⟨h1, h2, h3⟩ := psi_quad_aux hb ha hc hu hpb hpa heq' hda hdc hdb'
      exact ⟨e + 1, by omega, h2, h1, by simpa using h3⟩
  · rintro ⟨k, hk, rfl, rfl, rfl⟩
    rw [dedekindPsi_two_pow hk]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [hpow]
    constructor <;> ring

/-- **Theorem 2 (Exact Equivalence for Dimitrov's Ordered Definition):**
A triple `(a, b, c)` is a ψ-quadratic triple (with `a ≤ b`) if and only if
`(a, b, c) = (2^k, 2^k, 2^{k-1})` for some `k ≥ 1`. -/
theorem isPsiQuadraticTriple_iff (a b c : ℕ) :
    IsPsiQuadraticTriple a b c ↔
      ∃ k : ℕ, 1 ≤ k ∧ a = 2 ^ k ∧ b = 2 ^ k ∧ c = 2 ^ (k - 1) := by
  constructor
  · rintro ⟨ha, hb, hc, _, hpa, hpb⟩
    exact (psi_quadratic_triple_classification a b c ha hb hc).mp ⟨hpa, hpb⟩
  · rintro ⟨k, hk, rfl, rfl, rfl⟩
    have hcls := (psi_quadratic_triple_classification (2 ^ k) (2 ^ k) (2 ^ (k - 1))
      (by positivity) (by positivity) (by positivity)).mpr ⟨k, hk, rfl, rfl, rfl⟩
    exact ⟨by positivity, by positivity, by positivity, le_refl _, hcls.1, hcls.2⟩

/-- **Main Resolution (Dimitrov, NNTDM 32(1) 2026, Question 1 — Answer: No):**
There is no ψ-quadratic triple outside the family `(2^k, 2^k, 2^{k-1})`, `k ≥ 1`. -/
theorem dimitrov_question_1_answer_no :
    ¬ ∃ a b c : ℕ, IsPsiQuadraticTriple a b c ∧
      ¬ ∃ k : ℕ, 1 ≤ k ∧ a = 2 ^ k ∧ b = 2 ^ k ∧ c = 2 ^ (k - 1) := by
  rintro ⟨a, b, c, htri, hnot⟩
  exact hnot ((isPsiQuadraticTriple_iff a b c).mp htri)

end DimitrovPsiQuadraticTriples
