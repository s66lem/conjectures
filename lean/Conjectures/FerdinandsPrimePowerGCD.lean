import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ferdinands–Ferdinands, Section 6: the prime-power case

J. Ferdinands and T. Ferdinands, *Greatest Common Divisors and Lucas's Theorem*,
J. Integer Sequences 28 (2025), Article 25.2.2, Section 6, leave open the case `N = p ^ k`.

For coprime `u, v` write `(u + v ^ (1/N)) ^ n = ∑_{j < N} a_{n,j} v ^ (j/N)` and
`D_n = gcd (a_{n,0}, …, a_{n,N-1})`.  With `t = v_p ((-u) ^ N - v)` we prove
`D_n = p ^ e_val p k t n` for every prime `p`, every `k ≥ 1` and every `n`.

The proof works with ideals `(h, p ^ e)` in `O[X]` for `O = ℤ` (odd `p`) and `O = ℤ[ω]`
(`p = 2`), where `X` stands for `u + v ^ (1/N)`.  The level-`k` polynomial is
`(X - u) ^ (p ^ k) - v`; an approximate `p`-th root `w` of `v` factors it as
`((X - u) ^ (p ^ (k-1)) - w) * g` with `g` Eisenstein. A gluing condition in
`(O / p)[X] / (X ^ (p ^ (k-1)))` determines the content of `X ^ n`.
-/

namespace FerdinandsPrimePowerGCD

noncomputable section

open Polynomial Finset

/-! ## Statement -/

/-- `a N u v n j` is the coefficient of `v ^ (j/N)` in `(u + v ^ (1/N)) ^ n`. -/
def a (N u v n j : ℕ) : ℕ :=
  ∑ i ∈ range (n + 1), if i % N = j then n.choose i * u ^ (n - i) * v ^ (i / N) else 0

/-- `D N u v n = gcd (a_{n,0}, …, a_{n,N-1})`. -/
def D (N u v n : ℕ) : ℕ := (range N).gcd (a N u v n)

/-- The exponent of `p` in `D (p ^ k) u v n`, where `t = v_p ((-u) ^ (p ^ k) - v)`. -/
def e_val (p k t n : ℕ) : ℕ :=
  if t = 0 then 0
  else if t = 1 then n / p ^ k
  else if p = 2 ∧ t = 2 then
    n / 2 ^ (k - 1) +
      (if n / 2 ^ (k - 1) % 6 = 0 ∨ (n / 2 ^ (k - 1) % 6 = 3 ∧ n % 2 ^ (k - 1) ≥ 2 ^ (k - 1) / 2)
        then 1 else 0) - 1
  else if n < p ^ (k - 1) then 0 else (n - p ^ (k - 1)) / (p ^ (k - 1) * (p - 1))

/-- Generic exponent `max 0 ⌊(n - M) / φ⌋`. -/
def Eg (M φ n : ℕ) : ℕ := if n < M then 0 else (n - M) / φ

/-- Exponent in the case `p = 2`, `t = 2`, with `M = 2 ^ (k-1)`. -/
def EX (M n : ℕ) : ℕ :=
  n / M + (if n / M % 6 = 0 ∨ (n / M % 6 = 3 ∧ n % M ≥ M / 2) then 1 else 0) - 1

/-! ## Ideals `(h, p^e)`, `(p, X^m)` and `(h, p^e X^o, p^(e+1))` -/

section General

variable {O : Type*} [CommRing O] (p : O)

/-- `I p h e = (h, p ^ e)`. -/
def I (h : O[X]) (e : ℕ) : Ideal O[X] := Ideal.span {h, C (p ^ e)}

/-- `J p m = (p, X ^ m)`. -/
def J (m : ℕ) : Ideal O[X] := Ideal.span {C p, X ^ m}

/-- `K p h e o = (h, p ^ e X ^ o, p ^ (e+1))`. -/
def K (h : O[X]) (e o : ℕ) : Ideal O[X] :=
  Ideal.span {h, C (p ^ e) * X ^ o, C (p ^ (e + 1))}

/-- Hypotheses on the base ring: `p`-torsion free, `O / p` is a field, `p` not a unit. -/
structure Setting : Prop where
  tors : ∀ x : O, p * x = 0 → x = 0
  inv : ∀ c : O, ¬ p ∣ c → ∃ c', p ∣ c * c' - 1
  one : ¬ p ∣ 1

variable {p}

lemma span_pair_le {T : Ideal O[X]} {x y : O[X]} (hx : x ∈ T) (hy : y ∈ T) :
    Ideal.span {x, y} ≤ T := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hx, hy⟩

lemma span_triple_le {T : Ideal O[X]} {x y z : O[X]} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) :
    Ideal.span {x, y, z} ≤ T := by
  rw [Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hx, hy, hz⟩

lemma h_mem_I (h : O[X]) (e : ℕ) : h ∈ I p h e := Ideal.subset_span (by simp)

lemma C_mem_I (h : O[X]) (e : ℕ) : C (p ^ e) ∈ I p h e := Ideal.subset_span (by simp)

lemma mem_I_iff {h P : O[X]} {e : ℕ} : P ∈ I p h e ↔ ∃ x y : O[X], P = x * h + y * C (p ^ e) := by
  unfold I
  rw [Ideal.mem_span_pair]
  constructor <;> rintro ⟨x, y, hxy⟩ <;> exact ⟨x, y, hxy.symm⟩

lemma mem_I_of {h P x y : O[X]} {e : ℕ} (hP : P = x * h + y * C (p ^ e)) : P ∈ I p h e :=
  mem_I_iff.2 ⟨x, y, hP⟩

lemma I_zero (h : O[X]) (P : O[X]) : P ∈ I p h 0 :=
  mem_I_of (x := 0) (y := P) (by simp)

lemma I_anti (h : O[X]) {e e' : ℕ} (hee : e ≤ e') : I p h e' ≤ I p h e := by
  refine span_pair_le (h_mem_I h e) ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hee
  rw [pow_add, C_mul]
  exact Ideal.mul_mem_right _ _ (C_mem_I h e)

lemma I_le_of_dvd {h h' : O[X]} (hd : h' ∣ h) (e : ℕ) : I p h e ≤ I p h' e := by
  obtain ⟨z, rfl⟩ := hd
  exact span_pair_le (Ideal.mul_mem_right _ _ (h_mem_I h' e)) (C_mem_I h' e)

lemma mem_I_of_dvd {h P : O[X]} (hd : h ∣ P) (e : ℕ) : P ∈ I p h e := by
  obtain ⟨z, rfl⟩ := hd
  exact Ideal.mul_mem_right _ _ (h_mem_I h e)

lemma C_p_mem_J (m : ℕ) : C p ∈ J p m := Ideal.subset_span (by simp)

lemma X_pow_mem_J (m : ℕ) : (X : O[X]) ^ m ∈ J p m := Ideal.subset_span (by simp)

lemma J_anti {m m' : ℕ} (hm : m ≤ m') : J p m' ≤ J p m := by
  refine span_pair_le (C_p_mem_J m) ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]
  exact Ideal.mul_mem_right _ _ (X_pow_mem_J m)

lemma mem_J_iff {P : O[X]} {m : ℕ} : P ∈ J p m ↔ ∀ i < m, p ∣ P.coeff i := by
  constructor
  · intro hP i hi
    obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 hP
    rw [← hxy, coeff_add, coeff_mul_C, coeff_mul_X_pow', if_neg (by omega), add_zero]
    exact dvd_mul_left _ _
  · intro hP
    set Q : O[X] := ∑ i ∈ range m, C (P.coeff i) * X ^ i with hQdef
    have hQ : Q ∈ J p m := by
      refine Submodule.sum_mem _ (fun i hi => ?_)
      obtain ⟨c, hc⟩ := hP i (mem_range.1 hi)
      rw [hc, C_mul, mul_assoc]
      exact Ideal.mul_mem_right _ _ (C_p_mem_J m)
    have hR : X ^ m ∣ P - Q := by
      rw [X_pow_dvd_iff]
      intro d hd
      rw [coeff_sub, hQdef, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, if_pos (mem_range.2 hd), sub_self]
    obtain ⟨r, hr⟩ := hR
    have : P = Q + r * X ^ m := by linear_combination hr
    rw [this]
    exact add_mem hQ (Ideal.mul_mem_left _ _ (X_pow_mem_J m))

lemma mul_X_pow_mem_J_iff {P : O[X]} {m r : ℕ} (hr : r ≤ m) :
    P * X ^ r ∈ J p m ↔ P ∈ J p (m - r) := by
  rw [mem_J_iff, mem_J_iff]
  constructor
  · intro h i hi
    have := h (i + r) (by omega)
    rwa [coeff_mul_X_pow] at this
  · intro h i hi
    rw [coeff_mul_X_pow']
    split_ifs with hri
    · exact h _ (by omega)
    · exact dvd_zero _

lemma X_pow_mul_mem_J {y : O[X]} {m φ : ℕ} (hφ : φ ≤ m) (hy : y ∈ J p (m - φ)) :
    X ^ φ * y ∈ J p m := by
  rw [mul_comm, mul_X_pow_mem_J_iff hφ]
  exact hy

lemma mem_J_of_X_pow_mul {y : O[X]} {m r : ℕ} (hr : m ≤ r) : y * X ^ r ∈ J p m :=
  J_anti hr (Ideal.mul_mem_left _ _ (X_pow_mem_J r))

lemma coeff_pow_mul_X_pow (H : O[X]) (a r : ℕ) : (H ^ a * X ^ r).coeff r = H.coeff 0 ^ a := by
  have := coeff_mul_X_pow (H ^ a) r 0
  rw [zero_add] at this
  rw [this, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]

lemma mem_K_of {h P x β : O[X]} {e o : ℕ} (hP : P = x * h + C (p ^ e) * β) (hβ : β ∈ J p o) :
    P ∈ K p h e o := by
  obtain ⟨y, z, hyz⟩ := Ideal.mem_span_pair.1 hβ
  have g1 : h ∈ K p h e o := Ideal.subset_span (by simp)
  have g2 : C (p ^ e) * X ^ o ∈ K p h e o := Ideal.subset_span (by simp)
  have g3 : C (p ^ (e + 1)) ∈ K p h e o := Ideal.subset_span (by simp)
  have : P = x * h + z * (C (p ^ e) * X ^ o) + y * C (p ^ (e + 1)) := by
    rw [hP, ← hyz, pow_succ, C_mul]; ring
  rw [this]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ g1) (Ideal.mul_mem_left _ _ g2))
    (Ideal.mul_mem_left _ _ g3)

lemma K_unpack {h P : O[X]} {e o : ℕ} (hP : P ∈ K p h e o) :
    ∃ x β : O[X], P = x * h + C (p ^ e) * β ∧ β ∈ J p o := by
  obtain ⟨x, z, hz, rfl⟩ := Ideal.mem_span_insert.1 hP
  obtain ⟨y1, y2, hy⟩ := Ideal.mem_span_pair.1 hz
  refine ⟨x, y1 * X ^ o + y2 * C p, ?_, ?_⟩
  · rw [← hy, pow_succ, C_mul]; ring
  · exact add_mem (Ideal.mul_mem_left _ _ (X_pow_mem_J o)) (Ideal.mul_mem_left _ _ (C_p_mem_J o))

lemma I_succ_le_K (h : O[X]) (e o : ℕ) : I p h (e + 1) ≤ K p h e o :=
  span_pair_le (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

lemma I_le_K_zero (h : O[X]) (e : ℕ) : I p h e ≤ K p h e 0 := by
  refine span_pair_le (Ideal.subset_span (by simp)) ?_
  have : C (p ^ e) = C (p ^ e) * X ^ 0 := by simp
  rw [this]
  exact Ideal.subset_span (by simp)

lemma K_anti (h : O[X]) (e : ℕ) {o o' : ℕ} (hoo : o' ≤ o) : K p h e o ≤ K p h e o' := by
  refine span_triple_le (Ideal.subset_span (by simp)) ?_ (Ideal.subset_span (by simp))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hoo
  rw [pow_add, ← mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

/-! ## Cancellation -/

variable (S : Setting p)
include S

lemma pow_cancel (k : ℕ) {x y : O} (h : p ^ k * x = p ^ k * y) : x = y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    refine ih (sub_eq_zero.1 (S.tors _ ?_))
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_succ', h, sub_self]

lemma C_pow_cancel (k : ℕ) {x y : O[X]} (h : C (p ^ k) * x = C (p ^ k) * y) : x = y := by
  ext i
  apply pow_cancel S k
  have := congrArg (fun P => P.coeff i) h
  simpa only [coeff_C_mul] using this

omit S in
lemma monic_C_dvd {h x : O[X]} (hh : h.Monic) (d : O) (hd : C d ∣ x * h) : C d ∣ x := by
  have key : ∀ y : O[X], C d ∣ y ↔ y.map (Ideal.Quotient.mk (Ideal.span {d})) = 0 := by
    intro y
    rw [C_dvd_iff_dvd_coeff]
    constructor
    · intro hy
      ext i
      rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hy i
    · intro hy i
      have := congrArg (fun P => P.coeff i) hy
      simp only [coeff_map, coeff_zero] at this
      rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
  rw [key] at hd ⊢
  rw [Polynomial.map_mul] at hd
  exact (hh.map _).mul_left_eq_zero_iff.1 hd

lemma cancel_dvd {h y : O[X]} (hh : h.Monic) (e : ℕ) (hd : h ∣ C (p ^ e) * y) : h ∣ y := by
  obtain ⟨x, hx⟩ := hd
  obtain ⟨z, hz⟩ := monic_C_dvd hh (p ^ e) ⟨y, by rw [mul_comm x, ← hx]⟩
  refine ⟨z, C_pow_cancel S e ?_⟩
  rw [hx, hz]; ring

lemma cancel_I {h y : O[X]} (hh : h.Monic) (q e : ℕ) (hy : C (p ^ q) * y ∈ I p h (q + e)) :
    y ∈ I p h e := by
  obtain ⟨x, z, hxz⟩ := mem_I_iff.1 hy
  obtain ⟨w, hw⟩ := cancel_dvd S hh q (y := y - z * C (p ^ e))
    ⟨x, by rw [mul_sub, hxz, pow_add, C_mul]; ring⟩
  exact mem_I_of (x := w) (y := z) (by linear_combination hw)

omit S in
lemma au_const (h : O[X]) {c c' : O} (hc : p ∣ c * c' - 1) {y : O[X]} {e : ℕ}
    (hy : C c * y ∈ I p h e) : y ∈ I p h e := by
  obtain ⟨m, hm⟩ := hc
  set T := ∑ i ∈ range e, (-(p * m)) ^ i
  have key : (1 - (-(p * m))) * T = 1 - (-(p * m)) ^ e := mul_neg_geom_sum _ _
  have h3 : C c * C (c' * T) = 1 - C ((-m) ^ e) * C (p ^ e) := by
    rw [← C_mul, ← C_mul, ← mul_assoc, show c * c' = 1 - (-(p * m)) by linear_combination hm, key,
      show -(p * m) = (-m) * p by ring, mul_pow, C_sub, C_1, C_mul]
  have : y = C (c' * T) * (C c * y) + C ((-m) ^ e) * y * C (p ^ e) := by
    linear_combination (-y) * h3
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ (C_mem_I h e))

omit S in
lemma J_unit {c c' : O} (hc : p ∣ c * c' - 1) {y : O[X]} {m : ℕ} (hy : C c * y ∈ J p m) :
    y ∈ J p m := by
  rw [mem_J_iff] at hy ⊢
  intro i hi
  have h1 := hy i hi
  rw [coeff_C_mul] at h1
  have : y.coeff i = c' * (c * y.coeff i) - (c * c' - 1) * y.coeff i := by ring
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left hc _)

lemma not_dvd_mul {x y : O} (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) : ¬ p ∣ x * y := by
  intro hxy
  obtain ⟨x', hx'⟩ := S.inv x hx
  obtain ⟨y', hy'⟩ := S.inv y hy
  apply S.one
  have : (1 : O) = x * y * (x' * y') - (x * x' - 1) * (y * y') - (y * y' - 1) := by ring
  rw [this]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hxy _) (dvd_mul_of_dvd_left hx' _)) hy'

lemma not_dvd_pow {x : O} (hx : ¬ p ∣ x) (n : ℕ) : ¬ p ∣ x ^ n := by
  induction n with
  | zero => simpa using S.one
  | succ n ih => rw [pow_succ]; exact not_dvd_mul S ih hx

omit S in
lemma mem_I_iff_modByMonic {h P : O[X]} (hh : h.Monic) {e : ℕ} :
    P ∈ I p h e ↔ ∀ i, p ^ e ∣ (P %ₘ h).coeff i := by
  constructor
  · intro hP i
    obtain ⟨x, y, rfl⟩ := mem_I_iff.1 hP
    rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hh).2 (dvd_mul_left h x), zero_add,
      mul_comm, C_mul', smul_modByMonic, coeff_smul, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro hP
    obtain ⟨Q, hQ⟩ := (C_dvd_iff_dvd_coeff (p ^ e) (P %ₘ h)).2 hP
    have h1 := modByMonic_add_div P h
    rw [hQ] at h1
    exact mem_I_of (x := P /ₘ h) (y := Q) (by linear_combination -h1)

omit S in
lemma one_not_mem_I_aux {h P : O[X]} (hh : h.Monic) [Nontrivial O] (hdeg : P.degree < h.degree)
    {e : ℕ} (hP : P ∈ I p h e) (i : ℕ) : p ^ e ∣ P.coeff i := by
  have := (mem_I_iff_modByMonic hh).1 hP i
  rwa [(modByMonic_eq_self_iff hh).2 hdeg] at this

end General

/-! ## Gluing two factors -/

section Glue

variable {O : Type*} [CommRing O] {p : O}

lemma unit_mod {c : O} (hc : ∃ c', p ∣ c * c' - 1) (e : ℕ) : ∃ d m : O, c * d = 1 + p ^ e * m := by
  obtain ⟨c', m0, hm⟩ := hc
  refine ⟨c' * ∑ i ∈ range e, (-(p * m0)) ^ i, -(-m0) ^ e, ?_⟩
  have key := mul_neg_geom_sum (-(p * m0)) e
  have h2 : c * c' = 1 - (-(p * m0)) := by linear_combination hm
  calc c * (c' * ∑ i ∈ range e, (-(p * m0)) ^ i)
        = (1 - (-(p * m0))) * ∑ i ∈ range e, (-(p * m0)) ^ i := by rw [← mul_assoc, h2]
    _ = 1 - (-(p * m0)) ^ e := key
    _ = 1 + p ^ e * -(-m0) ^ e := by rw [show -(p * m0) = (-m0) * p by ring, mul_pow]; ring

lemma mem_J_zero (P : O[X]) : P ∈ J p 0 := mem_J_iff.2 (fun i hi => absurd hi (Nat.not_lt_zero i))

lemma mem_J_of_dvd {P : O[X]} (hP : C p ∣ P) (o : ℕ) : P ∈ J p o := by
  obtain ⟨y, rfl⟩ := hP
  exact Ideal.mul_mem_right _ _ (C_p_mem_J o)

lemma X_pow_mem_J_le {m o : ℕ} (h : o ≤ m) : (X : O[X]) ^ m ∈ J p o := J_anti h (X_pow_mem_J m)

lemma X_pow_mul_mem_J' {y : O[X]} {o φ : ℕ} (hy : y ∈ J p (o - φ)) : X ^ φ * y ∈ J p o := by
  rw [mem_J_iff] at hy ⊢
  intro i hi
  rw [coeff_X_pow_mul']
  split_ifs with h
  · exact hy _ (by omega)
  · exact dvd_zero _

lemma mul_mem_J_of_cong {g y : O[X]} {o φ : ℕ} (hg : C p ∣ g - X ^ φ) (hy : y ∈ J p (o - φ)) :
    g * y ∈ J p o := by
  have : g * y = X ^ φ * y + (g - X ^ φ) * y := by ring
  rw [this]
  exact add_mem (X_pow_mul_mem_J' hy) (mem_J_of_dvd (dvd_mul_of_dvd_left hg _) o)

lemma mem_J_of_cong {f : O[X]} {M o : ℕ} (hf : C p ∣ f - X ^ M) (ho : o ≤ M) : f ∈ J p o := by
  have : f = X ^ M + (f - X ^ M) := by ring
  rw [this]
  exact add_mem (X_pow_mem_J_le ho) (mem_J_of_dvd hf o)

lemma cong_mul {f g : O[X]} {M φ : ℕ} (hf : C p ∣ f - X ^ M) (hg : C p ∣ g - X ^ φ) :
    C p ∣ f * g - X ^ (M + φ) := by
  have : f * g - X ^ (M + φ) = (f - X ^ M) * g + X ^ M * (g - X ^ φ) := by rw [pow_add]; ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right hg _)

lemma J_to_f {f P : O[X]} {M : ℕ} (hf : C p ∣ f - X ^ M) (hP : P ∈ J p M) :
    ∃ σ τ : O[X], P = f * σ + C p * τ := by
  obtain ⟨y1, y2, hy⟩ := Ideal.mem_span_pair.1 hP
  obtain ⟨F, hF⟩ := hf
  exact ⟨y2, y1 - y2 * F, by linear_combination -hy - y2 * hF⟩

lemma K_of_J {h Z : O[X]} {e o : ℕ} (hZ : Z ∈ J p o) : C (p ^ e) * Z ∈ K p h e o :=
  mem_K_of (x := 0) (by ring) hZ

lemma K_le_I (h : O[X]) (e o : ℕ) : K p h e o ≤ I p h e := by
  refine span_triple_le (h_mem_I h e) (Ideal.mul_mem_right _ _ (C_mem_I h e)) ?_
  exact I_anti h (Nat.le_succ e) (C_mem_I h (e + 1))

lemma K_mono (h : O[X]) {e o e' o' : ℕ} (H : e + 1 ≤ e' ∨ (e' = e ∧ o ≤ o')) :
    K p h e' o' ≤ K p h e o := by
  rcases H with H | ⟨rfl, H⟩
  · exact (K_le_I h e' o').trans ((I_anti h H).trans (I_succ_le_K h e o))
  · exact K_anti h e' H

lemma K_le_of_congr {h h' : O[X]} {e o : ℕ} (hd : C (p ^ (e + 1)) ∣ h - h') :
    K p h e o ≤ K p h' e o := by
  have g3 : C (p ^ (e + 1)) ∈ K p h' e o := Ideal.subset_span (by simp)
  refine span_triple_le ?_ (Ideal.subset_span (by simp)) g3
  obtain ⟨z, hz⟩ := hd
  have : h = h' + z * C (p ^ (e + 1)) := by linear_combination hz
  rw [this]
  exact add_mem (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ g3)

lemma K_congr {h h' : O[X]} {e o : ℕ} (hd : C (p ^ (e + 1)) ∣ h - h') :
    K p h e o = K p h' e o :=
  le_antisymm (K_le_of_congr hd) (K_le_of_congr (by rw [← neg_sub]; exact (dvd_neg).2 hd))

lemma I_le_of_congr {h h' : O[X]} {e : ℕ} (hd : C (p ^ e) ∣ h - h') : I p h e ≤ I p h' e := by
  refine span_pair_le ?_ (C_mem_I h' e)
  obtain ⟨z, hz⟩ := hd
  have : h = h' + z * C (p ^ e) := by linear_combination hz
  rw [this]
  exact add_mem (h_mem_I h' e) (Ideal.mul_mem_left _ _ (C_mem_I h' e))

lemma I_congr {h h' : O[X]} {e : ℕ} (hd : C (p ^ e) ∣ h - h') : I p h e = I p h' e :=
  le_antisymm (I_le_of_congr hd) (I_le_of_congr (by rw [← neg_sub]; exact (dvd_neg).2 hd))

lemma C_pow_dvd_C_pow {a b : ℕ} (hab : a ≤ b) : C (p ^ a) ∣ C (p ^ b) :=
  map_dvd C (pow_dvd_pow p hab)

lemma eis_rep {g U : O[X]} {φ : ℕ} (hg : g ∣ X ^ φ - C p * U) (E m : ℕ) :
    g ∣ X ^ (φ * E + m) - C (p ^ E) * (U ^ E * X ^ m) := by
  have h1 : g ∣ (X ^ φ) ^ E - (C p * U) ^ E := dvd_trans hg (sub_dvd_pow_sub_pow _ _ E)
  have : X ^ (φ * E + m) - C (p ^ E) * (U ^ E * X ^ m) = ((X ^ φ) ^ E - (C p * U) ^ E) * X ^ m := by
    rw [pow_add, pow_mul, C_pow, mul_pow]; ring
  rw [this]
  exact dvd_mul_of_dvd_left h1 _

variable (S : Setting p)
include S

lemma UX_not_mem {U : O[X]} (hU : ¬ p ∣ U.coeff 0) (E m : ℕ) : U ^ E * X ^ m ∉ J p (m + 1) := by
  intro h
  have := mem_J_iff.1 h m (by omega)
  rw [coeff_pow_mul_X_pow] at this
  exact not_dvd_pow S hU E this

lemma X_pow_not_mem (n : ℕ) : (X : O[X]) ^ n ∉ J p (n + 1) := by
  have := UX_not_mem S (U := 1) (by simpa using S.one) 0 n
  simpa using this

lemma inter {f g Q : O[X]} {c0 : O} (hf : f.Monic) (hfg : f ∣ g - C (p * c0)) (hc0 : ¬ p ∣ c0)
    {e : ℕ} (hQg : g ∣ Q) (hQf : Q ∈ I p f (e + 1)) : Q ∈ I p (f * g) e := by
  obtain ⟨q1, rfl⟩ := hQg
  obtain ⟨r, γ, hr⟩ := mem_I_iff.1 hQf
  obtain ⟨s, hs⟩ := hfg
  have h1 : f ∣ C (p ^ 1) * (C c0 * q1 - C (p ^ e) * γ) := ⟨r - s * q1, by
    simp only [C_mul, C_pow, pow_one] at hr hs ⊢
    linear_combination hr - q1 * hs⟩
  obtain ⟨z, hz⟩ := cancel_dvd S hf 1 h1
  have h2 : C c0 * q1 ∈ I p f e := mem_I_of (x := z) (y := γ) (by linear_combination hz)
  obtain ⟨c', hc'⟩ := S.inv c0 hc0
  obtain ⟨x, y, hxy⟩ := mem_I_iff.1 (au_const f hc' h2)
  exact mem_I_of (x := x) (y := g * y) (by rw [hxy]; ring)

lemma rep_not_K {h Z : O[X]} (hh : h.Monic) {n e o : ℕ}
    (hrep : X ^ n - C (p ^ e) * Z ∈ I p h (e + 1)) (hhJ : h ∈ J p o) (hZ : Z ∉ J p o) :
    X ^ n ∉ K p h e o := by
  intro hK
  obtain ⟨x, β, hx, hβ⟩ := K_unpack hK
  obtain ⟨x', y, hy⟩ := mem_I_iff.1 hrep
  apply hZ
  have h1 : h ∣ C (p ^ e) * (β - Z - C p * y) := ⟨x' - x, by
    simp only [C_mul, C_pow, pow_succ] at hy hx ⊢
    linear_combination hy - hx⟩
  obtain ⟨z, hz⟩ := cancel_dvd S hh e h1
  have : Z = β - C p * y - h * z := by linear_combination -hz
  rw [this]
  exact sub_mem (sub_mem hβ (Ideal.mul_mem_right _ _ (C_p_mem_J o))) (Ideal.mul_mem_right _ _ hhJ)

lemma fiber_lower {f g b c σ τ : O[X]} {c0 : O} {e o φ n : ℕ} (hf : f.Monic)
    (hfg : f ∣ g - C (p * c0)) (hc0 : ¬ p ∣ c0) (hgφ : C p ∣ g - X ^ φ)
    (hb : X ^ n - C (p ^ e) * b ∈ I p f (e + 2)) (hc : g ∣ X ^ n - C (p ^ e) * c)
    (hbc : b - c = f * σ + C p * τ) (hcJ : c ∈ J p o) (hτ : τ ∈ J p (o - φ)) :
    X ^ n ∈ K p (f * g) e o := by
  obtain ⟨d, μ, hd⟩ := unit_mod (S.inv c0 hc0) (e + 1)
  obtain ⟨s, hs⟩ := hfg
  have hdC : C c0 * C d = 1 + C p ^ (e + 1) * C μ := by
    rw [← C_mul, hd]; simp [C_add, C_mul, C_pow]
  set Z := c + g * (C d * τ) with hZ
  have hZb : Z - b = f * (s * C d * τ - σ) + C (p ^ (e + 2)) * (C μ * τ) := by
    simp only [hZ, C_mul, C_pow] at hs ⊢
    linear_combination -hbc + (C d * τ) * hs + (C p * τ) * hdC
  have hQg : g ∣ X ^ n - C (p ^ e) * Z := by
    have : X ^ n - C (p ^ e) * Z = (X ^ n - C (p ^ e) * c) - g * (C (p ^ e) * C d * τ) := by
      rw [hZ]; ring
    rw [this]
    exact dvd_sub hc (dvd_mul_right _ _)
  have hQf : X ^ n - C (p ^ e) * Z ∈ I p f (e + 2) := by
    have : X ^ n - C (p ^ e) * Z = (X ^ n - C (p ^ e) * b) -
        (f * (C (p ^ e) * (s * C d * τ - σ)) + C (p ^ (e + 2)) * (C (p ^ e) * (C μ * τ))) := by
      linear_combination (-(C (p ^ e))) * hZb
    rw [this]
    refine sub_mem hb (add_mem (mem_I_of_dvd (dvd_mul_right _ _) _) ?_)
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (C_mem_I f _)
  have hQ := inter S hf ⟨s, hs⟩ hc0 hQg hQf
  have hZJ : Z ∈ J p o := add_mem hcJ (mul_mem_J_of_cong hgφ (Ideal.mul_mem_left _ _ hτ))
  have : X ^ n = C (p ^ e) * Z + (X ^ n - C (p ^ e) * Z) := by ring
  rw [this]
  exact add_mem (K_of_J hZJ) (I_succ_le_K _ e o hQ)

end Glue

/-! ## The three building blocks -/

section Blocks

variable {O : Type*} [CommRing O] {p : O} (S : Setting p)
include S

/-- Eisenstein block: `X ^ N ≡ p U` modulo `h` with `U(0)` a unit. -/
theorem eis_K {h U : O[X]} {N : ℕ} (hh : h.Monic) (hN : 1 ≤ N) (hhN : C p ∣ h - X ^ N)
    (hhU : h ∣ X ^ N - C p * U) (hU : ¬ p ∣ U.coeff 0) (n : ℕ) :
    X ^ n ∈ K p h (n / N) (n % N) ∧ X ^ n ∉ K p h (n / N) (n % N + 1) := by
  have hrep := eis_rep hhU (n / N) (n % N)
  rw [Nat.div_add_mod] at hrep
  refine ⟨?_, rep_not_K S hh (mem_I_of_dvd hrep _) (mem_J_of_cong hhN ?_) (UX_not_mem S hU _ _)⟩
  · obtain ⟨y, hy⟩ := hrep
    exact mem_K_of (x := y) (β := U ^ (n / N) * X ^ (n % N)) (by linear_combination hy) (Ideal.mul_mem_left _ _ (X_pow_mem_J _))
  · exact Nat.mod_lt n (by omega)

/-- One level of the generic recursion: `h = f g`, `g` Eisenstein of degree `φ`. -/
theorem generic_step {f g U : O[X]} {c0 : O} {M φ n : ℕ}
    (hf : f.Monic) (hg : g.Monic) (hM : 1 ≤ M) (hMφ : M ≤ φ)
    (hfM : C p ∣ f - X ^ M) (hgφ : C p ∣ g - X ^ φ)
    (hfg : f ∣ g - C (p * c0)) (hc0 : ¬ p ∣ c0)
    (hgU : g ∣ X ^ φ - C p * U) (hU : ¬ p ∣ U.coeff 0)
    (hB : M ≤ n → X ^ n ∈ K p f (Eg M φ n + 1) (n - φ * Eg M φ n + 1 - φ)) :
    X ^ n ∈ K p (f * g) (Eg M φ n) (n - φ * Eg M φ n) ∧
      X ^ n ∉ K p (f * g) (Eg M φ n) (n - φ * Eg M φ n + 1) := by
  have hfgM := cong_mul hfM hgφ
  by_cases hn : n < M
  · have hE : Eg M φ n = 0 := by simp [Eg, hn]
    rw [hE]
    simp only [mul_zero, Nat.sub_zero]
    refine ⟨mem_K_of (x := 0) (β := X ^ n) (by simp) (X_pow_mem_J n), ?_⟩
    exact rep_not_K S (hf.mul hg) (Z := X ^ n) (by simp)
      (mem_J_of_cong hfgM (by omega)) (X_pow_not_mem S n)
  have hφ : 0 < φ := by omega
  set E := Eg M φ n with hEdef
  have hE : E = (n - M) / φ := by simp [hEdef, Eg, hn]
  set m := n - φ * E with hmdef
  have key : φ * E + (n - M) % φ = n - M := by rw [hE]; exact Nat.div_add_mod (n - M) φ
  have hmod := Nat.mod_lt (n - M) hφ
  have hm1 : M ≤ m := by
    rw [hmdef]; generalize φ * E = P at key; generalize (n - M) % φ = r at key hmod; omega
  have hm2 : m < M + φ := by
    rw [hmdef]; generalize φ * E = P at key; generalize (n - M) % φ = r at key hmod; omega
  have hnm : n = φ * E + m := by
    rw [hmdef]; generalize φ * E = P at key; generalize (n - M) % φ = r at key hmod; omega
  have hrepC : g ∣ X ^ n - C (p ^ E) * (U ^ E * X ^ m) := by
    rw [hnm]; exact eis_rep hgU E m
  have hfM' := hfM
  obtain ⟨F, hF⟩ := hfM
  have hXm : (X : O[X]) ^ m = X ^ (m - M) * X ^ M := by rw [← pow_add, Nat.sub_add_cancel hm1]
  constructor
  · obtain ⟨b1, β1, hb1, hβ1⟩ := K_unpack (hB (by omega))
    refine fiber_lower S hf hfg hc0 hgφ (b := C p * β1) (c := U ^ E * X ^ m)
      (σ := -(U ^ E * X ^ (m - M))) (τ := β1 + U ^ E * X ^ (m - M) * F) ?_ hrepC ?_
      (Ideal.mul_mem_left _ _ (X_pow_mem_J m)) ?_
    · refine mem_I_of_dvd ⟨b1, ?_⟩ _
      simp only [C_mul, C_pow, pow_succ] at hb1 ⊢
      linear_combination hb1
    · rw [hXm]; linear_combination (U ^ E * X ^ (m - M)) * hF
    · refine add_mem (J_anti (by omega) hβ1) ?_
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (X_pow_mem_J_le (by omega)))
  · intro hK
    obtain ⟨x, β, hx, hβ⟩ := K_unpack hK
    obtain ⟨c1, hc1⟩ := hrepC
    obtain ⟨z0, hz0⟩ := cancel_dvd S hg E (y := β - U ^ E * X ^ m)
      ⟨c1 - x * f, by linear_combination hc1 - hx⟩
    by_cases hmφ : m < φ
    · have hgJ : g ∈ J p (m + 1) := mem_J_of_cong hgφ (by omega)
      have : U ^ E * X ^ m = β - g * z0 := by linear_combination -hz0
      exact UX_not_mem S hU E m (this ▸ sub_mem hβ (Ideal.mul_mem_right _ _ hgJ))
    · set r := m - φ with hr
      have hXm' : (X : O[X]) ^ m = X ^ φ * X ^ r := by rw [← pow_add]; congr 1; omega
      obtain ⟨V, hV⟩ := hgU
      have hy : β - C p * (U ^ (E + 1) * X ^ r) = g * (z0 + U ^ E * X ^ r * V) := by
        rw [hXm'] at hz0; linear_combination hz0 + (U ^ E * X ^ r) * hV
      set y := z0 + U ^ E * X ^ r * V
      have hgy : g * y ∈ J p (m + 1) := by
        rw [← hy]; exact sub_mem hβ (Ideal.mul_mem_right _ _ (C_p_mem_J _))
      have hyJ : y ∈ J p (r + 1) := by
        obtain ⟨G, hG⟩ := hgφ
        have h1 : X ^ φ * y = g * y - C p * (G * y) := by linear_combination -y * hG
        have h2 : X ^ φ * y ∈ J p (m + 1) := by
          rw [h1]; exact sub_mem hgy (Ideal.mul_mem_right _ _ (C_p_mem_J _))
        rw [mul_comm, mul_X_pow_mem_J_iff (by omega)] at h2
        rwa [show m + 1 - φ = r + 1 by omega] at h2
      obtain ⟨b1, β1, hb1, hβ1⟩ := K_unpack (hB (by omega))
      rw [show m + 1 - φ = r + 1 by omega] at hβ1
      obtain ⟨s, hs⟩ := hfg
      have hf2 : f ∣ C (p ^ (E + 1)) * (β1 - C c0 * y - U ^ (E + 1) * X ^ r) :=
        ⟨x * g + C (p ^ E) * s * y - b1, by
          simp only [C_mul, C_pow, pow_succ] at hb1 hx hy hs ⊢
          linear_combination -hb1 + hx + C p ^ E * hy + (C p ^ E * y) * hs⟩
      obtain ⟨z1, hz1⟩ := cancel_dvd S hf (E + 1) hf2
      have : U ^ (E + 1) * X ^ r = β1 - C c0 * y - f * z1 := by linear_combination -hz1
      refine UX_not_mem S hU (E + 1) r ?_
      rw [this]
      exact sub_mem (sub_mem hβ1 (Ideal.mul_mem_left _ _ hyJ))
        (Ideal.mul_mem_right _ _ (mem_J_of_cong hfM' (by omega)))

end Blocks

section Content

variable {O : Type*} [CommRing O] {p : O}

lemma exact_of_K {h P : O[X]} {e o : ℕ} (hP : P ∈ K p h e o)
    (hP' : P ∉ K p h e (o + 1)) : P ∈ I p h e ∧ P ∉ I p h (e + 1) :=
  ⟨K_le_I h e o hP, fun hI => hP' (I_succ_le_K h e (o + 1) hI)⟩

lemma eis_exact (S : Setting p) {h U : O[X]} {N : ℕ} (hh : h.Monic) (hN : 1 ≤ N)
    (hhN : C p ∣ h - X ^ N) (hhU : h ∣ X ^ N - C p * U) (hU : ¬ p ∣ U.coeff 0)
    (n : ℕ) : X ^ n ∈ I p h (n / N) ∧ X ^ n ∉ I p h (n / N + 1) := by
  obtain ⟨hl, hu⟩ := eis_K S hh hN hhN hhU hU n
  exact exact_of_K hl hu

/-- The smaller factor supplies the order required by the generic step using its relation
`X ^ M = p V`. When the two degrees coincide, the constant term of `V` supplies one more
power of `X` modulo `p`. -/
lemma generic_smaller {f V : O[X]} {M φ n : ℕ} (hM : 1 ≤ M) (hMφ : M ≤ φ)
    (hV : f ∣ X ^ M - C p * V) (hstrict : M < φ ∨ p ∣ V.coeff 0) (hn : M ≤ n) :
    X ^ n ∈ K p f (Eg M φ n + 1) (n - φ * Eg M φ n + 1 - φ) := by
  let E := Eg M φ n
  have hE : E = (n - M) / φ := by simp [E, Eg, Nat.not_lt.mpr hn]
  have hbound : φ * E ≤ n - M := by rw [hE]; exact Nat.mul_div_le _ _
  have hME : M * E ≤ φ * E := Nat.mul_le_mul_right E hMφ
  have hfit : M * (E + 1) ≤ n := by rw [Nat.mul_succ]; omega
  let r := n - M * (E + 1)
  have hnr : n = M * (E + 1) + r := by dsimp [r]; omega
  have hrep := eis_rep hV (E + 1) r
  rw [← hnr] at hrep
  obtain ⟨q, hq⟩ := hrep
  refine mem_K_of (x := q) (β := V ^ (E + 1) * X ^ r) (by linear_combination hq) ?_
  change V ^ (E + 1) * X ^ r ∈ J p (n - φ * E + 1 - φ)
  rcases hstrict with hlt | hzero
  · have hr : n - φ * E + 1 - φ ≤ r := by
      dsimp [r]; rw [Nat.mul_succ]; omega
    exact Ideal.mul_mem_left _ _ (X_pow_mem_J_le hr)
  · have hr : n - φ * E + 1 - φ ≤ r + 1 := by
      dsimp [r]; rw [Nat.mul_succ]; omega
    have hVJ : V ∈ J p 1 := by
      rw [mem_J_iff]
      intro i hi
      have : i = 0 := by omega
      simpa [this] using hzero
    apply J_anti hr
    rw [mul_X_pow_mem_J_iff (Nat.le_succ r), show r + 1 - r = 1 by omega]
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ hVJ

theorem generic_exact (S : Setting p) {f g U V : O[X]} {c0 : O} {M φ n : ℕ}
    (hf : f.Monic) (hg : g.Monic) (hM : 1 ≤ M) (hMφ : M ≤ φ)
    (hfM : C p ∣ f - X ^ M) (hgφ : C p ∣ g - X ^ φ)
    (hfg : f ∣ g - C (p * c0)) (hc0 : ¬ p ∣ c0)
    (hgU : g ∣ X ^ φ - C p * U) (hU : ¬ p ∣ U.coeff 0)
    (hfV : f ∣ X ^ M - C p * V) (hV : M < φ ∨ p ∣ V.coeff 0) :
    X ^ n ∈ I p (f * g) (Eg M φ n) ∧ X ^ n ∉ I p (f * g) (Eg M φ n + 1) := by
  obtain ⟨hl, hu⟩ := generic_step S hf hg hM hMφ hfM hgφ hfg hc0 hgU hU
    (generic_smaller hM hMφ hfV hV)
  exact exact_of_K hl hu

lemma glue_exact_iff (S : Setting p) {f g b c : O[X]} {M φ e n : ℕ} {c0 : O}
    (hf : f.Monic) (hg : g.Monic) (hfM : C p ∣ f - X ^ M) (hgφ : C p ∣ g - X ^ φ)
    (hMφ : M ≤ φ) (hfg : f ∣ g - C (p * c0)) (hc0 : ¬ p ∣ c0)
    (hb : f ∣ X ^ n - C (p ^ e) * b) (hc : g ∣ X ^ n - C (p ^ e) * c) :
    X ^ n ∈ I p (f * g) e ↔ b - c ∈ J p M := by
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := mem_I_iff.1 h
    have hbf : f ∣ b - y := cancel_dvd S hf e (by
      have heq : C (p ^ e) * (b - y) = x * (f * g) - (X ^ n - C (p ^ e) * b) := by
        linear_combination hxy
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right f g) x) hb)
    have hcg : g ∣ c - y := cancel_dvd S hg e (by
      have heq : C (p ^ e) * (c - y) = x * (f * g) - (X ^ n - C (p ^ e) * c) := by
        linear_combination hxy
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left g f) x) hc)
    have hsub : b - c = (b - y) - (c - y) := by ring
    rw [hsub]
    obtain ⟨b', hb'⟩ := hbf
    obtain ⟨c', hc'⟩ := hcg
    rw [hb', hc']
    exact sub_mem (Ideal.mul_mem_right _ _ (mem_J_of_cong hfM le_rfl))
      (Ideal.mul_mem_right _ _ (mem_J_of_cong hgφ hMφ))
  · intro h
    obtain ⟨σ, τ, hbc⟩ := J_to_f hfM h
    have hb' : X ^ n - C (p ^ e) * b ∈ I p f (e + 2) := mem_I_of_dvd hb _
    have hτ : τ ∈ J p (0 - φ) := by rw [Nat.zero_sub]; exact mem_J_zero τ
    have hK : X ^ n ∈ K p (f * g) e 0 :=
      fiber_lower (e := e) (o := 0) (φ := φ) (n := n) S hf hfg hc0 hgφ
        hb' hc hbc (mem_J_zero c) hτ
    exact K_le_I (f * g) e 0 hK

/-- For equal-degree Eisenstein factors, the content can drop by at most one. -/
theorem equal_degree_content (S : Setting p) {f g U V : O[X]} {c0 : O} {M n : ℕ}
    (hf : f.Monic) (hg : g.Monic) (hM : 1 ≤ M)
    (hfM : C p ∣ f - X ^ M) (hgM : C p ∣ g - X ^ M)
    (hfg : f ∣ g - C (p * c0)) (hc0 : ¬ p ∣ c0)
    (hfU : f ∣ X ^ M - C p * U) (hgV : g ∣ X ^ M - C p * V)
    (hV : ¬ p ∣ V.coeff 0) :
    (X ^ n ∈ I p (f * g) (n / M) ↔ (U ^ (n / M) - V ^ (n / M)) * X ^ (n % M) ∈ J p M) ∧
      X ^ n ∈ I p (f * g) (n / M - 1) ∧ X ^ n ∉ I p (f * g) (n / M + 1) := by
  let a := n / M
  let r := n % M
  have hb := eis_rep hfU a r
  have hc := eis_rep hgV a r
  have hnr : M * a + r = n := Nat.div_add_mod n M
  rw [hnr] at hb hc
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_mul]
    exact glue_exact_iff S hf hg hfM hgM le_rfl hfg hc0 hb hc
  · change X ^ n ∈ I p (f * g) (a - 1)
    cases ha : a with
    | zero => exact I_zero (f * g) (X ^ n)
    | succ a' =>
      change X ^ n ∈ I p (f * g) a'
      have hb' : f ∣ X ^ n - C (p ^ a') * (C p * (U ^ a * X ^ r)) := by
        rw [← mul_assoc, ← C_mul, ← pow_succ, ← ha]
        exact hb
      have hc' : g ∣ X ^ n - C (p ^ a') * (C p * (V ^ a * X ^ r)) := by
        rw [← mul_assoc, ← C_mul, ← pow_succ, ← ha]
        exact hc
      refine (glue_exact_iff S hf hg hfM hgM le_rfl hfg hc0 hb' hc').2 ?_
      rw [← mul_sub]
      exact Ideal.mul_mem_right _ _ (C_p_mem_J M)
  · intro h
    exact (eis_exact S hg hM hgM hgV hV n).2 (I_le_of_dvd (dvd_mul_left g f) _ h)

theorem exceptional_exact (S : Setting p) {f g U V : O[X]} {c0 : O} {M n : ℕ}
    (hf : f.Monic) (hg : g.Monic) (hM : 1 ≤ M)
    (hfM : C p ∣ f - X ^ M) (hgM : C p ∣ g - X ^ M)
    (hfg : f ∣ g - C (p * c0)) (hc0 : ¬ p ∣ c0)
    (hfU : f ∣ X ^ M - C p * U) (hgV : g ∣ X ^ M - C p * V) (hV : ¬ p ∣ V.coeff 0)
    (hmatch : (U ^ (n / M) - V ^ (n / M)) * X ^ (n % M) ∈ J p M ↔
      n / M % 6 = 0 ∨ n / M % 6 = 3 ∧ n % M ≥ M / 2) :
    X ^ n ∈ I p (f * g) (EX M n) ∧ X ^ n ∉ I p (f * g) (EX M n + 1) := by
  obtain ⟨hm, hl, hu⟩ := equal_degree_content S hf hg hM hfM hgM hfg hc0 hfU hgV hV
  rw [hmatch] at hm
  unfold EX
  split_ifs with H
  · simpa using And.intro (hm.2 H) hu
  · have hn : n / M ≠ 0 := fun h => H (Or.inl (by rw [h]))
    have he : n / M - 1 + 1 = n / M := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
    simpa only [Nat.add_zero, he] using And.intro hl (fun h => H (hm.1 h))

end Content

theorem exceptional_period (M n : ℕ) (hM : 0 < M) : EX M (n + 6 * M) = EX M n + 6 := by
  have hdiv : (n + 6 * M) / M = n / M + 6 := by
    rw [mul_comm 6 M, Nat.add_mul_div_left n 6 hM]
  have hmod : (n + 6 * M) % M = n % M := Nat.add_mul_mod_self_right n 6 M
  have hsmall : n / M +
      (if n / M % 6 = 0 ∨ n / M % 6 = 3 ∧ n % M ≥ M / 2 then 1 else 0) ≥ 1 := by
    by_cases hn : n / M = 0
    · simp [hn]
    · exact (Nat.pos_of_ne_zero hn).trans_le (Nat.le_add_right _ _)
  unfold EX
  rw [hdiv, hmod]
  have hmod6 : (n / M + 6) % 6 = n / M % 6 := Nat.add_mod_right _ _
  rw [hmod6]
  omega

section Coefficients

private def shifted (N : ℕ) (u v : ℤ) : ℤ[X] := (X - C u) ^ N - C v

private lemma shifted_monic {N : ℕ} (hN : N ≠ 0) (u v : ℤ) : (shifted N u v).Monic := by
  simpa [shifted] using (monic_X_pow_sub_C v hN).comp_X_sub_C u

private lemma mod_X_pow_sub_C {N : ℕ} (hN : 0 < N) (v c : ℤ) (i : ℕ) :
    (C c * X ^ i) %ₘ (X ^ N - C v) = C (c * v ^ (i / N)) * X ^ (i % N) := by
  let h : ℤ[X] := X ^ N - C v
  let R : ℤ[X] := C (c * v ^ (i / N)) * X ^ (i % N)
  have hh : h.Monic := monic_X_pow_sub_C v hN.ne'
  have hr : R.degree < h.degree := by
    dsimp [R, h]
    rw [degree_X_pow_sub_C hN]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 (Nat.mod_lt _ hN))
  have hd : h ∣ C c * X ^ i - R := by
    have hi : (X : ℤ[X]) ^ i = (X ^ N) ^ (i / N) * X ^ (i % N) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have heq : C c * X ^ i - R =
        C c * ((X ^ N) ^ (i / N) - (C v) ^ (i / N)) * X ^ (i % N) := by
      rw [hi]
      dsimp [R]
      rw [C_mul, C_pow]
      ring
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _) _
  have hz := (modByMonic_eq_zero_iff_dvd hh).2 hd
  have hz' := (modByMonicHom h).map_sub (C c * X ^ i) R
  change (C c * X ^ i - R) %ₘ h = (C c * X ^ i) %ₘ h - R %ₘ h at hz'
  rw [hz, (modByMonic_eq_self_iff hh).2 hr] at hz'
  exact sub_eq_zero.1 hz'.symm

lemma remainder_coeff {N : ℕ} (hN : 0 < N) (u v n j : ℕ) :
    (((X + C (u : ℤ)) ^ n) %ₘ (X ^ N - C (v : ℤ))).coeff j = (a N u v n j : ℤ) := by
  rw [add_pow]
  change ((modByMonicHom (X ^ N - C (v : ℤ))) _).coeff j = _
  rw [map_sum, finsetSum_coeff, a, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi : (X : ℤ[X]) ^ i * C (u : ℤ) ^ (n - i) * (n.choose i : ℤ[X]) =
      C ((n.choose i : ℤ) * (u : ℤ) ^ (n - i)) * X ^ i := by
    rw [C_mul, C_pow, map_natCast C (n.choose i)]
    ring
  rw [hi, modByMonicHom_apply, mod_X_pow_sub_C hN, coeff_C_mul_X_pow]
  by_cases h : i % N = j <;> simp [h, eq_comm (a := j)]

private lemma shift_mem {O : Type*} [CommRing O] (p : O) (u v : O) (N n e : ℕ) :
    X ^ n ∈ I p ((X - C u) ^ N - C v) e ↔ (X + C u) ^ n ∈ I p (X ^ N - C v) e := by
  constructor <;> intro h
  · obtain ⟨x, y, hxy⟩ := mem_I_iff.1 h
    have heq := congrArg (compRingHom (X + C u)) hxy
    simp only [map_add, map_sub, map_pow, map_mul, coe_compRingHom_apply, X_comp, C_comp,
      add_sub_cancel_right] at heq
    refine mem_I_iff.2 ⟨x.comp (X + C u), y.comp (X + C u), ?_⟩
    simpa only [C_pow] using heq
  · obtain ⟨x, y, hxy⟩ := mem_I_iff.1 h
    have heq := congrArg (compRingHom (X - C u)) hxy
    simp only [map_add, map_sub, map_pow, map_mul, coe_compRingHom_apply, X_comp, C_comp,
      sub_add_cancel] at heq
    refine mem_I_iff.2 ⟨x.comp (X - C u), y.comp (X - C u), ?_⟩
    simpa only [C_pow] using heq

theorem dvd_D_iff {N : ℕ} (hN : 0 < N) (p u v n e : ℕ) :
    p ^ e ∣ D N u v n ↔ X ^ n ∈ I (p : ℤ) (shifted N u v) e := by
  rw [shifted, shift_mem, mem_I_iff_modByMonic (monic_X_pow_sub_C _ hN.ne'), D, Finset.dvd_gcd_iff]
  simp only [remainder_coeff hN, ← Nat.cast_pow, Int.natCast_dvd_natCast, mem_range]
  constructor
  · intro h j
    by_cases hj : j < N
    · exact h j hj
    · have hz : a N u v n j = 0 := by
        unfold a
        exact sum_eq_zero fun i _ => if_neg (by have := Nat.mod_lt i hN; omega)
      simp [hz]
  · exact fun h j _ => h j

private lemma setting_int {p : ℕ} (hp : p.Prime) : Setting (p : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨fun x h => (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hp.ne_zero), ?_, ?_⟩
  · intro c hc
    have hn : (c : ZMod p) ≠ 0 := fun hz => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 hz)
    obtain ⟨d, hd⟩ := ZMod.intCast_surjective ((c : ZMod p)⁻¹)
    use d
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd (c * d - 1) p]
    simp [hd, hn]
  · exact fun h => hp.not_dvd_one (by exact_mod_cast h)

private lemma map_shifted {N p : ℕ} {u v : ℤ} :
    (shifted N u v).map (Int.castRingHom (ZMod p)) =
      (X - C (u : ZMod p)) ^ N - C (v : ZMod p) := by
  simp [shifted]

private lemma map_shifted_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (u v : ℤ) :
    (shifted (p ^ k) u v).map (Int.castRingHom (ZMod p)) =
      X ^ (p ^ k) + C (((-u) ^ (p ^ k) - v : ℤ) : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [map_shifted, sub_eq_add_neg (X : (ZMod p)[X]), add_pow_char_pow (p := p)]
  rw [add_sub_assoc, ← C_neg, ← C_pow, ← C_sub, Int.cast_sub, Int.cast_pow, Int.cast_neg]

private lemma map_zmod_eq_zero_iff {p : ℕ} {P : ℤ[X]} :
    P.map (Int.castRingHom (ZMod p)) = 0 ↔ C (p : ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have hi := congrArg (fun q : (ZMod p)[X] => q.coeff i) h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using hi)
  · intro h
    ext i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i)

private lemma shifted_mod_eq_X_pow {q N u v n : ℕ} (hq : q.Prime) (hN : 0 < N)
    (hd : q ∣ D N u v n) :
    (X - C (u : ZMod q)) ^ N - C (v : ZMod q) = X ^ N := by
  let : Fact q.Prime := ⟨hq⟩
  have hI := (dvd_D_iff hN q u v n 1).1 (by simpa using hd)
  obtain ⟨a, b, he⟩ := mem_I_iff.1 hI
  let H : (ZMod q)[X] := (X - C (u : ZMod q)) ^ N - C (v : ZMod q)
  have hH : H.Monic := by
    have hm := (shifted_monic hN.ne' (u : ℤ) (v : ℤ)).map (Int.castRingHom (ZMod q))
    rw [map_shifted, Int.cast_natCast, Int.cast_natCast] at hm
    exact hm
  have hdH : H ∣ X ^ n := by
    use a.map (Int.castRingHom (ZMod q))
    have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod q))) he
    simpa [H, map_shifted, mul_comm] using hm
  obtain ⟨i, _, hi⟩ := (_root_.dvd_prime_pow Polynomial.prime_X n).1 hdH
  have heH := eq_of_monic_of_associated hH (monic_X_pow i) hi
  have hdeg : H.natDegree = N := by
    change (((X - C (u : ZMod q)) ^ N - C (v : ZMod q))).natDegree = N
    rw [natDegree_sub_C, (monic_X_sub_C (u : ZMod q)).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hiN : N = i := by simpa [hdeg] using congrArg Polynomial.natDegree heH
  simpa [H, ← hiN] using heH

lemma only_prime_dvd_D {p q k u v n : ℕ} (hp : p.Prime) (hq : q.Prime) (hk : 0 < k)
    (huv : u.Coprime v) (hd : q ∣ D (p ^ k) u v n) : q = p := by
  let : Fact q.Prime := ⟨hq⟩
  have hN : 0 < p ^ k := pow_pos hp.pos _
  have hN' : 1 < p ^ k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    have := pow_pos hp.pos l
    nlinarith [hp.two_le]
  have he := shifted_mod_eq_X_pow hq hN hd
  have hcoef := congrArg (fun F : (ZMod q)[X] => F.coeff (p ^ k - 1)) he
  have hnext := (monic_X_sub_C (u : ZMod q)).nextCoeff_pow (p ^ k)
  have hdeg : ((X - C (u : ZMod q)) ^ (p ^ k)).natDegree = p ^ k := by
    rw [(monic_X_sub_C (u : ZMod q)).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hne : p ^ k - 1 ≠ 0 := by omega
  have hne' : p ^ k - 1 ≠ p ^ k := by omega
  simp only [coeff_sub, coeff_C, if_neg hne, sub_zero, coeff_X_pow, if_neg hne'] at hcoef
  have hmul : ((p ^ k : ℕ) : ZMod q) * (u : ZMod q) = 0 := by
    rw [nextCoeff_X_sub_C, nsmul_eq_mul, mul_neg, nextCoeff, hdeg, if_neg hN.ne', hcoef] at hnext
    exact neg_eq_zero.1 hnext.symm
  rcases mul_eq_zero.1 hmul with hqN | hqu
  · exact Nat.prime_eq_prime_of_dvd_pow hq hp ((ZMod.natCast_eq_zero_iff _ _).1 hqN)
  · have hv := congrArg (fun F : (ZMod q)[X] => F.eval 0) he
    have hqv : (v : ZMod q) = 0 := by
      simpa [hqu, hN.ne'] using hv
    exact False.elim (hq.not_dvd_one (huv.gcd_eq_one ▸
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).1 hqu) ((ZMod.natCast_eq_zero_iff _ _).1 hqv)))

lemma D_prime_power {p k u v n : ℕ} (hp : p.Prime) (hk : 0 < k) (hu : 0 < u)
    (huv : u.Coprime v) : ∃ e, D (p ^ k) u v n = p ^ e := by
  let d := D (p ^ k) u v n
  have hd : d ≠ 0 := by
    intro hz
    have hda : d ∣ a (p ^ k) u v n 0 := Finset.gcd_dvd (mem_range.2 (pow_pos hp.pos _))
    rw [hz, zero_dvd_iff] at hda
    have hle : u ^ n ≤ a (p ^ k) u v n 0 := by
      unfold a
      simpa using (Finset.single_le_sum
        (f := fun i => if i % (p ^ k) = 0 then n.choose i * u ^ (n - i) * v ^ (i / p ^ k) else 0)
        (fun i _ => Nat.zero_le _) (mem_range.2 (Nat.succ_pos n)) :
        (if 0 % (p ^ k) = 0 then n.choose 0 * u ^ (n - 0) * v ^ (0 / p ^ k) else 0) ≤ _)
    exact (pow_pos hu n).ne' (Nat.eq_zero_of_le_zero (hda ▸ hle))
  have hf : d.factorization = Finsupp.single p (d.factorization p) := by
    ext q
    by_cases hqp : q = p
    · simp [hqp]
    · rw [Finsupp.single_eq_of_ne hqp]
      by_contra hq
      have hmem : q ∈ d.primeFactors := by simpa [← Nat.support_factorization] using hq
      have hex := Nat.mem_primeFactors.1 hmem
      exact hqp (only_prime_dvd_D hp hex.1 hk huv hex.2.1)
  exact ⟨d.factorization p, Nat.eq_pow_of_factorization_eq_single hd hf⟩

lemma D_eq_of_content {p k u v n e : ℕ} (hp : p.Prime) (hk : 0 < k) (hu : 0 < u)
    (huv : u.Coprime v) (hl : p ^ e ∣ D (p ^ k) u v n)
    (hh : ¬ p ^ (e + 1) ∣ D (p ^ k) u v n) : D (p ^ k) u v n = p ^ e := by
  obtain ⟨b, hb⟩ := D_prime_power hp hk hu huv (n := n)
  rw [hb] at hl hh ⊢
  have hle : e ≤ b := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hl
  have hlt : ¬ e + 1 ≤ b := fun h => hh (pow_dvd_pow _ h)
  congr 1
  omega

theorem D_eq_one_of_not_dvd {p k u v n : ℕ} (hp : p.Prime) (hk : 0 < k) (hu : 0 < u)
    (huv : u.Coprime v) (hd : ¬ (p : ℤ) ∣ (- (u : ℤ)) ^ (p ^ k) - v) :
    D (p ^ k) u v n = 1 := by
  obtain ⟨e, he⟩ := D_prime_power hp hk hu huv (n := n)
  have hn : ¬ p ∣ D (p ^ k) u v n := by
    intro h
    have hmap := shifted_mod_eq_X_pow hp (pow_pos hp.pos k) h
    have heq := map_shifted_prime_pow hp k (u : ℤ) (v : ℤ)
    rw [map_shifted, Int.cast_natCast, Int.cast_natCast] at heq
    rw [heq] at hmap
    apply hd
    have hzero : C (((-(u : ℤ)) ^ (p ^ k) - v : ℤ) : ZMod p) = 0 :=
      add_left_cancel (hmap.trans (add_zero _).symm)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (C_eq_zero.1 hzero)
  have hz : e = 0 := by
    by_contra h
    apply hn
    rw [he]
    simpa only [pow_one] using pow_dvd_pow p (Nat.pos_of_ne_zero h)
  simp [he, hz]

theorem eisenstein_D_content {p : ℕ} (hp : p.Prime) (k u v n : ℕ)
    (hd : (p : ℤ) ∣ (- (u : ℤ)) ^ (p ^ k) - v)
    (hd' : ¬ (p : ℤ) ^ 2 ∣ (- (u : ℤ)) ^ (p ^ k) - v) :
    p ^ (n / p ^ k) ∣ D (p ^ k) u v n ∧ ¬ p ^ (n / p ^ k + 1) ∣ D (p ^ k) u v n := by
  let h := shifted (p ^ k) u v
  have hN : 0 < p ^ k := pow_pos hp.pos _
  have hmon := shifted_monic hN.ne' (u : ℤ) (v : ℤ)
  have hdiv : C (p : ℤ) ∣ h - X ^ (p ^ k) := by
    rw [← map_zmod_eq_zero_iff, Polynomial.map_sub, Polynomial.map_pow, map_X, map_shifted_prime_pow hp]
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd]
    simp
  have hdiv' := hdiv
  obtain ⟨U, hU⟩ := hdiv'
  have hUn : ¬ (p : ℤ) ∣ (-U).coeff 0 := by
    have heq : (- (u : ℤ)) ^ (p ^ k) - v = p * U.coeff 0 := by
      have he := congrArg (fun q : ℤ[X] => q.eval 0) hU
      have hN0 : p ^ k ≠ 0 := hN.ne'
      simpa [h, shifted, zero_pow hN0, ← coeff_zero_eq_eval_zero] using he
    intro hc
    apply hd'
    rw [coeff_neg, dvd_neg] at hc
    obtain ⟨d, hd⟩ := hc
    refine ⟨d, ?_⟩
    rw [heq, hd]
    ring
  have hrel : h ∣ X ^ (p ^ k) - C (p : ℤ) * (-U) :=
    ⟨1, by linear_combination -hU⟩
  simpa only [dvd_D_iff hN] using eis_exact (setting_int hp) hmon hN hdiv hrel hUn n

theorem D_eq_eisenstein {p k u v n : ℕ} (hp : p.Prime) (hk : 0 < k) (hu : 0 < u)
    (huv : u.Coprime v) (hd : (p : ℤ) ∣ (- (u : ℤ)) ^ (p ^ k) - v)
    (hd' : ¬ (p : ℤ) ^ 2 ∣ (- (u : ℤ)) ^ (p ^ k) - v) :
    D (p ^ k) u v n = p ^ (n / p ^ k) := by
  obtain ⟨hl, hh⟩ := eisenstein_D_content hp k u v n hd hd'
  exact D_eq_of_content hp hk hu huv hl hh

end Coefficients

section Lifting

variable {R : Type*} [CommRing R]

private def binomialTail (x y : R) (p : ℕ) : R :=
  ∑ i ∈ range p, x ^ i * y ^ (p - (i + 1)) * (p.choose (i + 1) : R)

private lemma mul_binomialTail (x y : R) (p : ℕ) :
    x * binomialTail x y p = (x + y) ^ p - y ^ p := by
  rw [binomialTail, Finset.mul_sum, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

private lemma binomialTail_sub_dvd (x y : R) {p : ℕ} (hp : 0 < p) :
    x ∣ binomialTail x y p - (p : R) * y ^ (p - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  unfold binomialTail
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, zero_add, Nat.choose_one_right]
  have he : y ^ (m + 1 - 1) * (↑(m + 1) : R) = (↑(m + 1) : R) * y ^ (m + 1 - 1) :=
    mul_comm _ _
  rw [he, add_sub_cancel_right]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_pow_self x (Nat.succ_ne_zero _)) _) _

private lemma binomialTail_precision {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hy : (p : ℤ) ∣ y) (hy2 : p = 2 → (p : ℤ) ^ 2 ∣ y) :
    (p : ℤ) ^ 2 ∣ binomialTail y x p - (p : ℤ) * x ^ (p - 1) := by
  by_cases htwo : p = 2
  · exact dvd_trans (hy2 htwo) (binomialTail_sub_dvd y x hp.pos)
  · have hthree : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    unfold binomialTail
    rw [show range p = range (m + 2) by rw [hm], Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, one_mul, zero_add, Nat.choose_one_right]
    have hh : x ^ (p - 1) * (p : ℤ) = (p : ℤ) * x ^ (p - 1) := mul_comm _ _
    rw [hh, add_sub_cancel_right]
    apply dvd_add
    · apply Finset.dvd_sum
      intro i _
      have hy' : (p : ℤ) ^ 2 ∣ y ^ (i + 1 + 1) :=
        dvd_trans (pow_dvd_pow _ (by omega)) (pow_dvd_pow_of_dvd hy _)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hy' _) _
    · have hchoose : (p : ℤ) ∣ (p.choose 2 : ℤ) :=
        Int.natCast_dvd_natCast.2 (hp.dvd_choose_self (by decide) (by omega))
      change (p : ℤ) ^ 2 ∣ y ^ 1 * x ^ (p - 2) * (p.choose 2 : ℤ)
      rw [pow_one, pow_two]
      exact mul_dvd_mul (dvd_mul_of_dvd_left hy _) hchoose

private lemma int_pow_approx_step {p : ℕ} (hp : p.Prime) {j : ℕ}
    (hj : 1 ≤ j) (h2 : p = 2 → 2 ≤ j) (x d : ℤ) :
    (p : ℤ) ^ (j + 2) ∣
      (x + (p : ℤ) ^ j * d) ^ p - x ^ p - (p : ℤ) ^ (j + 1) * (x ^ (p - 1) * d) := by
  let y : ℤ := (p : ℤ) ^ j * d
  have heq : (x + y) ^ p - x ^ p - (p : ℤ) ^ (j + 1) * (x ^ (p - 1) * d) =
      y * (binomialTail y x p - (p : ℤ) * x ^ (p - 1)) := by
    rw [mul_sub, mul_binomialTail, add_comm x y, pow_succ]
    dsimp [y]
    ring
  have hpj : (p : ℤ) ∣ (p : ℤ) ^ j := by
    simpa only [pow_one] using pow_dvd_pow (p : ℤ) hj
  have htail := binomialTail_precision (x := x) hp (y := y)
    (dvd_mul_of_dvd_left hpj _)
    (fun h => dvd_mul_of_dvd_left (pow_dvd_pow _ (h2 h)) _)
  change (p : ℤ) ^ (j + 2) ∣ (x + y) ^ p - x ^ p - (p : ℤ) ^ (j + 1) * (x ^ (p - 1) * d)
  rw [heq, pow_add]
  exact mul_dvd_mul (dvd_mul_right _ _) htail

private lemma lift_int_pow {p : ℕ} (hp : p.Prime) {a v : ℤ} {s : ℕ}
    (hs : 1 ≤ s) (h2 : p = 2 → 2 ≤ s) (ha : ¬ (p : ℤ) ∣ a)
    (hv : (p : ℤ) ^ (s + 1) ∣ a ^ p - v) (l : ℕ) :
    ∃ w : ℤ, (p : ℤ) ^ (s + l + 1) ∣ w ^ p - v ∧ (p : ℤ) ^ s ∣ w - a := by
  induction l with
  | zero => exact ⟨a, by simpa using hv, by simp⟩
  | succ l ih =>
    obtain ⟨w, hw, hwa⟩ := ih
    have hwunit : ¬ (p : ℤ) ∣ w := by
      intro hd
      have hps : (p : ℤ) ∣ (p : ℤ) ^ s := by
        simpa only [pow_one] using pow_dvd_pow (p : ℤ) hs
      have hpd : (p : ℤ) ∣ w - a := dvd_trans hps hwa
      exact ha (by simpa using dvd_sub hd hpd)
    obtain ⟨b, hb⟩ := hw
    obtain ⟨c, hc⟩ := (setting_int hp).inv _ (not_dvd_pow (setting_int hp) hwunit (p - 1))
    let d := -b * c
    have hd : (p : ℤ) ∣ b + w ^ (p - 1) * d := by
      have h : b + w ^ (p - 1) * d = -b * (w ^ (p - 1) * c - 1) := by dsimp [d]; ring
      rw [h]
      exact dvd_mul_of_dvd_right hc _
    let j := s + l
    refine ⟨w + (p : ℤ) ^ j * d, ?_, ?_⟩
    · have hstep := int_pow_approx_step hp (j := j) (by dsimp [j]; omega)
        (fun he => by have := h2 he; dsimp [j]; omega) w d
      have hsum : (w + (p : ℤ) ^ j * d) ^ p - v =
          ((w + (p : ℤ) ^ j * d) ^ p - w ^ p - (p : ℤ) ^ (j + 1) * (w ^ (p - 1) * d)) +
            (p : ℤ) ^ (j + 1) * (b + w ^ (p - 1) * d) := by
        change w ^ p - v = (p : ℤ) ^ (j + 1) * b at hb
        linear_combination hb
      change (p : ℤ) ^ (j + 2) ∣ _
      rw [hsum]
      exact dvd_add hstep (by rw [pow_succ]; exact mul_dvd_mul_left _ hd)
    · have heq : w + (p : ℤ) ^ j * d - a = (w - a) + (p : ℤ) ^ j * d := by ring
      rw [heq]
      exact dvd_add hwa (dvd_mul_of_dvd_left (pow_dvd_pow _ (by dsimp [j]; omega)) _)

end Lifting

section GenericPrimePower

private lemma shifted_congruence {p k : ℕ} (hp : p.Prime) {u v : ℤ}
    (hv : (p : ℤ) ∣ (-u) ^ (p ^ k) - v) :
    C (p : ℤ) ∣ shifted (p ^ k) u v - X ^ (p ^ k) := by
  rw [← map_zmod_eq_zero_iff, Polynomial.map_sub, Polynomial.map_pow, map_X,
    map_shifted_prime_pow hp, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hv]
  simp

private lemma relation_of_congruence {R : Type*} [CommRing R] {p : R} {h U : R[X]} {N : ℕ}
    (hU : h - X ^ N = C p * U) : h ∣ X ^ N - C p * (-U) :=
  ⟨1, by linear_combination -hU⟩

private lemma generic_factors {p k : ℕ} (hp : p.Prime) {u w : ℤ}
    (hw : ¬ (p : ℤ) ∣ w)
    (hwd : (p : ℤ) ∣ (-u) ^ (p ^ k) - w)
    (hwd2 : p = 2 → (p : ℤ) ^ 2 ∣ (-u) ^ (p ^ k) - w)
    (n : ℕ) :
    let M := p ^ k
    let L := M * (p - 1)
    X ^ n ∈ I (p : ℤ) (shifted (p ^ (k + 1)) u (w ^ p)) (Eg M L n) ∧
      X ^ n ∉ I (p : ℤ) (shifted (p ^ (k + 1)) u (w ^ p)) (Eg M L n + 1) := by
  let M := p ^ k
  let L := M * (p - 1)
  let f := shifted M u w
  let g : ℤ[X] := binomialTail f (C w) p
  let H := shifted (p ^ (k + 1)) u (w ^ p)
  let : Fact p.Prime := ⟨hp⟩
  have hM : 0 < M := pow_pos hp.pos k
  have hL : M ≤ L := by
    have H : 1 ≤ p - 1 := by have := hp.two_le; omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left M H
  have hML : M + L = p ^ (k + 1) := by
    rw [pow_succ]
    change M + M * (p - 1) = M * p
    rw [Nat.add_comm M, ← Nat.mul_succ]
    change M * (p - 1 + 1) = M * p
    rw [Nat.sub_add_cancel hp.pos]
  have hL0 : L ≠ 0 := (hM.trans_le hL).ne'
  have hprod : f * g = H := by
    have he := mul_binomialTail f (C w) p
    change f * g = (f + C w) ^ p - C w ^ p at he
    rw [show f + C w = (X - C u) ^ M by simp [f, shifted], ← pow_mul, ← C_pow] at he
    simpa [H, shifted, M, pow_succ] using he
  have hf := shifted_monic hM.ne' u w
  have hg : g.Monic := hf.of_mul_monic_left (hprod ▸ shifted_monic (pow_ne_zero _ hp.ne_zero) _ _)
  have hfM : C (p : ℤ) ∣ f - X ^ M := shifted_congruence hp hwd
  have hH : C (p : ℤ) ∣ H - X ^ (M + L) := by
    rw [hML]
    apply shifted_congruence hp
    rw [pow_succ, pow_mul]
    exact dvd_trans hwd (sub_dvd_pow_sub_pow _ _ _)
  let ρ := Int.castRingHom (ZMod p)
  have hfmap : f.map ρ = X ^ M := by
    have he := map_zmod_eq_zero_iff.2 hfM
    apply sub_eq_zero.1
    simpa [ρ, Polynomial.map_sub, Polynomial.map_pow] using he
  have hHmap : H.map ρ = X ^ (M + L) := by
    have he := map_zmod_eq_zero_iff.2 hH
    apply sub_eq_zero.1
    simpa [ρ, Polynomial.map_sub, Polynomial.map_pow] using he
  have hgmap : g.map ρ = X ^ L := by
    have he := congrArg (Polynomial.map ρ) hprod
    rw [Polynomial.map_mul, hfmap, hHmap, pow_add] at he
    exact mul_left_cancel₀ (pow_ne_zero M X_ne_zero) he
  have hgL : C (p : ℤ) ∣ g - X ^ L := by
    apply map_zmod_eq_zero_iff.1
    simp [show (Int.castRingHom (ZMod p)) = ρ from rfl, hgmap]
  have hfg : f ∣ g - C ((p : ℤ) * w ^ (p - 1)) := by
    simpa [g, map_natCast, C_mul, C_pow] using binomialTail_sub_dvd f (C w) hp.pos
  have hfM' := hfM
  have hgL' := hgL
  obtain ⟨F, hF⟩ := hfM'
  obtain ⟨G, hG⟩ := hgL'
  have hF0 : (-u) ^ M - w = (p : ℤ) * F.coeff 0 := by
    have he := congrArg (fun q : ℤ[X] => q.eval 0) hF
    simpa [f, shifted, hM.ne', ← coeff_zero_eq_eval_zero] using he
  have hG0 : binomialTail ((-u) ^ M - w) w p = (p : ℤ) * G.coeff 0 := by
    have he := congrArg (evalRingHom (0 : ℤ)) hG
    have hfe : eval 0 f = (-u) ^ M - w := by simp [f, shifted]
    change evalRingHom 0 (g - X ^ L) = evalRingHom 0 (C (p : ℤ) * G) at he
    rw [map_sub, map_pow, map_mul] at he
    change eval 0 g - eval 0 (X : ℤ[X]) ^ L = eval 0 (C (p : ℤ)) * eval 0 G at he
    simp only [eval_X, zero_pow hL0, sub_zero, eval_C, ← coeff_zero_eq_eval_zero G] at he
    change evalRingHom 0 (binomialTail f (C w) p) = _ at he
    simp only [binomialTail, map_sum, map_mul, map_pow, map_natCast, coe_evalRingHom, hfe, eval_C] at he
    exact he
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hGunit : ¬ (p : ℤ) ∣ (-G).coeff 0 := by
    have h := binomialTail_precision (x := w) hp hwd hwd2
    change (p : ℤ) ^ 2 ∣ binomialTail ((-u) ^ M - w) w p - (p : ℤ) * w ^ (p - 1) at h
    rw [hG0, ← mul_sub, pow_two, mul_dvd_mul_iff_left hp0] at h
    intro hGbad
    rw [coeff_neg, dvd_neg] at hGbad
    exact not_dvd_pow (setting_int hp) hw _ (by simpa using dvd_sub hGbad h)
  have hFcase : M < L ∨ (p : ℤ) ∣ (-F).coeff 0 := by
    by_cases h2 : p = 2
    · right
      have h := hwd2 h2
      change (p : ℤ) ^ 2 ∣ (-u) ^ M - w at h
      rwa [hF0, pow_two, mul_dvd_mul_iff_left hp0, ← dvd_neg, ← coeff_neg] at h
    · left
      change M < M * (p - 1)
      have hlarge : 1 < p - 1 := by have := hp.two_le; omega
      simpa using Nat.mul_lt_mul_of_pos_left hlarge hM
  change X ^ n ∈ I (p : ℤ) H (Eg M L n) ∧ X ^ n ∉ I (p : ℤ) H (Eg M L n + 1)
  rw [← hprod]
  exact generic_exact (setting_int hp) hf hg hM hL hfM hgL hfg
    (not_dvd_pow (setting_int hp) hw _) (relation_of_congruence hG) hGunit
    (relation_of_congruence hF) hFcase

theorem D_eq_generic {p k u v n : ℕ} (hp : p.Prime) (hk : 0 < k) (hu : 0 < u)
    (huv : u.Coprime v) (hd : (p : ℤ) ^ 2 ∣ (- (u : ℤ)) ^ (p ^ k) - v)
    (hd2 : p = 2 → (p : ℤ) ^ 3 ∣ (- (u : ℤ)) ^ (p ^ k) - v) :
    D (p ^ k) u v n = p ^ Eg (p ^ (k - 1)) (p ^ (k - 1) * (p - 1)) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let M := p ^ k
  let A := (-(u : ℤ)) ^ M
  let s := if p = 2 then 2 else 1
  have hT : (p : ℤ) ∣ A ^ p - v := by
    rw [show A ^ p = (-(u : ℤ)) ^ (p ^ (k + 1)) by rw [pow_succ, pow_mul]]
    exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd
  have ha : ¬ (p : ℤ) ∣ A := by
    intro h
    have hu' : p ∣ u := by
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
      have hz : (p : ℤ) ∣ -(u : ℤ) := hp'.dvd_of_dvd_pow (by simpa [A] using h)
      exact Int.natCast_dvd_natCast.1 ((dvd_neg).1 hz)
    have hv' : p ∣ v := Int.natCast_dvd_natCast.1 (by
      simpa using dvd_sub (dvd_pow h hp.ne_zero) hT)
    exact hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hu' hv')
  have hs : 1 ≤ s := by dsimp [s]; split <;> decide
  have hs2 : p = 2 → 2 ≤ s := by intro h; simp [s, h]
  have hinit : (p : ℤ) ^ (s + 1) ∣ A ^ p - v := by
    rw [show A ^ p = (-(u : ℤ)) ^ (p ^ (k + 1)) by rw [pow_succ, pow_mul]]
    by_cases hh : p = 2
    · simpa only [s, if_pos hh] using hd2 hh
    · simpa only [s, if_neg hh] using hd
  obtain ⟨w, hw, hwa⟩ := lift_int_pow hp hs hs2 ha hinit n
  have hps : (p : ℤ) ∣ (p : ℤ) ^ s := by
    simpa only [pow_one] using pow_dvd_pow (p : ℤ) hs
  have hwa' : (p : ℤ) ∣ w - A := dvd_trans hps hwa
  have hwd : (p : ℤ) ∣ A - w := by simpa only [neg_sub] using (dvd_neg.2 hwa')
  have hwd2 : p = 2 → (p : ℤ) ^ 2 ∣ A - w := by
    intro hh
    have h := dvd_trans (pow_dvd_pow (p : ℤ) (hs2 hh)) hwa
    simpa only [neg_sub] using (dvd_neg.2 h)
  have hw' : ¬ (p : ℤ) ∣ w := fun h => ha (by simpa using dvd_sub h hwa')
  obtain ⟨hl, hh⟩ := generic_factors hp hw' hwd hwd2 n
  let E := Eg M (M * (p - 1)) n
  have hE : E ≤ n := by
    unfold E Eg
    split
    · exact Nat.zero_le _
    · exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hchange : C ((p : ℤ) ^ (E + 1)) ∣
      shifted (p ^ (k + 1)) u (w ^ p) - shifted (p ^ (k + 1)) u (v : ℤ) := by
    have he : shifted (p ^ (k + 1)) u (w ^ p) - shifted (p ^ (k + 1)) u (v : ℤ) =
        -C (w ^ p - (v : ℤ)) := by simp [shifted]
    rw [he, dvd_neg]
    exact map_dvd C (dvd_trans (pow_dvd_pow _ (by omega)) hw)
  have hcongr := I_congr hchange
  rw [hcongr] at hh
  have hl' := I_le_of_congr (dvd_trans (C_pow_dvd_C_pow (p := (p : ℤ)) (Nat.le_succ E)) hchange) hl
  apply D_eq_of_content hp (Nat.succ_pos k) hu huv
  · exact (dvd_D_iff (pow_pos hp.pos _) p u v n E).2 hl'
  · exact fun h => hh ((dvd_D_iff (pow_pos hp.pos _) p u v n (E + 1)).1 h)

end GenericPrimePower

section ExceptionalResidues

private lemma cube_root_pow {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 3 = 1) (hne : ω ≠ 1) (a : ℕ) : ω ^ a = 1 ↔ a % 3 = 0 := by
  have he : ω ^ a = ω ^ (a % 3) := by
    calc
      ω ^ a = ω ^ (3 * (a / 3) + a % 3) := congrArg (ω ^ ·) (Nat.div_add_mod a 3).symm
      _ = ω ^ (a % 3) := by rw [pow_add, pow_mul, hω, one_pow, one_mul]
  have hne2 : ω ^ 2 ≠ 1 := by
    intro h
    apply hne
    calc
      ω = ω ^ 2 * ω := by rw [h, one_mul]
      _ = 1 := by rw [← pow_succ, hω]
  rw [he]
  have ha := Nat.mod_lt a (by decide : 0 < 3)
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h | h | h
  · simp [h]
  · simp [h, hne]
  · simp [h, hne2]

private lemma square_zero_binomial {R : Type*} [CommRing R] {z : R} (hz : z ^ 2 = 0)
    (a : ℕ) : (1 + z) ^ a = 1 + (a : R) * z := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (a : R) * hz

private lemma exceptional_residue_test {F : Type*} [Field F] [CharP F 2] {ω : F}
    (hω : ω ^ 2 + ω + 1 = 0) (hne : ω ≠ 1) {M r : ℕ}
    (hM : 0 < M) (hr : r < M) (hm : M = 1 ∨ 2 * (M / 2) = M) (a : ℕ) :
    let Z : F[X] := if M = 1 then 0 else X ^ (M / 2)
    X ^ M ∣ ((C ω + Z) ^ a - (C (ω ^ 2) + Z) ^ a) * X ^ r ↔
      a % 6 = 0 ∨ a % 6 = 3 ∧ M / 2 ≤ r := by
  let Z : F[X] := if M = 1 then 0 else X ^ (M / 2)
  let L : Ideal F[X] := Ideal.span {(X : F[X]) ^ M}
  let π := Ideal.Quotient.mk L
  let z := π Z
  let w := π (C ω)
  have hw3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hw : w ^ 3 = 1 := by
    rw [← map_pow, ← C_pow, hw3, C_1, map_one]
  have hTwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hTwoQ : (2 : F[X] ⧸ L) = 0 := by
    have h := congrArg (fun x : F => π (C x)) hTwo
    simpa only [map_ofNat, map_zero] using h
  have hz : z ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    by_cases h : M = 1
    · simp [Z, h]
    · have H := hm.resolve_left h
      simp only [Z, if_neg h]
      rw [← pow_mul, mul_comm, H]
  have hcoeff : ω ^ 2 + ω = 1 := by
    have h1 : (1 : F) = -1 := by linear_combination hTwo
    rw [h1]
    linear_combination hω
  have hcoefQ : w ^ 2 + w = 1 := by
    have h := congrArg (fun x : F => π (C x)) hcoeff
    simpa only [map_add, map_pow, map_one] using h
  have hdelta : (w * (1 + z)) * (w + z) = w ^ 2 + z := by
    linear_combination w * hz + z * hcoefQ
  have hunit : IsUnit (w + z) := by
    apply isUnit_iff_exists_inv.2
    refine ⟨(w + z) * w, ?_⟩
    linear_combination w * hz + w ^ 2 * z * hTwoQ + hw
  have hJ (P : F[X]) : π P = 0 ↔ X ^ M ∣ P := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  change X ^ M ∣ ((C ω + Z) ^ a - (C (ω ^ 2) + Z) ^ a) * X ^ r ↔ _
  rw [← hJ]
  simp only [map_mul, map_sub, map_pow, map_add]
  change ((w + z) ^ a - (w ^ 2 + z) ^ a) * π (X ^ r) = 0 ↔ _
  rw [← hdelta, mul_pow]
  have he : ((w + z) ^ a - (w * (1 + z)) ^ a * (w + z) ^ a) * π (X ^ r) =
      (w + z) ^ a * ((1 - (w * (1 + z)) ^ a) * π (X ^ r)) := by ring
  rw [he, (hunit.pow a).mul_right_eq_zero]
  rw [mul_pow, square_zero_binomial hz]
  have hmap :
      ((1 - w ^ a * (1 + (a : F[X] ⧸ L) * z)) * π (X ^ r)) =
        π ((1 - C (ω ^ a) * (1 + C (a : F) * Z)) * X ^ r) := by
    simp [w, z, map_natCast]
  rw [hmap, hJ]
  have hchar : (a : F) = ((a % 2 : ℕ) : F) := by
    calc
      (a : F) = ((2 * (a / 2) + a % 2 : ℕ) : F) :=
        congrArg (fun b : ℕ => (b : F)) (Nat.div_add_mod a 2).symm
      _ = _ := by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hTwo, zero_mul, zero_add]
  constructor
  · intro h
    have hconst : ω ^ a = 1 := by
      have h0 := (X_pow_dvd_iff.1 h) (0 + r) (by simpa using hr)
      have hZ0 : Z.coeff 0 = 0 := by
        by_cases h' : M = 1
        · simp [Z, h']
        · have hpos : M / 2 ≠ 0 := by omega
          simp [Z, h', coeff_X_pow, Ne.symm hpos]
      rw [coeff_mul_X_pow, coeff_sub, coeff_one_zero, coeff_C_mul,
        coeff_add, coeff_one_zero, coeff_C_mul, hZ0, mul_zero, add_zero, mul_one, sub_eq_zero] at h0
      exact h0.symm
    have h3 := (cube_root_pow hw3 hne a).1 hconst
    by_cases h2 : a % 2 = 0
    · exact Or.inl (by omega)
    · right
      refine ⟨by omega, ?_⟩
      by_cases h' : M = 1
      · omega
      · have h2' : a % 2 = 1 := by omega
        have hmono : X ^ M ∣ (X : F[X]) ^ (M / 2 + r) := by
          simpa [hconst, hchar, h2', Z, h', ← pow_add] using h
        by_contra! hn
        have hn' : M / 2 + r < M := by omega
        have hbad := (X_pow_dvd_iff.1 hmono) (M / 2 + r) hn'
        simp at hbad
  · intro h
    have h3 : a % 3 = 0 := by rcases h with H | ⟨H, _⟩ <;> omega
    have hconst := (cube_root_pow hw3 hne a).2 h3
    rcases h with h | ⟨h, hmr⟩
    · have h2 : a % 2 = 0 := by omega
      simp [hconst, hchar, h2]
    · have h2 : a % 2 = 1 := by omega
      by_cases h' : M = 1
      · simp [hconst, hchar, h2, Z, h']
      · have H := hm.resolve_left h'
        simpa [hconst, hchar, h2, Z, h', ← pow_add] using
          (pow_dvd_pow (X : F[X]) (show M ≤ M / 2 + r by omega))

end ExceptionalResidues

section QuadraticIntegers

private abbrev W := QuadraticAlgebra ℤ (-1) (-1)
private abbrev F₄ := QuadraticAlgebra (ZMod 2) (-1) (-1)

private instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ -1 + -1 * r) := ⟨by decide⟩

private instance : CharP F₄ 2 where
  cast_eq_zero_iff n := by
    rw [QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, ZMod.natCast_eq_zero_iff]
    simp

private def red : W →+* F₄ where
  toFun x := ⟨(x.re : ZMod 2), (x.im : ZMod 2)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

private lemma red_surj : Function.Surjective red := by
  intro z
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective z.re
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective z.im
  exact ⟨⟨x, y⟩, QuadraticAlgebra.ext hx hy⟩

private lemma red_zero {x : W} : red x = 0 ↔ (2 : W) ∣ x := by
  change red x = 0 ↔ (algebraMap ℤ W 2) ∣ x
  rw [QuadraticAlgebra.algebraMap_dvd_iff]
  change (⟨(x.re : ZMod 2), (x.im : ZMod 2)⟩ : F₄) = 0 ↔ _
  simp [QuadraticAlgebra.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma setting_W : Setting (2 : W) := by
  refine ⟨?_, ?_, fun h => (one_ne_zero : (1 : F₄) ≠ 0) (by simpa using red_zero.2 h)⟩
  · intro x h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    apply QuadraticAlgebra.ext
    · simpa [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] using hre
    · simpa [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] using him
  · intro x hx
    have hn : red x ≠ 0 := fun h => hx (red_zero.1 h)
    obtain ⟨y, hy⟩ := red_surj (red x)⁻¹
    refine ⟨y, red_zero.1 ?_⟩
    simp [hy, hn]

private lemma W_mem_J {P : W[X]} {M : ℕ} : P ∈ J (2 : W) M ↔ X ^ M ∣ P.map red := by
  rw [mem_J_iff, X_pow_dvd_iff]
  simp only [coeff_map, red_zero]

private lemma ω_sq_add : (QuadraticAlgebra.omega : W) ^ 2 + QuadraticAlgebra.omega + 1 = 0 := by
  ext <;> norm_num [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk, QuadraticAlgebra.omega,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma ω_residue_ne_one : red (QuadraticAlgebra.omega : W) ≠ 1 := by
  intro h
  have hi := congrArg QuadraticAlgebra.im h
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) hi

private lemma W_shift_mem {N u v n e : ℕ} (hN : 0 < N) :
    X ^ n ∈ I (2 : W) ((shifted N u v).map (Int.castRingHom W)) e ↔
      2 ^ e ∣ D N u v n := by
  have hmon := shifted_monic hN.ne' (u : ℤ) (v : ℤ)
  rw [dvd_D_iff hN, mem_I_iff_modByMonic (hmon.map _), mem_I_iff_modByMonic hmon]
  rw [← show ((X : ℤ[X]) ^ n).map (Int.castRingHom W) = X ^ n by simp, ← map_modByMonic _ hmon]
  simp only [coeff_map, Int.coe_castRingHom]
  have hd (z : ℤ) : (2 : W) ^ e ∣ (z : W) ↔ (2 : ℤ) ^ e ∣ z := by
    change (algebraMap ℤ W 2) ^ e ∣ algebraMap ℤ W z ↔ _
    rw [← map_pow, QuadraticAlgebra.algebraMap_dvd_iff_dvd]
  simp only [hd, Nat.cast_ofNat]

private lemma square_two_polynomial (u : ℤ) (k : ℕ) :
    ∃ S : ℤ[X], (X - C u) ^ (2 ^ k) = X ^ (2 ^ k) + C ((-u) ^ (2 ^ k)) + C 2 * S ∧
      (S.map (Int.castRingHom (ZMod 2))) =
        if k = 0 then 0 else C (((-u) ^ (2 ^ (k - 1)) : ℤ) : ZMod 2) * X ^ (2 ^ (k - 1)) := by
  cases k with
  | zero => exact ⟨0, by simp [sub_eq_add_neg], by simp⟩
  | succ k =>
    have h := shifted_congruence Nat.prime_two (k := k) (u := u) (v := (-u) ^ (2 ^ k)) (by simp)
    obtain ⟨T, hT⟩ := h
    let M := 2 ^ k
    let A := (-u) ^ M
    let P : ℤ[X] := X ^ M + C A
    have hp : (X - C u) ^ M = P + C 2 * T := by
      dsimp [shifted] at hT
      dsimp [P, A, M]
      linear_combination hT
    let S : ℤ[X] := C A * X ^ M + C 2 * (P * T + T ^ 2)
    refine ⟨S, ?_, ?_⟩
    · rw [pow_succ 2, pow_mul, pow_mul, pow_mul, hp, C_pow]
      dsimp [S, P, A, M]
      simp only [map_ofNat]
      ring
    · simp only [S, M, A, if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, Int.coe_castRingHom, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, C_0, zero_mul, add_zero]

private lemma exceptional_root {A v : ℤ} (hA : ¬ (2 : ℤ) ∣ A)
    (h4 : (2 : ℤ) ^ 2 ∣ A ^ 2 - v) (h8 : ¬ (2 : ℤ) ^ 3 ∣ A ^ 2 - v) (n : ℕ) :
    ∃ l : ℤ, (2 : ℤ) ^ 2 ∣ l - A ∧ (2 : ℤ) ^ (n + 3) ∣ -3 * l ^ 2 - v := by
  have h3 : ¬ (2 : ℤ) ∣ -3 := by decide
  have hA8 : (2 : ℤ) ^ 3 ∣ (-3) * A ^ 2 - v := by
    obtain ⟨b, hb⟩ := h4
    have hb' : ¬ (2 : ℤ) ∣ b := by
      intro hd
      apply h8
      rw [hb, show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one]
      exact mul_dvd_mul_left _ hd
    have hAmod : A % 2 = 1 := by omega
    have hbmod : b % 2 = 1 := by omega
    let c := A / 2
    let d := b / 2
    have hAc : A = 2 * c + 1 := by dsimp [c]; omega
    refine ⟨d - (2 * c ^ 2 + 2 * c), ?_⟩
    have hbc : b = 2 * d + 1 := by dsimp [d]; omega
    calc
      (-3) * A ^ 2 - v = (A ^ 2 - v) - (2 : ℤ) ^ 2 * A ^ 2 := by ring
      _ = _ := by rw [hb, hAc, hbc]; ring
  obtain ⟨d, c, hd⟩ := unit_mod ((setting_int Nat.prime_two).inv (-3) h3) (n + 3)
  have hinit : (2 : ℤ) ^ 3 ∣ A ^ 2 - v * d := by
    have he : A ^ 2 - v * d = d * ((-3) * A ^ 2 - v) - A ^ 2 * ((2 : ℤ) ^ (n + 3) * c) := by
      linear_combination -(A ^ 2) * hd
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hA8 _) (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _)
  obtain ⟨l, hl, hlA⟩ := lift_int_pow Nat.prime_two (s := 2) (by decide) (fun _ => le_rfl) hA hinit n
  refine ⟨l, hlA, ?_⟩
  have he : -3 * l ^ 2 - v = -3 * (l ^ 2 - v * d) + (2 : ℤ) ^ (n + 3) * (v * c) := by
    linear_combination v * hd
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hl) _)
    (dvd_mul_right _ _)

private lemma zmod_two_eq_one {x : ℤ} (hx : ¬ (2 : ℤ) ∣ x) : (x : ZMod 2) = 1 := by
  have h := ZMod.val_lt (x : ZMod 2)
  have hn : (x : ZMod 2).val ≠ 0 := by
    intro hval
    exact hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((ZMod.val_eq_zero _).1 hval))
  apply ZMod.val_injective 2
  rw [ZMod.val_one'' (by decide : 2 ≠ 1)]
  omega

private lemma red_int_one {x : ℤ} (hx : ¬ (2 : ℤ) ∣ x) : red (x : W) = 1 := by
  exact QuadraticAlgebra.ext (zmod_two_eq_one hx) rfl

private lemma exceptional_factors {k : ℕ} (u l : ℤ)
    (hu : ¬ (2 : ℤ) ∣ -(u : ℤ)) (hl : (2 : ℤ) ^ 2 ∣ l - (-u) ^ (2 ^ k)) (n : ℕ) :
    let ω : W := QuadraticAlgebra.omega
    let w := (1 + 2 * ω) * (l : W)
    let H : W[X] := (X - C (u : W)) ^ (2 ^ (k + 1)) - C (w ^ 2)
    X ^ n ∈ I (2 : W) H (EX (2 ^ k) n) ∧
      X ^ n ∉ I (2 : W) H (EX (2 ^ k) n + 1) := by
  let ω : W := QuadraticAlgebra.omega
  let w := (1 + 2 * ω) * (l : W)
  let M := 2 ^ k
  let A := (-u) ^ M
  let P : W[X] := (X - C (u : W)) ^ M
  let f := P - C w
  let g := P + C w
  let H : W[X] := (X - C (u : W)) ^ (2 ^ (k + 1)) - C (w ^ 2)
  let ρ := Int.castRingHom W
  let Z : F₄[X] := if M = 1 then 0 else X ^ (M / 2)
  have hM : 0 < M := pow_pos (by decide) _
  have hA : ¬ (2 : ℤ) ∣ A := not_dvd_pow (setting_int Nat.prime_two) hu M
  have hprod : f * g = H := by
    have hpower : (X - C (u : W)) ^ (2 ^ (k + 1)) = P ^ 2 := by
      rw [pow_succ (2 : ℕ) k, pow_mul]
    calc
      f * g = P ^ 2 - C w ^ 2 := by
        change (P - C w) * (P + C w) = P ^ 2 - C w ^ 2
        rw [sq_sub_sq, mul_comm (P + C w)]
      _ = H := by
        change _ = (X - C (u : W)) ^ (2 ^ (k + 1)) - C (w ^ 2)
        rw [hpower, C_pow]
  have hN0 : (2 ^ (k + 1) : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  have hmon : H.Monic := by
    simpa only [sub_comp, pow_comp, X_comp, C_comp] using
      (monic_X_pow_sub_C (w ^ 2) hN0).comp_X_sub_C (u : W)
  have hf : f.Monic := by
    simpa only [sub_comp, pow_comp, X_comp, C_comp] using
      (monic_X_pow_sub_C w hM.ne').comp_X_sub_C (u : W)
  have hg : g.Monic := hf.of_mul_monic_left (hprod.symm ▸ hmon)
  obtain ⟨d, hd⟩ := hl
  have hdl : l = A + 2 ^ 2 * d := by linear_combination hd
  have hdlW := congrArg ρ hdl
  simp only [map_add, map_mul, map_pow, map_ofNat] at hdlW
  have hodd : ¬ (2 : ℤ) ∣ l := by
    intro he
    rw [hdl] at he
    exact hA (by simpa using dvd_sub he (dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 2 ^ 2) d))
  have hw2 : red w = 1 := by
    change red ((1 + 2 * ω) * (l : W)) = 1
    have h2 : red (2 : W) = 0 := red_zero.2 dvd_rfl
    simp [h2, red_int_one hodd]
  have hfg : f ∣ g - C ((2 : W) * w) := by
    refine ⟨1, ?_⟩
    simp only [f, g, C_mul, mul_one, map_ofNat]
    ring
  have hwunit : ¬ (2 : W) ∣ w := by
    rw [← red_zero, hw2]
    exact one_ne_zero
  obtain ⟨T, hT, hTmap⟩ := square_two_polynomial u k
  have hP : P = X ^ M + C (A : W) + C 2 * T.map ρ := by
    have h := congrArg (Polynomial.map ρ) hT
    simpa only [P, M, A, ρ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_mul, map_X, map_C, Int.coe_castRingHom, Int.cast_ofNat] using h
  have hTmap' : (T.map ρ).map red = Z := by
    let η := algebraMap (ZMod 2) F₄
    have he : red.comp ρ = η.comp (Int.castRingHom (ZMod 2)) := Subsingleton.elim _ _
    rw [Polynomial.map_map, he, ← Polynomial.map_map, hTmap]
    cases k with
    | zero => simp [Z, M]
    | succ k =>
      have hM' : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have ha := zmod_two_eq_one (not_dvd_pow (setting_int Nat.prime_two) hu (2 ^ k))
      simp [Z, M, hM', ha]
  let B : W := -(2 * (d : W) + ω * (l : W))
  let B' : W := (A : W) - B
  have hB : (A : W) - w = 2 * B := by
    dsimp [w, B]
    linear_combination -hdlW
  have hB' : (A : W) + w = 2 * B' := by
    dsimp [B']
    linear_combination -hB
  let U : W[X] := -(T.map ρ + C B)
  let V : W[X] := -(T.map ρ + C B')
  have hfU : f - X ^ M = C (2 : W) * (-U) := by
    dsimp [U, f]
    rw [neg_neg, hP]
    have he := congrArg (C : W →+* W[X]) hB
    simp only [map_sub, map_mul] at he
    linear_combination he
  have hgV : g - X ^ M = C (2 : W) * (-V) := by
    dsimp [V, g]
    rw [neg_neg, hP]
    have he := congrArg (C : W →+* W[X]) hB'
    simp only [map_add, map_mul] at he
    linear_combination he
  have hTwo : (2 : F₄) = 0 := CharP.cast_eq_zero F₄ 2
  have hred2 : red (2 : W) = 0 := red_zero.2 dvd_rfl
  have hchar (x : F₄) : -x = x := by linear_combination -x * hTwo
  have hcharP (P : F₄[X]) : -P = P := by
    apply Polynomial.ext
    intro i
    rw [coeff_neg, hchar]
  have hω : (red ω) ^ 2 + red ω + 1 = 0 := by
    simpa using congrArg red ω_sq_add
  have hω2 : 1 + red ω = (red ω) ^ 2 := by
    have he := hchar ((red ω) ^ 2)
    linear_combination hω + he
  have hBred : red B = red ω := by
    simp only [B, map_neg, map_add, map_mul, hred2, zero_mul, zero_add, red_int_one hodd, mul_one, hchar]
  have hB'red : red B' = (red ω) ^ 2 := by
    change red ((A : W) - B) = _
    rw [map_sub, red_int_one hA, hBred, sub_eq_add_neg, hchar, hω2]
  have hUm : U.map red = C (red ω) + Z := by
    change (-(T.map ρ + C B)).map red = _
    rw [Polynomial.map_neg, Polynomial.map_add, hTmap', map_C, hBred, hcharP, add_comm]
  have hVm : V.map red = C ((red ω) ^ 2) + Z := by
    change (-(T.map ρ + C B')).map red = _
    rw [Polynomial.map_neg, Polynomial.map_add, hTmap', map_C, hB'red, hcharP, add_comm]
  have hVunit : ¬ (2 : W) ∣ V.coeff 0 := by
    rw [← red_zero, ← coeff_map, hVm, coeff_add, coeff_C]
    have hz : Z.coeff 0 = 0 := by
      by_cases h : M = 1
      · simp [Z, h]
      · have hm : M / 2 ≠ 0 := by omega
        simp [Z, h, coeff_X_pow, Ne.symm hm]
    rw [if_pos rfl, hz, add_zero]
    have he : red ω ≠ 0 := by
      intro h
      simp [h] at hω
    exact pow_ne_zero 2 he
  have hmatch : (U ^ (n / M) - V ^ (n / M)) * X ^ (n % M) ∈ J (2 : W) M ↔
      n / M % 6 = 0 ∨ n / M % 6 = 3 ∧ n % M ≥ M / 2 := by
    rw [W_mem_J, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_pow, map_X, hUm, hVm]
    apply exceptional_residue_test hω ω_residue_ne_one hM (Nat.mod_lt _ hM) _ (n / M)
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      change 2 * (2 ^ (k + 1) / 2) = 2 ^ (k + 1)
      rw [pow_succ]
      omega
  change X ^ n ∈ I (2 : W) H (EX M n) ∧ X ^ n ∉ I (2 : W) H (EX M n + 1)
  rw [← hprod]
  exact exceptional_exact setting_W hf hg hM ⟨-U, hfU⟩ ⟨-V, hgV⟩ hfg hwunit
    (by simpa only [neg_neg] using relation_of_congruence hfU)
    (by simpa only [neg_neg] using relation_of_congruence hgV) hVunit hmatch

end QuadraticIntegers

theorem D_eq_exceptional {k u v n : ℕ} (hk : 0 < k) (hu : 0 < u) (huv : u.Coprime v)
    (h4 : (2 : ℤ) ^ 2 ∣ (- (u : ℤ)) ^ (2 ^ k) - v)
    (h8 : ¬ (2 : ℤ) ^ 3 ∣ (- (u : ℤ)) ^ (2 ^ k) - v) :
    D (2 ^ k) u v n = 2 ^ EX (2 ^ (k - 1)) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let A := (-(u : ℤ)) ^ (2 ^ k)
  have hN : 0 < 2 ^ (k + 1) := pow_pos (by decide) _
  have hpow : A ^ 2 = (-(u : ℤ)) ^ (2 ^ (k + 1)) := by
    rw [pow_succ (2 : ℕ) k, pow_mul]
  rw [← hpow] at h4 h8
  have hunit : ¬ (2 : ℤ) ∣ -(u : ℤ) := by
    intro h
    have hu' : 2 ∣ u := Int.natCast_dvd_natCast.1 (dvd_neg.1 h)
    have hA := dvd_pow h (pow_ne_zero k (by decide : 2 ≠ 0))
    have hD : (2 : ℤ) ∣ A ^ 2 - v := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h4
    have hv : 2 ∣ v := Int.natCast_dvd_natCast.1 (by
      simpa [A] using dvd_sub (dvd_pow hA (by decide : 2 ≠ 0)) hD)
    exact Nat.prime_two.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hu' hv)
  obtain ⟨l, hl, hl'⟩ := exceptional_root (not_dvd_pow (setting_int Nat.prime_two) hunit _) h4 h8 n
  obtain ⟨hlo, hhi⟩ := exceptional_factors (u : ℤ) l hunit hl n
  let ω : W := QuadraticAlgebra.omega
  let w : W := (1 + 2 * ω) * (l : W)
  let H : W[X] := (X - C (u : W)) ^ (2 ^ (k + 1)) - C (w ^ 2)
  let H' : W[X] := (shifted (2 ^ (k + 1)) (u : ℤ) (v : ℤ)).map (Int.castRingHom W)
  let E := EX (2 ^ k) n
  have he : E ≤ n := by
    unfold E EX
    have hd := Nat.div_le_self n (2 ^ k)
    split <;> omega
  have hw : w ^ 2 = -3 * (l : W) ^ 2 := by
    dsimp [w, ω]
    linear_combination 4 * (l : W) ^ 2 * ω_sq_add
  have hcongr : C ((2 : W) ^ (E + 1)) ∣ H - H' := by
    have h : (2 : W) ^ (E + 1) ∣ w ^ 2 - (v : W) := by
      rw [hw]
      have hz := map_dvd (Int.castRingHom W) (dvd_trans
        (pow_dvd_pow (2 : ℤ) (show E + 1 ≤ n + 3 by omega)) hl')
      simpa using hz
    have hsub : H - H' = -C (w ^ 2 - (v : W)) := by simp [H, H', shifted]
    rw [hsub]
    exact (dvd_neg).2 (map_dvd C h)
  have hlo' : X ^ n ∈ I (2 : W) H' E :=
    I_le_of_congr (dvd_trans (C_pow_dvd_C_pow (Nat.le_succ E)) hcongr) hlo
  change X ^ n ∉ I (2 : W) H (E + 1) at hhi
  rw [I_congr hcongr] at hhi
  exact D_eq_of_content Nat.prime_two (Nat.succ_pos k) hu huv
    ((W_shift_mem hN).1 hlo') (fun h => hhi ((W_shift_mem hN).2 h))

/-- The valuation truncated at three, assigning a zero input to regime three. -/
def valuationRegime (p : ℕ) (z : ℤ) : ℕ :=
  if ¬ (p : ℤ) ∣ z then 0 else if ¬ (p : ℤ) ^ 2 ∣ z then 1
  else if ¬ (p : ℤ) ^ 3 ∣ z then 2 else 3

/-- The coefficient gcd in prime-power degree. -/
theorem ferdinands_prime_power_gcd {p k u v n : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hu : 0 < u) (huv : u.Coprime v) :
    D (p ^ k) u v n =
      p ^ e_val p k (valuationRegime p ((-(u : ℤ)) ^ (p ^ k) - v)) n := by
  let z := (-(u : ℤ)) ^ (p ^ k) - (v : ℤ)
  by_cases h₁ : (p : ℤ) ∣ z
  · by_cases h₂ : (p : ℤ) ^ 2 ∣ z
    · by_cases h₃ : (p : ℤ) ^ 3 ∣ z
      · simpa [z, valuationRegime, e_val, Eg, h₁, h₂, h₃] using
          (D_eq_generic hp hk hu huv h₂ (fun _ => h₃) (n := n))
      · by_cases htwo : p = 2
        · subst p
          have hr : valuationRegime 2 z = 2 := by
            unfold valuationRegime
            rw [if_neg (not_not.2 h₁), if_neg (not_not.2 h₂), if_pos h₃]
          change D (2 ^ k) u v n = 2 ^ e_val 2 k (valuationRegime 2 z) n
          rw [hr]
          simpa [e_val, EX] using
            (D_eq_exceptional hk hu huv h₂ h₃ (n := n))
        · simpa [z, valuationRegime, e_val, Eg, h₁, h₂, h₃, htwo] using
            (D_eq_generic hp hk hu huv h₂ (fun h => False.elim (htwo h)) (n := n))
    · simpa [z, valuationRegime, e_val, h₁, h₂] using
        (D_eq_eisenstein hp hk hu huv h₁ h₂ (n := n))
  · simpa [z, valuationRegime, e_val, h₁] using
      (D_eq_one_of_not_dvd hp hk hu huv h₁ (n := n))

/-- The exceptional exponent increases by six over a period of three times the degree. -/
theorem ferdinands_exceptional_period {k u v n : ℕ} (hk : 0 < k) (hu : 0 < u)
    (huv : u.Coprime v) (h4 : (2 : ℤ) ^ 2 ∣ (-(u : ℤ)) ^ (2 ^ k) - v)
    (h8 : ¬ (2 : ℤ) ^ 3 ∣ (-(u : ℤ)) ^ (2 ^ k) - v) :
    D (2 ^ k) u v (n + 3 * 2 ^ k) = 2 ^ 6 * D (2 ^ k) u v n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [D_eq_exceptional (Nat.succ_pos k) hu huv h4 h8,
    D_eq_exceptional (Nat.succ_pos k) hu huv h4 h8]
  have he : 3 * 2 ^ (k + 1) = 6 * 2 ^ k := by rw [pow_succ (2 : ℕ) k]; ring
  change 2 ^ EX (2 ^ k) (n + 3 * 2 ^ (k + 1)) = 2 ^ 6 * 2 ^ EX (2 ^ k) n
  rw [he, exceptional_period _ _ (pow_pos (by decide) _), pow_add, mul_comm]

end

end FerdinandsPrimePowerGCD
