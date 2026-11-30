import Mathlib

/-!
# Zhang's Conjecture 3.1 on the logarithmic Eulerian generating function

R. Zhang, *The logarithm of the exponential generating function of Eulerian polynomials*,
Contrib. Discrete Math. 21(1) (2026), 49–59, defines `E_n^A(y)` by
`∑ₙ E_n^A(y) xⁿ / n! = exp (∑_{n ≥ 1} A_n(y) xⁿ / n!)`, where
`A_n(y) = ∑_{σ ∈ S_n} y ^ des σ` is the Eulerian polynomial, and writes
`E_n^A(y) = ∑_k E_n^{A,k} y ^ k`.

> **Conjecture 3.1.** For any `n ≥ 0`, `E_n^{A,1} = u₁(n + 1)`,

where `u₁(n)` is the number of permutations of length `n` with exactly one occurrence of the
pattern `12-3`. Claesson and Mansour (Adv. Appl. Math. 29 (2002), Theorem 4) proved that `u₁`
satisfies `u₁(n + 2) = 2 u₁(n + 1) + ∑_{k < n} C(n, k) (u₁(k + 1) + B_{k + 1})` for `n ≥ -1`
with `u₁(0) = 0`.

## Definitions

* Permutations of `{0, …, n - 1}` are their one-line words, the elements of `words n`
  (the permutations of `List.range n`); `des w` counts the positions `i` with `w i > w (i + 1)`.
* `eulerianPoly n = A_n(y)`; `EAseries = exp (∑_{n ≥ 1} A_n(y) xⁿ / n!)` is built from Mathlib's
  `PowerSeries.exp` and `PowerSeries.subst`; `EA n = E_n^A(y)` and `EA1 n = E_n^{A,1}`.
* `Nat.bell` is Mathlib's Bell number.
* `u1` is defined by the Claesson–Mansour recurrence. `u1Count n` counts the words in `words n`
  with exactly one occurrence of `12-3`; `u1Count_eq_u1_small` checks `u1Count n = u1 n` for
  `n ≤ 6` by computation. The identity `u1Count = u1` for all `n` is Claesson–Mansour's
  Theorem 4 and is not formalized here.

## Main results

* `card_des_zero`, `card_des_one`: the coefficients `A_{n,0} = 1` and `A_{n,1} = 2ⁿ - n - 1`.
* `EA1_eq_bell`: `E_n^{A,1} = B_{n+2} - 2 B_{n+1} - n B_n` for all `n ≥ 0`.
* `u1_succ_eq_bell`: `u₁(n + 1) = B_{n+2} - 2 B_{n+1} - n B_n` for all `n ≥ 0`.
* `zhang_conjecture_3_1`: `E_n^{A,1} = u₁(n + 1)` for all `n ≥ 0`.
-/

open Finset PowerSeries
open scoped Nat

namespace ZhangEulerianLogEGF

/-! ### Descents of words -/

/-- The number of descents of a word: positions `i` with `w i > w (i + 1)`. -/
def des : List ℕ → ℕ
  | a :: b :: t => (if b < a then 1 else 0) + des (b :: t)
  | _ => 0

@[simp] theorem des_nil : des [] = 0 := rfl

@[simp] theorem des_singleton (a : ℕ) : des [a] = 0 := rfl

theorem des_cons_cons (a b : ℕ) (t : List ℕ) :
    des (a :: b :: t) = (if b < a then 1 else 0) + des (b :: t) := rfl

theorem des_eq_zero_iff_isChain : ∀ w : List ℕ, des w = 0 ↔ w.IsChain (· ≤ ·)
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    rw [des_cons_cons, List.isChain_cons_cons, ← des_eq_zero_iff_isChain (b :: t)]
    by_cases h : b < a
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]

theorem des_eq_zero_iff (w : List ℕ) : des w = 0 ↔ w.Pairwise (· ≤ ·) := by
  rw [des_eq_zero_iff_isChain, List.isChain_iff_pairwise]

theorem des_append_le : ∀ u v : List ℕ, des (u ++ v) ≤ des u + 1 + des v
  | [], v => by simp
  | [a], [] => by simp
  | [a], b :: t => by
    rw [List.singleton_append, des_cons_cons, des_singleton]
    split_ifs <;> omega
  | a :: b :: t, v => by
    have := des_append_le (b :: t) v
    rw [List.cons_append] at this
    rw [List.cons_append, List.cons_append, des_cons_cons, des_cons_cons]
    omega

theorem exists_split_of_des_eq_one :
    ∀ w : List ℕ, des w = 1 → ∃ u v, w = u ++ v ∧ des u = 0 ∧ des v = 0
  | [], h => by simp at h
  | [a], h => by simp at h
  | a :: b :: t, h => by
    rw [des_cons_cons] at h
    by_cases hba : b < a
    · rw [if_pos hba] at h
      exact ⟨[a], b :: t, rfl, rfl, by omega⟩
    · rw [if_neg hba, zero_add] at h
      obtain ⟨u, v, huv, hu, hv⟩ := exists_split_of_des_eq_one (b :: t) h
      cases u with
      | nil => simp only [List.nil_append] at huv; rw [← huv] at hv; omega
      | cons c u =>
        rw [List.cons_append, List.cons.injEq] at huv
        obtain ⟨rfl, rfl⟩ := huv
        refine ⟨a :: b :: u, v, rfl, ?_, hv⟩
        rw [des_cons_cons, if_neg hba, hu]

/-- If both halves of two splittings of a word are weakly increasing and the word is not,
the two splittings coincide. -/
theorem split_unique {u v u' v' : List ℕ} (h : u ++ v = u' ++ v')
    (hu : u.Pairwise (· ≤ ·)) (hv : v.Pairwise (· ≤ ·))
    (hu' : u'.Pairwise (· ≤ ·)) (hv' : v'.Pairwise (· ≤ ·))
    (hw : ¬ (u ++ v).Pairwise (· ≤ ·)) : u = u' := by
  have key : ∀ x a y : List ℕ, (x ++ a).Pairwise (· ≤ ·) → (a ++ y).Pairwise (· ≤ ·) →
      a ≠ [] → (x ++ (a ++ y)).Pairwise (· ≤ ·) := by
    intro x a y h1 h2 ha
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil a ha
    rw [List.pairwise_append] at h1 ⊢
    obtain ⟨hx, -, hxa⟩ := h1
    refine ⟨hx, h2, fun p hp q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hxa p hp q hq
    · exact le_trans (hxa p hp z hz) ((List.pairwise_append.1 h2).2.2 z hz q hq)
  rcases List.append_eq_append_iff.1 h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · by_cases ha : a = []
    · simp [ha]
    · exact absurd (key u a v' hu' hv ha) hw
  · by_cases ha : a = []
    · simp [ha]
    · exact absurd (h ▸ key u' a v hu hv' ha) hw

/-! ### Words and Eulerian polynomials -/

/-- The one-line words of the permutations of a finite set `S ⊆ ℕ`. -/
def wordsOf (S : Finset ℕ) : Finset (List ℕ) := S.sort.permutations'.toFinset

/-- The one-line words of the permutations of `{0, …, n - 1}`, i.e. the symmetric group `S_n`. -/
def words (n : ℕ) : Finset (List ℕ) := (List.range n).permutations'.toFinset

theorem words_eq (n : ℕ) : words n = wordsOf (range n) := by
  rw [words, wordsOf, sort_range]

theorem mem_wordsOf {S : Finset ℕ} {w : List ℕ} : w ∈ wordsOf S ↔ w.Nodup ∧ w.toFinset = S := by
  rw [wordsOf, List.mem_toFinset, List.mem_permutations']
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 (sort_nodup _ _), by rw [List.toFinset_eq_of_perm _ _ h, sort_toFinset]⟩
  · rintro ⟨hn, hS⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hn (sort_nodup _ _) (by rw [hS, sort_toFinset])

/-- The Eulerian polynomial `A_n(y) = ∑_{σ ∈ S_n} y ^ des σ`. -/
noncomputable def eulerianPoly (n : ℕ) : Polynomial ℚ := ∑ w ∈ words n, Polynomial.X ^ des w

theorem coeff_eulerianPoly (n k : ℕ) :
    (eulerianPoly n).coeff k = #{w ∈ words n | des w = k} := by
  simp only [eulerianPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext w
  simp [eq_comm]

theorem card_des_zero_of (S : Finset ℕ) : #{w ∈ wordsOf S | des w = 0} = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨S.sort, ?_⟩
  ext w
  simp only [mem_filter, mem_wordsOf, mem_singleton, des_eq_zero_iff]
  constructor
  · rintro ⟨⟨hn, rfl⟩, hp⟩
    exact ((List.toFinset_sort (· ≤ ·) hn).2 hp).symm
  · rintro rfl
    exact ⟨⟨sort_nodup _ _, sort_toFinset _ _⟩, pairwise_sort _ _⟩

/-- `T` is an initial segment of `S`: every element of `T` is at most every element of `S \ T`. -/
def IsInit (S T : Finset ℕ) : Prop := ∀ x ∈ T, ∀ y ∈ S \ T, x ≤ y

instance (S T : Finset ℕ) : Decidable (IsInit S T) := by unfold IsInit; infer_instance

/-- The word listing `T` increasingly, then `S \ T` increasingly. -/
def shuffleWord (S T : Finset ℕ) : List ℕ := T.sort ++ (S \ T).sort

theorem shuffleWord_mem {S T : Finset ℕ} (hT : T ⊆ S) : shuffleWord S T ∈ wordsOf S := by
  rw [mem_wordsOf, shuffleWord, List.nodup_append]
  refine ⟨⟨sort_nodup _ _, sort_nodup _ _, fun a ha b hb => ?_⟩, ?_⟩
  · rw [mem_sort] at ha hb
    rintro rfl
    exact (mem_sdiff.1 hb).2 ha
  · rw [List.toFinset_append, sort_toFinset, sort_toFinset, union_sdiff_of_subset hT]

theorem des_shuffleWord_eq_zero_iff (S T : Finset ℕ) :
    des (shuffleWord S T) = 0 ↔ IsInit S T := by
  rw [des_eq_zero_iff, shuffleWord, List.pairwise_append]
  simp only [pairwise_sort, true_and, mem_sort, IsInit]

theorem des_shuffleWord_le (S T : Finset ℕ) : des (shuffleWord S T) ≤ 1 := by
  have h := des_append_le T.sort (S \ T).sort
  rw [(des_eq_zero_iff _).2 (pairwise_sort _ _), (des_eq_zero_iff _).2 (pairwise_sort _ _)] at h
  simpa [shuffleWord] using h

theorem pairwise_take_drop {L : List ℕ} (hp : L.Pairwise (· ≤ ·)) {k x y : ℕ}
    (hx : x ∈ L.take k) (hy : y ∈ L) (hy' : y ∉ L.take k) : x ≤ y := by
  rw [← List.take_append_drop k L] at hp hy
  rw [List.mem_append] at hy
  exact (List.pairwise_append.1 hp).2.2 x hx y (hy.resolve_left hy')

theorem card_isInit (S : Finset ℕ) : #{T ∈ S.powerset | IsInit S T} = #S + 1 := by
  rw [← card_range (#S + 1)]
  refine card_bij (fun T _ => #T) ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT
    simpa [Nat.lt_succ_iff] using card_le_card hT.1
  · intro T₁ h₁ T₂ h₂ hc
    simp only [mem_filter, mem_powerset] at h₁ h₂
    have sub : ∀ {A B : Finset ℕ}, A ⊆ S → B ⊆ S → IsInit S A → IsInit S B → #A = #B →
        A ⊆ B := by
      intro A B hA hB iA iB hAB x hx
      by_contra hxB
      have hBA : B ⊆ A := by
        intro y hy
        by_contra hyA
        have h1 := iB y hy x (mem_sdiff.2 ⟨hA hx, hxB⟩)
        have h2 := iA x hx y (mem_sdiff.2 ⟨hB hy, hyA⟩)
        exact hxB (le_antisymm h1 h2 ▸ hy)
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hBA, fun h => hxB (h ▸ hx)⟩)
      omega
    exact eq_of_subset_of_card_le (sub h₁.1 h₂.1 h₁.2 h₂.2 hc) (by rw [hc])
  · intro k hk
    rw [mem_range, Nat.lt_succ_iff] at hk
    have hnd : (S.sort.take k).Nodup := (sort_nodup _ _).sublist (List.take_sublist _ _)
    refine ⟨(S.sort.take k).toFinset, ?_, ?_⟩
    · simp only [mem_filter, mem_powerset]
      refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
      · rw [List.mem_toFinset] at hx
        exact (mem_sort _).1 (List.mem_of_mem_take hx)
      · rw [List.mem_toFinset] at hx
        rw [mem_sdiff, List.mem_toFinset] at hy
        exact pairwise_take_drop (pairwise_sort S _) hx ((mem_sort _).2 hy.1) hy.2
    · rw [List.toFinset_card_of_nodup hnd, List.length_take, length_sort]
      omega

theorem card_des_one_of (S : Finset ℕ) :
    #{w ∈ wordsOf S | des w = 1} + (#S + 1) = 2 ^ #S := by
  rw [← card_isInit, ← card_powerset, ← card_filter_add_card_filter_not (s := S.powerset)
    (fun T => IsInit S T), add_comm]
  congr 1
  symm
  refine card_bij (fun T _ => shuffleWord S T) ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT
    refine mem_filter.2 ⟨shuffleWord_mem hT.1, ?_⟩
    have h1 := des_shuffleWord_le S T
    have h0 : des (shuffleWord S T) ≠ 0 := fun h => hT.2 ((des_shuffleWord_eq_zero_iff S T).1 h)
    omega
  · intro T₁ h₁ T₂ h₂ h
    simp only [mem_filter, mem_powerset] at h₁ h₂
    have hw : ¬ (T₁.sort ++ (S \ T₁).sort).Pairwise (· ≤ ·) := by
      rw [← des_eq_zero_iff, ← shuffleWord, des_shuffleWord_eq_zero_iff]
      exact h₁.2
    have := split_unique h (pairwise_sort _ _) (pairwise_sort _ _) (pairwise_sort _ _)
      (pairwise_sort _ _) hw
    rw [← sort_toFinset T₁ (· ≤ ·), this, sort_toFinset]
  · intro w hw
    simp only [mem_filter, mem_wordsOf] at hw
    obtain ⟨⟨hn, hS⟩, h1⟩ := hw
    obtain ⟨u, v, rfl, hu, hv⟩ := exists_split_of_des_eq_one _ h1
    rw [List.nodup_append] at hn
    obtain ⟨hun, hvn, hdis⟩ := hn
    have hsu : u.toFinset.sort = u :=
      (List.toFinset_sort (· ≤ ·) hun).2 ((des_eq_zero_iff _).1 hu)
    have hsd : S \ u.toFinset = v.toFinset := by
      rw [← hS, List.toFinset_append]
      ext x
      simp only [mem_sdiff, mem_union, List.mem_toFinset]
      constructor
      · rintro ⟨hx | hx, hx'⟩
        · exact absurd hx hx'
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, fun hxu => hdis x hxu x hx rfl⟩
    have hsv : (S \ u.toFinset).sort = v := by
      rw [hsd]; exact (List.toFinset_sort (· ≤ ·) hvn).2 ((des_eq_zero_iff _).1 hv)
    have hW : shuffleWord S u.toFinset = u ++ v := by rw [shuffleWord, hsu, hsv]
    refine ⟨u.toFinset, ?_, hW⟩
    simp only [mem_filter, mem_powerset]
    refine ⟨fun x hx => ?_, fun hI => ?_⟩
    · rw [← hS, List.toFinset_append]; exact mem_union_left _ hx
    · rw [← des_shuffleWord_eq_zero_iff, hW] at hI
      omega

/-- `A_{n,0} = 1`. -/
theorem card_des_zero (n : ℕ) : #{w ∈ words n | des w = 0} = 1 := by
  rw [words_eq]; exact card_des_zero_of _

/-- `A_{n,1} = 2ⁿ - n - 1`, in the form `A_{n,1} + n + 1 = 2ⁿ`. -/
theorem card_des_one (n : ℕ) : #{w ∈ words n | des w = 1} + (n + 1) = 2 ^ n := by
  have := card_des_one_of (range n)
  rwa [card_range, ← words_eq] at this

theorem eulerianPoly_coeff_zero (n : ℕ) : (eulerianPoly n).coeff 0 = 1 := by
  rw [coeff_eulerianPoly, card_des_zero, Nat.cast_one]

theorem eulerianPoly_coeff_one (n : ℕ) : (eulerianPoly n).coeff 1 = 2 ^ n - n - 1 := by
  rw [coeff_eulerianPoly]
  have := card_des_one n
  have h : ((#{w ∈ words n | des w = 1} : ℕ) : ℚ) + (n + 1) = 2 ^ n := by exact_mod_cast this
  linarith

/-! ### Exponential generating functions -/

section EGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The exponential generating function `∑ₙ f n xⁿ / n!`. -/
noncomputable def egf (f : ℕ → R) : R⟦X⟧ := PowerSeries.mk fun n => (n ! : ℚ)⁻¹ • f n

theorem coeff_egf (f : ℕ → R) (n : ℕ) : coeff n (egf f) = (n ! : ℚ)⁻¹ • f n := coeff_mk _ _

theorem egf_injective {f g : ℕ → R} (h : egf f = egf g) : f = g := by
  funext n
  have := congrArg (fun p => (n ! : ℚ) • coeff n p) h
  have h0 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  simpa [coeff_egf, smul_inv_smul₀ h0] using this

theorem derivative_egf (f : ℕ → R) : d⁄dX R (egf f) = egf fun n => f (n + 1) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf, mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

theorem egf_mul (f g : ℕ → R) :
    egf f * egf g = egf fun n => ∑ k ∈ range (n + 1), (n.choose k : ℚ) • (f k * g (n - k)) := by
  ext n
  rw [coeff_mul, coeff_egf, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (egf f) * coeff j (egf g)), smul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range, Nat.lt_succ_iff] at hk
  rw [coeff_egf, coeff_egf, smul_mul_smul_comm, smul_smul]
  congr 1
  have := Nat.choose_mul_factorial_mul_factorial hk
  have h1 : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((n - k) ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (n.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  rw [← this, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem egf_add (f g : ℕ → R) : egf (fun n => f n + g n) = egf f + egf g := by
  ext n; simp [coeff_egf, smul_add]

theorem egf_sub (f g : ℕ → R) : egf (fun n => f n - g n) = egf f - egf g := by
  ext n; simp [coeff_egf, smul_sub]

theorem constantCoeff_egf (f : ℕ → R) : constantCoeff (egf f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf]; simp

end EGF

theorem X_mul_egf (f : ℕ → ℚ) : X * egf f = egf fun n => n * f (n - 1) := by
  ext n
  cases n with
  | zero => simp [coeff_egf]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_egf, coeff_egf, smul_eq_mul, smul_eq_mul, Nat.factorial_succ,
      Nat.add_sub_cancel]
    have : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    field_simp

theorem egf_two_mul (f : ℕ → ℚ) : egf (fun n => 2 * f n) = 2 * egf f := by
  ext n
  rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from rfl, coeff_C_mul, coeff_egf, coeff_egf, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Uniqueness for the linear first-order equation `Y' = P Y + Q`. -/
theorem ode_unique {P Q Y Z : ℚ⟦X⟧} (hY : d⁄dX ℚ Y = P * Y + Q) (hZ : d⁄dX ℚ Z = P * Z + Q)
    (h0 : constantCoeff Y = constantCoeff Z) : Y = Z := by
  have hD : d⁄dX ℚ (Y - Z) = P * (Y - Z) := by rw [map_sub, hY, hZ]; ring
  have key : ∀ n, coeff n (Y - Z) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
      | succ m =>
        have h1 := congrArg (coeff m) hD
        rw [coeff_derivative, coeff_mul] at h1
        rw [sum_eq_zero fun p hp => by
          rw [ih p.2 (by have := mem_antidiagonal.1 hp; omega), mul_zero]] at h1
        exact (mul_eq_zero.1 h1).resolve_right (by positivity)
  ext n
  simpa [sub_eq_zero] using key n

/-! ### Zhang's `E_n^A(y)` -/

/-- `∑_{n ≥ 1} A_n(y) xⁿ / n!`. -/
noncomputable def logSeries : (Polynomial ℚ)⟦X⟧ :=
  egf fun n => if n = 0 then 0 else eulerianPoly n

/-- `E^A(x, y) = exp (∑_{n ≥ 1} A_n(y) xⁿ / n!)`. -/
noncomputable def EAseries : (Polynomial ℚ)⟦X⟧ := (exp (Polynomial ℚ)).subst logSeries

/-- `E_n^A(y)`, defined by `∑ₙ E_n^A(y) xⁿ / n! = E^A(x, y)`. -/
noncomputable def EA (n : ℕ) : Polynomial ℚ := (n ! : ℚ) • coeff n EAseries

/-- `E_n^{A,1}`, the coefficient of `y` in `E_n^A(y)`. -/
noncomputable def EA1 (n : ℕ) : ℚ := (EA n).coeff 1

theorem egf_EA : egf EA = EAseries := by
  ext n
  rw [coeff_egf, EA, inv_smul_smul₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]

theorem hasSubst_logSeries : HasSubst logSeries :=
  HasSubst.of_constantCoeff_zero' (by rw [logSeries, constantCoeff_egf, if_pos rfl])

theorem EA_zero : EA 0 = 1 := by
  rw [EA, Nat.factorial_zero, Nat.cast_one, one_smul, EAseries,
    coeff_subst' hasSubst_logSeries, finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
      logSeries, coeff_egf, if_pos rfl, smul_zero, zero_pow hd, smul_zero]

theorem EA_succ (n : ℕ) :
    EA (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) • (EA k * eulerianPoly (n - k + 1)) := by
  have h : d⁄dX (Polynomial ℚ) EAseries = EAseries * egf fun n => eulerianPoly (n + 1) := by
    rw [EAseries, derivative_subst hasSubst_logSeries, derivative_exp, logSeries, derivative_egf]
    simp
  rw [← egf_EA, derivative_egf, egf_mul] at h
  exact congrFun (egf_injective h) n

/-! ### Coefficients of `y⁰` and `y¹` -/

/-- `a n = A_{n,1} = 2ⁿ - n - 1`. -/
def a1 (n : ℕ) : ℚ := 2 ^ n - n - 1

theorem EA_coeff_zero_succ (n : ℕ) :
    (EA (n + 1)).coeff 0 = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * ((EA k).coeff 0 * 1) := by
  rw [EA_succ, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_smul, Polynomial.mul_coeff_zero, eulerianPoly_coeff_zero, smul_eq_mul]

theorem EA_coeff_one_succ (n : ℕ) :
    EA1 (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) *
      ((EA k).coeff 0 * a1 (n - k + 1) + EA1 k * 1) := by
  rw [EA1, EA_succ, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, eulerianPoly_coeff_zero, eulerianPoly_coeff_one, a1, EA1]

/-- `Φ = ∑ B_n xⁿ / n! = exp (eˣ - 1)`. -/
noncomputable def bellEGF : ℚ⟦X⟧ := egf fun n => (Nat.bell n : ℚ)

/-- `eˣ`. -/
noncomputable def expEGF : ℚ⟦X⟧ := egf fun _ => 1

theorem derivative_expEGF : d⁄dX ℚ expEGF = expEGF := derivative_egf _

theorem derivative_bellEGF : d⁄dX ℚ bellEGF = expEGF * bellEGF := by
  rw [bellEGF, expEGF, derivative_egf, egf_mul]
  congr 1
  funext n
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  push_cast
  simp

theorem expEGF_mul_self : expEGF * expEGF = egf fun n => (2 : ℚ) ^ n := by
  rw [expEGF, egf_mul]
  congr 1
  funext n
  simp only [mul_one, smul_eq_mul]
  exact_mod_cast Nat.sum_range_choose n

theorem EA_coeff_zero (n : ℕ) : (EA n).coeff 0 = Nat.bell n := by
  have h := ode_unique (P := expEGF) (Q := 0) (Y := egf fun n => (EA n).coeff 0) (Z := bellEGF)
    (by
      rw [derivative_egf, expEGF, mul_comm, egf_mul, add_zero]
      congr 1; funext n; exact EA_coeff_zero_succ n)
    (by rw [derivative_bellEGF, add_zero])
    (by rw [constantCoeff_egf, bellEGF, constantCoeff_egf, EA_zero]; simp)
  exact congrFun (egf_injective h) n

/-- The common solution `W = Φ · ∑ (2ⁿ - n - 1) xⁿ / n!`. -/
noncomputable def W : ℚ⟦X⟧ := bellEGF * egf a1

theorem derivative_W : d⁄dX ℚ W = expEGF * W + bellEGF * egf fun n => a1 (n + 1) := by
  rw [W, Derivation.leibniz, derivative_bellEGF, derivative_egf, smul_eq_mul, smul_eq_mul]
  ring

theorem constantCoeff_W : constantCoeff W = 0 := by
  rw [W, map_mul, constantCoeff_egf, a1]; simp

theorem egf_EA1 : egf EA1 = W := by
  refine ode_unique (P := expEGF) (Q := bellEGF * egf fun n => a1 (n + 1)) ?_ derivative_W ?_
  · have h : (egf fun n => EA1 (n + 1)) = bellEGF * (egf fun n => a1 (n + 1)) +
        egf EA1 * expEGF := by
      rw [bellEGF, expEGF, egf_mul, egf_mul, ← egf_add]
      congr 1; funext n
      simp only [smul_eq_mul, mul_one]
      rw [EA_coeff_one_succ, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [EA_coeff_zero]; ring
    rw [derivative_egf, h]; ring
  · rw [constantCoeff_W, constantCoeff_egf, EA1, EA_zero, Polynomial.coeff_one]; simp

/-- The coefficients of `W` in closed form. -/
theorem W_eq : W = egf fun n =>
    (Nat.bell (n + 2) : ℚ) - 2 * Nat.bell (n + 1) - n * Nat.bell n := by
  have ha : egf a1 = (expEGF * expEGF - expEGF) - X * expEGF := by
    rw [expEGF_mul_self, expEGF, X_mul_egf, ← egf_sub, ← egf_sub]
    congr 1; funext n; simp only [a1]; ring
  have hd2 : d⁄dX ℚ (d⁄dX ℚ bellEGF) = expEGF * bellEGF + expEGF * expEGF * bellEGF := by
    rw [derivative_bellEGF, Derivation.leibniz, derivative_bellEGF, derivative_expEGF,
      smul_eq_mul, smul_eq_mul]
    ring
  have hW : W = d⁄dX ℚ (d⁄dX ℚ bellEGF) - 2 * d⁄dX ℚ bellEGF - X * d⁄dX ℚ bellEGF := by
    rw [hd2, derivative_bellEGF, W, ha]; ring
  rw [hW, bellEGF, derivative_egf, derivative_egf, X_mul_egf, ← egf_two_mul, ← egf_sub,
    ← egf_sub]
  congr 1; funext n
  cases n <;> simp

/-- `E_n^{A,1} = B_{n+2} - 2 B_{n+1} - n B_n` for all `n ≥ 0`. -/
theorem EA1_eq_bell (n : ℕ) :
    EA1 n = (Nat.bell (n + 2) : ℚ) - 2 * Nat.bell (n + 1) - n * Nat.bell n :=
  congrFun (egf_injective (egf_EA1.trans W_eq)) n

/-! ### Claesson–Mansour's `u₁` -/

/-- `u₁(n)` via Claesson–Mansour's Theorem 4: `u₁(0) = u₁(1) = 0` and
`u₁(n + 2) = 2 u₁(n + 1) + ∑_{k < n} C(n, k) (u₁(k + 1) + B_{k + 1})`. -/
def u1 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 2 * u1 (n + 1) + ∑ k : Fin n, n.choose k * (u1 (k + 1) + Nat.bell (k + 1))
decreasing_by
  all_goals
    try have := Fin.isLt ‹Fin _›
    omega

theorem u1_add_two (n : ℕ) : (u1 (n + 2) : ℚ) =
    2 * u1 (n + 1) + ∑ k ∈ range n, (n.choose k : ℚ) * (u1 (k + 1) + Nat.bell (k + 1)) := by
  rw [u1]
  push_cast
  rw [Finset.sum_range (fun k => (n.choose k : ℚ) * (u1 (k + 1) + Nat.bell (k + 1)))]

theorem egf_u1 : (egf fun n => (u1 (n + 1) : ℚ)) = W := by
  have hU : d⁄dX ℚ (egf fun n => (u1 (n + 1) : ℚ)) =
      (1 + expEGF) * (egf fun n => (u1 (n + 1) : ℚ)) + (expEGF - 1) * (expEGF * bellEGF) := by
    rw [← derivative_bellEGF]
    have e : (egf fun n => (u1 (n + 1 + 1) : ℚ)) =
        2 * (egf fun n => (u1 (n + 1) : ℚ)) +
        ((egf fun n => (u1 (n + 1) : ℚ)) + d⁄dX ℚ bellEGF) * expEGF -
        ((egf fun n => (u1 (n + 1) : ℚ)) + d⁄dX ℚ bellEGF) := by
      rw [bellEGF, derivative_egf, ← egf_add, expEGF, egf_mul, ← egf_two_mul, ← egf_add,
        ← egf_sub]
      congr 1; funext n
      simp only [smul_eq_mul, mul_one]
      show (u1 (n + 2) : ℚ) = _
      rw [u1_add_two, sum_range_succ, Nat.choose_self, Nat.cast_one]
      ring
    rw [derivative_egf, e]; ring
  have hW : d⁄dX ℚ W = (1 + expEGF) * W + (expEGF - 1) * (expEGF * bellEGF) := by
    have hshift : (egf fun n => a1 (n + 1)) = egf a1 + (expEGF * expEGF - expEGF) := by
      rw [expEGF_mul_self, expEGF, ← egf_sub, ← egf_add]
      congr 1; funext n; simp only [a1]; push_cast; ring
    rw [derivative_W, hshift, W]; ring
  refine ode_unique hU hW ?_
  rw [constantCoeff_W, constantCoeff_egf]
  simp [u1]

/-- `u₁(n + 1) = B_{n+2} - 2 B_{n+1} - n B_n` for all `n ≥ 0`. -/
theorem u1_succ_eq_bell (n : ℕ) :
    (u1 (n + 1) : ℚ) = Nat.bell (n + 2) - 2 * Nat.bell (n + 1) - n * Nat.bell n :=
  congrFun (egf_injective (egf_u1.trans W_eq)) n

/-- **Zhang's Conjecture 3.1.** `E_n^{A,1} = u₁(n + 1)` for all `n ≥ 0`. -/
theorem zhang_conjecture_3_1 (n : ℕ) : EA1 n = u1 (n + 1) := by
  rw [EA1_eq_bell, u1_succ_eq_bell]

/-! ### The combinatorial `u₁` for small `n` -/

/-- The number of occurrences of the dashed pattern `12-3` in `w`: pairs of adjacent entries
`w i < w (i + 1)` together with a later entry `w j > w (i + 1)`, `j > i + 1`. -/
def occ123 : List ℕ → ℕ
  | a :: b :: t => (if a < b then (t.filter (b < ·)).length else 0) + occ123 (b :: t)
  | _ => 0

/-- The number of permutations of length `n` with exactly one occurrence of `12-3`. -/
def u1Count (n : ℕ) : ℕ := ((List.range n).permutations'.filter fun w => occ123 w = 1).length

theorem u1Count_small : (List.range 6).map u1Count = [0, 0, 0, 1, 7, 39] := by decide

theorem u1_small : (List.range 6).map u1 = [0, 0, 0, 1, 7, 39] := by decide +kernel

/-- Claesson–Mansour's Theorem 4 for `n ≤ 5`: the recurrence `u1` counts permutations with
exactly one occurrence of `12-3`. -/
theorem u1Count_eq_u1_small (n : ℕ) (hn : n < 6) : u1Count n = u1 n := by
  have h := congrArg (fun l => l[n]?) (u1Count_small.trans u1_small.symm)
  simpa [List.getElem?_map, hn] using h

end ZhangEulerianLogEGF
