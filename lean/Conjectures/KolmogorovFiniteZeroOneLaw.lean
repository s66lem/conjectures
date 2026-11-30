import Mathlib.Computability.PartrecCode
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Kolmogorov 0-1 Law for Complexity Profiles (ARXC-30014 Question 5)

This module gives an unconditional Lean 4 formalization of the affirmative resolution of
Question 5 from A. Romashchenko, A. Shen, and M. Zimand, *27 Open Problems in Kolmogorov
Complexity* (`arXiv:2203.15109v1`, Section 3), together with its mutually independent
`m`-tuple extension, profile-preserving independent copy theorem, and sharp Gacs-Korner
cover-size boundary.

Plain conditional and unconditional Kolmogorov complexity `C U z y` and `C0 U z` are defined
over binary strings `List Bool` for any optimal `Partrec₂` decompressor `U`, and a concrete
universal decompressor `stdUniversal` is constructed directly from `Nat.Partrec.Code.eval`.
-/

namespace KolmogorovFiniteZeroOneLaw

open Encodable Denumerable

/-- Binary strings `{0, 1}^*`. -/
abbrev Str := List Bool

/-! ## Section 1: Logarithmic Bounds, Bijective String-Nat Coding, and Prefix-Free Codes -/

section LogHelpers

lemma log2_pos_of_add_two (n : ℕ) : 1 ≤ Nat.log2 (n + 2) := by
  rw [Nat.le_log2 (by omega)]
  omega

lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.le_log2 (by omega)]
    exact le_trans (Nat.log2_self_le ha) h

lemma log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases hab : a * b = 0
  · simp [hab]
  · have ha : a ≠ 0 := by intro h; simp [h] at hab
    have hb : b ≠ 0 := by intro h; simp [h] at hab
    have h1 : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
    have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
    have h3 : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
      have : a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := Nat.mul_lt_mul'' h1 h2
      rw [← pow_add] at this
      have heq : Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 2 := by omega
      rwa [heq] at this
    have h4 : Nat.log2 (a * b) < Nat.log2 a + Nat.log2 b + 2 := (Nat.log2_lt hab).mpr h3
    omega

lemma log2_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hle : a + b ≤ 2 * max a b := by omega
      have h1 : Nat.log2 (a + b) ≤ Nat.log2 (2 * max a b) := log2_mono hle
      have hmax_pos : 0 < max a b := by omega
      have h2 : Nat.log2 (2 * max a b) = Nat.log2 (max a b) + 1 := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, mul_comm 2 (max a b),
          Nat.log_mul_base (by omega) (by omega)]
      have h3 : Nat.log2 (max a b) ≤ Nat.log2 a + Nat.log2 b := by
        rcases le_total a b with h | h
        · rw [max_eq_right h]; omega
        · rw [max_eq_left h]; omega
      omega

lemma log2_add_const_le (m c : ℕ) :
    Nat.log2 (m + c + 2) ≤ Nat.log2 (m + 2) + Nat.log2 (c + 2) + 1 := by
  have h : m + c + 2 ≤ (m + 2) + (c + 2) := by omega
  exact le_trans (log2_mono h) (log2_add_le (m + 2) (c + 2))

lemma log2_le_self (n : ℕ) : Nat.log2 n ≤ n := by
  by_cases h : n = 0
  · subst h; simp
  · have := Nat.log2_self_le h
    have hpow : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    omega

lemma four_mul_log2_le (x : ℕ) : 4 * Nat.log2 (x + 2) ≤ x + 16 := by
  by_cases hx : x < 16
  · have h1 : Nat.log2 (x + 2) ≤ 4 := by
      have : x + 2 < 2 ^ 5 := by omega
      have := (Nat.log2_lt (by omega : x + 2 ≠ 0)).mpr this
      omega
    omega
  · have hstep : ∀ k : ℕ, 4 * k ≤ 2 ^ k + 12 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        by_cases hk : k < 3
        · interval_cases k <;> simp
        · have h2k : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          rw [pow_succ]
          omega
    have h1 := hstep (Nat.log2 (x + 2))
    have h2 : 2 ^ Nat.log2 (x + 2) ≤ x + 2 := Nat.log2_self_le (by omega)
    omega

lemma log2_ten_mul_le (L : ℕ) : Nat.log2 (10 * L + 2) ≤ L + 4 := by
  have h1 : ∀ k : ℕ, 10 * k + 2 < 2 ^ (k + 5) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have : 10 ≤ 2 ^ (k + 5) := by
        calc 10 ≤ 2 ^ 5 := by norm_num
          _ ≤ 2 ^ (k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]
      omega
  have := (Nat.log2_lt (by omega : 10 * L + 2 ≠ 0)).mpr (h1 L)
  omega

lemma two_pow_le_of_sub_le_log2 {a b s : ℕ} (hs : 1 ≤ s) (h : a ≤ Nat.log2 s + b) :
    2 ^ (a - b) ≤ s := by
  by_cases hab : a ≤ b
  · rw [Nat.sub_eq_zero_of_le hab]; simpa
  · have hsub : a - b ≤ Nat.log2 s := by omega
    calc 2 ^ (a - b) ≤ 2 ^ Nat.log2 s := Nat.pow_le_pow_right (by omega) hsub
      _ ≤ s := Nat.log2_self_le (by omega)

end LogHelpers

section BijectiveCoding

/-- Bijective base-2 encoding of binary strings into `ℕ`.
Strings of length `l` map bijectively onto `[2^l - 1, 2^(l+1) - 1)`. -/
def strToNat : Str → ℕ
  | [] => 0
  | b :: s => 2 * strToNat s + if b then 2 else 1

lemma strToNat_cons_add_one (b : Bool) (s : Str) :
    strToNat (b :: s) + 1 = 2 * (strToNat s + 1) + if b then 1 else 0 := by
  cases b <;> simp [strToNat] <;> omega

lemma strToNat_bounds (s : Str) :
    2 ^ s.length ≤ strToNat s + 1 ∧ strToNat s + 1 < 2 ^ (s.length + 1) := by
  induction s with
  | nil => simp [strToNat]
  | cons b s ih =>
    rw [List.length_cons, strToNat_cons_add_one, pow_succ, pow_succ]
    cases b <;> simp <;> omega

lemma log2_strToNat_add_one (s : Str) : Nat.log2 (strToNat s + 1) = s.length := by
  have ⟨h1, h2⟩ := strToNat_bounds s
  have hge : s.length ≤ Nat.log2 (strToNat s + 1) :=
    (Nat.le_log2 (by omega)).mpr h1
  have hlt : Nat.log2 (strToNat s + 1) < s.length + 1 :=
    (Nat.log2_lt (by omega)).mpr h2
  omega

/-- Inverse of `strToNat`, mapping every `n : ℕ` back to its binary string. -/
def natToStr : ℕ → Str
  | 0 => []
  | n + 1 =>
    have hlt : (n + 2) / 2 - 1 < n + 1 := by omega
    ((n + 2) % 2 == 1) :: natToStr ((n + 2) / 2 - 1)
termination_by n => n

lemma natToStr_strToNat (s : Str) : natToStr (strToNat s) = s := by
  induction s with
  | nil => simp [strToNat, natToStr]
  | cons b s ih =>
    have hpos : 0 < strToNat (b :: s) := by
      cases b <;> simp [strToNat]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : strToNat (b :: s) ≠ 0)
    rw [hm, natToStr]
    have h1 : m + 2 = 2 * (strToNat s + 1) + if b then 1 else 0 := by
      have := strToNat_cons_add_one b s
      omega
    have hmod : ((m + 2) % 2 == 1) = b := by
      rw [h1]; cases b <;> simp
    have hdiv : (m + 2) / 2 - 1 = strToNat s := by
      rw [h1]
      cases b
      · simp
      · simp; omega
    rw [hmod, hdiv, ih]

lemma strToNat_natToStr (n : ℕ) : strToNat (natToStr n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToStr, strToNat]
    | succ m =>
      rw [natToStr]
      have hdiv_eq : (m + 2) / 2 - 1 = m / 2 := by omega
      have hlt : m / 2 < m + 1 := by omega
      have hrec : strToNat (natToStr (m / 2)) = m / 2 := ih _ hlt
      rw [hdiv_eq]
      have hmul := Nat.div_add_mod m 2
      have hmod_eq : (m + 2) % 2 = m % 2 := by omega
      rw [hmod_eq]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · simp [hm0, strToNat, hrec]; omega
      · simp [hm1, strToNat, hrec]; omega

lemma strToNat_injective : Function.Injective strToNat :=
  Function.LeftInverse.injective natToStr_strToNat

lemma natToStr_injective : Function.Injective natToStr :=
  Function.LeftInverse.injective strToNat_natToStr

lemma natToStr_length (n : ℕ) : (natToStr n).length = Nat.log2 (n + 1) := by
  have := log2_strToNat_add_one (natToStr n)
  rw [strToNat_natToStr] at this
  exact this.symm

lemma strToNat_lt_two_pow_succ (s : Str) : strToNat s < 2 ^ (s.length + 1) - 1 := by
  have ⟨_, h2⟩ := strToNat_bounds s
  have : 1 ≤ 2 ^ (s.length + 1) := Nat.one_le_pow _ _ (by omega)
  omega

lemma strToNat_lt_two_pow_of_len_le {s : Str} {b : ℕ} (h : s.length ≤ b) :
    strToNat s < 2 ^ (b + 1) - 1 := by
  have h1 := strToNat_lt_two_pow_succ s
  have h2 : 2 ^ (s.length + 1) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma natToStr_length_le_of_lt {n b : ℕ} (h : n < 2 ^ (b + 1) - 1) :
    (natToStr n).length ≤ b := by
  rw [natToStr_length]
  have h1 : n + 1 < 2 ^ (b + 1) := by
    have : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : Nat.log2 (n + 1) < b + 1 := (Nat.log2_lt (by omega)).mpr h1
  omega

lemma natToStr_length_lt_of_lt {n b : ℕ} (h : n < 2 ^ b - 1) :
    (natToStr n).length < b := by
  rw [natToStr_length]
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
  have h1 : n + 1 < 2 ^ b := by omega
  exact (Nat.log2_lt (by omega)).mpr h1

lemma strToNat_lt_two_pow_of_len_lt {s : Str} {b : ℕ} (h : s.length < b) :
    strToNat s < 2 ^ b - 1 := by
  have h1 := strToNat_lt_two_pow_succ s
  have h2 : 2 ^ (s.length + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
  omega

lemma primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

lemma primrec_strToNat : Primrec strToNat := by
  have h : ∀ s : Str, strToNat s =
      s.foldr (fun b acc => 2 * acc + if b then 2 else 1) 0 := by
    intro s; induction s with
    | nil => rfl
    | cons b s ih => simp [strToNat, ih]
  have hfold : Primrec fun s : Str =>
      s.foldr (fun b acc => 2 * acc + if b then 2 else 1) 0 := by
    refine Primrec.list_foldr (f := id) (g := fun _ => 0)
      (h := fun (_ : Str) (p : Bool × ℕ) => 2 * p.2 + if p.1 then 2 else 1)
      Primrec.id (Primrec.const 0) ?_
    have hbit : Primrec (fun b : Bool => if b then (2 : ℕ) else 1) := Primrec.dom_bool _
    exact Primrec.nat_add.comp
      (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))
      (hbit.comp (Primrec.fst.comp Primrec.snd))
  exact hfold.of_eq fun s => (h s).symm

lemma primrec_natToStr : Primrec natToStr := by
  let step : Unit → List Str → Option Str := fun _ ih =>
    match ih.length with
    | 0 => some []
    | m + 1 =>
      (ih[(m + 2) / 2 - 1]?).map fun s => ((m + 2) % 2 == 1) :: s
  have hstep : Primrec₂ step := by
    let g : (Unit × List Str) × ℕ → Option Str := fun p =>
      (p.1.2[(p.2 + 2) / 2 - 1]?).map fun s => ((p.2 + 2) % 2 == 1) :: s
    have hg : Primrec g := by
      have hidx : Primrec fun p : (Unit × List Str) × ℕ => (p.2 + 2) / 2 - 1 :=
        Primrec.nat_sub.comp
          (Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)) (Primrec.const 2))
          (Primrec.const 1)
      have hget : Primrec fun p : (Unit × List Str) × ℕ => p.1.2[(p.2 + 2) / 2 - 1]? :=
        Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) hidx
      have hbit : Primrec fun p : (Unit × List Str) × ℕ => ((p.2 + 2) % 2 == 1) := by
        have hmod : Primrec fun p : (Unit × List Str) × ℕ => (p.2 + 2) % 2 :=
          Primrec.nat_mod.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)) (Primrec.const 2)
        exact Primrec.beq.comp hmod (Primrec.const 1)
      refine Primrec.option_map hget ?_
      exact (Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd).to₂
    have hcases := Primrec.nat_casesOn (Primrec.list_length.comp Primrec.snd)
      (Primrec.const (some ([] : Str))) hg.to₂
    have hstep' : Primrec fun p : Unit × List Str => step p.1 p.2 :=
      hcases.of_eq fun p => by
        simp only [step]
        cases p.2.length <;> rfl
    exact hstep'.to₂
  have hstrong : Primrec₂ (fun (_ : Unit) (n : ℕ) => natToStr n) := by
    refine Primrec.nat_strong_rec _ hstep fun _ n => ?_
    cases n with
    | zero => simp [step, natToStr]
    | succ m =>
      have hlt : m / 2 < m + 1 := by omega
      simp [step, natToStr, List.getElem?_range hlt]
  exact hstrong.comp (Primrec.const ()) Primrec.id

end BijectiveCoding

section PrefixFreeEncoding

/-- Self-delimiting doubled encoding of a binary string:
`[] ↦ [true]`, `b :: s ↦ false :: b :: doubleCode s`. -/
def doubleCode : Str → Str
  | [] => [true]
  | b :: s => false :: b :: doubleCode s

lemma doubleCode_length (s : Str) : (doubleCode s).length = 2 * s.length + 1 := by
  induction s with
  | nil => simp [doubleCode]
  | cons b s ih => simp [doubleCode, ih]; omega

private def decDoubleStep : Option (Str × Str × Bool) → Option (Str × Str × Bool)
  | none => none
  | some (acc, rem, true) => some (acc, rem, true)
  | some (_, [], false) => none
  | some (acc, true :: rest, false) => some (acc, rest, true)
  | some (_, false :: [], false) => none
  | some (acc, false :: b :: rest, false) => some (b :: acc, rest, false)

/-- Total iterative decoder for `doubleCode`. -/
def decDouble (l : Str) : Option (Str × Str) :=
  match decDoubleStep^[l.length] (some ([], l, false)) with
  | some (acc, rem, true) => some (acc.reverse, rem)
  | _ => none

private lemma decDoubleStep_done (n : ℕ) (acc rem : Str) :
    decDoubleStep^[n] (some (acc, rem, true)) = some (acc, rem, true) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma decDoubleStep_doubleCode (s rest acc : Str) (k : ℕ) (hk : s.length + 1 ≤ k) :
    decDoubleStep^[k] (some (acc, doubleCode s ++ rest, false)) =
      some (s.reverse ++ acc, rest, true) := by
  induction s generalizing acc k with
  | nil =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [Function.iterate_succ_apply]
      simpa [doubleCode, decDoubleStep] using decDoubleStep_done k' acc rest
  | cons b s ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      rw [Function.iterate_succ_apply]
      simp only [doubleCode, List.cons_append, decDoubleStep]
      have hk' : s.length + 1 ≤ k' := by simp at hk; omega
      rw [ih (b :: acc) k' hk']
      simp [List.reverse_cons, List.append_assoc]

lemma decDouble_doubleCode (s rest : Str) :
    decDouble (doubleCode s ++ rest) = some (s, rest) := by
  unfold decDouble
  have hlen : s.length + 1 ≤ (doubleCode s ++ rest).length := by
    rw [List.length_append, doubleCode_length]; omega
  rw [decDoubleStep_doubleCode s rest [] _ hlen]
  simp

private lemma decDoubleStep_none (n : ℕ) : decDoubleStep^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma decDoubleStep_sound :
    ∀ k acc rem acc' rem',
      decDoubleStep^[k] (some (acc, rem, false)) = some (acc', rem', true) →
      ∃ s : Str, acc' = s.reverse ++ acc ∧ rem = doubleCode s ++ rem'
  | 0, _, _, _, _, h => by simp at h
  | k + 1, acc, rem, acc', rem', h => by
    rw [Function.iterate_succ_apply] at h
    match rem with
    | [] => simp [decDoubleStep, decDoubleStep_none] at h
    | true :: r =>
      simp only [decDoubleStep, decDoubleStep_done, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h
      exact ⟨[], by simp, rfl⟩
    | false :: [] => simp [decDoubleStep, decDoubleStep_none] at h
    | false :: b :: r =>
      simp only [decDoubleStep] at h
      obtain ⟨s, hacc, hr⟩ := decDoubleStep_sound k (b :: acc) r acc' rem' h
      exact ⟨b :: s, by simp [hacc, List.reverse_cons, List.append_assoc], by simp [doubleCode, hr]⟩

lemma decDouble_sound {l s rest : Str} (h : decDouble l = some (s, rest)) :
    l = doubleCode s ++ rest := by
  unfold decDouble at h
  cases hst : decDoubleStep^[l.length] (some ([], l, false)) with
  | none => rw [hst] at h; cases h
  | some st =>
    rcases st with ⟨acc', rem', done⟩
    cases done with
    | false => rw [hst] at h; cases h
    | true =>
      rw [hst] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨s', hacc, hl⟩ := decDoubleStep_sound l.length [] l acc' rem' hst
      simp only [List.append_nil] at hacc
      subst hacc
      simpa using hl

lemma primrec_doubleCode : Primrec doubleCode := by
  have h : ∀ s : Str, doubleCode s = s.foldr (fun b acc => false :: b :: acc) [true] := by
    intro s; induction s with
    | nil => rfl
    | cons b s ih => simp [doubleCode, ih]
  have hfold : Primrec fun s : Str => s.foldr (fun b acc => false :: b :: acc) [true] := by
    refine Primrec.list_foldr (f := id) (g := fun _ => [true])
      (h := fun (_ : Str) (p : Bool × Str) => false :: p.1 :: p.2)
      Primrec.id (Primrec.const [true]) ?_
    exact Primrec.list_cons.comp (Primrec.const false)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact hfold.of_eq fun s => (h s).symm

private lemma primrec_decDoubleStep : Primrec decDoubleStep := by
  let stepSome : Str × Str × Bool → Option (Str × Str × Bool) := fun st =>
    cond st.2.2 (some (st.1, st.2.1, true))
      (match st.2.1 with
       | [] => none
       | true :: r1 => some (st.1, r1, true)
       | false :: [] => none
       | false :: b2 :: r2 => some (b2 :: st.1, r2, false))
  have hstepSome : Primrec stepSome := by
    have hrem : Primrec fun st : Str × Str × Bool => st.2.1 := Primrec.fst.comp Primrec.snd
    have hinner2 : Primrec fun q : (Str × Str × Bool) × (Bool × Str) =>
        List.casesOn (motive := fun _ => Option (Str × Str × Bool)) q.2.2 none fun b2 r2 =>
          some (b2 :: q.1.1, r2, false) :=
      Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none)
        (Primrec.option_some.comp
          ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
            ((Primrec.snd.comp Primrec.snd).pair (Primrec.const false)))).to₂
    have hinner1 : Primrec fun q : (Str × Str × Bool) × (Bool × Str) =>
        cond q.2.1 (some (q.1.1, q.2.2, true))
          (List.casesOn q.2.2 (none : Option (Str × Str × Bool)) fun b2 r2 =>
            some (b2 :: q.1.1, r2, false)) :=
      Primrec.cond (Primrec.fst.comp Primrec.snd)
        (Primrec.option_some.comp
          ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.const true))))
        hinner2
    have hfalse := Primrec.list_casesOn hrem (Primrec.const (none : Option (Str × Str × Bool))) hinner1.to₂
    refine (Primrec.cond (Primrec.snd.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.fst.pair (hrem.pair (Primrec.const true))))
      hfalse).of_eq fun st => ?_
    rcases st with ⟨acc, rem, done⟩
    cases done with
    | true => rfl
    | false =>
      cases rem with
      | nil => rfl
      | cons b1 r1 =>
        cases b1 with
        | true => rfl
        | false => cases r1 <;> rfl
  refine (Primrec.option_casesOn Primrec.id (Primrec.const none)
    (hstepSome.comp Primrec.snd).to₂).of_eq fun o => ?_
  cases o with
  | none => rfl
  | some st =>
    rcases st with ⟨acc, rem, done⟩
    cases done with
    | true => rfl
    | false =>
      cases rem with
      | nil => rfl
      | cons b1 r1 =>
        cases b1 with
        | true => rfl
        | false => cases r1 <;> rfl

lemma primrec_decDouble : Primrec decDouble := by
  have hiter : Primrec fun l : Str =>
      decDoubleStep^[l.length] (some (([], l, false) : Str × Str × Bool)) :=
    Primrec.nat_iterate Primrec.list_length
      (Primrec.option_some.comp ((Primrec.const []).pair (Primrec.id.pair (Primrec.const false))))
      (primrec_decDoubleStep.comp Primrec.snd)
  let g : Str → Option (Str × Str) := fun l =>
    Option.casesOn (decDoubleStep^[l.length] (some ([], l, false))) none fun st =>
      cond st.2.2 (some (st.1.reverse, st.2.1)) none
  have hg : Primrec g := by
    refine Primrec.option_casesOn hiter (Primrec.const none) ?_
    exact Primrec.cond (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.option_some.comp
        ((Primrec.list_reverse.comp (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.const none)
  refine hg.of_eq fun l => ?_
  simp only [g, decDouble]
  cases decDoubleStep^[l.length] (some ([], l, false)) with
  | none => rfl
  | some st =>
    rcases st with ⟨acc, rem, done⟩
    cases done <;> rfl

/-- Prefix-free encoding of natural numbers. -/
def encNat (m : ℕ) : Str := doubleCode (natToStr m)

/-- Decoder for `encNat`, returning `(m, remaining_bits)`. -/
def decNat (l : Str) : Option (ℕ × Str) :=
  (decDouble l).map fun p => (strToNat p.1, p.2)

lemma decNat_encNat (m : ℕ) (rest : Str) : decNat (encNat m ++ rest) = some (m, rest) := by
  simp [decNat, encNat, decDouble_doubleCode, strToNat_natToStr]

lemma encNat_length (m : ℕ) : (encNat m).length = 2 * Nat.log2 (m + 1) + 1 := by
  rw [encNat, doubleCode_length, natToStr_length]

lemma encNat_length_le (m : ℕ) : (encNat m).length ≤ 2 * Nat.log2 (m + 2) + 1 := by
  rw [encNat_length]
  have := log2_mono (by omega : m + 1 ≤ m + 2)
  omega

lemma primrec_encNat : Primrec encNat := primrec_doubleCode.comp primrec_natToStr

lemma primrec_decNat : Primrec decNat :=
  Primrec.option_map primrec_decDouble
    ((primrec_strToNat.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

/-- Prefix-free encoding of a binary string: `encNat s.length ++ s`. -/
def encStr (s : Str) : Str := encNat s.length ++ s

/-- Decoder for `encStr`, returning `(s, remaining_bits)`. -/
def decStr (l : Str) : Option (Str × Str) :=
  (decNat l).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

lemma decStr_encStr (s rest : Str) : decStr (encStr s ++ rest) = some (s, rest) := by
  simp [decStr, encStr, List.append_assoc, decNat_encNat]

lemma encStr_length (s : Str) : (encStr s).length = s.length + 2 * Nat.log2 (s.length + 1) + 1 := by
  rw [encStr, List.length_append, encNat_length]; omega

lemma encStr_length_le (s : Str) :
    (encStr s).length ≤ s.length + 2 * Nat.log2 (s.length + 2) + 1 := by
  rw [encStr_length]
  have := log2_mono (by omega : s.length + 1 ≤ s.length + 2)
  omega

lemma primrec_encStr : Primrec encStr :=
  Primrec.list_append.comp (primrec_encNat.comp Primrec.list_length) Primrec.id

lemma primrec_decStr : Primrec decStr := by
  refine Primrec.option_bind primrec_decNat ?_
  have hle : PrimrecPred fun p : Str × (ℕ × Str) => p.2.1 ≤ p.2.2.length :=
    Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
  refine Primrec.ite hle
    (Primrec.option_some.comp
      ((Primrec.list_take.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).pair
       (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
    (Primrec.const none)

/-- Computable injective pairing on binary strings. -/
def pairStr (a b : Str) : Str := encStr a ++ b

/-- Decoder for `pairStr`. -/
def unpairStr (l : Str) : Option (Str × Str) := decStr l

lemma unpairStr_pairStr (a b : Str) : unpairStr (pairStr a b) = some (a, b) :=
  decStr_encStr a b

lemma decNat_sound {l rest : Str} {m : ℕ} (h : decNat l = some (m, rest)) :
    l = encNat m ++ rest := by
  simp only [decNat, Option.map_eq_some_iff] at h
  obtain ⟨⟨s, r⟩, hd, hp⟩ := h
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  simpa [encNat, natToStr_strToNat] using decDouble_sound hd

lemma unpairStr_sound {l a b : Str} (h : unpairStr l = some (a, b)) :
    l = pairStr a b := by
  simp only [unpairStr, decStr, Option.bind_eq_some_iff] at h
  obtain ⟨⟨len, rest⟩, hdn, hite⟩ := h
  split_ifs at hite with hle
  simp only [Option.some.injEq, Prod.mk.injEq] at hite
  obtain ⟨rfl, rfl⟩ := hite
  have hl := decNat_sound hdn
  have hlen : (rest.take len).length = len := by simp [hle]
  rw [pairStr, encStr, hlen, List.append_assoc, List.take_append_drop]
  exact hl

lemma pairStr_injective {a₁ b₁ a₂ b₂ : Str} (h : pairStr a₁ b₁ = pairStr a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have := congrArg unpairStr h
  simpa [unpairStr_pairStr] using this

lemma primrec₂_pairStr : Primrec₂ pairStr :=
  Primrec.list_append.comp (primrec_encStr.comp Primrec.fst) Primrec.snd

lemma primrec_unpairStr : Primrec unpairStr := primrec_decStr

/-- Prefix-free encoding of a list of natural numbers (given fixed arity on decoding). -/
def encNatList : List ℕ → Str
  | [] => []
  | m :: ms => encNat m ++ encNatList ms

/-- Decode `r` natural numbers followed by a remainder string. -/
def decNatList : ℕ → Str → Option (List ℕ × Str)
  | 0, s => some ([], s)
  | r + 1, s =>
    (decNat s).bind fun p =>
      (decNatList r p.2).map fun q => (p.1 :: q.1, q.2)

lemma decNatList_encNatList (ms : List ℕ) (rest : Str) :
    decNatList ms.length (encNatList ms ++ rest) = some (ms, rest) := by
  induction ms with
  | nil => simp [encNatList, decNatList]
  | cons m ms ih =>
    simp [encNatList, decNatList, List.append_assoc, decNat_encNat, ih]

lemma encNatList_length_le (ms : List ℕ) (M : ℕ) (hM : ∀ x ∈ ms, x ≤ M) :
    (encNatList ms).length ≤ ms.length * (2 * Nat.log2 (M + 2) + 1) := by
  induction ms with
  | nil => simp [encNatList]
  | cons m ms ih =>
    simp only [encNatList, List.length_append, List.length_cons]
    have hm : m ≤ M := hM m (by simp)
    have h1 : (encNat m).length ≤ 2 * Nat.log2 (M + 2) + 1 := by
      calc (encNat m).length ≤ 2 * Nat.log2 (m + 2) + 1 := encNat_length_le m
        _ ≤ 2 * Nat.log2 (M + 2) + 1 := by
          have := log2_mono (by omega : m + 2 ≤ M + 2); omega
    have h2 := ih (fun x hx => hM x (by simp [hx]))
    nlinarith

lemma primrec_encNatList : Primrec encNatList := by
  have h : ∀ ms : List ℕ, encNatList ms = ms.foldr (fun m acc => encNat m ++ acc) [] := by
    intro ms; induction ms with
    | nil => rfl
    | cons m ms ih => simp [encNatList, ih]
  have hfold : Primrec fun ms : List ℕ => ms.foldr (fun m acc => encNat m ++ acc) [] := by
    refine Primrec.list_foldr (f := id) (g := fun _ => ([] : Str))
      (h := fun (_ : List ℕ) (p : ℕ × Str) => encNat p.1 ++ p.2)
      Primrec.id (Primrec.const []) ?_
    exact Primrec.list_append.comp (primrec_encNat.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact hfold.of_eq fun ms => (h ms).symm

lemma primrec_decNatList (r : ℕ) : Primrec (decNatList r) := by
  induction r with
  | zero => exact Primrec.option_some.comp ((Primrec.const []).pair Primrec.id)
  | succ r ih =>
    refine Primrec.option_bind primrec_decNat ?_
    refine Primrec.option_map (ih.comp (Primrec.snd.comp Primrec.snd)) ?_
    exact (Primrec.list_cons.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)

/-- Canonical encoding of a list of binary strings so that singletons are unboxed
(`encodeList [a] = a`) and pairs match `pairStr` (`encodeList [a, b] = pairStr a b`). -/
def encodeList : List Str → Str
  | [] => []
  | [a] => a
  | a :: b :: rest => pairStr a (encodeList (b :: rest))

/-- Decoder for `encodeList` at known arity `r`. -/
def decodeList : ℕ → Str → Option (List Str)
  | 0, [] => some []
  | 0, _ :: _ => none
  | 1, a => some [a]
  | r + 2, s =>
    (unpairStr s).bind fun p =>
      (decodeList (r + 1) p.2).map fun tl => p.1 :: tl

lemma decodeList_encodeList (l : List Str) : decodeList l.length (encodeList l) = some l := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [List.length_cons, encodeList, decodeList, unpairStr_pairStr, Option.bind_some]
    have ih := decodeList_encodeList (b :: rest)
    simp only [List.length_cons] at ih
    rw [ih]
    rfl

lemma decodeList_sound : ∀ {r : ℕ} {s : Str} {l : List Str},
    decodeList r s = some l → l.length = r ∧ s = encodeList l
  | 0, [], l, h => by simp [decodeList] at h; subst h; exact ⟨rfl, rfl⟩
  | 0, _ :: _, _, h => by simp [decodeList] at h
  | 1, a, l, h => by simp [decodeList] at h; subst h; exact ⟨rfl, rfl⟩
  | r + 2, s, l, h => by
    simp only [decodeList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨a, rest⟩, hunp, tl, hdec, rfl⟩ := h
    obtain ⟨hlen, hrest⟩ := decodeList_sound hdec
    have htl_ne : tl ≠ [] := by intro he; rw [he] at hlen; simp at hlen
    obtain ⟨b, tl', rfl⟩ := List.exists_cons_of_ne_nil htl_ne
    refine ⟨by simp [hlen], ?_⟩
    rw [encodeList, ← hrest]
    exact unpairStr_sound hunp

lemma encodeList_injective_of_length {l₁ l₂ : List Str} (hlen : l₁.length = l₂.length)
    (heq : encodeList l₁ = encodeList l₂) : l₁ = l₂ := by
  have h1 := decodeList_encodeList l₁
  have h2 := decodeList_encodeList l₂
  rw [hlen, heq] at h1
  rw [h1] at h2
  exact Option.some_injective _ h2

lemma primrec_encodeList : Primrec encodeList := by
  let f : List Str → Str := fun l =>
    List.recOn l [] fun a tl ih =>
      List.casesOn tl a fun _ _ => pairStr a ih
  have hf : Primrec f := by
    refine Primrec.list_rec (f := id) (g := fun _ => ([] : Str))
      (h := fun (_ : List Str) (p : Str × List Str × Str) =>
        List.casesOn p.2.1 p.1 fun _ _ => pairStr p.1 p.2.2)
      Primrec.id (Primrec.const []) ?_
    have ha : Primrec fun p : List Str × Str × List Str × Str => p.2.1 :=
      Primrec.fst.comp Primrec.snd
    have htl : Primrec fun p : List Str × Str × List Str × Str => p.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hih : Primrec fun p : List Str × Str × List Str × Str => p.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_casesOn htl ha
      (primrec₂_pairStr.comp (ha.comp Primrec.fst) (hih.comp Primrec.fst)).to₂
  refine hf.of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      change pairStr a (f (b :: rest)) = pairStr a (encodeList (b :: rest))
      rw [ih]

lemma primrec_decodeList (r : ℕ) : Primrec (decodeList r) := by
  induction r with
  | zero =>
    let g : Str → Option (List Str) := fun s =>
      List.casesOn s (some []) fun _ _ => none
    have hg : Primrec g :=
      Primrec.list_casesOn (f := id) (g := fun _ => some ([] : List Str))
        (h := fun (_ : Str) (_ : Bool × Str) => (none : Option (List Str)))
        Primrec.id (Primrec.const (some [])) (Primrec.const none)
    exact hg.of_eq fun s => by cases s <;> rfl
  | succ r ih =>
    cases r with
    | zero =>
      exact Primrec.option_some.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))
    | succ r' =>
      refine Primrec.option_bind primrec_unpairStr ?_
      refine Primrec.option_map (ih.comp (Primrec.snd.comp Primrec.snd)) ?_
      exact Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd

/-- Encode a fixed-arity `r`-tuple of strings. -/
def encodeTuple {r : ℕ} (u : Fin r → Str) : Str :=
  encodeList (List.ofFn u)

/-- Sub-tuple of `u : Fin r → Str` restricted to a subset `I : Finset (Fin r)` in ascending order. -/
def subtuple {r : ℕ} (u : Fin r → Str) (I : Finset (Fin r)) : Str :=
  encodeList ((I.sort (· ≤ ·)).map u)

lemma subtuple_singleton {r : ℕ} (u : Fin r → Str) (i : Fin r) :
    subtuple u {i} = u i := by
  simp [subtuple, encodeList]

lemma subtuple_univ {r : ℕ} (u : Fin r → Str) :
    subtuple u Finset.univ = encodeTuple u := by
  unfold subtuple encodeTuple
  congr 1
  have hsort : (Finset.univ : Finset (Fin r)).sort (· ≤ ·) = List.finRange r := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort Finset.univ (· ≤ ·)) (List.pairwise_le_finRange r)
    exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange r)).mpr
      fun x => by simp
  rw [hsort, List.ofFn_eq_map]

lemma encodeTuple_injective {r : ℕ} : Function.Injective (@encodeTuple r) := by
  intro u v h
  have hl : List.ofFn u = List.ofFn v :=
    encodeList_injective_of_length (by simp) h
  funext i
  have := congrArg (fun l => l[i.1]?) hl
  simpa using this

/-- Bitwise XOR on binary strings (elementwise `xor` via `List.zipWith`). -/
def xorStr (a b : Str) : Str := List.zipWith xor a b

lemma xorStr_length (a b : Str) : (xorStr a b).length = min a.length b.length := by
  simp [xorStr]

lemma xorStr_comm (a b : Str) : xorStr a b = xorStr b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      change (xor x y) :: xorStr xs ys = (xor y x) :: xorStr ys xs
      rw [Bool.xor_comm, ih]

lemma xorStr_cancel_right {a b : Str} (h : a.length = b.length) :
    xorStr (xorStr a b) b = a := by
  induction a generalizing b with
  | nil => cases b <;> simp [xorStr] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      change (xor (xor x y) y) :: xorStr (xorStr xs ys) ys = x :: xs
      rw [ih h]
      cases x <;> cases y <;> rfl

lemma primrec₂_xorStr : Primrec₂ xorStr := by
  have h : ∀ p : Str × Str, xorStr p.1 p.2 =
      (List.range (min p.1.length p.2.length)).map
        (fun i => xor (p.1.getD i false) (p.2.getD i false)) := by
    rintro ⟨a, b⟩
    apply List.ext_getElem
    · simp [xorStr]
    · intro i h1 h2
      simp only [xorStr, List.getElem_zipWith, List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range, lt_min_iff] at h2
      simp [List.getD_eq_getElem?_getD, h2.1, h2.2]
  refine (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_min.comp
      (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))) ?_).of_eq
    fun p => (h p).symm
  have hxor : Primrec₂ xor := Primrec.dom_bool₂ xor
  exact hxor.comp
    ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

/-- Convert an `n`-bit string into a natural number `< 2^n`, and vice versa. -/
def bitsToNat : Str → ℕ
  | [] => 0
  | b :: s => 2 * bitsToNat s + if b then 1 else 0

def natToBits : ℕ → ℕ → Str
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: natToBits n (x / 2)

lemma natToBits_length (n x : ℕ) : (natToBits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [natToBits, ih]

lemma bitsToNat_lt (s : Str) : bitsToNat s < 2 ^ s.length := by
  induction s with
  | nil => simp [bitsToNat]
  | cons b s ih =>
    rw [List.length_cons, pow_succ]
    cases b <;> simp [bitsToNat] <;> omega

lemma natToBits_bitsToNat (s : Str) : natToBits s.length (bitsToNat s) = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.length_cons, natToBits, bitsToNat]
    cases b with
    | false => simp [ih]
    | true =>
      have hdiv : (2 * bitsToNat s + 1) / 2 = bitsToNat s := by omega
      simp [hdiv, ih]

lemma bitsToNat_natToBits {n x : ℕ} (hx : x < 2 ^ n) : bitsToNat (natToBits n x) = x := by
  induction n generalizing x with
  | zero => simp at hx; subst hx; rfl
  | succ n ih =>
    rw [pow_succ] at hx
    have hdiv : x / 2 < 2 ^ n := by omega
    simp only [natToBits, bitsToNat, ih hdiv]
    have hmod : x % 2 < 2 := Nat.mod_lt x (by omega)
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

lemma natToBits_xor (n x y : ℕ) :
    xorStr (natToBits n x) (natToBits n y) = natToBits n (x ^^^ y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    change xor (x % 2 == 1) (y % 2 == 1) :: xorStr (natToBits n (x / 2)) (natToBits n (y / 2)) =
      ((x ^^^ y) % 2 == 1) :: natToBits n ((x ^^^ y) / 2)
    congr 1
    · have hb : ∀ k : ℕ, (k % 2 == 1) = k.testBit 0 := by
        intro k; rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
      rw [hb x, hb y, hb (x ^^^ y), Nat.testBit_xor]
    · rw [Nat.xor_div_two, ih]

lemma primrec₂_natToBits : Primrec₂ natToBits := by
  have h : ∀ p : ℕ × ℕ, natToBits p.1 p.2 =
      (List.range p.1).map (fun i => ((p.2 / 2 ^ i) % 2 == 1)) := by
    rintro ⟨n, x⟩
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [natToBits, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [pow_zero, Nat.div_one]
      congr 1
      rw [ih (x / 2)]
      apply List.map_congr_left
      intro i _
      simp [Function.comp, Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  refine (Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_).of_eq fun p => (h p).symm
  have hpow : Primrec fun q : (ℕ × ℕ) × ℕ => 2 ^ q.2 :=
    primrec₂_pow.comp (Primrec.const 2) Primrec.snd
  have hdiv : Primrec fun q : (ℕ × ℕ) × ℕ => q.1.2 / 2 ^ q.2 :=
    Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) hpow
  have hmod : Primrec fun q : (ℕ × ℕ) × ℕ => (q.1.2 / 2 ^ q.2) % 2 :=
    Primrec.nat_mod.comp hdiv (Primrec.const 2)
  exact Primrec.beq.comp hmod (Primrec.const 1)

lemma primrec_bitsToNat : Primrec bitsToNat := by
  have h : ∀ s : Str, bitsToNat s = s.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0 := by
    intro s; induction s with
    | nil => rfl
    | cons b s ih => simp [bitsToNat, ih]
  have hfold : Primrec fun s : Str => s.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0 := by
    refine Primrec.list_foldr (f := id) (g := fun _ => 0)
      (h := fun (_ : Str) (p : Bool × ℕ) => 2 * p.2 + if p.1 then 1 else 0)
      Primrec.id (Primrec.const 0) ?_
    have hbit : Primrec (fun b : Bool => if b then (1 : ℕ) else 0) := Primrec.dom_bool _
    exact Primrec.nat_add.comp
      (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))
      (hbit.comp (Primrec.fst.comp Primrec.snd))
  exact hfold.of_eq fun s => (h s).symm

lemma primrec₂_natXor : Primrec₂ (Nat.xor : ℕ → ℕ → ℕ) := by
  have h : ∀ p : ℕ × ℕ, p.1 ^^^ p.2 =
      bitsToNat (xorStr (natToBits (max p.1 p.2 + 1) p.1) (natToBits (max p.1 p.2 + 1) p.2)) := by
    rintro ⟨x, y⟩
    rw [natToBits_xor]
    symm
    apply bitsToNat_natToBits
    have hxy : x ^^^ y < 2 ^ (max x y + 1) := by
      have hx : x < 2 ^ (max x y + 1) := lt_of_le_of_lt (le_max_left x y)
        (lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
      have hy : y < 2 ^ (max x y + 1) := lt_of_le_of_lt (le_max_right x y)
        (lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)
      exact Nat.xor_lt_two_pow hx hy
    exact hxy
  have hlen : Primrec fun p : ℕ × ℕ => max p.1 p.2 + 1 :=
    Primrec.succ.comp (Primrec.nat_max.comp Primrec.fst Primrec.snd)
  exact (primrec_bitsToNat.comp (primrec₂_xorStr.comp
    (primrec₂_natToBits.comp hlen Primrec.fst)
    (primrec₂_natToBits.comp hlen Primrec.snd))).of_eq fun p => (h p).symm

end PrefixFreeEncoding

/-! ## Section 2: Universal Plain Decompressor and Plain Kolmogorov Complexity -/

section UniversalDecompressorSection

/-- An optimal (universal) plain decompressor `eval : Str → Str →. Str`.
It is `Partrec₂` and simulates every `Partrec₂` decompressor `V` up to an additive constant
in program length. -/
structure UniversalDecompressor where
  eval : Str → Str →. Str
  partrec : Partrec₂ eval
  optimal : ∀ (V : Str → Str →. Str), Partrec₂ V →
    ∃ c : ℕ, ∀ p y z, z ∈ V p y → ∃ q, z ∈ eval q y ∧ q.length ≤ p.length + c

/-- Canonical universal decompressor constructed directly from `Nat.Partrec.Code.eval`. -/
def stdEval (p y : Str) : Part Str :=
  (decNat p : Part (ℕ × Str)).bind fun r =>
    ((Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code r.1)
      (Nat.pair (strToNat r.2) (strToNat y))).map natToStr)

lemma stdEval_partrec : Partrec₂ stdEval := by
  have hdec : Partrec fun a : Str × Str => (decNat a.1 : Part (ℕ × Str)) :=
    (primrec_decNat.comp Primrec.fst).to_comp.ofOption
  refine hdec.bind ?_
  have hcode : Computable fun q : (Str × Str) × (ℕ × Str) => ofNat Nat.Partrec.Code q.2.1 :=
    (Primrec.ofNat Nat.Partrec.Code).to_comp.comp (Computable.fst.comp Computable.snd)
  have harg : Computable fun q : (Str × Str) × (ℕ × Str) =>
      Nat.pair (strToNat q.2.2) (strToNat q.1.2) :=
    (Primrec₂.natPair.comp
      (primrec_strToNat.comp (Primrec.snd.comp Primrec.snd))
      (primrec_strToNat.comp (Primrec.snd.comp Primrec.fst))).to_comp
  have hev : Partrec fun q : (Str × Str) × (ℕ × Str) =>
      Nat.Partrec.Code.eval (ofNat Nat.Partrec.Code q.2.1)
        (Nat.pair (strToNat q.2.2) (strToNat q.1.2)) :=
    Nat.Partrec.Code.eval_part.comp hcode harg
  exact hev.map (primrec_natToStr.to_comp.comp Computable.snd)

/-- Concrete universal decompressor built from `Nat.Partrec.Code.eval`. -/
def stdUniversal : UniversalDecompressor where
  eval := stdEval
  partrec := stdEval_partrec
  optimal := by
    intro V hV
    let Vnat : ℕ →. ℕ := fun n =>
      (V (natToStr n.unpair.1) (natToStr n.unpair.2)).map strToNat
    have hVnat : Nat.Partrec Vnat := by
      rw [← Partrec.nat_iff]
      exact (hV.comp
        (primrec_natToStr.to_comp.comp (Computable.fst.comp Computable.unpair))
        (primrec_natToStr.to_comp.comp (Computable.snd.comp Computable.unpair))).map
        (primrec_strToNat.to_comp.comp Computable.snd)
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hVnat
    refine ⟨(encNat (encode c)).length, fun p y z hz => ?_⟩
    refine ⟨encNat (encode c) ++ p, ?_, by simp [List.length_append, add_comm]⟩
    simp only [stdEval, decNat_encNat, Part.coe_some, Part.bind_some, ofNat_encode,
      Part.mem_map_iff]
    refine ⟨strToNat z, ?_, natToStr_strToNat z⟩
    rw [hc]
    simp only [Vnat, Nat.unpair_pair, natToStr_strToNat, Part.mem_map_iff]
    exact ⟨z, hz, rfl⟩

/-- Every string has at least one description under any universal decompressor. -/
lemma exists_program (U : UniversalDecompressor) (z y : Str) :
    ∃ n : ℕ, ∃ p : Str, p.length = n ∧ z ∈ U.eval p y := by
  obtain ⟨c, hc⟩ := U.optimal (fun p _ => Part.some p) (Computable.fst.partrec)
  obtain ⟨q, hq, _⟩ := hc z y z (Part.mem_some z)
  exact ⟨q.length, q, rfl, hq⟩

/-- Plain conditional Kolmogorov complexity `C(z | y)` relative to `U`. -/
noncomputable def C (U : UniversalDecompressor) (z y : Str) : ℕ :=
  sInf {n : ℕ | ∃ p : Str, p.length = n ∧ z ∈ U.eval p y}

/-- Plain unconditional Kolmogorov complexity `C(z) := C(z | [])`. -/
noncomputable def C0 (U : UniversalDecompressor) (z : Str) : ℕ := C U z []

/-- Algorithmic mutual information `I(a : b) = C(a) + C(b) - C(a, b)`. -/
noncomputable def mutualInfo (U : UniversalDecompressor) (a b : Str) : ℤ :=
  (C0 U a : ℤ) + (C0 U b : ℤ) - (C0 U (pairStr a b) : ℤ)

lemma C_le {U : UniversalDecompressor} {p y z : Str} (h : z ∈ U.eval p y) :
    C U z y ≤ p.length :=
  Nat.sInf_le ⟨p, rfl, h⟩

lemma exists_min_program (U : UniversalDecompressor) (z y : Str) :
    ∃ p : Str, p.length = C U z y ∧ z ∈ U.eval p y :=
  Nat.sInf_mem (exists_program U z y)

lemma le_C {U : UniversalDecompressor} {z y : Str} {n : ℕ}
    (h : ∀ p : Str, z ∈ U.eval p y → n ≤ p.length) : n ≤ C U z y := by
  obtain ⟨p, hlen, hp⟩ := exists_min_program U z y
  rw [← hlen]
  exact h p hp

/-- Invariance theorem: any `Partrec₂` decompressor `V` is simulated by `U` up to an additive constant. -/
theorem C_le_of_partrec (U : UniversalDecompressor) (V : Str → Str →. Str) (hV : Partrec₂ V) :
    ∃ c : ℕ, ∀ p y z, z ∈ V p y → C U z y ≤ p.length + c := by
  obtain ⟨c, hc⟩ := U.optimal V hV
  exact ⟨c, fun p y z hz => by
    obtain ⟨q, hq, hlen⟩ := hc p y z hz
    exact le_trans (C_le hq) hlen⟩

/-- Invariance between any two universal decompressors. -/
theorem C_invariance (U₁ U₂ : UniversalDecompressor) :
    ∃ c : ℕ, ∀ z y, |(C U₁ z y : ℤ) - (C U₂ z y : ℤ)| ≤ c := by
  obtain ⟨c₁, h₁⟩ := C_le_of_partrec U₁ U₂.eval U₂.partrec
  obtain ⟨c₂, h₂⟩ := C_le_of_partrec U₂ U₁.eval U₁.partrec
  refine ⟨max c₁ c₂, fun z y => ?_⟩
  obtain ⟨p₂, hp₂l, hp₂⟩ := exists_min_program U₂ z y
  obtain ⟨p₁, hp₁l, hp₁⟩ := exists_min_program U₁ z y
  have ha : C U₁ z y ≤ C U₂ z y + c₁ := by rw [← hp₂l]; exact h₁ p₂ y z hp₂
  have hb : C U₂ z y ≤ C U₁ z y + c₂ := by rw [← hp₁l]; exact h₂ p₁ y z hp₁
  rw [abs_le]
  omega

lemma C_le_length_add (U : UniversalDecompressor) :
    ∃ c : ℕ, ∀ z y, C U z y ≤ z.length + c := by
  obtain ⟨c, hc⟩ := C_le_of_partrec U (fun p _ => Part.some p) Computable.fst.partrec
  exact ⟨c, fun z y => hc z y z (Part.mem_some z)⟩

lemma C_cond_le_C0_add (U : UniversalDecompressor) :
    ∃ c : ℕ, ∀ z y, C U z y ≤ C0 U z + c := by
  obtain ⟨c, hc⟩ := C_le_of_partrec U (fun p _ => U.eval p [])
    (U.partrec.comp Computable.fst (Computable.const []))
  refine ⟨c, fun z y => ?_⟩
  obtain ⟨p, hlen, hp⟩ := exists_min_program U z []
  rw [C0, ← hlen]
  exact hc p y z hp

lemma C_comp_le (U : UniversalDecompressor) (f : Str →. Str) (hf : Partrec f) :
    ∃ c : ℕ, ∀ x y z, z ∈ f x → C U z y ≤ C U x y + c := by
  let V : Str → Str →. Str := fun p y => (U.eval p y).bind f
  have hV : Partrec₂ V := U.partrec.bind (hf.comp Computable.snd)
  obtain ⟨c, hc⟩ := C_le_of_partrec U V hV
  refine ⟨c, fun x y z hz => ?_⟩
  obtain ⟨p, hlen, hp⟩ := exists_min_program U x y
  rw [← hlen]
  exact hc p y z (Part.mem_bind_iff.mpr ⟨x, hp, hz⟩)

lemma C_comp_total_le (U : UniversalDecompressor) (f : Str → Str) (hf : Computable f) :
    ∃ c : ℕ, ∀ x y, C U (f x) y ≤ C U x y + c := by
  obtain ⟨c, hc⟩ := C_comp_le U (fun x => Part.some (f x)) hf.partrec
  exact ⟨c, fun x y => hc x y (f x) (Part.mem_some _)⟩

lemma C0_sim_le (U : UniversalDecompressor) :
    ∃ c : ℕ, ∀ p x, x ∈ U.eval p [] → C0 U x ≤ C0 U p + c := by
  obtain ⟨c, hc⟩ := C_comp_le U (fun p => U.eval p [])
    (U.partrec.comp Computable.id (Computable.const []))
  exact ⟨c, fun p x hx => hc p [] x hx⟩

lemma C_pair_subadd (U : UniversalDecompressor) :
    ∃ c : ℕ, ∀ a b, C0 U (pairStr a b) ≤ C0 U a + C0 U b + 2 * Nat.log2 (C0 U a + 2) + c := by
  let V : Str → Str →. Str := fun p _ =>
    (decStr p : Part (Str × Str)).bind fun r =>
      (U.eval r.1 []).bind fun a =>
        (U.eval r.2 []).map fun b => pairStr a b
  have hV : Partrec₂ V := by
    have hdec : Partrec fun q : Str × Str => (decStr q.1 : Part (Str × Str)) :=
      (primrec_decStr.comp Primrec.fst).to_comp.ofOption
    refine hdec.bind ?_
    have h1 : Partrec fun q : (Str × Str) × (Str × Str) => U.eval q.2.1 [] :=
      U.partrec.comp (Computable.fst.comp Computable.snd) (Computable.const [])
    refine h1.bind ?_
    have h2 : Partrec fun q : ((Str × Str) × (Str × Str)) × Str => U.eval q.1.2.2 [] :=
      U.partrec.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) (Computable.const [])
    exact h2.map (primrec₂_pairStr.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨c, hc⟩ := C_le_of_partrec U V hV
  refine ⟨c + 1, fun a b => ?_⟩
  obtain ⟨pa, hpa_len, hpa⟩ := exists_min_program U a []
  obtain ⟨pb, hpb_len, hpb⟩ := exists_min_program U b []
  have hmem : pairStr a b ∈ V (encStr pa ++ pb) [] := by
    simp only [V, decStr_encStr, Part.coe_some, Part.bind_some, Part.mem_bind_iff, Part.mem_map_iff]
    exact ⟨a, hpa, b, hpb, rfl⟩
  have hle := hc (encStr pa ++ pb) [] (pairStr a b) hmem
  have hlen : (encStr pa ++ pb).length ≤ pa.length + pb.length + 2 * Nat.log2 (pa.length + 2) + 1 := by
    rw [List.length_append]
    have := encStr_length_le pa
    omega
  unfold C0 at *
  rw [hpa_len, hpb_len] at hlen
  omega

lemma C0_xor_shift_le (U : UniversalDecompressor) :
    ∃ c : ℕ, ∀ u r, C0 U (xorStr u r) ≤ C0 U u + C0 U r + 2 * Nat.log2 (C0 U r + 2) + c := by
  let V : Str → Str →. Str := fun p _ =>
    (decStr p : Part (Str × Str)).bind fun s =>
      (U.eval s.1 []).bind fun r =>
        (U.eval s.2 []).map fun u => xorStr u r
  have hV : Partrec₂ V := by
    have hdec : Partrec fun q : Str × Str => (decStr q.1 : Part (Str × Str)) :=
      (primrec_decStr.comp Primrec.fst).to_comp.ofOption
    refine hdec.bind ?_
    have h1 : Partrec fun q : (Str × Str) × (Str × Str) => U.eval q.2.1 [] :=
      U.partrec.comp (Computable.fst.comp Computable.snd) (Computable.const [])
    refine h1.bind ?_
    have h2 : Partrec fun q : ((Str × Str) × (Str × Str)) × Str => U.eval q.1.2.2 [] :=
      U.partrec.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) (Computable.const [])
    exact h2.map (primrec₂_xorStr.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst))
  obtain ⟨c, hc⟩ := C_le_of_partrec U V hV
  refine ⟨c + 1, fun u r => ?_⟩
  obtain ⟨pr, hpr_len, hpr⟩ := exists_min_program U r []
  obtain ⟨pu, hpu_len, hpu⟩ := exists_min_program U u []
  have hmem : xorStr u r ∈ V (encStr pr ++ pu) [] := by
    simp only [V, decStr_encStr, Part.coe_some, Part.bind_some, Part.mem_bind_iff, Part.mem_map_iff]
    exact ⟨r, hpr, u, hpu, rfl⟩
  have hle := hc (encStr pr ++ pu) [] (xorStr u r) hmem
  have hlen : (encStr pr ++ pu).length ≤ pr.length + pu.length + 2 * Nat.log2 (pr.length + 2) + 1 := by
    rw [List.length_append]
    have := encStr_length_le pr
    omega
  unfold C0 at *
  rw [hpr_len, hpu_len] at hlen
  omega

lemma C0_pair_xor_shift_le (U : UniversalDecompressor) :
    ∃ c : ℕ, ∀ u r v,
      C0 U (pairStr (xorStr u r) v) ≤ C0 U (pairStr u v) + C0 U r + 2 * Nat.log2 (C0 U r + 2) + c := by
  let V : Str → Str →. Str := fun p _ =>
    (decStr p : Part (Str × Str)).bind fun s =>
      (U.eval s.1 []).bind fun r =>
        (U.eval s.2 []).bind fun uv =>
          (unpairStr uv : Part (Str × Str)).map fun pair => pairStr (xorStr pair.1 r) pair.2
  have hV : Partrec₂ V := by
    have hdec : Partrec fun q : Str × Str => (decStr q.1 : Part (Str × Str)) :=
      (primrec_decStr.comp Primrec.fst).to_comp.ofOption
    refine hdec.bind ?_
    have h1 : Partrec fun q : (Str × Str) × (Str × Str) => U.eval q.2.1 [] :=
      U.partrec.comp (Computable.fst.comp Computable.snd) (Computable.const [])
    refine h1.bind ?_
    have h2 : Partrec fun q : ((Str × Str) × (Str × Str)) × Str => U.eval q.1.2.2 [] :=
      U.partrec.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) (Computable.const [])
    refine h2.bind ?_
    have h3 : Partrec fun q : (((Str × Str) × (Str × Str)) × Str) × Str =>
        (unpairStr q.2 : Part (Str × Str)) :=
      (primrec_unpairStr.comp Primrec.snd).to_comp.ofOption
    exact h3.map (primrec₂_pairStr.to_comp.comp
      (primrec₂_xorStr.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.snd))
  obtain ⟨c, hc⟩ := C_le_of_partrec U V hV
  refine ⟨c + 1, fun u r v => ?_⟩
  obtain ⟨pr, hpr_len, hpr⟩ := exists_min_program U r []
  obtain ⟨puv, hpuv_len, hpuv⟩ := exists_min_program U (pairStr u v) []
  have hmem : pairStr (xorStr u r) v ∈ V (encStr pr ++ puv) [] := by
    simp only [V, decStr_encStr, Part.coe_some, Part.bind_some, Part.mem_bind_iff, Part.mem_map_iff]
    refine ⟨r, hpr, pairStr u v, hpuv, ?_⟩
    simp [unpairStr_pairStr]
  have hle := hc (encStr pr ++ puv) [] (pairStr (xorStr u r) v) hmem
  have hlen : (encStr pr ++ puv).length ≤ pr.length + puv.length + 2 * Nat.log2 (pr.length + 2) + 1 := by
    rw [List.length_append]
    have := encStr_length_le pr
    omega
  unfold C0 at *
  rw [hpr_len, hpuv_len] at hlen
  omega

/-- Counting bound: fewer than `2^(b+1)` strings satisfy `C U z y ≤ b`. -/
lemma finite_and_ncard_C_le (U : UniversalDecompressor) (y : Str) (b : ℕ) :
    {z : Str | C U z y ≤ b}.Finite ∧ {z : Str | C U z y ≤ b}.ncard < 2 ^ (b + 1) := by
  classical
  let S := {z : Str | C U z y ≤ b}
  let B : Set Str := {z : Str | ∃ p ∈ Finset.range (2 ^ (b + 1) - 1), z ∈ U.eval (natToStr p) y}
  have hsub : S ⊆ B := by
    intro z hz
    obtain ⟨p, hlen, hp⟩ := exists_min_program U z y
    refine ⟨strToNat p, Finset.mem_range.mpr (strToNat_lt_two_pow_of_len_le (hlen ▸ hz)), ?_⟩
    simpa [natToStr_strToNat] using hp
  let dom : Finset ℕ := (Finset.range (2 ^ (b + 1) - 1)).filter fun p => (U.eval (natToStr p) y).Dom
  let f : {p // p ∈ dom} → Str := fun p =>
    (U.eval (natToStr p.1) y).get (by have h := Finset.mem_filter.mp p.2; exact h.2)
  have hB : B ⊆ Set.range f := by
    intro z ⟨p, hp, hz⟩
    have hdom : (U.eval (natToStr p) y).Dom := Part.dom_iff_mem.mpr ⟨z, hz⟩
    refine ⟨⟨p, Finset.mem_filter.mpr ⟨hp, hdom⟩⟩, ?_⟩
    exact Part.get_eq_of_mem hz hdom
  have hfinB : B.Finite := (Set.finite_range f).subset hB
  have hfinS : S.Finite := hfinB.subset hsub
  have hcard : S.ncard ≤ 2 ^ (b + 1) - 1 := by
    calc S.ncard ≤ (Set.range f).ncard := Set.ncard_le_ncard (hsub.trans hB) (Set.finite_range f)
      _ = (f '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set {p // p ∈ dom}).ncard := Set.ncard_image_le Set.finite_univ
      _ = Nat.card {p // p ∈ dom} := Set.ncard_univ _
      _ = Fintype.card {p // p ∈ dom} := Nat.card_eq_fintype_card
      _ = dom.card := Fintype.card_coe dom
      _ ≤ (Finset.range (2 ^ (b + 1) - 1)).card := Finset.card_filter_le _ _
      _ = 2 ^ (b + 1) - 1 := Finset.card_range _
  have hpos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by omega)
  exact ⟨hfinS, by dsimp only [S] at hcard; omega⟩

/-- Counting bound: fewer than `2^b` strings satisfy `C U z y < b`. -/
lemma finite_and_ncard_C_lt (U : UniversalDecompressor) (y : Str) (b : ℕ) :
    {z : Str | C U z y < b}.Finite ∧ {z : Str | C U z y < b}.ncard < 2 ^ b := by
  cases b with
  | zero =>
    have hempty : {z : Str | C U z y < 0} = ∅ := by ext z; simp
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  | succ b' =>
    have heq : {z : Str | C U z y < b' + 1} = {z : Str | C U z y ≤ b'} := by
      ext z; simp
    rw [heq]
    exact finite_and_ncard_C_le U y b'

/-- Every universal decompressor has a `Nat.Partrec.Code` implementing it on `strToNat`-coded inputs. -/
lemma exists_code_of_universal (U : UniversalDecompressor) :
    ∃ cU : Nat.Partrec.Code, ∀ p y : Str,
      Nat.Partrec.Code.eval cU (Nat.pair (strToNat p) (strToNat y)) = (U.eval p y).map strToNat := by
  let Unat : ℕ →. ℕ := fun n =>
    (U.eval (natToStr n.unpair.1) (natToStr n.unpair.2)).map strToNat
  have hUnat : Nat.Partrec Unat := by
    rw [← Partrec.nat_iff]
    exact (U.partrec.comp
      (primrec_natToStr.to_comp.comp (Computable.fst.comp Computable.unpair))
      (primrec_natToStr.to_comp.comp (Computable.snd.comp Computable.unpair))).map
      (primrec_strToNat.to_comp.comp Computable.snd)
  obtain ⟨cU, hcU⟩ := Nat.Partrec.Code.exists_code.mp hUnat
  refine ⟨cU, fun p y => ?_⟩
  rw [hcU]
  simp [Unat, Nat.unpair_pair, natToStr_strToNat]

/-- Stage-`t` list of all `strToNat`-coded outputs having a program of length `≤ b` halting on `y`
within `t` steps of `cU`. -/
def boundedOutputs (cU : Nat.Partrec.Code) (t b y : ℕ) : List ℕ :=
  (List.range (min t (2 ^ (b + 1) - 1))).filterMap fun p =>
    Nat.Partrec.Code.evaln t cU (Nat.pair p y)

/-- Stage-`t` list of all `strToNat`-coded outputs having a program of length `< b` halting on `y`
within `t` steps of `cU`. -/
def boundedOutputsStrict (cU : Nat.Partrec.Code) (t b y : ℕ) : List ℕ :=
  (List.range (min t (2 ^ b - 1))).filterMap fun p =>
    Nat.Partrec.Code.evaln t cU (Nat.pair p y)

lemma primrec_boundedOutputs (cU : Nat.Partrec.Code) :
    Primrec fun a : (ℕ × ℕ) × ℕ => boundedOutputs cU a.1.1 a.1.2 a.2 := by
  have hrange : Primrec fun a : (ℕ × ℕ) × ℕ => List.range (min a.1.1 (2 ^ (a.1.2 + 1) - 1)) :=
    Primrec.list_range.comp
      (Primrec.nat_min.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_sub.comp
          (primrec₂_pow.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.const 1)))
  refine Primrec.listFilterMap hrange ?_
  exact Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.const cU)).pair
      (Primrec₂.natPair.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))

lemma primrec_boundedOutputsStrict (cU : Nat.Partrec.Code) :
    Primrec fun a : (ℕ × ℕ) × ℕ => boundedOutputsStrict cU a.1.1 a.1.2 a.2 := by
  have hrange : Primrec fun a : (ℕ × ℕ) × ℕ => List.range (min a.1.1 (2 ^ a.1.2 - 1)) :=
    Primrec.list_range.comp
      (Primrec.nat_min.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_sub.comp
          (primrec₂_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst))
          (Primrec.const 1)))
  refine Primrec.listFilterMap hrange ?_
  exact Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.const cU)).pair
      (Primrec₂.natPair.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))

lemma mem_boundedOutputs_mono {cU : Nat.Partrec.Code} {t₁ t₂ b y z : ℕ}
    (ht : t₁ ≤ t₂) (hz : z ∈ boundedOutputs cU t₁ b y) :
    z ∈ boundedOutputs cU t₂ b y := by
  simp only [boundedOutputs, List.mem_filterMap, List.mem_range] at hz ⊢
  obtain ⟨p, hp, hev⟩ := hz
  exact ⟨p, lt_of_lt_of_le hp (min_le_min_right _ ht), Nat.Partrec.Code.evaln_mono ht hev⟩

lemma mem_boundedOutputsStrict_mono {cU : Nat.Partrec.Code} {t₁ t₂ b y z : ℕ}
    (ht : t₁ ≤ t₂) (hz : z ∈ boundedOutputsStrict cU t₁ b y) :
    z ∈ boundedOutputsStrict cU t₂ b y := by
  simp only [boundedOutputsStrict, List.mem_filterMap, List.mem_range] at hz ⊢
  obtain ⟨p, hp, hev⟩ := hz
  exact ⟨p, lt_of_lt_of_le hp (min_le_min_right _ ht), Nat.Partrec.Code.evaln_mono ht hev⟩

lemma C_le_iff_exists_boundedOutputs {U : UniversalDecompressor} {cU : Nat.Partrec.Code}
    (hcU : ∀ p y : Str,
      Nat.Partrec.Code.eval cU (Nat.pair (strToNat p) (strToNat y)) = (U.eval p y).map strToNat)
    (z y : Str) (b : ℕ) :
    C U z y ≤ b ↔ ∃ t, strToNat z ∈ boundedOutputs cU t b (strToNat y) := by
  constructor
  · intro hC
    obtain ⟨p, hlen, hp⟩ := exists_min_program U z y
    have hmem : strToNat z ∈ Nat.Partrec.Code.eval cU (Nat.pair (strToNat p) (strToNat y)) := by
      rw [hcU, Part.mem_map_iff]; exact ⟨z, hp, rfl⟩
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    have hbound : Nat.pair (strToNat p) (strToNat y) < t := Nat.Partrec.Code.evaln_bound ht
    have hpt : strToNat p < t := lt_of_le_of_lt (Nat.left_le_pair _ _) hbound
    have hpb : strToNat p < 2 ^ (b + 1) - 1 := strToNat_lt_two_pow_of_len_le (hlen ▸ hC)
    refine ⟨t, ?_⟩
    simp only [boundedOutputs, List.mem_filterMap, List.mem_range]
    exact ⟨strToNat p, lt_min hpt hpb, ht⟩
  · rintro ⟨t, ht⟩
    simp only [boundedOutputs, List.mem_filterMap, List.mem_range] at ht
    obtain ⟨p, hp, hev⟩ := ht
    have hmem : strToNat z ∈ Nat.Partrec.Code.eval cU (Nat.pair p (strToNat y)) :=
      Nat.Partrec.Code.evaln_sound hev
    rw [← strToNat_natToStr p, hcU, Part.mem_map_iff] at hmem
    obtain ⟨z', hz', heq⟩ := hmem
    have hzz : z' = z := strToNat_injective heq
    subst hzz
    exact le_trans (C_le hz') (natToStr_length_le_of_lt (lt_of_lt_of_le hp (min_le_right _ _)))

lemma C_lt_iff_exists_boundedOutputsStrict {U : UniversalDecompressor} {cU : Nat.Partrec.Code}
    (hcU : ∀ p y : Str,
      Nat.Partrec.Code.eval cU (Nat.pair (strToNat p) (strToNat y)) = (U.eval p y).map strToNat)
    (z y : Str) (b : ℕ) :
    C U z y < b ↔ ∃ t, strToNat z ∈ boundedOutputsStrict cU t b (strToNat y) := by
  constructor
  · intro hC
    obtain ⟨p, hlen, hp⟩ := exists_min_program U z y
    have hmem : strToNat z ∈ Nat.Partrec.Code.eval cU (Nat.pair (strToNat p) (strToNat y)) := by
      rw [hcU, Part.mem_map_iff]; exact ⟨z, hp, rfl⟩
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    have hbound : Nat.pair (strToNat p) (strToNat y) < t := Nat.Partrec.Code.evaln_bound ht
    have hpt : strToNat p < t := lt_of_le_of_lt (Nat.left_le_pair _ _) hbound
    have hpb : strToNat p < 2 ^ b - 1 := strToNat_lt_two_pow_of_len_lt (hlen ▸ hC)
    refine ⟨t, ?_⟩
    simp only [boundedOutputsStrict, List.mem_filterMap, List.mem_range]
    exact ⟨strToNat p, lt_min hpt hpb, ht⟩
  · rintro ⟨t, ht⟩
    simp only [boundedOutputsStrict, List.mem_filterMap, List.mem_range] at ht
    obtain ⟨p, hp, hev⟩ := ht
    have hmem : strToNat z ∈ Nat.Partrec.Code.eval cU (Nat.pair p (strToNat y)) :=
      Nat.Partrec.Code.evaln_sound hev
    rw [← strToNat_natToStr p, hcU, Part.mem_map_iff] at hmem
    obtain ⟨z', hz', heq⟩ := hmem
    have hzz : z' = z := strToNat_injective heq
    subst hzz
    exact lt_of_le_of_lt (C_le hz') (natToStr_length_lt_of_lt (lt_of_lt_of_le hp (min_le_right _ _)))

end UniversalDecompressorSection

/-! ## Section 3: Master Stage-Enumeration Coding, Step 0, and Kolmogorov-Levin (Lemma 1) -/

section StageEnumeration

/-- Append elements of `xs` not already present in `acc`, preserving prefix order and `Nodup`. -/
def dedupAppend (acc xs : List ℕ) : List ℕ :=
  xs.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc

lemma dedupAppend_prefix (acc xs : List ℕ) : acc <+: dedupAppend acc xs := by
  induction xs generalizing acc with
  | nil => exact List.prefix_refl acc
  | cons x xs ih =>
    simp only [dedupAppend, List.foldl_cons]
    split_ifs with h
    · exact ih acc
    · exact List.IsPrefix.trans (List.prefix_append acc [x]) (ih (acc ++ [x]))

lemma mem_dedupAppend {acc xs : List ℕ} {z : ℕ} :
    z ∈ dedupAppend acc xs ↔ z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [dedupAppend]
  | cons x xs ih =>
    change z ∈ dedupAppend (if x ∈ acc then acc else acc ++ [x]) xs ↔ z ∈ acc ∨ z ∈ x :: xs
    rw [ih, List.mem_cons]
    split_ifs with h
    · constructor
      · rintro (ha | hxs); exact Or.inl ha; exact Or.inr (Or.inr hxs)
      · rintro (ha | rfl | hxs); exact Or.inl ha; exact Or.inl h; exact Or.inr hxs
    · simp only [List.mem_append, List.mem_singleton]; tauto

lemma nodup_dedupAppend {acc : List ℕ} (hacc : acc.Nodup) (xs : List ℕ) :
    (dedupAppend acc xs).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [dedupAppend, List.foldl_cons]
    split_ifs with h
    · exact ih hacc
    · refine ih ?_
      rw [List.nodup_append]
      exact ⟨hacc, List.nodup_singleton x, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact h ha⟩

lemma primrec₂_dedupAppend : Primrec₂ dedupAppend := by
  refine Primrec.list_foldl (f := Prod.snd) (g := Prod.fst)
    (h := fun (_ : List ℕ × List ℕ) (p : List ℕ × ℕ) => if p.2 ∈ p.1 then p.1 else p.1 ++ [p.2])
    Primrec.snd Primrec.fst ?_
  have hmem : PrimrecPred fun p : (List ℕ × List ℕ) × (List ℕ × ℕ) => p.2.2 ∈ p.2.1 := by
    have hidx : Primrec fun p : (List ℕ × List ℕ) × (List ℕ × ℕ) => p.2.1.idxOf p.2.2 :=
      Primrec.list_idxOf.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
    have hlen : Primrec fun p : (List ℕ × List ℕ) × (List ℕ × ℕ) => p.2.1.length :=
      Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
    exact (Primrec.nat_lt.comp hidx hlen).of_eq fun p =>
      List.idxOf_lt_length_iff (a := p.2.2) (l := p.2.1)
  exact Primrec.ite hmem (Primrec.fst.comp Primrec.snd)
    (Primrec.list_concat.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- Cumulative deduplicated prefix of a stage enumerator `E : α → ℕ → List ℕ`. -/
def cumulEnum {α : Type*} (E : α → ℕ → List ℕ) (param : α) : ℕ → List ℕ
  | 0 => []
  | t + 1 => dedupAppend (cumulEnum E param t) (E param t)

lemma cumulEnum_prefix {α : Type*} (E : α → ℕ → List ℕ) (param : α) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    cumulEnum E param t₁ <+: cumulEnum E param t₂ := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; exact List.prefix_refl _
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact List.prefix_refl _
    · exact List.IsPrefix.trans (ih (Nat.le_of_lt_succ hlt)) (dedupAppend_prefix _ _)

lemma cumulEnum_nodup {α : Type*} (E : α → ℕ → List ℕ) (param : α) (t : ℕ) :
    (cumulEnum E param t).Nodup := by
  induction t with
  | zero => exact List.nodup_nil
  | succ t ih => exact nodup_dedupAppend ih _

lemma mem_cumulEnum {α : Type*} (E : α → ℕ → List ℕ) (param : α) (t z : ℕ) :
    z ∈ cumulEnum E param t ↔ ∃ s < t, z ∈ E param s := by
  induction t with
  | zero => simp [cumulEnum]
  | succ t ih =>
    rw [cumulEnum, mem_dedupAppend, ih]
    constructor
    · rintro (⟨s, hs, hmem⟩ | hmem)
      · exact ⟨s, Nat.lt_succ_of_lt hs, hmem⟩
      · exact ⟨t, Nat.lt_succ_self t, hmem⟩
    · rintro ⟨s, hs, hmem⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · exact Or.inl ⟨s, hlt, hmem⟩
      · exact Or.inr hmem

lemma cumulEnum_getElem?_mono {α : Type*} (E : α → ℕ → List ℕ) (param : α)
    {t₁ t₂ idx x : ℕ} (ht : t₁ ≤ t₂) (hx : (cumulEnum E param t₁)[idx]? = some x) :
    (cumulEnum E param t₂)[idx]? = some x := by
  obtain ⟨rest, hrest⟩ := cumulEnum_prefix E param ht
  rw [← hrest]
  have hlt : idx < (cumulEnum E param t₁).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hx
    cases hx
  rw [List.getElem?_append_left hlt]
  exact hx

lemma primrec_cumulEnum {α : Type*} [Primcodable α] {E : α → ℕ → List ℕ} (hE : Primrec₂ E) :
    Primrec₂ (cumulEnum E) := by
  have hstep : Primrec₂ fun (param : α) (s : ℕ × List ℕ) => (s.1 + 1, dedupAppend s.2 (E param s.1)) :=
    ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
      (primrec₂_dedupAppend.comp (Primrec.snd.comp Primrec.snd)
        (hE.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))).to₂
  have hiter : Primrec fun p : α × ℕ =>
      ((fun s : ℕ × List ℕ => (s.1 + 1, dedupAppend s.2 (E p.1 s.1)))^[p.2] (0, ([] : List ℕ))).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.snd (Primrec.const (0, ([] : List ℕ)))
      (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hfinal : Primrec fun p : α × ℕ => cumulEnum E p.1 p.2 := by
    refine hiter.of_eq fun p => ?_
    have hgen : ∀ t : ℕ,
        (fun s : ℕ × List ℕ => (s.1 + 1, dedupAppend s.2 (E p.1 s.1)))^[t] (0, []) =
          (t, cumulEnum E p.1 t) := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]; rfl
    exact congrArg Prod.snd (hgen p.2)
  exact hfinal.to₂

/-- Return the `idx`-th distinct element enumerated by `E param`. -/
def enumNth {α : Type*} (E : α → ℕ → List ℕ) (param : α) (idx : ℕ) : Part ℕ :=
  Nat.rfindOpt fun t => (cumulEnum E param t)[idx]?

lemma partrec_enumNth {α : Type*} [Primcodable α] {E : α → ℕ → List ℕ} (hE : Primrec₂ E) :
    Partrec₂ (enumNth E) := by
  refine Partrec.rfindOpt ?_
  exact (Primrec.list_getElem?.comp
    ((primrec_cumulEnum hE).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.snd.comp Primrec.fst)).to_comp

/-- Master stage-enumeration complexity bound (unconditional, with a list of `r` natural parameters). -/
theorem complexity_of_stage_enum (U : UniversalDecompressor) (r : ℕ)
    (E : List ℕ → ℕ → List ℕ) (hE : Primrec₂ E) :
    ∃ c : ℕ, ∀ (params : List ℕ) (K : ℕ) (S : Set Str),
      params.length = r →
      (∀ x, x ∈ S ↔ ∃ t, strToNat x ∈ E params t) →
      S.Finite → S.ncard ≤ K →
      ∀ x ∈ S, C0 U x ≤ (encNatList params).length + Nat.log2 (K + 1) + c := by
  let V : Str → Str →. Str := fun p _ =>
    (decNatList r p : Part (List ℕ × Str)).bind fun q =>
      (enumNth E q.1 (strToNat q.2)).map natToStr
  have hV : Partrec₂ V := by
    have hdec : Partrec fun a : Str × Str => (decNatList r a.1 : Part (List ℕ × Str)) :=
      ((primrec_decNatList r).comp Primrec.fst).to_comp.ofOption
    refine hdec.bind ?_
    exact ((partrec_enumNth hE).comp (Computable.fst.comp Computable.snd)
      (primrec_strToNat.to_comp.comp (Computable.snd.comp Computable.snd))).map
      (primrec_natToStr.to_comp.comp Computable.snd)
  obtain ⟨c, hc⟩ := C_le_of_partrec U V hV
  refine ⟨c, fun params K S hlen hS hfin hcard x hx => ?_⟩
  obtain ⟨t, ht⟩ := (hS x).mp hx
  have hmem : strToNat x ∈ cumulEnum E params (t + 1) :=
    (mem_cumulEnum E params (t + 1) (strToNat x)).mpr ⟨t, Nat.lt_succ_self t, ht⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  have hget : (cumulEnum E params (t + 1))[idx]? = some (strToNat x) := by
    simp [List.getElem?_eq_getElem hidx_lt, hidx_eq]
  have henum : strToNat x ∈ enumNth E params idx := by
    unfold enumNth
    rw [Nat.rfindOpt_mono (fun {a m n} hmn ha => cumulEnum_getElem?_mono E params hmn ha)]
    exact ⟨t + 1, hget⟩
  have hlen_le : (cumulEnum E params (t + 1)).length ≤ K := by
    have hnodup := cumulEnum_nodup E params (t + 1)
    have hsub : (((cumulEnum E params (t + 1)).map natToStr).toFinset : Set Str) ⊆ S := by
      intro z hz
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨s, _, hs⟩ := (mem_cumulEnum E params (t + 1) w).mp hw
      exact (hS (natToStr w)).mpr ⟨s, by rwa [strToNat_natToStr]⟩
    have hcard_l : (cumulEnum E params (t + 1)).length =
        ((cumulEnum E params (t + 1)).map natToStr).toFinset.card := by
      have hnd2 : ((cumulEnum E params (t + 1)).map natToStr).Nodup :=
        hnodup.map natToStr_injective
      rw [List.toFinset_card_of_nodup hnd2, List.length_map]
    rw [hcard_l, ← Set.ncard_coe_finset]
    exact le_trans (Set.ncard_le_ncard hsub hfin) hcard
  have hidx_le_K : idx + 1 ≤ K := by omega
  have hmemV : x ∈ V (encNatList params ++ natToStr idx) [] := by
    simp only [V, ← hlen, decNatList_encNatList, Part.coe_some, Part.bind_some, Part.mem_map_iff]
    refine ⟨strToNat x, ?_, natToStr_strToNat x⟩
    simpa [strToNat_natToStr] using henum
  have hC := hc (encNatList params ++ natToStr idx) [] x hmemV
  rw [List.length_append, natToStr_length] at hC
  have hlog : Nat.log2 (idx + 1) ≤ Nat.log2 (K + 1) := log2_mono (by omega)
  exact le_trans hC (by omega)

/-- Conditional stage-enumeration complexity bound (with auxiliary string `y` and `r` natural parameters). -/
theorem cond_complexity_of_stage_enum (U : UniversalDecompressor) (r : ℕ)
    (E : (List ℕ × Str) → ℕ → List ℕ) (hE : Primrec₂ E) :
    ∃ c : ℕ, ∀ (params : List ℕ) (y : Str) (K : ℕ) (S : Set Str),
      params.length = r →
      (∀ x, x ∈ S ↔ ∃ t, strToNat x ∈ E (params, y) t) →
      S.Finite → S.ncard ≤ K →
      ∀ x ∈ S, C U x y ≤ (encNatList params).length + Nat.log2 (K + 1) + c := by
  let V : Str → Str →. Str := fun p y =>
    (decNatList r p : Part (List ℕ × Str)).bind fun q =>
      (enumNth E (q.1, y) (strToNat q.2)).map natToStr
  have hV : Partrec₂ V := by
    have hdec : Partrec fun a : Str × Str => (decNatList r a.1 : Part (List ℕ × Str)) :=
      ((primrec_decNatList r).comp Primrec.fst).to_comp.ofOption
    refine hdec.bind ?_
    exact ((partrec_enumNth hE).comp
      ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.fst))
      (primrec_strToNat.to_comp.comp (Computable.snd.comp Computable.snd))).map
      (primrec_natToStr.to_comp.comp Computable.snd)
  obtain ⟨c, hc⟩ := C_le_of_partrec U V hV
  refine ⟨c, fun params y K S hlen hS hfin hcard x hx => ?_⟩
  obtain ⟨t, ht⟩ := (hS x).mp hx
  have hmem : strToNat x ∈ cumulEnum E (params, y) (t + 1) :=
    (mem_cumulEnum E (params, y) (t + 1) (strToNat x)).mpr ⟨t, Nat.lt_succ_self t, ht⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  have hget : (cumulEnum E (params, y) (t + 1))[idx]? = some (strToNat x) := by
    simp [List.getElem?_eq_getElem hidx_lt, hidx_eq]
  have henum : strToNat x ∈ enumNth E (params, y) idx := by
    unfold enumNth
    rw [Nat.rfindOpt_mono (fun {a m n} hmn ha => cumulEnum_getElem?_mono E (params, y) hmn ha)]
    exact ⟨t + 1, hget⟩
  have hlen_le : (cumulEnum E (params, y) (t + 1)).length ≤ K := by
    have hnodup := cumulEnum_nodup E (params, y) (t + 1)
    have hsub : (((cumulEnum E (params, y) (t + 1)).map natToStr).toFinset : Set Str) ⊆ S := by
      intro z hz
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨s, _, hs⟩ := (mem_cumulEnum E (params, y) (t + 1) w).mp hw
      exact (hS (natToStr w)).mpr ⟨s, by rwa [strToNat_natToStr]⟩
    have hcard_l : (cumulEnum E (params, y) (t + 1)).length =
        ((cumulEnum E (params, y) (t + 1)).map natToStr).toFinset.card := by
      have hnd2 : ((cumulEnum E (params, y) (t + 1)).map natToStr).Nodup :=
        hnodup.map natToStr_injective
      rw [List.toFinset_card_of_nodup hnd2, List.length_map]
    rw [hcard_l, ← Set.ncard_coe_finset]
    exact le_trans (Set.ncard_le_ncard hsub hfin) hcard
  have hidx_le_K : idx + 1 ≤ K := by omega
  have hmemV : x ∈ V (encNatList params ++ natToStr idx) y := by
    simp only [V, ← hlen, decNatList_encNatList, Part.coe_some, Part.bind_some, Part.mem_map_iff]
    refine ⟨strToNat x, ?_, natToStr_strToNat x⟩
    simpa [strToNat_natToStr] using henum
  have hC := hc (encNatList params ++ natToStr idx) y x hmemV
  rw [List.length_append, natToStr_length] at hC
  have hlog : Nat.log2 (idx + 1) ≤ Nat.log2 (K + 1) := log2_mono (by omega)
  exact le_trans hC (by omega)

/-- Stage-enumeration complexity bound composed with a `Partrec` preprocessing step `pre`
(used to compute the snapshot `(A*, F*)` from `(n, P)` before enumerating `Bad(A*, d)`). -/
theorem complexity_of_pre_stage_enum (U : UniversalDecompressor) (r : ℕ)
    {β : Type*} [Primcodable β]
    (pre : List ℕ →. β) (hpre : Partrec pre)
    (E : (List ℕ × β) → ℕ → List ℕ) (hE : Primrec₂ E) :
    ∃ c : ℕ, ∀ (params : List ℕ) (snap : β) (K : ℕ) (S : Set Str),
      params.length = r →
      snap ∈ pre params →
      (∀ x, x ∈ S ↔ ∃ t, strToNat x ∈ E (params, snap) t) →
      S.Finite → S.ncard ≤ K →
      ∀ x ∈ S, C0 U x ≤ (encNatList params).length + Nat.log2 (K + 1) + c := by
  let V : Str → Str →. Str := fun p _ =>
    (decNatList r p : Part (List ℕ × Str)).bind fun q =>
      (pre q.1).bind fun snap =>
        (enumNth E (q.1, snap) (strToNat q.2)).map natToStr
  have hV : Partrec₂ V := by
    have hdec : Partrec fun a : Str × Str => (decNatList r a.1 : Part (List ℕ × Str)) :=
      ((primrec_decNatList r).comp Primrec.fst).to_comp.ofOption
    refine hdec.bind ?_
    refine (hpre.comp (Computable.fst.comp Computable.snd)).bind ?_
    exact ((partrec_enumNth hE).comp
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)
      (primrec_strToNat.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))).map
      (primrec_natToStr.to_comp.comp Computable.snd)
  obtain ⟨c, hc⟩ := C_le_of_partrec U V hV
  refine ⟨c, fun params snap K S hlen hsnap hS hfin hcard x hx => ?_⟩
  obtain ⟨t, ht⟩ := (hS x).mp hx
  have hmem : strToNat x ∈ cumulEnum E (params, snap) (t + 1) :=
    (mem_cumulEnum E (params, snap) (t + 1) (strToNat x)).mpr ⟨t, Nat.lt_succ_self t, ht⟩
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  have hget : (cumulEnum E (params, snap) (t + 1))[idx]? = some (strToNat x) := by
    simp [List.getElem?_eq_getElem hidx_lt, hidx_eq]
  have henum : strToNat x ∈ enumNth E (params, snap) idx := by
    unfold enumNth
    rw [Nat.rfindOpt_mono (fun {a m n} hmn ha => cumulEnum_getElem?_mono E (params, snap) hmn ha)]
    exact ⟨t + 1, hget⟩
  have hlen_le : (cumulEnum E (params, snap) (t + 1)).length ≤ K := by
    have hnodup := cumulEnum_nodup E (params, snap) (t + 1)
    have hsub : (((cumulEnum E (params, snap) (t + 1)).map natToStr).toFinset : Set Str) ⊆ S := by
      intro z hz
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨s, _, hs⟩ := (mem_cumulEnum E (params, snap) (t + 1) w).mp hw
      exact (hS (natToStr w)).mpr ⟨s, by rwa [strToNat_natToStr]⟩
    have hcard_l : (cumulEnum E (params, snap) (t + 1)).length =
        ((cumulEnum E (params, snap) (t + 1)).map natToStr).toFinset.card := by
      have hnd2 : ((cumulEnum E (params, snap) (t + 1)).map natToStr).Nodup :=
        hnodup.map natToStr_injective
      rw [List.toFinset_card_of_nodup hnd2, List.length_map]
    rw [hcard_l, ← Set.ncard_coe_finset]
    exact le_trans (Set.ncard_le_ncard hsub hfin) hcard
  have hidx_le_K : idx + 1 ≤ K := by omega
  have hmemV : x ∈ V (encNatList params ++ natToStr idx) [] := by
    simp only [V, ← hlen, decNatList_encNatList, Part.coe_some, Part.bind_some, Part.mem_bind_iff,
      Part.mem_map_iff]
    refine ⟨snap, hsnap, strToNat x, ?_, natToStr_strToNat x⟩
    simpa [strToNat_natToStr] using henum
  have hC := hc (encNatList params ++ natToStr idx) [] x hmemV
  rw [List.length_append, natToStr_length] at hC
  have hlog : Nat.log2 (idx + 1) ≤ Nat.log2 (K + 1) := log2_mono (by omega)
  exact le_trans hC (by omega)

end StageEnumeration

section StepZeroAndKL

/-- Canonical dovetailing search for the first program of length `n` outputting `x`. -/
def firstProgSearch (cU : Nat.Partrec.Code) (n : ℕ) (x : Str) : Part Str :=
  (Nat.rfind fun m =>
    Part.some (decide (
      m.unpair.2 < 2 ^ n ∧
      Nat.Partrec.Code.evaln m.unpair.1 cU (Nat.pair (2 ^ n - 1 + m.unpair.2) 0) =
        some (strToNat x)))).map fun m =>
    natToStr (2 ^ n - 1 + m.unpair.2)

lemma partrec_firstProgSearch (cU : Nat.Partrec.Code) : Partrec₂ (firstProgSearch cU) := by
  have hpred : Primrec fun a : (ℕ × Str) × ℕ =>
      decide (a.2.unpair.2 < 2 ^ a.1.1 ∧
        Nat.Partrec.Code.evaln a.2.unpair.1 cU (Nat.pair (2 ^ a.1.1 - 1 + a.2.unpair.2) 0) =
          some (strToNat a.1.2)) := by
    have hp1 : PrimrecPred fun a : (ℕ × Str) × ℕ => a.2.unpair.2 < 2 ^ a.1.1 :=
      Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
        (primrec₂_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
    have hp2 : PrimrecPred fun a : (ℕ × Str) × ℕ =>
        Nat.Partrec.Code.evaln a.2.unpair.1 cU (Nat.pair (2 ^ a.1.1 - 1 + a.2.unpair.2) 0) =
          some (strToNat a.1.2) := by
      have hlhs : Primrec fun a : (ℕ × Str) × ℕ =>
          Nat.Partrec.Code.evaln a.2.unpair.1 cU (Nat.pair (2 ^ a.1.1 - 1 + a.2.unpair.2) 0) :=
        Nat.Partrec.Code.primrec_evaln.comp
          (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const cU)).pair
            (Primrec₂.natPair.comp
              (Primrec.nat_add.comp
                (Primrec.nat_sub.comp
                  (primrec₂_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
                  (Primrec.const 1))
                (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
              (Primrec.const 0)))
      have hrhs : Primrec fun a : (ℕ × Str) × ℕ => some (strToNat a.1.2) :=
        Primrec.option_some.comp (primrec_strToNat.comp (Primrec.snd.comp Primrec.fst))
      exact Primrec.eq.comp hlhs hrhs
    exact (PrimrecPred.and hp1 hp2).decide
  refine (Partrec.rfind hpred.to_comp.partrec.to₂).map ?_
  exact (primrec_natToStr.comp (Primrec.nat_add.comp
    (Primrec.nat_sub.comp (primrec₂_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
      (Primrec.const 1))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to_comp

lemma firstProgSearch_spec {U : UniversalDecompressor} {cU : Nat.Partrec.Code}
    (hcU : ∀ p y : Str,
      Nat.Partrec.Code.eval cU (Nat.pair (strToNat p) (strToNat y)) = (U.eval p y).map strToNat)
    (x : Str) :
    ∃ p : Str, p ∈ firstProgSearch cU (C0 U x) x ∧ p.length = C0 U x ∧ x ∈ U.eval p [] := by
  obtain ⟨p0, hp0len, hp0⟩ := exists_min_program U x []
  have hp0len' : p0.length = C0 U x := hp0len
  have hmem0 : strToNat x ∈ Nat.Partrec.Code.eval cU (Nat.pair (strToNat p0) 0) := by
    have := hcU p0 []
    simp only [strToNat] at this
    rw [this, Part.mem_map_iff]
    exact ⟨x, hp0, rfl⟩
  obtain ⟨t0, ht0⟩ := Nat.Partrec.Code.evaln_complete.mp hmem0
  have ⟨hb1, hb2⟩ := strToNat_bounds p0
  rw [hp0len'] at hb1 hb2
  have hpos : 1 ≤ 2 ^ C0 U x := Nat.one_le_pow _ _ (by omega)
  have hidx_lt : strToNat p0 - (2 ^ C0 U x - 1) < 2 ^ C0 U x := by
    rw [pow_succ] at hb2; omega
  have hsum : 2 ^ C0 U x - 1 + (strToNat p0 - (2 ^ C0 U x - 1)) = strToNat p0 := by omega
  let pred : ℕ →. Bool := fun m =>
    Part.some (decide (
      m.unpair.2 < 2 ^ C0 U x ∧
      Nat.Partrec.Code.evaln m.unpair.1 cU (Nat.pair (2 ^ C0 U x - 1 + m.unpair.2) 0) =
        some (strToNat x)))
  have hex : ∃ m : ℕ, true ∈ pred m := by
    refine ⟨Nat.pair t0 (strToNat p0 - (2 ^ C0 U x - 1)), ?_⟩
    simp only [pred, Part.mem_some_iff, Nat.unpair_pair, hsum]
    symm
    exact decide_eq_true ⟨hidx_lt, ht0⟩
  obtain ⟨m0, hm0⟩ := hex
  have hrdom : (Nat.rfind pred).Dom := by
    rw [Nat.rfind_dom]
    exact ⟨m0, hm0, fun {_} _ => Part.some_dom _⟩
  let m := (Nat.rfind pred).get hrdom
  have hm_mem : m ∈ Nat.rfind pred := Part.get_mem hrdom
  have hm_spec : m.unpair.2 < 2 ^ C0 U x ∧
      Nat.Partrec.Code.evaln m.unpair.1 cU (Nat.pair (2 ^ C0 U x - 1 + m.unpair.2) 0) =
        some (strToNat x) := by
    have h := Nat.rfind_spec hm_mem
    simp only [pred, Part.mem_some_iff] at h
    exact of_decide_eq_true h.symm
  refine ⟨natToStr (2 ^ C0 U x - 1 + m.unpair.2), ?_, ?_, ?_⟩
  · unfold firstProgSearch
    rw [Part.mem_map_iff]
    exact ⟨m, hm_mem, rfl⟩
  · rw [natToStr_length]
    have h1 : 2 ^ C0 U x ≤ (2 ^ C0 U x - 1 + m.unpair.2) + 1 := by omega
    have h2 : (2 ^ C0 U x - 1 + m.unpair.2) + 1 < 2 ^ (C0 U x + 1) := by
      rw [pow_succ]; omega
    have hge := (Nat.le_log2 (by omega)).mpr h1
    have hlt := (Nat.log2_lt (by omega)).mpr h2
    omega
  · have hev : strToNat x ∈ Nat.Partrec.Code.eval cU
        (Nat.pair (strToNat (natToStr (2 ^ C0 U x - 1 + m.unpair.2))) (strToNat [])) := by
      rw [strToNat_natToStr, strToNat]
      exact Nat.Partrec.Code.evaln_sound hm_spec.2
    rw [hcU, Part.mem_map_iff] at hev
    obtain ⟨x', hx', heq⟩ := hev
    rwa [strToNat_injective heq] at hx'

/-- Step 0 (Reduction to incompressible `n`-bit programs): for every string `x` of complexity `n`,
there is a program `p` of length `n` outputting `x` that is informationally close to `x`
alongside any auxiliary string `v`. -/
theorem C_first_program_close (U : UniversalDecompressor) :
    ∃ c_u c_first c_sim2 : ℕ,
      ∀ x : Str, ∃ p : Str,
        p.length = C0 U x ∧
        x ∈ U.eval p [] ∧
        C0 U x ≤ C0 U p + c_u ∧
        C0 U p ≤ C0 U x + c_u ∧
        (∀ v : Str,
          C0 U (pairStr x v) ≤ C0 U (pairStr p v) + c_sim2 ∧
          C0 U (pairStr p v) ≤ C0 U (pairStr x v) + 2 * Nat.log2 (C0 U x + 2) + c_first) := by
  obtain ⟨cU, hcU⟩ := exists_code_of_universal U
  obtain ⟨c_id, hc_id⟩ := C_le_length_add U
  obtain ⟨c_sim, hc_sim⟩ := C0_sim_le U
  -- Machine 1: pairStr p v -> pairStr (U p []) v
  let Vsim2 : Str → Str →. Str := fun q _ =>
    (U.eval q []).bind fun pv =>
      (unpairStr pv : Part (Str × Str)).bind fun s =>
        (U.eval s.1 []).map fun x => pairStr x s.2
  have hVsim2 : Partrec₂ Vsim2 := by
    refine (U.partrec.comp Computable.fst (Computable.const [])).bind ?_
    refine ((primrec_unpairStr.comp Primrec.snd).to_comp.ofOption).bind ?_
    exact (U.partrec.comp (Computable.fst.comp Computable.snd) (Computable.const [])).map
      (primrec₂_pairStr.to_comp.comp Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  obtain ⟨c_sim2, hc_sim2⟩ := C_le_of_partrec U Vsim2 hVsim2
  -- Machine 2: encNat n ++ q (where U q [] = pairStr x v) -> pairStr (firstProgSearch cU n x) v
  let Vfirst : Str → Str →. Str := fun q _ =>
    (decNat q : Part (ℕ × Str)).bind fun r =>
      (U.eval r.2 []).bind fun xv =>
        (unpairStr xv : Part (Str × Str)).bind fun s =>
          (firstProgSearch cU r.1 s.1).map fun p => pairStr p s.2
  have hVfirst : Partrec₂ Vfirst := by
    refine ((primrec_decNat.comp Primrec.fst).to_comp.ofOption).bind ?_
    refine (U.partrec.comp (Computable.snd.comp Computable.snd) (Computable.const [])).bind ?_
    refine ((primrec_unpairStr.comp Primrec.snd).to_comp.ofOption).bind ?_
    exact ((partrec_firstProgSearch cU).comp
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      (Computable.fst.comp Computable.snd)).map
      (primrec₂_pairStr.to_comp.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  obtain ⟨c_f, hc_f⟩ := C_le_of_partrec U Vfirst hVfirst
  refine ⟨max c_id c_sim, c_f + 1, c_sim2, fun x => ?_⟩
  obtain ⟨p, hp_search, hp_len, hp_eval⟩ := firstProgSearch_spec hcU x
  refine ⟨p, hp_len, hp_eval, ?_, ?_, fun v => ⟨?_, ?_⟩⟩
  · have := hc_sim p x hp_eval; omega
  · have := hc_id p []; unfold C0 at *; omega
  · obtain ⟨q, hq_len, hq⟩ := exists_min_program U (pairStr p v) []
    have hmem : pairStr x v ∈ Vsim2 q [] := by
      simp only [Vsim2, Part.mem_bind_iff, Part.mem_map_iff]
      refine ⟨pairStr p v, hq, (p, v), by simp [unpairStr_pairStr], x, hp_eval, rfl⟩
    have := hc_sim2 q [] (pairStr x v) hmem
    unfold C0 at *; omega
  · obtain ⟨q, hq_len, hq⟩ := exists_min_program U (pairStr x v) []
    have hmem : pairStr p v ∈ Vfirst (encNat (C0 U x) ++ q) [] := by
      simp only [Vfirst, decNat_encNat, Part.coe_some, Part.bind_some, Part.mem_bind_iff,
        Part.mem_map_iff]
      refine ⟨pairStr x v, hq, (x, v), by simp [unpairStr_pairStr], p, hp_search, rfl⟩
    have hle := hc_f (encNat (C0 U x) ++ q) [] (pairStr p v) hmem
    rw [List.length_append, hq_len] at hle
    have hen := encNat_length_le (C0 U x)
    unfold C0 at *; omega

/-- Lemma 1 (Kolmogorov-Levin Symmetry of Information in pure complexity scale):
there exists `c_KL` depending only on `U` such that for all strings `a, b`,
`C U b a + C0 U a ≤ C0 U (pairStr a b) + c_KL * Nat.log2 (C0 U (pairStr a b) + 2)`. -/
theorem kolmogorov_levin_complexity_scale (U : UniversalDecompressor) :
    ∃ c_KL : ℕ, ∀ a b : Str,
      C U b a + C0 U a ≤ C0 U (pairStr a b) + c_KL * Nat.log2 (C0 U (pairStr a b) + 2) := by
  obtain ⟨cU, hcU⟩ := exists_code_of_universal U
  -- Projection bound: C0 U a ≤ C0 U (pairStr a b) + c_proj
  let Vfst : Str →. Str := fun s => (unpairStr s : Part (Str × Str)).map Prod.fst
  have hVfst : Partrec Vfst :=
    (primrec_unpairStr.to_comp.ofOption).map (Computable.fst.comp Computable.snd)
  obtain ⟨c_proj, hc_proj⟩ := C_comp_le U Vfst hVfst
  -- Stage enumerator for H_{m, r, Δ}: all a' having ≥ 2^(m + Δ - r) distinct companions b'
  -- such that pairStr a' b' appears in boundedOutputs cU t m 0.
  let stagePairs (t m : ℕ) : List (ℕ × ℕ) :=
    (dedupAppend [] (boundedOutputs cU t m 0)).filterMap fun w =>
      (unpairStr (natToStr w)).map fun p => (strToNat p.1, strToNat p.2)
  let stageH (params : List ℕ) (t : ℕ) : List ℕ :=
    let m := params.getD 0 0
    let r := params.getD 1 0
    let Δ := params.getD 2 0
    let pairs := stagePairs t m
    let as := dedupAppend [] (pairs.map Prod.fst)
    as.filter fun a' =>
      2 ^ (m + Δ - r) ≤ (dedupAppend [] ((pairs.filter (fun p => p.1 == a')).map Prod.snd)).length
  have hPrimPairs : Primrec₂ stagePairs := by
    have hded : Primrec₂ fun t m => dedupAppend [] (boundedOutputs cU t m 0) :=
      primrec₂_dedupAppend.comp (Primrec.const [])
        ((primrec_boundedOutputs cU).comp ((Primrec.fst.pair Primrec.snd).pair (Primrec.const 0)))
    refine Primrec.listFilterMap hded ?_
    refine Primrec.option_map (primrec_unpairStr.comp (primrec_natToStr.comp Primrec.snd)) ?_
    exact (primrec_strToNat.comp (Primrec.fst.comp Primrec.snd)).pair
      (primrec_strToNat.comp (Primrec.snd.comp Primrec.snd))
  have hPrimH : Primrec₂ stageH := by
    have hm : Primrec fun q : List ℕ × ℕ => q.1.getD 0 0 :=
      (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 0)
    have hr : Primrec fun q : List ℕ × ℕ => q.1.getD 1 0 :=
      (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 1)
    have hΔ : Primrec fun q : List ℕ × ℕ => q.1.getD 2 0 :=
      (Primrec.list_getD 0).comp Primrec.fst (Primrec.const 2)
    have hpairs : Primrec fun q : List ℕ × ℕ => stagePairs q.2 (q.1.getD 0 0) :=
      hPrimPairs.comp Primrec.snd hm
    have has : Primrec fun q : List ℕ × ℕ => dedupAppend [] ((stagePairs q.2 (q.1.getD 0 0)).map Prod.fst) :=
      primrec₂_dedupAppend.comp (Primrec.const [])
        (Primrec.list_map hpairs (Primrec.fst.comp Primrec.snd))
    -- filter has by decidable Primrec predicate
    have hpred : PrimrecPred fun z : (List ℕ × ℕ) × ℕ =>
        2 ^ (z.1.1.getD 0 0 + z.1.1.getD 2 0 - z.1.1.getD 1 0) ≤
          (dedupAppend []
            (((stagePairs z.1.2 (z.1.1.getD 0 0)).filter (fun p => p.1 == z.2)).map Prod.snd)).length := by
      have hlhs : Primrec fun z : (List ℕ × ℕ) × ℕ =>
          2 ^ (z.1.1.getD 0 0 + z.1.1.getD 2 0 - z.1.1.getD 1 0) :=
        primrec₂_pow.comp (Primrec.const 2)
          (Primrec.nat_sub.comp (Primrec.nat_add.comp (hm.comp Primrec.fst) (hΔ.comp Primrec.fst))
            (hr.comp Primrec.fst))
      have hfil : Primrec fun z : (List ℕ × ℕ) × ℕ =>
          (stagePairs z.1.2 (z.1.1.getD 0 0)).filter (fun p => p.1 == z.2) := by
        have hpairs' : Primrec fun z : (List ℕ × ℕ) × ℕ => stagePairs z.1.2 (z.1.1.getD 0 0) :=
          hpairs.comp Primrec.fst
        have h1 : Primrec fun z : (List ℕ × ℕ) × ℕ =>
            (List.filter (fun y : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => decide (y.2.1 = y.1.2))
              ((stagePairs z.1.2 (z.1.1.getD 0 0)).map (fun p => (z, p)))).map Prod.snd :=
          Primrec.list_map ((Primrec.listFilter (p := fun y : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => y.2.1 = y.1.2)
            (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).comp
            (Primrec.list_map hpairs' (Primrec.fst.pair Primrec.snd))) (Primrec.snd.comp Primrec.snd)
        refine h1.of_eq fun z => ?_
        have hgen : ∀ l : List (ℕ × ℕ),
            (List.filter (fun y : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => decide (y.2.1 = y.1.2))
              (l.map (fun p => (z, p)))).map Prod.snd = l.filter (fun p => p.1 == z.2) := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.map_cons, List.filter_cons]
            by_cases hxeq : x.1 = z.2
            · simp only [hxeq, decide_true, beq_self_eq_true, ↓reduceIte, List.map_cons, ih]
            · simp only [hxeq, decide_false, beq_eq_false_iff_ne.mpr hxeq, Bool.false_eq_true,
                ↓reduceIte, ih]
        exact hgen _
      have hrhs : Primrec fun z : (List ℕ × ℕ) × ℕ =>
          (dedupAppend [] (((stagePairs z.1.2 (z.1.1.getD 0 0)).filter (fun p => p.1 == z.2)).map Prod.snd)).length :=
        Primrec.list_length.comp (primrec₂_dedupAppend.comp (Primrec.const [])
          (Primrec.list_map hfil (Primrec.snd.comp Primrec.snd)))
      exact Primrec.nat_le.comp hlhs hrhs
    have hfilH : Primrec fun q : List ℕ × ℕ =>
        (List.filter (fun y : (List ℕ × ℕ) × ℕ =>
          decide (2 ^ (y.1.1.getD 0 0 + y.1.1.getD 2 0 - y.1.1.getD 1 0) ≤
            (dedupAppend []
              (((stagePairs y.1.2 (y.1.1.getD 0 0)).filter (fun p => p.1 == y.2)).map Prod.snd)).length))
          ((dedupAppend [] ((stagePairs q.2 (q.1.getD 0 0)).map Prod.fst)).map (fun x => (q, x)))).map
          Prod.snd :=
      Primrec.list_map ((Primrec.listFilter hpred).comp
        (Primrec.list_map has (Primrec.fst.pair Primrec.snd))) (Primrec.snd.comp Primrec.snd)
    refine hfilH.of_eq fun q => ?_
    have hgen : ∀ l : List ℕ,
        (List.filter (fun y : (List ℕ × ℕ) × ℕ =>
          decide (2 ^ (y.1.1.getD 0 0 + y.1.1.getD 2 0 - y.1.1.getD 1 0) ≤
            (dedupAppend []
              (((stagePairs y.1.2 (y.1.1.getD 0 0)).filter (fun p => p.1 == y.2)).map Prod.snd)).length))
          (l.map (fun x => (q, x)))).map Prod.snd =
        l.filter fun a' =>
          decide (2 ^ (q.1.getD 0 0 + q.1.getD 2 0 - q.1.getD 1 0) ≤
            (dedupAppend []
              (((stagePairs q.2 (q.1.getD 0 0)).filter (fun p => p.1 == a')).map Prod.snd)).length) := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hx : 2 ^ (q.1.getD 0 0 + q.1.getD 2 0 - q.1.getD 1 0) ≤
            (dedupAppend [] (((stagePairs q.2 (q.1.getD 0 0)).filter (fun p => p.1 == x)).map Prod.snd)).length
        · simp only [hx, decide_true, ↓reduceIte, List.map_cons, ih]
        · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
    exact hgen _
  obtain ⟨c_H, hc_H⟩ := complexity_of_stage_enum U 3 stageH hPrimH
  -- Stage enumerator for conditional fiber {b' : C0 U (pairStr a b') ≤ m} given a and [m]
  let stageFib (pa : List ℕ × Str) (t : ℕ) : List ℕ :=
    let m := pa.1.getD 0 0
    (stagePairs t m).filterMap fun p => if p.1 == strToNat pa.2 then some p.2 else none
  have hPrimFib : Primrec₂ stageFib := by
    have hm : Primrec fun q : (List ℕ × Str) × ℕ => q.1.1.getD 0 0 :=
      (Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0)
    have hpairs : Primrec fun q : (List ℕ × Str) × ℕ => stagePairs q.2 (q.1.1.getD 0 0) :=
      hPrimPairs.comp Primrec.snd hm
    refine Primrec.listFilterMap hpairs ?_
    have heq : PrimrecPred fun z : ((List ℕ × Str) × ℕ) × (ℕ × ℕ) =>
        z.2.1 = strToNat z.1.1.2 :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (primrec_strToNat.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    exact (Primrec.ite heq (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const none)).of_eq fun z => by
        by_cases h : z.2.1 = strToNat z.1.1.2 <;> simp [h]
  obtain ⟨c_fib, hc_fib⟩ := cond_complexity_of_stage_enum U 1 stageFib hPrimFib
  -- Choose explicit constant c_Δ so that for ALL m ≥ 0, Δ := 10 * log2(m+2) + c_Δ
  -- strictly beats the description length of every element in H_{m, r, Δ}.
  let c_base := 2 * Nat.log2 (c_proj + 2) + c_H + 18
  let c_Δ := max (c_proj + 1) (2 * c_base + 32)
  refine ⟨14 + c_Δ + c_fib, fun a b => ?_⟩
  set m := C0 U (pairStr a b)
  set r := C0 U a
  have hr_le : r ≤ m + c_proj := by
    have hmem : a ∈ Vfst (pairStr a b) := by simp [Vfst, unpairStr_pairStr]
    exact hc_proj (pairStr a b) [] a hmem
  set Δ := 10 * Nat.log2 (m + 2) + c_Δ
  have hΔ_ge : c_proj + 1 ≤ Δ := by omega
  -- Define exact fiber Fib(a') := {b' | C0 U (pairStr a' b') ≤ m}
  let Fib (a' : Str) : Set Str := {b' : Str | C0 U (pairStr a' b') ≤ m}
  have hFib_fin : ∀ a', (Fib a').Finite := fun a' => by
    have hfin := (finite_and_ncard_C_le U [] m).1
    exact hfin.preimage fun x _ y _ h => (pairStr_injective h).2
  -- First show (Fib a).ncard < 2^(m + Δ - r).
  have hFib_lt : (Fib a).ncard < 2 ^ (m + Δ - r) := by
    by_contra hge
    push Not at hge
    let H : Set Str := {a' : Str | 2 ^ (m + Δ - r) ≤ (Fib a').ncard}
    have hE := finite_and_ncard_C_le U [] m
    have hH_fin : H.Finite := by
      have hsub : H ⊆ (fun z => (unpairStr z).map Prod.fst |>.getD []) '' {z : Str | C0 U z ≤ m} := by
        intro a' ha'
        have hpos : 0 < (Fib a').ncard := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) ha'
        obtain ⟨b', hb'⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
        exact ⟨pairStr a' b', hb', by simp [unpairStr_pairStr]⟩
      exact (hE.1.image _).subset hsub
    have hMarkov : H.ncard * 2 ^ (m + Δ - r) < 2 ^ (m + 1) := by
      let Hf := hH_fin.toFinset
      let Ef := hE.1.toFinset
      have hsum_le : Hf.card * 2 ^ (m + Δ - r) ≤ Ef.card := by
        have h1 : Hf.card * 2 ^ (m + Δ - r) ≤ ∑ a' ∈ Hf, ((hFib_fin a').toFinset).card := by
          calc Hf.card * 2 ^ (m + Δ - r)
              = ∑ _a' ∈ Hf, 2 ^ (m + Δ - r) := by simp
            _ ≤ ∑ a' ∈ Hf, ((hFib_fin a').toFinset).card := by
              refine Finset.sum_le_sum fun a' ha' => ?_
              have haH : 2 ^ (m + Δ - r) ≤ (Fib a').ncard := hH_fin.mem_toFinset.mp ha'
              rwa [Set.ncard_eq_toFinset_card _ (hFib_fin a')] at haH
        have h2 : (∑ a' ∈ Hf, ((hFib_fin a').toFinset).card) ≤ Ef.card := by
          let img := Hf.biUnion fun a' => ((hFib_fin a').toFinset).image (fun b' => pairStr a' b')
          have hdisj : (Hf : Set Str).PairwiseDisjoint
              (fun a' => ((hFib_fin a').toFinset).image (fun b' => pairStr a' b')) := by
            intro a₁ _ a₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro z hz₁ hz₂
            simp only [Finset.mem_image] at hz₁ hz₂
            obtain ⟨b₁, _, rfl⟩ := hz₁
            obtain ⟨b₂, _, heq⟩ := hz₂
            exact hne (pairStr_injective heq).1.symm
          have hcard_eq : img.card = ∑ a' ∈ Hf, ((hFib_fin a').toFinset).card := by
            rw [Finset.card_biUnion hdisj]
            refine Finset.sum_congr rfl fun a' _ => ?_
            exact Finset.card_image_of_injective _ fun b₁ b₂ h => (pairStr_injective h).2
          have hsub_img : img ⊆ Ef := by
            intro z hz
            simp only [img, Finset.mem_biUnion, Finset.mem_image] at hz
            obtain ⟨a', _, b', hb', rfl⟩ := hz
            have hb_fib : b' ∈ Fib a' := (hFib_fin a').mem_toFinset.mp hb'
            exact hE.1.mem_toFinset.mpr hb_fib
          rw [← hcard_eq]
          exact Finset.card_le_card hsub_img
        exact le_trans h1 h2
      rw [Set.ncard_eq_toFinset_card H hH_fin]
      rw [Set.ncard_eq_toFinset_card _ hE.1] at hE
      exact lt_of_le_of_lt hsum_le hE.2
    have haH : a ∈ H := hge
    have hH_pos : 1 ≤ H.ncard := by
      exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem haH hH_fin)
    have hΔ_le_r : Δ ≤ r + 1 := by
      by_contra hgt
      have hexp : m + 1 ≤ m + Δ - r := by omega
      have hpow : 2 ^ (m + 1) ≤ 2 ^ (m + Δ - r) := Nat.pow_le_pow_right (by omega) hexp
      have : 2 ^ (m + Δ - r) ≤ H.ncard * 2 ^ (m + Δ - r) := Nat.le_mul_of_pos_left _ hH_pos
      omega
    have hH_card_lt : H.ncard < 2 ^ (r + 1 - Δ) := by
      have hmul : 2 ^ (r + 1 - Δ) * 2 ^ (m + Δ - r) = 2 ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [← hmul] at hMarkov
      exact Nat.lt_of_mul_lt_mul_right hMarkov
    have hH_enum : ∀ x, x ∈ H ↔ ∃ t, strToNat x ∈ stageH [m, r, Δ] t := by
      intro x
      constructor
      · intro hx
        have hx' : 2 ^ (m + Δ - r) ≤ (Fib x).ncard := hx
        let F := (hFib_fin x).toFinset
        have hFcard : 2 ^ (m + Δ - r) ≤ F.card := by
          rwa [Set.ncard_eq_toFinset_card _ (hFib_fin x)] at hx'
        have hstage : ∀ b' ∈ F, ∃ t, strToNat (pairStr x b') ∈ boundedOutputs cU t m 0 := by
          intro b' hb'
          have hC : C0 U (pairStr x b') ≤ m := (hFib_fin x).mem_toFinset.mp hb'
          exact (C_le_iff_exists_boundedOutputs hcU (pairStr x b') [] m).mp hC
        have hfin_max : ∀ G : Finset Str,
            (∀ b' ∈ G, ∃ t, strToNat (pairStr x b') ∈ boundedOutputs cU t m 0) →
            ∃ T, ∀ b' ∈ G, strToNat (pairStr x b') ∈ boundedOutputs cU T m 0 := by
          intro G
          induction G using Finset.induction with
          | empty => intro _; exact ⟨0, by simp⟩
          | insert b0 G' _ ih =>
            intro hg
            obtain ⟨T1, hT1⟩ := hg b0 (Finset.mem_insert_self _ _)
            obtain ⟨T2, hT2⟩ := ih (fun b' hb' => hg b' (Finset.mem_insert_of_mem hb'))
            refine ⟨max T1 T2, fun b' hb' => ?_⟩
            rcases Finset.mem_insert.mp hb' with rfl | hb''
            · exact mem_boundedOutputs_mono (le_max_left _ _) hT1
            · exact mem_boundedOutputs_mono (le_max_right _ _) (hT2 b' hb'')
        obtain ⟨T, hT⟩ := hfin_max F hstage
        refine ⟨T, ?_⟩
        simp only [stageH, List.getD_cons_zero, List.getD_cons_succ, List.mem_filter, decide_eq_true_eq]
        have hmem_pairs : ∀ b' ∈ F, (strToNat x, strToNat b') ∈ stagePairs T m := by
          intro b' hb'
          simp only [stagePairs, List.mem_filterMap]
          refine ⟨strToNat (pairStr x b'),
            (mem_dedupAppend).mpr (Or.inr (hT b' hb')), ?_⟩
          simp [natToStr_strToNat, unpairStr_pairStr]
        have hFne : F.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hFcard)
        obtain ⟨b0, hb0⟩ := hFne
        constructor
        · rw [mem_dedupAppend]; right
          exact List.mem_map.mpr ⟨(strToNat x, strToNat b0), hmem_pairs b0 hb0, rfl⟩
        · let L := dedupAppend [] (((stagePairs T m).filter (fun p => p.1 == strToNat x)).map Prod.snd)
          have hsub : F.image strToNat ⊆ L.toFinset := by
            intro w hw
            obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hw
            rw [List.mem_toFinset, mem_dedupAppend]; right
            exact List.mem_map.mpr ⟨(strToNat x, strToNat b'),
              List.mem_filter.mpr ⟨hmem_pairs b' hb', by simp⟩, rfl⟩
          have hcard1 : F.card = (F.image strToNat).card :=
            (Finset.card_image_of_injective _ strToNat_injective).symm
          have hcard2 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
          exact le_trans hFcard (le_trans (hcard1 ▸ Finset.card_le_card hsub) hcard2)
      · rintro ⟨T, hT⟩
        simp only [stageH, List.getD_cons_zero, List.getD_cons_succ, List.mem_filter, decide_eq_true_eq] at hT
        let L := dedupAppend [] (((stagePairs T m).filter (fun p => p.1 == strToNat x)).map Prod.snd)
        have hnodup : L.Nodup := nodup_dedupAppend List.nodup_nil _
        have hsub : ((L.map natToStr).toFinset : Set Str) ⊆ Fib x := by
          intro b' hb'
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hb'
          obtain ⟨w, hw, rfl⟩ := hb'
          have hw' : w ∈ ((stagePairs T m).filter (fun p => p.1 == strToNat x)).map Prod.snd := by
            simpa [L, mem_dedupAppend] using hw
          obtain ⟨⟨a1, b1⟩, hmem1, rfl⟩ := List.mem_map.mp hw'
          simp only [List.mem_filter, beq_iff_eq] at hmem1
          obtain ⟨hsp, ha1⟩ := hmem1
          simp only [stagePairs, List.mem_filterMap, Option.map_eq_some_iff] at hsp
          obtain ⟨z, hz, ⟨sa, sb⟩, hunp, hp⟩ := hsp
          have hsa : strToNat sa = strToNat x := by
            have := congrArg Prod.fst hp; dsimp at this; omega
          have hsb : strToNat sb = b1 := by
            have := congrArg Prod.snd hp; dsimp at this; exact this
          have hxa : sa = x := strToNat_injective hsa
          have hxb : sb = natToStr b1 := by rw [← hsb, natToStr_strToNat]
          rw [hxa, hxb] at hunp
          have hz_eq : natToStr z = pairStr x (natToStr b1) := unpairStr_sound hunp
          have hz_mem : strToNat (pairStr x (natToStr b1)) ∈ boundedOutputs cU T m 0 := by
            rw [← hz_eq, strToNat_natToStr]
            simpa [mem_dedupAppend] using hz
          exact (C_le_iff_exists_boundedOutputs hcU (pairStr x (natToStr b1)) [] m).mpr ⟨T, hz_mem⟩
        have hL_card : L.length = (L.map natToStr).toFinset.card := by
          rw [List.toFinset_card_of_nodup (hnodup.map natToStr_injective), List.length_map]
        have hle_ncard : L.length ≤ (Fib x).ncard := by
          rw [hL_card, ← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub (hFib_fin x)
        exact le_trans hT.2 hle_ncard
    have hC_a := hc_H [m, r, Δ] (2 ^ (r + 1 - Δ)) H rfl hH_enum hH_fin (le_of_lt hH_card_lt) a haH
    have hr_sub_pos : 1 ≤ r + 1 - Δ := by
      by_contra h0
      have hzero : r + 1 - Δ = 0 := by omega
      rw [hzero] at hH_card_lt
      omega
    have hlogK : Nat.log2 (2 ^ (r + 1 - Δ) + 1) ≤ r + 1 - Δ := by
      have h1 : 2 ^ (r + 1 - Δ) + 1 < 2 ^ (r + 1 - Δ + 1) := by
        rw [pow_succ]
        have : 2 ≤ 2 ^ (r + 1 - Δ) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (r + 1 - Δ) := Nat.pow_le_pow_right (by omega) hr_sub_pos
        omega
      have := (Nat.log2_lt (by omega : 2 ^ (r + 1 - Δ) + 1 ≠ 0)).mpr h1
      omega
    have henc_m : (encNat m).length ≤ 2 * Nat.log2 (m + 2) + 1 := encNat_length_le m
    have henc_r : (encNat r).length ≤ 2 * Nat.log2 (m + 2) + 2 * Nat.log2 (c_proj + 2) + 3 := by
      have h1 := encNat_length_le r
      have h2 : Nat.log2 (r + 2) ≤ Nat.log2 (m + c_proj + 2) := log2_mono (by omega)
      have h3 := log2_add_const_le m c_proj
      omega
    have henc_Δ : (encNat Δ).length ≤ 2 * Nat.log2 (m + 2) + 2 * Nat.log2 (c_Δ + 2) + 11 := by
      have h1 := encNat_length_le Δ
      have h2 : Δ + 2 ≤ (10 * Nat.log2 (m + 2) + 2) + (c_Δ + 2) := by omega
      have h3 := le_trans (log2_mono h2) (log2_add_le (10 * Nat.log2 (m + 2) + 2) (c_Δ + 2))
      have h4 := log2_ten_mul_le (Nat.log2 (m + 2))
      omega
    have henc_all : (encNatList [m, r, Δ]).length =
        (encNat m).length + (encNat r).length + (encNat Δ).length := by
      simp [encNatList, List.length_append, add_assoc]
    have h4log := four_mul_log2_le c_Δ
    have hC_a' : r ≤ (encNat m).length + (encNat r).length + (encNat Δ).length +
        (r + 1 - Δ) + c_H := by
      have hr_eq : C0 U a = r := rfl
      rw [hr_eq, henc_all] at hC_a
      linarith
    have hcontra : r < r := by
      have h1 : r ≤ 6 * Nat.log2 (m + 2) + 2 * Nat.log2 (c_proj + 2) +
          2 * Nat.log2 (c_Δ + 2) + 15 + (r + 1 - Δ) + c_H := by linarith
      have h2 : 2 * (2 * Nat.log2 (c_Δ + 2)) ≤ c_Δ + 16 := by linarith
      have h3 : 2 * c_base + 32 ≤ c_Δ := le_max_right _ _
      have h4 : c_base = 2 * Nat.log2 (c_proj + 2) + c_H + 18 := rfl
      have h5 : Δ = 10 * Nat.log2 (m + 2) + c_Δ := rfl
      have h6 : Δ ≤ r + 1 := hΔ_le_r
      have h7 : r + 1 - Δ + Δ = r + 1 := Nat.sub_add_cancel h6
      linarith
    exact lt_irrefl r hcontra
  have hb_mem : b ∈ Fib a := show C0 U (pairStr a b) ≤ m from le_rfl
  have hFib_enum : ∀ x, x ∈ Fib a ↔ ∃ t, strToNat x ∈ stageFib ([m], a) t := by
    intro x
    constructor
    · intro hx
      obtain ⟨T, hT⟩ := (C_le_iff_exists_boundedOutputs hcU (pairStr a x) [] m).mp hx
      refine ⟨T, ?_⟩
      simp only [stageFib, List.getD_cons_zero, List.mem_filterMap]
      refine ⟨(strToNat a, strToNat x), ?_, by simp⟩
      simp only [stagePairs, List.mem_filterMap]
      refine ⟨strToNat (pairStr a x), mem_dedupAppend.mpr (Or.inr hT), ?_⟩
      simp [natToStr_strToNat, unpairStr_pairStr]
    · rintro ⟨T, hT⟩
      simp only [stageFib, List.getD_cons_zero, List.mem_filterMap] at hT
      obtain ⟨⟨a1, b1⟩, hsp, hite⟩ := hT
      split_ifs at hite with ha1
      · simp only [beq_iff_eq] at ha1
        simp only [Option.some.injEq] at hite
        simp only [stagePairs, List.mem_filterMap, Option.map_eq_some_iff] at hsp
        obtain ⟨z, hz, ⟨sa, sb⟩, hunp, hp⟩ := hsp
        have hsa : sa = a := strToNat_injective (by
          have := congrArg Prod.fst hp; dsimp at this; omega)
        have hsb : sb = x := strToNat_injective (by
          have := congrArg Prod.snd hp; dsimp at this; omega)
        rw [hsa, hsb] at hunp
        have hz_eq : natToStr z = pairStr a x := unpairStr_sound hunp
        have hz_mem : strToNat (pairStr a x) ∈ boundedOutputs cU T m 0 := by
          rw [← hz_eq, strToNat_natToStr]
          simpa [mem_dedupAppend] using hz
        exact (C_le_iff_exists_boundedOutputs hcU (pairStr a x) [] m).mpr ⟨T, hz_mem⟩
  have hC_ba := hc_fib [m] a (2 ^ (m + Δ - r)) (Fib a) rfl hFib_enum (hFib_fin a) (le_of_lt hFib_lt) b hb_mem
  have hlogK : Nat.log2 (2 ^ (m + Δ - r) + 1) ≤ m + Δ - r := by
    have hpos : 1 ≤ m + Δ - r := by omega
    have h1 : 2 ^ (m + Δ - r) + 1 < 2 ^ (m + Δ - r + 1) := by
      rw [pow_succ]
      have : 2 ≤ 2 ^ (m + Δ - r) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + Δ - r) := Nat.pow_le_pow_right (by omega) hpos
      omega
    have := (Nat.log2_lt (by omega : 2 ^ (m + Δ - r) + 1 ≠ 0)).mpr h1
    omega
  have henc_m : (encNatList [m]).length ≤ 2 * Nat.log2 (m + 2) + 1 := by
    simpa [encNatList] using encNat_length_le m
  have hlog_pos := log2_pos_of_add_two m
  have hsub : m + Δ - r + r = m + Δ := by omega
  have hconst_le : 1 + c_Δ + c_fib ≤ (1 + c_Δ + c_fib) * Nat.log2 (m + 2) :=
    Nat.le_mul_of_pos_right _ hlog_pos
  have hC_ba' : C U b a + r ≤ m + Δ + 2 * Nat.log2 (m + 2) + 1 + c_fib := by
    have := Nat.add_le_add_right hC_ba r
    linarith
  have hΔ_eq : Δ = 10 * Nat.log2 (m + 2) + c_Δ := rfl
  have hgoal : C U b a + r ≤ m + (14 + c_Δ + c_fib) * Nat.log2 (m + 2) := by
    have h1 : 12 * Nat.log2 (m + 2) + (1 + c_Δ + c_fib) ≤
        12 * Nat.log2 (m + 2) + (1 + c_Δ + c_fib) * Nat.log2 (m + 2) :=
      Nat.add_le_add_left hconst_le _
    have h2 : 12 * Nat.log2 (m + 2) + (1 + c_Δ + c_fib) * Nat.log2 (m + 2) ≤
        (14 + c_Δ + c_fib) * Nat.log2 (m + 2) := by
      have : 12 * Nat.log2 (m + 2) + (1 + c_Δ + c_fib) * Nat.log2 (m + 2) =
          (13 + c_Δ + c_fib) * Nat.log2 (m + 2) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by omega)
    linarith
  exact hgoal

end StepZeroAndKL

/-! ## Section 4: Pure-Integer Greedy XOR-Shift Covering and Gacs-Korner Obstruction -/

section GreedyXorCovering

private lemma nat_xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private lemma nat_xor_cancel_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma length_filter_add_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

/-- Pure-integer Bernoulli bound: `2 * (D - 1)^D < D^D` for all `D ≥ 1`. -/
lemma two_mul_pred_pow_lt (D : ℕ) (hD : 1 ≤ D) : 2 * (D - 1) ^ D < D ^ D := by
  rcases Nat.eq_or_lt_of_le hD with rfl | hD2
  · norm_num
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hbinom : ∀ k : ℕ, 1 ≤ k → a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp [pow_one]
        | succ k' =>
          have ih' := ih (by omega)
          simp only [Nat.add_sub_cancel] at ih' ⊢
          rw [pow_succ (a + 1), pow_succ a (k' + 1)]
          calc a ^ (k' + 1) * a + (k' + 1 + 1) * a ^ (k' + 1)
              ≤ a ^ (k' + 1) * a + (k' + 1 + 1) * a ^ (k' + 1) + (k' + 1) * a ^ k' := Nat.le_add_right _ _
            _ = (a ^ (k' + 1) + (k' + 1) * a ^ k') * (a + 1) := by rw [pow_succ a k']; ring
            _ ≤ (a + 1) ^ (k' + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) ih'
    have h1 := hbinom (a + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have ha_pos : 0 < a ^ a := Nat.pow_pos (by omega)
    have h2 : a ^ (a + 1) + (a + 1) * a ^ a = (2 * a + 1) * a ^ a := by rw [pow_succ]; ring
    have h3 : 2 * a ^ (a + 1) = (2 * a) * a ^ a := by rw [pow_succ]; ring
    nlinarith

/-- Number of elements of `U` hit by shifting `A` by `r` (`(w ^^^ r) ∈ A`). -/
def hitCount (U A : List ℕ) (r : ℕ) : ℕ :=
  (U.filter (fun w => decide ((w ^^^ r) ∈ A))).length

/-- Lexicographically first shift `r < 2^n` maximizing `hitCount U A r`. -/
def greedyBestShift (n : ℕ) (U A : List ℕ) : ℕ :=
  (List.range (2 ^ n)).foldl
    (fun best r => if hitCount U A best < hitCount U A r then r else best) 0

/-- Single greedy covering step: choose the best shift `r`, remove hit elements from `U`,
and append `r` to the shift list. -/
def greedyStep (n : ℕ) (A : List ℕ) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let r := greedyBestShift n st.1 A
  (st.1.filter (fun w => decide ((w ^^^ r) ∉ A)), st.2 ++ [r])

/-- Deterministic greedy XOR-shift cover of `{0,1}^n` (represented as `List.range (2^n)`)
after `M` steps. -/
def greedyXorCover (n : ℕ) (A : List ℕ) (M : ℕ) : List ℕ :=
  ((greedyStep n A)^[M] (List.range (2 ^ n), [])).2

private lemma foldl_best_ge (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    f init ≤ f (l.foldl (fun best r => if f best < f r then r else best) init) ∧
    ∀ r ∈ l, f r ≤ f (l.foldl (fun best r => if f best < f r then r else best) init) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, by simp⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with hlt
    · obtain ⟨h1, h2⟩ := ih x
      refine ⟨le_trans (le_of_lt hlt) h1, ?_⟩
      rintro r (rfl | hr)
      · exact h1
      · exact h2 r hr
    · obtain ⟨h1, h2⟩ := ih init
      refine ⟨h1, ?_⟩
      rintro r (rfl | hr)
      · exact le_trans (Nat.le_of_not_lt hlt) h1
      · exact h2 r hr

private lemma foldl_best_lt (f : ℕ → ℕ) (l : List ℕ) (init B : ℕ)
    (hinit : init < B) (hl : ∀ r ∈ l, r < B) :
    l.foldl (fun best r => if f best < f r then r else best) init < B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih x (hl x (by simp)) (fun r hr => hl r (by simp [hr]))
    · exact ih init hinit (fun r hr => hl r (by simp [hr]))

lemma greedyBestShift_lt (n : ℕ) (U A : List ℕ) : greedyBestShift n U A < 2 ^ n :=
  foldl_best_lt (hitCount U A) (List.range (2 ^ n)) 0 (2 ^ n)
    (Nat.pos_of_ne_zero (by positivity)) (fun _ hr => List.mem_range.mp hr)

lemma greedyBestShift_max (n : ℕ) (U A : List ℕ) {r : ℕ} (hr : r < 2 ^ n) :
    hitCount U A r ≤ hitCount U A (greedyBestShift n U A) :=
  (foldl_best_ge (hitCount U A) (List.range (2 ^ n)) 0).2 r (List.mem_range.mpr hr)

lemma hitCount_sum_eq (n : ℕ) (U A : List ℕ) (hU_nd : U.Nodup)
    (hU_lt : ∀ w ∈ U, w < 2 ^ n) (hA_lt : ∀ a ∈ A, a < 2 ^ n) :
    ∑ r ∈ Finset.range (2 ^ n), hitCount U A r = U.length * A.toFinset.card := by
  have hhit : ∀ r, hitCount U A r = (U.toFinset.filter (fun w => (w ^^^ r) ∈ A.toFinset)).card := by
    intro r
    unfold hitCount
    have hnd : (U.filter (fun w => decide ((w ^^^ r) ∈ A))).Nodup := hU_nd.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext w
    simp
  simp_rw [hhit]
  have hswap : ∑ r ∈ Finset.range (2 ^ n), (U.toFinset.filter (fun w => (w ^^^ r) ∈ A.toFinset)).card =
      ∑ w ∈ U.toFinset, ((Finset.range (2 ^ n)).filter (fun r => (w ^^^ r) ∈ A.toFinset)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ w ∈ U.toFinset,
      ((Finset.range (2 ^ n)).filter (fun r => (w ^^^ r) ∈ A.toFinset)).card = A.toFinset.card := by
    intro w hw
    have hw_lt : w < 2 ^ n := hU_lt w (List.mem_toFinset.mp hw)
    refine Finset.card_bij (fun r _ => w ^^^ r) ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ heq
      have := congrArg (fun z => w ^^^ z) heq
      simpa [nat_xor_cancel_left] using this
    · intro a ha
      have ha_lt : a < 2 ^ n := hA_lt a (List.mem_toFinset.mp ha)
      refine ⟨w ^^^ a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.xor_lt_two_pow hw_lt ha_lt), ?_⟩, ?_⟩
      · simpa [nat_xor_cancel_left] using ha
      · exact nat_xor_cancel_left w a
  rw [Finset.sum_congr rfl hinner]
  simp [List.toFinset_card_of_nodup hU_nd]

/-- Pure-integer greedy XOR-shift covering theorem:
if `n ≥ 1`, `D ≥ 1`, and `D * |A| ≥ 2^n`, then `greedyXorCover n A (n * D)` has length `n * D`,
all shifts `< 2^n`, and covers every element of `{0,1}^n`. -/
theorem greedy_xor_cover_complete (n D : ℕ) (hn : 1 ≤ n) (hD : 1 ≤ D) (A : List ℕ)
    (hA_lt : ∀ a ∈ A, a < 2 ^ n) (hDense : 2 ^ n ≤ D * A.toFinset.card) :
    (greedyXorCover n A (n * D)).length = n * D ∧
    (∀ r ∈ greedyXorCover n A (n * D), r < 2 ^ n) ∧
    (∀ w < 2 ^ n, ∃ r ∈ greedyXorCover n A (n * D), (w ^^^ r) ∈ A) := by
  have hinv : ∀ t : ℕ,
      let st := (greedyStep n A)^[t] (List.range (2 ^ n), [])
      st.1.Nodup ∧
      (∀ w ∈ st.1, w < 2 ^ n) ∧
      st.2.length = t ∧
      (∀ r ∈ st.2, r < 2 ^ n) ∧
      (∀ w < 2 ^ n, w ∉ st.1 → ∃ r ∈ st.2, (w ^^^ r) ∈ A) ∧
      D ^ t * st.1.length ≤ (D - 1) ^ t * 2 ^ n := by
    intro t
    induction t with
    | zero =>
      refine ⟨List.nodup_range, fun w hw => List.mem_range.mp hw, rfl, by simp, ?_, by simp⟩
      intro w hw hnot
      exact absurd (List.mem_range.mpr hw) hnot
    | succ t ih =>
      obtain ⟨hnd, hlt, hlen, hrlt, hcov, hcard⟩ := ih
      rw [Function.iterate_succ_apply']
      set st := (greedyStep n A)^[t] (List.range (2 ^ n), [])
      set r := greedyBestShift n st.1 A
      have hnd' : (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).Nodup := hnd.filter _
      have hlt' : ∀ w ∈ st.1.filter (fun w => decide ((w ^^^ r) ∉ A)), w < 2 ^ n :=
        fun w hw => hlt w (List.mem_filter.mp hw).1
      have hlen' : (st.2 ++ [r]).length = t + 1 := by simp [hlen]
      have hrlt' : ∀ r' ∈ st.2 ++ [r], r' < 2 ^ n := by
        intro r' hr'
        rcases List.mem_append.mp hr' with h1 | h2
        · exact hrlt r' h1
        · rw [List.mem_singleton.mp h2]; exact greedyBestShift_lt n st.1 A
      have hcov' : ∀ w < 2 ^ n, w ∉ st.1.filter (fun w => decide ((w ^^^ r) ∉ A)) →
          ∃ r' ∈ st.2 ++ [r], (w ^^^ r') ∈ A := by
        intro w hw hnot
        by_cases hwin : w ∈ st.1
        · refine ⟨r, List.mem_append_right _ (List.mem_singleton_self r), ?_⟩
          by_contra hnotA
          exact hnot (List.mem_filter.mpr ⟨hwin, by simp [hnotA]⟩)
        · obtain ⟨r', hr', hA'⟩ := hcov w hw hwin
          exact ⟨r', List.mem_append_left _ hr', hA'⟩
      -- Contraction step: D * |U_{t+1}| ≤ (D - 1) * |U_t|
      have hsum := hitCount_sum_eq n st.1 A hnd hlt hA_lt
      have hsum_le : ∑ r' ∈ Finset.range (2 ^ n), hitCount st.1 A r' ≤ 2 ^ n * hitCount st.1 A r := by
        calc ∑ r' ∈ Finset.range (2 ^ n), hitCount st.1 A r'
            ≤ ∑ _r' ∈ Finset.range (2 ^ n), hitCount st.1 A r :=
              Finset.sum_le_sum fun r' hr' => greedyBestShift_max n st.1 A (Finset.mem_range.mp hr')
          _ = 2 ^ n * hitCount st.1 A r := by simp
      have hsplit : (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length + hitCount st.1 A r =
          st.1.length := by
        unfold hitCount
        have := length_filter_add_filter_not st.1 (fun w => decide ((w ^^^ r) ∈ A))
        have heq : (st.1.filter (fun w => !decide ((w ^^^ r) ∈ A))) =
            st.1.filter (fun w => decide ((w ^^^ r) ∉ A)) := by
          congr 1; funext w; by_cases h : (w ^^^ r) ∈ A <;> simp [h]
        rw [heq] at this
        omega
      have hstep_mul : D * (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length ≤
          (D - 1) * st.1.length := by
        have h2n_pos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
        have h1 : st.1.length * A.toFinset.card ≤ 2 ^ n * hitCount st.1 A r := hsum ▸ hsum_le
        have h2 : 2 ^ n * st.1.length ≤ D * (2 ^ n * hitCount st.1 A r) := by
          calc 2 ^ n * st.1.length
              ≤ (D * A.toFinset.card) * st.1.length := Nat.mul_le_mul_right _ hDense
            _ = D * (st.1.length * A.toFinset.card) := by ring
            _ ≤ D * (2 ^ n * hitCount st.1 A r) := Nat.mul_le_mul_left D h1
        have h3 : 2 ^ n * (D * (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length) +
            2 ^ n * st.1.length ≤ 2 ^ n * (D * st.1.length) := by
          calc 2 ^ n * (D * (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length) + 2 ^ n * st.1.length
              ≤ 2 ^ n * (D * (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length) +
                  D * (2 ^ n * hitCount st.1 A r) := Nat.add_le_add_left h2 _
            _ = 2 ^ n * (D * ((st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length + hitCount st.1 A r)) := by ring
            _ = 2 ^ n * (D * st.1.length) := by rw [hsplit]
        have h4 : D * (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length + st.1.length ≤
            D * st.1.length := by
          have : 2 ^ n * (D * (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length + st.1.length) ≤
              2 ^ n * (D * st.1.length) := by linarith
          exact Nat.le_of_mul_le_mul_left this h2n_pos
        have hsub : (D - 1) * st.1.length + st.1.length = D * st.1.length := by
          cases D with
          | zero => omega
          | succ D' => simp [Nat.succ_mul]
        omega
      have hcard' : D ^ (t + 1) * (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length ≤
          (D - 1) ^ (t + 1) * 2 ^ n := by
        calc D ^ (t + 1) * (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length
            = D ^ t * (D * (st.1.filter (fun w => decide ((w ^^^ r) ∉ A))).length) := by
              rw [pow_succ]; ring
          _ ≤ D ^ t * ((D - 1) * st.1.length) := Nat.mul_le_mul_left _ hstep_mul
          _ = (D - 1) * (D ^ t * st.1.length) := by ring
          _ ≤ (D - 1) * ((D - 1) ^ t * 2 ^ n) := Nat.mul_le_mul_left _ hcard
          _ = (D - 1) ^ (t + 1) * 2 ^ n := by rw [pow_succ]; ring
      exact ⟨hnd', hlt', hlen', hrlt', hcov', hcard'⟩
  obtain ⟨_, _, hlen, hrlt, hcov, hcard⟩ := hinv (n * D)
  have hpow_strict : 2 ^ n * (D - 1) ^ (n * D) < D ^ (n * D) := by
    have h1 := two_mul_pred_pow_lt D hD
    have h2 := Nat.pow_lt_pow_left h1 (by omega : n ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm D n] at h2
    exact h2
  have hDM_pos : 0 < D ^ (n * D) := Nat.pow_pos (by omega)
  have hU_zero : ((greedyStep n A)^[n * D] (List.range (2 ^ n), [])).1.length = 0 := by
    have hlt1 : D ^ (n * D) * ((greedyStep n A)^[n * D] (List.range (2 ^ n), [])).1.length <
        D ^ (n * D) * 1 := by
      have : (D - 1) ^ (n * D) * 2 ^ n = 2 ^ n * (D - 1) ^ (n * D) := mul_comm _ _
      linarith
    have := Nat.lt_of_mul_lt_mul_left hlt1
    omega
  have hU_nil : ((greedyStep n A)^[n * D] (List.range (2 ^ n), [])).1 = [] :=
    List.eq_nil_of_length_eq_zero hU_zero
  refine ⟨hlen, hrlt, fun w hw => hcov w hw ?_⟩
  rw [hU_nil]
  simp

lemma primrec_hitCount : Primrec fun a : (List ℕ × List ℕ) × ℕ => hitCount a.1.1 a.1.2 a.2 := by
  have hmem : PrimrecPred fun z : ((List ℕ × List ℕ) × ℕ) × ℕ => (z.2 ^^^ z.1.2) ∈ z.1.1.2 := by
    have hxor : Primrec fun z : ((List ℕ × List ℕ) × ℕ) × ℕ => z.2 ^^^ z.1.2 :=
      primrec₂_natXor.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
    have hA : Primrec fun z : ((List ℕ × List ℕ) × ℕ) × ℕ => z.1.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hidx : Primrec fun z : ((List ℕ × List ℕ) × ℕ) × ℕ => z.1.1.2.idxOf (z.2 ^^^ z.1.2) :=
      Primrec.list_idxOf.comp hxor hA
    exact (Primrec.nat_lt.comp hidx (Primrec.list_length.comp hA)).of_eq fun z =>
      List.idxOf_lt_length_iff (a := z.2 ^^^ z.1.2) (l := z.1.1.2)
  have hfil : Primrec fun a : (List ℕ × List ℕ) × ℕ =>
      (List.filter (fun z : ((List ℕ × List ℕ) × ℕ) × ℕ => decide ((z.2 ^^^ z.1.2) ∈ z.1.1.2))
        (a.1.1.map (fun w => (a, w)))).length :=
    Primrec.list_length.comp ((Primrec.listFilter hmem).comp
      (Primrec.list_map (Primrec.fst.comp Primrec.fst) (Primrec.fst.pair Primrec.snd)))
  refine hfil.of_eq fun a => ?_
  unfold hitCount
  have hgen : ∀ l : List ℕ,
      (List.filter (fun z : ((List ℕ × List ℕ) × ℕ) × ℕ => decide ((z.2 ^^^ z.1.2) ∈ z.1.1.2))
        (l.map (fun w => (a, w)))).length = (l.filter (fun w => decide ((w ^^^ a.2) ∈ a.1.2))).length := by
    intro l; induction l with
    | nil => rfl
    | cons w ws ih => by_cases h : (w ^^^ a.2) ∈ a.1.2 <;> simp [h, ih]
  exact hgen a.1.1

lemma primrec_greedyBestShift : Primrec fun a : (ℕ × List ℕ) × List ℕ =>
    greedyBestShift a.1.1 a.1.2 a.2 := by
  have hrange : Primrec fun a : (ℕ × List ℕ) × List ℕ => List.range (2 ^ a.1.1) :=
    Primrec.list_range.comp (primrec₂_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
  refine Primrec.list_foldl (f := fun a : (ℕ × List ℕ) × List ℕ => List.range (2 ^ a.1.1))
    (g := fun _ => 0)
    (h := fun (a : (ℕ × List ℕ) × List ℕ) (p : ℕ × ℕ) =>
      if hitCount a.1.2 a.2 p.1 < hitCount a.1.2 a.2 p.2 then p.2 else p.1)
    hrange (Primrec.const 0) ?_
  have hUA : Primrec fun q : ((ℕ × List ℕ) × List ℕ) × (ℕ × ℕ) => (q.1.1.2, q.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)
  have hlt : PrimrecPred fun q : ((ℕ × List ℕ) × List ℕ) × (ℕ × ℕ) =>
      hitCount q.1.1.2 q.1.2 q.2.1 < hitCount q.1.1.2 q.1.2 q.2.2 :=
    Primrec.nat_lt.comp
      (primrec_hitCount.comp (hUA.pair (Primrec.fst.comp Primrec.snd)))
      (primrec_hitCount.comp (hUA.pair (Primrec.snd.comp Primrec.snd)))
  exact Primrec.ite hlt (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)

lemma primrec_greedyXorCover : Primrec fun a : (ℕ × List ℕ) × ℕ =>
    greedyXorCover a.1.1 a.1.2 a.2 := by
  have hstep : Primrec₂ fun (nA : ℕ × List ℕ) (st : List ℕ × List ℕ) => greedyStep nA.1 nA.2 st := by
    have hr : Primrec fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) =>
        greedyBestShift q.1.1 q.2.1 q.1.2 :=
      primrec_greedyBestShift.comp
        (((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.snd.comp Primrec.fst))
    have hnotmem : PrimrecPred fun z : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
        (z.2 ^^^ greedyBestShift z.1.1.1 z.1.2.1 z.1.1.2) ∉ z.1.1.2 := by
      have hxor : Primrec fun z : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          z.2 ^^^ greedyBestShift z.1.1.1 z.1.2.1 z.1.1.2 :=
        primrec₂_natXor.comp Primrec.snd (hr.comp Primrec.fst)
      have hA : Primrec fun z : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ => z.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hidx : Primrec fun z : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
          z.1.1.2.idxOf (z.2 ^^^ greedyBestShift z.1.1.1 z.1.2.1 z.1.1.2) :=
        Primrec.list_idxOf.comp hxor hA
      exact (Primrec.nat_le.comp (Primrec.list_length.comp hA) hidx).of_eq fun z => by
        have h := List.idxOf_lt_length_iff (a := z.2 ^^^ greedyBestShift z.1.1.1 z.1.2.1 z.1.1.2) (l := z.1.1.2)
        constructor
        · intro hle hmem; have := h.mpr hmem; omega
        · intro hnot; by_contra hlt; exact hnot (h.mp (Nat.lt_of_not_ge hlt))
    have hfil : Primrec fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) =>
        q.2.1.filter (fun w => decide ((w ^^^ greedyBestShift q.1.1 q.2.1 q.1.2) ∉ q.1.2)) := by
      have h1 : Primrec fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) =>
          (List.filter (fun z : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
            decide ((z.2 ^^^ greedyBestShift z.1.1.1 z.1.2.1 z.1.1.2) ∉ z.1.1.2))
            (q.2.1.map (fun w => (q, w)))).map Prod.snd :=
        Primrec.list_map ((Primrec.listFilter hnotmem).comp
          (Primrec.list_map (Primrec.fst.comp Primrec.snd) (Primrec.fst.pair Primrec.snd)))
          (Primrec.snd.comp Primrec.snd)
      refine h1.of_eq fun q => ?_
      have hgen : ∀ l : List ℕ,
          (List.filter (fun z : ((ℕ × List ℕ) × (List ℕ × List ℕ)) × ℕ =>
            decide ((z.2 ^^^ greedyBestShift z.1.1.1 z.1.2.1 z.1.1.2) ∉ z.1.1.2))
            (l.map (fun w => (q, w)))).map Prod.snd =
          l.filter (fun w => decide ((w ^^^ greedyBestShift q.1.1 q.2.1 q.1.2) ∉ q.1.2)) := by
        intro l; induction l with
        | nil => rfl
        | cons w ws ih =>
          simp only [List.map_cons, List.filter_cons]
          by_cases h : (w ^^^ greedyBestShift q.1.1 q.2.1 q.1.2) ∉ q.1.2
          · rw [decide_eq_true h]; simp only [↓reduceIte, List.map_cons, ih]
          · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ↓reduceIte, ih]
      exact hgen q.2.1
    exact hfil.pair (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd) hr)
  have hinit : Primrec fun a : (ℕ × List ℕ) × ℕ => (List.range (2 ^ a.1.1), ([] : List ℕ)) :=
    (Primrec.list_range.comp (primrec₂_pow.comp (Primrec.const 2)
      (Primrec.fst.comp Primrec.fst))).pair (Primrec.const [])
  exact Primrec.snd.comp (Primrec.nat_iterate Primrec.snd hinit
    (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

/-- Proposition 4 (Sharp Gacs-Korner density boundary):
any product XOR-shift cover `R` of `{0,1}^{n₁} × {0,1}^{n₂}` by a subset `A` of cardinality
`≤ 2^(n₁ + n₂ - I)` must satisfy `|R| ≥ 2^I`, and therefore contains a shift pair `(r₁, r₂)`
with plain Kolmogorov complexity `C0 U (pairStr (natToBits n₁ r₁) (natToBits n₂ r₂)) ≥ I`. -/
theorem gacs_korner_cover_lower_bound (U : UniversalDecompressor) (n₁ n₂ I : ℕ)
    (hI : I ≤ n₁ + n₂) (A R : Finset (ℕ × ℕ))
    (hA_card : A.card ≤ 2 ^ (n₁ + n₂ - I))
    (hR_lt : ∀ r ∈ R, r.1 < 2 ^ n₁ ∧ r.2 < 2 ^ n₂)
    (hCov : ∀ x < 2 ^ n₁, ∀ y < 2 ^ n₂, ∃ r ∈ R, (x ^^^ r.1, y ^^^ r.2) ∈ A) :
    2 ^ I ≤ R.card ∧
    ∃ r ∈ R, I ≤ C0 U (pairStr (natToBits n₁ r.1) (natToBits n₂ r.2)) := by
  have hcard : 2 ^ I ≤ R.card := by
    let box := Finset.range (2 ^ n₁) ×ˢ Finset.range (2 ^ n₂)
    have hsub : box ⊆ R.biUnion fun r => A.image fun a => (a.1 ^^^ r.1, a.2 ^^^ r.2) := by
      intro p hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      obtain ⟨r, hr, ha⟩ := hCov p.1 (Finset.mem_range.mp hx) p.2 (Finset.mem_range.mp hy)
      refine Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨(p.1 ^^^ r.1, p.2 ^^^ r.2), ha, ?_⟩⟩
      exact Prod.ext (nat_xor_cancel_right p.1 r.1) (nat_xor_cancel_right p.2 r.2)
    have hle : box.card ≤ R.card * A.card := by
      calc box.card
          ≤ (R.biUnion fun r => A.image fun a => (a.1 ^^^ r.1, a.2 ^^^ r.2)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ r ∈ R, (A.image fun a => (a.1 ^^^ r.1, a.2 ^^^ r.2)).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ R, A.card := Finset.sum_le_sum fun r _ => Finset.card_image_le
        _ = R.card * A.card := by simp
    have hbox : box.card = 2 ^ n₁ * 2 ^ n₂ := by simp [box]
    have hprod : 2 ^ n₁ * 2 ^ n₂ = 2 ^ I * 2 ^ (n₁ + n₂ - I) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (n₁ + n₂ - I) := Nat.pos_of_ne_zero (by positivity)
    have hmul : 2 ^ I * 2 ^ (n₁ + n₂ - I) ≤ R.card * 2 ^ (n₁ + n₂ - I) := by
      calc 2 ^ I * 2 ^ (n₁ + n₂ - I)
          = box.card := by rw [hbox, hprod]
        _ ≤ R.card * A.card := hle
        _ ≤ R.card * 2 ^ (n₁ + n₂ - I) := Nat.mul_le_mul_left _ hA_card
    exact Nat.le_of_mul_le_mul_right hmul hpos
  refine ⟨hcard, ?_⟩
  let enc : ℕ × ℕ → Str := fun r => pairStr (natToBits n₁ r.1) (natToBits n₂ r.2)
  have hinj : Set.InjOn enc (R : Set (ℕ × ℕ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have ⟨h1, h2⟩ := pairStr_injective heq
    have ⟨hr₁1, hr₁2⟩ := hR_lt r₁ hr₁
    have ⟨hr₂1, hr₂2⟩ := hR_lt r₂ hr₂
    have e1 : r₁.1 = r₂.1 := by
      have := congrArg bitsToNat h1
      rwa [bitsToNat_natToBits hr₁1, bitsToNat_natToBits hr₂1] at this
    have e2 : r₁.2 = r₂.2 := by
      have := congrArg bitsToNat h2
      rwa [bitsToNat_natToBits hr₁2, bitsToNat_natToBits hr₂2] at this
    exact Prod.ext e1 e2
  have himg_card : (R.image enc).card = R.card := Finset.card_image_of_injOn hinj
  have hlow := finite_and_ncard_C_lt U [] I
  by_contra hall
  push Not at hall
  have hsub_low : ((R.image enc : Finset Str) : Set Str) ⊆ {z : Str | C0 U z < I} := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact hall r hr
  have hle_low : (R.image enc).card ≤ {z : Str | C0 U z < I}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub_low hlow.1
  have hlow2 : {z : Str | C0 U z < I}.ncard < 2 ^ I := hlow.2
  omega

end GreedyXorCovering

/-! ## Section 5: Pure-Integer Heavy-Fiber Double Counting and Bad-Fiber Cancellation -/

section HeavyFibers

/-- Pure-integer heavy-fiber double-counting lemma handling both `N ≤ n + (c₁ + 2) * L_N`
and `N > n + (c₁ + 2) * L_N` uniformly without real-valued floors. -/
theorem heavy_fiber_lower_bound (n N c₁ L_N U_cap : ℕ) (hLN : 1 ≤ L_N) (f : ℕ → ℕ)
    (hTotal : 2 ^ (N - c₁ * L_N) ≤ ∑ w ∈ Finset.range (2 ^ n), f w)
    (hCap : ∀ w < 2 ^ n, f w ≤ U_cap) :
    let L := 2 ^ (N - (n + (c₁ + 2) * L_N))
    let H := (Finset.range (2 ^ n)).filter (fun w => L ≤ f w)
    2 ^ (N - c₁ * L_N) ≤ 2 * H.card * U_cap ∧
    2 ^ N ≤ 2 ^ n * 2 ^ ((c₁ + 2) * L_N) * L := by
  intro L H
  have hL_pow : 2 ^ N ≤ 2 ^ n * 2 ^ ((c₁ + 2) * L_N) * L := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, hL_pow⟩
  have hsplit : ∑ w ∈ Finset.range (2 ^ n), f w =
      (∑ w ∈ H, f w) + (∑ w ∈ (Finset.range (2 ^ n)).filter (fun w => ¬(L ≤ f w)), f w) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ n)) (fun w => L ≤ f w) f).symm
  have hH_sum : ∑ w ∈ H, f w ≤ H.card * U_cap := by
    calc ∑ w ∈ H, f w
        ≤ ∑ _w ∈ H, U_cap := Finset.sum_le_sum fun w hw =>
          hCap w (Finset.mem_range.mp (Finset.mem_filter.mp hw).1)
      _ = H.card * U_cap := by simp
  have h2HU : 2 * H.card * U_cap = 2 * (H.card * U_cap) := by ring
  by_cases hreg : N ≤ n + (c₁ + 2) * L_N
  · have hL1 : L = 1 := by simp [L, Nat.sub_eq_zero_of_le hreg]
    have hlight_zero : ∑ w ∈ (Finset.range (2 ^ n)).filter (fun w => ¬(L ≤ f w)), f w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hlt : f w < L := Nat.lt_of_not_ge (Finset.mem_filter.mp hw).2
      omega
    omega
  · have hlight_le :
        ∑ w ∈ (Finset.range (2 ^ n)).filter (fun w => ¬(L ≤ f w)), f w ≤ 2 ^ n * L := by
      calc ∑ w ∈ (Finset.range (2 ^ n)).filter (fun w => ¬(L ≤ f w)), f w
          ≤ ∑ _w ∈ (Finset.range (2 ^ n)).filter (fun w => ¬(L ≤ f w)), L :=
            Finset.sum_le_sum fun w hw => le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hw).2)
        _ = ((Finset.range (2 ^ n)).filter (fun w => ¬(L ≤ f w))).card * L := by simp
        _ ≤ (Finset.range (2 ^ n)).card * L := Nat.mul_le_mul_right L (Finset.card_filter_le _ _)
        _ = 2 ^ n * L := by simp
    have h2nL : 2 * (2 ^ n * L) ≤ 2 ^ (N - c₁ * L_N) := by
      have heq : 2 * (2 ^ n * L) = 2 ^ (1 + n + (N - (n + (c₁ + 2) * L_N))) := by
        dsimp only [L]
        rw [pow_add, pow_add, pow_one]; ring
      rw [heq]
      have hdist : (c₁ + 2) * L_N = c₁ * L_N + 2 * L_N := by ring
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Pure-integer bad-fiber upper bound with exact multiplicative `P_I`-cancellation
(no `ℕ`-subtraction saturation). -/
theorem bad_fiber_upper_bound (n N c₀ c₁ L_N s d L B_card Bad_card : ℕ)
    (hBad : Bad_card * L ≤ B_card)
    (hL : 2 ^ N ≤ 2 ^ n * 2 ^ ((c₁ + 2) * L_N) * L)
    (hB : B_card * 2 ^ d ≤ 2 ^ (N + c₀ * L_N + s)) :
    Bad_card * 2 ^ d ≤ 2 ^ (n + (c₀ + c₁ + 2) * L_N + s) := by
  have h2N_pos : 0 < 2 ^ N := Nat.pos_of_ne_zero (by positivity)
  have hmul : 2 ^ N * (Bad_card * 2 ^ d) ≤ 2 ^ N * 2 ^ (n + (c₀ + c₁ + 2) * L_N + s) := by
    calc 2 ^ N * (Bad_card * 2 ^ d)
        ≤ (2 ^ n * 2 ^ ((c₁ + 2) * L_N) * L) * (Bad_card * 2 ^ d) := Nat.mul_le_mul_right _ hL
      _ = 2 ^ n * 2 ^ ((c₁ + 2) * L_N) * ((Bad_card * L) * 2 ^ d) := by ring
      _ ≤ 2 ^ n * 2 ^ ((c₁ + 2) * L_N) * (B_card * 2 ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBad)
      _ ≤ 2 ^ n * 2 ^ ((c₁ + 2) * L_N) * 2 ^ (N + c₀ * L_N + s) := Nat.mul_le_mul_left _ hB
      _ = 2 ^ N * 2 ^ (n + (c₀ + c₁ + 2) * L_N + s) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1; ring
  exact Nat.le_of_mul_le_mul_left hmul h2N_pos

end HeavyFibers

/-! ## Section 6: Bitmask Sub-Tuples, Profile-Tight Enumeration, Snapshot, and `P_I`-Cancellation -/

section BitmaskAndTuples

lemma primrec_log2 : Primrec Nat.log2 := by
  have h : ∀ n : ℕ, Nat.log2 n = if n = 0 then 0 else (natToStr (n - 1)).length := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        natToStr_length]
  have hf : Primrec fun n : ℕ => if n = 0 then 0 else (natToStr (n - 1)).length :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const 0)
      (Primrec.list_length.comp (primrec_natToStr.comp Primrec.pred))
  exact hf.of_eq fun n => (h n).symm

lemma primrec₂_list_mem : PrimrecRel (fun (x : ℕ) (l : List ℕ) => x ∈ l) :=
  (Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd)
    (Primrec.list_length.comp Primrec.snd)).of_eq fun p =>
      List.idxOf_lt_length_iff (a := p.1) (l := p.2)

lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have h : ∀ a, (f a).all (p a) = (f a).foldr (fun b acc => p a b && acc) true := by
    intro a; induction f a with
    | nil => rfl
    | cons b bs ih => simp [ih]
  have hfold : Primrec fun a => (f a).foldr (fun b acc => p a b && acc) true := by
    refine Primrec.list_foldr (f := f) (g := fun _ => true)
      (h := fun a (q : β × Bool) => p a q.1 && q.2) hf (Primrec.const true) ?_
    exact Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact hfold.of_eq fun a => (h a).symm

lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  have h : ∀ a, (f a).any (p a) = !((f a).all (fun b => !(p a b))) := by
    intro a; induction f a with
    | nil => rfl
    | cons b bs ih => simp [ih]
  exact (Primrec.not.comp (primrec_list_all hf (Primrec.not.comp hp).to₂)).of_eq fun a => (h a).symm

lemma primrec_list_sum : Primrec (fun l : List ℕ => l.sum) := by
  have h : ∀ l : List ℕ, l.sum = l.foldr (· + ·) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hfold : Primrec fun l : List ℕ => l.foldr (· + ·) 0 :=
    Primrec.list_foldr (f := id) (g := fun _ => 0)
      (h := fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + p.2)
      Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact hfold.of_eq fun l => (h l).symm

lemma primrec_list_filter_param {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have hpred : PrimrecPred fun z : α × β => p z.1 z.2 = true :=
    Primrec.eq.comp hp (Primrec.const true)
  have h1 : Primrec fun a =>
      (List.filter (fun z : α × β => decide (p z.1 z.2 = true))
        ((f a).map (fun b => (a, b)))).map Prod.snd :=
    Primrec.list_map ((Primrec.listFilter hpred).comp
      (Primrec.list_map hf (Primrec.fst.pair Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  refine h1.of_eq fun a => ?_
  have hgen : ∀ l : List β,
      (List.filter (fun z : α × β => decide (p z.1 z.2 = true))
        (l.map (fun b => (a, b)))).map Prod.snd = l.filter (p a) := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.filter_cons]
      cases hb : p a b
      · simp only [Bool.false_eq_true, decide_false, ↓reduceIte, ih]
      · simp only [decide_true, ↓reduceIte, List.map_cons, ih]
  exact hgen (f a)

/-- Bitmask encoding a subset `I : Finset (Fin r)` as a natural number `< 2^r`. -/
def maskOfFinset {r : ℕ} (I : Finset (Fin r)) : ℕ :=
  (List.finRange r).foldl (fun acc i => if i ∈ I then acc ||| 2 ^ i.1 else acc) 0

private lemma foldl_or_testBit {r : ℕ} (I : Finset (Fin r)) (l : List (Fin r)) (init j : ℕ) :
    (l.foldl (fun acc i => if i ∈ I then acc ||| 2 ^ i.1 else acc) init).testBit j =
      (init.testBit j || decide (∃ i ∈ l, i ∈ I ∧ i.1 = j)) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with hx
    · rw [ih, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hxj : x.1 = j
      · subst hxj; simp [hx]
      · simp [hxj, hx]
    · rw [ih]
      have : (∃ i, (i = x ∨ i ∈ xs) ∧ i ∈ I ∧ i.1 = j) ↔ ∃ i ∈ xs, i ∈ I ∧ i.1 = j := by
        constructor
        · rintro ⟨i, rfl | hi, hiI, hij⟩
          · exact absurd hiI hx
          · exact ⟨i, hi, hiI, hij⟩
        · rintro ⟨i, hi, hiI, hij⟩; exact ⟨i, Or.inr hi, hiI, hij⟩
      simp [this]

private lemma foldl_or_lt {r : ℕ} (I : Finset (Fin r)) (l : List (Fin r)) (init : ℕ)
    (hinit : init < 2 ^ r) :
    l.foldl (fun acc i => if i ∈ I then acc ||| 2 ^ i.1 else acc) init < 2 ^ r := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split_ifs
    · refine ih _ (Nat.or_lt_two_pow hinit ?_)
      exact Nat.pow_lt_pow_right (by omega) x.2
    · exact ih init hinit

lemma maskOfFinset_lt {r : ℕ} (I : Finset (Fin r)) : maskOfFinset I < 2 ^ r :=
  foldl_or_lt I (List.finRange r) 0 (Nat.pos_of_ne_zero (by positivity))

lemma maskOfFinset_testBit {r : ℕ} (I : Finset (Fin r)) (j : ℕ) :
    (maskOfFinset I).testBit j = decide (∃ h : j < r, (⟨j, h⟩ : Fin r) ∈ I) := by
  unfold maskOfFinset
  rw [foldl_or_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, _, hiI, rfl⟩; exact ⟨i.2, hiI⟩
  · rintro ⟨hj, hiI⟩; exact ⟨⟨j, hj⟩, List.mem_finRange _, hiI, rfl⟩

lemma maskOfFinset_testBit_fin {r : ℕ} (I : Finset (Fin r)) (i : Fin r) :
    (maskOfFinset I).testBit i.1 = decide (i ∈ I) := by
  rw [maskOfFinset_testBit]
  simp [i.2]

lemma maskOfFinset_pos_iff {r : ℕ} (I : Finset (Fin r)) :
    1 ≤ maskOfFinset I ↔ I.Nonempty := by
  constructor
  · intro hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : maskOfFinset I = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [maskOfFinset_testBit, hemp]
      simp
    omega
  · rintro ⟨i, hi⟩
    by_contra h0
    have hm0 : maskOfFinset I = 0 := by omega
    have htb := maskOfFinset_testBit_fin I i
    rw [hm0, Nat.zero_testBit] at htb
    simp [hi] at htb

lemma maskOfFinset_univ (r : ℕ) : maskOfFinset (Finset.univ : Finset (Fin r)) = 2 ^ r - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [maskOfFinset_testBit, Nat.testBit_two_pow_sub_one]
  simp

private lemma nat_add_eq_or_of_and_zero : ∀ (n a b : ℕ), a + b < n → a &&& b = 0 → a + b = a ||| b
  | 0, _, _, hlt, _ => by omega
  | n + 1, a, b, hlt, hand => by
    by_cases hab : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    · have hlt2 : a / 2 + b / 2 < n := by omega
      have hand2 : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]
        have := congrArg (fun x => x.testBit (j + 1)) hand
        simpa [Nat.testBit_and] using this
      have ih := nat_add_eq_or_of_and_zero n (a / 2) (b / 2) hlt2 hand2
      have h0 : (a % 2) &&& (b % 2) = 0 := by
        have := congrArg (fun x => x.testBit 0) hand
        simp only [Nat.testBit_zero] at this
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb] at this ⊢
      have hdiv_or : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two
      have hmod_or : (a ||| b) % 2 = a % 2 + b % 2 := by
        have h1 := Nat.testBit_or a b 0
        simp only [Nat.testBit_zero] at h1
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hc | hc <;>
          simp [ha, hb, hc] at h0 h1 ⊢
      have hmula := Nat.div_add_mod a 2
      have hmulb := Nat.div_add_mod b 2
      have hmulc := Nat.div_add_mod (a ||| b) 2
      rw [← hdiv_or] at ih
      omega

lemma maskOfFinset_compl {r : ℕ} (I : Finset (Fin r)) :
    maskOfFinset Iᶜ = (2 ^ r - 1) - maskOfFinset I := by
  have hdisj : maskOfFinset I &&& maskOfFinset Iᶜ = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, maskOfFinset_testBit, maskOfFinset_testBit, Nat.zero_testBit]
    by_cases hj : j < r
    · by_cases hi : (⟨j, hj⟩ : Fin r) ∈ I <;> simp [hj, hi]
    · simp [hj]
  have hor : maskOfFinset I ||| maskOfFinset Iᶜ = 2 ^ r - 1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, maskOfFinset_testBit, maskOfFinset_testBit, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < r
    · by_cases hi : (⟨j, hj⟩ : Fin r) ∈ I <;> simp [hj, hi]
    · simp [hj]
  have hadd : maskOfFinset I + maskOfFinset Iᶜ = 2 ^ r - 1 := by
    rw [nat_add_eq_or_of_and_zero _ _ _ (Nat.lt_succ_self _) hdisj, hor]
  omega

/-- Extract sub-tuple from a list `l : List Str` according to bitmask `mask`. -/
def subtupleList (l : List Str) (mask : ℕ) : Str :=
  encodeList (((List.range l.length).filter (fun i => mask.testBit i)).map (fun i => l.getD i []))

lemma subtupleList_ofFn {r : ℕ} (u : Fin r → Str) (I : Finset (Fin r)) :
    subtupleList (List.ofFn u) (maskOfFinset I) = subtuple u I := by
  unfold subtupleList subtuple
  congr 1
  have hsort : (I.sort (· ≤ ·)).map Fin.val =
      (List.range r).filter (fun i => (maskOfFinset I).testBit i) := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
    · exact (Finset.pairwise_sort I (· ≤ ·)).map _ fun _ _ h => h
    · exact (List.pairwise_lt_range.imp fun h => le_of_lt h).filter _
    · rw [List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map Fin.val_injective)
        (List.nodup_range.filter _)]
      intro j
      simp only [List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_range,
        maskOfFinset_testBit, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hiI, rfl⟩; exact ⟨i.2, i.2, hiI⟩
      · rintro ⟨hj, _, hiI⟩; exact ⟨⟨j, hj⟩, hiI, rfl⟩
  rw [List.length_ofFn, ← hsort, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [Function.comp, List.getD_eq_getElem?_getD, i.2]

lemma primrec₂_subtupleList : Primrec₂ subtupleList := by
  have hbit : Primrec₂ fun (mask i : ℕ) => mask.testBit i := by
    have h : ∀ p : ℕ × ℕ, p.1.testBit p.2 = ((p.1 / 2 ^ p.2) % 2 == 1) := by
      rintro ⟨m, i⟩
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h0 | h1
      · simp [h0]
      · simp [h1]
    exact (Primrec.beq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.fst (primrec₂_pow.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2))
      (Primrec.const 1)).of_eq fun p => (h p).symm
  have hfil : Primrec fun p : List Str × ℕ =>
      (List.range p.1.length).filter (fun i => p.2.testBit i) :=
    primrec_list_filter_param (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (hbit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hmap : Primrec fun p : List Str × ℕ =>
      ((List.range p.1.length).filter (fun i => p.2.testBit i)).map (fun i => p.1.getD i []) :=
    Primrec.list_map hfil ((Primrec.list_getD ([] : Str)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact primrec_encodeList.comp hmap

/-- Interleave two decoded sub-lists back into a length-`r` list using bitmask `mask`. -/
def interleaveByMask (r mask : ℕ) (xs ys : List Str) : List Str :=
  ((List.range r).foldl
    (fun (st : List Str × List Str × List Str) i =>
      if mask.testBit i then
        (st.1 ++ [st.2.1.headD []], st.2.1.tail, st.2.2)
      else
        (st.1 ++ [st.2.2.headD []], st.2.1, st.2.2.tail))
    ([], xs, ys)).1

private lemma interleaveByMask_aux (l : List ℕ) (mask : ℕ) (acc : List Str) (u : ℕ → Str) :
    ∀ (xs ys : List Str),
      xs = (l.filter (fun i => mask.testBit i)).map u →
      ys = (l.filter (fun i => !mask.testBit i)).map u →
      (l.foldl
        (fun (st : List Str × List Str × List Str) i =>
          if mask.testBit i then
            (st.1 ++ [st.2.1.headD []], st.2.1.tail, st.2.2)
          else
            (st.1 ++ [st.2.2.headD []], st.2.1, st.2.2.tail))
        (acc, xs, ys)).1 = acc ++ l.map u := by
  induction l generalizing acc with
  | nil => intro _ _ _ _; simp
  | cons a as ih =>
    intro xs ys hxs hys
    simp only [List.foldl_cons, List.map_cons]
    cases hb : mask.testBit a with
    | true =>
      simp only [List.filter_cons, hb, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hxs hys
      simp only [↓reduceIte]
      rw [hxs]
      simp only [List.map_cons, List.headD_cons, List.tail_cons]
      rw [ih (acc ++ [u a]) _ _ rfl hys]
      simp [List.append_assoc]
    | false =>
      simp only [List.filter_cons, hb, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hxs hys
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hys]
      simp only [List.map_cons, List.headD_cons, List.tail_cons]
      rw [ih (acc ++ [u a]) _ _ hxs rfl]
      simp [List.append_assoc]

lemma interleaveByMask_ofFn {r : ℕ} (u : Fin r → Str) (I : Finset (Fin r)) :
    let l := List.ofFn u
    let mask := maskOfFinset I
    let xs := ((List.range r).filter (fun i => mask.testBit i)).map (fun i => l.getD i [])
    let ys := ((List.range r).filter (fun i => !mask.testBit i)).map (fun i => l.getD i [])
    interleaveByMask r mask xs ys = l := by
  intro l mask xs ys
  unfold interleaveByMask
  rw [interleaveByMask_aux (List.range r) mask [] (fun i => l.getD i []) xs ys rfl rfl]
  simp only [List.nil_append]
  apply List.ext_getElem
  · simp [l]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [l, List.getD_eq_getElem?_getD, h1]

lemma primrec_interleaveByMask (r mask : ℕ) :
    Primrec₂ (interleaveByMask r mask) := by
  unfold interleaveByMask
  have hbit : Primrec (fun i : ℕ => mask.testBit i) := by
    have h : ∀ i : ℕ, mask.testBit i = ((mask / 2 ^ i) % 2 == 1) := by
      intro i
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (mask / 2 ^ i) with h0 | h1
      · simp [h0]
      · simp [h1]
    exact (Primrec.beq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (Primrec.const mask) (primrec₂_pow.comp (Primrec.const 2) Primrec.id))
        (Primrec.const 2))
      (Primrec.const 1)).of_eq fun i => (h i).symm
  have hheadD : Primrec (fun l : List Str => l.headD []) := by
    have h1 := Primrec.option_casesOn Primrec.list_head? (Primrec.const ([] : Str)) Primrec.snd.to₂
    exact h1.of_eq fun l => by cases l <;> rfl
  refine Primrec.fst.comp (Primrec.list_foldl (f := fun _ : List Str × List Str => List.range r)
    (g := fun p : List Str × List Str => (([] : List Str), p.1, p.2))
    (h := fun (_ : List Str × List Str) (q : (List Str × List Str × List Str) × ℕ) =>
      if mask.testBit q.2 then
        (q.1.1 ++ [q.1.2.1.headD []], q.1.2.1.tail, q.1.2.2)
      else
        (q.1.1 ++ [q.1.2.2.headD []], q.1.2.1, q.1.2.2.tail))
    (Primrec.const (List.range r))
    ((Primrec.const []).pair (Primrec.fst.pair Primrec.snd)) ?_)
  have hacc : Primrec fun z : (List Str × List Str) × (List Str × List Str × List Str) × ℕ => z.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hxs : Primrec fun z : (List Str × List Str) × (List Str × List Str × List Str) × ℕ => z.2.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hys : Primrec fun z : (List Str × List Str) × (List Str × List Str × List Str) × ℕ => z.2.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hi : Primrec fun z : (List Str × List Str) × (List Str × List Str × List Str) × ℕ => z.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hstep := Primrec.cond (hbit.comp hi)
    ((Primrec.list_concat.comp hacc (hheadD.comp hxs)).pair ((Primrec.list_tail.comp hxs).pair hys))
    ((Primrec.list_concat.comp hacc (hheadD.comp hys)).pair (hxs.pair (Primrec.list_tail.comp hys)))
  have hstep' : Primrec fun z : (List Str × List Str) × (List Str × List Str × List Str) × ℕ =>
      if mask.testBit z.2.2 then
        (z.2.1.1 ++ [z.2.1.2.1.headD []], z.2.1.2.1.tail, z.2.1.2.2)
      else
        (z.2.1.1 ++ [z.2.1.2.2.headD []], z.2.1.2.1, z.2.1.2.2.tail) :=
    hstep.of_eq fun z => by cases mask.testBit z.2.2 <;> simp
  exact hstep'.to₂

/-- Uniform sub-tuple projection bound: for fixed arity `r`, `C0(u_I) ≤ C0(u) + c_proj`. -/
lemma C0_subtuple_le (U : UniversalDecompressor) (r : ℕ) :
    ∃ c_proj : ℕ, ∀ (u : Fin r → Str) (I : Finset (Fin r)),
      C0 U (subtuple u I) ≤ C0 U (encodeTuple u) + c_proj := by
  have hmask : ∀ mask : ℕ, ∃ c : ℕ, ∀ (u : Fin r → Str),
      C0 U (subtupleList (List.ofFn u) mask) ≤ C0 U (encodeTuple u) + c := by
    intro mask
    let f : Str →. Str := fun s => (decodeList r s : Part (List Str)).map (fun l => subtupleList l mask)
    have hf : Partrec f :=
      ((primrec_decodeList r).to_comp.ofOption).map
        (primrec₂_subtupleList.to_comp.comp Computable.snd (Computable.const mask))
    obtain ⟨c, hc⟩ := C_comp_le U f hf
    refine ⟨c, fun u => ?_⟩
    have hmem : subtupleList (List.ofFn u) mask ∈ f (encodeTuple u) := by
      have hd : decodeList r (encodeTuple u) = some (List.ofFn u) := by
        simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
      simp [f, hd]
    exact hc (encodeTuple u) [] (subtupleList (List.ofFn u) mask) hmem
  -- Take a uniform bound over all mask < 2^r
  have hfin : ∀ s : Finset ℕ, ∃ c : ℕ, ∀ mask ∈ s, ∀ (u : Fin r → Str),
      C0 U (subtupleList (List.ofFn u) mask) ≤ C0 U (encodeTuple u) + c := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a s' _ ih =>
      obtain ⟨c1, hc1⟩ := hmask a
      obtain ⟨c2, hc2⟩ := ih
      refine ⟨max c1 c2, fun mask hm u => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact le_trans (hc1 u) (by omega)
      · exact le_trans (hc2 mask hm' u) (by omega)
  obtain ⟨c_proj, hc⟩ := hfin (Finset.range (2 ^ r))
  refine ⟨c_proj, fun u I => ?_⟩
  rw [← subtupleList_ofFn u I]
  exact hc (maskOfFinset I) (Finset.mem_range.mpr (maskOfFinset_lt I)) u

/-- Uniform tuple-partition equivalence: for fixed `r`, `|C0(u) - C0(u_I, u_{Iᶜ})| ≤ c_perm`. -/
lemma C0_tuple_perm (U : UniversalDecompressor) (r : ℕ) :
    ∃ c_perm : ℕ, ∀ (u : Fin r → Str) (I : Finset (Fin r)),
      C0 U (encodeTuple u) ≤ C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) + c_perm ∧
      C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) ≤ C0 U (encodeTuple u) + c_perm := by
  have hmask : ∀ mask : ℕ, ∃ c : ℕ, ∀ (u : Fin r → Str) (I : Finset (Fin r)),
      maskOfFinset I = mask →
      C0 U (encodeTuple u) ≤ C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) + c ∧
      C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) ≤ C0 U (encodeTuple u) + c := by
    intro mask
    let len1 := ((List.range r).filter (fun i => mask.testBit i)).length
    let len2 := ((List.range r).filter (fun i => !mask.testBit i)).length
    let f1 : Str →. Str := fun s =>
      (unpairStr s : Part (Str × Str)).bind fun p =>
        (decodeList len1 p.1 : Part (List Str)).bind fun xs =>
          (decodeList len2 p.2 : Part (List Str)).map fun ys =>
            encodeList (interleaveByMask r mask xs ys)
    have hf1 : Partrec f1 := by
      refine (primrec_unpairStr.to_comp.ofOption).bind ?_
      refine (((primrec_decodeList len1).comp Primrec.fst).comp Primrec.snd).to_comp.ofOption.bind ?_
      refine (((primrec_decodeList len2).comp Primrec.snd).comp
        (Primrec.snd.comp Primrec.fst)).to_comp.ofOption.map ?_
      exact (primrec_encodeList.comp ((primrec_interleaveByMask r mask).comp
        (Primrec.snd.comp Primrec.fst) Primrec.snd)).to_comp
    obtain ⟨c1, hc1⟩ := C_comp_le U f1 hf1
    let cmask := (2 ^ r - 1) - mask
    let f2 : Str →. Str := fun s =>
      (decodeList r s : Part (List Str)).map fun l =>
        pairStr (subtupleList l mask) (subtupleList l cmask)
    have hf2 : Partrec f2 :=
      ((primrec_decodeList r).to_comp.ofOption).map
        (primrec₂_pairStr.to_comp.comp
          (primrec₂_subtupleList.to_comp.comp Computable.snd (Computable.const mask))
          (primrec₂_subtupleList.to_comp.comp Computable.snd (Computable.const cmask)))
    obtain ⟨c2, hc2⟩ := C_comp_le U f2 hf2
    refine ⟨max c1 c2, fun u I hmaskEq => ?_⟩
    have hcmaskEq : maskOfFinset Iᶜ = cmask := by rw [maskOfFinset_compl, hmaskEq]
    have h1 : C0 U (encodeTuple u) ≤ C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) + c1 := by
      have hmem : encodeTuple u ∈ f1 (pairStr (subtuple u I) (subtuple u Iᶜ)) := by
        let l := List.ofFn u
        let xs := ((List.range r).filter (fun i => mask.testBit i)).map (fun i => l.getD i [])
        let ys := ((List.range r).filter (fun i => !mask.testBit i)).map (fun i => l.getD i [])
        have hsubI : subtuple u I = encodeList xs := by
          rw [← subtupleList_ofFn u I, hmaskEq]
          simp only [subtupleList, List.length_ofFn, xs, l]
        have hsubIc : subtuple u Iᶜ = encodeList ys := by
          rw [← subtupleList_ofFn u Iᶜ, hcmaskEq]
          unfold subtupleList
          congr 2
          rw [List.length_ofFn]
          apply List.filter_congr
          intro i hi
          have hi' : i < r := List.mem_range.mp hi
          have ht1 := maskOfFinset_testBit I i
          have ht2 := maskOfFinset_testBit Iᶜ i
          rw [hmaskEq] at ht1
          rw [hcmaskEq] at ht2
          rw [ht1, ht2]
          by_cases hmemI : (⟨i, hi'⟩ : Fin r) ∈ I <;> simp [hi', hmemI]
        have hdec1 : decodeList len1 (subtuple u I) = some xs := by
          rw [hsubI]
          have hlen : xs.length = len1 := by simp [xs, len1]
          simpa [hlen] using decodeList_encodeList xs
        have hdec2 : decodeList len2 (subtuple u Iᶜ) = some ys := by
          rw [hsubIc]
          have hlen : ys.length = len2 := by simp [ys, len2]
          simpa [hlen] using decodeList_encodeList ys
        have hint : interleaveByMask r mask xs ys = l := by
          subst hmaskEq; exact interleaveByMask_ofFn u I
        simp only [f1, unpairStr_pairStr, Part.coe_some, Part.bind_some, hdec1, hdec2,
          Part.mem_map_iff, Part.mem_some_iff]
        exact ⟨ys, rfl, by rw [hint]; rfl⟩
      exact hc1 _ [] _ hmem
    have h2 : C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) ≤ C0 U (encodeTuple u) + c2 := by
      have hmem : pairStr (subtuple u I) (subtuple u Iᶜ) ∈ f2 (encodeTuple u) := by
        have hd : decodeList r (encodeTuple u) = some (List.ofFn u) := by
          simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
        simp only [f2, hd, Part.coe_some, Part.mem_map_iff, Part.mem_some_iff]
        refine ⟨List.ofFn u, rfl, ?_⟩
        rw [← subtupleList_ofFn u I, ← subtupleList_ofFn u Iᶜ, hmaskEq, hcmaskEq]
      exact hc2 _ [] _ hmem
    exact ⟨le_trans h1 (by omega), le_trans h2 (by omega)⟩
  have hfin : ∀ s : Finset ℕ, ∃ c : ℕ, ∀ mask ∈ s, ∀ (u : Fin r → Str) (I : Finset (Fin r)),
      maskOfFinset I = mask →
      C0 U (encodeTuple u) ≤ C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) + c ∧
      C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) ≤ C0 U (encodeTuple u) + c := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a s' _ ih =>
      obtain ⟨c1, hc1⟩ := hmask a
      obtain ⟨c2, hc2⟩ := ih
      refine ⟨max c1 c2, fun mask hm u I heq => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · have ⟨ha, hb⟩ := hc1 u I heq; exact ⟨le_trans ha (by omega), le_trans hb (by omega)⟩
      · have ⟨ha, hb⟩ := hc2 mask hm' u I heq; exact ⟨le_trans ha (by omega), le_trans hb (by omega)⟩
  obtain ⟨c_perm, hc⟩ := hfin (Finset.range (2 ^ r))
  exact ⟨c_perm, fun u I => hc (maskOfFinset I) (Finset.mem_range.mpr (maskOfFinset_lt I)) u I rfl⟩

/-- Uniform Kolmogorov-Levin conditional bound on all complementary sub-tuples of an `r`-tuple. -/
lemma cond_subtuple_upper_bound (U : UniversalDecompressor) (r : ℕ) :
    ∃ c₀ c_proj : ℕ, c_proj ≤ c₀ ∧
      (∀ (u : Fin r → Str) (I : Finset (Fin r)), C0 U (subtuple u I) ≤ C0 U (encodeTuple u) + c_proj) ∧
      (∀ (u : Fin r → Str) (I : Finset (Fin r)),
        C U (subtuple u Iᶜ) (subtuple u I) + C0 U (subtuple u I) ≤
          C0 U (encodeTuple u) + c₀ * Nat.log2 (C0 U (encodeTuple u) + 2)) := by
  obtain ⟨c_KL, hKL⟩ := kolmogorov_levin_complexity_scale U
  obtain ⟨c_proj, hproj⟩ := C0_subtuple_le U r
  obtain ⟨c_perm, hperm⟩ := C0_tuple_perm U r
  let c₀ := c_proj + c_perm + c_KL * (Nat.log2 (c_perm + 2) + 2)
  refine ⟨c₀, c_proj, by omega, hproj, fun u I => ?_⟩
  have h1 := hKL (subtuple u I) (subtuple u Iᶜ)
  have h2 := (hperm u I).2
  have hlog : Nat.log2 (C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) + 2) ≤
      Nat.log2 (C0 U (encodeTuple u) + 2) + Nat.log2 (c_perm + 2) + 1 := by
    have hle : C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) + 2 ≤
        C0 U (encodeTuple u) + c_perm + 2 := by omega
    exact le_trans (log2_mono hle) (log2_add_const_le (C0 U (encodeTuple u)) c_perm)
  have hpos := log2_pos_of_add_two (C0 U (encodeTuple u))
  have hmul : c_KL * Nat.log2 (C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) + 2) ≤
      c_KL * (Nat.log2 (c_perm + 2) + 2) * Nat.log2 (C0 U (encodeTuple u) + 2) := by
    have hstep1 : Nat.log2 (C0 U (encodeTuple u) + 2) + Nat.log2 (c_perm + 2) + 1 ≤
        (Nat.log2 (c_perm + 2) + 2) * Nat.log2 (C0 U (encodeTuple u) + 2) := by
      have : Nat.log2 (c_perm + 2) + 1 ≤ (Nat.log2 (c_perm + 2) + 1) * Nat.log2 (C0 U (encodeTuple u) + 2) :=
        Nat.le_mul_of_pos_right _ hpos
      nlinarith
    calc c_KL * Nat.log2 (C0 U (pairStr (subtuple u I) (subtuple u Iᶜ)) + 2)
        ≤ c_KL * (Nat.log2 (C0 U (encodeTuple u) + 2) + Nat.log2 (c_perm + 2) + 1) :=
          Nat.mul_le_mul_left _ hlog
      _ ≤ c_KL * ((Nat.log2 (c_perm + 2) + 2) * Nat.log2 (C0 U (encodeTuple u) + 2)) :=
          Nat.mul_le_mul_left _ hstep1
      _ = c_KL * (Nat.log2 (c_perm + 2) + 2) * Nat.log2 (C0 U (encodeTuple u) + 2) := by ring
  have hcp : c_perm ≤ (c_proj + c_perm) * Nat.log2 (C0 U (encodeTuple u) + 2) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right (c_proj + c_perm) hpos)
  have hdist : (c_proj + c_perm) * Nat.log2 (C0 U (encodeTuple u) + 2) +
      c_KL * (Nat.log2 (c_perm + 2) + 2) * Nat.log2 (C0 U (encodeTuple u) + 2) =
      c₀ * Nat.log2 (C0 U (encodeTuple u) + 2) := by
    dsimp only [c₀]; ring
  linarith

end BitmaskAndTuples

section ProfileTightAndSnapshot

/-- Split a binary string `s` into consecutive blocks whose lengths are given by `ns`. -/
def splitFixed (ns : List ℕ) (s : Str) : List Str :=
  (ns.foldl (fun (st : List Str × Str) n => (st.1 ++ [st.2.take n], st.2.drop n)) ([], s)).1

private lemma splitFixed_foldl_aux (ns : List ℕ) (acc : List Str) (s : Str) :
    (ns.foldl (fun (st : List Str × Str) n => (st.1 ++ [st.2.take n], st.2.drop n)) (acc, s)).1 =
      acc ++ splitFixed ns s := by
  induction ns generalizing acc s with
  | nil => simp [splitFixed]
  | cons n ns ih =>
    unfold splitFixed
    simp only [List.foldl_cons, List.nil_append]
    rw [ih (acc ++ [s.take n]) (s.drop n), ih [s.take n] (s.drop n)]
    simp [List.append_assoc]

lemma splitFixed_nil (s : Str) : splitFixed [] s = [] := rfl

lemma splitFixed_cons (n : ℕ) (ns : List ℕ) (s : Str) :
    splitFixed (n :: ns) s = s.take n :: splitFixed ns (s.drop n) := by
  unfold splitFixed
  simp only [List.foldl_cons, List.nil_append]
  rw [splitFixed_foldl_aux]
  rfl

lemma splitFixed_length (ns : List ℕ) (s : Str) : (splitFixed ns s).length = ns.length := by
  induction ns generalizing s with
  | nil => rfl
  | cons n ns ih => simp [splitFixed_cons, ih]

lemma splitFixed_flatten {ns : List ℕ} {s : Str} (hs : s.length = ns.sum) :
    (splitFixed ns s).flatten = s := by
  induction ns generalizing s with
  | nil =>
    simp only [List.sum_nil] at hs
    simp [splitFixed_nil, List.eq_nil_of_length_eq_zero hs]
  | cons n ns ih =>
    simp only [List.sum_cons] at hs
    rw [splitFixed_cons, List.flatten_cons]
    have hdrop : (s.drop n).length = ns.sum := by simp [hs]
    rw [ih hdrop, List.take_append_drop]

lemma splitFixed_elem_length {ns : List ℕ} {s : Str} (hs : ns.sum ≤ s.length) :
    ∀ i < ns.length, ((splitFixed ns s).getD i []).length = ns.getD i 0 := by
  induction ns generalizing s with
  | nil => intro i hi; simp at hi
  | cons n ns ih =>
    intro i hi
    simp only [List.sum_cons] at hs
    rw [splitFixed_cons]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, List.length_take]
      omega
    | succ i' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.getD_cons_succ]
      have hdrop : ns.sum ≤ (s.drop n).length := by simp; omega
      exact ih hdrop i' hi

lemma splitFixed_of_flatten {ns : List ℕ} {xs : List Str}
    (hlen : xs.length = ns.length) (helem : ∀ i < ns.length, (xs.getD i []).length = ns.getD i 0) :
    splitFixed ns xs.flatten = xs := by
  induction ns generalizing xs with
  | nil =>
    simp only [List.length_nil] at hlen
    simp [splitFixed_nil, List.eq_nil_of_length_eq_zero hlen]
  | cons n ns ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hx : x.length = n := by simpa using helem 0 (by simp)
      rw [List.flatten_cons, splitFixed_cons, ← hx, List.take_left, List.drop_left]
      congr 1
      refine ih hlen fun i hi => ?_
      simpa using helem (i + 1) (by simp [hi])

lemma zipWith_xor_flatten {xs ys : List Str} (hlen : xs.length = ys.length)
    (helem : ∀ i < xs.length, (xs.getD i []).length = (ys.getD i []).length) :
    (List.zipWith xorStr xs ys).flatten = xorStr xs.flatten ys.flatten := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hxy : x.length = y.length := by simpa using helem 0 (by simp)
      simp only [List.zipWith_cons_cons, List.flatten_cons]
      rw [ih hlen (fun i hi => by simpa using helem (i + 1) (by simp [hi]))]
      unfold xorStr
      have hzip : ∀ a b c d : Str, a.length = b.length →
          List.zipWith xor a b ++ List.zipWith xor c d = List.zipWith xor (a ++ c) (b ++ d) := by
        intro a b c d hab
        induction a generalizing b with
        | nil =>
          cases b with
          | nil => rfl
          | cons _ _ => simp at hab
        | cons u us ihu =>
          cases b with
          | nil => simp at hab
          | cons v vs =>
            simp only [List.length_cons, Nat.succ.injEq] at hab
            simp [ihu vs hab]
      exact hzip x y xs.flatten ys.flatten hxy

lemma primrec₂_splitFixed : Primrec₂ splitFixed := by
  unfold splitFixed
  refine Primrec.fst.comp (Primrec.list_foldl (f := Prod.fst)
    (g := fun p : List ℕ × Str => (([] : List Str), p.2))
    (h := fun (_ : List ℕ × Str) (q : (List Str × Str) × ℕ) =>
      (q.1.1 ++ [q.1.2.take q.2], q.1.2.drop q.2))
    Primrec.fst ((Primrec.const []).pair Primrec.snd) ?_)
  exact (Primrec.list_concat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.list_take.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).pair
    (Primrec.list_drop.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))

/-- XOR-shift the first `m` coordinates of an `(m+k)`-tuple `u` using the `m` fixed-length blocks
of `r_shift` (determined by `ns : Fin m → ℕ`). -/
def shiftPrefix {m k : ℕ} (ns : Fin m → ℕ) (u : Fin (m + k) → Str) (r_shift : Str) :
    Fin (m + k) → Str := fun i =>
  if i.1 < m then
    xorStr (u i) ((splitFixed (List.ofFn ns) r_shift).getD i.1 [])
  else
    u i

lemma shiftPrefix_involutive {m k : ℕ} (ns : Fin m → ℕ) (u : Fin (m + k) → Str) (r_shift : Str)
    (hu : ∀ i : Fin m, (u ⟨i.1, by omega⟩).length = ns i)
    (hr : r_shift.length = (List.ofFn ns).sum) :
    shiftPrefix ns (shiftPrefix ns u r_shift) r_shift = u := by
  funext i
  unfold shiftPrefix
  split_ifs with h
  · have hlen_r : ((splitFixed (List.ofFn ns) r_shift).getD i.1 []).length = ns ⟨i.1, h⟩ := by
      have h1 := splitFixed_elem_length (ns := List.ofFn ns) (s := r_shift) (le_of_eq hr.symm)
        i.1 (by simp [h])
      simpa [List.getD_eq_getElem?_getD, h] using h1
    have hlen_u : (u i).length = ns ⟨i.1, h⟩ := hu ⟨i.1, h⟩
    exact xorStr_cancel_right (by omega)
  · rfl

lemma shiftPrefix_len {m k : ℕ} (ns : Fin m → ℕ) (u : Fin (m + k) → Str) (r_shift : Str)
    (hu : ∀ i : Fin m, (u ⟨i.1, by omega⟩).length = ns i)
    (hr : r_shift.length = (List.ofFn ns).sum) (i : Fin m) :
    (shiftPrefix ns u r_shift ⟨i.1, by omega⟩).length = ns i := by
  unfold shiftPrefix
  simp only [i.2, ↓reduceIte, xorStr_length]
  have hlen_r : ((splitFixed (List.ofFn ns) r_shift).getD i.1 []).length = ns i := by
    have h1 := splitFixed_elem_length (ns := List.ofFn ns) (s := r_shift) (le_of_eq hr.symm)
      i.1 (by simp [i.2])
    simpa [List.getD_eq_getElem?_getD, i.2] using h1
  rw [hu i, hlen_r, min_self]

lemma shiftPrefix_flatten {m k : ℕ} (ns : Fin m → ℕ) (u : Fin (m + k) → Str) (r_shift : Str)
    (hu : ∀ i : Fin m, (u ⟨i.1, by omega⟩).length = ns i)
    (hr : r_shift.length = (List.ofFn ns).sum) :
    (((List.ofFn (shiftPrefix ns u r_shift)).take m).flatten) =
      xorStr (((List.ofFn u).take m).flatten) r_shift := by
  have htake : (List.ofFn (shiftPrefix ns u r_shift)).take m =
      List.zipWith xorStr ((List.ofFn u).take m) (splitFixed (List.ofFn ns) r_shift) := by
    apply List.ext_getElem
    · simp [splitFixed_length]
    · intro i h1 h2
      have him : i < m := by simp at h1; omega
      simp only [List.getElem_take, List.getElem_ofFn, List.getElem_zipWith, shiftPrefix, him,
        ↓reduceIte]
      have hlt : i < (splitFixed (List.ofFn ns) r_shift).length := by simp [splitFixed_length, him]
      simp [List.getD_eq_getElem?_getD, hlt]
  rw [htake]
  have hlen : ((List.ofFn u).take m).length = (splitFixed (List.ofFn ns) r_shift).length := by
    simp [splitFixed_length]
  have helem : ∀ i < ((List.ofFn u).take m).length,
      (((List.ofFn u).take m).getD i []).length =
        ((splitFixed (List.ofFn ns) r_shift).getD i []).length := by
    intro i hi
    have him : i < m := by simp at hi; omega
    have h1 : (((List.ofFn u).take m).getD i []).length = ns ⟨i, him⟩ := by
      have hi1 : i < ((List.ofFn u).take m).length := by simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
        List.getElem_take, List.getElem_ofFn]
      exact hu ⟨i, him⟩
    have h2 : ((splitFixed (List.ofFn ns) r_shift).getD i []).length = ns ⟨i, him⟩ := by
      have := splitFixed_elem_length (ns := List.ofFn ns) (s := r_shift) (le_of_eq hr.symm)
        i (by simp [him])
      simpa [List.getD_eq_getElem?_getD, him] using this
    omega
  rw [zipWith_xor_flatten hlen helem, splitFixed_flatten hr]

/-- Uniform complexity bound for shifting the first `m` coordinates by a low-complexity shift `r_shift`. -/
lemma C0_shiftPrefix_subtuple_le (U : UniversalDecompressor) (m k : ℕ) :
    ∃ c_oplus : ℕ, ∀ (ns : Fin m → ℕ) (u : Fin (m + k) → Str) (r_shift : Str)
      (I : Finset (Fin (m + k))),
      C0 U (subtuple (shiftPrefix ns u r_shift) I) ≤
        C0 U (subtuple u I) + C0 U r_shift + 2 * Nat.log2 (C0 U r_shift + 2) +
          m * (2 * Nat.log2 ((List.ofFn ns).sum + 2) + 1) + c_oplus := by
  let r := m + k
  have hmask : ∀ mask : ℕ, ∃ c : ℕ, ∀ (ns : Fin m → ℕ) (u : Fin r → Str) (r_shift : Str)
      (I : Finset (Fin r)), maskOfFinset I = mask →
      C0 U (subtuple (shiftPrefix ns u r_shift) I) ≤
        C0 U (subtuple u I) + C0 U r_shift + 2 * Nat.log2 (C0 U r_shift + 2) +
          m * (2 * Nat.log2 ((List.ofFn ns).sum + 2) + 1) + c := by
    intro mask
    let idxs := (List.range r).filter (fun i => mask.testBit i)
    let lenI := idxs.length
    -- Machine: decNatList m -> ns; decStr -> q_r, q_uI; run U on q_r and q_uI;
    -- decode uI of length lenI; XOR coordinates whose original index < m with corresponding chunk of r_shift
    let shiftSub (ns : List ℕ) (r_sh : Str) (lI : List Str) : Str :=
      let chunks := splitFixed ns r_sh
      encodeList ((List.range lenI).map fun j =>
        let orig := idxs.getD j 0
        if orig < m then xorStr (lI.getD j []) (chunks.getD orig []) else lI.getD j [])
    have hPrimShift : Primrec fun a : (List ℕ × Str) × List Str => shiftSub a.1.1 a.1.2 a.2 := by
      have hchunks : Primrec fun a : (List ℕ × Str) × List Str => splitFixed a.1.1 a.1.2 :=
        primrec₂_splitFixed.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
      have horig : Primrec fun j : ℕ => idxs.getD j 0 :=
        (Primrec.list_getD 0).comp (Primrec.const idxs) Primrec.id
      have hmap : Primrec fun a : (List ℕ × Str) × List Str =>
          (List.range lenI).map fun j =>
            if idxs.getD j 0 < m then
              xorStr (a.2.getD j []) ((splitFixed a.1.1 a.1.2).getD (idxs.getD j 0) [])
            else a.2.getD j [] := by
        refine Primrec.list_map (Primrec.const (List.range lenI)) ?_
        have hlt : PrimrecPred fun z : ((List ℕ × Str) × List Str) × ℕ => idxs.getD z.2 0 < m :=
          Primrec.nat_lt.comp (horig.comp Primrec.snd) (Primrec.const m)
        have hgetL : Primrec fun z : ((List ℕ × Str) × List Str) × ℕ => z.1.2.getD z.2 [] :=
          (Primrec.list_getD ([] : Str)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
        have hgetC : Primrec fun z : ((List ℕ × Str) × List Str) × ℕ =>
            (splitFixed z.1.1.1 z.1.1.2).getD (idxs.getD z.2 0) [] :=
          (Primrec.list_getD ([] : Str)).comp (hchunks.comp Primrec.fst) (horig.comp Primrec.snd)
        exact Primrec.ite hlt (primrec₂_xorStr.comp hgetL hgetC) hgetL
      exact primrec_encodeList.comp hmap
    let parseProg (p : Str) : Option (List ℕ × Str × Str) :=
      (decNatList m p).bind fun a =>
        (decStr a.2).map fun b => (a.1, b.1, b.2)
    have hparse : Primrec parseProg := by
      refine Primrec.option_bind (primrec_decNatList m) ?_
      refine Primrec.option_map (primrec_decStr.comp (Primrec.snd.comp Primrec.snd)) ?_
      exact (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd
    let evalPair (t : List ℕ × Str × Str) : Part (List ℕ × Str × Str) :=
      (U.eval t.2.1 []).bind fun r_sh =>
        (U.eval t.2.2 []).map fun sI => (t.1, r_sh, sI)
    have hevalPair : Partrec evalPair := by
      refine (U.partrec.comp (Computable.fst.comp Computable.snd) (Computable.const [])).bind ?_
      exact (U.partrec.comp
        (Computable.snd.comp (Computable.snd.comp Computable.fst)) (Computable.const [])).map
        ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          ((Computable.snd.comp Computable.fst).pair Computable.snd))
    let finishShift (t : List ℕ × Str × Str) : Option Str :=
      (decodeList lenI t.2.2).map fun lI => shiftSub t.1 t.2.1 lI
    have hfinish : Primrec finishShift := by
      refine Primrec.option_map ((primrec_decodeList lenI).comp (Primrec.snd.comp Primrec.snd)) ?_
      exact hPrimShift.comp
        (((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          Primrec.snd)
    let V : Str → Str →. Str := fun p _ =>
      ((parseProg p : Part (List ℕ × Str × Str)).bind evalPair).bind fun t =>
        (finishShift t : Part Str)
    have hV : Partrec₂ V := by
      have h1 : Partrec fun p : Str => (parseProg p : Part (List ℕ × Str × Str)).bind evalPair :=
        (hparse.to_comp.ofOption).bind (hevalPair.comp Computable.snd)
      have h2 : Partrec fun p : Str =>
          ((parseProg p : Part (List ℕ × Str × Str)).bind evalPair).bind fun t =>
            (finishShift t : Part Str) :=
        h1.bind (hfinish.to_comp.ofOption.comp Computable.snd)
      exact (h2.comp Computable.fst).to₂
    obtain ⟨c, hc⟩ := C_le_of_partrec U V hV
    refine ⟨c + 1, fun ns u r_shift I hmaskEq => ?_⟩
    obtain ⟨qr, hqr_len, hqr⟩ := exists_min_program U r_shift []
    obtain ⟨qu, hqu_len, hqu⟩ := exists_min_program U (subtuple u I) []
    let prog := encNatList (List.ofFn ns) ++ encStr qr ++ qu
    have hsub_eq : shiftSub (List.ofFn ns) r_shift
        (idxs.map (fun i => (List.ofFn u).getD i [])) =
        subtuple (shiftPrefix ns u r_shift) I := by
      rw [← subtupleList_ofFn (shiftPrefix ns u r_shift) I, hmaskEq]
      unfold shiftSub subtupleList
      apply congrArg encodeList
      rw [List.length_ofFn]
      apply List.ext_getElem
      · simp [idxs, lenI, r]
      · intro j hj1 hj2
        simp only [List.length_map, List.length_range] at hj1
        have hj_idx : j < idxs.length := hj1
        have horig_mem : idxs[j] ∈ idxs := List.getElem_mem hj_idx
        have horig_lt : idxs[j] < m + k := List.mem_range.mp (List.mem_filter.mp horig_mem).1
        have hlen_u : idxs[j] < (List.ofFn u).length := by simpa [r] using horig_lt
        have hlen_sh : idxs[j] < (List.ofFn (shiftPrefix ns u r_shift)).length := by simpa using horig_lt
        have hidx_eq : (List.filter (fun i => mask.testBit i) (List.range (m + k)))[j]'(by simpa [idxs, r] using hj_idx) =
            idxs[j] := rfl
        simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj_idx, Option.getD_some,
          List.getElem?_map, hidx_eq, List.getElem?_eq_getElem hlen_u, List.getElem?_eq_getElem hlen_sh,
          List.getElem_ofFn, Option.map_some]
        unfold shiftPrefix
        by_cases hm : idxs[j] < m
        · simp [hm, List.getD_eq_getElem?_getD]
        · simp [hm]
    have hmem : subtuple (shiftPrefix ns u r_shift) I ∈ V prog [] := by
      have hlen_ns : (List.ofFn ns).length = m := List.length_ofFn
      have hdec_ns : decNatList m prog = some (List.ofFn ns, encStr qr ++ qu) := by
        simpa [prog, hlen_ns, List.append_assoc] using
          decNatList_encNatList (List.ofFn ns) (encStr qr ++ qu)
      have hsubI_eq : subtuple u I = encodeList (idxs.map (fun i => (List.ofFn u).getD i [])) := by
        rw [← subtupleList_ofFn u I, hmaskEq]; simp [subtupleList, idxs, r]
      have hdec_uI : decodeList lenI (subtuple u I) = some (idxs.map (fun i => (List.ofFn u).getD i [])) := by
        rw [hsubI_eq]
        have hlen_m : (idxs.map (fun i => (List.ofFn u).getD i [])).length = lenI := by simp [lenI]
        rw [← hlen_m]; exact decodeList_encodeList (idxs.map (fun i => (List.ofFn u).getD i []))
      have hp_eq : parseProg prog = some (List.ofFn ns, qr, qu) := by
        simp [parseProg, hdec_ns, decStr_encStr]
      have hev_mem : (List.ofFn ns, r_shift, subtuple u I) ∈ evalPair (List.ofFn ns, qr, qu) := by
        simp only [evalPair, Part.mem_bind_iff, Part.mem_map_iff]
        exact ⟨r_shift, hqr, subtuple u I, hqu, rfl⟩
      have hfin_eq : finishShift (List.ofFn ns, r_shift, subtuple u I) =
          some (subtuple (shiftPrefix ns u r_shift) I) := by
        simp only [finishShift, hdec_uI, Option.map_some, hsub_eq]
      simp only [V, hp_eq, Part.coe_some, Part.bind_some, Part.mem_bind_iff]
      exact ⟨(List.ofFn ns, r_shift, subtuple u I), hev_mem, by simp [hfin_eq]⟩
    have hC := hc prog [] _ hmem
    have hlen_ns_bound : (encNatList (List.ofFn ns)).length ≤
        m * (2 * Nat.log2 ((List.ofFn ns).sum + 2) + 1) := by
      have h1 := encNatList_length_le (List.ofFn ns) (List.ofFn ns).sum
        (fun x hx => List.le_sum_of_mem hx)
      simpa [List.length_ofFn] using h1
    have hlen_qr := encStr_length_le qr
    have hprog_len : prog.length = (encNatList (List.ofFn ns)).length + (encStr qr).length + qu.length := by
      simp [prog, List.length_append, add_assoc]
    rw [hqr_len] at hlen_qr
    rw [hqu_len] at hprog_len
    unfold C0
    omega
  have hfin : ∀ s : Finset ℕ, ∃ c : ℕ, ∀ mask ∈ s,
      ∀ (ns : Fin m → ℕ) (u : Fin r → Str) (r_shift : Str) (I : Finset (Fin r)),
      maskOfFinset I = mask →
      C0 U (subtuple (shiftPrefix ns u r_shift) I) ≤
        C0 U (subtuple u I) + C0 U r_shift + 2 * Nat.log2 (C0 U r_shift + 2) +
          m * (2 * Nat.log2 ((List.ofFn ns).sum + 2) + 1) + c := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a s' _ ih =>
      obtain ⟨c1, hc1⟩ := hmask a
      obtain ⟨c2, hc2⟩ := ih
      refine ⟨max c1 c2, fun mask hm ns u r_sh I heq => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact le_trans (hc1 ns u r_sh I heq) (by omega)
      · exact le_trans (hc2 mask hm' ns u r_sh I heq) (by omega)
  obtain ⟨c_oplus, hc⟩ := hfin (Finset.range (2 ^ r))
  exact ⟨c_oplus, fun ns u r_sh I =>
    hc (maskOfFinset I) (Finset.mem_range.mpr (maskOfFinset_lt I)) ns u r_sh I rfl⟩

private def spCheckLen (m : ℕ) (ns : List ℕ) (l : List Str) : Bool :=
  (List.range m).all fun i => (l.getD i []).length == ns.getD i 0

private def spCheckUncond (cU : Nat.Partrec.Code) (r : ℕ) (Pt : List ℕ × ℕ) (l : List Str) : Bool :=
  (List.range (2 ^ r - 1)).all fun idx =>
    decide (strToNat (subtupleList l (idx + 1)) ∈ boundedOutputs cU Pt.2 (Pt.1.getD idx 0) 0)

private def spCheckCond (cU : Nat.Partrec.Code) (r c₀ : ℕ) (Pt : List ℕ × ℕ) (l : List Str) : Bool :=
  let N := Pt.1.getD (2 ^ r - 2) 0
  let L_N := Nat.log2 (N + 2)
  (List.range (2 ^ r - 2)).all fun idx =>
    let mask := idx + 1
    let cmask := (2 ^ r - 1) - mask
    let b := N + c₀ * L_N - Pt.1.getD idx 0
    decide (strToNat (subtupleList l cmask) ∈
      boundedOutputs cU Pt.2 b (strToNat (subtupleList l mask)))

private lemma primrec₂_spCheckLen (m : ℕ) : Primrec₂ (spCheckLen m) := by
  refine primrec_list_all (Primrec.const (List.range m)) ?_
  exact Primrec.beq.comp
    (Primrec.list_length.comp ((Primrec.list_getD ([] : Str)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

private lemma primrec₂_spCheckUncond (cU : Nat.Partrec.Code) (r : ℕ) :
    Primrec₂ (spCheckUncond cU r) := by
  refine primrec_list_all (Primrec.const (List.range (2 ^ r - 1))) ?_
  have hsub : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ =>
      strToNat (subtupleList y.1.2 (y.2 + 1)) :=
    primrec_strToNat.comp (primrec₂_subtupleList.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
  have ht : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ => y.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ => y.1.1.1.getD y.2 0 :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hbo := (primrec_boundedOutputs cU).comp ((ht.pair hb).pair (Primrec.const 0))
  exact (primrec₂_list_mem.comp hsub hbo).decide

private lemma primrec₂_spCheckCond (cU : Nat.Partrec.Code) (r c₀ : ℕ) :
    Primrec₂ (spCheckCond cU r c₀) := by
  refine primrec_list_all (Primrec.const (List.range (2 ^ r - 2))) ?_
  have hP : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ => y.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ => y.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hN : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ => y.1.1.1.getD (2 ^ r - 2) 0 :=
    (Primrec.list_getD 0).comp hP (Primrec.const (2 ^ r - 2))
  have hLN : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ => Nat.log2 (y.1.1.1.getD (2 ^ r - 2) 0 + 2) :=
    primrec_log2.comp (Primrec.nat_add.comp hN (Primrec.const 2))
  have hb : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ =>
      y.1.1.1.getD (2 ^ r - 2) 0 + c₀ * Nat.log2 (y.1.1.1.getD (2 ^ r - 2) 0 + 2) - y.1.1.1.getD y.2 0 :=
    Primrec.nat_sub.comp (Primrec.nat_add.comp hN (Primrec.nat_mul.comp (Primrec.const c₀) hLN))
      ((Primrec.list_getD 0).comp hP Primrec.snd)
  have hsubI : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ =>
      strToNat (subtupleList y.1.2 (y.2 + 1)) :=
    primrec_strToNat.comp (primrec₂_subtupleList.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
  have hsubJ : Primrec fun y : ((List ℕ × ℕ) × List Str) × ℕ =>
      strToNat (subtupleList y.1.2 ((2 ^ r - 1) - (y.2 + 1))) :=
    primrec_strToNat.comp (primrec₂_subtupleList.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_sub.comp (Primrec.const (2 ^ r - 1)) (Primrec.succ.comp Primrec.snd)))
  have hbo := (primrec_boundedOutputs cU).comp ((ht.pair hb).pair hsubI)
  exact (primrec₂_list_mem.comp hsubJ hbo).decide

/-- Stage-`t` list of `strToNat`-coded `(m+k)`-tuples belonging to the profile-tight set `S(P)`.
`params` has length `m + (2^(m+k) - 1)`: first `m` entries are fixed lengths `ns`, remaining
`2^(m+k) - 1` entries are the profile upper bounds `P_I` (indexed by `mask - 1`). -/
def stageSP (cU : Nat.Partrec.Code) (m k c₀ : ℕ) (params : List ℕ) (t : ℕ) : List ℕ :=
  let r := m + k
  let ns := params.take m
  let P := params.drop m
  let N := P.getD (2 ^ r - 2) 0
  (dedupAppend [] (boundedOutputs cU t N 0)).filter fun w =>
    match decodeList r (natToStr w) with
    | none => false
    | some l =>
      spCheckLen m ns l && spCheckUncond cU r (P, t) l && spCheckCond cU r c₀ (P, t) l

lemma primrec₂_stageSP (cU : Nat.Partrec.Code) (m k c₀ : ℕ) :
    Primrec₂ (stageSP cU m k c₀) := by
  let r := m + k
  have hns : Primrec fun q : List ℕ × ℕ => q.1.take m :=
    Primrec.list_take.comp (Primrec.const m) Primrec.fst
  have hP : Primrec fun q : List ℕ × ℕ => q.1.drop m :=
    Primrec.list_drop.comp (Primrec.const m) Primrec.fst
  have hN : Primrec fun q : List ℕ × ℕ => (q.1.drop m).getD (2 ^ r - 2) 0 :=
    (Primrec.list_getD 0).comp hP (Primrec.const (2 ^ r - 2))
  have hcand : Primrec fun q : List ℕ × ℕ => dedupAppend [] (boundedOutputs cU q.2 ((q.1.drop m).getD (2 ^ r - 2) 0) 0) :=
    primrec₂_dedupAppend.comp (Primrec.const [])
      ((primrec_boundedOutputs cU).comp ((Primrec.snd.pair hN).pair (Primrec.const 0)))
  have hcheckSome : Primrec fun z : (List ℕ × ℕ) × List Str =>
      spCheckLen m (z.1.1.take m) z.2 &&
      spCheckUncond cU r (z.1.1.drop m, z.1.2) z.2 &&
      spCheckCond cU r c₀ (z.1.1.drop m, z.1.2) z.2 := by
    have hPt : Primrec fun z : (List ℕ × ℕ) × List Str => (z.1.1.drop m, z.1.2) :=
      (hP.comp Primrec.fst).pair (Primrec.snd.comp Primrec.fst)
    exact Primrec.and.comp
      (Primrec.and.comp
        ((primrec₂_spCheckLen m).comp (hns.comp Primrec.fst) Primrec.snd)
        ((primrec₂_spCheckUncond cU r).comp hPt Primrec.snd))
      ((primrec₂_spCheckCond cU r c₀).comp hPt Primrec.snd)
  have hcheck : Primrec₂ fun (q : List ℕ × ℕ) (w : ℕ) =>
      match decodeList r (natToStr w) with
      | none => false
      | some l =>
        spCheckLen m (q.1.take m) l &&
        spCheckUncond cU r (q.1.drop m, q.2) l &&
        spCheckCond cU r c₀ (q.1.drop m, q.2) l := by
    have h1 := Primrec.option_casesOn ((primrec_decodeList r).comp (primrec_natToStr.comp Primrec.snd))
      (Primrec.const false) (hcheckSome.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
    have h2 : Primrec fun z : (List ℕ × ℕ) × ℕ =>
        match decodeList r (natToStr z.2) with
        | none => false
        | some l =>
          spCheckLen m (z.1.1.take m) l &&
          spCheckUncond cU r (z.1.1.drop m, z.1.2) l &&
          spCheckCond cU r c₀ (z.1.1.drop m, z.1.2) l :=
      h1.of_eq fun z => by cases decodeList r (natToStr z.2) <;> simp
    exact h2.to₂
  exact primrec_list_filter_param hcand hcheck

lemma stageSP_nodup (cU : Nat.Partrec.Code) (m k c₀ : ℕ) (params : List ℕ) (t : ℕ) :
    (stageSP cU m k c₀ params t).Nodup :=
  (nodup_dedupAppend List.nodup_nil _).filter _

lemma stageSP_mono {cU : Nat.Partrec.Code} {m k c₀ : ℕ} {params : List ℕ} {t₁ t₂ w : ℕ}
    (ht : t₁ ≤ t₂) (hw : w ∈ stageSP cU m k c₀ params t₁) :
    w ∈ stageSP cU m k c₀ params t₂ := by
  simp only [stageSP, List.mem_filter] at hw ⊢
  obtain ⟨hmem, hmatch⟩ := hw
  refine ⟨mem_dedupAppend.mpr (Or.inr (mem_boundedOutputs_mono ht (by simpa [mem_dedupAppend] using hmem))), ?_⟩
  cases hd : decodeList (m + k) (natToStr w) with
  | none => rw [hd] at hmatch; simp at hmatch
  | some l =>
    rw [hd] at hmatch
    simp only [spCheckLen, spCheckUncond, spCheckCond, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq] at hmatch ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hmatch
    exact ⟨⟨h1, fun idx hidx => mem_boundedOutputs_mono ht (h2 idx hidx)⟩,
      fun idx hidx => mem_boundedOutputs_mono ht (h3 idx hidx)⟩

/-- Extract the concatenated prefix of the first `m` coordinates as a natural number `< 2^(ns.sum)`. -/
def tuplePrefixNat (m r : ℕ) (w : ℕ) : ℕ :=
  match decodeList r (natToStr w) with
  | none => 0
  | some l => bitsToNat ((l.take m).flatten)

lemma primrec_tuplePrefixNat (m r : ℕ) : Primrec (tuplePrefixNat m r) := by
  have h1 := Primrec.option_casesOn ((primrec_decodeList r).comp primrec_natToStr) (Primrec.const 0)
    (primrec_bitsToNat.comp (Primrec.list_flatten.comp
      (Primrec.list_take.comp (Primrec.const m) Primrec.snd))).to₂
  exact h1.of_eq fun w => by cases h : decodeList r (natToStr w) <;> simp [tuplePrefixNat, h]

/-- Stage-`t` fiber over prefix `w₀ : ℕ` inside `stageSP`. -/
def fiberAtStage (cU : Nat.Partrec.Code) (m k c₀ : ℕ) (params : List ℕ) (t w₀ : ℕ) : List ℕ :=
  (stageSP cU m k c₀ params t).filter (fun w => tuplePrefixNat m (m + k) w == w₀)

/-- Stage-`t` heavy prefix set `H_t ⊆ {0, ..., 2^(n_tot) - 1}`. -/
def heavyAtStage (cU : Nat.Partrec.Code) (m k c₀ c₁ : ℕ) (params : List ℕ) (t : ℕ) : List ℕ :=
  let n_tot := (params.take m).sum
  let N := (params.drop m).getD (2 ^ (m + k) - 2) 0
  let L_N := Nat.log2 (N + 2)
  let L := 2 ^ (N - (n_tot + (c₁ + 2) * L_N))
  (List.range (2 ^ n_tot)).filter fun w₀ =>
    decide (L ≤ (fiberAtStage cU m k c₀ params t w₀).length)

lemma primrec_fiberAtStage (cU : Nat.Partrec.Code) (m k c₀ : ℕ) :
    Primrec fun a : (List ℕ × ℕ) × ℕ => fiberAtStage cU m k c₀ a.1.1 a.1.2 a.2 := by
  refine primrec_list_filter_param
    ((primrec₂_stageSP cU m k c₀).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) ?_
  exact Primrec.beq.comp
    ((primrec_tuplePrefixNat m (m + k)).comp Primrec.snd)
    (Primrec.snd.comp Primrec.fst)

lemma primrec₂_heavyAtStage (cU : Nat.Partrec.Code) (m k c₀ c₁ : ℕ) :
    Primrec₂ (heavyAtStage cU m k c₀ c₁) := by
  have hntot : Primrec fun q : List ℕ × ℕ => (q.1.take m).sum :=
    primrec_list_sum.comp (Primrec.list_take.comp (Primrec.const m) Primrec.fst)
  have hN : Primrec fun q : List ℕ × ℕ => (q.1.drop m).getD (2 ^ (m + k) - 2) 0 :=
    (Primrec.list_getD 0).comp (Primrec.list_drop.comp (Primrec.const m) Primrec.fst)
      (Primrec.const (2 ^ (m + k) - 2))
  have hLN : Primrec fun q : List ℕ × ℕ => Nat.log2 ((q.1.drop m).getD (2 ^ (m + k) - 2) 0 + 2) :=
    primrec_log2.comp (Primrec.nat_add.comp hN (Primrec.const 2))
  have hL : Primrec fun q : List ℕ × ℕ =>
      2 ^ ((q.1.drop m).getD (2 ^ (m + k) - 2) 0 -
        ((q.1.take m).sum + (c₁ + 2) * Nat.log2 ((q.1.drop m).getD (2 ^ (m + k) - 2) 0 + 2))) :=
    primrec₂_pow.comp (Primrec.const 2)
      (Primrec.nat_sub.comp hN
        (Primrec.nat_add.comp hntot (Primrec.nat_mul.comp (Primrec.const (c₁ + 2)) hLN)))
  refine primrec_list_filter_param
    (Primrec.list_range.comp (primrec₂_pow.comp (Primrec.const 2) hntot)) ?_
  exact (Primrec.nat_le.comp (hL.comp Primrec.fst)
    (Primrec.list_length.comp ((primrec_fiberAtStage cU m k c₀).comp
      (Primrec.fst.pair Primrec.snd)))).decide

/-- First stage `t*` at which `|heavyAtStage ... t*| ≥ 2^(n_tot - c₃ * L_N)`.
Crucially depends ONLY on `params = (ns, P)` and fixed `(m, k, c₀, c₁, c₃)` — never on `d`. -/
def computeSnapshotStage (cU : Nat.Partrec.Code) (m k c₀ c₁ c₃ : ℕ) (params : List ℕ) : Part ℕ :=
  let n_tot := (params.take m).sum
  let N := (params.drop m).getD (2 ^ (m + k) - 2) 0
  let L_N := Nat.log2 (N + 2)
  let M₀ := 2 ^ (n_tot - c₃ * L_N)
  Nat.rfind fun t => Part.some (decide (M₀ ≤ (heavyAtStage cU m k c₀ c₁ params t).length))

lemma partrec_computeSnapshotStage (cU : Nat.Partrec.Code) (m k c₀ c₁ c₃ : ℕ) :
    Partrec (computeSnapshotStage cU m k c₀ c₁ c₃) := by
  have hntot : Primrec fun params : List ℕ => (params.take m).sum :=
    primrec_list_sum.comp (Primrec.list_take.comp (Primrec.const m) Primrec.id)
  have hN : Primrec fun params : List ℕ => (params.drop m).getD (2 ^ (m + k) - 2) 0 :=
    (Primrec.list_getD 0).comp (Primrec.list_drop.comp (Primrec.const m) Primrec.id)
      (Primrec.const (2 ^ (m + k) - 2))
  have hLN : Primrec fun params : List ℕ => Nat.log2 ((params.drop m).getD (2 ^ (m + k) - 2) 0 + 2) :=
    primrec_log2.comp (Primrec.nat_add.comp hN (Primrec.const 2))
  have hM0 : Primrec fun params : List ℕ =>
      2 ^ ((params.take m).sum - c₃ * Nat.log2 ((params.drop m).getD (2 ^ (m + k) - 2) 0 + 2)) :=
    primrec₂_pow.comp (Primrec.const 2)
      (Primrec.nat_sub.comp hntot (Primrec.nat_mul.comp (Primrec.const c₃) hLN))
  have hpred : Primrec₂ fun (params : List ℕ) (t : ℕ) =>
      decide (2 ^ ((params.take m).sum - c₃ * Nat.log2 ((params.drop m).getD (2 ^ (m + k) - 2) 0 + 2)) ≤
        (heavyAtStage cU m k c₀ c₁ params t).length) :=
    (Primrec.nat_le.comp (hM0.comp Primrec.fst)
      (Primrec.list_length.comp (primrec₂_heavyAtStage cU m k c₀ c₁))).decide
  exact Partrec.rfind hpred.to_comp.partrec.to₂

private def isBadListAtStage (cU : Nat.Partrec.Code) (r : ℕ) (Pds : List ℕ × ℕ × ℕ) (l : List Str) : Bool :=
  (List.range (2 ^ r - 1)).any fun idx =>
    decide (strToNat (subtupleList l (idx + 1)) ∈ boundedOutputsStrict cU Pds.2.2 (Pds.1.getD idx 0 - Pds.2.1) 0)

private lemma primrec₂_isBadListAtStage (cU : Nat.Partrec.Code) (r : ℕ) :
    Primrec₂ (isBadListAtStage cU r) := by
  refine primrec_list_any (Primrec.const (List.range (2 ^ r - 1))) ?_
  have hsub : Primrec fun y : ((List ℕ × ℕ × ℕ) × List Str) × ℕ =>
      strToNat (subtupleList y.1.2 (y.2 + 1)) :=
    primrec_strToNat.comp (primrec₂_subtupleList.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
  have hs : Primrec fun y : ((List ℕ × ℕ × ℕ) × List Str) × ℕ => y.1.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun y : ((List ℕ × ℕ × ℕ) × List Str) × ℕ =>
      y.1.1.1.getD y.2 0 - y.1.1.2.1 :=
    Primrec.nat_sub.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hbo := (primrec_boundedOutputsStrict cU).comp ((hs.pair hb).pair (Primrec.const 0))
  exact (primrec₂_list_mem.comp hsub hbo).decide

/-- Stage-`s` bad-tuple predicate: does `w` have some nonempty sub-tuple `u_I` with `C_s(u_I) < P_I - d`? -/
def isBadTupleAtStage (cU : Nat.Partrec.Code) (r : ℕ) (P : List ℕ) (d s w : ℕ) : Bool :=
  match decodeList r (natToStr w) with
  | none => false
  | some l => isBadListAtStage cU r (P, d, s) l

lemma primrec_isBadTupleAtStage (cU : Nat.Partrec.Code) (r : ℕ) :
    Primrec fun a : (List ℕ × ℕ × ℕ) × ℕ => isBadTupleAtStage cU r a.1.1 a.1.2.1 a.1.2.2 a.2 := by
  have h1 := Primrec.option_casesOn ((primrec_decodeList r).comp (primrec_natToStr.comp Primrec.snd))
    (Primrec.const false)
    ((primrec₂_isBadListAtStage cU r).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h1.of_eq fun a => by cases h : decodeList r (natToStr a.2) <;> simp [isBadTupleAtStage, h]

/-- Stage-`s` enumerator for `Bad(A*, d)` given `(d :: params, t*)`.
Outputs `strToNat (natToBits n_tot w₀)` for every `w₀ ∈ A*` whose entire snapshot fiber `F*(w₀)`
has appeared in `B(d)` by stage `s`. -/
def stageBad (cU : Nat.Partrec.Code) (m k c₀ c₁ : ℕ) (pd_t : List ℕ × ℕ) (s : ℕ) : List ℕ :=
  let d := pd_t.1.headD 0
  let params := pd_t.1.tail
  let tstar := pd_t.2
  let n_tot := (params.take m).sum
  let P := params.drop m
  let Astar := heavyAtStage cU m k c₀ c₁ params tstar
  (Astar.filter fun w₀ =>
    (fiberAtStage cU m k c₀ params tstar w₀).all fun w =>
      isBadTupleAtStage cU (m + k) P d s w).map fun w₀ =>
    strToNat (natToBits n_tot w₀)

private lemma primrec_listHeadD : Primrec (fun l : List ℕ => l.headD 0) := by
  have h1 := Primrec.option_casesOn Primrec.list_head? (Primrec.const 0) Primrec.snd.to₂
  exact h1.of_eq fun l => by cases l <;> rfl

private lemma primrec_allBadFiber (cU : Nat.Partrec.Code) (r : ℕ) :
    Primrec₂ fun (Pds : List ℕ × ℕ × ℕ) (fib : List ℕ) =>
      fib.all fun w => isBadTupleAtStage cU r Pds.1 Pds.2.1 Pds.2.2 w := by
  refine primrec_list_all Primrec.snd ?_
  exact (primrec_isBadTupleAtStage cU r).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)

lemma primrec₂_stageBad (cU : Nat.Partrec.Code) (m k c₀ c₁ : ℕ) :
    Primrec₂ (stageBad cU m k c₀ c₁) := by
  have hd : Primrec fun q : (List ℕ × ℕ) × ℕ => q.1.1.headD 0 :=
    primrec_listHeadD.comp (Primrec.fst.comp Primrec.fst)
  have hparams : Primrec fun q : (List ℕ × ℕ) × ℕ => q.1.1.tail :=
    Primrec.list_tail.comp (Primrec.fst.comp Primrec.fst)
  have htstar : Primrec fun q : (List ℕ × ℕ) × ℕ => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hntot : Primrec fun q : (List ℕ × ℕ) × ℕ => (q.1.1.tail.take m).sum :=
    primrec_list_sum.comp (Primrec.list_take.comp (Primrec.const m) hparams)
  have hPds : Primrec fun q : (List ℕ × ℕ) × ℕ => (q.1.1.tail.drop m, q.1.1.headD 0, q.2) :=
    (Primrec.list_drop.comp (Primrec.const m) hparams).pair (hd.pair Primrec.snd)
  have hA : Primrec fun q : (List ℕ × ℕ) × ℕ => heavyAtStage cU m k c₀ c₁ q.1.1.tail q.1.2 :=
    (primrec₂_heavyAtStage cU m k c₀ c₁).comp hparams htstar
  have hfil : Primrec fun q : (List ℕ × ℕ) × ℕ =>
      (heavyAtStage cU m k c₀ c₁ q.1.1.tail q.1.2).filter fun w₀ =>
        (fiberAtStage cU m k c₀ q.1.1.tail q.1.2 w₀).all fun w =>
          isBadTupleAtStage cU (m + k) (q.1.1.tail.drop m) (q.1.1.headD 0) q.2 w := by
    refine primrec_list_filter_param hA ?_
    exact (primrec_allBadFiber cU (m + k)).comp (hPds.comp Primrec.fst)
      ((primrec_fiberAtStage cU m k c₀).comp
        (((hparams.comp Primrec.fst).pair (htstar.comp Primrec.fst)).pair Primrec.snd))
  exact Primrec.list_map hfil
    (primrec_strToNat.comp (primrec₂_natToBits.comp (hntot.comp Primrec.fst) Primrec.snd))

end ProfileTightAndSnapshot

/-! ## Section 7: Core Profile-Transport Engine and Main Theorems -/

section MainTheorems

/-- Integer parameter list `ns ++ [P_I : 1 ≤ mask ≤ 2^(m+k) - 1]` for a source tuple `uStar`. -/
noncomputable def profileParams (U : UniversalDecompressor) {m k : ℕ}
    (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str) : List ℕ :=
  List.ofFn ns ++
    (List.range (2 ^ (m + k) - 1)).map fun idx =>
      C0 U (subtupleList (List.ofFn uStar) (idx + 1))

lemma profileParams_length (U : UniversalDecompressor) {m k : ℕ}
    (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str) :
    (profileParams U ns uStar).length = m + (2 ^ (m + k) - 1) := by
  simp [profileParams]

lemma profileParams_take (U : UniversalDecompressor) {m k : ℕ}
    (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str) :
    (profileParams U ns uStar).take m = List.ofFn ns := by
  simp [profileParams]

lemma profileParams_drop (U : UniversalDecompressor) {m k : ℕ}
    (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str) :
    (profileParams U ns uStar).drop m =
      (List.range (2 ^ (m + k) - 1)).map fun idx =>
        C0 U (subtupleList (List.ofFn uStar) (idx + 1)) := by
  simp [profileParams]

lemma profileParams_getD_mask (U : UniversalDecompressor) {m k : ℕ}
    (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str) (I : Finset (Fin (m + k))) (hI : I.Nonempty) :
    ((profileParams U ns uStar).drop m).getD (maskOfFinset I - 1) 0 =
      C0 U (subtuple uStar I) := by
  rw [profileParams_drop]
  have hpos : 1 ≤ maskOfFinset I := (maskOfFinset_pos_iff I).mpr hI
  have hlt : maskOfFinset I - 1 < 2 ^ (m + k) - 1 := by
    have := maskOfFinset_lt I; omega
  have hlen : maskOfFinset I - 1 < ((List.range (2 ^ (m + k) - 1)).map fun idx =>
      C0 U (subtupleList (List.ofFn uStar) (idx + 1))).length := by
    simp [hlt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_range]
  have heq : maskOfFinset I - 1 + 1 = maskOfFinset I := by omega
  rw [heq, subtupleList_ofFn]

lemma profileParams_N (U : UniversalDecompressor) {m k : ℕ} (hr : 1 ≤ m + k)
    (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str) :
    ((profileParams U ns uStar).drop m).getD (2 ^ (m + k) - 2) 0 =
      C0 U (encodeTuple uStar) := by
  have huniv_ne : (Finset.univ : Finset (Fin (m + k))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmask := maskOfFinset_univ (m + k)
  have h2 : 2 ^ (m + k) - 1 - 1 = 2 ^ (m + k) - 2 := by omega
  have := profileParams_getD_mask U ns uStar Finset.univ huniv_ne
  rw [hmask, h2, subtuple_univ] at this
  exact this

/-- The exact profile-tight set `S(P)` of encoded `(m+k)`-tuples satisfying fixed prefix lengths
`ns`, unconditional profile upper bounds `C0(u_I) ≤ P_I`, and Kolmogorov-Levin conditional upper
bounds `C(u_{Iᶜ} | u_I) ≤ N + c₀ * L_N - P_I`. -/
def SPSet (U : UniversalDecompressor) (m k c₀ : ℕ) (ns : Fin m → ℕ)
    (uStar : Fin (m + k) → Str) : Set Str :=
  let N := C0 U (encodeTuple uStar)
  let L_N := Nat.log2 (N + 2)
  {s : Str | ∃ u : Fin (m + k) → Str,
    encodeTuple u = s ∧
    (∀ i : Fin m, (u ⟨i.1, by omega⟩).length = ns i) ∧
    (∀ I : Finset (Fin (m + k)), I.Nonempty → C0 U (subtuple u I) ≤ C0 U (subtuple uStar I)) ∧
    (∀ I : Finset (Fin (m + k)), I.Nonempty → Iᶜ.Nonempty →
      C U (subtuple u Iᶜ) (subtuple u I) ≤ N + c₀ * L_N - C0 U (subtuple uStar I))}

/-- Bad tuples `B(d) ⊆ S(P)` whose complexity drops by more than `d` on some nonempty subset `I`. -/
def badTuplesSet (U : UniversalDecompressor) (m k c₀ : ℕ) (ns : Fin m → ℕ)
    (uStar : Fin (m + k) → Str) (d : ℕ) : Set Str :=
  {s : Str | s ∈ SPSet U m k c₀ ns uStar ∧
    ∃ u : Fin (m + k) → Str, encodeTuple u = s ∧
      ∃ I : Finset (Fin (m + k)), I.Nonempty ∧
        C0 U (subtuple u I) + d < C0 U (subtuple uStar I)}

/-- Every bitmask `1 ≤ mask < 2^r` corresponds to a nonempty subset `Finset (Fin r)`. -/
def finsetOfMask (r mask : ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun i => mask.testBit i.1

lemma maskOfFinset_finsetOfMask {r mask : ℕ} (hm : mask < 2 ^ r) :
    maskOfFinset (finsetOfMask r mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [maskOfFinset_testBit]
  by_cases hj : j < r
  · simp [finsetOfMask, hj]
  · have hlt : mask < 2 ^ j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hj, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

lemma finsetOfMask_nonempty {r mask : ℕ} (hpos : 1 ≤ mask) (hm : mask < 2 ^ r) :
    (finsetOfMask r mask).Nonempty := by
  rw [← maskOfFinset_pos_iff, maskOfFinset_finsetOfMask hm]
  exact hpos

lemma finsetOfMask_compl_nonempty {r mask : ℕ} (hm : mask < 2 ^ r - 1) :
    (finsetOfMask r mask)ᶜ.Nonempty := by
  rw [← maskOfFinset_pos_iff, maskOfFinset_compl, maskOfFinset_finsetOfMask (by omega)]
  omega

lemma mem_SPSet_iff_exists_stageSP {U : UniversalDecompressor} {cU : Nat.Partrec.Code}
    (hcU : ∀ p y : Str,
      Nat.Partrec.Code.eval cU (Nat.pair (strToNat p) (strToNat y)) = (U.eval p y).map strToNat)
    {m k c₀ : ℕ} (hr : 1 ≤ m + k) (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str) (s : Str) :
    s ∈ SPSet U m k c₀ ns uStar ↔
      ∃ t, strToNat s ∈ stageSP cU m k c₀ (profileParams U ns uStar) t := by
  set params := profileParams U ns uStar
  set N := C0 U (encodeTuple uStar)
  set L_N := Nat.log2 (N + 2)
  have hN_eq : (params.drop m).getD (2 ^ (m + k) - 2) 0 = N := profileParams_N U hr ns uStar
  constructor
  · rintro ⟨u, rfl, hlen, hunc, hcond⟩
    -- Find a single stage T large enough for encodeTuple u and all 2^(m+k)-1 + 2^(m+k)-2 checks
    have hT0 : ∃ t, strToNat (encodeTuple u) ∈ boundedOutputs cU t N 0 := by
      have hC : C0 U (encodeTuple u) ≤ N := by
        have huniv : (Finset.univ : Finset (Fin (m + k))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        simpa [subtuple_univ] using hunc Finset.univ huniv
      exact (C_le_iff_exists_boundedOutputs hcU (encodeTuple u) [] N).mp hC
    have hT1 : ∀ idx < 2 ^ (m + k) - 1,
        ∃ t, strToNat (subtupleList (List.ofFn u) (idx + 1)) ∈
          boundedOutputs cU t ((params.drop m).getD idx 0) 0 := by
      intro idx hidx
      let I := finsetOfMask (m + k) (idx + 1)
      have hm : maskOfFinset I = idx + 1 := maskOfFinset_finsetOfMask (by omega)
      have hIne : I.Nonempty := finsetOfMask_nonempty (by omega) (by omega)
      have hP : (params.drop m).getD idx 0 = C0 U (subtuple uStar I) := by
        have := profileParams_getD_mask U ns uStar I hIne
        rwa [hm, Nat.add_sub_cancel] at this
      have hsub : subtupleList (List.ofFn u) (idx + 1) = subtuple u I := by
        rw [← hm, subtupleList_ofFn]
      rw [hP, hsub]
      exact (C_le_iff_exists_boundedOutputs hcU (subtuple u I) [] (C0 U (subtuple uStar I))).mp (hunc I hIne)
    have hT2 : ∀ idx < 2 ^ (m + k) - 2,
        ∃ t, strToNat (subtupleList (List.ofFn u) ((2 ^ (m + k) - 1) - (idx + 1))) ∈
          boundedOutputs cU t (N + c₀ * L_N - (params.drop m).getD idx 0)
            (strToNat (subtupleList (List.ofFn u) (idx + 1))) := by
      intro idx hidx
      let I := finsetOfMask (m + k) (idx + 1)
      have hm : maskOfFinset I = idx + 1 := maskOfFinset_finsetOfMask (by omega)
      have hcm : maskOfFinset Iᶜ = (2 ^ (m + k) - 1) - (idx + 1) := by rw [maskOfFinset_compl, hm]
      have hIne : I.Nonempty := finsetOfMask_nonempty (by omega) (by omega)
      have hIcne : Iᶜ.Nonempty := finsetOfMask_compl_nonempty (by omega)
      have hP : (params.drop m).getD idx 0 = C0 U (subtuple uStar I) := by
        have := profileParams_getD_mask U ns uStar I hIne
        rwa [hm, Nat.add_sub_cancel] at this
      have hsubI : subtupleList (List.ofFn u) (idx + 1) = subtuple u I := by
        rw [← hm, subtupleList_ofFn]
      have hsubJ : subtupleList (List.ofFn u) ((2 ^ (m + k) - 1) - (idx + 1)) = subtuple u Iᶜ := by
        rw [← hcm, subtupleList_ofFn]
      rw [hP, hsubI, hsubJ]
      exact (C_le_iff_exists_boundedOutputs hcU (subtuple u Iᶜ) (subtuple u I) _).mp (hcond I hIne hIcne)
    -- Combine finitely many stages by induction on bound B
    have hmax_range : ∀ (B : ℕ) (P : ℕ → ℕ → Prop),
        (∀ i < B, ∃ t, P i t) →
        (∀ i t₁ t₂, t₁ ≤ t₂ → P i t₁ → P i t₂) →
        ∃ T, ∀ i < B, P i T := by
      intro B P hex hmono
      induction B with
      | zero => exact ⟨0, fun _ hi => by omega⟩
      | succ B ih =>
        obtain ⟨T1, hT1'⟩ := ih (fun i hi => hex i (Nat.lt_succ_of_lt hi))
        obtain ⟨T2, hT2'⟩ := hex B (Nat.lt_succ_self B)
        refine ⟨max T1 T2, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hmono i T1 (max T1 T2) (le_max_left _ _) (hT1' i hlt)
        · exact hmono i T2 (max T1 T2) (le_max_right _ _) hT2'
    obtain ⟨t0, ht0⟩ := hT0
    obtain ⟨t1, ht1⟩ := hmax_range (2 ^ (m + k) - 1)
      (fun idx t => strToNat (subtupleList (List.ofFn u) (idx + 1)) ∈
        boundedOutputs cU t ((params.drop m).getD idx 0) 0)
      hT1 (fun _ _ _ hle hm => mem_boundedOutputs_mono hle hm)
    obtain ⟨t2, ht2⟩ := hmax_range (2 ^ (m + k) - 2)
      (fun idx t => strToNat (subtupleList (List.ofFn u) ((2 ^ (m + k) - 1) - (idx + 1))) ∈
        boundedOutputs cU t (N + c₀ * L_N - (params.drop m).getD idx 0)
          (strToNat (subtupleList (List.ofFn u) (idx + 1))))
      hT2 (fun _ _ _ hle hm => mem_boundedOutputs_mono hle hm)
    refine ⟨max t0 (max t1 t2), ?_⟩
    simp only [stageSP, hN_eq, List.mem_filter]
    have hd : decodeList (m + k) (natToStr (strToNat (encodeTuple u))) = some (List.ofFn u) := by
      rw [natToStr_strToNat]
      simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
    refine ⟨mem_dedupAppend.mpr (Or.inr (mem_boundedOutputs_mono (le_max_left _ _) ht0)), ?_⟩
    rw [hd]
    simp only [spCheckLen, spCheckUncond, spCheckCond, hN_eq, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨fun i hi => ?_, fun idx hidx => ?_⟩, fun idx hidx => ?_⟩
    · rw [profileParams_take]
      have h1 : (List.ofFn u).getD i [] = u ⟨i, by omega⟩ := by
        simp [List.getD_eq_getElem?_getD, show i < m + k by omega]
      have h2 : (List.ofFn ns).getD i 0 = ns ⟨i, hi⟩ := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [h1, h2]
      exact hlen ⟨i, hi⟩
    · exact mem_boundedOutputs_mono (le_trans (le_max_left _ _) (le_max_right _ _)) (ht1 idx hidx)
    · exact mem_boundedOutputs_mono (le_trans (le_max_right _ _) (le_max_right _ _)) (ht2 idx hidx)
  · rintro ⟨t, ht⟩
    simp only [stageSP, hN_eq, List.mem_filter] at ht
    obtain ⟨_, hmatch⟩ := ht
    cases hd : decodeList (m + k) (natToStr (strToNat s)) with
    | none => rw [hd] at hmatch; simp at hmatch
    | some l =>
      rw [hd] at hmatch
      simp only [spCheckLen, spCheckUncond, spCheckCond, hN_eq, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, decide_eq_true_eq, beq_iff_eq] at hmatch
      obtain ⟨⟨h1, h2⟩, h3⟩ := hmatch
      rw [natToStr_strToNat] at hd
      obtain ⟨hlen_l, hs_eq⟩ := decodeList_sound hd
      let u : Fin (m + k) → Str := fun i => l.getD i.1 []
      have hofFn : List.ofFn u = l := by
        apply List.ext_getElem
        · simp [hlen_l]
        · intro i hi1 hi2
          simp [u, List.getD_eq_getElem?_getD, hi2]
      have henc : encodeTuple u = s := by
        unfold encodeTuple; rw [hofFn, ← hs_eq]
      refine ⟨u, henc, ?_, ?_, ?_⟩
      · intro i
        have hi := h1 i.1 i.2
        rw [profileParams_take] at hi
        have hns : (List.ofFn ns).getD i.1 0 = ns i := by simp [List.getD_eq_getElem?_getD, i.2]
        simpa [u, hns] using hi
      · intro I hI
        have hpos : 1 ≤ maskOfFinset I := (maskOfFinset_pos_iff I).mpr hI
        have hlt : maskOfFinset I - 1 < 2 ^ (m + k) - 1 := by
          have := maskOfFinset_lt I; omega
        have hmem := h2 (maskOfFinset I - 1) hlt
        have heq : maskOfFinset I - 1 + 1 = maskOfFinset I := by omega
        rw [heq, ← hofFn, subtupleList_ofFn, profileParams_getD_mask U ns uStar I hI] at hmem
        exact (C_le_iff_exists_boundedOutputs hcU (subtuple u I) [] _).mpr ⟨t, hmem⟩
      · intro I hI hIc
        have hpos : 1 ≤ maskOfFinset I := (maskOfFinset_pos_iff I).mpr hI
        have hposc : 1 ≤ maskOfFinset Iᶜ := (maskOfFinset_pos_iff Iᶜ).mpr hIc
        have hcm := maskOfFinset_compl I
        have hlt : maskOfFinset I - 1 < 2 ^ (m + k) - 2 := by
          have := maskOfFinset_lt I; omega
        have hmem := h3 (maskOfFinset I - 1) hlt
        have heq : maskOfFinset I - 1 + 1 = maskOfFinset I := by omega
        rw [heq, ← hcm, ← hofFn, subtupleList_ofFn, subtupleList_ofFn,
          profileParams_getD_mask U ns uStar I hI] at hmem
        exact (C_le_iff_exists_boundedOutputs hcU (subtuple u Iᶜ) (subtuple u I) _).mpr ⟨t, hmem⟩

lemma SPSet_finite (U : UniversalDecompressor) {m k c₀ : ℕ} (hr : 1 ≤ m + k)
    (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str) :
    (SPSet U m k c₀ ns uStar).Finite := by
  have hsub : SPSet U m k c₀ ns uStar ⊆ {s : Str | C0 U s ≤ C0 U (encodeTuple uStar)} := by
    rintro s ⟨u, rfl, _, hunc, _⟩
    have huniv : (Finset.univ : Finset (Fin (m + k))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    simpa [subtuple_univ] using hunc Finset.univ huniv
  exact (finite_and_ncard_C_le U [] (C0 U (encodeTuple uStar))).1.subset hsub

/-- Exact `P_I`-cancellation upper bound on `badTuplesSet` in pure multiplicative `ℕ` form:
`|B(d)| * 2^d ≤ 2^(N + c₀ * L_N + (m + k) + 1)`. -/
lemma ncard_badTuples_mul_le (U : UniversalDecompressor) {m k c₀ c_proj : ℕ} (hr : 1 ≤ m + k)
    (hc0 : c_proj ≤ c₀)
    (hproj : ∀ (u : Fin (m + k) → Str) (I : Finset (Fin (m + k))),
      C0 U (subtuple u I) ≤ C0 U (encodeTuple u) + c_proj)
    (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str) (d : ℕ) :
    let N := C0 U (encodeTuple uStar)
    let L_N := Nat.log2 (N + 2)
    (badTuplesSet U m k c₀ ns uStar d).ncard * 2 ^ d ≤
      2 ^ (N + c₀ * L_N + (m + k) + 1) := by
  intro N L_N
  let S := SPSet U m k c₀ ns uStar
  have hS_fin : S.Finite := SPSet_finite U hr ns uStar
  let B_I (I : Finset (Fin (m + k))) : Set Str :=
    {s : Str | s ∈ S ∧ ∃ u : Fin (m + k) → Str, encodeTuple u = s ∧
      C0 U (subtuple u I) + d < C0 U (subtuple uStar I)}
  have hBI_fin : ∀ I, (B_I I).Finite := fun I => hS_fin.subset (fun _ h => h.1)
  have hBI_bound : ∀ I : Finset (Fin (m + k)), I.Nonempty →
      (B_I I).ncard * 2 ^ d ≤ 2 ^ (N + c₀ * L_N + 1) := by
    intro I hI
    by_cases hIc : Iᶜ.Nonempty
    · -- Proper nonempty subset I: P_I cancels identically!
      set P_I := C0 U (subtuple uStar I)
      have hPI_le : P_I ≤ N + c₀ * L_N := by
        have hp := hproj uStar I
        have hLN := log2_pos_of_add_two N
        have : c_proj ≤ c₀ * L_N := le_trans hc0 (Nat.le_mul_of_pos_right c₀ hLN)
        omega
      by_cases hdP : P_I ≤ d
      · have hemp : B_I I = ∅ := by
          ext s; simp only [B_I, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          rintro _ ⟨u, _, hlt⟩; omega
        rw [hemp, Set.ncard_empty, zero_mul]
        exact Nat.zero_le _
      · -- Count pairs (subtuple u I, subtuple u Iᶜ)
        let LowI := {z : Str | C0 U z < P_I - d}
        have hLowI := finite_and_ncard_C_lt U [] (P_I - d)
        let CondJ (zI : Str) := {zJ : Str | C U zJ zI ≤ N + c₀ * L_N - P_I}
        have hCondJ : ∀ zI, (CondJ zI).Finite ∧ (CondJ zI).ncard < 2 ^ (N + c₀ * L_N - P_I + 1) :=
          fun zI => finite_and_ncard_C_le U zI (N + c₀ * L_N - P_I)
        let bf := (hBI_fin I).toFinset
        let lowf := hLowI.1.toFinset
        -- Map s = encodeTuple u ↦ (subtuple u I, subtuple u Iᶜ), injective on S
        have hpair_inj : ∀ {u₁ u₂ : Fin (m + k) → Str},
            subtuple u₁ I = subtuple u₂ I → subtuple u₁ Iᶜ = subtuple u₂ Iᶜ →
            encodeTuple u₁ = encodeTuple u₂ := by
          intro u₁ u₂ h1 h2
          let mask := maskOfFinset I
          let cmask := (2 ^ (m + k) - 1) - mask
          let xs₁ := ((List.range (m + k)).filter (fun i => mask.testBit i)).map (fun i => (List.ofFn u₁).getD i [])
          let xs₂ := ((List.range (m + k)).filter (fun i => mask.testBit i)).map (fun i => (List.ofFn u₂).getD i [])
          let ys₁ := ((List.range (m + k)).filter (fun i => !mask.testBit i)).map (fun i => (List.ofFn u₁).getD i [])
          let ys₂ := ((List.range (m + k)).filter (fun i => !mask.testBit i)).map (fun i => (List.ofFn u₂).getD i [])
          have hxs_eq : xs₁ = xs₂ := by
            apply encodeList_injective_of_length (by simp [xs₁, xs₂])
            have e1 : encodeList xs₁ = subtuple u₁ I := by
              rw [← subtupleList_ofFn u₁ I]; unfold subtupleList; rw [List.length_ofFn]
            have e2 : encodeList xs₂ = subtuple u₂ I := by
              rw [← subtupleList_ofFn u₂ I]; unfold subtupleList; rw [List.length_ofFn]
            rw [e1, e2, h1]
          have hys_eq : ys₁ = ys₂ := by
            apply encodeList_injective_of_length (by simp [ys₁, ys₂])
            have hfil_eq : (List.range (m + k)).filter (fun i => !mask.testBit i) =
                (List.range (m + k)).filter (fun i => (maskOfFinset Iᶜ).testBit i) := by
              apply List.filter_congr
              intro i hi
              have hi' : i < m + k := List.mem_range.mp hi
              rw [maskOfFinset_testBit I i, maskOfFinset_testBit Iᶜ i]
              by_cases hmemI : (⟨i, hi'⟩ : Fin (m + k)) ∈ I <;> simp [hi', hmemI]
            have e1 : encodeList ys₁ = subtuple u₁ Iᶜ := by
              rw [← subtupleList_ofFn u₁ Iᶜ]; unfold subtupleList; rw [List.length_ofFn, ← hfil_eq]
            have e2 : encodeList ys₂ = subtuple u₂ Iᶜ := by
              rw [← subtupleList_ofFn u₂ Iᶜ]; unfold subtupleList; rw [List.length_ofFn, ← hfil_eq]
            rw [e1, e2, h2]
          have hint1 := interleaveByMask_ofFn u₁ I
          have hint2 := interleaveByMask_ofFn u₂ I
          have hl_eq : List.ofFn u₁ = List.ofFn u₂ := by
            rw [← hint1, ← hint2]
            change interleaveByMask (m + k) mask xs₁ ys₁ = interleaveByMask (m + k) mask xs₂ ys₂
            rw [hxs_eq, hys_eq]
          unfold encodeTuple; rw [hl_eq]
        -- Build the target Finset of pairs
        let pairsSet : Finset (Str × Str) :=
          lowf.biUnion fun zI => ((hCondJ zI).1.toFinset).image fun zJ => (zI, zJ)
        have hpairs_card : pairsSet.card ≤ 2 ^ (P_I - d) * 2 ^ (N + c₀ * L_N - P_I + 1) := by
          calc pairsSet.card
              ≤ ∑ zI ∈ lowf, (((hCondJ zI).1.toFinset).image fun zJ => (zI, zJ)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ zI ∈ lowf, ((hCondJ zI).1.toFinset).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le
            _ ≤ ∑ _zI ∈ lowf, 2 ^ (N + c₀ * L_N - P_I + 1) := by
                refine Finset.sum_le_sum fun zI _ => ?_
                have := (hCondJ zI).2
                rw [Set.ncard_eq_toFinset_card _ (hCondJ zI).1] at this
                exact le_of_lt this
            _ = lowf.card * 2 ^ (N + c₀ * L_N - P_I + 1) := by simp
            _ ≤ 2 ^ (P_I - d) * 2 ^ (N + c₀ * L_N - P_I + 1) := by
                have := hLowI.2
                rw [Set.ncard_eq_toFinset_card _ hLowI.1] at this
                exact Nat.mul_le_mul_right _ (le_of_lt this)
        -- Map each s ∈ bf to its pair (subtuple u I, subtuple u Iᶜ) ∈ pairsSet
        let decodePair (s : Str) : Str × Str :=
          match decodeList (m + k) s with
          | none => ([], [])
          | some l => (subtupleList l (maskOfFinset I), subtupleList l (maskOfFinset Iᶜ))
        have hmap_mem : ∀ s ∈ bf, decodePair s ∈ pairsSet := by
          intro s hs
          have hsB : s ∈ B_I I := (hBI_fin I).mem_toFinset.mp hs
          obtain ⟨⟨u, rfl, _, _, hcond⟩, u', hu', hlt⟩ := hsB
          have huu : u' = u := encodeTuple_injective hu'
          rw [huu] at hlt
          have hd : decodeList (m + k) (encodeTuple u) = some (List.ofFn u) := by
            simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
          have hdp : decodePair (encodeTuple u) = (subtuple u I, subtuple u Iᶜ) := by
            simp [decodePair, hd, subtupleList_ofFn]
          rw [hdp]
          refine Finset.mem_biUnion.mpr ⟨subtuple u I, ?_, ?_⟩
          · exact hLowI.1.mem_toFinset.mpr (show C0 U (subtuple u I) < P_I - d by omega)
          · refine Finset.mem_image.mpr ⟨subtuple u Iᶜ, ?_, rfl⟩
            exact (hCondJ (subtuple u I)).1.mem_toFinset.mpr (hcond I hI hIc)
        have hmap_inj : Set.InjOn decodePair (bf : Set Str) := by
          intro s₁ hs₁ s₂ hs₂ heq
          obtain ⟨⟨u₁, rfl, _, _, _⟩, _⟩ := (hBI_fin I).mem_toFinset.mp hs₁
          obtain ⟨⟨u₂, rfl, _, _, _⟩, _⟩ := (hBI_fin I).mem_toFinset.mp hs₂
          have hd1 : decodeList (m + k) (encodeTuple u₁) = some (List.ofFn u₁) := by
            simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u₁)
          have hd2 : decodeList (m + k) (encodeTuple u₂) = some (List.ofFn u₂) := by
            simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u₂)
          simp only [decodePair, hd1, hd2, subtupleList_ofFn, Prod.mk.injEq] at heq
          exact hpair_inj heq.1 heq.2
        have hbf_le : bf.card ≤ pairsSet.card := by
          rw [← Finset.card_image_of_injOn hmap_inj]
          exact Finset.card_le_card fun p hp => by
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
            exact hmap_mem s hs
        rw [Set.ncard_eq_toFinset_card _ (hBI_fin I)]
        calc bf.card * 2 ^ d
            ≤ (2 ^ (P_I - d) * 2 ^ (N + c₀ * L_N - P_I + 1)) * 2 ^ d :=
              Nat.mul_le_mul_right _ (le_trans hbf_le hpairs_card)
          _ = 2 ^ ((P_I - d) + d + (N + c₀ * L_N - P_I + 1)) := by
              rw [pow_add, pow_add]; ring
          _ = 2 ^ (N + c₀ * L_N + 1) := by congr 1; omega
    · -- Iᶜ = ∅, so I = Finset.univ
      have hIuniv : I = Finset.univ := by
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hIc
        exact hIc
      subst hIuniv
      by_cases hdN : N ≤ d
      · have hemp : B_I Finset.univ = ∅ := by
          ext s; simp only [B_I, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          rintro _ ⟨u, _, hlt⟩; rw [subtuple_univ, subtuple_univ] at hlt; omega
        rw [hemp, Set.ncard_empty, zero_mul]
        exact Nat.zero_le _
      · have hsub : B_I Finset.univ ⊆ {s : Str | C0 U s < N - d} := by
          rintro s ⟨_, u, rfl, hlt⟩
          rw [subtuple_univ, subtuple_univ] at hlt
          show C0 U (encodeTuple u) < N - d
          omega
        have hlow := finite_and_ncard_C_lt U [] (N - d)
        have hcard : (B_I Finset.univ).ncard ≤ 2 ^ (N - d) :=
          le_of_lt (lt_of_le_of_lt (Set.ncard_le_ncard hsub hlow.1) hlow.2)
        calc (B_I Finset.univ).ncard * 2 ^ d
            ≤ 2 ^ (N - d) * 2 ^ d := Nat.mul_le_mul_right _ hcard
          _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (N + c₀ * L_N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  -- Sum over all nonempty subsets I ∈ Finset.univ (at most 2^(m+k) subsets)
  let Bfin := (hS_fin.subset (fun _ h => h.1) : (badTuplesSet U m k c₀ ns uStar d).Finite).toFinset
  have hBsub : Bfin ⊆ (Finset.univ.filter Finset.Nonempty).biUnion fun I => (hBI_fin I).toFinset := by
    intro s hs
    obtain ⟨hsS, u, rfl, I, hIne, hlt⟩ :=
      (hS_fin.subset (fun _ h => h.1) : (badTuplesSet U m k c₀ ns uStar d).Finite).mem_toFinset.mp hs
    exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIne⟩,
      (hBI_fin I).mem_toFinset.mpr ⟨hsS, u, rfl, hlt⟩⟩
  have hB_le : Bfin.card * 2 ^ d ≤
      ∑ I ∈ Finset.univ.filter Finset.Nonempty, (B_I I).ncard * 2 ^ d := by
    have h1 : Bfin.card ≤ ∑ I ∈ Finset.univ.filter Finset.Nonempty, ((hBI_fin I).toFinset).card :=
      le_trans (Finset.card_le_card hBsub) Finset.card_biUnion_le
    have hsum_mul : ∀ (s : Finset (Finset (Fin (m + k)))) (f : Finset (Fin (m + k)) → ℕ) (c : ℕ),
        (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c := by
      intro s f c
      induction s using Finset.induction with
      | empty => simp
      | insert a s' ha ih => rw [Finset.sum_insert ha, add_mul, ih, Finset.sum_insert ha]
    calc Bfin.card * 2 ^ d
        ≤ (∑ I ∈ Finset.univ.filter Finset.Nonempty, ((hBI_fin I).toFinset).card) * 2 ^ d :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ I ∈ Finset.univ.filter Finset.Nonempty, ((hBI_fin I).toFinset).card * 2 ^ d :=
          hsum_mul _ _ _
      _ = ∑ I ∈ Finset.univ.filter Finset.Nonempty, (B_I I).ncard * 2 ^ d := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Set.ncard_eq_toFinset_card _ (hBI_fin I)]
  rw [Set.ncard_eq_toFinset_card _ (hS_fin.subset (fun _ h => h.1))]
  calc Bfin.card * 2 ^ d
      ≤ ∑ I ∈ Finset.univ.filter Finset.Nonempty, (B_I I).ncard * 2 ^ d := hB_le
    _ ≤ ∑ _I ∈ Finset.univ.filter Finset.Nonempty, 2 ^ (N + c₀ * L_N + 1) :=
        Finset.sum_le_sum fun I hI => hBI_bound I (Finset.mem_filter.mp hI).2
    _ = (Finset.univ.filter Finset.Nonempty : Finset (Finset (Fin (m + k)))).card * 2 ^ (N + c₀ * L_N + 1) := by
        simp
    _ ≤ (Finset.univ : Finset (Finset (Fin (m + k)))).card * 2 ^ (N + c₀ * L_N + 1) :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = 2 ^ (m + k) * 2 ^ (N + c₀ * L_N + 1) := by simp
    _ = 2 ^ (N + c₀ * L_N + (m + k) + 1) := by rw [← pow_add]; congr 1; omega

/-- Theorem 3 (Profile-preserving mutually independent copies):
for every fixed `k ≥ 1` and universal decompressor `U`, there exists `C_k` such that for any
`k`-tuple `x` with `N = C0 U (encodeTuple x)` and any `m : ℕ`, there exist `m` tuples
`y 0, ..., y (m-1)` each matching the full complexity profile of `x` within `C_k * log2(N+2)`,
having conditional complexity `C(y j | x, y 0, ..., y (j-1)) ≥ C0(y j) - C_k * log2(N+2)`,
and satisfying `mutualInfo U (encodeTuple x) (encodeTuple (y j)) ≤ C_k * log2(N+2)`. -/
theorem exists_independent_profile_copies (U : UniversalDecompressor) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C_k : ℕ, ∀ (x : Fin k → Str) (m : ℕ),
      let N := C0 U (encodeTuple x)
      ∃ y : Fin m → (Fin k → Str),
        ∀ j : Fin m,
          (∀ I : Finset (Fin k), I.Nonempty →
            |(C0 U (subtuple (y j) I) : ℤ) - (C0 U (subtuple x I) : ℤ)| ≤
              (C_k * Nat.log2 (N + 2) : ℕ)) ∧
          (let hist := encodeList (encodeTuple x :: (List.finRange j.1).map
              (fun i => encodeTuple (y ⟨i.1, lt_trans i.2 j.2⟩)))
           C0 U (encodeTuple (y j)) ≤ C U (encodeTuple (y j)) hist + C_k * Nat.log2 (N + 2)) ∧
          mutualInfo U (encodeTuple x) (encodeTuple (y j)) ≤ (C_k * Nat.log2 (N + 2) : ℕ) := by
  obtain ⟨cU, hcU⟩ := exists_code_of_universal U
  obtain ⟨c₀, c_proj, hc0_ge, hproj, hcond_ub⟩ := cond_subtuple_upper_bound U k
  obtain ⟨c_KL, hKL⟩ := kolmogorov_levin_complexity_scale U
  obtain ⟨c_pair, hpair⟩ := C_pair_subadd U
  obtain ⟨c_enum, hc_enum⟩ := complexity_of_stage_enum U (0 + (2 ^ (0 + k) - 1))
    (stageSP cU 0 k c₀) (primrec₂_stageSP cU 0 k c₀)
  -- Recover x from encodeList (x :: rest) when conditioning
  -- Machine: given p and x_only, wait: we need C(u | x) ≤ C(u | hist) is wrong direction;
  -- we want C(u | x) ≥ N - d directly! Just exclude BOTH {u : C(u | hist) < N - d} AND {u : C(u | x) < N - d}!
  let c_P := (2 ^ k - 1) * (2 * (Nat.log2 (c_proj + 2) + 2) + 1)
  let c₁ := c_P + c_enum + 2
  let c_d := c₀ + c₁ + k + 5
  let C_k := c_d + c_KL * (Nat.log2 (c_pair + 6) + 5) + c_pair + 6
  refine ⟨C_k, fun x m => ?_⟩
  set N := C0 U (encodeTuple x)
  set L_N := Nat.log2 (N + 2)
  have hLN_pos : 1 ≤ L_N := log2_pos_of_add_two N
  let d := c_d * L_N
  -- Reindex x as Fin (0 + k) → Str via Fin.cast
  let e : Fin (0 + k) ≃ Fin k := finCongr (zero_add k)
  let x0 : Fin (0 + k) → Str := fun i => x (e i)
  have henc_x0 : encodeTuple x0 = encodeTuple x := by
    unfold encodeTuple; congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [x0, e]
  have hsub_x0 : ∀ I : Finset (Fin k),
      subtuple x0 (I.map e.symm.toEmbedding) = subtuple x I := by
    intro I
    have hsort : ((I.map e.symm.toEmbedding).sort (· ≤ ·)).map x0 = (I.sort (· ≤ ·)).map x := by
      have h1 : (I.map e.symm.toEmbedding).sort (· ≤ ·) = (I.sort (· ≤ ·)).map e.symm := by
        apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
        · exact Finset.pairwise_sort _ _
        · exact (Finset.pairwise_sort I (· ≤ ·)).map _ fun _ _ h => h
        · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
            ((Finset.sort_nodup _ _).map e.symm.injective)]
          intro a; simp only [Finset.mem_sort, Finset.mem_map, List.mem_map, Equiv.coe_toEmbedding]
      rw [h1, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp [Function.comp, x0]
    unfold subtuple; rw [hsort]
  -- Core step lemma: given any conditioning string hist, there exists a k-tuple u matching x's profile
  -- within d, with C(u | hist) ≥ C0(u) - d and C(u | encodeTuple x) ≥ C0(u) - d.
  have hstep : ∀ (hist : Str), ∃ u : Fin k → Str,
      (∀ I : Finset (Fin k), I.Nonempty →
        |(C0 U (subtuple u I) : ℤ) - (C0 U (subtuple x I) : ℤ)| ≤ (d : ℕ)) ∧
      C0 U (encodeTuple u) ≤ C U (encodeTuple u) hist + d ∧
      C0 U (encodeTuple u) ≤ C U (encodeTuple u) (encodeTuple x) + d ∧
      C0 U (encodeTuple u) ≤ N := by
    intro hist
    by_cases hdN : N < d
    · refine ⟨x, fun I _ => by simp, ?_, ?_, le_rfl⟩
      · omega
      · omega
    · push Not at hdN
      let ns0 : Fin 0 → ℕ := Fin.elim0
      let S := SPSet U 0 k c₀ ns0 x0
      have hr : 1 ≤ 0 + k := by omega
      have hS_fin : S.Finite := SPSet_finite U hr ns0 x0
      have hx0_mem : encodeTuple x0 ∈ S := by
        refine ⟨x0, rfl, fun i => Fin.elim0 i, fun _ _ => le_rfl, fun I _ _ => ?_⟩
        have hI := hcond_ub x (I.map e.toEmbedding)
        have hcompl : (I.map e.toEmbedding)ᶜ = Iᶜ.map e.toEmbedding := by
          ext j; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · intro h; refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
            intro hmem; exact h ⟨e.symm j, hmem, e.apply_symm_apply j⟩
          · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
            exact ha (e.injective hba ▸ hb)
        have hsub1 : subtuple x (I.map e.toEmbedding) = subtuple x0 I := by
          have := hsub_x0 (I.map e.toEmbedding)
          have heq : (I.map e.toEmbedding).map e.symm.toEmbedding = I := by
            ext a; simp
          rw [heq] at this; exact this.symm
        have hsub2 : subtuple x (Iᶜ.map e.toEmbedding) = subtuple x0 Iᶜ := by
          have := hsub_x0 (Iᶜ.map e.toEmbedding)
          have heq : (Iᶜ.map e.toEmbedding).map e.symm.toEmbedding = Iᶜ := by
            ext a; simp
          rw [heq] at this; exact this.symm
        rw [hcompl, hsub1, hsub2, ← henc_x0] at hI
        omega
      -- Lower bound |S| ≥ 2^(N - c₁ * L_N)
      have hS_enum : ∀ s, s ∈ S ↔ ∃ t, strToNat s ∈ stageSP cU 0 k c₀ (profileParams U ns0 x0) t :=
        fun s => mem_SPSet_iff_exists_stageSP hcU hr ns0 x0 s
      have hC_x0 := hc_enum (profileParams U ns0 x0) S.ncard S (profileParams_length U ns0 x0)
        hS_enum hS_fin le_rfl (encodeTuple x0) hx0_mem
      have hparams_len : (encNatList (profileParams U ns0 x0)).length ≤ c_P * L_N := by
        have hbound : ∀ z ∈ profileParams U ns0 x0, z ≤ N + c_proj := by
          intro z hz
          simp only [profileParams, List.ofFn_zero, List.nil_append, List.mem_map, List.mem_range] at hz
          obtain ⟨idx, hidx, rfl⟩ := hz
          let I := finsetOfMask (0 + k) (idx + 1)
          have hm : maskOfFinset I = idx + 1 := maskOfFinset_finsetOfMask (by omega)
          rw [← hm, subtupleList_ofFn]
          have := hproj x (I.map e.toEmbedding)
          have hsub1 : subtuple x (I.map e.toEmbedding) = subtuple x0 I := by
            have := hsub_x0 (I.map e.toEmbedding)
            have heq : (I.map e.toEmbedding).map e.symm.toEmbedding = I := by
              ext a; simp
            rw [heq] at this; exact this.symm
          rw [hsub1] at this
          exact this
        have h1 := encNatList_length_le (profileParams U ns0 x0) (N + c_proj) hbound
        have h2 : (profileParams U ns0 x0).length = 2 ^ k - 1 := by simp [profileParams]
        have h3 : Nat.log2 (N + c_proj + 2) ≤ (Nat.log2 (c_proj + 2) + 2) * L_N := by
          have ha := log2_add_const_le N c_proj
          have hb : Nat.log2 (c_proj + 2) + 1 ≤ (Nat.log2 (c_proj + 2) + 1) * L_N :=
            Nat.le_mul_of_pos_right _ hLN_pos
          nlinarith
        have h4 : 2 * Nat.log2 (N + c_proj + 2) + 1 ≤ (2 * (Nat.log2 (c_proj + 2) + 2) + 1) * L_N := by
          have : 1 ≤ L_N := hLN_pos
          nlinarith
        rw [h2] at h1
        calc (encNatList (profileParams U ns0 x0)).length
            ≤ (2 ^ k - 1) * (2 * Nat.log2 (N + c_proj + 2) + 1) := h1
          _ ≤ (2 ^ k - 1) * ((2 * (Nat.log2 (c_proj + 2) + 2) + 1) * L_N) :=
              Nat.mul_le_mul_left _ h4
          _ = c_P * L_N := by dsimp only [c_P]; ring
      have hS_pos : 1 ≤ S.ncard := Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hx0_mem hS_fin)
      have hlogS : Nat.log2 (S.ncard + 1) ≤ Nat.log2 S.ncard + 1 := by
        have hle : S.ncard + 1 ≤ 2 * S.ncard := by omega
        have h1 := log2_mono hle
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, mul_comm 2 S.ncard,
          Nat.log_mul_base (by omega) (by omega)] at h1
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
        exact h1
      have hN_le : N ≤ Nat.log2 S.ncard + c₁ * L_N := by
        rw [henc_x0] at hC_x0
        have hce : c_enum + 1 ≤ (c_enum + 2) * L_N :=
          le_trans (by omega) (Nat.le_mul_of_pos_right (c_enum + 2) hLN_pos)
        have hdist : c_P * L_N + (c_enum + 2) * L_N = c₁ * L_N := by dsimp only [c₁]; ring
        linarith
      have hS_lb : 2 ^ (N - c₁ * L_N) ≤ S.ncard := two_pow_le_of_sub_le_log2 hS_pos hN_le
      -- Bad sets: B(d), B_hist, B_x
      let B := badTuplesSet U 0 k c₀ ns0 x0 d
      let B_hist := {s : Str | C U s hist < N - d}
      let B_x := {s : Str | C U s (encodeTuple x) < N - d}
      have hB_fin : B.Finite := hS_fin.subset (fun _ h => h.1)
      have hBh := finite_and_ncard_C_lt U hist (N - d)
      have hBx := finite_and_ncard_C_lt U (encodeTuple x) (N - d)
      have hproj0 : ∀ (u : Fin (0 + k) → Str) (I : Finset (Fin (0 + k))),
          C0 U (subtuple u I) ≤ C0 U (encodeTuple u) + c_proj := by
        intro u I
        let u' : Fin k → Str := fun i => u (e.symm i)
        have henc' : encodeTuple u' = encodeTuple u := by
          unfold encodeTuple; congr 1
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp [u', e]
        have hsub' : subtuple u' (I.map e.toEmbedding) = subtuple u I := by
          unfold subtuple; congr 1
          have hsort : (I.map e.toEmbedding).sort (· ≤ ·) = (I.sort (· ≤ ·)).map e := by
            apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
            · exact Finset.pairwise_sort _ _
            · exact (Finset.pairwise_sort I (· ≤ ·)).map _ fun _ _ h => h
            · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
                ((Finset.sort_nodup _ _).map e.injective)]
              intro a; simp only [Finset.mem_sort, Finset.mem_map, List.mem_map, Equiv.coe_toEmbedding]
          rw [hsort, List.map_map]
          refine List.map_congr_left fun i _ => by simp [Function.comp, u']
        rw [← henc', ← hsub']
        exact hproj u' (I.map e.toEmbedding)
      have hB_mul : B.ncard * 2 ^ d ≤ 2 ^ (N + c₀ * L_N + (0 + k) + 1) := by
        simpa [B, henc_x0] using ncard_badTuples_mul_le U hr hc0_ge hproj0 ns0 x0 d
      have hBh_mul : B_hist.ncard * 2 ^ d ≤ 2 ^ N := by
        calc B_hist.ncard * 2 ^ d
            ≤ 2 ^ (N - d) * 2 ^ d := Nat.mul_le_mul_right _ (le_of_lt hBh.2)
          _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
      have hBx_mul : B_x.ncard * 2 ^ d ≤ 2 ^ N := by
        calc B_x.ncard * 2 ^ d
            ≤ 2 ^ (N - d) * 2 ^ d := Nat.mul_le_mul_right _ (le_of_lt hBx.2)
          _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
      have hsum_strict : (B.ncard + B_hist.ncard + B_x.ncard) * 2 ^ d < S.ncard * 2 ^ d := by
        have h1 : (B.ncard + B_hist.ncard + B_x.ncard) * 2 ^ d ≤
            3 * 2 ^ (N + c₀ * L_N + k + 1) := by
          have h2N : 2 ^ N ≤ 2 ^ (N + c₀ * L_N + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hB' : B.ncard * 2 ^ d ≤ 2 ^ (N + c₀ * L_N + k + 1) := by simpa using hB_mul
          linarith
        have h2 : 3 * 2 ^ (N + c₀ * L_N + k + 1) < 2 ^ (N + c₀ * L_N + k + 3) := by
          have hpow : 2 ^ (N + c₀ * L_N + k + 3) = 4 * 2 ^ (N + c₀ * L_N + k + 1) := by
            rw [show N + c₀ * L_N + k + 3 = (N + c₀ * L_N + k + 1) + 2 by omega, pow_add]; ring
          have : 0 < 2 ^ (N + c₀ * L_N + k + 1) := Nat.pos_of_ne_zero (by positivity)
          omega
        have h3 : 2 ^ (N + c₀ * L_N + k + 3) ≤ 2 ^ (N - c₁ * L_N) * 2 ^ d := by
          rw [← pow_add]
          apply Nat.pow_le_pow_right (by omega)
          have hc1N : c₁ * L_N ≤ N := by
            have : c₁ * L_N ≤ c_d * L_N := Nat.mul_le_mul_right L_N (by omega)
            omega
          have hd_eq : d = c_d * L_N := rfl
          have hdist : c_d * L_N = c₀ * L_N + c₁ * L_N + (k + 5) * L_N := by dsimp only [c_d]; ring
          have hk3 : k + 3 ≤ (k + 5) * L_N := le_trans (by omega) (Nat.le_mul_of_pos_right (k + 5) hLN_pos)
          omega
        have h4 : 2 ^ (N - c₁ * L_N) * 2 ^ d ≤ S.ncard * 2 ^ d := Nat.mul_le_mul_right _ hS_lb
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_trans h3 h4))
      have hcard_lt : (B ∪ B_hist ∪ B_x).ncard < S.ncard := by
        have hlt : B.ncard + B_hist.ncard + B_x.ncard < S.ncard :=
          Nat.lt_of_mul_lt_mul_right hsum_strict
        have hunion : (B ∪ B_hist ∪ B_x).ncard ≤ B.ncard + B_hist.ncard + B_x.ncard := by
          calc (B ∪ B_hist ∪ B_x).ncard
              ≤ (B ∪ B_hist).ncard + B_x.ncard := Set.ncard_union_le _ _
            _ ≤ B.ncard + B_hist.ncard + B_x.ncard :=
                Nat.add_le_add_right (Set.ncard_union_le _ _) _
        omega
      have hex_good : ∃ s ∈ S, s ∉ B ∪ B_hist ∪ B_x := by
        by_contra hall
        push Not at hall
        have hle := Set.ncard_le_ncard hall ((hB_fin.union hBh.1).union hBx.1)
        omega
      obtain ⟨s, hsS, hsNot⟩ := hex_good
      have hsNotB : s ∉ B := fun h => hsNot (Or.inl (Or.inl h))
      have hsNotBh : s ∉ B_hist := fun h => hsNot (Or.inl (Or.inr h))
      have hsNotBx : s ∉ B_x := fun h => hsNot (Or.inr h)
      obtain ⟨u0, rfl, _, hunc, hcond⟩ := hsS
      let u : Fin k → Str := fun i => u0 (e.symm i)
      have henc_u : encodeTuple u = encodeTuple u0 := by
        unfold encodeTuple; congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp [u, e]
      have hsub_u : ∀ I : Finset (Fin k),
          subtuple u I = subtuple u0 (I.map e.symm.toEmbedding) := by
        intro I
        unfold subtuple; congr 1
        have hsort : (I.map e.symm.toEmbedding).sort (· ≤ ·) = (I.sort (· ≤ ·)).map e.symm := by
          apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
          · exact Finset.pairwise_sort _ _
          · exact (Finset.pairwise_sort I (· ≤ ·)).map _ fun _ _ h => h
          · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
              ((Finset.sort_nodup _ _).map e.symm.injective)]
            intro a; simp only [Finset.mem_sort, Finset.mem_map, List.mem_map, Equiv.coe_toEmbedding]
        rw [hsort, List.map_map]
        refine List.map_congr_left fun i _ => by simp [Function.comp, u]
      have hC0_u_le : C0 U (encodeTuple u) ≤ N := by
        rw [henc_u, show N = C0 U (encodeTuple x0) by rw [henc_x0]]
        have huniv : (Finset.univ : Finset (Fin (0 + k))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        simpa [subtuple_univ] using hunc Finset.univ huniv
      refine ⟨u, ?_, ?_, ?_, hC0_u_le⟩
      · intro I hI
        let I0 := I.map e.symm.toEmbedding
        have hI0 : I0.Nonempty := Finset.Nonempty.map hI
        have hup : C0 U (subtuple u I) ≤ C0 U (subtuple x I) := by
          rw [hsub_u I, ← hsub_x0 I]; exact hunc I0 hI0
        have hlo : C0 U (subtuple x I) ≤ C0 U (subtuple u I) + d := by
          by_contra hlt
          apply hsNotB
          refine ⟨⟨u0, rfl, fun i => Fin.elim0 i, hunc, hcond⟩, u0, rfl, I0, hI0, ?_⟩
          rw [← hsub_u I, hsub_x0 I]; omega
        rw [abs_le]; omega
      · have hge : N - d ≤ C U (encodeTuple u) hist := by
          rw [henc_u]; exact Nat.le_of_not_lt hsNotBh
        omega
      · have hge : N - d ≤ C U (encodeTuple u) (encodeTuple x) := by
          rw [henc_u]; exact Nat.le_of_not_lt hsNotBx
        omega
  -- Build the m copies by induction on m
  have hbuild : ∀ t : ℕ, ∃ y : Fin t → (Fin k → Str),
      ∀ j : Fin t,
        (∀ I : Finset (Fin k), I.Nonempty →
          |(C0 U (subtuple (y j) I) : ℤ) - (C0 U (subtuple x I) : ℤ)| ≤ (d : ℕ)) ∧
        (let hist := encodeList (encodeTuple x :: (List.finRange j.1).map
            (fun i => encodeTuple (y ⟨i.1, lt_trans i.2 j.2⟩)))
         C0 U (encodeTuple (y j)) ≤ C U (encodeTuple (y j)) hist + d) ∧
        C0 U (encodeTuple (y j)) ≤ C U (encodeTuple (y j)) (encodeTuple x) + d ∧
        C0 U (encodeTuple (y j)) ≤ N := by
    intro t
    induction t with
    | zero => exact ⟨Fin.elim0, fun j => Fin.elim0 j⟩
    | succ t ih =>
      obtain ⟨yprev, hyprev⟩ := ih
      let hist_t := encodeList (encodeTuple x :: (List.finRange t).map (fun i => encodeTuple (yprev i)))
      obtain ⟨ut, hut_prof, hut_hist, hut_x, hut_N⟩ := hstep hist_t
      let ynext : Fin (t + 1) → (Fin k → Str) := Fin.snoc yprev ut
      refine ⟨ynext, fun j => ?_⟩
      by_cases hj : j.1 < t
      · have hcast : j = Fin.castSucc ⟨j.1, hj⟩ := by ext; rfl
        rw [hcast]
        have hyj : ynext (Fin.castSucc ⟨j.1, hj⟩) = yprev ⟨j.1, hj⟩ := Fin.snoc_castSucc _ _ _
        have hprev := hyprev ⟨j.1, hj⟩
        have hhist_eq :
            (List.finRange j.1).map (fun i => encodeTuple (ynext ⟨i.1, lt_trans i.2 (Fin.castSucc ⟨j.1, hj⟩).2⟩)) =
            (List.finRange j.1).map (fun i => encodeTuple (yprev ⟨i.1, lt_trans i.2 hj⟩)) := by
          refine List.map_congr_left fun i _ => ?_
          have hlt : i.1 < t := lt_trans i.2 hj
          have h1 : (⟨i.1, lt_trans i.2 (Fin.castSucc ⟨j.1, hj⟩).2⟩ : Fin (t + 1)) =
              Fin.castSucc ⟨i.1, hlt⟩ := by ext; rfl
          simp only [ynext]; rw [h1, Fin.snoc_castSucc]
        simpa only [hyj, Fin.val_castSucc, hhist_eq] using hprev
      · have hjeq : j = Fin.last t := by ext; simp; omega
        rw [hjeq]
        have hylast : ynext (Fin.last t) = ut := Fin.snoc_last _ _
        have hhist_eq :
            (List.finRange (Fin.last t).1).map (fun i => encodeTuple (ynext ⟨i.1, lt_trans i.2 (Fin.last t).2⟩)) =
            (List.finRange t).map (fun i => encodeTuple (yprev i)) := by
          simp only [Fin.val_last]
          refine List.map_congr_left fun i _ => ?_
          have h1 : (⟨i.1, lt_trans i.2 (Fin.last t).2⟩ : Fin (t + 1)) = Fin.castSucc i := by ext; rfl
          simp only [ynext]; rw [h1, Fin.snoc_castSucc]
        simpa only [hylast, hhist_eq] using ⟨hut_prof, hut_hist, hut_x, hut_N⟩
  obtain ⟨y, hy⟩ := hbuild m
  refine ⟨y, fun j => ?_⟩
  obtain ⟨hprof, hhist, hx_ind, hN_le⟩ := hy j
  have hd_le_Ck : d ≤ C_k * L_N := Nat.mul_le_mul_right L_N (by omega)
  have hLN_eq : L_N = Nat.log2 (N + 2) := rfl
  have hN_eq : N = C0 U (encodeTuple x) := rfl
  refine ⟨fun I hI => le_trans (hprof I hI) (by exact_mod_cast hd_le_Ck),
    le_trans hhist (by rw [← hLN_eq]; omega), ?_⟩
  -- Bound mutualInfo U (encodeTuple x) (encodeTuple (y j)) using Lemma 1 (hKL)
  have hkl := hKL (encodeTuple x) (encodeTuple (y j))
  have hpair_ub := hpair (encodeTuple x) (encodeTuple (y j))
  have hlog_pair : Nat.log2 (C0 U (pairStr (encodeTuple x) (encodeTuple (y j))) + 2) ≤
      (Nat.log2 (c_pair + 6) + 5) * L_N := by
    have h1 : C0 U (pairStr (encodeTuple x) (encodeTuple (y j))) + 2 ≤
        2 * N + 2 * L_N + c_pair + 2 := by rw [← hN_eq, ← hLN_eq] at hpair_ub; omega
    have h2 : 2 * N + 2 * L_N + c_pair + 2 ≤ 4 * (N + 2) + (c_pair + 2) := by
      have := log2_le_self (N + 2); omega
    have h3 : 4 * (N + 2) + (c_pair + 2) ≤ (c_pair + 6) * (N + 2) := by nlinarith
    have h4 := le_trans (log2_mono (le_trans h1 (le_trans h2 h3))) (log2_mul_le (c_pair + 6) (N + 2))
    have h5 : Nat.log2 (c_pair + 6) + 1 ≤ (Nat.log2 (c_pair + 6) + 1) * L_N :=
      Nat.le_mul_of_pos_right _ hLN_pos
    nlinarith
  have hkl_mul : c_KL * Nat.log2 (C0 U (pairStr (encodeTuple x) (encodeTuple (y j))) + 2) ≤
      c_KL * (Nat.log2 (c_pair + 6) + 5) * L_N := by
    calc c_KL * Nat.log2 (C0 U (pairStr (encodeTuple x) (encodeTuple (y j))) + 2)
        ≤ c_KL * ((Nat.log2 (c_pair + 6) + 5) * L_N) := Nat.mul_le_mul_left _ hlog_pair
      _ = c_KL * (Nat.log2 (c_pair + 6) + 5) * L_N := by ring
  unfold mutualInfo
  have hsum_le : d + c_KL * (Nat.log2 (c_pair + 6) + 5) * L_N ≤ C_k * L_N := by
    have : d + c_KL * (Nat.log2 (c_pair + 6) + 5) * L_N =
        (c_d + c_KL * (Nat.log2 (c_pair + 6) + 5)) * L_N := by dsimp only [d]; ring
    rw [this]
    exact Nat.mul_le_mul_right L_N (by omega)
  rw [← hLN_eq]
  omega

/-! ### Section 7B: Core Profile-Transport Engine, Question 5, Independent `m`-Tuples, and Corollaries -/

private def greedyCoverSteps (m k c₃ : ℕ) (params : List ℕ) : ℕ :=
  let n_tot := (params.take m).sum
  let N := (params.drop m).getD (2 ^ (m + k) - 2) 0
  let L_N := Nat.log2 (N + 2)
  n_tot * 2 ^ (c₃ * L_N)

private lemma primrec_greedyCoverSteps (m k c₃ : ℕ) : Primrec (greedyCoverSteps m k c₃) := by
  have hntot : Primrec fun params : List ℕ => (params.take m).sum :=
    primrec_list_sum.comp (Primrec.list_take.comp (Primrec.const m) Primrec.id)
  have hN : Primrec fun params : List ℕ => (params.drop m).getD (2 ^ (m + k) - 2) 0 :=
    (Primrec.list_getD 0).comp (Primrec.list_drop.comp (Primrec.const m) Primrec.id)
      (Primrec.const (2 ^ (m + k) - 2))
  have hLN : Primrec fun params : List ℕ => Nat.log2 ((params.drop m).getD (2 ^ (m + k) - 2) 0 + 2) :=
    primrec_log2.comp (Primrec.nat_add.comp hN (Primrec.const 2))
  exact Primrec.nat_mul.comp hntot
    (primrec₂_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const c₃) hLN))

private def greedyCoverAt (cU : Nat.Partrec.Code) (m k c₀ c₁ c₃ : ℕ)
    (pt : List ℕ × ℕ) : List ℕ :=
  greedyXorCover (pt.1.take m).sum (heavyAtStage cU m k c₀ c₁ pt.1 pt.2)
    (greedyCoverSteps m k c₃ pt.1)

private lemma primrec_greedyCoverAt (cU : Nat.Partrec.Code) (m k c₀ c₁ c₃ : ℕ) :
    Primrec (greedyCoverAt cU m k c₀ c₁ c₃) := by
  have hntot : Primrec fun pt : List ℕ × ℕ => (pt.1.take m).sum :=
    primrec_list_sum.comp (Primrec.list_take.comp (Primrec.const m) Primrec.fst)
  have hM : Primrec fun pt : List ℕ × ℕ => greedyCoverSteps m k c₃ pt.1 :=
    (primrec_greedyCoverSteps m k c₃).comp Primrec.fst
  have hA : Primrec fun pt : List ℕ × ℕ => heavyAtStage cU m k c₀ c₁ pt.1 pt.2 :=
    primrec₂_heavyAtStage cU m k c₀ c₁
  exact (primrec_greedyXorCover.comp ((hntot.pair hA).pair hM)).of_eq fun _ => rfl

private def evalGreedyShift (cU : Nat.Partrec.Code) (m k c₀ c₁ c₃ : ℕ)
    (ptj : (List ℕ × ℕ) × ℕ) : Str :=
  natToBits (ptj.1.1.take m).sum ((greedyCoverAt cU m k c₀ c₁ c₃ ptj.1).getD ptj.2 0)

private lemma primrec_evalGreedyShift (cU : Nat.Partrec.Code) (m k c₀ c₁ c₃ : ℕ) :
    Primrec (evalGreedyShift cU m k c₀ c₁ c₃) := by
  have hntot : Primrec fun q : (List ℕ × ℕ) × ℕ => (q.1.1.take m).sum :=
    primrec_list_sum.comp (Primrec.list_take.comp (Primrec.const m) (Primrec.fst.comp Primrec.fst))
  exact primrec₂_natToBits.comp hntot
    ((Primrec.list_getD 0).comp ((primrec_greedyCoverAt cU m k c₀ c₁ c₃).comp Primrec.fst) Primrec.snd)

/-- Helper: complexity of any greedy XOR shift `r_j*` computed from `(params, t*, j)`. -/
private lemma C0_greedy_shift_le (U : UniversalDecompressor) (cU : Nat.Partrec.Code)
    (m k c₀ c₁ c₃ : ℕ) :
    ∃ c_cov : ℕ, ∀ (params : List ℕ) (tstar j M : ℕ),
      params.length = m + (2 ^ (m + k) - 1) →
      tstar ∈ computeSnapshotStage cU m k c₀ c₁ c₃ params →
      let n_tot := (params.take m).sum
      let N := (params.drop m).getD (2 ^ (m + k) - 2) 0
      let L_N := Nat.log2 (N + 2)
      M = n_tot * 2 ^ (c₃ * L_N) →
      j < M →
      let Astar := heavyAtStage cU m k c₀ c₁ params tstar
      C0 U (natToBits n_tot ((greedyXorCover n_tot Astar M).getD j 0)) ≤
        (encNatList params).length + Nat.log2 (M + 1) + c_cov := by
  let arity := m + (2 ^ (m + k) - 1)
  let snapMap (q : List ℕ × Str) : Part ((List ℕ × ℕ) × ℕ) :=
    (computeSnapshotStage cU m k c₀ c₁ c₃ q.1).map fun tstar => ((q.1, tstar), strToNat q.2)
  have hsnapMap : Partrec snapMap :=
    ((partrec_computeSnapshotStage cU m k c₀ c₁ c₃).comp Computable.fst).map
      (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
        (primrec_strToNat.to_comp.comp (Computable.snd.comp Computable.fst))).to₂
  let V : Str → Str →. Str := fun p _ =>
    ((decNatList arity p : Part (List ℕ × Str)).bind snapMap).map
      (evalGreedyShift cU m k c₀ c₁ c₃)
  have hV : Partrec₂ V := by
    have h1 : Partrec fun p : Str =>
        ((decNatList arity p : Part (List ℕ × Str)).bind snapMap).map
          (evalGreedyShift cU m k c₀ c₁ c₃) :=
      (((primrec_decNatList arity).to_comp.ofOption).bind (hsnapMap.comp Computable.snd).to₂).map
        ((primrec_evalGreedyShift cU m k c₀ c₁ c₃).to_comp.comp Computable.snd).to₂
    exact (h1.comp Computable.fst).to₂
  obtain ⟨c_cov, hc_cov⟩ := C_le_of_partrec U V hV
  refine ⟨c_cov, fun params tstar j M hlen htstar => ?_⟩
  intro n_tot N L_N hM hj Astar
  have hmem : evalGreedyShift cU m k c₀ c₁ c₃ ((params, tstar), j) ∈
      V (encNatList params ++ natToStr j) [] := by
    have hdec : decNatList arity (encNatList params ++ natToStr j) = some (params, natToStr j) := by
      dsimp only [arity]; rw [← hlen]; exact decNatList_encNatList params (natToStr j)
    simp only [V, hdec, Part.coe_some, Part.bind_some, Part.mem_map_iff, snapMap]
    exact ⟨((params, tstar), j), ⟨tstar, htstar, by simp [strToNat_natToStr]⟩, rfl⟩
  have hC := hc_cov (encNatList params ++ natToStr j) [] _ hmem
  rw [List.length_append, natToStr_length] at hC
  have hlog : Nat.log2 (j + 1) ≤ Nat.log2 (M + 1) := log2_mono (by omega)
  have heq : evalGreedyShift cU m k c₀ c₁ c₃ ((params, tstar), j) =
      natToBits n_tot ((greedyXorCover n_tot Astar M).getD j 0) := by
    simp only [evalGreedyShift, greedyCoverAt, greedyCoverSteps, hM, n_tot, N, L_N, Astar]
  rw [heq] at hC
  exact le_trans hC (by omega)

/-- Helper: complexity of flattening an `m`-tuple and unflattening given lengths `ns`. -/
private lemma C0_flatten_equiv (U : UniversalDecompressor) (m : ℕ) :
    ∃ c_flat c_unflat : ℕ,
      (∀ p : Fin m → Str, C0 U ((List.ofFn p).flatten) ≤ C0 U (encodeTuple p) + c_flat) ∧
      (∀ (ns : Fin m → ℕ) (p : Fin m → Str),
        (∀ i : Fin m, (p i).length = ns i) →
        C0 U (encodeTuple p) ≤ C0 U ((List.ofFn p).flatten) + (encNatList (List.ofFn ns)).length + c_unflat) := by
  let fFlat : Str →. Str := fun s => (decodeList m s : Part (List Str)).map List.flatten
  have hfFlat : Partrec fFlat :=
    ((primrec_decodeList m).to_comp.ofOption).map (Primrec.list_flatten.to_comp.comp Computable.snd)
  obtain ⟨c_flat, hc_flat⟩ := C_comp_le U fFlat hfFlat
  let Vunflat : Str → Str →. Str := fun q _ =>
    (decNatList m q : Part (List ℕ × Str)).bind fun r =>
      (U.eval r.2 []).map fun flat => encodeList (splitFixed r.1 flat)
  have hVunflat : Partrec₂ Vunflat := by
    have h1 : Partrec fun q : Str =>
        (decNatList m q : Part (List ℕ × Str)).bind fun r =>
          (U.eval r.2 []).map fun flat => encodeList (splitFixed r.1 flat) := by
      refine ((primrec_decNatList m).to_comp.ofOption).bind ?_
      refine (U.partrec.comp (Computable.snd.comp Computable.snd) (Computable.const [])).map ?_
      exact (primrec_encodeList.comp (primrec₂_splitFixed.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to_comp
    exact (h1.comp Computable.fst).to₂
  obtain ⟨c_unflat, hc_unflat⟩ := C_le_of_partrec U Vunflat hVunflat
  refine ⟨c_flat, c_unflat, fun p => ?_, fun ns p hlen => ?_⟩
  · have hd : decodeList m (encodeTuple p) = some (List.ofFn p) := by
      simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn p)
    exact hc_flat (encodeTuple p) [] _ (by simp [fFlat, hd])
  · obtain ⟨q, hq_len, hq⟩ := exists_min_program U ((List.ofFn p).flatten) []
    have hsplit : splitFixed (List.ofFn ns) (List.ofFn p).flatten = List.ofFn p := by
      apply splitFixed_of_flatten (by simp)
      intro i hi
      have him : i < m := by simp at hi; exact hi
      simp [List.getD_eq_getElem?_getD, him, hlen ⟨i, him⟩]
    have hmem : encodeTuple p ∈ Vunflat (encNatList (List.ofFn ns) ++ q) [] := by
      have hlen_ns : (List.ofFn ns).length = m := List.length_ofFn
      have hdec : decNatList m (encNatList (List.ofFn ns) ++ q) = some (List.ofFn ns, q) := by
        simpa [hlen_ns] using decNatList_encNatList (List.ofFn ns) q
      simp only [Vunflat, hdec, Part.coe_some, Part.bind_some, Part.mem_map_iff]
      exact ⟨(List.ofFn p).flatten, hq, by rw [hsplit]; rfl⟩
    have hC := hc_unflat (encNatList (List.ofFn ns) ++ q) [] (encodeTuple p) hmem
    rw [List.length_append, hq_len] at hC
    unfold C0 at *
    omega

/-- Helper (Case A): replacing the first `m` coordinates of an `(m+k)`-tuple by any `p : Fin m → Str`
perturbs every sub-tuple complexity by at most `C0(p) + 2*log2(C0(p) + 2) + c_rep`. -/
private lemma C0_replace_prefix_le (U : UniversalDecompressor) (m k : ℕ) :
    ∃ c_rep : ℕ, ∀ (pStar p : Fin m → Str) (yStar : Fin k → Str) (I : Finset (Fin (m + k))),
      C0 U (subtuple (Fin.append p yStar) I) ≤
        C0 U (subtuple (Fin.append pStar yStar) I) +
          C0 U (encodeTuple p) + 2 * Nat.log2 (C0 U (encodeTuple p) + 2) + c_rep := by
  let r := m + k
  have hmask : ∀ mask : ℕ, ∃ c : ℕ,
      ∀ (pStar p : Fin m → Str) (yStar : Fin k → Str) (I : Finset (Fin r)),
      maskOfFinset I = mask →
      C0 U (subtuple (Fin.append p yStar) I) ≤
        C0 U (subtuple (Fin.append pStar yStar) I) +
          C0 U (encodeTuple p) + 2 * Nat.log2 (C0 U (encodeTuple p) + 2) + c := by
    intro mask
    let idxs := (List.range r).filter (fun i => mask.testBit i)
    let lenI := idxs.length
    let repSub (lp lI : List Str) : Str :=
      encodeList ((List.range lenI).map fun j =>
        let orig := idxs.getD j 0
        if orig < m then lp.getD orig [] else lI.getD j [])
    have hPrimRep : Primrec₂ repSub := by
      have horig : Primrec fun j : ℕ => idxs.getD j 0 :=
        (Primrec.list_getD 0).comp (Primrec.const idxs) Primrec.id
      have hmap : Primrec fun a : List Str × List Str =>
          (List.range lenI).map fun j =>
            if idxs.getD j 0 < m then a.1.getD (idxs.getD j 0) [] else a.2.getD j [] := by
        refine Primrec.list_map (Primrec.const (List.range lenI)) ?_
        have hlt : PrimrecPred fun z : (List Str × List Str) × ℕ => idxs.getD z.2 0 < m :=
          Primrec.nat_lt.comp (horig.comp Primrec.snd) (Primrec.const m)
        exact Primrec.ite hlt
          ((Primrec.list_getD ([] : Str)).comp (Primrec.fst.comp Primrec.fst) (horig.comp Primrec.snd))
          ((Primrec.list_getD ([] : Str)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      exact primrec_encodeList.comp hmap
    let evalBoth (ab : Str × Str) : Part (Str × Str) :=
      (U.eval ab.1 []).bind fun sp => (U.eval ab.2 []).map fun sI => (sp, sI)
    have hevalBoth : Partrec evalBoth :=
      (U.partrec.comp Computable.fst (Computable.const [])).bind
        ((U.partrec.comp (Computable.snd.comp Computable.fst) (Computable.const [])).map
          ((Computable.snd.comp Computable.fst).pair Computable.snd))
    let finishRep (ss : Str × Str) : Option Str :=
      (decodeList m ss.1).bind fun lp =>
        (decodeList lenI ss.2).map fun lI => repSub lp lI
    have hfinish : Primrec finishRep := by
      refine Primrec.option_bind ((primrec_decodeList m).comp Primrec.fst) ?_
      refine Primrec.option_map ((primrec_decodeList lenI).comp (Primrec.snd.comp Primrec.fst)) ?_
      exact hPrimRep.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    let V : Str → Str →. Str := fun q _ =>
      ((decStr q : Part (Str × Str)).bind evalBoth).bind fun ss => (finishRep ss : Part Str)
    have hV : Partrec₂ V := by
      have h1 : Partrec fun q : Str =>
          ((decStr q : Part (Str × Str)).bind evalBoth).bind fun ss => (finishRep ss : Part Str) :=
        ((primrec_decStr.to_comp.ofOption).bind (hevalBoth.comp Computable.snd).to₂).bind
          (hfinish.to_comp.ofOption.comp Computable.snd).to₂
      exact (h1.comp Computable.fst).to₂
    obtain ⟨c, hc⟩ := C_le_of_partrec U V hV
    refine ⟨c + 1, fun pStar p yStar I hmaskEq => ?_⟩
    obtain ⟨qp, hqp_len, hqp⟩ := exists_min_program U (encodeTuple p) []
    obtain ⟨qI, hqI_len, hqI⟩ := exists_min_program U (subtuple (Fin.append pStar yStar) I) []
    have hrep_eq : repSub (List.ofFn p)
        (idxs.map fun i => (List.ofFn (Fin.append pStar yStar)).getD i []) =
        subtuple (Fin.append p yStar) I := by
      rw [← subtupleList_ofFn (Fin.append p yStar) I, hmaskEq]
      unfold repSub subtupleList
      apply congrArg encodeList
      rw [List.length_ofFn]
      apply List.ext_getElem
      · simp [idxs, lenI, r]
      · intro j hj1 hj2
        simp only [List.length_map, List.length_range] at hj1
        have hj_idx : j < idxs.length := hj1
        have horig_lt : idxs[j] < m + k := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hj_idx)).1
        have hlen_ps : idxs[j] < (List.ofFn (Fin.append pStar yStar)).length := by simpa using horig_lt
        have hlen_py : idxs[j] < (List.ofFn (Fin.append p yStar)).length := by simpa using horig_lt
        have hidx_eq : (List.filter (fun i => mask.testBit i) (List.range (m + k)))[j]'(by simpa [idxs, r] using hj_idx) =
            idxs[j] := rfl
        simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj_idx, Option.getD_some,
          List.getElem?_map, hidx_eq, List.getElem?_eq_getElem hlen_ps, List.getElem?_eq_getElem hlen_py,
          List.getElem_ofFn, Option.map_some]
        by_cases hm : idxs[j] < m
        · have hlen_p : idxs[j] < (List.ofFn p).length := by simpa using hm
          simp only [hm, ↓reduceIte, List.getElem?_eq_getElem hlen_p, List.getElem_ofFn, Option.getD_some]
          have : (⟨idxs[j], horig_lt⟩ : Fin (m + k)) = Fin.castAdd k ⟨idxs[j], hm⟩ := by ext; rfl
          rw [this, Fin.append_left]
        · simp only [hm, ↓reduceIte]
          have hsub : idxs[j] - m < k := by omega
          have : (⟨idxs[j], horig_lt⟩ : Fin (m + k)) = Fin.natAdd m ⟨idxs[j] - m, hsub⟩ := by
            ext; simp; omega
          rw [this, Fin.append_right, Fin.append_right]
    have hmem : subtuple (Fin.append p yStar) I ∈ V (encStr qp ++ qI) [] := by
      have hsubI_eq : subtuple (Fin.append pStar yStar) I =
          encodeList (idxs.map fun i => (List.ofFn (Fin.append pStar yStar)).getD i []) := by
        rw [← subtupleList_ofFn _ I, hmaskEq]; simp [subtupleList, idxs, r]
      have hd1 : decodeList m (encodeTuple p) = some (List.ofFn p) := by
        simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn p)
      have hd2 : decodeList lenI (subtuple (Fin.append pStar yStar) I) =
          some (idxs.map fun i => (List.ofFn (Fin.append pStar yStar)).getD i []) := by
        rw [hsubI_eq]
        have hlen_m : (idxs.map fun i => (List.ofFn (Fin.append pStar yStar)).getD i []).length = lenI := by
          simp [lenI]
        rw [← hlen_m]; exact decodeList_encodeList _
      simp only [V, decStr_encStr, Part.coe_some, Part.bind_some, Part.mem_bind_iff]
      refine ⟨(encodeTuple p, subtuple (Fin.append pStar yStar) I), ?_, ?_⟩
      · simp only [evalBoth, Part.mem_bind_iff, Part.mem_map_iff]
        exact ⟨encodeTuple p, hqp, subtuple (Fin.append pStar yStar) I, hqI, rfl⟩
      · simp only [finishRep, hd1, hd2, Option.bind_some, Option.map_some, hrep_eq, Part.coe_some,
          Part.mem_some_iff]
    have hC := hc (encStr qp ++ qI) [] _ hmem
    rw [List.length_append] at hC
    have hlen_qp := encStr_length_le qp
    unfold C0
    rw [hqp_len] at hlen_qp
    rw [hqI_len] at hC
    omega
  have hfin : ∀ s : Finset ℕ, ∃ c : ℕ, ∀ mask ∈ s,
      ∀ (pStar p : Fin m → Str) (yStar : Fin k → Str) (I : Finset (Fin r)),
      maskOfFinset I = mask →
      C0 U (subtuple (Fin.append p yStar) I) ≤
        C0 U (subtuple (Fin.append pStar yStar) I) +
          C0 U (encodeTuple p) + 2 * Nat.log2 (C0 U (encodeTuple p) + 2) + c := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a s' _ ih =>
      obtain ⟨c1, hc1⟩ := hmask a
      obtain ⟨c2, hc2⟩ := ih
      refine ⟨max c1 c2, fun mask hm pStar p yStar I heq => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact le_trans (hc1 pStar p yStar I heq) (by omega)
      · exact le_trans (hc2 mask hm' pStar p yStar I heq) (by omega)
  obtain ⟨c_rep, hc⟩ := hfin (Finset.range (2 ^ r))
  exact ⟨c_rep, fun pStar p yStar I =>
    hc (maskOfFinset I) (Finset.mem_range.mpr (maskOfFinset_lt I)) pStar p yStar I rfl⟩

/-- Helper (Step 0 for `m` coordinates): replacing `m` strings `x` by their canonical shortest
programs `p` (of lengths `ns i = C0 U (x i)`) perturbs every sub-tuple complexity by at most
`m * (2*log2(max_n + 2) + 1) + c`. -/
private lemma C0_step0_m_tuples (U : UniversalDecompressor) (m k : ℕ) :
    ∃ c_u c_sim_m c_first_m : ℕ,
      ∀ x : Fin m → Str, ∃ p : Fin m → Str,
        (∀ i : Fin m, (p i).length = C0 U (x i)) ∧
        (∀ i : Fin m, x i ∈ U.eval (p i) []) ∧
        (∀ i : Fin m, C0 U (x i) ≤ C0 U (p i) + c_u ∧ C0 U (p i) ≤ C0 U (x i) + c_u) ∧
        (∀ (v : Fin k → Str) (I : Finset (Fin (m + k))),
          C0 U (subtuple (Fin.append x v) I) ≤ C0 U (subtuple (Fin.append p v) I) + c_sim_m ∧
          C0 U (subtuple (Fin.append p v) I) ≤
            C0 U (subtuple (Fin.append x v) I) +
              (encNatList (List.ofFn (fun i => C0 U (x i)))).length + c_first_m) := by
  obtain ⟨cU, hcU⟩ := exists_code_of_universal U
  obtain ⟨c_id, hc_id⟩ := C_le_length_add U
  obtain ⟨c_sim, hc_sim⟩ := C0_sim_le U
  let r := m + k
  -- Prove fixed-length list map computability by induction on the length `n`
  have hmap_fixed : ∀ {α β : Type} [Primcodable α] [Primcodable β] (f : α →. β),
      Partrec f → ∀ n : ℕ, ∃ g : List α →. List β, Partrec g ∧
        ∀ (l : List α) (l' : List β) (hl : l.length = n) (hl' : l'.length = n),
          (∀ i (hi : i < n), l'[i]'(hl'.symm ▸ hi) ∈ f (l[i]'(hl.symm ▸ hi))) → l' ∈ g l := by
    intro α β _ _ f hf n
    induction n with
    | zero =>
      refine ⟨fun _ => Part.some [], (Computable.const ([] : List β)).partrec, fun l l' hl hl' _ => ?_⟩
      rw [List.eq_nil_of_length_eq_zero hl']
      exact Part.mem_some []
    | succ n ih =>
      obtain ⟨g, hg, hgspec⟩ := ih
      let g' : List α →. List β := fun l =>
        (l.head? : Part α).bind fun a =>
          (f a).bind fun b =>
            (g l.tail).map fun bs => b :: bs
      have hg' : Partrec g' := by
        have hhead : Partrec fun l : List α => (l.head? : Part α) :=
          Primrec.list_head?.to_comp.ofOption
        have hstep1 : Partrec fun l : List α => (l.head? : Part α).bind fun a => (f a).map fun b => (l.tail, b) :=
          hhead.bind ((hf.comp Computable.snd).map
            ((Primrec.list_tail.to_comp.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))
        have hstep2 : Partrec fun l : List α =>
            ((l.head? : Part α).bind fun a => (f a).map fun b => (l.tail, b)).bind fun p =>
              (g p.1).map fun bs => p.2 :: bs :=
          hstep1.bind ((hg.comp (Computable.fst.comp Computable.snd)).map
            (Computable.list_cons.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd))
        refine hstep2.of_eq fun l => Part.ext fun res => ?_
        simp only [g', Part.mem_bind_iff, Part.mem_map_iff]
        constructor
        · rintro ⟨⟨tl, b⟩, ⟨a, ha, b', hb', hp⟩, bs, hbs, rfl⟩
          simp only [Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          exact ⟨a, ha, b', hb', bs, hbs, rfl⟩
        · rintro ⟨a, ha, b, hb, bs, hbs, rfl⟩
          exact ⟨(l.tail, b), ⟨a, ha, b, hb, rfl⟩, bs, hbs, rfl⟩
      refine ⟨g', hg', fun l l' hl hl' hall => ?_⟩
      cases l with
      | nil => simp at hl
      | cons a as =>
        cases l' with
        | nil => simp at hl'
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hl hl'
          simp only [g', List.head?_cons, Part.coe_some, Part.bind_some, List.tail_cons,
            Part.mem_bind_iff, Part.mem_map_iff]
          refine ⟨b, ?_, bs, ?_, rfl⟩
          · simpa using hall 0 (by omega)
          · exact hgspec as bs hl hl' fun i hi => by simpa using hall (i + 1) (by omega)
  -- Now for each fixed mask, build both machines (p -> x and x -> p)!
  have hmask : ∀ mask : ℕ, ∃ c1 c2 : ℕ,
      ∀ (x p : Fin m → Str),
        (∀ i : Fin m, (p i).length = C0 U (x i)) →
        (∀ i : Fin m, x i ∈ U.eval (p i) []) →
        (∀ i : Fin m, p i ∈ firstProgSearch cU (C0 U (x i)) (x i)) →
        ∀ (v : Fin k → Str) (I : Finset (Fin r)), maskOfFinset I = mask →
          C0 U (subtuple (Fin.append x v) I) ≤ C0 U (subtuple (Fin.append p v) I) + c1 ∧
          C0 U (subtuple (Fin.append p v) I) ≤
            C0 U (subtuple (Fin.append x v) I) +
              (encNatList (List.ofFn (fun i => C0 U (x i)))).length + c2 := by
    intro mask
    let idxs := (List.range r).filter (fun i => mask.testBit i)
    let lenI := idxs.length
    -- Machine 1 (p -> x): map (orig, s) ↦ if orig < m then U.eval s [] else Part.some s
    let fSim (os : ℕ × Str) : Part Str :=
      if os.1 < m then U.eval os.2 [] else Part.some os.2
    have hfSim : Partrec fSim := by
      have ho : Primrec fun os : ℕ × Str => if os.1 < m then some os.2 else none :=
        Primrec.ite (Primrec.nat_lt.comp Primrec.fst (Primrec.const m))
          (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
      refine (Partrec.optionCasesOn_right ho.to_comp Computable.snd
        (U.partrec.comp Computable.snd (Computable.const [])).to₂).of_eq fun os => ?_
      by_cases h : os.1 < m <;> simp [fSim, h]
    obtain ⟨gSim, hgSim, hgSim_spec⟩ := hmap_fixed fSim hfSim lenI
    let Fsim : Str →. Str := fun s =>
      (decodeList lenI s : Part (List Str)).bind fun lI =>
        (gSim (List.zip idxs lI)).map encodeList
    have hFsim : Partrec Fsim := by
      have hzip : Primrec (fun lI : List Str => List.zip idxs lI) := by
        have h : ∀ lI : List Str, List.zip idxs lI =
            (List.range (min idxs.length lI.length)).map fun j => (idxs.getD j 0, lI.getD j []) := by
          intro lI; apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.length_zip, lt_min_iff] at hj1
            simp [List.getD_eq_getElem?_getD, hj1.1, hj1.2]
        refine (Primrec.list_map
          (Primrec.list_range.comp (Primrec.nat_min.comp (Primrec.const idxs.length) Primrec.list_length))
          (((Primrec.list_getD 0).comp (Primrec.const idxs) Primrec.snd).pair
            ((Primrec.list_getD ([] : Str)).comp Primrec.fst Primrec.snd)).to₂).of_eq fun lI => (h lI).symm
      exact ((primrec_decodeList lenI).to_comp.ofOption).bind
        ((hgSim.comp (hzip.to_comp.comp Computable.snd)).map (primrec_encodeList.to_comp.comp Computable.snd))
    obtain ⟨c1, hc1⟩ := C_comp_le U Fsim hFsim
    -- Machine 2 (x -> p): map (orig, (n, s)) ↦ if orig < m then firstProgSearch cU n s else Part.some s
    let fFirst (ons : ℕ × ℕ × Str) : Part Str :=
      if ons.1 < m then firstProgSearch cU ons.2.1 ons.2.2 else Part.some ons.2.2
    have hfFirst : Partrec fFirst := by
      have ho : Primrec fun ons : ℕ × ℕ × Str => if ons.1 < m then some ons.2 else none :=
        Primrec.ite (Primrec.nat_lt.comp Primrec.fst (Primrec.const m))
          (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
      refine (Partrec.optionCasesOn_right ho.to_comp (Computable.snd.comp Computable.snd)
        ((partrec_firstProgSearch cU).comp (Computable.fst.comp Computable.snd)
          (Computable.snd.comp Computable.snd)).to₂).of_eq fun ons => ?_
      by_cases h : ons.1 < m <;> simp [fFirst, h]
    obtain ⟨gFirst, hgFirst, hgFirst_spec⟩ := hmap_fixed fFirst hfFirst lenI
    let prepFirst (nsl : List ℕ × List Str) : List (ℕ × ℕ × Str) :=
      (List.range lenI).map fun j =>
        let orig := idxs.getD j 0
        (orig, nsl.1.getD orig 0, nsl.2.getD j [])
    have hPrimPrep : Primrec prepFirst := by
      have horig : Primrec fun j : ℕ => idxs.getD j 0 :=
        (Primrec.list_getD 0).comp (Primrec.const idxs) Primrec.id
      refine Primrec.list_map (Primrec.const (List.range lenI)) ?_
      exact (horig.comp Primrec.snd).pair
        (((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) (horig.comp Primrec.snd)).pair
          ((Primrec.list_getD ([] : Str)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
    let midF (a : List ℕ × Str) : Part (List ℕ × List Str) :=
      (U.eval a.2 []).bind fun sI =>
        (decodeList lenI sI : Part (List Str)).map fun lI => (a.1, lI)
    let Vfirst : Str → Str →. Str := fun q _ =>
      ((decNatList m q : Part (List ℕ × Str)).bind midF).bind fun nsl =>
        (gFirst (prepFirst nsl)).map encodeList
    have hVfirst : Partrec₂ Vfirst := by
      have hmid : Partrec midF :=
        (U.partrec.comp Computable.snd (Computable.const [])).bind
          (((primrec_decodeList lenI).to_comp.ofOption.comp Computable.snd).map
            ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))
      have h1 : Partrec fun q : Str =>
          ((decNatList m q : Part (List ℕ × Str)).bind midF).bind fun nsl =>
            (gFirst (prepFirst nsl)).map encodeList :=
        (((primrec_decNatList m).to_comp.ofOption).bind (hmid.comp Computable.snd).to₂).bind
          ((hgFirst.comp (hPrimPrep.to_comp.comp Computable.snd)).map
            (primrec_encodeList.to_comp.comp Computable.snd).to₂).to₂
      exact (h1.comp Computable.fst).to₂
    obtain ⟨c2, hc2⟩ := C_le_of_partrec U Vfirst hVfirst
    refine ⟨c1, c2, fun x p hp_len hp_eval hp_search v I hmaskEq => ?_⟩
    let lP := idxs.map fun i => (List.ofFn (Fin.append p v)).getD i []
    let lX := idxs.map fun i => (List.ofFn (Fin.append x v)).getD i []
    have hget_append : ∀ (a : Fin m → Str) (b : Fin k → Str) (i : ℕ) (hi : i < m + k),
        (List.ofFn (Fin.append a b)).getD i [] = Fin.append a b ⟨i, hi⟩ := by
      intro a b i hi
      have hlen_ab : i < (List.ofFn (Fin.append a b)).length := by simpa using hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_ab, Option.getD_some,
        List.getElem_ofFn]
    have hsubP : subtuple (Fin.append p v) I = encodeList lP := by
      rw [← subtupleList_ofFn _ I, hmaskEq]; simp [subtupleList, idxs, lP, r]
    have hsubX : subtuple (Fin.append x v) I = encodeList lX := by
      rw [← subtupleList_ofFn _ I, hmaskEq]; simp [subtupleList, idxs, lX, r]
    have hlenP : lP.length = lenI := by simp [lP, lenI]
    have hlenX : lX.length = lenI := by simp [lX, lenI]
    constructor
    · -- C0(x, v)_I ≤ C0(p, v)_I + c1
      have hmem : subtuple (Fin.append x v) I ∈ Fsim (subtuple (Fin.append p v) I) := by
        have hd : decodeList lenI (subtuple (Fin.append p v) I) = some lP := by
          rw [hsubP]; simpa [hlenP] using decodeList_encodeList lP
        simp only [Fsim, hd, Part.coe_some, Part.bind_some, Part.mem_map_iff]
        refine ⟨lX, ?_, hsubX.symm⟩
        apply hgSim_spec (List.zip idxs lP) lX (by simp [hlenP, lenI]) hlenX
        intro j hj
        have horig_lt : idxs[j] < m + k := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hj)).1
        have hzip_j : (List.zip idxs lP)[j]'(by simp [hlenP, lenI, hj]) =
            (idxs[j], (Fin.append p v) ⟨idxs[j], horig_lt⟩) := by
          simp only [List.getElem_zip, lP, List.getElem_map, hget_append p v _ horig_lt]
        have hlX_j : lX[j]'(by omega) = (Fin.append x v) ⟨idxs[j], horig_lt⟩ := by
          simp only [lX, List.getElem_map, hget_append x v _ horig_lt]
        rw [hzip_j, hlX_j]
        unfold fSim
        by_cases hm : idxs[j] < m
        · simp only [hm, ↓reduceIte]
          have h1 : (⟨idxs[j], horig_lt⟩ : Fin (m + k)) = Fin.castAdd k ⟨idxs[j], hm⟩ := by ext; rfl
          rw [h1, Fin.append_left, Fin.append_left]
          exact hp_eval ⟨idxs[j], hm⟩
        · simp only [hm, ↓reduceIte]
          have hsub : idxs[j] - m < k := by omega
          have h1 : (⟨idxs[j], horig_lt⟩ : Fin (m + k)) = Fin.natAdd m ⟨idxs[j] - m, hsub⟩ := by
            ext; simp; omega
          rw [h1, Fin.append_right, Fin.append_right]
          exact Part.mem_some _
      exact hc1 _ [] _ hmem
    · -- C0(p, v)_I ≤ C0(x, v)_I + (encNatList ns).length + c2
      let ns := fun i : Fin m => C0 U (x i)
      obtain ⟨q, hq_len, hq⟩ := exists_min_program U (subtuple (Fin.append x v) I) []
      have hmem : subtuple (Fin.append p v) I ∈ Vfirst (encNatList (List.ofFn ns) ++ q) [] := by
        have hlen_ns : (List.ofFn ns).length = m := List.length_ofFn
        have hdec : decNatList m (encNatList (List.ofFn ns) ++ q) = some (List.ofFn ns, q) := by
          simpa [hlen_ns] using decNatList_encNatList (List.ofFn ns) q
        have hd : decodeList lenI (subtuple (Fin.append x v) I) = some lX := by
          rw [hsubX]; simpa [hlenX] using decodeList_encodeList lX
        simp only [Vfirst, midF, hdec, Part.coe_some, Part.bind_some, Part.mem_bind_iff, Part.mem_map_iff]
        refine ⟨(List.ofFn ns, lX), ?_, lP, ?_, hsubP.symm⟩
        · refine ⟨subtuple (Fin.append x v) I, hq, ?_⟩
          simp [hd]
        · apply hgFirst_spec (prepFirst (List.ofFn ns, lX)) lP (by simp [prepFirst]) hlenP
          intro j hj
          have horig_lt : idxs[j] < m + k := List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hj)).1
          have hidx_getD : idxs.getD j 0 = idxs[j] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          have hlX_getD : lX.getD j [] = Fin.append x v ⟨idxs[j], horig_lt⟩ := by
            have hlj : j < lX.length := by omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlj, Option.getD_some]
            simp only [lX, List.getElem_map, hget_append x v _ horig_lt]
          have hprep_j : (prepFirst (List.ofFn ns, lX))[j]'(by simp [prepFirst, hj]) =
              (idxs[j], (List.ofFn ns).getD (idxs[j]) 0, (Fin.append x v) ⟨idxs[j], horig_lt⟩) := by
            simp only [prepFirst, List.getElem_map, List.getElem_range, hidx_getD, hlX_getD]
          have hlP_j : lP[j]'(by omega) = (Fin.append p v) ⟨idxs[j], horig_lt⟩ := by
            simp only [lP, List.getElem_map, hget_append p v _ horig_lt]
          rw [hprep_j, hlP_j]
          unfold fFirst
          by_cases hm : idxs[j] < m
          · simp only [hm, ↓reduceIte]
            have h1 : (⟨idxs[j], horig_lt⟩ : Fin (m + k)) = Fin.castAdd k ⟨idxs[j], hm⟩ := by ext; rfl
            have hns_j : (List.ofFn ns).getD (idxs[j]) 0 = C0 U (x ⟨idxs[j], hm⟩) := by
              simp [List.getD_eq_getElem?_getD, hm, ns]
            rw [h1, Fin.append_left, Fin.append_left, hns_j]
            exact hp_search ⟨idxs[j], hm⟩
          · simp only [hm, ↓reduceIte]
            have hsub : idxs[j] - m < k := by omega
            have h1 : (⟨idxs[j], horig_lt⟩ : Fin (m + k)) = Fin.natAdd m ⟨idxs[j] - m, hsub⟩ := by
              ext; simp; omega
            rw [h1, Fin.append_right, Fin.append_right]
            exact Part.mem_some _
      have hC := hc2 (encNatList (List.ofFn ns) ++ q) [] _ hmem
      rw [List.length_append, hq_len] at hC
      dsimp only [ns] at hC
      unfold C0 at hC ⊢
      omega
  have hfin : ∀ s : Finset ℕ, ∃ c1 c2 : ℕ, ∀ mask ∈ s,
      ∀ (x p : Fin m → Str),
        (∀ i : Fin m, (p i).length = C0 U (x i)) →
        (∀ i : Fin m, x i ∈ U.eval (p i) []) →
        (∀ i : Fin m, p i ∈ firstProgSearch cU (C0 U (x i)) (x i)) →
        ∀ (v : Fin k → Str) (I : Finset (Fin r)), maskOfFinset I = mask →
          C0 U (subtuple (Fin.append x v) I) ≤ C0 U (subtuple (Fin.append p v) I) + c1 ∧
          C0 U (subtuple (Fin.append p v) I) ≤
            C0 U (subtuple (Fin.append x v) I) +
              (encNatList (List.ofFn (fun i => C0 U (x i)))).length + c2 := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, 0, by simp⟩
    | insert a s' _ ih =>
      obtain ⟨c1a, c2a, ha⟩ := hmask a
      obtain ⟨c1b, c2b, hb⟩ := ih
      refine ⟨max c1a c1b, max c2a c2b, fun mask hm x p h1 h2 h3 v I heq => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · have ⟨u1, u2⟩ := ha x p h1 h2 h3 v I heq
        exact ⟨le_trans u1 (by omega), le_trans u2 (by omega)⟩
      · have ⟨u1, u2⟩ := hb mask hm' x p h1 h2 h3 v I heq
        exact ⟨le_trans u1 (by omega), le_trans u2 (by omega)⟩
  obtain ⟨c_sim_m, c_first_m, hbound⟩ := hfin (Finset.range (2 ^ r))
  refine ⟨max c_id c_sim, c_sim_m, c_first_m, fun x => ?_⟩
  have hex : ∀ i : Fin m, ∃ p : Str,
      p ∈ firstProgSearch cU (C0 U (x i)) (x i) ∧ p.length = C0 U (x i) ∧ x i ∈ U.eval p [] :=
    fun i => firstProgSearch_spec hcU (x i)
  -- Build p : Fin m → Str by finite induction on m
  have htuple : ∀ t : ℕ, (ht : t ≤ m) → ∃ p : Fin t → Str,
      ∀ i : Fin t,
        p i ∈ firstProgSearch cU (C0 U (x ⟨i.1, lt_of_lt_of_le i.2 ht⟩)) (x ⟨i.1, lt_of_lt_of_le i.2 ht⟩) ∧
        (p i).length = C0 U (x ⟨i.1, lt_of_lt_of_le i.2 ht⟩) ∧
        x ⟨i.1, lt_of_lt_of_le i.2 ht⟩ ∈ U.eval (p i) [] := by
    intro t
    induction t with
    | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ t ih =>
      intro ht
      obtain ⟨pprev, hpprev⟩ := ih (by omega)
      obtain ⟨pt, hpt1, hpt2, hpt3⟩ := hex ⟨t, by omega⟩
      refine ⟨Fin.snoc pprev pt, fun i => ?_⟩
      by_cases hi : i.1 < t
      · have hcast : i = Fin.castSucc ⟨i.1, hi⟩ := by ext; rfl
        rw [hcast, Fin.snoc_castSucc]
        exact hpprev ⟨i.1, hi⟩
      · have hlast : i = Fin.last t := by ext; simp; omega
        rw [hlast, Fin.snoc_last]
        exact ⟨hpt1, hpt2, hpt3⟩
  obtain ⟨p, hp⟩ := htuple m le_rfl
  refine ⟨p, fun i => (hp i).2.1, fun i => (hp i).2.2, fun i => ⟨?_, ?_⟩, fun v I => ?_⟩
  · have := hc_sim (p i) (x i) (hp i).2.2; omega
  · have hpi : (p i).length = C0 U (x i) := (hp i).2.1
    have h1 := hc_id (p i) []
    rw [hpi] at h1
    change C0 U (p i) ≤ C0 U (x i) + c_id at h1
    omega
  · exact hbound (maskOfFinset I) (Finset.mem_range.mpr (maskOfFinset_lt I))
      x p (fun i => (hp i).2.1) (fun i => (hp i).2.2) (fun i => (hp i).1) v I rfl

/-- Disjoint heavy-fiber packing bound: if every `w ∈ Astar` has fiber size `≥ L` inside
`stageSP`, then `|{natToBits n_tot w : w ∈ Astar, fiber(w) ⊆ B}| * L ≤ |B|`. -/
private lemma badSet_mul_L_le (cU : Nat.Partrec.Code) (m k c₀ c₁ : ℕ)
    (params : List ℕ) (tstar n_tot N L : ℕ) (B : Set Str) (hB_fin : B.Finite)
    (hntot_param : (params.take m).sum = n_tot)
    (hN_param : (params.drop m).getD (2 ^ (m + k) - 2) 0 = N)
    (hL_eq : L = 2 ^ (N - (n_tot + (c₁ + 2) * Nat.log2 (N + 2)))) :
    let Astar := heavyAtStage cU m k c₀ c₁ params tstar
    let BadSet : Set Str :=
      {s : Str | ∃ w ∈ Astar, natToBits n_tot w = s ∧
        ∀ z ∈ fiberAtStage cU m k c₀ params tstar w, natToStr z ∈ B}
    BadSet.Finite ∧ BadSet.ncard * L ≤ B.ncard := by
  classical
  intro Astar BadSet
  have hAstar_lt : ∀ a ∈ Astar, a < 2 ^ n_tot := by
    intro a ha
    simp only [Astar, heavyAtStage, hntot_param, List.mem_filter, List.mem_range] at ha
    exact ha.1
  have hBad_fin : BadSet.Finite := by
    have hsub : BadSet ⊆ (Astar.map (natToBits n_tot)).toFinset := by
      rintro s ⟨w, hw, rfl, _⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)
    exact (Finset.finite_toSet _).subset hsub
  refine ⟨hBad_fin, ?_⟩
  let BadW : Finset ℕ := Astar.toFinset.filter fun w =>
    ∀ z ∈ fiberAtStage cU m k c₀ params tstar w, natToStr z ∈ B
  have hBad_card_eq : BadSet.ncard = BadW.card := by
    have himg : BadW.image (natToBits n_tot) = hBad_fin.toFinset := by
      ext s
      simp only [Finset.mem_image, BadW, Finset.mem_filter, List.mem_toFinset,
        hBad_fin.mem_toFinset, BadSet, Set.mem_ofPred_eq]
      tauto
    have hinj : Set.InjOn (natToBits n_tot) (BadW : Set ℕ) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 := hAstar_lt w₁ (List.mem_toFinset.mp (Finset.mem_filter.mp hw₁).1)
      have h2 := hAstar_lt w₂ (List.mem_toFinset.mp (Finset.mem_filter.mp hw₂).1)
      have := congrArg bitsToNat heq
      rwa [bitsToNat_natToBits h1, bitsToNat_natToBits h2] at this
    rw [Set.ncard_eq_toFinset_card _ hBad_fin, ← himg, Finset.card_image_of_injOn hinj]
  rw [hBad_card_eq, Set.ncard_eq_toFinset_card B hB_fin]
  let imgB : Finset Str := BadW.biUnion fun w =>
    ((fiberAtStage cU m k c₀ params tstar w).map natToStr).toFinset
  have hdisj : (BadW : Set ℕ).PairwiseDisjoint
      (fun w => ((fiberAtStage cU m k c₀ params tstar w).map natToStr).toFinset) := by
    intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [List.mem_toFinset, List.mem_map] at hs₁ hs₂
    obtain ⟨z₁, hz₁, rfl⟩ := hs₁
    obtain ⟨z₂, hz₂, heq⟩ := hs₂
    have hz_eq : z₁ = z₂ := natToStr_injective heq.symm
    subst hz_eq
    have hp1 : tuplePrefixNat m (m + k) z₁ = w₁ := by
      simpa [fiberAtStage] using (List.mem_filter.mp hz₁).2
    have hp2 : tuplePrefixNat m (m + k) z₁ = w₂ := by
      simpa [fiberAtStage] using (List.mem_filter.mp hz₂).2
    exact hne (hp1.symm.trans hp2)
  have hsub_B : imgB ⊆ hB_fin.toFinset := by
    intro s hs
    simp only [imgB, Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hs
    obtain ⟨w, hw, z, hz, rfl⟩ := hs
    exact hB_fin.mem_toFinset.mpr ((Finset.mem_filter.mp hw).2 z hz)
  have hfib_ge : ∀ w ∈ BadW, L ≤ ((fiberAtStage cU m k c₀ params tstar w).map natToStr).toFinset.card := by
    intro w hw
    have hwA : w ∈ Astar := List.mem_toFinset.mp (Finset.mem_filter.mp hw).1
    have hnd : (fiberAtStage cU m k c₀ params tstar w).Nodup := (stageSP_nodup cU m k c₀ params tstar).filter _
    rw [List.toFinset_card_of_nodup (hnd.map natToStr_injective), List.length_map]
    simp only [Astar, heavyAtStage, hntot_param, hN_param, List.mem_filter, decide_eq_true_eq] at hwA
    rw [hL_eq]; exact hwA.2
  calc BadW.card * L
      = ∑ _w ∈ BadW, L := by simp
    _ ≤ ∑ w ∈ BadW, ((fiberAtStage cU m k c₀ params tstar w).map natToStr).toFinset.card :=
        Finset.sum_le_sum hfib_ge
    _ = imgB.card := (Finset.card_biUnion hdisj).symm
    _ ≤ hB_fin.toFinset.card := Finset.card_le_card hsub_B

/-- Characterization of `BadSet` via the `Σ_1^0` stage enumeration `stageBad`. -/
private lemma badSet_mem_iff_stageBad (U : UniversalDecompressor) {cU : Nat.Partrec.Code}
    (hcU : ∀ p y : Str, cU.eval (Nat.pair (strToNat p) (strToNat y)) = Part.map strToNat (U.eval p y))
    {m k c₀ c₁ : ℕ} (hr : 1 ≤ m + k) (ns : Fin m → ℕ) (uStar : Fin (m + k) → Str)
    (tstar d : ℕ) :
    let params := profileParams U ns uStar
    let n_tot := (List.ofFn ns).sum
    let Astar := heavyAtStage cU m k c₀ c₁ params tstar
    let B := badTuplesSet U m k c₀ ns uStar d
    let BadSet : Set Str :=
      {s : Str | ∃ w ∈ Astar, natToBits n_tot w = s ∧
        ∀ z ∈ fiberAtStage cU m k c₀ params tstar w, natToStr z ∈ B}
    ∀ s, s ∈ BadSet ↔ ∃ st, strToNat s ∈ stageBad cU m k c₀ c₁ (d :: params, tstar) st := by
  intro params n_tot Astar B BadSet s
  have hntot_param : (params.take m).sum = n_tot := by simp [params, profileParams_take, n_tot]
  have hS_enum : ∀ x, x ∈ SPSet U m k c₀ ns uStar ↔ ∃ t, strToNat x ∈ stageSP cU m k c₀ params t :=
    fun x => mem_SPSet_iff_exists_stageSP hcU hr ns uStar x
  constructor
  · rintro ⟨w, hwA, rfl, hallB⟩
    have hw_stage : ∀ z ∈ fiberAtStage cU m k c₀ params tstar w,
        ∃ st, isBadTupleAtStage cU (m + k) (params.drop m) d st z = true := by
      intro z hz
      obtain ⟨_, u, hu_eq, I, hIne, hlt⟩ := hallB z hz
      have hlt_sub : C0 U (subtuple u I) < C0 U (subtuple uStar I) - d := by omega
      obtain ⟨st, hst⟩ := (C_lt_iff_exists_boundedOutputsStrict hcU (subtuple u I) [] _).mp hlt_sub
      refine ⟨st, ?_⟩
      have hd_z : decodeList (m + k) (natToStr z) = some (List.ofFn u) := by
        rw [← hu_eq]; simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
      simp only [isBadTupleAtStage, isBadListAtStage, hd_z, List.any_eq_true, List.mem_range,
        decide_eq_true_eq]
      have hpos := (maskOfFinset_pos_iff I).mpr hIne
      have hmlt := maskOfFinset_lt I
      refine ⟨maskOfFinset I - 1, by omega, ?_⟩
      have heq1 : maskOfFinset I - 1 + 1 = maskOfFinset I := by omega
      rw [heq1, subtupleList_ofFn, profileParams_getD_mask U ns uStar I hIne]
      exact hst
    have hbad_mono : ∀ z s₁ s₂, s₁ ≤ s₂ →
        isBadTupleAtStage cU (m + k) (params.drop m) d s₁ z = true →
        isBadTupleAtStage cU (m + k) (params.drop m) d s₂ z = true := by
      intro z s₁ s₂ hle h1
      simp only [isBadTupleAtStage, isBadListAtStage] at h1 ⊢
      cases hd_z : decodeList (m + k) (natToStr z) with
      | none => simp [hd_z] at h1
      | some l =>
        rw [hd_z] at h1
        simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h1 ⊢
        obtain ⟨idx, hidx, hm⟩ := h1
        exact ⟨idx, hidx, mem_boundedOutputsStrict_mono hle hm⟩
    have hmax_list : ∀ fl : List ℕ,
        (∀ z ∈ fl, ∃ st, isBadTupleAtStage cU (m + k) (params.drop m) d st z = true) →
        ∃ T, ∀ z ∈ fl, isBadTupleAtStage cU (m + k) (params.drop m) d T z = true := by
      intro fl
      induction fl with
      | nil => intro _; exact ⟨0, by simp⟩
      | cons z0 zs ih =>
        intro hf
        obtain ⟨T1, hT1⟩ := hf z0 (by simp)
        obtain ⟨T2, hT2⟩ := ih (fun z hz => hf z (by simp [hz]))
        refine ⟨max T1 T2, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with hEq | hz'
        · subst hEq; exact hbad_mono z T1 (max T1 T2) (le_max_left _ _) hT1
        · exact hbad_mono z T2 (max T1 T2) (le_max_right _ _) (hT2 z hz')
    obtain ⟨T, hT⟩ := hmax_list (fiberAtStage cU m k c₀ params tstar w) hw_stage
    refine ⟨T, ?_⟩
    simp only [stageBad, List.headD_cons, List.tail_cons, hntot_param, List.mem_map,
      List.mem_filter, List.all_eq_true]
    exact ⟨w, ⟨hwA, fun z hz => hT z hz⟩, rfl⟩
  · rintro ⟨T, hT⟩
    simp only [stageBad, List.headD_cons, List.tail_cons, hntot_param, List.mem_map,
      List.mem_filter, List.all_eq_true] at hT
    obtain ⟨w, ⟨hwA, hall⟩, heq⟩ := hT
    refine ⟨w, hwA, strToNat_injective heq, fun z hz => ?_⟩
    have hzS : natToStr z ∈ SPSet U m k c₀ ns uStar := by
      have hzSP : z ∈ stageSP cU m k c₀ params tstar := (List.mem_filter.mp hz).1
      exact (hS_enum (natToStr z)).mpr ⟨tstar, by rwa [strToNat_natToStr]⟩
    have hzS' := hzS
    obtain ⟨u, hu_eq, _, _, _⟩ := hzS'
    have hbadz := hall z hz
    have hd_z : decodeList (m + k) (natToStr z) = some (List.ofFn u) := by
      rw [← hu_eq]; simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
    simp only [isBadTupleAtStage, isBadListAtStage, hd_z, List.any_eq_true, List.mem_range,
      decide_eq_true_eq] at hbadz
    obtain ⟨idx, hidx, hbo⟩ := hbadz
    let I := finsetOfMask (m + k) (idx + 1)
    have hmI : maskOfFinset I = idx + 1 := maskOfFinset_finsetOfMask (by omega)
    have hIne : I.Nonempty := finsetOfMask_nonempty (by omega) (by omega)
    have hP : (params.drop m).getD idx 0 = C0 U (subtuple uStar I) := by
      have := profileParams_getD_mask U ns uStar I hIne
      rwa [hmI, Nat.add_sub_cancel] at this
    rw [← hmI, subtupleList_ofFn, hP] at hbo
    have hC_lt : C0 U (subtuple u I) < C0 U (subtuple uStar I) - d :=
      (C_lt_iff_exists_boundedOutputsStrict hcU (subtuple u I) [] _).mpr ⟨T, hbo⟩
    exact ⟨hzS, u, hu_eq, I, hIne, by omega⟩

/-- Core Profile-Transport Engine for fixed-length incompressible `m`-tuples (`m ≥ 1, k ≥ 1`).
Combines `S(P)`, computable snapshot `(A*, F*)`, deterministic greedy XOR-shift cover,
`P_I`-cancellation, and `Σ_1^0` bad-fiber elimination with an acyclic constant DAG. -/
theorem profile_transport_fixed_length (U : UniversalDecompressor) (m k α : ℕ)
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ C_core : ℕ, ∀ (ns : Fin m → ℕ) (pStar p : Fin m → Str) (yStar : Fin k → Str),
      let uStar := Fin.append pStar yStar
      let N := C0 U (encodeTuple uStar)
      let L_N := Nat.log2 (N + 2)
      (∀ i : Fin m, (pStar i).length = ns i) →
      (∀ i : Fin m, (p i).length = ns i) →
      (List.ofFn ns).sum ≤ C0 U (encodeTuple pStar) + α * L_N →
      (List.ofFn ns).sum ≤ C0 U (encodeTuple p) + α * L_N →
      ∃ v : Fin k → Str, ∀ I : Finset (Fin (m + k)), I.Nonempty →
        |(C0 U (subtuple (Fin.append p v) I) : ℤ) - (C0 U (subtuple uStar I) : ℤ)| ≤
          (C_core * L_N : ℕ) := by
  obtain ⟨cU, hcU⟩ := exists_code_of_universal U
  let r := m + k
  have hr : 1 ≤ r := by omega
  obtain ⟨c₀, c_proj, hc0_ge, hproj, hcond_ub⟩ := cond_subtuple_upper_bound U r
  obtain ⟨c_id, hc_id⟩ := C_le_length_add U
  obtain ⟨c_xor, hc_xor⟩ := C0_xor_shift_le U
  obtain ⟨c_flat, c_unflat, hflat, hunflat⟩ := C0_flatten_equiv U m
  obtain ⟨c_oplus, hoplus⟩ := C0_shiftPrefix_subtuple_le U m k
  obtain ⟨c_rep, hrep⟩ := C0_replace_prefix_le U m k
  obtain ⟨c_enum1, hc_enum1⟩ := complexity_of_stage_enum U (m + (2 ^ r - 1))
    (stageSP cU m k c₀) (primrec₂_stageSP cU m k c₀)
  -- Acyclic constant DAG (bound as opaque variables to keep `isDefEq` O(1)):
  -- Note every entry of params = (ns, P) is ≤ N + c_proj + α * L_N ≤ (α + c_proj + 1) * (N + 2),
  -- so 2 * log2(entry + 2) + 1 ≤ (2 * (log2(α + c_proj + 3) + 2) + 1) * L_N.
  obtain ⟨c_entry, hc_entry⟩ : ∃ x : ℕ, x = 2 * (Nat.log2 (α + c_proj + 3) + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨c_P, hc_P⟩ : ∃ x : ℕ, x = (m + (2 ^ r - 1)) * c_entry := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ x : ℕ, x = c_P + c_enum1 + 2 := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ x : ℕ, x = c₁ + c₀ + α + c_proj + 4 := ⟨_, rfl⟩
  obtain ⟨c_cov, hc_cov⟩ := C0_greedy_shift_le U cU m k c₀ c₁ c₃
  let preBad : List ℕ →. ℕ := fun pd => computeSnapshotStage cU m k c₀ c₁ c₃ pd.tail
  have hpreBad : Partrec preBad :=
    (partrec_computeSnapshotStage cU m k c₀ c₁ c₃).comp Primrec.list_tail.to_comp
  obtain ⟨c_bad_enum, hc_bad_enum⟩ := complexity_of_pre_stage_enum U (1 + (m + (2 ^ r - 1)))
    preBad hpreBad (stageBad cU m k c₀ c₁) (primrec₂_stageBad cU m k c₀ c₁)
  obtain ⟨c₆, hc₆⟩ : ∃ x : ℕ, x = c_P + c₃ + Nat.log2 (α + c_proj + 3) + c_cov + 5 := ⟨_, rfl⟩
  obtain ⟨c_ns, hc_ns⟩ : ∃ x : ℕ, x = m * c_entry := ⟨_, rfl⟩
  obtain ⟨c_shift, hc_shift⟩ : ∃ x : ℕ,
      x = c₆ + 2 * (Nat.log2 (c₆ + 2) + 2) + c_xor + α + c_ns + c_unflat + 4 := ⟨_, rfl⟩
  obtain ⟨c₄, hc₄⟩ : ∃ x : ℕ, x = c_P + c_bad_enum + 5 := ⟨_, rfl⟩
  obtain ⟨c_d, hc_d⟩ : ∃ x : ℕ, x = c₀ + c₁ + c₄ + c_shift + r + 8 := ⟨_, rfl⟩
  -- Constant for Case A (n_tot ≤ (c_d + c₃ + α + c_proj + 1) * L_N) and Case B combined:
  obtain ⟨c_nA, hc_nA⟩ : ∃ x : ℕ, x = c_d + c₃ + α + c_proj + 2 := ⟨_, rfl⟩
  obtain ⟨c_CaseA, hc_CaseA⟩ : ∃ x : ℕ,
      x = c_nA + c_ns + c_id + c_unflat + 2 * (Nat.log2 (c_nA + c_ns + c_id + c_unflat + 2) + 2) + c_rep + 4 :=
    ⟨_, rfl⟩
  obtain ⟨c_CaseB, hc_CaseB⟩ : ∃ x : ℕ,
      x = c_d + c₆ + 2 * (Nat.log2 (c₆ + 2) + 2) + c_ns + c_oplus + 4 := ⟨_, rfl⟩
  obtain ⟨C_core, hC_core⟩ : ∃ x : ℕ, x = max c_CaseA c_CaseB := ⟨_, rfl⟩
  refine ⟨C_core, fun ns pStar p yStar => ?_⟩
  intro uStar N L_N hpStar_len hp_len hns_pStar hns_p
  have hLN_pos : 1 ≤ L_N := log2_pos_of_add_two N
  set n_tot := (List.ofFn ns).sum
  -- Bound n_tot ≤ N + c_proj + α * L_N
  let I₀ : Finset (Fin r) := Finset.univ.filter fun i => i.1 < m
  have hsub_I0 : subtuple uStar I₀ = encodeTuple pStar := by
    unfold subtuple encodeTuple; congr 1
    have hsort : I₀.sort (· ≤ ·) = (List.finRange m).map (Fin.castAdd k) := by
      apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      · exact Finset.pairwise_sort I₀ (· ≤ ·)
      · exact (List.pairwise_le_finRange m).map _ fun _ _ h => h
      · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
          ((List.nodup_finRange m).map (Fin.castAdd_injective m k))]
        intro a
        simp only [Finset.mem_sort, I₀, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
          List.mem_finRange, true_and]
        constructor
        · intro ha; exact ⟨⟨a.1, ha⟩, by ext; rfl⟩
        · rintro ⟨b, rfl⟩; exact b.2
    rw [hsort, List.map_map, List.ofFn_eq_map]
    refine List.map_congr_left fun i _ => ?_
    simp [Function.comp, uStar, Fin.append_left]
  have hC0_pStar_le : C0 U (encodeTuple pStar) ≤ N + c_proj := by
    rw [← hsub_I0]; exact hproj uStar I₀
  have hntot_le : n_tot ≤ N + c_proj + α * L_N := by omega
  have hlog_ntot : Nat.log2 (n_tot + 2) ≤ (Nat.log2 (α + c_proj + 3) + 2) * L_N := by
    have h1 : n_tot + 2 ≤ (α + c_proj + 3) * (N + 2) := by
      have hLle := log2_le_self (N + 2)
      nlinarith only [hntot_le, hLle]
    have h2 := le_trans (log2_mono h1) (log2_mul_le (α + c_proj + 3) (N + 2))
    have h3 : Nat.log2 (α + c_proj + 3) + 1 ≤ (Nat.log2 (α + c_proj + 3) + 1) * L_N :=
      Nat.le_mul_of_pos_right _ hLN_pos
    have hL_def : L_N = Nat.log2 (N + 2) := rfl
    rw [← hL_def] at h2
    linarith only [h2, h3]
  have henc_ns_le : (encNatList (List.ofFn ns)).length ≤ c_ns * L_N := by
    have h1 := encNatList_length_le (List.ofFn ns) n_tot (fun x hx => List.le_sum_of_mem hx)
    rw [List.length_ofFn] at h1
    have h2 : 2 * Nat.log2 (n_tot + 2) + 1 ≤ c_entry * L_N := by
      rw [hc_entry]; nlinarith only [hlog_ntot, hLN_pos]
    calc (encNatList (List.ofFn ns)).length
        ≤ m * (2 * Nat.log2 (n_tot + 2) + 1) := h1
      _ ≤ m * (c_entry * L_N) := Nat.mul_le_mul_left m h2
      _ = c_ns * L_N := by rw [hc_ns]; ring
  -- Split into Case A (small n_tot or N < c_d * L_N) vs Case B (main regime)
  by_cases hCaseA : n_tot ≤ c₃ * L_N ∨ N < c_d * L_N
  · -- Case A: simply set v := yStar!
    have hntot_small : n_tot ≤ c_nA * L_N := by
      have hcp : c_proj ≤ (c_proj + 1) * L_N := le_trans (by omega) (Nat.le_mul_of_pos_right _ hLN_pos)
      rcases hCaseA with h1 | h2
      · exact le_trans h1 (Nat.mul_le_mul_right L_N (by omega))
      · have hdist : c_d * L_N + (c_proj + 1) * L_N + α * L_N ≤ c_nA * L_N := by
          have : c_d * L_N + (c_proj + 1) * L_N + α * L_N = (c_d + c_proj + 1 + α) * L_N := by ring
          rw [this]; exact Nat.mul_le_mul_right L_N (by omega)
        linarith only [hntot_le, h2, hcp, hdist]
    have hC0_le_small : ∀ q : Fin m → Str, (∀ i, (q i).length = ns i) →
        C0 U (encodeTuple q) ≤ (c_nA + c_ns + c_id + c_unflat) * L_N := by
      intro q hq_len
      have hlen_flat : ((List.ofFn q).flatten).length = n_tot := by
        rw [List.length_flatten]
        have : (List.ofFn q).map List.length = List.ofFn ns := by
          apply List.ext_getElem <;> simp [hq_len]
        rw [this]
      have h1 := hunflat ns q hq_len
      have h2 : C0 U ((List.ofFn q).flatten) ≤ n_tot + c_id := by
        simpa [C0, hlen_flat] using hc_id ((List.ofFn q).flatten) []
      have h3 : c_id + c_unflat ≤ (c_id + c_unflat) * L_N := Nat.le_mul_of_pos_right _ hLN_pos
      have hdist : c_nA * L_N + c_ns * L_N + (c_id + c_unflat) * L_N =
          (c_nA + c_ns + c_id + c_unflat) * L_N := by ring
      linarith only [h1, h2, hntot_small, henc_ns_le, h3, hdist]
    have hbound_dir : ∀ q1 q2 : Fin m → Str,
        (∀ i, (q2 i).length = ns i) →
        ∀ I : Finset (Fin r),
          C0 U (subtuple (Fin.append q2 yStar) I) ≤
            C0 U (subtuple (Fin.append q1 yStar) I) + c_CaseA * L_N := by
      intro q1 q2 hq2 I
      have h1 := hrep q1 q2 yStar I
      have h2 := hC0_le_small q2 hq2
      set K := c_nA + c_ns + c_id + c_unflat
      have hlogK : Nat.log2 (C0 U (encodeTuple q2) + 2) ≤ (Nat.log2 (K + 2) + 2) * L_N := by
        have ha : C0 U (encodeTuple q2) + 2 ≤ (K + 2) * (N + 2) := by
          have hLle := log2_le_self (N + 2); nlinarith only [h2, hLle]
        have hb := le_trans (log2_mono ha) (log2_mul_le (K + 2) (N + 2))
        have hc : Nat.log2 (K + 2) + 1 ≤ (Nat.log2 (K + 2) + 1) * L_N := Nat.le_mul_of_pos_right _ hLN_pos
        have hL_def : L_N = Nat.log2 (N + 2) := rfl
        rw [← hL_def] at hb
        linarith only [hb, hc]
      have hcr : c_rep ≤ (c_rep + 4) * L_N := le_trans (by omega) (Nat.le_mul_of_pos_right _ hLN_pos)
      have hdist : K * L_N + 2 * ((Nat.log2 (K + 2) + 2) * L_N) + (c_rep + 4) * L_N =
          c_CaseA * L_N := by rw [hc_CaseA]; dsimp only [K]; ring
      linarith only [h1, h2, hlogK, hcr, hdist]
    refine ⟨yStar, fun I _ => ?_⟩
    have ha := hbound_dir pStar p hp_len I
    have hb := hbound_dir p pStar hpStar_len I
    have hc : c_CaseA * L_N ≤ C_core * L_N := Nat.mul_le_mul_right L_N (by rw [hC_core]; exact le_max_left _ _)
    dsimp only [uStar]
    rw [abs_le]; omega
  · -- Case B: Main Regime (c₃ * L_N < n_tot and c_d * L_N ≤ N)!
    push Not at hCaseA
    obtain ⟨hntot_gt, hd_le_N⟩ := hCaseA
    have hntot_pos : 1 ≤ n_tot := by
      have : 1 ≤ c₃ * L_N := by
        have : 1 ≤ c₃ := by omega
        exact Nat.mul_pos this hLN_pos
      omega
    -- Step 1: S(P) cardinality lower bound
    let params := profileParams U ns uStar
    let S := SPSet U m k c₀ ns uStar
    have hS_fin : S.Finite := SPSet_finite U hr ns uStar
    have huStar_len_m : ∀ i : Fin m, (uStar ⟨i.1, by omega⟩).length = ns i := by
      intro i
      have h1 : (⟨i.1, by omega⟩ : Fin (m + k)) = Fin.castAdd k i := by ext; rfl
      rw [h1]; simpa [uStar, Fin.append_left] using hpStar_len i
    have huStar_mem : encodeTuple uStar ∈ S := by
      refine ⟨uStar, rfl, huStar_len_m, fun _ _ => le_rfl, fun I _ _ => ?_⟩
      have := hcond_ub uStar I; omega
    have hS_enum : ∀ s, s ∈ S ↔ ∃ t, strToNat s ∈ stageSP cU m k c₀ params t :=
      fun s => mem_SPSet_iff_exists_stageSP hcU hr ns uStar s
    have hparams_enc : (encNatList params).length ≤ c_P * L_N := by
      have hbound : ∀ z ∈ params, z ≤ N + c_proj + α * L_N := by
        intro z hz
        simp only [params, profileParams, List.mem_append, List.mem_ofFn, List.mem_map,
          List.mem_range] at hz
        rcases hz with ⟨i, rfl⟩ | ⟨idx, hidx, rfl⟩
        · exact le_trans (List.le_sum_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩)) hntot_le
        · let I := finsetOfMask r (idx + 1)
          have hmI : maskOfFinset I = idx + 1 := maskOfFinset_finsetOfMask (by dsimp only [r]; omega)
          rw [← hmI, subtupleList_ofFn]
          exact le_trans (hproj uStar I) (by omega)
      have h1 := encNatList_length_le params (N + c_proj + α * L_N) hbound
      rw [profileParams_length] at h1
      have hlog_entry : Nat.log2 (N + c_proj + α * L_N + 2) ≤ (Nat.log2 (α + c_proj + 3) + 2) * L_N := by
        have ha : N + c_proj + α * L_N + 2 ≤ (α + c_proj + 3) * (N + 2) := by
          have hLle := log2_le_self (N + 2); nlinarith only [hLle]
        have hb := le_trans (log2_mono ha) (log2_mul_le (α + c_proj + 3) (N + 2))
        have hc : Nat.log2 (α + c_proj + 3) + 1 ≤ (Nat.log2 (α + c_proj + 3) + 1) * L_N :=
          Nat.le_mul_of_pos_right _ hLN_pos
        have hL_def : L_N = Nat.log2 (N + 2) := rfl
        rw [← hL_def] at hb
        linarith only [hb, hc]
      have h2 : 2 * Nat.log2 (N + c_proj + α * L_N + 2) + 1 ≤ c_entry * L_N := by
        rw [hc_entry]; nlinarith only [hlog_entry, hLN_pos]
      calc (encNatList params).length
          ≤ (m + (2 ^ r - 1)) * (2 * Nat.log2 (N + c_proj + α * L_N + 2) + 1) := h1
        _ ≤ (m + (2 ^ r - 1)) * (c_entry * L_N) := Nat.mul_le_mul_left _ h2
        _ = c_P * L_N := by rw [hc_P]; ring
    have hC_uStar := hc_enum1 params S.ncard S (profileParams_length U ns uStar)
      hS_enum hS_fin le_rfl (encodeTuple uStar) huStar_mem
    have hS_pos : 1 ≤ S.ncard := Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem huStar_mem hS_fin)
    have hlogS : Nat.log2 (S.ncard + 1) ≤ Nat.log2 S.ncard + 1 := by
      have h1 := log2_mono (by omega : S.ncard + 1 ≤ 2 * S.ncard)
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, mul_comm 2 S.ncard,
        Nat.log_mul_base (by omega) (by omega)] at h1
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact h1
    have hS_lb : 2 ^ (N - c₁ * L_N) ≤ S.ncard := by
      apply two_pow_le_of_sub_le_log2 hS_pos
      have hce : c_enum1 + 1 ≤ (c_enum1 + 2) * L_N :=
        le_trans (by omega) (Nat.le_mul_of_pos_right (c_enum1 + 2) hLN_pos)
      have hdist : c_P * L_N + (c_enum1 + 2) * L_N = c₁ * L_N := by rw [hc₁]; ring
      linarith
    -- Step 2: Heavy-fiber double counting & snapshot t*
    let Sfin := hS_fin.toFinset
    let fibSet (w₀ : ℕ) : Finset Str := Sfin.filter fun s => tuplePrefixNat m r (strToNat s) = w₀
    have hpref_lt : ∀ s ∈ Sfin, tuplePrefixNat m r (strToNat s) < 2 ^ n_tot := by
      intro s hs
      obtain ⟨u, rfl, hlen, _, _⟩ := hS_fin.mem_toFinset.mp hs
      have hd : decodeList r (natToStr (strToNat (encodeTuple u))) = some (List.ofFn u) := by
        rw [natToStr_strToNat]
        simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
      simp only [tuplePrefixNat, hd]
      have hlen_flat : (((List.ofFn u).take m).flatten).length = n_tot := by
        rw [List.length_flatten]
        have : ((List.ofFn u).take m).map List.length = List.ofFn ns := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            have him : i < m := by simp at h2; exact h2
            simp [hlen ⟨i, him⟩]
        rw [this]
      simpa [hlen_flat] using bitsToNat_lt (((List.ofFn u).take m).flatten)
    have hS_sum : ∑ w₀ ∈ Finset.range (2 ^ n_tot), (fibSet w₀).card = S.ncard := by
      rw [Set.ncard_eq_toFinset_card S hS_fin]
      have hpart := Finset.card_eq_sum_card_fiberwise (f := fun s => tuplePrefixNat m r (strToNat s))
        (s := Sfin) (t := Finset.range (2 ^ n_tot))
        (fun s hs => Finset.mem_range.mpr (hpref_lt s hs))
      exact hpart.symm
    -- Upper bound on every fiber: |fibSet w₀| ≤ U_cap := 2^(N + c₀ * L_N + α * L_N - n_tot + 1)
    let U_cap := 2 ^ (N + c₀ * L_N + α * L_N - n_tot + 1)
    have hfib_cap : ∀ w₀ < 2 ^ n_tot, (fibSet w₀).card ≤ U_cap := by
      intro w₀ hw₀
      -- Fix the m-tuple uPrefix corresponding to w₀
      let prefList := splitFixed (List.ofFn ns) (natToBits n_tot w₀)
      let sI₀ := encodeList prefList
      have hI0_ne : I₀.Nonempty := ⟨⟨0, by dsimp only [r]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 < m; omega⟩⟩
      have hI0c_ne : I₀ᶜ.Nonempty :=
        ⟨⟨m, by dsimp only [r]; omega⟩, Finset.mem_compl.mpr (by simp [I₀])⟩
      have hsub_cond : ∀ s ∈ fibSet w₀, ∃ u : Fin r → Str, encodeTuple u = s ∧
          subtuple u I₀ = sI₀ ∧
          C U (subtuple u I₀ᶜ) sI₀ ≤ N + c₀ * L_N + α * L_N - n_tot := by
        intro s hs
        have ⟨hsS, hpref⟩ := Finset.mem_filter.mp hs
        obtain ⟨u, rfl, hlen, _, hcond⟩ := hS_fin.mem_toFinset.mp hsS
        have hd : decodeList r (natToStr (strToNat (encodeTuple u))) = some (List.ofFn u) := by
          rw [natToStr_strToNat]
          simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
        simp only [tuplePrefixNat, hd] at hpref
        have hlen_flat : (((List.ofFn u).take m).flatten).length = n_tot := by
          rw [List.length_flatten]
          have : ((List.ofFn u).take m).map List.length = List.ofFn ns := by
            apply List.ext_getElem
            · simp
            · intro i _ h2; have him : i < m := by simp at h2; exact h2
              simp [hlen ⟨i, him⟩]
          rw [this]
        have hflat_eq : ((List.ofFn u).take m).flatten = natToBits n_tot w₀ := by
          rw [← hpref, ← hlen_flat, natToBits_bitsToNat]
        have htake_eq : (List.ofFn u).take m = prefList := by
          unfold prefList
          rw [← hflat_eq]
          symm
          apply splitFixed_of_flatten (by simp)
          intro i hi
          have him : i < m := by simp at hi; exact hi
          have hi1 : i < ((List.ofFn u).take m).length := by simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
            List.getElem_take, List.getElem_ofFn]
          have hns_i : (List.ofFn ns).getD i 0 = ns ⟨i, him⟩ := by simp [List.getD_eq_getElem?_getD, him]
          rw [hns_i]
          exact hlen ⟨i, him⟩
        have hsub_uI0 : subtuple u I₀ = sI₀ := by
          unfold subtuple sI₀; rw [← htake_eq]; congr 1
          have hsort : I₀.sort (· ≤ ·) = (List.finRange m).map (Fin.castAdd k) := by
            apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
            · exact Finset.pairwise_sort I₀ (· ≤ ·)
            · exact (List.pairwise_le_finRange m).map _ fun _ _ h => h
            · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
                ((List.nodup_finRange m).map (Fin.castAdd_injective m k))]
              intro a
              simp only [Finset.mem_sort, I₀, Finset.mem_filter, Finset.mem_univ, true_and,
                List.mem_map, List.mem_finRange, true_and]
              constructor
              · intro ha; exact ⟨⟨a.1, ha⟩, by ext; rfl⟩
              · rintro ⟨b, rfl⟩; exact b.2
          rw [hsort, List.map_map]
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp [Function.comp]
        have hc_I0 := hcond I₀ hI0_ne hI0c_ne
        rw [hsub_uI0, hsub_I0] at hc_I0
        change C U (subtuple u I₀ᶜ) sI₀ ≤ N + c₀ * L_N - C0 U (encodeTuple pStar) at hc_I0
        refine ⟨u, rfl, hsub_uI0, by omega⟩
      -- Map s ∈ fibSet w₀ to subtuple u I₀ᶜ (injective since subtuple u I₀ = sI₀ is fixed!)
      let getJ (s : Str) : Str :=
        match decodeList r s with
        | none => []
        | some l => subtupleList l (maskOfFinset I₀ᶜ)
      have hcondSet := finite_and_ncard_C_le U sI₀ (N + c₀ * L_N + α * L_N - n_tot)
      have hgetJ_mem : ∀ s ∈ fibSet w₀, getJ s ∈ hcondSet.1.toFinset := by
        intro s hs
        obtain ⟨u, rfl, _, hC⟩ := hsub_cond s hs
        have hd : decodeList r (encodeTuple u) = some (List.ofFn u) := by
          simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
        rw [hcondSet.1.mem_toFinset]
        simpa [getJ, hd, subtupleList_ofFn] using hC
      have hgetJ_inj : Set.InjOn getJ (fibSet w₀ : Set Str) := by
        intro s₁ hs₁ s₂ hs₂ heq
        obtain ⟨u₁, rfl, h1I0, _⟩ := hsub_cond s₁ hs₁
        obtain ⟨u₂, rfl, h2I0, _⟩ := hsub_cond s₂ hs₂
        have hd1 : decodeList r (encodeTuple u₁) = some (List.ofFn u₁) := by
          simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u₁)
        have hd2 : decodeList r (encodeTuple u₂) = some (List.ofFn u₂) := by
          simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u₂)
        simp only [getJ, hd1, hd2, subtupleList_ofFn] at heq
        -- Both subtuple u₁ I₀ = subtuple u₂ I₀ and subtuple u₁ I₀ᶜ = subtuple u₂ I₀ᶜ!
        have hI0_eq : subtuple u₁ I₀ = subtuple u₂ I₀ := by rw [h1I0, h2I0]
        let mask := maskOfFinset I₀
        let xs₁ := ((List.range r).filter (fun i => mask.testBit i)).map (fun i => (List.ofFn u₁).getD i [])
        let xs₂ := ((List.range r).filter (fun i => mask.testBit i)).map (fun i => (List.ofFn u₂).getD i [])
        let ys₁ := ((List.range r).filter (fun i => !mask.testBit i)).map (fun i => (List.ofFn u₁).getD i [])
        let ys₂ := ((List.range r).filter (fun i => !mask.testBit i)).map (fun i => (List.ofFn u₂).getD i [])
        have hxs : xs₁ = xs₂ := by
          apply encodeList_injective_of_length (by simp [xs₁, xs₂])
          have e1 : encodeList xs₁ = subtuple u₁ I₀ := by rw [← subtupleList_ofFn u₁ I₀]; simp [subtupleList, xs₁, mask]
          have e2 : encodeList xs₂ = subtuple u₂ I₀ := by rw [← subtupleList_ofFn u₂ I₀]; simp [subtupleList, xs₂, mask]
          rw [e1, e2, hI0_eq]
        have hys : ys₁ = ys₂ := by
          apply encodeList_injective_of_length (by simp [ys₁, ys₂])
          have hfil_eq : (List.range r).filter (fun i => !mask.testBit i) =
              (List.range r).filter (fun i => (maskOfFinset I₀ᶜ).testBit i) := by
            apply List.filter_congr
            intro i hi
            have hi' : i < r := List.mem_range.mp hi
            rw [maskOfFinset_testBit I₀ i, maskOfFinset_testBit I₀ᶜ i]
            by_cases hmemI : (⟨i, hi'⟩ : Fin r) ∈ I₀ <;> simp [hi', hmemI]
          have e1 : encodeList ys₁ = subtuple u₁ I₀ᶜ := by
            rw [← subtupleList_ofFn u₁ I₀ᶜ]; unfold subtupleList; rw [List.length_ofFn, ← hfil_eq]
          have e2 : encodeList ys₂ = subtuple u₂ I₀ᶜ := by
            rw [← subtupleList_ofFn u₂ I₀ᶜ]; unfold subtupleList; rw [List.length_ofFn, ← hfil_eq]
          rw [e1, e2, heq]
        have hl_eq : List.ofFn u₁ = List.ofFn u₂ := by
          rw [← interleaveByMask_ofFn u₁ I₀, ← interleaveByMask_ofFn u₂ I₀]
          change interleaveByMask r mask xs₁ ys₁ = interleaveByMask r mask xs₂ ys₂
          rw [hxs, hys]
        unfold encodeTuple; rw [hl_eq]
      calc (fibSet w₀).card
          = ((fibSet w₀).image getJ).card := (Finset.card_image_of_injOn hgetJ_inj).symm
        _ ≤ hcondSet.1.toFinset.card := Finset.card_le_card fun z hz => by
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
            exact hgetJ_mem s hs
        _ = {z : Str | C U z sI₀ ≤ N + c₀ * L_N + α * L_N - n_tot}.ncard :=
            (Set.ncard_eq_toFinset_card _ hcondSet.1).symm
        _ ≤ U_cap := le_of_lt hcondSet.2
    -- Apply pure-integer heavy_fiber_lower_bound!
    let L := 2 ^ (N - (n_tot + (c₁ + 2) * L_N))
    let H := (Finset.range (2 ^ n_tot)).filter (fun w₀ => L ≤ (fibSet w₀).card)
    have hHeavy := heavy_fiber_lower_bound n_tot N c₁ L_N U_cap hLN_pos (fun w₀ => (fibSet w₀).card)
      (by rw [hS_sum]; exact hS_lb) hfib_cap
    have hH_card_ge : 2 ^ (n_tot - c₃ * L_N) ≤ H.card := by
      have h1 : 2 ^ (N - c₁ * L_N) ≤ 2 * H.card * U_cap := hHeavy.1
      have h2U_pos : 0 < 2 * U_cap := Nat.pos_of_ne_zero (by positivity)
      have hmul : 2 ^ (n_tot - c₃ * L_N) * (2 * U_cap) ≤ 2 ^ (N - c₁ * L_N) := by
        dsimp only [U_cap]
        have hpow : 2 ^ (n_tot - c₃ * L_N) * (2 * 2 ^ (N + c₀ * L_N + α * L_N - n_tot + 1)) =
            2 ^ ((n_tot - c₃ * L_N) + 1 + (N + c₀ * L_N + α * L_N - n_tot + 1)) := by
          rw [pow_add, pow_add, pow_one]; ring
        rw [hpow]
        apply Nat.pow_le_pow_right (by omega)
        have hdist : c₃ * L_N = c₁ * L_N + c₀ * L_N + α * L_N + (c_proj + 4) * L_N := by
          rw [hc₃]; ring
        have hcp2 : c_proj + 2 ≤ (c_proj + 4) * L_N :=
          le_trans (by omega) (Nat.le_mul_of_pos_right _ hLN_pos)
        have hN_ge : c₁ * L_N ≤ N := by
          have : c₁ * L_N ≤ c_d * L_N := Nat.mul_le_mul_right L_N (by omega)
          omega
        have hntot_le2 : n_tot ≤ N + c₀ * L_N + α * L_N := by
          have : c_proj ≤ c₀ * L_N := le_trans hc0_ge (Nat.le_mul_of_pos_right c₀ hLN_pos)
          omega
        omega
      have hle2 : 2 ^ (n_tot - c₃ * L_N) * (2 * U_cap) ≤ H.card * (2 * U_cap) := by
        have : 2 * H.card * U_cap = H.card * (2 * U_cap) := by ring
        linarith
      exact Nat.le_of_mul_le_mul_right hle2 h2U_pos
    -- Find a stage T where every element of Sfin has appeared in stageSP, so |heavyAtStage ... T| ≥ M₀
    have hstage_all : ∀ G : Finset Str, (∀ s ∈ G, s ∈ S) →
        ∃ T, ∀ s ∈ G, strToNat s ∈ stageSP cU m k c₀ params T := by
      intro G
      induction G using Finset.induction with
      | empty => intro _; exact ⟨0, by simp⟩
      | insert s0 G' _ ih =>
        intro hg
        obtain ⟨T1, hT1⟩ := (hS_enum s0).mp (hg s0 (Finset.mem_insert_self _ _))
        obtain ⟨T2, hT2⟩ := ih (fun s hs => hg s (Finset.mem_insert_of_mem hs))
        refine ⟨max T1 T2, fun s hs => ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact stageSP_mono (le_max_left _ _) hT1
        · exact stageSP_mono (le_max_right _ _) (hT2 s hs')
    obtain ⟨T_all, hT_all⟩ := hstage_all Sfin (fun s hs => hS_fin.mem_toFinset.mp hs)
    have hN_param : (params.drop m).getD (2 ^ (m + k) - 2) 0 = N := profileParams_N U hr ns uStar
    have hntot_param : (params.take m).sum = n_tot := by simp [params, profileParams_take, n_tot]
    have hH_sub_stage : ∀ w₀ ∈ H, w₀ ∈ heavyAtStage cU m k c₀ c₁ params T_all := by
      intro w₀ hw₀
      have ⟨hw₀_r, hw₀_L⟩ := Finset.mem_filter.mp hw₀
      simp only [heavyAtStage, hntot_param, hN_param, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      refine ⟨Finset.mem_range.mp hw₀_r, ?_⟩
      have hsub_fib : (fibSet w₀).image strToNat ⊆ (fiberAtStage cU m k c₀ params T_all w₀).toFinset := by
        intro w hw
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
        have ⟨hsS, hpref⟩ := Finset.mem_filter.mp hs
        rw [List.mem_toFinset]
        dsimp only [r] at hpref
        exact List.mem_filter.mpr ⟨hT_all s hsS, by simp [hpref]⟩
      have hcard1 : (fibSet w₀).card = ((fibSet w₀).image strToNat).card :=
        (Finset.card_image_of_injective _ strToNat_injective).symm
      have hcard2 : (fiberAtStage cU m k c₀ params T_all w₀).toFinset.card ≤
          (fiberAtStage cU m k c₀ params T_all w₀).length := List.toFinset_card_le _
      exact le_trans hw₀_L (le_trans (hcard1 ▸ Finset.card_le_card hsub_fib) hcard2)
    have hT_all_ge : 2 ^ (n_tot - c₃ * L_N) ≤ (heavyAtStage cU m k c₀ c₁ params T_all).length := by
      have hsub : H ⊆ (heavyAtStage cU m k c₀ c₁ params T_all).toFinset :=
        fun w₀ hw₀ => List.mem_toFinset.mpr (hH_sub_stage w₀ hw₀)
      exact le_trans hH_card_ge (le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _))
    -- Therefore computeSnapshotStage halts at a unique stage t*!
    let snapPred : ℕ →. Bool := fun t =>
      Part.some (decide (2 ^ (n_tot - c₃ * L_N) ≤ (heavyAtStage cU m k c₀ c₁ params t).length))
    have hsnap_dom : (Nat.rfind snapPred).Dom := by
      rw [Nat.rfind_dom]
      refine ⟨T_all, ?_, fun {_} _ => Part.some_dom _⟩
      simp only [snapPred, Part.mem_some_iff]
      symm
      exact decide_eq_true hT_all_ge
    let tstar := (Nat.rfind snapPred).get hsnap_dom
    have htstar_mem : tstar ∈ computeSnapshotStage cU m k c₀ c₁ c₃ params := by
      have hmem := Part.get_mem hsnap_dom
      simpa only [computeSnapshotStage, hntot_param, hN_param, snapPred] using hmem
    have htstar_ge : 2 ^ (n_tot - c₃ * L_N) ≤ (heavyAtStage cU m k c₀ c₁ params tstar).length := by
      have h := Nat.rfind_spec (Part.get_mem hsnap_dom)
      simp only [snapPred, Part.mem_some_iff] at h
      exact of_decide_eq_true h.symm
    -- Step 3: Greedy XOR-shift covering of {0, 1}^{n_tot} by A*
    let Astar := heavyAtStage cU m k c₀ c₁ params tstar
    have hAstar_nd : Astar.Nodup := List.nodup_range.filter _
    have hAstar_lt : ∀ a ∈ Astar, a < 2 ^ n_tot := by
      intro a ha
      simp only [Astar, heavyAtStage, hntot_param, List.mem_filter, List.mem_range] at ha
      exact ha.1
    let D := 2 ^ (c₃ * L_N)
    have hD_pos : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
    have hDense : 2 ^ n_tot ≤ D * Astar.toFinset.card := by
      rw [List.toFinset_card_of_nodup hAstar_nd]
      calc 2 ^ n_tot
          = 2 ^ (c₃ * L_N) * 2 ^ (n_tot - c₃ * L_N) := by rw [← pow_add]; congr 1; omega
        _ ≤ D * Astar.length := Nat.mul_le_mul_left D htstar_ge
    obtain ⟨hcov_len, hcov_lt, hcov_all⟩ :=
      greedy_xor_cover_complete n_tot D hntot_pos hD_pos Astar hAstar_lt hDense
    -- Let w_p := bitsToNat ((List.ofFn p).flatten) < 2^n_tot
    have hp_flat_len : ((List.ofFn p).flatten).length = n_tot := by
      rw [List.length_flatten]
      have : (List.ofFn p).map List.length = List.ofFn ns := by
        apply List.ext_getElem <;> simp [hp_len]
      rw [this]
    let w_p := bitsToNat ((List.ofFn p).flatten)
    have hw_p_lt : w_p < 2 ^ n_tot := by simpa [hp_flat_len] using bitsToNat_lt ((List.ofFn p).flatten)
    obtain ⟨rj, hrj_mem, hw0_mem⟩ := hcov_all w_p hw_p_lt
    obtain ⟨j, hj_lt, hrj_eq⟩ := List.getElem_of_mem hrj_mem
    let M := n_tot * D
    have hj_lt_M : j < M := by rwa [hcov_len] at hj_lt
    have hrj_getD : (greedyXorCover n_tot Astar M).getD j 0 = rj := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some, hrj_eq]
    -- Complexity upper bound on r_shift := natToBits n_tot rj
    let r_shift := natToBits n_tot rj
    have hC_rshift : C0 U r_shift ≤ c₆ * L_N := by
      have hM_eq : M = (params.take m).sum *
          2 ^ (c₃ * Nat.log2 ((params.drop m).getD (2 ^ (m + k) - 2) 0 + 2)) := by
        rw [hntot_param, hN_param]
      have h1 := hc_cov params tstar j M (profileParams_length U ns uStar) htstar_mem hM_eq hj_lt_M
      dsimp only [] at h1
      rw [hntot_param] at h1
      change C0 U (natToBits n_tot ((greedyXorCover n_tot Astar M).getD j 0)) ≤ _ at h1
      rw [hrj_getD] at h1
      change C0 U r_shift ≤ _ at h1
      have hlogM : Nat.log2 (M + 1) ≤ (c₃ + Nat.log2 (α + c_proj + 3) + 4) * L_N := by
        have hM_le : M + 1 ≤ (n_tot + 2) * D := by
          dsimp only [M]; nlinarith only [hD_pos]
        have h2 := le_trans (log2_mono hM_le) (log2_mul_le (n_tot + 2) D)
        have hlogD : Nat.log2 D = c₃ * L_N := by
          dsimp only [D]; rw [Nat.log2_two_pow]
        rw [hlogD] at h2
        nlinarith only [h2, hlog_ntot, hLN_pos]
      have hcc : c_cov ≤ (c_cov + 1) * L_N := le_trans (by omega) (Nat.le_mul_of_pos_right _ hLN_pos)
      have hdist : c_P * L_N + (c₃ + Nat.log2 (α + c_proj + 3) + 4) * L_N + (c_cov + 1) * L_N =
          c₆ * L_N := by rw [hc₆]; ring
      linarith only [h1, hparams_enc, hlogM, hcc, hdist]
    -- Complexity lower bound on w₀_str := natToBits n_tot (w_p ^^^ rj)
    let w₀ := w_p ^^^ rj
    let w₀_str := natToBits n_tot w₀
    have hw0_C_lb : n_tot ≤ C0 U w₀_str + c_shift * L_N := by
      have hp_flat_eq : (List.ofFn p).flatten = xorStr w₀_str r_shift := by
        dsimp only [w₀_str, r_shift, w₀]
        rw [natToBits_xor, nat_xor_cancel_right, ← hp_flat_len, natToBits_bitsToNat]
      have h1 := hc_xor w₀_str r_shift
      rw [← hp_flat_eq] at h1
      have h2 := hunflat ns p hp_len
      have hlog_r : Nat.log2 (C0 U r_shift + 2) ≤ (Nat.log2 (c₆ + 2) + 2) * L_N := by
        have ha : C0 U r_shift + 2 ≤ (c₆ + 2) * (N + 2) := by
          have hLle := log2_le_self (N + 2); nlinarith only [hC_rshift, hLle]
        have hb := le_trans (log2_mono ha) (log2_mul_le (c₆ + 2) (N + 2))
        have hc : Nat.log2 (c₆ + 2) + 1 ≤ (Nat.log2 (c₆ + 2) + 1) * L_N := Nat.le_mul_of_pos_right _ hLN_pos
        have hL_def : L_N = Nat.log2 (N + 2) := rfl
        rw [← hL_def] at hb
        linarith only [hb, hc]
      have hcx : c_xor + c_unflat ≤ (c_xor + c_unflat + 4) * L_N :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ hLN_pos)
      have hdist : c₆ * L_N + 2 * ((Nat.log2 (c₆ + 2) + 2) * L_N) +
          (c_xor + c_unflat + 4) * L_N + α * L_N + c_ns * L_N = c_shift * L_N := by
        rw [hc_shift]; ring
      linarith only [h1, h2, hns_p, henc_ns_le, hC_rshift, hlog_r, hcx, hdist]
    -- Step 4: P_I-cancellation & Σ_1^0 bad-fiber elimination at d := c_d * L_N
    let d := c_d * L_N
    let B := badTuplesSet U m k c₀ ns uStar d
    have hB_mul := ncard_badTuples_mul_le U hr hc0_ge hproj ns uStar d
    let BadSet : Set Str :=
      {s : Str | ∃ w ∈ Astar, natToBits n_tot w = s ∧
        ∀ z ∈ fiberAtStage cU m k c₀ params tstar w, natToStr z ∈ B}
    obtain ⟨hBad_fin, hBad_L_le⟩ :=
      badSet_mul_L_le cU m k c₀ c₁ params tstar n_tot N L B (hS_fin.subset (fun _ h => h.1))
        hntot_param hN_param rfl
    have hBad_mul : BadSet.ncard * 2 ^ d ≤ 2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1)) := by
      have hB' : B.ncard * 2 ^ d ≤ 2 ^ (N + c₀ * L_N + (r + 1)) := by
        dsimp only [B, N, L_N, r]
        simpa [add_assoc] using hB_mul
      exact bad_fiber_upper_bound n_tot N c₀ c₁ L_N (r + 1) d L B.ncard BadSet.ncard
        hBad_L_le hHeavy.2 hB'
    -- Show w₀_str ∉ BadSet!
    have hw0_not_bad : w₀_str ∉ BadSet := by
      intro hw0_bad
      have hBad_pos : 1 ≤ BadSet.ncard :=
        Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hw0_bad hBad_fin)
      have hd_le_exp : d ≤ n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) := by
        by_contra hgt
        have hpow : 2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1)) < 2 ^ d :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have hle : 2 ^ d ≤ BadSet.ncard * 2 ^ d := Nat.le_mul_of_pos_left _ hBad_pos
        omega
      have hBad_card_le : BadSet.ncard ≤ 2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) - d) := by
        have hpow_eq : 2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) - d) * 2 ^ d =
            2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1)) := by rw [← pow_add]; congr 1; omega
        rw [← hpow_eq] at hBad_mul
        exact Nat.le_of_mul_le_mul_right hBad_mul (Nat.pos_of_ne_zero (by positivity))
      -- Relate BadSet to stageBad (d :: params, t*)
      have hBad_enum : ∀ s, s ∈ BadSet ↔ ∃ st, strToNat s ∈ stageBad cU m k c₀ c₁ (d :: params, tstar) st :=
        badSet_mem_iff_stageBad U hcU hr ns uStar tstar d
      have hC_w0_ub := hc_bad_enum (d :: params) tstar (2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) - d))
        BadSet (by dsimp only [r]; rw [List.length_cons, profileParams_length]; omega) htstar_mem
        hBad_enum hBad_fin hBad_card_le w₀_str hw0_bad
      -- Bound (encNatList (d :: params)).length ≤ (c_P + 3) * L_N (since d ≤ N!)
      have henc_d : (encNat d).length ≤ 2 * L_N + 1 := by
        have h1 := encNat_length_le d
        have h2 : Nat.log2 (d + 2) ≤ L_N := log2_mono (by omega)
        omega
      have henc_dp : (encNatList (d :: params)).length ≤ (c_P + 3) * L_N := by
        simp only [encNatList, List.length_append]
        linarith only [henc_d, hparams_enc, hLN_pos]
      have hlogK : Nat.log2 (2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) - d) + 1) ≤
          n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) - d + 1 := by
        have h1 : 2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) - d) + 1 <
            2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) - d + 2) := by
          rw [pow_succ, pow_succ]
          have : 1 ≤ 2 ^ (n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) - d) := Nat.one_le_pow _ _ (by omega)
          omega
        have := (Nat.log2_lt (by omega)).mpr h1
        omega
      -- Combine with hw0_C_lb to derive strict contradiction!
      have hcb : c_bad_enum + 1 ≤ (c_bad_enum + 2) * L_N :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ hLN_pos)
      have hdist_c4 : (c_P + 3) * L_N + (c_bad_enum + 2) * L_N = c₄ * L_N := by rw [hc₄]; ring
      have hsub_add : n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) - d + d =
          n_tot + (c₀ + c₁ + 2) * L_N + (r + 1) := Nat.sub_add_cancel hd_le_exp
      have hr_le : r + 1 ≤ (r + 2) * L_N := le_trans (by omega) (Nat.le_mul_of_pos_right _ hLN_pos)
      have hcd_eq : d = (c₀ + c₁ + c₄ + c_shift + r + 8) * L_N := by dsimp only [d]; rw [hc_d]
      have hdist_cd : (c₀ + c₁ + c₄ + c_shift + r + 8) * L_N =
          (c₀ + c₁ + 2) * L_N + (r + 2) * L_N + c₄ * L_N + c_shift * L_N + 4 * L_N := by ring
      linarith only [hw0_C_lb, hC_w0_ub, henc_dp, hlogK, hcb, hdist_c4, hsub_add, hr_le, hcd_eq,
        hdist_cd, hLN_pos]
    -- Since w₀ ∈ A* and w₀_str ∉ BadSet, there exists a GOOD tuple z ∈ F*(w₀) with natToStr z ∉ B!
    have hex_good : ∃ z ∈ fiberAtStage cU m k c₀ params tstar w₀, natToStr z ∉ B := by
      by_contra hall
      push Not at hall
      exact hw0_not_bad ⟨w₀, hw0_mem, rfl, hall⟩
    obtain ⟨z, hz_fib, hz_notB⟩ := hex_good
    have hzS : natToStr z ∈ S := by
      have hzSP : z ∈ stageSP cU m k c₀ params tstar := (List.mem_filter.mp hz_fib).1
      exact (hS_enum (natToStr z)).mpr ⟨tstar, by rwa [strToNat_natToStr]⟩
    have hzS' := hzS
    obtain ⟨u, hu_eq, hu_len, hu_unc, _⟩ := hzS'
    -- Show shiftPrefix ns u r_shift = Fin.append p v where v i := u (Fin.natAdd m i)!
    let v : Fin k → Str := fun i => u (Fin.natAdd m i)
    have hr_shift_len : r_shift.length = (List.ofFn ns).sum := natToBits_length n_tot rj
    have hshift_eq : shiftPrefix ns u r_shift = Fin.append p v := by
      have hpref_z : tuplePrefixNat m r z = w₀ := by
        simpa [fiberAtStage] using (List.mem_filter.mp hz_fib).2
      have hd_z : decodeList r (natToStr z) = some (List.ofFn u) := by
        rw [← hu_eq]; simpa [encodeTuple, List.length_ofFn] using decodeList_encodeList (List.ofFn u)
      simp only [tuplePrefixNat, hd_z] at hpref_z
      have hu_flat_len : (((List.ofFn u).take m).flatten).length = n_tot := by
        rw [List.length_flatten]
        have : ((List.ofFn u).take m).map List.length = List.ofFn ns := by
          apply List.ext_getElem
          · simp
          · intro i _ h2; have him : i < m := by simp at h2; exact h2
            simp [hu_len ⟨i, him⟩]
        rw [this]
      have hu_flat_eq : ((List.ofFn u).take m).flatten = w₀_str := by
        dsimp only [w₀_str]
        rw [← hpref_z, ← hu_flat_len, natToBits_bitsToNat]
      have hshift_flat : (((List.ofFn (shiftPrefix ns u r_shift)).take m).flatten) = (List.ofFn p).flatten := by
        rw [shiftPrefix_flatten ns u r_shift hu_len hr_shift_len, hu_flat_eq]
        dsimp only [w₀_str, r_shift, w₀]
        rw [natToBits_xor, nat_xor_cancel_right, ← hp_flat_len, natToBits_bitsToNat]
      have htake_eq : (List.ofFn (shiftPrefix ns u r_shift)).take m = List.ofFn p := by
        have h1 : splitFixed (List.ofFn ns) ((List.ofFn (shiftPrefix ns u r_shift)).take m).flatten =
            (List.ofFn (shiftPrefix ns u r_shift)).take m := by
          apply splitFixed_of_flatten (by simp)
          intro i hi
          have him : i < m := by simp at hi; exact hi
          have hi1 : i < ((List.ofFn (shiftPrefix ns u r_shift)).take m).length := by simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
            List.getElem_take, List.getElem_ofFn]
          have hns_i : (List.ofFn ns).getD i 0 = ns ⟨i, him⟩ := by simp [List.getD_eq_getElem?_getD, him]
          rw [hns_i]
          exact shiftPrefix_len ns u r_shift hu_len hr_shift_len ⟨i, him⟩
        have h2 : splitFixed (List.ofFn ns) (List.ofFn p).flatten = List.ofFn p := by
          apply splitFixed_of_flatten (by simp)
          intro i hi
          have him : i < m := by simp at hi; exact hi
          simp [List.getD_eq_getElem?_getD, him, hp_len ⟨i, him⟩]
        rw [← h1, hshift_flat, h2]
      funext i
      by_cases hi : i.1 < m
      · have h1 := congrArg (fun l => l.getD i.1 []) htake_eq
        have hi1 : i.1 < ((List.ofFn (shiftPrefix ns u r_shift)).take m).length := by simp; omega
        have hi2 : i.1 < (List.ofFn p).length := by simp [hi]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some,
          List.getElem_take, List.getElem_ofFn,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some,
          List.getElem_ofFn] at h1
        have hcast : i = Fin.castAdd k ⟨i.1, hi⟩ := by ext; rfl
        rw [hcast, Fin.append_left]
        exact h1
      · have hsub : i.1 - m < k := by omega
        have hcast : i = Fin.natAdd m ⟨i.1 - m, hsub⟩ := by ext; simp; omega
        rw [hcast, Fin.append_right]
        simp [shiftPrefix, v]
    -- Step 5: Final profile accounting for (p, v) vs uStar!
    have hshift_back : shiftPrefix ns (Fin.append p v) r_shift = u := by
      rw [← hshift_eq]
      exact shiftPrefix_involutive ns u r_shift hu_len hr_shift_len
    have hshift_err : ∀ I : Finset (Fin r),
        |(C0 U (subtuple (Fin.append p v) I) : ℤ) - (C0 U (subtuple u I) : ℤ)| ≤
          ((c₆ + 2 * (Nat.log2 (c₆ + 2) + 2) + c_ns + c_oplus + 4) * L_N : ℕ) := by
      intro I
      have hlog_r : Nat.log2 (C0 U r_shift + 2) ≤ (Nat.log2 (c₆ + 2) + 2) * L_N := by
        have ha : C0 U r_shift + 2 ≤ (c₆ + 2) * (N + 2) := by
          have hLle := log2_le_self (N + 2); nlinarith only [hC_rshift, hLle]
        have hb := le_trans (log2_mono ha) (log2_mul_le (c₆ + 2) (N + 2))
        have hc : Nat.log2 (c₆ + 2) + 1 ≤ (Nat.log2 (c₆ + 2) + 1) * L_N := Nat.le_mul_of_pos_right _ hLN_pos
        have hL_def : L_N = Nat.log2 (N + 2) := rfl
        rw [← hL_def] at hb
        linarith only [hb, hc]
      have hm_ns : m * (2 * Nat.log2 ((List.ofFn ns).sum + 2) + 1) ≤ c_ns * L_N := by
        have h2 : 2 * Nat.log2 (n_tot + 2) + 1 ≤ c_entry * L_N := by rw [hc_entry]; nlinarith only [hlog_ntot, hLN_pos]
        calc m * (2 * Nat.log2 (n_tot + 2) + 1)
            ≤ m * (c_entry * L_N) := Nat.mul_le_mul_left m h2
          _ = c_ns * L_N := by rw [hc_ns]; ring
      have hco : c_oplus ≤ (c_oplus + 4) * L_N := le_trans (by omega) (Nat.le_mul_of_pos_right _ hLN_pos)
      have hdist : c₆ * L_N + 2 * ((Nat.log2 (c₆ + 2) + 2) * L_N) + c_ns * L_N + (c_oplus + 4) * L_N =
          (c₆ + 2 * (Nat.log2 (c₆ + 2) + 2) + c_ns + c_oplus + 4) * L_N := by ring
      have hdir1 := hoplus ns u r_shift I
      rw [hshift_eq] at hdir1
      have hdir2 := hoplus ns (Fin.append p v) r_shift I
      rw [hshift_back] at hdir2
      have hse1 : C0 U (subtuple (Fin.append p v) I) ≤
          C0 U (subtuple u I) + (c₆ + 2 * (Nat.log2 (c₆ + 2) + 2) + c_ns + c_oplus + 4) * L_N := by
        linarith only [hdir1, hC_rshift, hlog_r, hm_ns, hco, hdist]
      have hse2 : C0 U (subtuple u I) ≤
          C0 U (subtuple (Fin.append p v) I) + (c₆ + 2 * (Nat.log2 (c₆ + 2) + 2) + c_ns + c_oplus + 4) * L_N := by
        linarith only [hdir2, hC_rshift, hlog_r, hm_ns, hco, hdist]
      rw [abs_le]
      constructor <;> omega
    refine ⟨v, fun I hI => ?_⟩
    have hu_up : C0 U (subtuple u I) ≤ C0 U (subtuple uStar I) := hu_unc I hI
    have hu_lo : C0 U (subtuple uStar I) ≤ C0 U (subtuple u I) + d := by
      by_contra hlt
      exact hz_notB ⟨hzS, u, hu_eq, I, hI, by omega⟩
    have hse := hshift_err I
    rw [abs_le] at hse ⊢
    have hcB : c_CaseB * L_N ≤ C_core * L_N := Nat.mul_le_mul_right L_N (by rw [hC_core]; exact le_max_right _ _)
    have hdist_B : d + (c₆ + 2 * (Nat.log2 (c₆ + 2) + 2) + c_ns + c_oplus + 4) * L_N =
        c_CaseB * L_N := by dsimp only [d]; rw [hc_CaseB]; ring
    constructor <;> omega

/-- Theorem 2 (Mutually independent `m`-tuple finite Kolmogorov 0-1 law):
for fixed `m, k ≥ 1` and independence slack `α ≥ 0`, if `xStar` and `x` are mutually independent
`m`-tuples with matching individual complexities `C0(xStar i) = C0(x i)`, then every extending
`(m+k)`-tuple complexity profile of `xStar` transfers to `x` within `O_{m,k,α}(log N)`. -/
theorem kolmogorov_zero_one_law_independent_m_tuples (U : UniversalDecompressor)
    (m k α : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ C_mk : ℕ, ∀ (xStar x : Fin m → Str) (yStar : Fin k → Str),
      let uStar := Fin.append xStar yStar
      let N := C0 U (encodeTuple uStar)
      (∀ i : Fin m, C0 U (xStar i) = C0 U (x i)) →
      (List.ofFn (fun i => C0 U (xStar i))).sum ≤ C0 U (encodeTuple xStar) + α * Nat.log2 (N + 2) →
      (List.ofFn (fun i => C0 U (x i))).sum ≤ C0 U (encodeTuple x) + α * Nat.log2 (N + 2) →
      ∃ v : Fin k → Str, ∀ I : Finset (Fin (m + k)), I.Nonempty →
        |(C0 U (subtuple (Fin.append x v) I) : ℤ) - (C0 U (subtuple uStar I) : ℤ)| ≤
          (C_mk * Nat.log2 (N + 2) : ℕ) := by
  let r := m + k
  obtain ⟨c_proj, hproj⟩ := C0_subtuple_le U r
  obtain ⟨c_u, c_sim_m, c_first_m, hstep0⟩ := C0_step0_m_tuples U m k
  -- Compute the effective independence slack α' for shortest-program tuples (pStar, p)
  let c_entry0 := 2 * (Nat.log2 (c_proj + 2) + 2) + 1
  let c_ns0 := m * c_entry0
  let α' := α * (Nat.log2 (c_sim_m + 2) + 2) + c_sim_m + 2
  obtain ⟨C_core, hcore⟩ := profile_transport_fixed_length U m k α' hm hk
  -- Scale change factor between N = C0(xStar, yStar) and N_p = C0(pStar, yStar) ≤ N + c_ns0 * L_N + c_first_m
  let c_scale := Nat.log2 (c_ns0 + c_first_m + 3) + 2
  let C_mk := C_core * c_scale + 2 * (c_ns0 + c_first_m + c_sim_m) + 4
  refine ⟨C_mk, fun xStar x yStar => ?_⟩
  intro uStar N heq_C hind_Star hind_x
  set L_N := Nat.log2 (N + 2)
  have hLN_pos : 1 ≤ L_N := log2_pos_of_add_two N
  obtain ⟨pStar, hpStar_len, _, _, hpStar_sub⟩ := hstep0 xStar
  obtain ⟨p, hp_len, _, _, hp_sub⟩ := hstep0 x
  let ns : Fin m → ℕ := fun i => C0 U (xStar i)
  have hp_len' : ∀ i : Fin m, (p i).length = ns i := fun i => by rw [hp_len i, ← heq_C i]
  have hns_bound : ∀ z ∈ List.ofFn ns, z ≤ N + c_proj := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    have h1 := hproj uStar {Fin.castAdd k i}
    rw [subtuple_singleton] at h1
    simpa [uStar, Fin.append_left, ns] using h1
  have henc_ns : (encNatList (List.ofFn ns)).length ≤ c_ns0 * L_N := by
    have h1 := encNatList_length_le (List.ofFn ns) (N + c_proj) hns_bound
    rw [List.length_ofFn] at h1
    have h2 : Nat.log2 (N + c_proj + 2) ≤ (Nat.log2 (c_proj + 2) + 2) * L_N := by
      have ha := log2_add_const_le N c_proj
      have hb : Nat.log2 (c_proj + 2) + 1 ≤ (Nat.log2 (c_proj + 2) + 1) * L_N :=
        Nat.le_mul_of_pos_right _ hLN_pos
      nlinarith
    have h3 : 2 * Nat.log2 (N + c_proj + 2) + 1 ≤ c_entry0 * L_N := by
      dsimp only [c_entry0]; nlinarith
    calc (encNatList (List.ofFn ns)).length
        ≤ m * (2 * Nat.log2 (N + c_proj + 2) + 1) := h1
      _ ≤ m * (c_entry0 * L_N) := Nat.mul_le_mul_left m h3
      _ = c_ns0 * L_N := by dsimp only [c_ns0]; ring
  have henc_ns_x : (encNatList (List.ofFn (fun i => C0 U (x i)))).length ≤ c_ns0 * L_N := by
    have hfun : (fun i : Fin m => C0 U (x i)) = ns := funext fun i => (heq_C i).symm
    rw [hfun]; exact henc_ns
  -- Relate N_p := C0(pStar, yStar) to N = C0(xStar, yStar)
  let upStar := Fin.append pStar yStar
  set N_p := C0 U (encodeTuple upStar)
  set L_Np := Nat.log2 (N_p + 2)
  have hNp_bounds := hpStar_sub yStar Finset.univ
  rw [subtuple_univ, subtuple_univ] at hNp_bounds
  have hL_N_le_Np : L_N ≤ L_Np + Nat.log2 (c_sim_m + 2) + 1 := by
    have h1 : N + 2 ≤ N_p + c_sim_m + 2 := by dsimp only [N, N_p, uStar, upStar]; omega
    exact le_trans (log2_mono h1) (log2_add_const_le N_p c_sim_m)
  have hL_Np_le : L_Np ≤ c_scale * L_N := by
    have h1 : N_p + 2 ≤ (c_ns0 + c_first_m + 3) * (N + 2) := by
      have := log2_le_self (N + 2); nlinarith
    have h2 := le_trans (log2_mono h1) (log2_mul_le (c_ns0 + c_first_m + 3) (N + 2))
    have h3 : Nat.log2 (c_ns0 + c_first_m + 3) + 1 ≤ (Nat.log2 (c_ns0 + c_first_m + 3) + 1) * L_N :=
      Nat.le_mul_of_pos_right _ hLN_pos
    dsimp only [c_scale]; nlinarith
  -- Independence bounds for pStar and p at scale L_Np
  let I₀ : Finset (Fin r) := Finset.univ.filter fun i => i.1 < m
  have hsub_I0_gen : ∀ (q : Fin m → Str) (w : Fin k → Str),
      subtuple (Fin.append q w) I₀ = encodeTuple q := by
    intro q w
    unfold subtuple encodeTuple; congr 1
    have hsort : I₀.sort (· ≤ ·) = (List.finRange m).map (Fin.castAdd k) := by
      apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      · exact Finset.pairwise_sort I₀ (· ≤ ·)
      · exact (List.pairwise_le_finRange m).map _ fun _ _ h => h
      · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
          ((List.nodup_finRange m).map (Fin.castAdd_injective m k))]
        intro a
        simp only [Finset.mem_sort, I₀, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, List.mem_finRange, true_and]
        constructor
        · intro ha; exact ⟨⟨a.1, ha⟩, by ext; rfl⟩
        · rintro ⟨b, rfl⟩; exact b.2
    rw [hsort, List.map_map, List.ofFn_eq_map]
    refine List.map_congr_left fun i _ => by simp [Function.comp, Fin.append_left]
  have hLNp_pos : 1 ≤ L_Np := log2_pos_of_add_two N_p
  -- Note L_N ≤ (Nat.log2 (c_sim_m + 2) + 2) * L_Np; to keep α' independent of c_scale we bound
  -- directly using C0(xStar) ≤ C0(pStar) + c_sim_m and L_N ≤ L_Np + c_sim_m? Wait:
  -- N ≤ N_p + c_sim_m, so L_N ≤ (Nat.log2 (c_sim_m + 2) + 2) * L_Np!
  -- Wait: use α' * L_Np ≥ α * L_N + c_sim_m! Let's check: does α' need the factor (log2(c_sim_m+2)+2)?
  -- YES! Let's check: α * L_N ≤ α * (log2(c_sim_m+2)+2) * L_Np!
  have hC_xStar_le_pStar : C0 U (encodeTuple xStar) ≤ C0 U (encodeTuple pStar) + c_sim_m := by
    have := (hpStar_sub yStar I₀).1
    rwa [hsub_I0_gen, hsub_I0_gen] at this
  have hC_x_le_p : C0 U (encodeTuple x) ≤ C0 U (encodeTuple p) + c_sim_m := by
    have := (hp_sub yStar I₀).1
    rwa [hsub_I0_gen, hsub_I0_gen] at this
  have hns_x_eq : (List.ofFn (fun i => C0 U (x i))).sum = (List.ofFn ns).sum := by
    congr 1; apply List.ext_getElem <;> simp [ns, heq_C]
  have hL_N_mul : L_N ≤ (Nat.log2 (c_sim_m + 2) + 2) * L_Np := by
    have h1 : Nat.log2 (c_sim_m + 2) + 1 ≤ (Nat.log2 (c_sim_m + 2) + 1) * L_Np :=
      Nat.le_mul_of_pos_right _ hLNp_pos
    nlinarith
  have hα_mul : α * L_N + c_sim_m ≤ α' * L_Np := by
    have h1 : α * L_N ≤ α * ((Nat.log2 (c_sim_m + 2) + 2) * L_Np) := Nat.mul_le_mul_left α hL_N_mul
    have h2 : c_sim_m ≤ (c_sim_m + 2) * L_Np := le_trans (by omega) (Nat.le_mul_of_pos_right _ hLNp_pos)
    have hdist : α * ((Nat.log2 (c_sim_m + 2) + 2) * L_Np) + (c_sim_m + 2) * L_Np = α' * L_Np := by
      dsimp only [α']; ring
    linarith
  have hpStar_ind : (List.ofFn ns).sum ≤ C0 U (encodeTuple pStar) + α' * L_Np := by
    change (List.ofFn ns).sum ≤ C0 U (encodeTuple xStar) + α * L_N at hind_Star
    omega
  have hp_ind : (List.ofFn ns).sum ≤ C0 U (encodeTuple p) + α' * L_Np := by
    change (List.ofFn (fun i => C0 U (x i))).sum ≤ C0 U (encodeTuple x) + α * L_N at hind_x
    rw [hns_x_eq] at hind_x
    omega
  obtain ⟨v, hv⟩ := hcore ns pStar p yStar hpStar_len hp_len' hpStar_ind hp_ind
  refine ⟨v, fun I hI => ?_⟩
  have hcoreI := hv I hI
  have ⟨hS1, hS2⟩ := hpStar_sub yStar I
  have ⟨hX1, hX2⟩ := hp_sub v I
  have hCcore_mul : C_core * L_Np ≤ C_core * c_scale * L_N := by
    calc C_core * L_Np ≤ C_core * (c_scale * L_N) := Nat.mul_le_mul_left C_core hL_Np_le
      _ = C_core * c_scale * L_N := by ring
  have hconst_le : c_first_m + c_sim_m ≤ (c_first_m + c_sim_m) * L_N :=
    Nat.le_mul_of_pos_right _ hLN_pos
  have htot_le : C_core * L_Np + c_ns0 * L_N + c_first_m + c_sim_m ≤ C_mk * L_N := by
    have hdist : C_core * c_scale * L_N + c_ns0 * L_N + (c_first_m + c_sim_m) * L_N ≤ C_mk * L_N := by
      have : C_core * c_scale * L_N + c_ns0 * L_N + (c_first_m + c_sim_m) * L_N =
          (C_core * c_scale + c_ns0 + c_first_m + c_sim_m) * L_N := by ring
      rw [this]
      exact Nat.mul_le_mul_right L_N (by omega)
    linarith
  have hLNp_def : (C0 U (encodeTuple (Fin.append pStar yStar)) + 2).log2 = L_Np := rfl
  rw [abs_le] at hcoreI ⊢
  rw [hLNp_def] at hcoreI
  dsimp only [uStar]
  dsimp only [ns] at henc_ns
  constructor <;> omega

/-- Theorem 1 (Affirmative Resolution of `ARXC-30014` Question 5 — Finite Kolmogorov 0-1 Law):
for every fixed `k ≥ 1` and every optimal universal plain decompressor `U`, there exists `C_k`
such that for all strings `xStar, x` with `C0 U xStar = C0 U x` and every `k`-tuple `yStar`,
there exists a `k`-tuple `v` matching every nonempty sub-tuple complexity within
`C_k * Nat.log2 (C0 U (encodeTuple (Fin.cons xStar yStar)) + 2)`. -/
theorem kolmogorov_finite_zero_one_law (U : UniversalDecompressor) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C_k : ℕ, ∀ (xStar x : Str) (yStar : Fin k → Str),
      C0 U xStar = C0 U x →
      ∃ v : Fin k → Str, ∀ I : Finset (Fin (k + 1)), I.Nonempty →
        |(C0 U (subtuple (Fin.cons x v) I) : ℤ) -
          (C0 U (subtuple (Fin.cons xStar yStar) I) : ℤ)| ≤
          (C_k * Nat.log2 (C0 U (encodeTuple (Fin.cons xStar yStar)) + 2) : ℕ) := by
  obtain ⟨C_1k, h1k⟩ := kolmogorov_zero_one_law_independent_m_tuples U 1 k 0 le_rfl hk
  refine ⟨C_1k, fun xStar x yStar heq => ?_⟩
  let e : Fin (1 + k) ≃ Fin (k + 1) := finCongr (add_comm 1 k)
  let xS1 : Fin 1 → Str := fun _ => xStar
  let x1 : Fin 1 → Str := fun _ => x
  have hcons_eq : ∀ (a : Str) (w : Fin k → Str),
      List.ofFn (Fin.append (fun _ : Fin 1 => a) w) = List.ofFn (Fin.cons a w) := by
    intro a w
    apply List.ext_getElem
    · simp [add_comm]
    · intro i h1 h2
      simp only [List.length_ofFn] at h1 h2
      simp only [List.getElem_ofFn]
      cases i with
      | zero =>
        have h0 : (⟨0, h1⟩ : Fin (1 + k)) = Fin.castAdd k 0 := by ext; rfl
        rw [h0, Fin.append_left]; rfl
      | succ j =>
        have hj : (⟨j + 1, h1⟩ : Fin (1 + k)) = Fin.natAdd 1 ⟨j, by omega⟩ := by ext; simp; omega
        rw [hj, Fin.append_right]; rfl
  have henc_eq : ∀ (a : Str) (w : Fin k → Str),
      encodeTuple (Fin.append (fun _ : Fin 1 => a) w) = encodeTuple (Fin.cons a w) := by
    intro a w; unfold encodeTuple; rw [hcons_eq]
  have hsub_eq : ∀ (a : Str) (w : Fin k → Str) (I : Finset (Fin (k + 1))),
      subtuple (Fin.append (fun _ : Fin 1 => a) w) (I.map e.symm.toEmbedding) =
        subtuple (Fin.cons a w) I := by
    intro a w I
    unfold subtuple; congr 1
    have hsort : (I.map e.symm.toEmbedding).sort (· ≤ ·) = (I.sort (· ≤ ·)).map e.symm := by
      apply List.Perm.eq_of_pairwise (fun u v _ _ h1 h2 => le_antisymm h1 h2)
      · exact Finset.pairwise_sort _ _
      · exact (Finset.pairwise_sort I (· ≤ ·)).map _ fun _ _ h => h
      · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
          ((Finset.sort_nodup _ _).map e.symm.injective)]
        intro x; simp only [Finset.mem_sort, Finset.mem_map, List.mem_map, Equiv.coe_toEmbedding]
    rw [hsort, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    cases j using Fin.cases with
    | zero =>
      have h0 : e.symm 0 = Fin.castAdd k 0 := by ext; rfl
      simp [Function.comp, h0]
    | succ i =>
      have hi : e.symm i.succ = Fin.natAdd 1 i := by ext; simp [e]; omega
      simp [Function.comp, hi]
  have h1xS : (List.ofFn (fun i : Fin 1 => C0 U (xS1 i))).sum ≤
      C0 U (encodeTuple xS1) + 0 * Nat.log2 (C0 U (encodeTuple (Fin.append xS1 yStar)) + 2) := by
    simp [xS1, encodeTuple, encodeList]
  have h1x : (List.ofFn (fun i : Fin 1 => C0 U (x1 i))).sum ≤
      C0 U (encodeTuple x1) + 0 * Nat.log2 (C0 U (encodeTuple (Fin.append xS1 yStar)) + 2) := by
    simp [x1, encodeTuple, encodeList]
  obtain ⟨v, hv⟩ := h1k xS1 x1 yStar (fun _ => heq) h1xS h1x
  refine ⟨v, fun I hI => ?_⟩
  have hI' : (I.map e.symm.toEmbedding).Nonempty := Finset.Nonempty.map hI
  have hbound := hv (I.map e.symm.toEmbedding) hI'
  rwa [hsub_eq x v I, hsub_eq xStar yStar I, henc_eq xStar yStar] at hbound

/-- Bounded-complexity profile-set (Hausdorff distance) formulation of Question 5. -/
theorem kolmogorov_finite_zero_one_law_hausdorff (U : UniversalDecompressor) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C_k : ℕ, ∀ (xStar x : Str) (N : ℕ),
      C0 U xStar = C0 U x →
      (∀ yStar : Fin k → Str, C0 U (encodeTuple (Fin.cons xStar yStar)) ≤ N →
        ∃ v : Fin k → Str, ∀ I : Finset (Fin (k + 1)), I.Nonempty →
          |(C0 U (subtuple (Fin.cons x v) I) : ℤ) -
            (C0 U (subtuple (Fin.cons xStar yStar) I) : ℤ)| ≤ (C_k * Nat.log2 (N + 2) : ℕ)) ∧
      (∀ y : Fin k → Str, C0 U (encodeTuple (Fin.cons x y)) ≤ N →
        ∃ vStar : Fin k → Str, ∀ I : Finset (Fin (k + 1)), I.Nonempty →
          |(C0 U (subtuple (Fin.cons xStar vStar) I) : ℤ) -
            (C0 U (subtuple (Fin.cons x y) I) : ℤ)| ≤ (C_k * Nat.log2 (N + 2) : ℕ)) := by
  obtain ⟨C_k, hCk⟩ := kolmogorov_finite_zero_one_law U k hk
  refine ⟨C_k, fun xStar x N heq => ⟨fun yStar hN => ?_, fun y hN => ?_⟩⟩
  · obtain ⟨v, hv⟩ := hCk xStar x yStar heq
    refine ⟨v, fun I hI => le_trans (hv I hI) ?_⟩
    have hlog := log2_mono (by omega : C0 U (encodeTuple (Fin.cons xStar yStar)) + 2 ≤ N + 2)
    exact_mod_cast Nat.mul_le_mul_left C_k hlog
  · obtain ⟨vStar, hv⟩ := hCk x xStar y heq.symm
    refine ⟨vStar, fun I hI => le_trans (hv I hI) ?_⟩
    have hlog := log2_mono (by omega : C0 U (encodeTuple (Fin.cons x y)) + 2 ≤ N + 2)
    exact_mod_cast Nat.mul_le_mul_left C_k hlog

/-- Corollary (Near-equal complexity profile stability):
for every fixed `k ≥ 1` and optimal universal plain decompressor `U`, there exists `C_k` such that
whenever `|C0 U xStar - C0 U x| ≤ Δ`, every `(k+1)`-tuple complexity profile of `(xStar, yStar)`
is matched by some `(x, v)` within
`Δ + C_k * Nat.log2 (C0 U (encodeTuple (Fin.cons xStar yStar)) + Δ + 2)`. -/
theorem kolmogorov_zero_one_law_near_equal (U : UniversalDecompressor) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C_k : ℕ, ∀ (xStar x : Str) (yStar : Fin k → Str) (Δ : ℕ),
      |(C0 U xStar : ℤ) - (C0 U x : ℤ)| ≤ (Δ : ℕ) →
      ∃ v : Fin k → Str, ∀ I : Finset (Fin (k + 1)), I.Nonempty →
        |(C0 U (subtuple (Fin.cons x v) I) : ℤ) -
          (C0 U (subtuple (Fin.cons xStar yStar) I) : ℤ)| ≤
          (Δ + C_k * Nat.log2 (C0 U (encodeTuple (Fin.cons xStar yStar)) + Δ + 2) : ℕ) := by
  obtain ⟨cU, hcU⟩ := exists_code_of_universal U
  obtain ⟨c_id, hc_id⟩ := C_le_length_add U
  obtain ⟨c_proj, hproj⟩ := C0_subtuple_le U (k + 1)
  -- Machine A (at list length `len`): replace head `h` by `U.eval (h ++ suf) []` given `encStr q_I ++ suf`
  have hMachA : ∀ len : ℕ, ∃ cA : ℕ,
      ∀ (a b suf : Str) (w : Fin k → Str) (I : Finset (Fin (k + 1))),
        I.card = len → b ∈ U.eval (a ++ suf) [] →
        C0 U (subtuple (Fin.cons b w) I) ≤
          C0 U (subtuple (Fin.cons a w) I) +
            2 * Nat.log2 (C0 U (subtuple (Fin.cons a w) I) + 2) + suf.length + cA := by
    intro len
    let evalMid (qs : Str × Str) : Part (Str × List Str) :=
      (U.eval qs.1 []).bind fun sI =>
        (decodeList len sI : Part (List Str)).map fun lI => (qs.2, lI)
    have hevalMid : Partrec evalMid :=
      (U.partrec.comp Computable.fst (Computable.const [])).bind
        (((primrec_decodeList len).to_comp.ofOption.comp Computable.snd).map
          ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd).to₂).to₂
    let finishA (sl : Str × List Str) : Part Str :=
      (sl.2.head? : Part Str).bind fun hd =>
        (U.eval (hd ++ sl.1) []).map fun out => encodeList (out :: sl.2.tail)
    have hfinishA : Partrec finishA :=
      (Primrec.list_head?.to_comp.ofOption.comp Computable.snd).bind
        ((U.partrec.comp
            (Primrec.list_append.to_comp.comp Computable.snd
              (Computable.fst.comp Computable.fst))
            (Computable.const [])).map
          (primrec_encodeList.to_comp.comp
            (Computable.list_cons.comp Computable.snd
              (Primrec.list_tail.to_comp.comp
                (Computable.snd.comp (Computable.fst.comp Computable.fst))))).to₂).to₂
    let VA : Str → Str →. Str := fun q _ =>
      ((decStr q : Part (Str × Str)).bind evalMid).bind finishA
    have hVA : Partrec₂ VA :=
      ((((primrec_decStr.to_comp.ofOption).bind (hevalMid.comp Computable.snd).to₂).bind
        (hfinishA.comp Computable.snd).to₂).comp Computable.fst).to₂
    obtain ⟨cA, hcA⟩ := C_le_of_partrec U VA hVA
    refine ⟨cA + 1, fun a b suf w I hcard hb => ?_⟩
    by_cases h0 : (0 : Fin (k + 1)) ∈ I
    · have hsort0 : ∃ tl : List (Fin (k + 1)), I.sort (· ≤ ·) = 0 :: tl ∧ ∀ j ∈ tl, j ≠ 0 := by
        cases hs : I.sort (· ≤ ·) with
        | nil =>
          have := (Finset.mem_sort (· ≤ ·)).mpr h0
          rw [hs] at this; simp at this
        | cons x0 tl =>
          have hpw := Finset.pairwise_sort I (· ≤ ·)
          have hnd := Finset.sort_nodup I (· ≤ ·)
          rw [hs] at hpw hnd
          have hx0 : x0 = 0 := by
            have hm0 : (0 : Fin (k + 1)) ∈ x0 :: tl := by
              rw [← hs]; exact (Finset.mem_sort (· ≤ ·)).mpr h0
            rcases List.mem_cons.mp hm0 with rfl | hmem
            · rfl
            · exact le_antisymm ((List.pairwise_cons.mp hpw).1 0 hmem) (Fin.zero_le x0)
          subst hx0
          refine ⟨tl, rfl, fun j hj hEq => ?_⟩
          exact (List.nodup_cons.mp hnd).1 (hEq ▸ hj)
      obtain ⟨tl, htl, htl_ne⟩ := hsort0
      have htail_eq : tl.map (Fin.cons b w) = tl.map (Fin.cons a w) := by
        refine List.map_congr_left fun j hj => ?_
        have hne := htl_ne j hj
        cases j using Fin.cases with
        | zero => exact absurd rfl hne
        | succ _ => rfl
      have hsub_a : subtuple (Fin.cons a w) I = encodeList (a :: tl.map (Fin.cons a w)) := by
        unfold subtuple; rw [htl, List.map_cons]; rfl
      have hsub_b : subtuple (Fin.cons b w) I = encodeList (b :: tl.map (Fin.cons a w)) := by
        unfold subtuple; rw [htl, List.map_cons, htail_eq]; rfl
      have hlen_a : (a :: tl.map (Fin.cons a w)).length = len := by
        have hlen_s : (I.sort (· ≤ ·)).length = len := by rw [Finset.length_sort, hcard]
        rw [htl] at hlen_s
        simpa using hlen_s
      obtain ⟨qI, hqI_len, hqI⟩ := exists_min_program U (subtuple (Fin.cons a w) I) []
      have hmem : subtuple (Fin.cons b w) I ∈ VA (encStr qI ++ suf) [] := by
        have hd : decodeList len (subtuple (Fin.cons a w) I) = some (a :: tl.map (Fin.cons a w)) := by
          rw [hsub_a]; simpa [hlen_a] using decodeList_encodeList (a :: tl.map (Fin.cons a w))
        simp only [VA, decStr_encStr, Part.coe_some, Part.bind_some, Part.mem_bind_iff]
        refine ⟨(suf, a :: tl.map (Fin.cons a w)), ?_, ?_⟩
        · simp only [evalMid, Part.mem_bind_iff, Part.mem_map_iff]
          exact ⟨subtuple (Fin.cons a w) I, hqI, a :: tl.map (Fin.cons a w), by simp [hd], rfl⟩
        · simp only [finishA, List.head?_cons, List.tail_cons, Part.coe_some, Part.bind_some,
            Part.mem_map_iff]
          exact ⟨b, hb, hsub_b.symm⟩
      have hC := hcA (encStr qI ++ suf) [] _ hmem
      rw [List.length_append] at hC
      have hlen_qI := encStr_length_le qI
      unfold C0
      rw [hqI_len] at hlen_qI
      omega
    · have hsub_eq : subtuple (Fin.cons b w) I = subtuple (Fin.cons a w) I := by
        unfold subtuple; congr 1
        refine List.map_congr_left fun j hj => ?_
        have hjI : j ∈ I := (Finset.mem_sort (· ≤ ·)).mp hj
        cases j using Fin.cases with
        | zero => exact absurd hjI h0
        | succ _ => rfl
      rw [hsub_eq]; omega
  -- Machine B (at list length `len`): replace head `x` by `(firstProgSearch cU n x).take n_min`
  have hMachB : ∀ len : ℕ, ∃ cB : ℕ,
      ∀ (x p : Str) (n n_min : ℕ) (w : Fin k → Str) (I : Finset (Fin (k + 1))),
        I.card = len → p ∈ firstProgSearch cU n x →
        C0 U (subtuple (Fin.cons (p.take n_min) w) I) ≤
          C0 U (subtuple (Fin.cons x w) I) +
            2 * Nat.log2 (n + 2) + 2 * Nat.log2 (n_min + 2) + cB := by
    intro len
    let parseB (q : Str) : Option ((ℕ × ℕ) × Str) :=
      (decNat q).bind fun a => (decNat a.2).map fun b => ((a.1, b.1), b.2)
    have hparseB : Primrec parseB :=
      Primrec.option_bind primrec_decNat
        (Primrec.option_map (primrec_decNat.comp (Primrec.snd.comp Primrec.snd))
          (((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)).pair
            (Primrec.snd.comp Primrec.snd)))
    let evalB (nnq : (ℕ × ℕ) × Str) : Part ((ℕ × ℕ) × List Str) :=
      (U.eval nnq.2 []).bind fun sI =>
        (decodeList len sI : Part (List Str)).map fun lI => (nnq.1, lI)
    have hevalB : Partrec evalB :=
      (U.partrec.comp Computable.snd (Computable.const [])).bind
        (((primrec_decodeList len).to_comp.ofOption.comp Computable.snd).map
          ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd).to₂).to₂
    let finishB (nnl : (ℕ × ℕ) × List Str) : Part Str :=
      (nnl.2.head? : Part Str).bind fun hd =>
        (firstProgSearch cU nnl.1.1 hd).map fun p => encodeList (p.take nnl.1.2 :: nnl.2.tail)
    have hfinishB : Partrec finishB :=
      (Primrec.list_head?.to_comp.ofOption.comp Computable.snd).bind
        (((partrec_firstProgSearch cU).comp
            (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd).map
          (primrec_encodeList.to_comp.comp
            (Computable.list_cons.comp
              (Primrec.list_take.to_comp.comp
                (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
                Computable.snd)
              (Primrec.list_tail.to_comp.comp
                (Computable.snd.comp (Computable.fst.comp Computable.fst))))).to₂).to₂
    let VB : Str → Str →. Str := fun q _ =>
      ((parseB q : Part ((ℕ × ℕ) × Str)).bind evalB).bind finishB
    have hVB : Partrec₂ VB :=
      ((((hparseB.to_comp.ofOption).bind (hevalB.comp Computable.snd).to₂).bind
        (hfinishB.comp Computable.snd).to₂).comp Computable.fst).to₂
    obtain ⟨cB, hcB⟩ := C_le_of_partrec U VB hVB
    refine ⟨cB + 2, fun x p n n_min w I hcard hp => ?_⟩
    by_cases h0 : (0 : Fin (k + 1)) ∈ I
    · have hsort0 : ∃ tl : List (Fin (k + 1)), I.sort (· ≤ ·) = 0 :: tl ∧ ∀ j ∈ tl, j ≠ 0 := by
        cases hs : I.sort (· ≤ ·) with
        | nil =>
          have := (Finset.mem_sort (· ≤ ·)).mpr h0
          rw [hs] at this; simp at this
        | cons x0 tl =>
          have hpw := Finset.pairwise_sort I (· ≤ ·)
          have hnd := Finset.sort_nodup I (· ≤ ·)
          rw [hs] at hpw hnd
          have hx0 : x0 = 0 := by
            have hm0 : (0 : Fin (k + 1)) ∈ x0 :: tl := by
              rw [← hs]; exact (Finset.mem_sort (· ≤ ·)).mpr h0
            rcases List.mem_cons.mp hm0 with rfl | hmem
            · rfl
            · exact le_antisymm ((List.pairwise_cons.mp hpw).1 0 hmem) (Fin.zero_le x0)
          subst hx0
          refine ⟨tl, rfl, fun j hj hEq => ?_⟩
          exact (List.nodup_cons.mp hnd).1 (hEq ▸ hj)
      obtain ⟨tl, htl, htl_ne⟩ := hsort0
      have htail_eq : tl.map (Fin.cons (p.take n_min) w) = tl.map (Fin.cons x w) := by
        refine List.map_congr_left fun j hj => ?_
        have hne := htl_ne j hj
        cases j using Fin.cases with
        | zero => exact absurd rfl hne
        | succ _ => rfl
      have hsub_x : subtuple (Fin.cons x w) I = encodeList (x :: tl.map (Fin.cons x w)) := by
        unfold subtuple; rw [htl, List.map_cons]; rfl
      have hsub_p : subtuple (Fin.cons (p.take n_min) w) I =
          encodeList (p.take n_min :: tl.map (Fin.cons x w)) := by
        unfold subtuple; rw [htl, List.map_cons, htail_eq]; rfl
      have hlen_x : (x :: tl.map (Fin.cons x w)).length = len := by
        have hlen_s : (I.sort (· ≤ ·)).length = len := by rw [Finset.length_sort, hcard]
        rw [htl] at hlen_s
        simpa using hlen_s
      obtain ⟨qI, hqI_len, hqI⟩ := exists_min_program U (subtuple (Fin.cons x w) I) []
      let prog := encNat n ++ encNat n_min ++ qI
      have hmem : subtuple (Fin.cons (p.take n_min) w) I ∈ VB prog [] := by
        have hpB : parseB prog = some ((n, n_min), qI) := by
          simp [parseB, prog, List.append_assoc, decNat_encNat]
        have hd : decodeList len (subtuple (Fin.cons x w) I) = some (x :: tl.map (Fin.cons x w)) := by
          rw [hsub_x]; simpa [hlen_x] using decodeList_encodeList (x :: tl.map (Fin.cons x w))
        simp only [VB, hpB, Part.coe_some, Part.bind_some, Part.mem_bind_iff]
        refine ⟨((n, n_min), x :: tl.map (Fin.cons x w)), ?_, ?_⟩
        · simp only [evalB, Part.mem_bind_iff, Part.mem_map_iff]
          exact ⟨subtuple (Fin.cons x w) I, hqI, x :: tl.map (Fin.cons x w), by simp [hd], rfl⟩
        · simp only [finishB, List.head?_cons, List.tail_cons, Part.coe_some, Part.bind_some,
            Part.mem_map_iff]
          exact ⟨p, hp, hsub_p.symm⟩
      have hC := hcB prog [] _ hmem
      have hlen_p : prog.length = (encNat n).length + (encNat n_min).length + qI.length := by
        simp [prog, List.length_append, add_assoc]
      have hn1 := encNat_length_le n
      have hn2 := encNat_length_le n_min
      unfold C0
      rw [hlen_p, hqI_len] at hC
      omega
    · have hsub_eq : subtuple (Fin.cons (p.take n_min) w) I = subtuple (Fin.cons x w) I := by
        unfold subtuple; congr 1
        refine List.map_congr_left fun j hj => ?_
        have hjI : j ∈ I := (Finset.mem_sort (· ≤ ·)).mp hj
        cases j using Fin.cases with
        | zero => exact absurd hjI h0
        | succ _ => rfl
      rw [hsub_eq]; omega
  -- Uniformize cA and cB over len ∈ Finset.range (k + 2)
  have hUnif : ∀ s : Finset ℕ, ∃ cA cB : ℕ, ∀ len ∈ s,
      (∀ (a b suf : Str) (w : Fin k → Str) (I : Finset (Fin (k + 1))),
        I.card = len → b ∈ U.eval (a ++ suf) [] →
        C0 U (subtuple (Fin.cons b w) I) ≤
          C0 U (subtuple (Fin.cons a w) I) +
            2 * Nat.log2 (C0 U (subtuple (Fin.cons a w) I) + 2) + suf.length + cA) ∧
      (∀ (x p : Str) (n n_min : ℕ) (w : Fin k → Str) (I : Finset (Fin (k + 1))),
        I.card = len → p ∈ firstProgSearch cU n x →
        C0 U (subtuple (Fin.cons (p.take n_min) w) I) ≤
          C0 U (subtuple (Fin.cons x w) I) +
            2 * Nat.log2 (n + 2) + 2 * Nat.log2 (n_min + 2) + cB) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, 0, by simp⟩
    | insert a s' _ ih =>
      obtain ⟨cA1, hA1⟩ := hMachA a
      obtain ⟨cB1, hB1⟩ := hMachB a
      obtain ⟨cA2, cB2, h2⟩ := ih
      refine ⟨max cA1 cA2, max cB1 cB2, fun len hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact ⟨fun a' b suf w I hc hb => le_trans (hA1 a' b suf w I hc hb) (by omega),
          fun x p n nm w I hc hp => le_trans (hB1 x p n nm w I hc hp) (by omega)⟩
      · exact ⟨fun a' b suf w I hc hb => le_trans ((h2 len hl').1 a' b suf w I hc hb) (by omega),
          fun x p n nm w I hc hp => le_trans ((h2 len hl').2 x p n nm w I hc hp) (by omega)⟩
  obtain ⟨cA, cB, hAB⟩ := hUnif (Finset.range (k + 2))
  have hA : ∀ (a b suf : Str) (w : Fin k → Str) (I : Finset (Fin (k + 1))),
      b ∈ U.eval (a ++ suf) [] →
      C0 U (subtuple (Fin.cons b w) I) ≤
        C0 U (subtuple (Fin.cons a w) I) +
          2 * Nat.log2 (C0 U (subtuple (Fin.cons a w) I) + 2) + suf.length + cA := by
    intro a b suf w I hb
    have hlt : I.card < k + 2 := by
      have := Finset.card_le_univ I; simp at this; omega
    exact (hAB I.card (Finset.mem_range.mpr hlt)).1 a b suf w I rfl hb
  have hB : ∀ (x p : Str) (n n_min : ℕ) (w : Fin k → Str) (I : Finset (Fin (k + 1))),
      p ∈ firstProgSearch cU n x →
      C0 U (subtuple (Fin.cons (p.take n_min) w) I) ≤
        C0 U (subtuple (Fin.cons x w) I) +
          2 * Nat.log2 (n + 2) + 2 * Nat.log2 (n_min + 2) + cB := by
    intro x p n nm w I hp
    have hlt : I.card < k + 2 := by
      have := Finset.card_le_univ I; simp at this; omega
    exact (hAB I.card (Finset.mem_range.mpr hlt)).2 x p n nm w I rfl hp
  -- Universal incompressibility slack α' for truncated shortest programs pStar' and p'
  obtain ⟨c_K, hc_K⟩ : ∃ x : ℕ, x = 3 + 3 * c_proj + cA + c_id + 10 := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ x : ℕ, x = 2 * (Nat.log2 c_K + 2) + cA + 4 := ⟨_, rfl⟩
  obtain ⟨C_core, hcore⟩ := profile_transport_fixed_length U 1 k α' le_rfl hk
  -- Scale constants relating N_p and N
  obtain ⟨c_Np, hc_Np⟩ : ∃ x : ℕ, x = 4 * (Nat.log2 (c_proj + 2) + 2) + cB + 4 := ⟨_, rfl⟩
  obtain ⟨c_sc, hc_sc⟩ : ∃ x : ℕ, x = Nat.log2 (c_Np + 3) + 2 := ⟨_, rfl⟩
  obtain ⟨c_big, hc_big⟩ : ∃ x : ℕ, x = c_Np + c_proj + C_core * c_sc + 5 := ⟨_, rfl⟩
  obtain ⟨c_logBig, hc_logBig⟩ : ∃ x : ℕ, x = 2 * (Nat.log2 (c_big + 2) + 2) := ⟨_, rfl⟩
  obtain ⟨C_k, hC_k⟩ : ∃ x : ℕ,
      x = C_core * c_sc + c_logBig + 4 * (Nat.log2 (c_proj + 2) + 2) + cA + cB + 12 := ⟨_, rfl⟩
  refine ⟨C_k, fun xStar x yStar Δ hΔ => ?_⟩
  set N := C0 U (encodeTuple (Fin.cons xStar yStar))
  set L_N := Nat.log2 (N + 2)
  set L_ND := Nat.log2 (N + Δ + 2)
  have hLN_pos : 1 ≤ L_N := log2_pos_of_add_two N
  have hLN_le_LND : L_N ≤ L_ND := log2_mono (by omega)
  have hLND_pos : 1 ≤ L_ND := le_trans hLN_pos hLN_le_LND
  let n₁ := C0 U xStar
  let n₂ := C0 U x
  let n_min := min n₁ n₂
  obtain ⟨pStar, hpStar_s, hpStar_len, hpStar_eval⟩ := firstProgSearch_spec hcU xStar
  obtain ⟨p, hp_s, hp_len, hp_eval⟩ := firstProgSearch_spec hcU x
  let pStar' := pStar.take n_min
  let p' := p.take n_min
  have hpStar'_len : pStar'.length = n_min := by simp [pStar', hpStar_len, n_min, n₁]
  have hp'_len : p'.length = n_min := by simp [p', hp_len, n_min, n₂]
  have hpStar_split : pStar' ++ pStar.drop n_min = pStar := List.take_append_drop n_min pStar
  have hp_split : p' ++ p.drop n_min = p := List.take_append_drop n_min p
  have hdrop1_len : (pStar.drop n_min).length = n₁ - n_min := by simp [hpStar_len, n₁]
  have hdrop2_len : (p.drop n_min).length = n₂ - n_min := by simp [hp_len, n₂]
  have hdiff1 : n₁ - n_min ≤ Δ := by
    rw [abs_le] at hΔ; dsimp only [n_min, n₁, n₂]; omega
  have hdiff2 : n₂ - n_min ≤ Δ := by
    rw [abs_le] at hΔ; dsimp only [n_min, n₁, n₂]; omega
  -- Equiv between Fin (1 + k) and Fin (k + 1)
  let e : Fin (1 + k) ≃ Fin (k + 1) := finCongr (add_comm 1 k)
  have hcons_eq : ∀ (a : Str) (w : Fin k → Str),
      List.ofFn (Fin.append (fun _ : Fin 1 => a) w) = List.ofFn (Fin.cons a w) := by
    intro a w
    apply List.ext_getElem
    · simp [add_comm]
    · intro i h1 h2
      simp only [List.length_ofFn] at h1 h2
      simp only [List.getElem_ofFn]
      cases i with
      | zero =>
        have h0 : (⟨0, h1⟩ : Fin (1 + k)) = Fin.castAdd k 0 := by ext; rfl
        rw [h0, Fin.append_left]; rfl
      | succ j =>
        have hj : (⟨j + 1, h1⟩ : Fin (1 + k)) = Fin.natAdd 1 ⟨j, by omega⟩ := by ext; simp; omega
        rw [hj, Fin.append_right]; rfl
  have henc_eq : ∀ (a : Str) (w : Fin k → Str),
      encodeTuple (Fin.append (fun _ : Fin 1 => a) w) = encodeTuple (Fin.cons a w) := by
    intro a w; unfold encodeTuple; rw [hcons_eq]
  have hsub_eq : ∀ (a : Str) (w : Fin k → Str) (I : Finset (Fin (k + 1))),
      subtuple (Fin.append (fun _ : Fin 1 => a) w) (I.map e.symm.toEmbedding) =
        subtuple (Fin.cons a w) I := by
    intro a w I
    unfold subtuple; congr 1
    have hsort : (I.map e.symm.toEmbedding).sort (· ≤ ·) = (I.sort (· ≤ ·)).map e.symm := by
      apply List.Perm.eq_of_pairwise (fun u v _ _ h1 h2 => le_antisymm h1 h2)
      · exact Finset.pairwise_sort _ _
      · exact (Finset.pairwise_sort I (· ≤ ·)).map _ fun _ _ h => h
      · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
          ((Finset.sort_nodup _ _).map e.symm.injective)]
        intro x; simp only [Finset.mem_sort, Finset.mem_map, List.mem_map, Equiv.coe_toEmbedding]
    rw [hsort, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    cases j using Fin.cases with
    | zero =>
      have h0 : e.symm 0 = Fin.castAdd k 0 := by ext; rfl
      simp [Function.comp, h0]
    | succ i =>
      have hi : e.symm i.succ = Fin.natAdd 1 i := by ext; simp [e]; omega
      simp [Function.comp, hi]
  -- Bounds on N_p := C0 U (encodeTuple (Fin.cons pStar' yStar))
  set N_p := C0 U (encodeTuple (Fin.cons pStar' yStar))
  set L_Np := Nat.log2 (N_p + 2)
  have hLNp_pos : 1 ≤ L_Np := log2_pos_of_add_two N_p
  have hn1_le : n₁ ≤ N + c_proj := by
    have := hproj (Fin.cons xStar yStar) {0}
    simpa [subtuple_singleton, n₁, N] using this
  have hlog_n1 : Nat.log2 (n₁ + 2) ≤ (Nat.log2 (c_proj + 2) + 2) * L_N := by
    have h1 := le_trans (log2_mono (by omega : n₁ + 2 ≤ N + c_proj + 2)) (log2_add_const_le N c_proj)
    have h2 : Nat.log2 (c_proj + 2) + 1 ≤ (Nat.log2 (c_proj + 2) + 1) * L_N :=
      Nat.le_mul_of_pos_right _ hLN_pos
    have hLN_def : L_N = Nat.log2 (N + 2) := rfl
    rw [← hLN_def] at h1
    linarith only [h1, h2]
  have hlog_n2 : Nat.log2 (n₂ + 2) ≤ (Nat.log2 (c_proj + 2) + 2) * L_ND := by
    have hn2_le : n₂ ≤ N + Δ + c_proj := by rw [abs_le] at hΔ; omega
    have h1 := le_trans (log2_mono (by omega : n₂ + 2 ≤ (N + Δ) + c_proj + 2))
      (log2_add_const_le (N + Δ) c_proj)
    have h2 : Nat.log2 (c_proj + 2) + 1 ≤ (Nat.log2 (c_proj + 2) + 1) * L_ND :=
      Nat.le_mul_of_pos_right _ hLND_pos
    have hLND_def : L_ND = Nat.log2 (N + Δ + 2) := rfl
    rw [← hLND_def] at h1
    linarith only [h1, h2]
  have hlog_nmin : Nat.log2 (n_min + 2) ≤ (Nat.log2 (c_proj + 2) + 2) * L_N :=
    le_trans (log2_mono (by dsimp only [n_min]; omega)) hlog_n1
  -- Bound N_p ≤ N + c_Np * L_N and L_Np ≤ c_sc * L_N
  have hNp_le : N_p ≤ N + c_Np * L_N := by
    have h1 := hB xStar pStar n₁ n_min yStar Finset.univ hpStar_s
    rw [subtuple_univ, subtuple_univ] at h1
    have hcb : cB ≤ (cB + 4) * L_N := le_trans (by omega) (Nat.le_mul_of_pos_right _ hLN_pos)
    have hdist : 2 * ((Nat.log2 (c_proj + 2) + 2) * L_N) + 2 * ((Nat.log2 (c_proj + 2) + 2) * L_N) +
        (cB + 4) * L_N = c_Np * L_N := by rw [hc_Np]; ring
    linarith only [h1, hlog_n1, hlog_nmin, hcb, hdist]
  have hLNp_le : L_Np ≤ c_sc * L_N := by
    have h1 : N_p + 2 ≤ (c_Np + 3) * (N + 2) := by
      have hLle := log2_le_self (N + 2); nlinarith only [hNp_le, hLle]
    have h2 := le_trans (log2_mono h1) (log2_mul_le (c_Np + 3) (N + 2))
    have h3 : Nat.log2 (c_Np + 3) + 1 ≤ (Nat.log2 (c_Np + 3) + 1) * L_N :=
      Nat.le_mul_of_pos_right _ hLN_pos
    have hLN_def : L_N = Nat.log2 (N + 2) := rfl
    have hLNp_def : L_Np = Nat.log2 (N_p + 2) := rfl
    rw [← hLN_def, ← hLNp_def] at h2
    rw [hc_sc]; linarith only [h2, h3]
  -- Incompressibility of pStar' and p' at scale L_Np (independent of Δ!)
  have hCpStar'_le : C0 U pStar' ≤ N_p + c_proj := by
    have := hproj (Fin.cons pStar' yStar) {0}
    simpa [subtuple_singleton, N_p] using this
  have hA_pStar' : n_min ≤ C0 U pStar' + 2 * Nat.log2 (C0 U pStar' + 2) + cA := by
    have h1 := hA pStar' xStar (pStar.drop n_min) yStar {0} (by rwa [hpStar_split])
    simp only [subtuple_singleton, Fin.cons_zero, hdrop1_len] at h1
    dsimp only [n₁, n_min] at h1 ⊢; omega
  have hA_p' : n_min ≤ C0 U p' + 2 * Nat.log2 (C0 U p' + 2) + cA := by
    have h1 := hA p' x (p.drop n_min) yStar {0} (by rwa [hp_split])
    simp only [subtuple_singleton, Fin.cons_zero, hdrop2_len] at h1
    dsimp only [n₂, n_min] at h1 ⊢; omega
  have hnmin_le_Np : n_min + c_id + 2 ≤ c_K * (N_p + 2) := by
    have hlog_le := log2_le_self (C0 U pStar' + 2)
    rw [hc_K]
    nlinarith only [hA_pStar', hCpStar'_le, hlog_le]
  have hlog_nmin_Np : Nat.log2 (n_min + c_id + 2) ≤ (Nat.log2 c_K + 2) * L_Np := by
    have h1 := le_trans (log2_mono hnmin_le_Np) (log2_mul_le c_K (N_p + 2))
    have h2 : Nat.log2 c_K + 1 ≤ (Nat.log2 c_K + 1) * L_Np := Nat.le_mul_of_pos_right _ hLNp_pos
    have hLNp_def : L_Np = Nat.log2 (N_p + 2) := rfl
    rw [← hLNp_def] at h1
    linarith only [h1, h2]
  have hCpStar'_ub : C0 U pStar' ≤ n_min + c_id := by
    simpa [C0, hpStar'_len] using hc_id pStar' []
  have hCp'_ub : C0 U p' ≤ n_min + c_id := by
    simpa [C0, hp'_len] using hc_id p' []
  have hα_bound : 2 * Nat.log2 (n_min + c_id + 2) + cA ≤ α' * L_Np := by
    have hcA_le : cA ≤ (cA + 4) * L_Np := le_trans (by omega) (Nat.le_mul_of_pos_right _ hLNp_pos)
    have hdist : 2 * ((Nat.log2 c_K + 2) * L_Np) + (cA + 4) * L_Np = α' * L_Np := by
      rw [hα']; ring
    linarith only [hlog_nmin_Np, hcA_le, hdist]
  -- Apply profile_transport_fixed_length at m = 1!
  let ns1 : Fin 1 → ℕ := fun _ => n_min
  let pS1 : Fin 1 → Str := fun _ => pStar'
  let p1 : Fin 1 → Str := fun _ => p'
  have hN_p_eq : C0 U (encodeTuple (Fin.append pS1 yStar)) = N_p := by
    rw [henc_eq]
  have hpS1_ind : (List.ofFn ns1).sum ≤
      C0 U (encodeTuple pS1) + α' * Nat.log2 (C0 U (encodeTuple (Fin.append pS1 yStar)) + 2) := by
    rw [hN_p_eq]
    simp only [ns1, pS1, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, add_zero,
      encodeTuple, encodeList]
    have hlog := log2_mono (by omega : C0 U pStar' + 2 ≤ n_min + c_id + 2)
    have hLNp_def : L_Np = Nat.log2 (N_p + 2) := rfl
    rw [← hLNp_def]; omega
  have hp1_ind : (List.ofFn ns1).sum ≤
      C0 U (encodeTuple p1) + α' * Nat.log2 (C0 U (encodeTuple (Fin.append pS1 yStar)) + 2) := by
    rw [hN_p_eq]
    simp only [ns1, p1, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, add_zero,
      encodeTuple, encodeList]
    have hlog := log2_mono (by omega : C0 U p' + 2 ≤ n_min + c_id + 2)
    have hLNp_def : L_Np = Nat.log2 (N_p + 2) := rfl
    rw [← hLNp_def]; omega
  obtain ⟨v, hv⟩ := hcore ns1 pS1 p1 yStar (fun _ => hpStar'_len) (fun _ => hp'_len) hpS1_ind hp1_ind
  refine ⟨v, fun I hI => ?_⟩
  have hI' : (I.map e.symm.toEmbedding).Nonempty := Finset.Nonempty.map hI
  have hcoreI := hv (I.map e.symm.toEmbedding) hI'
  rw [hsub_eq p' v I, hsub_eq pStar' yStar I, hN_p_eq] at hcoreI
  -- Machine A and B comparisons for I
  have hA_x := hA p' x (p.drop n_min) v I (by rwa [hp_split])
  have hA_xS := hA pStar' xStar (pStar.drop n_min) yStar I (by rwa [hpStar_split])
  have hB_x := hB x p n₂ n_min v I hp_s
  have hB_xS := hB xStar pStar n₁ n_min yStar I hpStar_s
  rw [hdrop2_len] at hA_x
  rw [hdrop1_len] at hA_xS
  -- Bound the log terms inside hA_x and hA_xS by c_logBig * L_N
  have hCcore_mul : C_core * L_Np ≤ C_core * c_sc * L_N := by
    calc C_core * L_Np ≤ C_core * (c_sc * L_N) := Nat.mul_le_mul_left C_core hLNp_le
      _ = C_core * c_sc * L_N := by ring
  have hsub_pS_le : C0 U (subtuple (Fin.cons pStar' yStar) I) ≤ N_p + c_proj := hproj _ I
  have hsub_p_le : C0 U (subtuple (Fin.cons p' v) I) ≤ N_p + c_proj + C_core * L_Np := by
    rw [abs_le] at hcoreI
    have hLNp_def : L_Np = Nat.log2 (N_p + 2) := rfl
    rw [← hLNp_def] at hcoreI
    omega
  have hlog_pS : 2 * Nat.log2 (C0 U (subtuple (Fin.cons pStar' yStar) I) + 2) ≤ c_logBig * L_N := by
    have ha : C0 U (subtuple (Fin.cons pStar' yStar) I) + 2 ≤ (c_big + 2) * (N + 2) := by
      have hLle : L_N ≤ N + 2 := log2_le_self (N + 2)
      have h2 : c_Np + c_proj ≤ c_big := by omega
      nlinarith only [hsub_pS_le, hNp_le, hLle, h2]
    have hb := le_trans (log2_mono ha) (log2_mul_le (c_big + 2) (N + 2))
    have hc : Nat.log2 (c_big + 2) + 1 ≤ (Nat.log2 (c_big + 2) + 1) * L_N :=
      Nat.le_mul_of_pos_right _ hLN_pos
    have hLN_def : L_N = Nat.log2 (N + 2) := rfl
    rw [← hLN_def] at hb
    rw [hc_logBig]; linarith only [hb, hc]
  have hlog_p : 2 * Nat.log2 (C0 U (subtuple (Fin.cons p' v) I) + 2) ≤ c_logBig * L_N := by
    have ha : C0 U (subtuple (Fin.cons p' v) I) + 2 ≤ (c_big + 2) * (N + 2) := by
      have hLle : L_N ≤ N + 2 := log2_le_self (N + 2)
      have hcp_le : c_proj ≤ c_proj * (N + 2) := Nat.le_mul_of_pos_right c_proj (by omega)
      have h1 : (c_Np + C_core * c_sc) * L_N ≤ (c_Np + C_core * c_sc) * (N + 2) :=
        Nat.mul_le_mul_left _ hLle
      have h2 : c_Np * L_N + C_core * c_sc * L_N = (c_Np + C_core * c_sc) * L_N := by ring
      have h3 : (c_Np + C_core * c_sc) * (N + 2) + c_proj * (N + 2) + (N + 2) =
          (c_Np + c_proj + C_core * c_sc + 1) * (N + 2) := by ring
      have h4 : (c_Np + c_proj + C_core * c_sc + 1) * (N + 2) ≤ (c_big + 2) * (N + 2) :=
        Nat.mul_le_mul_right (N + 2) (by omega)
      linarith only [hsub_p_le, hNp_le, hCcore_mul, hcp_le, h1, h2, h3, h4]
    have hb := le_trans (log2_mono ha) (log2_mul_le (c_big + 2) (N + 2))
    have hc : Nat.log2 (c_big + 2) + 1 ≤ (Nat.log2 (c_big + 2) + 1) * L_N :=
      Nat.le_mul_of_pos_right _ hLN_pos
    have hLN_def : L_N = Nat.log2 (N + 2) := rfl
    rw [← hLN_def] at hb
    rw [hc_logBig]; linarith only [hb, hc]
  -- Final triangle inequality in both directions
  have hAB_const : cA + cB ≤ (cA + cB + 12) * L_ND :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ hLND_pos)
  have hw_le_z : (Nat.log2 (c_proj + 2) + 2) * L_N ≤ (Nat.log2 (c_proj + 2) + 2) * L_ND :=
    Nat.mul_le_mul_left _ hLN_le_LND
  have htot : C_core * L_Np + c_logBig * L_N +
      2 * ((Nat.log2 (c_proj + 2) + 2) * L_ND) + 2 * ((Nat.log2 (c_proj + 2) + 2) * L_N) +
      cA + cB ≤ C_k * L_ND := by
    have h1 : C_core * c_sc * L_N ≤ C_core * c_sc * L_ND := Nat.mul_le_mul_left _ hLN_le_LND
    have h2 : c_logBig * L_N ≤ c_logBig * L_ND := Nat.mul_le_mul_left _ hLN_le_LND
    have h3 : 2 * ((Nat.log2 (c_proj + 2) + 2) * L_N) ≤ 2 * ((Nat.log2 (c_proj + 2) + 2) * L_ND) :=
      Nat.mul_le_mul_left _ hw_le_z
    have hdist : C_core * c_sc * L_ND + c_logBig * L_ND +
        2 * ((Nat.log2 (c_proj + 2) + 2) * L_ND) + 2 * ((Nat.log2 (c_proj + 2) + 2) * L_ND) +
        (cA + cB + 12) * L_ND = C_k * L_ND := by rw [hC_k]; ring
    linarith only [hCcore_mul, h1, h2, h3, hAB_const, hdist]
  have hLNp_def : L_Np = Nat.log2 (N_p + 2) := rfl
  change C0 U (subtuple (Fin.cons p' v) I) ≤ _ at hB_x
  change C0 U (subtuple (Fin.cons pStar' yStar) I) ≤ _ at hB_xS
  rw [abs_le] at hcoreI ⊢
  rw [← hLNp_def] at hcoreI
  constructor <;> omega

end MainTheorems

end KolmogorovFiniteZeroOneLaw
