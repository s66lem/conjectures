import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Adjacencies in standard Young tableaux (Linusson–Potka–Sulzgruber, Conjecture 6.8)

A standard filling of a finite set of cells `s ⊆ ℕ × ℕ` is encoded as the list of its cells
ordered by decreasing entry (the head holds the largest entry). The ordering relation is a
parameter `r`; Young diagrams use the componentwise order `Le`.
-/

namespace LinussonSYTAdjacencyVariance

open Finset

/-- Cells `(row, column)`, both 0-indexed. -/
abbrev Cell := ℕ × ℕ

/-- Componentwise order on cells. -/
def Le (a b : Cell) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

instance : DecidableRel Le := fun a b => inferInstanceAs (Decidable (a.1 ≤ b.1 ∧ a.2 ≤ b.2))

section Generic

variable (r : Cell → Cell → Prop) [DecidableRel r]

/-- `a` may be listed before `b` (that is, receive a larger entry). -/
def Bef (a b : Cell) : Prop := a ≠ b ∧ ¬ r a b

instance : DecidableRel (Bef r) := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ¬ r a b))

/-- Reversed linear extensions of `s`: the cells of `s` listed by decreasing entry. -/
noncomputable def lin (s : Finset Cell) : Finset (List Cell) :=
  s.toList.permutations.toFinset.filter (fun l => l.Pairwise (Bef r))

/-- Maximal cells of `s`. -/
def tops (s : Finset Cell) : Finset Cell := s.filter (fun z => ∀ b ∈ s, b ≠ z → ¬ r z b)

/-- Number of standard fillings of `s`. -/
noncomputable def f (s : Finset Cell) : ℕ := (lin r s).card

variable {r}

theorem mem_lin {s : Finset Cell} {l : List Cell} :
    l ∈ lin r s ↔ l.Pairwise (Bef r) ∧ ∀ x, x ∈ l ↔ x ∈ s := by
  unfold lin
  rw [mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, hpw⟩
    exact ⟨hpw, fun x => by rw [hp.mem_iff, mem_toList]⟩
  · rintro ⟨hpw, hmem⟩
    refine ⟨?_, hpw⟩
    exact (List.perm_ext_iff_of_nodup (hpw.imp fun h => h.1) (nodup_toList s)).2
      (fun x => by rw [hmem, mem_toList])

theorem nodup_of_mem_lin {s : Finset Cell} {l : List Cell} (h : l ∈ lin r s) : l.Nodup :=
  (mem_lin.1 h).1.imp fun h => h.1

theorem mem_tops {s : Finset Cell} {z : Cell} :
    z ∈ tops r s ↔ z ∈ s ∧ ∀ b ∈ s, b ≠ z → ¬ r z b := by
  unfold tops; rw [mem_filter]

theorem tops_subset (s : Finset Cell) : tops r s ⊆ s := filter_subset _ _

theorem tops_empty : tops r ∅ = ∅ := by simp [tops]

theorem nil_mem_lin {s : Finset Cell} : [] ∈ lin r s ↔ s = ∅ := by
  rw [mem_lin]
  constructor
  · rintro ⟨-, h⟩
    ext x; simpa using (h x).symm
  · rintro rfl; simp

theorem cons_mem_lin {s : Finset Cell} {z : Cell} {l : List Cell} :
    z :: l ∈ lin r s ↔ z ∈ tops r s ∧ l ∈ lin r (s.erase z) := by
  rw [mem_lin, mem_lin, mem_tops, List.pairwise_cons]
  constructor
  · rintro ⟨⟨hz, hl⟩, hm⟩
    have hzs : z ∈ s := (hm z).1 (List.mem_cons_self ..)
    have hzl : z ∉ l := fun h => (hz z h).1 rfl
    refine ⟨⟨hzs, fun b hb hbz => ?_⟩, hl, fun x => ?_⟩
    · rcases List.mem_cons.1 ((hm b).2 hb) with h | h
      · exact absurd h hbz
      · exact (hz b h).2
    · rw [mem_erase]
      constructor
      · intro hx
        exact ⟨fun e => hzl (e ▸ hx), (hm x).1 (List.mem_cons_of_mem _ hx)⟩
      · rintro ⟨hxz, hxs⟩
        rcases List.mem_cons.1 ((hm x).2 hxs) with h | h
        · exact absurd h hxz
        · exact h
  · rintro ⟨⟨hzs, ht⟩, hl, hm⟩
    refine ⟨⟨fun b hb => ?_, hl⟩, fun x => ?_⟩
    · have := (hm b).1 hb
      rw [mem_erase] at this
      exact ⟨fun e => this.1 e.symm, ht b this.2 this.1⟩
    · rw [List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact hzs
        · exact (mem_erase.1 ((hm x).1 h)).2
      · intro hx
        by_cases hxz : x = z
        · exact Or.inl hxz
        · exact Or.inr ((hm x).2 (mem_erase.2 ⟨hxz, hx⟩))

theorem lin_empty : lin r ∅ = {[]} := by
  ext l
  rw [mem_singleton]
  cases l with
  | nil => simp [nil_mem_lin]
  | cons z l =>
    simp only [cons_mem_lin, mem_tops, notMem_empty, false_and, reduceCtorEq]

/-- Removing the largest entry. -/
theorem sum_lin_cons {M : Type*} [AddCommMonoid M] {s : Finset Cell} (hs : s.Nonempty)
    (g : List Cell → M) :
    ∑ l ∈ lin r s, g l = ∑ z ∈ tops r s, ∑ l ∈ lin r (s.erase z), g (z :: l) := by
  rw [sum_sigma']
  refine sum_nbij' (fun l => ⟨l.headD (0, 0), l.tail⟩) (fun p => p.1 :: p.2) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    cases l with
    | nil => exact absurd (nil_mem_lin.1 hl) hs.ne_empty
    | cons z l => simpa [cons_mem_lin] using hl
  · rintro ⟨z, l⟩ h
    simp only [mem_sigma] at h
    exact cons_mem_lin.2 h
  · intro l hl
    cases l with
    | nil => exact absurd (nil_mem_lin.1 hl) hs.ne_empty
    | cons z l => rfl
  · rintro ⟨z, l⟩ _; rfl
  · intro l hl
    cases l with
    | nil => exact absurd (nil_mem_lin.1 hl) hs.ne_empty
    | cons z l => rfl

theorem f_empty : f r ∅ = 1 := by simp [f, lin_empty]

theorem f_cons {s : Finset Cell} (hs : s.Nonempty) : f r s = ∑ z ∈ tops r s, f r (s.erase z) := by
  unfold f
  rw [card_eq_sum_ones, sum_lin_cons hs]
  simp_rw [card_eq_sum_ones]

theorem f_eq_sum_ones (s : Finset Cell) : f r s = ∑ _l ∈ lin r s, 1 := by
  rw [f, card_eq_sum_ones]

end Generic

/-! ### Counting consecutive pairs -/

/-- Indicator that the head of `l` forms a `p`-pair with the preceding cell `z`. -/
def hd (p : Cell → Cell → Prop) [DecidableRel p] (z : Cell) : List Cell → ℕ
  | [] => 0
  | w :: _ => if p z w then 1 else 0

/-- Number of consecutive pairs `z, w` (in this order) of `l` with `p z w`. -/
def cnt (p : Cell → Cell → Prop) [DecidableRel p] : List Cell → ℕ
  | [] => 0
  | z :: l => hd p z l + cnt p l

theorem hd_le_one (p : Cell → Cell → Prop) [DecidableRel p] (z : Cell) (l : List Cell) :
    hd p z l ≤ 1 := by
  cases l with
  | nil => simp [hd]
  | cons w l =>
    simp only [hd]
    split_ifs <;> simp

section Generic2

variable {r : Cell → Cell → Prop} [DecidableRel r]

theorem sum_lin_hd_mul {M : Type*} [CommSemiring M] (p : Cell → Cell → Prop) [DecidableRel p]
    (z : Cell) (s : Finset Cell) (φ : List Cell → M) :
    ∑ l ∈ lin r s, (hd p z l : M) * φ l =
      ∑ w ∈ tops r s, (if p z w then 1 else 0) * ∑ l ∈ lin r (s.erase w), φ (w :: l) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [lin_empty, tops_empty, hd]
  rw [sum_lin_cons hne]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [hd]
  split_ifs <;> simp

theorem sum_lin_hd (p : Cell → Cell → Prop) [DecidableRel p] (z : Cell) (s : Finset Cell) :
    ∑ l ∈ lin r s, hd p z l = ∑ w ∈ tops r s, (if p z w then 1 else 0) * f r (s.erase w) := by
  have := sum_lin_hd_mul (r := r) (M := ℕ) p z s (fun _ => 1)
  simp only [mul_one, Nat.cast_id] at this
  rw [this]
  refine sum_congr rfl fun w _ => ?_
  rw [f_eq_sum_ones]

/-- General first-moment identity for linear extensions. `R` is the set of "right" elements and
`Pr` the set of pairs that are counted; the hypotheses say that every cover relation entering
`R` is a counted pair. -/
theorem genA1 (U : Finset Cell) (R : Cell → Prop) [DecidablePred R]
    (Pr : Cell → Cell → Prop) [DecidableRel Pr]
    (h0 : ∀ x ∈ U, (∀ y ∈ U, r y x → y = x) → ¬ R x)
    (h1 : ∀ a ∈ U, ∀ b ∈ U, Pr a b → r b a)
    (h2 : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → r b a → (∀ x ∈ U, r b x → r x a → x = a ∨ x = b) →
      (if R a then 1 else 0) = (if R b then 1 else 0) + (if Pr a b then 1 else 0)) :
    ∀ s : Finset Cell, s ⊆ U → (∀ a ∈ s, ∀ x ∈ U, r x a → x ∈ s) →
      ∑ l ∈ lin r s, cnt Pr l = ∑ x ∈ tops r s, (if R x then 1 else 0) * f r (s.erase x) := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hsU hdown
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [lin_empty, tops_empty, cnt]
  have hdz : ∀ z ∈ tops r s, ∀ a ∈ s.erase z, ∀ x ∈ U, r x a → x ∈ s.erase z := by
    intro z hz a ha x hx hxa
    have ha' := mem_erase.1 ha
    refine mem_erase.2 ⟨?_, hdown a ha'.2 x hx hxa⟩
    rintro rfl
    exact (mem_tops.1 hz).2 a ha'.2 ha'.1 hxa
  have hL : ∑ l ∈ lin r s, cnt Pr l = ∑ z ∈ tops r s, ∑ w ∈ tops r (s.erase z),
      ((if Pr z w then 1 else 0) + (if R w then 1 else 0)) * f r ((s.erase z).erase w) := by
    rw [sum_lin_cons hne]
    refine sum_congr rfl fun z hz => ?_
    simp only [cnt]
    rw [sum_add_distrib, sum_lin_hd,
      ih _ (erase_ssubset ((tops_subset s) hz)) ((erase_subset _ _).trans hsU) (hdz z hz),
      ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [add_mul]
  have hR : ∑ x ∈ tops r s, (if R x then 1 else 0) * f r (s.erase x) =
      ∑ z ∈ tops r s, ∑ w ∈ tops r (s.erase z),
        (if R z then 1 else 0) * f r ((s.erase z).erase w) := by
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum]
    by_cases hRx : R x
    · rw [if_pos hRx, one_mul, one_mul]
      rcases (s.erase x).eq_empty_or_nonempty with he | hne'
      · exfalso
        apply h0 x (hsU (tops_subset s hx)) _ hRx
        intro y hy hyx
        have hys := hdown x (tops_subset s hx) y hy hyx
        by_contra hne2
        have : y ∈ s.erase x := mem_erase.2 ⟨hne2, hys⟩
        rw [he] at this
        exact absurd this (notMem_empty _)
      · exact f_cons hne'
    · simp [hRx]
  rw [hL, hR]
  set Pp := (s ×ˢ s).filter
    (fun p : Cell × Cell => p.1 ∈ tops r s ∧ p.2 ∈ tops r (s.erase p.1)) with hPp
  have hmemP : ∀ p : Cell × Cell, p ∈ Pp ↔ p.1 ∈ tops r s ∧ p.2 ∈ tops r (s.erase p.1) := by
    intro p
    rw [hPp, mem_filter, mem_product]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨tops_subset s h.1, (erase_subset _ _) (tops_subset _ h.2)⟩, h⟩
  have e1 : ∑ z ∈ tops r s, ∑ w ∈ tops r (s.erase z),
      ((if Pr z w then 1 else 0) + (if R w then 1 else 0)) * f r ((s.erase z).erase w) =
      ∑ p ∈ Pp, ((if Pr p.1 p.2 then 1 else 0) + (if R p.2 then 1 else 0)) *
        f r ((s.erase p.1).erase p.2) :=
    (sum_finset_product' Pp _ _ hmemP).symm
  have e2 : ∑ z ∈ tops r s, ∑ w ∈ tops r (s.erase z),
      (if R z then 1 else 0) * f r ((s.erase z).erase w) =
      ∑ p ∈ Pp, (if R p.1 then 1 else 0) * f r ((s.erase p.1).erase p.2) :=
    (sum_finset_product' Pp _ _ hmemP).symm
  rw [e1, e2]
  have hfacts : ∀ p ∈ Pp, p.1 ∈ s ∧ p.2 ∈ s ∧ p.2 ≠ p.1 ∧ ¬ r p.1 p.2 := by
    intro p hp
    have hp' := (hmemP p).1 hp
    have h2s := mem_tops.1 hp'.2
    have h2in : p.2 ∈ s := (mem_erase.1 h2s.1).2
    have hne : p.2 ≠ p.1 := (mem_erase.1 h2s.1).1
    exact ⟨tops_subset s hp'.1, h2in, hne, (mem_tops.1 hp'.1).2 p.2 h2in hne⟩
  have hzero : ∀ p ∈ Pp, r p.2 p.1 →
      ((if Pr p.1 p.2 then 1 else 0 : ℤ) + (if R p.2 then 1 else 0) -
        (if R p.1 then 1 else 0)) = 0 := by
    intro p hp hc
    obtain ⟨h1in, h2in, hne, -⟩ := hfacts p hp
    have h2s := mem_tops.1 ((hmemP p).1 hp).2
    have := h2 p.1 (hsU h1in) p.2 (hsU h2in) (Ne.symm hne) hc (by
      intro x hx hbx hxa
      by_contra hxx
      have hxs : x ∈ s.erase p.1 := mem_erase.2 ⟨fun h => hxx (Or.inl h), hdown p.1 h1in x hx hxa⟩
      exact h2s.2 x hxs (fun h => hxx (Or.inr h)) hbx)
    have := congrArg (fun n : ℕ => (n : ℤ)) this
    push_cast at this
    linarith
  have key : ∑ p ∈ Pp, (((if Pr p.1 p.2 then 1 else 0 : ℤ) + (if R p.2 then 1 else 0) -
      (if R p.1 then 1 else 0)) * (f r ((s.erase p.1).erase p.2) : ℤ)) = 0 := by
    refine sum_involution (fun p _ => if r p.2 p.1 then p else (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1in, h2in, hne, hnr⟩ := hfacts p hp
      by_cases hc : r p.2 p.1
      · rw [if_pos hc, hzero p hp hc, zero_mul, add_zero]
      · rw [if_neg hc]
        have hp1 : ¬ Pr p.1 p.2 := fun h => hc (h1 p.1 (hsU h1in) p.2 (hsU h2in) h)
        have hp2 : ¬ Pr p.2 p.1 := fun h => hnr (h1 p.2 (hsU h2in) p.1 (hsU h1in) h)
        simp only [if_neg hp1, if_neg hp2]
        rw [erase_right_comm]
        ring
    · intro p hp hfp
      by_cases hc : r p.2 p.1
      · exact absurd (by rw [hzero p hp hc, zero_mul]) hfp
      · rw [if_neg hc]
        intro h
        exact (hfacts p hp).2.2.1 ((Prod.ext_iff.1 h).1)
    · intro p hp
      by_cases hc : r p.2 p.1
      · rw [if_pos hc]; exact hp
      · rw [if_neg hc, hmemP]
        obtain ⟨h1in, h2in, hne, hnr⟩ := hfacts p hp
        have hp' := (hmemP p).1 hp
        have h1t := mem_tops.1 hp'.1
        have h2t := mem_tops.1 hp'.2
        refine ⟨mem_tops.2 ⟨h2in, fun b hb hbne => ?_⟩, mem_tops.2 ⟨mem_erase.2 ⟨Ne.symm hne, h1in⟩,
          fun b hb hbne => h1t.2 b (mem_erase.1 hb).2 hbne⟩⟩
        by_cases hb1 : b = p.1
        · rw [hb1]; exact hc
        · exact h2t.2 b (mem_erase.2 ⟨hb1, hb⟩) hbne
    · intro p hp
      by_cases hc : r p.2 p.1
      · simp only [if_pos hc]
      · obtain ⟨-, -, -, hnr⟩ := hfacts p hp
        simp only [if_neg hc, if_neg hnr]
  have hZ : ((∑ p ∈ Pp, ((if Pr p.1 p.2 then 1 else 0) + (if R p.2 then 1 else 0)) *
      f r ((s.erase p.1).erase p.2) : ℕ) : ℤ) =
      ((∑ p ∈ Pp, (if R p.1 then 1 else 0) * f r ((s.erase p.1).erase p.2) : ℕ) : ℤ) := by
    push_cast
    rw [← sub_eq_zero, ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun p _ => ?_) key
    ring
  exact_mod_cast hZ

end Generic2

/-! ### Shapes and the column statistic -/

/-- Admissible cells: everything (`sh = false`) or `row ≤ column` (`sh = true`). -/
def Rg (sh : Bool) (x : Cell) : Prop := sh = true → x.1 ≤ x.2

instance (sh : Bool) : DecidablePred (Rg sh) := fun x =>
  inferInstanceAs (Decidable (sh = true → x.1 ≤ x.2))

/-- Young diagram (`sh = false`) or shifted diagram (`sh = true`). -/
def IsSh (sh : Bool) (s : Finset Cell) : Prop :=
  (∀ x ∈ s, Rg sh x) ∧ ∀ x ∈ s, ∀ y, Rg sh y → Le y x → y ∈ s

/-- `z = (i, c+1)` and `w = (i, c)`. -/
def hx (c : ℕ) (z w : Cell) : Prop := z.2 = c + 1 ∧ w = (z.1, c)

instance (c : ℕ) : DecidableRel (hx c) := fun z w =>
  inferInstanceAs (Decidable (z.2 = c + 1 ∧ w = (z.1, c)))

/-- Number of horizontal adjacencies in column `c`: rows `i` with `T(i,c+1) = T(i,c) + 1`. -/
def X (c : ℕ) (l : List Cell) : ℕ := cnt (hx c) l

theorem X_cons (c : ℕ) (z : Cell) (l : List Cell) : X c (z :: l) = hd (hx c) z l + X c l := rfl

theorem hd_hx_self (c i : ℕ) (l : List Cell) : hd (hx c) (i, c) l = 0 := by
  cases l with
  | nil => rfl
  | cons w l =>
    simp only [hd]
    rw [if_neg]
    rintro ⟨h, -⟩
    simp at h

theorem IsSh.erase_top {sh : Bool} {s : Finset Cell} (hs : IsSh sh s) {z : Cell}
    (hz : z ∈ tops Le s) : IsSh sh (s.erase z) := by
  refine ⟨fun x hx => hs.1 x (mem_of_mem_erase hx), fun x hx y hy hyx => ?_⟩
  have hxs := mem_erase.1 hx
  refine mem_erase.2 ⟨?_, hs.2 x hxs.2 y hy hyx⟩
  rintro rfl
  exact (mem_tops.1 hz).2 x hxs.2 hxs.1 hyx

theorem IsSh.zero_mem {sh : Bool} {s : Finset Cell} (hs : IsSh sh s) (hne : s.Nonempty) :
    ((0 : ℕ), (0 : ℕ)) ∈ s := by
  obtain ⟨x, hx⟩ := hne
  exact hs.2 x hx _ (fun _ => le_rfl) ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- First factorial moment for any shape (Theorem A with `j = 1`). -/
theorem thmA1 {sh : Bool} {s : Finset Cell} (hs : IsSh sh s) (c : ℕ) :
    ∑ l ∈ lin Le s, X c l =
      ∑ x ∈ tops Le s, (if c + 1 ≤ x.2 then 1 else 0) * f Le (s.erase x) := by
  refine genA1 s (fun x => c + 1 ≤ x.2) (hx c) ?_ ?_ ?_ s (subset_refl _) (fun _ _ x hx _ => hx)
  · intro x hxs hmin hR
    rcases Nat.eq_zero_or_pos x.1 with h0 | h0
    · have hy := hs.2 x hxs (0, x.2 - 1) (fun _ => Nat.zero_le _)
        ⟨Nat.zero_le _, Nat.sub_le _ _⟩
      have := hmin _ hy ⟨Nat.zero_le _, Nat.sub_le _ _⟩
      have h' : x.2 - 1 = x.2 := (Prod.ext_iff.1 this).2
      omega
    · have hy := hs.2 x hxs (x.1 - 1, x.2) (fun h => by
          have := hs.1 x hxs h
          show x.1 - 1 ≤ x.2
          omega) ⟨Nat.sub_le _ _, le_rfl⟩
      have := hmin _ hy ⟨Nat.sub_le _ _, le_rfl⟩
      have h' : x.1 - 1 = x.1 := (Prod.ext_iff.1 this).1
      omega
  · intro a _ b _ h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨le_rfl, show c ≤ a.2 by omega⟩
  · intro a ha b hb hab hba hcov
    by_cases hb2 : c + 1 ≤ b.2
    · have ha2 : c + 1 ≤ a.2 := hb2.trans hba.2
      have hn : ¬ hx c a b := fun h => by rw [h.2] at hb2; simp at hb2
      rw [if_pos ha2, if_pos hb2, if_neg hn]
    · by_cases ha2 : c + 1 ≤ a.2
      · have hy : (b.1, b.2 + 1) ∈ s := hs.2 a ha _ (fun h => by
            have := hs.1 b hb h
            show b.1 ≤ b.2 + 1
            omega) ⟨hba.1, show b.2 + 1 ≤ a.2 by omega⟩
        rcases hcov _ hy ⟨le_rfl, Nat.le_succ _⟩ ⟨hba.1, show b.2 + 1 ≤ a.2 by omega⟩ with h | h
        · have e2 : a.2 = b.2 + 1 := ((Prod.ext_iff.1 h).2).symm
          have e1 : a.1 = b.1 := ((Prod.ext_iff.1 h).1).symm
          have hP : hx c a b := ⟨by omega, Prod.ext (by simp [e1]) (by simp; omega)⟩
          rw [if_pos ha2, if_neg hb2, if_pos hP]
        · have : b.2 + 1 = b.2 := (Prod.ext_iff.1 h).2
          omega
      · have hn : ¬ hx c a b := fun h => ha2 (by rw [h.1])
        rw [if_neg ha2, if_neg hb2, if_neg hn]

/-! ### The factorial-moment recursion -/

/-- `F c j s = ∑_T C(X_c(T), j)`. -/
noncomputable def F (c j : ℕ) (s : Finset Cell) : ℕ := ∑ l ∈ lin Le s, (X c l).choose j

/-- Corners `z = (i, c+1)` such that `(i, c)` is a corner after removing `z`. -/
def P (c : ℕ) (s : Finset Cell) : Finset Cell :=
  (tops Le s).filter (fun z => z.2 = c + 1 ∧ (z.1, c) ∈ tops Le (s.erase z))

theorem choose_add_le_one {h x : ℕ} (j : ℕ) (hh : h ≤ 1) :
    (h + x).choose (j + 1) = x.choose (j + 1) + h * x.choose j := by
  interval_cases h
  · simp
  · rw [add_comm 1 x, Nat.choose_succ_succ', one_mul, add_comm]

theorem F_rec (c j : ℕ) {s : Finset Cell} (hne : s.Nonempty) :
    F c (j + 1) s = ∑ z ∈ tops Le s, F c (j + 1) (s.erase z) +
      ∑ z ∈ P c s, F c j ((s.erase z).erase (z.1, c)) := by
  unfold F
  rw [sum_lin_cons hne]
  have e : ∀ z l, (X c (z :: l)).choose (j + 1) =
      (X c l).choose (j + 1) + hd (hx c) z l * (X c l).choose j := fun z l => by
    rw [X_cons]; exact choose_add_le_one j (hd_le_one _ _ _)
  simp only [e, sum_add_distrib]
  congr 1
  rw [P, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  have := sum_lin_hd_mul (r := Le) (M := ℕ) (hx c) z (s.erase z) (fun l => (X c l).choose j)
  simp only [Nat.cast_id] at this
  rw [this]
  by_cases hz2 : z.2 = c + 1
  · have e2 : ∀ w ∈ tops Le (s.erase z), (if hx c z w then 1 else 0) *
        ∑ l ∈ lin Le ((s.erase z).erase w), (X c (w :: l)).choose j =
        if (z.1, c) = w then ∑ l ∈ lin Le ((s.erase z).erase (z.1, c)), (X c l).choose j
        else 0 := by
      intro w _
      by_cases hw : (z.1, c) = w
      · subst hw
        rw [if_pos ⟨hz2, rfl⟩, if_pos rfl, one_mul]
        refine sum_congr rfl fun l _ => ?_
        rw [X_cons, hd_hx_self, zero_add]
      · rw [if_neg (fun h => hw h.2.symm), if_neg hw, zero_mul]
    rw [sum_congr rfl e2, sum_ite_eq]
    by_cases hm : (z.1, c) ∈ tops Le (s.erase z)
    · rw [if_pos hm, if_pos ⟨hz2, hm⟩]
    · rw [if_neg hm, if_neg (fun h => hm h.2)]
  · rw [if_neg (fun h => hz2 h.1)]
    refine sum_eq_zero fun w _ => ?_
    rw [if_neg (fun h => hz2 h.1), zero_mul]

/-! ### The local lemma -/

/-- Cells in columns `≥ c+1`, at most one per row. -/
def Ad (c : ℕ) (D : Finset Cell) : Prop :=
  (∀ x ∈ D, c + 1 ≤ x.2) ∧ ∀ x ∈ D, ∀ y ∈ D, x.1 = y.1 → x = y

instance (c : ℕ) (D : Finset Cell) : Decidable (Ad c D) := by unfold Ad; infer_instance

/-- `y` is minimal in `E`. -/
def mn (E : Finset Cell) (y : Cell) : Prop := ∀ x ∈ E, Le x y → x = y

/-- `y` is maximal in `E`. -/
def mx (E : Finset Cell) (y : Cell) : Prop := ∀ x ∈ E, Le y x → x = y

instance (E : Finset Cell) : DecidablePred (mn E) := fun y => by unfold mn; infer_instance

instance (E : Finset Cell) : DecidablePred (mx E) := fun y => by unfold mx; infer_instance

theorem Ad.mono {c : ℕ} {D D' : Finset Cell} (h : Ad c D') (hs : D ⊆ D') : Ad c D :=
  ⟨fun x hx => h.1 x (hs hx), fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

/-- `E` lies in the region and is order-convex there. -/
def Cvx (sh : Bool) (E : Finset Cell) : Prop :=
  (∀ x ∈ E, Rg sh x) ∧ ∀ x ∈ E, ∀ z ∈ E, ∀ y, Rg sh y → Le x y → Le y z → y ∈ E

abbrev A1 (c : ℕ) (E : Finset Cell) : Finset Cell :=
  E.filter (fun y => mn E y ∧ Ad c (E.erase y))

abbrev A2 (c : ℕ) (E : Finset Cell) : Finset Cell :=
  E.filter (fun y => mx E y ∧ Ad c (E.erase y))

abbrev A3 (c : ℕ) (E : Finset Cell) : Finset Cell :=
  E.filter (fun z => z.2 = c + 1 ∧ (z.1, c) ∈ E ∧ mx E z ∧ mx (E.erase z) (z.1, c) ∧
    Ad c ((E.erase z).erase (z.1, c)))

/-- A diagonal block `(r,r), (r,r+1), (r+1,r+1)` with `r ≥ c`. -/
def Err (c : ℕ) (E : Finset Cell) : Prop :=
  ∃ q ∈ E, c ≤ q.1 ∧ q.2 = q.1 ∧ (q.1, q.1 + 1) ∈ E ∧ (q.1 + 1, q.1 + 1) ∈ E ∧ Ad c (E.erase q)

instance (c : ℕ) (E : Finset Cell) : Decidable (Err c E) := by unfold Err; infer_instance

theorem rg_col {sh : Bool} {x : Cell} (h : Rg sh x) {t : ℕ} (ht : x.2 ≤ t) : Rg sh (x.1, t) :=
  fun hs => le_trans (h hs) ht

theorem col_eq {sh : Bool} {c : ℕ} {E : Finset Cell} (hC : Cvx sh E) (hA : Ad c E) {x z : Cell}
    (hx : x ∈ E) (hz : z ∈ E) (hxz : Le x z) : x.2 = z.2 := by
  by_contra hne
  have hy : (x.1, z.2) ∈ E := hC.2 x hx z hz _ (rg_col (hC.1 x hx) hxz.2) ⟨le_rfl, hxz.2⟩
    ⟨hxz.1, le_rfl⟩
  have h' : z.2 = x.2 := (Prod.ext_iff.1 (hA.2 _ hy x hx rfl)).2
  exact hne h'.symm

theorem card_mn {sh : Bool} {c : ℕ} {E : Finset Cell} (hC : Cvx sh E) (hA : Ad c E) :
    (E.filter (mn E)).card = (E.image Prod.snd).card := by
  have key : ∀ y ∈ E, mn E y ↔ ∀ x ∈ E, x.2 = y.2 → y.1 ≤ x.1 := by
    intro y hy
    constructor
    · intro hm x hx hxy
      by_contra hlt
      have := hm x hx ⟨by omega, hxy.le⟩
      rw [this] at hlt
      exact hlt le_rfl
    · intro h x hx hxy
      have e := col_eq hC hA hx hy hxy
      exact Prod.ext (le_antisymm hxy.1 (h x hx e)) e
  have hinj : Set.InjOn Prod.snd (↑(E.filter (mn E)) : Set Cell) := by
    intro y hy y' hy' he
    rw [mem_coe, mem_filter] at hy hy'
    exact Prod.ext (le_antisymm ((key y hy.1).1 hy.2 y' hy'.1 he.symm)
      ((key y' hy'.1).1 hy'.2 y hy.1 he)) he
  rw [← card_image_of_injOn hinj]
  congr 1
  ext t
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, -⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hmin⟩ := exists_min_image (E.filter (fun y => y.2 = x.2)) Prod.fst
      ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
    rw [mem_filter] at hy
    exact ⟨y, ⟨hy.1, (key y hy.1).2 fun x' hx' he =>
      hmin x' (mem_filter.2 ⟨hx', he.trans hy.2⟩)⟩, hy.2⟩

theorem card_mx {sh : Bool} {c : ℕ} {E : Finset Cell} (hC : Cvx sh E) (hA : Ad c E) :
    (E.filter (mx E)).card = (E.image Prod.snd).card := by
  have key : ∀ y ∈ E, mx E y ↔ ∀ x ∈ E, x.2 = y.2 → x.1 ≤ y.1 := by
    intro y hy
    constructor
    · intro hm x hx hxy
      by_contra hlt
      have := hm x hx ⟨by omega, hxy.ge⟩
      rw [this] at hlt
      exact hlt le_rfl
    · intro h x hx hyx
      have e := col_eq hC hA hy hx hyx
      exact Prod.ext (le_antisymm (h x hx e.symm) hyx.1) e.symm
  have hinj : Set.InjOn Prod.snd (↑(E.filter (mx E)) : Set Cell) := by
    intro y hy y' hy' he
    rw [mem_coe, mem_filter] at hy hy'
    exact Prod.ext (le_antisymm ((key y' hy'.1).1 hy'.2 y hy.1 he)
      ((key y hy.1).1 hy.2 y' hy'.1 he.symm)) he
  rw [← card_image_of_injOn hinj]
  congr 1
  ext t
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, -⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hmax⟩ := exists_max_image (E.filter (fun y => y.2 = x.2)) Prod.fst
      ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
    rw [mem_filter] at hy
    exact ⟨y, ⟨hy.1, (key y hy.1).2 fun x' hx' he =>
      hmax x' (mem_filter.2 ⟨hx', he.trans hy.2⟩)⟩, hy.2⟩

theorem LLa {sh : Bool} {c : ℕ} {E : Finset Cell} (hC : Cvx sh E) (hA : Ad c E) :
    (A1 c E).card = (A2 c E).card + (A3 c E).card + (if Err c E then 1 else 0) := by
  have h1 : A1 c E = E.filter (mn E) :=
    filter_congr fun y _ => ⟨fun h => h.1, fun h => ⟨h, hA.mono (erase_subset y E)⟩⟩
  have h2 : A2 c E = E.filter (mx E) :=
    filter_congr fun y _ => ⟨fun h => h.1, fun h => ⟨h, hA.mono (erase_subset y E)⟩⟩
  have h3 : A3 c E = ∅ := filter_eq_empty_iff.2 fun z hz h => by
    have e : z.2 = c := (Prod.ext_iff.1 (hA.2 z hz _ h.2.1 rfl)).2
    have := h.1
    omega
  have h4 : ¬ Err c E := by
    rintro ⟨q, hq, -, hq2, hq3, -, -⟩
    have e : q.2 = q.1 + 1 := (Prod.ext_iff.1 (hA.2 q hq _ hq3 rfl)).2
    omega
  simp only [h1, h2, h3, if_neg h4, card_mn hC hA, card_mx hC hA, card_empty, add_zero]

theorem LLb {c : ℕ} {E : Finset Cell} (hK : ∀ y ∈ E, ¬ Ad c (E.erase y)) :
    (A1 c E).card = (A2 c E).card + (A3 c E).card + (if Err c E then 1 else 0) := by
  have h1 : A1 c E = ∅ := filter_eq_empty_iff.2 fun y hy h => hK y hy h.2
  have h2 : A2 c E = ∅ := filter_eq_empty_iff.2 fun y hy h => hK y hy h.2
  have h3 : A3 c E = ∅ := filter_eq_empty_iff.2 fun z hz h => by
    obtain ⟨hz2, hw, hmz, -, hAd⟩ := h
    have mem_r : ∀ x ∈ E.erase (z.1, c), x ≠ z → x ∈ (E.erase z).erase (z.1, c) :=
      fun x hx hxz => mem_erase.2 ⟨(mem_erase.1 hx).1, mem_erase.2 ⟨hxz, (mem_erase.1 hx).2⟩⟩
    have hnot : ∀ x ∈ E.erase (z.1, c), x ≠ z → x.1 = z.1 → False := by
      intro x hx hxz hx1
      have hxE := (mem_erase.1 hx).2
      have hc := hAd.1 x (mem_r x hx hxz)
      have hne2 : x.2 ≠ z.2 := fun h => hxz (Prod.ext hx1 h)
      exact hxz (hmz x hxE ⟨hx1.ge, by omega⟩)
    apply hK _ hw
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · by_cases hxz : x = z
      · rw [hxz, hz2]
      · exact hAd.1 x (mem_r x hx hxz)
    · by_cases hxz : x = z
      · by_cases hyz : y = z
        · rw [hxz, hyz]
        · exact (hnot y hy hyz (hxy.symm.trans (by rw [hxz]))).elim
      · by_cases hyz : y = z
        · exact (hnot x hx hxz (hxy.trans (by rw [hyz]))).elim
        · exact hAd.2 x (mem_r x hx hxz) y (mem_r y hy hyz) hxy
  have h4 : ¬ Err c E := by
    rintro ⟨q, hq, -, -, -, -, hAdq⟩
    exact hK q hq hAdq
  simp only [h1, h2, h3, if_neg h4, card_empty, add_zero]

theorem LLc {sh : Bool} {c : ℕ} {E : Finset Cell} (hC : Cvx sh E) {y0 : Cell} (hy0 : y0 ∈ E)
    (hc : y0.2 ≤ c) (hA0 : Ad c (E.erase y0)) (hrow : ∀ x ∈ E, x.1 = y0.1 → x = y0) :
    (A1 c E).card = (A2 c E).card + (A3 c E).card + (if Err c E then 1 else 0) := by
  have hrows : ∀ x ∈ E, ∀ y ∈ E, x.1 = y.1 → x = y := by
    intro x hx y hy hxy
    by_cases hx0 : x = y0
    · rw [hx0] at hxy ⊢; exact (hrow y hy hxy.symm).symm
    · by_cases hy0' : y = y0
      · rw [hy0'] at hxy ⊢; exact hrow x hx hxy
      · exact hA0.2 x (mem_erase.2 ⟨hx0, hx⟩) y (mem_erase.2 ⟨hy0', hy⟩) hxy
  have hKonly : ∀ y ∈ E, Ad c (E.erase y) → y = y0 := by
    intro y hy hAd
    by_contra hne
    have := hAd.1 y0 (mem_erase.2 ⟨Ne.symm hne, hy0⟩)
    omega
  have hmn : mn E y0 := by
    intro x hx hxy
    by_contra hne
    have := hA0.1 x (mem_erase.2 ⟨hne, hx⟩)
    have := hxy.2
    omega
  have hmx : mx E y0 := by
    intro x hx hxy
    by_contra hne
    have hx2 := hA0.1 x (mem_erase.2 ⟨hne, hx⟩)
    have hz : (y0.1, x.2) ∈ E := hC.2 y0 hy0 x hx _ (rg_col (hC.1 y0 hy0) hxy.2)
      ⟨le_rfl, hxy.2⟩ ⟨hxy.1, le_rfl⟩
    have h' : x.2 = y0.2 := (Prod.ext_iff.1 (hrow _ hz rfl)).2
    omega
  have h1 : A1 c E = {y0} := eq_singleton_iff_unique_mem.2
    ⟨mem_filter.2 ⟨hy0, hmn, hA0⟩, fun y hy => hKonly y (mem_filter.1 hy).1 (mem_filter.1 hy).2.2⟩
  have h2 : A2 c E = {y0} := eq_singleton_iff_unique_mem.2
    ⟨mem_filter.2 ⟨hy0, hmx, hA0⟩, fun y hy => hKonly y (mem_filter.1 hy).1 (mem_filter.1 hy).2.2⟩
  have h3 : A3 c E = ∅ := filter_eq_empty_iff.2 fun z hz h => by
    have e : z.2 = c := (Prod.ext_iff.1 (hrows z hz _ h.2.1 rfl)).2
    have := h.1
    omega
  have h4 : ¬ Err c E := by
    rintro ⟨q, hq, -, hq2, hq3, -, -⟩
    have e : q.2 = q.1 + 1 := (Prod.ext_iff.1 (hrows q hq _ hq3 rfl)).2
    omega
  simp only [h1, h2, h3, if_neg h4, card_singleton, card_empty, add_zero]

theorem LLd {sh : Bool} {c : ℕ} {E : Finset Cell} (hC : Cvx sh E) {a : Cell} (ha : a ∈ E)
    (hb : (a.1, a.2 + 1) ∈ E) (hRest : Ad c ((E.erase a).erase (a.1, a.2 + 1)))
    (hrow : ∀ x ∈ E, x.1 = a.1 → x = a ∨ x = (a.1, a.2 + 1)) :
    (A1 c E).card = (A2 c E).card + (A3 c E).card + (if Err c E then 1 else 0) := by
  set b : Cell := (a.1, a.2 + 1) with hbdef
  have hb2 : b.2 = a.2 + 1 := rfl
  have hab : a ≠ b := fun h => by
    have : a.2 = b.2 := (Prod.ext_iff.1 h).2
    rw [hb2] at this
    omega
  have hlab : Le a b := ⟨le_rfl, Nat.le_succ _⟩
  have mem_rest : ∀ x ∈ E, x ≠ a → x ≠ b → x ∈ (E.erase a).erase b :=
    fun x hx h1 h2 => mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hx⟩⟩
  have rest_row : ∀ x ∈ E, x ≠ a → x ≠ b → x.1 ≠ a.1 := fun x hx h1 h2 h => by
    rcases hrow x hx h with h' | h'
    · exact h1 h'
    · exact h2 h'
  have rest_col : ∀ x ∈ E, x ≠ a → x ≠ b → c + 1 ≤ x.2 :=
    fun x hx h1 h2 => hRest.1 x (mem_rest x hx h1 h2)
  have rest_rows : ∀ x ∈ E, ∀ y ∈ E, x ≠ a → x ≠ b → y ≠ a → y ≠ b → x.1 = y.1 → x = y :=
    fun x hx y hy h1 h2 h3 h4 h => hRest.2 x (mem_rest x hx h1 h2) y (mem_rest y hy h3 h4) h
  have hAdOne : ∀ u v : Cell, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → c + 1 ≤ u.2 →
      Ad c (E.erase v) := by
    intro u v huv hu2
    have hu1 : u.1 = a.1 := by rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    have hother : ∀ x, x ≠ v → x ≠ u → x ≠ a ∧ x ≠ b := by
      intro x h1 h2
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h2, h1⟩
      · exact ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨hxv, hxE⟩ := mem_erase.1 hx
      by_cases hxu : x = u
      · rw [hxu]; exact hu2
      · obtain ⟨h1, h2⟩ := hother x hxv hxu
        exact rest_col x hxE h1 h2
    · obtain ⟨hxv, hxE⟩ := mem_erase.1 hx
      obtain ⟨hyv, hyE⟩ := mem_erase.1 hy
      by_cases hxu : x = u
      · by_cases hyu : y = u
        · rw [hxu, hyu]
        · obtain ⟨h1, h2⟩ := hother y hyv hyu
          exact (rest_row y hyE h1 h2 (by rw [← hxy, hxu, hu1])).elim
      · obtain ⟨h1, h2⟩ := hother x hxv hxu
        by_cases hyu : y = u
        · exact (rest_row x hxE h1 h2 (by rw [hxy, hyu, hu1])).elim
        · obtain ⟨h3, h4⟩ := hother y hyv hyu
          exact rest_rows x hxE y hyE h1 h2 h3 h4 hxy
  have hK : ∀ y ∈ E, Ad c (E.erase y) → (y = a ∧ c ≤ a.2) ∨ (y = b ∧ c + 1 ≤ a.2) := by
    intro y hy hAd
    by_cases hya : y = a
    · left
      refine ⟨hya, ?_⟩
      have := hAd.1 b (mem_erase.2 ⟨fun h => hab (hya.symm.trans h.symm), hb⟩)
      rw [hb2] at this
      omega
    · by_cases hyb : y = b
      · right
        exact ⟨hyb, hAd.1 a (mem_erase.2 ⟨fun h => hya h.symm, ha⟩)⟩
      · exact (hab (hAd.2 a (mem_erase.2 ⟨fun h => hya h.symm, ha⟩) b
          (mem_erase.2 ⟨fun h => hyb h.symm, hb⟩) rfl)).elim
  have hmna : mn E a := by
    intro x hx hxa
    by_contra hxne
    have hxb : x ≠ b := fun h => by
      rw [h] at hxa
      have := hxa.2
      rw [hb2] at this
      omega
    have hx1 : x.1 ≠ a.1 := rest_row x hx hxne hxb
    have hxa2 := hxa.2
    have hy : (x.1, a.2 + 1) ∈ E := hC.2 x hx b hb _ (rg_col (hC.1 x hx) (by omega))
      ⟨le_rfl, show x.2 ≤ a.2 + 1 by omega⟩ ⟨hxa.1, le_rfl⟩
    have hya : (x.1, a.2 + 1) ≠ a := fun h => hx1 ((Prod.ext_iff.1 h).1)
    have hyb : (x.1, a.2 + 1) ≠ b := fun h => hx1 ((Prod.ext_iff.1 h).1)
    have h' : x.2 = a.2 + 1 := (Prod.ext_iff.1 (rest_rows x hx _ hy hxne hxb hya hyb rfl)).2
    omega
  have hnmnb : ¬ mn E b := fun h => hab (h a ha hlab)
  have hnmxa : ¬ mx E a := fun h => hab (h b hb hlab).symm
  have hA1 : (A1 c E).card = if c ≤ a.2 then 1 else 0 := by
    by_cases hca : c ≤ a.2
    · rw [if_pos hca, card_eq_one]
      refine ⟨a, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨ha, hmna,
        hAdOne b a (Or.inr ⟨rfl, rfl⟩) (by rw [hb2]; omega)⟩, fun y hy => ?_⟩⟩
      obtain ⟨hyE, hmy, hAdy⟩ := mem_filter.1 hy
      rcases hK y hyE hAdy with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · rw [h] at hmy; exact (hnmnb hmy).elim
    · rw [if_neg hca, card_eq_zero]
      refine filter_eq_empty_iff.2 fun y hyE h => ?_
      rcases hK y hyE h.2 with ⟨-, h'⟩ | ⟨h', -⟩
      · exact hca h'
      · exact hnmnb (h' ▸ h.1)
  have hA2 : (A2 c E).card = if c + 1 ≤ a.2 ∧ mx E b then 1 else 0 := by
    by_cases h : c + 1 ≤ a.2 ∧ mx E b
    · rw [if_pos h, card_eq_one]
      refine ⟨b, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hb, h.2,
        hAdOne a b (Or.inl ⟨rfl, rfl⟩) h.1⟩, fun y hy => ?_⟩⟩
      obtain ⟨hyE, hmy, hAdy⟩ := mem_filter.1 hy
      rcases hK y hyE hAdy with ⟨h', -⟩ | ⟨h', -⟩
      · rw [h'] at hmy; exact (hnmxa hmy).elim
      · exact h'
    · rw [if_neg h, card_eq_zero]
      refine filter_eq_empty_iff.2 fun y hyE hy => ?_
      rcases hK y hyE hy.2 with ⟨h', -⟩ | ⟨h', h''⟩
      · exact hnmxa (h' ▸ hy.1)
      · exact h ⟨h'', h' ▸ hy.1⟩
  have hzA3 : ∀ z ∈ A3 c E, z = b ∧ a.2 = c := by
    intro z hz
    obtain ⟨hzE, hz2, hw, -, -, -⟩ := mem_filter.1 hz
    have hzw : z ≠ (z.1, c) := fun h => by
      have : z.2 = c := (Prod.ext_iff.1 h).2
      omega
    by_cases hz1 : z.1 = a.1
    · rcases hrow z hzE hz1 with h | h
      · exfalso
        rcases hrow _ hw hz1 with h' | h'
        · have : c = a.2 := (Prod.ext_iff.1 h').2
          rw [h] at hz2
          omega
        · have : c = b.2 := (Prod.ext_iff.1 h').2
          rw [h] at hz2
          rw [hb2] at this
          omega
      · refine ⟨h, ?_⟩
        rw [h, hb2] at hz2
        omega
    · have h1 : z ≠ a := fun h => hz1 ((Prod.ext_iff.1 h).1)
      have h2 : z ≠ b := fun h => hz1 ((Prod.ext_iff.1 h).1)
      have h3 : (z.1, c) ≠ a := fun h => hz1 ((Prod.ext_iff.1 h).1)
      have h4 : (z.1, c) ≠ b := fun h => hz1 ((Prod.ext_iff.1 h).1)
      exact (hzw (rest_rows z hzE _ hw h1 h2 h3 h4 rfl)).elim
  have hA3 : (A3 c E).card = if a.2 = c ∧ mx E b then 1 else 0 := by
    by_cases h : a.2 = c ∧ mx E b
    · rw [if_pos h, card_eq_one]
      refine ⟨b, eq_singleton_iff_unique_mem.2 ⟨?_, fun z hz => (hzA3 z hz).1⟩⟩
      have hwa : (b.1, c) = a := Prod.ext rfl h.1.symm
      have hac := h.1
      refine mem_filter.2 ⟨hb, by rw [hb2, hac], by rw [hwa]; exact ha, h.2, ?_, ?_⟩
      · rw [hwa]
        intro x hx hax
        by_contra hxa
        obtain ⟨hxb, hxE⟩ := mem_erase.1 hx
        have hx2 := rest_col x hxE hxa hxb
        exact hxb (h.2 x hxE ⟨hax.1, by rw [hb2]; omega⟩)
      · rw [hwa, erase_right_comm]
        exact hRest
    · rw [if_neg h, card_eq_zero]
      refine filter_eq_empty_iff.2 fun z hzE hz' => ?_
      obtain ⟨h1, h2⟩ := hzA3 z (mem_filter.2 ⟨hzE, hz'⟩)
      rw [h1] at hz'
      exact h ⟨h2, hz'.2.2.1⟩
  have hErr : Err c E ↔ c ≤ a.2 ∧ ¬ mx E b := by
    constructor
    · rintro ⟨q, hq, hcq, hq2, hq3, hq4, -⟩
      have hqq : q ≠ (q.1, q.1 + 1) := fun h => by
        have : q.2 = q.1 + 1 := (Prod.ext_iff.1 h).2
        omega
      have hq1 : q.1 = a.1 := by
        by_contra hq1
        have h1 : q ≠ a := fun h => hq1 ((Prod.ext_iff.1 h).1)
        have h2 : q ≠ b := fun h => hq1 ((Prod.ext_iff.1 h).1)
        have h3 : (q.1, q.1 + 1) ≠ a := fun h => hq1 ((Prod.ext_iff.1 h).1)
        have h4 : (q.1, q.1 + 1) ≠ b := fun h => hq1 ((Prod.ext_iff.1 h).1)
        exact hqq (rest_rows q hq _ hq3 h1 h2 h3 h4 rfl)
      have hqa : q = a := by
        rcases hrow q hq hq1 with h | h
        · exact h
        · exfalso
          rcases hrow _ hq3 hq1 with h' | h'
          · have e1 : q.1 + 1 = a.2 := (Prod.ext_iff.1 h').2
            have e2 : q.2 = a.2 + 1 := ((Prod.ext_iff.1 h).2).trans hb2
            omega
          · exact hqq (h.trans h'.symm)
      have ha1 : a.1 = q.1 := by rw [hqa]
      have ha2 : a.2 = q.1 := by rw [← hqa, hq2]
      refine ⟨by omega, fun hm => ?_⟩
      have h' := hm _ hq4 ⟨show a.1 ≤ q.1 + 1 by omega, show a.2 + 1 ≤ q.1 + 1 by omega⟩
      have : q.1 + 1 = a.1 := (Prod.ext_iff.1 h').1
      omega
    · rintro ⟨hca, hnm⟩
      have hex : ∃ x ∈ E, Le b x ∧ x ≠ b := by
        by_contra hno
        apply hnm
        intro x hx hbx
        by_contra hxb
        exact hno ⟨x, hx, hbx, hxb⟩
      obtain ⟨x, hx, hbx, hxb⟩ := hex
      have hx2 : a.2 + 1 ≤ x.2 := hbx.2
      have hxa : x ≠ a := fun h => by
        rw [h] at hx2
        omega
      have hx1 : x.1 ≠ a.1 := rest_row x hx hxa hxb
      have hx1' : a.1 < x.1 := lt_of_le_of_ne hbx.1 (Ne.symm hx1)
      have hnr : ¬ Rg sh (x.1, a.2) := by
        intro hr
        have hy : (x.1, a.2) ∈ E := hC.2 a ha x hx _ hr ⟨hx1'.le, le_rfl⟩
          ⟨le_rfl, show a.2 ≤ x.2 by omega⟩
        have h1 : (x.1, a.2) ≠ a := fun h => hx1 ((Prod.ext_iff.1 h).1)
        have h2 : (x.1, a.2) ≠ b := fun h => hx1 ((Prod.ext_iff.1 h).1)
        have h' : a.2 = x.2 := (Prod.ext_iff.1 (rest_rows _ hy x hx h1 h2 hxa hxb rfl)).2
        omega
      have hsh : sh = true := by
        by_contra h
        exact hnr (fun h' => (h h').elim)
      have hxs : a.2 < x.1 := by
        by_contra h
        exact hnr (fun _ => show x.1 ≤ a.2 by omega)
      have hraa : a.1 ≤ a.2 := hC.1 a ha hsh
      have hz : (a.2 + 1, a.2 + 1) ∈ E := hC.2 b hb x hx _ (fun _ => le_rfl)
        ⟨show a.1 ≤ a.2 + 1 by omega, le_rfl⟩ ⟨show a.2 + 1 ≤ x.1 by omega, hx2⟩
      have hdiag : a.1 = a.2 := by
        by_contra hne
        have hlt : a.1 < a.2 := lt_of_le_of_ne hraa hne
        have hu : (a.1 + 1, a.2) ∈ E := hC.2 a ha _ hz _ (fun _ => show a.1 + 1 ≤ a.2 by omega)
          ⟨Nat.le_succ _, le_rfl⟩ ⟨show a.1 + 1 ≤ a.2 + 1 by omega, Nat.le_succ _⟩
        have hv : (a.1 + 1, a.2 + 1) ∈ E := hC.2 b hb _ hz _
          (fun _ => show a.1 + 1 ≤ a.2 + 1 by omega)
          ⟨Nat.le_succ _, le_rfl⟩ ⟨show a.1 + 1 ≤ a.2 + 1 by omega, le_rfl⟩
        have h1 : (a.1 + 1, a.2) ≠ a := fun h => by
          have : a.1 + 1 = a.1 := (Prod.ext_iff.1 h).1
          omega
        have h2 : (a.1 + 1, a.2) ≠ b := fun h => by
          have : a.1 + 1 = a.1 := (Prod.ext_iff.1 h).1
          omega
        have h3 : (a.1 + 1, a.2 + 1) ≠ a := fun h => by
          have : a.1 + 1 = a.1 := (Prod.ext_iff.1 h).1
          omega
        have h4 : (a.1 + 1, a.2 + 1) ≠ b := fun h => by
          have : a.1 + 1 = a.1 := (Prod.ext_iff.1 h).1
          omega
        have h' : a.2 = a.2 + 1 := (Prod.ext_iff.1 (rest_rows _ hu _ hv h1 h2 h3 h4 rfl)).2
        omega
      have hbq : (a.1, a.1 + 1) = b := Prod.ext rfl (show a.1 + 1 = a.2 + 1 by omega)
      refine ⟨a, ha, by omega, hdiag.symm, by rw [hbq]; exact hb, by rw [hdiag]; exact hz,
        hAdOne b a (Or.inr ⟨rfl, rfl⟩) (by rw [hb2]; omega)⟩
  have hE : (if Err c E then 1 else 0) = if (c ≤ a.2 ∧ ¬ mx E b) then 1 else 0 := by
    by_cases h : Err c E
    · rw [if_pos h, if_pos (hErr.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hErr.2 h'))]
  rw [hA1, hA2, hA3, hE]
  by_cases hM : mx E b
  · have e2 : (c + 1 ≤ a.2 ∧ mx E b) ↔ c + 1 ≤ a.2 := and_iff_left hM
    have e3 : (a.2 = c ∧ mx E b) ↔ a.2 = c := and_iff_left hM
    have e4 : (c ≤ a.2 ∧ ¬ mx E b) ↔ False := ⟨fun h => h.2 hM, False.elim⟩
    simp only [e2, e3, e4, ↓reduceIte, add_zero]
    split_ifs <;> omega
  · have e2 : (c + 1 ≤ a.2 ∧ mx E b) ↔ False := ⟨fun h => hM h.2, False.elim⟩
    have e3 : (a.2 = c ∧ mx E b) ↔ False := ⟨fun h => hM h.2, False.elim⟩
    have e4 : (c ≤ a.2 ∧ ¬ mx E b) ↔ c ≤ a.2 := and_iff_left hM
    simp only [e2, e3, e4, ↓reduceIte, zero_add]

theorem LLpair {sh : Bool} {c : ℕ} {E : Finset Cell} (hC : Cvx sh E) {u v : Cell} (hu : u ∈ E)
    (hv : v ∈ E) (hlt : u.2 < v.2) (hvu : v.1 = u.1)
    (hrow : ∀ x ∈ E, x.1 = u.1 → x = u ∨ x = v) (hRest : Ad c ((E.erase u).erase v)) :
    (A1 c E).card = (A2 c E).card + (A3 c E).card + (if Err c E then 1 else 0) := by
  have hv' : v = (u.1, u.2 + 1) := by
    by_contra hne
    have hlt' : u.2 + 1 < v.2 := by
      rcases Nat.lt_or_ge (u.2 + 1) v.2 with h | h
      · exact h
      · exact (hne (Prod.ext_iff.2 ⟨hvu, by show v.2 = u.2 + 1; omega⟩)).elim
    have hy : (u.1, u.2 + 1) ∈ E := hC.2 u hu v hv _ (rg_col (hC.1 u hu) (Nat.le_succ _))
      ⟨le_rfl, Nat.le_succ _⟩ ⟨hvu.ge, hlt'.le⟩
    rcases hrow _ hy rfl with h | h
    · have : u.2 + 1 = u.2 := (Prod.ext_iff.1 h).2
      omega
    · have : u.2 + 1 = v.2 := (Prod.ext_iff.1 h).2
      omega
  subst hv'
  exact LLd hC hu hv hRest hrow

/-- The local lemma: for every order-convex set `E`, the three counts and the diagonal
correction balance. -/
theorem localLemma {sh : Bool} {c : ℕ} {E : Finset Cell} (hC : Cvx sh E) :
    (A1 c E).card = (A2 c E).card + (A3 c E).card + (if Err c E then 1 else 0) := by
  by_cases hA : Ad c E
  · exact LLa hC hA
  by_cases hK : ∃ y ∈ E, Ad c (E.erase y)
  swap
  · exact LLb fun y hy h => hK ⟨y, hy, h⟩
  obtain ⟨y0, hy0, hA0⟩ := hK
  by_cases hp : ∃ p ∈ E, p ≠ y0 ∧ p.1 = y0.1
  · obtain ⟨p, hp, hpy, hp1⟩ := hp
    have hrow : ∀ x ∈ E, x.1 = y0.1 → x = y0 ∨ x = p := by
      intro x hx hx1
      by_cases hxy : x = y0
      · exact Or.inl hxy
      · exact Or.inr (hA0.2 x (mem_erase.2 ⟨hxy, hx⟩) p (mem_erase.2 ⟨hpy, hp⟩)
          (hx1.trans hp1.symm))
    have hcol : y0.2 ≠ p.2 := fun h => hpy (Prod.ext hp1 h.symm)
    rcases lt_or_gt_of_ne hcol with hlt | hlt
    · exact LLpair hC hy0 hp hlt hp1 hrow (hA0.mono (erase_subset _ _))
    · exact LLpair hC hp hy0 hlt hp1.symm (fun x hx hx1 => (hrow x hx (hx1.trans hp1)).symm)
        (hA0.mono (by rw [erase_right_comm]; exact erase_subset _ _))
  · have hrow : ∀ x ∈ E, x.1 = y0.1 → x = y0 := fun x hx hx1 => by
      by_contra h
      exact hp ⟨x, hx, h, hx1⟩
    have hc : y0.2 ≤ c := by
      by_contra hc
      apply hA
      refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · by_cases hx0 : x = y0
        · rw [hx0]; omega
        · exact hA0.1 x (mem_erase.2 ⟨hx0, hx⟩)
      · by_cases hx0 : x = y0
        · rw [hx0] at hxy ⊢; exact (hrow y hy hxy.symm).symm
        · by_cases hy0' : y = y0
          · rw [hy0'] at hxy ⊢; exact hrow x hx hxy
          · exact hA0.2 x (mem_erase.2 ⟨hx0, hx⟩) y (mem_erase.2 ⟨hy0', hy⟩) hxy
    exact LLc hC hy0 hc hA0 hrow

/-! ### The closed form `G` and its recursion -/

/-- `D` is an up-set of `s`. -/
def Up (s D : Finset Cell) : Prop := ∀ x ∈ D, ∀ y ∈ s, Le x y → y ∈ D

instance (s D : Finset Cell) : Decidable (Up s D) := by unfold Up; infer_instance

/-- Removable sets of size `j` with at most one cell per row, all in columns `≥ c+1`. -/
def Adm (c : ℕ) (s : Finset Cell) (j : ℕ) : Finset (Finset Cell) :=
  s.powerset.filter (fun D => Up s D ∧ Ad c D ∧ D.card = j)

/-- `G c j s = ∑ f^(s \ D)` over admissible `D` of size `j`. -/
noncomputable def G (c j : ℕ) (s : Finset Cell) : ℕ := ∑ D ∈ Adm c s j, f Le (s \ D)

theorem mem_Adm {c : ℕ} {s : Finset Cell} {j : ℕ} {D : Finset Cell} :
    D ∈ Adm c s j ↔ D ⊆ s ∧ Up s D ∧ Ad c D ∧ D.card = j := by
  unfold Adm; rw [mem_filter, mem_powerset]

theorem reindex {α γ : Type*} (A : Finset α) (B : α → Finset γ) (W : Finset (Finset Cell))
    (Q : Finset Cell → Cell → Prop) [∀ E, DecidablePred (Q E)]
    (fw : α → γ → Finset Cell × Cell) (bw : Finset Cell → Cell → α × γ)
    (h1 : ∀ a ∈ A, ∀ b ∈ B a, (fw a b).1 ∈ W ∧ (fw a b).2 ∈ (fw a b).1 ∧
      Q (fw a b).1 (fw a b).2 ∧ bw (fw a b).1 (fw a b).2 = (a, b))
    (h2 : ∀ E ∈ W, ∀ y ∈ E, Q E y → (bw E y).1 ∈ A ∧ (bw E y).2 ∈ B (bw E y).1 ∧
      fw (bw E y).1 (bw E y).2 = (E, y))
    (g : Finset Cell → ℕ) :
    ∑ a ∈ A, ∑ b ∈ B a, g (fw a b).1 = ∑ E ∈ W, (E.filter (Q E)).card * g E := by
  have rhs : ∑ E ∈ W, (E.filter (Q E)).card * g E =
      ∑ E ∈ W, ∑ _y ∈ E.filter (Q E), g E := by
    refine sum_congr rfl fun E _ => ?_
    rw [sum_const, smul_eq_mul]
  rw [rhs, sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨(fw p.1 p.2).1, (fw p.1 p.2).2⟩)
    (fun q => ⟨(bw q.1 q.2).1, (bw q.1 q.2).2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    rw [mem_sigma] at h ⊢
    obtain ⟨ha, hb, hq, -⟩ := h1 a h.1 b h.2
    exact ⟨ha, mem_filter.2 ⟨hb, hq⟩⟩
  · rintro ⟨E, y⟩ h
    rw [mem_sigma, mem_filter] at h
    rw [mem_sigma]
    obtain ⟨ha, hb, -⟩ := h2 E h.1 y h.2.1 h.2.2
    exact ⟨ha, hb⟩
  · rintro ⟨a, b⟩ h
    rw [mem_sigma] at h
    obtain ⟨-, -, -, e⟩ := h1 a h.1 b h.2
    simp only [e]
  · rintro ⟨E, y⟩ h
    rw [mem_sigma, mem_filter] at h
    obtain ⟨-, -, e⟩ := h2 E h.1 y h.2.1 h.2.2
    simp only [e]
  · rintro ⟨a, b⟩ _
    rfl

/-- Error indicator for `G`. -/
def ErrS (c : ℕ) (s E : Finset Cell) (j : ℕ) : Prop := Up s E ∧ E.card = j + 1 ∧ Err c E

instance (c : ℕ) (s E : Finset Cell) (j : ℕ) : Decidable (ErrS c s E j) := by
  unfold ErrS; infer_instance

theorem sdiff_erase_erase (s D : Finset Cell) (z w : Cell) :
    (s.erase z).erase w \ D = s \ insert z (insert w D) := by
  ext x; simp only [mem_sdiff, mem_erase, mem_insert]; tauto

theorem mem_P {c : ℕ} {s : Finset Cell} {z : Cell} :
    z ∈ P c s ↔ z ∈ tops Le s ∧ z.2 = c + 1 ∧ (z.1, c) ∈ tops Le (s.erase z) := by
  unfold P; rw [mem_filter]

theorem G_rec {sh : Bool} {s : Finset Cell} (hs : IsSh sh s) (hne : s.Nonempty) (c j : ℕ) :
    G c (j + 1) s = ∑ z ∈ tops Le s, G c (j + 1) (s.erase z) +
      ∑ z ∈ P c s, G c j ((s.erase z).erase (z.1, c)) +
      ∑ E ∈ s.powerset, (if ErrS c s E (j + 1) then 1 else 0) * f Le (s \ E) := by
  have s1 : G c (j + 1) s = ∑ E ∈ s.powerset, (E.filter (fun y => E.erase y ∈ Adm c s (j + 1) ∧
      y ∈ tops Le (s \ E.erase y))).card * f Le (s \ E) := by
    have e : G c (j + 1) s = ∑ D ∈ Adm c s (j + 1), ∑ y ∈ tops Le (s \ D),
        f Le (s \ insert y D) := by
      unfold G
      refine sum_congr rfl fun D hD => ?_
      have hD' := mem_Adm.1 hD
      have hne' : (s \ D).Nonempty := by
        refine ⟨(0, 0), mem_sdiff.2 ⟨hs.zero_mem hne, fun h => ?_⟩⟩
        have := hD'.2.2.1.1 _ h
        simp at this
      rw [f_cons hne']
      exact sum_congr rfl fun y _ => by rw [sdiff_insert]
    rw [e]
    refine reindex (Adm c s (j + 1)) (fun D => tops Le (s \ D)) s.powerset
      (fun E y => E.erase y ∈ Adm c s (j + 1) ∧ y ∈ tops Le (s \ E.erase y))
      (fun D y => (insert y D, y)) (fun E y => (E.erase y, y)) ?_ ?_ (fun E => f Le (s \ E))
    · intro D hD y hy
      have hD' := mem_Adm.1 hD
      have hy' := mem_sdiff.1 (tops_subset _ hy)
      simp only
      rw [erase_insert hy'.2]
      exact ⟨mem_powerset.2 (insert_subset hy'.1 hD'.1), mem_insert_self _ _, ⟨hD, hy⟩, rfl⟩
    · intro E _ y hy hQ
      simp only
      exact ⟨hQ.1, hQ.2, by rw [insert_erase hy]⟩
  have s2 : ∑ z ∈ tops Le s, G c (j + 1) (s.erase z) = ∑ E ∈ s.powerset,
      (E.filter (fun y => y ∈ tops Le s ∧ E.erase y ∈ Adm c (s.erase y) (j + 1))).card *
        f Le (s \ E) := by
    have e : ∑ z ∈ tops Le s, G c (j + 1) (s.erase z) = ∑ z ∈ tops Le s,
        ∑ D ∈ Adm c (s.erase z) (j + 1), f Le (s \ insert z D) := by
      refine sum_congr rfl fun z _ => ?_
      unfold G
      refine sum_congr rfl fun D _ => ?_
      rw [erase_sdiff_comm, sdiff_insert]
    rw [e]
    refine reindex (tops Le s) (fun z => Adm c (s.erase z) (j + 1)) s.powerset
      (fun E y => y ∈ tops Le s ∧ E.erase y ∈ Adm c (s.erase y) (j + 1))
      (fun z D => (insert z D, z)) (fun E y => (y, E.erase y)) ?_ ?_ (fun E => f Le (s \ E))
    · intro z hz D hD
      have hD' := mem_Adm.1 hD
      have hzD : z ∉ D := fun h => (mem_erase.1 (hD'.1 h)).1 rfl
      simp only
      rw [erase_insert hzD]
      exact ⟨mem_powerset.2 (insert_subset (tops_subset _ hz) (hD'.1.trans (erase_subset _ _))),
        mem_insert_self _ _, ⟨hz, hD⟩, rfl⟩
    · intro E _ y hy hQ
      simp only
      exact ⟨hQ.1, hQ.2, by rw [insert_erase hy]⟩
  have s3 : ∑ z ∈ P c s, G c j ((s.erase z).erase (z.1, c)) = ∑ E ∈ s.powerset,
      (E.filter (fun y => y ∈ P c s ∧ (y.1, c) ∈ E ∧
        (E.erase y).erase (y.1, c) ∈ Adm c ((s.erase y).erase (y.1, c)) j)).card *
        f Le (s \ E) := by
    have e : ∑ z ∈ P c s, G c j ((s.erase z).erase (z.1, c)) = ∑ z ∈ P c s,
        ∑ D ∈ Adm c ((s.erase z).erase (z.1, c)) j,
          f Le (s \ insert z (insert (z.1, c) D)) := by
      refine sum_congr rfl fun z _ => ?_
      unfold G
      refine sum_congr rfl fun D _ => ?_
      rw [sdiff_erase_erase]
    rw [e]
    refine reindex (P c s) (fun z => Adm c ((s.erase z).erase (z.1, c)) j) s.powerset
      (fun E y => y ∈ P c s ∧ (y.1, c) ∈ E ∧
        (E.erase y).erase (y.1, c) ∈ Adm c ((s.erase y).erase (y.1, c)) j)
      (fun z D => (insert z (insert (z.1, c) D), z))
      (fun E y => (y, (E.erase y).erase (y.1, c))) ?_ ?_ (fun E => f Le (s \ E))
    · intro z hz D hD
      have hD' := mem_Adm.1 hD
      obtain ⟨hzt, hz2, hwt⟩ := mem_P.1 hz
      have hw := mem_erase.1 (tops_subset _ hwt)
      have hzD : z ∉ insert (z.1, c) D := by
        rw [mem_insert]
        rintro (h | h)
        · exact hw.1 h.symm
        · exact (mem_erase.1 (mem_of_mem_erase (hD'.1 h))).1 rfl
      have hwD : (z.1, c) ∉ D := fun h => (mem_erase.1 (hD'.1 h)).1 rfl
      simp only
      rw [erase_insert hzD, erase_insert hwD]
      refine ⟨mem_powerset.2 (insert_subset (tops_subset _ hzt) (insert_subset hw.2
        (hD'.1.trans ((erase_subset _ _).trans (erase_subset _ _))))), mem_insert_self _ _,
        ⟨hz, mem_insert_of_mem (mem_insert_self _ _), hD⟩, rfl⟩
    · intro E _ y hy hQ
      have hy2 := (mem_P.1 hQ.1).2.1
      have hwy : (y.1, c) ∈ E.erase y := mem_erase.2 ⟨fun h => by
        have : c = y.2 := (Prod.ext_iff.1 h).2
        omega, hQ.2.1⟩
      simp only
      exact ⟨hQ.1, hQ.2.2, by rw [insert_erase hwy, insert_erase hy]⟩
  have s4 : ∀ E ∈ s.powerset,
      (E.filter (fun y => E.erase y ∈ Adm c s (j + 1) ∧ y ∈ tops Le (s \ E.erase y))).card =
      (E.filter (fun y => y ∈ tops Le s ∧ E.erase y ∈ Adm c (s.erase y) (j + 1))).card +
      (E.filter (fun y => y ∈ P c s ∧ (y.1, c) ∈ E ∧
        (E.erase y).erase (y.1, c) ∈ Adm c ((s.erase y).erase (y.1, c)) j)).card +
      (if ErrS c s E (j + 1) then 1 else 0) := by
    intro E hE
    have hEs := mem_powerset.1 hE
    by_cases hU : Up s E ∧ E.card = j + 1 + 1
    · have hUp := hU.1
      have hcard := hU.2
      have hC : Cvx sh E := ⟨fun x hx => hs.1 x (hEs hx), fun x hx z hz y hy hxy hyz =>
        hUp x hx y (hs.2 z (hEs hz) y hy hyz) hxy⟩
      have htop : ∀ y ∈ E, y ∈ tops Le s ↔ mx E y := by
        intro y hy
        rw [mem_tops]
        constructor
        · rintro ⟨-, h⟩ x hx hyx
          by_contra hne
          exact h x (hEs hx) hne hyx
        · intro h
          exact ⟨hEs hy, fun b hb hby hyb => hby (h b (hUp y hy b hb hyb) hyb)⟩
      have e1 : E.filter (fun y => E.erase y ∈ Adm c s (j + 1) ∧ y ∈ tops Le (s \ E.erase y)) =
          A1 c E := by
        refine filter_congr fun y hy => ?_
        rw [mem_Adm, mem_tops]
        constructor
        · rintro ⟨⟨-, hUp', hAd, -⟩, -, -⟩
          refine ⟨fun x hx hxy => ?_, hAd⟩
          by_contra hne
          have := hUp' x (mem_erase.2 ⟨hne, hx⟩) y (hEs hy) hxy
          exact (mem_erase.1 this).1 rfl
        · rintro ⟨hmn, hAd⟩
          refine ⟨⟨(erase_subset _ _).trans hEs, fun x hx t ht hxt => ?_, hAd, ?_⟩,
            mem_sdiff.2 ⟨hEs hy, fun h => (mem_erase.1 h).1 rfl⟩, fun b hb hby hyb => ?_⟩
          · have htE := hUp x (mem_of_mem_erase hx) t ht hxt
            refine mem_erase.2 ⟨fun hty => ?_, htE⟩
            rw [hty] at hxt
            exact (mem_erase.1 hx).1 (hmn x (mem_of_mem_erase hx) hxt)
          · have := card_erase_of_mem hy
            omega
          · obtain ⟨hbs, hbE⟩ := mem_sdiff.1 hb
            exact hbE (mem_erase.2 ⟨hby, hUp y hy b hbs hyb⟩)
      have e2 : E.filter (fun y => y ∈ tops Le s ∧ E.erase y ∈ Adm c (s.erase y) (j + 1)) =
          A2 c E := by
        refine filter_congr fun y hy => ?_
        rw [mem_Adm, htop y hy]
        constructor
        · rintro ⟨hmx, -, -, hAd, -⟩
          exact ⟨hmx, hAd⟩
        · rintro ⟨hmx, hAd⟩
          refine ⟨hmx, erase_subset_erase _ hEs, fun x hx t ht hxt => ?_, hAd, ?_⟩
          · exact mem_erase.2 ⟨(mem_erase.1 ht).1,
              hUp x (mem_of_mem_erase hx) t (mem_of_mem_erase ht) hxt⟩
          · have := card_erase_of_mem hy
            omega
      have e3 : E.filter (fun y => y ∈ P c s ∧ (y.1, c) ∈ E ∧
          (E.erase y).erase (y.1, c) ∈ Adm c ((s.erase y).erase (y.1, c)) j) = A3 c E := by
        refine filter_congr fun y hy => ?_
        rw [mem_P, mem_Adm, htop y hy]
        constructor
        · rintro ⟨⟨hmx, hy2, hwt⟩, hw, -, -, hAd, -⟩
          refine ⟨hy2, hw, hmx, fun x hx hwx => ?_, hAd⟩
          by_contra hne
          exact (mem_tops.1 hwt).2 x (mem_erase.2 ⟨(mem_erase.1 hx).1,
            hEs (mem_of_mem_erase hx)⟩) hne hwx
        · rintro ⟨hy2, hw, hmx, hmxw, hAd⟩
          have hwy : (y.1, c) ≠ y := fun h => by
            have : c = y.2 := (Prod.ext_iff.1 h).2
            omega
          refine ⟨⟨hmx, hy2, mem_tops.2 ⟨mem_erase.2 ⟨hwy, hEs hw⟩, fun b hb hbw hwb => ?_⟩⟩,
            hw, erase_subset_erase _ (erase_subset_erase _ hEs), fun x hx t ht hxt => ?_, hAd, ?_⟩
          · obtain ⟨hby, hbs⟩ := mem_erase.1 hb
            exact hbw (hmxw b (mem_erase.2 ⟨hby, hUp _ hw b hbs hwb⟩) hwb)
          · obtain ⟨htw, ht'⟩ := mem_erase.1 ht
            obtain ⟨hty, hts⟩ := mem_erase.1 ht'
            exact mem_erase.2 ⟨htw, mem_erase.2 ⟨hty,
              hUp x (mem_of_mem_erase (mem_of_mem_erase hx)) t hts hxt⟩⟩
          · have h1 := card_erase_of_mem hy
            have h2 := card_erase_of_mem (mem_erase.2 ⟨hwy, hw⟩)
            omega
      have e4 : (if ErrS c s E (j + 1) then 1 else 0) = if Err c E then 1 else 0 := by
        by_cases h : Err c E
        · rw [if_pos h, if_pos ⟨hUp, hcard, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2.2)]
      rw [e1, e2, e3, e4]
      exact localLemma hC
    · -- every count vanishes
      have hz1 : E.filter (fun y => E.erase y ∈ Adm c s (j + 1) ∧
          y ∈ tops Le (s \ E.erase y)) = ∅ := by
        refine filter_eq_empty_iff.2 fun y hy h => hU ⟨fun x hx t ht hxt => ?_, ?_⟩
        · obtain ⟨⟨-, hUp', -, -⟩, htop⟩ := (show _ ∧ _ from ⟨mem_Adm.1 h.1, h.2⟩)
          by_cases hxy : x = y
          · by_cases htE : t ∈ E.erase y
            · exact mem_of_mem_erase htE
            · by_cases hty : t = y
              · rw [hty]; exact hy
              · exact absurd (hxy ▸ hxt) ((mem_tops.1 htop).2 t (mem_sdiff.2 ⟨ht, htE⟩) hty)
          · exact mem_of_mem_erase (hUp' x (mem_erase.2 ⟨hxy, hx⟩) t ht hxt)
        · have h1 := (mem_Adm.1 h.1).2.2.2
          have h2 := card_erase_of_mem hy
          have h3 := card_pos.2 ⟨y, hy⟩
          omega
      have hz2 : E.filter (fun y => y ∈ tops Le s ∧ E.erase y ∈ Adm c (s.erase y) (j + 1)) = ∅ := by
        refine filter_eq_empty_iff.2 fun y hy h => hU ⟨fun x hx t ht hxt => ?_, ?_⟩
        · obtain ⟨htop, hAdm⟩ := h
          obtain ⟨-, hUp', -, -⟩ := mem_Adm.1 hAdm
          by_cases hty : t = y
          · rw [hty]; exact hy
          · by_cases hxy : x = y
            · exact absurd (hxy ▸ hxt) ((mem_tops.1 htop).2 t ht hty)
            · exact mem_of_mem_erase (hUp' x (mem_erase.2 ⟨hxy, hx⟩) t
                (mem_erase.2 ⟨hty, ht⟩) hxt)
        · have h1 := (mem_Adm.1 h.2).2.2.2
          have h2 := card_erase_of_mem hy
          have h3 := card_pos.2 ⟨y, hy⟩
          omega
      have hz3 : E.filter (fun y => y ∈ P c s ∧ (y.1, c) ∈ E ∧
          (E.erase y).erase (y.1, c) ∈ Adm c ((s.erase y).erase (y.1, c)) j) = ∅ := by
        refine filter_eq_empty_iff.2 fun y hy h => ?_
        obtain ⟨hP, hw, hAdm⟩ := h
        obtain ⟨htop, hy2, hwt⟩ := mem_P.1 hP
        obtain ⟨-, hUp', -, hc⟩ := mem_Adm.1 hAdm
        have hwy : (y.1, c) ≠ y := fun h => by
          have : c = y.2 := (Prod.ext_iff.1 h).2
          omega
        refine hU ⟨fun x hx t ht hxt => ?_, ?_⟩
        · by_cases hty : t = y
          · rw [hty]; exact hy
          · by_cases htw : t = (y.1, c)
            · rw [htw]; exact hw
            · by_cases hxy : x = y
              · exact absurd (hxy ▸ hxt) ((mem_tops.1 htop).2 t ht hty)
              · by_cases hxw : x = (y.1, c)
                · exact absurd (hxw ▸ hxt) ((mem_tops.1 hwt).2 t (mem_erase.2 ⟨hty, ht⟩) htw)
                · exact mem_of_mem_erase (mem_of_mem_erase (hUp' x
                    (mem_erase.2 ⟨hxw, mem_erase.2 ⟨hxy, hx⟩⟩) t
                    (mem_erase.2 ⟨htw, mem_erase.2 ⟨hty, ht⟩⟩) hxt))
        · have h1 := card_erase_of_mem hy
          have h2 := card_erase_of_mem (mem_erase.2 ⟨hwy, hw⟩)
          have h3 := card_pos.2 ⟨y, hy⟩
          have h4 := card_pos.2 ⟨_, mem_erase.2 ⟨hwy, hw⟩⟩
          omega
      have hz4 : ¬ ErrS c s E (j + 1) := fun h => hU ⟨h.1, h.2.1⟩
      rw [hz1, hz2, hz3, if_neg hz4, card_empty]
  rw [s1, s2, s3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun E hE => ?_
  rw [s4 E hE]
  ring

/-! ### Theorem A -/

theorem F_zero (c : ℕ) (s : Finset Cell) : F c 0 s = f Le s := by
  simp only [F, Nat.choose_zero_right]
  rw [f_eq_sum_ones]

theorem G_zero (c : ℕ) (s : Finset Cell) : G c 0 s = f Le s := by
  have h : Adm c s 0 = {∅} := by
    ext D
    rw [mem_Adm, mem_singleton]
    constructor
    · rintro ⟨-, -, -, h⟩
      exact card_eq_zero.1 h
    · rintro rfl
      exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty _),
        ⟨fun x hx => absurd hx (notMem_empty _), fun x hx => absurd hx (notMem_empty _)⟩,
        card_empty⟩
  rw [G, h, sum_singleton, sdiff_empty]

theorem G_empty (c j : ℕ) : G c (j + 1) ∅ = 0 := by
  have h : Adm c ∅ (j + 1) = ∅ := by
    ext D
    rw [mem_Adm]
    simp only [notMem_empty, iff_false]
    rintro ⟨hD, -, -, h⟩
    rw [subset_empty.1 hD, card_empty] at h
    omega
  rw [G, h, sum_empty]

theorem F_empty (c j : ℕ) : F c (j + 1) ∅ = 0 := by
  simp [F, lin_empty, X, cnt]

theorem errS_false {sh : Bool} {s : Finset Cell} (hs : IsSh sh s) (c j : ℕ)
    (hj : sh = false ∨ j = 0) (E : Finset Cell) (hE : E ⊆ s) : ¬ ErrS c s E (j + 1) := by
  rintro ⟨hUp, hcard, q, hq, -, hq2, hq3, hq4, hAd⟩
  rcases hj with hsh | hj
  · have hm : (q.1 + 1, q.1) ∈ E := hUp q hq _
      (hs.2 _ (hE hq4) _ (by simp [Rg, hsh]) ⟨le_rfl, Nat.le_succ _⟩)
      ⟨Nat.le_succ _, show q.2 ≤ q.1 by omega⟩
    have h1 : (q.1 + 1, q.1) ∈ E.erase q := mem_erase.2 ⟨fun h => by
      have : q.1 + 1 = q.1 := (Prod.ext_iff.1 h).1
      omega, hm⟩
    have h2 : (q.1 + 1, q.1 + 1) ∈ E.erase q := mem_erase.2 ⟨fun h => by
      have : q.1 + 1 = q.1 := (Prod.ext_iff.1 h).1
      omega, hq4⟩
    have : q.1 = q.1 + 1 := (Prod.ext_iff.1 (hAd.2 _ h1 _ h2 rfl)).2
    omega
  · have h3 : ({q, (q.1, q.1 + 1), (q.1 + 1, q.1 + 1)} : Finset Cell) ⊆ E := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hq, hq3, hq4⟩
    have hcard3 : ({q, (q.1, q.1 + 1), (q.1 + 1, q.1 + 1)} : Finset Cell).card = 3 :=
      card_eq_three.2 ⟨_, _, _, fun h => by
        have : q.2 = q.1 + 1 := (Prod.ext_iff.1 h).2
        omega, fun h => by
        have : q.1 = q.1 + 1 := (Prod.ext_iff.1 h).1
        omega, fun h => by
        have : q.1 = q.1 + 1 := (Prod.ext_iff.1 h).1
        omega, rfl⟩
    have := card_le_card h3
    omega

/-- **Theorem A.** For Young diagrams and every `j`, and for shifted diagrams with `j ≤ 1`,
`∑_T C(X_c(T), j) = ∑_D f^(s \ D)` over admissible `D` of size `j`. -/
theorem thmA_gen {sh : Bool} (c : ℕ) (s : Finset Cell) :
    ∀ j, IsSh sh s → (sh = false ∨ j ≤ 1) → F c j s = G c j s := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro j hs hj
  rcases j with _ | j
  · rw [F_zero, G_zero]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [F_empty, G_empty]
  have hj' : sh = false ∨ j ≤ 1 := hj.imp id (fun h => by omega)
  rw [F_rec c j hne, G_rec hs hne c j]
  have herr : ∑ E ∈ s.powerset, (if ErrS c s E (j + 1) then 1 else 0) * f Le (s \ E) = 0 :=
    sum_eq_zero fun E hE => by
      rw [if_neg (errS_false hs c j (hj.imp id (fun h => by omega)) E (mem_powerset.1 hE)),
        zero_mul]
  rw [herr, add_zero]
  congr 1
  · exact sum_congr rfl fun z hz => ih _ (erase_ssubset (tops_subset _ hz)) _ (hs.erase_top hz) hj
  · refine sum_congr rfl fun z hz => ?_
    have hz' := mem_P.1 hz
    exact ih _ ((erase_subset _ _).trans_ssubset (erase_ssubset (tops_subset _ hz'.1))) _
      ((hs.erase_top hz'.1).erase_top hz'.2.2) hj'

/-- Theorem A for Young diagrams. -/
theorem thmA {s : Finset Cell} (hs : IsSh false s) (c j : ℕ) : F c j s = G c j s :=
  thmA_gen c s j hs (Or.inl rfl)

/-! ### Shifted diagrams, second factorial moment -/

/-- `a, b, d = (r+1,r+1), (r,r+1), (r,r)` with `r ≥ c`. -/
def qd (c : ℕ) (a b d : Cell) : Prop :=
  c ≤ d.1 ∧ d.2 = d.1 ∧ b = (d.1, d.1 + 1) ∧ a = (d.1 + 1, d.1 + 1)

instance (c : ℕ) (a b : Cell) : DecidablePred (qd c a b) := fun d => by
  unfold qd; infer_instance

/-- Indicator that `z` and the first two cells of `l` form a `qd`-triple. -/
def hd3 (c : ℕ) (z : Cell) : List Cell → ℕ
  | b :: d :: _ => if qd c z b d then 1 else 0
  | [_] => 0
  | [] => 0

/-- Number of consecutive `qd`-triples. -/
def tri (c : ℕ) : List Cell → ℕ
  | [] => 0
  | z :: l => hd3 c z l + tri c l

/-- `C c s = ∑_T #{r ≥ c : T(r,r), T(r,r+1), T(r+1,r+1) are consecutive}`. -/
noncomputable def C (c : ℕ) (s : Finset Cell) : ℕ := ∑ l ∈ lin Le s, tri c l

theorem sum_hd3 (c : ℕ) (z : Cell) (t : Finset Cell) :
    ∑ l ∈ lin Le t, hd3 c z l = ∑ b ∈ tops Le t, ∑ d ∈ tops Le (t.erase b),
      (if qd c z b d then 1 else 0) * f Le ((t.erase b).erase d) := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp only [lin_empty, tops_empty, sum_singleton, sum_empty, hd3]
  rw [sum_lin_cons hne]
  refine sum_congr rfl fun b _ => ?_
  rcases (t.erase b).eq_empty_or_nonempty with he | hne'
  · simp only [he, lin_empty, tops_empty, sum_singleton, sum_empty, hd3]
  rw [sum_lin_cons hne']
  refine sum_congr rfl fun d _ => ?_
  simp only [hd3]
  rw [sum_const, smul_eq_mul, f, mul_comm]

theorem C_rec (c : ℕ) {s : Finset Cell} (hne : s.Nonempty) :
    C c s = ∑ z ∈ tops Le s, C c (s.erase z) + ∑ z ∈ tops Le s, ∑ b ∈ tops Le (s.erase z),
      ∑ d ∈ tops Le ((s.erase z).erase b),
        (if qd c z b d then 1 else 0) * f Le (((s.erase z).erase b).erase d) := by
  unfold C
  rw [sum_lin_cons hne]
  simp only [tri, sum_add_distrib]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun z _ => sum_hd3 c z _

theorem three_eq {E : Finset Cell} (hcard : E.card = 3) {q : Cell} (hq : q ∈ E)
    (hq2 : q.2 = q.1) (hq3 : (q.1, q.1 + 1) ∈ E) (hq4 : (q.1 + 1, q.1 + 1) ∈ E) :
    E = {(q.1 + 1, q.1 + 1), (q.1, q.1 + 1), q} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hq4, hq3, hq⟩
  · rw [hcard, card_eq_three.2 ⟨_, _, _, fun h => by
      have : q.1 + 1 = q.1 := (Prod.ext_iff.1 h).1
      omega, fun h => by
      have : q.1 + 1 = q.1 := (Prod.ext_iff.1 h).1
      omega, fun h => by
      have : q.1 + 1 = q.2 := (Prod.ext_iff.1 h).2
      omega, rfl⟩]

/-- The source term of `C` equals the diagonal error term of `G`. -/
theorem src_eq {s : Finset Cell} (c : ℕ) :
    ∑ z ∈ tops Le s, ∑ b ∈ tops Le (s.erase z), ∑ d ∈ tops Le ((s.erase z).erase b),
      (if qd c z b d then 1 else 0) * f Le (((s.erase z).erase b).erase d) =
    ∑ E ∈ s.powerset, (if ErrS c s E (1 + 1) then 1 else 0) * f Le (s \ E) := by
  set Pp := (s ×ˢ s).filter
    (fun p : Cell × Cell => p.1 ∈ tops Le s ∧ p.2 ∈ tops Le (s.erase p.1)) with hPp
  have hmemP : ∀ p : Cell × Cell, p ∈ Pp ↔ p.1 ∈ tops Le s ∧ p.2 ∈ tops Le (s.erase p.1) := by
    intro p
    rw [hPp, mem_filter, mem_product]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨tops_subset s h.1, (erase_subset _ _) (tops_subset _ h.2)⟩, h⟩
  have e1 : ∑ z ∈ tops Le s, ∑ b ∈ tops Le (s.erase z), ∑ d ∈ tops Le ((s.erase z).erase b),
      (if qd c z b d then 1 else 0) * f Le (((s.erase z).erase b).erase d) =
      ∑ p ∈ Pp, ∑ d ∈ tops Le ((s.erase p.1).erase p.2),
        (if qd c p.1 p.2 d then 1 else 0) * f Le (((s.erase p.1).erase p.2).erase d) :=
    (sum_finset_product' Pp _ _ hmemP).symm
  have e2 : ∀ p ∈ Pp, ∑ d ∈ tops Le ((s.erase p.1).erase p.2),
      (if qd c p.1 p.2 d then 1 else 0) * f Le (((s.erase p.1).erase p.2).erase d) =
      ∑ d ∈ (tops Le ((s.erase p.1).erase p.2)).filter (qd c p.1 p.2),
        f Le (s \ (insert p.1 (insert p.2 {d}), d).1) := by
    intro p _
    rw [sum_filter]
    refine sum_congr rfl fun d _ => ?_
    split_ifs
    · rw [one_mul]
      congr 1
      ext x
      simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]
      tauto
    · rw [zero_mul]
  rw [e1, sum_congr rfl e2]
  have hle : ∀ x y t : Cell, Le x y → Le y t → Le x t :=
    fun x y t h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  refine Eq.trans (reindex Pp
    (fun p => (tops Le ((s.erase p.1).erase p.2)).filter (qd c p.1 p.2))
    s.powerset (fun E y => Up s E ∧ E.card = 3 ∧ c ≤ y.1 ∧ y.2 = y.1 ∧ (y.1, y.1 + 1) ∈ E ∧
      (y.1 + 1, y.1 + 1) ∈ E)
    (fun p d => (insert p.1 (insert p.2 {d}), d))
    (fun _ y => (((y.1 + 1, y.1 + 1), (y.1, y.1 + 1)), y)) ?_ ?_ (fun E => f Le (s \ E))) ?_
  · intro p hp d hd
    obtain ⟨hdt, hq⟩ := mem_filter.1 hd
    obtain ⟨hc, hd2, hb, ha⟩ := hq
    have h1 := (hmemP p).1 hp
    have hdd := mem_erase.1 (tops_subset _ hdt)
    have hds := mem_erase.1 hdd.2
    have hbs := mem_erase.1 (tops_subset _ h1.2)
    simp only
    refine ⟨mem_powerset.2 ?_, by simp, ⟨?_, ?_, hc, hd2, ?_, ?_⟩, ?_⟩
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨tops_subset _ h1.1, hbs.2, hds.2⟩
    · intro x hx t ht hxt
      have hdx : Le d x := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h, ha]; exact ⟨Nat.le_succ _, show d.2 ≤ d.1 + 1 by omega⟩
        · rw [h, hb]; exact ⟨le_rfl, show d.2 ≤ d.1 + 1 by omega⟩
        · rw [h]; exact ⟨le_rfl, le_rfl⟩
      simp only [mem_insert, mem_singleton]
      by_cases ht1 : t = p.1
      · exact Or.inl ht1
      · by_cases ht2 : t = p.2
        · exact Or.inr (Or.inl ht2)
        · by_contra htd
          exact (mem_tops.1 hdt).2 t (mem_erase.2 ⟨ht2, mem_erase.2 ⟨ht1, ht⟩⟩)
            (fun h => htd (Or.inr (Or.inr h))) (hle _ _ _ hdx hxt)
    · rw [card_eq_three]
      exact ⟨_, _, _, fun h => hbs.1 h.symm, fun h => hds.1 h.symm, fun h => hdd.1 h.symm, rfl⟩
    · rw [← hb]; simp
    · rw [← ha]; simp
    · rw [← ha, ← hb]
  · intro E hE y hy hQ
    obtain ⟨hUp, hcard, hcy, hy2, hy3, hy4⟩ := hQ
    have hEs := mem_powerset.1 hE
    have hE3 := three_eq hcard hy hy2 hy3 hy4
    have hmem : ∀ t ∈ E, t = (y.1 + 1, y.1 + 1) ∨ t = (y.1, y.1 + 1) ∨ t = y := by
      intro t ht
      rw [hE3] at ht
      simpa using ht
    simp only
    refine ⟨(hmemP _).2 ⟨mem_tops.2 ⟨hEs hy4, fun t ht hne hle' => ?_⟩,
      mem_tops.2 ⟨mem_erase.2 ⟨fun h => by
        have : y.1 = y.1 + 1 := (Prod.ext_iff.1 h).1
        omega, hEs hy3⟩, fun t ht hne hle' => ?_⟩⟩,
      mem_filter.2 ⟨mem_tops.2 ⟨mem_erase.2 ⟨fun h => by
        have : y.2 = y.1 + 1 := (Prod.ext_iff.1 h).2
        omega, mem_erase.2 ⟨fun h => by
        have : y.1 = y.1 + 1 := (Prod.ext_iff.1 h).1
        omega, hEs hy⟩⟩, fun t ht hne hle' => ?_⟩, hcy, hy2, rfl, rfl⟩, ?_⟩
    · rcases hmem t (hUp _ hy4 t ht hle') with h | h | h
      · exact hne h
      · rw [h] at hle'
        have := hle'.1
        simp at this
      · rw [h] at hle'
        have := hle'.1
        simp at this
    · obtain ⟨htz, hts⟩ := mem_erase.1 ht
      rcases hmem t (hUp _ hy3 t hts hle') with h | h | h
      · exact htz h
      · exact hne h
      · rw [h] at hle'
        have := hle'.2
        simp only at this
        omega
    · obtain ⟨htb, ht'⟩ := mem_erase.1 ht
      obtain ⟨htz, hts⟩ := mem_erase.1 ht'
      rcases hmem t (hUp _ hy t hts hle') with h | h | h
      · exact htz h
      · exact htb h
      · exact hne h
    · rw [hE3]
  · refine sum_congr rfl fun E _ => ?_
    congr 1
    by_cases h : ErrS c s E (1 + 1)
    · rw [if_pos h, card_eq_one]
      obtain ⟨hUp, hcard, q, hq, hcq, hq2, hq3, hq4, -⟩ := h
      have hE3 := three_eq hcard hq hq2 hq3 hq4
      refine ⟨q, eq_singleton_iff_unique_mem.2
        ⟨mem_filter.2 ⟨hq, hUp, hcard, hcq, hq2, hq3, hq4⟩, fun y hy => ?_⟩⟩
      obtain ⟨hyE, -, -, -, hy2, hy3, -⟩ := mem_filter.1 hy
      rw [hE3] at hyE hy3
      simp only [mem_insert, mem_singleton] at hyE hy3
      rcases hyE with h | h | h
      · rw [h] at hy3
        rcases hy3 with h' | h' | h'
        · have : q.1 + 1 + 1 = q.1 + 1 := (Prod.ext_iff.1 h').2
          omega
        · have : q.1 + 1 = q.1 := (Prod.ext_iff.1 h').1
          omega
        · have : q.1 + 1 = q.1 := (Prod.ext_iff.1 h').1
          omega
      · have : q.1 + 1 = q.1 := by rw [h] at hy2; exact hy2
        omega
      · exact h
    · rw [if_neg h, card_eq_zero]
      refine filter_eq_empty_iff.2 fun y hy hQ => h ?_
      obtain ⟨hUp, hcard, hcy, hy2, hy3, hy4⟩ := hQ
      refine ⟨hUp, hcard, y, hy, hcy, hy2, hy3, hy4, ?_⟩
      have hE3 := three_eq hcard hy hy2 hy3 hy4
      have hxx : ∀ x ∈ E.erase y, x = (y.1 + 1, y.1 + 1) ∨ x = (y.1, y.1 + 1) := by
        intro x hx
        obtain ⟨hxy, hxE⟩ := mem_erase.1 hx
        rw [hE3] at hxE
        simp only [mem_insert, mem_singleton] at hxE
        rcases hxE with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hxy
      refine ⟨fun x hx => ?_, fun x hx x' hx' hxx' => ?_⟩
      · rcases hxx x hx with h | h <;> subst h <;> show c + 1 ≤ y.1 + 1 <;> omega
      · rcases hxx x hx with h | h <;> rcases hxx x' hx' with h' | h' <;> subst h <;> subst h'
        all_goals first | rfl | (exfalso; simp at hxx')

/-- **Theorem A′** (shifted diagrams, `j = 2`): `∑_T C(X_c(T), 2) + C = ∑_D g^(s \ D)`. -/
theorem thmA2 (c : ℕ) (s : Finset Cell) : IsSh true s → F c 2 s + C c s = G c 2 s := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hs
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [show (2 : ℕ) = 1 + 1 from rfl, F_empty, G_empty]
    simp [C, lin_empty, tri]
  show F c (1 + 1) s + C c s = G c (1 + 1) s
  rw [F_rec c 1 hne, G_rec hs hne c 1, C_rec c hne, src_eq c]
  have hP : ∀ z ∈ P c s, F c 1 ((s.erase z).erase (z.1, c)) =
      G c 1 ((s.erase z).erase (z.1, c)) := fun z hz => by
    have hz' := mem_P.1 hz
    exact thmA_gen c _ 1 ((hs.erase_top hz'.1).erase_top hz'.2.2) (Or.inr le_rfl)
  have hT : ∀ z ∈ tops Le s, F c (1 + 1) (s.erase z) + C c (s.erase z) =
      G c (1 + 1) (s.erase z) := fun z hz =>
    ih _ (erase_ssubset (tops_subset _ hz)) (hs.erase_top hz)
  rw [sum_congr rfl hP, ← sum_congr rfl hT, sum_add_distrib]
  ring

/-! ### Mixed moments (Lemma B) -/

theorem hx_iff {c : ℕ} {z w : Cell} : hx c z w ↔ z.2 = c + 1 ∧ w.1 = z.1 ∧ w.2 = c := by
  unfold hx
  rw [Prod.ext_iff]

theorem hd_hx_ne {c : ℕ} {z : Cell} (h : z.2 ≠ c + 1) (l : List Cell) : hd (hx c) z l = 0 := by
  cases l with
  | nil => rfl
  | cons w l =>
    simp only [hd]
    rw [if_neg]
    exact fun h' => h h'.1

theorem hd_mul_hd_zero {c c' : ℕ} (h : c ≠ c') (z : Cell) (l : List Cell) :
    hd (hx c) z l * hd (hx c') z l = 0 := by
  by_cases h1 : z.2 = c + 1
  · rw [hd_hx_ne (c := c') (by omega), mul_zero]
  · rw [hd_hx_ne h1, zero_mul]

theorem sum_lin_cons0 {s : Finset Cell} (g : List Cell → ℕ) (hg : g [] = 0) :
    ∑ l ∈ lin Le s, g l = ∑ z ∈ tops Le s, ∑ l ∈ lin Le (s.erase z), g (z :: l) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [lin_empty, tops_empty, hg]
  · exact sum_lin_cons hne g

/-- Ordered pairs of successive maximal cells. -/
def Pr2 (s : Finset Cell) : Finset (Cell × Cell) :=
  (s ×ˢ s).filter (fun p => p.1 ∈ tops Le s ∧ p.2 ∈ tops Le (s.erase p.1))

theorem mem_Pr2 {s : Finset Cell} {p : Cell × Cell} :
    p ∈ Pr2 s ↔ p.1 ∈ tops Le s ∧ p.2 ∈ tops Le (s.erase p.1) := by
  unfold Pr2
  rw [mem_filter, mem_product]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨tops_subset s h.1, (erase_subset _ _) (tops_subset _ h.2)⟩, h⟩

theorem sum_Pr2 (s : Finset Cell) (g : Cell → Cell → ℕ) :
    ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z), g z w = ∑ p ∈ Pr2 s, g p.1 p.2 :=
  (sum_finset_product' (Pr2 s) _ _ (fun _ => mem_Pr2)).symm

/-- Triples of successive maximal cells, as a pair and a third cell. -/
def Tr3 (s : Finset Cell) : Finset ((Cell × Cell) × Cell) :=
  (Pr2 s ×ˢ s).filter (fun q => q.2 ∈ tops Le ((s.erase q.1.1).erase q.1.2))

theorem mem_Tr3 {s : Finset Cell} {q : (Cell × Cell) × Cell} :
    q ∈ Tr3 s ↔ q.1 ∈ Pr2 s ∧ q.2 ∈ tops Le ((s.erase q.1.1).erase q.1.2) := by
  unfold Tr3
  rw [mem_filter, mem_product]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    refine ⟨⟨h.1, ?_⟩, h.2⟩
    exact (erase_subset _ _) ((erase_subset _ _) (tops_subset _ h.2))

theorem sum_Tr3 (s : Finset Cell) (g : Cell → Cell → Cell → ℕ) :
    ∑ p ∈ Pr2 s, ∑ y ∈ tops Le ((s.erase p.1).erase p.2), g p.1 p.2 y =
      ∑ q ∈ Tr3 s, g q.1.1 q.1.2 q.2 :=
  (sum_finset_product' (Tr3 s) (Pr2 s) (fun p => tops Le ((s.erase p.1).erase p.2))
    (fun _ => mem_Tr3) (f := fun p y => g p.1 p.2 y)).symm

theorem swap_mem {s : Finset Cell} {z w : Cell} (hz : z ∈ tops Le s)
    (hw : w ∈ tops Le (s.erase z)) (hc : ¬ Le w z) :
    w ∈ tops Le s ∧ z ∈ tops Le (s.erase w) := by
  have h1t := mem_tops.1 hz
  have h2t := mem_tops.1 hw
  have h2in : w ∈ s := (mem_erase.1 h2t.1).2
  have hne : w ≠ z := (mem_erase.1 h2t.1).1
  refine ⟨mem_tops.2 ⟨h2in, fun b hb hbne => ?_⟩, mem_tops.2 ⟨mem_erase.2 ⟨Ne.symm hne,
    tops_subset s hz⟩, fun b hb hbne => h1t.2 b (mem_erase.1 hb).2 hbne⟩⟩
  by_cases hb1 : b = z
  · rw [hb1]; exact hc
  · exact h2t.2 b (mem_erase.2 ⟨hb1, hb⟩) hbne

/-- Swapping the two largest cells: the weights of non-comparable pairs only matter in sum. -/
theorem pair_swap_eq {s : Finset Cell} (u v : Cell → Cell → ℕ) (Φ : Finset Cell → ℕ)
    (h1 : ∀ z ∈ tops Le s, ∀ w ∈ tops Le (s.erase z), Le w z → u z w = v z w)
    (h2 : ∀ z ∈ tops Le s, ∀ w ∈ tops Le (s.erase z), ¬ Le w z →
      u z w + u w z = v z w + v w z) :
    ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z), u z w * Φ ((s.erase z).erase w) =
    ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z), v z w * Φ ((s.erase z).erase w) := by
  rw [sum_Pr2 s (fun z w => u z w * Φ ((s.erase z).erase w)),
    sum_Pr2 s (fun z w => v z w * Φ ((s.erase z).erase w))]
  rw [← sum_filter_add_sum_filter_not (Pr2 s) (fun p => Le p.2 p.1),
    ← sum_filter_add_sum_filter_not (Pr2 s) (fun p => Le p.2 p.1)
      (fun p => v p.1 p.2 * Φ ((s.erase p.1).erase p.2))]
  have hA : ∑ p ∈ (Pr2 s).filter (fun p => Le p.2 p.1), u p.1 p.2 * Φ ((s.erase p.1).erase p.2) =
      ∑ p ∈ (Pr2 s).filter (fun p => Le p.2 p.1), v p.1 p.2 * Φ ((s.erase p.1).erase p.2) := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp, hle⟩ := mem_filter.1 hp
    have := mem_Pr2.1 hp
    rw [h1 p.1 this.1 p.2 this.2 hle]
  have hsw : ∀ g : Cell → Cell → ℕ,
      ∑ p ∈ (Pr2 s).filter (fun p => ¬ Le p.2 p.1), g p.2 p.1 =
      ∑ p ∈ (Pr2 s).filter (fun p => ¬ Le p.2 p.1), g p.1 p.2 := by
    intro g
    refine sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp, hc⟩ := mem_filter.1 hp
      have := mem_Pr2.1 hp
      obtain ⟨a, b⟩ := swap_mem this.1 this.2 hc
      refine mem_filter.2 ⟨mem_Pr2.2 ⟨a, b⟩, fun h => ?_⟩
      exact (mem_tops.1 this.1).2 p.2 (mem_erase.1 (mem_tops.1 this.2).1).2
        (mem_erase.1 (mem_tops.1 this.2).1).1 h
    · intro p hp
      obtain ⟨hp, hc⟩ := mem_filter.1 hp
      have := mem_Pr2.1 hp
      obtain ⟨a, b⟩ := swap_mem this.1 this.2 hc
      refine mem_filter.2 ⟨mem_Pr2.2 ⟨a, b⟩, fun h => ?_⟩
      exact (mem_tops.1 this.1).2 p.2 (mem_erase.1 (mem_tops.1 this.2).1).2
        (mem_erase.1 (mem_tops.1 this.2).1).1 h
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  have hB : ∑ p ∈ (Pr2 s).filter (fun p => ¬ Le p.2 p.1),
        u p.1 p.2 * Φ ((s.erase p.1).erase p.2) =
      ∑ p ∈ (Pr2 s).filter (fun p => ¬ Le p.2 p.1),
        v p.1 p.2 * Φ ((s.erase p.1).erase p.2) := by
    have e1 := hsw (fun z w => u z w * Φ ((s.erase z).erase w))
    have e2 := hsw (fun z w => v z w * Φ ((s.erase z).erase w))
    simp only [erase_right_comm (s := s)] at e1 e2
    have e3 : ∑ p ∈ (Pr2 s).filter (fun p => ¬ Le p.2 p.1),
        ((u p.1 p.2 + u p.2 p.1) * Φ ((s.erase p.1).erase p.2)) =
        ∑ p ∈ (Pr2 s).filter (fun p => ¬ Le p.2 p.1),
        ((v p.1 p.2 + v p.2 p.1) * Φ ((s.erase p.1).erase p.2)) := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hp, hc⟩ := mem_filter.1 hp
      have := mem_Pr2.1 hp
      rw [h2 p.1 this.1 p.2 this.2 hc]
    simp only [add_mul, sum_add_distrib] at e3
    omega
  rw [hA, hB]

/-- For `(z, w)` successive maxima with `w ≤ z`, the two cells are adjacent in a row or a column. -/
theorem pr2_cover {sh : Bool} {s : Finset Cell} (hs : IsSh sh s) {z w : Cell}
    (hz : z ∈ tops Le s) (hw : w ∈ tops Le (s.erase z)) (hle : Le w z) :
    (z.1 = w.1 ∧ z.2 = w.2 + 1) ∨ z.2 = w.2 := by
  have hws : w ∈ s := (mem_erase.1 (mem_tops.1 hw).1).2
  by_cases h : w.2 < z.2
  · left
    have hx : (w.1, w.2 + 1) ∈ s := hs.2 z (tops_subset s hz) _
      (fun h' => by have := hs.1 w hws h'; show w.1 ≤ w.2 + 1; omega) ⟨hle.1, h⟩
    by_cases hxz : (w.1, w.2 + 1) = z
    · rw [← hxz]; exact ⟨rfl, rfl⟩
    · exfalso
      refine (mem_tops.1 hw).2 _ (mem_erase.2 ⟨hxz, hx⟩) (fun h' => ?_) ⟨le_rfl, Nat.le_succ _⟩
      have : w.2 + 1 = w.2 := (Prod.ext_iff.1 h').2
      omega
  · right
    have := hle.2
    omega

/-- `∑_T X_c(T) X_{c'}(T)` for `c < c'`. -/
noncomputable def Mx (c c' : ℕ) (s : Finset Cell) : ℕ := ∑ l ∈ lin Le s, X c l * X c' l

/-- `∑_{T : N in a column ≥ c'+1} X_c(T)`. -/
noncomputable def Wx (c c' : ℕ) (s : Finset Cell) : ℕ :=
  ∑ z ∈ tops Le s, (if c' + 1 ≤ z.2 then 1 else 0) * ∑ l ∈ lin Le (s.erase z), X c l

noncomputable def Fc (c : ℕ) (t : Finset Cell) : ℕ := ∑ l ∈ lin Le t, X c l

noncomputable def Hc (c : ℕ) (w : Cell) (t : Finset Cell) : ℕ := ∑ l ∈ lin Le t, hd (hx c) w l

theorem sum_X_cons (c : ℕ) (w : Cell) (t : Finset Cell) :
    ∑ l ∈ lin Le t, X c (w :: l) = Hc c w t + Fc c t := by
  simp only [X_cons, sum_add_distrib, Hc, Fc]

theorem Mx_rec (c c' : ℕ) (hlt : c < c') (s : Finset Cell) :
    Mx c c' s = ∑ z ∈ tops Le s, (Mx c c' (s.erase z) +
      ∑ w ∈ tops Le (s.erase z),
        ((if hx c' z w then 1 else 0) * (Hc c w ((s.erase z).erase w) + Fc c ((s.erase z).erase w)) +
         (if hx c z w then 1 else 0) * Fc c' ((s.erase z).erase w))) := by
  unfold Mx
  rw [sum_lin_cons0 _ (by simp [X, cnt])]
  refine sum_congr rfl fun z _ => ?_
  have hexp : ∀ l : List Cell, X c (z :: l) * X c' (z :: l) =
      X c l * X c' l + hd (hx c') z l * X c l + hd (hx c) z l * X c' l := by
    intro l
    rw [X_cons, X_cons]
    have h0 := hd_mul_hd_zero (show c ≠ c' by omega) z l
    have : (hd (hx c) z l + X c l) * (hd (hx c') z l + X c' l) =
        X c l * X c' l + hd (hx c') z l * X c l + hd (hx c) z l * X c' l +
          hd (hx c) z l * hd (hx c') z l := by ring
    rw [this, h0, add_zero]
  simp only [hexp, sum_add_distrib]
  have m1 := sum_lin_hd_mul (r := Le) (M := ℕ) (hx c') z (s.erase z) (X c)
  have m2 := sum_lin_hd_mul (r := Le) (M := ℕ) (hx c) z (s.erase z) (X c')
  simp only [Nat.cast_id] at m1 m2
  have hw : ∀ w ∈ tops Le (s.erase z),
      (if hx c' z w then 1 else 0) * ∑ l ∈ lin Le ((s.erase z).erase w), X c (w :: l) +
        (if hx c z w then 1 else 0) * ∑ l ∈ lin Le ((s.erase z).erase w), X c' (w :: l) =
      (if hx c' z w then 1 else 0) * (Hc c w ((s.erase z).erase w) + Fc c ((s.erase z).erase w)) +
        (if hx c z w then 1 else 0) * Fc c' ((s.erase z).erase w) := by
    intro w _
    rw [sum_X_cons, sum_X_cons]
    by_cases hw : hx c z w
    · have h0 : Hc c' w ((s.erase z).erase w) = 0 := by
        unfold Hc
        exact sum_eq_zero fun l _ => hd_hx_ne (by have := (hx_iff.1 hw).2.2; omega) l
      rw [h0, zero_add]
    · rw [if_neg hw, zero_mul, zero_mul]
  rw [m1, m2, add_assoc, ← sum_add_distrib, sum_congr rfl hw, sum_add_distrib]

theorem Wx_eq (c c' : ℕ) (s : Finset Cell) :
    Wx c c' s = ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z),
      (if c' + 1 ≤ z.2 then 1 else 0) *
        (Hc c w ((s.erase z).erase w) + Fc c ((s.erase z).erase w)) := by
  unfold Wx
  refine sum_congr rfl fun z _ => ?_
  rw [sum_lin_cons0 (s := s.erase z) (X c) (by simp [X, cnt]), mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_X_cons]

theorem erase3_comm (s : Finset Cell) (z w y : Cell) :
    ((s.erase z).erase w).erase y = ((s.erase y).erase z).erase w := by
  ext x
  simp only [mem_erase]
  tauto

theorem coefI {sh : Bool} {s : Finset Cell} (hs : IsSh sh s) (c' : ℕ) (Φ : Finset Cell → ℕ) :
    ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z),
      ((if c' + 1 ≤ w.2 then 1 else 0) + (if hx c' z w then 1 else 0)) *
        Φ ((s.erase z).erase w) =
    ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z),
      (if c' + 1 ≤ z.2 then 1 else 0) * Φ ((s.erase z).erase w) := by
  refine pair_swap_eq (fun z w => (if c' + 1 ≤ w.2 then 1 else 0) + (if hx c' z w then 1 else 0))
    (fun z w => if c' + 1 ≤ z.2 then 1 else 0) Φ ?_ ?_
  · intro z hz w hw hle
    have hc := pr2_cover hs hz hw hle
    simp only [hx_iff]
    split_ifs <;> omega
  · intro z hz w hw hn
    have hxz : ¬ hx c' z w := fun h => hn (by
      have := hx_iff.1 h
      exact ⟨by omega, by omega⟩)
    have hxw : ¬ hx c' w z := fun h => by
      have := hx_iff.1 h
      exact (mem_tops.1 hz).2 w (mem_erase.1 (mem_tops.1 hw).1).2
        (mem_erase.1 (mem_tops.1 hw).1).1 ⟨by omega, by omega⟩
    simp only [if_neg hxz, if_neg hxw]
    ring

theorem triple_eq {sh : Bool} {s : Finset Cell} (hs : IsSh sh s) {c c' : ℕ} (hlt : c < c') :
    ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z),
      (if hx c z w then 1 else 0) * Fc c' ((s.erase z).erase w) =
    ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z),
      (if (c' + 1 ≤ z.2 ∧ ¬ hx c' z w) then 1 else 0) * Hc c w ((s.erase z).erase w) := by
  rw [sum_Pr2 s (fun z w => (if hx c z w then 1 else 0) * Fc c' ((s.erase z).erase w)),
    sum_Pr2 s (fun z w => (if (c' + 1 ≤ z.2 ∧ ¬ hx c' z w) then 1 else 0) *
      Hc c w ((s.erase z).erase w))]
  have e1 : ∀ p ∈ Pr2 s, (if hx c p.1 p.2 then 1 else 0) * Fc c' ((s.erase p.1).erase p.2) =
      ∑ y ∈ tops Le ((s.erase p.1).erase p.2),
        (if (hx c p.1 p.2 ∧ c' + 1 ≤ y.2) then 1 else 0) *
          f Le (((s.erase p.1).erase p.2).erase y) := by
    intro p hp
    have hp' := mem_Pr2.1 hp
    have := thmA1 ((hs.erase_top hp'.1).erase_top hp'.2) c'
    unfold Fc
    rw [this, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h1 : hx c p.1 p.2 <;> by_cases h2 : c' + 1 ≤ y.2 <;> simp [h1, h2]
  have e2 : ∀ p ∈ Pr2 s, (if (c' + 1 ≤ p.1.2 ∧ ¬ hx c' p.1 p.2) then 1 else 0) *
        Hc c p.2 ((s.erase p.1).erase p.2) =
      ∑ y ∈ tops Le ((s.erase p.1).erase p.2),
        (if (c' + 1 ≤ p.1.2 ∧ ¬ hx c' p.1 p.2 ∧ hx c p.2 y) then 1 else 0) *
          f Le (((s.erase p.1).erase p.2).erase y) := by
    intro p _
    unfold Hc
    rw [sum_lin_hd, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h1 : c' + 1 ≤ p.1.2 <;> by_cases h2 : hx c' p.1 p.2 <;>
      by_cases h3 : hx c p.2 y <;> simp [h1, h2, h3]
  rw [sum_congr rfl e1, sum_congr rfl e2,
    sum_Tr3 s (fun z w y => (if (hx c z w ∧ c' + 1 ≤ y.2) then 1 else 0) *
      f Le (((s.erase z).erase w).erase y)),
    sum_Tr3 s (fun z w y => (if (c' + 1 ≤ z.2 ∧ ¬ hx c' z w ∧ hx c w y) then 1 else 0) *
      f Le (((s.erase z).erase w).erase y))]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun q => ((q.2, q.1.1), q.1.2)) (fun q => ((q.1.2, q.2), q.1.1))
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq, hP⟩ := mem_filter.1 hq
    obtain ⟨hpq, hy⟩ := mem_Tr3.1 hq
    obtain ⟨hz, hw⟩ := mem_Pr2.1 hpq
    obtain ⟨hhx, hy2⟩ := hP
    obtain ⟨hz2, hw1, hw2⟩ := hx_iff.1 hhx
    obtain ⟨hyw, hy'⟩ := mem_erase.1 (tops_subset _ hy)
    obtain ⟨hyz, hys⟩ := mem_erase.1 hy'
    have hwz := mem_erase.1 (tops_subset _ hw)
    have hyt : q.2 ∈ tops Le s := mem_tops.2 ⟨hys, fun b hb hne => by
      by_cases hbz : b = q.1.1
      · rw [hbz]; intro h; have := h.2; omega
      · by_cases hbw : b = q.1.2
        · rw [hbw]; intro h; have := h.2; omega
        · exact (mem_tops.1 hy).2 b (mem_erase.2 ⟨hbw, mem_erase.2 ⟨hbz, hb⟩⟩) hne⟩
    have hzt : q.1.1 ∈ tops Le (s.erase q.2) := mem_tops.2 ⟨mem_erase.2 ⟨Ne.symm hyz, tops_subset _ hz⟩,
      fun b hb hne => (mem_tops.1 hz).2 b (mem_erase.1 hb).2 hne⟩
    have hwt : q.1.2 ∈ tops Le ((s.erase q.2).erase q.1.1) :=
      mem_tops.2 ⟨mem_erase.2 ⟨hwz.1, mem_erase.2 ⟨Ne.symm hyw, hwz.2⟩⟩, fun b hb hne =>
        (mem_tops.1 hw).2 b (mem_erase.2 ⟨(mem_erase.1 hb).1, (mem_erase.1 (mem_erase.1 hb).2).2⟩) hne⟩
    refine mem_filter.2 ⟨mem_Tr3.2 ⟨mem_Pr2.2 ⟨hyt, hzt⟩, hwt⟩, hy2, ?_, hhx⟩
    intro h
    have h' : hx c' q.2 q.1.1 := h
    obtain ⟨h1, h2, h3⟩ := hx_iff.1 h'
    exact (mem_tops.1 hz).2 q.2 hys hyz ⟨by omega, by omega⟩
  · intro q hq
    obtain ⟨hq, hP⟩ := mem_filter.1 hq
    obtain ⟨hpq, hd⟩ := mem_Tr3.1 hq
    obtain ⟨ha, hb⟩ := mem_Pr2.1 hpq
    obtain ⟨h1, h2, h3⟩ := hP
    obtain ⟨hb2, hd1, hd2⟩ := hx_iff.1 h3
    have hbs := mem_erase.1 (tops_subset _ hb)
    have hds1 := mem_erase.1 (tops_subset _ hd)
    have hds2 := mem_erase.1 hds1.2
    have has : q.1.1 ∈ s := tops_subset _ ha
    have key : q.1.1.1 < q.1.2.1 := by
      by_contra hcon
      have hle : q.1.2.1 ≤ q.1.1.1 := by omega
      rcases Nat.eq_or_lt_of_le hle with heq | hlt'
      · by_cases hcase : q.1.1.2 = c + 2
        · exact h2 (hx_iff.2 ⟨by omega, by omega, by omega⟩)
        · have hx' : (q.1.1.1, q.1.1.2 - 1) ∈ s := hs.2 _ has _
            (fun h' => by have := hs.1 _ hbs.2 h'; show _ ≤ _; omega)
            ⟨le_rfl, Nat.sub_le _ _⟩
          have hne1 : (q.1.1.1, q.1.1.2 - 1) ≠ q.1.1 := fun h' => by
            have := (Prod.ext_iff.1 h').2
            simp only at this
            omega
          have hne2 : (q.1.1.1, q.1.1.2 - 1) ≠ q.1.2 := fun h' => by
            have := (Prod.ext_iff.1 h').2
            simp only at this
            omega
          exact (mem_tops.1 hb).2 _ (mem_erase.2 ⟨hne1, hx'⟩) hne2 ⟨by simp only; omega, by simp only; omega⟩
      · have hx' : (q.1.2.1, q.1.1.2) ∈ s := hs.2 _ has _
          (fun h' => by have := hs.1 _ hbs.2 h'; show _ ≤ _; omega)
          ⟨hle, le_rfl⟩
        have hne1 : (q.1.2.1, q.1.1.2) ≠ q.1.1 := fun h' => by
          have := (Prod.ext_iff.1 h').1
          simp only at this
          omega
        have hne2 : (q.1.2.1, q.1.1.2) ≠ q.1.2 := fun h' => by
          have := (Prod.ext_iff.1 h').2
          simp only at this
          omega
        exact (mem_tops.1 hb).2 _ (mem_erase.2 ⟨hne1, hx'⟩) hne2 ⟨le_rfl, by simp only; omega⟩
    have hbt : q.1.2 ∈ tops Le s := mem_tops.2 ⟨hbs.2, fun x hx hne => by
      by_cases hxa : x = q.1.1
      · rw [hxa]; intro h; have := h.1; omega
      · exact (mem_tops.1 hb).2 x (mem_erase.2 ⟨hxa, hx⟩) hne⟩
    have hdt : q.2 ∈ tops Le (s.erase q.1.2) :=
      mem_tops.2 ⟨mem_erase.2 ⟨hds1.1, hds2.2⟩, fun x hx hne => by
        by_cases hxa : x = q.1.1
        · rw [hxa]; intro h; have := h.1; omega
        · exact (mem_tops.1 hd).2 x (mem_erase.2 ⟨(mem_erase.1 hx).1, mem_erase.2
            ⟨hxa, (mem_erase.1 hx).2⟩⟩) hne⟩
    have hat : q.1.1 ∈ tops Le ((s.erase q.1.2).erase q.2) :=
      mem_tops.2 ⟨mem_erase.2 ⟨Ne.symm hds2.1, mem_erase.2 ⟨Ne.symm hbs.1, has⟩⟩,
        fun x hx hne => (mem_tops.1 ha).2 x (mem_erase.1 (mem_erase.1 hx).2).2 hne⟩
    exact mem_filter.2 ⟨mem_Tr3.2 ⟨mem_Pr2.2 ⟨hbt, hdt⟩, hat⟩, h3, h1⟩
  · intro q _
    rfl
  · intro q _
    rfl
  · intro q _
    simp only
    congr 1
    exact erase3_comm s _ _ _

theorem lemB {sh : Bool} {c c' : ℕ} (hlt : c < c') :
    ∀ s : Finset Cell, IsSh sh s → Mx c c' s = Wx c c' s := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hs
  rw [Mx_rec c c' hlt s, Wx_eq]
  have hih : ∀ z ∈ tops Le s, Mx c c' (s.erase z) = Wx c c' (s.erase z) := fun z hz =>
    ih _ (erase_ssubset (tops_subset _ hz)) (hs.erase_top hz)
  rw [sum_add_distrib, sum_congr rfl hih]
  have hW : ∑ z ∈ tops Le s, Wx c c' (s.erase z) = ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z),
      (if c' + 1 ≤ w.2 then 1 else 0) * Fc c ((s.erase z).erase w) := rfl
  rw [hW]
  have hI := coefI hs c' (Fc c)
  have hII := triple_eq hs hlt
  simp only [add_mul, sum_add_distrib] at hI
  have hsplit : ∀ (z w : Cell) (t : ℕ), (if c' + 1 ≤ z.2 then 1 else 0) * t =
      (if hx c' z w then 1 else 0) * t + (if (c' + 1 ≤ z.2 ∧ ¬ hx c' z w) then 1 else 0) * t := by
    intro z w t
    by_cases h1 : c' + 1 ≤ z.2
    · by_cases h2 : hx c' z w
      · simp [h1, h2]
      · simp [h1, h2]
    · have h2 : ¬ hx c' z w := fun h => h1 (by have := hx_iff.1 h; omega)
      simp [h1, h2]
  have hsp : ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z),
        (if c' + 1 ≤ z.2 then 1 else 0) * Hc c w ((s.erase z).erase w) =
      ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z),
        (if hx c' z w then 1 else 0) * Hc c w ((s.erase z).erase w) +
      ∑ z ∈ tops Le s, ∑ w ∈ tops Le (s.erase z),
        (if (c' + 1 ≤ z.2 ∧ ¬ hx c' z w) then 1 else 0) * Hc c w ((s.erase z).erase w) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w _ => hsplit z w _
  simp only [mul_add, sum_add_distrib]
  omega

/-! ### Adjacency statistics and symmetries -/

/-- `z` lies directly east of `w`. -/
def hh (z w : Cell) : Prop := z.1 = w.1 ∧ z.2 = w.2 + 1

/-- `z` lies directly south of `w`. -/
def vv (z w : Cell) : Prop := z.2 = w.2 ∧ z.1 = w.1 + 1

instance : DecidableRel hh := fun z w =>
  inferInstanceAs (Decidable (z.1 = w.1 ∧ z.2 = w.2 + 1))

instance : DecidableRel vv := fun z w =>
  inferInstanceAs (Decidable (z.2 = w.2 ∧ z.1 = w.1 + 1))

/-- Number of horizontal adjacencies `T(east u) = T(u) + 1` of a filling listed by decreasing
entry. -/
def Hn (l : List Cell) : ℕ := cnt hh l

/-- Number of vertical adjacencies `T(south u) = T(u) + 1`. -/
def Vn (l : List Cell) : ℕ := cnt vv l

theorem hd_hh_eq (K : ℕ) (z : Cell) (hz : z.2 ≤ K) (l : List Cell) :
    hd hh z l = ∑ c ∈ range K, hd (hx c) z l := by
  cases l with
  | nil => simp [hd]
  | cons w l =>
    simp only [hd]
    by_cases h : hh z w
    · rw [if_pos h, sum_eq_single w.2]
      · rw [if_pos (hx_iff.2 ⟨h.2, h.1.symm, rfl⟩)]
      · intro b _ hb
        rw [if_neg]
        intro h'
        exact hb (hx_iff.1 h').2.2.symm
      · intro hn
        exfalso
        exact hn (mem_range.2 (by have := h.2; omega))
    · rw [if_neg h]
      refine (sum_eq_zero fun c _ => if_neg fun hc => h ?_).symm
      obtain ⟨h1, h2, h3⟩ := hx_iff.1 hc
      exact ⟨h2.symm, by omega⟩

theorem Hn_eq_sum (K : ℕ) : ∀ l : List Cell, (∀ x ∈ l, x.2 ≤ K) →
    Hn l = ∑ c ∈ range K, X c l
  | [], _ => by simp [Hn, X, cnt]
  | z :: l, h => by
    have ih := Hn_eq_sum K l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    show hd hh z l + Hn l = _
    rw [hd_hh_eq K z (h z (List.mem_cons_self ..)) l, ih]
    simp only [X_cons, sum_add_distrib]

theorem cnt_rev_append (p : Cell → Cell → Prop) [DecidableRel p]
    [DecidableRel (fun a b => p b a)] :
    ∀ (l m : List Cell), cnt p (l.reverse ++ m) = cnt (fun a b => p b a) l + cnt p m +
      (match l, m with
       | x :: _, b :: _ => if p x b then 1 else 0
       | _, _ => 0)
  | [], m => by simp [cnt]
  | a :: l, m => by
    have ih := cnt_rev_append p l (a :: m)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih]
    cases l with
    | nil =>
      cases m with
      | nil => simp [cnt, hd]
      | cons b m =>
        simp [cnt, hd]
        omega
    | cons x l => cases m <;> simp [cnt, hd] <;> omega

theorem cnt_reverse (p : Cell → Cell → Prop) [DecidableRel p]
    [DecidableRel (fun a b => p b a)] (l : List Cell) :
    cnt p l.reverse = cnt (fun a b => p b a) l := by
  have := cnt_rev_append p l []
  simpa [cnt] using this

/-- Anti-transposition `(i, j) ↦ (K - j, K - i)`. -/
def tau (K : ℕ) (x : Cell) : Cell := (K - x.2, K - x.1)

theorem Hn_rev_map (K : ℕ) (l : List Cell) (hl : ∀ x ∈ l, x.1 ≤ K ∧ x.2 ≤ K) :
    Hn ((l.map (tau K)).reverse) = Vn l := by
  unfold Hn Vn
  rw [cnt_reverse hh]
  induction l with
  | nil => simp [cnt]
  | cons z l ih =>
    have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hz := hl z (List.mem_cons_self ..)
    simp only [List.map_cons, cnt]
    rw [ih']
    congr 1
    cases l with
    | nil => simp [hd]
    | cons w l =>
      have hw := hl w (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.map_cons, hd, tau, hh, vv]
      have hiff : ((K - w.2 = K - z.2 ∧ K - w.1 = K - z.1 + 1) ↔
          (z.2 = w.2 ∧ z.1 = w.1 + 1)) := by omega
      exact if_congr hiff rfl rfl

theorem rev_map_mem_lin {σ : Cell → Cell} {s : Finset Cell}
    (hS : ∀ x ∈ s, σ x ∈ s) (hinj : ∀ x ∈ s, σ (σ x) = x)
    (hle : ∀ a ∈ s, ∀ b ∈ s, Le (σ a) (σ b) ↔ Le b a) {l : List Cell} (h : l ∈ lin Le s) :
    (l.map σ).reverse ∈ lin Le s := by
  have hm := (mem_lin.1 h).2
  rw [mem_lin]
  refine ⟨?_, fun x => ?_⟩
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine (mem_lin.1 h).1.imp_of_mem fun {a b} ha hb hab => ?_
    have has := (hm a).1 ha
    have hbs := (hm b).1 hb
    have hab' : a ≠ b ∧ ¬ Le a b := hab
    show σ b ≠ σ a ∧ ¬ Le (σ b) (σ a)
    refine ⟨fun e => hab'.1 ?_, fun hl => hab'.2 ((hle b hbs a has).1 hl)⟩
    have := congrArg σ e
    rw [hinj b hbs, hinj a has] at this
    exact this.symm
  · rw [List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact hS a ((hm a).1 ha)
    · intro hx
      exact ⟨σ x, (hm _).2 (hS x hx), hinj x hx⟩

theorem rev_map_invol {σ : Cell → Cell} {s : Finset Cell} (hinj : ∀ x ∈ s, σ (σ x) = x)
    {l : List Cell} (hl : ∀ x ∈ l, x ∈ s) : ((l.map σ).reverse.map σ).reverse = l := by
  calc ((l.map σ).reverse.map σ).reverse = l.map (σ ∘ σ) := by
        rw [List.map_reverse, List.reverse_reverse, List.map_map]
    _ = l.map id := List.map_congr_left fun a ha => hinj a (hl a ha)
    _ = l := List.map_id l

theorem lin_rev_sum {σ : Cell → Cell} {s : Finset Cell}
    (hS : ∀ x ∈ s, σ x ∈ s) (hinj : ∀ x ∈ s, σ (σ x) = x)
    (hle : ∀ a ∈ s, ∀ b ∈ s, Le (σ a) (σ b) ↔ Le b a) (g : List Cell → ℕ) :
    ∑ l ∈ lin Le s, g ((l.map σ).reverse) = ∑ l ∈ lin Le s, g l := by
  refine sum_nbij' (fun l => (l.map σ).reverse) (fun l => (l.map σ).reverse)
    (fun l hl => rev_map_mem_lin hS hinj hle hl) (fun l hl => rev_map_mem_lin hS hinj hle hl)
    ?_ ?_ (fun _ _ => rfl)
  · intro l hl
    exact rev_map_invol hinj (fun x hx => ((mem_lin.1 hl).2 x).1 hx)
  · intro l hl
    exact rev_map_invol hinj (fun x hx => ((mem_lin.1 hl).2 x).1 hx)

/-- Transposition preserves the number of standard fillings. -/
theorem f_image_swap (t : Finset Cell) : f Le (t.image Prod.swap) = f Le t := by
  have key : ∀ {u : Finset Cell} {l : List Cell}, l ∈ lin Le u →
      l.map Prod.swap ∈ lin Le (u.image Prod.swap) := by
    intro u l h
    rw [mem_lin] at h ⊢
    refine ⟨?_, fun x => ?_⟩
    · rw [List.pairwise_map]
      refine h.1.imp fun {a b} hab => ?_
      have hab' : a ≠ b ∧ ¬ Le a b := hab
      show a.swap ≠ b.swap ∧ ¬ Le a.swap b.swap
      refine ⟨fun e => hab'.1 (Prod.swap_injective e), fun hl => hab'.2 ?_⟩
      obtain ⟨h1, h2⟩ := hl
      exact ⟨h2, h1⟩
    · simp only [List.mem_map, mem_image, h.2]
  have himg : (t.image Prod.swap).image Prod.swap = t := by
    rw [image_image, Prod.swap_swap_eq, image_id]
  rw [f_eq_sum_ones, f_eq_sum_ones]
  refine sum_nbij' (fun l => l.map Prod.swap) (fun l => l.map Prod.swap) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro l hl
    have := key hl
    rwa [himg] at this
  · intro l hl
    exact key hl
  · intro l _
    simp [List.map_map, Prod.swap_swap_eq]
  · intro l _
    simp [List.map_map, Prod.swap_swap_eq]

theorem sum_sq_decomp (K : ℕ) (ℓ : Finset (List Cell)) (a : ℕ → List Cell → ℕ) :
    ∑ l ∈ ℓ, (∑ c ∈ range K, a c l) ^ 2 =
      ∑ c ∈ range K, ∑ l ∈ ℓ, (a c l) ^ 2 +
        ∑ c ∈ range K, ∑ c' ∈ (range K).erase c, ∑ l ∈ ℓ, a c l * a c' l := by
  have e1 : ∀ l, (∑ c ∈ range K, a c l) ^ 2 = ∑ c ∈ range K, ∑ c' ∈ range K, a c l * a c' l := by
    intro l
    rw [sq, sum_mul_sum]
  simp only [e1]
  rw [sum_comm]
  have e2 : ∀ c ∈ range K, ∑ l ∈ ℓ, ∑ c' ∈ range K, a c l * a c' l =
      ∑ l ∈ ℓ, (a c l) ^ 2 + ∑ c' ∈ (range K).erase c, ∑ l ∈ ℓ, a c l * a c' l := by
    intro c hc
    have : ∀ l, ∑ c' ∈ range K, a c l * a c' l =
        (a c l) ^ 2 + ∑ c' ∈ (range K).erase c, a c l * a c' l := by
      intro l
      rw [← add_sum_erase _ _ hc, sq]
    simp only [this, sum_add_distrib]
    rw [sum_comm]
  rw [sum_congr rfl e2, sum_add_distrib]

theorem moments_of (K : ℕ) (s : Finset Cell) (N D : ℕ)
    (h1 : ∀ c ∈ range K, ∑ l ∈ lin Le s, X c l = N)
    (h2 : ∀ c ∈ range K, ∀ c' ∈ range K, c ≠ c' → ∑ l ∈ lin Le s, X c l * X c' l = N)
    (h3 : ∑ c ∈ range K, ∑ l ∈ lin Le s, (X c l) ^ 2 = D)
    (hH : ∀ l ∈ lin Le s, ∀ x ∈ l, x.2 ≤ K) :
    ∑ l ∈ lin Le s, Hn l = K * N ∧ ∑ l ∈ lin Le s, (Hn l) ^ 2 = D + K * (K - 1) * N := by
  have hHn : ∀ l ∈ lin Le s, Hn l = ∑ c ∈ range K, X c l := fun l hl => Hn_eq_sum K l (hH l hl)
  constructor
  · rw [sum_congr rfl hHn, sum_comm, sum_congr rfl h1, sum_const, card_range, smul_eq_mul]
  · rw [sum_congr rfl (fun l hl => by rw [hHn l hl]), sum_sq_decomp, h3]
    congr 1
    have : ∀ c ∈ range K, ∑ c' ∈ (range K).erase c, ∑ l ∈ lin Le s, X c l * X c' l = (K - 1) * N := by
      intro c hc
      rw [sum_congr rfl (fun c' hc' => h2 c hc c' (mem_of_mem_erase hc')
        (Ne.symm (ne_of_mem_erase hc'))), sum_const, card_erase_of_mem hc, card_range,
        smul_eq_mul]
    rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul, mul_assoc]

/-! ### Squares and shifted staircases -/

/-- Cells with coordinates at most `K`, restricted to the upper triangle when shifted. -/
def board (sh : Bool) (K : ℕ) : Finset Cell :=
  ((range (K + 1) ×ˢ range (K + 1)).filter (Rg sh))

private theorem mem_board {sh K} {x : Cell} :
    x ∈ board sh K ↔ x.1 ≤ K ∧ x.2 ≤ K ∧ Rg sh x := by
  simp [board, Nat.lt_succ_iff, and_assoc]

private theorem board_shape (sh : Bool) (K : ℕ) : IsSh sh (board sh K) :=
  ⟨fun _ hx => (mem_board.1 hx).2.2, fun _ hx _ hy hle =>
    mem_board.2 ⟨hle.1.trans (mem_board.1 hx).1, hle.2.trans (mem_board.1 hx).2.1, hy⟩⟩

private theorem board_nonempty (sh : Bool) (K : ℕ) : (board sh K).Nonempty :=
  ⟨(K, K), mem_board.2 ⟨le_rfl, le_rfl, fun _ => le_rfl⟩⟩

private theorem tops_board (sh : Bool) (K : ℕ) : tops Le (board sh K) = {(K, K)} := by
  have hk : (K, K) ∈ board sh K := mem_board.2 ⟨le_rfl, le_rfl, fun _ => le_rfl⟩
  ext x
  rw [mem_singleton, mem_tops]
  constructor
  · rintro ⟨hx, hm⟩
    by_contra hn
    exact hm _ hk (Ne.symm hn) ⟨(mem_board.1 hx).1, (mem_board.1 hx).2.1⟩
  · rintro rfl
    refine ⟨hk, fun y hy hn hle => hn (Prod.ext ?_ ?_)⟩
    · exact le_antisymm (mem_board.1 hy).1 hle.1
    · exact le_antisymm (mem_board.1 hy).2.1 hle.2

private theorem tops_board_erase (sh : Bool) {K : ℕ} (hK : 0 < K) :
    tops Le ((board sh K).erase (K, K)) =
      if sh then {(K - 1, K)} else {(K - 1, K), (K, K - 1)} := by
  have hn : (K - 1, K) ∈ (board sh K).erase (K, K) :=
    mem_erase.2 ⟨by intro e; have := congrArg Prod.fst e; change K - 1 = K at this; omega,
      mem_board.2 ⟨Nat.sub_le _ _, le_rfl, fun _ => Nat.sub_le _ _⟩⟩
  have hw : sh = false → (K, K - 1) ∈ (board sh K).erase (K, K) := by
    rintro rfl
    exact mem_erase.2 ⟨by intro e; have := congrArg Prod.snd e; change K - 1 = K at this; omega,
      mem_board.2 ⟨le_rfl, Nat.sub_le _ _, by simp [Rg]⟩⟩
  have bounds : ∀ x ∈ (board sh K).erase (K, K),
      x.1 ≤ K ∧ x.2 ≤ K ∧ (x.1 < K ∨ x.2 < K) := by
    intro x hx
    have hb := mem_board.1 (mem_of_mem_erase hx)
    refine ⟨hb.1, hb.2.1, ?_⟩
    by_contra h
    exact (ne_of_mem_erase hx) (Prod.ext (by omega) (by omega))
  have north : (K - 1, K) ∈ tops Le ((board sh K).erase (K, K)) := by
    refine mem_tops.2 ⟨hn, ?_⟩
    intro x hx hne hle
    obtain ⟨hr, hc, hlt⟩ := bounds x hx
    have h₁ : K - 1 ≤ x.1 := hle.1
    have h₂ : K ≤ x.2 := hle.2
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  have west : sh = false → (K, K - 1) ∈ tops Le ((board sh K).erase (K, K)) := by
    intro hsh
    refine mem_tops.2 ⟨hw hsh, ?_⟩
    intro x hx hne hle
    obtain ⟨hr, hc, hlt⟩ := bounds x hx
    have h₁ : K ≤ x.1 := hle.1
    have h₂ : K - 1 ≤ x.2 := hle.2
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  ext x
  constructor
  · intro hx
    have hx' := mem_tops.1 hx
    obtain ⟨hr, hc, hlt⟩ := bounds x hx'.1
    by_cases hr' : x.1 < K
    · have e : x = (K - 1, K) := by
        by_contra h
        exact hx'.2 _ hn (Ne.symm h) ⟨by dsimp; omega, hc⟩
      cases sh <;> simp [e]
    · have hsh : sh = false := by
        cases sh
        · rfl
        · have h := (mem_board.1 (mem_of_mem_erase hx'.1)).2.2 rfl
          omega
      have e : x = (K, K - 1) := by
        by_contra h
        exact hx'.2 _ (hw hsh) (Ne.symm h) ⟨hr, by dsimp; omega⟩
      simp [hsh, e]
  · cases sh <;> simp only [Bool.false_eq_true, if_false, eq_self, if_true, mem_insert, mem_singleton]
    · rintro (rfl | rfl)
      · exact north
      · exact west rfl
    · rintro rfl
      exact north

private theorem f_positive (s : Finset Cell) : 0 < f Le s := by
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [f_empty]
    obtain ⟨z, hz, hm⟩ := s.exists_max_image (fun x => x.1 + x.2) hs
    have ht : z ∈ tops Le s := by
      refine mem_tops.2 ⟨hz, ?_⟩
      intro x hx hn hle
      have := hm x hx
      have := hle.1
      have := hle.2
      exact hn (Prod.ext (by omega) (by omega))
    rw [f_cons hs]
    exact (ih _ (erase_ssubset hz)).trans_le
      (single_le_sum (f := fun x => f Le (s.erase x)) (fun _ _ => Nat.zero_le _) ht)

private theorem strip_board (sh : Bool) {K c : ℕ} (hc : c < K) :
    Adm c (board sh K) 2 = {{(K - 1, K), (K, K)}} := by
  let s := board sh K
  have hK : 0 < K := by omega
  have hb : (K, K) ∈ s := mem_board.2 ⟨le_rfl, le_rfl, fun _ => le_rfl⟩
  have ha : (K - 1, K) ∈ s := mem_board.2 ⟨Nat.sub_le _ _, le_rfl, fun _ => Nat.sub_le _ _⟩
  have hne : (K - 1, K) ≠ ((K, K) : Cell) := by
    intro e
    have := congrArg Prod.fst e
    change K - 1 = K at this
    omega
  have hcard : ({(K - 1, K), (K, K)} : Finset Cell).card = 2 := by simp [hne]
  ext D
  rw [mem_Adm, mem_singleton]
  constructor
  · rintro ⟨hsub, hup, had, hd⟩
    obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < D.card)
    have hz' := mem_board.1 (hsub hz)
    have hbD := hup z hz _ hb ⟨hz'.1, hz'.2.1⟩
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [card_erase_of_mem hbD, hd]; decide :
      0 < (D.erase (K, K)).card)
    have hxD := mem_of_mem_erase hx
    have hx' := mem_board.1 (hsub hxD)
    have hrow : x.1 ≠ K := fun e => (ne_of_mem_erase hx) (had.2 x hxD _ hbD e)
    have haD := hup x hxD _ ha ⟨by dsimp; omega, hx'.2.1⟩
    exact (eq_of_subset_of_card_le (insert_subset haD (singleton_subset_iff.2 hbD))
      (by rw [hd, hcard])).symm
  · rintro rfl
    refine ⟨insert_subset ha (singleton_subset_iff.2 hb), ?_, ⟨?_, ?_⟩, hcard⟩
    · simp only [Up, mem_insert, mem_singleton]
      intro x hx y hy hxy
      have hy' := mem_board.1 hy
      have hr := hxy.1
      have hc' := hxy.2
      rcases hx with rfl | rfl
      · change K - 1 ≤ y.1 at hr
        change K ≤ y.2 at hc'
        by_cases e : y.1 = K
        · exact Or.inr (Prod.ext e (le_antisymm hy'.2.1 hc'))
        · exact Or.inl (Prod.ext (by omega) (le_antisymm hy'.2.1 hc'))
      · exact Or.inr (Prod.ext (le_antisymm hy'.1 hr) (le_antisymm hy'.2.1 hc'))
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hc
    · intro x hx y hy he
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | (dsimp at he; omega)

private theorem f_swap_square_erase (K : ℕ) :
    f Le (((board false K).erase (K, K)).erase (K - 1, K)) =
      f Le (((board false K).erase (K, K)).erase (K, K - 1)) := by
  let t := ((board false K).erase (K, K)).erase (K - 1, K)
  have h : t.image Prod.swap = ((board false K).erase (K, K)).erase (K, K - 1) := by
    ext x
    have hx : x.swap ∈ t ↔ x ∈ t.image Prod.swap := by
      rw [mem_image]
      exact ⟨fun hx => ⟨_, hx, Prod.swap_swap _⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [← hx]
    rcases x with ⟨i, j⟩
    simp only [t, mem_erase, mem_board, Prod.swap, Rg, Bool.false_eq_true, false_implies,
      and_true, ne_eq, Prod.mk.injEq]
    tauto
  rw [← h, f_image_swap]

private theorem G_two_board (sh : Bool) {K c : ℕ} (hc : c < K) :
    (if sh then 1 else 2) * G c 2 (board sh K) = f Le (board sh K) := by
  have hne : (((board sh K).erase (K, K))).Nonempty :=
    ⟨(K - 1, K), mem_erase.2 ⟨by
      intro e
      have := congrArg Prod.fst e
      change K - 1 = K at this
      omega, mem_board.2 ⟨Nat.sub_le _ _, le_rfl, fun _ => Nat.sub_le _ _⟩⟩⟩
  have hd : board sh K \ ({(K - 1, K), (K, K)} : Finset Cell) =
      ((board sh K).erase (K, K)).erase (K - 1, K) := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
    tauto
  rw [G, strip_board sh hc, sum_singleton, hd, f_cons (board_nonempty sh K), tops_board,
    sum_singleton, f_cons hne, tops_board_erase sh (by omega)]
  cases sh
  · have hne' : (K - 1, K) ≠ ((K, K - 1) : Cell) := by
      intro e
      have := congrArg Prod.fst e
      change K - 1 = K at this
      omega
    simp [sum_insert, hne', ← f_swap_square_erase K, two_mul]
  · simp

private theorem board_first (sh : Bool) {K c : ℕ} (hc : c < K) :
    ∑ l ∈ lin Le (board sh K), X c l = f Le (board sh K) := by
  rw [thmA1 (board_shape sh K), f_cons (board_nonempty sh K), tops_board, sum_singleton,
    sum_singleton, if_pos (show c + 1 ≤ K by omega), one_mul]

private theorem board_mixed (sh : Bool) {K c d : ℕ} (hc : c < K) (hd : d < K)
    (hcd : c ≠ d) :
    ∑ l ∈ lin Le (board sh K), X c l * X d l = f Le (board sh K) := by
  suffices h : ∀ a b, a < b → b < K →
      Mx a b (board sh K) = f Le (board sh K) by
    rcases lt_or_gt_of_ne hcd with hlt | hlt
    · exact h c d hlt hd
    · simpa only [Mx, mul_comm] using h d c hlt hc
  intro a b hab hb
  let s := board sh K
  have hz : (K, K) ∈ tops Le s := by simp [s, tops_board]
  have hs : IsSh sh (s.erase (K, K)) := (board_shape sh K).erase_top hz
  rw [lemB hab _ (board_shape sh K), Wx, tops_board, sum_singleton,
    if_pos (show b + 1 ≤ K by omega), one_mul, thmA1 hs]
  change (∑ x ∈ tops Le (s.erase (K, K)),
    (if a + 1 ≤ x.2 then 1 else 0) * f Le ((s.erase (K, K)).erase x)) = f Le s
  rw [f_cons (board_nonempty sh K), tops_board, sum_singleton]
  have hne : (s.erase (K, K)).Nonempty := by
    obtain ⟨x, hx⟩ : (tops Le (s.erase (K, K))).Nonempty := by
      cases sh <;> simp [s, tops_board_erase _ (show 0 < K by omega)]
    exact ⟨x, tops_subset _ hx⟩
  rw [f_cons hne]
  refine sum_congr rfl fun x hx => ?_
  have hcol : a + 1 ≤ x.2 := by
    change x ∈ tops Le ((board sh K).erase (K, K)) at hx
    rw [tops_board_erase sh (by omega)] at hx
    cases sh
    · simp only [Bool.false_eq_true, if_false, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (by dsimp; omega)
      · exact (by dsimp; omega)
    · simp at hx
      subst x
      exact (by dsimp; omega)
  rw [if_pos hcol, one_mul]

private theorem board_bounds {sh K} {l : List Cell} (hl : l ∈ lin Le (board sh K)) :
    ∀ x ∈ l, x.1 ≤ K ∧ x.2 ≤ K := by
  intro x hx
  have hb := mem_board.1 (((mem_lin.1 hl).2 x).1 hx)
  exact ⟨hb.1, hb.2.1⟩

private theorem board_reverse_sum (sh : Bool) (K : ℕ) (g : List Cell → ℕ) :
    ∑ l ∈ lin Le (board sh K), g ((l.map (tau K)).reverse) =
      ∑ l ∈ lin Le (board sh K), g l := by
  apply lin_rev_sum
  · intro x hx
    obtain ⟨hr, hc, hsh⟩ := mem_board.1 hx
    exact mem_board.2 ⟨Nat.sub_le _ _, Nat.sub_le _ _, fun h => by
      have := hsh h
      change K - x.2 ≤ K - x.1
      omega⟩
  · intro x hx
    obtain ⟨hr, hc, _⟩ := mem_board.1 hx
    apply Prod.ext <;> simp only [tau] <;> omega
  · intro a ha b hb
    obtain ⟨ar, ac, _⟩ := mem_board.1 ha
    obtain ⟨br, bc, _⟩ := mem_board.1 hb
    simp only [Le, tau]
    omega

private def count3 (p : Cell → Cell → Cell → Prop) [∀ a b, DecidablePred (p a b)] :
    List Cell → ℕ
  | a :: b :: d :: l => (if p a b d then 1 else 0) + count3 p (b :: d :: l)
  | _ => 0

private theorem count3_eq_tri (c : ℕ) (l : List Cell) : count3 (qd c) l = tri c l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil => rfl
      | cons d l => exact congrArg ((if qd c a b d then 1 else 0) + ·) ih

private theorem count3_map (p : Cell → Cell → Cell → Prop) [∀ a b, DecidablePred (p a b)]
    (σ : Cell → Cell) (l : List Cell) :
    count3 p (l.map σ) = count3 (fun a b d => p (σ a) (σ b) (σ d)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases l with
      | nil => rfl
      | cons d l => exact congrArg ((if p (σ a) (σ b) (σ d) then 1 else 0) + ·) ih

private theorem count3_rev_append (p : Cell → Cell → Cell → Prop)
    [∀ a b, DecidablePred (p a b)] [∀ a b, DecidablePred (fun d => p d b a)] :
    ∀ (l m : List Cell), count3 p (l.reverse ++ m) =
      count3 (fun a b d => p d b a) l + count3 p m +
      (match l, m with
        | b :: a :: _, d :: _ => if p a b d then 1 else 0
        | _, _ => 0) +
      (match l, m with
        | a :: _, b :: d :: _ => if p a b d then 1 else 0
        | _, _ => 0)
  | [], m => by simp [count3]
  | a :: l, m => by
    have ih := count3_rev_append p l (a :: m)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih]
    rcases l with _ | ⟨b, _ | ⟨d, l⟩⟩ <;>
      rcases m with _ | ⟨x, _ | ⟨y, m⟩⟩ <;>
      simp only [count3, add_zero, zero_add] <;> omega

private theorem count3_reverse (p : Cell → Cell → Cell → Prop)
    [∀ a b, DecidablePred (p a b)] [∀ a b, DecidablePred (fun d => p d b a)]
    (l : List Cell) : count3 p l.reverse = count3 (fun a b d => p d b a) l := by
  have h := count3_rev_append p l []
  simpa [count3] using h

private theorem qd_reflect {K c : ℕ} (hc : c ≤ K) {a b d : Cell}
    (ha : a.1 ≤ K ∧ a.2 ≤ K) (hb : b.1 ≤ K ∧ b.2 ≤ K) (hd : d.1 ≤ K ∧ d.2 ≤ K) :
    qd (K - c) (tau K d) (tau K b) (tau K a) ↔ qd 0 a b d ∧ d.1 < c := by
  rcases a with ⟨ar, ac⟩
  rcases b with ⟨br, bc⟩
  rcases d with ⟨dr, dc⟩
  simp only [qd, tau, Prod.mk.injEq, Nat.zero_le, true_and] at *
  omega

private theorem tri_reflect {K c : ℕ} (hc : c ≤ K) (l : List Cell)
    (hl : ∀ x ∈ l, x.1 ≤ K ∧ x.2 ≤ K) :
    tri c l + tri (K - c) ((l.map (tau K)).reverse) = tri 0 l := by
  simp only [← count3_eq_tri, count3_reverse, count3_map]
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hi := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    rcases l with _ | ⟨b, _ | ⟨d, l⟩⟩
    · rfl
    · rfl
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hd := hl d (by simp)
    have he := qd_reflect hc ha hb hd
    have hq : qd c a b d ↔ qd 0 a b d ∧ c ≤ d.1 := by simp [qd, and_comm, and_left_comm]
    simp only [count3, he, hq]
    by_cases h : qd 0 a b d
    · by_cases h' : c ≤ d.1
      · simp only [h, h', true_and, if_true, Nat.not_lt.mpr h', if_false]
        omega
      · simp only [h, h', true_and, if_false, Nat.lt_of_not_ge h', if_true]
        omega
    · simp only [h, false_and, if_false]
      omega

private theorem C_reflect {K c : ℕ} (hc : c ≤ K) :
    C c (board true K) + C (K - c) (board true K) = C 0 (board true K) := by
  unfold C
  rw [← board_reverse_sum true K (tri (K - c)), ← sum_add_distrib]
  exact sum_congr rfl fun l hl => tri_reflect hc l (board_bounds hl)

private theorem X_zero_le_one (l : List Cell) (hn : l.Nodup) (hr : ∀ x ∈ l, x.1 ≤ x.2) :
    X 0 l ≤ if (0, 1) ∈ l then 1 else 0 := by
  induction l with
  | nil => decide
  | cons z l ih =>
    rw [List.nodup_cons] at hn
    have hh := ih hn.2 (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    rw [X_cons]
    have Hz : hd (hx 0) z l = 0 ∨ z = (0, 1) := by
      cases l with
      | nil => exact Or.inl rfl
      | cons w m =>
        by_cases he : hx 0 z w
        · right
          obtain ⟨hz, hw, hc⟩ := hx_iff.1 he
          have hw' := hr w (by simp)
          exact Prod.ext (by dsimp; omega) hz
        · exact Or.inl (if_neg he)
    rcases Hz with he | rfl
    · rw [he, zero_add]
      by_cases h : (0, 1) ∈ l
      · simpa [h, List.mem_cons] using hh
      · simp only [h, if_false, Nat.le_zero] at hh
        simp [hh]
    · have hX : X 0 l = 0 := by simpa [hn.1] using hh
      simpa [hX] using hd_le_one (hx 0) (0, 1) l

private theorem F_zero_column (K : ℕ) : F 0 2 (board true K) = 0 := by
  apply sum_eq_zero
  intro l hl
  have hx := X_zero_le_one l (nodup_of_mem_lin hl) (fun x hx =>
    (mem_board.1 (((mem_lin.1 hl).2 x).1 hx)).2.2 rfl)
  have h : X 0 l < 2 := by split at hx <;> omega
  exact Nat.choose_eq_zero_of_lt h

private theorem stair_factorial {K : ℕ} (hK : 0 < K) :
    2 * (∑ c ∈ range K, F c 2 (board true K)) = (K - 1) * f Le (board true K) := by
  let s := board true K
  let N := f Le s
  have hG (c : ℕ) (hc : c < K) : G c 2 s = N := by
    simpa using G_two_board true hc
  have hA (c : ℕ) (hc : c < K) : F c 2 s + C c s = N :=
    (thmA2 c s (board_shape true K)).trans (hG c hc)
  have hC : C 0 s = N := by simpa [s, F_zero_column] using hA 0 hK
  have hr : range K = insert 0 (Ico 1 K) := by
    ext c
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have hz : 0 ∉ Ico 1 K := by simp
  have hmem : ∀ c ∈ Ico 1 K, K - c ∈ Ico 1 K := by
    intro c hc
    rw [mem_Ico] at hc ⊢
    omega
  have hinv : ∀ c ∈ Ico 1 K, K - (K - c) = c := by
    intro c hc
    rw [mem_Ico] at hc
    omega
  have hsum : (∑ c ∈ Ico 1 K, F (K - c) 2 s) = ∑ c ∈ Ico 1 K, F c 2 s :=
    sum_nbij' (K - ·) (K - ·) hmem hmem hinv hinv (fun _ _ => rfl)
  rw [hr, sum_insert hz, F_zero_column, zero_add, two_mul]
  conv_lhs => congr; rw [← hsum]
  rw [← sum_add_distrib]
  have hp : ∀ c ∈ Ico 1 K, F (K - c) 2 s + F c 2 s = N := by
    intro c hc
    obtain ⟨h₁, h₂⟩ := mem_Ico.1 hc
    have h := C_reflect (show c ≤ K by omega)
    change C c s + C (K - c) s = C 0 s at h
    have h' := hA c h₂
    have h'' := hA (K - c) (by omega)
    omega
  rw [sum_congr rfl hp, sum_const, Nat.card_Ico, smul_eq_mul]

private theorem sq_choose (x : ℕ) : x ^ 2 = x + 2 * x.choose 2 := by
  rw [Nat.choose_two_right, mul_comm 2, Nat.div_mul_cancel (Nat.even_mul_pred_self x).two_dvd]
  cases x <;> simp [pow_two, Nat.mul_succ, add_comm]

private theorem board_diagonal (sh : Bool) {K : ℕ} (hK : sh = true → 0 < K) :
    ∑ c ∈ range K, ∑ l ∈ lin Le (board sh K), (X c l) ^ 2 =
      (K + (if sh then K - 1 else K)) * f Le (board sh K) := by
  let s := board sh K
  let N := f Le s
  have h : ∀ c ∈ range K, (∑ l ∈ lin Le s, (X c l) ^ 2) = N + 2 * F c 2 s := by
    intro c hc
    simp only [sq_choose, sum_add_distrib, ← mul_sum, F, s, N, board_first sh (mem_range.1 hc)]
  change (∑ c ∈ range K, ∑ l ∈ lin Le s, (X c l) ^ 2) = _
  rw [sum_congr rfl h, sum_add_distrib, sum_const, card_range, smul_eq_mul, add_mul]
  congr 1
  cases sh with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    have hsquare : ∀ c ∈ range K, 2 * F c 2 (board false K) = f Le (board false K) := by
      intro c hc
      rw [thmA (board_shape false K)]
      simpa using G_two_board false (mem_range.1 hc)
    rw [sum_congr rfl hsquare, sum_const, card_range, smul_eq_mul]
  | true =>
    rw [← mul_sum]
    exact stair_factorial (hK rfl)

/-- The variance of a statistic under the uniform distribution on standard tableaux. -/
noncomputable def variance (s : Finset Cell) (g : List Cell → ℕ) : ℚ :=
    ((∑ l ∈ lin Le s, (g l) ^ 2 : ℕ) : ℚ) / f Le s -
      (((∑ l ∈ lin Le s, g l : ℕ) : ℚ) / f Le s) ^ 2

private theorem variance_from_moments {s : Finset Cell} {g : List Cell → ℕ} {K D : ℕ}
    (h₁ : ∑ l ∈ lin Le s, g l = K * f Le s)
    (h₂ : ∑ l ∈ lin Le s, (g l) ^ 2 = (K ^ 2 + D) * f Le s) :
    variance s g = D := by
  have hf : (f Le s : ℚ) ≠ 0 := by exact_mod_cast (f_positive s).ne'
  rw [variance, h₁, h₂]
  push_cast
  rw [mul_div_cancel_right₀ _ hf, mul_div_cancel_right₀ _ hf]
  ring

private theorem variance_board (sh : Bool) (K : ℕ) (hK : sh = true → 0 < K) :
    variance (board sh K) Hn = (if sh then K - 1 else K : ℕ) ∧
      variance (board sh K) Vn = (if sh then K - 1 else K : ℕ) := by
  let s := board sh K
  let N := f Le s
  let D := if sh then K - 1 else K
  obtain ⟨h₁, h₂⟩ := moments_of K s N ((K + D) * N)
    (fun _ hc => board_first sh (mem_range.1 hc))
    (fun _ hc _ hd hcd => board_mixed sh (mem_range.1 hc) (mem_range.1 hd) hcd)
    (board_diagonal sh hK)
    (fun _ hl x hx => (board_bounds hl x hx).2)
  have e : (K + D) * N + K * (K - 1) * N = (K ^ 2 + D) * N := by
    rw [← add_mul]
    congr 1
    cases K <;> simp [pow_two, Nat.mul_succ, add_comm, add_left_comm, add_assoc]
  rw [e] at h₂
  have hs (g : ℕ → ℕ) : (∑ l ∈ lin Le s, g (Vn l)) = ∑ l ∈ lin Le s, g (Hn l) := by
    rw [← board_reverse_sum sh K (fun l => g (Hn l))]
    exact sum_congr rfl fun l hl => congrArg g (Hn_rev_map K l (board_bounds hl)).symm
  exact ⟨variance_from_moments h₁ h₂,
    variance_from_moments ((hs id).trans h₁) ((hs (· ^ 2)).trans h₂)⟩

/-- Conjecture 6.8 for the ordinary square with side length `n`. -/
theorem square_variance (n : ℕ) (hn : 1 ≤ n) :
    variance (board false (n - 1)) Hn = (n : ℚ) - 1 ∧
      variance (board false (n - 1)) Vn = (n : ℚ) - 1 := by
  simpa [Nat.cast_sub hn] using variance_board false (n - 1) (by simp)

/-- Conjecture 6.8 for the shifted staircase with row lengths `n-1, …, 1`. -/
theorem shifted_staircase_variance (n : ℕ) (hn : 3 ≤ n) :
    variance (board true (n - 2)) Hn = (n : ℚ) - 3 ∧
      variance (board true (n - 2)) Vn = (n : ℚ) - 3 := by
  have h₂ : 2 ≤ n := by omega
  have h₁ : 1 ≤ n - 2 := by omega
  simpa [Nat.cast_sub h₁, Nat.cast_sub h₂, sub_sub, show (2 : ℚ) + 1 = 3 by norm_num] using
    variance_board true (n - 2) (fun _ => by omega)

end LinussonSYTAdjacencyVariance
