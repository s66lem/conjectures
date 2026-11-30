import Mathlib

open Equiv Module
open scoped Matrix

namespace OBrienQuinlanASMGroup

/-! ## Part 1. Representations of symmetric groups over `ℚ` -/

section RepBasics

variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℚ W]

/-- Restriction of a representation to an invariant submodule. -/
def restrictRep (ρ : G →* Module.End ℚ W) (S : Submodule ℚ W)
    (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) : G →* Module.End ℚ S where
  toFun g := (ρ g).restrict (hS g)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

lemma restrictRep_apply (ρ : G →* Module.End ℚ W) (S : Submodule ℚ W)
    (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) (g : G) (x : S) :
    ((restrictRep ρ S hS g x : S) : W) = ρ g x := rfl

/-- The representation induced on a quotient by an invariant submodule. -/
def quotRep (ρ : G →* Module.End ℚ W) (A : Submodule ℚ W)
    (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) : G →* Module.End ℚ (W ⧸ A) where
  toFun g := A.mapQ A (ρ g) (fun x hx => hA g x hx)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

lemma quotRep_mk (ρ : G →* Module.End ℚ W) (A : Submodule ℚ W)
    (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) (g : G) (x : W) :
    quotRep ρ A hA g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) := rfl

/-- A finite-order endomorphism that is unipotent relative to `X ≤ Y` fixes `Y` pointwise
(characteristic zero). -/
lemma fix_of_unipotent (f : Module.End ℚ W) {m : ℕ} (hm : 0 < m) (hfm : f ^ m = 1)
    (X Y : Submodule ℚ W) (hX : ∀ x ∈ X, f x = x) (hY : ∀ y ∈ Y, f y - y ∈ X) :
    ∀ y ∈ Y, f y = y := by
  intro y hy
  have hN : f (f y - y) = f y - y := hX _ (hY y hy)
  have key : ∀ j : ℕ, (f ^ j) y = y + (j : ℚ) • (f y - y) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, hN]
      push_cast
      module
  have h1 := key m
  rw [hfm, Module.End.one_apply] at h1
  have h2 := congrArg (· - y) h1
  simp only [sub_self, add_sub_cancel_left] at h2
  rcases smul_eq_zero.mp h2.symm with h | h
  · exact absurd (Nat.cast_eq_zero.mp h) hm.ne'
  · exact sub_eq_zero.mp h

lemma eq_zero_of_eq_neg {y : W} (h : y = -y) : y = 0 := by
  have h2 : (2 : ℚ) • y = 0 := by
    calc (2 : ℚ) • y = y + y := two_smul ℚ y
      _ = -y + y := by rw [← h]
      _ = 0 := neg_add_cancel y
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma eq_smul_of_finrank_le_one [FiniteDimensional ℚ W] {S : Submodule ℚ W}
    (hS : finrank ℚ S ≤ 1) {v x : W} (hv : v ∈ S) (hv0 : v ≠ 0) (hx : x ∈ S) :
    ∃ c : ℚ, x = c • v := by
  by_contra h
  push Not at h
  have hli : LinearIndependent ℚ ![(⟨v, hv⟩ : S), ⟨x, hx⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : s • v + t • x = 0 := by simpa using congrArg Subtype.val hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst'
      exact ⟨(smul_eq_zero.mp hst').resolve_right hv0, rfl⟩
    · exfalso
      apply h (-(s / t))
      have h2 : t • x = -(s • v) := eq_neg_of_add_eq_zero_right hst'
      calc x = t⁻¹ • (t • x) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = (-(s / t)) • v := by
          rw [h2, smul_neg, smul_smul, ← neg_smul, div_eq_mul_inv, mul_comm s]
  have := hli.fintype_card_le_finrank
  simp at this
  omega

end RepBasics

section Sym

variable {α : Type} [Fintype α] [DecidableEq α]
variable {W : Type} [AddCommGroup W] [Module ℚ W]

/-- `z` is a product of two disjoint transpositions. -/
def IsDT (z : Perm α) : Prop :=
  ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ z = swap a b * swap c d

lemma IsDT.cycleType_eq {z : Perm α} (hz : IsDT z) : z.cycleType = {2} + {2} := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := hz
  have hdis : (swap a b).Disjoint (swap c d) :=
    Perm.disjoint_swap_swap (by simp [hab, hac, had, hbc, hbd, hcd])
  rw [hdis.cycleType_mul, Perm.isSwap_iff_cycleType.mp ⟨a, b, hab, rfl⟩,
    Perm.isSwap_iff_cycleType.mp ⟨c, d, hcd, rfl⟩]

lemma IsDT.isConj {z z' : Perm α} (hz : IsDT z) (hz' : IsDT z') : IsConj z z' :=
  Perm.isConj_iff_cycleType_eq.mpr (by rw [hz.cycleType_eq, hz'.cycleType_eq])

omit [Fintype α] in
lemma isDT_ofSubtype {P : α → Prop} [DecidablePred P] {z : Perm (Subtype P)} (hz : IsDT z) :
    IsDT (Perm.ofSubtype z) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := hz
  refine ⟨a, b, c, d, fun h => hab (Subtype.ext h), fun h => hac (Subtype.ext h),
    fun h => had (Subtype.ext h), fun h => hbc (Subtype.ext h), fun h => hbd (Subtype.ext h),
    fun h => hcd (Subtype.ext h), ?_⟩
  rw [map_mul, Perm.ofSubtype_swap_eq, Perm.ofSubtype_swap_eq]

/-- Every double transposition acts nontrivially. -/
def NontrivDT (ρ : Perm α →* Module.End ℚ W) : Prop := ∀ z, IsDT z → ρ z ≠ 1

/-- The `-1`-eigenspace. -/
def Wneg (f : Module.End ℚ W) : Submodule ℚ W := LinearMap.ker (f + 1)

/-- The `+1`-eigenspace. -/
def Wpos (f : Module.End ℚ W) : Submodule ℚ W := LinearMap.ker (f - 1)

lemma mem_Wneg {f : Module.End ℚ W} {x : W} : x ∈ Wneg f ↔ f x = -x := by
  simp [Wneg, add_eq_zero_iff_eq_neg]

lemma mem_Wpos {f : Module.End ℚ W} {x : W} : x ∈ Wpos f ↔ f x = x := by
  simp [Wpos, sub_eq_zero]

omit [Fintype α] [DecidableEq α] in
lemma rho_mul (ρ : Perm α →* Module.End ℚ W) (g h : Perm α) (x : W) :
    ρ (g * h) x = ρ g (ρ h x) := by rw [map_mul, Module.End.mul_apply]

omit [Fintype α] in
lemma rho_swap_swap (ρ : Perm α →* Module.End ℚ W) (a b : α) (x : W) :
    ρ (swap a b) (ρ (swap a b) x) = x := by
  rw [← rho_mul, swap_mul_self, map_one, Module.End.one_apply]

omit [Fintype α] in
lemma sub_mem_Wneg (ρ : Perm α →* Module.End ℚ W) (a b : α) (x : W) :
    x - ρ (swap a b) x ∈ Wneg (ρ (swap a b)) := by
  rw [mem_Wneg, map_sub, rho_swap_swap, neg_sub]

omit [Fintype α] in
lemma add_mem_Wpos (ρ : Perm α →* Module.End ℚ W) (a b : α) (x : W) :
    x + ρ (swap a b) x ∈ Wpos (ρ (swap a b)) := by
  rw [mem_Wpos, map_add, rho_swap_swap, add_comm]

omit [Fintype α] in
lemma decomp_swap (ρ : Perm α →* Module.End ℚ W) (a b : α) (x : W) :
    x = (1 / 2 : ℚ) • (x + ρ (swap a b) x) + (1 / 2 : ℚ) • (x - ρ (swap a b) x) := by
  module

lemma finrank_Wpos_add_Wneg [FiniteDimensional ℚ W] (f : Module.End ℚ W) :
    finrank ℚ (Wpos f) + finrank ℚ (Wneg f) ≤ finrank ℚ W := by
  have hinf : Wpos f ⊓ Wneg f = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, mem_Wpos, mem_Wneg] at hx
    rw [Submodule.mem_bot]
    exact eq_zero_of_eq_neg (hx.1.symm.trans hx.2)
  have := Submodule.finrank_sup_add_finrank_inf_eq (Wpos f) (Wneg f)
  rw [hinf, finrank_bot, add_zero] at this
  rw [← this]
  exact Submodule.finrank_le _

omit [Fintype α] [DecidableEq α] in
lemma finrank_Wneg_conj [FiniteDimensional ℚ W] (ρ : Perm α →* Module.End ℚ W)
    (s g : Perm α) : finrank ℚ (Wneg (ρ (g * s * g⁻¹))) ≤ finrank ℚ (Wneg (ρ s)) := by
  have hle : Wneg (ρ (g * s * g⁻¹)) ≤ (Wneg (ρ s)).map (ρ g) := by
    intro x hx
    rw [mem_Wneg] at hx
    refine ⟨ρ g⁻¹ x, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_Wneg]
      have e : s * g⁻¹ = g⁻¹ * (g * s * g⁻¹) := by group
      rw [← rho_mul, e, rho_mul, hx, map_neg]
    · show ρ g (ρ g⁻¹ x) = x
      rw [← rho_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

omit [Fintype α] in
lemma finrank_Wneg_swap_le [FiniteDimensional ℚ W] (ρ : Perm α →* Module.End ℚ W)
    {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    finrank ℚ (Wneg (ρ (swap c d))) ≤ finrank ℚ (Wneg (ρ (swap a b))) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (Perm.isConj_swap hab hcd)
  rw [← hg]
  exact finrank_Wneg_conj ρ _ g

omit [Fintype α] in
lemma rho_swap_eq_one_of (ρ : Perm α →* Module.End ℚ W) {a b c d : α} (hab : a ≠ b)
    (hcd : c ≠ d) (h : ρ (swap a b) = 1) : ρ (swap c d) = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (Perm.isConj_swap hab hcd)
  rw [← hg, map_mul, map_mul, h, mul_one, ← map_mul, mul_inv_cancel, map_one]

lemma exists_ne_three (h : 4 ≤ Fintype.card α) (a b c : α) :
    ∃ w, w ≠ a ∧ w ≠ b ∧ w ≠ c := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset α) ⊆ {a, b, c} := by
    intro w _
    by_cases ha : w = a
    · simp [ha]
    by_cases hb : w = b
    · simp [hb]
    simp [hcon w ha hb]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ] at h1
  have h2 : ({a, b, c} : Finset α).card ≤ 3 := Finset.card_le_three
  omega

lemma card_ne (o : α) : Fintype.card {x // x ≠ o} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

lemma card_ne_ne {p q : α} (hpq : p ≠ q) :
    Fintype.card {x // x ≠ p ∧ x ≠ q} = Fintype.card α - 2 := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun x : α => x ≠ p ∧ x ≠ q) = (Finset.univ.erase p).erase q := by
    ext x; simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simp [Ne.symm hpq]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

omit [Fintype α] in
/-- Two disjoint transpositions cannot negate a common nonzero vector when their
`-1`-eigenspaces are lines. -/
lemma dl_false [FiniteDimensional ℚ W] (ρ : Perm α →* Module.End ℚ W) (hρ : NontrivDT ρ)
    (h1 : ∀ a b : α, a ≠ b → finrank ℚ (Wneg (ρ (swap a b))) ≤ 1)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) {v : W} (hv0 : v ≠ 0) (hva : ρ (swap a b) v = -v)
    (hvc : ρ (swap c d) v = -v) : False := by
  apply hρ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  have hcomm : swap a b * swap c d = swap c d * swap a b :=
    (Perm.disjoint_swap_swap (by simp [hab, hac, had, hbc, hbd, hcd])).commute.eq
  have hsq : (swap a b * swap c d) * (swap a b * swap c d) = 1 := by
    calc (swap a b * swap c d) * (swap a b * swap c d)
        = swap a b * (swap c d * swap a b) * swap c d := by simp only [mul_assoc]
      _ = swap a b * (swap a b * swap c d) * swap c d := by rw [← hcomm]
      _ = 1 := by simp only [← mul_assoc, swap_mul_self, one_mul]
  ext x
  rw [Module.End.one_apply]
  obtain ⟨α1, h1x⟩ := eq_smul_of_finrank_le_one (h1 c d hcd) (mem_Wneg.mpr hvc) hv0
    (sub_mem_Wneg ρ c d x)
  obtain ⟨β1, h2x⟩ := eq_smul_of_finrank_le_one (h1 a b hab) (mem_Wneg.mpr hva) hv0
    (sub_mem_Wneg ρ a b x)
  have e1 : ρ (swap c d) x = x - α1 • v := by rw [← h1x]; abel
  have e2 : ρ (swap a b) x = x - β1 • v := by rw [← h2x]; abel
  have hy1 : ρ (swap a b * swap c d) x - x = (α1 - β1) • v := by
    rw [rho_mul, e1, map_sub, map_smul, e2, hva]; module
  have hy2 : ρ (swap a b * swap c d) (ρ (swap a b * swap c d) x - x)
      = -(ρ (swap a b * swap c d) x - x) := by
    rw [map_sub, ← rho_mul _ (swap a b * swap c d), hsq, map_one, Module.End.one_apply, neg_sub]
  have hy3 : ρ (swap a b * swap c d) (ρ (swap a b * swap c d) x - x)
      = ρ (swap a b * swap c d) x - x := by
    rw [hy1, map_smul, rho_mul, hvc, map_neg, hva, neg_neg]
  have := eq_zero_of_eq_neg (hy3.symm.trans hy2)
  exact sub_eq_zero.mp this

omit [Fintype α] in
lemma swap_conj_left {o p y : α} (hop : o ≠ p) (hyo : y ≠ o) :
    swap o y = swap p y * swap o p * swap p y := by
  have := swap_apply_apply (swap p y) o p
  rwa [swap_apply_of_ne_of_ne hop (Ne.symm hyo), swap_apply_left, swap_inv] at this

/-- If one (hence every) transposition acts with a `-1`-eigenspace of dimension at most one and
double transpositions act nontrivially, then the dimension is at least `|α| - 1`. -/
theorem reflection_bound [FiniteDimensional ℚ W] (hcard : 4 ≤ Fintype.card α)
    (ρ : Perm α →* Module.End ℚ W) (hρ : NontrivDT ρ) {o p : α} (hop : o ≠ p)
    (h0 : finrank ℚ (Wneg (ρ (swap o p))) ≤ 1) : Fintype.card α - 1 ≤ finrank ℚ W := by
  have h1 : ∀ a b : α, a ≠ b → finrank ℚ (Wneg (ρ (swap a b))) ≤ 1 :=
    fun a b hab => (finrank_Wneg_swap_le ρ hop hab).trans h0
  have hne : Wneg (ρ (swap o p)) ≠ ⊥ := by
    intro hbot
    have hρt : ρ (swap o p) = 1 := by
      ext x
      have := sub_mem_Wneg ρ o p x
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at this
      exact this.symm
    obtain ⟨w, hwo, hwp, -⟩ := exists_ne_three hcard o p p
    obtain ⟨w', hw'o, hw'p, hw'w⟩ := exists_ne_three hcard o p w
    apply hρ _ ⟨o, p, w, w', hop, Ne.symm hwo, Ne.symm hw'o, Ne.symm hwp, Ne.symm hw'p,
      Ne.symm hw'w, rfl⟩
    rw [map_mul, hρt, rho_swap_eq_one_of ρ hop (Ne.symm hw'w) hρt, mul_one]
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv : ρ (swap o p) v = -v := mem_Wneg.mp hvW
  -- disjoint transpositions fixing `o, p` fix `v`
  have I3 : ∀ x y : α, x ≠ y → x ≠ o → x ≠ p → y ≠ o → y ≠ p → ρ (swap x y) v = v := by
    intro x y hxy hxo hxp hyo hyp
    have hcomm : swap x y * swap o p = swap o p * swap x y :=
      (Perm.disjoint_swap_swap (by simp [hxy, hxo, hxp, hyo, hyp, hop])).commute.eq
    have hmem : ρ (swap x y) v ∈ Wneg (ρ (swap o p)) := by
      rw [mem_Wneg, ← rho_mul, ← hcomm, rho_mul, hv, map_neg]
    obtain ⟨c, hc⟩ := eq_smul_of_finrank_le_one (h1 o p hop) hvW hv0 hmem
    have hc2 : c * c = 1 := by
      have := rho_swap_swap ρ x y v
      rw [hc, map_smul, hc, smul_smul] at this
      have h' : (c * c - 1) • v = 0 := by rw [sub_smul, this, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hv0)
    rcases mul_self_eq_one_iff.mp hc2 with h | h
    · rw [hc, h, one_smul]
    · exfalso
      exact dl_false ρ hρ h1 hxy hxo hxp hyo hyp hop hv0 (by rw [hc, h, neg_one_smul]) hv
  -- the key relation in the copy of `S_3` on `{o, p, y}`
  have I1 : ∀ y : α, y ≠ o → y ≠ p →
      ρ (swap o p) (ρ (swap p y) v) = ρ (swap p y) v - v := by
    intro y hyo hyp
    obtain ⟨c, hc⟩ := eq_smul_of_finrank_le_one (h1 o p hop) hvW hv0
      (sub_mem_Wneg ρ o p (ρ (swap p y) v))
    have e1 : ρ (swap o p) (ρ (swap p y) v) = ρ (swap p y) v - c • v := by rw [← hc]; abel
    have ht' := swap_conj_left hop hyo
    have ht'' : swap o y = swap o p * swap p y * swap o p := by
      have := swap_apply_apply (swap o p) p y
      rwa [swap_apply_right, swap_apply_of_ne_of_ne hyo hyp, swap_inv] at this
    have e2 : ρ (swap o y) v = v - c • ρ (swap p y) v := by
      rw [ht', rho_mul, rho_mul, e1, map_sub, map_smul, rho_swap_swap]
    have e3 : ρ (swap o p) (ρ (swap p y) v) = c • ρ (swap p y) v - v := by
      have hm : swap o p * swap p y = swap o y * swap o p := by
        rw [ht'', mul_assoc, swap_mul_self, mul_one]
      rw [← rho_mul, hm, rho_mul, hv, map_neg, e2]
      abel
    have key : (1 - c) • (ρ (swap p y) v + v) = 0 := by
      have h0' : ρ (swap p y) v - c • v - (c • ρ (swap p y) v - v) = 0 := by
        rw [← e1, ← e3, sub_self]
      calc (1 - c) • (ρ (swap p y) v + v)
          = ρ (swap p y) v - c • v - (c • ρ (swap p y) v - v) := by module
        _ = 0 := h0'
    rcases smul_eq_zero.mp key with h | h
    · rw [e1, ← sub_eq_zero.mp h, one_smul]
    · exfalso
      have huv : ρ (swap p y) v = -v := eq_neg_of_add_eq_zero_left h
      obtain ⟨w, hwo, hwp, hwy⟩ := exists_ne_three hcard o p y
      have hyw := I3 y w (Ne.symm hwy) hyo hyp hwo hwp
      have hpw : swap p w = swap y w * swap p y * swap y w := by
        have := swap_apply_apply (swap y w) p y
        rwa [swap_apply_of_ne_of_ne (Ne.symm hyp) (Ne.symm hwp), swap_apply_left,
          swap_inv] at this
      have hvpw : ρ (swap p w) v = -v := by
        rw [hpw, rho_mul, rho_mul, hyw, huv, map_neg, hyw]
      have hvoy : ρ (swap o y) v = -v := by
        rw [ht', rho_mul, rho_mul, huv, map_neg, hv, neg_neg, huv]
      exact dl_false ρ hρ h1 (Ne.symm hyo) hop (Ne.symm hwo) hyp (Ne.symm hwy)
        (Ne.symm hwp) hv0 hvoy hvpw
  have I2 : ∀ x : α, x ≠ o → x ≠ p → ρ (swap o x) v = v - ρ (swap p x) v := by
    intro x hxo hxp
    rw [swap_conj_left hop hxo, rho_mul, rho_mul, I1 x hxo hxp, map_sub, rho_swap_swap]
  have I3' : ∀ x y : α, x ≠ y → x ≠ o → x ≠ p → y ≠ o → y ≠ p →
      ρ (swap p y) (ρ (swap p x) v) = ρ (swap p x) v := by
    intro x y hxy hxo hxp hyo hyp
    have hpy : swap p y = swap p x * swap x y * swap p x := by
      have := swap_apply_apply (swap p x) x y
      rwa [swap_apply_right, swap_apply_of_ne_of_ne hyp (Ne.symm hxy), swap_inv] at this
    have hm : swap p y * swap p x = swap p x * swap x y := by
      rw [hpy, mul_assoc, swap_mul_self, mul_one]
    rw [← rho_mul, hm, rho_mul, I3 x y hxy hxo hxp hyo hyp]
  have hup : ρ (swap p p) v = v := by rw [swap_self, ← Perm.one_def, map_one, Module.End.one_apply]
  have star : ∀ x y : {x // x ≠ o}, ρ (swap p x.1) v - ρ (swap o y.1) (ρ (swap p x.1) v)
      = if x = y then (2 : ℚ) • ρ (swap p y.1) v else ρ (swap p y.1) v := by
    intro x y
    split_ifs with hxy
    · subst hxy
      have hm : swap o x.1 * swap p x.1 = swap p x.1 * swap o p := by
        rw [swap_conj_left hop x.2, mul_assoc, swap_mul_self, mul_one]
      rw [← rho_mul, hm, rho_mul, hv, map_neg, sub_neg_eq_add, two_smul]
    · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      by_cases hyp : y.1 = p
      · rw [hyp, I1 x.1 x.2 (hyp ▸ hxy'), hup]; abel
      by_cases hxp : x.1 = p
      · rw [hxp, hup, I2 y.1 y.2 hyp]; abel
      rw [swap_conj_left hop y.2, rho_mul, rho_mul, I3' x.1 y.1 hxy' x.2 hxp y.2 hyp,
        I1 x.1 x.2 hxp, map_sub, I3' x.1 y.1 hxy' x.2 hxp y.2 hyp]
      abel
  have hu0 : ∀ x : α, ρ (swap p x) v ≠ 0 := fun x h =>
    hv0 (by rw [← rho_swap_swap ρ p x v, h, map_zero])
  have hli : LinearIndependent ℚ (fun x : {x // x ≠ o} => ρ (swap p x.1) v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hS : ∀ y : {x // x ≠ o}, (∑ x, c x) + c y = 0 := by
      intro y
      have h := congrArg (fun z => z - ρ (swap o y.1) z) hc
      simp only [map_sum, map_smul, map_zero, sub_zero, ← Finset.sum_sub_distrib,
        ← smul_sub, star] at h
      have h' : ((∑ x, c x) + c y) • ρ (swap p y.1) v = 0 := by
        rw [← h, add_smul, Finset.sum_smul]
        rw [show (∑ x, c x • ρ (swap p y.1) v) + c y • ρ (swap p y.1) v
            = ∑ x, (c x • ρ (swap p y.1) v + if x = y then c x • ρ (swap p y.1) v else 0) by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hxy
        · subst hxy; rw [two_smul, smul_add]
        · rw [add_zero]
      exact (smul_eq_zero.mp h').resolve_right (hu0 y.1)
    have hS0 : ∑ x, c x = 0 := by
      have e : ∑ x, c x = ∑ _x : {x // x ≠ o}, (-(∑ x, c x)) :=
        Finset.sum_congr rfl fun y _ => by linarith [hS y]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
      have h2 : ((Fintype.card {x // x ≠ o} : ℚ) + 1) * ∑ x, c x = 0 := by linear_combination e
      rcases mul_eq_zero.mp h2 with h | h
      · exfalso
        have : (0 : ℚ) ≤ Fintype.card {x // x ≠ o} := Nat.cast_nonneg _
        linarith
      · exact h
    intro y
    linarith [hS y]
  have := hli.fintype_card_le_finrank
  rwa [card_ne] at this

/-- Twist by the sign character. -/
def signTwist (ρ : Perm α →* Module.End ℚ W) : Perm α →* Module.End ℚ W where
  toFun g := (((Perm.sign g : ℤˣ) : ℤ) : ℚ) • ρ g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Units.val_mul, Int.cast_mul]
    rw [smul_mul_smul_comm]

lemma signTwist_swap (ρ : Perm α →* Module.End ℚ W) {a b : α} (hab : a ≠ b) :
    signTwist ρ (swap a b) = -ρ (swap a b) := by
  simp [signTwist, Perm.sign_swap hab]

lemma Wneg_neg (f : Module.End ℚ W) : Wneg (-f) = Wpos f := by
  ext x
  rw [mem_Wneg, mem_Wpos, LinearMap.neg_apply, neg_inj]

lemma nontrivDT_signTwist {ρ : Perm α →* Module.End ℚ W} (hρ : NontrivDT ρ) :
    NontrivDT (signTwist ρ) := by
  intro z hz
  have hz' := hz
  obtain ⟨a, b, c, d, hab, -, -, -, -, hcd, rfl⟩ := hz'
  have : signTwist ρ (swap a b * swap c d) = ρ (swap a b * swap c d) := by
    rw [map_mul, map_mul, signTwist_swap ρ hab, signTwist_swap ρ hcd, neg_mul_neg]
  rw [this]
  exact hρ _ hz

/-- Main lemma: a `ℚ`-representation of `Perm α`, `|α| ≥ 4`, on which double transpositions
act nontrivially has dimension at least `|α| - 1`. -/
theorem L_main : ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n → 4 ≤ n →
    ∀ (W : Type) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
      (ρ : Perm α →* Module.End ℚ W), NontrivDT ρ → n - 1 ≤ finrank ℚ W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α _ _ hc h4 W _ _ _ ρ hρ
  by_contra hlt
  push Not at hlt
  have hcard : 4 ≤ Fintype.card α := hc ▸ h4
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨p⟩ := hne
  obtain ⟨q, hqp, -, -⟩ := exists_ne_three hcard p p p
  have hpq : p ≠ q := Ne.symm hqp
  have hsum := finrank_Wpos_add_Wneg (ρ (swap p q))
  have key : finrank ℚ (Wneg (ρ (swap p q))) ≤ 1 ∨ finrank ℚ (Wpos (ρ (swap p q))) ≤ 1 := by
    by_cases h6 : n ≤ 5
    · omega
    push Not at h6
    let ι : Perm {x : α // x ≠ p ∧ x ≠ q} →* Perm α := Perm.ofSubtype
    have hcomm : ∀ g : Perm {x : α // x ≠ p ∧ x ≠ q}, ι g * swap p q = swap p q * ι g := by
      intro g
      have := swap_apply_apply (ι g) p q
      rw [Perm.ofSubtype_apply_of_not_mem g (by simp),
        Perm.ofSubtype_apply_of_not_mem g (by simp)] at this
      exact mul_inv_eq_iff_eq_mul.mp this.symm
    have hinvP : ∀ g, ∀ x ∈ Wpos (ρ (swap p q)), (ρ.comp ι) g x ∈ Wpos (ρ (swap p q)) := by
      intro g x hx
      rw [mem_Wpos] at hx ⊢
      rw [MonoidHom.comp_apply, ← rho_mul, ← hcomm g, rho_mul, hx]
    have hinvN : ∀ g, ∀ x ∈ Wneg (ρ (swap p q)), (ρ.comp ι) g x ∈ Wneg (ρ (swap p q)) := by
      intro g x hx
      rw [mem_Wneg] at hx ⊢
      rw [MonoidHom.comp_apply, ← rho_mul, ← hcomm g, rho_mul, hx, map_neg]
    have hβ : Fintype.card {x : α // x ≠ p ∧ x ≠ q} = n - 2 := by
      rw [card_ne_ne hpq, hc]
    have hor : NontrivDT (restrictRep (ρ.comp ι) _ hinvP) ∨
        NontrivDT (restrictRep (ρ.comp ι) _ hinvN) := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨hP, hN⟩ := hcon
      simp only [NontrivDT, not_forall, not_not, exists_prop] at hP hN
      obtain ⟨z₁, hz₁, hP1⟩ := hP
      obtain ⟨z₂, hz₂, hN1⟩ := hN
      obtain ⟨g, hg⟩ := isConj_iff.mp (hz₂.isConj hz₁)
      have hN1' : restrictRep (ρ.comp ι) _ hinvN z₁ = 1 := by
        rw [← hg, map_mul, map_mul, hN1, mul_one, ← map_mul, mul_inv_cancel, map_one]
      apply hρ (ι z₁) (isDT_ofSubtype hz₁)
      ext x
      rw [Module.End.one_apply, decomp_swap ρ p q x, map_add, map_smul, map_smul]
      have e1 := congrArg Subtype.val (LinearMap.congr_fun hP1 ⟨_, add_mem_Wpos ρ p q x⟩)
      have e2 := congrArg Subtype.val (LinearMap.congr_fun hN1' ⟨_, sub_mem_Wneg ρ p q x⟩)
      simp only [restrictRep_apply, MonoidHom.comp_apply, Module.End.one_apply] at e1 e2
      rw [e1, e2]
    rcases hor with hP | hN
    · have := ih (n - 2) (by omega) {x : α // x ≠ p ∧ x ≠ q} hβ (by omega) _ _ hP
      left; omega
    · have := ih (n - 2) (by omega) {x : α // x ≠ p ∧ x ≠ q} hβ (by omega) _ _ hN
      right; omega
  rcases key with hk | hk
  · have := reflection_bound hcard ρ hρ hpq hk
    omega
  · have := reflection_bound hcard (signTwist ρ) (nontrivDT_signTwist hρ) hpq
      (by rwa [signTwist_swap ρ hpq, Wneg_neg])
    omega

end Sym

section Witness

variable {W : Type} [AddCommGroup W] [Module ℚ W]

lemma commute_of_finrank_le_one [FiniteDimensional ℚ W] (h : finrank ℚ W ≤ 1)
    (f g : Module.End ℚ W) : f * g = g * f := by
  rcases Nat.lt_or_ge (finrank ℚ W) 1 with h0 | h1
  · have : Subsingleton W := (Module.finrank_zero_iff (R := ℚ)).mp (by omega)
    ext x
    exact Subsingleton.elim _ _
  · have h1' : finrank ℚ W = 1 := le_antisymm h h1
    have : Nontrivial W := (Module.finrank_pos_iff (R := ℚ)).mp (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    have hall := (finrank_eq_one_iff_of_nonzero' v hv).mp h1'
    ext x
    obtain ⟨a, rfl⟩ := hall x
    obtain ⟨b, hb⟩ := hall (f v)
    obtain ⟨c, hc⟩ := hall (g v)
    have hf : ∀ d : ℚ, f (d • v) = (d * b) • v := fun d => by rw [map_smul, ← hb, smul_smul]
    have hg : ∀ d : ℚ, g (d • v) = (d * c) • v := fun d => by rw [map_smul, ← hc, smul_smul]
    simp only [Module.End.mul_apply, hf, hg]
    rw [mul_right_comm]

/-- A 3-cycle in `S_3`. -/
def c3 : Perm (Fin 3) := swap 0 1 * swap 1 2 * swap 0 1 * swap 1 2

lemma c3_ne_one : c3 ≠ 1 := by decide

theorem L3 [FiniteDimensional ℚ W] (ρ : Perm (Fin 3) →* Module.End ℚ W) (h : ρ c3 ≠ 1) :
    2 ≤ finrank ℚ W := by
  by_contra hlt
  push Not at hlt
  apply h
  have hc := commute_of_finrank_le_one (by omega) (ρ (swap 0 1)) (ρ (swap 1 2))
  calc ρ c3 = ρ (swap 0 1) * (ρ (swap 1 2) * ρ (swap 0 1)) * ρ (swap 1 2) := by
        simp only [c3, map_mul, mul_assoc]
    _ = ρ (swap 0 1) * (ρ (swap 0 1) * ρ (swap 1 2)) * ρ (swap 1 2) := by rw [← hc]
    _ = ρ (swap 0 1 * swap 0 1) * ρ (swap 1 2 * swap 1 2) := by simp only [map_mul, mul_assoc]
    _ = 1 := by simp only [swap_mul_self, map_one, mul_one]

/-- `z` detects dimension `n - 1` in every invariant subquotient on which it acts
nontrivially. -/
def GoodWitness (n : ℕ) (z : Perm (Fin n)) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : Perm (Fin n) →* Module.End ℚ V) (A B : Submodule ℚ V), A ≤ B →
    (∀ g, ∀ x ∈ A, ρ g x ∈ A) → (∀ g, ∀ x ∈ B, ρ g x ∈ B) →
    (∃ b ∈ B, ρ z b - b ∉ A) → finrank ℚ A + (n - 1) ≤ finrank ℚ B

/-- The subquotient `B / A` as a representation, with its dimension. -/
lemma subquot_facts {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : Perm (Fin n) →* Module.End ℚ V) (A B : Submodule ℚ V) (hAB : A ≤ B)
    (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) (hB : ∀ g, ∀ x ∈ B, ρ g x ∈ B) (z : Perm (Fin n))
    (hz : ∃ b ∈ B, ρ z b - b ∉ A) :
    ∃ (ρQ : Perm (Fin n) →* Module.End ℚ (B ⧸ A.comap B.subtype)), ρQ z ≠ 1 ∧
      finrank ℚ (B ⧸ A.comap B.subtype) + finrank ℚ A = finrank ℚ B := by
  have hA' : ∀ g, ∀ x ∈ A.comap B.subtype, restrictRep ρ B hB g x ∈ A.comap B.subtype :=
    fun g x hx => hA g x hx
  refine ⟨quotRep (restrictRep ρ B hB) _ hA', ?_, ?_⟩
  · intro hq
    obtain ⟨b, hbB, hb⟩ := hz
    apply hb
    have := LinearMap.congr_fun hq (Submodule.Quotient.mk ⟨b, hbB⟩)
    rw [quotRep_mk, Module.End.one_apply, Submodule.Quotient.eq] at this
    exact this
  · rw [← (Submodule.comapSubtypeEquivOfLe hAB).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _

lemma goodWitness_three : GoodWitness 3 c3 := by
  intro V _ _ _ ρ A B hAB hA hB hz
  obtain ⟨ρQ, hQ, hdim⟩ := subquot_facts ρ A B hAB hA hB c3 hz
  have := L3 ρQ hQ
  omega

/-- A double transposition in `S_n`, `n ≥ 4`. -/
def z4 {n : ℕ} (h : 4 ≤ n) : Perm (Fin n) :=
  swap ⟨0, by omega⟩ ⟨1, by omega⟩ * swap ⟨2, by omega⟩ ⟨3, by omega⟩

lemma isDT_z4 {n : ℕ} (h : 4 ≤ n) : IsDT (z4 h) :=
  ⟨_, _, _, _, by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff],
    by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff], rfl⟩

lemma z4_ne_one {n : ℕ} (h : 4 ≤ n) : z4 h ≠ 1 := by
  intro h1
  have := congrArg (fun σ : Perm (Fin n) => σ ⟨0, by omega⟩) h1
  simp [z4, swap_apply_def, Fin.ext_iff] at this

lemma goodWitness_ge4 {n : ℕ} (h4 : 4 ≤ n) : GoodWitness n (z4 h4) := by
  intro V _ _ _ ρ A B hAB hA hB hz
  obtain ⟨ρQ, hQ, hdim⟩ := subquot_facts ρ A B hAB hA hB (z4 h4) hz
  have hdt : NontrivDT ρQ := by
    intro w hw hw1
    obtain ⟨g, hg⟩ := isConj_iff.mp (hw.isConj (isDT_z4 h4))
    apply hQ
    rw [← hg, map_mul, map_mul, hw1, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have := L_main n (Fin n) (Fintype.card_fin n) h4 _ ρQ hdt
  omega

lemma exists_goodWitness {n : ℕ} (hn : 3 ≤ n) : ∃ z : Perm (Fin n), z ≠ 1 ∧ GoodWitness n z := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h4
  · exact ⟨c3, c3_ne_one, goodWitness_three⟩
  · exact ⟨z4 h4, z4_ne_one h4, goodWitness_ge4 h4⟩

lemma rho_pow_orderOf {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    (ρ : Perm (Fin n) →* Module.End ℚ V) (z : Perm (Fin n)) : ρ z ^ orderOf z = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

/-- **Lemma.** Every faithful `ℚ`-representation of `S_n`, `n ≥ 3`, has dimension `≥ n - 1`. -/
theorem sn_min_faithful_dim {n : ℕ} (hn : 3 ≤ n) {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (ρ : Perm (Fin n) →* Module.End ℚ V) (hρ : Function.Injective ρ) :
    n - 1 ≤ finrank ℚ V := by
  obtain ⟨z, hz1, hz⟩ := exists_goodWitness hn
  have hρz : ρ z ≠ 1 := fun h => hz1 (hρ (h.trans (map_one ρ).symm))
  have hex : ∃ b ∈ (⊤ : Submodule ℚ V), ρ z b - b ∉ (⊥ : Submodule ℚ V) := by
    by_contra hcon
    push Not at hcon
    apply hρz
    ext x
    exact sub_eq_zero.mp ((Submodule.mem_bot ℚ).mp (hcon x Submodule.mem_top))
  have := hz V ρ ⊥ ⊤ bot_le (fun g x hx => by
    rw [(Submodule.mem_bot ℚ).mp hx, map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ => Submodule.mem_top) hex
  rwa [finrank_bot, finrank_top, zero_add] at this

/-- **Lemma.** A faithful `ℚ`-representation of `S_n`, `n ≥ 3`, of dimension exactly `n - 1`
has no invariant subspaces other than `⊥` and `⊤`. -/
theorem sn_faithful_irreducible {n : ℕ} (hn : 3 ≤ n) {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (ρ : Perm (Fin n) →* Module.End ℚ V) (hρ : Function.Injective ρ)
    (hdim : finrank ℚ V = n - 1) (U : Submodule ℚ V) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  obtain ⟨z, hz1, hz⟩ := exists_goodWitness hn
  have hρz : ρ z ≠ 1 := fun h => hz1 (hρ (h.trans (map_one ρ).symm))
  have hbot : ∀ g, ∀ x ∈ (⊥ : Submodule ℚ V), ρ g x ∈ (⊥ : Submodule ℚ V) := fun g x hx => by
    rw [(Submodule.mem_bot ℚ).mp hx, map_zero]; exact Submodule.zero_mem _
  have htop : ∀ g, ∀ x ∈ (⊤ : Submodule ℚ V), ρ g x ∈ (⊤ : Submodule ℚ V) :=
    fun _ _ _ => Submodule.mem_top
  by_cases h1 : ∃ u ∈ U, ρ z u - u ∉ (⊥ : Submodule ℚ V)
  · have := hz V ρ ⊥ U bot_le hbot hU h1
    rw [finrank_bot, zero_add] at this
    right
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U) (by omega))
  · push Not at h1
    have hfixU : ∀ u ∈ U, ρ z u = u := fun u hu =>
      sub_eq_zero.mp ((Submodule.mem_bot ℚ).mp (h1 u hu))
    by_cases h2 : ∃ x ∈ (⊤ : Submodule ℚ V), ρ z x - x ∉ U
    · have := hz V ρ U ⊤ le_top hU htop h2
      rw [finrank_top] at this
      left
      exact Submodule.finrank_eq_zero.mp (by omega)
    · push Not at h2
      exfalso
      apply hρz
      ext x
      exact fix_of_unipotent (ρ z) (orderOf_pos z) (rho_pow_orderOf ρ z) U ⊤ hfixU h2 x
        Submodule.mem_top

end Witness

/-! ## Part 2. Alternating sign matrices -/

section ASMDefs

variable {k : ℕ}

/-- A row or column of an alternating sign matrix: every sum of an initial segment of entries
lies in `{0, 1}` and the total sum is `1`. Equivalently, the entries lie in `{-1, 0, 1}` and the
nonzero entries alternate `1, -1, 1, …, 1`. -/
def IsASMVec (v : Fin k → ℚ) : Prop :=
  (∀ j : Fin k, ∑ i ∈ Finset.Iic j, v i = 0 ∨ ∑ i ∈ Finset.Iic j, v i = 1) ∧ ∑ i, v i = 1

/-- Alternating sign matrix: every row and every column is an ASM vector. -/
def IsASM (M : Matrix (Fin k) (Fin k) ℚ) : Prop :=
  (∀ i, IsASMVec (M i)) ∧ ∀ j, IsASMVec (fun i => M i j)

/-- A singular alternating sign matrix (an element of `SA_k`). -/
def IsSingularASM (M : Matrix (Fin k) (Fin k) ℚ) : Prop := IsASM M ∧ M.det = 0

/-- `SA_k` contains a multiplicative group isomorphic to `G`: there is an injective
multiplicative map from `G` into the singular `k × k` ASMs. Its image is closed under matrix
multiplication and is a group (identity the image of `1`) isomorphic to `G`; conversely such a
group yields such a map. -/
def HasASMGroup (k : ℕ) (G : Type) [Group G] : Prop :=
  ∃ f : G →ₙ* Matrix (Fin k) (Fin k) ℚ, Function.Injective f ∧ ∀ g, IsSingularASM (f g)

lemma IsASM.transpose {M : Matrix (Fin k) (Fin k) ℚ} (h : IsASM M) : IsASM Mᵀ := ⟨h.2, h.1⟩

/-- The standard basis vector. -/
abbrev ev (i : Fin k) : Fin k → ℚ := Pi.single i 1

lemma ev_apply (i j : Fin k) : ev i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

lemma ev_injective : Function.Injective (ev : Fin k → Fin k → ℚ) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [hij] at this

lemma mulVec_ev (M : Matrix (Fin k) (Fin k) ℚ) (c r : Fin k) : (M *ᵥ ev c) r = M r c := by
  simp [Matrix.mulVec_single]

lemma sum_Iic_ev (a j : Fin k) : ∑ i ∈ Finset.Iic j, ev a i = if a ≤ j then 1 else 0 := by
  rw [Finset.sum_pi_single']
  simp only [Finset.mem_Iic]

lemma sum_Iic_eq (v : Fin k → ℚ) (j : Fin k) :
    ∑ i ∈ Finset.Iic j, v i = v j + ∑ i ∈ Finset.Iio j, v i := by
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]

lemma IsASMVec.sum_Iio {v : Fin k → ℚ} (hv : IsASMVec v) (j : Fin k) :
    ∑ i ∈ Finset.Iio j, v i = 0 ∨ ∑ i ∈ Finset.Iio j, v i = 1 := by
  by_cases hj : j.val = 0
  · left
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Iio, Fin.lt_def] at hi
    omega
  · have : Finset.Iio j = Finset.Iic ⟨j.val - 1, by omega⟩ := by
      ext i
      simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]
      omega
    rw [this]
    exact hv.1 _

lemma IsASMVec.entry {v : Fin k → ℚ} (hv : IsASMVec v) (j : Fin k) :
    v j = -1 ∨ v j = 0 ∨ v j = 1 := by
  have h1 := hv.1 j
  have h2 := hv.sum_Iio j
  rw [sum_Iic_eq] at h1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    first | (left; linarith) | (right; left; linarith) | (right; right; linarith)

lemma IsASMVec.prefix {v : Fin k → ℚ} (hv : IsASMVec v) {a : Fin k}
    (h : ∀ i < a, v i = 0) : v a = 0 ∨ v a = 1 := by
  have h1 := hv.1 a
  rwa [sum_Iic_eq, Finset.sum_eq_zero (fun i hi => h i (Finset.mem_Iio.mp hi)), add_zero] at h1

lemma IsASMVec.suffix {v : Fin k → ℚ} (hv : IsASMVec v) {b : Fin k}
    (h : ∀ i, b < i → v i = 0) : v b = 0 ∨ v b = 1 := by
  have htot : ∑ i ∈ Finset.Iic b, v i = 1 := by
    rw [← hv.2]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h i ?_
    rw [Finset.mem_Iic, not_le] at hi
    exact hi
  rw [sum_Iic_eq] at htot
  rcases hv.sum_Iio b with h2 | h2
  · right; linarith
  · left; linarith

lemma unit_of_01 {v : Fin k → ℚ} (h01 : ∀ i, v i = 0 ∨ v i = 1) (hs : ∑ i, v i = 1) :
    ∃ j, v = ev j := by
  classical
  have hsum : ∑ i, v i = ((Finset.univ.filter fun i => v i = 1).card : ℚ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h01 i with h | h <;> simp [h]
  rw [hs] at hsum
  have hc : (Finset.univ.filter fun i => v i = 1).card = 1 := by exact_mod_cast hsum.symm
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  refine ⟨j, funext fun i => ?_⟩
  have hi : i ∈ Finset.univ.filter (fun i => v i = 1) ↔ i = j := by
    rw [hj, Finset.mem_singleton]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_cases hij : i = j
  · subst hij
    rw [hi.mpr rfl, ev_apply, if_pos rfl]
  · rw [ev_apply, if_neg hij]
    rcases h01 i with h | h
    · exact h
    · exact absurd (hi.mp h) hij

/-- Initial-segment sums of a combination of basis vectors. -/
lemma sum_Iic_comb3 (a b c j : Fin k) :
    ∑ i ∈ Finset.Iic j, (ev a + ev b - ev c) i
      = (if a ≤ j then 1 else 0) + (if b ≤ j then 1 else 0) - (if c ≤ j then 1 else 0) := by
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_Iic_ev]

/-- In an ASM vector `e_a + e_x - e_y` with `a` before `x` and `y`, the `-1` comes first. -/
lemma alt3_left {a x y : Fin k} (hv : IsASMVec (ev a + ev x - ev y)) (hax : a < x)
    (_hay : a < y) (hxy : x ≠ y) : y < x := by
  by_contra h
  have hxy' : x < y := lt_of_le_of_ne (not_lt.mp h) hxy
  have := hv.1 x
  rw [sum_Iic_comb3, if_pos hax.le, if_pos le_rfl, if_neg (not_le.mpr hxy')] at this
  norm_num at this

/-- In an ASM vector `e_b + e_x - e_y` with `b` after `x` and `y`, the `-1` comes last. -/
lemma alt3_right {b x y : Fin k} (hv : IsASMVec (ev b + ev x - ev y)) (_hxb : x < b)
    (hyb : y < b) (hxy : x ≠ y) : x < y := by
  by_contra h
  have hyx : y < x := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hxy)
  have := hv.1 y
  rw [sum_Iic_comb3, if_neg (not_le.mpr hyb), if_neg (not_le.mpr hyx), if_pos le_rfl] at this
  norm_num at this

lemma IsASM.col_first {M : Matrix (Fin k) (Fin k) ℚ} (hM : IsASM M) (hk : 0 < k) :
    ∃ i, M *ᵥ ev ⟨0, hk⟩ = ev i := by
  apply unit_of_01
  · intro r
    rw [mulVec_ev]
    exact (hM.1 r).prefix fun i hi => absurd hi (by simp [Fin.lt_def])
  · simp only [mulVec_ev]
    exact (hM.2 _).2

lemma IsASM.col_last {M : Matrix (Fin k) (Fin k) ℚ} (hM : IsASM M) (hk : 0 < k) :
    ∃ i, M *ᵥ ev ⟨k - 1, by omega⟩ = ev i := by
  apply unit_of_01
  · intro r
    rw [mulVec_ev]
    exact (hM.1 r).suffix fun i hi => by
      have h1 : k - 1 < i.val := Fin.lt_def.mp hi
      have := i.isLt
      omega
  · simp only [mulVec_ev]
    exact (hM.2 _).2

end ASMDefs

/-! ## Part 3. Idempotent ASMs: Lemma 3.2 and Theorem 3.3 -/

section Idem

variable {k : ℕ}

/-- Index `i` is trivial for `E`: row `i` and column `i` are the `i`-th basis vector. -/
def Triv (E : Matrix (Fin k) (Fin k) ℚ) (i : Fin k) : Prop :=
  E i = ev i ∧ (fun r => E r i) = ev i

lemma triv_transpose {E : Matrix (Fin k) (Fin k) ℚ} {i : Fin k} : Triv Eᵀ i ↔ Triv E i :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The fixed space `{x | E x = x}`. -/
def fixV (E : Matrix (Fin k) (Fin k) ℚ) : Submodule ℚ (Fin k → ℚ) :=
  LinearMap.ker (E.mulVecLin - LinearMap.id)

lemma mem_fixV {E : Matrix (Fin k) (Fin k) ℚ} {x : Fin k → ℚ} : x ∈ fixV E ↔ E *ᵥ x = x := by
  simp [fixV, sub_eq_zero]

lemma range_eq_fixV {E : Matrix (Fin k) (Fin k) ℚ} (hE : E * E = E) :
    LinearMap.range E.mulVecLin = fixV E := by
  ext x
  rw [LinearMap.mem_range, mem_fixV]
  constructor
  · rintro ⟨y, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hE]
  · intro hx
    exact ⟨x, hx⟩

lemma rank_eq_finrank_fixV {E : Matrix (Fin k) (Fin k) ℚ} (hE : E * E = E) :
    E.rank = finrank ℚ (fixV E) := by
  rw [Matrix.rank, range_eq_fixV hE]

/-- The first nontrivial row is a unit row whose `1` is not to the left of the diagonal. -/
lemma first_row_unit {E : Matrix (Fin k) (Fin k) ℚ} (hA : IsASM E) {a : Fin k}
    (hlow : ∀ i < a, Triv E i) : ∃ j, E a = ev j ∧ a ≤ j := by
  have h01 : ∀ c, E a c = 0 ∨ E a c = 1 := by
    intro c
    by_cases hc : c < a
    · left
      have := congrFun (hlow c hc).2 a
      rw [this, ev_apply, if_neg (ne_of_gt hc)]
    · push Not at hc
      refine (hA.2 c).prefix fun i hi => ?_
      have := congrFun (hlow i hi).1 c
      rw [this, ev_apply, if_neg (ne_of_gt (lt_of_lt_of_le hi hc))]
  obtain ⟨j, hj⟩ := unit_of_01 h01 (hA.1 a).2
  refine ⟨j, hj, ?_⟩
  by_contra hja
  push Not at hja
  have := congrFun (hlow j hja).2 a
  rw [hj, ev_apply, if_pos rfl, ev_apply, if_neg (ne_of_gt hja)] at this
  exact one_ne_zero this

/-- The last nontrivial row is a unit row whose `1` is not to the right of the diagonal. -/
lemma last_row_unit {E : Matrix (Fin k) (Fin k) ℚ} (hA : IsASM E) {b : Fin k}
    (hhigh : ∀ i, b < i → Triv E i) : ∃ j, E b = ev j ∧ j ≤ b := by
  have h01 : ∀ c, E b c = 0 ∨ E b c = 1 := by
    intro c
    by_cases hc : b < c
    · left
      have := congrFun (hhigh c hc).2 b
      rw [this, ev_apply, if_neg (ne_of_lt hc)]
    · push Not at hc
      refine (hA.2 c).suffix fun i hi => ?_
      have := congrFun (hhigh i hi).1 c
      rw [this, ev_apply, if_neg (ne_of_lt (lt_of_le_of_lt hc hi))]
  obtain ⟨j, hj⟩ := unit_of_01 h01 (hA.1 b).2
  refine ⟨j, hj, ?_⟩
  by_contra hjb
  push Not at hjb
  have := congrFun (hhigh j hjb).2 b
  rw [hj, ev_apply, if_pos rfl, ev_apply, if_neg (ne_of_lt hjb)] at this
  exact one_ne_zero this

lemma mul_self_row {E : Matrix (Fin k) (Fin k) ℚ} {r j : Fin k} (hr : E r = ev j) (c : Fin k) :
    (E * E) r c = E j c := by
  simp [Matrix.mul_apply, hr, ev_apply]

/-- Structure at the two extreme nontrivial indices `a < b`: rows `a` and `b` are unit rows
`e_{j₁}`, `e_{j₂}` with `a < j₁, j₂ < b`. -/
lemma idem_ends {E : Matrix (Fin k) (Fin k) ℚ} (hA : IsASM E) (hE : E * E = E) {a b : Fin k}
    (ha : ¬Triv E a) (hb : ¬Triv E b) (hN : ∀ i, ¬Triv E i → a ≤ i ∧ i ≤ b) :
    ∃ j₁ j₂, a < j₁ ∧ j₁ < b ∧ a < j₂ ∧ j₂ < b ∧ E a = ev j₁ ∧ E b = ev j₂ := by
  have hlow : ∀ i < a, Triv E i := fun i hi => by
    by_contra h; exact absurd (hN i h).1 (not_le.mpr hi)
  have hhigh : ∀ i, b < i → Triv E i := fun i hi => by
    by_contra h; exact absurd (hN i h).2 (not_le.mpr hi)
  have hlowT : ∀ i < a, Triv Eᵀ i := fun i hi => triv_transpose.mpr (hlow i hi)
  have hhighT : ∀ i, b < i → Triv Eᵀ i := fun i hi => triv_transpose.mpr (hhigh i hi)
  obtain ⟨j₁, hj₁, haj₁⟩ := first_row_unit hA hlow
  obtain ⟨j₂, hj₂, hj₂b⟩ := last_row_unit hA hhigh
  obtain ⟨i₁, hi₁, hai₁⟩ := first_row_unit hA.transpose hlowT
  obtain ⟨i₂, hi₂, hi₂b⟩ := last_row_unit hA.transpose hhighT
  -- `Eᵀ a = column a of E`
  have hcolA : ∀ r, E r a = ev i₁ r := fun r => congrFun hi₁ r
  have hcolB : ∀ r, E r b = ev i₂ r := fun r => congrFun hi₂ r
  have hj₁a : j₁ ≠ a := by
    rintro rfl
    apply ha
    have h1 : E j₁ j₁ = 1 := by rw [hj₁, ev_apply, if_pos rfl]
    rw [hcolA, ev_apply] at h1
    split_ifs at h1 with h
    · subst h
      exact ⟨hj₁, funext fun r => hcolA r⟩
    · norm_num at h1
  have hj₂b' : j₂ ≠ b := by
    rintro rfl
    apply hb
    have h1 : E j₂ j₂ = 1 := by rw [hj₂, ev_apply, if_pos rfl]
    rw [hcolB, ev_apply] at h1
    split_ifs at h1 with h
    · subst h
      exact ⟨hj₂, funext fun r => hcolB r⟩
    · norm_num at h1
  -- `j₁` and `j₂` are nontrivial
  have hj₁N : ¬Triv E j₁ := by
    intro h
    have := congrFun h.2 a
    rw [hj₁, ev_apply, if_pos rfl, ev_apply, if_neg (Ne.symm hj₁a)] at this
    exact one_ne_zero this
  have hj₂N : ¬Triv E j₂ := by
    intro h
    have := congrFun h.2 b
    rw [hj₂, ev_apply, if_pos rfl, ev_apply, if_neg (Ne.symm hj₂b')] at this
    exact one_ne_zero this
  have haj₁' : a < j₁ := lt_of_le_of_ne haj₁ (Ne.symm hj₁a)
  have hj₂b'' : j₂ < b := lt_of_le_of_ne hj₂b hj₂b'
  have hab : a < b := lt_of_lt_of_le haj₁' (hN j₁ hj₁N).2
  -- corners
  have hj₁b : j₁ ≠ b := by
    rintro rfl
    have h1 := mul_self_row hj₁ j₁
    rw [hE, hj₁, ev_apply, if_pos rfl] at h1
    rw [hcolB, ev_apply] at h1
    split_ifs at h1 with h
    · subst h
      have := hcolB a
      rw [hj₁, ev_apply, if_pos rfl, ev_apply, if_neg (ne_of_lt hab)] at this
      exact one_ne_zero this
    · norm_num at h1
  have hj₂a : j₂ ≠ a := by
    rintro rfl
    have h1 := mul_self_row hj₂ j₂
    rw [hE, hj₂, ev_apply, if_pos rfl] at h1
    rw [hcolA, ev_apply] at h1
    split_ifs at h1 with h
    · subst h
      have := hcolA b
      rw [hj₂, ev_apply, if_pos rfl, ev_apply, if_neg (ne_of_gt hab)] at this
      exact one_ne_zero this
    · norm_num at h1
  exact ⟨j₁, j₂, haj₁', lt_of_le_of_ne (hN j₁ hj₁N).2 hj₁b,
    lt_of_le_of_ne (hN j₂ hj₂N).1 (Ne.symm hj₂a), hj₂b'', hj₁, hj₂⟩

/-- The subspace `{x | x a = x j₁, x b = x j₂}`. -/
def Kspace (a j₁ b j₂ : Fin k) : Submodule ℚ (Fin k → ℚ) :=
  LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin k => ℚ) a - LinearMap.proj j₁) ⊓
    LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin k => ℚ) b - LinearMap.proj j₂)

lemma mem_Kspace {a j₁ b j₂ : Fin k} {x : Fin k → ℚ} :
    x ∈ Kspace a j₁ b j₂ ↔ x a = x j₁ ∧ x b = x j₂ := by
  simp [Kspace, sub_eq_zero]

lemma finrank_Kspace_add_two {a j₁ b j₂ : Fin k} (hab : a ≠ b) (h1a : j₁ ≠ a) (h1b : j₁ ≠ b)
    (h2a : j₂ ≠ a) (h2b : j₂ ≠ b) : finrank ℚ (Kspace a j₁ b j₂) + 2 ≤ k := by
  set S := Submodule.span ℚ (Set.range ![ev a, ev b])
  have hli : LinearIndependent ℚ ![ev a, ev b] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrFun hst a
    have h2 := congrFun hst b
    simp [hab, Ne.symm hab] at h1 h2
    exact ⟨h1, h2⟩
  have hS : finrank ℚ S = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hinf : Kspace a j₁ b j₂ ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, mem_Kspace] at hx
    obtain ⟨⟨hx1, hx2⟩, hxS⟩ := hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hxS
    simp [Fin.sum_univ_two, hab, Ne.symm hab, h1a, h1b, h2a, h2b] at hx1 hx2
    rw [Submodule.mem_bot]
    simp [Fin.sum_univ_two, hx1, hx2]
  have := Submodule.finrank_sup_add_finrank_inf_eq (Kspace a j₁ b j₂) S
  rw [hinf, finrank_bot, add_zero, hS] at this
  have hle := Submodule.finrank_le (Kspace a j₁ b j₂ ⊔ S)
  rw [Module.finrank_fin_fun] at hle
  omega

/-- The nontrivial indices of an idempotent ASM `E ≠ 1`, and the two-sided structure. -/
lemma idem_setup {E : Matrix (Fin k) (Fin k) ℚ} (hA : IsASM E) (hE : E * E = E) (h1 : E ≠ 1) :
    ∃ a b j₁ j₂ i₁ i₂ : Fin k, a < j₁ ∧ j₁ < b ∧ a < j₂ ∧ j₂ < b ∧ E a = ev j₁ ∧
      E b = ev j₂ ∧ a < i₁ ∧ i₁ < b ∧ a < i₂ ∧ i₂ < b ∧ (fun r => E r a) = ev i₁ ∧
      (fun r => E r b) = ev i₂ ∧ (∀ i, ¬Triv E i → a ≤ i ∧ i ≤ b) := by
  classical
  have hne : (Finset.univ.filter fun i => ¬Triv E i).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    apply h1
    ext i j
    have := congrFun (not_not.mp (hcon (Finset.mem_univ i))).1 j
    rw [this, ev_apply, Matrix.one_apply]
    simp only [eq_comm]
  set N := Finset.univ.filter fun i => ¬Triv E i
  set a := N.min' hne
  set b := N.max' hne
  have ha : ¬Triv E a := (Finset.mem_filter.mp (N.min'_mem hne)).2
  have hb : ¬Triv E b := (Finset.mem_filter.mp (N.max'_mem hne)).2
  have hN : ∀ i, ¬Triv E i → a ≤ i ∧ i ≤ b := fun i hi =>
    ⟨N.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      N.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩
  obtain ⟨j₁, j₂, h1, h2, h3, h4, h5, h6⟩ := idem_ends hA hE ha hb hN
  have hET : Eᵀ * Eᵀ = Eᵀ := by rw [← Matrix.transpose_mul, hE]
  obtain ⟨i₁, i₂, g1, g2, g3, g4, g5, g6⟩ := idem_ends hA.transpose hET
    (fun h => ha (triv_transpose.mp h)) (fun h => hb (triv_transpose.mp h))
    (fun i hi => hN i (fun h => hi (triv_transpose.mpr h)))
  exact ⟨a, b, j₁, j₂, i₁, i₂, h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5, g6, hN⟩

/-- **Lemma 3.2** of O'Brien–Quinlan: an idempotent ASM `E ≠ 1` has nullity at least two. -/
theorem idem_nullity_two {E : Matrix (Fin k) (Fin k) ℚ} (hA : IsASM E) (hE : E * E = E)
    (h1 : E ≠ 1) : finrank ℚ (fixV E) + 2 ≤ k := by
  obtain ⟨a, b, j₁, j₂, i₁, i₂, h1, h2, h3, h4, h5, h6, -⟩ := idem_setup hA hE h1
  have hle : fixV E ≤ Kspace a j₁ b j₂ := by
    intro x hx
    rw [mem_fixV] at hx
    rw [mem_Kspace]
    constructor
    · conv_lhs => rw [← hx]
      simp [Matrix.mulVec, dotProduct, h5, ev_apply]
    · conv_lhs => rw [← hx]
      simp [Matrix.mulVec, dotProduct, h6, ev_apply]
  have := finrank_Kspace_add_two (ne_of_lt (h1.trans h2)) (ne_of_gt h1) (ne_of_lt h2)
    (ne_of_gt h3) (ne_of_lt h4)
  have := Submodule.finrank_mono hle
  omega

/-- `E₁` of O'Brien–Quinlan placed at positions `s₁ < s₂ < s₃ < s₄ < s₅`, identity elsewhere,
given by its columns: column `s₁` is `e_{s₄}`, column `s₅` is `e_{s₂}`, column `s₃` is
`e_{s₁} - e_{s₂} + e_{s₃} - e_{s₄} + e_{s₅}`, every other column `c` is `e_c`. -/
def E1col (s₁ s₂ s₃ s₄ s₅ c : Fin k) : Fin k → ℚ :=
  if c = s₁ then ev s₄ else if c = s₅ then ev s₂
  else if c = s₃ then ev s₁ - ev s₂ + ev s₃ - ev s₄ + ev s₅ else ev c

def E1ext (s₁ s₂ s₃ s₄ s₅ : Fin k) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun r c => E1col s₁ s₂ s₃ s₄ s₅ c r

lemma E1ext_mulVec_ev (s₁ s₂ s₃ s₄ s₅ c : Fin k) :
    E1ext s₁ s₂ s₃ s₄ s₅ *ᵥ ev c = E1col s₁ s₂ s₃ s₄ s₅ c := by
  funext r
  rw [mulVec_ev]
  rfl

/-- Core of Theorem 3.3: when both extreme rows have their `1` in the same column `j`. -/
lemma case_same_j {E : Matrix (Fin k) (Fin k) ℚ} (hA : IsASM E) {a b j i₁ i₂ : Fin k}
    (haj : a < j) (hjb : j < b) (hai₁ : a < i₁) (hi₁b : i₁ < b) (hai₂ : a < i₂) (hi₂b : i₂ < b)
    (hcA : (fun r => E r a) = ev i₁) (hcB : (fun r => E r b) = ev i₂)
    (hji₁ : j ≠ i₁) (hji₂ : j ≠ i₂)
    (hfix : ∀ x : Fin k → ℚ, x a = x j → x b = x j → E *ᵥ x = x) :
    a < i₂ ∧ i₂ < j ∧ j < i₁ ∧ i₁ < b ∧ E = E1ext a i₂ j i₁ b := by
  have hab : a ≠ b := ne_of_lt (haj.trans hjb)
  have haj' := ne_of_lt haj
  have hjb' := ne_of_lt hjb
  have hai₁' := ne_of_lt hai₁
  have hai₂' := ne_of_lt hai₂
  have hi₁b' := ne_of_lt hi₁b
  have hi₂b' := ne_of_lt hi₂b
  have hcol : ∀ c, E *ᵥ ev c = fun r => E r c := fun c => funext fun r => mulVec_ev E c r
  -- columns away from `a, b, j` are fixed
  have hother : ∀ c, c ≠ a → c ≠ b → c ≠ j → (fun r => E r c) = ev c := by
    intro c hca hcb hcj
    rw [← hcol]
    apply hfix
    · simp [Ne.symm hca, Ne.symm hcj]
    · simp [Ne.symm hcb, Ne.symm hcj]
  -- column `j`
  have hcJ : (fun r => E r j) = ev a + ev b + ev j - ev i₁ - ev i₂ := by
    have := hfix (ev a + ev b + ev j) (by simp [haj', hab, hjb'])
      (by simp [hjb', Ne.symm hab, Ne.symm hjb', Ne.symm haj'])
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hcol, hcol, hcol, hcA, hcB] at this
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    rw [← this]
    abel
  have hi₁₂ : i₁ ≠ i₂ := by
    intro h
    have := (hA.2 j).entry i₁
    have hv := congrFun hcJ i₁
    rw [hv] at this
    simp [h, Ne.symm hai₂', hi₂b', Ne.symm hji₂] at this
    all_goals norm_num at this
  -- row `i₁`
  have hrow : E i₁ = ev a + ev i₁ - ev j := by
    funext c
    by_cases hca : c = a
    · subst hca
      have := congrFun hcA i₁
      rw [this]
      simp [hai₁', haj']
    by_cases hcb : c = b
    · subst hcb
      have := congrFun hcB i₁
      rw [this]
      simp [hi₁₂, hca, Ne.symm hi₁b', Ne.symm hjb']
    by_cases hcj : c = j
    · subst hcj
      have := congrFun hcJ i₁
      rw [this]
      simp [Ne.symm hai₁', hi₁b', Ne.symm hji₁, hi₁₂, hca]
    · have := congrFun (hother c hca hcb hcj) i₁
      rw [this]
      by_cases hci : c = i₁
      · subst hci; simp [hca, hcj]
      · simp [hca, hcj, Ne.symm hci, hci]
  have hji : j < i₁ := by
    have hv := hA.1 i₁
    rw [hrow] at hv
    exact alt3_left hv hai₁ haj (Ne.symm hji₁)
  have hij : i₂ < j := by
    have hv := hA.2 j
    rw [hcJ] at hv
    by_contra h
    have h' : j < i₂ := lt_of_le_of_ne (not_lt.mp h) hji₂
    have := hv.1 j
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_Iic_ev, if_pos haj.le, if_neg (not_le.mpr hjb), if_pos le_rfl,
      if_neg (not_le.mpr hji), if_neg (not_le.mpr h')] at this
    norm_num at this
  refine ⟨hai₂, hij, hji, hi₁b, ?_⟩
  ext r c
  show E r c = E1col a i₂ j i₁ b c r
  unfold E1col
  by_cases hca : c = a
  · subst hca; rw [if_pos rfl]; exact congrFun hcA r
  rw [if_neg hca]
  by_cases hcb : c = b
  · subst hcb; rw [if_pos rfl]; exact congrFun hcB r
  rw [if_neg hcb]
  by_cases hcj : c = j
  · subst hcj
    rw [if_pos rfl]
    have := congrFun hcJ r
    rw [this]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [if_neg hcj]
  exact congrFun (hother c hca hcb hcj) r

/-- When the extreme rows have their `1`s in different columns, the extreme columns have their
`1`s in the same row. -/
lemma i_eq_of_j_ne {E : Matrix (Fin k) (Fin k) ℚ} (hA : IsASM E) {a b j₁ j₂ i₁ i₂ : Fin k}
    (haj₁ : a < j₁) (hj₁b : j₁ < b) (haj₂ : a < j₂) (hj₂b : j₂ < b) (hai₁ : a < i₁)
    (hi₁b : i₁ < b) (hai₂ : a < i₂) (hi₂b : i₂ < b)
    (hcA : (fun r => E r a) = ev i₁) (hcB : (fun r => E r b) = ev i₂)
    (hd11 : j₁ ≠ i₁) (hd12 : j₁ ≠ i₂) (hd21 : j₂ ≠ i₁) (hd22 : j₂ ≠ i₂) (hj : j₁ ≠ j₂)
    (hfix : ∀ x : Fin k → ℚ, x a = x j₁ → x b = x j₂ → E *ᵥ x = x) : i₁ = i₂ := by
  by_contra hi
  have hab : a ≠ b := ne_of_lt (haj₁.trans hj₁b)
  have hcol : ∀ c, E *ᵥ ev c = fun r => E r c := fun c => funext fun r => mulVec_ev E c r
  have hcJ1 : (fun r => E r j₁) = ev a + ev j₁ - ev i₁ := by
    have := hfix (ev a + ev j₁)
      (by simp [ne_of_lt haj₁, Ne.symm (ne_of_lt haj₁)])
      (by simp [Ne.symm hab, ne_of_gt hj₁b, Ne.symm hj, ne_of_gt haj₂])
    rw [Matrix.mulVec_add, hcol, hcol, hcA] at this
    rw [eq_sub_iff_add_eq, ← this]
    abel
  have hrow : E i₁ = ev a + ev i₁ - ev j₁ := by
    have hother : ∀ c, c ≠ a → c ≠ b → c ≠ j₁ → c ≠ j₂ → (fun r => E r c) = ev c := by
      intro c hca hcb hc1 hc2
      rw [← hcol]
      apply hfix
      · simp [Ne.symm hca, Ne.symm hc1]
      · simp [Ne.symm hcb, Ne.symm hc2]
    have hcJ2 : (fun r => E r j₂) = ev b + ev j₂ - ev i₂ := by
      have := hfix (ev b + ev j₂)
        (by simp [hab, ne_of_lt haj₂, hj, ne_of_lt hj₁b])
        (by simp [ne_of_lt hj₂b, Ne.symm (ne_of_lt hj₂b)])
      rw [Matrix.mulVec_add, hcol, hcol, hcB] at this
      rw [eq_sub_iff_add_eq, ← this]
      abel
    funext c
    by_cases hca : c = a
    · subst hca
      have := congrFun hcA i₁
      rw [this]
      simp [ne_of_gt hai₁, ne_of_lt haj₁]
    by_cases hcb : c = b
    · subst hcb
      have := congrFun hcB i₁
      rw [this]
      simp [hi, hca, ne_of_lt hi₁b, ne_of_lt hj₁b]
    by_cases hc1 : c = j₁
    · subst hc1
      have := congrFun hcJ1 i₁
      rw [this]
      simp [ne_of_gt hai₁, Ne.symm hd11, hca]
    by_cases hc2 : c = j₂
    · subst hc2
      have := congrFun hcJ2 i₁
      rw [this]
      simp [ne_of_lt hi₁b, Ne.symm hd21, hi, hca, hc1]
    · have := congrFun (hother c hca hcb hc1 hc2) i₁
      rw [this]
      by_cases hci : c = i₁
      · subst hci; simp [hca, hc1]
      · simp [hca, hc1, Ne.symm hci, hci]
  have h1 : j₁ < i₁ := alt3_left (by rw [← hrow]; exact hA.1 i₁) hai₁ haj₁ (Ne.symm hd11)
  have h2 : i₁ < j₁ := by
    have hv := hA.2 j₁
    rw [hcJ1] at hv
    exact alt3_left hv haj₁ hai₁ hd11
  exact absurd (h1.trans h2) (lt_irrefl _)

/-- From nullity two, the fixed space is exactly `Kspace`. -/
lemma fix_of_nullity_two {E : Matrix (Fin k) (Fin k) ℚ}
    (hr : finrank ℚ (fixV E) + 2 = k) {a j₁ b j₂ : Fin k} (hab : a ≠ b) (h1a : j₁ ≠ a)
    (h1b : j₁ ≠ b) (h2a : j₂ ≠ a) (h2b : j₂ ≠ b) (hra : E a = ev j₁) (hrb : E b = ev j₂) :
    ∀ x : Fin k → ℚ, x a = x j₁ → x b = x j₂ → E *ᵥ x = x := by
  have hle : fixV E ≤ Kspace a j₁ b j₂ := by
    intro x hx
    rw [mem_fixV] at hx
    rw [mem_Kspace]
    constructor
    · conv_lhs => rw [← hx]
      simp [Matrix.mulVec, dotProduct, hra, ev_apply]
    · conv_lhs => rw [← hx]
      simp [Matrix.mulVec, dotProduct, hrb, ev_apply]
  have hK := finrank_Kspace_add_two hab h1a h1b h2a h2b
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  intro x hxa hxb
  have hx : x ∈ fixV E := by rw [heq, mem_Kspace]; exact ⟨hxa, hxb⟩
  exact mem_fixV.mp hx

/-- **Theorem 3.3** of O'Brien–Quinlan (reproved): every idempotent ASM of nullity two is `E₁`
or `E₁ᵀ` placed at five increasing positions, with the identity elsewhere. -/
theorem nullity_two_idempotent_asm {E : Matrix (Fin k) (Fin k) ℚ} (hA : IsASM E)
    (hE : E * E = E) (hr : E.rank + 2 = k) :
    ∃ s₁ s₂ s₃ s₄ s₅ : Fin k, s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₄ ∧ s₄ < s₅ ∧
      (E = E1ext s₁ s₂ s₃ s₄ s₅ ∨ Eᵀ = E1ext s₁ s₂ s₃ s₄ s₅) := by
  have h1 : E ≠ 1 := by
    rintro rfl
    rw [Matrix.rank_one, Fintype.card_fin] at hr
    omega
  obtain ⟨a, b, j₁, j₂, i₁, i₂, haj₁, hj₁b, haj₂, hj₂b, hra, hrb, hai₁, hi₁b, hai₂, hi₂b,
    hcA, hcB, hN⟩ := idem_setup hA hE h1
  have hab : a ≠ b := ne_of_lt (haj₁.trans hj₁b)
  have hET : Eᵀ * Eᵀ = Eᵀ := by rw [← Matrix.transpose_mul, hE]
  have hrE : finrank ℚ (fixV E) + 2 = k := by rw [← rank_eq_finrank_fixV hE]; exact hr
  have hrT : finrank ℚ (fixV Eᵀ) + 2 = k := by
    rw [← rank_eq_finrank_fixV hET, Matrix.rank_transpose]; exact hr
  have hfix := fix_of_nullity_two hrE hab (ne_of_gt haj₁) (ne_of_lt hj₁b) (ne_of_gt haj₂)
    (ne_of_lt hj₂b) hra hrb
  have hfixT := fix_of_nullity_two hrT hab (ne_of_gt hai₁) (ne_of_lt hi₁b) (ne_of_gt hai₂)
    (ne_of_lt hi₂b) hcA hcB
  -- disjointness of `{i₁, i₂}` and `{j₁, j₂}` from `E² = E` at the four corners
  have hEaa : E a a = 0 := by rw [hra, ev_apply, if_neg (ne_of_lt haj₁)]
  have hEab : E a b = 0 := by rw [hra, ev_apply, if_neg (ne_of_gt hj₁b)]
  have hEba : E b a = 0 := by rw [hrb, ev_apply, if_neg (ne_of_lt haj₂)]
  have hEbb : E b b = 0 := by rw [hrb, ev_apply, if_neg (ne_of_gt hj₂b)]
  have hcorner : ∀ {r j c i : Fin k}, E r = ev j → (fun r => E r c) = ev i → E r c = 0 →
      j ≠ i := by
    intro r j c i hr' hc hz hji
    have h3 := mul_self_row hr' c
    rw [hE, hz] at h3
    have h2 : E j c = 1 := by
      have := congrFun hc j
      rw [this, ev_apply, if_pos hji]
    rw [h2] at h3
    exact zero_ne_one h3
  have hd11 := hcorner hra hcA hEaa
  have hd12 := hcorner hra hcB hEab
  have hd21 := hcorner hrb hcA hEba
  have hd22 := hcorner hrb hcB hEbb
  by_cases hj : j₁ = j₂
  · subst hj
    obtain ⟨o1, o2, o3, o4, hEq⟩ := case_same_j hA haj₁ hj₁b hai₁ hi₁b hai₂ hi₂b hcA hcB
      hd11 hd12 (fun x h1 h2 => hfix x h1 h2)
    exact ⟨_, _, _, _, _, o1, o2, o3, o4, Or.inl hEq⟩
  · have hi := i_eq_of_j_ne hA haj₁ hj₁b haj₂ hj₂b hai₁ hi₁b hai₂ hi₂b hcA hcB hd11 hd12 hd21
      hd22 hj hfix
    subst hi
    obtain ⟨o1, o2, o3, o4, hEq⟩ := case_same_j hA.transpose hai₁ hi₁b haj₁ hj₁b haj₂ hj₂b
      hra hrb (Ne.symm hd11) (Ne.symm hd21) (fun x h1 h2 => hfixT x h1 h2)
    exact ⟨_, _, _, _, _, o1, o2, o3, o4, Or.inr hEq⟩

end Idem

/-! ## Part 4. Groups of singular ASMs -/

section Machinery

variable {G : Type} [Group G] {k : ℕ}

/-- An injective multiplicative map into `k × k` ASMs whose identity element is singular. -/
structure Valid (f : G →ₙ* Matrix (Fin k) (Fin k) ℚ) : Prop where
  inj : Function.Injective f
  asm : ∀ g, IsASM (f g)
  det : (f 1).det = 0

variable {f : G →ₙ* Matrix (Fin k) (Fin k) ℚ}

lemma f_one_mul (g : G) : f 1 * f g = f g := by rw [← map_mul, one_mul]

lemma f_mul_one (g : G) : f g * f 1 = f g := by rw [← map_mul, mul_one]

lemma f_idem : f 1 * f 1 = f 1 := f_one_mul 1

lemma f_inv_mul (g : G) : f g⁻¹ * f g = f 1 := by rw [← map_mul, inv_mul_cancel]

lemma Valid.k_pos (hv : Valid f) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · have := hv.det
    rw [Matrix.det_fin_zero] at this
    exact absurd this one_ne_zero
  · exact h

lemma Valid.ne_one (hv : Valid f) : f 1 ≠ 1 := fun h => by
  have := hv.det
  rw [h, Matrix.det_one] at this
  exact one_ne_zero this

variable (f) in
/-- The faithful representation of `G` on the fixed space of the identity element. -/
def repV : G →* Module.End ℚ (fixV (f 1)) where
  toFun g := (f g).mulVecLin.restrict (fun x _ => by
    rw [mem_fixV, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, f_one_mul])
  map_one' := LinearMap.ext fun x => Subtype.ext (mem_fixV.mp x.2)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by
    show f (g * h) *ᵥ (x : Fin k → ℚ) = f g *ᵥ (f h *ᵥ (x : Fin k → ℚ))
    rw [Matrix.mulVec_mulVec, map_mul])

lemma repV_apply (g : G) (x : fixV (f 1)) : (repV f g x : Fin k → ℚ) = f g *ᵥ x := rfl

lemma matrix_ext_col {M N : Matrix (Fin k) (Fin k) ℚ} (h : ∀ c, M *ᵥ ev c = N *ᵥ ev c) :
    M = N := by
  ext r c
  have := congrFun (h c) r
  rwa [mulVec_ev, mulVec_ev] at this

lemma repV_injective (hv : Valid f) : Function.Injective (repV f) := by
  intro g h hgh
  apply hv.inj
  have key : ∀ y, f g *ᵥ y = f h *ᵥ y := by
    intro y
    have hy : f 1 *ᵥ y ∈ fixV (f 1) := by rw [mem_fixV, Matrix.mulVec_mulVec, f_idem]
    have := congrArg Subtype.val (LinearMap.congr_fun hgh ⟨_, hy⟩)
    rw [repV_apply, repV_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f_mul_one,
      f_mul_one] at this
    exact this
  exact matrix_ext_col fun c => key (ev c)

/-- The all-ones vector. -/
def ones : Fin k → ℚ := fun _ => 1

lemma mulVec_ones {M : Matrix (Fin k) (Fin k) ℚ} (hM : IsASM M) : M *ᵥ ones = ones := by
  funext r
  simp only [Matrix.mulVec, dotProduct, ones, mul_one]
  exact (hM.1 r).2

variable (f) in
/-- The indices `c` such that column `c` of every group element is a unit vector and column
`c` of the identity is `e_c`. -/
noncomputable def Cpp : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun c => (∀ g, ∃ i, f g *ᵥ ev c = ev i) ∧ f 1 *ᵥ ev c = ev c

lemma mem_Cpp {c : Fin k} :
    c ∈ Cpp f ↔ (∀ g, ∃ i, f g *ᵥ ev c = ev i) ∧ f 1 *ᵥ ev c = ev c := by
  unfold Cpp
  simp

variable (f) in
/-- Position of the `1` in a unit column. -/
noncomputable def gam (g : G) (c : Fin k) : Fin k := by
  classical
  exact if h : ∃ i, f g *ᵥ ev c = ev i then h.choose else c

lemma gam_eq {g : G} {c i : Fin k} (h : f g *ᵥ ev c = ev i) : gam f g c = i := by
  have hex : ∃ i, f g *ᵥ ev c = ev i := ⟨i, h⟩
  unfold gam
  rw [dif_pos hex]
  exact ev_injective (hex.choose_spec.symm.trans h)

lemma gam_spec {g : G} {c : Fin k} (hc : c ∈ Cpp f) : f g *ᵥ ev c = ev (gam f g c) := by
  obtain ⟨i, hi⟩ := (mem_Cpp.mp hc).1 g
  rw [gam_eq hi]
  exact hi

lemma gam_mem {g : G} {c : Fin k} (hc : c ∈ Cpp f) : gam f g c ∈ Cpp f := by
  rw [mem_Cpp]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (mem_Cpp.mp hc).1 (h * g)
    refine ⟨i, ?_⟩
    rw [← gam_spec hc, Matrix.mulVec_mulVec, ← map_mul, hi]
  · rw [← gam_spec hc, Matrix.mulVec_mulVec, f_one_mul]

lemma gam_inv {g : G} {c : Fin k} (hc : c ∈ Cpp f) : gam f g⁻¹ (gam f g c) = c := by
  apply gam_eq
  rw [← gam_spec hc, Matrix.mulVec_mulVec, f_inv_mul, (mem_Cpp.mp hc).2]

lemma gam_inv' {g : G} {c : Fin k} (hc : c ∈ Cpp f) : gam f g (gam f g⁻¹ c) = c := by
  have := gam_inv (f := f) (g := g⁻¹) hc
  rwa [inv_inv] at this

lemma mem_Cpp_of_col {c : Fin k} (hc : ∀ g, ∃ i, f g *ᵥ ev c = ev i) :
    ∃ i ∈ Cpp f, f 1 *ᵥ ev c = ev i := by
  obtain ⟨i, hi⟩ := hc 1
  refine ⟨i, mem_Cpp.mpr ⟨fun g => ?_, ?_⟩, hi⟩
  · obtain ⟨j, hj⟩ := hc g
    exact ⟨j, by rw [← hi, Matrix.mulVec_mulVec, f_mul_one, hj]⟩
  · rw [← hi, Matrix.mulVec_mulVec, f_idem]

lemma Cpp_nonempty (hv : Valid f) : (Cpp f).Nonempty := by
  obtain ⟨i, hi, -⟩ := mem_Cpp_of_col (f := f) fun g => (hv.asm g).col_first hv.k_pos
  exact ⟨i, hi⟩

lemma Cpp_ne_univ (hv : Valid f) : ∃ r, r ∉ Cpp f := by
  by_contra h
  push Not at h
  apply hv.ne_one
  ext i j
  have := congrFun (mem_Cpp.mp (h j)).2 i
  rw [mulVec_ev] at this
  rw [this, ev_apply, Matrix.one_apply]

variable (f) in
/-- The indicator vector of `Cpp f`. -/
noncomputable def tvec : Fin k → ℚ := ∑ c ∈ Cpp f, ev c

lemma tvec_apply (r : Fin k) : tvec f r = if r ∈ Cpp f then 1 else 0 := by
  simp [tvec, Finset.sum_apply, ev_apply]

lemma mulVec_tvec (g : G) : f g *ᵥ tvec f = tvec f := by
  unfold tvec
  rw [Matrix.mulVec_sum, Finset.sum_congr rfl fun c hc => gam_spec (g := g) hc]
  refine Finset.sum_nbij (gam f g) (fun c hc => gam_mem hc) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    calc a = gam f g⁻¹ (gam f g a) := (gam_inv ha).symm
      _ = gam f g⁻¹ (gam f g b) := by rw [hab]
      _ = b := gam_inv hb
  · intro b hb
    exact ⟨gam f g⁻¹ b, gam_mem hb, gam_inv' hb⟩

lemma ones_mem (hv : Valid f) : ones ∈ fixV (f 1) := mem_fixV.mpr (mulVec_ones (hv.asm 1))

lemma tvec_mem : tvec f ∈ fixV (f 1) := mem_fixV.mpr (mulVec_tvec 1)

lemma ev_mem {c : Fin k} (hc : c ∈ Cpp f) : ev c ∈ fixV (f 1) := mem_fixV.mpr (mem_Cpp.mp hc).2

variable (f) in
/-- The span of the two fixed vectors `ones` and `tvec`. -/
def Fsp (hv : Valid f) : Submodule ℚ (fixV (f 1)) :=
  Submodule.span ℚ (Set.range ![⟨ones, ones_mem hv⟩, ⟨tvec f, tvec_mem⟩])

lemma Fsp_fixed (hv : Valid f) (g : G) : ∀ x ∈ Fsp f hv, repV f g x = x := by
  intro x hx
  have hle : Fsp f hv ≤ LinearMap.ker (repV f g - 1) := by
    rw [Fsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero]
    apply Subtype.ext
    rw [repV_apply]
    fin_cases i
    · show f g *ᵥ ones = ones
      exact mulVec_ones (hv.asm g)
    · show f g *ᵥ tvec f = tvec f
      exact mulVec_tvec g
  have := hle hx
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this

lemma finrank_Fsp (hv : Valid f) : finrank ℚ (Fsp f hv) = 2 := by
  obtain ⟨r₀, hr₀⟩ := Cpp_ne_univ hv
  obtain ⟨c₀, hc₀⟩ := Cpp_nonempty hv
  rw [Fsp, finrank_span_eq_card, Fintype.card_fin]
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 : s • ones + t • tvec f = 0 := by
    have := congrArg Subtype.val hst
    simpa using this
  have h1 := congrFun h0 r₀
  have h2 := congrFun h0 c₀
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, tvec_apply, if_neg hr₀,
    if_pos hc₀, Pi.zero_apply, mul_one, mul_zero, add_zero] at h1 h2
  constructor <;> linarith

lemma Fsp_inv (hv : Valid f) : ∀ g, ∀ x ∈ Fsp f hv, repV f g x ∈ Fsp f hv := fun g x hx => by
  rw [Fsp_fixed hv g x hx]
  exact hx

lemma faithful_quotient [Fintype G] (hv : Valid f) :
    ∃ ρ : G →* Module.End ℚ (fixV (f 1) ⧸ Fsp f hv), Function.Injective ρ ∧
      finrank ℚ (fixV (f 1) ⧸ Fsp f hv) + 2 = finrank ℚ (fixV (f 1)) := by
  refine ⟨quotRep (repV f) _ (Fsp_inv hv), ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    have hall : ∀ x, repV f g x - x ∈ Fsp f hv := by
      intro x
      have := LinearMap.congr_fun hg (Submodule.Quotient.mk x)
      rwa [quotRep_mk, Module.End.one_apply, Submodule.Quotient.eq] at this
    have h1 : repV f g = 1 := LinearMap.ext fun x =>
      fix_of_unipotent (repV f g) (orderOf_pos g)
        (by rw [← map_pow, pow_orderOf_eq_one]; exact (repV f).map_one) (Fsp f hv) ⊤
        (Fsp_fixed hv g)
        (fun y _ => hall y) x Submodule.mem_top
    exact repV_injective hv (h1.trans (map_one _).symm)
  · rw [← finrank_Fsp hv]
    exact Submodule.finrank_quotient_add_finrank _

/-- **General bound.** If `SA_k` contains a group isomorphic to a finite group `G`, then `G` has
a faithful `ℚ`-matrix representation of degree `d` with `d + 4 ≤ k`. -/
theorem asm_group_lower_bound [Fintype G] (h : HasASMGroup k G) :
    ∃ d : ℕ, d + 4 ≤ k ∧ ∃ ρ : G →* Matrix (Fin d) (Fin d) ℚ, Function.Injective ρ := by
  obtain ⟨f, hinj, hsing⟩ := h
  have hv : Valid f := ⟨hinj, fun g => (hsing g).1, (hsing 1).2⟩
  obtain ⟨ρ, hρ, hdim⟩ := faithful_quotient hv
  have h32 := idem_nullity_two (hv.asm 1) f_idem hv.ne_one
  let b := Module.finBasis ℚ (fixV (f 1) ⧸ Fsp f hv)
  refine ⟨_, by omega, (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom.comp ρ, ?_⟩
  exact (LinearMap.toMatrixAlgEquiv b).toRingEquiv.injective.comp hρ

/-- The transposed group `{(f g⁻¹)ᵀ}`. -/
def fT (f : G →ₙ* Matrix (Fin k) (Fin k) ℚ) : G →ₙ* Matrix (Fin k) (Fin k) ℚ where
  toFun g := (f g⁻¹)ᵀ
  map_mul' g h := by simp only [mul_inv_rev, map_mul, Matrix.transpose_mul]

lemma fT_one : fT f 1 = (f 1)ᵀ := by
  show (f 1⁻¹)ᵀ = (f 1)ᵀ
  rw [inv_one]

lemma valid_fT (hv : Valid f) : Valid (fT f) where
  inj g h hgh := inv_injective (hv.inj (Matrix.transpose_inj.mp hgh))
  asm g := (hv.asm g⁻¹).transpose
  det := by rw [fT_one, Matrix.det_transpose]; exact hv.det

end Machinery

/-! ## Part 5. Symmetric groups: the lower bound -/

section Sn

variable {n k : ℕ} {f : Perm (Fin n) →ₙ* Matrix (Fin k) (Fin k) ℚ}

lemma finrank_fixV_ge (hn : 3 ≤ n) (hv : Valid f) : n + 1 ≤ finrank ℚ (fixV (f 1)) := by
  obtain ⟨ρ, hρ, hdim⟩ := faithful_quotient hv
  have := sn_min_faithful_dim hn ρ hρ
  omega

/-- If `k = n + 3`, then `|Cpp f| ∈ {1, n}`. -/
lemma card_Cpp (hn : 3 ≤ n) (hv : Valid f) (hk : k = n + 3) :
    (Cpp f).card = 1 ∨ (Cpp f).card = n := by
  have hV : finrank ℚ (fixV (f 1)) = n + 1 := by
    have := finrank_fixV_ge hn hv
    have := idem_nullity_two (hv.asm 1) f_idem hv.ne_one
    omega
  obtain ⟨z, hz1, hz⟩ := exists_goodWitness hn
  have hρz : repV f z ≠ 1 := fun h => hz1 (repV_injective hv (h.trans (map_one _).symm))
  let u' : Option (Cpp f) → Fin k → ℚ := fun o => match o with
    | none => ones
    | some c => ev c.1
  have hu'mem : ∀ o, u' o ∈ fixV (f 1) := fun o => match o with
    | none => ones_mem hv
    | some c => ev_mem c.2
  let u : Option (Cpp f) → fixV (f 1) := fun o => ⟨u' o, hu'mem o⟩
  have hli' : LinearIndependent ℚ u' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have key : ∀ r, c none + ∑ y : Cpp f, c (some y) * ev y.1 r = 0 := by
      intro r
      have := congrFun hc r
      rw [Fintype.sum_option] at this
      simpa [u', ones, Finset.sum_apply] using this
    obtain ⟨r₀, hr₀⟩ := Cpp_ne_univ hv
    have hnone : c none = 0 := by
      have := key r₀
      rwa [Finset.sum_eq_zero (fun y _ => by
        rw [ev_apply, if_neg (fun h : r₀ = y.1 => hr₀ (h ▸ y.2)), mul_zero]), add_zero] at this
    intro o
    cases o with
    | none => exact hnone
    | some x =>
      have := key x.1
      rw [hnone, zero_add, Finset.sum_eq_single x] at this
      · rwa [ev_apply, if_pos rfl, mul_one] at this
      · intro y _ hyx
        rw [ev_apply, if_neg (fun h => hyx (Subtype.ext h.symm)), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ x) h
  have hli : LinearIndependent ℚ u := LinearIndependent.of_comp (fixV (f 1)).subtype hli'
  set U := Submodule.span ℚ (Set.range u) with hUdef
  have hU : finrank ℚ U = (Cpp f).card + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_option, Fintype.card_coe]
  have hFU : Fsp f hv ≤ U := by
    rw [Fsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨none, rfl⟩
    · show (⟨tvec f, tvec_mem⟩ : fixV (f 1)) ∈ U
      have : (⟨tvec f, tvec_mem⟩ : fixV (f 1)) = ∑ c : Cpp f, u (some c) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact (Finset.sum_coe_sort (Cpp f) ev).symm
      rw [this]
      exact Submodule.sum_mem _ fun c _ => Submodule.subset_span ⟨some c, rfl⟩
  have hUinv : ∀ g, ∀ x ∈ U, repV f g x ∈ U := by
    intro g x hx
    have hle : U ≤ U.comap (repV f g) := by
      rw [hUdef, Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      cases o with
      | none =>
        have : repV f g (u none) = u none := Subtype.ext (mulVec_ones (hv.asm g))
        rw [this]
        exact Submodule.subset_span ⟨none, rfl⟩
      | some c =>
        have : repV f g (u (some c)) = u (some ⟨gam f g c, gam_mem c.2⟩) :=
          Subtype.ext (gam_spec c.2)
        rw [this]
        exact Submodule.subset_span ⟨some ⟨gam f g c, gam_mem c.2⟩, rfl⟩
    exact hle hx
  have hF2 := finrank_Fsp hv
  have hUle : finrank ℚ U ≤ n + 1 := hV ▸ Submodule.finrank_le U
  have hcpos : 0 < (Cpp f).card := Finset.card_pos.mpr (Cpp_nonempty hv)
  by_cases hA : ∃ b ∈ U, repV f z b - b ∉ Fsp f hv
  · have := hz _ (repV f) (Fsp f hv) U hFU (Fsp_inv hv) hUinv hA
    right
    omega
  · push Not at hA
    have hfixU : ∀ x ∈ U, repV f z x = x :=
      fix_of_unipotent (repV f z) (orderOf_pos z) (rho_pow_orderOf _ z) (Fsp f hv) U
        (Fsp_fixed hv z) hA
    by_cases hB : ∃ x ∈ (⊤ : Submodule ℚ (fixV (f 1))), repV f z x - x ∉ U
    · have := hz _ (repV f) U ⊤ le_top hUinv (fun _ _ _ => Submodule.mem_top) hB
      rw [finrank_top] at this
      left
      omega
    · push Not at hB
      exfalso
      apply hρz
      exact LinearMap.ext fun x => fix_of_unipotent (repV f z) (orderOf_pos z)
        (rho_pow_orderOf _ z) U ⊤ hfixU hB x Submodule.mem_top

lemma five_contra {s₁ s₃ s₅ x y : Fin k} (h13 : s₁ < s₃) (h35 : s₃ < s₅)
    (hv : IsASMVec (ev s₁ + ev s₃ + ev s₅ - ev y - ev x))
    (hside : (x < s₃ ∧ y < s₃) ∨ (s₃ < x ∧ s₃ < y)) : False := by
  have hsum : ∀ j, ∑ i ∈ Finset.Iic j, (ev s₁ + ev s₃ + ev s₅ - ev y - ev x) i =
      (if s₁ ≤ j then 1 else 0) + (if s₃ ≤ j then 1 else 0) + (if s₅ ≤ j then 1 else 0)
        - (if y ≤ j then 1 else 0) - (if x ≤ j then 1 else 0) := fun j => by
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_Iic_ev]
  rcases hside with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h := hv.1 (max x y)
    rw [hsum] at h
    have hm3 : max x y < s₃ := max_lt hx hy
    rw [if_neg (not_le.mpr hm3), if_neg (not_le.mpr (hm3.trans h35)),
      if_pos (le_max_right _ _), if_pos (le_max_left _ _)] at h
    split_ifs at h <;> norm_num at h
  · have h := hv.1 s₃
    rw [hsum, if_pos h13.le, if_pos le_rfl, if_neg (not_le.mpr h35), if_neg (not_le.mpr hy),
      if_neg (not_le.mpr hx)] at h
    norm_num at h

/-- The case `k = n + 3` with identity `E₁` at five positions is impossible. -/
lemma prop6_core (hn : 3 ≤ n) (hv : Valid f) (hk : k = n + 3) {s₁ s₂ s₃ s₄ s₅ : Fin k}
    (h12 : s₁ < s₂) (h23 : s₂ < s₃) (h34 : s₃ < s₄) (h45 : s₄ < s₅)
    (hE : f 1 = E1ext s₁ s₂ s₃ s₄ s₅) : False := by
  have hcolE : ∀ c, f 1 *ᵥ ev c = E1col s₁ s₂ s₃ s₄ s₅ c := fun c => by
    rw [hE, E1ext_mulVec_ev]
  have d12 := ne_of_lt h12
  have d13 := ne_of_lt (h12.trans h23)
  have d14 := ne_of_lt (h12.trans (h23.trans h34))
  have d15 := ne_of_lt (h12.trans (h23.trans (h34.trans h45)))
  have d23 := ne_of_lt h23
  have d24 := ne_of_lt (h23.trans h34)
  have d25 := ne_of_lt (h23.trans (h34.trans h45))
  have d34 := ne_of_lt h34
  have d35 := ne_of_lt (h34.trans h45)
  have d45 := ne_of_lt h45
  have hc1 : E1col s₁ s₂ s₃ s₄ s₅ s₁ = ev s₄ := by unfold E1col; rw [if_pos rfl]
  have hc5 : E1col s₁ s₂ s₃ s₄ s₅ s₅ = ev s₂ := by
    unfold E1col; rw [if_neg (Ne.symm d15), if_pos rfl]
  have hc3 : E1col s₁ s₂ s₃ s₄ s₅ s₃ = ev s₁ - ev s₂ + ev s₃ - ev s₄ + ev s₅ := by
    unfold E1col; rw [if_neg (Ne.symm d13), if_neg d35, if_pos rfl]
  have hco : ∀ c, c ≠ s₁ → c ≠ s₃ → c ≠ s₅ → E1col s₁ s₂ s₃ s₄ s₅ c = ev c := by
    intro c h1 h3 h5
    unfold E1col
    rw [if_neg h1, if_neg h5, if_neg h3]
  -- `Cpp` avoids `s₁, s₃, s₅`
  have hCsub : Cpp f ⊆ Finset.univ \ {s₁, s₃, s₅} := by
    intro c hc
    have hfix := (mem_Cpp.mp hc).2
    rw [hcolE] at hfix
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and]
    rintro (rfl | rfl | rfl)
    · rw [hc1] at hfix
      exact d14 (ev_injective hfix).symm
    · rw [hc3] at hfix
      have := congrFun hfix s₁
      simp [d12, d13, d14, d15] at this
    · rw [hc5] at hfix
      exact d25 (ev_injective hfix)
  have hcard3 : (Finset.univ \ ({s₁, s₃, s₅} : Finset (Fin k))).card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_eq_three.mpr ⟨s₁, s₃, s₅, d13, d15, d35, rfl⟩]
    omega
  have hkpos : 0 < k := hv.k_pos
  rcases card_Cpp hn hv hk with hc | hc
  · -- `|Cpp| = 1`
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hc
    obtain ⟨i, hi, hi0⟩ := mem_Cpp_of_col (f := f) fun g => (hv.asm g).col_first hkpos
    obtain ⟨i', hi', hiL⟩ := mem_Cpp_of_col (f := f) fun g => (hv.asm g).col_last hkpos
    rw [hx₀, Finset.mem_singleton] at hi hi'
    rw [hi] at hi0
    rw [hi'] at hiL
    rw [hcolE] at hi0 hiL
    have hv1 : s₁.val < s₂.val := h12
    have hv2 : s₂.val < s₃.val := h23
    have hv3 : s₃.val < s₄.val := h34
    have hv4 : s₄.val < s₅.val := h45
    have hs5 : s₅.val ≤ k - 1 := by omega
    have hL : x₀ = s₄ ∨ x₀ = ⟨0, hkpos⟩ := by
      by_cases h0 : (⟨0, hkpos⟩ : Fin k) = s₁
      · rw [h0, hc1] at hi0
        exact Or.inl (ev_injective hi0).symm
      · rw [hco _ h0 (by rw [Ne, Fin.ext_iff]; simp; omega)
          (by rw [Ne, Fin.ext_iff]; simp; omega)] at hi0
        exact Or.inr (ev_injective hi0).symm
    have hR : x₀ = s₂ ∨ x₀ = ⟨k - 1, by omega⟩ := by
      by_cases h0 : (⟨k - 1, by omega⟩ : Fin k) = s₅
      · rw [h0, hc5] at hiL
        exact Or.inl (ev_injective hiL).symm
      · rw [hco _ (by rw [Ne, Fin.ext_iff]; simp; omega) (by rw [Ne, Fin.ext_iff]; simp; omega)
          h0] at hiL
        exact Or.inr (ev_injective hiL).symm
    rcases hL with hL | hL <;> rcases hR with hR | hR
    · exact d24 (hR.symm.trans hL)
    · have := congrArg Fin.val (hL.symm.trans hR)
      simp only at this
      omega
    · have := congrArg Fin.val (hR.symm.trans hL)
      simp only at this
      omega
    · have := congrArg Fin.val (hL.symm.trans hR)
      simp only at this
      omega
  · -- `|Cpp| = n`: then `Cpp = univ \ {s₁, s₃, s₅}`
    have hCeq : Cpp f = Finset.univ \ {s₁, s₃, s₅} :=
      Finset.eq_of_subset_of_card_le hCsub (by rw [hcard3, hc])
    have hmem : ∀ c, c ∈ Cpp f ↔ c ≠ s₁ ∧ c ≠ s₃ ∧ c ≠ s₅ := by
      intro c
      rw [hCeq]
      simp
    have hs2 : s₂ ∈ Cpp f := (hmem s₂).mpr ⟨Ne.symm d12, d23, d25⟩
    have hs4 : s₄ ∈ Cpp f := (hmem s₄).mpr ⟨Ne.symm d14, Ne.symm d34, d45⟩
    have hb1 : ∀ g, f g *ᵥ ev s₁ = f g *ᵥ ev s₄ := fun g => by
      conv_lhs => rw [← f_mul_one g]
      rw [← Matrix.mulVec_mulVec, hcolE, hc1]
    have hb5 : ∀ g, f g *ᵥ ev s₅ = f g *ᵥ ev s₂ := fun g => by
      conv_lhs => rw [← f_mul_one g]
      rw [← Matrix.mulVec_mulVec, hcolE, hc5]
    -- column `s₃` from the row sums
    have hb3 : ∀ g r, f g r s₃ = 1 - (if r ∈ Cpp f then 1 else 0) - f g r s₄ - f g r s₂ := by
      intro g r
      have hrow := (hv.asm g).1 r |>.2
      have hsplit := Finset.sum_sdiff (f := f g r)
        (Finset.subset_univ ({s₁, s₃, s₅} : Finset (Fin k)))
      rw [← hCeq] at hsplit
      have hT : ∑ c ∈ Cpp f, f g r c = if r ∈ Cpp f then 1 else 0 := by
        rw [← tvec_apply, ← mulVec_tvec g]
        unfold tvec
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun c _ => (mulVec_ev _ c r).symm
      rw [Finset.sum_insert (by simp [d13, d15]), Finset.sum_insert (by simp [d35]),
        Finset.sum_singleton, hT] at hsplit
      have e1 := congrFun (hb1 g) r
      have e5 := congrFun (hb5 g) r
      rw [mulVec_ev, mulVec_ev] at e1 e5
      rw [e1, e5] at hsplit
      linarith
    -- the induced permutations of `Cpp`
    let Γ : Perm (Fin n) → Perm (Cpp f) := fun g =>
      { toFun := fun c => ⟨gam f g c, gam_mem c.2⟩
        invFun := fun c => ⟨gam f g⁻¹ c, gam_mem c.2⟩
        left_inv := fun c => Subtype.ext (gam_inv c.2)
        right_inv := fun c => Subtype.ext (gam_inv' c.2) }
    have hΓinj : Function.Injective Γ := by
      intro g h hgh
      have hg : ∀ c (hc : c ∈ Cpp f), gam f g c = gam f h c := fun c hc =>
        congrArg Subtype.val (Equiv.congr_fun hgh ⟨c, hc⟩)
      have hC : ∀ c ∈ Cpp f, f g *ᵥ ev c = f h *ᵥ ev c := fun c hc => by
        rw [gam_spec hc, gam_spec hc, hg c hc]
      have h4 := hC s₄ hs4
      have h2 := hC s₂ hs2
      apply hv.inj
      apply matrix_ext_col
      intro c
      by_cases hcC : c ∈ Cpp f
      · exact hC c hcC
      have hc' : c = s₁ ∨ c = s₃ ∨ c = s₅ := by
        by_contra hh
        push Not at hh
        exact hcC ((hmem c).mpr hh)
      rcases hc' with hc' | hc' | hc' <;> rw [hc']
      · rw [hb1, hb1, h4]
      · funext r
        rw [mulVec_ev, mulVec_ev, hb3 g r, hb3 h r]
        have e4 := congrFun h4 r
        have e2 := congrFun h2 r
        rw [mulVec_ev, mulVec_ev] at e4 e2
        rw [e4, e2]
      · rw [hb5, hb5, h2]
    have hΓbij : Function.Bijective Γ := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hΓinj, ?_⟩
      rw [Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_coe, hc]
    -- a third index of `Cpp`
    have h3 : 0 < (((Cpp f).erase s₂).erase s₄).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm d24, hs4⟩),
        Finset.card_erase_of_mem hs2, hc]
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp h3
    rw [Finset.mem_erase, Finset.mem_erase] at hz
    obtain ⟨hz4, hz2, hzC⟩ := hz
    have hz3 : z ≠ s₃ := ((hmem z).mp hzC).2.1
    -- a group element sending `s₂, s₄` to one side of `s₃` breaks column `s₃`
    have final : ∀ g : Perm (Fin n), ((gam f g s₂ < s₃ ∧ gam f g s₄ < s₃) ∨
        (s₃ < gam f g s₂ ∧ s₃ < gam f g s₄)) → False := by
      intro g hside
      have hcol3 : (fun r => f g r s₃)
          = ev s₁ + ev s₃ + ev s₅ - ev (gam f g s₄) - ev (gam f g s₂) := by
        funext r
        rw [hb3 g r]
        have e4 := congrFun (gam_spec (g := g) hs4) r
        have e2 := congrFun (gam_spec (g := g) hs2) r
        rw [mulVec_ev] at e4 e2
        rw [e4, e2]
        simp only [Pi.add_apply, Pi.sub_apply]
        by_cases hrC : r ∈ Cpp f
        · rw [if_pos hrC]
          obtain ⟨r1, r3, r5⟩ := (hmem r).mp hrC
          rw [ev_apply s₁ r, if_neg r1, ev_apply s₃ r, if_neg r3, ev_apply s₅ r, if_neg r5]
          ring
        · rw [if_neg hrC]
          have : r = s₁ ∨ r = s₃ ∨ r = s₅ := by
            by_contra hh
            push Not at hh
            exact hrC ((hmem r).mpr hh)
          rcases this with h | h | h <;> rw [h]
          · rw [ev_apply s₁ s₁, if_pos rfl, ev_apply s₃ s₁, if_neg d13, ev_apply s₅ s₁,
              if_neg d15]
            ring
          · rw [ev_apply s₁ s₃, if_neg (Ne.symm d13), ev_apply s₃ s₃, if_pos rfl,
              ev_apply s₅ s₃, if_neg d35]
            ring
          · rw [ev_apply s₁ s₅, if_neg (Ne.symm d15), ev_apply s₃ s₅, if_neg (Ne.symm d35),
              ev_apply s₅ s₅, if_pos rfl]
            ring
      have hv3 := (hv.asm g).2 s₃
      rw [hcol3] at hv3
      exact five_contra (h12.trans h23) (h34.trans h45) hv3 hside
    rcases lt_or_gt_of_ne hz3 with hzl | hzg
    · obtain ⟨g, hg⟩ := hΓbij.2 (swap ⟨s₄, hs4⟩ ⟨z, hzC⟩)
      have e2 : gam f g s₂ = s₂ := by
        have := congrArg Subtype.val (Equiv.congr_fun hg ⟨s₂, hs2⟩)
        rw [swap_apply_of_ne_of_ne (fun h => d24 (congrArg Subtype.val h))
          (fun h => hz2 (congrArg Subtype.val h).symm)] at this
        exact this
      have e4 : gam f g s₄ = z := by
        have := congrArg Subtype.val (Equiv.congr_fun hg ⟨s₄, hs4⟩)
        rw [swap_apply_left] at this
        exact this
      exact final g (Or.inl ⟨by rw [e2]; exact h23, by rw [e4]; exact hzl⟩)
    · obtain ⟨g, hg⟩ := hΓbij.2 (swap ⟨s₂, hs2⟩ ⟨z, hzC⟩)
      have e2 : gam f g s₂ = z := by
        have := congrArg Subtype.val (Equiv.congr_fun hg ⟨s₂, hs2⟩)
        rw [swap_apply_left] at this
        exact this
      have e4 : gam f g s₄ = s₄ := by
        have := congrArg Subtype.val (Equiv.congr_fun hg ⟨s₄, hs4⟩)
        rw [swap_apply_of_ne_of_ne (fun h => d24 (congrArg Subtype.val h).symm)
          (fun h => hz4 (congrArg Subtype.val h).symm)] at this
        exact this
      exact final g (Or.inr ⟨by rw [e2]; exact hzg, by rw [e4]; exact h34⟩)

/-- No group isomorphic to `S_n` (`n ≥ 3`) lies in `SA_{n+3}`. -/
theorem no_sn_in_SA_n_add_three (hn : 3 ≤ n) : ¬ HasASMGroup (n + 3) (Perm (Fin n)) := by
  rintro ⟨f, hinj, hsing⟩
  have hv : Valid f := ⟨hinj, fun g => (hsing g).1, (hsing 1).2⟩
  have hV := finrank_fixV_ge hn hv
  have h32 := idem_nullity_two (hv.asm 1) f_idem hv.ne_one
  have hr : (f 1).rank + 2 = n + 3 := by rw [rank_eq_finrank_fixV f_idem]; omega
  obtain ⟨s₁, s₂, s₃, s₄, s₅, h12, h23, h34, h45, hE | hE⟩ :=
    nullity_two_idempotent_asm (hv.asm 1) f_idem hr
  · exact prop6_core hn hv rfl h12 h23 h34 h45 hE
  · exact prop6_core hn (valid_fT hv) rfl h12 h23 h34 h45 (by rw [fT_one]; exact hE)

/-- `SA_k` contains a group isomorphic to `S_n` (`n ≥ 3`) only if `k ≥ n + 4`. -/
theorem sn_lower (hn : 3 ≤ n) (h : HasASMGroup k (Perm (Fin n))) : n + 4 ≤ k := by
  obtain ⟨f, hinj, hsing⟩ := h
  have hv : Valid f := ⟨hinj, fun g => (hsing g).1, (hsing 1).2⟩
  have h1 := finrank_fixV_ge hn hv
  have h2 := idem_nullity_two (hv.asm 1) f_idem hv.ne_one
  by_contra hlt
  have hk : k = n + 3 := by omega
  subst hk
  exact no_sn_in_SA_n_add_three hn ⟨f, hinj, hsing⟩

end Sn

/-! ## Part 6. The construction of Theorem 5.4 and the conjecture -/

section ASMVecs

variable {k : ℕ}

lemma sum_univ_ev (a : Fin k) : ∑ i, ev a i = 1 := by
  rw [Finset.sum_pi_single']
  simp

lemma isASMVec_ev (a : Fin k) : IsASMVec (ev a) :=
  ⟨fun j => by rw [sum_Iic_ev]; split_ifs <;> simp, sum_univ_ev a⟩

lemma isASMVec_alt3 {a b c : Fin k} (hab : a < b) (hbc : b < c) :
    IsASMVec (ev a - ev b + ev c) := by
  constructor
  · intro j
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_Iic_ev]
    rw [Fin.lt_def] at hab hbc
    simp only [Fin.le_def]
    split_ifs <;> first | (left; norm_num; done) | (right; norm_num; done) | (exfalso; omega)
  · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_univ_ev]
    norm_num

lemma isASMVec_alt5 {a b c d e : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) : IsASMVec (ev a - ev b + ev c - ev d + ev e) := by
  constructor
  · intro j
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_Iic_ev]
    rw [Fin.lt_def] at hab hbc hcd hde
    simp only [Fin.le_def]
    split_ifs <;> first | (left; norm_num; done) | (right; norm_num; done) | (exfalso; omega)
  · simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_univ_ev]
    norm_num

end ASMVecs

section Construction

variable {n : ℕ}

/-- Index layout of `Fin (n + 4)`: `T0, T1`, then `mid 0, …, mid (n-1)`, then `B0, B1`. -/
def T0 (n : ℕ) : Fin (n + 4) := ⟨0, by omega⟩
def T1 (n : ℕ) : Fin (n + 4) := ⟨1, by omega⟩
def B0 (n : ℕ) : Fin (n + 4) := ⟨n + 2, by omega⟩
def B1 (n : ℕ) : Fin (n + 4) := ⟨n + 3, by omega⟩
def mid (x : Fin n) : Fin (n + 4) := ⟨x.val + 2, by omega⟩

lemma mid_injective : Function.Injective (mid : Fin n → Fin (n + 4)) := by
  intro x y h
  have := congrArg Fin.val h
  simp only [mid] at this
  exact Fin.ext (by omega)

@[simp] lemma mid_inj {x y : Fin n} : mid x = mid y ↔ x = y := mid_injective.eq_iff

@[simp] lemma T0_ne_T1 : T0 n ≠ T1 n := by simp [T0, T1]
@[simp] lemma T0_ne_B0 : T0 n ≠ B0 n := by simp [T0, B0, Fin.ext_iff]
@[simp] lemma T0_ne_B1 : T0 n ≠ B1 n := by simp [T0, B1, Fin.ext_iff]
@[simp] lemma T1_ne_B0 : T1 n ≠ B0 n := by simp [T1, B0, Fin.ext_iff]
@[simp] lemma T1_ne_B1 : T1 n ≠ B1 n := by simp [T1, B1, Fin.ext_iff]
@[simp] lemma B0_ne_B1 : B0 n ≠ B1 n := by simp [B0, B1, Fin.ext_iff]
@[simp] lemma T1_ne_T0 : T1 n ≠ T0 n := T0_ne_T1.symm
@[simp] lemma B0_ne_T0 : B0 n ≠ T0 n := T0_ne_B0.symm
@[simp] lemma B1_ne_T0 : B1 n ≠ T0 n := T0_ne_B1.symm
@[simp] lemma B0_ne_T1 : B0 n ≠ T1 n := T1_ne_B0.symm
@[simp] lemma B1_ne_T1 : B1 n ≠ T1 n := T1_ne_B1.symm
@[simp] lemma B1_ne_B0 : B1 n ≠ B0 n := B0_ne_B1.symm
@[simp] lemma mid_ne_T0 (x : Fin n) : mid x ≠ T0 n := by simp [mid, T0, Fin.ext_iff]
@[simp] lemma mid_ne_T1 (x : Fin n) : mid x ≠ T1 n := by simp [mid, T1, Fin.ext_iff]
@[simp] lemma mid_ne_B0 (x : Fin n) : mid x ≠ B0 n := by
  have := x.isLt
  simp only [mid, B0, ne_eq, Fin.ext_iff]
  omega
@[simp] lemma mid_ne_B1 (x : Fin n) : mid x ≠ B1 n := by
  have := x.isLt
  simp only [mid, B1, ne_eq, Fin.ext_iff]
  omega
@[simp] lemma T0_ne_mid (x : Fin n) : T0 n ≠ mid x := (mid_ne_T0 x).symm
@[simp] lemma T1_ne_mid (x : Fin n) : T1 n ≠ mid x := (mid_ne_T1 x).symm
@[simp] lemma B0_ne_mid (x : Fin n) : B0 n ≠ mid x := (mid_ne_B0 x).symm
@[simp] lemma B1_ne_mid (x : Fin n) : B1 n ≠ mid x := (mid_ne_B1 x).symm

lemma T0_lt_T1 : T0 n < T1 n := by simp [T0, T1]
lemma T1_lt_mid (x : Fin n) : T1 n < mid x := by simp [T1, mid, Fin.lt_def]
lemma T0_lt_mid (x : Fin n) : T0 n < mid x := by simp [T0, mid, Fin.lt_def]
lemma mid_lt_B0 (x : Fin n) : mid x < B0 n := by
  have := x.isLt
  simp only [mid, B0, Fin.lt_def]
  omega
lemma mid_lt_B1 (x : Fin n) : mid x < B1 n := by
  have := x.isLt
  simp only [mid, B1, Fin.lt_def]
  omega
lemma B0_lt_B1 : B0 n < B1 n := by simp [B0, B1, Fin.lt_def]

lemma idx_cases (c : Fin (n + 4)) :
    c = T0 n ∨ c = T1 n ∨ c = B0 n ∨ c = B1 n ∨ ∃ x, c = mid x := by
  obtain ⟨v, hv⟩ := c
  by_cases h0 : v = 0
  · exact Or.inl (Fin.ext h0)
  by_cases h1 : v = 1
  · exact Or.inr (Or.inl (Fin.ext h1))
  by_cases h2 : v = n + 2
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
  by_cases h3 : v = n + 3
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h3))))
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨v - 2, by omega⟩, Fin.ext ?_⟩)))
  show v = v - 2 + 2
  omega

/-- The vector `e_{T0} - e_{T1} - e_{B0} + e_{B1}`, i.e. `(X_i, -X_i)` of the paper. -/
def wvec (n : ℕ) : Fin (n + 4) → ℚ := ev (T0 n) - ev (T1 n) - ev (B0 n) + ev (B1 n)

lemma wvec_mid (x : Fin n) : wvec n (mid x) = 0 := by
  simp [wvec]

/-- Columns of the matrix `θ(σ)` of Theorem 5.4 (with marked middle index `i₀`): the outer
columns are `e_{B0}, e_{T1}, e_{B0}, e_{T1}`, and the middle column `x` is
`e_{mid (σ x)}`, plus `e_{T0} - e_{T1} - e_{B0} + e_{B1}` when `σ x = i₀`. -/
def thCol (i₀ : Fin n) (σ : Perm (Fin n)) (c : Fin (n + 4)) : Fin (n + 4) → ℚ :=
  if c = T0 n ∨ c = B0 n then ev (B0 n)
  else if c = T1 n ∨ c = B1 n then ev (T1 n)
  else if h : 2 ≤ c.val ∧ c.val < n + 2 then
    ev (mid (σ ⟨c.val - 2, by omega⟩)) + if σ ⟨c.val - 2, by omega⟩ = i₀ then wvec n else 0
  else 0

lemma thCol_T0 (i₀ : Fin n) (σ : Perm (Fin n)) : thCol i₀ σ (T0 n) = ev (B0 n) := by
  simp [thCol]

lemma thCol_B0 (i₀ : Fin n) (σ : Perm (Fin n)) : thCol i₀ σ (B0 n) = ev (B0 n) := by
  simp [thCol]

lemma thCol_T1 (i₀ : Fin n) (σ : Perm (Fin n)) : thCol i₀ σ (T1 n) = ev (T1 n) := by
  simp [thCol]

lemma thCol_B1 (i₀ : Fin n) (σ : Perm (Fin n)) : thCol i₀ σ (B1 n) = ev (T1 n) := by
  simp [thCol]

lemma thCol_mid (i₀ : Fin n) (σ : Perm (Fin n)) (x : Fin n) :
    thCol i₀ σ (mid x) = ev (mid (σ x)) + if σ x = i₀ then wvec n else 0 := by
  have hx : ∀ h, (⟨(mid x).val - 2, h⟩ : Fin n) = x := fun h => Fin.ext (by simp [mid])
  unfold thCol
  rw [if_neg (by simp), if_neg (by simp), dif_pos (by simp [mid])]
  simp only [hx]

/-- The matrix `θ(σ)` of Theorem 5.4. -/
def thM (i₀ : Fin n) (σ : Perm (Fin n)) : Matrix (Fin (n + 4)) (Fin (n + 4)) ℚ :=
  Matrix.of fun r c => thCol i₀ σ c r

lemma thM_mulVec_ev (i₀ : Fin n) (σ : Perm (Fin n)) (c : Fin (n + 4)) :
    thM i₀ σ *ᵥ ev c = thCol i₀ σ c := funext fun r => by rw [mulVec_ev]; rfl

lemma thM_mulVec_w (i₀ : Fin n) (σ : Perm (Fin n)) : thM i₀ σ *ᵥ wvec n = 0 := by
  simp only [wvec, Matrix.mulVec_add, Matrix.mulVec_sub, thM_mulVec_ev, thCol_T0, thCol_T1,
    thCol_B0, thCol_B1]
  abel

lemma thM_mul (i₀ : Fin n) (σ τ : Perm (Fin n)) : thM i₀ (σ * τ) = thM i₀ σ * thM i₀ τ := by
  apply matrix_ext_col
  intro c
  rw [← Matrix.mulVec_mulVec, thM_mulVec_ev, thM_mulVec_ev]
  rcases idx_cases c with rfl | rfl | rfl | rfl | ⟨x, rfl⟩
  · rw [thCol_T0, thCol_T0, thM_mulVec_ev, thCol_B0]
  · rw [thCol_T1, thCol_T1, thM_mulVec_ev, thCol_T1]
  · rw [thCol_B0, thCol_B0, thM_mulVec_ev, thCol_B0]
  · rw [thCol_B1, thCol_B1, thM_mulVec_ev, thCol_T1]
  · rw [thCol_mid, thCol_mid, Matrix.mulVec_add, thM_mulVec_ev, thCol_mid]
    by_cases h : τ x = i₀
    · rw [if_pos h, thM_mulVec_w, add_zero]
      rfl
    · rw [if_neg h, Matrix.mulVec_zero, add_zero]
      rfl

lemma thM_injective (i₀ : Fin n) : Function.Injective (thM i₀) := by
  intro σ τ h
  refine Equiv.ext fun x => ?_
  have h1 : thCol i₀ σ (mid x) (mid (σ x)) = thCol i₀ τ (mid x) (mid (σ x)) := by
    have := congrArg (fun M => (M *ᵥ ev (mid x)) (mid (σ x))) h
    simpa only [thM_mulVec_ev] using this
  rw [thCol_mid, thCol_mid] at h1
  simp only [Pi.add_apply, ite_apply, wvec_mid, Pi.zero_apply, ite_self, add_zero] at h1
  rw [ev_apply, ev_apply, if_pos rfl] at h1
  by_contra hne
  rw [if_neg (fun h' => hne (mid_injective h'))] at h1
  exact one_ne_zero h1

lemma thM_det (i₀ : Fin n) (σ : Perm (Fin n)) : (thM i₀ σ).det = 0 := by
  refine Matrix.det_zero_of_row_eq (T0_ne_B1 (n := n)) (funext fun c => ?_)
  show thCol i₀ σ c (T0 n) = thCol i₀ σ c (B1 n)
  rcases idx_cases c with rfl | rfl | rfl | rfl | ⟨x, rfl⟩
  · simp [thCol_T0]
  · simp [thCol_T1]
  · simp [thCol_B0]
  · simp [thCol_B1]
  · by_cases hx : σ x = i₀ <;> simp [thCol_mid, wvec, hx]

lemma thM_row (i₀ : Fin n) (σ : Perm (Fin n)) (r : Fin (n + 4)) :
    thM i₀ σ r = fun c => thCol i₀ σ c r := rfl

lemma thM_isASM (i₀ : Fin n) (σ : Perm (Fin n)) : IsASM (thM i₀ σ) := by
  constructor
  · intro r
    rw [thM_row]
    rcases idx_cases r with rfl | rfl | rfl | rfl | ⟨y, rfl⟩
    · have : (fun c => thCol i₀ σ c (T0 n)) = ev (mid (σ⁻¹ i₀)) := by
        funext c
        rcases idx_cases c with rfl | rfl | rfl | rfl | ⟨x, rfl⟩
        · simp [thCol_T0]
        · simp [thCol_T1]
        · simp [thCol_B0]
        · simp [thCol_B1]
        · by_cases hx : σ x = i₀
          · simp [thCol_mid, wvec, hx, ev_apply, Equiv.eq_symm_apply]
          · simp [thCol_mid, hx, Equiv.eq_symm_apply]
      rw [this]
      exact isASMVec_ev _
    · have : (fun c => thCol i₀ σ c (T1 n)) =
          ev (T1 n) - ev (mid (σ⁻¹ i₀)) + ev (B1 n) := by
        funext c
        rcases idx_cases c with rfl | rfl | rfl | rfl | ⟨x, rfl⟩
        · simp [thCol_T0]
        · simp [thCol_T1]
        · simp [thCol_B0]
        · simp [thCol_B1]
        · by_cases hx : σ x = i₀
          · simp [thCol_mid, wvec, hx, ev_apply, Equiv.eq_symm_apply]
          · simp [thCol_mid, hx, Equiv.eq_symm_apply]
      rw [this]
      exact isASMVec_alt3 (T1_lt_mid _) (mid_lt_B1 _)
    · have : (fun c => thCol i₀ σ c (B0 n)) =
          ev (T0 n) - ev (mid (σ⁻¹ i₀)) + ev (B0 n) := by
        funext c
        rcases idx_cases c with rfl | rfl | rfl | rfl | ⟨x, rfl⟩
        · simp [thCol_T0]
        · simp [thCol_T1]
        · simp [thCol_B0]
        · simp [thCol_B1]
        · by_cases hx : σ x = i₀
          · simp [thCol_mid, wvec, hx, ev_apply, Equiv.eq_symm_apply]
          · simp [thCol_mid, hx, Equiv.eq_symm_apply]
      rw [this]
      exact isASMVec_alt3 (T0_lt_mid _) (mid_lt_B0 _)
    · have : (fun c => thCol i₀ σ c (B1 n)) = ev (mid (σ⁻¹ i₀)) := by
        funext c
        rcases idx_cases c with rfl | rfl | rfl | rfl | ⟨x, rfl⟩
        · simp [thCol_T0]
        · simp [thCol_T1]
        · simp [thCol_B0]
        · simp [thCol_B1]
        · by_cases hx : σ x = i₀
          · simp [thCol_mid, wvec, hx, ev_apply, Equiv.eq_symm_apply]
          · simp [thCol_mid, hx, Equiv.eq_symm_apply]
      rw [this]
      exact isASMVec_ev _
    · have : (fun c => thCol i₀ σ c (mid y)) = ev (mid (σ⁻¹ y)) := by
        funext c
        rcases idx_cases c with rfl | rfl | rfl | rfl | ⟨x, rfl⟩
        · simp [thCol_T0]
        · simp [thCol_T1]
        · simp [thCol_B0]
        · simp [thCol_B1]
        · by_cases hx : σ x = y
          · simp [thCol_mid, wvec_mid, hx, ev_apply, Equiv.eq_symm_apply, ite_apply]
          · have hx' : y ≠ σ x := fun h => hx h.symm
            simp [thCol_mid, wvec_mid, hx, hx', Equiv.eq_symm_apply, ite_apply]
      rw [this]
      exact isASMVec_ev _
  · intro c
    show IsASMVec (thCol i₀ σ c)
    rcases idx_cases c with rfl | rfl | rfl | rfl | ⟨x, rfl⟩
    · rw [thCol_T0]; exact isASMVec_ev _
    · rw [thCol_T1]; exact isASMVec_ev _
    · rw [thCol_B0]; exact isASMVec_ev _
    · rw [thCol_B1]; exact isASMVec_ev _
    · rw [thCol_mid]
      by_cases hx : σ x = i₀
      · rw [if_pos hx]
        have : ev (mid (σ x)) + wvec n
            = ev (T0 n) - ev (T1 n) + ev (mid i₀) - ev (B0 n) + ev (B1 n) := by
          rw [hx, wvec]
          abel
        rw [this]
        exact isASMVec_alt5 T0_lt_T1 (T1_lt_mid _) (mid_lt_B0 _) B0_lt_B1
      · rw [if_neg hx, add_zero]
        exact isASMVec_ev _

/-- **Theorem 5.4** of O'Brien–Quinlan: `S_n` is isomorphic to a group of singular ASMs in
`SA_{n+4}` (for every `n ≥ 1`, in particular `n ≥ 3`). -/
theorem exists_sn_in_SA_n_add_four {n : ℕ} (hn : 0 < n) : HasASMGroup (n + 4) (Perm (Fin n)) :=
  ⟨⟨thM ⟨0, hn⟩, fun σ τ => thM_mul _ σ τ⟩, thM_injective _,
    fun σ => ⟨thM_isASM _ σ, thM_det _ σ⟩⟩

end Construction

/-- **O'Brien–Quinlan Conjecture 8.2.** For every `n ≥ 3`, the least `k` such that the singular
`k × k` alternating sign matrices contain a multiplicative group isomorphic to `S_n` is
`n + 4`. -/
theorem obrien_quinlan_conjecture_8_2 {n : ℕ} (hn : 3 ≤ n) :
    sInf {k | HasASMGroup k (Perm (Fin n))} = n + 4 := by
  apply le_antisymm
  · exact Nat.sInf_le (exists_sn_in_SA_n_add_four (by omega))
  · exact le_csInf ⟨n + 4, exists_sn_in_SA_n_add_four (by omega)⟩ fun k hk => sn_lower hn hk

end OBrienQuinlanASMGroup
