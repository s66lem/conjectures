import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Hom.Set
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace BaxterKingPermutations

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Adj {n : ℕ} (x y : Fin n) : Prop := x.val + 1 = y.val

def Bond {n : ℕ} (x y : Fin n) : Prop := Adj x y ∨ Adj y x

def IsKing {n : ℕ} (π : Perm n) : Prop :=
  ∀ x y, Adj x y → ¬ Bond (π x) (π y)

def Forbidden {n : ℕ} (a b c d : Fin n) : Prop :=
  (c < a ∧ a < d ∧ d < b) ∨ (b < d ∧ d < a ∧ a < c)

def IsBaxter {n : ℕ} (π : Perm n) : Prop :=
  ∀ a b c d, a < b → Adj b c → c < d → ¬ Forbidden (π a) (π b) (π c) (π d)

noncomputable def baxterCount (n : ℕ) := Nat.card {π : Perm n // IsBaxter π}

noncomputable def kingBaxterCount (n : ℕ) :=
  Nat.card {π : Perm n // IsBaxter π ∧ IsKing π}

instance {n : ℕ} : DecidablePred (@IsBaxter n) := fun π => by
  unfold IsBaxter Adj Forbidden
  infer_instance

private def left {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val, by omega⟩
private def right {n : ℕ} (i : Fin (n-1)) : Fin n := ⟨i.val+1, by omega⟩

noncomputable def bonds {n : ℕ} (π : Perm n) : Finset (Fin (n-1)) := by
  classical exact Finset.univ.filter fun i => Bond (π (left i)) (π (right i))

theorem king_iff_bonds_empty {n : ℕ} (π : Perm n) : IsKing π ↔ bonds π = ∅ := by
  classical
  simp only [bonds, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
  constructor
  · exact fun h i => h _ _ rfl
  · intro h x y ha
    unfold Adj at ha
    let i : Fin (n-1) := ⟨x.val, by omega⟩
    exact (show right i = y from Fin.ext ha) ▸ @h i

theorem kingBaxterCount_zero : kingBaxterCount 0 = 1 := by
  classical
  let : Unique {π : Perm 0 // IsBaxter π ∧ IsKing π} :=
    { default := ⟨1, fun a => a.elim0, fun a => a.elim0⟩
      uniq := fun x => Subtype.ext (Subsingleton.elim _ _) }
  exact Nat.card_unique

theorem marked_inclusion_exclusion (n : ℕ) :
    (kingBaxterCount n : ℤ) =
      ∑ π : {π : Perm n // IsBaxter π}, ∑ s ∈ (bonds π.val).powerset, (-1 : ℤ) ^ s.card := by
  classical
  simp_rw [Finset.sum_powerset_neg_one_pow_card]
  let e : {π : Perm n // IsBaxter π ∧ IsKing π} ≃
      {π : {π : Perm n // IsBaxter π} // bonds π.val = ∅} :=
    { toFun := fun π => ⟨⟨π.val, π.property.1⟩, (king_iff_bonds_empty _).mp π.property.2⟩
      invFun := fun π => ⟨π.val.val, π.val.property, (king_iff_bonds_empty _).mpr π.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [kingBaxterCount, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finset.sum_boole]

private theorem adj_lt {n : ℕ} {x y : Fin n} (h : Adj x y) : x < y := by
  unfold Adj at h
  omega

private theorem reflect_lt {n m : ℕ} {p : Fin n → Fin m} (hp : Monotone p)
    {a b : Fin n} (h : p a < p b) : a < b :=
  lt_of_not_ge fun h' => h.not_ge (hp h')

private theorem boundary {n m : ℕ} {p : Fin n → Fin m}
    (hp : Monotone p) (hs : Function.Surjective p) {u v : Fin m} (hu : Adj u v) :
    ∃ b c, p b = u ∧ p c = v ∧ Adj b c := by
  classical
  obtain ⟨x, hx⟩ := hs u
  obtain ⟨y, hy⟩ := hs v
  let s := Finset.univ.filter fun i => p i = u
  have hs' : s.Nonempty := ⟨x, by simpa [s] using hx⟩
  let b := s.max' hs'
  have hb : p b = u := (Finset.mem_filter.mp (s.max'_mem hs')).2
  have hby : b < y := reflect_lt hp (by simpa [hb, hy] using adj_lt hu)
  let c : Fin n := ⟨b.val + 1, by omega⟩
  have hbc : Adj b c := rfl
  have hcy : c ≤ y := by change b.val + 1 ≤ y.val; omega
  have hc₀ := hp (adj_lt hbc).le
  have hc₁ := hp hcy
  have hc₂ : p c ≠ u := by
    intro he
    have := s.le_max' c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    exact (adj_lt hbc).not_ge this
  refine ⟨b, c, hb, Fin.ext ?_, hbc⟩
  rw [hb] at hc₀
  rw [hy] at hc₁
  unfold Adj at hu
  omega

/-- The monotone surjection records the position blocks. Across different blocks the
quotient determines every comparison, and every internal edge is a bond. -/
structure IsInflation {n m : ℕ} (π : Perm n) (σ : Perm m) (p : Fin n → Fin m) : Prop where
  mono : Monotone p
  onto : Function.Surjective p
  cross : ∀ {i j}, p i ≠ p j → (π i < π j ↔ σ (p i) < σ (p j))
  inside : ∀ {i j}, Adj i j → p i = p j → Bond (π i) (π j)

private theorem adj_image {n m : ℕ} {p : Fin n → Fin m}
    (hp : Monotone p) (hs : Function.Surjective p) {b c : Fin n}
    (hbc : Adj b c) (hne : p b ≠ p c) : Adj (p b) (p c) := by
  have hlt := lt_of_le_of_ne (hp (adj_lt hbc).le) hne
  let u : Fin m := ⟨(p b).val + 1, by omega⟩
  obtain ⟨x, hx⟩ := hs u
  have hbx : b < x := reflect_lt hp (by rw [hx]; exact adj_lt (show Adj (p b) u from rfl))
  have hcx : c ≤ x := by unfold Adj at hbc; omega
  have := hp hcx
  rw [hx] at this
  change (p c).val ≤ (p b).val + 1 at this
  unfold Adj
  omega

private theorem bond_excludes {n : ℕ} {a b c d : Fin n} (h : Forbidden a b c d) :
    ¬ Bond b c := by
  unfold Forbidden at h
  unfold Bond Adj
  rcases h with h | h <;> omega

theorem block_lemma {n m : ℕ} {π : Perm n} {σ : Perm m} {p : Fin n → Fin m}
    (h : IsInflation π σ p) : IsBaxter π ↔ IsBaxter σ := by
  constructor
  · intro hπ a b c d hab hbc hcd hf
    obtain ⟨x, hx⟩ := h.onto a
    obtain ⟨y, z, hy, hz, hyz⟩ := boundary h.mono h.onto hbc
    obtain ⟨w, hw⟩ := h.onto d
    subst a b c d
    have hxy := reflect_lt h.mono hab
    have hzw := reflect_lt h.mono hcd
    apply hπ x y z w hxy hyz hzw
    have liftCmp {i j : Fin n} (hij : σ (p i) < σ (p j)) : π i < π j :=
      (h.cross (fun he => hij.ne (congrArg σ he))).mpr hij
    rcases hf with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact Or.inl ⟨liftCmp h₁, liftCmp h₂, liftCmp h₃⟩
    · exact Or.inr ⟨liftCmp h₁, liftCmp h₂, liftCmp h₃⟩
  · intro hσ a b c d hab hbc hcd hf
    have hne : p b ≠ p c := fun he => bond_excludes hf (h.inside hbc he)
    have hmid := adj_image h.mono h.onto hbc hne
    have hab' := h.mono hab.le
    have hcd' := h.mono hcd.le
    have hbc' := adj_lt hmid
    have project {i j : Fin n} (hij : π i < π j) : σ (p i) ≤ σ (p j) := by
      by_cases he : p i = p j
      · rw [he]
      · exact ((h.cross he).mp hij).le
    have ends : p a ≠ p b ∧ p c ≠ p d := by
      have sep : σ (p a) ≠ σ (p d) := σ.injective.ne (by omega)
      have midL : σ (p a) ≠ σ (p c) := σ.injective.ne (by omega)
      have midR : σ (p b) ≠ σ (p d) := σ.injective.ne (by omega)
      rcases hf with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
        have h₄ := project h₁ <;> have h₅ := project h₂ <;> have h₆ := project h₃ <;>
        constructor <;> intro he <;> have hh := congrArg σ he <;> omega
    apply hσ _ _ _ _ (lt_of_le_of_ne hab' ends.1) hmid (lt_of_le_of_ne hcd' ends.2)
    have down {i j : Fin n} (hne' : p i ≠ p j) (hlt : π i < π j) := (h.cross hne').mp hlt
    rcases hf with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact Or.inl ⟨down (by omega) h₁, down (by omega) h₂, down (by omega) h₃⟩
    · exact Or.inr ⟨down (by omega) h₁, down (by omega) h₂, down (by omega) h₃⟩


private noncomputable def rankPerm {n : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin n → α) (hf : Function.Injective f) : Perm n := by
  classical
  let e := Equiv.ofInjective f hf
  let r := Fintype.orderIsoFinOfCardEq (Set.range f)
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin n))
  exact e.trans r.symm.toEquiv

private theorem rankPerm_lt {n : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin n → α) (hf : Function.Injective f) (x y : Fin n) :
    rankPerm f hf x < rankPerm f hf y ↔ f x < f y := by
  classical
  unfold rankPerm
  exact OrderIso.lt_iff_lt _

private theorem perm_ext_lt {n : ℕ} {π τ : Perm n}
    (h : ∀ i j, π i < π j ↔ τ i < τ j) : π = τ := by
  let e := π.symm.trans τ
  have he : ∀ x y, e x < e y ↔ x < y := by
    intro x y
    simpa [e] using (h (π.symm x) (π.symm y)).symm
  let f : Fin n ≃o Fin n := OrderIso.ofRelIsoLT ⟨e, fun {a b} => he a b⟩
  have hf := Subsingleton.elim f (OrderIso.refl _)
  apply Equiv.ext
  intro x
  have hx := DFunLike.congr_fun hf (π x)
  change τ (π.symm (π x)) = π x at hx
  simpa using hx.symm

private def first {n : ℕ} (c : Composition n) (i : Fin c.length) : Fin n :=
  c.embedding i ⟨0, c.one_le_blocksFun i⟩

private theorem index_first {n : ℕ} (c : Composition n) (i : Fin c.length) :
    c.index (first c i) = i := c.index_embedding _ _

private theorem index_mono {n : ℕ} (c : Composition n) : Monotone c.index := by
  intro x y hxy
  by_contra! h
  have ht : (c.index y).val + 1 ≤ (c.index x).val := by omega
  have h₁ := c.monotone_sizeUpTo ht
  have h₂ := c.lt_sizeUpTo_index_succ y
  change y.val < c.sizeUpTo ((c.index y).val + 1) at h₂
  have h₃ := c.sizeUpTo_index_le x
  omega

/-- Only nonsingleton blocks carry an orientation. A true bit means decreasing. -/
abbrev Directions {n : ℕ} (c : Composition n) :=
  {i : Fin c.length // 1 < c.blocksFun i} → Bool

private def revBlock {n : ℕ} {c : Composition n} (o : Directions c) (i : Fin c.length) : Bool :=
  if h : 1 < c.blocksFun i then o ⟨i, h⟩ else false

private def oriented {n : ℕ} (b : Bool) (x : Fin n) := if b then x.rev else x

private def key {n : ℕ} (c : Composition n) (σ : Perm c.length) (o : Directions c)
    (x : Fin n) : Fin c.length ×ₗ Fin n :=
  toLex (σ (c.index x), oriented (revBlock o (c.index x)) x)

private theorem key_inj {n : ℕ} (c : Composition n) (σ : Perm c.length) (o : Directions c) :
    Function.Injective (key c σ o) := by
  intro x y h
  have h' := congrArg ofLex h
  have hi := σ.injective (congrArg Prod.fst h')
  have hj := congrArg Prod.snd h'
  change oriented (revBlock o (c.index x)) x = oriented (revBlock o (c.index y)) y at hj
  rw [hi] at hj
  cases hb : revBlock o (c.index y) <;> simp_all [oriented]

noncomputable def inflate {n : ℕ} (c : Composition n) (σ : Perm c.length) (o : Directions c) :
    Perm n := rankPerm _ (key_inj c σ o)

private theorem inflate_cross {n : ℕ} (c : Composition n) (σ : Perm c.length)
    (o : Directions c) {x y : Fin n} (h : c.index x ≠ c.index y) :
    inflate c σ o x < inflate c σ o y ↔ σ (c.index x) < σ (c.index y) := by
  rw [inflate, rankPerm_lt, key, key, Prod.Lex.toLex_lt_toLex]
  simp [h]

private theorem inflate_same {n : ℕ} (c : Composition n) (σ : Perm c.length)
    (o : Directions c) {x y : Fin n} (h : c.index x = c.index y) :
    inflate c σ o x < inflate c σ o y ↔
      (if revBlock o (c.index x) then y < x else x < y) := by
  rw [inflate, rankPerm_lt, key, key, Prod.Lex.toLex_lt_toLex]
  cases hb : revBlock o (c.index x) <;> simp [← h, oriented, hb]

private theorem value_bond {n : ℕ} (π : Perm n) {x y : Fin n} (hxy : x ≠ y)
    (h : ∀ z, ¬ (π x < π z ∧ π z < π y) ∧ ¬ (π y < π z ∧ π z < π x)) :
    Bond (π x) (π y) := by
  have hn := π.injective.ne hxy
  have step {a b : Fin n} (hlt : a < b) (hh : ∀ z : Fin n, ¬(a < z ∧ z < b)) : Adj a b := by
    let z : Fin n := ⟨a.val + 1, by omega⟩
    have := hh z
    change ¬ (a.val < a.val + 1 ∧ a.val + 1 < b.val) at this
    unfold Adj
    omega
  rcases lt_or_gt_of_ne hn with ha | ha
  · exact Or.inl (step ha fun z => by simpa using (h (π.symm z)).1)
  · exact Or.inr (step ha fun z => by simpa using (h (π.symm z)).2)

theorem inflate_isInflation {n : ℕ} (c : Composition n) (σ : Perm c.length) (o : Directions c) :
    IsInflation (inflate c σ o) σ c.index := by
  refine ⟨index_mono c, fun i => ⟨_, index_first c i⟩, inflate_cross c σ o, ?_⟩
  intro x y hxy he
  apply value_bond _ (adj_lt hxy).ne
  intro z
  by_cases hz : c.index x = c.index z
  · rw [inflate_same c σ o hz, inflate_same c σ o (hz.symm.trans he),
      inflate_same c σ o (he.symm.trans hz), inflate_same c σ o hz.symm, ← he, ← hz]
    cases revBlock o (c.index x) <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      unfold Adj at hxy <;> omega
  · rw [inflate_cross c σ o hz, inflate_cross c σ o (fun e => hz (he.trans e.symm)),
      inflate_cross c σ o (fun e => hz (he.trans e)), inflate_cross c σ o (Ne.symm hz), ← he]
    exact ⟨fun h => h.1.not_gt h.2, fun h => h.1.not_gt h.2⟩


def InternalBonds {n : ℕ} (c : Composition n) (π : Perm n) : Prop :=
  ∀ {x y : Fin n}, Adj x y → c.index x = c.index y → Bond (π x) (π y)

private def walk {n : ℕ} (c : Composition n) (π : Perm n) (i : Fin c.length) (t : ℕ) : ℤ :=
  if ht : t < c.blocksFun i then ((π (c.embedding i ⟨t, ht⟩)).val : ℤ) else 0

private theorem walk_neq {n : ℕ} {c : Composition n} {π : Perm n} {i : Fin c.length}
    {s t : ℕ} (hs : s < c.blocksFun i) (ht : t < c.blocksFun i) (hne : s ≠ t) :
    walk c π i s ≠ walk c π i t := by
  simp only [walk, dif_pos hs, dif_pos ht, ne_eq, Int.natCast_inj, Fin.val_inj,
    EmbeddingLike.apply_eq_iff_eq]
  exact fun he => hne (congrArg Fin.val he)

private theorem walk_steps {n : ℕ} {c : Composition n} {π : Perm n}
    (h : InternalBonds c π) (i : Fin c.length) (t : ℕ) (ht : t+1 < c.blocksFun i) :
    walk c π i (t+1) = walk c π i t + 1 ∨ walk c π i (t+1) = walk c π i t - 1 := by
  have ht' : t < c.blocksFun i := by omega
  let x := c.embedding i ⟨t, ht'⟩
  let y := c.embedding i ⟨t+1, ht⟩
  have ha : Adj x y := by simp [Adj, x, y, Nat.add_assoc]
  have hb := h ha (by simp [x, y])
  change (π x).val + 1 = (π y).val ∨ (π y).val + 1 = (π x).val at hb
  simp only [walk, dif_pos ht, dif_pos ht']
  change (↑(π y).val : ℤ) = ↑(π x).val + 1 ∨ (↑(π y).val : ℤ) = ↑(π x).val - 1
  omega

private theorem walk_line {n : ℕ} {c : Composition n} {π : Perm n} (h : InternalBonds c π)
    (i : Fin c.length) (t : ℕ) (ht : t < c.blocksFun i) :
    walk c π i t = if walk c π i 1 < walk c π i 0 then walk c π i 0 - t else walk c π i 0 + t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 => simp
    | 1 =>
      have hh := walk_steps h i 0 ht
      change walk c π i 1 = _ ∨ walk c π i 1 = _ at hh
      split <;> omega
    | t+2 =>
      have ha := ih t (by omega) (by omega)
      have hb := ih (t+1) (by omega) (by omega)
      have hc := walk_steps h i (t+1) ht
      change walk c π i (t+2) = _ ∨ walk c π i (t+2) = _ at hc
      have hd := walk_neq (π := π) (i := i) (s := t) (t := t+2) (by omega) ht (by omega)
      split at * <;> omega

private def getDirections {n : ℕ} (c : Composition n) (π : Perm n) : Directions c :=
  fun i => decide (walk c π i.val 1 < walk c π i.val 0)

private theorem within_cmp {n : ℕ} {c : Composition n} {π : Perm n} (h : InternalBonds c π)
    {x y : Fin n} (he : c.index x = c.index y) : π x < π y ↔
    (if revBlock (getDirections c π) (c.index x) then y < x else x < y) := by
  let i := c.index x
  obtain ⟨s, hs⟩ : ∃ s, c.embedding i s = x := ⟨_, c.embedding_comp_inv x⟩
  obtain ⟨t, ht⟩ : ∃ t, c.embedding i t = y :=
    (c.mem_range_embedding_iff'.mpr he)
  have ha := walk_line h i s.val s.isLt
  have hb := walk_line h i t.val t.isLt
  rw [show walk c π i s.val = (π x).val from by simp [walk, hs]] at ha
  rw [show walk c π i t.val = (π y).val from by simp [walk, ht]] at hb
  have hxs := congrArg Fin.val hs
  have hyt := congrArg Fin.val ht
  simp only [Composition.coe_embedding] at hxs hyt
  change π x < π y ↔ (if revBlock (getDirections c π) i then y < x else x < y)
  by_cases hl : 1 < c.blocksFun i
  · simp only [revBlock, dif_pos hl, getDirections, decide_eq_true_eq]
    split <;> rename_i hor <;> simp only [hor, if_false, if_true] at ha hb <;> omega
  · have hst : s = t := Fin.ext (by omega)
    have hxy := hs.symm.trans ((congrArg _ hst).trans ht)
    rw [hxy]
    split <;> simp

private theorem outside_cmp {n : ℕ} {c : Composition n} {π : Perm n} (h : InternalBonds c π)
    {i : Fin c.length} {z : Fin n} (hz : c.index z ≠ i) (t : Fin (c.blocksFun i)) :
    π (c.embedding i t) < π z ↔ π (first c i) < π z := by
  obtain ⟨t, ht⟩ := t
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t < c.blocksFun i := by omega
    let x := c.embedding i ⟨t, ht'⟩
    let y := c.embedding i ⟨t+1, ht⟩
    have ha : Adj x y := by simp [Adj, x, y, Nat.add_assoc]
    have hb := h ha (by simp [x, y])
    have hx : π x ≠ π z := π.injective.ne (fun e => hz (by rw [← e]; exact c.index_embedding _ _))
    have hy : π y ≠ π z := π.injective.ne (fun e => hz (by rw [← e]; exact c.index_embedding _ _))
    change (π y < π z) ↔ _
    rw [← ih ht']
    change (π y < π z) ↔ π x < π z
    unfold Bond Adj at hb
    omega

private def firstValues {n : ℕ} (c : Composition n) (π : Perm n) (i : Fin c.length) :=
  π (first c i)

private theorem firstValues_inj {n : ℕ} (c : Composition n) (π : Perm n) :
    Function.Injective (firstValues c π) := by
  intro i j he
  simpa only [index_first] using congrArg c.index (π.injective he)

private noncomputable def quotient {n : ℕ} (c : Composition n) (π : Perm n) : Perm c.length :=
  rankPerm _ (firstValues_inj c π)

private theorem across_cmp {n : ℕ} {c : Composition n} {π : Perm n} (h : InternalBonds c π)
    {x y : Fin n} (he : c.index x ≠ c.index y) :
    π x < π y ↔ quotient c π (c.index x) < quotient c π (c.index y) := by
  rw [quotient, rankPerm_lt]
  change π x < π y ↔ π (first c (c.index x)) < π (first c (c.index y))
  have ha := outside_cmp h (Ne.symm he) (c.invEmbedding x)
  rw [c.embedding_comp_inv] at ha
  rw [ha]
  have hz : c.index (first c (c.index x)) ≠ c.index y := by rwa [index_first]
  have hb := outside_cmp h hz (c.invEmbedding y)
  rw [c.embedding_comp_inv] at hb
  have hx := π.injective.ne (fun hxy : first c (c.index x) = y =>
    hz (congrArg c.index hxy))
  have hy := (firstValues_inj c π).ne he
  change π (first c (c.index x)) ≠ π (first c (c.index y)) at hy
  omega

private theorem reconstruct {n : ℕ} {c : Composition n} {π : Perm n} (h : InternalBonds c π) :
    inflate c (quotient c π) (getDirections c π) = π := by
  apply perm_ext_lt
  intro x y
  by_cases he : c.index x = c.index y
  · exact (inflate_same _ _ _ he).trans (within_cmp h he).symm
  · exact (inflate_cross _ _ _ he).trans (across_cmp h he).symm

private theorem quotient_inflate {n : ℕ} (c : Composition n) (σ : Perm c.length) (o : Directions c) :
    quotient c (inflate c σ o) = σ := by
  apply perm_ext_lt
  intro i j
  by_cases he : i = j
  · simp [he]
  · rw [quotient, rankPerm_lt]
    simpa only [firstValues, index_first] using
      (inflate_cross c σ o (x := first c i) (y := first c j) (by simpa only [index_first] using he))

private theorem directions_inflate {n : ℕ} (c : Composition n) (σ : Perm c.length) (o : Directions c) :
    getDirections c (inflate c σ o) = o := by
  funext ⟨i, hi⟩
  let x := c.embedding i ⟨0, c.one_le_blocksFun i⟩
  let y := c.embedding i ⟨1, hi⟩
  have he : c.index y = c.index x := by simp [x, y]
  have hlt : x < y := (c.embedding i).strictMono (show (⟨0, c.one_le_blocksFun i⟩ : Fin _) < ⟨1, hi⟩ from Nat.zero_lt_one)
  have hh := inflate_same c σ o he
  rw [show c.index y = i from c.index_embedding _ _, revBlock, dif_pos hi] at hh
  simp only [getDirections, walk, dif_pos hi, dif_pos (show 0 < c.blocksFun i by omega)]
  change decide ((↑(inflate c σ o y).val : ℤ) < ↑(inflate c σ o x).val) = o ⟨i, hi⟩
  cases hb : o ⟨i, hi⟩ <;> simp [hb] at hh ⊢ <;> omega

/-- For a prescribed composition, marking every internal edge is equivalent to a Baxter
quotient and one bit per nonsingleton part. Boundary edges are unrestricted. -/
noncomputable def markedBlockEquiv {n : ℕ} (c : Composition n) :
    {π : Perm n // IsBaxter π ∧ InternalBonds c π} ≃
    {σ : Perm c.length // IsBaxter σ} × Directions c where
  toFun π := (⟨quotient c π.val, (block_lemma ⟨index_mono c, fun i => ⟨_, index_first c i⟩,
    across_cmp π.property.2, π.property.2⟩).mp π.property.1⟩, getDirections c π.val)
  invFun q := ⟨inflate c q.1.val q.2,
    (block_lemma (inflate_isInflation _ _ _)).mpr q.1.property, (inflate_isInflation _ _ _).inside⟩
  left_inv π := Subtype.ext (reconstruct π.property.2)
  right_inv _ := Prod.ext (Subtype.ext (quotient_inflate _ _ _)) (directions_inflate _ _ _)


private def cutEquiv (n : ℕ) : Composition n ≃ Finset (Fin (n-1)) :=
  (compositionEquiv n).trans (compositionAsSetEquiv n)

private def markEquiv (n : ℕ) : Composition n ≃ Finset (Fin (n-1)) :=
  (cutEquiv n).trans ⟨compl, compl, compl_compl, compl_compl⟩

private theorem cut_mem {n : ℕ} (c : Composition n) (t : Fin (n-1)) :
    t ∈ cutEquiv n c ↔ ∃ b : Fin (c.length+1), c.sizeUpTo b = t.val + 1 := by
  change t ∈ ({i : Fin (n-1) | (⟨1+i.val, by omega⟩ : Fin (n+1)) ∈ c.boundaries} : Set _).toFinset ↔ _
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Composition.boundaries, Finset.mem_map,
    Finset.mem_univ, true_and]
  apply exists_congr
  intro b
  change (c.boundary b = _) ↔ _
  rw [Fin.ext_iff]
  change c.sizeUpTo b = 1 + t.val ↔ _
  omega

private theorem marked_iff {n : ℕ} (c : Composition n) (t : Fin (n-1)) :
    t ∈ markEquiv n c ↔ c.index (left t) = c.index (right t) := by
  change t ∈ (cutEquiv n c)ᶜ ↔ _
  rw [Finset.mem_compl, cut_mem]
  let x := left t
  let y := right t
  have hx : x.val = t.val := rfl
  have hy : y.val = t.val+1 := rfl
  have h₁ := c.sizeUpTo_index_le x
  have h₂ := c.lt_sizeUpTo_index_succ x
  change x.val < c.sizeUpTo ((c.index x).val+1) at h₂
  have h₃ := c.sizeUpTo_index_le y
  have h₄ := c.lt_sizeUpTo_index_succ y
  change y.val < c.sizeUpTo ((c.index y).val+1) at h₄
  change _ ↔ c.index x = c.index y
  constructor
  · intro hc
    by_contra hne
    have hlt := lt_of_le_of_ne (index_mono c (show x ≤ y by change x.val ≤ y.val; omega)) hne
    have hm := c.monotone_sizeUpTo (show (c.index x).val+1 ≤ (c.index y).val by omega)
    exact hc ⟨(c.index y).castSucc, by change c.sizeUpTo (c.index y).val = _; omega⟩
  · rintro he ⟨b, hb⟩
    rw [← he] at h₄
    rcases le_or_gt b.val (c.index x).val with hh | hh
    · have := c.monotone_sizeUpTo hh
      omega
    · have := c.monotone_sizeUpTo (show (c.index x).val+1 ≤ b.val by omega)
      omega

private theorem mark_subset {n : ℕ} (c : Composition n) (π : Perm n) :
    markEquiv n c ⊆ bonds π ↔ InternalBonds c π := by
  classical
  constructor
  · intro h x y ha he
    let i : Fin (n-1) := ⟨x.val, by unfold Adj at ha; omega⟩
    have hx : left i = x := rfl
    have hy : right i = y := Fin.ext ha
    have hi := h ((marked_iff c i).mpr (by rwa [hx, hy]))
    simpa [bonds, hx, hy] using hi
  · intro h i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (show Adj (left i) (right i) from rfl)
      ((marked_iff c i).mp hi)⟩

private def interior {n : ℕ} : Fin (n-1) ↪ Fin (n+1) where
  toFun t := ⟨t.val+1, by omega⟩
  inj' := fun a b he => Fin.ext (by have hh := congrArg Fin.val he; change a.val+1 = b.val+1 at hh; omega)

private theorem cut_card {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (cutEquiv n c).card + 1 = c.length := by
  classical
  let s := (cutEquiv n c).map interior
  have hB : c.boundaries = insert 0 (insert (Fin.last n) s) := by
    ext b
    have hz := c.toCompositionAsSet.zero_mem
    have hl := c.toCompositionAsSet.getLast_mem
    change (0 : Fin (n+1)) ∈ c.boundaries at hz
    change Fin.last n ∈ c.boundaries at hl
    by_cases h₀ : b = 0
    · simp [h₀, hz]
    by_cases h₁ : b = Fin.last n
    · simp [h₁, hl]
    have hb₀ : b.val ≠ 0 := by intro h; exact h₀ (Fin.ext h)
    have hb₁ : b.val ≠ n := by intro h; exact h₁ (Fin.ext h)
    let t : Fin (n-1) := ⟨b.val-1, by omega⟩
    have ht : interior t = b := Fin.ext (by change b.val-1+1 = b.val; omega)
    have mem : t ∈ cutEquiv n c ↔ b ∈ c.boundaries := by
      change (t ∈ ({i : Fin (n-1) | (⟨1+i.val, by omega⟩ : Fin (n+1)) ∈ c.boundaries} : Set _).toFinset) ↔ _
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      have he : (⟨1+t.val, by omega⟩ : Fin (n+1)) = b := Fin.ext (by change 1+(b.val-1) = b.val; omega)
      rw [he]
    simp only [Finset.mem_insert, h₀, h₁, false_or]
    rw [← mem]
    change t ∈ cutEquiv n c ↔ b ∈ (cutEquiv n c).map interior
    conv_rhs => rw [← ht]
    simp
  have hn₀ : (0 : Fin (n+1)) ≠ Fin.last n := by intro he; have hh := congrArg Fin.val he; change 0 = n at hh; omega
  have h₀ : (0 : Fin (n+1)) ∉ s := by
    rintro hh
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hh
    have h := congrArg Fin.val hi
    change i.val+1 = 0 at h
    omega
  have h₁ : Fin.last n ∉ s := by
    rintro hh
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hh
    have h := congrArg Fin.val hi
    change i.val+1 = n at h
    omega
  have hh := c.card_boundaries_eq_succ_length
  rw [hB, Finset.card_insert_of_notMem (by simpa [hn₀] using h₀), Finset.card_insert_of_notMem h₁,
    Finset.card_map] at hh
  omega

private theorem mark_card {n : ℕ} (c : Composition n) :
    (markEquiv n c).card = n-c.length := by
  by_cases hn : 0 < n
  · change ((cutEquiv n c)ᶜ).card = _
    rw [Finset.card_compl, Fintype.card_fin]
    have := cut_card hn c
    omega
  · have hh := (markEquiv n c).card_le_univ
    rw [Fintype.card_fin] at hh
    omega


/-- At fixed length and mark count the quotient, lengths and directions are unrestricted
apart from the Baxter condition on the quotient. -/
noncomputable def markedEquiv {n m : ℕ} (hm : m ≤ n) :
    (Σ s : {s : Finset (Fin (n-1)) // s.card = n-m},
      {π : Perm n // IsBaxter π ∧ s.val ⊆ bonds π}) ≃
    (Σ c : {c : Composition n // c.length = m},
      {σ : Perm c.val.length // IsBaxter σ} × Directions c.val) := by
  let e : {c : Composition n // c.length = m} ≃ {s : Finset (Fin (n-1)) // s.card = n-m} :=
    (markEquiv n).subtypeEquiv fun c => by
      have hc := c.length_le
      rw [mark_card]
      omega
  refine (Equiv.sigmaCongr e.symm fun s => ?_)
  let c := (e.symm s).val
  have he : markEquiv n c = s.val := congrArg Subtype.val (e.apply_symm_apply s)
  exact (Equiv.subtypeEquivRight fun π => and_congr_right fun _ =>
    he ▸ mark_subset c π).trans (markedBlockEquiv c)

private theorem shape_sum (n : ℕ) :
    (kingBaxterCount n : ℤ) = ∑ c : Composition n,
      (-1 : ℤ) ^ (n-c.length) * baxterCount c.length * Nat.card (Directions c) := by
  classical
  let B := {π : Perm n // IsBaxter π}
  have row (π : B) :
      ∑ s ∈ (bonds π.val).powerset, (-1 : ℤ)^s.card =
        ∑ c : Composition n, if markEquiv n c ⊆ bonds π.val then (-1 : ℤ)^(n-c.length) else 0 := by
    rw [← (markEquiv n).symm.sum_comp (fun c => if markEquiv n c ⊆ bonds π.val then
      (-1 : ℤ)^(n-c.length) else 0)]
    simp only [Equiv.apply_symm_apply]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext s; simp
    · intro s _
      have hh := mark_card ((markEquiv n).symm s)
      rw [Equiv.apply_symm_apply] at hh
      rw [hh]
  rw [marked_inclusion_exclusion]
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  let T := {π : Perm n // IsBaxter π ∧ InternalBonds c π}
  let e : {π : B // markEquiv n c ⊆ bonds π.val} ≃ T :=
    { toFun := fun π => ⟨π.val.val, π.val.property, (mark_subset c _).mp π.property⟩
      invFun := fun π => ⟨⟨π.val, π.property.1⟩, (mark_subset c _).mpr π.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Nat.card_congr (e.trans (markedBlockEquiv c))
  rw [Nat.card_prod, ← baxterCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  rw [← Finset.sum_filter, Finset.sum_const, hc]
  simp [mul_comm, mul_left_comm, mul_assoc]

private abbrev Lengths (α : Type*) [Fintype α] (n : ℕ) :=
  {f : α → ℕ // (∀ i, 0 < f i) ∧ ∑ i, f i = n}

private def makeComp {n m : ℕ} (f : Lengths (Fin m) n) : Composition n where
  blocks := List.ofFn f.val
  blocks_pos := by simpa only [List.mem_ofFn, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff] using f.property.1
  blocks_sum := by simpa [List.sum_ofFn] using f.property.2

private theorem makeComp_length {n m : ℕ} (f : Lengths (Fin m) n) :
    (makeComp f).length = m := List.length_ofFn

private def lengthsEquiv (n m : ℕ) : Lengths (Fin m) n ≃ {c : Composition n // c.length = m} where
  toFun f := ⟨makeComp f, makeComp_length f⟩
  invFun c := ⟨fun i => c.val.blocksFun (Fin.cast c.property.symm i),
    fun i => c.val.one_le_blocksFun _, by
      exact ((Fin.castOrderIso c.property.symm).toEquiv.sum_comp c.val.blocksFun).trans c.val.sum_blocksFun⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    simp [makeComp, Composition.blocksFun]
    rfl
  right_inv c := by
    apply Subtype.ext
    apply Composition.ext
    obtain ⟨c, rfl⟩ := c
    exact c.ofFn_blocksFun

private def reindexLengths {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (n : ℕ) :
    Lengths β n ≃ Lengths α n where
  toFun f := ⟨fun a => f.val (e a), fun a => f.property.1 (e a), (e.sum_comp f.val).trans f.property.2⟩
  invFun f := ⟨fun b => f.val (e.symm b), fun b => f.property.1 (e.symm b), (e.symm.sum_comp f.val).trans f.property.2⟩
  left_inv f := Subtype.ext (funext fun b => congrArg f.val (e.apply_symm_apply b))
  right_inv f := Subtype.ext (funext fun a => congrArg f.val (e.symm_apply_apply a))

private def cutLengthEquiv {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    {c : Composition n // c.length = m} ≃ {s : Finset (Fin (n-1)) // s.card = m-1} :=
  (cutEquiv n).subtypeEquiv fun c => by have := cut_card hn c; omega

private theorem lengths_card {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    (ha : 0 < Fintype.card α) : Nat.card (Lengths α n) = (n-1).choose (Fintype.card α - 1) := by
  classical
  let e := ((reindexLengths (Fintype.equivFin α) n).symm.trans (lengthsEquiv n _)).trans
    (cutLengthEquiv hn ha)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact Fintype.card_finset_len _ |>.trans (by rw [Fintype.card_fin])


private noncomputable instance lengthsFintype (n m : ℕ) : Fintype (Lengths (Fin m) n) :=
  Fintype.ofEquiv _ (lengthsEquiv n m).symm

private def longParts {n m : ℕ} (f : Lengths (Fin m) n) :=
  Finset.univ.filter fun i => 1 < f.val i

private def fill {m : ℕ} (s : Finset (Fin m)) (g : s → ℕ) (i : Fin m) :=
  (if h : i ∈ s then g ⟨i, h⟩ else 0) + 1

private theorem fill_sum {m : ℕ} (s : Finset (Fin m)) (g : s → ℕ) :
    ∑ i, fill s g i = (∑ i, g i) + m := by
  simp only [fill, Finset.sum_add_distrib, ← Finset.sum_attach_eq_sum_dite, ← Finset.univ_eq_attach,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rfl

private theorem fill_restore {m n : ℕ} {s : Finset (Fin m)} {f : Lengths (Fin m) n}
    (hs : longParts f = s) (i : Fin m) : fill s (fun j => f.val j.val - 1) i = f.val i := by
  have hp := f.property.1 i
  have hh : i ∈ s ↔ 1 < f.val i := by simp [← hs, longParts]
  by_cases hi : i ∈ s
  · simp only [fill, dif_pos hi]; omega
  · simp only [fill, dif_neg hi]; have := mt hh.mpr hi; omega

private def excessEquiv {m n : ℕ} (hm : m ≤ n) (s : Finset (Fin m)) :
    {f : Lengths (Fin m) n // longParts f = s} ≃ Lengths s (n-m) where
  toFun f := ⟨fun i => f.val.val i.val - 1, fun i => by
    have hi : i.val ∈ longParts f.val := f.property.symm ▸ i.property
    have hp := (Finset.mem_filter.mp hi).2
    change 0 < f.val.val i.val - 1
    omega, by
      have hh := fill_sum s (fun j => f.val.val j.val - 1)
      simp only [fill_restore f.property, f.val.property.2] at hh
      change (∑ i : s, (f.val.val i.val - 1)) = n-m
      omega⟩
  invFun g := ⟨⟨fill s g.val, fun i => Nat.succ_pos _, by
    rw [fill_sum, g.property.2]; omega⟩, by
      ext i
      simp only [longParts, fill]
      by_cases hi : i ∈ s
      · simp [hi, g.property.1 ⟨i, hi⟩]
      · simp [hi]⟩
  left_inv f := Subtype.ext (Subtype.ext (funext (fill_restore f.property)))
  right_inv g := Subtype.ext (funext fun i => by simp [fill, i.property])

private theorem directions_card {n m : ℕ} (f : Lengths (Fin m) n) :
    Nat.card (Directions (makeComp f)) = 2 ^ (longParts f).card := by
  classical
  let e := (Fin.castOrderIso (makeComp_length f)).toEquiv
  have he (i : Fin (makeComp f).length) : (makeComp f).blocksFun i = f.val (e i) := by
    change (List.ofFn f.val)[i.val] = f.val (e i)
    rw [List.getElem_ofFn]
    rfl
  let eqv : {i // 1 < (makeComp f).blocksFun i} ≃ (longParts f) :=
    e.subtypeEquiv fun i => by simp [longParts, he]
  rw [Directions, Nat.card_fun, Nat.card_congr eqv]
  simp [Nat.card_eq_fintype_card]

private noncomputable def profile (n m : ℕ) : ℕ :=
  ∑ c ∈ (Finset.univ.filter fun c : Composition n => c.length = m), Nat.card (Directions c)

private theorem profile_by_support {n m : ℕ} (hm : m ≤ n) :
    profile n m = ∑ s : Finset (Fin m), 2^s.card * Nat.card (Lengths s (n-m)) := by
  classical
  have hp : profile n m = ∑ f : Lengths (Fin m) n, 2^(longParts f).card := by
    unfold profile
    rw [Finset.sum_subtype _ (fun c => Finset.mem_filter_univ c) (fun c => Nat.card (Directions c))]
    exact (Fintype.sum_equiv (lengthsEquiv n m) _ _ fun f => (directions_card f).symm).symm
  rw [hp, ← Finset.sum_fiberwise' Finset.univ longParts (fun s : Finset (Fin m) => 2 ^ s.card)]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Nat.card_congr (excessEquiv hm s), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
  rfl

private theorem profile_diagonal (n : ℕ) : profile n n = 1 := by
  classical
  have hh : (Finset.univ.filter fun c : Composition n => c.length = n) = {Composition.ones n} := by
    ext c; simp [Composition.eq_ones_iff_length]
  have h₀ : IsEmpty {i : Fin (Composition.ones n).length // 1 < (Composition.ones n).blocksFun i} :=
    ⟨fun i => by simpa using i.property⟩
  simp [profile, hh, Directions, Nat.card_eq_fintype_card]

private theorem profile_binomial {n m : ℕ} (hm : m < n) :
    profile n m = ∑ j ∈ Finset.Icc 1 (min m (n-m)),
      2^j * m.choose j * (n-m-1).choose (j-1) := by
  classical
  let weight (j : ℕ) := 2^j * (n-m-1).choose (j-1)
  have he : 0 < n-m := by omega
  have hs (s : Finset (Fin m)) : 2^s.card * Nat.card (Lengths s (n-m)) =
      if s.card ∈ Finset.Icc 1 (min m (n-m)) then weight s.card else 0 := by
    by_cases h₀ : s.card = 0
    · have hempty := Finset.card_eq_zero.mp h₀
      subst s
      have : IsEmpty (Lengths (∅ : Finset (Fin m)) (n-m)) :=
        ⟨fun f => by have hf := f.property.2; simp at hf; omega⟩
      simp
    · rw [lengths_card he (by simpa using Nat.pos_of_ne_zero h₀), Fintype.card_coe]
      split
      · rfl
      · rename_i hh
        have hle : s.card ≤ m := by simpa using s.card_le_univ
        have hgt : n-m-1 < s.card-1 := by simp only [Finset.mem_Icc, le_min_iff] at hh; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.mul_zero]
  rw [profile_by_support hm.le]
  simp_rw [hs]
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_eq_sum_filter' _ _ Finset.card weight]
  apply Finset.sum_congr rfl
  intro j _
  simp [weight, Nat.mul_comm, Nat.mul_left_comm]

theorem kingBaxterCount_formula {n : ℕ} (hn : 0 < n) :
    (kingBaxterCount n : ℤ) = baxterCount n +
      ∑ m ∈ Finset.Ico 1 n, (-1 : ℤ)^(n-m) * baxterCount m *
        ∑ j ∈ Finset.Icc 1 (min m (n-m)),
          (2 : ℤ)^j * (m.choose j : ℤ) * ((n-m-1).choose (j-1) : ℤ) := by
  classical
  let w (m : ℕ) := (-1 : ℤ)^(n-m) * baxterCount m
  have hg : (kingBaxterCount n : ℤ) = ∑ m ∈ Finset.Icc 1 n, w m * profile n m := by
    rw [shape_sum n, ← Finset.sum_fiberwise_of_maps_to (g := Composition.length)
      (s := Finset.univ) (t := Finset.Icc 1 n)
      (fun c _ => Finset.mem_Icc.mpr ⟨c.length_pos_iff.mpr hn, c.length_le⟩)]
    apply Finset.sum_congr rfl
    intro m _
    simp only [profile, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [(Finset.mem_filter.mp hc).2]
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  rw [hg, ← Finset.add_sum_erase _ _ hmem, Finset.Icc_erase_right, profile_diagonal]
  simp only [w, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [profile_binomial (Finset.mem_Ico.mp hm).2]
  push_cast
  rfl

end BaxterKingPermutations
