import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Version B of generalized OOOOOOB

Coordinate `i` counts piles of size `i.val + 1`. A move removes a token
from one pile or from each nonempty pile, with normal play.
-/

namespace OooooobVersionB

open scoped BigOperators

abbrev Pos (n : ℕ) := Fin n → ℕ

def tokens {n : ℕ} (a : Pos n) : ℕ := ∑ i, (i.val + 1) * a i

def unioption {n : ℕ} (a : Pos n) (i : Fin n) : Pos n := fun j =>
  if j = i then a j - 1 else if j.val + 1 = i.val then a j + 1 else a j

def alloption {n : ℕ} (a : Pos n) : Pos n := fun j =>
  if h : j.val + 1 < n then a ⟨j.val + 1, h⟩ else 0

inductive Move {n : ℕ} (a : Pos n) : Pos n → Prop
  | uni (i : Fin n) (hi : 0 < a i) : Move a (unioption a i)
  | all (h : ∃ i, 0 < a i) : Move a (alloption a)

private theorem uni_lt {n} (a : Pos n) (i : Fin n) (hi : 0 < a i) :
    tokens (unioption a i) < tokens a := by
  let p : Fin n := ⟨i.val - 1, by omega⟩
  have e (j : Fin n) :
      (j.val + 1) * unioption a i j + (if i = j then i.val + 1 else 0) =
      (j.val + 1) * a j + (if p = j then i.val else 0) := by
    by_cases h : j = i
    · subst j
      simp only [unioption, ite_true]
      rw [← Nat.mul_succ, show (a i - 1).succ = a i by omega]
      split <;> simp_all [p, Fin.ext_iff]
      omega
    · simp only [unioption, if_neg h, if_neg (Ne.symm h), Nat.add_zero]
      by_cases hj : j.val + 1 = i.val
      · have hp : p = j := Fin.ext (by dsimp [p]; omega)
        simp [hj, hp, Nat.mul_add]
      · rw [if_neg hj]
        split
        · rename_i hp
          have := congrArg Fin.val hp
          dsimp [p] at this
          have : i.val = 0 := by omega
          simp [this]
        · simp
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => e j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  unfold tokens
  omega

private theorem all_lt {n} (a : Pos n) (ha : ∃ i, 0 < a i) :
    tokens (alloption a) < tokens a := by
  have shift : tokens (alloption a) = ∑ i, i.val * a i := by
    cases n with
    | zero => simp [tokens]
    | succ n =>
      unfold tokens
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i : Fin (n + 1) => i.val * a i)]
      simp [alloption, Fin.val_succ]
      rfl
  obtain ⟨i, hi⟩ := ha
  rw [shift]
  exact Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_right _ (Nat.le_succ _))
    ⟨i, Finset.mem_univ _, by simpa [Nat.add_mul] using hi⟩

private theorem move_lt {n} {a b : Pos n} (h : Move a b) : tokens b < tokens a := by
  cases h with
  | uni i hi => exact uni_lt _ _ hi
  | all ha => exact all_lt _ ha

def IsPPosition {n} (a : Pos n) : Prop := ∀ b, Move a b → ¬ IsPPosition b
termination_by tokens a
decreasing_by exact move_lt ‹_›

theorem isP_iff {n} (a : Pos n) : IsPPosition a ↔ ∀ b, Move a b → ¬ IsPPosition b := by
  rw [IsPPosition]

def kappa (c v : ℕ) : ℕ := if v ≤ c then v else c + 1 + (v - c - 1) % 2

private def rep (c v : ℕ) : ℕ := if v ≤ c + 3 then v else c + 2 + (v - c - 2) % 2

private theorem reps (c v : ℕ) :
    rep c v ≤ c + 3 ∧ (0 < rep c v ↔ 0 < v) ∧
    kappa c (rep c v) = kappa c v ∧ kappa c (rep c v + 1) = kappa c (v + 1) ∧
    kappa c (rep c v - 1) = kappa c (v - 1) := by
  unfold rep kappa
  split <;> split_ifs <;> omega

/-- It suffices to verify the normal-play recurrence on the box of side `c + 4`
for any classification depending only on the coordinatewise κ-images. -/
theorem kappa_periodicity_transfer {n c} (f : Pos n → Prop)
    (factor : ∀ a b, (∀ i, kappa c (a i) = kappa c (b i)) → (f a ↔ f b))
    (box : ∀ a, (∀ i, a i ≤ c + 3) → (f a ↔ ∀ b, Move a b → ¬ f b))
    (a : Pos n) : f a ↔ IsPPosition a := by
  induction a using (measure tokens).wf.induction with
  | h a ih =>
    let r : Pos n := fun i => rep c (a i)
    have base := factor r a (fun i => (reps c (a i)).2.2.1)
    have pos (i) : 0 < r i ↔ 0 < a i := (reps c (a i)).2.1
    have single (i) : f (unioption r i) ↔ f (unioption a i) := by
      apply factor
      intro j
      simp only [unioption]
      split <;> first | exact (reps c (a j)).2.2.2.2 | skip
      split
      · exact (reps c (a j)).2.2.2.1
      · exact (reps c (a j)).2.2.1
    have whole : f (alloption r) ↔ f (alloption a) := by
      apply factor
      intro j
      simp only [alloption]
      split
      · exact (reps c _).2.2.1
      · rfl
    rw [← base, box r (fun i => (reps c (a i)).1), isP_iff]
    constructor
    · intro no b hb
      rw [← ih b (move_lt hb)]
      cases hb with
      | uni i hi => exact fun h => no _ (.uni i ((pos i).2 hi)) ((single i).2 h)
      | all ha => exact fun h => no _ (.all (ha.imp fun i hi => (pos i).2 hi)) (whole.2 h)
    · intro no b hb
      cases hb with
      | uni i hi =>
        have m := Move.uni (a := a) i ((pos i).1 hi)
        exact fun h => no _ m ((ih _ (move_lt m)).1 ((single i).1 h))
      | all ha =>
        have m := Move.all (a := a) (ha.imp fun i hi => (pos i).1 hi)
        exact fun h => no _ m ((ih _ (move_lt m)).1 (whole.1 h))

/-! ## A finite strategy certificate

Each node stores twice the little-endian hexadecimal encoding of a position,
plus one for a P-position. At a P-node the checker requires a certified
N-child for every move. At an N-node one certified P-child suffices.
The token measure proves soundness even for an unsorted input tree.
-/

private inductive Tree
  | nil
  | node (left : Tree) (entry : ℕ) (right : Tree)

private def Tree.find (x : ℕ) : Tree → Option Bool
  | .nil => none
  | .node l e r =>
    if x < e / 2 then l.find x else if e / 2 < x then r.find x
    else some (e % 2 == 1)

private def Tree.every (f : ℕ → Bool) : Tree → Bool
  | .nil => true
  | .node l e r => f e && l.every f && r.every f

private theorem Tree.find_spec {f : ℕ → Bool} {x : ℕ} {p : Bool} {t : Tree}
    (h : t.every f = true) (hit : t.find x = some p) :
    ∃ e, e / 2 = x ∧ (e % 2 == 1) = p ∧ f e = true := by
  induction t with
  | nil => simp [Tree.find] at hit
  | node l e r il ir =>
    simp only [Tree.every, Bool.and_eq_true] at h
    simp only [Tree.find] at hit
    split at hit
    · exact il h.1.2 hit
    · split at hit
      · exact ir h.2 hit
      · exact ⟨e, by omega, Option.some.inj hit, h.1.1⟩

private def pack (a : Pos 6) : ℕ :=
  a 0 + 16 * (a 1 + 16 * (a 2 + 16 * (a 3 + 16 * (a 4 + 16 * a 5))))

private def unpack (x : ℕ) : Pos 6 := fun i => x / (16 ^ i.val) % 16

private def label (t : Tree) (a : Pos 6) : Option Bool :=
  if ∀ i, a i < 16 then t.find (pack a) else none

private theorem unpack_pack (a : Pos 6) (h : ∀ i, a i < 16) : unpack (pack a) = a := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  funext i
  fin_cases i
  all_goals first | change _ = a 0 | change _ = a 1 | change _ = a 2 |
      change _ = a 3 | change _ = a 4 | change _ = a 5
  all_goals norm_num [unpack, pack, Nat.mul_add]
  all_goals omega

private def edgeCheck (t : Tree) (a : Pos 6) (p : Bool) : Bool :=
  if p then decide (
    (∀ i, 0 < a i → label t (unioption a i) = some false) ∧
    ((∃ i, 0 < a i) → label t (alloption a) = some false))
  else decide (
    (∃ i, 0 < a i ∧ label t (unioption a i) = some true) ∨
    ((∃ i, 0 < a i) ∧ label t (alloption a) = some true))

private def checkEntry (t : Tree) (e : ℕ) : Bool :=
  edgeCheck t (unpack (e / 2)) (e % 2 == 1)

private theorem cert_sound (t : Tree) (checked : t.every (checkEntry t) = true)
    (a : Pos 6) (p : Bool) (hit : label t a = some p) : IsPPosition a ↔ p = true := by
  induction a using (measure tokens).wf.induction generalizing p with
  | h a ih =>
    unfold label at hit
    split at hit
    · rename_i bound
      obtain ⟨e, ex, ep, good⟩ := Tree.find_spec checked hit
      unfold checkEntry at good
      rw [ex, unpack_pack a bound, ep] at good
      cases p with
      | true =>
        simp only [edgeCheck, if_true, decide_eq_true_eq] at good
        simp only [iff_true]
        apply (isP_iff a).2
        intro b m
        have hb : label t b = some false := by
          cases m with
          | uni i hi => exact good.1 i hi
          | all ha => exact good.2 ha
        simpa using ih b (move_lt m) false hb
      | false =>
        simp only [edgeCheck, Bool.false_eq_true, if_false, decide_eq_true_eq] at good
        simp only [Bool.false_eq_true, iff_false]
        intro hp
        obtain (⟨i, hi, he⟩ | ⟨ha, he⟩) := good
        · have m := Move.uni (a := a) i hi
          exact (isP_iff a).1 hp _ m ((ih _ (move_lt m) true he).2 rfl)
        · have m := Move.all (a := a) ha
          exact (isP_iff a).1 hp _ m ((ih _ (move_lt m) true he).2 rfl)
    · contradiction

/-! The entries below describe the two winning strategies of the previous
player. Each hexadecimal numeral encodes one certified state and its label.
Small subtrees have separate reduction proofs to bound kernel work. -/

open Lean in
local macro "entries%[" xs:num,* "]" : term => do
  let entries := xs.getElems
  let rec build : Nat → Nat → Nat → MacroM (TSyntax `term)
    | 0, _, _ => `(Tree.nil)
    | f + 1, lo, len => do
      if len = 0 then return ← `(Tree.nil)
      let mid := len / 2
      let l ← build f lo mid
      let r ← build f (lo + mid + 1) (len - mid - 1)
      let e := entries[lo + mid]!
      `(Tree.node $l $e $r)
  build entries.size 0 entries.size

private theorem node_checked {t l r : Tree} {e : ℕ}
    (hl : l.every (checkEntry t) = true) (he : checkEntry t e = true)
    (hr : r.every (checkEntry t) = true) :
    (Tree.node l e r).every (checkEntry t) = true := by
  simp [Tree.every, hl, he, hr]

private def block0 : Tree := entries%[
    0x1, 0x2, 0x4, 0x6, 0x8, 0xa, 0xc, 0xe,
    0x10, 0x12, 0x14, 0x16, 0x18, 0x1a, 0x1c, 0x21,
    0x22, 0x25, 0x26, 0x29, 0x2a, 0x2d, 0x2e]

private def block1 : Tree := entries%[
    0x32, 0x35, 0x36, 0x39, 0x3a, 0x41, 0x42, 0x45,
    0x46, 0x49, 0x4a, 0x4d, 0x4e, 0x51, 0x52, 0x55,
    0x56, 0x59, 0x61, 0x62, 0x65, 0x66]

private def block2 : Tree := entries%[
    0x6a, 0x6d, 0x6e, 0x71, 0x72, 0x75, 0x76, 0x81,
    0x82, 0x85, 0x86, 0x89, 0x8a, 0x8d, 0x8e, 0x91,
    0x92, 0x95, 0xa1, 0xa2, 0xa5, 0xa6, 0xa9]

private def block3 : Tree := entries%[
    0xad, 0xae, 0xb1, 0xb2, 0xc1, 0xc2, 0xc5, 0xc6,
    0xc9, 0xca, 0xcd, 0xce, 0xd1, 0xe1, 0xe2, 0xe5,
    0xe6, 0xe9, 0xea, 0xed, 0xee, 0x101]

private def block4 : Tree := entries%[
    0x105, 0x106, 0x109, 0x10a, 0x10d, 0x121, 0x122, 0x125,
    0x126, 0x129, 0x12a, 0x141, 0x142, 0x145, 0x146, 0x149,
    0x161, 0x162, 0x165, 0x166, 0x181, 0x182, 0x185]

private def block5 : Tree := entries%[
    0x1a2, 0x1c1, 0x200, 0x202, 0x204, 0x206, 0x208, 0x20a,
    0x20c, 0x20e, 0x210, 0x212, 0x214, 0x216, 0x220, 0x223,
    0x224, 0x227, 0x228, 0x22b, 0x22c, 0x22f]

private def block6 : Tree := entries%[
    0x233, 0x234, 0x240, 0x244, 0x248, 0x24c, 0x250, 0x254,
    0x260, 0x263, 0x264, 0x267, 0x268, 0x26b, 0x26c, 0x26f,
    0x270, 0x273, 0x274, 0x280, 0x284, 0x288, 0x28c]

private def block7 : Tree := entries%[
    0x2a0, 0x2a3, 0x2a4, 0x2a7, 0x2a8, 0x2ab, 0x2ac, 0x2af,
    0x2c0, 0x2c4, 0x2c8, 0x2cc, 0x2e0, 0x2e3, 0x2e4, 0x2e7,
    0x2e8, 0x2eb, 0x2ec, 0x300, 0x304, 0x308]

private def block8 : Tree := entries%[
    0x323, 0x324, 0x327, 0x328, 0x340, 0x344, 0x360, 0x363,
    0x364, 0x380, 0x3a0, 0x400, 0x402, 0x404, 0x406, 0x408,
    0x40a, 0x40c, 0x40e, 0x410, 0x412, 0x414, 0x416]

private def block9 : Tree := entries%[
    0x422, 0x425, 0x426, 0x429, 0x42a, 0x42d, 0x42e, 0x431,
    0x432, 0x435, 0x440, 0x442, 0x444, 0x446, 0x448, 0x44a,
    0x44c, 0x44e, 0x450, 0x452, 0x454, 0x461]

private def block10 : Tree := entries%[
    0x465, 0x466, 0x469, 0x46a, 0x46d, 0x46e, 0x471, 0x472,
    0x480, 0x482, 0x484, 0x486, 0x488, 0x48a, 0x48c, 0x48e,
    0x490, 0x4a1, 0x4a2, 0x4a5, 0x4a6, 0x4a9, 0x4aa]

private def block11 : Tree := entries%[
    0x4ae, 0x4c0, 0x4c2, 0x4c4, 0x4c6, 0x4c8, 0x4ca, 0x4cc,
    0x4e1, 0x4e2, 0x4e5, 0x4e6, 0x4e9, 0x4ea, 0x500, 0x502,
    0x504, 0x506, 0x508, 0x521, 0x522, 0x525]

private def block12 : Tree := entries%[
    0x540, 0x542, 0x544, 0x561, 0x562, 0x580, 0x600, 0x602,
    0x604, 0x606, 0x608, 0x60a, 0x60c, 0x60e, 0x610, 0x612,
    0x614, 0x616, 0x621, 0x622, 0x625, 0x626, 0x629]

private def block13 : Tree := entries%[
    0x62d, 0x62e, 0x631, 0x632, 0x635, 0x640, 0x642, 0x644,
    0x646, 0x648, 0x64a, 0x64c, 0x64e, 0x650, 0x652, 0x661,
    0x662, 0x665, 0x666, 0x669, 0x66a, 0x66d]

private def block14 : Tree := entries%[
    0x671, 0x680, 0x682, 0x684, 0x686, 0x688, 0x68a, 0x68c,
    0x68e, 0x6a1, 0x6a2, 0x6a5, 0x6a6, 0x6a9, 0x6aa, 0x6ad,
    0x6c0, 0x6c2, 0x6c4, 0x6c6, 0x6c8, 0x6ca]

private def block15 : Tree := entries%[
    0x6e2, 0x6e5, 0x6e6, 0x6e9, 0x700, 0x702, 0x704, 0x706,
    0x721, 0x722, 0x725, 0x740, 0x742, 0x761, 0x800, 0x802,
    0x804, 0x806, 0x808, 0x80a, 0x80c, 0x80e]

private def block16 : Tree := entries%[
    0x812, 0x814, 0x821, 0x822, 0x825, 0x826, 0x829, 0x82a,
    0x82d, 0x82e, 0x831, 0x840, 0x842, 0x844, 0x846, 0x848,
    0x84a, 0x84c, 0x84e, 0x850, 0x861, 0x862, 0x865]

private def block17 : Tree := entries%[
    0x869, 0x86a, 0x86d, 0x880, 0x882, 0x884, 0x886, 0x888,
    0x88a, 0x88c, 0x8a1, 0x8a2, 0x8a5, 0x8a6, 0x8a9, 0x8c0,
    0x8c2, 0x8c4, 0x8c6, 0x8c8, 0x8e1, 0x8e2]

private def block18 : Tree := entries%[
    0x900, 0x902, 0x904, 0x921, 0x940, 0xa00, 0xa02, 0xa04,
    0xa06, 0xa08, 0xa0a, 0xa0c, 0xa0e, 0xa10, 0xa12, 0xa21,
    0xa22, 0xa25, 0xa26, 0xa29, 0xa2a, 0xa2d, 0xa2e]

private def block19 : Tree := entries%[
    0xa40, 0xa42, 0xa44, 0xa46, 0xa48, 0xa4a, 0xa4c, 0xa4e,
    0xa61, 0xa62, 0xa65, 0xa66, 0xa69, 0xa6a, 0xa6d, 0xa80,
    0xa82, 0xa84, 0xa86, 0xa88, 0xa8a, 0xaa1]

private def block20 : Tree := entries%[
    0xaa5, 0xaa6, 0xaa9, 0xac0, 0xac2, 0xac4, 0xac6, 0xae1,
    0xae2, 0xae5, 0xb00, 0xb02, 0xb21, 0xc00, 0xc02, 0xc04,
    0xc06, 0xc08, 0xc0a, 0xc0c, 0xc0e, 0xc10, 0xc21]

private def block21 : Tree := entries%[
    0xc25, 0xc26, 0xc29, 0xc2a, 0xc2d, 0xc40, 0xc42, 0xc44,
    0xc46, 0xc48, 0xc4a, 0xc4c, 0xc61, 0xc62, 0xc65, 0xc66,
    0xc69, 0xc80, 0xc82, 0xc84, 0xc86, 0xc88]

private def block22 : Tree := entries%[
    0xca2, 0xca5, 0xcc0, 0xcc2, 0xcc4, 0xce1, 0xd00, 0xe00,
    0xe02, 0xe04, 0xe06, 0xe08, 0xe0a, 0xe0c, 0xe0e, 0xe21,
    0xe22, 0xe25, 0xe26, 0xe29, 0xe2a, 0xe2d]

private def block23 : Tree := entries%[
    0xe42, 0xe44, 0xe46, 0xe48, 0xe4a, 0xe61, 0xe62, 0xe65,
    0xe66, 0xe69, 0xe80, 0xe82, 0xe84, 0xe86, 0xea1, 0xea2,
    0xea5, 0xec0, 0xec2, 0xee1, 0x1000, 0x1002]

private def block24 : Tree := entries%[
    0x1006, 0x1008, 0x100a, 0x100c, 0x1021, 0x1022, 0x1025, 0x1026,
    0x1029, 0x1040, 0x1042, 0x1044, 0x1046, 0x1048, 0x1061, 0x1062,
    0x1065, 0x1080, 0x1082, 0x1084, 0x10a1, 0x10c0, 0x1200]

private def block25 : Tree := entries%[
    0x1204, 0x1206, 0x1208, 0x120a, 0x1221, 0x1222, 0x1225, 0x1226,
    0x1229, 0x1240, 0x1242, 0x1244, 0x1246, 0x1261, 0x1262, 0x1265,
    0x1280, 0x1282, 0x12a1, 0x1400, 0x1402, 0x1404]

private def block26 : Tree := entries%[
    0x1408, 0x1421, 0x1422, 0x1425, 0x1440, 0x1442, 0x1444, 0x1461,
    0x1480, 0x1600, 0x1602, 0x1604, 0x1606, 0x1621, 0x1622, 0x1625,
    0x1640, 0x1642, 0x1661, 0x1800, 0x1802, 0x1804, 0x1821]

private def block27 : Tree := entries%[
    0x1a00, 0x1a02, 0x1a21, 0x1c00, 0x2001, 0x2002, 0x2005, 0x2021,
    0x2022, 0x2041, 0x2042, 0x2061, 0x2062, 0x2066, 0x2081, 0x2082,
    0x2085, 0x2086, 0x20a1, 0x20a2, 0x20a5, 0x20c1]

private def block28 : Tree := entries%[
    0x20e1, 0x20e2, 0x20e6, 0x2101, 0x2102, 0x2121, 0x2122, 0x2126,
    0x2141, 0x2142, 0x2161, 0x2162, 0x2200, 0x2220, 0x2224, 0x2228,
    0x2240, 0x2243, 0x2244, 0x2247, 0x2260, 0x2264, 0x2280]

private def block29 : Tree := entries%[
    0x2284, 0x22a0, 0x22a4, 0x22a8, 0x22c0, 0x22c3, 0x22c4, 0x22c7,
    0x22e0, 0x22e4, 0x22e8, 0x2300, 0x2303, 0x2304, 0x2307, 0x2320,
    0x2324, 0x2340, 0x2343, 0x2460, 0x2462, 0x2481]

private def block30 : Tree := entries%[
    0x24a2, 0x24a6, 0x24e0, 0x24e2, 0x24e6, 0x2520, 0x2522, 0x2560,
    0x2620, 0x2622, 0x2624, 0x2628, 0x262c, 0x2630, 0x2641, 0x2660,
    0x2662, 0x2664, 0x2668, 0x266c, 0x2681, 0x26a0]

private def block31 : Tree := entries%[
    0x26a4, 0x26a8, 0x26c1, 0x26e0, 0x26e2, 0x26e4, 0x2701, 0x2720,
    0x2722, 0x2741, 0x2801, 0x2802, 0x2805, 0x2806, 0x2809, 0x280a,
    0x280d, 0x280e, 0x2811, 0x2820, 0x2822, 0x2824]

private def block32 : Tree := entries%[
    0x282a, 0x282e, 0x2841, 0x2842, 0x2845, 0x2846, 0x2849, 0x284a,
    0x284d, 0x2860, 0x2862, 0x2864, 0x2866, 0x286a, 0x2881, 0x2882,
    0x2885, 0x2886, 0x2889, 0x28a0, 0x28a2, 0x28a4, 0x28a6]

private def block33 : Tree := entries%[
    0x28c2, 0x28c5, 0x28e0, 0x28e2, 0x28e4, 0x2901, 0x2920, 0x2a01,
    0x2a02, 0x2a05, 0x2a20, 0x2a22, 0x2a24, 0x2a26, 0x2a28, 0x2a2c,
    0x2a41, 0x2a42, 0x2a45, 0x2a60, 0x2a62, 0x2a64]

private def block34 : Tree := entries%[
    0x2a68, 0x2a81, 0x2a82, 0x2a85, 0x2aa0, 0x2aa2, 0x2aa4, 0x2aa6,
    0x2ac1, 0x2ac2, 0x2ac5, 0x2ae0, 0x2ae2, 0x2c01, 0x2c02, 0x2c05,
    0x2c06, 0x2c09, 0x2c0a, 0x2c0d, 0x2c20, 0x2c22, 0x2c24]

private def block35 : Tree := entries%[
    0x2c28, 0x2c2a, 0x2c41, 0x2c42, 0x2c45, 0x2c46, 0x2c49, 0x2c60,
    0x2c62, 0x2c64, 0x2c66, 0x2c68, 0x2c81, 0x2c82, 0x2c85, 0x2ca0,
    0x2ca2, 0x2ca4, 0x2cc1, 0x2ce0, 0x2e01, 0x2e02]

private def block36 : Tree := entries%[
    0x2e06, 0x2e09, 0x2e20, 0x2e22, 0x2e24, 0x2e26, 0x2e28, 0x2e2a,
    0x2e41, 0x2e42, 0x2e45, 0x2e46, 0x2e49, 0x2e60, 0x2e62, 0x2e64,
    0x2e66, 0x2e81, 0x2e82, 0x2e85, 0x2ea0, 0x2ea2, 0x2ec1]

private def block37 : Tree := entries%[
    0x3002, 0x3005, 0x3006, 0x3009, 0x3020, 0x3022, 0x3024, 0x3026,
    0x3028, 0x3041, 0x3042, 0x3045, 0x3060, 0x3062, 0x3064, 0x3081,
    0x30a0, 0x3201, 0x3202, 0x3205, 0x3206, 0x3209]

private def block38 : Tree := entries%[
    0x3222, 0x3224, 0x3226, 0x3241, 0x3242, 0x3245, 0x3260, 0x3262,
    0x3281, 0x3401, 0x3402, 0x3405, 0x3420, 0x3422, 0x3424, 0x3441,
    0x3460, 0x3601, 0x3602, 0x3605, 0x3620, 0x3622, 0x3641]

private def block39 : Tree := entries%[
    0x3820, 0x3a01, 0x4001, 0x4002, 0x4021, 0x4022, 0x4041, 0x4042,
    0x4046, 0x4061, 0x4062, 0x4065, 0x4066, 0x4081, 0x4082, 0x4085,
    0x40a1, 0x40a2, 0x40c1, 0x40c2, 0x40c6, 0x40e1]

private def block40 : Tree := entries%[
    0x4101, 0x4102, 0x4106, 0x4121, 0x4122, 0x4141, 0x4142, 0x4200,
    0x4204, 0x4208, 0x420c, 0x4210, 0x4214, 0x4240, 0x4244, 0x4248,
    0x424c, 0x4250, 0x4260, 0x4263, 0x4264, 0x4280, 0x4284]

private def block41 : Tree := entries%[
    0x428c, 0x42a0, 0x42a3, 0x42a4, 0x42a7, 0x42c0, 0x42c4, 0x42c8,
    0x42e0, 0x42e3, 0x42e4, 0x42e7, 0x4300, 0x4304, 0x4320, 0x4323,
    0x4340, 0x4440, 0x4442, 0x4461, 0x4462, 0x4480]

private def block42 : Tree := entries%[
    0x4486, 0x44a1, 0x44a2, 0x44a5, 0x44a6, 0x44c0, 0x44c2, 0x44e1,
    0x44e2, 0x4500, 0x4502, 0x4521, 0x4522, 0x4540, 0x4600, 0x4602,
    0x4604, 0x4608, 0x460c, 0x4610, 0x4621, 0x4622, 0x4640]

private def block43 : Tree := entries%[
    0x4644, 0x4648, 0x464c, 0x4661, 0x4662, 0x4680, 0x4682, 0x4684,
    0x4688, 0x46a1, 0x46a2, 0x46c0, 0x46c2, 0x46c4, 0x46e1, 0x46e2,
    0x4700, 0x4702, 0x4721, 0x4800, 0x4803, 0x4804]

private def block44 : Tree := entries%[
    0x4823, 0x4824, 0x4840, 0x4843, 0x4844, 0x4860, 0x4863, 0x4864,
    0x4880, 0x4883, 0x4884, 0x48a0, 0x48a3, 0x48a4, 0x48c0, 0x48c3,
    0x48c4, 0x48e0, 0x48e3, 0x4900, 0x4a00, 0x4a02, 0x4a04]

private def block45 : Tree := entries%[
    0x4a0c, 0x4a21, 0x4a22, 0x4a40, 0x4a42, 0x4a44, 0x4a46, 0x4a48,
    0x4a61, 0x4a62, 0x4a65, 0x4a66, 0x4a80, 0x4a82, 0x4a84, 0x4a86,
    0x4aa1, 0x4aa2, 0x4aa5, 0x4ac0, 0x4ac2, 0x4ae1]

private def block46 : Tree := entries%[
    0x4c03, 0x4c04, 0x4c08, 0x4c20, 0x4c23, 0x4c24, 0x4c27, 0x4c28,
    0x4c40, 0x4c43, 0x4c44, 0x4c47, 0x4c48, 0x4c60, 0x4c63, 0x4c64,
    0x4c67, 0x4c80, 0x4c83, 0x4c84, 0x4ca0, 0x4ca3]

private def block47 : Tree := entries%[
    0x4e00, 0x4e02, 0x4e04, 0x4e06, 0x4e08, 0x4e0a, 0x4e21, 0x4e22,
    0x4e25, 0x4e26, 0x4e29, 0x4e40, 0x4e42, 0x4e44, 0x4e46, 0x4e61,
    0x4e62, 0x4e65, 0x4e80, 0x4e82, 0x4ea1, 0x5000]

private def block48 : Tree := entries%[
    0x5004, 0x5007, 0x5008, 0x5020, 0x5023, 0x5024, 0x5027, 0x5040,
    0x5043, 0x5044, 0x5060, 0x5063, 0x5080, 0x5200, 0x5202, 0x5204,
    0x5206, 0x5221, 0x5222, 0x5225, 0x5240, 0x5242, 0x5261]

private def block49 : Tree := entries%[
    0x5403, 0x5404, 0x5420, 0x5423, 0x5440, 0x5600, 0x5602, 0x5621,
    0x5800, 0x6001, 0x6002, 0x6005, 0x6006, 0x6009, 0x600a, 0x600d,
    0x600e, 0x6011, 0x6012, 0x6015, 0x6022, 0x6026]

private def block50 : Tree := entries%[
    0x602e, 0x6032, 0x6041, 0x6042, 0x6045, 0x6046, 0x6049, 0x604a,
    0x604d, 0x604e, 0x6051, 0x6061, 0x6062, 0x6065, 0x6066, 0x606a,
    0x606e, 0x6081, 0x6082, 0x6085, 0x6086, 0x6089, 0x608a]

private def block51 : Tree := entries%[
    0x60a1, 0x60a2, 0x60a6, 0x60aa, 0x60c1, 0x60c2, 0x60c5, 0x60c6,
    0x60c9, 0x60e1, 0x60e2, 0x60e6, 0x6101, 0x6102, 0x6105, 0x6122,
    0x6141, 0x6142, 0x6200, 0x6204, 0x6208, 0x620c]

private def block52 : Tree := entries%[
    0x6214, 0x6220, 0x6224, 0x6228, 0x622c, 0x6230, 0x6240, 0x6244,
    0x6248, 0x624c, 0x6250, 0x6260, 0x6263, 0x6264, 0x6268, 0x626c,
    0x6280, 0x6284, 0x6288, 0x628c, 0x62a0, 0x62a3, 0x62a4]

private def block53 : Tree := entries%[
    0x62a8, 0x62c0, 0x62c4, 0x62c8, 0x62e0, 0x62e3, 0x62e4, 0x6300,
    0x6304, 0x6320, 0x6323, 0x6340, 0x6401, 0x6402, 0x6405, 0x6406,
    0x6409, 0x640a, 0x640d, 0x640e, 0x6411, 0x6422]

private def block54 : Tree := entries%[
    0x642a, 0x642e, 0x6441, 0x6442, 0x6445, 0x6446, 0x6449, 0x644a,
    0x644d, 0x6462, 0x6466, 0x646a, 0x6481, 0x6482, 0x6485, 0x6486,
    0x6489, 0x64a2, 0x64a6, 0x64c1, 0x64c2, 0x64c5]

private def block55 : Tree := entries%[
    0x6501, 0x6600, 0x6604, 0x6608, 0x660c, 0x6610, 0x6620, 0x6624,
    0x6628, 0x662c, 0x6640, 0x6644, 0x6648, 0x664c, 0x6660, 0x6664,
    0x6668, 0x6680, 0x6684, 0x6688, 0x66a0, 0x66a4]

private def block56 : Tree := entries%[
    0x66c4, 0x66e0, 0x6700, 0x6801, 0x6802, 0x6805, 0x6806, 0x6809,
    0x680a, 0x680d, 0x6822, 0x6826, 0x682a, 0x6841, 0x6842, 0x6845,
    0x6846, 0x6849, 0x6862, 0x6866, 0x6881, 0x6882, 0x6885]

private def block57 : Tree := entries%[
    0x68c1, 0x6a00, 0x6a04, 0x6a08, 0x6a0c, 0x6a20, 0x6a24, 0x6a28,
    0x6a40, 0x6a44, 0x6a48, 0x6a60, 0x6a64, 0x6a80, 0x6a84, 0x6aa0,
    0x6aa2, 0x6ac0, 0x6c01, 0x6c02, 0x6c05, 0x6c06]

private def block58 : Tree := entries%[
    0x6c22, 0x6c26, 0x6c41, 0x6c42, 0x6c45, 0x6c60, 0x6c62, 0x6c64,
    0x6c81, 0x6ca0, 0x6e00, 0x6e04, 0x6e08, 0x6e20, 0x6e22, 0x6e24,
    0x6e26, 0x6e40, 0x6e42, 0x6e44, 0x6e60, 0x6e62, 0x6e80]

private def block59 : Tree := entries%[
    0x7002, 0x7005, 0x7020, 0x7022, 0x7024, 0x7041, 0x7060, 0x7200,
    0x7202, 0x7204, 0x7220, 0x7222, 0x7240, 0x7420, 0x7600, 0x8001,
    0x8002, 0x8005, 0x8006, 0x8009, 0x800a, 0x800d]

private def block60 : Tree := entries%[
    0x8011, 0x8012, 0x8015, 0x8022, 0x8025, 0x8026, 0x802a, 0x802e,
    0x8032, 0x8041, 0x8042, 0x8045, 0x8046, 0x8049, 0x804a, 0x804d,
    0x804e, 0x8051, 0x8061, 0x8062, 0x8066, 0x806a, 0x806e]

private def block61 : Tree := entries%[
    0x8082, 0x8085, 0x8086, 0x8089, 0x808a, 0x808d, 0x80a2, 0x80a6,
    0x80aa, 0x80c1, 0x80c2, 0x80c5, 0x80c6, 0x80c9, 0x80e1, 0x80e2,
    0x80e6, 0x8101, 0x8102, 0x8105, 0x8121, 0x8122]

private def block62 : Tree := entries%[
    0x8200, 0x8204, 0x8208, 0x820c, 0x8210, 0x8220, 0x8223, 0x8224,
    0x8228, 0x822c, 0x8230, 0x8240, 0x8244, 0x8248, 0x824c, 0x8260,
    0x8264, 0x8268, 0x826c, 0x8280, 0x8284, 0x8288]

private def block63 : Tree := entries%[
    0x82a4, 0x82a8, 0x82c0, 0x82c4, 0x82e0, 0x82e4, 0x8300, 0x8320,
    0x8401, 0x8402, 0x8405, 0x8406, 0x8409, 0x840a, 0x840d, 0x840e,
    0x8411, 0x8421, 0x8422, 0x8426, 0x842a, 0x842e]

private def block64 : Tree := entries%[
    0x8442, 0x8445, 0x8446, 0x8449, 0x844a, 0x844d, 0x8462, 0x8466,
    0x846a, 0x8481, 0x8482, 0x8485, 0x8486, 0x8489, 0x84a1, 0x84a2,
    0x84a6, 0x84c1, 0x84c2, 0x84c5, 0x84e1, 0x84e2, 0x8501]

private def block65 : Tree := entries%[
    0x8604, 0x8608, 0x860c, 0x8620, 0x8624, 0x8628, 0x862c, 0x8640,
    0x8644, 0x8648, 0x8660, 0x8664, 0x8668, 0x8680, 0x8684, 0x86a0,
    0x86a4, 0x86c0, 0x86e0, 0x8801, 0x8802, 0x8805]

private def block66 : Tree := entries%[
    0x8809, 0x880a, 0x880d, 0x8822, 0x8826, 0x882a, 0x8841, 0x8842,
    0x8845, 0x8846, 0x8849, 0x8862, 0x8866, 0x8881, 0x8882, 0x8885,
    0x88a1, 0x88a2, 0x88c1, 0x8a00, 0x8a04, 0x8a08, 0x8a20]

private def block67 : Tree := entries%[
    0x8a28, 0x8a40, 0x8a44, 0x8a60, 0x8a63, 0x8a64, 0x8a80, 0x8a82,
    0x8aa0, 0x8c01, 0x8c02, 0x8c05, 0x8c06, 0x8c09, 0x8c22, 0x8c26,
    0x8c41, 0x8c42, 0x8c45, 0x8c61, 0x8c62, 0x8c81]

private def block68 : Tree := entries%[
    0x8e04, 0x8e20, 0x8e24, 0x8e40, 0x8e42, 0x8e60, 0x9001, 0x9002,
    0x9005, 0x9022, 0x9041, 0x9200, 0x9202, 0x9220, 0x9401, 0xa001,
    0xa002, 0xa005, 0xa006, 0xa009, 0xa00a, 0xa00d, 0xa00e]

private def block69 : Tree := entries%[
    0xa021, 0xa022, 0xa025, 0xa026, 0xa02a, 0xa02e, 0xa041, 0xa042,
    0xa045, 0xa046, 0xa049, 0xa04a, 0xa04d, 0xa061, 0xa062, 0xa066,
    0xa06a, 0xa081, 0xa082, 0xa085, 0xa086, 0xa089]

private def block70 : Tree := entries%[
    0xa0a6, 0xa0c1, 0xa0c2, 0xa0c5, 0xa0c6, 0xa0e1, 0xa0e2, 0xa0e5,
    0xa101, 0xa102, 0xa200, 0xa204, 0xa208, 0xa20c, 0xa210, 0xa220,
    0xa223, 0xa224, 0xa228, 0xa22c, 0xa240, 0xa244, 0xa248]

private def block71 : Tree := entries%[
    0xa260, 0xa264, 0xa268, 0xa280, 0xa284, 0xa288, 0xa2a0, 0xa2a4,
    0xa2c0, 0xa2c4, 0xa2e0, 0xa300, 0xa401, 0xa402, 0xa405, 0xa406,
    0xa409, 0xa40a, 0xa40d, 0xa421, 0xa422, 0xa426]

private def block72 : Tree := entries%[
    0xa441, 0xa442, 0xa445, 0xa446, 0xa449, 0xa462, 0xa466, 0xa481,
    0xa482, 0xa485, 0xa4a2, 0xa4c1, 0xa4c2, 0xa600, 0xa604, 0xa608,
    0xa60c, 0xa620, 0xa624, 0xa628, 0xa640, 0xa644, 0xa648]

private def block73 : Tree := entries%[
    0xa664, 0xa680, 0xa684, 0xa6a0, 0xa6a3, 0xa6c0, 0xa801, 0xa802,
    0xa805, 0xa806, 0xa809, 0xa822, 0xa826, 0xa841, 0xa842, 0xa845,
    0xa862, 0xa881, 0xa882, 0xa8a1, 0xaa00, 0xaa04]

private def block74 : Tree := entries%[
    0xaa20, 0xaa24, 0xaa40, 0xaa44, 0xaa60, 0xaa63, 0xaa80, 0xac01,
    0xac02, 0xac05, 0xac06, 0xac21, 0xac22, 0xac25, 0xac41, 0xac42,
    0xac61, 0xae00, 0xae04, 0xae20, 0xae23, 0xae40, 0xb001]

private def block75 : Tree := entries%[
    0xb021, 0xb200, 0xc001, 0xc002, 0xc005, 0xc006, 0xc009, 0xc00a,
    0xc00d, 0xc00e, 0xc011, 0xc021, 0xc022, 0xc026, 0xc02a, 0xc02e,
    0xc041, 0xc042, 0xc045, 0xc046, 0xc049, 0xc04a]

private def block76 : Tree := entries%[
    0xc062, 0xc066, 0xc06a, 0xc081, 0xc082, 0xc085, 0xc086, 0xc089,
    0xc0a2, 0xc0a6, 0xc0c1, 0xc0c2, 0xc0c5, 0xc0e1, 0xc0e2, 0xc101,
    0xc200, 0xc204, 0xc208, 0xc20c, 0xc220, 0xc224, 0xc228]

private def block77 : Tree := entries%[
    0xc240, 0xc244, 0xc248, 0xc260, 0xc264, 0xc268, 0xc280, 0xc284,
    0xc2a0, 0xc2a4, 0xc2c0, 0xc2e0, 0xc401, 0xc402, 0xc405, 0xc406,
    0xc409, 0xc40a, 0xc40d, 0xc422, 0xc426, 0xc42a]

private def block78 : Tree := entries%[
    0xc442, 0xc445, 0xc446, 0xc449, 0xc462, 0xc466, 0xc481, 0xc482,
    0xc485, 0xc4a1, 0xc4a2, 0xc4c1, 0xc600, 0xc604, 0xc608, 0xc620,
    0xc624, 0xc628, 0xc640, 0xc644, 0xc660, 0xc664]

private def block79 : Tree := entries%[
    0xc6a0, 0xc801, 0xc802, 0xc805, 0xc806, 0xc809, 0xc822, 0xc826,
    0xc841, 0xc842, 0xc845, 0xc861, 0xc862, 0xc881, 0xca00, 0xca04,
    0xca20, 0xca24, 0xca40, 0xca60, 0xcc01, 0xcc02]

private def block80 : Tree := entries%[
    0xcc21, 0xcc22, 0xcc41, 0xce00, 0xce20, 0xd001, 0xe001, 0xe002,
    0xe005, 0xe006, 0xe009, 0xe00a, 0xe00d, 0xe021, 0xe022, 0xe026,
    0xe02a, 0xe041, 0xe042, 0xe045, 0xe046, 0xe049, 0xe062]

private def block81 : Tree := entries%[
    0xe081, 0xe082, 0xe085, 0xe0a2, 0xe0c1, 0xe0c2, 0xe200, 0xe204,
    0xe208, 0xe20c, 0xe220, 0xe224, 0xe228, 0xe240, 0xe244, 0xe248,
    0xe260, 0xe264, 0xe280, 0xe284, 0xe2a0, 0xe2a3]

private def block82 : Tree := entries%[
    0xe401, 0xe402, 0xe405, 0xe406, 0xe409, 0xe422, 0xe426, 0xe441,
    0xe442, 0xe445, 0xe462, 0xe481, 0xe482, 0xe600, 0xe604, 0xe608,
    0xe620, 0xe624, 0xe640, 0xe644, 0xe660, 0xe663, 0xe680]

private def block83 : Tree := entries%[
    0xe802, 0xe805, 0xe821, 0xe822, 0xe841, 0xe842, 0xea00, 0xea04,
    0xea20, 0xea23, 0xea40, 0xec01, 0xec02, 0xec21, 0xee00, 0x10001,
    0x10002, 0x10005, 0x10006, 0x10009, 0x1000a, 0x1000d]

private def block84 : Tree := entries%[
    0x10022, 0x10025, 0x10026, 0x10029, 0x1002a, 0x10041, 0x10042, 0x10045,
    0x10046, 0x10049, 0x10061, 0x10062, 0x10066, 0x10081, 0x10082, 0x10085,
    0x100a1, 0x100a2, 0x100c1, 0x10200, 0x10204, 0x10208, 0x10220]

private def block85 : Tree := entries%[
    0x10224, 0x10228, 0x10240, 0x10244, 0x10260, 0x10263, 0x10264, 0x10280,
    0x102a0, 0x10401, 0x10402, 0x10405, 0x10406, 0x10409, 0x10421, 0x10422,
    0x10425, 0x10426, 0x10441, 0x10442, 0x10445, 0x10461]

private def block86 : Tree := entries%[
    0x10481, 0x10600, 0x10604, 0x10620, 0x10624, 0x10640, 0x10660, 0x10801,
    0x10802, 0x10805, 0x10821, 0x10822, 0x10841, 0x10a00, 0x10a20, 0x12001,
    0x12002, 0x12005, 0x12006, 0x12009, 0x1200a, 0x12021]

private def block87 : Tree := entries%[
    0x12025, 0x12026, 0x12029, 0x12041, 0x12042, 0x12045, 0x12046, 0x12061,
    0x12062, 0x12081, 0x12082, 0x12200, 0x12204, 0x12208, 0x12220, 0x12223,
    0x12224, 0x12227, 0x12240, 0x12244, 0x12260, 0x12263]

private def block88 : Tree := entries%[
    0x12401, 0x12402, 0x12405, 0x12406, 0x12421, 0x12422, 0x12425, 0x12441,
    0x12442, 0x12461, 0x12600, 0x12604, 0x12620, 0x12623, 0x12640, 0x12801,
    0x12802, 0x12821, 0x14001, 0x14002, 0x14005, 0x14006, 0x14009]

private def block89 : Tree := entries%[
    0x14022, 0x14025, 0x14026, 0x14041, 0x14042, 0x14045, 0x14061, 0x14062,
    0x14081, 0x14200, 0x14204, 0x14220, 0x14224, 0x14240, 0x14260, 0x14401,
    0x14402, 0x14405, 0x14421, 0x14422, 0x14441, 0x14600]

private def block90 : Tree := entries%[
    0x16001, 0x16002, 0x16005, 0x16006, 0x16021, 0x16022, 0x16025, 0x16041,
    0x16042, 0x16061, 0x16200, 0x16204, 0x16220, 0x16223, 0x16240, 0x16401,
    0x16402, 0x16421, 0x18001, 0x18002, 0x18005, 0x18021, 0x18022]

private def block91 : Tree := entries%[
    0x18200, 0x18220, 0x1a001, 0x1a002, 0x1a021, 0x1a200, 0x1c001, 0x20840,
    0x20844, 0x20a02, 0x20a06, 0x20a21, 0x20a22, 0x20a25, 0x20a40, 0x20c00,
    0x20c02, 0x20c04, 0x20c21, 0x20e00, 0x20e02, 0x22820]

private def block92 : Tree := entries%[
    0x22a01, 0x22a02, 0x22a05, 0x22a20, 0x22c01, 0x24800, 0x24804, 0x24a00,
    0x29000, 0x2ac00, 0x2ac20, 0x2ae01, 0x2c000, 0x2c004, 0x2c040, 0x2c400,
    0x2c404, 0x2c408, 0x2c440, 0x2c480, 0x2c800, 0x2c820, 0x2c840]

private def block93 : Tree := entries%[
    0x2ca02, 0x2ca21, 0x2cc00, 0x2cc20, 0x2e000, 0x2e020, 0x2e024, 0x2e028,
    0x2e060, 0x2e0a0, 0x2e201, 0x2e202, 0x2e205, 0x2e206, 0x2e209, 0x2e222,
    0x2e226, 0x2e241, 0x2e262, 0x2e281, 0x2e400, 0x2e404]

private def block94 : Tree := entries%[
    0x2e424, 0x2e440, 0x2e460, 0x2e601, 0x2e800, 0x2e804, 0x2e820, 0x2e840,
    0x2ea01, 0x2ea02, 0x2ec00, 0x30000, 0x30004, 0x30008, 0x30020, 0x30024,
    0x30027, 0x30028, 0x30040, 0x30044, 0x30060, 0x30080]

private def block95 : Tree := entries%[
    0x30202, 0x30205, 0x30206, 0x30221, 0x30222, 0x30225, 0x30226, 0x30241,
    0x30242, 0x30261, 0x30262, 0x30400, 0x30404, 0x30420, 0x30424, 0x30440,
    0x30460, 0x30601, 0x30602, 0x30605, 0x30621, 0x30622]

private def block96 : Tree := entries%[
    0x30820, 0x32020, 0x32024, 0x32040, 0x32060, 0x32080, 0x32201, 0x32202,
    0x32205, 0x32222, 0x32241, 0x32242, 0x32400, 0x32404, 0x32420, 0x32440,
    0x32601, 0x32602, 0x32800, 0x34000, 0x34004, 0x34020, 0x34024]

private def block97 : Tree := entries%[
    0x34060, 0x34201, 0x34202, 0x34221, 0x34222, 0x34400, 0x34420, 0x36000,
    0x36004, 0x36020, 0x36040, 0x36201, 0x36202, 0x36400, 0x38000, 0x38020,
    0x3a000, 0x40640, 0x40644, 0x40802, 0x40806, 0x40821]

private def block98 : Tree := entries%[
    0x40825, 0x40840, 0x40a00, 0x40a02, 0x40a04, 0x40a21, 0x40c00, 0x40c02,
    0x42620, 0x42624, 0x42801, 0x42802, 0x42805, 0x42820, 0x42a01, 0x44600,
    0x44604, 0x44800, 0x48e00, 0x48e20, 0x4aa00, 0x4aa04, 0x4aa20]

private def block99 : Tree := entries%[
    0x4ac01, 0x4ac02, 0x4ac21, 0x4ae00, 0x4c200, 0x4c204, 0x4c208, 0x4c220,
    0x4c228, 0x4c240, 0x4c260, 0x4c280, 0x4c426, 0x4c462, 0x4c600, 0x4c620,
    0x4c624, 0x4c660, 0x4c801, 0x4c802, 0x4c805, 0x4c822]

private def block100 : Tree := entries%[
    0x4ca00, 0x4ca03, 0x4ca20, 0x4cc01, 0x4e001, 0x4e002, 0x4e005, 0x4e006,
    0x4e009, 0x4e00a, 0x4e021, 0x4e022, 0x4e026, 0x4e029, 0x4e041, 0x4e042,
    0x4e046, 0x4e061, 0x4e062, 0x4e081, 0x4e082, 0x4e208, 0x4e220]

private def block101 : Tree := entries%[
    0x4e227, 0x4e240, 0x4e244, 0x4e260, 0x4e263, 0x4e280, 0x4e401, 0x4e402,
    0x4e406, 0x4e421, 0x4e422, 0x4e425, 0x4e442, 0x4e461, 0x4e600, 0x4e604,
    0x4e620, 0x4e623, 0x4e640, 0x4e801, 0x4e802, 0x4e821]

private def block102 : Tree := entries%[
    0x50022, 0x50041, 0x50062, 0x50081, 0x50200, 0x50203, 0x50204, 0x50220,
    0x50224, 0x50240, 0x50243, 0x50260, 0x50401, 0x50402, 0x50405, 0x50422,
    0x50441, 0x50600, 0x50603, 0x50620, 0x50801, 0x52001]

private def block103 : Tree := entries%[
    0x52005, 0x52006, 0x52021, 0x52022, 0x52025, 0x52041, 0x52042, 0x52061,
    0x52200, 0x52204, 0x52220, 0x52223, 0x52240, 0x52401, 0x52402, 0x52421,
    0x52600, 0x54001, 0x54002, 0x54005, 0x54022, 0x54041]

private def block104 : Tree := entries%[
    0x54203, 0x54220, 0x54401, 0x56001, 0x56002, 0x56021, 0x56200, 0x58001,
    0x60440, 0x60444, 0x60602, 0x60606, 0x60621, 0x60622, 0x60625, 0x60640,
    0x60800, 0x60802, 0x60804, 0x60821, 0x60a00, 0x60a02, 0x62420]

private def block105 : Tree := entries%[
    0x62601, 0x62602, 0x62605, 0x62620, 0x62801, 0x63220, 0x64400, 0x64404,
    0x68c20, 0x6a800, 0x6a804, 0x6a840, 0x6aa02, 0x6aa21, 0x6ac00, 0x6c420,
    0x6c424, 0x6c460, 0x6c601, 0x6c602, 0x6c605, 0x6c622]

private def block106 : Tree := entries%[
    0x6c800, 0x6c820, 0x6ca01, 0x6e040, 0x6e080, 0x6e202, 0x6e221, 0x6e222,
    0x6e242, 0x6e261, 0x6e400, 0x6e403, 0x6e404, 0x6e420, 0x6e423, 0x6e440,
    0x6e601, 0x6e602, 0x6e621, 0x6e800, 0x70004, 0x70020, 0x70023]

private def block107 : Tree := entries%[
    0x70040, 0x70060, 0x70201, 0x70202, 0x70205, 0x70221, 0x70222, 0x70241,
    0x70400, 0x70420, 0x70601, 0x72000, 0x72003, 0x72004, 0x72020, 0x72023,
    0x72040, 0x72201, 0x72202, 0x72221, 0x72400, 0x74000]

private def block108 : Tree := entries%[
    0x74201, 0x76000, 0x80240, 0x80244, 0x80402, 0x80406, 0x80421, 0x80422,
    0x80425, 0x80440, 0x80600, 0x80602, 0x80604, 0x80621, 0x80800, 0x80802,
    0x81040, 0x81202, 0x81221, 0x82220, 0x82224, 0x82401, 0x82402]

private def block109 : Tree := entries%[
    0x82420, 0x83020, 0x84200, 0x84204, 0x84400, 0x88a00, 0x88a20, 0x8a620,
    0x8a640, 0x8a801, 0x8a802, 0x8a821, 0x8c402, 0x8c600, 0x8c620, 0x8c800,
    0x8e022, 0x8e200, 0x8e203, 0x8e220, 0x8e240, 0x8e401]

private def block110 : Tree := entries%[
    0x8e421, 0x8e600, 0x90000, 0x90002, 0x90004, 0x90021, 0x90022, 0x90040,
    0x90200, 0x90220, 0x90400, 0x92001, 0x92002, 0x92021, 0x92200, 0x94000,
    0xa0040, 0xa0044, 0xa0202, 0xa0206, 0xa0221, 0xa0222]

private def block111 : Tree := entries%[
    0xa0240, 0xa0400, 0xa0402, 0xa0404, 0xa0421, 0xa0600, 0xa0602, 0xa0e40,
    0xa1002, 0xa1021, 0xa2020, 0xa2024, 0xa2201, 0xa2202, 0xa2205, 0xa2220,
    0xa2401, 0xa2e20, 0xa4000, 0xa4004, 0xa4200, 0xa6a20]

private def block112 : Tree := entries%[
    0xaa620, 0xaa801, 0xac200, 0xac204, 0xac240, 0xac400, 0xac420, 0xac600,
    0xae001, 0xae002, 0xae005, 0xae020, 0xae022, 0xae041, 0xae201, 0xae202,
    0xae220, 0xae401, 0xae402, 0xb0000, 0xb0020, 0xb0200, 0xb2001]

private def block113 : Tree := entries%[
    0xc0002, 0xc0006, 0xc0021, 0xc0022, 0xc0025, 0xc0040, 0xc0200, 0xc0202,
    0xc0204, 0xc0221, 0xc0400, 0xc0402, 0xc0c40, 0xc0e02, 0xc0e21, 0xc2001,
    0xc2002, 0xc2005, 0xc2020, 0xc2201, 0xc2c20, 0xc4000]

private def block114 : Tree := entries%[
    0xc4a02, 0xc4a21, 0xc6820, 0xc8440, 0xc8602, 0xc8621, 0xca420, 0xcc040,
    0xcc200, 0xcc202, 0xcc221, 0xcc400, 0xce001, 0xce002, 0xce020, 0xce201,
    0xce202, 0xd0000, 0xe0000, 0xe0002, 0xe0004, 0xe0021, 0xe0200]

private def block115 : Tree := entries%[
    0xe2001, 0xe2a20, 0xe6620, 0xea220, 0xec200, 0xee001, 0xee002, 0x100000,
    0x100002, 0x100840, 0x100a02, 0x100a21, 0x102820, 0x104440, 0x104602, 0x104621,
    0x106420, 0x108040, 0x108202, 0x108221, 0x10a020, 0x122620]

private def block116 : Tree := entries%[
    0x128002, 0x128021, 0x140440, 0x140602, 0x140621, 0x142420, 0x144040, 0x144202,
    0x144221, 0x146020, 0x160240, 0x160402, 0x160421, 0x162220, 0x164002, 0x164021,
    0x180040, 0x180202, 0x180221, 0x182020, 0x1a0002, 0x1a0021, 0x20a200]

private def block117 : Tree := entries%[
    0x20a240, 0x20c001, 0x20c002, 0x20c005, 0x20c022, 0x20c041, 0x20c200, 0x20c220,
    0x20e001, 0x20e002, 0x20e021, 0x22a000, 0x22a004, 0x22a040, 0x22c000, 0x22c020,
    0x308020, 0x340420, 0x344020, 0x380020, 0x408200, 0x408204]

private def block118 : Tree := entries%[
    0x40a001, 0x40a002, 0x40a005, 0x40a022, 0x40a041, 0x40a200, 0x40a220, 0x40c001,
    0x40c002, 0x40c021, 0x428000, 0x428004, 0x428040, 0x42a000, 0x42a020, 0x4ca020,
    0x4e6220, 0x4e8002, 0x4e8021, 0x502420, 0x504400, 0x506020]

private def block119 : Tree := entries%[
    0x520240, 0x520402, 0x520421, 0x520600, 0x522220, 0x524002, 0x524021, 0x524200,
    0x540040, 0x540400, 0x542020, 0x544000, 0x560002, 0x560021, 0x560200, 0x580000,
    0x606200, 0x606204, 0x606240, 0x608001, 0x608002, 0x608005]

private def block120 : Tree := entries%[
    0x608041, 0x608200, 0x608220, 0x60a001, 0x60a002, 0x60a021, 0x626000, 0x626004,
    0x626040, 0x628000, 0x628020, 0x6c6400, 0x6c8020, 0x6ca000, 0x6e2600, 0x6e4220,
    0x6e4401, 0x6e6002, 0x6e6021, 0x6e6200, 0x6e8001, 0x700420, 0x700601]

private def block121 : Tree := entries%[
    0x702202, 0x702221, 0x702400, 0x704020, 0x704201, 0x706000, 0x720022, 0x720041,
    0x720220, 0x720401, 0x722002, 0x722021, 0x722200, 0x724001, 0x724002, 0x740020,
    0x740201, 0x742000, 0x760001, 0x760002, 0x804200, 0x804204]

private def block122 : Tree := entries%[
    0x806001, 0x806002, 0x806005, 0x806022, 0x806041, 0x806200, 0x806220, 0x808001,
    0x808002, 0x808021, 0x824000, 0x824004, 0x824040, 0x826000, 0x826020, 0x8a8200,
    0x8c4400, 0x8c6020, 0x8c6201, 0x8c8000, 0x8e0600, 0x8e2220, 0x8e2401]

private def block123 : Tree := entries%[
    0x8e4021, 0x8e4200, 0x8e6001, 0x8e6002, 0x900040, 0x900202, 0x900221, 0x900400,
    0x902020, 0x902201, 0x902202, 0x904000, 0x904003, 0x904020, 0x920002, 0x920021,
    0x920200, 0x922001, 0x922002, 0x940000, 0x940003, 0x940020]

private def block124 : Tree := entries%[
    0xa02204, 0xa02240, 0xa04001, 0xa04002, 0xa04005, 0xa04022, 0xa04041, 0xa04200,
    0xa04220, 0xa06001, 0xa06002, 0xa06021, 0xa22000, 0xa22004, 0xa22040, 0xa24000,
    0xa24020, 0xaa6200, 0xaa8002, 0xac2400, 0xac4020, 0xac4201, 0xac4202]

private def block125 : Tree := entries%[
    0xac6003, 0xac6020, 0xae0220, 0xae0402, 0xae2002, 0xae2021, 0xae2022, 0xae2200,
    0xae2203, 0xae2220, 0xae4002, 0xae4021, 0xb00020, 0xb00201, 0xb00202, 0xb02000,
    0xb02003, 0xb02020, 0xb20002, 0xb20021, 0xc00200, 0xc00204]

private def block126 : Tree := entries%[
    0xc02001, 0xc02002, 0xc02005, 0xc02022, 0xc02041, 0xc02200, 0xc02220, 0xc04001,
    0xc04002, 0xc04021, 0xc20000, 0xc20004, 0xc20040, 0xc22000, 0xc22020, 0xcc2020,
    0xcc2202, 0xcc4020, 0xce0002, 0xce0021, 0xce0022, 0xce0200]

private def block127 : Tree := entries%[
    0xce0220, 0xce2002, 0xce2021, 0xd00020, 0xe00001, 0xe00002, 0xe00005, 0xe00022,
    0xe00041, 0xe00200, 0xe00220, 0xe02001, 0xe02002, 0xe02021, 0xe20000, 0xe20020,
    0xec2020, 0xee0002, 0xee0021, 0x1000001, 0x1000002, 0x1000021]

private def strategy : Tree :=
  (.node (.node (.node (.node (.node (.node (.node block0 0x31
  block1) 0x69
  (.node block2 0xaa
  block3)) 0x102
  (.node (.node block4 0x1a1
  block5) 0x230
  (.node block6 0x290
  block7))) 0x320
  (.node (.node (.node block8 0x421
  block9) 0x462
  (.node block10 0x4ad
  block11)) 0x526
  (.node (.node block12 0x62a
  block13) 0x66e
  (.node block14 0x6e1
  block15)))) 0x810
  (.node (.node (.node (.node block16 0x866
  block17) 0x8e5
  (.node block18 0xa31
  block19)) 0xaa2
  (.node (.node block20 0xc22
  block21) 0xca1
  (.node block22 0xe40
  block23))) 0x1004
  (.node (.node (.node block24 0x1202
  block25) 0x1406
  (.node block26 0x1840
  block27)) 0x20c2
  (.node (.node block28 0x2283
  block29) 0x24a0
  (.node block30 0x26a2
  block31))))) 0x2826
  (.node (.node (.node (.node (.node block32 0x28c1
  block33) 0x2a66
  (.node block34 0x2c26
  block35)) 0x2e05
  (.node (.node block36 0x3001
  block37) 0x3220
  (.node block38 0x3801
  block39))) 0x40e2
  (.node (.node (.node block40 0x4288
  block41) 0x4482
  (.node block42 0x4642
  block43)) 0x4820
  (.node (.node block44 0x4a08
  block45) 0x4c00
  (.node block46 0x4cc0
  block47)))) 0x5003
  (.node (.node (.node (.node block48 0x5400
  block49) 0x602a
  (.node block50 0x608d
  block51)) 0x6210
  (.node (.node block52 0x62a7
  block53) 0x6426
  (.node block54 0x64e2
  block55))) 0x66c0
  (.node (.node (.node block56 0x68a2
  block57) 0x6c09
  (.node block58 0x7001
  block59)) 0x800e
  (.node (.node block60 0x8081
  block61) 0x8141
  (.node block62 0x82a0
  block63)))))) 0x8441
  (.node (.node (.node (.node (.node (.node block64 0x8600
  block65) 0x8806
  (.node block66 0x8a24
  block67)) 0x8e00
  (.node (.node block68 0xa011
  block69) 0xa0a2
  (.node block70 0xa24c
  block71))) 0xa42a
  (.node (.node (.node block72 0xa660
  block73) 0xaa08
  (.node block74 0xb002
  block75)) 0xc04d
  (.node (.node block76 0xc22c
  block77) 0xc441
  (.node block78 0xc680
  block79)))) 0xcc05
  (.node (.node (.node (.node block80 0xe066
  block81) 0xe2c0
  (.node block82 0xe801
  block83)) 0x10021
  (.node (.node block84 0x10223
  block85) 0x10462
  (.node block86 0x12022
  block87))) 0x12280
  (.node (.node (.node block88 0x14021
  block89) 0x14620
  (.node block90 0x18041
  block91)) 0x22824
  (.node (.node block92 0x2ca01
  block93) 0x2e420
  (.node block94 0x30201
  block95))))) 0x30800
  (.node (.node (.node (.node (.node block96 0x34040
  block97) 0x40822
  (.node block98 0x4aa40
  block99)) 0x4c841
  (.node (.node block100 0x4e224
  block101) 0x4ea00
  (.node block102 0x52002
  block103))) 0x54200
  (.node (.node (.node block104 0x62424
  block105) 0x6c641
  (.node block106 0x70024
  block107)) 0x74020
  (.node (.node block108 0x82405
  block109) 0x8e402
  (.node block110 0xa0225
  block111)))) 0xa8a00
  (.node (.node (.node (.node block112 0xb2002
  block113) 0xc4840
  (.node block114 0xe0202
  block115)) 0x126220
  (.node (.node block116 0x20a204
  block117) 0x408240
  (.node block118 0x508000
  block119))) 0x608022
  (.node (.node (.node block120 0x702040
  block121) 0x804240
  (.node block122 0x8e4002
  block123)) 0xa02200
  (.node (.node block124 0xac6000
  block125) 0xc00240
  (.node block126 0xce0203
  block127)))))))

private theorem checked0 : block0.every (checkEntry strategy) = true := rfl
private theorem checked1 : block1.every (checkEntry strategy) = true := rfl
private theorem checked2 : block2.every (checkEntry strategy) = true := rfl
private theorem checked3 : block3.every (checkEntry strategy) = true := rfl
private theorem checked4 : block4.every (checkEntry strategy) = true := rfl
private theorem checked5 : block5.every (checkEntry strategy) = true := rfl
private theorem checked6 : block6.every (checkEntry strategy) = true := rfl
private theorem checked7 : block7.every (checkEntry strategy) = true := rfl
private theorem checked8 : block8.every (checkEntry strategy) = true := rfl
private theorem checked9 : block9.every (checkEntry strategy) = true := rfl
private theorem checked10 : block10.every (checkEntry strategy) = true := rfl
private theorem checked11 : block11.every (checkEntry strategy) = true := rfl
private theorem checked12 : block12.every (checkEntry strategy) = true := rfl
private theorem checked13 : block13.every (checkEntry strategy) = true := rfl
private theorem checked14 : block14.every (checkEntry strategy) = true := rfl
private theorem checked15 : block15.every (checkEntry strategy) = true := rfl
private theorem checked16 : block16.every (checkEntry strategy) = true := rfl
private theorem checked17 : block17.every (checkEntry strategy) = true := rfl
private theorem checked18 : block18.every (checkEntry strategy) = true := rfl
private theorem checked19 : block19.every (checkEntry strategy) = true := rfl
private theorem checked20 : block20.every (checkEntry strategy) = true := rfl
private theorem checked21 : block21.every (checkEntry strategy) = true := rfl
private theorem checked22 : block22.every (checkEntry strategy) = true := rfl
private theorem checked23 : block23.every (checkEntry strategy) = true := rfl
private theorem checked24 : block24.every (checkEntry strategy) = true := rfl
private theorem checked25 : block25.every (checkEntry strategy) = true := rfl
private theorem checked26 : block26.every (checkEntry strategy) = true := rfl
private theorem checked27 : block27.every (checkEntry strategy) = true := rfl
private theorem checked28 : block28.every (checkEntry strategy) = true := rfl
private theorem checked29 : block29.every (checkEntry strategy) = true := rfl
private theorem checked30 : block30.every (checkEntry strategy) = true := rfl
private theorem checked31 : block31.every (checkEntry strategy) = true := rfl
private theorem checked32 : block32.every (checkEntry strategy) = true := rfl
private theorem checked33 : block33.every (checkEntry strategy) = true := rfl
private theorem checked34 : block34.every (checkEntry strategy) = true := rfl
private theorem checked35 : block35.every (checkEntry strategy) = true := rfl
private theorem checked36 : block36.every (checkEntry strategy) = true := rfl
private theorem checked37 : block37.every (checkEntry strategy) = true := rfl
private theorem checked38 : block38.every (checkEntry strategy) = true := rfl
private theorem checked39 : block39.every (checkEntry strategy) = true := rfl
private theorem checked40 : block40.every (checkEntry strategy) = true := rfl
private theorem checked41 : block41.every (checkEntry strategy) = true := rfl
private theorem checked42 : block42.every (checkEntry strategy) = true := rfl
private theorem checked43 : block43.every (checkEntry strategy) = true := rfl
private theorem checked44 : block44.every (checkEntry strategy) = true := rfl
private theorem checked45 : block45.every (checkEntry strategy) = true := rfl
private theorem checked46 : block46.every (checkEntry strategy) = true := rfl
private theorem checked47 : block47.every (checkEntry strategy) = true := rfl
private theorem checked48 : block48.every (checkEntry strategy) = true := rfl
private theorem checked49 : block49.every (checkEntry strategy) = true := rfl
private theorem checked50 : block50.every (checkEntry strategy) = true := rfl
private theorem checked51 : block51.every (checkEntry strategy) = true := rfl
private theorem checked52 : block52.every (checkEntry strategy) = true := rfl
private theorem checked53 : block53.every (checkEntry strategy) = true := rfl
private theorem checked54 : block54.every (checkEntry strategy) = true := rfl
private theorem checked55 : block55.every (checkEntry strategy) = true := rfl
private theorem checked56 : block56.every (checkEntry strategy) = true := rfl
private theorem checked57 : block57.every (checkEntry strategy) = true := rfl
private theorem checked58 : block58.every (checkEntry strategy) = true := rfl
private theorem checked59 : block59.every (checkEntry strategy) = true := rfl
private theorem checked60 : block60.every (checkEntry strategy) = true := rfl
private theorem checked61 : block61.every (checkEntry strategy) = true := rfl
private theorem checked62 : block62.every (checkEntry strategy) = true := rfl
private theorem checked63 : block63.every (checkEntry strategy) = true := rfl
private theorem checked64 : block64.every (checkEntry strategy) = true := rfl
private theorem checked65 : block65.every (checkEntry strategy) = true := rfl
private theorem checked66 : block66.every (checkEntry strategy) = true := rfl
private theorem checked67 : block67.every (checkEntry strategy) = true := rfl
private theorem checked68 : block68.every (checkEntry strategy) = true := rfl
private theorem checked69 : block69.every (checkEntry strategy) = true := rfl
private theorem checked70 : block70.every (checkEntry strategy) = true := rfl
private theorem checked71 : block71.every (checkEntry strategy) = true := rfl
private theorem checked72 : block72.every (checkEntry strategy) = true := rfl
private theorem checked73 : block73.every (checkEntry strategy) = true := rfl
private theorem checked74 : block74.every (checkEntry strategy) = true := rfl
private theorem checked75 : block75.every (checkEntry strategy) = true := rfl
private theorem checked76 : block76.every (checkEntry strategy) = true := rfl
private theorem checked77 : block77.every (checkEntry strategy) = true := rfl
private theorem checked78 : block78.every (checkEntry strategy) = true := rfl
private theorem checked79 : block79.every (checkEntry strategy) = true := rfl
private theorem checked80 : block80.every (checkEntry strategy) = true := rfl
private theorem checked81 : block81.every (checkEntry strategy) = true := rfl
private theorem checked82 : block82.every (checkEntry strategy) = true := rfl
private theorem checked83 : block83.every (checkEntry strategy) = true := rfl
private theorem checked84 : block84.every (checkEntry strategy) = true := rfl
private theorem checked85 : block85.every (checkEntry strategy) = true := rfl
private theorem checked86 : block86.every (checkEntry strategy) = true := rfl
private theorem checked87 : block87.every (checkEntry strategy) = true := rfl
private theorem checked88 : block88.every (checkEntry strategy) = true := rfl
private theorem checked89 : block89.every (checkEntry strategy) = true := rfl
private theorem checked90 : block90.every (checkEntry strategy) = true := rfl
private theorem checked91 : block91.every (checkEntry strategy) = true := rfl
private theorem checked92 : block92.every (checkEntry strategy) = true := rfl
private theorem checked93 : block93.every (checkEntry strategy) = true := rfl
private theorem checked94 : block94.every (checkEntry strategy) = true := rfl
private theorem checked95 : block95.every (checkEntry strategy) = true := rfl
private theorem checked96 : block96.every (checkEntry strategy) = true := rfl
private theorem checked97 : block97.every (checkEntry strategy) = true := rfl
private theorem checked98 : block98.every (checkEntry strategy) = true := rfl
private theorem checked99 : block99.every (checkEntry strategy) = true := rfl
private theorem checked100 : block100.every (checkEntry strategy) = true := rfl
private theorem checked101 : block101.every (checkEntry strategy) = true := rfl
private theorem checked102 : block102.every (checkEntry strategy) = true := rfl
private theorem checked103 : block103.every (checkEntry strategy) = true := rfl
private theorem checked104 : block104.every (checkEntry strategy) = true := rfl
private theorem checked105 : block105.every (checkEntry strategy) = true := rfl
private theorem checked106 : block106.every (checkEntry strategy) = true := rfl
private theorem checked107 : block107.every (checkEntry strategy) = true := rfl
private theorem checked108 : block108.every (checkEntry strategy) = true := rfl
private theorem checked109 : block109.every (checkEntry strategy) = true := rfl
private theorem checked110 : block110.every (checkEntry strategy) = true := rfl
private theorem checked111 : block111.every (checkEntry strategy) = true := rfl
private theorem checked112 : block112.every (checkEntry strategy) = true := rfl
private theorem checked113 : block113.every (checkEntry strategy) = true := rfl
private theorem checked114 : block114.every (checkEntry strategy) = true := rfl
private theorem checked115 : block115.every (checkEntry strategy) = true := rfl
private theorem checked116 : block116.every (checkEntry strategy) = true := rfl
private theorem checked117 : block117.every (checkEntry strategy) = true := rfl
private theorem checked118 : block118.every (checkEntry strategy) = true := rfl
private theorem checked119 : block119.every (checkEntry strategy) = true := rfl
private theorem checked120 : block120.every (checkEntry strategy) = true := rfl
private theorem checked121 : block121.every (checkEntry strategy) = true := rfl
private theorem checked122 : block122.every (checkEntry strategy) = true := rfl
private theorem checked123 : block123.every (checkEntry strategy) = true := rfl
private theorem checked124 : block124.every (checkEntry strategy) = true := rfl
private theorem checked125 : block125.every (checkEntry strategy) = true := rfl
private theorem checked126 : block126.every (checkEntry strategy) = true := rfl
private theorem checked127 : block127.every (checkEntry strategy) = true := rfl

private theorem strategy_checked : strategy.every (checkEntry strategy) = true :=
  (node_checked (node_checked (node_checked (node_checked (node_checked (node_checked (node_checked checked0 rfl
  checked1) rfl
  (node_checked checked2 rfl
  checked3)) rfl
  (node_checked (node_checked checked4 rfl
  checked5) rfl
  (node_checked checked6 rfl
  checked7))) rfl
  (node_checked (node_checked (node_checked checked8 rfl
  checked9) rfl
  (node_checked checked10 rfl
  checked11)) rfl
  (node_checked (node_checked checked12 rfl
  checked13) rfl
  (node_checked checked14 rfl
  checked15)))) rfl
  (node_checked (node_checked (node_checked (node_checked checked16 rfl
  checked17) rfl
  (node_checked checked18 rfl
  checked19)) rfl
  (node_checked (node_checked checked20 rfl
  checked21) rfl
  (node_checked checked22 rfl
  checked23))) rfl
  (node_checked (node_checked (node_checked checked24 rfl
  checked25) rfl
  (node_checked checked26 rfl
  checked27)) rfl
  (node_checked (node_checked checked28 rfl
  checked29) rfl
  (node_checked checked30 rfl
  checked31))))) rfl
  (node_checked (node_checked (node_checked (node_checked (node_checked checked32 rfl
  checked33) rfl
  (node_checked checked34 rfl
  checked35)) rfl
  (node_checked (node_checked checked36 rfl
  checked37) rfl
  (node_checked checked38 rfl
  checked39))) rfl
  (node_checked (node_checked (node_checked checked40 rfl
  checked41) rfl
  (node_checked checked42 rfl
  checked43)) rfl
  (node_checked (node_checked checked44 rfl
  checked45) rfl
  (node_checked checked46 rfl
  checked47)))) rfl
  (node_checked (node_checked (node_checked (node_checked checked48 rfl
  checked49) rfl
  (node_checked checked50 rfl
  checked51)) rfl
  (node_checked (node_checked checked52 rfl
  checked53) rfl
  (node_checked checked54 rfl
  checked55))) rfl
  (node_checked (node_checked (node_checked checked56 rfl
  checked57) rfl
  (node_checked checked58 rfl
  checked59)) rfl
  (node_checked (node_checked checked60 rfl
  checked61) rfl
  (node_checked checked62 rfl
  checked63)))))) rfl
  (node_checked (node_checked (node_checked (node_checked (node_checked (node_checked checked64 rfl
  checked65) rfl
  (node_checked checked66 rfl
  checked67)) rfl
  (node_checked (node_checked checked68 rfl
  checked69) rfl
  (node_checked checked70 rfl
  checked71))) rfl
  (node_checked (node_checked (node_checked checked72 rfl
  checked73) rfl
  (node_checked checked74 rfl
  checked75)) rfl
  (node_checked (node_checked checked76 rfl
  checked77) rfl
  (node_checked checked78 rfl
  checked79)))) rfl
  (node_checked (node_checked (node_checked (node_checked checked80 rfl
  checked81) rfl
  (node_checked checked82 rfl
  checked83)) rfl
  (node_checked (node_checked checked84 rfl
  checked85) rfl
  (node_checked checked86 rfl
  checked87))) rfl
  (node_checked (node_checked (node_checked checked88 rfl
  checked89) rfl
  (node_checked checked90 rfl
  checked91)) rfl
  (node_checked (node_checked checked92 rfl
  checked93) rfl
  (node_checked checked94 rfl
  checked95))))) rfl
  (node_checked (node_checked (node_checked (node_checked (node_checked checked96 rfl
  checked97) rfl
  (node_checked checked98 rfl
  checked99)) rfl
  (node_checked (node_checked checked100 rfl
  checked101) rfl
  (node_checked checked102 rfl
  checked103))) rfl
  (node_checked (node_checked (node_checked checked104 rfl
  checked105) rfl
  (node_checked checked106 rfl
  checked107)) rfl
  (node_checked (node_checked checked108 rfl
  checked109) rfl
  (node_checked checked110 rfl
  checked111)))) rfl
  (node_checked (node_checked (node_checked (node_checked checked112 rfl
  checked113) rfl
  (node_checked checked114 rfl
  checked115)) rfl
  (node_checked (node_checked checked116 rfl
  checked117) rfl
  (node_checked checked118 rfl
  checked119))) rfl
  (node_checked (node_checked (node_checked checked120 rfl
  checked121) rfl
  (node_checked checked122 rfl
  checked123)) rfl
  (node_checked (node_checked checked124 rfl
  checked125) rfl
  (node_checked checked126 rfl
  checked127)))))))


def A : Pos 6 := ![0, 1, 0, 0, 0, 8]
def Aprime : Pos 6 := ![0, 1, 0, 0, 6, 8]
def Q : Pos 6 := ![0, 1, 0, 0, 7, 7]

theorem A_isP : IsPPosition A :=
  (cert_sound strategy strategy_checked A true (by rfl)).2 rfl

theorem Q_isP : IsPPosition Q :=
  (cert_sound strategy strategy_checked Q true (by rfl)).2 rfl

theorem Aprime_moves_to_Q : Move Aprime Q := by
  have he : unioption Aprime 5 = Q := by funext i; fin_cases i <;> rfl
  exact he ▸ Move.uni (a := Aprime) 5 (by decide)

theorem Aprime_isN : ¬ IsPPosition Aprime :=
  fun hp => (isP_iff _).1 hp Q Aprime_moves_to_Q Q_isP

/-- Pile sizes run from one to `n`, so the largest size is indexed by `n - 1`. -/
def ParityAbove (n T : ℕ) (hn : 0 < n) : Prop := ∀ a b : Pos n,
  T ≤ a ⟨n - 1, by omega⟩ → T ≤ b ⟨n - 1, by omega⟩ →
  (∀ i : Fin n, i.val + 1 < n → a i % 2 = b i % 2) →
  (IsPPosition a ↔ IsPPosition b)

theorem conjecture_2_2_false :
    ¬ ∀ n (hn : 3 ≤ n), ParityAbove n (2 * n - 4) (by omega) := by
  intro h
  exact Aprime_isN ((h 6 (by decide) A Aprime (by decide) (by decide) (by decide)).1 A_isP)


/-! ## Positive cases -/

private def noP {n} (f : Pos n → Bool) (a : Pos n) : Bool :=
  decide ((∀ i, 0 < a i → f (unioption a i) = false) ∧
    ((∃ i, 0 < a i) → f (alloption a) = false))

private theorem noP_spec {n} (f : Pos n → Bool) (a : Pos n) :
    noP f a = true ↔ ∀ b, Move a b → ¬ f b = true := by
  simp only [noP, decide_eq_true_eq]
  constructor
  · intro h b m
    cases m with
    | uni i hi => simp [h.1 i hi]
    | all ha => simp [h.2 ha]
  · intro h
    constructor
    · intro i hi
      simpa using h _ (.uni i hi)
    · intro ha
      simpa using h _ (.all ha)

private def smallCheck {n} (c : ℕ) (top : Fin n) (f rule : Pos n → Bool) (a : Pos n) : Bool :=
  (f a == noP f a) && (decide (a top ≤ c) || (f a == rule a))

private theorem small_parity {n c} (hn : 0 < n) (g rule : Pos n → Bool)
    (par : ∀ a b, (∀ i : Fin n, i.val + 1 < n → a i % 2 = b i % 2) → rule a = rule b)
    (checked : ∀ a, (∀ i, a i ≤ c + 3) →
      smallCheck c ⟨n-1, by omega⟩ (fun v => g (fun i => kappa c (v i))) rule a = true) :
    ParityAbove n (c + 1) hn := by
  let f (a : Pos n) := g (fun i => kappa c (a i))
  have factor a b (h : ∀ i, kappa c (a i) = kappa c (b i)) : f a = f b :=
    congrArg g (funext h)
  have correct (a : Pos n) : (f a = true) ↔ IsPPosition a := by
    apply kappa_periodicity_transfer (c := c) (f := fun x => f x = true)
    · intro x y h
      rw [factor x y h]
    · intro v hv
      have h := (Bool.and_eq_true_iff.mp (checked v hv)).1
      change (f v == noP f v) = true at h
      rw [beq_iff_eq.mp h]
      exact noP_spec f v
  have classify (a : Pos n) (high : c+1 ≤ a ⟨n-1, by omega⟩) : f a = rule a := by
    let r : Pos n := fun i => rep c (a i)
    have hr (i) : r i ≤ c+3 := (reps c (a i)).1
    have high' : ¬ r ⟨n-1, by omega⟩ ≤ c := by
      dsimp [r, rep]
      split <;> omega
    have h := (Bool.and_eq_true_iff.mp (checked r hr)).2
    change (decide (r ⟨n-1, by omega⟩ ≤ c) || (f r == rule r)) = true at h
    simp only [high', decide_false, Bool.false_or, beq_iff_eq] at h
    rw [← factor r a (fun i => (reps c (a i)).2.2.1), h]
    apply par
    intro i _
    dsimp [r, rep]
    split <;> omega
  intro a b ha hb hab
  rw [← correct, ← correct, classify a ha, classify b hb, par a b hab]


private def table3 (a : Pos 3) : Bool :=
  let row : ℕ := match a 2 with
    | 0 => 0x5551
    | 1 => 0xa0a0
    | 2 => 0x5050
    | _ => 0x5050
  row.testBit (a 0 + 4 * (a 1))

private def rule3 (a : Pos 3) : Bool :=
  a 0 % 2 == 0 && a 1 % 2 == 1

private theorem small3_0 : ∀ u v : Fin 5,
    smallCheck 1 2 (fun z => table3 (fun i => kappa 1 (z i))) rule3
      ![u.val, v.val, 0] = true := of_decide_eq_true rfl

private theorem small3_1 : ∀ u v : Fin 5,
    smallCheck 1 2 (fun z => table3 (fun i => kappa 1 (z i))) rule3
      ![u.val, v.val, 1] = true := of_decide_eq_true rfl

private theorem small3_2 : ∀ u v : Fin 5,
    smallCheck 1 2 (fun z => table3 (fun i => kappa 1 (z i))) rule3
      ![u.val, v.val, 2] = true := of_decide_eq_true rfl

private theorem small3_3 : ∀ u v : Fin 5,
    smallCheck 1 2 (fun z => table3 (fun i => kappa 1 (z i))) rule3
      ![u.val, v.val, 3] = true := of_decide_eq_true rfl

private theorem small3_4 : ∀ u v : Fin 5,
    smallCheck 1 2 (fun z => table3 (fun i => kappa 1 (z i))) rule3
      ![u.val, v.val, 4] = true := of_decide_eq_true rfl

theorem parity_above_3 : ParityAbove 3 2 (by decide) := by
  apply small_parity (c := 1) _ table3 rule3
  · intro a b h
    simp only [rule3, h 0 (by decide), h 1 (by decide)]
  · intro a h
    have eta : ![a 0, a 1, a 2] = a := by funext i; fin_cases i <;> rfl
    let u : Fin 5 := ⟨a 0, Nat.lt_succ_of_le (h 0)⟩
    let v : Fin 5 := ⟨a 1, Nat.lt_succ_of_le (h 1)⟩
    let w : Fin 5 := ⟨a 2, Nat.lt_succ_of_le (h 2)⟩
    have slices (w : Fin 5) : smallCheck 1 2
        (fun z => table3 (fun i => kappa 1 (z i))) rule3 ![u.val, v.val, w.val] = true := by
      fin_cases w
      · exact small3_0 u v
      · exact small3_1 u v
      · exact small3_2 u v
      · exact small3_3 u v
      · exact small3_4 u v
    exact eta ▸ slices w

private def table4 (a : Pos 4) : Bool :=
  let row : ℕ := match a 3 with
    | 0 => 0x540540540540540540540540540540540540a80a80a80555555541
    | 1 => 0x1501501501501501501501501501501501502a02a02a555555555
    | 2 => 0x540540540aaaaaaaaa540540540540540540a80a80a80555555555
    | 3 => 0x15015015000000000015015015a80a80a80555555555
    | 4 => 0xa80a80a80555555555a80a80a80555555555a80a80a80555555555
    | _ => 0xa80a80a80555555555a80a80a80555555555a80a80a80555555555
  row.testBit (a 0 + 6 * (a 1 + 6 * (a 2)))

private def rule4 (a : Pos 4) : Bool :=
  (a 0 % 2 == 0 && a 2 % 2 == 0) || (a 0 % 2 == 1 && a 1 % 2 == 1 && a 2 % 2 == 1)

private theorem small4_0 : ∀ u v w : Fin 7,
    smallCheck 3 3 (fun z => table4 (fun i => kappa 3 (z i))) rule4
      ![u.val, v.val, w.val, 0] = true := of_decide_eq_true rfl

private theorem small4_1 : ∀ u v w : Fin 7,
    smallCheck 3 3 (fun z => table4 (fun i => kappa 3 (z i))) rule4
      ![u.val, v.val, w.val, 1] = true := of_decide_eq_true rfl

private theorem small4_2 : ∀ u v w : Fin 7,
    smallCheck 3 3 (fun z => table4 (fun i => kappa 3 (z i))) rule4
      ![u.val, v.val, w.val, 2] = true := of_decide_eq_true rfl

private theorem small4_3 : ∀ u v w : Fin 7,
    smallCheck 3 3 (fun z => table4 (fun i => kappa 3 (z i))) rule4
      ![u.val, v.val, w.val, 3] = true := of_decide_eq_true rfl

private theorem small4_4 : ∀ u v w : Fin 7,
    smallCheck 3 3 (fun z => table4 (fun i => kappa 3 (z i))) rule4
      ![u.val, v.val, w.val, 4] = true := of_decide_eq_true rfl

private theorem small4_5 : ∀ u v w : Fin 7,
    smallCheck 3 3 (fun z => table4 (fun i => kappa 3 (z i))) rule4
      ![u.val, v.val, w.val, 5] = true := of_decide_eq_true rfl

private theorem small4_6 : ∀ u v w : Fin 7,
    smallCheck 3 3 (fun z => table4 (fun i => kappa 3 (z i))) rule4
      ![u.val, v.val, w.val, 6] = true := of_decide_eq_true rfl

theorem parity_above_4 : ParityAbove 4 4 (by decide) := by
  apply small_parity (c := 3) _ table4 rule4
  · intro a b h
    simp only [rule4, h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  · intro a h
    have eta : ![a 0, a 1, a 2, a 3] = a := by funext i; fin_cases i <;> rfl
    let u : Fin 7 := ⟨a 0, Nat.lt_succ_of_le (h 0)⟩
    let v : Fin 7 := ⟨a 1, Nat.lt_succ_of_le (h 1)⟩
    let w : Fin 7 := ⟨a 2, Nat.lt_succ_of_le (h 2)⟩
    let x : Fin 7 := ⟨a 3, Nat.lt_succ_of_le (h 3)⟩
    have slices (x : Fin 7) : smallCheck 3 3
        (fun z => table4 (fun i => kappa 3 (z i))) rule4 ![u.val, v.val, w.val, x.val] = true := by
      fin_cases x
      · exact small4_0 u v w
      · exact small4_1 u v w
      · exact small4_2 u v w
      · exact small4_3 u v w
      · exact small4_4 u v w
      · exact small4_5 u v w
      · exact small4_6 u v w
    exact eta ▸ slices x

end OooooobVersionB
