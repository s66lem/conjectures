import Mathlib

/-!
# Ivančo's supermagic torus conjecture for `C_n □ C_m` with a small side

J. Ivančo (*On supermagic regular graphs*, Math. Bohem. 125 (2000)) conjectured that the Cartesian
product `C_n □ C_m` has a supermagic labeling for all `n, m ≥ 3`. D. Froncek restates it as open in
*Bull. ICA* 104 (2025), 80–94, Conjecture 3.3.

This file settles the conjecture in the following cases only. The case `min n m ≥ 6` stays open,
except for `C_7 □ C_{4k}`.
* `ivanco_min_le_five`: `C_n □ C_m` is supermagic whenever `n, m ≥ 3` and `min n m ≤ 5`.
* `ivanco_seven_four_mul`: `C_7 □ C_{4k}` is supermagic for every `k ≥ 1`.

Definitions.
* `cycleZ n` is the cycle on `ZMod n` (`a ~ b` iff `a ≠ b` and `b = a ± 1`), and
  `torusGraph n m = cycleZ n □ cycleZ m` is Mathlib's Cartesian product.
* `HasSupermagicLabeling G`: a bijection `f : G.edgeSet ≃ Fin |E|` (edge `e` gets label `f e + 1`,
  so labels are `1, …, |E|`) and a constant `c` with `∑_{e ∋ v} (f e + 1) = c` for every vertex.

Method.
* `twoType_supermagic` (two-type ansatz, condition (S0)): every edge carries a value
  `L ∈ [1, nm]` and a type. Each vertex has two bottom and two top edges with equal value sums,
  and each type uses every value once. Bottom edges get label `L` and top edges `2nm + 1 - L`;
  all weights are then `4nm + 2`.
* `insertion_lemma`: a labeling with the extra structure (S1)–(S4) (two site columns with data
  `W`, `P` and a threshold `T`, bundled in `Good`) on `C_n □ C_m` gives one on `C_n □ C_{m+4}`,
  for every `n ≥ 1`. `insertion_family` iterates it.
* `default_type_obstruction`: for odd `n` and `m ≡ 2 (mod 4)` there is no (S0) labeling in which
  all horizontal edges are bottom and all vertical edges are top. The bases with `m ≡ 2 (mod 4)`
  therefore swap the types on one 4-cycle.
* Base labelings (found by a CP-SAT search) are checked in the kernel by `checkGood` and
  `checkTwoType` with `decide +kernel`.

A labeling of `C_n □ C_m` is stored as a list of `m` columns (`Col`). Column `y` holds the
vertical edges `(x, y)(x + 1, y)` and the horizontal edges `(x, y)(x, y + 1)`.
-/

namespace IvancoSupermagicTorus

open Finset

/-! ## Graphs and the conjecture -/

/-- The cycle `C_n` on `ZMod n`. For `n ≥ 3` it is the usual `n`-cycle. -/
def cycleZ (n : ℕ) : SimpleGraph (ZMod n) where
  Adj a b := a ≠ b ∧ (b = a + 1 ∨ a = b + 1)
  symm := ⟨fun _ _ (h : _ ≠ _ ∧ _) => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ (h : _ ≠ _ ∧ _) => h.1 rfl⟩

theorem cycleZ_adj {n : ℕ} {a b : ZMod n} :
    (cycleZ n).Adj a b ↔ a ≠ b ∧ (b = a + 1 ∨ a = b + 1) := Iff.rfl

instance (n : ℕ) : DecidableRel (cycleZ n).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (b = a + 1 ∨ a = b + 1)))

/-- The torus `C_n □ C_m`: `(x, y) ~ (x', y')` iff `x = x'` and `y' = y ± 1`, or `y = y'` and
`x' = x ± 1`. -/
def torusGraph (n m : ℕ) : SimpleGraph (ZMod n × ZMod m) := cycleZ n □ cycleZ m

instance (n m : ℕ) : DecidableRel (torusGraph n m).Adj := fun _ _ =>
  decidable_of_iff' _ (SimpleGraph.boxProd_adj (G := cycleZ n) (H := cycleZ m))

/-- A supermagic labeling: a bijection from the edges onto the labels `1, …, |E|` (edge `e` gets
`f e + 1`) such that the label sum over the edges at each vertex is a constant `c`. -/
def HasSupermagicLabeling {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ f : G.edgeSet ≃ Fin (Fintype.card G.edgeSet), ∃ c : ℕ, ∀ v : V,
    ∑ e : G.incidenceSet v, ((f ⟨e.1, G.incidenceSet_subset v e.2⟩ : ℕ) + 1) = c

theorem sym2_map_symm_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (e : Sym2 V) : (e.map φ).map φ.symm = e := by
  induction e using Sym2.ind with
  | h a b => simp

/-- Supermagic labelings transfer along graph isomorphisms. -/
theorem HasSupermagicLabeling.of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (φ : G ≃g G') (h : HasSupermagicLabeling G) :
    HasSupermagicLabeling G' := by
  obtain ⟨f, c, hf⟩ := h
  let E' : G.edgeSet ≃ G'.edgeSet :=
    { toFun := fun e => ⟨e.1.map φ, (φ.map_mem_edgeSet_iff).2 e.2⟩
      invFun := fun e => ⟨e.1.map φ.symm, (φ.symm.map_mem_edgeSet_iff).2 e.2⟩
      left_inv := fun e => Subtype.ext (sym2_map_symm_map φ e.1)
      right_inv := fun e => Subtype.ext (sym2_map_symm_map φ.symm e.1) }
  have hcard : Fintype.card G.edgeSet = Fintype.card G'.edgeSet := Fintype.card_congr E'
  refine ⟨E'.symm.trans (f.trans (finCongr hcard)), c, fun v' => ?_⟩
  rw [← hf (φ.symm v')]
  let J : G.incidenceSet (φ.symm v') ≃ G'.incidenceSet v' :=
    { toFun := fun e => ⟨e.1.map φ, (φ.map_mem_edgeSet_iff).2 e.2.1,
        Sym2.mem_map.2 ⟨φ.symm v', e.2.2, φ.apply_symm_apply v'⟩⟩
      invFun := fun e => ⟨e.1.map φ.symm, (φ.symm.map_mem_edgeSet_iff).2 e.2.1,
        Sym2.mem_map.2 ⟨v', e.2.2, rfl⟩⟩
      left_inv := fun e => Subtype.ext (sym2_map_symm_map φ e.1)
      right_inv := fun e => Subtype.ext (sym2_map_symm_map φ.symm e.1) }
  refine (Fintype.sum_equiv J _ _ (fun e => ?_)).symm
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  exact congrArg (fun t : G.edgeSet => ((f t : Fin _) : ℕ) + 1)
    (Subtype.ext (sym2_map_symm_map φ e.1).symm)

/-- Transposition: `C_n □ C_m ≃g C_m □ C_n`. -/
def torusGraph_symm (n m : ℕ) : torusGraph n m ≃g torusGraph m n :=
  SimpleGraph.boxProdComm (G := cycleZ n) (H := cycleZ m)

theorem hasSupermagicLabeling_torus_comm (n m : ℕ) [NeZero n] [NeZero m] :
    HasSupermagicLabeling (torusGraph n m) ↔ HasSupermagicLabeling (torusGraph m n) :=
  ⟨fun h => h.of_iso (torusGraph_symm n m), fun h => h.of_iso (torusGraph_symm m n)⟩

/-! ## Edges of the torus -/

section Torus

variable {n m : ℕ}

theorem zmod_one_ne {k : ℕ} (h : 3 ≤ k) : (1 : ZMod k) ≠ 0 := by
  intro h1
  have := congrArg ZMod.val h1
  rw [ZMod.val_zero, show (1 : ZMod k) = ((1 : ℕ) : ZMod k) by simp, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show 1 < k by omega)] at this
  omega

theorem zmod_two_ne {k : ℕ} (h : 3 ≤ k) : (2 : ZMod k) ≠ 0 := by
  intro h1
  have := congrArg ZMod.val h1
  rw [ZMod.val_zero, show (2 : ZMod k) = ((2 : ℕ) : ZMod k) by simp, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show 2 < k by omega)] at this
  omega

theorem ne_add_one {k : ℕ} (h : 3 ≤ k) (a : ZMod k) : a ≠ a + 1 := fun e =>
  zmod_one_ne h (by linear_combination -e)

theorem ne_sub_one {k : ℕ} (h : 3 ≤ k) (a : ZMod k) : a ≠ a - 1 := fun e =>
  zmod_one_ne h (by linear_combination e)

theorem zmod_val_sub_one {k : ℕ} [NeZero k] (y : ZMod k) : (y - 1).val = (y.val + k - 1) % k := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have e : y - 1 = y + ((k - 1 : ℕ) : ZMod k) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, ZMod.natCast_self, zero_sub,
      ← sub_eq_add_neg]
  rw [e, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
  congr 1
  omega

/-- Edge `(false, (x, y))` is `(x, y)(x, y + 1)`; edge `(true, (x, y))` is `(x, y)(x + 1, y)`. -/
def tEdge : Bool × (ZMod n × ZMod m) → Sym2 (ZMod n × ZMod m)
  | (false, p) => s(p, (p.1, p.2 + 1))
  | (true, p) => s(p, (p.1 + 1, p.2))

theorem tEdge_mem (hn : 3 ≤ n) (hm : 3 ≤ m) (i : Bool × (ZMod n × ZMod m)) :
    tEdge i ∈ (torusGraph n m).edgeSet := by
  obtain ⟨b, p⟩ := i
  cases b
  · show (torusGraph n m).Adj p (p.1, p.2 + 1)
    exact SimpleGraph.boxProd_adj.2 (Or.inr ⟨cycleZ_adj.2 ⟨ne_add_one hm p.2, Or.inl rfl⟩, rfl⟩)
  · show (torusGraph n m).Adj p (p.1 + 1, p.2)
    exact SimpleGraph.boxProd_adj.2 (Or.inl ⟨cycleZ_adj.2 ⟨ne_add_one hn p.1, Or.inl rfl⟩, rfl⟩)

theorem tEdge_inj (hn : 3 ≤ n) (hm : 3 ≤ m) : Function.Injective (tEdge (n := n) (m := m)) := by
  rintro ⟨_ | _, p1, p2⟩ ⟨_ | _, q1, q2⟩ h <;>
  simp only [tEdge, Sym2.eq_iff, Prod.mk.injEq] at h <;>
  rcases h with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ <;>
  first
  | (subst h1; subst h2; rfl)
  | (exfalso
     first
     | exact zmod_one_ne hn (by linear_combination h1 - h3)
     | exact zmod_one_ne hn (by linear_combination h3 - h1)
     | exact zmod_one_ne hm (by linear_combination h2 - h4)
     | exact zmod_one_ne hm (by linear_combination h4 - h2)
     | exact zmod_two_ne hn (by linear_combination h1 - h3)
     | exact zmod_two_ne hn (by linear_combination h3 - h1)
     | exact zmod_two_ne hm (by linear_combination h2 - h4)
     | exact zmod_two_ne hm (by linear_combination h4 - h2))

theorem tEdge_surj (e : Sym2 (ZMod n × ZMod m)) (he : e ∈ (torusGraph n m).edgeSet) :
    ∃ i, tEdge i = e := by
  induction e using Sym2.ind with
  | h v w =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases SimpleGraph.boxProd_adj.1 he with ⟨ha, h2⟩ | ⟨ha, h1⟩
    · rcases (cycleZ_adj.1 ha).2 with h | h
      · refine ⟨(true, v), ?_⟩
        simp only [tEdge]
        rw [show w = (v.1 + 1, v.2) from Prod.ext h h2.symm]
      · refine ⟨(true, w), ?_⟩
        simp only [tEdge]
        rw [show v = (w.1 + 1, w.2) from Prod.ext h h2, Sym2.eq_swap]
    · rcases (cycleZ_adj.1 ha).2 with h | h
      · refine ⟨(false, v), ?_⟩
        simp only [tEdge]
        rw [show w = (v.1, v.2 + 1) from Prod.ext h1.symm h]
      · refine ⟨(false, w), ?_⟩
        simp only [tEdge]
        rw [show v = (w.1, w.2 + 1) from Prod.ext h1 h, Sym2.eq_swap]

/-- The four edge indices at a vertex `v`. -/
def S4 (v : ZMod n × ZMod m) : Finset (Bool × (ZMod n × ZMod m)) :=
  {(false, v), (false, (v.1, v.2 - 1)), (true, v), (true, (v.1 - 1, v.2))}

theorem mem_tEdge_iff (v : ZMod n × ZMod m) (i : Bool × (ZMod n × ZMod m)) :
    v ∈ tEdge i ↔ i ∈ S4 v := by
  obtain ⟨_ | _, p⟩ := i <;>
  simp only [tEdge, Sym2.mem_iff, S4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, or_false, false_or]
  · constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Prod.ext rfl (by simp))
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Prod.ext rfl (by simp))
  · constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Prod.ext (by simp) rfl)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Prod.ext (by simp) rfl)

/-- A labeling of the torus by `lab : Bool × V → ℕ` (indexed as in `tEdge`) that is a bijection
onto `[1, 2nm]` with constant vertex sums is supermagic. -/
theorem supermagic_of_lab [NeZero n] [NeZero m] (hn : 3 ≤ n) (hm : 3 ≤ m) (lab : Bool × (ZMod n × ZMod m) → ℕ)
    (hlo : ∀ i, 1 ≤ lab i) (hhi : ∀ i, lab i ≤ 2 * (n * m))
    (hsurj : ∀ k, 1 ≤ k → k ≤ 2 * (n * m) → ∃ i, lab i = k) (c : ℕ)
    (hw : ∀ v : ZMod n × ZMod m, lab (false, v) + lab (false, (v.1, v.2 - 1)) + lab (true, v) +
      lab (true, (v.1 - 1, v.2)) = c) :
    HasSupermagicLabeling (torusGraph n m) := by
  let Eb : Bool × (ZMod n × ZMod m) → (torusGraph n m).edgeSet :=
    fun i => ⟨tEdge i, tEdge_mem hn hm i⟩
  have hEb : Function.Bijective Eb := by
    refine ⟨fun i j hij => tEdge_inj hn hm (congrArg Subtype.val hij), fun e => ?_⟩
    obtain ⟨i, hi⟩ := tEdge_surj e.1 e.2
    exact ⟨i, Subtype.ext hi⟩
  let E := Equiv.ofBijective Eb hEb
  have hcardV : Fintype.card (Bool × (ZMod n × ZMod m)) = 2 * (n * m) := by
    simp [Fintype.card_prod, ZMod.card]
  have hcard : Fintype.card (torusGraph n m).edgeSet = 2 * (n * m) :=
    (Fintype.card_congr E).symm.trans hcardV
  let Lf : Bool × (ZMod n × ZMod m) → Fin (Fintype.card (torusGraph n m).edgeSet) :=
    fun i => ⟨lab i - 1, by rw [hcard]; have := hlo i; have := hhi i; omega⟩
  have hLf : Function.Bijective Lf := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun k => ?_, by rw [Fintype.card_fin, hcard, hcardV]⟩
    have hk : k.val < 2 * (n * m) := lt_of_lt_of_eq k.2 hcard
    obtain ⟨i, hi⟩ := hsurj (k.val + 1) (by omega) (by omega)
    exact ⟨i, Fin.ext (show lab i - 1 = k.val by omega)⟩
  let LE := Equiv.ofBijective Lf hLf
  refine ⟨E.symm.trans LE, c, fun v => ?_⟩
  have key : ∀ i, (((E.symm.trans LE) (Eb i) : Fin _) : ℕ) + 1 = lab i := by
    intro i
    have hi : E.symm (Eb i) = i := E.symm_apply_apply i
    show ((LE (E.symm (Eb i)) : ℕ)) + 1 = lab i
    rw [hi]
    show lab i - 1 + 1 = lab i
    have := hlo i
    omega
  let K : (S4 v) ≃ (torusGraph n m).incidenceSet v :=
    { toFun := fun i => ⟨tEdge i.1, tEdge_mem hn hm i.1, (mem_tEdge_iff v i.1).2 i.2⟩
      invFun := fun e => ⟨E.symm ⟨e.1, e.2.1⟩, (mem_tEdge_iff v _).1 (by
        have : tEdge (E.symm ⟨e.1, e.2.1⟩) = e.1 :=
          congrArg Subtype.val (E.apply_symm_apply ⟨e.1, e.2.1⟩)
        rw [this]
        exact e.2.2)⟩
      left_inv := fun i => Subtype.ext (E.symm_apply_apply i.1)
      right_inv := fun e => Subtype.ext (show tEdge (E.symm ⟨e.1, e.2.1⟩) = e.1 from
        congrArg Subtype.val (E.apply_symm_apply ⟨e.1, e.2.1⟩)) }
  have hsum : ∑ e : (torusGraph n m).incidenceSet v,
      ((((E.symm.trans LE) ⟨e.1, (torusGraph n m).incidenceSet_subset v e.2⟩ : Fin _) : ℕ) + 1) =
      ∑ i : (S4 v), lab i.1 := by
    refine (Fintype.sum_equiv K _ _ (fun i => ?_)).symm
    exact (key i.1).symm
  rw [hsum, Finset.sum_coe_sort (S4 v) lab]
  have hm1 := ne_sub_one hm v.2
  have hn1 := ne_sub_one hn v.1
  rw [S4, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have := hw v
    omega
  · simp only [Finset.mem_singleton]
    exact fun h => hn1 (congrArg (fun q => q.2.1) h)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => Bool.false_ne_true (congrArg Prod.fst h),
      fun h => Bool.false_ne_true (congrArg Prod.fst h)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hm1 (congrArg (fun q => q.2.2) h),
      fun h => Bool.false_ne_true (congrArg Prod.fst h),
      fun h => Bool.false_ne_true (congrArg Prod.fst h)⟩

end Torus

/-! ## Column data and the local conditions -/

/-- One column `y` of a labeling: values `hL x` (horizontal edge `(x, y)(x, y + 1)`) and `vL x`
(vertical edge `(x, y)(x + 1, y)`) with their types (`true` = bottom), and, for a site column,
its orientation `site = some r` and the insertion data `w = W`, `p = P`. -/
structure Col where
  hL : ℕ → ℕ
  hB : ℕ → Bool
  vL : ℕ → ℕ
  vB : ℕ → Bool
  site : Option Bool
  w : ℕ → ℕ
  p : ℕ → ℕ

/-- Column from lists; the types default to horizontal bottom and vertical top. -/
def mkC (hl vl : List ℕ) (s : Option Bool) (w p : List ℕ) (hb vb : List Bool) : Col :=
  ⟨fun x => hl.getD x 0, fun x => hb.getD x true, fun x => vl.getD x 0, fun x => vb.getD x false,
    s, fun x => w.getD x 0, fun x => p.getD x 0⟩

/-- Filler column used as the default of `List.getD`. -/
def dcol : Col := mkC [] [] none [] [] [] []

/-- Cyclic predecessor `x - 1` in `[0, n)`. -/
def pr (n x : ℕ) : ℕ := (x + n - 1) % n

/-- Value of a bottom edge. -/
def bv (L : ℕ) : Bool → ℕ
  | true => L
  | false => 0

/-- Value of a top edge. -/
def tv (L : ℕ) : Bool → ℕ
  | true => 0
  | false => L

/-- Bottom indicator. -/
def bc : Bool → ℕ
  | true => 1
  | false => 0

/-- High bottom edge: bottom with `L > T`. -/
def hiB (T L : ℕ) : Bool → ℕ
  | true => min 1 (L - T)
  | false => 0

/-- High top edge: top with `L > T - n`. -/
def hiT (n T L : ℕ) : Bool → ℕ
  | true => 0
  | false => min 1 (L + n - T)

/-- `1` for a site column with orientation `r = 1`. -/
def ia (c : Col) : ℕ :=
  match c.site with
  | some true => 1
  | _ => 0

/-- `1` for a site column with orientation `r = 0`. -/
def ib (c : Col) : ℕ :=
  match c.site with
  | some false => 1
  | _ => 0

/-- Condition (S0) at vertex `(x, y)`, where `a` is column `y - 1` and `b` is column `y`: two
bottom edges, and the bottom values sum to the top values. -/
abbrev Vtx0 (n : ℕ) (a b : Col) (x : ℕ) : Prop :=
  bc (a.hB x) + bc (b.hB x) + bc (b.vB x) + bc (b.vB (pr n x)) = 2 ∧
  bv (a.hL x) (a.hB x) + bv (b.hL x) (b.hB x) + bv (b.vL x) (b.vB x) +
      bv (b.vL (pr n x)) (b.vB (pr n x)) =
    tv (a.hL x) (a.hB x) + tv (b.hL x) (b.hB x) + tv (b.vL x) (b.vB x) +
      tv (b.vL (pr n x)) (b.vB (pr n x))

/-- (S0) and (S4) at vertex `(x, y)`: `#(high bottom) + site(v) = #(high top)`. -/
abbrev Vtx (n T : ℕ) (a b : Col) (x : ℕ) : Prop :=
  Vtx0 n a b x ∧
  hiB T (a.hL x) (a.hB x) + hiB T (b.hL x) (b.hB x) + hiB T (b.vL x) (b.vB x) +
      hiB T (b.vL (pr n x)) (b.vB (pr n x)) + (ia a + ib b) =
    hiT n T (a.hL x) (a.hB x) + hiT n T (b.hL x) (b.hB x) + hiT n T (b.vL x) (b.vB x) +
      hiT n T (b.vL (pr n x)) (b.vB (pr n x))

/-- Local part of (S1)–(S3) for a site column at row `x`: `A = hL` is bottom with
`A ∈ (T - 4n, T]`, `W ∈ (T, T + 4n]`, `P ∈ (T - n, T + n]` and `P(x) + P(x - 1) = A(x) + W(x)`. -/
abbrev SiteX (n T : ℕ) (c : Col) (x : ℕ) : Prop :=
  c.hB x = true ∧ T < c.hL x + 4 * n ∧ c.hL x ≤ T ∧ T < c.w x ∧ c.w x ≤ T + 4 * n ∧
    T < c.p x + n ∧ c.p x ≤ T + n ∧ c.p x + c.p (pr n x) = c.hL x + c.w x

/-- Local site conditions of a column (vacuous for non-site columns). -/
abbrev SiteOK (n T : ℕ) (c : Col) : Prop := c.site ≠ none → ∀ x < n, SiteX n T c x

/-- Condition on consecutive columns for the insertion structure. -/
abbrev Q (n T : ℕ) (a b : Col) : Prop := SiteOK n T a ∧ SiteOK n T b ∧ ∀ x < n, Vtx n T a b x

/-- Condition on consecutive columns for (S0). -/
abbrev Q0 (n : ℕ) (a b : Col) : Prop := ∀ x < n, Vtx0 n a b x

theorem siteOK_of_none {n T : ℕ} {c : Col} (h : c.site = none) : SiteOK n T c :=
  fun h' => absurd h h'

/-! ## Chains over a cyclic list of columns -/

/-- `ChainFrom R a [b₀, …, b_k]`: `R a b₀`, `R b₀ b₁`, …, `R b_{k-1} b_k`. With `a` the last
element, it states `R` for all cyclically consecutive pairs. -/
def ChainFrom {α : Type*} (R : α → α → Prop) : α → List α → Prop
  | _, [] => True
  | a, b :: l => R a b ∧ ChainFrom R b l

theorem chainFrom_cons {α : Type*} {R : α → α → Prop} {a b : α} {l : List α} :
    ChainFrom R a (b :: l) ↔ R a b ∧ ChainFrom R b l := Iff.rfl

theorem chainFrom_nil {α : Type*} {R : α → α → Prop} {a : α} : ChainFrom R a [] ↔ True := Iff.rfl

theorem chainFrom_mono {α : Type*} {R R' : α → α → Prop} (h : ∀ a b, R a b → R' a b) :
    ∀ {a : α} {l : List α}, ChainFrom R a l → ChainFrom R' a l
  | _, [], _ => trivial
  | a, b :: _, hc => chainFrom_cons.2 ⟨h a b (chainFrom_cons.1 hc).1,
      chainFrom_mono h (chainFrom_cons.1 hc).2⟩

theorem chainFrom_append {α : Type*} {R : α → α → Prop} :
    ∀ {z : α} {l1 l2 : List α}, ChainFrom R z l1 →
      (∀ w ∈ (z :: l1).getLast?, ChainFrom R w l2) → ChainFrom R z (l1 ++ l2)
  | z, [], _, _, h2 => h2 z (by simp)
  | z, b :: l1, l2, h1, h2 => by
    rw [List.cons_append, chainFrom_cons]
    exact ⟨(chainFrom_cons.1 h1).1, chainFrom_append (chainFrom_cons.1 h1).2
      (by simpa only [List.getLast?_cons_cons] using h2)⟩

theorem lastOpt_cons_of_ne_nil {α : Type*} (z : α) {l : List α} (h : l ≠ []) :
    (z :: l).getLast? = l.getLast? := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil h
  exact List.getLast?_cons_cons

theorem chainFrom_flatMap {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop}
    {e : α → List β} (he : ∀ c, e c ≠ [])
    (H : ∀ a b, R a b → ∀ z ∈ (e a).getLast?, ChainFrom R' z (e b)) :
    ∀ {a : α} {l : List α}, ChainFrom R a l → ∀ z ∈ (e a).getLast?, ChainFrom R' z (l.flatMap e)
  | _, [], _, _, _ => trivial
  | a, b :: l, hc, z, hz => by
    rw [List.flatMap_cons]
    refine chainFrom_append (H a b (chainFrom_cons.1 hc).1 z hz) (fun w hw => ?_)
    rw [lastOpt_cons_of_ne_nil z (he b)] at hw
    exact chainFrom_flatMap he H (chainFrom_cons.1 hc).2 w hw

theorem lastOpt_flatMap {α β : Type*} {e : α → List β} (he : ∀ c, e c ≠ []) {a : α}
    {l : List α} (hl : l.getLast? = some a) : (l.flatMap e).getLast? = (e a).getLast? := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl
  obtain ⟨y, hy⟩ : ∃ y, (e a).getLast? = some y :=
    Option.ne_none_iff_exists'.1 (by rw [Ne, List.getLast?_eq_none_iff]; exact he a)
  rw [List.flatMap_append, List.getLast?_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hy, Option.some_or]

theorem chainFrom_getD {α : Type*} {R : α → α → Prop} (d : α) :
    ∀ {a : α} {l : List α}, ChainFrom R a l → ∀ i < l.length,
      R (if i = 0 then a else l.getD (i - 1) d) (l.getD i d)
  | _, [], _, i, hi => absurd hi (by simp)
  | a, b :: l, hc, 0, _ => by simpa using (chainFrom_cons.1 hc).1
  | a, b :: l, hc, i + 1, hi => by
    have := chainFrom_getD d (chainFrom_cons.1 hc).2 i (by simpa using hi)
    cases i with
    | zero => simpa using this
    | succ k => simpa using this

/-- Cyclic form: `R (col (i - 1)) (col i)` for every index `i`. -/
theorem chain_cyc {α : Type*} {R : α → α → Prop} (d : α) {a : α} {l : List α}
    (h : ChainFrom R a l) (hl : l.getLast? = some a) :
    ∀ i < l.length, R (l.getD ((i + l.length - 1) % l.length) d) (l.getD i d) := by
  intro i hi
  have h1 := chainFrom_getD d h i hi
  by_cases h0 : i = 0
  · subst h0
    have ha : l.getD (l.length - 1) d = a := by
      rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hl, Option.getD_some]
    rw [if_pos rfl] at h1
    rwa [Nat.zero_add, Nat.mod_eq_of_lt (show l.length - 1 < l.length by omega), ha]
  · rw [if_neg h0] at h1
    rwa [show i + l.length - 1 = (i - 1) + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i - 1 < l.length by omega)]

theorem siteOK_of_chain {n T : ℕ} :
    ∀ {a : Col} {l : List Col}, ChainFrom (Q n T) a l → ∀ c ∈ l, SiteOK n T c
  | _, [], _, c, hc => absurd hc (by simp)
  | a, b :: l, h, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact (chainFrom_cons.1 h).1.2.1
    · exact siteOK_of_chain (chainFrom_cons.1 h).2 c hc

theorem getD_mem' {l : List Col} {y : ℕ} (hy : y < l.length) : l.getD y dcol ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy, Option.getD_some]
  exact List.getElem_mem hy

/-! ## Value multisets -/

/-- Singleton list for a bottom edge. -/
def eLB (L : ℕ) : Bool → List ℕ
  | true => [L]
  | false => []

theorem eLB_true (L : ℕ) : eLB L true = [L] := rfl

theorem eLB_false (L : ℕ) : eLB L false = [] := rfl

/-- Singleton list for a top edge. -/
def eLT (L : ℕ) : Bool → List ℕ
  | true => []
  | false => [L]

theorem eLT_true (L : ℕ) : eLT L true = [] := rfl

theorem eLT_false (L : ℕ) : eLT L false = [L] := rfl

/-- Values of the bottom edges of a column. -/
def botsL (n : ℕ) (c : Col) : List ℕ :=
  (List.range n).flatMap fun x => eLB (c.hL x) (c.hB x) ++ eLB (c.vL x) (c.vB x)

/-- Values of the top edges of a column. -/
def topsL (n : ℕ) (c : Col) : List ℕ :=
  (List.range n).flatMap fun x => eLT (c.hL x) (c.hB x) ++ eLT (c.vL x) (c.vB x)

/-- New bottom values `A + 4n` and `W` of a site column (S2). -/
def newL (n : ℕ) (c : Col) : List ℕ :=
  match c.site with
  | none => []
  | some _ => (List.range n).flatMap fun x => [c.hL x + 4 * n] ++ [c.w x]

/-- New top values `P` and `P + 2n` of a site column (S3). -/
def newPL (n : ℕ) (c : Col) : List ℕ :=
  match c.site with
  | none => []
  | some _ => (List.range n).flatMap fun x => [c.p x] ++ [c.p x + 2 * n]

/-- The multiset of values of `f` over all columns. -/
def MS (f : Col → List ℕ) (l : List Col) : Multiset ℕ := ((l.flatMap f : List ℕ) : Multiset ℕ)

/-- The multiset `{s, …, s + k - 1}`. -/
def I (s k : ℕ) : Multiset ℕ := ((List.range' s k : List ℕ) : Multiset ℕ)

/-- Condition (S0) for a list of columns: each type uses every value in `[1, nm]` once, and
(S0) holds at every vertex. -/
structure TwoType (n : ℕ) (l : List Col) : Prop where
  npos : 0 < n
  bots : MS (botsL n) l = I 1 (n * l.length)
  tops : MS (topsL n) l = I 1 (n * l.length)
  chain : ∃ a, l.getLast? = some a ∧ ChainFrom (Q0 n) a l

/-- Conditions (S0)–(S4) with threshold `T`, two site columns and fill conditions (S2), (S3). -/
structure Good (n T : ℕ) (l : List Col) : Prop where
  npos : 0 < n
  hT1 : n ≤ T
  hT2 : T ≤ n * l.length
  bots : MS (botsL n) l = I 1 (n * l.length)
  tops : MS (topsL n) l = I 1 (n * l.length)
  news : MS (newL n) l = I (T + 1) (4 * n)
  newp : MS (newPL n) l = I (T + 1 - n) (4 * n)
  sites : l.countP (fun c => c.site.isSome) = 2
  chain : ∃ a, l.getLast? = some a ∧ ChainFrom (Q n T) a l

theorem Good.twoType {n T : ℕ} {l : List Col} (h : Good n T l) : TwoType n l := by
  obtain ⟨a, h1, h2⟩ := h.chain
  exact ⟨h.npos, h.bots, h.tops, a, h1, chainFrom_mono (fun _ _ hq x hx => (hq.2.2 x hx).1) h2⟩

/-! ## The two-type ansatz gives a supermagic labeling -/

/-- Label of an edge from its value and type: bottom `L`, top `2N + 1 - L`. -/
def act (N L : ℕ) : Bool → ℕ
  | true => L
  | false => 2 * N + 1 - L

/-- Label of horizontal (`false`) or vertical (`true`) edge `x` of column `c`. -/
def edgeLab (N : ℕ) (c : Col) (x : ℕ) : Bool → ℕ
  | false => act N (c.hL x) (c.hB x)
  | true => act N (c.vL x) (c.vB x)

/-- The labeling of `C_n □ C_m` read off a list of columns. -/
def labOf (n m : ℕ) (l : List Col) (i : Bool × (ZMod n × ZMod m)) : ℕ :=
  edgeLab (n * m) (l.getD i.2.2.val dcol) i.2.1.val i.1

theorem act4 (N L1 L2 L3 L4 : ℕ) (b1 b2 b3 b4 : Bool)
    (hc : bc b1 + bc b2 + bc b3 + bc b4 = 2)
    (hs : bv L1 b1 + bv L2 b2 + bv L3 b3 + bv L4 b4 = tv L1 b1 + tv L2 b2 + tv L3 b3 + tv L4 b4)
    (h1 : L1 ≤ N) (h2 : L2 ≤ N) (h3 : L3 ≤ N) (h4 : L4 ≤ N) :
    act N L1 b1 + act N L2 b2 + act N L3 b3 + act N L4 b4 = 4 * N + 2 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp only [act, bc, bv, tv] at hc hs ⊢ <;> omega

theorem mem_bots {n : ℕ} {l : List Col} {c : Col} (hc : c ∈ l) {x : ℕ} (hx : x < n) :
    (c.hB x = true → c.hL x ∈ MS (botsL n) l) ∧ (c.vB x = true → c.vL x ∈ MS (botsL n) l) := by
  constructor <;> intro hb <;>
    simp only [MS, Multiset.mem_coe, List.mem_flatMap, botsL, List.mem_range, List.mem_append] <;>
    exact ⟨c, hc, x, hx, by rw [hb]; simp [eLB]⟩

theorem mem_tops {n : ℕ} {l : List Col} {c : Col} (hc : c ∈ l) {x : ℕ} (hx : x < n) :
    (c.hB x = false → c.hL x ∈ MS (topsL n) l) ∧ (c.vB x = false → c.vL x ∈ MS (topsL n) l) := by
  constructor <;> intro hb <;>
    simp only [MS, Multiset.mem_coe, List.mem_flatMap, topsL, List.mem_range, List.mem_append] <;>
    exact ⟨c, hc, x, hx, by rw [hb]; simp [eLT]⟩

theorem mem_bots_rev {n : ℕ} {l : List Col} {k : ℕ} (h : k ∈ MS (botsL n) l) :
    ∃ c ∈ l, ∃ x < n, (c.hB x = true ∧ c.hL x = k) ∨ (c.vB x = true ∧ c.vL x = k) := by
  simp only [MS, Multiset.mem_coe, List.mem_flatMap, botsL, List.mem_range, List.mem_append] at h
  obtain ⟨c, hc, x, hx, h⟩ := h
  refine ⟨c, hc, x, hx, ?_⟩
  cases hb : c.hB x <;> cases hv : c.vB x <;>
    simp only [hb, hv, eLB, List.mem_singleton, List.not_mem_nil, or_false, false_or, true_and,
      Bool.false_eq_true, false_and] at h ⊢ <;> omega

theorem mem_tops_rev {n : ℕ} {l : List Col} {k : ℕ} (h : k ∈ MS (topsL n) l) :
    ∃ c ∈ l, ∃ x < n, (c.hB x = false ∧ c.hL x = k) ∨ (c.vB x = false ∧ c.vL x = k) := by
  simp only [MS, Multiset.mem_coe, List.mem_flatMap, topsL, List.mem_range, List.mem_append] at h
  obtain ⟨c, hc, x, hx, h⟩ := h
  refine ⟨c, hc, x, hx, ?_⟩
  cases hb : c.hB x <;> cases hv : c.vB x <;>
    simp only [hb, hv, eLT, List.mem_singleton, List.not_mem_nil, or_false, false_or, true_and,
      Bool.true_eq_false, false_and] at h ⊢ <;> omega

/-- **Two-type ansatz.** Condition (S0) on a list of `m` columns gives a supermagic labeling of
`C_n □ C_m` (magic constant `4nm + 2`). -/
theorem twoType_supermagic {n m : ℕ} [NeZero n] [NeZero m] (hn : 3 ≤ n) (hm : 3 ≤ m)
    (l : List Col) (hl : l.length = m) (h : TwoType n l) :
    HasSupermagicLabeling (torusGraph n m) := by
  obtain ⟨-, hbots, htops, a, hlast, hchain⟩ := h
  rw [hl] at hbots htops
  have hI : ∀ k, k ∈ I 1 (n * m) → 1 ≤ k ∧ k ≤ n * m := fun k hk => by
    simp only [I, Multiset.mem_coe, List.mem_range'_1] at hk
    omega
  have hrange : ∀ c ∈ l, ∀ x < n,
      (1 ≤ c.hL x ∧ c.hL x ≤ n * m) ∧ (1 ≤ c.vL x ∧ c.vL x ≤ n * m) := by
    intro c hc x hx
    refine ⟨?_, ?_⟩
    · cases hb : c.hB x
      · exact hI _ (by rw [← htops]; exact (mem_tops hc hx).1 hb)
      · exact hI _ (by rw [← hbots]; exact (mem_bots hc hx).1 hb)
    · cases hb : c.vB x
      · exact hI _ (by rw [← htops]; exact (mem_tops hc hx).2 hb)
      · exact hI _ (by rw [← hbots]; exact (mem_bots hc hx).2 hb)
  have hlab : ∀ i, 1 ≤ labOf n m l i ∧ labOf n m l i ≤ 2 * (n * m) := by
    rintro ⟨b, x, y⟩
    have hc := getD_mem' (l := l) (y := y.val) (by rw [hl]; exact ZMod.val_lt y)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hrange _ hc x.val (ZMod.val_lt x)
    cases b
    · simp only [labOf, edgeLab]
      cases (l.getD y.val dcol).hB x.val <;> simp only [act] <;> omega
    · simp only [labOf, edgeLab]
      cases (l.getD y.val dcol).vB x.val <;> simp only [act] <;> omega
  have hidx : ∀ c ∈ l, ∃ y : ZMod m, l.getD y.val dcol = c := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    refine ⟨(i : ZMod m), ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show i < m by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
  have hxv : ∀ x < n, ((x : ZMod n)).val = x := fun x hx => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  have hsurj : ∀ k, 1 ≤ k → k ≤ 2 * (n * m) → ∃ i, labOf n m l i = k := by
    intro k hk1 hk2
    by_cases hk : k ≤ n * m
    · have hmem : k ∈ MS (botsL n) l := by
        rw [hbots]
        simp only [I, Multiset.mem_coe, List.mem_range'_1]
        omega
      obtain ⟨c, hc, x, hx, hcase⟩ := mem_bots_rev hmem
      obtain ⟨y, hy⟩ := hidx c hc
      rcases hcase with ⟨hb, hL⟩ | ⟨hb, hL⟩
      · exact ⟨(false, ((x : ZMod n), y)), by simp only [labOf, edgeLab, hy, hxv x hx, hb, act, hL]⟩
      · exact ⟨(true, ((x : ZMod n), y)), by simp only [labOf, edgeLab, hy, hxv x hx, hb, act, hL]⟩
    · have hmem : 2 * (n * m) + 1 - k ∈ MS (topsL n) l := by
        rw [htops]
        simp only [I, Multiset.mem_coe, List.mem_range'_1]
        omega
      obtain ⟨c, hc, x, hx, hcase⟩ := mem_tops_rev hmem
      obtain ⟨y, hy⟩ := hidx c hc
      rcases hcase with ⟨hb, hL⟩ | ⟨hb, hL⟩
      · refine ⟨(false, ((x : ZMod n), y)), ?_⟩
        simp only [labOf, edgeLab, hy, hxv x hx, hb, act, hL]
        omega
      · refine ⟨(true, ((x : ZMod n), y)), ?_⟩
        simp only [labOf, edgeLab, hy, hxv x hx, hb, act, hL]
        omega
  refine supermagic_of_lab hn hm (labOf n m l) (fun i => (hlab i).1) (fun i => (hlab i).2) hsurj
    (4 * (n * m) + 2) ?_
  rintro ⟨x, y⟩
  have hyl : y.val < l.length := by rw [hl]; exact ZMod.val_lt y
  have hq := chain_cyc dcol hchain hlast y.val hyl
  rw [hl] at hq
  have hx := ZMod.val_lt x
  obtain ⟨hc2, hbal⟩ := hq x.val hx
  have hcur := getD_mem' (l := l) hyl
  have hprev := getD_mem' (l := l) (y := (y.val + m - 1) % m)
    (by rw [hl]; exact Nat.mod_lt _ (by omega))
  have hpx : pr n x.val < n := Nat.mod_lt _ (by omega)
  obtain ⟨⟨-, a2⟩, -⟩ := hrange _ hprev x.val hx
  obtain ⟨⟨-, c2⟩, -, c4⟩ := hrange _ hcur x.val hx
  obtain ⟨-, -, c6⟩ := hrange _ hcur (pr n x.val) hpx
  have := act4 (n * m) _ _ _ _ _ _ _ _ hc2 hbal a2 c2 c4 c6
  simp only [labOf, edgeLab, zmod_val_sub_one, pr] at this ⊢
  omega

/-! ## The insertion -/

/-- Shift used by the insertion: a high edge gains `F`, a low edge keeps its value. -/
def sh (n T F L : ℕ) : Bool → ℕ
  | true => if T < L then L + F else L
  | false => if T < L + n then L + F else L

/-- An old column after the insertion (no longer a site). -/
def shiftCol (n T : ℕ) (c : Col) : Col :=
  { c with
    hL := fun x => sh n T (4 * n) (c.hL x) (c.hB x)
    vL := fun x => sh n T (4 * n) (c.vL x) (c.vB x)
    site := none }

/-- New middle column for `r = 1`: path value `W`, vertical values `P`. -/
def mid1 (c : Col) : Col := ⟨c.w, fun _ => true, c.p, fun _ => false, none, c.w, c.p⟩

/-- New site column for `r = 1`: path value `A + 4n`, vertical values `P + 2n`. -/
def top1 (n : ℕ) (c : Col) : Col :=
  ⟨fun x => c.hL x + 4 * n, fun _ => true, fun x => c.p x + 2 * n, fun _ => false, some true,
    fun x => c.w x + 4 * n, fun x => c.p x + 4 * n⟩

/-- New site column for `r = 0`: the old column with path value `A + 4n`. -/
def first0 (n T : ℕ) (c : Col) : Col :=
  { shiftCol n T c with
    hL := fun x => c.hL x + 4 * n
    hB := fun _ => true
    site := some false
    w := fun x => c.w x + 4 * n
    p := fun x => c.p x + 4 * n }

/-- New middle column for `r = 0`: path value `W`, vertical values `P + 2n`. -/
def mid0 (n : ℕ) (c : Col) : Col :=
  ⟨c.w, fun _ => true, fun x => c.p x + 2 * n, fun _ => false, none, c.w, c.p⟩

/-- New last column for `r = 0`: path value `A`, vertical values `P`. -/
def bot0 (c : Col) : Col := ⟨c.hL, fun _ => true, c.p, fun _ => false, none, c.w, c.p⟩

/-- The insertion on one column: a site column is replaced by three columns. -/
def expand (n T : ℕ) (c : Col) : List Col :=
  match c.site with
  | none => [shiftCol n T c]
  | some true => [shiftCol n T c, mid1 c, top1 n c]
  | some false => [first0 n T c, mid0 n c, bot0 c]

theorem expand_none {n T : ℕ} {c : Col} (h : c.site = none) : expand n T c = [shiftCol n T c] := by
  simp only [expand, h]

theorem expand_true {n T : ℕ} {c : Col} (h : c.site = some true) :
    expand n T c = [shiftCol n T c, mid1 c, top1 n c] := by
  simp only [expand, h]

theorem expand_false {n T : ℕ} {c : Col} (h : c.site = some false) :
    expand n T c = [first0 n T c, mid0 n c, bot0 c] := by
  simp only [expand, h]

theorem expand_ne_nil (n T : ℕ) (c : Col) : expand n T c ≠ [] := by
  cases hs : c.site with
  | none => rw [expand_none hs]; simp
  | some r => cases r with
    | true => rw [expand_true hs]; simp
    | false => rw [expand_false hs]; simp

theorem length_expand (n T : ℕ) (c : Col) :
    (expand n T c).length = 1 + 2 * (if c.site.isSome then 1 else 0) := by
  cases hs : c.site with
  | none => simp [expand_none hs]
  | some r => cases r with
    | true => simp [expand_true hs]
    | false => simp [expand_false hs]

theorem countP_expand (n T : ℕ) (c : Col) :
    (expand n T c).countP (fun c => c.site.isSome) = if c.site.isSome then 1 else 0 := by
  cases hs : c.site with
  | none => simp [expand_none hs, shiftCol]
  | some r => cases r with
    | true => simp [expand_true hs, shiftCol, mid1, top1]
    | false => simp [expand_false hs, first0, mid0, bot0]

theorem length_flatMap_expand (n T : ℕ) (l : List Col) :
    (l.flatMap (expand n T)).length = l.length + 2 * l.countP (fun c => c.site.isSome) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.flatMap_cons, List.length_append, List.countP_cons, List.length_cons,
      length_expand, ih]
    omega

theorem countP_flatMap_expand (n T : ℕ) (l : List Col) :
    (l.flatMap (expand n T)).countP (fun c => c.site.isSome) =
      l.countP (fun c => c.site.isSome) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, countP_expand, ih]
    omega

/-! ### Multiset bookkeeping -/

theorem coe_flatMap {α β : Type*} (l : List α) (f : α → List β) :
    ((l.flatMap f : List β) : Multiset β) = (l.map fun a => ((f a : List β) : Multiset β)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]

theorem sum_map_add' {α : Type*} (l : List α) (f g : α → Multiset ℕ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem map_sum' {α : Type*} (l : List α) (f : α → Multiset ℕ) (g : ℕ → ℕ) :
    Multiset.map g (l.map f).sum = (l.map fun a => Multiset.map g (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Multiset.map_add, ih]

theorem sum_congr' {n : ℕ} {f g : ℕ → Multiset ℕ} (h : ∀ x < n, f x = g x) :
    ((List.range n).map f).sum = ((List.range n).map g).sum := by
  rw [List.map_congr_left (fun x hx => h x (List.mem_range.1 hx))]

theorem sum_congr_mem {l : List Col} {f g : Col → Multiset ℕ} (h : ∀ c ∈ l, f c = g c) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem MS_eq (f : Col → List ℕ) (l : List Col) :
    MS f l = (l.map fun c => ((f c : List ℕ) : Multiset ℕ)).sum := coe_flatMap l f

theorem MS_flatMap (f : Col → List ℕ) (e : Col → List Col) (l : List Col) :
    MS f (l.flatMap e) = (l.map fun c => MS f (e c)).sum := by
  simp only [MS, List.flatMap_assoc, coe_flatMap]

theorem I_append (s a b : ℕ) : I s (a + b) = I s a + I (s + a) b := by
  have h := @List.range'_append s a b 1
  rw [Nat.one_mul] at h
  rw [I, I, I, Multiset.coe_add, h]

theorem map_I_id (f : ℕ → ℕ) (s k : ℕ) (h : ∀ L, s ≤ L → L < s + k → f L = L) :
    Multiset.map f (I s k) = I s k := by
  rw [I, Multiset.map_coe, List.map_congr_left (l := List.range' s k) (f := f) (g := id) (fun L hL => by
    rw [List.mem_range'_1] at hL
    exact h L hL.1 hL.2), List.map_id]

theorem map_I_shift (f : ℕ → ℕ) (s k F : ℕ) (h : ∀ L, s ≤ L → L < s + k → f L = L + F) :
    Multiset.map f (I s k) = I (s + F) k := by
  rw [I, I, Multiset.map_coe,
    List.map_congr_left (l := List.range' s k) (f := f) (g := (F + ·)) (fun L hL => by
    rw [List.mem_range'_1] at hL
    show f L = F + L
    rw [h L hL.1 hL.2, Nat.add_comm]), List.map_add_range', Nat.add_comm F s]

theorem shift_I (f : ℕ → ℕ) (t F N : ℕ) (ht : t ≤ N) (hlo : ∀ L, L < 1 + t → f L = L)
    (hhi : ∀ L, 1 + t ≤ L → f L = L + F) :
    Multiset.map f (I 1 N) + I (1 + t) F = I 1 (N + F) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = t + k := ⟨N - t, by omega⟩
  rw [I_append, Multiset.map_add, map_I_id f 1 t (fun L _ hL => hlo L hL),
    map_I_shift f (1 + t) k F (fun L hL _ => hhi L hL),
    show t + k + F = t + (F + k) by omega, I_append, I_append]
  abel

theorem map_eLB (n T F L : ℕ) (b : Bool) :
    (eLB L b).map (fun L => sh n T F L true) = eLB (sh n T F L b) b := by
  cases b <;> rfl

theorem map_eLT (n T F L : ℕ) (b : Bool) :
    (eLT L b).map (fun L => sh n T F L false) = eLT (sh n T F L b) b := by
  cases b <;> rfl

theorem sh_low {n T F L : ℕ} (h : L ≤ T) : sh n T F L true = L := by
  simp only [sh]
  rw [if_neg (by omega)]

theorem bots_expand {n T : ℕ} (c : Col) (hc : SiteOK n T c) :
    MS (botsL n) (expand n T c) =
      Multiset.map (fun L => sh n T (4 * n) L true) (botsL n c : Multiset ℕ) +
        (newL n c : Multiset ℕ) := by
  cases hs : c.site with
  | none =>
    rw [expand_none hs]
    simp only [MS, List.flatMap_cons, List.flatMap_nil, List.append_nil, newL, hs,
      Multiset.coe_nil, add_zero, botsL, coe_flatMap, map_sum']
    apply sum_congr'
    intro x _
    simp only [shiftCol, Multiset.map_add, Multiset.map_coe, map_eLB, ← Multiset.coe_add]
  | some r =>
    cases r with
    | true =>
      rw [expand_true hs]
      simp only [MS, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add,
        newL, hs, botsL, coe_flatMap, map_sum', ← sum_map_add']
      apply sum_congr'
      intro x _
      simp only [shiftCol, mid1, top1, eLB_true, eLB_false, Multiset.map_add, Multiset.map_coe,
        map_eLB, Multiset.coe_nil, add_zero]
      abel
    | false =>
      rw [expand_false hs]
      simp only [MS, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add,
        newL, hs, botsL, coe_flatMap, map_sum', ← sum_map_add']
      apply sum_congr'
      intro x hx
      obtain ⟨hB, -, hA, -⟩ := hc (by simp [hs]) x hx
      simp only [first0, shiftCol, mid0, bot0, eLB_true, eLB_false, hB, Multiset.map_add,
        Multiset.map_coe, List.map_cons, List.map_nil, map_eLB, sh_low hA, Multiset.coe_nil,
        add_zero]
      abel

theorem tops_expand {n T : ℕ} (c : Col) (hc : SiteOK n T c) :
    MS (topsL n) (expand n T c) =
      Multiset.map (fun L => sh n T (4 * n) L false) (topsL n c : Multiset ℕ) +
        (newPL n c : Multiset ℕ) := by
  cases hs : c.site with
  | none =>
    rw [expand_none hs]
    simp only [MS, List.flatMap_cons, List.flatMap_nil, List.append_nil, newPL, hs,
      Multiset.coe_nil, add_zero, topsL, coe_flatMap, map_sum']
    apply sum_congr'
    intro x _
    simp only [shiftCol, Multiset.map_add, Multiset.map_coe, map_eLT, ← Multiset.coe_add]
  | some r =>
    cases r with
    | true =>
      rw [expand_true hs]
      simp only [MS, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add,
        newPL, hs, topsL, coe_flatMap, map_sum', ← sum_map_add']
      apply sum_congr'
      intro x _
      simp only [shiftCol, mid1, top1, eLT_true, eLT_false, Multiset.map_add, Multiset.map_coe,
        map_eLT, Multiset.coe_nil, zero_add]
    | false =>
      rw [expand_false hs]
      simp only [MS, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← Multiset.coe_add,
        newPL, hs, topsL, coe_flatMap, map_sum', ← sum_map_add']
      apply sum_congr'
      intro x hx
      obtain ⟨hB, -⟩ := hc (by simp [hs]) x hx
      simp only [first0, shiftCol, mid0, bot0, eLT_true, eLT_false, hB, Multiset.map_coe, map_eLT,
        Multiset.coe_nil, zero_add]
      abel

theorem news_expand {n T : ℕ} (c : Col) :
    MS (newL n) (expand n T c) = Multiset.map (· + 4 * n) (newL n c : Multiset ℕ) := by
  cases hs : c.site with
  | none =>
    rw [expand_none hs]
    simp [MS, newL, hs, shiftCol]
  | some r =>
    cases r with
    | true =>
      rw [expand_true hs]
      simp [MS, newL, hs, shiftCol, mid1, top1, List.map_flatMap]
    | false =>
      rw [expand_false hs]
      simp [MS, newL, hs, first0, mid0, bot0, List.map_flatMap]

theorem newps_expand {n T : ℕ} (c : Col) :
    MS (newPL n) (expand n T c) = Multiset.map (· + 4 * n) (newPL n c : Multiset ℕ) := by
  cases hs : c.site with
  | none =>
    rw [expand_none hs]
    simp [MS, newPL, hs, shiftCol]
  | some r =>
    cases r with
    | true =>
      rw [expand_true hs]
      simp [MS, newPL, hs, shiftCol, mid1, top1, List.map_flatMap, Nat.add_right_comm]
    | false =>
      rw [expand_false hs]
      simp [MS, newPL, hs, first0, mid0, bot0, List.map_flatMap, Nat.add_right_comm]

/-! ### Local conditions after the insertion -/

theorem sh_true (n T F L : ℕ) : sh n T F L true = if T < L then L + F else L := rfl

theorem sh_false (n T F L : ℕ) : sh n T F L false = if T < L + n then L + F else L := rfl

theorem edge_plain (n T F L : ℕ) (b : Bool) :
    bv (sh n T F L b) b = bv L b + F * hiB T L b ∧
    tv (sh n T F L b) b = tv L b + F * hiT n T L b ∧
    hiB (T + F) (sh n T F L b) b = hiB T L b ∧
    hiT n (T + F) (sh n T F L b) b = hiT n T L b := by
  cases b
  · by_cases h : T < L + n
    · rw [sh_false, if_pos h, show hiB T L false = 0 from rfl,
        show hiT n T L false = 1 by simp only [hiT]; omega]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bv, tv, hiB, hiT] <;> omega
    · rw [sh_false, if_neg h, show hiB T L false = 0 from rfl,
        show hiT n T L false = 0 by simp only [hiT]; omega]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bv, tv, hiB, hiT] <;> omega
  · by_cases h : T < L
    · rw [sh_true, if_pos h, show hiT n T L true = 0 from rfl,
        show hiB T L true = 1 by simp only [hiB]; omega]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bv, tv, hiB, hiT] <;> omega
    · rw [sh_true, if_neg h, show hiT n T L true = 0 from rfl,
        show hiB T L true = 0 by simp only [hiB]; omega]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bv, tv, hiB, hiT] <;> omega

theorem edge_site (n T F L : ℕ) (b : Bool) (s : ℕ) (hs : s = 0 ∨ (s = 1 ∧ b = true ∧ L ≤ T)) :
    bv (sh n T F L b + F * s) b = bv L b + F * hiB T L b + F * s ∧
    tv (sh n T F L b + F * s) b = tv L b + F * hiT n T L b ∧
    hiB (T + F) (sh n T F L b + F * s) b = hiB T L b ∧
    hiT n (T + F) (sh n T F L b + F * s) b = hiT n T L b := by
  rcases hs with rfl | ⟨rfl, rfl, hL⟩
  · simpa only [Nat.mul_zero, Nat.add_zero] using edge_plain n T F L b
  · rw [sh_true, if_neg (show ¬ T < L by omega), show hiT n T L true = 0 from rfl,
      show hiB T L true = 0 by simp only [hiB]; omega]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [bv, tv, hiB, hiT] <;> omega

theorem ia_cases {n T : ℕ} {a : Col} (ha : SiteOK n T a) {x : ℕ} (hx : x < n) :
    ia a = 0 ∨ (ia a = 1 ∧ a.hB x = true ∧ a.hL x ≤ T) := by
  unfold ia
  cases hs : a.site with
  | none => exact Or.inl rfl
  | some r => cases r with
    | false => exact Or.inl rfl
    | true =>
      obtain ⟨h1, -, h2, -⟩ := ha (by simp [hs]) x hx
      exact Or.inr ⟨rfl, h1, h2⟩

theorem ib_cases {n T : ℕ} {a : Col} (ha : SiteOK n T a) {x : ℕ} (hx : x < n) :
    ib a = 0 ∨ (ib a = 1 ∧ a.hB x = true ∧ a.hL x ≤ T) := by
  unfold ib
  cases hs : a.site with
  | none => exact Or.inl rfl
  | some r => cases r with
    | true => exact Or.inl rfl
    | false =>
      obtain ⟨h1, -, h2, -⟩ := ha (by simp [hs]) x hx
      exact Or.inr ⟨rfl, h1, h2⟩

/-- How the incoming horizontal edges change: `z` is the last new column of `a`. -/
abbrev InLift (n T F : ℕ) (a z : Col) : Prop :=
  (∀ x < n, z.hB x = a.hB x ∧ z.hL x = sh n T F (a.hL x) (a.hB x) + F * ia a) ∧ ia z = ia a

/-- How an old vertex column changes: `b'` is the first new column of `b`. -/
abbrev OutLift (n T F : ℕ) (b b' : Col) : Prop :=
  (∀ x < n, b'.hB x = b.hB x ∧ b'.hL x = sh n T F (b.hL x) (b.hB x) + F * ib b ∧
    b'.vB x = b.vB x ∧ b'.vL x = sh n T F (b.vL x) (b.vB x)) ∧ ib b' = ib b

/-- Old vertices: (S0) and (S4) survive the shift, by (S4). -/
theorem old_vtx {n T F : ℕ} {a b z b' : Col} {x : ℕ} (hn : 0 < n) (hx : x < n)
    (ha : SiteOK n T a) (hb : SiteOK n T b) (hzl : InLift n T F a z) (hbl : OutLift n T F b b')
    (h : Vtx n T a b x) : Vtx n (T + F) z b' x := by
  have hy : pr n x < n := Nat.mod_lt _ hn
  obtain ⟨hzf, hzi⟩ := hzl
  obtain ⟨hbf, hbi⟩ := hbl
  obtain ⟨hzB, hzL⟩ := hzf x hx
  obtain ⟨hB1, hL1, hV1, hVL1⟩ := hbf x hx
  obtain ⟨-, -, hV2, hVL2⟩ := hbf (pr n x) hy
  obtain ⟨e1a, e1b, e1c, e1d⟩ := edge_site n T F (a.hL x) (a.hB x) (ia a) (ia_cases ha hx)
  obtain ⟨e2a, e2b, e2c, e2d⟩ := edge_site n T F (b.hL x) (b.hB x) (ib b) (ib_cases hb hx)
  obtain ⟨e3a, e3b, e3c, e3d⟩ := edge_plain n T F (b.vL x) (b.vB x)
  obtain ⟨e4a, e4b, e4c, e4d⟩ := edge_plain n T F (b.vL (pr n x)) (b.vB (pr n x))
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hm := congrArg (F * ·) h3
  simp only [Nat.mul_add] at hm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hzB, hB1, hV1, hV2]
    exact h1
  · rw [hzB, hzL, hB1, hL1, hV1, hVL1, hV2, hVL2]
    omega
  · rw [hzB, hzL, hB1, hL1, hV1, hVL1, hV2, hVL2, hzi, hbi]
    omega

theorem vtx_r1a {n T : ℕ} {c : Col} (hn : 0 < n) (hc : SiteOK n T c) (hs : c.site ≠ none)
    {x : ℕ} (hx : x < n) : Vtx n (T + 4 * n) (shiftCol n T c) (mid1 c) x := by
  obtain ⟨hB, hA1, hA2, hw1, hw2, hp1, hp2, heq⟩ := hc hs x hx
  obtain ⟨-, -, -, -, -, hq1, hq2, -⟩ := hc hs (pr n x) (Nat.mod_lt _ hn)
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [shiftCol, mid1, hB, sh_low hA2, bc, bv, tv, hiB, hiT, ia, ib] <;>
    omega

theorem vtx_r1b {n T : ℕ} {c : Col} (hn : 0 < n) (hc : SiteOK n T c) (hs : c.site ≠ none)
    {x : ℕ} (hx : x < n) : Vtx n (T + 4 * n) (mid1 c) (top1 n c) x := by
  obtain ⟨hB, hA1, hA2, hw1, hw2, hp1, hp2, heq⟩ := hc hs x hx
  obtain ⟨-, -, -, -, -, hq1, hq2, -⟩ := hc hs (pr n x) (Nat.mod_lt _ hn)
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [mid1, top1, bc, bv, tv, hiB, hiT, ia, ib] <;>
    omega

theorem vtx_r0a {n T : ℕ} {c : Col} (hn : 0 < n) (hc : SiteOK n T c) (hs : c.site ≠ none)
    {x : ℕ} (hx : x < n) : Vtx n (T + 4 * n) (first0 n T c) (mid0 n c) x := by
  obtain ⟨hB, hA1, hA2, hw1, hw2, hp1, hp2, heq⟩ := hc hs x hx
  obtain ⟨-, -, -, -, -, hq1, hq2, -⟩ := hc hs (pr n x) (Nat.mod_lt _ hn)
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [first0, mid0, bc, bv, tv, hiB, hiT, ia, ib] <;>
    omega

theorem vtx_r0b {n T : ℕ} {c : Col} (hn : 0 < n) (hc : SiteOK n T c) (hs : c.site ≠ none)
    {x : ℕ} (hx : x < n) : Vtx n (T + 4 * n) (mid0 n c) (bot0 c) x := by
  obtain ⟨hB, hA1, hA2, hw1, hw2, hp1, hp2, heq⟩ := hc hs x hx
  obtain ⟨-, -, -, -, -, hq1, hq2, -⟩ := hc hs (pr n x) (Nat.mod_lt _ hn)
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [mid0, bot0, bc, bv, tv, hiB, hiT, ia, ib] <;>
    omega

theorem siteOK_top1 {n T : ℕ} {c : Col} (hc : SiteOK n T c) (hs : c.site ≠ none) :
    SiteOK n (T + 4 * n) (top1 n c) := by
  intro _ x hx
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := hc hs x hx
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [top1] <;> omega

theorem siteOK_first0 {n T : ℕ} {c : Col} (hc : SiteOK n T c) (hs : c.site ≠ none) :
    SiteOK n (T + 4 * n) (first0 n T c) := by
  intro _ x hx
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := hc hs x hx
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [first0] <;> omega

theorem inLift_last {n T : ℕ} {a : Col} (ha : SiteOK n T a) :
    ∀ z ∈ (expand n T a).getLast?, InLift n T (4 * n) a z ∧ SiteOK n (T + 4 * n) z := by
  intro z hz
  cases hs : a.site with
  | none =>
    rw [expand_none hs] at hz
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hz
    subst hz
    have h0 : ia a = 0 := by simp [ia, hs]
    refine ⟨⟨fun x _ => ⟨rfl, ?_⟩, (show ia (shiftCol n T a) = 0 from rfl).trans h0.symm⟩,
      siteOK_of_none rfl⟩
    simp only [shiftCol, h0, Nat.mul_zero, Nat.add_zero]
  | some r =>
    cases r with
    | true =>
      rw [expand_true hs] at hz
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hz
      subst hz
      have h1 : ia a = 1 := by simp [ia, hs]
      refine ⟨⟨fun x hx => ?_, (show ia (top1 n a) = 1 from rfl).trans h1.symm⟩,
        siteOK_top1 ha (by simp [hs])⟩
      obtain ⟨hB, -, hA, -⟩ := ha (by simp [hs]) x hx
      refine ⟨hB.symm, ?_⟩
      simp only [top1, h1, hB, sh_low hA, Nat.mul_one]
    | false =>
      rw [expand_false hs] at hz
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hz
      subst hz
      have h0 : ia a = 0 := by simp [ia, hs]
      refine ⟨⟨fun x hx => ?_, (show ia (bot0 a) = 0 from rfl).trans h0.symm⟩,
        siteOK_of_none rfl⟩
      obtain ⟨hB, -, hA, -⟩ := ha (by simp [hs]) x hx
      refine ⟨hB.symm, ?_⟩
      simp only [bot0, h0, hB, sh_low hA, Nat.mul_zero, Nat.add_zero]

theorem outLift_shift {n T : ℕ} {b : Col} (hib : ib b = 0) :
    OutLift n T (4 * n) b (shiftCol n T b) := by
  refine ⟨fun x _ => ⟨rfl, ?_, rfl, rfl⟩, (show ib (shiftCol n T b) = 0 from rfl).trans hib.symm⟩
  simp only [shiftCol, hib, Nat.mul_zero, Nat.add_zero]

theorem outLift_first0 {n T : ℕ} {b : Col} (hb : SiteOK n T b) (hs : b.site = some false) :
    OutLift n T (4 * n) b (first0 n T b) := by
  have h1 : ib b = 1 := by simp [ib, hs]
  refine ⟨fun x hx => ?_, (show ib (first0 n T b) = 1 from rfl).trans h1.symm⟩
  obtain ⟨hB, -, hA, -⟩ := hb (by simp [hs]) x hx
  refine ⟨hB.symm, ?_, rfl, rfl⟩
  simp only [first0, h1, hB, sh_low hA, Nat.mul_one]

theorem chain_step {n T : ℕ} (hn : 0 < n) (a b : Col) (hab : Q n T a b) :
    ∀ z ∈ (expand n T a).getLast?, ChainFrom (Q n (T + 4 * n)) z (expand n T b) := by
  intro z hz
  obtain ⟨ha, hb, hv⟩ := hab
  obtain ⟨hzl, hzs⟩ := inLift_last ha z hz
  cases hs : b.site with
  | none =>
    rw [expand_none hs, chainFrom_cons]
    refine ⟨⟨hzs, siteOK_of_none rfl, fun x hx =>
      old_vtx hn hx ha hb hzl (outLift_shift (by simp [ib, hs])) (hv x hx)⟩, trivial⟩
  | some r =>
    have hne : b.site ≠ none := by simp [hs]
    cases r with
    | true =>
      rw [expand_true hs, chainFrom_cons, chainFrom_cons, chainFrom_cons]
      exact ⟨⟨hzs, siteOK_of_none rfl, fun x hx =>
          old_vtx hn hx ha hb hzl (outLift_shift (by simp [ib, hs])) (hv x hx)⟩,
        ⟨siteOK_of_none rfl, siteOK_of_none rfl, fun x hx => vtx_r1a hn hb hne hx⟩,
        ⟨siteOK_of_none rfl, siteOK_top1 hb hne, fun x hx => vtx_r1b hn hb hne hx⟩, trivial⟩
    | false =>
      rw [expand_false hs, chainFrom_cons, chainFrom_cons, chainFrom_cons]
      exact ⟨⟨hzs, siteOK_first0 hb hne, fun x hx =>
          old_vtx hn hx ha hb hzl (outLift_first0 hb hs) (hv x hx)⟩,
        ⟨siteOK_first0 hb hne, siteOK_of_none rfl, fun x hx => vtx_r0a hn hb hne hx⟩,
        ⟨siteOK_of_none rfl, siteOK_of_none rfl, fun x hx => vtx_r0b hn hb hne hx⟩, trivial⟩

/-- **Insertion Lemma.** If a list of `m` columns satisfies (S0)–(S4) for `C_n □ C_m` with
threshold `T`, then the inserted list of `m + 4` columns satisfies (S0)–(S4) for
`C_n □ C_{m+4}` with threshold `T + 4n`. -/
theorem insertion_lemma {n T : ℕ} {l : List Col} (h : Good n T l) :
    Good n (T + 4 * n) (l.flatMap (expand n T)) ∧
      (l.flatMap (expand n T)).length = l.length + 4 := by
  obtain ⟨hn, hT1, hT2, hbots, htops, hnew, hnewp, hsites, a, hlast, hchain⟩ := h
  have hsite := siteOK_of_chain hchain
  have hlen : (l.flatMap (expand n T)).length = l.length + 4 := by
    rw [length_flatMap_expand, hsites]
  have hN : n * (l.length + 4) = n * l.length + 4 * n := by ring
  refine ⟨⟨hn, by omega, by rw [hlen, hN]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, hlen⟩
  · rw [hlen, hN, MS_flatMap, sum_congr_mem (fun c hc => bots_expand c (hsite c hc)),
      sum_map_add', ← map_sum', ← MS_eq, ← MS_eq, hbots, hnew, show T + 1 = 1 + T by omega]
    refine shift_I _ T (4 * n) (n * l.length) hT2 (fun L hL => ?_) (fun L hL => ?_)
    · exact sh_low (by omega)
    · simp only [sh]
      rw [if_pos (by omega)]
  · rw [hlen, hN, MS_flatMap, sum_congr_mem (fun c hc => tops_expand c (hsite c hc)),
      sum_map_add', ← map_sum', ← MS_eq, ← MS_eq, htops, hnewp,
      show T + 1 - n = 1 + (T - n) by omega]
    refine shift_I _ (T - n) (4 * n) (n * l.length) (by omega) (fun L hL => ?_) (fun L hL => ?_)
    · simp only [sh]
      rw [if_neg (by omega)]
    · simp only [sh]
      rw [if_pos (by omega)]
  · rw [MS_flatMap, sum_congr_mem (fun c _ => news_expand (n := n) (T := T) c), ← map_sum', ← MS_eq, hnew,
      map_I_shift _ (T + 1) (4 * n) (4 * n) (fun L _ _ => rfl),
      show T + 4 * n + 1 = T + 1 + 4 * n by omega]
  · rw [MS_flatMap, sum_congr_mem (fun c _ => newps_expand (n := n) (T := T) c), ← map_sum', ← MS_eq,
      hnewp, map_I_shift _ (T + 1 - n) (4 * n) (4 * n) (fun L _ _ => rfl),
      show T + 4 * n + 1 - n = T + 1 - n + 4 * n by omega]
  · rw [countP_flatMap_expand, hsites]
  · obtain ⟨z, hz⟩ : ∃ z, (expand n T a).getLast? = some z :=
      Option.ne_none_iff_exists'.1 (by
        rw [Ne, List.getLast?_eq_none_iff]
        exact expand_ne_nil n T a)
    exact ⟨z, by rw [lastOpt_flatMap (expand_ne_nil n T) hlast, hz],
      chainFrom_flatMap (expand_ne_nil n T) (chain_step hn) hchain z hz⟩

theorem good_iter {n T : ℕ} {l : List Col} (h : Good n T l) :
    ∀ k : ℕ, ∃ T' l', Good n T' l' ∧ l'.length = l.length + 4 * k
  | 0 => ⟨T, l, h, by simp⟩
  | k + 1 => by
    obtain ⟨T', l', h', hl'⟩ := good_iter h k
    obtain ⟨h'', hl''⟩ := insertion_lemma h'
    exact ⟨_, _, h'', by rw [hl'', hl']; ring⟩

/-- Iterated insertion: (S0)–(S4) on `m₀` columns give a supermagic labeling of `C_n □ C_m` for
every `m = m₀ + 4k`. -/
theorem insertion_family {n T : ℕ} {l : List Col} (hn : 3 ≤ n) (h : Good n T l)
    (h3 : 3 ≤ l.length) (k m : ℕ) [NeZero n] [NeZero m] (hm : m = l.length + 4 * k) :
    HasSupermagicLabeling (torusGraph n m) := by
  obtain ⟨T', l', hg, hl⟩ := good_iter h k
  exact twoType_supermagic hn (by omega) l' (by omega) hg.twoType

/-! ## Kernel checkers for the base labelings -/

/-- Boolean form of `ChainFrom`. -/
def chainB {α : Type*} (r : α → α → Bool) : α → List α → Bool
  | _, [] => true
  | a, b :: l => r a b && chainB r b l

theorem chainB_sound {α : Type*} {r : α → α → Bool} {R : α → α → Prop}
    (hr : ∀ a b, r a b = true → R a b) : ∀ {a : α} {l : List α}, chainB r a l = true →
      ChainFrom R a l
  | _, [], _ => trivial
  | a, b :: l, h => by
    simp only [chainB, Bool.and_eq_true] at h
    exact chainFrom_cons.2 ⟨hr a b h.1, chainB_sound hr h.2⟩

/-- `chainB` started at the last element. -/
def lastChainB {α : Type*} (r : α → α → Bool) (l : List α) : Bool :=
  match l.getLast? with
  | none => false
  | some a => chainB r a l

theorem lastChainB_sound {α : Type*} {r : α → α → Bool} {R : α → α → Prop}
    (hr : ∀ a b, r a b = true → R a b) {l : List α} (h : lastChainB r l = true) :
    ∃ a, l.getLast? = some a ∧ ChainFrom R a l := by
  unfold lastChainB at h
  cases hl : l.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some a => rw [hl] at h; exact ⟨a, rfl, chainB_sound hr h⟩

/-- Boolean form of `SiteOK`. -/
def siteB (n T : ℕ) (c : Col) : Bool :=
  match c.site with
  | none => true
  | some _ => (List.range n).all fun x => decide (SiteX n T c x)

theorem siteB_sound {n T : ℕ} {c : Col} (h : siteB n T c = true) : SiteOK n T c := by
  intro hne x hx
  cases hs : c.site with
  | none => exact absurd hs hne
  | some r =>
    simp only [siteB, hs, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h x hx

/-- Boolean form of `Q`. -/
def qB (n T : ℕ) (a b : Col) : Bool :=
  siteB n T a && (siteB n T b && (List.range n).all fun x => decide (Vtx n T a b x))

theorem qB_sound {n T : ℕ} (a b : Col) (h : qB n T a b = true) : Q n T a b := by
  simp only [qB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨siteB_sound h.1, siteB_sound h.2.1, h.2.2⟩

/-- Boolean form of `Q0`. -/
def q0B (n : ℕ) (a b : Col) : Bool := (List.range n).all fun x => decide (Vtx0 n a b x)

theorem q0B_sound {n : ℕ} (a b : Col) (h : q0B n a b = true) : Q0 n a b := by
  simp only [q0B, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h

/-- Checker for `Good`. -/
def checkGood (n T : ℕ) (l : List Col) : Bool :=
  decide (0 < n) && (decide (n ≤ T) && (decide (T ≤ n * l.length) &&
  ((l.flatMap (botsL n)).isPerm (List.range' 1 (n * l.length)) &&
  ((l.flatMap (topsL n)).isPerm (List.range' 1 (n * l.length)) &&
  ((l.flatMap (newL n)).isPerm (List.range' (T + 1) (4 * n)) &&
  ((l.flatMap (newPL n)).isPerm (List.range' (T + 1 - n) (4 * n)) &&
  (l.countP (fun c => c.site.isSome) == 2 && lastChainB (qB n T) l)))))))

theorem checkGood_sound {n T : ℕ} {l : List Col} (h : checkGood n T l = true) : Good n T l := by
  simp only [checkGood, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff, beq_iff_eq] at h
  obtain ⟨h0, h1, h2, hb, ht, hnw, hp, hs, hc⟩ := h
  exact ⟨h0, h1, h2, Multiset.coe_eq_coe.2 hb, Multiset.coe_eq_coe.2 ht,
    Multiset.coe_eq_coe.2 hnw, Multiset.coe_eq_coe.2 hp, hs, lastChainB_sound qB_sound hc⟩

/-- Checker for `TwoType`. -/
def checkTwoType (n : ℕ) (l : List Col) : Bool :=
  decide (0 < n) && ((l.flatMap (botsL n)).isPerm (List.range' 1 (n * l.length)) &&
  ((l.flatMap (topsL n)).isPerm (List.range' 1 (n * l.length)) && lastChainB (q0B n) l))

theorem checkTwoType_sound {n : ℕ} {l : List Col} (h : checkTwoType n l = true) :
    TwoType n l := by
  simp only [checkTwoType, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at h
  obtain ⟨h0, hb, ht, hc⟩ := h
  exact ⟨h0, Multiset.coe_eq_coe.2 hb, Multiset.coe_eq_coe.2 ht, lastChainB_sound q0B_sound hc⟩

/-! ## The default-type parity obstruction -/

/-- Condition (S0) with the default types: every horizontal edge `(x, y)(x, y + 1)` is bottom with
value `Lh (x, y)`, every vertical edge `(x, y)(x + 1, y)` is top with value `Lv (x, y)`, each of
`Lh`, `Lv` is a bijection onto `[1, nm]`, and the bottom and top sums agree at every vertex. -/
def DefaultTwoType (n m : ℕ) [NeZero n] [NeZero m] (Lh Lv : ZMod n × ZMod m → ℕ) : Prop :=
  Function.Injective Lh ∧ (∀ v, 1 ≤ Lh v ∧ Lh v ≤ n * m) ∧
  Function.Injective Lv ∧ (∀ v, 1 ≤ Lv v ∧ Lv v ≤ n * m) ∧
  ∀ v : ZMod n × ZMod m, Lh v + Lh (v.1, v.2 - 1) = Lv v + Lv (v.1 - 1, v.2)

theorem sum_Icc_mul_two (N : ℕ) : (∑ k ∈ Finset.Icc 1 N, k) * 2 = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Nat.add_mul, ih]; ring

/-- **Default-type obstruction.** For odd `n` and `m ≡ 2 (mod 4)`, condition (S0) has no solution
with all horizontal edges bottom and all vertical edges top. -/
theorem default_type_obstruction (n m : ℕ) [NeZero n] [NeZero m] (hn : n % 2 = 1)
    (hm : m % 4 = 2) (Lh Lv : ZMod n × ZMod m → ℕ) : ¬ DefaultTwoType n m Lh Lv := by
  rintro ⟨hLi, hLr, -, -, hbal⟩
  have himg : Finset.univ.image Lh = Finset.Icc 1 (n * m) := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_Icc.2 (hLr v)
    · rw [Finset.card_image_of_injective _ hLi, Nat.card_Icc, Finset.card_univ, Fintype.card_prod,
        ZMod.card, ZMod.card]
      omega
  have hsum : ∑ v, Lh v = ∑ k ∈ Finset.Icc 1 (n * m), k := by
    rw [← himg, Finset.sum_image (fun x _ y _ h => hLi h)]
  have hpar : ∀ y : ZMod m,
      (∑ x : ZMod n, Lh (x, y)) % 2 = (∑ x : ZMod n, Lh (x, y - 1)) % 2 := by
    intro y
    have h1 : ∑ x : ZMod n, (Lh (x, y) + Lh (x, y - 1)) =
        ∑ x : ZMod n, (Lv (x, y) + Lv (x - 1, y)) :=
      Finset.sum_congr rfl (fun x _ => hbal (x, y))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have h2 : ∑ x : ZMod n, Lv (x - 1, y) = ∑ x : ZMod n, Lv (x, y) :=
      Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun x => rfl)
    omega
  have hall : ∀ k : ℕ,
      (∑ x : ZMod n, Lh (x, (k : ZMod m))) % 2 = (∑ x : ZMod n, Lh (x, 0)) % 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hpar, show ((k + 1 : ℕ) : ZMod m) - 1 = (k : ZMod m) by push_cast; ring, ih]
  have hconst : ∀ y : ZMod m,
      (∑ x : ZMod n, Lh (x, y)) % 2 = (∑ x : ZMod n, Lh (x, 0)) % 2 := by
    intro y
    rw [← ZMod.natCast_zmod_val y]
    exact hall y.val
  have heven : (∑ v, Lh v) % 2 = 0 := by
    rw [Fintype.sum_prod_type_right, Finset.sum_nat_mod,
      Finset.sum_congr rfl (fun y _ => hconst y),
      Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, Nat.mul_mod,
      show m % 2 = 0 by omega, Nat.zero_mul, Nat.zero_mod]
  have hN : (n * m) % 4 = 2 := by
    have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rw [Nat.mul_mod, hm]
    rcases h4 with h | h <;> simp [h]
  have e1 : (n * m + 1) % 4 = 3 := by omega
  have hP : (n * m * (n * m + 1)) % 4 = 2 :=
    calc (n * m * (n * m + 1)) % 4 = ((n * m) % 4 * ((n * m + 1) % 4)) % 4 := Nat.mul_mod _ _ _
      _ = 2 := by norm_num [hN, e1]
  have hG := sum_Icc_mul_two (n * m)
  rw [← hsum] at hG
  omega

/-! ## Base labelings -/

/-- Base structure for `C_3 □ C_4` (threshold `T = 9`). -/
def base3x4 : List Col :=
  [mkC [3, 2, 8] [9, 3, 6] (some true) [19, 21, 13] [12, 11, 10] [] [],
   mkC [9, 7, 11] [1, 8, 11] none [] [] [] [],
   mkC [5, 4, 6] [4, 7, 10] (some false) [10, 12, 11] [7, 9, 8] [] [],
   mkC [12, 10, 1] [12, 2, 5] none [] [] [] []]

theorem base3x4_good : checkGood 3 9 base3x4 = true := by decide +kernel

/-- Base structure for `C_3 □ C_5` (threshold `T = 12`). -/
def base3x5 : List Col :=
  [mkC [7, 1, 4] [10, 1, 11] (some false) [14, 22, 20] [10, 13, 11] [] [],
   mkC [9, 12, 11] [7, 6, 9] (some true) [18, 17, 15] [15, 14, 12] [] [],
   mkC [6, 5, 15] [3, 14, 12] none [] [] [] [],
   mkC [3, 13, 2] [5, 13, 4] none [] [] [] [],
   mkC [14, 10, 8] [15, 8, 2] none [] [] [] []]

theorem base3x5_good : checkGood 3 12 base3x5 = true := by decide +kernel

/-- Base structure for `C_3 □ C_6` (threshold `T = 12`). -/
def base3x6 : List Col :=
  [mkC [5, 4, 9] [11, 4, 12] (some false) [20, 22, 18] [12, 14, 13] [] [],
   mkC [1, 3, 2] [1, 6, 5] (some true) [24, 23, 19] [15, 11, 10] [] [],
   mkC [3, 13, 10] [12, 2, 10] none [] [] [false, false, true] [true, false, false],
   mkC [6, 8, 14] [13, 8, 16] none [] [] [] [true, false, false],
   mkC [15, 16, 17] [7, 17, 14] none [] [] [] [],
   mkC [18, 11, 7] [18, 9, 15] none [] [] [] []]

theorem base3x6_good : checkGood 3 12 base3x6 = true := by decide +kernel

/-- Base structure for `C_3 □ C_7` (threshold `T = 14`). -/
def base3x7 : List Col :=
  [mkC [7, 14, 12] [7, 17, 13] (some false) [22, 18, 15] [17, 15, 12] [] [],
   mkC [11, 5, 9] [8, 11, 10] (some true) [16, 25, 20] [14, 16, 13] [] [],
   mkC [6, 8, 19] [1, 12, 16] none [] [] [] [],
   mkC [1, 17, 3] [5, 20, 2] none [] [] [] [],
   mkC [20, 16, 21] [15, 18, 6] none [] [] [] [],
   mkC [15, 2, 4] [14, 4, 21] none [] [] [] [],
   mkC [13, 10, 18] [9, 3, 19] none [] [] [] []]

theorem base3x7_good : checkGood 3 14 base3x7 = true := by decide +kernel

/-- Base structure for `C_4 □ C_4` (threshold `T = 16`). -/
def base4x4 : List Col :=
  [mkC [7, 3, 10, 1] [15, 2, 13, 4] (some false) [28, 27, 18, 32] [17, 13, 15, 18] [] [],
   mkC [6, 15, 9, 13] [8, 10, 9, 5] (some true) [30, 20, 24, 21] [16, 19, 14, 20] [] [],
   mkC [11, 4, 8, 2] [3, 16, 1, 14] none [] [] [] [],
   mkC [12, 14, 5, 16] [11, 7, 6, 12] none [] [] [] []]

theorem base4x4_good : checkGood 4 16 base4x4 = true := by decide +kernel

/-- Base structure for `C_4 □ C_5` (threshold `T = 20`). -/
def base4x5 : List Col :=
  [mkC [20, 18, 17, 19] [20, 1, 17, 6] (some false) [26, 22, 24, 28] [22, 18, 23, 24] [] [],
   mkC [5, 9, 11, 7] [11, 16, 12, 14] (some true) [32, 30, 29, 31] [20, 19, 21, 17] [] [],
   mkC [15, 13, 12, 14] [18, 4, 19, 2] none [] [] [] [],
   mkC [2, 10, 16, 8] [10, 13, 15, 7] none [] [] [] [],
   mkC [6, 3, 1, 4] [5, 8, 9, 3] none [] [] [] []]

theorem base4x5_good : checkGood 4 20 base4x5 = true := by decide +kernel

/-- Base structure for `C_4 □ C_6` (threshold `T = 14`). -/
def base4x6 : List Col :=
  [mkC [5, 4, 6, 2] [1, 15, 12, 13] (some false) [24, 27, 28, 30] [15, 16, 18, 14] [] [],
   mkC [7, 10, 1, 3] [10, 4, 3, 2] (some true) [16, 15, 29, 25] [12, 13, 17, 11] [] [],
   mkC [14, 20, 24, 13] [16, 14, 11, 5] none [] [] [] [],
   mkC [18, 22, 15, 16] [24, 18, 21, 8] none [] [] [] [],
   mkC [19, 17, 11, 8] [20, 19, 7, 17] none [] [] [] [],
   mkC [9, 12, 21, 23] [6, 23, 9, 22] none [] [] [] []]

theorem base4x6_good : checkGood 4 14 base4x6 = true := by decide +kernel

/-- Base structure for `C_4 □ C_7` (threshold `T = 14`). -/
def base4x7 : List Col :=
  [mkC [4, 2, 9, 11] [12, 13, 14, 17] (some false) [24, 23, 15, 16] [12, 13, 11, 16] [] [],
   mkC [14, 13, 5, 6] [10, 5, 9, 8] (some true) [17, 19, 28, 26] [14, 18, 15, 17] [] [],
   mkC [8, 1, 21, 28] [3, 11, 15, 19] none [] [] [] [],
   mkC [17, 27, 26, 16] [1, 27, 20, 24] none [] [] [] [],
   mkC [12, 3, 15, 24] [7, 23, 18, 22] none [] [] [] [],
   mkC [19, 7, 10, 22] [6, 4, 21, 25] none [] [] [] [],
   mkC [25, 23, 18, 20] [28, 2, 26, 16] none [] [] [] []]

theorem base4x7_good : checkGood 4 14 base4x7 = true := by decide +kernel

/-- Base structure for `C_5 □ C_4` (threshold `T = 11`). -/
def base5x4 : List Col :=
  [mkC [1, 2, 9, 10, 3] [16, 1, 20, 3, 4] (some true) [15, 13, 12, 14, 17] [7, 8, 13, 11, 9] [] [],
   mkC [14, 17, 20, 18, 16] [7, 12, 17, 11, 8] none [] [] [] [],
   mkC [5, 6, 8, 11, 7] [10, 13, 15, 14, 9] (some false) [20, 16, 18, 19, 24] [10, 12, 14, 16, 15] [] [],
   mkC [19, 15, 12, 13, 4] [19, 2, 18, 6, 5] none [] [] [] []]

theorem base5x4_good : checkGood 5 11 base5x4 = true := by decide +kernel

/-- Base structure for `C_5 □ C_5` (threshold `T = 14`). -/
def base5x5 : List Col :=
  [mkC [9, 1, 5, 4, 2] [11, 14, 12, 10, 4] (some false) [18, 34, 32, 31, 26] [16, 19, 18, 17, 11] [] [],
   mkC [3, 13, 8, 10, 7] [9, 5, 8, 6, 3] (some true) [20, 15, 19, 16, 17] [13, 15, 12, 14, 10] [] [],
   mkC [14, 23, 25, 20, 11] [16, 20, 13, 17, 1] none [] [] [] [],
   mkC [17, 19, 16, 22, 15] [24, 18, 23, 19, 7] none [] [] [] [],
   mkC [6, 24, 21, 18, 12] [21, 22, 15, 25, 2] none [] [] [] []]

theorem base5x5_good : checkGood 5 14 base5x5 = true := by decide +kernel

/-- Base structure for `C_5 □ C_6` (threshold `T = 16`). -/
def base5x6 : List Col :=
  [mkC [12, 2, 3, 4, 7] [20, 12, 5, 14, 19] (some false) [17, 29, 34, 28, 20] [14, 17, 20, 12, 15] [] [],
   mkC [1, 10, 16, 6, 5] [2, 10, 9, 1, 11] (some true) [31, 19, 18, 33, 35] [13, 16, 18, 21, 19] [] [],
   mkC [13, 18, 8, 13, 28] [29, 21, 3, 16, 17] none [] [] [false, false, true, true, true] [true, false, false, false, false],
   mkC [18, 25, 22, 20, 21] [17, 24, 6, 27, 22] none [] [] [] [true, false, false, false, false],
   mkC [9, 24, 19, 23, 11] [23, 26, 15, 28, 4] none [] [] [] [],
   mkC [27, 30, 14, 15, 26] [29, 25, 8, 30, 7] none [] [] [] []]

theorem base5x6_good : checkGood 5 16 base5x6 = true := by decide +kernel

/-- Base structure for `C_5 □ C_7` (threshold `T = 18`). -/
def base5x7 : List Col :=
  [mkC [10, 12, 7, 15, 6] [24, 16, 22, 4, 15] (some false) [28, 19, 22, 20, 37] [16, 15, 14, 21, 22] [] [],
   mkC [9, 5, 14, 4, 16] [6, 11, 10, 9, 13] (some true) [33, 38, 23, 31, 21] [23, 20, 17, 18, 19] [] [],
   mkC [17, 34, 19, 33, 3] [25, 14, 19, 18, 1] none [] [] [] [],
   mkC [25, 2, 18, 32, 35] [34, 2, 35, 30, 8] none [] [] [] [],
   mkC [20, 27, 1, 8, 26] [17, 12, 7, 33, 28] none [] [] [] [],
   mkC [23, 22, 30, 24, 21] [23, 26, 5, 27, 20] none [] [] [] [],
   mkC [29, 28, 31, 11, 13] [21, 29, 32, 3, 31] none [] [] [] []]

theorem base5x7_good : checkGood 5 18 base5x7 = true := by decide +kernel

/-- Base structure for `C_7 □ C_4` (threshold `T = 27`). -/
def base7x4 : List Col :=
  [mkC [5, 23, 21, 12, 1, 24, 6] [16, 14, 15, 7, 8, 20, 2] (some true) [55, 42, 32, 31, 48, 28, 44] [34, 31, 22, 21, 28, 24, 26] [] [],
   mkC [17, 2, 28, 19, 27, 3, 20] [1, 24, 25, 6, 22, 5, 21] none [] [] [] [],
   mkC [15, 25, 22, 18, 9, 26, 11] [4, 23, 27, 10, 26, 3, 28] (some false) [38, 30, 35, 41, 47, 36, 45] [30, 25, 32, 27, 29, 33, 23] [] [],
   mkC [13, 7, 8, 10, 14, 4, 16] [19, 13, 17, 11, 12, 18, 9] none [] [] [] []]

theorem base7x4_good : checkGood 7 27 base7x4 = true := by decide +kernel

/-- Two-type labeling of `C_3 □ C_3` (default types). -/
def base3x3 : List Col :=
  [mkC [5, 1, 7] [4, 1, 9] none [] [] [] [],
   mkC [2, 9, 6] [2, 8, 5] none [] [] [] [],
   mkC [8, 4, 3] [7, 6, 3] none [] [] [] []]

theorem base3x3_twoType : checkTwoType 3 base3x3 = true := by decide +kernel

/-! ## Main theorems -/

theorem family {n T : ℕ} {l : List Col} (hn : 3 ≤ n) (hb : checkGood n T l = true)
    (h3 : 3 ≤ l.length) (m : ℕ) [NeZero n] [NeZero m] (hm1 : l.length ≤ m)
    (hm2 : m % 4 = l.length % 4) : HasSupermagicLabeling (torusGraph n m) :=
  insertion_family hn (checkGood_sound hb) h3 ((m - l.length) / 4) m (by omega)

theorem ivanco_three (m : ℕ) [NeZero m] (hm : 3 ≤ m) : HasSupermagicLabeling (torusGraph 3 m) := by
  by_cases h3 : m = 3
  · subst h3
    exact twoType_supermagic le_rfl le_rfl base3x3 rfl (checkTwoType_sound base3x3_twoType)
  · have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    have l4 : base3x4.length = 4 := rfl
    have l5 : base3x5.length = 5 := rfl
    have l6 : base3x6.length = 6 := rfl
    have l7 : base3x7.length = 7 := rfl
    rcases this with h | h | h | h
    · exact family le_rfl base3x4_good (by omega) m (by omega) (by omega)
    · exact family le_rfl base3x5_good (by omega) m (by omega) (by omega)
    · exact family le_rfl base3x6_good (by omega) m (by omega) (by omega)
    · exact family le_rfl base3x7_good (by omega) m (by omega) (by omega)

theorem ivanco_four (m : ℕ) [NeZero m] (hm : 4 ≤ m) : HasSupermagicLabeling (torusGraph 4 m) := by
  have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have l4 : base4x4.length = 4 := rfl
  have l5 : base4x5.length = 5 := rfl
  have l6 : base4x6.length = 6 := rfl
  have l7 : base4x7.length = 7 := rfl
  rcases this with h | h | h | h
  · exact family (by norm_num) base4x4_good (by omega) m (by omega) (by omega)
  · exact family (by norm_num) base4x5_good (by omega) m (by omega) (by omega)
  · exact family (by norm_num) base4x6_good (by omega) m (by omega) (by omega)
  · exact family (by norm_num) base4x7_good (by omega) m (by omega) (by omega)

theorem ivanco_five (m : ℕ) [NeZero m] (hm : 5 ≤ m) : HasSupermagicLabeling (torusGraph 5 m) := by
  have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have l4 : base5x4.length = 4 := rfl
  have l5 : base5x5.length = 5 := rfl
  have l6 : base5x6.length = 6 := rfl
  have l7 : base5x7.length = 7 := rfl
  rcases this with h | h | h | h
  · exact family (by norm_num) base5x4_good (by omega) m (by omega) (by omega)
  · exact family (by norm_num) base5x5_good (by omega) m (by omega) (by omega)
  · exact family (by norm_num) base5x6_good (by omega) m (by omega) (by omega)
  · exact family (by norm_num) base5x7_good (by omega) m (by omega) (by omega)

/-- **Main theorem.** `C_n □ C_m` is supermagic for all `n, m ≥ 3` with `min n m ≤ 5`. (The
instance arguments `NeZero` only make `ZMod n × ZMod m` a `Fintype`; they follow from `3 ≤ n`
and `3 ≤ m`.) -/
theorem ivanco_min_le_five (n m : ℕ) [NeZero n] [NeZero m] (hn : 3 ≤ n) (hm : 3 ≤ m)
    (hmin : min n m ≤ 5) : HasSupermagicLabeling (torusGraph n m) := by
  have key : ∀ a b : ℕ, [NeZero b] → 3 ≤ a → a ≤ b → a ≤ 5 →
      ∀ _ : NeZero a, HasSupermagicLabeling (torusGraph a b) := by
    intro a b _ ha hab ha5 _
    interval_cases a
    · exact ivanco_three b (by omega)
    · exact ivanco_four b (by omega)
    · exact ivanco_five b (by omega)
  rcases le_total n m with h | h
  · exact key n m hn h (by omega) inferInstance
  · exact (hasSupermagicLabeling_torus_comm n m).2 (key m n hm h (by omega) inferInstance)

/-- `C_7 □ C_{4k}` is supermagic for every `k ≥ 1`. (The `NeZero (4 * k)` instance only makes
`ZMod (4 * k)` a `Fintype`; it follows from `1 ≤ k`.) -/
theorem ivanco_seven_four_mul (k : ℕ) (hk : 1 ≤ k) [NeZero (4 * k)] :
    HasSupermagicLabeling (torusGraph 7 (4 * k)) := by
  have l4 : base7x4.length = 4 := rfl
  exact family (by norm_num) base7x4_good (by omega) (4 * k) (by omega) (by omega)

end IvancoSupermagicTorus
