import Mathlib

/-!
# Toughness of directed tori and Ferland's Conjecture 4.2

K. K. Ferland, *Toughness of directed graphs*, J. Combin. Math. Combin. Comput. 125 (2025)
271–275, doi:10.61091/jcmcc125-19.

Definitions (paper, Section 1). For a finite digraph `D` and `S : Finset V`, `numComp D S` is the
number `ω(D - S)` of strong components of the subdigraph induced on the complement of `S`. A set
`S` is separating if `ω(D - S) > 1`. The toughness is `τ(D) = min |S| / ω(D - S)` over separating
sets, with value `⊤` (that is, `∞`) when no separating set exists. The toughness of a simple graph
is the toughness of its symmetric digraph, whose strong components are the connected components
of the graph. `dirTorus n m` is `C_n □ C_m` on `ZMod n × ZMod m`, with arcs `(i, j) → (i + 1, j)`
and `(i, j) → (i, j + 1)`.

Main results.

* `ferland_torus_toughness` (Theorem A; Ferland conjectures equality in Theorem 3.5): for
  `2 ≤ m ≤ n`, every separating `S` satisfies `m * ω(T - S) ≤ |S| * (n + m^2 - 2m)`
  (`torus_lower_bound`); the anti-diagonal set `antiDiag n m` has `m` elements and
  `ω = n + m^2 - 2m` (`numComp_antiDiag`); hence `τ(C_n □ C_m) = m / (n + m^2 - 2m)`
  (`torus_toughness`, `ferland_torus_conjecture_true`).
* `ferland_conj42_counterexample`, `ferland_conjecture_4_2_false` (Theorem B): for `n ≥ 4` and
  `(n + 1) / 2 ≤ m ≤ n - 2`, every graph with `n` vertices and `m` edges has toughness `0`, while
  the directed `n`-cycle with `2m - n` chords `i → i + 2` is a loopless strongly connected digraph
  with `2m` arcs and toughness at least `1 / (n - 1)`. So Conjecture 4.2 fails.

The lower bound uses two lemmas: `winding` (a strong component with two vertices meets every row
or every column, proved with a potential that increases by one along every arc inside a component
missing a row and a column) and `mem_IJ_of_card_scomp_eq_one` (a singleton component lies in a row
and a column that both meet `S`).
-/

namespace FerlandDirectedTorusToughness

open Finset Relation

/-! ## Strong components and toughness -/

section General

/-- An arc of `D - S`: an arc of `D` with both ends outside `S`. -/
abbrev Arc {V : Type*} (D : Digraph V) (S : Finset V) (x y : V) : Prop :=
  D.Adj x y ∧ x ∉ S ∧ y ∉ S

/-- Directed reachability in `D - S`. -/
abbrev Reach {V : Type*} (D : Digraph V) (S : Finset V) : V → V → Prop :=
  ReflTransGen (Arc D S)

/-- Mutual reachability in `D - S`. Its classes on the complement of `S` are the strong
components of `D - S`. -/
abbrev SC {V : Type*} (D : Digraph V) (S : Finset V) (x y : V) : Prop :=
  Reach D S x y ∧ Reach D S y x

open Classical in
/-- The strong component of `v` in `D - S`. -/
noncomputable def scomp {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V)
    (v : V) : Finset V :=
  Sᶜ.filter (SC D S v)

/-- `ω(D - S)`: the number of strong components of `D - S`. -/
noncomputable def numComp {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (S : Finset V) : ℕ :=
  (Sᶜ.image (scomp D S)).card

/-- The separating sets of `D`: those `S` with `ω(D - S) > 1`. -/
noncomputable def separating {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    Finset (Finset V) :=
  univ.filter fun S => 1 < numComp D S

/-- Ferland's toughness `τ(D) = min |S| / ω(D - S)` over separating sets `S`; it is `⊤` when
there is no separating set. -/
noncomputable def toughness {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    WithTop ℚ :=
  (separating D).inf fun S => (((S.card : ℚ) / (numComp D S : ℚ) : ℚ) : WithTop ℚ)

/-- `D` is strongly connected. -/
def StronglyConnected {V : Type*} (D : Digraph V) : Prop := ∀ x y, Reach D ∅ x y

/-- The symmetric digraph of a simple graph. -/
def symDigraph {V : Type*} (G : SimpleGraph V) : Digraph V := ⟨G.Adj⟩

/-- The toughness of a simple graph: the toughness of its symmetric digraph, whose strong
components in `G - S` are the connected components of `G - S`. -/
noncomputable def graphToughness {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    WithTop ℚ :=
  toughness (symDigraph G)

theorem sc_refl {V : Type*} {D : Digraph V} {S : Finset V} (x : V) : SC D S x x :=
  ⟨ReflTransGen.refl, ReflTransGen.refl⟩

theorem sc_symm {V : Type*} {D : Digraph V} {S : Finset V} {x y : V} (h : SC D S x y) :
    SC D S y x :=
  ⟨h.2, h.1⟩

theorem sc_trans {V : Type*} {D : Digraph V} {S : Finset V} {x y z : V} (h1 : SC D S x y)
    (h2 : SC D S y z) : SC D S x z :=
  ⟨ReflTransGen.trans h1.1 h2.1, ReflTransGen.trans h2.2 h1.2⟩

theorem not_mem_of_reach {V : Type*} {D : Digraph V} {S : Finset V} {x y : V}
    (h : Reach D S x y) (hxy : x ≠ y) : y ∉ S := by
  cases h with
  | refl => exact absurd rfl hxy
  | tail _ hbc => exact hbc.2.2

theorem mem_scomp {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V}
    {v w : V} : w ∈ scomp D S v ↔ w ∉ S ∧ SC D S v w := by
  classical
  unfold scomp
  rw [mem_filter, mem_compl]

theorem self_mem_scomp {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V}
    {v : V} (hv : v ∉ S) : v ∈ scomp D S v :=
  mem_scomp.2 ⟨hv, sc_refl v⟩

theorem scomp_eq_iff {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} {S : Finset V}
    {v w : V} (_hv : v ∉ S) (hw : w ∉ S) : scomp D S v = scomp D S w ↔ SC D S v w := by
  constructor
  · intro h
    have hw' := self_mem_scomp (D := D) hw
    rw [← h] at hw'
    exact (mem_scomp.1 hw').2
  · intro h
    ext u
    rw [mem_scomp, mem_scomp]
    exact ⟨fun hu => ⟨hu.1, sc_trans (sc_symm h) hu.2⟩, fun hu => ⟨hu.1, sc_trans h hu.2⟩⟩

/-- Vertices outside `S` lying in pairwise different strong components give a lower bound
for `ω(D - S)`. -/
theorem card_le_numComp {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} (X : Finset V) (hXS : ∀ x ∈ X, x ∉ S)
    (hX : ∀ x ∈ X, ∀ y ∈ X, SC D S x y → x = y) : X.card ≤ numComp D S := by
  have hinj : Set.InjOn (scomp D S) X := fun x hx y hy hxy =>
    hX x hx y hy ((scomp_eq_iff (hXS x hx) (hXS y hy)).1 hxy)
  rw [← card_image_of_injOn hinj]
  unfold numComp
  exact card_le_card (image_subset_image fun x hx => mem_compl.2 (hXS x hx))

/-- If every vertex outside `S` is strongly connected in `D - S` to a vertex of `Y`, then
`ω(D - S) ≤ |Y|`. -/
theorem numComp_le_card {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} (Y : Finset V) (hY : ∀ y ∈ Y, y ∉ S)
    (h : ∀ v, v ∉ S → ∃ y ∈ Y, SC D S v y) : numComp D S ≤ Y.card := by
  unfold numComp
  refine (card_le_card (t := Y.image (scomp D S)) ?_).trans card_image_le
  intro C hC
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hC
  obtain ⟨y, hy, hvy⟩ := h v (mem_compl.1 hv)
  exact mem_image.2 ⟨y, hy, (scomp_eq_iff (hY y hy) (mem_compl.1 hv)).2 (sc_symm hvy)⟩

theorem numComp_le_card_compl {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} : numComp D S ≤ Sᶜ.card :=
  card_image_le

/-- The strong components partition the complement of `S`. -/
theorem sum_card_scomp {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} : ∑ C ∈ Sᶜ.image (scomp D S), C.card = Sᶜ.card := by
  rw [card_eq_sum_card_fiberwise (f := scomp D S) (t := Sᶜ.image (scomp D S))
    (fun v hv => mem_coe.2 (mem_image_of_mem _ (mem_coe.1 hv)))]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hC
  congr 1
  ext v
  rw [mem_scomp, mem_filter, mem_compl]
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, (scomp_eq_iff hv (mem_compl.1 hw)).2 (sc_symm h)⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, sc_symm ((scomp_eq_iff hv (mem_compl.1 hw)).1 h)⟩

theorem toughness_le_of {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} (h : 1 < numComp D S) :
    toughness D ≤ (((S.card : ℚ) / (numComp D S : ℚ) : ℚ) : WithTop ℚ) := by
  unfold toughness
  exact Finset.inf_le
    (f := fun S : Finset V => (((S.card : ℚ) / (numComp D S : ℚ) : ℚ) : WithTop ℚ))
    (by unfold separating; exact mem_filter.2 ⟨mem_univ _, h⟩)

theorem le_toughness_of {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V} {q : ℚ}
    (h : ∀ S : Finset V, 1 < numComp D S → q ≤ (S.card : ℚ) / (numComp D S : ℚ)) :
    (q : WithTop ℚ) ≤ toughness D := by
  unfold toughness
  refine Finset.le_inf fun S hS => WithTop.coe_le_coe.2 (h S ?_)
  unfold separating at hS
  exact (mem_filter.1 hS).2

/-- A strongly connected digraph on `N ≥ 2` vertices has toughness at least `1 / (N - 1)`. -/
theorem toughness_ge_of_strong {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : StronglyConnected D) (hV : 2 ≤ Fintype.card V) :
    (((1 : ℚ) / ((Fintype.card V : ℚ) - 1) : ℚ) : WithTop ℚ) ≤ toughness D := by
  apply le_toughness_of
  intro S hS
  have hS0 : S ≠ ∅ := by
    rintro rfl
    obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have h1 := numComp_le_card (D := D) (S := ∅) {v0} (fun y _ => by simp)
      (fun v _ => ⟨v0, mem_singleton_self _, hD v v0, hD v0 v⟩)
    rw [card_singleton] at h1
    omega
  have hs : 1 ≤ S.card := card_pos.2 (nonempty_iff_ne_empty.2 hS0)
  have hsV : S.card ≤ Fintype.card V := card_le_univ S
  have hw : numComp D S ≤ Fintype.card V - S.card :=
    numComp_le_card_compl.trans (card_compl S).le
  have key : numComp D S ≤ S.card * (Fintype.card V - 1) := by
    calc numComp D S ≤ Fintype.card V - S.card := hw
      _ ≤ 1 * (Fintype.card V - 1) := by omega
      _ ≤ S.card * (Fintype.card V - 1) := Nat.mul_le_mul_right _ hs
  have hVq : (2 : ℚ) ≤ Fintype.card V := by exact_mod_cast hV
  have hwq : (0 : ℚ) < numComp D S := by exact_mod_cast (show 0 < numComp D S by omega)
  rw [div_le_div_iff₀ (by linarith) hwq]
  have hkey : (numComp D S : ℚ) ≤ S.card * ((Fintype.card V : ℚ) - 1) := by
    have h2 := (Nat.cast_le (α := ℚ)).2 key
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ Fintype.card V by omega), Nat.cast_one] at h2
    exact h2
  linarith

theorem toughness_pos_of_strong {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : StronglyConnected D) (hV : 2 ≤ Fintype.card V) :
    ((0 : ℚ) : WithTop ℚ) < toughness D := by
  refine lt_of_lt_of_le ?_ (toughness_ge_of_strong hD hV)
  apply WithTop.coe_lt_coe.2
  have hVq : (2 : ℚ) ≤ Fintype.card V := by exact_mod_cast hV
  apply div_pos one_pos
  linarith

/-- A simple graph with at most `|V| - 2` edges is disconnected, so its toughness is `0`. -/
theorem graphToughness_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hE : Nat.card G.edgeSet + 2 ≤ Fintype.card V) :
    graphToughness G = ((0 : ℚ) : WithTop ℚ) := by
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hnc : ¬ G.Connected := by
    intro hc
    have h1 := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card (α := V)] at h1
    omega
  obtain ⟨u, v, huv⟩ : ∃ u v, ¬ G.Reachable u v := by
    by_contra hcon
    push Not at hcon
    exact hnc ((SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨v0, hcon v0⟩)
  have hR : ∀ x y, Reach (symDigraph G) ∅ x y → G.Reachable x y := by
    intro x y h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih => exact ih.trans (SimpleGraph.Adj.reachable (G := G) hbc.1)
  have huv' : u ≠ v := by
    intro h
    subst h
    exact huv (SimpleGraph.Reachable.refl _)
  have h2 : 1 < numComp (symDigraph G) ∅ := by
    have h3 := card_le_numComp (D := symDigraph G) (S := ∅) {u, v} (fun x _ => by simp) (by
      intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact absurd (hR _ _ hxy.1) huv
      · exact absurd (hR _ _ hxy.2) huv
      · rfl)
    rw [card_pair huv'] at h3
    omega
  apply le_antisymm
  · have h4 := toughness_le_of (D := symDigraph G) (S := ∅) h2
    rw [card_empty, Nat.cast_zero, zero_div] at h4
    exact h4
  · exact le_toughness_of fun S _ => by positivity

end General

/-! ## The directed torus -/

section Torus

variable {n m : ℕ}

/-- The directed torus `C_n □ C_m`. -/
def dirTorus (n m : ℕ) : Digraph (ZMod n × ZMod m) :=
  ⟨fun p q => q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1)⟩

theorem dirTorus_adj {p q : ZMod n × ZMod m} :
    (dirTorus n m).Adj p q ↔ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1) :=
  Iff.rfl

theorem zmod_val_succ {k : ℕ} [NeZero k] (a : ZMod k) :
    ((a + 1).val = a.val + 1 ∧ a.val + 1 < k) ∨ ((a + 1).val = 0 ∧ a.val + 1 = k) := by
  have h1 := a.val_lt
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rcases Nat.lt_or_ge (a.val + 1) k with h | h
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · have e : a.val + 1 = k := by omega
    exact Or.inr ⟨by rw [e, Nat.mod_self], e⟩

theorem zmod_val_add_one {k : ℕ} [NeZero k] {a : ZMod k} (h : a + 1 ≠ 0) :
    (a + 1).val = a.val + 1 := by
  rcases zmod_val_succ a with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h1
  · exact absurd ((ZMod.val_eq_zero _).1 h1) h

theorem zmod_one_ne_zero {k : ℕ} (hk : 2 ≤ k) : (1 : ZMod k) ≠ 0 := by
  intro h
  have h' : ((1 : ℕ) : ZMod k) = 0 := by rw [Nat.cast_one]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd one_pos h'
  omega

theorem reach_row {S : Finset (ZMod n × ZMod m)} (r : ZMod n) (hr : ∀ j, (r, j) ∉ S)
    (j : ZMod m) (k : ℕ) : Reach (dirTorus n m) S (r, j) (r, j + k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact ReflTransGen.refl
  | succ k ih =>
    refine ReflTransGen.tail ih ⟨dirTorus_adj.2 (Or.inr ?_), hr _, hr _⟩
    simp [add_assoc]

theorem reach_col {S : Finset (ZMod n × ZMod m)} (c : ZMod m) (hc : ∀ i, (i, c) ∉ S)
    (i : ZMod n) (k : ℕ) : Reach (dirTorus n m) S (i, c) (i + k, c) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact ReflTransGen.refl
  | succ k ih =>
    refine ReflTransGen.tail ih ⟨dirTorus_adj.2 (Or.inl ?_), hc _, hc _⟩
    simp [add_assoc]

/-- A row that avoids `S` lies in one strong component of `T - S`. -/
theorem sc_row [NeZero m] {S : Finset (ZMod n × ZMod m)} (r : ZMod n) (hr : ∀ j, (r, j) ∉ S)
    (j j' : ZMod m) : SC (dirTorus n m) S (r, j) (r, j') := by
  have key : ∀ a b : ZMod m, Reach (dirTorus n m) S (r, a) (r, b) := by
    intro a b
    have h := reach_row r hr a (b - a).val
    rwa [show a + ((b - a).val : ZMod m) = b by rw [ZMod.natCast_zmod_val]; ring] at h
  exact ⟨key j j', key j' j⟩

/-- A column that avoids `S` lies in one strong component of `T - S`. -/
theorem sc_col [NeZero n] {S : Finset (ZMod n × ZMod m)} (c : ZMod m) (hc : ∀ i, (i, c) ∉ S)
    (i i' : ZMod n) : SC (dirTorus n m) S (i, c) (i', c) := by
  have key : ∀ a b : ZMod n, Reach (dirTorus n m) S (a, c) (b, c) := by
    intro a b
    have h := reach_col c hc a (b - a).val
    rwa [show a + ((b - a).val : ZMod n) = b by rw [ZMod.natCast_zmod_val]; ring] at h
  exact ⟨key i i', key i' i⟩

theorem one_lt_card_scomp_of_row [NeZero n] [NeZero m] (hm : 2 ≤ m)
    {S : Finset (ZMod n × ZMod m)} {v : ZMod n × ZMod m} (hv : v ∉ S)
    (hr : ∀ j, (v.1, j) ∉ S) : 1 < (scomp (dirTorus n m) S v).card := by
  obtain ⟨a, b⟩ := v
  have hw : (a, b + 1) ∈ scomp (dirTorus n m) S (a, b) :=
    mem_scomp.2 ⟨hr _, sc_row a hr b (b + 1)⟩
  have hne : (a, b + 1) ≠ (a, b) := by
    intro h
    apply zmod_one_ne_zero hm
    have h2 := congrArg Prod.snd h
    simp only at h2
    linear_combination h2
  exact one_lt_card.2 ⟨_, hw, _, self_mem_scomp hv, hne⟩

theorem one_lt_card_scomp_of_col [NeZero n] [NeZero m] (hn : 2 ≤ n)
    {S : Finset (ZMod n × ZMod m)} {v : ZMod n × ZMod m} (hv : v ∉ S)
    (hc : ∀ i, (i, v.2) ∉ S) : 1 < (scomp (dirTorus n m) S v).card := by
  obtain ⟨a, b⟩ := v
  have hw : (a + 1, b) ∈ scomp (dirTorus n m) S (a, b) :=
    mem_scomp.2 ⟨hc _, sc_col b hc a (a + 1)⟩
  have hne : (a + 1, b) ≠ (a, b) := by
    intro h
    apply zmod_one_ne_zero hn
    have h2 := congrArg Prod.fst h
    simp only at h2
    linear_combination h2
  exact one_lt_card.2 ⟨_, hw, _, self_mem_scomp hv, hne⟩

/-- Lemma 2 (singletons): a singleton strong component of `T - S` lies in a row and a column
that both meet `S`. -/
theorem mem_IJ_of_card_scomp_eq_one [NeZero n] [NeZero m] (hn : 2 ≤ n) (hm : 2 ≤ m)
    {S : Finset (ZMod n × ZMod m)} {v : ZMod n × ZMod m} (hv : v ∉ S)
    (h1 : (scomp (dirTorus n m) S v).card = 1) :
    v ∈ (S.image Prod.fst ×ˢ S.image Prod.snd) \ S := by
  rw [mem_sdiff, mem_product]
  refine ⟨⟨?_, ?_⟩, hv⟩
  · by_contra hI
    have := one_lt_card_scomp_of_row hm hv (fun j hj => hI (mem_image.2 ⟨_, hj, rfl⟩))
    omega
  · by_contra hJ
    have := one_lt_card_scomp_of_col hn hv (fun i hi => hJ (mem_image.2 ⟨_, hi, rfl⟩))
    omega

/-- Potential for the winding lemma: distances from row `r0 + 1` and column `c0 + 1`. -/
def wpot (r0 : ZMod n) (c0 : ZMod m) (z : ZMod n × ZMod m) : ℕ :=
  (z.1 - (r0 + 1)).val + (z.2 - (c0 + 1)).val

theorem wpot_step [NeZero n] [NeZero m] {r0 : ZMod n} {c0 : ZMod m} {b c : ZMod n × ZMod m}
    (hadj : (dirTorus n m).Adj b c) (hb1 : b.1 ≠ r0) (hb2 : b.2 ≠ c0) :
    wpot r0 c0 c = wpot r0 c0 b + 1 := by
  rw [dirTorus_adj] at hadj
  rcases hadj with rfl | rfl
  · have e : b.1 + 1 - (r0 + 1) = (b.1 - (r0 + 1)) + 1 := by ring
    have hne : (b.1 - (r0 + 1)) + 1 ≠ 0 := by
      rw [← e, sub_ne_zero]
      intro h
      exact hb1 (add_right_cancel h)
    simp only [wpot]
    rw [e, zmod_val_add_one hne]
    omega
  · have e : b.2 + 1 - (c0 + 1) = (b.2 - (c0 + 1)) + 1 := by ring
    have hne : (b.2 - (c0 + 1)) + 1 ≠ 0 := by
      rw [← e, sub_ne_zero]
      intro h
      exact hb2 (add_right_cancel h)
    simp only [wpot]
    rw [e, zmod_val_add_one hne]
    omega

/-- Lemma 1 (winding): a strong component of `T - S` with at least two vertices meets every
row or every column. -/
theorem winding [NeZero n] [NeZero m] {S : Finset (ZMod n × ZMod m)} {v w : ZMod n × ZMod m}
    (hv : v ∉ S) (hvw : v ≠ w) (h : SC (dirTorus n m) S v w) :
    (∀ r : ZMod n, ∃ z ∈ scomp (dirTorus n m) S v, z.1 = r) ∨
      (∀ c : ZMod m, ∃ z ∈ scomp (dirTorus n m) S v, z.2 = c) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨r0, hr0⟩, ⟨c0, hc0⟩⟩ := hcon
  have chain : ∀ a ∈ scomp (dirTorus n m) S v, ∀ c, Reach (dirTorus n m) S a c →
      Reach (dirTorus n m) S c a → a = c ∨ wpot r0 c0 a < wpot r0 c0 c := by
    intro a ha c hac
    induction hac with
    | refl => exact fun _ => Or.inl rfl
    | @tail b c hab hbc ih =>
      intro hca
      have hba : Reach (dirTorus n m) S b a := ReflTransGen.head hbc hca
      have hb : b ∈ scomp (dirTorus n m) S v :=
        mem_scomp.2 ⟨hbc.2.1, sc_trans (mem_scomp.1 ha).2 ⟨hab, hba⟩⟩
      have hstep := wpot_step hbc.1 (hr0 b hb) (hc0 b hb)
      rcases ih hba with e | e
      · subst e
        right
        omega
      · right
        omega
  have hw : w ∈ scomp (dirTorus n m) S v := mem_scomp.2 ⟨not_mem_of_reach h.1 hvw, h⟩
  rcases chain v (self_mem_scomp hv) w h.1 h.2 with e | h1
  · exact hvw e
  rcases chain w hw v h.2 h.1 with e | h2
  · exact hvw e.symm
  omega

/-- A strong component of `T - S` that is not a singleton has at least `m` vertices. -/
theorem le_card_scomp [NeZero n] [NeZero m] (hmn : m ≤ n) {S : Finset (ZMod n × ZMod m)}
    {v : ZMod n × ZMod m} (hv : v ∉ S) (h1 : (scomp (dirTorus n m) S v).card ≠ 1) :
    m ≤ (scomp (dirTorus n m) S v).card := by
  have hpos : 0 < (scomp (dirTorus n m) S v).card := card_pos.2 ⟨v, self_mem_scomp hv⟩
  obtain ⟨a, ha, b, hb, hab⟩ :=
    one_lt_card.1 (show 1 < (scomp (dirTorus n m) S v).card by omega)
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ scomp (dirTorus n m) S v, w ≠ v := by
    by_cases hav : a = v
    · exact ⟨b, hb, fun hbv => hab (hav.trans hbv.symm)⟩
    · exact ⟨a, ha, hav⟩
  rcases winding hv (Ne.symm hwv) (mem_scomp.1 hw).2 with hR | hC
  · have hsub : (univ : Finset (ZMod n)) ⊆ (scomp (dirTorus n m) S v).image Prod.fst := by
      intro r _
      obtain ⟨z, hz, rfl⟩ := hR r
      exact mem_image_of_mem _ hz
    have h2 := (card_le_card hsub).trans card_image_le
    rw [card_univ, ZMod.card] at h2
    omega
  · have hsub : (univ : Finset (ZMod m)) ⊆ (scomp (dirTorus n m) S v).image Prod.snd := by
      intro c _
      obtain ⟨z, hz, rfl⟩ := hC c
      exact mem_image_of_mem _ hz
    have h2 := (card_le_card hsub).trans card_image_le
    rw [card_univ, ZMod.card] at h2
    omega

/-- Theorem A, lower bound: `m * ω(T - S) ≤ |S| * (n + m^2 - 2m)` for every separating `S`. -/
theorem torus_lower_bound [NeZero n] [NeZero m] (hm : 2 ≤ m) (hmn : m ≤ n)
    (S : Finset (ZMod n × ZMod m)) (hS : 1 < numComp (dirTorus n m) S) :
    m * numComp (dirTorus n m) S ≤ S.card * (n + m ^ 2 - 2 * m) := by
  have hn : 2 ≤ n := le_trans hm hmn
  have hSIJ : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun p hp =>
    mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have hIs : (S.image Prod.fst).card ≤ S.card := card_image_le
  have hJs : (S.image Prod.snd).card ≤ S.card := card_image_le
  have hJm : (S.image Prod.snd).card ≤ m := by
    have h := card_le_univ (S.image Prod.snd)
    rwa [ZMod.card] at h
  have hsIJ := card_le_card hSIJ
  rw [card_product] at hsIJ
  have hIJ : ((S.image Prod.fst ×ˢ S.image Prod.snd) \ S).card =
      (S.image Prod.fst).card * (S.image Prod.snd).card - S.card := by
    rw [card_sdiff_of_subset hSIJ, card_product]
  have hK : 2 * m ≤ n + m ^ 2 := by nlinarith
  rcases Nat.lt_or_ge S.card m with hsm | hsm
  · -- `|S| < m`: the rows and columns that avoid `S` form one component.
    obtain ⟨r0, hr0⟩ : ∃ r0 : ZMod n, r0 ∉ S.image Prod.fst := by
      by_contra hcon
      push Not at hcon
      have h := card_le_card
        (show (univ : Finset (ZMod n)) ⊆ S.image Prod.fst from fun r _ => hcon r)
      rw [card_univ, ZMod.card] at h
      omega
    obtain ⟨c0, hc0⟩ : ∃ c0 : ZMod m, c0 ∉ S.image Prod.snd := by
      by_contra hcon
      push Not at hcon
      have h := card_le_card
        (show (univ : Finset (ZMod m)) ⊆ S.image Prod.snd from fun c _ => hcon c)
      rw [card_univ, ZMod.card] at h
      omega
    have rowfree : ∀ r, r ∉ S.image Prod.fst → ∀ j, (r, j) ∉ S :=
      fun r hr j hj => hr (mem_image.2 ⟨_, hj, rfl⟩)
    have colfree : ∀ c, c ∉ S.image Prod.snd → ∀ i, (i, c) ∉ S :=
      fun c hc i hi => hc (mem_image.2 ⟨_, hi, rfl⟩)
    have hle : numComp (dirTorus n m) S ≤
        (insert (r0, c0) ((S.image Prod.fst ×ˢ S.image Prod.snd) \ S)).card := by
      apply numComp_le_card
      · intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact rowfree r0 hr0 c0
        · exact (mem_sdiff.1 hy).2
      · rintro ⟨a, b⟩ hab
        by_cases ha : a ∈ S.image Prod.fst
        · by_cases hb : b ∈ S.image Prod.snd
          · exact ⟨(a, b), mem_insert_of_mem (mem_sdiff.2 ⟨mem_product.2 ⟨ha, hb⟩, hab⟩),
              sc_refl _⟩
          · exact ⟨(r0, c0), mem_insert_self _ _,
              sc_trans (sc_col b (colfree b hb) a r0) (sc_row r0 (rowfree r0 hr0) b c0)⟩
        · exact ⟨(r0, c0), mem_insert_self _ _,
            sc_trans (sc_row a (rowfree a ha) b c0) (sc_col c0 (colfree c0 hc0) a r0)⟩
    have hins := card_insert_le (r0, c0) ((S.image Prod.fst ×ˢ S.image Prod.snd) \ S)
    have hII : (S.image Prod.fst).card * (S.image Prod.snd).card ≤ S.card * S.card :=
      Nat.mul_le_mul hIs hJs
    have hws : numComp (dirTorus n m) S + S.card ≤ S.card * S.card + 1 := by omega
    rcases Nat.eq_zero_or_pos S.card with h0 | hs1
    · rw [h0] at hws
      omega
    generalize numComp (dirTorus n m) S = w at hws hS ⊢
    generalize S.card = s at hws hs1 hsm ⊢
    zify [hK]
    have h1 : (1 : ℤ) ≤ s := by exact_mod_cast hs1
    have h2 : (s : ℤ) + 1 ≤ m := by exact_mod_cast hsm
    have h3 : (m : ℤ) ≤ n := by exact_mod_cast hmn
    have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have h4 : (w : ℤ) + s ≤ s * s + 1 := by exact_mod_cast hws
    have h5 : (0 : ℤ) ≤ s * (n - m) := mul_nonneg (by linarith) (by linarith)
    have h6 : (0 : ℤ) ≤ (s - 1) * (m - s - 1) := mul_nonneg (by linarith) (by linarith)
    have h8 : (0 : ℤ) ≤ m * ((s - 1) * (m - s - 1)) := mul_nonneg (by linarith) h6
    have h9 : (0 : ℤ) ≤ m * (m - 2) := mul_nonneg (by linarith) (by linarith)
    have h7 : (m : ℤ) * w ≤ m * (s * s - s + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [h5, h7, h8, h9]
  · -- `|S| ≥ m`: count singleton components and components with at least `m` vertices.
    set C := Sᶜ.image (scomp (dirTorus n m) S) with hCdef
    have hω : numComp (dirTorus n m) S = C.card := rfl
    have hsum : ∑ x ∈ C, x.card = Sᶜ.card := sum_card_scomp
    rw [← sum_filter_add_sum_filter_not C (fun x : Finset (ZMod n × ZMod m) => x.card = 1)]
      at hsum
    have hcnt := card_filter_add_card_filter_not (s := C)
      (fun x : Finset (ZMod n × ZMod m) => x.card = 1)
    have hs1 : ∑ x ∈ C.filter (fun x => x.card = 1), x.card =
        (C.filter (fun x => x.card = 1)).card := by
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun x hx => (mem_filter.1 hx).2
    have hbig : (C.filter (fun x => ¬ x.card = 1)).card * m ≤
        ∑ x ∈ C.filter (fun x => ¬ x.card = 1), x.card := by
      have h := card_nsmul_le_sum (C.filter (fun x => ¬ x.card = 1)) (fun x => x.card) m (by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx1
        exact le_card_scomp hmn (mem_compl.1 hv) hx2)
      simpa using h
    have hsing : (C.filter (fun x => x.card = 1)).card ≤
        ((S.image Prod.fst ×ˢ S.image Prod.snd) \ S).card := by
      refine (card_le_card (t := ((S.image Prod.fst ×ˢ S.image Prod.snd) \ S).image
        (scomp (dirTorus n m) S)) ?_).trans card_image_le
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx1
      exact mem_image_of_mem _ (mem_IJ_of_card_scomp_eq_one hn hm (mem_compl.1 hv) hx2)
    have hcompl : Sᶜ.card = n * m - S.card := by
      rw [card_compl, Fintype.card_prod, ZMod.card, ZMod.card]
    have hSle : S.card ≤ n * m := by
      have h := card_le_univ S
      rwa [Fintype.card_prod, ZMod.card, ZMod.card] at h
    have hIJm : (S.image Prod.fst).card * (S.image Prod.snd).card ≤ S.card * m :=
      Nat.mul_le_mul hIs hJm
    have F1 : (C.filter (fun x => x.card = 1)).card + S.card ≤ S.card * m := by omega
    have F2 : (C.filter (fun x => x.card = 1)).card +
        (C.filter (fun x => ¬ x.card = 1)).card * m + S.card ≤ n * m := by omega
    rw [hω, ← hcnt]
    generalize (C.filter (fun x => x.card = 1)).card = σ at F1 F2 ⊢
    generalize (C.filter (fun x => ¬ x.card = 1)).card = β at F1 F2 ⊢
    generalize S.card = s at F1 F2 hsm ⊢
    zify [hK]
    have F1' : (σ : ℤ) + s ≤ s * m := by exact_mod_cast F1
    have F2' : (σ : ℤ) + β * m + s ≤ n * m := by exact_mod_cast F2
    have hsm' : (m : ℤ) ≤ s := by exact_mod_cast hsm
    have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
    have h1 : ((m : ℤ) - 1) * σ ≤ ((m : ℤ) - 1) * (s * m - s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (0 : ℤ) ≤ n * (s - m) := mul_nonneg (by positivity) (by linarith)
    nlinarith [h1, h2, F2']

/-! ### Ferland's anti-diagonal set -/

/-- Rows `0, …, m - 1`. -/
def lowRows (n m : ℕ) [NeZero n] : Finset (ZMod n) := univ.filter fun i => i.val < m

/-- The anti-diagonal `{(i, m - 1 - i) : 0 ≤ i < m}` of the top-left `m × m` block. -/
def antiDiag (n m : ℕ) [NeZero n] [NeZero m] : Finset (ZMod n × ZMod m) :=
  univ.filter fun p => p.1.val < m ∧ p.1.val + p.2.val + 1 = m

/-- One vertex in each strong component of `T - antiDiag`: the block vertices off the
anti-diagonal, and the vertex in column `0` of each row `i ≥ m`. -/
def witnessSet (n m : ℕ) [NeZero n] [NeZero m] : Finset (ZMod n × ZMod m) :=
  ((lowRows n m ×ˢ univ) \ antiDiag n m) ∪ ((lowRows n m)ᶜ ×ˢ {0})

theorem card_lowRows [NeZero n] (hmn : m ≤ n) : (lowRows n m).card = m := by
  calc (lowRows n m).card = (range m).card := by
        symm
        apply card_nbij' (fun k : ℕ => (k : ZMod n)) (fun i : ZMod n => i.val)
        · intro k hk
          simp only [mem_coe, mem_range] at hk
          simp only [lowRows, mem_coe, mem_filter, mem_univ, true_and, ZMod.val_natCast]
          rw [Nat.mod_eq_of_lt (show k < n by omega)]
          exact hk
        · intro i hi
          simp only [lowRows, mem_coe, mem_filter, mem_univ, true_and] at hi
          simp only [mem_coe, mem_range]
          exact hi
        · intro k hk
          simp only [mem_coe, mem_range] at hk
          simp only [ZMod.val_natCast]
          exact Nat.mod_eq_of_lt (show k < n by omega)
        · intro i _
          simp only [ZMod.natCast_zmod_val]
    _ = m := card_range m

theorem card_antiDiag [NeZero n] [NeZero m] (hmn : m ≤ n) : (antiDiag n m).card = m := by
  calc (antiDiag n m).card = (range m).card := by
        symm
        apply card_nbij' (fun k : ℕ => ((k : ZMod n), ((m - 1 - k : ℕ) : ZMod m)))
          (fun p : ZMod n × ZMod m => p.1.val)
        · intro k hk
          simp only [mem_coe, mem_range] at hk
          simp only [antiDiag, mem_coe, mem_filter, mem_univ, true_and, ZMod.val_natCast]
          rw [Nat.mod_eq_of_lt (show k < n by omega),
            Nat.mod_eq_of_lt (show m - 1 - k < m by omega)]
          omega
        · intro p hp
          simp only [antiDiag, mem_coe, mem_filter, mem_univ, true_and] at hp
          simp only [mem_coe, mem_range]
          exact hp.1
        · intro k hk
          simp only [mem_coe, mem_range] at hk
          simp only [ZMod.val_natCast]
          exact Nat.mod_eq_of_lt (show k < n by omega)
        · rintro ⟨a, b⟩ hp
          simp only [antiDiag, mem_coe, mem_filter, mem_univ, true_and] at hp
          have hb : m - 1 - a.val = b.val := by omega
          simp only [ZMod.natCast_zmod_val, hb]
    _ = m := card_range m

theorem card_witnessSet [NeZero n] [NeZero m] (hmn : m ≤ n) :
    (witnessSet n m).card = n + m ^ 2 - 2 * m := by
  have hsub : antiDiag n m ⊆ lowRows n m ×ˢ univ := by
    intro p hp
    simp only [antiDiag, mem_filter, mem_univ, true_and] at hp
    rw [mem_product]
    exact ⟨by simp only [lowRows, mem_filter, mem_univ, true_and]; exact hp.1, mem_univ _⟩
  have hdisj : Disjoint ((lowRows n m ×ˢ univ) \ antiDiag n m)
      ((lowRows n m)ᶜ ×ˢ ({0} : Finset (ZMod m))) := by
    rw [disjoint_left]
    intro p hp hq
    rw [mem_sdiff, mem_product] at hp
    rw [mem_product, mem_compl] at hq
    exact hq.1 hp.1.1
  unfold witnessSet
  rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hsub, card_product, card_product,
    card_lowRows hmn, card_univ, ZMod.card, card_antiDiag hmn, card_compl, card_lowRows hmn,
    ZMod.card, card_singleton]
  have := Nat.le_mul_self m
  rw [sq]
  omega

theorem not_mem_antiDiag_of_witness [NeZero n] [NeZero m] {p : ZMod n × ZMod m}
    (hp : p ∈ witnessSet n m) : p ∉ antiDiag n m := by
  unfold witnessSet at hp
  rcases mem_union.1 hp with h | h
  · exact (mem_sdiff.1 h).2
  · intro had
    simp only [antiDiag, mem_filter, mem_univ, true_and] at had
    rw [mem_product, mem_compl] at h
    apply h.1
    simp only [lowRows, mem_filter, mem_univ, true_and]
    exact had.1

/-- Potential on `T - antiDiag`: lower-right triangle of the block, then rows `m, …, n - 1`,
then upper-left triangle. It is nondecreasing along arcs and constant only along arcs inside a
row `i ≥ m`. -/
def pot (n m : ℕ) (p : ZMod n × ZMod m) : ℕ :=
  if m ≤ p.1.val then m + p.1.val
  else if m ≤ p.1.val + p.2.val then p.1.val + p.2.val else n + m + p.1.val + p.2.val

theorem pot_step [NeZero n] [NeZero m] (hm : 2 ≤ m) (hmn : m ≤ n) {b c : ZMod n × ZMod m}
    (hadj : (dirTorus n m).Adj b c) (hb : b ∉ antiDiag n m) (hc : c ∉ antiDiag n m) :
    pot n m b ≤ pot n m c ∧ (pot n m b = pot n m c → b.1 = c.1) := by
  have hx := b.1.val_lt
  have hy := b.2.val_lt
  rw [dirTorus_adj] at hadj
  simp only [antiDiag, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hb hc
  rcases hadj with rfl | rfl
  · rcases zmod_val_succ b.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : pot n m b < pot n m (b.1 + 1, b.2) := by
        simp only [h1] at hc
        simp only [pot, h1]
        split_ifs <;> omega
      exact ⟨hlt.le, fun e => absurd e hlt.ne⟩
    · have hlt : pot n m b < pot n m (b.1 + 1, b.2) := by
        simp only [h1] at hc
        simp only [pot, h1]
        split_ifs <;> omega
      exact ⟨hlt.le, fun e => absurd e hlt.ne⟩
  · refine ⟨?_, fun _ => rfl⟩
    rcases zmod_val_succ b.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1] at hc
      simp only [pot, h1]
      split_ifs <;> omega
    · simp only [h1] at hc
      simp only [pot, h1]
      split_ifs <;> omega

theorem pot_reach [NeZero n] [NeZero m] (hm : 2 ≤ m) (hmn : m ≤ n) {x y : ZMod n × ZMod m}
    (h : Reach (dirTorus n m) (antiDiag n m) x y) :
    pot n m x ≤ pot n m y ∧ (pot n m x = pot n m y → x.1 = y.1) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨h1, h2⟩ := pot_step hm hmn hbc.1 hbc.2.1 hbc.2.2
    refine ⟨ih1.trans h1, fun e => ?_⟩
    have eb : pot n m x = pot n m b := by omega
    exact (ih2 eb).trans (h2 (by omega))

theorem witnessSet_pairwise [NeZero n] [NeZero m] (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∀ x ∈ witnessSet n m, ∀ y ∈ witnessSet n m,
      SC (dirTorus n m) (antiDiag n m) x y → x = y := by
  rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy hxy
  obtain ⟨h1, h2⟩ := pot_reach hm hmn hxy.1
  obtain ⟨h3, -⟩ := pot_reach hm hmn hxy.2
  have e : pot n m (a, b) = pot n m (a', b') := le_antisymm h1 h3
  have ea : a = a' := h2 e
  subst ea
  unfold witnessSet at hx hy
  simp only [mem_union, mem_sdiff, mem_product, mem_univ, and_true, mem_compl, mem_singleton,
    lowRows, mem_filter, true_and] at hx hy
  by_cases ha : a.val < m
  · have hb := b.val_lt
    have hb' := b'.val_lt
    simp only [pot] at e
    have hbb : b.val = b'.val := by split_ifs at e <;> omega
    rw [ZMod.val_injective m hbb]
  · rcases hx with ⟨hx1, _⟩ | ⟨_, rfl⟩
    · exact absurd hx1 ha
    rcases hy with ⟨hy1, _⟩ | ⟨_, rfl⟩
    · exact absurd hy1 ha
    rfl

theorem le_numComp_antiDiag [NeZero n] [NeZero m] (hm : 2 ≤ m) (hmn : m ≤ n) :
    n + m ^ 2 - 2 * m ≤ numComp (dirTorus n m) (antiDiag n m) := by
  rw [← card_witnessSet hmn]
  exact card_le_numComp _ (fun x hx => not_mem_antiDiag_of_witness hx) (witnessSet_pairwise hm hmn)

/-- Theorem A, upper bound: removing the `m` anti-diagonal vertices leaves exactly
`n + m^2 - 2m` strong components. -/
theorem numComp_antiDiag [NeZero n] [NeZero m] (hm : 2 ≤ m) (hmn : m ≤ n) :
    numComp (dirTorus n m) (antiDiag n m) = n + m ^ 2 - 2 * m := by
  have hge := le_numComp_antiDiag hm hmn
  have hK : 2 * m ≤ m ^ 2 := by nlinarith
  have hlow := torus_lower_bound hm hmn (antiDiag n m) (by omega)
  rw [card_antiDiag hmn] at hlow
  have := Nat.le_of_mul_le_mul_left hlow (show 0 < m by omega)
  omega

/-- Theorem A: `τ(C_n □ C_m) = m / (n + m^2 - 2m)` for `2 ≤ m ≤ n`. -/
theorem torus_toughness [NeZero n] [NeZero m] (hm : 2 ≤ m) (hmn : m ≤ n) :
    toughness (dirTorus n m) =
      (((m : ℚ) / ((n : ℚ) + (m : ℚ) ^ 2 - 2 * m) : ℚ) : WithTop ℚ) := by
  have hK : 2 * m ≤ m ^ 2 := by nlinarith
  have hK2 : 2 * m ≤ n + m ^ 2 := by omega
  have hKq : ((n + m ^ 2 - 2 * m : ℕ) : ℚ) = (n : ℚ) + (m : ℚ) ^ 2 - 2 * m := by
    rw [Nat.cast_sub hK2]
    push_cast
    ring
  have hKpos : (0 : ℚ) < (n : ℚ) + (m : ℚ) ^ 2 - 2 * m := by
    rw [← hKq]
    exact_mod_cast (show 0 < n + m ^ 2 - 2 * m by omega)
  apply le_antisymm
  · have h := toughness_le_of (D := dirTorus n m) (S := antiDiag n m)
      (by rw [numComp_antiDiag hm hmn]; omega)
    rwa [numComp_antiDiag hm hmn, card_antiDiag hmn, hKq] at h
  · apply le_toughness_of
    intro S hS
    have hlow := torus_lower_bound hm hmn S hS
    have hω : (0 : ℚ) < numComp (dirTorus n m) S := by
      exact_mod_cast (show 0 < numComp (dirTorus n m) S by omega)
    rw [div_le_div_iff₀ hKpos hω, ← hKq]
    exact_mod_cast hlow

/-- Theorem A (all parts). -/
theorem ferland_torus_toughness [NeZero n] [NeZero m] (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∀ S : Finset (ZMod n × ZMod m), 1 < numComp (dirTorus n m) S →
        m * numComp (dirTorus n m) S ≤ S.card * (n + m ^ 2 - 2 * m)) ∧
      (antiDiag n m).card = m ∧
      numComp (dirTorus n m) (antiDiag n m) = n + m ^ 2 - 2 * m ∧
      toughness (dirTorus n m) =
        (((m : ℚ) / ((n : ℚ) + (m : ℚ) ^ 2 - 2 * m) : ℚ) : WithTop ℚ) :=
  ⟨torus_lower_bound hm hmn, card_antiDiag hmn, numComp_antiDiag hm hmn, torus_toughness hm hmn⟩

/-- Ferland's conjecture following Theorem 3.5: equality `τ(C_n □ C_m) = m / (n + m^2 - 2m)`
for all `n ≥ m ≥ 2`. -/
def FerlandTorusConjecture : Prop :=
  ∀ (n m : ℕ) [NeZero n] [NeZero m], 2 ≤ m → m ≤ n →
    toughness (dirTorus n m) = (((m : ℚ) / ((n : ℚ) + (m : ℚ) ^ 2 - 2 * m) : ℚ) : WithTop ℚ)

theorem ferland_torus_conjecture_true : FerlandTorusConjecture := by
  intro n m _ _ hm hmn
  exact torus_toughness hm hmn

end Torus

/-! ## Conjecture 4.2 -/

section Conj42

/-- Ferland's digraphs are simple: no loops (2-cycles are allowed). -/
def Loopless {V : Type*} (D : Digraph V) : Prop := ∀ v, ¬ D.Adj v v

open Classical in
/-- The number of arcs of `D`. -/
noncomputable def arcCount {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  (univ.filter fun p : V × V => D.Adj p.1 p.2).card

/-- Conjecture 4.2: for `n ≥ 4` and `0 ≤ m ≤ n(n-1)/2`, the maximum toughness of a digraph with
`n` vertices and `2m` arcs equals the maximum toughness of a graph with `n` vertices and `m`
edges. Both families are finite and nonempty, so equality of the maxima is stated as two
dominations. -/
def Conjecture42 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], 4 ≤ Fintype.card V →
    ∀ m : ℕ, m ≤ Fintype.card V * (Fintype.card V - 1) / 2 →
      (∀ D : Digraph V, Loopless D → arcCount D = 2 * m →
          ∃ G : SimpleGraph V, Nat.card G.edgeSet = m ∧ toughness D ≤ graphToughness G) ∧
      (∀ G : SimpleGraph V, Nat.card G.edgeSet = m →
          ∃ D : Digraph V, Loopless D ∧ arcCount D = 2 * m ∧ graphToughness G ≤ toughness D)

/-- The directed cycle `u → u + 1` on `ZMod n`, plus the chords `u → u + 2` for `u.val < k`. -/
def cycleChord (n k : ℕ) : Digraph (ZMod n) :=
  ⟨fun u v => v = u + 1 ∨ (u.val < k ∧ v = u + 2)⟩

theorem cycleChord_adj {n k : ℕ} {u v : ZMod n} :
    (cycleChord n k).Adj u v ↔ v = u + 1 ∨ (u.val < k ∧ v = u + 2) :=
  Iff.rfl

theorem cycleChord_loopless {n k : ℕ} (hn : 3 ≤ n) : Loopless (cycleChord n k) := by
  intro v hv
  rw [cycleChord_adj] at hv
  rcases hv with h | ⟨_, h⟩
  · exact zmod_one_ne_zero (k := n) (by omega) (by linear_combination -h)
  · have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_ofNat]
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd two_pos h2
    omega

theorem outdeg_cycleChord {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (u : ZMod n) :
    (univ.filter fun v : ZMod n => v = u + 1 ∨ (u.val < k ∧ v = u + 2)).card =
      if u.val < k then 2 else 1 := by
  have hne : u + 1 ≠ u + 2 := by
    intro h
    exact zmod_one_ne_zero (k := n) (by omega) (by linear_combination -h)
  by_cases hu : u.val < k
  · have e : (univ.filter fun v : ZMod n => v = u + 1 ∨ (u.val < k ∧ v = u + 2)) =
        {u + 1, u + 2} := by
      ext v
      simp [hu]
    rw [if_pos hu, e, card_pair hne]
  · have e : (univ.filter fun v : ZMod n => v = u + 1 ∨ (u.val < k ∧ v = u + 2)) = {u + 1} := by
      ext v
      simp [hu]
    rw [if_neg hu, e, card_singleton]

theorem arcCount_cycleChord {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk : k ≤ n) :
    arcCount (cycleChord n k) = n + k := by
  have h1 : arcCount (cycleChord n k) =
      ∑ u : ZMod n, (univ.filter fun v : ZMod n => v = u + 1 ∨ (u.val < k ∧ v = u + 2)).card := by
    unfold arcCount
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))]
    refine sum_congr rfl fun u _ => ?_
    apply card_nbij' (fun p => p.2) (fun v => (u, v))
    · rintro ⟨a, b⟩ hp
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
      obtain ⟨hab, rfl⟩ := hp
      exact hab
    · intro v hv
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hv, by trivial⟩
    · rintro ⟨a, b⟩ hp
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hp
      simp only [hp.2]
    · intro v _
      rfl
  have e : ∀ u : ZMod n, (if u.val < k then 2 else 1) = 1 + (if u.val < k then 1 else 0) := by
    intro u
    split_ifs <;> rfl
  rw [h1]
  simp only [outdeg_cycleChord hn, e]
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one, ← card_filter]
  have hc := card_lowRows (n := n) hk
  unfold lowRows at hc
  rw [hc]

theorem cycleChord_strong {n k : ℕ} [NeZero n] : StronglyConnected (cycleChord n k) := by
  have step : ∀ (u : ZMod n) (j : ℕ), Reach (cycleChord n k) ∅ u (u + j) := by
    intro u j
    induction j with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      exact ReflTransGen.refl
    | succ j ih =>
      refine ReflTransGen.tail ih
        ⟨cycleChord_adj.2 (Or.inl (by rw [Nat.cast_succ]; ring)), by simp, by simp⟩
  intro u v
  have h := step u (v - u).val
  rwa [show u + ((v - u).val : ZMod n) = v by rw [ZMod.natCast_zmod_val]; ring] at h

/-- Theorem B: for `n ≥ 4` and `(n + 1) / 2 ≤ m ≤ n - 2`, every graph with `n` vertices and `m`
edges has toughness `0`, while `cycleChord n (2m - n)` is a loopless strongly connected digraph
with `2m` arcs and toughness at least `1 / (n - 1) > 0`. -/
theorem ferland_conj42_counterexample (n m : ℕ) [NeZero n] (hn : 4 ≤ n)
    (hm1 : (n + 1) / 2 ≤ m) (hm2 : m ≤ n - 2) :
    (∀ G : SimpleGraph (ZMod n), Nat.card G.edgeSet = m →
        graphToughness G = ((0 : ℚ) : WithTop ℚ)) ∧
      Loopless (cycleChord n (2 * m - n)) ∧ arcCount (cycleChord n (2 * m - n)) = 2 * m ∧
      StronglyConnected (cycleChord n (2 * m - n)) ∧
      (((1 : ℚ) / ((n : ℚ) - 1) : ℚ) : WithTop ℚ) ≤ toughness (cycleChord n (2 * m - n)) ∧
      ((0 : ℚ) : WithTop ℚ) < toughness (cycleChord n (2 * m - n)) := by
  have hcard : Fintype.card (ZMod n) = n := ZMod.card n
  refine ⟨fun G hG => graphToughness_eq_zero G (by rw [hcard]; omega),
    cycleChord_loopless (by omega), ?_, cycleChord_strong, ?_, ?_⟩
  · rw [arcCount_cycleChord (by omega) (by omega)]
    omega
  · have h := toughness_ge_of_strong (cycleChord_strong (n := n) (k := 2 * m - n))
      (by rw [hcard]; omega)
    rwa [hcard] at h
  · exact toughness_pos_of_strong cycleChord_strong (by rw [hcard]; omega)

/-- Conjecture 4.2 is false (already for `n = 4`, `m = 2`). -/
theorem ferland_conjecture_4_2_false : ¬ Conjecture42 := by
  intro h
  obtain ⟨hG, hl, harc, -, -, hpos⟩ :=
    ferland_conj42_counterexample 4 2 (le_refl 4) (by norm_num) (by norm_num)
  obtain ⟨G, hGm, hle⟩ :=
    (h (ZMod 4) (ZMod.card 4).ge 2 (by rw [ZMod.card]; norm_num)).1 _ hl harc
  rw [hG G hGm] at hle
  exact lt_irrefl _ (hpos.trans_le hle)

end Conj42

end FerlandDirectedTorusToughness
