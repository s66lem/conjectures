import Mathlib

/-!
# Jafari Rad–Khodkar–Kamarulhaili Conjecture 6.1: the equality clause is false

N. Jafari Rad, A. Khodkar, H. Kamarulhaili, *Bounds on the outer-independent Roman domination
number of unicyclic and bicyclic graphs*, Australas. J. Combin. 88(3) (2024), 385–397.

Conjecture 6.1. If `G ≠ K₃` is a cactus graph of order `n`, then `γ_oiR(G) ≤ 11n/12`, with
equality if and only if `G = H₄`, where `H₄` is the 12-vertex graph of Figure 2.

A cactus graph is a graph in which no two distinct cycles have a common edge. An
outer-independent Roman dominating function (OIRDF) is `f : V → {0,1,2}` such that every vertex
with `f v = 0` has a neighbour with value `2`, and `{v | f v = 0}` is independent.

For every `k ≥ 2` the graph `chain k` (`k` copies of `H₄` joined in a path by bridges between
central vertices; order `12k`) is a connected cactus, is not isomorphic to `K₃` or `H₄`, and has
`γ_oiR = 11k = 11n/12`. This refutes the "only if" direction of the equality characterization,
even restricted to connected graphs. The inequality `γ_oiR(G) ≤ 11n/12` is not addressed.

The refutation does not depend on the drawing of `H₄`: any 12-vertex graph is excluded by
cardinality. The graph `H4` below (central triangle `{0,1,6}`, bridges `0–2`, `1–3`, `6–7`,
pendant triangles `{2,4,9}`, `{3,5,10}`, `{7,8,11}`) has `γ_oiR = 11`, matching the paper.

The bound `11n/12` is stated over `ℕ` as `12 * γ ≤ 11 * n`.
-/

namespace JafariRadCactusOIRoman

open SimpleGraph

/-! ## Definitions -/

/-- `f : V → {0,1,2}` is an outer-independent Roman dominating function of `G`. -/
def IsOIRDF {V : Type*} (G : SimpleGraph V) (f : V → Fin 3) : Prop :=
  (∀ v, f v = 0 → ∃ u, G.Adj v u ∧ f u = 2) ∧ (∀ u v, G.Adj u v → f u = 0 → f v ≠ 0)

/-- The weight `∑ f(v)`. -/
def weight {V : Type*} [Fintype V] (f : V → Fin 3) : ℕ := ∑ v, (f v : ℕ)

/-- The outer-independent Roman domination number `γ_oiR(G)`. -/
noncomputable def oirNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w | ∃ f : V → Fin 3, IsOIRDF G f ∧ weight f = w}

/-- Cactus graph (paper's definition): no two distinct cycles have a common edge. Cycles are
compared as subgraphs, i.e. by their edge sets, so rotations and reversals of one cycle agree. -/
def IsCactus {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (c : G.Walk u u) (d : G.Walk v v), c.IsCycle → d.IsCycle →
    (∃ e, e ∈ c.edges ∧ e ∈ d.edges) → {e | e ∈ c.edges} = {e | e ∈ d.edges}

/-- `K₃`. -/
def K3 : SimpleGraph (Fin 3) := ⊤

/-- Edge list of `H₄`. -/
def h4Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 6), (1, 6), (0, 2), (1, 3), (6, 7), (2, 4), (2, 9), (4, 9), (3, 5), (3, 10),
    (5, 10), (7, 8), (7, 11), (8, 11)]

/-- Adjacency of `H₄` as a Boolean. -/
def h4 (x y : Fin 12) : Bool :=
  h4Edges.contains (x.val, y.val) || h4Edges.contains (y.val, x.val)

theorem h4_symm (x y : Fin 12) : h4 x y = h4 y x := by
  unfold h4; exact Bool.or_comm _ _

theorem h4_irrefl : ∀ x : Fin 12, h4 x x = false := by decide

/-- The graph `H₄` of Figure 2. -/
def H4 : SimpleGraph (Fin 12) where
  Adj x y := h4 x y = true
  symm := ⟨fun x y h => by rw [h4_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [h4_irrefl] at h; exact Bool.false_ne_true h⟩

/-- Adjacency of `chain k`: `H₄` inside each copy, plus the bridge from vertex `6` of copy `j`
to vertex `0` of copy `j + 1`. -/
def chainAdj (k : ℕ) (p q : Fin k × Fin 12) : Prop :=
  (p.1 = q.1 ∧ h4 p.2 q.2 = true) ∨ (p.1.val + 1 = q.1.val ∧ p.2 = 6 ∧ q.2 = 0) ∨
    (q.1.val + 1 = p.1.val ∧ q.2 = 6 ∧ p.2 = 0)

/-- `G_k`: `k` copies of `H₄` joined in a path by bridges between central vertices. -/
def chain (k : ℕ) : SimpleGraph (Fin k × Fin 12) where
  Adj := chainAdj k
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, by rw [h4_symm]; exact h2⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · rw [h4_irrefl] at h; exact Bool.false_ne_true h
    · omega
    · omega⟩

/-- Statement of Conjecture 6.1 (inequality and equality characterization). -/
def Conjecture61 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsCactus G → IsEmpty (G ≃g K3) →
    12 * oirNumber G ≤ 11 * Fintype.card V ∧
      (12 * oirNumber G = 11 * Fintype.card V ↔ Nonempty (G ≃g H4))

/-- The "only if" half of the equality clause, restricted to connected graphs. -/
def EqualityClause : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → IsCactus G →
    IsEmpty (G ≃g K3) → 12 * oirNumber G = 11 * Fintype.card V → Nonempty (G ≃g H4)

theorem conjecture61_imp_equalityClause : Conjecture61 → EqualityClause := by
  intro h V _ G _ hc hk he
  exact ((h V G hc hk).2).1 he

/-! ## Local data of `H₄` -/

/-- Triangle index: `0` central `{0,1,6}`, `1` `{2,4,9}`, `2` `{3,5,10}`, `3` `{7,8,11}`. -/
def lab : Fin 12 → Fin 4 := ![0, 0, 1, 2, 1, 2, 0, 3, 3, 1, 2, 3]

/-- Pendant-triangle vertex incident with the bridge of triangle `i ≠ 0`. -/
def bv : Fin 4 → Fin 12 := ![0, 2, 3, 7]

/-- Central vertex incident with the bridge of triangle `i ≠ 0`. -/
def av : Fin 4 → Fin 12 := ![0, 0, 1, 6]

/-- The three vertices of triangle `i`. -/
def t1 : Fin 4 → Fin 12 := ![0, 2, 3, 7]
def t2 : Fin 4 → Fin 12 := ![1, 4, 5, 8]
def t3 : Fin 4 → Fin 12 := ![6, 9, 10, 11]

theorem lab_av : ∀ i : Fin 4, lab (av i) = 0 := by decide

theorem lab_bv : ∀ i : Fin 4, i ≠ 0 → lab (bv i) = i := by decide

/-- An `H₄` edge between different triangles is one of the three local bridges. -/
theorem local_cross : ∀ x y : Fin 12, h4 x y = true → lab x ≠ 0 → lab y ≠ lab x →
    x = bv (lab x) ∧ y = av (lab x) := by decide

theorem lab_t : ∀ x : Fin 12, x = t1 (lab x) ∨ x = t2 (lab x) ∨ x = t3 (lab x) := by decide

/-! ## Port lemma: every OIRDF-like labelling of a copy of `H₄` has weight at least `11` -/

/-- One pendant block `{a, b, c, d}`: bridge `a–b`, triangle `b c d`. If `a = 0` the block
may lose one unit, since `a` may be dominated from outside the block. -/
theorem part_bound : ∀ a b c d : Fin 3, (a = 0 → b ≠ 0) → (b = 0 → c ≠ 0) → (b = 0 → d ≠ 0) →
    (c = 0 → d ≠ 0) → (b = 0 → a = 2 ∨ c = 2 ∨ d = 2) → (c = 0 → b = 2 ∨ d = 2) →
    (d = 0 → b = 2 ∨ c = 2) →
    4 ≤ a.val + b.val + c.val + d.val ∨ (a.val = 0 ∧ 3 ≤ b.val + c.val + d.val) := by
  decide

/-- At most one vertex of the central triangle has value `0`. -/
theorem central_bound : ∀ a b c : Fin 3, (a = 0 → b ≠ 0) → (a = 0 → c ≠ 0) →
    (b = 0 → c ≠ 0) →
    (1 ≤ a.val ∧ 1 ≤ b.val) ∨ (1 ≤ a.val ∧ 1 ≤ c.val) ∨ (1 ≤ b.val ∧ 1 ≤ c.val) := by
  decide

/-- Port lemma. Central vertices (`lab x = 0`) need not be dominated inside the copy. -/
theorem port_lemma (g : Fin 12 → Fin 3)
    (hind : ∀ x y, h4 x y = true → g x = 0 → g y ≠ 0)
    (hdom : ∀ x, lab x ≠ 0 → g x = 0 → ∃ y, h4 x y = true ∧ g y = 2) :
    11 ≤ ∑ x, (g x : ℕ) := by
  have d3 : ∀ x y z w : Fin 12, lab x ≠ 0 → (∀ u, h4 x u = true → u = y ∨ u = z ∨ u = w) →
      g x = 0 → g y = 2 ∨ g z = 2 ∨ g w = 2 := by
    intro x y z w hx hN h0
    obtain ⟨u, hu, h2⟩ := hdom x hx h0
    rcases hN u hu with rfl | rfl | rfl
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  have d2 : ∀ x y z : Fin 12, lab x ≠ 0 → (∀ u, h4 x u = true → u = y ∨ u = z) →
      g x = 0 → g y = 2 ∨ g z = 2 := by
    intro x y z hx hN h0
    obtain ⟨u, hu, h2⟩ := hdom x hx h0
    rcases hN u hu with rfl | rfl
    · exact Or.inl h2
    · exact Or.inr h2
  have P1 := part_bound (g 0) (g 2) (g 4) (g 9) (hind 0 2 (by decide)) (hind 2 4 (by decide))
    (hind 2 9 (by decide)) (hind 4 9 (by decide)) (d3 2 0 4 9 (by decide) (by decide))
    (d2 4 2 9 (by decide) (by decide)) (d2 9 2 4 (by decide) (by decide))
  have P2 := part_bound (g 1) (g 3) (g 5) (g 10) (hind 1 3 (by decide)) (hind 3 5 (by decide))
    (hind 3 10 (by decide)) (hind 5 10 (by decide)) (d3 3 1 5 10 (by decide) (by decide))
    (d2 5 3 10 (by decide) (by decide)) (d2 10 3 5 (by decide) (by decide))
  have P3 := part_bound (g 6) (g 7) (g 8) (g 11) (hind 6 7 (by decide)) (hind 7 8 (by decide))
    (hind 7 11 (by decide)) (hind 8 11 (by decide)) (d3 7 6 8 11 (by decide) (by decide))
    (d2 8 7 11 (by decide) (by decide)) (d2 11 7 8 (by decide) (by decide))
  have C := central_bound (g 0) (g 1) (g 6) (hind 0 1 (by decide)) (hind 0 6 (by decide))
    (hind 1 6 (by decide))
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc] at *
  omega

/-! ## Upper bound: an explicit OIRDF of weight `11` per copy -/

/-- Per copy: value `2` on `3`, value `0` on `1` and `5`, value `1` elsewhere. -/
def wv : Fin 12 → Fin 3 := ![1, 0, 1, 2, 1, 0, 1, 1, 1, 1, 1, 1]

theorem wv_dom : ∀ x : Fin 12, wv x = 0 → h4 x 3 = true := by decide

theorem wv_ind : ∀ x y : Fin 12, h4 x y = true → wv x = 0 → wv y ≠ 0 := by decide

theorem wv_sum : ∑ x : Fin 12, (wv x : ℕ) = 11 := by decide

/-- The witness OIRDF on `chain k`. -/
def wit (k : ℕ) (p : Fin k × Fin 12) : Fin 3 := wv p.2

theorem wit_isOIRDF (k : ℕ) : IsOIRDF (chain k) (wit k) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, x⟩ h0
    exact ⟨(j, 3), Or.inl ⟨rfl, wv_dom x h0⟩, rfl⟩
  · rintro ⟨j, x⟩ ⟨j', y⟩ hadj h0
    change chainAdj k (j, x) (j', y) at hadj
    simp only [chainAdj] at hadj
    change wv x = 0 at h0
    change wv y ≠ 0
    rcases hadj with ⟨_, hxy⟩ | ⟨_, hx, _⟩ | ⟨_, _, hx⟩
    · exact wv_ind x y hxy h0
    · subst hx; exact absurd h0 (by decide)
    · subst hx; exact absurd h0 (by decide)

theorem weight_wit (k : ℕ) : weight (wit k) = 11 * k := by
  show ∑ p : Fin k × Fin 12, (wv p.2 : ℕ) = 11 * k
  rw [Fintype.sum_prod_type]
  show ∑ _j : Fin k, ∑ x : Fin 12, (wv x : ℕ) = 11 * k
  rw [wv_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-! ## Lower bound -/

theorem weight_ge {k : ℕ} {f : Fin k × Fin 12 → Fin 3} (hf : IsOIRDF (chain k) f) :
    11 * k ≤ weight f := by
  have h : ∀ j : Fin k, 11 ≤ ∑ x, (f (j, x) : ℕ) := by
    intro j
    apply port_lemma (fun x => f (j, x))
    · intro x y hxy h0
      exact hf.2 (j, x) (j, y) (Or.inl ⟨rfl, hxy⟩) h0
    · intro x hx h0
      obtain ⟨⟨j', y⟩, hadj, h2⟩ := hf.1 (j, x) h0
      change chainAdj k (j, x) (j', y) at hadj
      simp only [chainAdj] at hadj
      rcases hadj with ⟨hj, hxy⟩ | ⟨_, hx6, _⟩ | ⟨_, _, hx0⟩
      · subst hj; exact ⟨y, hxy, h2⟩
      · subst hx6; exact absurd (by decide) hx
      · subst hx0; exact absurd (by decide) hx
  unfold weight
  rw [Fintype.sum_prod_type]
  calc 11 * k = ∑ _j : Fin k, 11 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    _ ≤ ∑ j : Fin k, ∑ x : Fin 12, (f (j, x) : ℕ) := Finset.sum_le_sum fun j _ => h j

theorem oirNumber_chain (k : ℕ) : oirNumber (chain k) = 11 * k := by
  unfold oirNumber
  apply le_antisymm
  · exact Nat.sInf_le ⟨wit k, wit_isOIRDF k, weight_wit k⟩
  · refine le_csInf ⟨11 * k, wit k, wit_isOIRDF k, weight_wit k⟩ ?_
    rintro w ⟨f, hf, rfl⟩
    exact weight_ge hf

/-- Sanity check against the paper: `γ_oiR(H₄) = 11`. -/
theorem oirNumber_H4 : oirNumber H4 = 11 := by
  have hw : IsOIRDF H4 wv :=
    ⟨fun x h0 => ⟨3, wv_dom x h0, rfl⟩, fun x y h h0 => wv_ind x y h h0⟩
  unfold oirNumber
  apply le_antisymm
  · exact Nat.sInf_le ⟨wv, hw, wv_sum⟩
  · refine le_csInf ⟨11, wv, hw, wv_sum⟩ ?_
    rintro w ⟨f, hf, rfl⟩
    exact port_lemma f (fun x y h h0 => hf.2 x y h h0) (fun x _ h0 => hf.1 x h0)

/-! ## Order, connectivity, non-isomorphism -/

theorem card_chain (k : ℕ) : Fintype.card (Fin k × Fin 12) = 12 * k := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

theorem chain_not_iso_K3 (k : ℕ) : IsEmpty (chain k ≃g K3) :=
  ⟨fun e => by
    have h := Fintype.card_congr e.toEquiv
    rw [card_chain, Fintype.card_fin] at h
    omega⟩

theorem chain_not_iso_H4 {k : ℕ} (hk : 2 ≤ k) : IsEmpty (chain k ≃g H4) :=
  ⟨fun e => by
    have h := Fintype.card_congr e.toEquiv
    rw [card_chain, Fintype.card_fin] at h
    omega⟩

theorem h4_reach : ∀ x : Fin 12, H4.Reachable 0 x := by
  have r : ∀ x y : Fin 12, h4 x y = true → H4.Reachable x y :=
    fun x y h => (show H4.Adj x y from h).reachable
  intro x
  fin_cases x
  · exact Reachable.refl _
  · exact r 0 1 (by decide)
  · exact r 0 2 (by decide)
  · exact (r 0 1 (by decide)).trans (r 1 3 (by decide))
  · exact (r 0 2 (by decide)).trans (r 2 4 (by decide))
  · exact ((r 0 1 (by decide)).trans (r 1 3 (by decide))).trans (r 3 5 (by decide))
  · exact r 0 6 (by decide)
  · exact (r 0 6 (by decide)).trans (r 6 7 (by decide))
  · exact ((r 0 6 (by decide)).trans (r 6 7 (by decide))).trans (r 7 8 (by decide))
  · exact (r 0 2 (by decide)).trans (r 2 9 (by decide))
  · exact ((r 0 1 (by decide)).trans (r 1 3 (by decide))).trans (r 3 10 (by decide))
  · exact ((r 0 6 (by decide)).trans (r 6 7 (by decide))).trans (r 7 11 (by decide))

/-- Copy `j` of `H₄` inside `chain k`. -/
def copyHom (k : ℕ) (j : Fin k) : H4 →g chain k where
  toFun x := (j, x)
  map_rel' h := Or.inl ⟨rfl, h⟩

theorem chain_reach_copy {k : ℕ} (j : Fin k) (x : Fin 12) :
    (chain k).Reachable (j, 0) (j, x) :=
  (h4_reach x).map (copyHom k j)

theorem chain_reach_base {k : ℕ} (hk : 0 < k) :
    ∀ n (hn : n < k), (chain k).Reachable (⟨0, hk⟩, 0) (⟨n, hn⟩, 0)
  | 0, _ => Reachable.refl _
  | n + 1, hn => by
    have h1 := chain_reach_base hk n (by omega)
    have h2 := chain_reach_copy (⟨n, by omega⟩ : Fin k) 6
    have h3 : (chain k).Adj (⟨n, by omega⟩, 6) (⟨n + 1, hn⟩, 0) :=
      Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    exact (h1.trans h2).trans h3.reachable

theorem chain_connected {k : ℕ} (hk : 1 ≤ k) : (chain k).Connected := by
  have hk' : 0 < k := hk
  have : Nonempty (Fin k × Fin 12) := ⟨(⟨0, hk'⟩, 0)⟩
  have hb : ∀ p : Fin k × Fin 12, (chain k).Reachable (⟨0, hk'⟩, 0) p := fun ⟨j, x⟩ =>
    (chain_reach_base hk' j.val j.isLt).trans (chain_reach_copy j x)
  exact ⟨fun u v => (hb u).symm.trans (hb v)⟩

/-! ## Cactus structure -/

/-- A function preserved along every edge of a walk is constant on its support. -/
theorem support_const {W β : Type*} {G : SimpleGraph W} (L : W → β) {a b : W}
    (p : G.Walk a b) (hE : ∀ x y, s(x, y) ∈ p.edges → L x = L y) :
    ∀ z ∈ p.support, L z = L a := by
  induction p with
  | nil =>
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
  | @cons u v w h q ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    have huv : L u = L v := hE u v (by simp)
    rcases hz with rfl | hz
    · rfl
    · rw [ih (fun x y hxy => hE x y (by simp [hxy])) z hz]
      exact huv.symm

/-- An edge `s(u, v)` that is the only edge leaving a vertex set `φ` lies on no cycle. -/
theorem not_mem_cycle_of_cut {W : Type*} {G : SimpleGraph W} (φ : W → Prop) {u v : W}
    (hu : φ u) (hv : ¬ φ v)
    (hcut : ∀ a b, G.Adj a b → φ a → ¬ φ b → s(a, b) = s(u, v))
    {w : W} (c : G.Walk w w) (hc : c.IsCycle) : s(u, v) ∉ c.edges := by
  have hb : G.IsBridge s(u, v) := by
    rw [isBridge_iff]
    intro hr
    have key : ∀ a b, (G.deleteEdges {s(u, v)}).Adj a b → (φ a ↔ φ b) := by
      intro a b hab
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
      obtain ⟨hab, hne⟩ := hab
      constructor
      · intro ha
        by_contra hb
        exact hne (hcut a b hab ha hb)
      · intro hb
        by_contra ha
        apply hne
        rw [Sym2.eq_swap]
        exact hcut b a hab.symm hb ha
    have walk_iff : ∀ {a b : W} (q : (G.deleteEdges {s(u, v)}).Walk a b), φ a ↔ φ b := by
      intro a b q
      induction q with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (key _ _ h).trans ih
    obtain ⟨p⟩ := hr
    exact hv ((walk_iff p).1 hu)
  exact hb.notMem_edges_of_isCycle hc

/-- Triangle label of a vertex of `chain k`. -/
def label {k : ℕ} (p : Fin k × Fin 12) : Fin k × Fin 4 := (p.1, lab p.2)

theorem pendant_not_mem {k : ℕ} (j : Fin k) (i : Fin 4) (hi : i ≠ 0) {w : Fin k × Fin 12}
    (c : (chain k).Walk w w) (hc : c.IsCycle) : s((j, bv i), (j, av i)) ∉ c.edges := by
  refine not_mem_cycle_of_cut (fun r => r.1 = j ∧ lab r.2 = i) ⟨rfl, lab_bv i hi⟩
    (fun h => hi (h.2.symm.trans (lab_av i))) ?_ c hc
  rintro ⟨ja, xa⟩ ⟨jb, xb⟩ hab ha hnb
  obtain ⟨hja, hxa⟩ : ja = j ∧ lab xa = i := ha
  have hnb' : ¬ (jb = j ∧ lab xb = i) := hnb
  change chainAdj k (ja, xa) (jb, xb) at hab
  simp only [chainAdj] at hab
  rcases hab with ⟨hj, hxy⟩ | ⟨_, hx, _⟩ | ⟨_, _, hx⟩
  · subst hja hj hxa
    obtain ⟨h1, h2⟩ := local_cross xa xb hxy hi (fun h => hnb' ⟨rfl, h⟩)
    rw [← h1, ← h2]
  · subst hx
    exact absurd (hxa.symm.trans (by decide : lab 6 = 0)) hi
  · subst hx
    exact absurd (hxa.symm.trans (by decide : lab 0 = 0)) hi

theorem copy_not_mem {k : ℕ} (j₁ j₂ : Fin k) (hj : j₁.val + 1 = j₂.val) {w : Fin k × Fin 12}
    (c : (chain k).Walk w w) (hc : c.IsCycle) : s((j₁, 6), (j₂, 0)) ∉ c.edges := by
  rw [Sym2.eq_swap]
  refine not_mem_cycle_of_cut (fun r => j₂.val ≤ r.1.val)
    (show j₂.val ≤ j₂.val from le_refl _)
    (fun h => by have h' : j₂.val ≤ j₁.val := h; omega) ?_ c hc
  rintro ⟨ja, xa⟩ ⟨jb, xb⟩ hab ha hnb
  have ha' : j₂.val ≤ ja.val := ha
  have hnb' : ¬ j₂.val ≤ jb.val := hnb
  change chainAdj k (ja, xa) (jb, xb) at hab
  simp only [chainAdj] at hab
  rcases hab with ⟨hj', _⟩ | ⟨h1, _, _⟩ | ⟨h1, hxb, hxa⟩
  · subst hj'
    exact absurd ha' hnb'
  · omega
  · subst hxb hxa
    have e1 : jb = j₁ := Fin.ext (by omega)
    have e2 : ja = j₂ := Fin.ext (by omega)
    rw [e1, e2]

/-- Every edge on a cycle of `chain k` joins two vertices of the same triangle. -/
theorem edge_label {k : ℕ} {p q : Fin k × Fin 12} (hadj : (chain k).Adj p q)
    {w : Fin k × Fin 12} (c : (chain k).Walk w w) (hc : c.IsCycle) (he : s(p, q) ∈ c.edges) :
    label p = label q := by
  obtain ⟨j₁, x⟩ := p
  obtain ⟨j₂, y⟩ := q
  change chainAdj k (j₁, x) (j₂, y) at hadj
  simp only [chainAdj] at hadj
  rcases hadj with ⟨hj, hxy⟩ | ⟨hj, hx, hy⟩ | ⟨hj, hy, hx⟩
  · subst hj
    by_contra hne
    have hl : lab x ≠ lab y := fun h => hne (by simp [label, h])
    by_cases hx0 : lab x = 0
    · have hy0 : lab y ≠ 0 := fun h => hl (hx0.trans h.symm)
      obtain ⟨h1, h2⟩ := local_cross y x (by rw [h4_symm]; exact hxy) hy0 hl
      apply pendant_not_mem j₁ (lab y) hy0 c hc
      rw [← h1, ← h2, Sym2.eq_swap]
      exact he
    · obtain ⟨h1, h2⟩ := local_cross x y hxy hx0 (fun h => hl h.symm)
      apply pendant_not_mem j₁ (lab x) hx0 c hc
      rw [← h1, ← h2]
      exact he
  · subst hx hy
    exact absurd he (copy_not_mem j₁ j₂ hj c hc)
  · subst hx hy
    exact (copy_not_mem j₂ j₁ hj c hc (by rw [Sym2.eq_swap]; exact he)).elim

theorem cycle_label {k : ℕ} {w : Fin k × Fin 12} (c : (chain k).Walk w w) (hc : c.IsCycle) :
    ∀ z ∈ c.support, label z = label w :=
  support_const label c (fun _ _ hxy => edge_label (c.adj_of_mem_edges hxy) c hc hxy)

/-- Vertices of the triangle with label `l`. -/
def triV {k : ℕ} (l : Fin k × Fin 4) : Finset (Fin k × Fin 12) :=
  {(l.1, t1 l.2), (l.1, t2 l.2), (l.1, t3 l.2)}

/-- Edges of the triangle with label `l`. -/
def triE {k : ℕ} (l : Fin k × Fin 4) : Finset (Sym2 (Fin k × Fin 12)) :=
  {s((l.1, t1 l.2), (l.1, t2 l.2)), s((l.1, t1 l.2), (l.1, t3 l.2)),
    s((l.1, t2 l.2), (l.1, t3 l.2))}

theorem mem_triV {k : ℕ} (j : Fin k) (x : Fin 12) : (j, x) ∈ triV (j, lab x) := by
  simp only [triV]
  rcases lab_t x with h | h | h <;> rw [← h] <;> simp

theorem mem_triV_of_label {k : ℕ} {z : Fin k × Fin 12} {l : Fin k × Fin 4}
    (h : label z = l) : z ∈ triV l := by
  obtain ⟨j, x⟩ := z
  rw [← h]
  exact mem_triV j x

theorem mem_triE {k : ℕ} {l : Fin k × Fin 4} {p q : Fin k × Fin 12} (hp : p ∈ triV l)
    (hq : q ∈ triV l) (hpq : p ≠ q) : s(p, q) ∈ triE l := by
  simp only [triV, Finset.mem_insert, Finset.mem_singleton] at hp hq
  simp only [triE, Finset.mem_insert, Finset.mem_singleton]
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    simp at hpq ⊢

/-- The edge set of any cycle of `chain k` is the edge set of one triangle. -/
theorem cycle_edges {k : ℕ} {w : Fin k × Fin 12} (c : (chain k).Walk w w) (hc : c.IsCycle) :
    c.edges.toFinset = triE (label w) := by
  have hsub : c.edges.toFinset ⊆ triE (label w) := by
    intro e he
    rw [List.mem_toFinset] at he
    cases e with
    | h p q =>
      exact mem_triE (mem_triV_of_label (cycle_label c hc p (c.fst_mem_support_of_mem_edges he)))
        (mem_triV_of_label (cycle_label c hc q (c.snd_mem_support_of_mem_edges he)))
        (c.adj_of_mem_edges he).ne
  apply Finset.eq_of_subset_of_card_le hsub
  rw [List.toFinset_card_of_nodup hc.edges_nodup, c.length_edges]
  have h3 : (triE (label w)).card ≤ 3 := by
    unfold triE
    exact Finset.card_le_three
  exact h3.trans hc.three_le_length

theorem chain_isCactus (k : ℕ) : IsCactus (chain k) := by
  rintro u v c d hc hd ⟨e, hec, hed⟩
  have key : label u = label v := by
    cases e with
    | h p q =>
      exact (cycle_label c hc p (c.fst_mem_support_of_mem_edges hec)).symm.trans
        (cycle_label d hd p (d.fst_mem_support_of_mem_edges hed))
  ext e
  change e ∈ c.edges ↔ e ∈ d.edges
  rw [← List.mem_toFinset, ← List.mem_toFinset, cycle_edges c hc, cycle_edges d hd, key]

/-! ## Main results -/

/-- For every `k ≥ 2`, `chain k` is a connected cactus of order `12k`, not isomorphic to `K₃`
or `H₄`, with `γ_oiR = 11k = 11n/12`. -/
theorem chain_counterexample {k : ℕ} (hk : 2 ≤ k) :
    (chain k).Connected ∧ IsCactus (chain k) ∧ IsEmpty (chain k ≃g K3) ∧
      IsEmpty (chain k ≃g H4) ∧ Fintype.card (Fin k × Fin 12) = 12 * k ∧
      oirNumber (chain k) = 11 * k ∧
      12 * oirNumber (chain k) = 11 * Fintype.card (Fin k × Fin 12) :=
  ⟨chain_connected (by omega), chain_isCactus k, chain_not_iso_K3 k, chain_not_iso_H4 hk,
    card_chain k, oirNumber_chain k, by rw [oirNumber_chain, card_chain]; ring⟩

/-- Smallest counterexample: `n = 24`, `γ_oiR = 22`. -/
theorem smallest_counterexample :
    Fintype.card (Fin 2 × Fin 12) = 24 ∧ oirNumber (chain 2) = 22 ∧
      12 * oirNumber (chain 2) = 11 * Fintype.card (Fin 2 × Fin 12) ∧
      IsEmpty (chain 2 ≃g H4) := by
  refine ⟨by rw [card_chain], by rw [oirNumber_chain], ?_, chain_not_iso_H4 le_rfl⟩
  rw [oirNumber_chain, card_chain]

/-- The equality characterization of Conjecture 6.1 fails, even for connected cacti. -/
theorem not_equalityClause : ¬ EqualityClause := by
  intro h
  obtain ⟨hc, hcac, hK, hH, -, -, heq⟩ := chain_counterexample (k := 2) le_rfl
  obtain ⟨e⟩ := h _ (chain 2) hc hcac hK heq
  exact hH.false e

/-- Conjecture 6.1 as stated is false. -/
theorem not_conjecture61 : ¬ Conjecture61 :=
  fun h => not_equalityClause (conjecture61_imp_equalityClause h)

end JafariRadCactusOIRoman
