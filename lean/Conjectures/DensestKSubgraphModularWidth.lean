import Mathlib

/-!
# Densest `k`-Subgraph is W[1]-hard parameterized by modular-width

Lean formalization of the combinatorial core of the reduction from `d`-regular Partitioned
Subgraph Isomorphism (PSI) to Densest `k`-Subgraph (DkS) on graphs obtained by one substitution
of threshold graphs into a quotient graph with `(d + 2) q + 4` vertices
(Dagstuhl Seminar 23331, arXiv:2310.11812, Section 6.3, Open Question 1).

Edge counts are handled through `pairCount`, the number of ordered adjacent pairs, which is twice
the number of edges of the induced subgraph (`two_mul_edgeCount`).
-/

namespace DensestKSubgraphModularWidth

open Finset

/-! ## Edge counts -/

section PairCount

variable {α : Type*}

/-- Number of ordered pairs `(x, y) ∈ S × S` with `R x y`. -/
def pairCount (R : α → α → Prop) [DecidableRel R] (S : Finset α) : ℕ :=
  ∑ x ∈ S, #(S.filter (R x))

theorem pairCount_mono (R : α → α → Prop) [DecidableRel R] {S T : Finset α} (h : S ⊆ T) :
    pairCount R S ≤ pairCount R T := by
  unfold pairCount
  calc ∑ x ∈ S, #(S.filter (R x)) ≤ ∑ x ∈ S, #(T.filter (R x)) :=
        sum_le_sum fun x _ => card_le_card (filter_subset_filter _ h)
    _ ≤ ∑ x ∈ T, #(T.filter (R x)) := sum_le_sum_of_subset h

theorem pairCount_insert (R : α → α → Prop) [DecidableRel R] [DecidableEq α]
    (hsymm : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x) {u : α} {A : Finset α} (hu : u ∉ A) :
    pairCount R (insert u A) = pairCount R A + 2 * #(A.filter (R u)) := by
  have key : ∀ x ∈ A, #((insert u A).filter (R x)) = #(A.filter (R x)) +
      if R u x then 1 else 0 := by
    intro x _
    rw [filter_insert]
    by_cases h : R u x
    · rw [if_pos (hsymm _ _ h), if_pos h,
        card_insert_of_notMem fun h' => hu (mem_filter.1 h').1]
    · rw [if_neg fun h' => h (hsymm _ _ h'), if_neg h, add_zero]
  unfold pairCount
  rw [sum_insert hu, filter_insert, if_neg (hirr u), sum_congr rfl key, sum_add_distrib]
  simp only [card_filter]
  omega

theorem pairCount_map {β : Type*} (R : β → β → Prop) [DecidableRel R] (f : α ↪ β)
    (S : Finset α) : pairCount R (S.map f) = pairCount (fun x y => R (f x) (f y)) S := by
  unfold pairCount
  rw [sum_map]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_map, card_map]
  rfl

end PairCount

/-- Number of edges of the induced subgraph `G[S]`. -/
noncomputable def edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical exact #(G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S)

theorem two_mul_card_edges_inside {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (t : Finset (Sym2 V))
    (ht : ∀ e, e ∈ t ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S) :
    2 * #t = pairCount G.Adj S := by
  have hP : pairCount G.Adj S = #((S ×ˢ S).filter fun x => G.Adj x.1 x.2) := by
    unfold pairCount
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
  have fiber : ∀ e ∈ t, #(((S ×ˢ S).filter fun x => G.Adj x.1 x.2).filter
      fun x => s(x.1, x.2) = e) = 2 := by
    intro e he
    rw [ht] at he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨hab, hS⟩ := he
      rw [SimpleGraph.mem_edgeSet] at hab
      have ha : a ∈ S := hS a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := hS b (Sym2.mem_mk_right a b)
      have hfib : (((S ×ˢ S).filter fun x => G.Adj x.1 x.2).filter
          fun x => s(x.1, x.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq,
          Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩
          exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨ha, hb⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfib, card_pair_eq_two_iff]
      intro h
      exact G.ne_of_adj hab (Prod.mk.inj h).1
  rw [hP, card_eq_sum_card_fiberwise (f := fun x : V × V => s(x.1, x.2)) (t := t),
    sum_const_nat fiber, mul_comm]
  intro x hx
  rw [mem_coe, mem_filter, mem_product] at hx
  show s(x.1, x.2) ∈ (t : Set (Sym2 V))
  rw [mem_coe, ht]
  refine ⟨(SimpleGraph.mem_edgeSet G).2 hx.2, fun v hv => ?_⟩
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  exacts [hx.1.1, hx.1.2]

/-- `2 |E(G[S])|` is the number of ordered adjacent pairs inside `S`. -/
theorem two_mul_edgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : 2 * edgeCount G S = pairCount G.Adj S := by
  unfold edgeCount
  exact two_mul_card_edges_inside G S _ fun e => by simp [SimpleGraph.mem_edgeFinset]

/-- The decision version of Densest `k`-Subgraph: some set of at most `k` vertices induces at
least `T` edges. -/
def DkS {V : Type*} [Fintype V] (G : SimpleGraph V) (k T : ℕ) : Prop :=
  ∃ S : Finset V, #S ≤ k ∧ T ≤ edgeCount G S

/-! ## Graph operations (O2)–(O4) and modular-width -/

/-- Disjoint union (`c = False`, operation O2) or complete join (`c = True`, operation O3). -/
def glue (c : Prop) {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) :
    SimpleGraph (α ⊕ β) where
  Adj x y := match x, y with
    | .inl a, .inl b => G₁.Adj a b
    | .inr a, .inr b => G₂.Adj a b
    | .inl _, .inr _ => c
    | .inr _, .inl _ => c
  symm := ⟨by
    rintro (a | a) (b | b) h
    exacts [(G₁.adj_comm a b).1 h, h, h, (G₂.adj_comm a b).1 h]⟩
  loopless := ⟨by
    rintro (a | a) h
    exacts [G₁.irrefl h, G₂.irrefl h]⟩

/-- Substitution (operation O4) of the graphs `G i` for the vertices `i` of `H`. -/
def substGraph {ι : Type*} (H : SimpleGraph ι) {β : ι → Type*} (G : ∀ i, SimpleGraph (β i)) :
    SimpleGraph (Σ i, β i) where
  Adj a b := H.Adj a.1 b.1 ∨ ∃ h : a.1 = b.1, (G b.1).Adj (h ▸ a.2) b.2
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ (h | ⟨h, hxy⟩)
    · exact Or.inl ((H.adj_comm _ _).1 h)
    · obtain rfl : i = j := h
      exact Or.inr ⟨rfl, ((G i).adj_comm _ _).1 hxy⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ (h | ⟨_, h⟩)
    · exact H.irrefl h
    · exact (G i).irrefl h⟩

section Subst

variable {ι : Type*} (H : SimpleGraph ι) {β : ι → Type*} (G : ∀ i, SimpleGraph (β i))

theorem substGraph_adj_same {i : ι} {x y : β i} :
    (substGraph H G).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (G i).Adj x y :=
  ⟨fun h => h.elim (fun h => absurd h H.irrefl) fun ⟨_, h⟩ => h, fun h => Or.inr ⟨rfl, h⟩⟩

theorem substGraph_adj_ne {i j : ι} (hij : i ≠ j) {x : β i} {y : β j} :
    (substGraph H G).Adj ⟨i, x⟩ ⟨j, y⟩ ↔ H.Adj i j :=
  ⟨fun h => h.elim id fun ⟨h, _⟩ => absurd h hij, Or.inl⟩

end Subst

/-- Parse trees built from operations (O1) introduce, (O2) union, (O3) join and
(O4) substitution into a graph on `Fin r`. -/
inductive ModTree : Type
  | introduce : ModTree
  | union : ModTree → ModTree → ModTree
  | join : ModTree → ModTree → ModTree
  | substitute (r : ℕ) (H : SimpleGraph (Fin r)) (children : Fin r → ModTree) : ModTree

namespace ModTree

/-- Vertex type of the graph produced by a parse tree. -/
def Vert : ModTree → Type
  | introduce => Unit
  | union a b => Vert a ⊕ Vert b
  | join a b => Vert a ⊕ Vert b
  | substitute r _ c => Σ i : Fin r, Vert (c i)

/-- The graph produced by a parse tree. -/
def graph : (t : ModTree) → SimpleGraph t.Vert
  | introduce => ⊥
  | union a b => glue False (graph a) (graph b)
  | join a b => glue True (graph a) (graph b)
  | substitute _ H c => substGraph H fun i => graph (c i)

/-- Width: the largest quotient graph used in a substitution node. -/
def width : ModTree → ℕ
  | introduce => 0
  | union a b => max (width a) (width b)
  | join a b => max (width a) (width b)
  | substitute r _ c => max r (Finset.univ.sup fun i => width (c i))

/-- Parse trees using only (O1)–(O3). -/
def IsCograph : ModTree → Prop
  | introduce => True
  | union a b => IsCograph a ∧ IsCograph b
  | join a b => IsCograph a ∧ IsCograph b
  | substitute _ _ _ => False

theorem width_eq_zero_of_isCograph : ∀ t : ModTree, t.IsCograph → t.width = 0
  | introduce, _ => rfl
  | union a b, ⟨ha, hb⟩ => by
    simp [width, width_eq_zero_of_isCograph a ha, width_eq_zero_of_isCograph b hb]
  | join a b, ⟨ha, hb⟩ => by
    simp [width, width_eq_zero_of_isCograph a ha, width_eq_zero_of_isCograph b hb]
  | substitute _ _ _, h => h.elim

end ModTree

/-- `G` has modular-width at most `w`: some parse tree of width at most `w` produces a graph
isomorphic to `G`. -/
def HasModularWidthAtMost {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ t : ModTree, t.width ≤ w ∧ Nonempty (t.graph ≃g G)

/-- `G` is produced, up to isomorphism, by operations (O1)–(O3) only. -/
def IsCographRealizable {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ t : ModTree, t.IsCograph ∧ Nonempty (t.graph ≃g G)

theorem hasModularWidthAtMost_of_isCographRealizable {V : Type} {G : SimpleGraph V}
    (h : IsCographRealizable G) (w : ℕ) : HasModularWidthAtMost G w := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, by rw [ModTree.width_eq_zero_of_isCograph t ht]; exact Nat.zero_le w, e⟩

/-- Isomorphic graphs glue to isomorphic graphs. -/
def glueCongr (c : Prop) {α α' β β' : Type*} {G₁ : SimpleGraph α} {G₁' : SimpleGraph α'}
    {G₂ : SimpleGraph β} {G₂' : SimpleGraph β'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    glue c G₁ G₂ ≃g glue c G₁' G₂' where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro (a | a) (b | b)
    exacts [e₁.map_adj_iff, Iff.rfl, Iff.rfl, e₂.map_adj_iff]

/-- Removing a vertex `x` that is adjacent to all (`c = True`) or none (`c = False`) of the other
vertices of `X` splits `G[X]` as a join or a union. -/
theorem peel {V : Type} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) (x : V) (hx : x ∈ X)
    (c : Prop) (hc : ∀ y ∈ X, y ≠ x → (G.Adj x y ↔ c)) :
    Nonempty (glue c (⊥ : SimpleGraph Unit) (G.induce ((X.erase x : Finset V) : Set V)) ≃g
      G.induce (X : Set V)) := by
  have hmem : ∀ w : ((X.erase x : Finset V) : Set V), (w : V) ≠ x ∧ (w : V) ∈ X := fun w =>
    mem_erase.1 (mem_coe.1 w.2)
  refine ⟨⟨⟨fun v => match v with
      | .inl _ => ⟨x, mem_coe.2 hx⟩
      | .inr w => ⟨w.1, mem_coe.2 (hmem w).2⟩,
    fun v => if h : (v : V) = x then .inl () else
      .inr ⟨v.1, mem_coe.2 (mem_erase.2 ⟨h, mem_coe.1 v.2⟩)⟩, ?_, ?_⟩, ?_⟩⟩
  · rintro (⟨⟩ | w)
    · simp
    · simp [(hmem w).1]
  · intro v
    by_cases h : (v : V) = x
    · simp only [h, dite_true]
      exact Subtype.ext h.symm
    · simp [h]
  · rintro (⟨⟩ | w) (⟨⟩ | w')
    · exact ⟨fun h => (G.irrefl h).elim, fun h => h.elim⟩
    · exact hc w'.1 (hmem w').2 (hmem w').1
    · exact (G.adj_comm _ _).trans (hc w.1 (hmem w).2 (hmem w).1)
    · exact Iff.rfl

theorem induce_singleton_iso {V : Type} (G : SimpleGraph V) (x : V) :
    Nonempty ((⊥ : SimpleGraph Unit) ≃g G.induce (({x} : Finset V) : Set V)) :=
  ⟨⟨⟨fun _ => ⟨x, by simp⟩, fun _ => (), fun _ => rfl, fun v => Subtype.ext (by
      have := v.2
      simp only [coe_singleton, Set.mem_singleton_iff] at this
      exact this.symm)⟩, fun {_ _} => ⟨fun h => (G.irrefl h).elim, fun h => h.elim⟩⟩⟩

/-- A graph in which every nonempty vertex set contains a vertex adjacent to all or none of the
others is produced by (O1)–(O3) on every nonempty vertex set. -/
theorem isCographRealizable_induce {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (hP : ∀ X : Finset V, X.Nonempty →
      ∃ x ∈ X, (∀ y ∈ X, y ≠ x → G.Adj x y) ∨ ∀ y ∈ X, ¬ G.Adj x y) :
    ∀ X : Finset V, X.Nonempty → IsCographRealizable (G.induce (X : Set V)) := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hX
    obtain ⟨x, hx, hdom⟩ := hP X hX
    by_cases he : (X.erase x).Nonempty
    · obtain ⟨t, ht, ⟨e⟩⟩ := ih (X.erase x) (erase_ssubset hx) he
      rcases hdom with hdom | hiso
      · obtain ⟨φ⟩ := peel G X x hx True fun y hy hyx => iff_true_intro (hdom y hy hyx)
        exact ⟨.join .introduce t, ⟨trivial, ht⟩,
          ⟨(glueCongr True (SimpleGraph.Iso.refl) e).trans φ⟩⟩
      · obtain ⟨φ⟩ := peel G X x hx False fun y hy _ => iff_false_intro (hiso y hy)
        exact ⟨.union .introduce t, ⟨trivial, ht⟩,
          ⟨(glueCongr False (SimpleGraph.Iso.refl) e).trans φ⟩⟩
    · have hX1 : X = {x} := by
        rcases (erase_eq_empty_iff X x).1 (not_nonempty_iff_eq_empty.1 he) with h | h
        · exact absurd hx (h ▸ notMem_empty x)
        · exact h
      subst hX1
      obtain ⟨φ⟩ := induce_singleton_iso G x
      exact ⟨.introduce, trivial, ⟨φ⟩⟩

/-! ## Threshold graphs (Lemma 3) -/

/-- Adjacency of the threshold graph `T(L; d)` on labels: labels `< L` form the clique
`U = {u_1, …, u_L}` and label `L + t` is the vertex `v_{t+1}` of the independent set, adjacent to
`u_1, …, u_{d t}`. -/
def thrAdj (L : ℕ) (d : ℕ → ℕ) (x y : ℕ) : Prop :=
  x ≠ y ∧ ((x < L ∧ y < L) ∨ (x < L ∧ L ≤ y ∧ x < d (y - L)) ∨ (y < L ∧ L ≤ x ∧ y < d (x - L)))

instance (L : ℕ) (d : ℕ → ℕ) : DecidableRel (thrAdj L d) := fun x y => by
  unfold thrAdj
  infer_instance

/-- The threshold graph `T(L; d_1, …, d_N)` on `Fin (L + N)`. -/
def thresholdGraph (L N : ℕ) (d : ℕ → ℕ) : SimpleGraph (Fin (L + N)) where
  Adj x y := thrAdj L d x y
  symm := ⟨fun x y h => by unfold thrAdj at *; omega⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (L N : ℕ) (d : ℕ → ℕ) : DecidableRel (thresholdGraph L N d).Adj :=
  fun x y => inferInstanceAs (Decidable (thrAdj L d x y))

theorem threshold_peel_vertex (L N : ℕ) (d : ℕ → ℕ) (X : Finset (Fin (L + N))) (hX : X.Nonempty) :
    ∃ x ∈ X, (∀ y ∈ X, y ≠ x → (thresholdGraph L N d).Adj x y) ∨
      ∀ y ∈ X, ¬ (thresholdGraph L N d).Adj x y := by
  by_cases hU : ∃ z ∈ X, (z : ℕ) < L
  · obtain ⟨x, hx, hmin⟩ := (X.filter fun z : Fin (L + N) => (z : ℕ) < L).exists_min_image
      (fun z : Fin (L + N) => (z : ℕ)) (by
        obtain ⟨z, hz, hzL⟩ := hU
        exact ⟨z, mem_filter.2 ⟨hz, hzL⟩⟩)
    rw [mem_filter] at hx
    by_cases hdom : ∀ y ∈ X, y ≠ x → (thresholdGraph L N d).Adj x y
    · exact ⟨x, hx.1, Or.inl hdom⟩
    · obtain ⟨y, hy, hyx, hnadj⟩ : ∃ y ∈ X, y ≠ x ∧ ¬ (thresholdGraph L N d).Adj x y := by
        by_contra hc
        exact hdom fun y hy hyx => by_contra fun hn => hc ⟨y, hy, hyx, hn⟩
      refine ⟨y, hy, Or.inr fun z hz hadj => ?_⟩
      have hyx' : (y : ℕ) ≠ x := fun h => hyx (Fin.ext h)
      change thrAdj L d y z at hadj
      change ¬ thrAdj L d x y at hnadj
      unfold thrAdj at hadj hnadj
      by_cases hzL : (z : ℕ) < L
      · have := hmin z (mem_filter.2 ⟨hz, hzL⟩)
        omega
      · omega
  · have hU' : ∀ z ∈ X, L ≤ (z : ℕ) := fun z hz => not_lt.1 fun h => hU ⟨z, hz, h⟩
    obtain ⟨x, hx⟩ := hX
    refine ⟨x, hx, Or.inr fun y hy hadj => ?_⟩
    change thrAdj L d x y at hadj
    unfold thrAdj at hadj
    have := hU' x hx
    have := hU' y hy
    omega

/-- **Lemma 3.** Every threshold graph is produced by (O1)–(O3) alone. -/
theorem threshold_isCographRealizable (L N : ℕ) (d : ℕ → ℕ) (h : 0 < L + N) :
    IsCographRealizable (thresholdGraph L N d) := by
  obtain ⟨t, ht, ⟨e⟩⟩ := isCographRealizable_induce _ (threshold_peel_vertex L N d) univ
    (univ_nonempty_iff.2 ⟨⟨0, h⟩⟩)
  refine ⟨t, ht, ⟨e.trans ?_⟩⟩
  rw [coe_univ]
  exact (thresholdGraph L N d).induceUnivIso

/-- **Lemma 3** (modular-width form): threshold graphs have modular-width at most `2`. -/
theorem threshold_modularWidth_le_two (L N : ℕ) (d : ℕ → ℕ) (h : 0 < L + N) :
    HasModularWidthAtMost (thresholdGraph L N d) 2 :=
  hasModularWidthAtMost_of_isCographRealizable (threshold_isCographRealizable L N d h) 2

/-! ## Lemma 1: at most `k` versus exactly `k` vertices -/

theorem edgeCount_mono {V : Type*} [Fintype V] (G : SimpleGraph V) {S T : Finset V}
    (h : S ⊆ T) : edgeCount G S ≤ edgeCount G T := by
  classical
  have h1 := two_mul_edgeCount G S
  have h2 := two_mul_edgeCount G T
  have h3 := pairCount_mono G.Adj h
  omega

/-- **Lemma 1.** For `k ≤ |V(G)|`, a set of at most `k` vertices with at least `T` edges exists
iff a set of exactly `k` vertices with at least `T` edges exists. -/
theorem dks_iff_exists_card_eq {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (T : ℕ) :
    DkS G k T ↔ ∃ S : Finset V, #S = k ∧ T ≤ edgeCount G S := by
  constructor
  · rintro ⟨S, hS, hT⟩
    obtain ⟨S', hSS', -, hcard⟩ :=
      exists_subsuperset_card_eq (subset_univ S) hS (by rwa [card_univ])
    exact ⟨S', hcard, hT.trans (edgeCount_mono G hSS')⟩
  · rintro ⟨S, hS, hT⟩
    exact ⟨S, hS.le, hT⟩

/-! ## Lemma 4: the densest-`s`-subgraph function of a threshold graph -/

/-- Twice the maximum number of edges induced by `s` vertices of `T(L; d)`. -/
def thrVal (L : ℕ) (d : ℕ → ℕ) (s : ℕ) : ℕ :=
  if s ≤ L then s * (s - 1) else L * (L - 1) + 2 * ∑ t ∈ range (s - L), d t

theorem thrVal_eq (L : ℕ) (d : ℕ → ℕ) (s : ℕ) :
    thrVal L d s =
      2 * (if s ≤ L then s.choose 2 else L.choose 2 + ∑ t ∈ range (s - L), d t) := by
  have h2 : ∀ m : ℕ, m * (m - 1) = 2 * m.choose 2 := fun m => by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  unfold thrVal
  split_ifs
  · exact h2 s
  · rw [h2 L]
    ring

theorem thrVal_add (L : ℕ) (d : ℕ → ℕ) (τ : ℕ) :
    thrVal L d (L + τ) = L * (L - 1) + 2 * ∑ t ∈ range τ, d t := by
  unfold thrVal
  split_ifs with h
  · have hτ : τ = 0 := by omega
    subst hτ
    simp
  · rw [Nat.add_sub_cancel_left]

theorem pairCount_thrAdj (L : ℕ) (d : ℕ → ℕ) (Z : Finset ℕ) :
    pairCount (thrAdj L d) Z = #(Z.filter (· < L)) * (#(Z.filter (· < L)) - 1) +
      2 * ∑ y ∈ Z.filter (fun y => ¬ y < L), #((Z.filter (· < L)).filter (· < d (y - L))) := by
  have hA : ∀ x ∈ Z.filter (· < L), #(Z.filter (thrAdj L d x)) =
      (#(Z.filter (· < L)) - 1) +
        #((Z.filter fun y => ¬ y < L).filter fun y => x < d (y - L)) := by
    intro x hx
    rw [mem_filter] at hx
    rw [← card_filter_add_card_filter_not (s := Z.filter (thrAdj L d x)) (· < L),
      ← card_erase_of_mem (mem_filter.2 hx)]
    congr 1
    · congr 1
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨hyZ, hxy, _⟩, hyL⟩
        exact ⟨Ne.symm hxy, hyZ, hyL⟩
      · rintro ⟨hyx, hyZ, hyL⟩
        exact ⟨⟨hyZ, Ne.symm hyx, Or.inl ⟨hx.2, hyL⟩⟩, hyL⟩
    · congr 1
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hyZ, hadj⟩, hyL⟩
        refine ⟨⟨hyZ, hyL⟩, ?_⟩
        unfold thrAdj at hadj
        omega
      · rintro ⟨⟨hyZ, hyL⟩, hd⟩
        refine ⟨⟨hyZ, ?_⟩, hyL⟩
        have := hx.2
        unfold thrAdj
        omega
  have hB : ∀ y ∈ Z.filter (fun y => ¬ y < L), #(Z.filter (thrAdj L d y)) =
      #((Z.filter (· < L)).filter (· < d (y - L))) := by
    intro y hy
    rw [mem_filter] at hy
    congr 1
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨hzZ, hadj⟩
      unfold thrAdj at hadj
      exact ⟨⟨hzZ, by omega⟩, by omega⟩
    · rintro ⟨⟨hzZ, hzL⟩, hd⟩
      refine ⟨hzZ, ?_⟩
      have := hy.2
      unfold thrAdj
      omega
  have hswap : ∑ x ∈ Z.filter (· < L),
      #((Z.filter fun y => ¬ y < L).filter fun y => x < d (y - L)) =
      ∑ y ∈ Z.filter (fun y => ¬ y < L), #((Z.filter (· < L)).filter (· < d (y - L))) := by
    simp only [card_filter]
    exact sum_comm
  unfold pairCount
  rw [← sum_filter_add_sum_filter_not Z (· < L), sum_congr rfl hA, sum_congr rfl hB,
    sum_add_distrib, sum_const, smul_eq_mul, hswap]
  ring

theorem sum_le_sum_range_card (f : ℕ → ℕ) (hf : Antitone f) (Z : Finset ℕ) :
    ∑ z ∈ Z, f z ≤ ∑ t ∈ range #Z, f t := by
  induction Z using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [sum_insert has, card_insert_of_notMem has, sum_range_succ]
    have hcard : #s ≤ a :=
      (card_le_card fun x hx => mem_range.2 (ha x hx)).trans (card_range a).le
    have := hf hcard
    omega

theorem phi_le_thrVal (L : ℕ) (d : ℕ → ℕ) (hdL : ∀ t, d t ≤ L) :
    ∀ b a, a ≤ L → a * (a - 1) + 2 * ∑ t ∈ range b, min a (d t) ≤ thrVal L d (a + b) := by
  intro b
  induction b with
  | zero =>
    intro a ha
    simp [thrVal, ha]
  | succ b ih =>
    intro a ha
    by_cases hlt : a < L
    · have h1 := ih (a + 1) hlt
      rw [show a + 1 + b = a + (b + 1) by omega] at h1
      have h2 : ∑ t ∈ range b, min a (d t) ≤ ∑ t ∈ range b, min (a + 1) (d t) :=
        sum_le_sum fun t _ => min_le_min_right _ (Nat.le_succ a)
      have h3 : min a (d b) ≤ a := min_le_left _ _
      have h4 : a * (a - 1) + 2 * a = (a + 1) * (a + 1 - 1) := by
        cases a with
        | zero => rfl
        | succ a =>
          simp only [Nat.add_sub_cancel]
          ring
      rw [sum_range_succ]
      omega
    · have haL : a = L := le_antisymm ha (not_lt.1 hlt)
      have hsum : ∑ t ∈ range (b + 1), min a (d t) = ∑ t ∈ range (b + 1), d t :=
        sum_congr rfl fun t _ => min_eq_right (by rw [haL]; exact hdL t)
      rw [hsum]
      apply le_of_eq
      unfold thrVal
      rw [if_neg (by omega), haL, Nat.add_sub_cancel_left]

theorem pairCount_thrAdj_le (L : ℕ) (d : ℕ → ℕ) (hd : Antitone d) (hdL : ∀ t, d t ≤ L)
    (Z : Finset ℕ) : pairCount (thrAdj L d) Z ≤ thrVal L d #Z := by
  rw [pairCount_thrAdj]
  have hZ := card_filter_add_card_filter_not (s := Z) (· < L)
  have haL : #(Z.filter (· < L)) ≤ L :=
    (card_le_card fun x hx => mem_range.2 (mem_filter.1 hx).2).trans (card_range L).le
  have hinj : Set.InjOn (fun y => y - L) ((Z.filter fun y => ¬ y < L : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    rw [mem_coe, mem_filter] at hx hy
    have hxy' : x - L = y - L := hxy
    omega
  have hstep : ∑ y ∈ Z.filter (fun y => ¬ y < L), #((Z.filter (· < L)).filter (· < d (y - L))) ≤
      ∑ t ∈ range #(Z.filter fun y => ¬ y < L), min #(Z.filter (· < L)) (d t) := by
    calc _ ≤ ∑ y ∈ Z.filter (fun y => ¬ y < L), min #(Z.filter (· < L)) (d (y - L)) :=
          sum_le_sum fun y _ => le_min (card_filter_le _ _)
            ((card_le_card fun x hx => mem_range.2 (mem_filter.1 hx).2).trans
              (card_range _).le)
      _ = ∑ t ∈ (Z.filter fun y => ¬ y < L).image (fun y => y - L),
            min #(Z.filter (· < L)) (d t) :=
          (sum_image (f := fun t => min #(Z.filter (· < L)) (d t)) hinj).symm
      _ ≤ ∑ t ∈ range #((Z.filter fun y => ¬ y < L).image (fun y => y - L)),
            min #(Z.filter (· < L)) (d t) :=
          sum_le_sum_range_card _ (fun x y h => min_le_min_left _ (hd h)) _
      _ = _ := by rw [card_image_of_injOn hinj]
  have := phi_le_thrVal L d hdL #(Z.filter fun y => ¬ y < L) #(Z.filter (· < L)) haL
  rw [hZ] at this
  omega

theorem pairCount_thrAdj_range (L : ℕ) (d : ℕ → ℕ) (hdL : ∀ t, d t ≤ L) (s : ℕ) :
    pairCount (thrAdj L d) (range s) = thrVal L d s := by
  rw [pairCount_thrAdj]
  by_cases hs : s ≤ L
  · have hA : (range s).filter (· < L) = range s :=
      filter_true_of_mem fun x hx => by have := mem_range.1 hx; omega
    have hB : (range s).filter (fun y => ¬ y < L) = ∅ :=
      filter_false_of_mem fun x hx => by have := mem_range.1 hx; omega
    rw [hA, hB, sum_empty, card_range]
    simp [thrVal, hs]
  · have hA : (range s).filter (· < L) = range L := by
      ext x
      simp only [mem_filter, mem_range]
      omega
    have hB : (range s).filter (fun y => ¬ y < L) = Ico L s := by
      ext x
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hA, hB, card_range, sum_Ico_eq_sum_range]
    unfold thrVal
    rw [if_neg hs]
    congr 2
    refine sum_congr rfl fun t _ => ?_
    have hrange : (range L).filter (· < d (L + t - L)) = range (d t) := by
      ext x
      simp only [mem_filter, mem_range]
      have := hdL t
      rw [Nat.add_sub_cancel_left]
      omega
    rw [hrange, card_range]

/-- The prefix `{0, …, s - 1}` of `Fin m`. -/
def prefixFin (m s : ℕ) : Finset (Fin m) := univ.filter fun x => (x : ℕ) < s

theorem prefixFin_map (m s : ℕ) (hs : s ≤ m) :
    (prefixFin m s).map Fin.valEmbedding = range s := by
  ext x
  simp only [prefixFin, mem_map, mem_filter, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x, by omega⟩, hx, rfl⟩

theorem card_prefixFin (m s : ℕ) (hs : s ≤ m) : #(prefixFin m s) = s := by
  rw [← card_map Fin.valEmbedding, prefixFin_map m s hs, card_range]

theorem pairCount_thresholdGraph (L N : ℕ) (d : ℕ → ℕ) (T : Finset (Fin (L + N))) :
    pairCount (thresholdGraph L N d).Adj T =
      pairCount (thrAdj L d) (T.map Fin.valEmbedding) := by
  rw [pairCount_map]
  rfl

theorem pairCount_threshold_le (L N : ℕ) (d : ℕ → ℕ) (hd : Antitone d) (hdL : ∀ t, d t ≤ L)
    (T : Finset (Fin (L + N))) : pairCount (thresholdGraph L N d).Adj T ≤ thrVal L d #T := by
  rw [pairCount_thresholdGraph]
  calc _ ≤ thrVal L d #(T.map Fin.valEmbedding) := pairCount_thrAdj_le L d hd hdL _
    _ = thrVal L d #T := by rw [card_map]

theorem pairCount_threshold_prefix (L N : ℕ) (d : ℕ → ℕ) (hdL : ∀ t, d t ≤ L) (s : ℕ)
    (hs : s ≤ L + N) :
    pairCount (thresholdGraph L N d).Adj (prefixFin (L + N) s) = thrVal L d s := by
  rw [pairCount_thresholdGraph, prefixFin_map _ _ hs, pairCount_thrAdj_range L d hdL]

/-- **Lemma 4.** For a threshold graph with non-increasing slopes `d t ≤ L`, every `s`-vertex set
induces at most `thrVal L d s / 2` edges, and the prefix of length `s` attains it. -/
theorem threshold_dks_exact (L N : ℕ) (d : ℕ → ℕ) (hd : Antitone d) (hdL : ∀ t, d t ≤ L) :
    (∀ T : Finset (Fin (L + N)), 2 * edgeCount (thresholdGraph L N d) T ≤ thrVal L d #T) ∧
    ∀ s ≤ L + N, #(prefixFin (L + N) s) = s ∧
      2 * edgeCount (thresholdGraph L N d) (prefixFin (L + N) s) = thrVal L d s := by
  refine ⟨fun T => ?_, fun s hs => ⟨card_prefixFin _ _ hs, ?_⟩⟩
  · rw [two_mul_edgeCount]
    exact pairCount_threshold_le L N d hd hdL T
  · rw [two_mul_edgeCount]
    exact pairCount_threshold_prefix L N d hdL s hs

/-! ## Substitution: edge counts and modular-width -/

section Blowup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : SimpleGraph ι) [DecidableRel H.Adj]
  {n : ι → ℕ} (G : ∀ p, SimpleGraph (Fin (n p))) [∀ p, DecidableRel (G p).Adj]

/-- The part of `S` lying in module `p`. -/
def part (S : Finset (Σ p, Fin (n p))) (p : ι) : Finset (Fin (n p)) :=
  univ.filter fun x => (⟨p, x⟩ : Σ p, Fin (n p)) ∈ S

theorem sigma_part (S : Finset (Σ p, Fin (n p))) : univ.sigma (part S) = S := by
  ext ⟨p, x⟩
  simp [part]

theorem card_eq_sum_part (S : Finset (Σ p, Fin (n p))) : #S = ∑ p, #(part S p) := by
  have h := congrArg Finset.card (sigma_part S)
  rw [card_sigma] at h
  exact h.symm

/-- Twice the number of edges of a blow-up whose modules contribute `g p (s p)`. -/
def blowupVal (g : ι → ℕ → ℕ) (s : ι → ℕ) : ℕ :=
  ∑ p, g p (s p) + ∑ p, ∑ p', if H.Adj p p' then s p * s p' else 0

theorem pairCount_substGraph_sigma [DecidableRel (substGraph H G).Adj]
    (T : ∀ p, Finset (Fin (n p))) :
    pairCount (substGraph H G).Adj (univ.sigma T) =
      ∑ p, pairCount (G p).Adj (T p) +
        ∑ p, ∑ p', if H.Adj p p' then #(T p) * #(T p') else 0 := by
  have inner : ∀ p (x : Fin (n p)), #((univ.sigma T).filter ((substGraph H G).Adj ⟨p, x⟩)) =
      #((T p).filter ((G p).Adj x)) + ∑ p', if H.Adj p p' then #(T p') else 0 := by
    intro p x
    have hp' : ∀ p', ∑ y ∈ T p', (if (substGraph H G).Adj ⟨p, x⟩ ⟨p', y⟩ then 1 else 0) =
        (if p = p' then #((T p).filter ((G p).Adj x)) else 0) +
          if H.Adj p p' then #(T p') else 0 := by
      intro p'
      by_cases hpp : p = p'
      · subst hpp
        rw [if_pos rfl, if_neg H.irrefl, add_zero, card_filter]
        exact sum_congr rfl fun y _ => if_congr (substGraph_adj_same H G) rfl rfl
      · rw [if_neg hpp, zero_add,
          sum_congr rfl fun y _ => if_congr (substGraph_adj_ne H G hpp) rfl rfl]
        split_ifs <;> simp
    rw [card_filter, sum_sigma, sum_congr rfl fun p' _ => hp' p', sum_add_distrib, sum_ite_eq,
      if_pos (mem_univ p)]
  unfold pairCount
  rw [sum_sigma]
  calc ∑ p, ∑ x ∈ T p, #((univ.sigma T).filter ((substGraph H G).Adj ⟨p, x⟩))
      = ∑ p, (∑ x ∈ T p, #((T p).filter ((G p).Adj x)) +
          #(T p) * ∑ p', if H.Adj p p' then #(T p') else 0) := by
        refine sum_congr rfl fun p _ => ?_
        rw [sum_congr rfl fun x _ => inner p x, sum_add_distrib, sum_const, smul_eq_mul]
    _ = _ := by
        rw [sum_add_distrib]
        congr 1
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun p' _ => ?_
        split_ifs <;> simp

theorem pairCount_substGraph_le [DecidableRel (substGraph H G).Adj] (g : ι → ℕ → ℕ)
    (hg : ∀ p (T : Finset (Fin (n p))), pairCount (G p).Adj T ≤ g p #T)
    (S : Finset (Σ p, Fin (n p))) :
    pairCount (substGraph H G).Adj S ≤ blowupVal H g fun p => #(part S p) := by
  have h := pairCount_substGraph_sigma H G (part S)
  rw [sigma_part S] at h
  rw [h]
  unfold blowupVal
  exact Nat.add_le_add_right (sum_le_sum fun p _ => hg p _) _

theorem pairCount_substGraph_prefix [DecidableRel (substGraph H G).Adj] (g : ι → ℕ → ℕ)
    (s : ι → ℕ) (hs : ∀ p, s p ≤ n p)
    (hg : ∀ p, pairCount (G p).Adj (prefixFin (n p) (s p)) = g p (s p)) :
    pairCount (substGraph H G).Adj (univ.sigma fun p => prefixFin (n p) (s p)) =
        blowupVal H g s ∧
      #(univ.sigma fun p => prefixFin (n p) (s p)) = ∑ p, s p := by
  have hc : ∀ p, #(prefixFin (n p) (s p)) = s p := fun p => card_prefixFin _ _ (hs p)
  refine ⟨?_, ?_⟩
  · rw [pairCount_substGraph_sigma]
    unfold blowupVal
    simp only [hg, hc]
  · rw [card_sigma]
    exact sum_congr rfl fun p _ => hc p

end Blowup

/-- Isomorphic modules give isomorphic substitutions. -/
def substCongrRight {ι : Type*} (H : SimpleGraph ι) {β β' : ι → Type*}
    {G : ∀ i, SimpleGraph (β i)} {G' : ∀ i, SimpleGraph (β' i)} (e : ∀ i, G i ≃g G' i) :
    substGraph H G ≃g substGraph H G' where
  toEquiv := Equiv.sigmaCongrRight fun i => (e i).toEquiv
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst hij
      exact (substGraph_adj_same H G').trans
        ((e _).map_adj_iff.trans (substGraph_adj_same H G).symm)
    · exact (substGraph_adj_ne H G' hij).trans (substGraph_adj_ne H G hij).symm

/-- Re-indexing the quotient graph of a substitution along an equivalence. -/
def substReindex {ι ι' : Type*} (e : ι' ≃ ι) (H : SimpleGraph ι) {β : ι → Type*}
    (G : ∀ i, SimpleGraph (β i)) :
    substGraph (H.comap e) (fun i' => G (e i')) ≃g substGraph H G where
  toEquiv := Equiv.sigmaCongrLeft e
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst hij
      show (substGraph H G).Adj ⟨e i, x⟩ ⟨e i, y⟩ ↔
        (substGraph (H.comap e) fun i' => G (e i')).Adj ⟨i, x⟩ ⟨i, y⟩
      rw [substGraph_adj_same, substGraph_adj_same]
    · exact (substGraph_adj_ne H G (e.injective.ne hij)).trans
        (substGraph_adj_ne (H.comap e) (fun i' => G (e i')) hij).symm

/-- One substitution of cographs into a quotient graph on `ι` has modular-width at most
`|ι|`. -/
theorem substGraph_hasModularWidthAtMost {ι : Type} [Fintype ι] (H : SimpleGraph ι)
    {β : ι → Type} (G : ∀ i, SimpleGraph (β i)) (hG : ∀ i, IsCographRealizable (G i)) :
    HasModularWidthAtMost (substGraph H G) (Fintype.card ι) := by
  choose t ht e using hG
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨.substitute (Fintype.card ι) (H.comap eqv) fun i => t (eqv i), ?_, ⟨?_⟩⟩
  · show max _ _ ≤ _
    exact max_le le_rfl ((Finset.sup_le fun i _ =>
      (ModTree.width_eq_zero_of_isCograph _ (ht _)).le).trans (Nat.zero_le _))
  · exact (substCongrRight (H.comap eqv) fun i => (e (eqv i)).some).trans
      (substReindex eqv H G)

/-! ## Lemma 2: explicit even Sidon encoding -/

/-- The code `a(t) = 2 (2 p t + (t² mod p))`. -/
def sidonCode (p t : ℕ) : ℕ := 2 * (2 * p * t + t ^ 2 % p)

theorem sidonCode_even (p t : ℕ) : Even (sidonCode p t) := even_two_mul _

theorem sidonCode_bounds (p t : ℕ) (hp : 0 < p) (ht : 1 ≤ t) (htp : t < p) :
    2 ≤ sidonCode p t ∧ sidonCode p t ≤ 4 * p ^ 2 := by
  have hr := Nat.mod_lt (t ^ 2) hp
  unfold sidonCode
  constructor
  · have : 1 ≤ p * t := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have h1 : 2 * p * t = 2 * (p * t) := by ring
    omega
  · have h := Nat.mul_le_mul_left p (show t + 1 ≤ p by omega)
    nlinarith

/-- **Lemma 2** (Sidon property). For an odd prime `p` and `t₁, …, t₄ < p`,
`a(t₁) + a(t₂) = a(t₃) + a(t₄)` forces `{t₁, t₂} = {t₃, t₄}`. -/
theorem sidonCode_sidon {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {t₁ t₂ t₃ t₄ : ℕ}
    (h₁ : t₁ < p) (h₃ : t₃ < p) (h₄ : t₄ < p)
    (h : sidonCode p t₁ + sidonCode p t₂ = sidonCode p t₃ + sidonCode p t₄) :
    (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  unfold sidonCode at h
  have hr1 := Nat.mod_lt (t₁ ^ 2) hp0
  have hr2 := Nat.mod_lt (t₂ ^ 2) hp0
  have hr3 := Nat.mod_lt (t₃ ^ 2) hp0
  have hr4 := Nat.mod_lt (t₄ ^ 2) hp0
  have h' : (t₁ ^ 2 % p + t₂ ^ 2 % p) + 2 * p * (t₁ + t₂) =
      (t₃ ^ 2 % p + t₄ ^ 2 % p) + 2 * p * (t₃ + t₄) := by linarith
  have hA : t₁ + t₂ = t₃ + t₄ := by
    have e1 : ((t₁ ^ 2 % p + t₂ ^ 2 % p) + 2 * p * (t₁ + t₂)) / (2 * p) = t₁ + t₂ := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2 * p), Nat.div_eq_of_lt (by omega),
        zero_add]
    have e2 : ((t₃ ^ 2 % p + t₄ ^ 2 % p) + 2 * p * (t₃ + t₄)) / (2 * p) = t₃ + t₄ := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2 * p), Nat.div_eq_of_lt (by omega),
        zero_add]
    rw [← e1, ← e2, h']
  have hR : t₁ ^ 2 % p + t₂ ^ 2 % p = t₃ ^ 2 % p + t₄ ^ 2 % p := by
    rw [hA] at h'
    exact Nat.add_right_cancel h'
  have hsum : (t₁ : ZMod p) + t₂ = t₃ + t₄ := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hA
  have hsq : (t₁ : ZMod p) ^ 2 + t₂ ^ 2 = t₃ ^ 2 + t₄ ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hR
    push_cast [ZMod.natCast_mod] at this
    exact this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h0')
  have hprod : (t₁ : ZMod p) * t₂ = t₃ * t₄ := by
    have : (2 : ZMod p) * (t₁ * t₂) = 2 * (t₃ * t₄) := by
      linear_combination ((t₁ : ZMod p) + t₂ + t₃ + t₄) * hsum - hsq
    exact mul_left_cancel₀ h2 this
  have hfac : ((t₁ : ZMod p) - t₃) * ((t₁ : ZMod p) - t₄) = 0 := by
    linear_combination (t₁ : ZMod p) * hsum - hprod
  have hcast : ∀ a b : ℕ, a < p → b < p → (a : ZMod p) = b → a = b := by
    intro a b ha hb hab
    have := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  rcases mul_eq_zero.1 hfac with h13 | h14
  · have := hcast _ _ h₁ h₃ (sub_eq_zero.1 h13)
    left
    omega
  · have := hcast _ _ h₁ h₄ (sub_eq_zero.1 h14)
    right
    omega

/-! ## Lemma 5: chord-interpolation slopes -/

/-- Last element of `l`, or `a` if `l` is empty. -/
def lastOr : List ℕ → ℕ → ℕ
  | [], a => a
  | b :: l, _ => lastOr l b

/-- Slopes after the peak `p`, following the list `l` of later peaks. -/
def chordTail (K κ : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], _ => 0
  | p, a :: l, t => if t < a then K - κ * (p + a) / 2 else chordTail K κ a l t

/-- The slope sequence `d_1, d_2, …` (indexed from `0`) for the peak list `l`. -/
def chordSlope (K κ : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, t => if t < a then K + 1 - κ * a / 2 else chordTail K κ a l t

theorem half_cast (K κ x : ℕ) (hx : Even x) (hle : κ * x ≤ 2 * K) :
    2 * ((K - κ * x / 2 : ℕ) : ℤ) = 2 * (K : ℤ) - κ * x := by
  have h2 : 2 * (κ * x / 2) = κ * x := Nat.mul_div_cancel' (hx.mul_left κ).two_dvd
  have h3 : κ * x / 2 ≤ K := by omega
  generalize κ * x / 2 = h at h2 h3 ⊢
  rw [Nat.cast_sub h3]
  have h2' : (2 : ℤ) * h = κ * (x : ℤ) := by exact_mod_cast h2
  linarith

theorem chordTail_le (K κ : ℕ) : ∀ (l : List ℕ) (p t : ℕ), chordTail K κ p l t ≤ K
  | [], _, _ => Nat.zero_le _
  | a :: l, p, t => by
    show (if t < a then K - κ * (p + a) / 2 else chordTail K κ a l t) ≤ K
    split_ifs
    · exact Nat.sub_le _ _
    · exact chordTail_le K κ l a t

theorem chordSlope_le (K κ : ℕ) (l : List ℕ) (t : ℕ) : chordSlope K κ l t ≤ K + 1 := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l =>
    show (if t < a then K + 1 - κ * a / 2 else chordTail K κ a l t) ≤ K + 1
    split_ifs
    · exact Nat.sub_le _ _
    · exact (chordTail_le K κ l a t).trans (Nat.le_succ K)

theorem chordTail_le_head (K κ : ℕ) : ∀ (l : List ℕ) (p a t : ℕ), p ≤ a →
    (a :: l).Pairwise (· < ·) → chordTail K κ p (a :: l) t ≤ K - κ * (p + a) / 2
  | [], p, a, t, _, _ => by
    show (if t < a then K - κ * (p + a) / 2 else chordTail K κ a [] t) ≤ _
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  | b :: l, p, a, t, hpa, hl => by
    show (if t < a then K - κ * (p + a) / 2 else chordTail K κ a (b :: l) t) ≤ _
    have hab : a < b := (List.pairwise_cons.1 hl).1 b (List.mem_cons_self ..)
    split_ifs
    · exact le_rfl
    · exact (chordTail_le_head K κ l a b t hab.le hl.of_cons).trans
        (Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.mul_le_mul_left κ (by omega))) K)

theorem chordTail_antitone (K κ : ℕ) : ∀ (l : List ℕ) (p : ℕ), (∀ x ∈ l, p ≤ x) →
    l.Pairwise (· < ·) → Antitone (chordTail K κ p l)
  | [], _, _, _ => fun _ _ _ => le_rfl
  | a :: l, p, hp, hl => by
    intro t t' htt'
    show (if t' < a then K - κ * (p + a) / 2 else chordTail K κ a l t') ≤
      (if t < a then K - κ * (p + a) / 2 else chordTail K κ a l t)
    have hpa : p ≤ a := hp a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ l, a ≤ x := fun x hx => ((List.pairwise_cons.1 hl).1 x hx).le
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · cases l with
      | nil => exact Nat.zero_le _
      | cons b l =>
        have hab : a ≤ b := hrest b (List.mem_cons_self ..)
        exact (chordTail_le_head K κ l a b t' hab hl.of_cons).trans
          (Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.mul_le_mul_left κ (by omega))) K)
    · exact chordTail_antitone K κ l a hrest hl.of_cons htt'

theorem chordSlope_antitone (K κ a : ℕ) (l : List ℕ) (hl : (a :: l).Pairwise (· < ·)) :
    Antitone (chordSlope K κ (a :: l)) := by
  intro t t' htt'
  show (if t' < a then K + 1 - κ * a / 2 else chordTail K κ a l t') ≤
    (if t < a then K + 1 - κ * a / 2 else chordTail K κ a l t)
  have hrest : ∀ x ∈ l, a ≤ x := fun x hx => ((List.pairwise_cons.1 hl).1 x hx).le
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · cases l with
    | nil => exact Nat.zero_le _
    | cons b l =>
      have hab : a ≤ b := hrest b (List.mem_cons_self ..)
      have hdiv : κ * a / 2 ≤ κ * (a + b) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left κ (by omega))
      have := chordTail_le_head K κ l a b t' hab hl.of_cons
      omega
  · exact chordTail_antitone K κ l a hrest hl.of_cons htt'

/-- Doubled residual of a tail block relative to its starting peak `p`. -/
def tailE (K κ p : ℕ) (l : List ℕ) (τ : ℕ) : ℤ :=
  2 * ((∑ t ∈ Ico p τ, chordTail K κ p l t : ℕ) : ℤ) + κ * ((τ : ℤ) ^ 2 - (p : ℤ) ^ 2) -
    2 * (K : ℤ) * ((τ : ℤ) - p)

theorem tailE_spec (N κ : ℕ) (hκ : 1 ≤ κ) : ∀ (l : List ℕ) (p : ℕ), Even p → p ≤ N →
    (∀ x ∈ l, p < x) → l.Pairwise (· < ·) → (∀ x ∈ l, Even x ∧ x ≤ N) →
    ∀ τ, p ≤ τ → τ ≤ lastOr l p →
      tailE (κ * N + 2) κ p l τ ≤ 0 ∧ (tailE (κ * N + 2) κ p l τ = 0 ↔ τ = p ∨ τ ∈ l)
  | [], p, _, _, _, _, _, τ, h1, h2 => by
    have hτ : τ = p := le_antisymm h2 h1
    subst hτ
    simp [tailE]
  | a :: l, p, hpe, hpN, hpl, hl, hlN, τ, h1, h2 => by
    have hpa : p < a := hpl a (List.mem_cons_self ..)
    have hae : Even a := (hlN a (List.mem_cons_self ..)).1
    have haN : a ≤ N := (hlN a (List.mem_cons_self ..)).2
    have hrest : ∀ x ∈ l, a < x := (List.pairwise_cons.1 hl).1
    have hle : κ * (p + a) ≤ 2 * (κ * N + 2) := by
      have h := Nat.mul_le_mul_left κ (show p + a ≤ 2 * N by omega)
      have h' : κ * (2 * N) = 2 * (κ * N) := by ring
      omega
    have hc := half_cast (κ * N + 2) κ (p + a) (hpe.add hae) hle
    push_cast at hc
    have hslope : ∀ t, t < a → chordTail (κ * N + 2) κ p (a :: l) t =
        κ * N + 2 - κ * (p + a) / 2 := fun t ht => if_pos ht
    by_cases hτa : τ ≤ a
    · have hsum : ∑ t ∈ Ico p τ, chordTail (κ * N + 2) κ p (a :: l) t =
          (τ - p) * (κ * N + 2 - κ * (p + a) / 2) := by
        rw [sum_congr rfl fun t ht => hslope t (by rw [mem_Ico] at ht; omega), sum_const,
          Nat.card_Ico, smul_eq_mul]
      have hE : tailE (κ * N + 2) κ p (a :: l) τ = κ * ((τ : ℤ) - p) * ((τ : ℤ) - a) := by
        unfold tailE
        rw [hsum]
        push_cast [Nat.cast_sub h1]
        linear_combination ((τ : ℤ) - p) * hc
      have hτp : (0 : ℤ) ≤ (τ : ℤ) - p := sub_nonneg.2 (by exact_mod_cast h1)
      have hτa' : (τ : ℤ) - a ≤ 0 := sub_nonpos.2 (by exact_mod_cast hτa)
      rw [hE]
      refine ⟨mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg κ) hτp) hτa', ?_⟩
      have hκ0 : (κ : ℤ) ≠ 0 := by exact_mod_cast (show κ ≠ 0 by omega)
      rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, Nat.cast_inj, Nat.cast_inj,
        List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact absurd h hκ0
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact absurd (hrest τ h) (by omega)
    · have haτ : a < τ := not_le.1 hτa
      have hsplit : ∑ t ∈ Ico p τ, chordTail (κ * N + 2) κ p (a :: l) t =
          (a - p) * (κ * N + 2 - κ * (p + a) / 2) +
            ∑ t ∈ Ico a τ, chordTail (κ * N + 2) κ a l t := by
        rw [← sum_Ico_consecutive _ hpa.le haτ.le]
        congr 1
        · rw [sum_congr rfl fun t ht => hslope t (by rw [mem_Ico] at ht; omega), sum_const,
            Nat.card_Ico, smul_eq_mul]
        · refine sum_congr rfl fun t ht => ?_
          rw [mem_Ico] at ht
          exact if_neg (by omega)
      have ih := tailE_spec N κ hκ l a hae haN hrest hl.of_cons
        (fun x hx => hlN x (List.mem_cons_of_mem _ hx)) τ haτ.le h2
      have hEq : tailE (κ * N + 2) κ p (a :: l) τ = tailE (κ * N + 2) κ a l τ := by
        unfold tailE
        rw [hsplit]
        push_cast [Nat.cast_sub hpa.le]
        linear_combination ((a : ℤ) - p) * hc
      rw [hEq]
      refine ⟨ih.1, ?_⟩
      rw [ih.2, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · omega
        · exact Or.inl h
        · exact Or.inr h

/-- Doubled residual `2 Σ_{t<τ} d_t + κ τ² − 2 K τ` of the full slope sequence. -/
def fullE (K κ : ℕ) (l : List ℕ) (τ : ℕ) : ℤ :=
  2 * ((∑ t ∈ range τ, chordSlope K κ l t : ℕ) : ℤ) + κ * (τ : ℤ) ^ 2 - 2 * (K : ℤ) * τ

theorem fullE_spec (N κ : ℕ) (hκ : 1 ≤ κ) (a : ℕ) (l : List ℕ)
    (hl : (a :: l).Pairwise (· < ·)) (hlN : ∀ x ∈ a :: l, Even x ∧ x ≤ N) (τ : ℕ)
    (hτ : τ ≤ lastOr l a) :
    fullE (κ * N + 2) κ (a :: l) τ ≤ 2 * a ∧
      (fullE (κ * N + 2) κ (a :: l) τ = 2 * a ↔ τ ∈ a :: l) := by
  have hae : Even a := (hlN a (List.mem_cons_self ..)).1
  have haN : a ≤ N := (hlN a (List.mem_cons_self ..)).2
  have hrest : ∀ x ∈ l, a < x := (List.pairwise_cons.1 hl).1
  have hle : κ * a ≤ 2 * (κ * N + 2 + 1) := by
    have := Nat.mul_le_mul_left κ haN
    omega
  have hc := half_cast (κ * N + 2 + 1) κ a hae hle
  push_cast at hc
  have hslope : ∀ t, t < a → chordSlope (κ * N + 2) κ (a :: l) t =
      κ * N + 2 + 1 - κ * a / 2 := fun t ht => if_pos ht
  by_cases hτa : τ ≤ a
  · have hsum : ∑ t ∈ range τ, chordSlope (κ * N + 2) κ (a :: l) t =
        τ * (κ * N + 2 + 1 - κ * a / 2) := by
      rw [sum_congr rfl fun t ht => hslope t (by rw [mem_range] at ht; omega), sum_const,
        card_range, smul_eq_mul]
    have hE : 2 * (a : ℤ) - fullE (κ * N + 2) κ (a :: l) τ =
        ((a : ℤ) - τ) * (2 + κ * τ) := by
      unfold fullE
      rw [hsum]
      push_cast
      linear_combination (-(τ : ℤ)) * hc
    have h1 : (0 : ℤ) ≤ (a : ℤ) - τ := sub_nonneg.2 (by exact_mod_cast hτa)
    have h2 : (0 : ℤ) < 2 + κ * τ := by positivity
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro hEq
      have : ((a : ℤ) - τ) * (2 + κ * τ) = 0 := by rw [← hE, hEq, sub_self]
      rcases mul_eq_zero.1 this with h | h
      · have : τ = a := by exact_mod_cast (sub_eq_zero.1 h).symm
        rw [this]
        exact List.mem_cons_self ..
      · exact absurd h h2.ne'
    · intro hmem
      rcases List.mem_cons.1 hmem with h | h
      · subst h
        linarith
      · exact absurd (hrest τ h) (by omega)
  · have haτ : a < τ := not_le.1 hτa
    have hsplit : ∑ t ∈ range τ, chordSlope (κ * N + 2) κ (a :: l) t =
        a * (κ * N + 2 + 1 - κ * a / 2) + ∑ t ∈ Ico a τ, chordTail (κ * N + 2) κ a l t := by
      rw [← sum_range_add_sum_Ico _ haτ.le]
      congr 1
      · rw [sum_congr rfl fun t ht => hslope t (mem_range.1 ht), sum_const, card_range,
          smul_eq_mul]
      · refine sum_congr rfl fun t ht => ?_
        rw [mem_Ico] at ht
        exact if_neg (by omega)
    have ht := tailE_spec N κ hκ l a hae haN hrest hl.of_cons
      (fun x hx => hlN x (List.mem_cons_of_mem _ hx)) τ haτ.le hτ
    have hEq : fullE (κ * N + 2) κ (a :: l) τ = 2 * a + tailE (κ * N + 2) κ a l τ := by
      unfold fullE tailE
      rw [hsplit]
      push_cast
      linear_combination (a : ℤ) * hc
    rw [hEq]
    refine ⟨by linarith [ht.1], ?_⟩
    rw [List.mem_cons, ← ht.2]
    constructor <;> intro h <;> linarith

theorem le_lastOr_of_pairwise : ∀ (a : ℕ) (l : List ℕ), (a :: l).Pairwise (· < ·) →
    ∀ x ∈ a :: l, x ≤ lastOr l a
  | a, [], _, x, hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | a, b :: l, hl, x, hx => by
    have hab : a < b := (List.pairwise_cons.1 hl).1 b (List.mem_cons_self ..)
    have ih := le_lastOr_of_pairwise b l hl.of_cons
    show x ≤ lastOr l b
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hab.le.trans (ih _ (List.mem_cons_self ..))
    · exact ih x hx

theorem lastOr_mem : ∀ (a : ℕ) (l : List ℕ), lastOr l a ∈ a :: l
  | _, [] => List.mem_cons_self ..
  | a, b :: l => List.mem_cons_of_mem a (lastOr_mem b l)

theorem sort_eq_cons (S : Finset ℕ) (hS : S.Nonempty) :
    ∃ a l, S.sort = a :: l ∧ (a :: l).Pairwise (· < ·) ∧ ∀ x, x ∈ S ↔ x ∈ a :: l := by
  obtain ⟨a, l, h⟩ : ∃ a l, Finset.sort S (· ≤ ·) = a :: l := by
    cases h : Finset.sort S (· ≤ ·) with
    | nil =>
      have := congrArg List.length h
      rw [length_sort] at this
      exact absurd (card_eq_zero.1 this) hS.ne_empty
    | cons a l => exact ⟨a, l, rfl⟩
  refine ⟨a, l, h, ?_, fun x => by rw [← h, mem_sort]⟩
  have hp := (pairwise_sort S (· ≤ ·)).and (sort_nodup S (· ≤ ·))
  rw [h] at hp
  exact hp.imp fun hxy => lt_of_le_of_ne hxy.1 hxy.2

/-- Doubled residual `2 R(s) = 2 f_T(s) + κ s² − 2 B s` of a module. -/
def residual (L : ℕ) (d : ℕ → ℕ) (κ B : ℕ) (s : ℕ) : ℤ :=
  (thrVal L d s : ℤ) + κ * (s : ℤ) ^ 2 - 2 * B * s

/-- **Lemma 5.** For the chord-interpolation slopes of the peak list `a :: l` (even, at most `N`,
first peak `a ≥ 1`), the residual on `[L - slack, L + max]` is maximal exactly at the peaks
`L + a'`, `a' ∈ a :: l`. -/
theorem chord_residual (N κ L slack B : ℕ) (hκ : 1 ≤ κ)
    (hL : (κ + 1) * slack + κ * N + 3 ≤ L) (hB : B = κ * L + κ * N + 2)
    (a : ℕ) (l : List ℕ) (hl : (a :: l).Pairwise (· < ·)) (hlN : ∀ x ∈ a :: l, Even x ∧ x ≤ N)
    (ha : 1 ≤ a) (s : ℕ) (hs1 : L ≤ s + slack) (hs2 : s ≤ L + lastOr l a) :
    residual L (chordSlope (κ * N + 2) κ (a :: l)) κ B s ≤
        residual L (chordSlope (κ * N + 2) κ (a :: l)) κ B (L + a) ∧
      (residual L (chordSlope (κ * N + 2) κ (a :: l)) κ B s =
          residual L (chordSlope (κ * N + 2) κ (a :: l)) κ B (L + a) ↔
        L ≤ s ∧ s - L ∈ a :: l) := by
  have hL1 : 1 ≤ L := by nlinarith
  have hbase : ∀ τ, residual L (chordSlope (κ * N + 2) κ (a :: l)) κ B (L + τ) =
      (L : ℤ) * ((L : ℤ) - 1) + κ * (L : ℤ) ^ 2 - 2 * B * L +
        fullE (κ * N + 2) κ (a :: l) τ := by
    intro τ
    unfold residual fullE
    rw [thrVal_add, hB]
    push_cast [Nat.cast_sub hL1]
    ring
  have haTop : a ≤ lastOr l a := le_lastOr_of_pairwise a l hl a (List.mem_cons_self ..)
  have hpeak : residual L (chordSlope (κ * N + 2) κ (a :: l)) κ B (L + a) =
      (L : ℤ) * ((L : ℤ) - 1) + κ * (L : ℤ) ^ 2 - 2 * B * L + 2 * a := by
    rw [hbase, ((fullE_spec N κ hκ a l hl hlN a haTop).2.2 (List.mem_cons_self ..))]
  by_cases hsL : L ≤ s
  · obtain ⟨τ, rfl⟩ : ∃ τ, s = L + τ := ⟨s - L, by omega⟩
    have hτ : τ ≤ lastOr l a := by omega
    have hspec := fullE_spec N κ hκ a l hl hlN τ hτ
    rw [hbase, hpeak, Nat.add_sub_cancel_left]
    refine ⟨by linarith [hspec.1], ?_⟩
    rw [← hspec.2]
    constructor
    · intro h
      exact ⟨Nat.le_add_right L τ, by linarith⟩
    · rintro ⟨-, h⟩
      linarith
  · have hsL' : s < L := not_le.1 hsL
    have hs1' : 1 ≤ s := by nlinarith
    have hres : residual L (chordSlope (κ * N + 2) κ (a :: l)) κ B s =
        (s : ℤ) * ((s : ℤ) - 1) + κ * (s : ℤ) ^ 2 - 2 * B * s := by
      unfold residual thrVal
      rw [if_pos hsL'.le]
      push_cast [Nat.cast_sub hs1']
      ring
    have hlt : residual L (chordSlope (κ * N + 2) κ (a :: l)) κ B s <
        residual L (chordSlope (κ * N + 2) κ (a :: l)) κ B (L + a) := by
      rw [hres, hpeak, hB]
      push_cast
      have hLz : ((κ : ℤ) + 1) * slack + κ * N + 3 ≤ L := by exact_mod_cast hL
      have hsz : (L : ℤ) ≤ s + slack := by exact_mod_cast hs1
      have hsLz : (s : ℤ) < L := by exact_mod_cast hsL'
      have haz : (1 : ℤ) ≤ a := by exact_mod_cast ha
      have hκz : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
      have hκs : (0 : ℤ) ≤ (κ : ℤ) * ((s : ℤ) + slack - L) := mul_nonneg hκz (by linarith)
      have hκsl : (0 : ℤ) ≤ (κ : ℤ) * slack := mul_nonneg hκz (Nat.cast_nonneg _)
      have hbr : (0 : ℤ) ≤ (L : ℤ) + s - 5 + κ * ((s : ℤ) - L) - 2 * κ * N := by nlinarith
      have hprod : (0 : ℤ) ≤
          ((L : ℤ) - s) * ((L : ℤ) + s - 5 + κ * ((s : ℤ) - L) - 2 * κ * N) :=
        mul_nonneg (by linarith) hbr
      nlinarith
    refine ⟨hlt.le, iff_of_false hlt.ne ?_⟩
    rintro ⟨h, -⟩
    exact hsL h

/-- Companion modules `T(L; 1, …, 1)` (`κ = 0`, `B = 1`): the residual is constant on
`[L, L + N]` and strictly smaller on `[L - slack, L)`. -/
theorem companion_residual (L N slack : ℕ) (hL : slack + 3 ≤ L) (s : ℕ) (hs1 : L ≤ s + slack)
    (hs2 : s ≤ L + N) :
    residual L (fun _ => 1) 0 1 s ≤ residual L (fun _ => 1) 0 1 L ∧
      (residual L (fun _ => 1) 0 1 s = residual L (fun _ => 1) 0 1 L ↔ L ≤ s) := by
  have hL1 : 1 ≤ L := by omega
  have hRL : residual L (fun _ => 1) 0 1 L = (L : ℤ) * ((L : ℤ) - 1) - 2 * L := by
    unfold residual thrVal
    rw [if_pos le_rfl]
    push_cast [Nat.cast_sub hL1]
    ring
  by_cases hsL : L ≤ s
  · obtain ⟨τ, rfl⟩ : ∃ τ, s = L + τ := ⟨s - L, by omega⟩
    have h : residual L (fun _ => 1) 0 1 (L + τ) = (L : ℤ) * ((L : ℤ) - 1) - 2 * L := by
      unfold residual
      rw [thrVal_add]
      simp only [sum_const, card_range, smul_eq_mul, mul_one]
      push_cast [Nat.cast_sub hL1]
      ring
    rw [h, hRL]
    exact ⟨le_rfl, iff_of_true rfl hsL⟩
  · have hs3 : 3 ≤ s := by omega
    have hRs : residual L (fun _ => 1) 0 1 s = (s : ℤ) * ((s : ℤ) - 1) - 2 * s := by
      unfold residual thrVal
      rw [if_pos (by omega)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ s)]
      ring
    have hlt : residual L (fun _ => 1) 0 1 s < residual L (fun _ => 1) 0 1 L := by
      rw [hRs, hRL]
      have h1 : (s : ℤ) < L := by exact_mod_cast not_le.1 hsL
      have h2 : (3 : ℤ) ≤ s := by exact_mod_cast hs3
      nlinarith [mul_pos (sub_pos.2 h1) (show (0 : ℤ) < L + s - 3 by linarith)]
    exact ⟨hlt.le, iff_of_false hlt.ne hsL⟩

/-! ## The quotient graph of the reduction -/

/-- Module labels: `X_i`, `U_i` (`i ∈ [q]`), `Y_e`, `Z_e` (`e ∈ E(F)`), and the clique modules
`W_anc`, `W_X`, `W_Y`, `W_Z`. -/
inductive Mod (q : ℕ) (E : Type) : Type
  | X (i : Fin q)
  | U (i : Fin q)
  | Y (e : E)
  | Z (e : E)
  | anc
  | wX
  | wY
  | wZ
  deriving DecidableEq

namespace Mod

variable {q : ℕ} {E : Type}

/-- Encoding of module labels as a sum type. -/
def toSum : Mod q E → ((Fin q ⊕ Fin q) ⊕ (E ⊕ E)) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))
  | X i => .inl (.inl (.inl i))
  | U i => .inl (.inl (.inr i))
  | Y e => .inl (.inr (.inl e))
  | Z e => .inl (.inr (.inr e))
  | anc => .inr (.inl (.inl ()))
  | wX => .inr (.inl (.inr ()))
  | wY => .inr (.inr (.inl ()))
  | wZ => .inr (.inr (.inr ()))

/-- Decoding of module labels from the sum type. -/
def ofSum : ((Fin q ⊕ Fin q) ⊕ (E ⊕ E)) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) → Mod q E
  | .inl (.inl (.inl i)) => X i
  | .inl (.inl (.inr i)) => U i
  | .inl (.inr (.inl e)) => Y e
  | .inl (.inr (.inr e)) => Z e
  | .inr (.inl (.inl _)) => anc
  | .inr (.inl (.inr _)) => wX
  | .inr (.inr (.inl _)) => wY
  | .inr (.inr (.inr _)) => wZ

/-- Module labels as a sum type. -/
def equivSum : Mod q E ≃ ((Fin q ⊕ Fin q) ⊕ (E ⊕ E)) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) where
  toFun := toSum
  invFun := ofSum
  left_inv p := by cases p <;> rfl
  right_inv x := by rcases x with ((i | i) | (e | e)) | ((u | u) | (u | u)) <;> rfl

instance [Fintype E] : Fintype (Mod q E) := Fintype.ofEquiv _ equivSum.symm

theorem sum_univ [Fintype E] {M : Type*} [AddCommMonoid M] (f : Mod q E → M) :
    ∑ p, f p = ∑ i, f (X i) + ∑ i, f (U i) + ∑ e, f (Y e) + ∑ e, f (Z e) + f anc + f wX +
      f wY + f wZ := by
  rw [← equivSum.symm.sum_comp f]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, equivSum, Equiv.coe_fn_symm_mk, ofSum]
  abel

theorem card_eq [Fintype E] : Fintype.card (Mod q E) = 2 * q + 2 * Fintype.card E + 4 := by
  rw [Fintype.card_congr equivSum]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  ring

end Mod

/-- Edges `{i, j}` of `F`, represented by the ordered pair with `i < j`. -/
abbrev PE {q : ℕ} (F : SimpleGraph (Fin q)) [DecidableRel F.Adj] :=
  {ij : Fin q × Fin q // ij.1 < ij.2 ∧ F.Adj ij.1 ij.2}

section EdgeSums

variable {q : ℕ} (F : SimpleGraph (Fin q)) [DecidableRel F.Adj]

theorem sum_adj_eq_sum_pe {M : Type*} [AddCommMonoid M] (g : Fin q → Fin q → M) :
    ∑ i, ∑ j, (if F.Adj i j then g i j else 0) =
      ∑ e : PE F, (g e.1.1 e.1.2 + g e.1.2 e.1.1) := by
  have h1 : ∑ e : PE F, (g e.1.1 e.1.2 + g e.1.2 e.1.1) =
      ∑ i, ∑ j, (if i < j ∧ F.Adj i j then g i j + g j i else 0) := by
    rw [← Finset.sum_subtype (univ.filter fun x : Fin q × Fin q => x.1 < x.2 ∧ F.Adj x.1 x.2)
      (fun x => by simp) (fun x => g x.1 x.2 + g x.2 x.1), sum_filter, Fintype.sum_prod_type]
  have h2 : ∀ i j, (if F.Adj i j then g i j else 0) =
      (if i < j ∧ F.Adj i j then g i j else 0) + (if j < i ∧ F.Adj j i then g i j else 0) := by
    intro i j
    by_cases hA : F.Adj i j
    · rcases lt_or_gt_of_ne (F.ne_of_adj hA) with h | h
      · rw [if_pos hA, if_pos ⟨h, hA⟩, if_neg (fun h' => lt_asymm h h'.1), add_zero]
      · rw [if_pos hA, if_neg (fun h' => lt_asymm h h'.1), if_pos ⟨h, hA.symm⟩, zero_add]
    · rw [if_neg hA, if_neg (fun h' => hA h'.2), if_neg (fun h' => hA h'.2.symm), add_zero]
  rw [h1]
  calc ∑ i, ∑ j, (if F.Adj i j then g i j else 0)
      = ∑ i, ∑ j, (if i < j ∧ F.Adj i j then g i j else 0) +
          ∑ i, ∑ j, (if j < i ∧ F.Adj j i then g i j else 0) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => h2 i j
    _ = ∑ i, ∑ j, (if i < j ∧ F.Adj i j then g i j else 0) +
          ∑ i, ∑ j, (if i < j ∧ F.Adj i j then g j i else 0) := by
        congr 1
        exact sum_comm
    _ = _ := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> simp

/-- Handshake identity over the edges of a `d`-regular graph. -/
theorem sum_pe_endpoints {d : ℕ} (hreg : F.IsRegularOfDegree d) (f : Fin q → ℤ) :
    ∑ e : PE F, (f e.1.1 + f e.1.2) = d * ∑ i, f i := by
  rw [← sum_adj_eq_sum_pe F (fun i _ => f i), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, ← SimpleGraph.neighborFinset_eq_filter,
    SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq, nsmul_eq_mul]

theorem two_mul_card_pe {d : ℕ} (hreg : F.IsRegularOfDegree d) :
    2 * Fintype.card (PE F) = d * q := by
  have h := sum_pe_endpoints F hreg (fun _ => 1)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact_mod_cast (by linarith : (2 : ℤ) * Fintype.card (PE F) = d * q)

theorem sum_ite_or_eq {M : Type*} [AddCommMonoid M] (a b : Fin q) (hab : a ≠ b)
    (f : Fin q → M) : ∑ i, (if i = a ∨ i = b then f i else 0) = f a + f b := by
  have h : ∀ i, (if i = a ∨ i = b then f i else 0) =
      (if i = a then f i else 0) + (if i = b then f i else 0) := by
    intro i
    by_cases ha : i = a
    · subst ha
      rw [if_pos (Or.inl rfl), if_pos rfl, if_neg hab, add_zero]
    · by_cases hb : i = b
      · rw [if_pos (Or.inr hb), if_neg ha, if_pos hb, zero_add]
      · rw [if_neg (fun h => h.elim ha hb), if_neg ha, if_neg hb, add_zero]
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_univ _), if_pos (mem_univ _)]

end EdgeSums

/-- Data of the reduction: the pattern graph `F`, its degree `d`, the encoding range `A`, and
the offset sets `S_{X_i} ⊆ [1, A]`, `S_{Y_e} ⊆ [1, 3A]`. -/
structure RedData where
  q : ℕ
  F : SimpleGraph (Fin q)
  decF : DecidableRel F.Adj
  d : ℕ
  A : ℕ
  SX : Fin q → Finset ℕ
  SY : @PE q F decF → Finset ℕ

namespace RedData

variable (R : RedData)

instance : DecidableRel R.F.Adj := R.decF

/-- Hypotheses under which the reduction is correct. -/
structure Valid : Prop where
  hreg : R.F.IsRegularOfDegree R.d
  hd : 1 ≤ R.d
  hA : 1 ≤ R.A
  SX_ne : ∀ i, (R.SX i).Nonempty
  SX_mem : ∀ i, ∀ x ∈ R.SX i, Even x ∧ 1 ≤ x ∧ x ≤ R.A
  SY_ne : ∀ e, (R.SY e).Nonempty
  SY_mem : ∀ e, ∀ y ∈ R.SY e, Even y ∧ 1 ≤ y ∧ y ≤ 3 * R.A

/-! ### Parameters (`N_X = A`, `N_Y = N_Z = N_U = C = C_0 = 3A`) -/

/-- Number of edges of `F`. -/
def m : ℕ := Fintype.card (PE R.F)
def C : ℕ := 3 * R.A
def slack : ℕ := R.q * (R.A + R.C) + R.m * (R.C + R.C)
def LX : ℕ := (R.d + 2) * R.slack + (R.d + 1) * R.A + 10
def LY : ℕ := 3 * R.slack + R.C + 10
def LZ : ℕ := max (2 * R.slack + 10) (R.LX - R.LY + 2 * R.slack + 10)
def LU : ℕ := R.LY + R.LZ - R.LX
def C1 : ℕ := 2 * R.LX + R.LY + R.C
def C2 : ℕ := R.LY + R.LZ + R.C
def C3 : ℕ := R.LX + R.LU + R.C
def BX : ℕ := R.d * R.LX + R.d * R.A + 2
def BY : ℕ := 1 * R.LY + 1 * R.C + 2
def QX : ℕ := R.d * R.C1 + R.C3 - R.BX
def QY : ℕ := R.C1 + R.C2 - R.BY
def QZ : ℕ := R.C2 - 1
/-- Largest element of `S_{X_i}`. -/
def topX (i : Fin R.q) : ℕ := lastOr (R.SX i).sort 0
/-- Largest element of `S_{Y_e}`. -/
def topY (e : PE R.F) : ℕ := lastOr (R.SY e).sort 0
/-- Smallest element of `S_{X_i}`. -/
def botX (i : Fin R.q) : ℕ := (R.SX i).sort.headD 0
/-- Smallest element of `S_{Y_e}`. -/
def botY (e : PE R.F) : ℕ := (R.SY e).sort.headD 0
/-- Number of vertices in the modules `X_i, U_i, Y_e, Z_e`. -/
def Nrest : ℕ :=
  ∑ i, (R.LX + R.topX i) + ∑ _i : Fin R.q, (R.LU + R.C) + ∑ e, (R.LY + R.topY e) +
    ∑ _e : PE R.F, (R.LZ + R.C)
def Qanc : ℕ := 2 * R.Nrest + 1
def Qtot : ℕ := R.Qanc + R.QX + R.QY + R.QZ
def kcore : ℕ := R.q * R.C3 + R.m * R.C2
/-- The target size `k`. -/
def k : ℕ := R.Qtot + R.kcore

abbrev MI := Mod R.q (PE R.F)

/-- Pairs of distinct modules that are not adjacent in the quotient graph `H`. -/
def nonAdj : R.MI → R.MI → Prop
  | .X i, .X j => R.F.Adj i j
  | .X i, .Y e => i = e.1.1 ∨ i = e.1.2
  | .X i, .U j => i = j
  | .X _, .anc => True
  | .X _, .wY => True
  | .X _, .wZ => True
  | .U j, .X i => i = j
  | .U _, .anc => True
  | .U _, .wX => True
  | .U _, .wY => True
  | .Y e, .X i => i = e.1.1 ∨ i = e.1.2
  | .Y e, .Z f => e = f
  | .Y _, .anc => True
  | .Y _, .wX => True
  | .Y _, .wZ => True
  | .Z f, .Y e => e = f
  | .Z _, .anc => True
  | .Z _, .wX => True
  | .Z _, .wY => True
  | .anc, .X _ => True
  | .anc, .U _ => True
  | .anc, .Y _ => True
  | .anc, .Z _ => True
  | .wX, .U _ => True
  | .wX, .Y _ => True
  | .wX, .Z _ => True
  | .wY, .X _ => True
  | .wY, .U _ => True
  | .wY, .Z _ => True
  | .wZ, .X _ => True
  | .wZ, .Y _ => True
  | _, _ => False

noncomputable instance : DecidableRel R.nonAdj := Classical.decRel _

theorem nonAdj_symm {p p' : R.MI} (h : R.nonAdj p p') : R.nonAdj p' p := by
  cases p <;> cases p' <;> first | exact h | exact (R.F.adj_comm _ _).1 h

theorem nonAdj_irrefl (p : R.MI) : ¬ R.nonAdj p p := by
  cases p <;> first | exact fun h => h | exact fun h => R.F.irrefl h

/-- The quotient graph `H` on the `2q + 2m + 4` modules. -/
def quot : SimpleGraph R.MI where
  Adj p p' := p ≠ p' ∧ ¬ R.nonAdj p p'
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (R.nonAdj_symm h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance : DecidableRel R.quot.Adj := Classical.decRel _

/-! ### Modules -/

/-- Clique size `L_p` of module `p`. -/
def Lm : R.MI → ℕ
  | .X _ => R.LX
  | .U _ => R.LU
  | .Y _ => R.LY
  | .Z _ => R.LZ
  | .anc => R.Qanc
  | .wX => R.QX
  | .wY => R.QY
  | .wZ => R.QZ

/-- Number of independent vertices of module `p`. -/
def Nm : R.MI → ℕ
  | .X i => R.topX i
  | .U _ => R.C
  | .Y e => R.topY e
  | .Z _ => R.C
  | _ => 0

/-- Slopes of module `p` (Lemma 5 for `X_i`, `Y_e`; all ones for `U_i`, `Z_e`). -/
def dm : R.MI → ℕ → ℕ
  | .X i => chordSlope (R.d * R.A + 2) R.d (R.SX i).sort
  | .Y e => chordSlope (1 * R.C + 2) 1 (R.SY e).sort
  | .U _ => fun _ => 1
  | .Z _ => fun _ => 1
  | _ => fun _ => 0

def kappaM : R.MI → ℕ
  | .X _ => R.d
  | .Y _ => 1
  | _ => 0

def Bm : R.MI → ℕ
  | .X _ => R.BX
  | .Y _ => R.BY
  | _ => 1

def peak0 : R.MI → ℕ
  | .X i => R.botX i
  | .Y e => R.botY e
  | _ => 0

/-- `0` for `W_anc`, `1` for `W_X, W_Y, W_Z`, `2` for the core modules. -/
def wClass : R.MI → Fin 3
  | .anc => 0
  | .wX => 1
  | .wY => 1
  | .wZ => 1
  | _ => 2

abbrev V := Σ p : R.MI, Fin (R.Lm p + R.Nm p)

/-- The threshold graph substituted for module `p`. -/
def module (p : R.MI) : SimpleGraph (Fin (R.Lm p + R.Nm p)) :=
  thresholdGraph (R.Lm p) (R.Nm p) (R.dm p)

instance (p : R.MI) : DecidableRel (R.module p).Adj := fun x y =>
  inferInstanceAs (Decidable (thrAdj (R.Lm p) (R.dm p) x y))

/-- The reduction graph `G = H[G_p]`. -/
abbrev redGraph : SimpleGraph R.V := substGraph R.quot R.module

noncomputable instance : DecidableRel R.redGraph.Adj := Classical.decRel _

/-- Doubled residual `2 R_p(s)` of module `p`. -/
def Rtwo (p : R.MI) (s : ℕ) : ℤ := residual (R.Lm p) (R.dm p) (R.kappaM p) (R.Bm p) s

/-- Doubled residual maximum `2 M_p`. -/
def Mtwo (p : R.MI) : ℤ := R.Rtwo p (R.Lm p + R.peak0 p)

/-- `2 T*`. -/
def Dtwo : ℤ :=
  (R.Qtot : ℤ) * ((R.Qtot : ℤ) - 1) + (R.kcore : ℤ) ^ 2 +
    R.m * ((R.C1 : ℤ) ^ 2 + (R.C2 : ℤ) ^ 2) + R.q * (R.C3 : ℤ) ^ 2 +
    (∑ i, R.Mtwo (.X i) + ∑ i, R.Mtwo (.U i) + ∑ e, R.Mtwo (.Y e) + ∑ e, R.Mtwo (.Z e))

/-- The target edge count `T* = ⌈Dtwo / 2⌉`. -/
def Tstar : ℕ := ((R.Dtwo + 1) / 2).toNat

/-- The three families of squares in the identity `(⋆)`. -/
def SQ (t : R.MI → ℤ) : ℤ :=
  ∑ e : PE R.F, (t (.X e.1.1) + t (.X e.1.2) + t (.Y e) - R.C1) ^ 2 +
    ∑ e : PE R.F, (t (.Y e) + t (.Z e) - R.C2) ^ 2 + ∑ i, (t (.X i) + t (.U i) - R.C3) ^ 2

/-- Weight of the non-neighbours of module `p` in `H`. -/
noncomputable def nrow (t : R.MI → ℤ) (p : R.MI) : ℤ := ∑ p', if R.nonAdj p p' then t p' else 0

/-! ### Arithmetic of the parameters -/

theorem LZ_ge : 2 * R.slack + 10 ≤ R.LZ := le_max_left _ _

theorem LZ_ge_diff : R.LX - R.LY + 2 * R.slack + 10 ≤ R.LZ := le_max_right _ _

theorem LXYZ : R.LX ≤ R.LY + R.LZ := by
  have := R.LZ_ge_diff
  omega

theorem LU_add : R.LU + R.LX = R.LY + R.LZ := by
  have := R.LXYZ
  unfold LU
  omega

theorem LU_ge : 2 * R.slack + 10 ≤ R.LU := by
  have h1 := R.LZ_ge
  have h2 := R.LZ_ge_diff
  have := R.LU_add
  omega

theorem C3_eq_C2 : R.C3 = R.C2 := by
  have := R.LU_add
  unfold C2 C3
  omega

theorem LX_ge : (R.d + 1) * R.slack + R.d * R.A + 3 ≤ R.LX := by
  unfold LX
  nlinarith [Nat.zero_le R.slack, Nat.zero_le R.A]

theorem LY_ge : (1 + 1) * R.slack + 1 * R.C + 3 ≤ R.LY := by
  unfold LY
  omega

theorem BX_lt (hv : R.Valid) : R.BX + 1 ≤ R.d * R.C1 + R.C3 := by
  have hd := hv.hd
  have hLX : 10 ≤ R.LX := by unfold LX; omega
  unfold BX C1 C3 C
  nlinarith [Nat.zero_le (R.d * R.LX), Nat.zero_le (R.d * R.LY), Nat.zero_le (R.d * R.A),
    Nat.zero_le R.LU, Nat.zero_le R.A]

theorem BY_lt : R.BY + 1 ≤ R.C1 + R.C2 := by
  have hLX : 10 ≤ R.LX := by unfold LX; omega
  unfold BY C1 C2
  omega

theorem C2_pos : 1 ≤ R.C2 := by
  unfold C2 LY
  omega

theorem QX_pos (hv : R.Valid) : 1 ≤ R.QX := by
  have := R.BX_lt hv
  unfold QX
  omega

theorem QY_pos : 1 ≤ R.QY := by
  have := R.BY_lt
  unfold QY
  omega

theorem QZ_pos : 1 ≤ R.QZ := by
  have : 2 ≤ R.C2 := by unfold C2 LY; omega
  unfold QZ
  omega

theorem QX_cast (hv : R.Valid) : (R.QX : ℤ) = R.d * R.C1 + R.C3 - R.BX := by
  have := R.BX_lt hv
  unfold QX
  rw [Nat.cast_sub (by omega : R.BX ≤ R.d * R.C1 + R.C3), Nat.cast_add, Nat.cast_mul]

theorem QY_cast : (R.QY : ℤ) = R.C1 + R.C2 - R.BY := by
  have := R.BY_lt
  unfold QY
  rw [Nat.cast_sub (by omega : R.BY ≤ R.C1 + R.C2), Nat.cast_add]

theorem QZ_cast : (R.QZ : ℤ) = R.C2 - 1 := by
  have := R.C2_pos
  unfold QZ
  rw [Nat.cast_sub this, Nat.cast_one]

theorem Lm_pos (hv : R.Valid) (p : R.MI) : 1 ≤ R.Lm p := by
  have hLX : 10 ≤ R.LX := by unfold LX; omega
  have hLY : 10 ≤ R.LY := by unfold LY; omega
  have := R.LZ_ge
  have := R.LU_ge
  cases p
  · show 1 ≤ R.LX
    omega
  · show 1 ≤ R.LU
    omega
  · show 1 ≤ R.LY
    omega
  · show 1 ≤ R.LZ
    omega
  · show 1 ≤ 2 * R.Nrest + 1
    omega
  · exact R.QX_pos hv
  · exact R.QY_pos
  · exact R.QZ_pos

/-! ### Sorted offset sets -/

theorem sortX (hv : R.Valid) (i : Fin R.q) :
    ∃ a l, (R.SX i).sort = a :: l ∧ (a :: l).Pairwise (· < ·) ∧
      (∀ x, x ∈ R.SX i ↔ x ∈ a :: l) ∧ (∀ x ∈ a :: l, Even x ∧ x ≤ R.A) ∧ 1 ≤ a := by
  obtain ⟨a, l, h, hl, hmem⟩ := sort_eq_cons (R.SX i) (hv.SX_ne i)
  refine ⟨a, l, h, hl, hmem, fun x hx => ?_, ?_⟩
  · have := hv.SX_mem i x ((hmem x).2 hx)
    exact ⟨this.1, this.2.2⟩
  · exact (hv.SX_mem i a ((hmem a).2 (List.mem_cons_self ..))).2.1

theorem sortY (hv : R.Valid) (e : PE R.F) :
    ∃ a l, (R.SY e).sort = a :: l ∧ (a :: l).Pairwise (· < ·) ∧
      (∀ x, x ∈ R.SY e ↔ x ∈ a :: l) ∧ (∀ x ∈ a :: l, Even x ∧ x ≤ R.C) ∧ 1 ≤ a := by
  obtain ⟨a, l, h, hl, hmem⟩ := sort_eq_cons (R.SY e) (hv.SY_ne e)
  refine ⟨a, l, h, hl, hmem, fun x hx => ?_, ?_⟩
  · have := hv.SY_mem e x ((hmem x).2 hx)
    exact ⟨this.1, this.2.2⟩
  · exact (hv.SY_mem e a ((hmem a).2 (List.mem_cons_self ..))).2.1

theorem topX_le (hv : R.Valid) (i : Fin R.q) : R.topX i ≤ R.A := by
  obtain ⟨a, l, h, hl, _, hN, _⟩ := R.sortX hv i
  unfold topX
  rw [h]
  exact (hN _ (lastOr_mem a l)).2

theorem topY_le (hv : R.Valid) (e : PE R.F) : R.topY e ≤ R.C := by
  obtain ⟨a, l, h, hl, _, hN, _⟩ := R.sortY hv e
  unfold topY
  rw [h]
  exact (hN _ (lastOr_mem a l)).2

theorem le_topX (hv : R.Valid) (i : Fin R.q) (x : ℕ) (hx : x ∈ R.SX i) : x ≤ R.topX i := by
  obtain ⟨a, l, h, hl, hmem, _, _⟩ := R.sortX hv i
  unfold topX
  rw [h]
  exact le_lastOr_of_pairwise a l hl x ((hmem x).1 hx)

theorem le_topY (hv : R.Valid) (e : PE R.F) (y : ℕ) (hy : y ∈ R.SY e) : y ≤ R.topY e := by
  obtain ⟨a, l, h, hl, hmem, _, _⟩ := R.sortY hv e
  unfold topY
  rw [h]
  exact le_lastOr_of_pairwise a l hl y ((hmem y).1 hy)

/-! ### Module-level facts (Lemmas 4 and 5) -/

theorem dm_spec (hv : R.Valid) (p : R.MI) : Antitone (R.dm p) ∧ ∀ t, R.dm p t ≤ R.Lm p := by
  have hX := R.LX_ge
  have hY := R.LY_ge
  have hLU := R.LU_ge
  have hLZ := R.LZ_ge
  cases p with
  | X i =>
    obtain ⟨a, l, h, hl, -, -, -⟩ := R.sortX hv i
    show Antitone (chordSlope _ _ (R.SX i).sort) ∧ ∀ t, chordSlope _ _ (R.SX i).sort t ≤ R.LX
    rw [h]
    refine ⟨chordSlope_antitone _ _ a l hl, fun t => (chordSlope_le _ _ _ t).trans ?_⟩
    omega
  | Y e =>
    obtain ⟨a, l, h, hl, -, -, -⟩ := R.sortY hv e
    show Antitone (chordSlope _ _ (R.SY e).sort) ∧ ∀ t, chordSlope _ _ (R.SY e).sort t ≤ R.LY
    rw [h]
    refine ⟨chordSlope_antitone _ _ a l hl, fun t => (chordSlope_le _ _ _ t).trans ?_⟩
    omega
  | U i => exact ⟨fun _ _ _ => le_rfl, fun _ => by show 1 ≤ R.LU; omega⟩
  | Z e => exact ⟨fun _ _ _ => le_rfl, fun _ => by show 1 ≤ R.LZ; omega⟩
  | anc => exact ⟨fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩
  | wX => exact ⟨fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩
  | wY => exact ⟨fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩
  | wZ => exact ⟨fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩

theorem residual_X (hv : R.Valid) (i : Fin R.q) (s : ℕ) (hs1 : R.LX ≤ s + R.slack)
    (hs2 : s ≤ R.LX + R.topX i) :
    R.Rtwo (.X i) s ≤ R.Mtwo (.X i) ∧
      (R.Rtwo (.X i) s = R.Mtwo (.X i) ↔ R.LX ≤ s ∧ s - R.LX ∈ R.SX i) := by
  obtain ⟨a, l, h, hl, hmem, hN, ha⟩ := R.sortX hv i
  have htop : R.topX i = lastOr l a := by simp only [topX, h, lastOr]
  have hc := chord_residual R.A R.d R.LX R.slack R.BX hv.hd R.LX_ge rfl a l hl hN ha s hs1
    (by rw [← htop]; exact hs2)
  have hRe : ∀ s', R.Rtwo (.X i) s' =
      residual R.LX (chordSlope (R.d * R.A + 2) R.d (a :: l)) R.d R.BX s' := fun s' => by
    simp only [Rtwo, Lm, dm, kappaM, Bm, h]
  have hM : R.Mtwo (.X i) =
      residual R.LX (chordSlope (R.d * R.A + 2) R.d (a :: l)) R.d R.BX (R.LX + a) := by
    rw [Mtwo, hRe]
    simp only [Lm, peak0, botX, h, List.headD]
  rw [hRe, hM]
  exact ⟨hc.1, hc.2.trans (and_congr_right fun _ => (hmem _).symm)⟩

theorem residual_Y (hv : R.Valid) (e : PE R.F) (s : ℕ) (hs1 : R.LY ≤ s + R.slack)
    (hs2 : s ≤ R.LY + R.topY e) :
    R.Rtwo (.Y e) s ≤ R.Mtwo (.Y e) ∧
      (R.Rtwo (.Y e) s = R.Mtwo (.Y e) ↔ R.LY ≤ s ∧ s - R.LY ∈ R.SY e) := by
  obtain ⟨a, l, h, hl, hmem, hN, ha⟩ := R.sortY hv e
  have htop : R.topY e = lastOr l a := by simp only [topY, h, lastOr]
  have hc := chord_residual R.C 1 R.LY R.slack R.BY le_rfl R.LY_ge rfl a l hl hN ha s hs1
    (by rw [← htop]; exact hs2)
  have hRe : ∀ s', R.Rtwo (.Y e) s' =
      residual R.LY (chordSlope (1 * R.C + 2) 1 (a :: l)) 1 R.BY s' := fun s' => by
    simp only [Rtwo, Lm, dm, kappaM, Bm, h]
  have hM : R.Mtwo (.Y e) =
      residual R.LY (chordSlope (1 * R.C + 2) 1 (a :: l)) 1 R.BY (R.LY + a) := by
    rw [Mtwo, hRe]
    simp only [Lm, peak0, botY, h, List.headD]
  rw [hRe, hM]
  exact ⟨hc.1, hc.2.trans (and_congr_right fun _ => (hmem _).symm)⟩

theorem residual_U (i : Fin R.q) (s : ℕ) (hs1 : R.LU ≤ s + R.slack) (hs2 : s ≤ R.LU + R.C) :
    R.Rtwo (.U i) s ≤ R.Mtwo (.U i) ∧ (R.Rtwo (.U i) s = R.Mtwo (.U i) ↔ R.LU ≤ s) := by
  have hc := companion_residual R.LU R.C R.slack (by have := R.LU_ge; omega) s hs1 hs2
  have hRe : ∀ s', R.Rtwo (.U i) s' = residual R.LU (fun _ => 1) 0 1 s' := fun s' => by
    simp only [Rtwo, Lm, dm, kappaM, Bm]
  have hM : R.Mtwo (.U i) = residual R.LU (fun _ => 1) 0 1 R.LU := by
    rw [Mtwo, hRe]
    simp only [Lm, peak0, Nat.add_zero]
  rw [hRe, hM]
  exact hc

theorem residual_Z (e : PE R.F) (s : ℕ) (hs1 : R.LZ ≤ s + R.slack) (hs2 : s ≤ R.LZ + R.C) :
    R.Rtwo (.Z e) s ≤ R.Mtwo (.Z e) ∧ (R.Rtwo (.Z e) s = R.Mtwo (.Z e) ↔ R.LZ ≤ s) := by
  have hc := companion_residual R.LZ R.C R.slack (by have := R.LZ_ge; omega) s hs1 hs2
  have hRe : ∀ s', R.Rtwo (.Z e) s' = residual R.LZ (fun _ => 1) 0 1 s' := fun s' => by
    simp only [Rtwo, Lm, dm, kappaM, Bm]
  have hM : R.Mtwo (.Z e) = residual R.LZ (fun _ => 1) 0 1 R.LZ := by
    rw [Mtwo, hRe]
    simp only [Lm, peak0, Nat.add_zero]
  rw [hRe, hM]
  exact hc

/-! ### The sum-of-squares identity `(⋆)` -/

theorem cross_eq (t : R.MI → ℤ) :
    ∑ p, ∑ p', (if R.quot.Adj p p' then t p * t p' else 0) =
      (∑ p, t p) ^ 2 - ∑ p, t p ^ 2 - ∑ p, t p * R.nrow t p := by
  have hpt : ∀ p p', (if R.quot.Adj p p' then t p * t p' else 0) =
      t p * t p' - (if p = p' then t p * t p' else 0) -
        t p * (if R.nonAdj p p' then t p' else 0) := by
    intro p p'
    by_cases h : p = p'
    · subst h
      rw [if_neg (fun h' => h'.1 rfl), if_pos rfl, if_neg (R.nonAdj_irrefl _)]
      ring
    · rw [if_neg h]
      by_cases hn : R.nonAdj p p'
      · rw [if_neg (fun h' => h'.2 hn), if_pos hn]
        ring
      · rw [if_pos ⟨h, hn⟩, if_neg hn]
        ring
  have e1 : ∑ p, ∑ p', (if p = p' then t p * t p' else 0) = ∑ p, t p ^ 2 :=
    sum_congr rfl fun p _ => by rw [sum_ite_eq, if_pos (mem_univ p), sq]
  have e2 : ∑ p, ∑ p', t p * (if R.nonAdj p p' then t p' else 0) =
      ∑ p, t p * R.nrow t p :=
    sum_congr rfl fun p _ => (mul_sum _ _ _).symm
  rw [sum_congr rfl fun p _ => sum_congr rfl fun p' _ => hpt p p']
  simp only [sum_sub_distrib]
  rw [e1, e2, show (∑ p, t p) ^ 2 = (∑ p, t p) * (∑ p, t p) from sq _, sum_mul_sum]

theorem nrow_X (t : R.MI → ℤ) (i : Fin R.q) :
    R.nrow t (.X i) = ∑ j, (if R.F.Adj i j then t (.X j) else 0) +
      ∑ e : PE R.F, (if i = e.1.1 ∨ i = e.1.2 then t (.Y e) else 0) + t (.U i) + t .anc +
        t .wY + t .wZ := by
  unfold nrow
  rw [Mod.sum_univ]
  have h1 : ∑ j, (if R.nonAdj (.X i) (.X j) then t (.X j) else 0) =
      ∑ j, (if R.F.Adj i j then t (.X j) else 0) :=
    sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl
  have h2 : ∑ j, (if R.nonAdj (.X i) (.U j) then t (.U j) else 0) = t (.U i) := by
    have hc : ∀ j, (if R.nonAdj (.X i) (.U j) then t (.U j) else 0) =
        if i = j then t (.U j) else 0 := fun j => if_congr Iff.rfl rfl rfl
    rw [sum_congr rfl fun j _ => hc j, sum_ite_eq, if_pos (mem_univ _)]
  have h3 : ∑ e, (if R.nonAdj (.X i) (.Y e) then t (.Y e) else 0) =
      ∑ e : PE R.F, (if i = e.1.1 ∨ i = e.1.2 then t (.Y e) else 0) :=
    sum_congr rfl fun e _ => if_congr Iff.rfl rfl rfl
  have h4 : ∑ e, (if R.nonAdj (.X i) (.Z e) then t (.Z e) else 0) = 0 :=
    sum_eq_zero fun e _ => if_neg fun h => h
  rw [h1, h2, h3, h4, if_pos (show R.nonAdj (.X i) .anc from trivial),
    if_neg (show ¬ R.nonAdj (.X i) .wX from fun h => h),
    if_pos (show R.nonAdj (.X i) .wY from trivial),
    if_pos (show R.nonAdj (.X i) .wZ from trivial)]
  ring

theorem nrow_U (t : R.MI → ℤ) (i : Fin R.q) :
    R.nrow t (.U i) = t (.X i) + t .anc + t .wX + t .wY := by
  unfold nrow
  rw [Mod.sum_univ]
  have h1 : ∑ j, (if R.nonAdj (.U i) (.X j) then t (.X j) else 0) = t (.X i) := by
    have hc : ∀ j, (if R.nonAdj (.U i) (.X j) then t (.X j) else 0) =
        if j = i then t (.X j) else 0 := fun j => if_congr Iff.rfl rfl rfl
    rw [sum_congr rfl fun j _ => hc j, sum_ite_eq', if_pos (mem_univ _)]
  have h2 : ∑ j, (if R.nonAdj (.U i) (.U j) then t (.U j) else 0) = 0 :=
    sum_eq_zero fun j _ => if_neg fun h => h
  have h3 : ∑ e, (if R.nonAdj (.U i) (.Y e) then t (.Y e) else 0) = 0 :=
    sum_eq_zero fun e _ => if_neg fun h => h
  have h4 : ∑ e, (if R.nonAdj (.U i) (.Z e) then t (.Z e) else 0) = 0 :=
    sum_eq_zero fun e _ => if_neg fun h => h
  rw [h1, h2, h3, h4, if_pos (show R.nonAdj (.U i) .anc from trivial),
    if_pos (show R.nonAdj (.U i) .wX from trivial),
    if_pos (show R.nonAdj (.U i) .wY from trivial),
    if_neg (show ¬ R.nonAdj (.U i) .wZ from fun h => h)]
  ring

theorem nrow_Y (t : R.MI → ℤ) (e : PE R.F) :
    R.nrow t (.Y e) = t (.X e.1.1) + t (.X e.1.2) + t (.Z e) + t .anc + t .wX + t .wZ := by
  unfold nrow
  rw [Mod.sum_univ]
  have h1 : ∑ j, (if R.nonAdj (.Y e) (.X j) then t (.X j) else 0) =
      t (.X e.1.1) + t (.X e.1.2) := by
    have hc : ∀ j, (if R.nonAdj (.Y e) (.X j) then t (.X j) else 0) =
        if j = e.1.1 ∨ j = e.1.2 then t (.X j) else 0 := fun j => if_congr Iff.rfl rfl rfl
    rw [sum_congr rfl fun j _ => hc j]
    exact sum_ite_or_eq _ _ (ne_of_lt e.2.1) _
  have h2 : ∑ j, (if R.nonAdj (.Y e) (.U j) then t (.U j) else 0) = 0 :=
    sum_eq_zero fun j _ => if_neg fun h => h
  have h3 : ∑ f, (if R.nonAdj (.Y e) (.Y f) then t (.Y f) else 0) = 0 :=
    sum_eq_zero fun f _ => if_neg fun h => h
  have h4 : ∑ f, (if R.nonAdj (.Y e) (.Z f) then t (.Z f) else 0) = t (.Z e) := by
    have hc : ∀ f, (if R.nonAdj (.Y e) (.Z f) then t (.Z f) else 0) =
        if e = f then t (.Z f) else 0 := fun f => if_congr Iff.rfl rfl rfl
    rw [sum_congr rfl fun f _ => hc f, sum_ite_eq, if_pos (mem_univ _)]
  rw [h1, h2, h3, h4, if_pos (show R.nonAdj (.Y e) .anc from trivial),
    if_pos (show R.nonAdj (.Y e) .wX from trivial),
    if_neg (show ¬ R.nonAdj (.Y e) .wY from fun h => h),
    if_pos (show R.nonAdj (.Y e) .wZ from trivial)]
  ring

theorem nrow_Z (t : R.MI → ℤ) (e : PE R.F) :
    R.nrow t (.Z e) = t (.Y e) + t .anc + t .wX + t .wY := by
  unfold nrow
  rw [Mod.sum_univ]
  have h1 : ∑ j, (if R.nonAdj (.Z e) (.X j) then t (.X j) else 0) = 0 :=
    sum_eq_zero fun j _ => if_neg fun h => h
  have h2 : ∑ j, (if R.nonAdj (.Z e) (.U j) then t (.U j) else 0) = 0 :=
    sum_eq_zero fun j _ => if_neg fun h => h
  have h3 : ∑ f, (if R.nonAdj (.Z e) (.Y f) then t (.Y f) else 0) = t (.Y e) := by
    have hc : ∀ f, (if R.nonAdj (.Z e) (.Y f) then t (.Y f) else 0) =
        if f = e then t (.Y f) else 0 := fun f => if_congr Iff.rfl rfl rfl
    rw [sum_congr rfl fun f _ => hc f, sum_ite_eq', if_pos (mem_univ _)]
  have h4 : ∑ f, (if R.nonAdj (.Z e) (.Z f) then t (.Z f) else 0) = 0 :=
    sum_eq_zero fun f _ => if_neg fun h => h
  rw [h1, h2, h3, h4, if_pos (show R.nonAdj (.Z e) .anc from trivial),
    if_pos (show R.nonAdj (.Z e) .wX from trivial),
    if_pos (show R.nonAdj (.Z e) .wY from trivial),
    if_neg (show ¬ R.nonAdj (.Z e) .wZ from fun h => h)]
  ring

theorem nrow_W (t : R.MI → ℤ) :
    R.nrow t .anc = ∑ i, t (.X i) + ∑ i, t (.U i) + ∑ e, t (.Y e) + ∑ e, t (.Z e) ∧
    R.nrow t .wX = ∑ i, t (.U i) + ∑ e, t (.Y e) + ∑ e, t (.Z e) ∧
    R.nrow t .wY = ∑ i, t (.X i) + ∑ i, t (.U i) + ∑ e, t (.Z e) ∧
    R.nrow t .wZ = ∑ i, t (.X i) + ∑ e, t (.Y e) := by
  have hT : ∀ (p : R.MI) {ι : Type} [Fintype ι] (c : ι → R.MI), (∀ j, R.nonAdj p (c j)) →
      ∑ j, (if R.nonAdj p (c j) then t (c j) else 0) = ∑ j, t (c j) :=
    fun p _ _ c h => sum_congr rfl fun j _ => if_pos (h j)
  have hF : ∀ (p : R.MI) {ι : Type} [Fintype ι] (c : ι → R.MI), (∀ j, ¬ R.nonAdj p (c j)) →
      ∑ j, (if R.nonAdj p (c j) then t (c j) else 0) = 0 :=
    fun p _ _ c h => sum_eq_zero fun j _ => if_neg (h j)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold nrow <;> rw [Mod.sum_univ]
  · rw [hT .anc (fun j => .X j) (fun _ => trivial), hT .anc (fun j => .U j) (fun _ => trivial),
      hT .anc (fun e => .Y e) (fun _ => trivial), hT .anc (fun e => .Z e) (fun _ => trivial),
      if_neg (show ¬ R.nonAdj .anc .anc from fun h => h),
      if_neg (show ¬ R.nonAdj .anc .wX from fun h => h),
      if_neg (show ¬ R.nonAdj .anc .wY from fun h => h),
      if_neg (show ¬ R.nonAdj .anc .wZ from fun h => h)]
    ring
  · rw [hF .wX (fun j => .X j) (fun _ h => h), hT .wX (fun j => .U j) (fun _ => trivial),
      hT .wX (fun e => .Y e) (fun _ => trivial), hT .wX (fun e => .Z e) (fun _ => trivial),
      if_neg (show ¬ R.nonAdj .wX .anc from fun h => h),
      if_neg (show ¬ R.nonAdj .wX .wX from fun h => h),
      if_neg (show ¬ R.nonAdj .wX .wY from fun h => h),
      if_neg (show ¬ R.nonAdj .wX .wZ from fun h => h)]
    ring
  · rw [hT .wY (fun j => .X j) (fun _ => trivial), hT .wY (fun j => .U j) (fun _ => trivial),
      hF .wY (fun e => .Y e) (fun _ h => h), hT .wY (fun e => .Z e) (fun _ => trivial),
      if_neg (show ¬ R.nonAdj .wY .anc from fun h => h),
      if_neg (show ¬ R.nonAdj .wY .wX from fun h => h),
      if_neg (show ¬ R.nonAdj .wY .wY from fun h => h),
      if_neg (show ¬ R.nonAdj .wY .wZ from fun h => h)]
    ring
  · rw [hT .wZ (fun j => .X j) (fun _ => trivial), hF .wZ (fun j => .U j) (fun _ h => h),
      hT .wZ (fun e => .Y e) (fun _ => trivial), hF .wZ (fun e => .Z e) (fun _ h => h),
      if_neg (show ¬ R.nonAdj .wZ .anc from fun h => h),
      if_neg (show ¬ R.nonAdj .wZ .wX from fun h => h),
      if_neg (show ¬ R.nonAdj .wZ .wY from fun h => h),
      if_neg (show ¬ R.nonAdj .wZ .wZ from fun h => h)]
    ring

theorem sum_XX (t : R.MI → ℤ) :
    ∑ i, t (.X i) * (∑ j, if R.F.Adj i j then t (.X j) else 0) =
      2 * ∑ e : PE R.F, t (.X e.1.1) * t (.X e.1.2) := by
  have h : ∀ i, t (.X i) * (∑ j, if R.F.Adj i j then t (.X j) else 0) =
      ∑ j, if R.F.Adj i j then t (.X i) * t (.X j) else 0 := by
    intro i
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [sum_congr rfl fun i _ => h i, sum_adj_eq_sum_pe R.F (fun i j => t (.X i) * t (.X j)),
    mul_sum]
  exact sum_congr rfl fun e _ => by ring

theorem sum_XY (t : R.MI → ℤ) :
    ∑ i, t (.X i) * (∑ e : PE R.F, if i = e.1.1 ∨ i = e.1.2 then t (.Y e) else 0) =
      ∑ e : PE R.F, t (.Y e) * (t (.X e.1.1) + t (.X e.1.2)) := by
  have h : ∀ i, t (.X i) * (∑ e : PE R.F, if i = e.1.1 ∨ i = e.1.2 then t (.Y e) else 0) =
      ∑ e : PE R.F, if i = e.1.1 ∨ i = e.1.2 then t (.X i) * t (.Y e) else 0 := by
    intro i
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [sum_congr rfl fun i _ => h i, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_ite_or_eq _ _ (ne_of_lt e.2.1) (fun i => t (.X i) * t (.Y e))]
  ring

/-- **Exact sum-of-squares identity `(⋆)`**, for arbitrary integer part sizes `t` with the four
clique modules full and core total `k_core`; `g p` stands for the module contribution. -/
theorem key_identity (hv : R.Valid) (t g : R.MI → ℤ)
    (ht : t .anc = R.Qanc ∧ t .wX = R.QX ∧ t .wY = R.QY ∧ t .wZ = R.QZ)
    (hg : g .anc = (R.Qanc : ℤ) * ((R.Qanc : ℤ) - 1) ∧ g .wX = (R.QX : ℤ) * ((R.QX : ℤ) - 1) ∧
      g .wY = (R.QY : ℤ) * ((R.QY : ℤ) - 1) ∧ g .wZ = (R.QZ : ℤ) * ((R.QZ : ℤ) - 1))
    (hk : ∑ i, t (.X i) + ∑ i, t (.U i) + ∑ e, t (.Y e) + ∑ e, t (.Z e) = R.kcore) :
    ∑ p, g p + ∑ p, ∑ p', (if R.quot.Adj p p' then t p * t p' else 0) =
      (R.Qtot : ℤ) * ((R.Qtot : ℤ) - 1) + (R.kcore : ℤ) ^ 2 +
        R.m * ((R.C1 : ℤ) ^ 2 + (R.C2 : ℤ) ^ 2) + R.q * (R.C3 : ℤ) ^ 2 - R.SQ t +
        (∑ i, (g (.X i) + R.d * t (.X i) ^ 2 - 2 * R.BX * t (.X i)) +
          ∑ i, (g (.U i) - 2 * t (.U i)) +
          ∑ e, (g (.Y e) + t (.Y e) ^ 2 - 2 * R.BY * t (.Y e)) +
          ∑ e, (g (.Z e) - 2 * t (.Z e))) := by
  obtain ⟨ha, hx, hy, hz⟩ := ht
  obtain ⟨ga, gx, gy, gz⟩ := hg
  obtain ⟨wa, wx, wy, wz⟩ := R.nrow_W t
  have hNX : ∑ i, t (.X i) * R.nrow t (.X i) =
      2 * ∑ e : PE R.F, t (.X e.1.1) * t (.X e.1.2) +
        ∑ e : PE R.F, t (.Y e) * (t (.X e.1.1) + t (.X e.1.2)) +
        ∑ i, t (.X i) * t (.U i) + ((R.Qanc : ℤ) + R.QY + R.QZ) * ∑ i, t (.X i) := by
    have hpt : ∀ i, t (.X i) * R.nrow t (.X i) =
        t (.X i) * (∑ j, if R.F.Adj i j then t (.X j) else 0) +
        t (.X i) * (∑ e : PE R.F, if i = e.1.1 ∨ i = e.1.2 then t (.Y e) else 0) +
        t (.X i) * t (.U i) + ((R.Qanc : ℤ) + R.QY + R.QZ) * t (.X i) := by
      intro i
      rw [R.nrow_X, ha, hy, hz]
      ring
    rw [sum_congr rfl fun i _ => hpt i, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, R.sum_XX, R.sum_XY]
  have hNU : ∑ i, t (.U i) * R.nrow t (.U i) =
      ∑ i, t (.X i) * t (.U i) + ((R.Qanc : ℤ) + R.QX + R.QY) * ∑ i, t (.U i) := by
    have hpt : ∀ i, t (.U i) * R.nrow t (.U i) =
        t (.X i) * t (.U i) + ((R.Qanc : ℤ) + R.QX + R.QY) * t (.U i) := by
      intro i
      rw [R.nrow_U, ha, hx, hy]
      ring
    rw [sum_congr rfl fun i _ => hpt i, sum_add_distrib, ← mul_sum]
  have hNY : ∑ e, t (.Y e) * R.nrow t (.Y e) =
      ∑ e : PE R.F, t (.Y e) * (t (.X e.1.1) + t (.X e.1.2)) +
        ∑ e : PE R.F, t (.Y e) * t (.Z e) + ((R.Qanc : ℤ) + R.QX + R.QZ) * ∑ e, t (.Y e) := by
    have hpt : ∀ e : PE R.F, t (.Y e) * R.nrow t (.Y e) =
        t (.Y e) * (t (.X e.1.1) + t (.X e.1.2)) + t (.Y e) * t (.Z e) +
          ((R.Qanc : ℤ) + R.QX + R.QZ) * t (.Y e) := by
      intro e
      rw [R.nrow_Y, ha, hx, hz]
      ring
    rw [sum_congr rfl fun e _ => hpt e, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have hNZ : ∑ e, t (.Z e) * R.nrow t (.Z e) =
      ∑ e : PE R.F, t (.Y e) * t (.Z e) + ((R.Qanc : ℤ) + R.QX + R.QY) * ∑ e, t (.Z e) := by
    have hpt : ∀ e : PE R.F, t (.Z e) * R.nrow t (.Z e) =
        t (.Y e) * t (.Z e) + ((R.Qanc : ℤ) + R.QX + R.QY) * t (.Z e) := by
      intro e
      rw [R.nrow_Z, ha, hx, hy]
      ring
    rw [sum_congr rfl fun e _ => hpt e, sum_add_distrib, ← mul_sum]
  have hL1 := sum_pe_endpoints R.F hv.hreg fun i => t (.X i) ^ 2
  have hL2 := sum_pe_endpoints R.F hv.hreg fun i => t (.X i)
  have hm : ((Fintype.card (PE R.F) : ℕ) : ℤ) = R.m := rfl
  have p1 : ∑ e : PE R.F, (t (.X e.1.1) + t (.X e.1.2) + t (.Y e) - R.C1) ^ 2 =
      ∑ e : PE R.F, (t (.X e.1.1) ^ 2 + t (.X e.1.2) ^ 2) + ∑ e : PE R.F, t (.Y e) ^ 2 +
        2 * ∑ e : PE R.F, t (.X e.1.1) * t (.X e.1.2) +
        2 * ∑ e : PE R.F, t (.Y e) * (t (.X e.1.1) + t (.X e.1.2)) -
        2 * R.C1 * ∑ e : PE R.F, (t (.X e.1.1) + t (.X e.1.2)) -
        2 * R.C1 * ∑ e : PE R.F, t (.Y e) + R.m * (R.C1 : ℤ) ^ 2 := by
    rw [← hm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have p2 : ∑ e : PE R.F, (t (.Y e) + t (.Z e) - R.C2) ^ 2 =
      ∑ e : PE R.F, t (.Y e) ^ 2 + ∑ e : PE R.F, t (.Z e) ^ 2 +
        2 * ∑ e : PE R.F, t (.Y e) * t (.Z e) - 2 * R.C2 * ∑ e : PE R.F, t (.Y e) -
        2 * R.C2 * ∑ e : PE R.F, t (.Z e) + R.m * (R.C2 : ℤ) ^ 2 := by
    rw [← hm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have p3 : ∑ i, (t (.X i) + t (.U i) - R.C3) ^ 2 =
      ∑ i, t (.X i) ^ 2 + ∑ i, t (.U i) ^ 2 + 2 * ∑ i, t (.X i) * t (.U i) -
        2 * R.C3 * ∑ i, t (.X i) - 2 * R.C3 * ∑ i, t (.U i) + R.q * (R.C3 : ℤ) ^ 2 := by
    have hq : ((Fintype.card (Fin R.q) : ℕ) : ℤ) = R.q := by rw [Fintype.card_fin]
    rw [← hq, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have r1 : ∑ i, (g (.X i) + R.d * t (.X i) ^ 2 - 2 * R.BX * t (.X i)) =
      ∑ i, g (.X i) + R.d * ∑ i, t (.X i) ^ 2 - 2 * R.BX * ∑ i, t (.X i) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have r2 : ∑ i, (g (.U i) - 2 * t (.U i)) = ∑ i, g (.U i) - 2 * ∑ i, t (.U i) := by
    simp only [mul_sum, ← sum_sub_distrib]
  have r3 : ∑ e, (g (.Y e) + t (.Y e) ^ 2 - 2 * R.BY * t (.Y e)) =
      ∑ e, g (.Y e) + ∑ e, t (.Y e) ^ 2 - 2 * R.BY * ∑ e, t (.Y e) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have r4 : ∑ e, (g (.Z e) - 2 * t (.Z e)) = ∑ e, g (.Z e) - 2 * ∑ e, t (.Z e) := by
    simp only [mul_sum, ← sum_sub_distrib]
  have hQtot : (R.Qtot : ℤ) = R.Qanc + R.QX + R.QY + R.QZ := by
    unfold Qtot
    push_cast
    ring
  rw [R.cross_eq t, Mod.sum_univ g, Mod.sum_univ t, Mod.sum_univ (fun p => t p ^ 2),
    Mod.sum_univ (fun p => t p * R.nrow t p), hNX, hNU, hNY, hNZ, wa, wx, wy, wz]
  unfold SQ
  rw [p1, p2, p3, r1, r2, r3, r4, hL1, hL2, ha, hx, hy, hz, ga, gx, gy, gz, ← hk, hQtot,
    R.QX_cast hv, R.QY_cast, R.QZ_cast, R.C3_eq_C2]
  ring

/-! ### Counting vertices by module class -/

theorem card_filter_fst (P : R.MI → Prop) [DecidablePred P] :
    #(univ.filter fun a : R.V => P a.1) = ∑ p, if P p then R.Lm p + R.Nm p else 0 := by
  have h : (univ.filter fun a : R.V => P a.1) = (univ.filter P).sigma fun _ => univ := by
    ext ⟨p, x⟩
    simp
  rw [h, card_sigma, sum_filter]
  simp only [card_univ, Fintype.card_fin]

theorem card_core : #(univ.filter fun a : R.V => R.wClass a.1 = 2) = R.Nrest := by
  rw [R.card_filter_fst (fun p => R.wClass p = 2), Mod.sum_univ]
  have hX : ∀ i, (if R.wClass (.X i) = 2 then R.Lm (.X i) + R.Nm (.X i) else 0) =
      R.LX + R.topX i := fun i => if_pos rfl
  have hU : ∀ i, (if R.wClass (.U i) = 2 then R.Lm (.U i) + R.Nm (.U i) else 0) =
      R.LU + R.C := fun i => if_pos rfl
  have hY : ∀ e, (if R.wClass (.Y e) = 2 then R.Lm (.Y e) + R.Nm (.Y e) else 0) =
      R.LY + R.topY e := fun e => if_pos rfl
  have hZ : ∀ e, (if R.wClass (.Z e) = 2 then R.Lm (.Z e) + R.Nm (.Z e) else 0) =
      R.LZ + R.C := fun e => if_pos rfl
  rw [sum_congr rfl fun i _ => hX i, sum_congr rfl fun i _ => hU i,
    sum_congr rfl fun e _ => hY e, sum_congr rfl fun e _ => hZ e,
    if_neg (show ¬ R.wClass .anc = 2 by simp only [wClass]; try decide), if_neg (show ¬ R.wClass .wX = 2 by simp only [wClass]; try decide),
    if_neg (show ¬ R.wClass .wY = 2 by simp only [wClass]; try decide), if_neg (show ¬ R.wClass .wZ = 2 by simp only [wClass]; try decide)]
  simp only [add_zero]
  rfl

theorem card_W : #(univ.filter fun a : R.V => ¬ R.wClass a.1 = 2) = R.Qtot := by
  rw [R.card_filter_fst (fun p => ¬ R.wClass p = 2), Mod.sum_univ]
  have hX : ∀ i, (if ¬ R.wClass (.X i) = 2 then R.Lm (.X i) + R.Nm (.X i) else 0) = 0 :=
    fun i => if_neg fun h => h rfl
  have hU : ∀ i, (if ¬ R.wClass (.U i) = 2 then R.Lm (.U i) + R.Nm (.U i) else 0) = 0 :=
    fun i => if_neg fun h => h rfl
  have hY : ∀ e, (if ¬ R.wClass (.Y e) = 2 then R.Lm (.Y e) + R.Nm (.Y e) else 0) = 0 :=
    fun e => if_neg fun h => h rfl
  have hZ : ∀ e, (if ¬ R.wClass (.Z e) = 2 then R.Lm (.Z e) + R.Nm (.Z e) else 0) = 0 :=
    fun e => if_neg fun h => h rfl
  have ha : (if ¬ R.wClass .anc = 2 then R.Lm .anc + R.Nm .anc else 0) = R.Qanc :=
    if_pos (by simp only [wClass]; try decide)
  have hwx : (if ¬ R.wClass .wX = 2 then R.Lm .wX + R.Nm .wX else 0) = R.QX := if_pos (by simp only [wClass]; try decide)
  have hwy : (if ¬ R.wClass .wY = 2 then R.Lm .wY + R.Nm .wY else 0) = R.QY := if_pos (by simp only [wClass]; try decide)
  have hwz : (if ¬ R.wClass .wZ = 2 then R.Lm .wZ + R.Nm .wZ else 0) = R.QZ := if_pos (by simp only [wClass]; try decide)
  rw [sum_congr rfl fun i _ => hX i, sum_congr rfl fun i _ => hU i,
    sum_congr rfl fun e _ => hY e, sum_congr rfl fun e _ => hZ e, ha, hwx, hwy, hwz]
  simp only [sum_const_zero, zero_add]
  rfl

theorem card_Wrest : #(univ.filter fun a : R.V => R.wClass a.1 = 1) = R.QX + R.QY + R.QZ := by
  rw [R.card_filter_fst (fun p => R.wClass p = 1), Mod.sum_univ]
  have hX : ∀ i, (if R.wClass (.X i) = 1 then R.Lm (.X i) + R.Nm (.X i) else 0) = 0 :=
    fun i => if_neg (by simp only [wClass]; try decide)
  have hU : ∀ i, (if R.wClass (.U i) = 1 then R.Lm (.U i) + R.Nm (.U i) else 0) = 0 :=
    fun i => if_neg (by simp only [wClass]; try decide)
  have hY : ∀ e, (if R.wClass (.Y e) = 1 then R.Lm (.Y e) + R.Nm (.Y e) else 0) = 0 :=
    fun e => if_neg (by simp only [wClass]; try decide)
  have hZ : ∀ e, (if R.wClass (.Z e) = 1 then R.Lm (.Z e) + R.Nm (.Z e) else 0) = 0 :=
    fun e => if_neg (by simp only [wClass]; try decide)
  have ha : (if R.wClass .anc = 1 then R.Lm .anc + R.Nm .anc else 0) = 0 := if_neg (by simp only [wClass]; try decide)
  have hwx : (if R.wClass .wX = 1 then R.Lm .wX + R.Nm .wX else 0) = R.QX := if_pos rfl
  have hwy : (if R.wClass .wY = 1 then R.Lm .wY + R.Nm .wY else 0) = R.QY := if_pos rfl
  have hwz : (if R.wClass .wZ = 1 then R.Lm .wZ + R.Nm .wZ else 0) = R.QZ := if_pos rfl
  rw [sum_congr rfl fun i _ => hX i, sum_congr rfl fun i _ => hU i,
    sum_congr rfl fun e _ => hY e, sum_congr rfl fun e _ => hZ e, ha, hwx, hwy, hwz]
  simp only [sum_const_zero, zero_add]

/-- Number of vertices of the reduction graph. -/
theorem card_V : Fintype.card R.V = R.Qtot + R.Nrest := by
  rw [← card_univ, ← card_filter_add_card_filter_not (s := (univ : Finset R.V))
    (fun a : R.V => ¬ R.wClass a.1 = 2), R.card_W]
  have h : (univ.filter fun a : R.V => ¬ ¬ R.wClass a.1 = 2) =
      univ.filter fun a : R.V => R.wClass a.1 = 2 := filter_congr fun a _ => not_not
  rw [h, R.card_core]

theorem kcore_le : R.kcore ≤ R.Nrest := by
  have h1 : ∑ _i : Fin R.q, R.LX ≤ ∑ i, (R.LX + R.topX i) :=
    sum_le_sum fun i _ => Nat.le_add_right _ _
  have h2 : ∑ _e : PE R.F, R.LY ≤ ∑ e, (R.LY + R.topY e) :=
    sum_le_sum fun e _ => Nat.le_add_right _ _
  have hm : Fintype.card (PE R.F) = R.m := rfl
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hm] at h1 h2
  unfold kcore Nrest C3 C2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hm]
  nlinarith

theorem Nrest_le (hv : R.Valid) : R.Nrest ≤ R.kcore + R.slack := by
  have h1 : ∑ i, (R.LX + R.topX i) ≤ ∑ _i : Fin R.q, (R.LX + R.A) :=
    sum_le_sum fun i _ => by have := R.topX_le hv i; omega
  have h2 : ∑ e, (R.LY + R.topY e) ≤ ∑ _e : PE R.F, (R.LY + R.C) :=
    sum_le_sum fun e _ => by have := R.topY_le hv e; omega
  have hm : Fintype.card (PE R.F) = R.m := rfl
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hm] at h1 h2
  unfold Nrest kcore slack C3 C2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hm]
  nlinarith

theorem k_le_card : R.k ≤ Fintype.card R.V := by
  rw [R.card_V]
  have := R.kcore_le
  unfold k
  omega

/-- Feasible range: in a core module, `s_p ≥ L_p - slack` whenever the core total is `k_core`. -/
theorem core_lower (hv : R.Valid) (s : R.MI → ℕ) (hs : ∀ p, s p ≤ R.Lm p + R.Nm p)
    (hk : ∑ i, s (.X i) + ∑ i, s (.U i) + ∑ e, s (.Y e) + ∑ e, s (.Z e) = R.kcore)
    (p : R.MI) (hp : R.wClass p = 2) : R.Lm p ≤ s p + R.slack := by
  have e1 : ∑ i, (R.Lm (.X i) + R.Nm (.X i) - s (.X i)) + ∑ i, s (.X i) =
      ∑ i, (R.LX + R.topX i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hs _)
  have e2 : ∑ i, (R.Lm (.U i) + R.Nm (.U i) - s (.U i)) + ∑ i, s (.U i) =
      ∑ _i : Fin R.q, (R.LU + R.C) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hs _)
  have e3 : ∑ e, (R.Lm (.Y e) + R.Nm (.Y e) - s (.Y e)) + ∑ e, s (.Y e) =
      ∑ e, (R.LY + R.topY e) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => Nat.sub_add_cancel (hs _)
  have e4 : ∑ e, (R.Lm (.Z e) + R.Nm (.Z e) - s (.Z e)) + ∑ e, s (.Z e) =
      ∑ _e : PE R.F, (R.LZ + R.C) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => Nat.sub_add_cancel (hs _)
  have hN := R.Nrest_le hv
  have hNdef : R.Nrest = ∑ i, (R.LX + R.topX i) + ∑ _i : Fin R.q, (R.LU + R.C) +
      ∑ e, (R.LY + R.topY e) + ∑ _e : PE R.F, (R.LZ + R.C) := rfl
  cases p with
  | X i =>
    have : R.Lm (.X i) + R.Nm (.X i) - s (.X i) ≤
        ∑ j, (R.Lm (.X j) + R.Nm (.X j) - s (.X j)) := by
      exact single_le_sum (f := fun j => R.Lm (.X j) + R.Nm (.X j) - s (.X j))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := hs (.X i)
    show R.LX ≤ s (.X i) + R.slack
    have : R.Lm (.X i) = R.LX := rfl
    omega
  | U i =>
    have : R.Lm (.U i) + R.Nm (.U i) - s (.U i) ≤
        ∑ j, (R.Lm (.U j) + R.Nm (.U j) - s (.U j)) := by
      exact single_le_sum (f := fun j => R.Lm (.U j) + R.Nm (.U j) - s (.U j))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    have := hs (.U i)
    show R.LU ≤ s (.U i) + R.slack
    have : R.Lm (.U i) = R.LU := rfl
    omega
  | Y e =>
    have : R.Lm (.Y e) + R.Nm (.Y e) - s (.Y e) ≤
        ∑ j, (R.Lm (.Y j) + R.Nm (.Y j) - s (.Y j)) := by
      exact single_le_sum (f := fun j => R.Lm (.Y j) + R.Nm (.Y j) - s (.Y j))
        (fun _ _ => Nat.zero_le _) (mem_univ e)
    have := hs (.Y e)
    show R.LY ≤ s (.Y e) + R.slack
    have : R.Lm (.Y e) = R.LY := rfl
    omega
  | Z e =>
    have : R.Lm (.Z e) + R.Nm (.Z e) - s (.Z e) ≤
        ∑ j, (R.Lm (.Z j) + R.Nm (.Z j) - s (.Z j)) := by
      exact single_le_sum (f := fun j => R.Lm (.Z j) + R.Nm (.Z j) - s (.Z j))
        (fun _ _ => Nat.zero_le _) (mem_univ e)
    have := hs (.Z e)
    show R.LZ ≤ s (.Z e) + R.slack
    have : R.Lm (.Z e) = R.LZ := rfl
    omega
  | anc => exact absurd hp (by simp only [wClass]; try decide)
  | wX => exact absurd hp (by simp only [wClass]; try decide)
  | wY => exact absurd hp (by simp only [wClass]; try decide)
  | wZ => exact absurd hp (by simp only [wClass]; try decide)

/-! ### Lemma 6: the anchor clique swap -/

theorem adj_W {p p' : R.MI} (x : Fin (R.Lm p + R.Nm p)) (y : Fin (R.Lm p' + R.Nm p'))
    (hp : ¬ R.wClass p = 2) (hp' : ¬ R.wClass p' = 2)
    (hne : (⟨p, x⟩ : R.V) ≠ ⟨p', y⟩) : R.redGraph.Adj ⟨p, x⟩ ⟨p', y⟩ := by
  by_cases hpp : p = p'
  · cases hpp
    refine (substGraph_adj_same _ _).2 ?_
    have hxy : x ≠ y := fun h => hne (by rw [h])
    have hN : R.Nm p = 0 := by
      cases p <;> first | rfl | exact absurd rfl hp
    have hx := x.isLt
    have hy := y.isLt
    show thrAdj (R.Lm p) (R.dm p) x y
    exact ⟨fun h => hxy (Fin.ext h), Or.inl ⟨by omega, by omega⟩⟩
  · refine (substGraph_adj_ne _ _ hpp).2 ⟨hpp, ?_⟩
    cases p <;> cases p' <;>
      first | exact fun h => h | exact absurd rfl hp | exact absurd rfl hp'

theorem not_adj_core_anc {p p' : R.MI} (x : Fin (R.Lm p + R.Nm p))
    (y : Fin (R.Lm p' + R.Nm p')) (hp : R.wClass p = 2) (hp' : R.wClass p' = 0) :
    ¬ R.redGraph.Adj ⟨p, x⟩ ⟨p', y⟩ := by
  have hpp : p ≠ p' := by
    rintro rfl
    rw [hp] at hp'
    exact absurd hp' (by decide)
  rw [substGraph_adj_ne _ _ hpp]
  rintro ⟨-, hn⟩
  apply hn
  cases p' with
  | anc => cases p <;> first | trivial | exact absurd hp (by simp only [wClass]; try decide)
  | _ => exact absurd hp' (by simp only [wClass]; try decide)

theorem fin3_cases (c : Fin 3) (h : ¬ c = 0) : c = 1 ∨ c = 2 := by
  revert c
  decide

/-- **Lemma 6.** A maximizer of the edge count over `k`-sets contains every vertex of the four
clique modules. -/
theorem anchor_full (hv : R.Valid) (S : Finset R.V) (hS : #S = R.k)
    (hmax : ∀ S' : Finset R.V, #S' = R.k →
      pairCount R.redGraph.Adj S' ≤ pairCount R.redGraph.Adj S) :
    ∀ u : R.V, ¬ R.wClass u.1 = 2 → u ∈ S := by
  intro u hu
  by_contra huS
  have hQ : 1 ≤ R.Qtot := by
    have := R.QX_pos hv
    unfold Qtot
    omega
  have hWS : #(S.filter fun a => ¬ R.wClass a.1 = 2) ≤ R.Qtot - 1 := by
    have hsub : (S.filter fun a => ¬ R.wClass a.1 = 2) ⊆
        (univ.filter fun a : R.V => ¬ R.wClass a.1 = 2).erase u := by
      intro a ha
      rw [mem_filter] at ha
      exact mem_erase.2 ⟨fun h => huS (h ▸ ha.1), mem_filter.2 ⟨mem_univ _, ha.2⟩⟩
    have := card_le_card hsub
    rwa [card_erase_of_mem (s := univ.filter fun a : R.V => ¬ R.wClass a.1 = 2)
      (mem_filter.2 ⟨mem_univ _, hu⟩), R.card_W] at this
  have hsplitS := card_filter_add_card_filter_not (s := S) (fun a : R.V => R.wClass a.1 = 2)
  have hcoreS : R.kcore + 1 ≤ #(S.filter fun a => R.wClass a.1 = 2) := by
    unfold k at hS
    omega
  obtain ⟨v, hv'⟩ : (S.filter fun a => R.wClass a.1 = 2).Nonempty :=
    card_pos.1 (by omega)
  rw [mem_filter] at hv'
  have huA : u ∉ S.erase v := fun h => huS (mem_of_mem_erase h)
  have hvA : v ∉ S.erase v := notMem_erase v S
  have hsymm : ∀ x y, R.redGraph.Adj x y → R.redGraph.Adj y x := fun _ _ h => h.symm
  have hirr : ∀ x, ¬ R.redGraph.Adj x x := fun _ => R.redGraph.irrefl
  have hPS : pairCount R.redGraph.Adj S =
      pairCount R.redGraph.Adj (S.erase v) + 2 * #((S.erase v).filter (R.redGraph.Adj v)) := by
    conv_lhs => rw [← insert_erase hv'.1]
    exact pairCount_insert _ hsymm hirr hvA
  have hPS' : pairCount R.redGraph.Adj (insert u (S.erase v)) =
      pairCount R.redGraph.Adj (S.erase v) + 2 * #((S.erase v).filter (R.redGraph.Adj u)) :=
    pairCount_insert _ hsymm hirr huA
  have hk1 : 1 ≤ R.k := by unfold k; omega
  have hcard' : #(insert u (S.erase v)) = R.k := by
    rw [card_insert_of_notMem huA, card_erase_of_mem hv'.1, hS]
    omega
  have hle := hmax _ hcard'
  have hu_adj : #((S.erase v).filter fun a => ¬ R.wClass a.1 = 2) ≤
      #((S.erase v).filter (R.redGraph.Adj u)) := by
    refine card_le_card fun a ha => ?_
    rw [mem_filter] at ha ⊢
    refine ⟨ha.1, R.adj_W u.2 a.2 hu ha.2 fun h => huA ?_⟩
    rw [show u = a from h]
    exact ha.1
  have hv_adj : #((S.erase v).filter (R.redGraph.Adj v)) ≤
      #((S.erase v).filter fun a => ¬ R.wClass a.1 = 0) := by
    refine card_le_card fun a ha => ?_
    rw [mem_filter] at ha ⊢
    exact ⟨ha.1, fun h0 => R.not_adj_core_anc v.2 a.2 hv'.2 h0 ha.2⟩
  -- class counts inside `S.erase v`
  set A := S.erase v with hAdef
  have hA_card : #A = R.k - 1 := by rw [hAdef, card_erase_of_mem hv'.1, hS]
  have h0split := card_filter_add_card_filter_not (s := A) (fun a : R.V => R.wClass a.1 = 0)
  have h2split := card_filter_add_card_filter_not (s := A) (fun a : R.V => R.wClass a.1 = 2)
  have hnot0 : #(A.filter fun a => ¬ R.wClass a.1 = 0) ≤
      #(A.filter fun a => R.wClass a.1 = 1) + #(A.filter fun a => R.wClass a.1 = 2) := by
    refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
    rw [mem_filter] at ha
    rw [mem_union, mem_filter, mem_filter]
    rcases fin3_cases _ ha.2 with h | h
    · exact Or.inl ⟨ha.1, h⟩
    · exact Or.inr ⟨ha.1, h⟩
  have h1A : #(A.filter fun a => R.wClass a.1 = 1) ≤ R.QX + R.QY + R.QZ := by
    rw [← R.card_Wrest]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have h2A : #(A.filter fun a => R.wClass a.1 = 2) + 1 ≤ R.Nrest := by
    have hsub : (A.filter fun a => R.wClass a.1 = 2) ⊆
        (univ.filter fun a : R.V => R.wClass a.1 = 2).erase v := by
      intro a ha
      rw [mem_filter, hAdef] at ha
      exact mem_erase.2 ⟨ne_of_mem_erase ha.1, mem_filter.2 ⟨mem_univ _, ha.2⟩⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (s := univ.filter fun a : R.V => R.wClass a.1 = 2)
      (mem_filter.2 ⟨mem_univ _, hv'.2⟩), R.card_core] at this
    have : 1 ≤ R.Nrest := by
      have hvmem : v ∈ univ.filter fun a : R.V => R.wClass a.1 = 2 :=
        mem_filter.2 ⟨mem_univ _, hv'.2⟩
      have := card_pos.2 ⟨v, hvmem⟩
      rw [R.card_core] at this
      exact this
    omega
  have hQ' : R.Qtot = R.Qanc + R.QX + R.QY + R.QZ := rfl
  have hQa : R.Qanc = 2 * R.Nrest + 1 := rfl
  unfold k at hA_card
  omega

/-! ### Correctness of the reduction -/

theorem blowup_identity (hv : R.Valid) (s : R.MI → ℕ)
    (hW : s .anc = R.Qanc ∧ s .wX = R.QX ∧ s .wY = R.QY ∧ s .wZ = R.QZ)
    (hk : ∑ i, s (.X i) + ∑ i, s (.U i) + ∑ e, s (.Y e) + ∑ e, s (.Z e) = R.kcore) :
    (blowupVal R.quot (fun p => thrVal (R.Lm p) (R.dm p)) s : ℤ) =
      R.Dtwo - R.SQ (fun p => (s p : ℤ)) -
        (∑ i, (R.Mtwo (.X i) - R.Rtwo (.X i) (s (.X i))) +
          ∑ i, (R.Mtwo (.U i) - R.Rtwo (.U i) (s (.U i))) +
          ∑ e, (R.Mtwo (.Y e) - R.Rtwo (.Y e) (s (.Y e))) +
          ∑ e, (R.Mtwo (.Z e) - R.Rtwo (.Z e) (s (.Z e)))) := by
  have hthr : ∀ (L : ℕ) (d : ℕ → ℕ), 1 ≤ L → ((thrVal L d L : ℕ) : ℤ) = (L : ℤ) * ((L : ℤ) - 1) := by
    intro L d hL
    unfold thrVal
    rw [if_pos le_rfl, Nat.cast_mul, Nat.cast_sub hL, Nat.cast_one]
  obtain ⟨wa, wx, wy, wz⟩ := hW
  have key := R.key_identity hv (fun p => (s p : ℤ))
    (fun p => (thrVal (R.Lm p) (R.dm p) (s p) : ℤ))
    ⟨by show (s .anc : ℤ) = _; rw [wa], by show (s .wX : ℤ) = _; rw [wx],
      by show (s .wY : ℤ) = _; rw [wy], by show (s .wZ : ℤ) = _; rw [wz]⟩
    ⟨by show ((thrVal (R.Lm .anc) (R.dm .anc) (s .anc) : ℕ) : ℤ) = _
        rw [wa]; exact hthr (R.Lm .anc) (R.dm .anc) (R.Lm_pos hv .anc),
      by show ((thrVal (R.Lm .wX) (R.dm .wX) (s .wX) : ℕ) : ℤ) = _
         rw [wx]; exact hthr (R.Lm .wX) (R.dm .wX) (R.Lm_pos hv .wX),
      by show ((thrVal (R.Lm .wY) (R.dm .wY) (s .wY) : ℕ) : ℤ) = _
         rw [wy]; exact hthr (R.Lm .wY) (R.dm .wY) (R.Lm_pos hv .wY),
      by show ((thrVal (R.Lm .wZ) (R.dm .wZ) (s .wZ) : ℕ) : ℤ) = _
         rw [wz]; exact hthr (R.Lm .wZ) (R.dm .wZ) (R.Lm_pos hv .wZ)⟩
    (by exact_mod_cast hk)
  have hcast : (blowupVal R.quot (fun p => thrVal (R.Lm p) (R.dm p)) s : ℤ) =
      ∑ p, ((thrVal (R.Lm p) (R.dm p) (s p) : ℕ) : ℤ) +
        ∑ p, ∑ p', (if R.quot.Adj p p' then (s p : ℤ) * (s p' : ℤ) else 0) := by
    unfold blowupVal
    push_cast
    try rfl
  have hRX : ∀ i, R.Rtwo (.X i) (s (.X i)) =
      ((thrVal (R.Lm (.X i)) (R.dm (.X i)) (s (.X i)) : ℕ) : ℤ) + R.d * (s (.X i) : ℤ) ^ 2 -
        2 * R.BX * (s (.X i) : ℤ) := fun _ => rfl
  have hRU : ∀ i, R.Rtwo (.U i) (s (.U i)) =
      ((thrVal (R.Lm (.U i)) (R.dm (.U i)) (s (.U i)) : ℕ) : ℤ) - 2 * (s (.U i) : ℤ) := by
    intro i
    show _ + ((0 : ℕ) : ℤ) * _ - 2 * ((1 : ℕ) : ℤ) * _ = _
    push_cast
    ring
  have hRY : ∀ e, R.Rtwo (.Y e) (s (.Y e)) =
      ((thrVal (R.Lm (.Y e)) (R.dm (.Y e)) (s (.Y e)) : ℕ) : ℤ) + (s (.Y e) : ℤ) ^ 2 -
        2 * R.BY * (s (.Y e) : ℤ) := by
    intro e
    show _ + ((1 : ℕ) : ℤ) * _ - 2 * (R.BY : ℤ) * _ = _
    push_cast
    ring
  have hRZ : ∀ e, R.Rtwo (.Z e) (s (.Z e)) =
      ((thrVal (R.Lm (.Z e)) (R.dm (.Z e)) (s (.Z e)) : ℕ) : ℤ) - 2 * (s (.Z e) : ℤ) := by
    intro e
    show _ + ((0 : ℕ) : ℤ) * _ - 2 * ((1 : ℕ) : ℤ) * _ = _
    push_cast
    ring
  rw [hcast, key]
  unfold Dtwo
  simp only [sum_sub_distrib, hRX, hRU, hRY, hRZ]
  ring

theorem SQ_nonneg (t : R.MI → ℤ) : 0 ≤ R.SQ t := by
  unfold SQ
  positivity

theorem dks_imp (hv : R.Valid) (h : DkS R.redGraph R.k R.Tstar) :
    ∃ x : Fin R.q → ℕ, ∃ y : PE R.F → ℕ, (∀ i, x i ∈ R.SX i) ∧ (∀ e, y e ∈ R.SY e) ∧
      ∀ e, x e.1.1 + x e.1.2 + y e = R.C := by
  obtain ⟨S₀, hS₀, hT⟩ := (dks_iff_exists_card_eq R.redGraph (R.k_le_card) _).1 h
  obtain ⟨S, hSmem, hmaxS⟩ := (powersetCard R.k (univ : Finset R.V)).exists_max_image
    (pairCount R.redGraph.Adj) (powersetCard_nonempty.2 (by rw [card_univ]; exact R.k_le_card))
  have hS : #S = R.k := (mem_powersetCard.1 hSmem).2
  have hmax : ∀ S' : Finset R.V, #S' = R.k →
      pairCount R.redGraph.Adj S' ≤ pairCount R.redGraph.Adj S :=
    fun S' hS' => hmaxS S' (mem_powersetCard.2 ⟨subset_univ _, hS'⟩)
  have hfull := R.anchor_full hv S hS hmax
  set s : R.MI → ℕ := fun p => #(part S p) with hsdef
  have hsize : ∀ p, s p ≤ R.Lm p + R.Nm p := fun p =>
    (card_le_univ _).trans (le_of_eq (Fintype.card_fin _))
  have hWfull : ∀ p, ¬ R.wClass p = 2 → s p = R.Lm p := by
    intro p hp
    have hpart : part S p = univ := eq_univ_of_forall fun x =>
      mem_filter.2 ⟨mem_univ _, hfull ⟨p, x⟩ hp⟩
    have hN : R.Nm p = 0 := by cases p <;> first | rfl | exact absurd rfl hp
    show #(part S p) = R.Lm p
    rw [hpart, card_univ, Fintype.card_fin, hN, Nat.add_zero]
  have hW : s .anc = R.Qanc ∧ s .wX = R.QX ∧ s .wY = R.QY ∧ s .wZ = R.QZ :=
    ⟨hWfull .anc (by simp only [wClass]; try decide), hWfull .wX (by simp only [wClass]; try decide), hWfull .wY (by simp only [wClass]; try decide),
      hWfull .wZ (by simp only [wClass]; try decide)⟩
  have htot : ∑ p, s p = R.k := by
    rw [← hS]
    exact (card_eq_sum_part S).symm
  have hk : ∑ i, s (.X i) + ∑ i, s (.U i) + ∑ e, s (.Y e) + ∑ e, s (.Z e) = R.kcore := by
    rw [Mod.sum_univ, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2] at htot
    unfold k Qtot at htot
    omega
  have hlow := R.core_lower hv s hsize hk
  -- upper bound on the edge count of `S`
  have hPle : pairCount R.redGraph.Adj S ≤ blowupVal R.quot (fun p => thrVal (R.Lm p) (R.dm p)) s :=
    pairCount_substGraph_le R.quot R.module _ (fun p T =>
      pairCount_threshold_le _ _ _ (R.dm_spec hv p).1 (R.dm_spec hv p).2 T) S
  have hId := R.blowup_identity hv s hW hk
  have h2T : 2 * (R.Tstar : ℤ) ≥ R.Dtwo := by
    have := Int.self_le_toNat ((R.Dtwo + 1) / 2)
    unfold Tstar
    omega
  have hchain : (R.Dtwo : ℤ) ≤ blowupVal R.quot (fun p => thrVal (R.Lm p) (R.dm p)) s := by
    have h1 : 2 * edgeCount R.redGraph S₀ = pairCount R.redGraph.Adj S₀ := two_mul_edgeCount _ _
    have h2 := hmax S₀ hS₀
    have h3 : (2 * R.Tstar : ℤ) ≤ 2 * edgeCount R.redGraph S₀ := by exact_mod_cast Nat.mul_le_mul_left 2 hT
    have h4 : ((pairCount R.redGraph.Adj S₀ : ℕ) : ℤ) ≤ blowupVal R.quot (fun p => thrVal (R.Lm p) (R.dm p)) s := by
      exact_mod_cast h2.trans hPle
    have h5 : ((2 * edgeCount R.redGraph S₀ : ℕ) : ℤ) = pairCount R.redGraph.Adj S₀ := by
      exact_mod_cast h1
    push_cast at h5
    linarith
  -- residual defects
  have hdX : ∀ i, 0 ≤ R.Mtwo (.X i) - R.Rtwo (.X i) (s (.X i)) := fun i =>
    sub_nonneg.2 (R.residual_X hv i _ (hlow (.X i) rfl) (hsize (.X i))).1
  have hdU : ∀ i, 0 ≤ R.Mtwo (.U i) - R.Rtwo (.U i) (s (.U i)) := fun i =>
    sub_nonneg.2 (R.residual_U i _ (hlow (.U i) rfl) (hsize (.U i))).1
  have hdY : ∀ e, 0 ≤ R.Mtwo (.Y e) - R.Rtwo (.Y e) (s (.Y e)) := fun e =>
    sub_nonneg.2 (R.residual_Y hv e _ (hlow (.Y e) rfl) (hsize (.Y e))).1
  have hdZ : ∀ e, 0 ≤ R.Mtwo (.Z e) - R.Rtwo (.Z e) (s (.Z e)) := fun e =>
    sub_nonneg.2 (R.residual_Z e _ (hlow (.Z e) rfl) (hsize (.Z e))).1
  have hDX := sum_nonneg fun i (_ : i ∈ univ) => hdX i
  have hDU := sum_nonneg fun i (_ : i ∈ univ) => hdU i
  have hDY := sum_nonneg fun e (_ : e ∈ univ) => hdY e
  have hDZ := sum_nonneg fun e (_ : e ∈ univ) => hdZ e
  have hSQ := R.SQ_nonneg fun p => (s p : ℤ)
  rw [hId] at hchain
  have hSQ0 : R.SQ (fun p => (s p : ℤ)) = 0 := by linarith
  have hDX0 := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ univ) => hdX i).1 (by linarith)
  have hDY0 := (sum_eq_zero_iff_of_nonneg fun e (_ : e ∈ univ) => hdY e).1 (by linarith)
  -- membership of the offsets
  have hXmem : ∀ i, R.LX ≤ s (.X i) ∧ s (.X i) - R.LX ∈ R.SX i := by
    intro i
    have h0 : R.Rtwo (.X i) (s (.X i)) = R.Mtwo (.X i) := by
      have := hDX0 i (mem_univ i)
      linarith
    exact (R.residual_X hv i _ (hlow (.X i) rfl) (hsize (.X i))).2.1 h0
  have hYmem : ∀ e, R.LY ≤ s (.Y e) ∧ s (.Y e) - R.LY ∈ R.SY e := by
    intro e
    have h0 : R.Rtwo (.Y e) (s (.Y e)) = R.Mtwo (.Y e) := by
      have := hDY0 e (mem_univ e)
      linarith
    exact (R.residual_Y hv e _ (hlow (.Y e) rfl) (hsize (.Y e))).2.1 h0
  -- the linear equations
  unfold SQ at hSQ0
  have hA1 : 0 ≤ ∑ e : PE R.F, ((s (.X e.1.1) : ℤ) + s (.X e.1.2) + s (.Y e) - R.C1) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hA2 : 0 ≤ ∑ e : PE R.F, ((s (.Y e) : ℤ) + s (.Z e) - R.C2) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hA3 : 0 ≤ ∑ i, ((s (.X i) : ℤ) + s (.U i) - R.C3) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hE0 := (sum_eq_zero_iff_of_nonneg fun e (_ : e ∈ univ) =>
    sq_nonneg ((s (.X e.1.1) : ℤ) + s (.X e.1.2) + s (.Y e) - R.C1)).1 (by linarith)
  refine ⟨fun i => s (.X i) - R.LX, fun e => s (.Y e) - R.LY, fun i => (hXmem i).2,
    fun e => (hYmem e).2, fun e => ?_⟩
  have he := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hE0 e (mem_univ e))
  have h1 := (hXmem e.1.1).1
  have h2 := (hXmem e.1.2).1
  have h3 := (hYmem e).1
  have hC1 : (R.C1 : ℤ) = 2 * R.LX + R.LY + R.C := by
    exact_mod_cast (rfl : R.C1 = 2 * R.LX + R.LY + R.C)
  have : (s (.X e.1.1) : ℤ) + s (.X e.1.2) + s (.Y e) = 2 * R.LX + R.LY + R.C := by linarith
  have hnat : s (.X e.1.1) + s (.X e.1.2) + s (.Y e) = 2 * R.LX + R.LY + R.C := by exact_mod_cast this
  show s (.X e.1.1) - R.LX + (s (.X e.1.2) - R.LX) + (s (.Y e) - R.LY) = R.C
  omega

theorem imp_dks (hv : R.Valid) (x : Fin R.q → ℕ) (y : PE R.F → ℕ) (hx : ∀ i, x i ∈ R.SX i)
    (hy : ∀ e, y e ∈ R.SY e) (hxy : ∀ e, x e.1.1 + x e.1.2 + y e = R.C) :
    DkS R.redGraph R.k R.Tstar := by
  have hxC : ∀ i, x i ≤ R.C := fun i => by
    have := (hv.SX_mem i (x i) (hx i)).2.2
    unfold C
    omega
  have hyC : ∀ e, y e ≤ R.C := fun e => (hv.SY_mem e (y e) (hy e)).2.2
  let s : R.MI → ℕ := fun p => match p with
    | .X i => R.LX + x i
    | .U i => R.LU + (R.C - x i)
    | .Y e => R.LY + y e
    | .Z e => R.LZ + (R.C - y e)
    | .anc => R.Qanc
    | .wX => R.QX
    | .wY => R.QY
    | .wZ => R.QZ
  have hsize : ∀ p, s p ≤ R.Lm p + R.Nm p := by
    intro p
    cases p with
    | X i => exact Nat.add_le_add_left (R.le_topX hv i _ (hx i)) _
    | U i => exact Nat.add_le_add_left (Nat.sub_le _ _) _
    | Y e => exact Nat.add_le_add_left (R.le_topY hv e _ (hy e)) _
    | Z e => exact Nat.add_le_add_left (Nat.sub_le _ _) _
    | anc => exact Nat.le_add_right _ _
    | wX => exact Nat.le_add_right _ _
    | wY => exact Nat.le_add_right _ _
    | wZ => exact Nat.le_add_right _ _
  have hW : s .anc = R.Qanc ∧ s .wX = R.QX ∧ s .wY = R.QY ∧ s .wZ = R.QZ := ⟨rfl, rfl, rfl, rfl⟩
  have hXU : ∑ i, s (.X i) + ∑ i, s (.U i) = R.q * R.C3 := by
    rw [← sum_add_distrib]
    have : ∀ i, s (.X i) + s (.U i) = R.C3 := fun i => by
      show R.LX + x i + (R.LU + (R.C - x i)) = R.LX + R.LU + R.C
      have := hxC i
      omega
    rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hYZ : ∑ e, s (.Y e) + ∑ e, s (.Z e) = R.m * R.C2 := by
    rw [← sum_add_distrib]
    have : ∀ e, s (.Y e) + s (.Z e) = R.C2 := fun e => by
      show R.LY + y e + (R.LZ + (R.C - y e)) = R.LY + R.LZ + R.C
      have := hyC e
      omega
    rw [sum_congr rfl fun e _ => this e, sum_const, card_univ, smul_eq_mul]
    rfl
  have hk : ∑ i, s (.X i) + ∑ i, s (.U i) + ∑ e, s (.Y e) + ∑ e, s (.Z e) = R.kcore := by
    unfold kcore
    omega
  have hId := R.blowup_identity hv s hW hk
  have hSQ : R.SQ (fun p => (s p : ℤ)) = 0 := by
    unfold SQ
    have hC1 : ∀ e : PE R.F, ((s (.X e.1.1) : ℤ) + s (.X e.1.2) + s (.Y e) - R.C1) = 0 := by
      intro e
      have := hxy e
      have h : s (.X e.1.1) + s (.X e.1.2) + s (.Y e) = R.C1 := by
        show R.LX + x e.1.1 + (R.LX + x e.1.2) + (R.LY + y e) = 2 * R.LX + R.LY + R.C
        omega
      rw [sub_eq_zero]
      exact_mod_cast h
    have hC2 : ∀ e : PE R.F, ((s (.Y e) : ℤ) + s (.Z e) - R.C2) = 0 := by
      intro e
      have h : s (.Y e) + s (.Z e) = R.C2 := by
        show R.LY + y e + (R.LZ + (R.C - y e)) = R.LY + R.LZ + R.C
        have := hyC e
        omega
      rw [sub_eq_zero]
      exact_mod_cast h
    have hC3 : ∀ i, ((s (.X i) : ℤ) + s (.U i) - R.C3) = 0 := by
      intro i
      have h : s (.X i) + s (.U i) = R.C3 := by
        show R.LX + x i + (R.LU + (R.C - x i)) = R.LX + R.LU + R.C
        have := hxC i
        omega
      rw [sub_eq_zero]
      exact_mod_cast h
    simp only [hC1, hC2, hC3]
    simp
  have hX0 : ∀ i, R.Rtwo (.X i) (s (.X i)) = R.Mtwo (.X i) := fun i =>
    (R.residual_X hv i _ (by show R.LX ≤ R.LX + x i + R.slack; omega) (hsize (.X i))).2.2
      ⟨Nat.le_add_right _ _, by
        show R.LX + x i - R.LX ∈ R.SX i
        rw [Nat.add_sub_cancel_left]
        exact hx i⟩
  have hY0 : ∀ e, R.Rtwo (.Y e) (s (.Y e)) = R.Mtwo (.Y e) := fun e =>
    (R.residual_Y hv e _ (by show R.LY ≤ R.LY + y e + R.slack; omega) (hsize (.Y e))).2.2
      ⟨Nat.le_add_right _ _, by
        show R.LY + y e - R.LY ∈ R.SY e
        rw [Nat.add_sub_cancel_left]
        exact hy e⟩
  have hU0 : ∀ i, R.Rtwo (.U i) (s (.U i)) = R.Mtwo (.U i) := fun i =>
    (R.residual_U i _ (by show R.LU ≤ R.LU + (R.C - x i) + R.slack; omega)
      (hsize (.U i))).2.2 (Nat.le_add_right _ _)
  have hZ0 : ∀ e, R.Rtwo (.Z e) (s (.Z e)) = R.Mtwo (.Z e) := fun e =>
    (R.residual_Z e _ (by show R.LZ ≤ R.LZ + (R.C - y e) + R.slack; omega)
      (hsize (.Z e))).2.2 (Nat.le_add_right _ _)
  have hD : (blowupVal R.quot (fun p => thrVal (R.Lm p) (R.dm p)) s : ℤ) = R.Dtwo := by
    rw [hId, hSQ]
    simp only [hX0, hU0, hY0, hZ0, sub_self, sum_const_zero]
    ring
  obtain ⟨hP, hcard⟩ := pairCount_substGraph_prefix R.quot R.module
    (fun p => thrVal (R.Lm p) (R.dm p)) s hsize
    (fun p => pairCount_threshold_prefix _ _ _ (R.dm_spec hv p).2 _ (hsize p))
  have htot : ∑ p, s p = R.k := by
    rw [Mod.sum_univ]
    unfold k Qtot
    show _ + R.Qanc + R.QX + R.QY + R.QZ = _
    omega
  refine ⟨univ.sigma fun p => prefixFin (R.Lm p + R.Nm p) (s p), (hcard.trans htot).le, ?_⟩
  have h2e := two_mul_edgeCount R.redGraph (univ.sigma fun p => prefixFin (R.Lm p + R.Nm p) (s p))
  rw [hP] at h2e
  have h2eZ : (2 * edgeCount R.redGraph (univ.sigma fun p => prefixFin (R.Lm p + R.Nm p) (s p)) :
      ℤ) = R.Dtwo := by rw [← hD]; exact_mod_cast h2e
  have hT : (R.Dtwo + 1) / 2 =
      (edgeCount R.redGraph (univ.sigma fun p => prefixFin (R.Lm p + R.Nm p) (s p)) : ℤ) := by
    omega
  have hTs : R.Tstar =
      edgeCount R.redGraph (univ.sigma fun p => prefixFin (R.Lm p + R.Nm p) (s p)) := by
    unfold Tstar
    rw [hT, Int.toNat_natCast]
  exact hTs.le

/-- **Theorem 1 (equivalence, combinatorial form).** The reduction graph has a set of at most
`k` vertices inducing at least `T*` edges iff offsets `x_i ∈ S_{X_i}`, `y_e ∈ S_{Y_e}` with
`x_i + x_j + y_e = C` for every edge `e = {i, j}` exist. -/
theorem dks_iff (hv : R.Valid) :
    DkS R.redGraph R.k R.Tstar ↔
      ∃ x : Fin R.q → ℕ, ∃ y : PE R.F → ℕ, (∀ i, x i ∈ R.SX i) ∧ (∀ e, y e ∈ R.SY e) ∧
        ∀ e, x e.1.1 + x e.1.2 + y e = R.C :=
  ⟨R.dks_imp hv, fun ⟨x, y, hx, hy, hxy⟩ => R.imp_dks hv x y hx hy hxy⟩

/-- **Theorem 1 (modular-width bound).** One substitution of `(d + 2) q + 4` threshold graphs. -/
theorem modularWidth_le (hv : R.Valid) :
    HasModularWidthAtMost R.redGraph ((R.d + 2) * R.q + 4) := by
  obtain ⟨t, ht, e⟩ := substGraph_hasModularWidthAtMost R.quot R.module fun p =>
    threshold_isCographRealizable _ _ _ (by have := R.Lm_pos hv p; omega)
  refine ⟨t, ht.trans (le_of_eq ?_), e⟩
  rw [Mod.card_eq]
  have hm := two_mul_card_pe R.F hv.hreg
  rw [hm]
  ring

end RedData

/-! ## Partitioned Subgraph Isomorphism -/

/-- `PSI(F, G_in)`: one vertex `φ i ∈ V_i` per class with `φ i φ j ∈ E(G_in)` for every edge
`ij` of `F`. The host vertex set `V_1 ⊔ ⋯ ⊔ V_q` is `Fin q × Fin n`. -/
def PSI {q n : ℕ} (F : SimpleGraph (Fin q)) (Gin : SimpleGraph (Fin q × Fin n)) : Prop :=
  ∃ φ : Fin q → Fin n, ∀ i j, F.Adj i j → Gin.Adj (i, φ i) (j, φ j)

/-- Label `t ∈ [1, qn]` of the host vertex `(i, u)`. -/
def label {q n : ℕ} (i : Fin q) (u : Fin n) : ℕ := (finProdFinEquiv (i, u) : ℕ) + 1

theorem label_le {q n : ℕ} (i : Fin q) (u : Fin n) : label i u ≤ q * n :=
  (finProdFinEquiv (i, u)).isLt

theorem label_inj {q n : ℕ} {i j : Fin q} {u v : Fin n} (h : label i u = label j v) :
    i = j ∧ u = v := by
  have h' : finProdFinEquiv (i, u) = finProdFinEquiv (j, v) := Fin.ext (by unfold label at h; omega)
  exact Prod.mk.inj (finProdFinEquiv.injective h')

/-- The smallest prime `p > 2qn`. -/
def psiPrime (q n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (2 * q * n + 1))

theorem psiPrime_spec (q n : ℕ) : 2 * q * n + 1 ≤ psiPrime q n ∧ (psiPrime q n).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (2 * q * n + 1))

/-- The Sidon code `a(i, u)` of a host vertex. -/
def code {q n : ℕ} (i : Fin q) (u : Fin n) : ℕ := sidonCode (psiPrime q n) (label i u)

section PSIReduction

variable {q n : ℕ} (F : SimpleGraph (Fin q)) [DecidableRel F.Adj]
  (Gin : SimpleGraph (Fin q × Fin n)) [DecidableRel Gin.Adj] (d : ℕ)

/-- The reduction data for a PSI instance: `A = 4p²`, `S_{X_i} = {a(i, u)}` and
`S_{Y_e} = {3A - a(i, u) - a(j, v) : (i, u)(j, v) ∈ E(G_in)}` for `e = {i, j}`. -/
def psiData : RedData where
  q := q
  F := F
  decF := inferInstance
  d := d
  A := 4 * psiPrime q n ^ 2
  SX i := univ.image fun u : Fin n => code i u
  SY e := (univ.filter fun uv : Fin n × Fin n => Gin.Adj (e.1.1, uv.1) (e.1.2, uv.2)).image
    fun uv => 3 * (4 * psiPrime q n ^ 2) - code e.1.1 uv.1 - code e.1.2 uv.2

theorem code_bounds (i : Fin q) (u : Fin n) :
    Even (code i u) ∧ 2 ≤ code i u ∧ code i u ≤ 4 * psiPrime q n ^ 2 := by
  obtain ⟨hp1, -⟩ := psiPrime_spec q n
  have hl := label_le i u
  have hqn : q * n ≤ 2 * q * n := by nlinarith
  have hb := sidonCode_bounds (psiPrime q n) (label i u) (by omega) (by unfold label; omega)
    (by omega)
  exact ⟨sidonCode_even _ _, hb⟩

theorem psiData_valid (hreg : F.IsRegularOfDegree d) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hE : ∀ i j, F.Adj i j → ∃ u v, Gin.Adj (i, u) (j, v)) : (psiData F Gin d).Valid where
  hreg := hreg
  hd := hd
  hA := by
    have := (psiPrime_spec q n).2.one_lt
    show 1 ≤ 4 * psiPrime q n ^ 2
    nlinarith
  SX_ne i := ⟨_, mem_image_of_mem _ (mem_univ ⟨0, hn⟩)⟩
  SX_mem i x hx := by
    obtain ⟨u, -, rfl⟩ := mem_image.1 hx
    have := code_bounds (q := q) (n := n) i u
    exact ⟨this.1, by omega, this.2.2⟩
  SY_ne e := by
    obtain ⟨u, v, huv⟩ := hE e.1.1 e.1.2 e.2.2
    exact ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ (u, v), huv⟩)⟩
  SY_mem e y hy := by
    obtain ⟨⟨u, v⟩, -, rfl⟩ := mem_image.1 hy
    have h1 := code_bounds (q := q) (n := n) e.1.1 u
    have h2 := code_bounds (q := q) (n := n) e.1.2 v
    have hev : Even (3 * (4 * psiPrime q n ^ 2)) := ⟨6 * psiPrime q n ^ 2, by ring⟩
    have hp := (psiPrime_spec q n).2.one_lt
    have hA : 1 ≤ psiPrime q n ^ 2 := Nat.one_le_pow _ _ (by omega)
    refine ⟨(hev.tsub h1.1).tsub h2.1, ?_, ?_⟩
    · have h1' : code e.1.1 u ≤ 4 * psiPrime q n ^ 2 := (code_bounds (q := q) (n := n) _ _).2.2
      have h2' : code e.1.2 v ≤ 4 * psiPrime q n ^ 2 := (code_bounds (q := q) (n := n) _ _).2.2
      show 1 ≤ 3 * (4 * psiPrime q n ^ 2) - code e.1.1 u - code e.1.2 v
      omega
    · show 3 * (4 * psiPrime q n ^ 2) - code e.1.1 u - code e.1.2 v ≤ 3 * (4 * psiPrime q n ^ 2)
      omega

theorem code_sidon (hq : 1 ≤ q) (hn : 1 ≤ n) {i j : Fin q} (hij : i ≠ j) {u u' : Fin n}
    {v v' : Fin n} (h : code i u + code j v = code i u' + code j v') : u = u' ∧ v = v' := by
  obtain ⟨hp1, hpp⟩ := psiPrime_spec q n
  have hp2 : psiPrime q n ≠ 2 := by
    have : 3 ≤ 2 * q * n + 1 := by nlinarith
    omega
  have hqn : q * n ≤ 2 * q * n := by nlinarith
  have hlt : ∀ (a : Fin q) (b : Fin n), label a b < psiPrime q n := fun a b => by
    have := label_le a b
    omega
  rcases sidonCode_sidon hpp hp2 (hlt i u) (hlt i u') (hlt j v') h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact ⟨(label_inj h1).2, (label_inj h2).2⟩
  · exact absurd (label_inj h1).1 hij

theorem psi_iff_offsets (hq : 1 ≤ q) (hn : 1 ≤ n) :
    PSI F Gin ↔ ∃ x : Fin q → ℕ, ∃ y : PE F → ℕ, (∀ i, x i ∈ (psiData F Gin d).SX i) ∧
      (∀ e, y e ∈ (psiData F Gin d).SY e) ∧ ∀ e, x e.1.1 + x e.1.2 + y e = (psiData F Gin d).C := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun i => code i (φ i), fun e => 3 * (4 * psiPrime q n ^ 2) - code e.1.1 (φ e.1.1) -
      code e.1.2 (φ e.1.2), fun i => mem_image_of_mem _ (mem_univ _), fun e =>
      mem_image.2 ⟨(φ e.1.1, φ e.1.2), mem_filter.2 ⟨mem_univ _, hφ _ _ e.2.2⟩, rfl⟩, fun e => ?_⟩
    have h1 := code_bounds (q := q) (n := n) e.1.1 (φ e.1.1)
    have h2 := code_bounds (q := q) (n := n) e.1.2 (φ e.1.2)
    show code e.1.1 (φ e.1.1) + code e.1.2 (φ e.1.2) +
      (3 * (4 * psiPrime q n ^ 2) - code e.1.1 (φ e.1.1) - code e.1.2 (φ e.1.2)) =
        3 * (4 * psiPrime q n ^ 2)
    omega
  · rintro ⟨x, y, hx, hy, hxy⟩
    have hx' : ∀ i, ∃ u, code i u = x i := fun i => by
      obtain ⟨u, -, hu⟩ := mem_image.1 (hx i)
      exact ⟨u, hu⟩
    choose φ hφ using hx'
    have hedge : ∀ e : PE F, Gin.Adj (e.1.1, φ e.1.1) (e.1.2, φ e.1.2) := by
      intro e
      obtain ⟨⟨u, v⟩, huv, hyuv⟩ := mem_image.1 (hy e)
      dsimp only at hyuv
      rw [mem_filter] at huv
      have h1 := code_bounds (q := q) (n := n) e.1.1 u
      have h2 := code_bounds (q := q) (n := n) e.1.2 v
      have hsum := hxy e
      rw [← hφ, ← hφ, ← hyuv] at hsum
      have hsum' : code e.1.1 (φ e.1.1) + code e.1.2 (φ e.1.2) = code e.1.1 u + code e.1.2 v := by
        change _ = 3 * (4 * psiPrime q n ^ 2) at hsum
        omega
      obtain ⟨rfl, rfl⟩ := code_sidon hq hn (ne_of_lt e.2.1) hsum'
      exact huv.2
    refine ⟨φ, fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne (F.ne_of_adj hij) with h | h
    · exact hedge ⟨(i, j), h, hij⟩
    · exact (hedge ⟨(j, i), h, hij.symm⟩).symm

/-- **Theorem 1** for the explicit reduction: if every edge class of `G_in` is non-empty, PSI
holds iff the reduction graph has `k` vertices inducing at least `T*` edges. -/
theorem psi_iff_dks (hreg : F.IsRegularOfDegree d) (hd : 1 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n)
    (hE : ∀ i j, F.Adj i j → ∃ u v, Gin.Adj (i, u) (j, v)) :
    PSI F Gin ↔ DkS (psiData F Gin d).redGraph (psiData F Gin d).k (psiData F Gin d).Tstar :=
  (psi_iff_offsets F Gin d hq hn).trans
    ((psiData F Gin d).dks_iff (psiData_valid F Gin d hreg hd hn hE)).symm

theorem psiData_modularWidth (hreg : F.IsRegularOfDegree d) (hd : 1 ≤ d)
    (hn : 1 ≤ n) (hE : ∀ i j, F.Adj i j → ∃ u v, Gin.Adj (i, u) (j, v)) :
    HasModularWidthAtMost (psiData F Gin d).redGraph ((d + 2) * q + 4) :=
  (psiData F Gin d).modularWidth_le (psiData_valid F Gin d hreg hd hn hE)

/-- **Theorem 1 (parts 1–2).** Every `d`-regular PSI instance maps to an equivalent DkS instance
on a graph of modular-width at most `(d + 2) q + 4`. Instances with an empty edge class map to
the edgeless graph on two vertices with `k = 2`, `T = 1`. -/
theorem psi_reduction (hreg : F.IsRegularOfDegree d) (hd : 1 ≤ d) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (k T : ℕ),
      (PSI F Gin ↔ DkS G k T) ∧ HasModularWidthAtMost G ((d + 2) * q + 4) := by
  by_cases hE : ∀ i j, F.Adj i j → ∃ u v, Gin.Adj (i, u) (j, v)
  · exact ⟨_, inferInstance, _, _, _, psi_iff_dks F Gin d hreg hd hq hn hE,
      psiData_modularWidth F Gin d hreg hd hn hE⟩
  · refine ⟨Fin (0 + 2), inferInstance, thresholdGraph 0 2 fun _ => 0, 2, 1, ?_,
      hasModularWidthAtMost_of_isCographRealizable
        (threshold_isCographRealizable 0 2 _ (by norm_num)) _⟩
    have hno : ¬ PSI F Gin := by
      rintro ⟨φ, hφ⟩
      exact hE fun i j hij => ⟨φ i, φ j, hφ i j hij⟩
    have hzero : ∀ S, edgeCount (thresholdGraph 0 2 fun _ => 0) S = 0 := by
      intro S
      have h := two_mul_edgeCount (thresholdGraph 0 2 fun _ => 0) S
      have hp : pairCount (thresholdGraph 0 2 fun _ => 0).Adj S = 0 := by
        unfold pairCount
        refine sum_eq_zero fun x _ => card_eq_zero.2 (filter_false_of_mem fun y _ h => ?_)
        exact absurd h.2 (by omega)
      omega
    refine ⟨fun h => absurd h hno, fun ⟨S, _, hS⟩ => ?_⟩
    rw [hzero] at hS
    omega

end PSIReduction

/-! ## Corollary 4: complementation -/

/-- `|E(Ḡ[S])| + |E(G[S])| = |S|(|S| - 1)/2`, doubled. -/
theorem edgeCount_compl_add {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    2 * edgeCount Gᶜ S + 2 * edgeCount G S = #S * (#S - 1) := by
  rw [two_mul_edgeCount, two_mul_edgeCount]
  unfold pairCount
  rw [← sum_add_distrib]
  have h : ∀ x ∈ S, #(S.filter (Gᶜ.Adj x)) + #(S.filter (G.Adj x)) = #S - 1 := by
    intro x hx
    rw [← card_erase_of_mem hx, ← card_union_of_disjoint]
    · congr 1
      ext y
      simp only [mem_union, mem_filter, mem_erase, SimpleGraph.compl_adj]
      constructor
      · rintro (⟨hy, hxy, -⟩ | ⟨hy, hxy⟩)
        · exact ⟨Ne.symm hxy, hy⟩
        · exact ⟨Ne.symm (G.ne_of_adj hxy), hy⟩
      · rintro ⟨hyx, hy⟩
        by_cases hxy : G.Adj x y
        · exact Or.inr ⟨hy, hxy⟩
        · exact Or.inl ⟨hy, Ne.symm hyx, hxy⟩
    · exact disjoint_filter.2 fun y _ h1 h2 => h1.2 h2
  rw [sum_congr rfl h, sum_const, smul_eq_mul]

end DensestKSubgraphModularWidth
