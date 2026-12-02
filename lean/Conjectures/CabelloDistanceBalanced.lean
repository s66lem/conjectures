import Mathlib

/-!
# Making graphs distance-balanced

S. Cabello, *Making Graphs Distance-Balanced*, in E. D. Demaine, M. T. Hajiaghayi, D. Marx,
*09511 Open Problems -- Parameterized complexity and approximation algorithms*, Dagstuhl Seminar
Proceedings 09511 (2010), p. 6; S. Cabello and P. Lukšič, *The complexity of obtaining a
distance-balanced graph*, Electron. J. Combin. 18(1) (2011), #P49.

A connected graph is distance-balanced if all transmissions `σ(v) = ∑_u d(v,u)` agree, and
strongly distance-balanced if every distance layer `|{u : d(v,u) = r}|` is independent of `v`.

Contents.
* Definitions: transmission, distance layers, (strongly) distance-balanced graphs, and the
  problems DBEA, Strong-DBEA, DBED, Strong-DBED, Dominating Set.
* Structure: strongly distance-balanced implies distance-balanced and regular; the identity
  `σ(v) + deg(v) = 2(N-1) + ∑_u (d(v,u) - 2)`; Cabello-Lukšič Lemma 2.1 (diameter at most 2:
  distance-balanced iff strongly distance-balanced iff regular).
* Theorem 2: degree locking for Strong-DBEA and Strong-DBED when `|V| > 2k`, and the exact
  reduction of both problems to an explicit candidate family of size at most `(2k^2+1)^k`.
* Theorem 1: correctness of the Dominating Set to DBEA reduction for every regular diameter-3
  graph with the distance-3 structure and adjacency pattern of the construction (`AddFrame`);
  the same graphs are NO-instances of Strong-DBEA.
* Theorem 3: correctness of the Dominating Set to DBED and Strong-DBED reduction for every graph
  with the degree, adjacency and common-neighbour pattern of the construction (`DelFrame`).

The existence of graphs satisfying `AddFrame` and `DelFrame` (the padding Lemmas 1-4 and 6),
running times, and the transfer of W[2]-hardness, ETH lower bounds and NP-hardness along the
reductions are proved in `paper.tex` and checked on instances by `verify.py`.
-/

open Finset

open scoped Classical

noncomputable section

namespace CabelloDistanceBalanced

/-! ## Distances -/

section Dist

variable {V : Type*} {G : SimpleGraph V}

theorem dist_le_two_of_adj_adj {a b c : V} (h1 : G.Adj a c) (h2 : G.Adj c b) :
    G.dist a b ≤ 2 := by
  have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))
  simpa using this

theorem exists_adj_adj_of_dist_eq_two {a b : V} (h : G.dist a b = 2) :
    ∃ c, G.Adj a c ∧ G.Adj c b := by
  have hr : G.Reachable a b := SimpleGraph.Reachable.of_dist_ne_zero (by omega)
  have h' := hr.coe_dist_eq_edist
  rw [h] at h'
  obtain ⟨_, _, c, hc⟩ := SimpleGraph.edist_eq_two_iff.mp (by exact_mod_cast h'.symm)
  rw [SimpleGraph.mem_commonNeighbors] at hc
  exact ⟨c, hc.1, hc.2.symm⟩

theorem three_le_dist (hc : G.Connected) {a b : V} (hne : a ≠ b) (hna : ¬G.Adj a b)
    (hno : ∀ c, G.Adj a c → ¬G.Adj c b) : 3 ≤ G.dist a b := by
  have h0 := hc.pos_dist_of_ne hne
  have h1 : G.dist a b ≠ 1 := fun h => hna (SimpleGraph.dist_eq_one_iff_adj.mp h)
  by_contra hlt
  obtain ⟨c, hac, hcb⟩ := exists_adj_adj_of_dist_eq_two (show G.dist a b = 2 by omega)
  exact hno c hac hcb

theorem dist_anti_of_le {G' : SimpleGraph V} (hle : G ≤ G') (hc : G.Connected) (u v : V) :
    G'.dist u v ≤ G.dist u v :=
  (hc.preconnected u v).dist_anti hle

theorem dist_le_two_of_close {a b : V} (h : a = b ∨ G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b) :
    G.dist a b ≤ 2 := by
  rcases h with rfl | hab | ⟨c, hac, hcb⟩
  · simp
  · have := SimpleGraph.dist_eq_one_iff_adj.mpr hab
    omega
  · exact dist_le_two_of_adj_adj hac hcb

theorem connected_of_close [Nonempty V]
    (h : ∀ a b, a = b ∨ G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b) : G.Connected := by
  refine ⟨fun a b => ?_⟩
  rcases h a b with rfl | hab | ⟨c, hac, hcb⟩
  · exact SimpleGraph.Reachable.refl _
  · exact hab.reachable
  · exact hac.reachable.trans hcb.reachable

theorem adj_disjoint {F : SimpleGraph V} (h : Disjoint G F) {a b : V} (hG : G.Adj a b)
    (hF : F.Adj a b) : False := by
  have : (G ⊓ F).Adj a b := (SimpleGraph.inf_adj G F a b).mpr ⟨hG, hF⟩
  rw [disjoint_iff.mp h] at this
  simp at this

theorem disjoint_of_adj {F : SimpleGraph V} (h : ∀ a b, G.Adj a b → F.Adj a b → False) :
    Disjoint G F := by
  rw [disjoint_iff]
  ext a b
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
  exact h a b

end Dist

/-! ## Definitions -/

section Defs

variable {V : Type*} [Fintype V]

/-- The transmission `σ_G(v) = ∑_u d_G(v,u)`. -/
def transmission (G : SimpleGraph V) (v : V) : ℕ := ∑ u, G.dist v u

/-- A connected graph all of whose transmissions are equal. -/
def IsDistanceBalanced (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u v, transmission G u = transmission G v

/-- The distance layer `d_r(v) = |{u : d(v,u) = r}|`. -/
def layer (G : SimpleGraph V) (v : V) (r : ℕ) : ℕ :=
  (univ.filter fun u => G.dist v u = r).card

/-- A connected graph whose distance layers do not depend on the vertex (distance-degree
regular). -/
def IsStronglyDistanceBalanced (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u v r, layer G u r = layer G v r

/-- DBEA: at most `k` non-edges can be added to obtain a distance-balanced graph. -/
def DBEA (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : SimpleGraph V, Disjoint G F ∧ F.edgeFinset.card ≤ k ∧ IsDistanceBalanced (G ⊔ F)

/-- Strong-DBEA: at most `k` non-edges can be added to obtain a strongly distance-balanced
graph. -/
def StrongDBEA (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : SimpleGraph V, Disjoint G F ∧ F.edgeFinset.card ≤ k ∧
    IsStronglyDistanceBalanced (G ⊔ F)

/-- DBED: at most `k` edges can be deleted to obtain a connected distance-balanced graph. -/
def DBED (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : SimpleGraph V, F ≤ G ∧ F.edgeFinset.card ≤ k ∧ IsDistanceBalanced (G \ F)

/-- Strong-DBED: at most `k` edges can be deleted to obtain a connected strongly
distance-balanced graph. -/
def StrongDBED (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : SimpleGraph V, F ≤ G ∧ F.edgeFinset.card ≤ k ∧ IsStronglyDistanceBalanced (G \ F)

/-- `U` dominates `G`: every vertex lies in `U` or has a neighbour in `U`. -/
def IsDominatingSet (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ v, v ∈ U ∨ ∃ u ∈ U, G.Adj u v

/-- Dominating Set: `G` has a dominating set with at most `k` vertices. -/
def HasDominatingSetOfSize (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ U : Finset V, U.card ≤ k ∧ IsDominatingSet G U

/-- The excess `∑_u (d(v,u) - 2)` (truncated subtraction). -/
def excess (G : SimpleGraph V) (v : V) : ℕ := ∑ u, (G.dist v u - 2)

/-- Common neighbours of `a` and `b`. -/
def commonNbrs (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter fun c => G.Adj a c ∧ G.Adj c b

/-- Vertices incident to an edge of `F`. -/
def touched (F : SimpleGraph V) : Finset V :=
  univ.filter fun v => ∃ w, F.Adj v w

end Defs

/-! ## Basic counting -/

section Counting

variable {V : Type*} [Fintype V]

theorem degree_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = (univ.filter (G.Adj v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

theorem degree_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = ∑ u, if G.Adj v u then 1 else 0 := by
  rw [degree_eq_card_filter, Finset.card_filter]

theorem degree_zero_of_untouched {F : SimpleGraph V} [DecidableRel F.Adj] {v : V} (h : ∀ w, ¬F.Adj v w) :
    F.degree v = 0 := by
  rw [degree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun w _ => h w

theorem untouched_of_degree_zero {F : SimpleGraph V} [DecidableRel F.Adj] {v : V} (h : F.degree v = 0) :
    ∀ w, ¬F.Adj v w := by
  intro w hw
  have := hw.degree_pos_left
  omega

theorem sum_ite_ne_eq (v : V) :
    ∑ u : V, (if u = v then 0 else 2) = 2 * (Fintype.card V - 1) := by
  have h1 : ∑ u : V, (if u = v then 0 else 2) + ∑ u : V, (if u = v then 2 else 0) =
      ∑ _u : V, 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> omega
  have h2 : ∑ u : V, (if u = v then 2 else 0) = 2 := by simp
  have h3 : ∑ _u : V, (2 : ℕ) = 2 * Fintype.card V := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h4 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- `σ(v) + deg(v) = 2(N-1) + ∑_u (d(v,u) - 2)` for connected graphs. -/
theorem transmission_add_degree {G : SimpleGraph V} [DecidableRel G.Adj] (hc : G.Connected) (v : V) :
    transmission G v + G.degree v = 2 * (Fintype.card V - 1) + excess G v := by
  rw [transmission, degree_eq_sum, excess, ← sum_ite_ne_eq v, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : G.Adj v u
    · have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rw [if_pos hadj, if_neg huv]
      omega
    · have h1 := hc.one_lt_dist_of_ne_of_not_adj (Ne.symm huv) hadj
      rw [if_neg hadj, if_neg huv]
      omega

theorem excess_eq_zero_iff {G : SimpleGraph V} {v : V} :
    excess G v = 0 ↔ ∀ u, G.dist v u ≤ 2 := by
  simp [excess, Finset.sum_eq_zero_iff, Nat.sub_eq_zero_iff_le]

theorem excess_eq_card_of_le_three {G : SimpleGraph V} {v : V} (h : ∀ u, G.dist v u ≤ 3) :
    excess G v = (univ.filter fun u => G.dist v u = 3).card := by
  rw [excess, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  have := h u
  split_ifs <;> omega

theorem card_touched_le (F : SimpleGraph V) : (touched F).card ≤ 2 * F.edgeFinset.card := by
  have hsum : ∑ v, F.degree v = 2 * F.edgeFinset.card := by
    convert F.sum_degrees_eq_twice_card_edges
  calc (touched F).card = ∑ v ∈ touched F, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ v ∈ touched F, F.degree v := Finset.sum_le_sum fun v hv => by
        simp only [touched, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨w, hw⟩ := hv
        exact hw.degree_pos_left
    _ ≤ ∑ v, F.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := hsum

theorem exists_untouched {F : SimpleGraph V} {S : Finset V}
    (h : 2 * F.edgeFinset.card < S.card) : ∃ v ∈ S, ∀ w, ¬F.Adj v w := by
  by_contra hno
  push Not at hno
  have hsub : S ⊆ touched F := fun v hv => by
    simp only [touched, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hno v hv
  have h1 := Finset.card_le_card hsub
  have h2 := card_touched_le F
  omega

theorem degree_sup_of_disjoint {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    (h : Disjoint G F) (v : V) :
    (G ⊔ F).degree v = G.degree v + F.degree v := by
  rw [degree_eq_sum, degree_eq_sum, degree_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hG : G.Adj v u
  · have hF : ¬F.Adj v u := fun hF => adj_disjoint h hG hF
    simp [SimpleGraph.sup_adj, hG, hF]
  · by_cases hF : F.Adj v u <;> simp [SimpleGraph.sup_adj, hG, hF]

theorem degree_sdiff_add {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hle : F ≤ G) (v : V) :
    (G \ F).degree v + F.degree v = G.degree v := by
  rw [degree_eq_sum, degree_eq_sum, degree_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hF : F.Adj v u
  · have hG : G.Adj v u := hle hF
    simp [SimpleGraph.sdiff_adj, hG, hF]
  · by_cases hG : G.Adj v u <;> simp [SimpleGraph.sdiff_adj, hG, hF]

/-- At most `|E(F)|` common neighbours of `a` and `b` lose a connecting edge when `F` is
deleted. -/
theorem exists_common_avoiding {H F : SimpleGraph V} {a b : V}
    (hlt : F.edgeFinset.card < (commonNbrs H a b).card) :
    ∃ c, H.Adj a c ∧ H.Adj c b ∧ ¬F.Adj a c ∧ ¬F.Adj c b := by
  by_contra hno
  push Not at hno
  refine absurd (Finset.card_le_card_of_injOn
    (fun c => if F.Adj a c then s(a, c) else s(c, b)) ?_ ?_) (not_le.mpr hlt)
  · intro c hc
    simp only [commonNbrs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
    split_ifs with h
    · exact F.mem_edgeSet.mpr h
    · exact F.mem_edgeSet.mpr (hno c hc.1 hc.2 h)
  · intro c1 hc1 c2 hc2 heq
    simp only [commonNbrs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      at hc1 hc2
    simp only at heq
    split_ifs at heq
    · exact Sym2.congr_right.mp heq
    · rcases Sym2.eq_iff.mp heq with ⟨h3, -⟩ | ⟨-, h4⟩
      · subst h3
        exact absurd hc2.1 H.irrefl
      · exact h4
    · rcases Sym2.eq_iff.mp heq with ⟨h3, -⟩ | ⟨h3, -⟩
      · subst h3
        exact absurd hc1.1 H.irrefl
      · exact h3
    · exact Sym2.congr_left.mp heq

theorem card_filter_eq_of_iff {α ι : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (S : Finset ι) (f : ι → α) (hf : Function.Injective f) (hp : ∀ u, p u ↔ ∃ i ∈ S, f i = u) :
    (univ.filter p).card = S.card := by
  have : univ.filter p = S.image f := by
    ext u
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    exact hp u
  rw [this, Finset.card_image_of_injective _ hf]

theorem card_filter_eq_of_iff_univ {α ι : Type*} [Fintype α] [Fintype ι] (p : α → Prop)
    [DecidablePred p] (f : ι → α) (hf : Function.Injective f)
    (hp : ∀ u, p u ↔ ∃ i, u = f i) : (univ.filter p).card = Fintype.card ι := by
  rw [card_filter_eq_of_iff p univ f hf, Finset.card_univ]
  intro u
  rw [hp u]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩

theorem card_filter_eq_one_of_iff {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (w : α) (hp : ∀ u, p u ↔ u = w) : (univ.filter p).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨w, ?_⟩
  ext u
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and]
  exact hp u

theorem card_filter_eq_zero_of_iff {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (hp : ∀ u, ¬p u) : (univ.filter p).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun u _ => hp u

end Counting

/-! ## Distance layers and Cabello-Lukšič Lemma 2.1 -/

section Layers

variable {V : Type*} [Fintype V]

theorem dist_lt_card (G : SimpleGraph V) (u v : V) : G.dist u v < Fintype.card V := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
    rw [← hlen]
    exact hp.length_lt
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable hr]
    exact Fintype.card_pos_iff.mpr ⟨u⟩

theorem transmission_eq_sum_layer (G : SimpleGraph V) (v : V) :
    transmission G v = ∑ r ∈ range (Fintype.card V), r * layer G v r := by
  have h1 : ∀ u, G.dist v u = ∑ r ∈ range (Fintype.card V), if G.dist v u = r then r else 0 := by
    intro u
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (dist_lt_card G v u))]
  have h2 : ∀ r, r * layer G v r = ∑ u, if G.dist v u = r then r else 0 := by
    intro r
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, layer, mul_comm]
  rw [transmission, Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r _ => (h2 r).symm)

/-- Strongly distance-balanced graphs are distance-balanced. -/
theorem isDistanceBalanced_of_strong {G : SimpleGraph V} (h : IsStronglyDistanceBalanced G) :
    IsDistanceBalanced G := by
  refine ⟨h.1, fun u v => ?_⟩
  rw [transmission_eq_sum_layer, transmission_eq_sum_layer]
  exact Finset.sum_congr rfl fun r _ => by rw [h.2 u v r]

theorem layer_one (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : layer G v 1 = G.degree v := by
  rw [degree_eq_card_filter, layer]
  congr 1
  ext u
  simp [SimpleGraph.dist_eq_one_iff_adj]

/-- Strongly distance-balanced graphs are regular. -/
theorem regular_of_strong {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsStronglyDistanceBalanced G) (u v : V) :
    G.degree u = G.degree v := by
  rw [← layer_one, ← layer_one]
  exact h.2 u v 1

theorem layer_zero {G : SimpleGraph V} (hc : G.Connected) (v : V) : layer G v 0 = 1 := by
  rw [layer, Finset.card_eq_one]
  refine ⟨v, ?_⟩
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    hc.dist_eq_zero_iff]
  exact eq_comm

theorem layer_eq_zero_of_diam {G : SimpleGraph V} (hd : ∀ u w, G.dist u w ≤ 2) (v : V) {r : ℕ}
    (hr : 3 ≤ r) : layer G v r = 0 := by
  rw [layer, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ h
  have := hd v u
  omega

theorem sum_layer_of_diam {G : SimpleGraph V} (hd : ∀ u w, G.dist u w ≤ 2) (v : V) :
    layer G v 0 + layer G v 1 + layer G v 2 = Fintype.card V := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := range 3)
    (f := fun u => G.dist v u) (by
      intro u _
      have := hd v u
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
  rw [Finset.card_univ] at h
  rw [h]
  simp [Finset.sum_range_succ, layer]

theorem transmission_add_degree_of_diam {G : SimpleGraph V} [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ u w, G.dist u w ≤ 2) (v : V) :
    transmission G v + G.degree v = 2 * (Fintype.card V - 1) := by
  rw [transmission_add_degree hc, excess_eq_zero_iff.mpr (hd v), add_zero]

/-- Cabello-Lukšič Lemma 2.1, first part: on graphs of diameter at most 2, distance-balanced
means regular. -/
theorem diam_two_isDistanceBalanced_iff {G : SimpleGraph V} [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ u w, G.dist u w ≤ 2) :
    IsDistanceBalanced G ↔ ∀ u v, G.degree u = G.degree v := by
  constructor
  · rintro ⟨_, h⟩ u v
    have h1 := transmission_add_degree_of_diam hc hd u
    have h2 := transmission_add_degree_of_diam hc hd v
    have := h u v
    omega
  · intro h
    refine ⟨hc, fun u v => ?_⟩
    have h1 := transmission_add_degree_of_diam hc hd u
    have h2 := transmission_add_degree_of_diam hc hd v
    have := h u v
    omega

/-- Cabello-Lukšič Lemma 2.1, second part: on graphs of diameter at most 2, strongly
distance-balanced means regular. -/
theorem diam_two_isStronglyDistanceBalanced_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected)
    (hd : ∀ u w, G.dist u w ≤ 2) :
    IsStronglyDistanceBalanced G ↔ ∀ u v, G.degree u = G.degree v := by
  constructor
  · exact fun h => regular_of_strong h
  · intro h
    refine ⟨hc, fun u v r => ?_⟩
    rcases Nat.lt_or_ge r 3 with hr | hr
    · interval_cases r
      · rw [layer_zero hc, layer_zero hc]
      · rw [layer_one, layer_one, h u v]
      · have hu := sum_layer_of_diam hd u
        have hv := sum_layer_of_diam hd v
        rw [layer_zero hc, layer_one] at hu
        rw [layer_zero hc, layer_one] at hv
        have := h u v
        omega
    · rw [layer_eq_zero_of_diam hd u hr, layer_eq_zero_of_diam hd v hr]

theorem diam_two_isDistanceBalanced_iff_strong {G : SimpleGraph V} (hc : G.Connected)
    (hd : ∀ u w, G.dist u w ≤ 2) :
    IsDistanceBalanced G ↔ IsStronglyDistanceBalanced G := by
  rw [diam_two_isDistanceBalanced_iff hc hd, diam_two_isStronglyDistanceBalanced_iff hc hd]

theorem strongDBEA_imp_DBEA {G : SimpleGraph V} {k : ℕ} (h : StrongDBEA G k) : DBEA G k := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, h2, isDistanceBalanced_of_strong h3⟩

theorem strongDBED_imp_DBED {G : SimpleGraph V} {k : ℕ} (h : StrongDBED G k) : DBED G k := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, h2, isDistanceBalanced_of_strong h3⟩

end Layers

/-! ## Theorem 2: degree locking and the bounded candidate family -/

section Locking

variable {V : Type*} [Fintype V]

/-- If `G + F` is strongly distance-balanced, `|F| ≤ k` and `|V| > 2k`, then every vertex
reaches exactly the maximum degree of `G`. -/
theorem add_degree_lock {G F : SimpleGraph V} {k : ℕ} (hdis : Disjoint G F)
    (hk : F.edgeFinset.card ≤ k) (hn : 2 * k < Fintype.card V)
    (hs : IsStronglyDistanceBalanced (G ⊔ F)) (v : V) :
    G.degree v + F.degree v = G.maxDegree := by
  obtain ⟨v0, -, hv0⟩ := exists_untouched (F := F) (S := univ)
    (by rw [Finset.card_univ]; omega)
  have hF0 := degree_zero_of_untouched hv0
  have : Nonempty V := ⟨v⟩
  obtain ⟨vm, hvm⟩ := G.exists_maximal_degree_vertex
  have h1 := degree_sup_of_disjoint hdis v
  have h2 := degree_sup_of_disjoint hdis v0
  have h3 := degree_sup_of_disjoint hdis vm
  have h4 := G.degree_le_maxDegree v0
  have e1 := regular_of_strong hs v v0
  have e2 := regular_of_strong hs vm v0
  omega

/-- If `G - F` is strongly distance-balanced, `|F| ≤ k` and `|V| > 2k`, then every vertex
drops exactly to the minimum degree of `G`. -/
theorem del_degree_lock {G F : SimpleGraph V} {k : ℕ} (hle : F ≤ G)
    (hk : F.edgeFinset.card ≤ k) (hn : 2 * k < Fintype.card V)
    (hs : IsStronglyDistanceBalanced (G \ F)) (v : V) :
    G.degree v = G.minDegree + F.degree v := by
  obtain ⟨v0, -, hv0⟩ := exists_untouched (F := F) (S := univ)
    (by rw [Finset.card_univ]; omega)
  have hF0 := degree_zero_of_untouched hv0
  have : Nonempty V := ⟨v⟩
  obtain ⟨vm, hvm⟩ := G.exists_minimal_degree_vertex
  have h1 := degree_sdiff_add hle v
  have h2 := degree_sdiff_add hle v0
  have h3 := degree_sdiff_add hle vm
  have h4 := G.minDegree_le_degree v0
  have e1 := regular_of_strong hs v v0
  have e2 := regular_of_strong hs vm v0
  omega

/-- The deficits `Δ(G) - deg(v)` sum to `2|F|` (in particular their sum is even). -/
theorem add_sum_deficit {G F : SimpleGraph V} {k : ℕ} (hdis : Disjoint G F)
    (hk : F.edgeFinset.card ≤ k) (hn : 2 * k < Fintype.card V)
    (hs : IsStronglyDistanceBalanced (G ⊔ F)) :
    ∑ v, (G.maxDegree - G.degree v) = 2 * F.edgeFinset.card := by
  have hsum : ∑ v, F.degree v = 2 * F.edgeFinset.card := by
    convert F.sum_degrees_eq_twice_card_edges
  rw [← hsum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := add_degree_lock hdis hk hn hs v
  omega

/-- The surpluses `deg(v) - δ(G)` sum to `2|F|`. -/
theorem del_sum_surplus {G F : SimpleGraph V} {k : ℕ} (hle : F ≤ G)
    (hk : F.edgeFinset.card ≤ k) (hn : 2 * k < Fintype.card V)
    (hs : IsStronglyDistanceBalanced (G \ F)) :
    ∑ v, (G.degree v - G.minDegree) = 2 * F.edgeFinset.card := by
  have hsum : ∑ v, F.degree v = 2 * F.edgeFinset.card := by
    convert F.sum_degrees_eq_twice_card_edges
  rw [← hsum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := del_degree_lock hle hk hn hs v
  omega

/-- Regular graphs that are not strongly distance-balanced are NO-instances of Strong-DBEA
whenever `|V| > 2k`. -/
theorem not_strongDBEA_of_regular {G : SimpleGraph V} {D k : ℕ} (hreg : ∀ v, G.degree v = D)
    (hns : ¬IsStronglyDistanceBalanced G) (hn : 2 * k < Fintype.card V) : ¬StrongDBEA G k := by
  rintro ⟨F, hdis, hk, hs⟩
  have hF : ∀ a b, ¬F.Adj a b := by
    intro a b hab
    have h1 := add_degree_lock hdis hk hn hs a
    have hpos := hab.degree_pos_left
    have : Nonempty V := ⟨a⟩
    obtain ⟨vm, hvm⟩ := G.exists_maximal_degree_vertex
    have := hreg vm
    have := hreg a
    omega
  have hGF : G ⊔ F = G := by
    ext a b
    simp [SimpleGraph.sup_adj, hF a b]
  exact hns (hGF ▸ hs)

/-- Vertices that can be touched by an optimal Strong-DBEA solution. -/
def lockBase (G : SimpleGraph V) (k : ℕ) : Finset V :=
  if Fintype.card V ≤ 2 * k then univ else univ.filter fun v => G.degree v < G.maxDegree

/-- Non-edges of `G` inside `S`. -/
def addPairs (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter fun e => ¬e.IsDiag ∧ e ∉ G.edgeSet

/-- The Strong-DBEA search space. -/
def addCandidates (G : SimpleGraph V) (k : ℕ) : Finset (Finset (Sym2 V)) :=
  if (lockBase G k).card ≤ 2 * k then
    (addPairs G (lockBase G k)).powerset.filter fun E => E.card ≤ k
  else ∅

/-- Vertices that can be touched by an optimal Strong-DBED solution. -/
def delBase (G : SimpleGraph V) (k : ℕ) : Finset V :=
  if Fintype.card V ≤ 2 * k then univ else univ.filter fun v => G.minDegree < G.degree v

/-- Edges of `G` inside `S`. -/
def delPairs (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter fun e => e ∈ G.edgeSet

/-- The Strong-DBED search space. -/
def delCandidates (G : SimpleGraph V) (k : ℕ) : Finset (Finset (Sym2 V)) :=
  if (delBase G k).card ≤ 2 * k then
    (delPairs G (delBase G k)).powerset.filter fun E => E.card ≤ k
  else ∅

/-- Theorem 2 (Strong-DBEA): the problem reduces exactly to the candidate family. -/
theorem strongDBEA_iff_candidates (G : SimpleGraph V) (k : ℕ) :
    StrongDBEA G k ↔ ∃ E ∈ addCandidates G k,
      IsStronglyDistanceBalanced (G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) := by
  constructor
  · rintro ⟨F, hdis, hk, hs⟩
    refine ⟨F.edgeFinset, ?_, ?_⟩
    · have hbase : (lockBase G k).card ≤ 2 * k ∧ ∀ a b, F.Adj a b → a ∈ lockBase G k := by
        by_cases hn : Fintype.card V ≤ 2 * k
        · simp only [lockBase, if_pos hn]
          exact ⟨by rw [Finset.card_univ]; exact hn, fun _ _ _ => Finset.mem_univ _⟩
        · simp only [lockBase, if_neg hn]
          have hn' : 2 * k < Fintype.card V := by omega
          refine ⟨?_, fun a b hab => ?_⟩
          · have hsub : univ.filter (fun v => G.degree v < G.maxDegree) ⊆ touched F := by
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              have := add_degree_lock hdis hk hn' hs v
              have hpos : 0 < F.degree v := by omega
              obtain ⟨w, hw⟩ := (SimpleGraph.degree_pos_iff_exists_adj F v).mp hpos
              simp only [touched, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨w, hw⟩
            have h1 := Finset.card_le_card hsub
            have h2 := card_touched_le F
            omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := add_degree_lock hdis hk hn' hs a
            have := hab.degree_pos_left
            omega
      rw [addCandidates, if_pos hbase.1, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun e he => ?_, hk⟩
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        rw [addPairs, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
        exact ⟨⟨hbase.2 _ _ he, hbase.2 _ _ he.symm⟩, he.ne,
          fun hG => adj_disjoint hdis (G.mem_edgeSet.mp hG) he⟩
    · rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      exact hs
  · rintro ⟨E, hE, hs⟩
    have hE' : E ⊆ addPairs G (lockBase G k) ∧ E.card ≤ k := by
      unfold addCandidates at hE
      split_ifs at hE
      · simpa [Finset.mem_filter, Finset.mem_powerset] using hE
      · simp at hE
    refine ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 V)), ?_, ?_, hs⟩
    · refine disjoint_of_adj fun a b hG hF => ?_
      rw [SimpleGraph.fromEdgeSet_adj] at hF
      have := Finset.mem_filter.mp (hE'.1 (Finset.mem_coe.mp hF.1))
      exact this.2.2 (G.mem_edgeSet.mpr hG)
    · refine le_trans (Finset.card_le_card fun e he => ?_) hE'.2
      have he' : e ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeFinset := by convert he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet] at he'
      exact Finset.mem_coe.mp he'.1

/-- Theorem 2 (Strong-DBED): the problem reduces exactly to the candidate family. -/
theorem strongDBED_iff_candidates (G : SimpleGraph V) (k : ℕ) :
    StrongDBED G k ↔ ∃ E ∈ delCandidates G k,
      IsStronglyDistanceBalanced (G \ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))) := by
  constructor
  · rintro ⟨F, hle, hk, hs⟩
    refine ⟨F.edgeFinset, ?_, ?_⟩
    · have hbase : (delBase G k).card ≤ 2 * k ∧ ∀ a b, F.Adj a b → a ∈ delBase G k := by
        by_cases hn : Fintype.card V ≤ 2 * k
        · simp only [delBase, if_pos hn]
          exact ⟨by rw [Finset.card_univ]; exact hn, fun _ _ _ => Finset.mem_univ _⟩
        · simp only [delBase, if_neg hn]
          have hn' : 2 * k < Fintype.card V := by omega
          refine ⟨?_, fun a b hab => ?_⟩
          · have hsub : univ.filter (fun v => G.minDegree < G.degree v) ⊆ touched F := by
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              have := del_degree_lock hle hk hn' hs v
              have hpos : 0 < F.degree v := by omega
              obtain ⟨w, hw⟩ := (SimpleGraph.degree_pos_iff_exists_adj F v).mp hpos
              simp only [touched, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨w, hw⟩
            have h1 := Finset.card_le_card hsub
            have h2 := card_touched_le F
            omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := del_degree_lock hle hk hn' hs a
            have := hab.degree_pos_left
            omega
      rw [delCandidates, if_pos hbase.1, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun e he => ?_, hk⟩
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        rw [delPairs, Finset.mem_filter, Finset.mk_mem_sym2_iff]
        exact ⟨⟨hbase.2 _ _ he, hbase.2 _ _ he.symm⟩, G.mem_edgeSet.mpr (hle he)⟩
    · rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      exact hs
  · rintro ⟨E, hE, hs⟩
    have hE' : E ⊆ delPairs G (delBase G k) ∧ E.card ≤ k := by
      unfold delCandidates at hE
      split_ifs at hE
      · simpa [Finset.mem_filter, Finset.mem_powerset] using hE
      · simp at hE
    refine ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 V)), ?_, ?_, hs⟩
    · intro a b hF
      rw [SimpleGraph.fromEdgeSet_adj] at hF
      have := Finset.mem_filter.mp (hE'.1 (Finset.mem_coe.mp hF.1))
      exact G.mem_edgeSet.mp this.2
    · refine le_trans (Finset.card_le_card fun e he => ?_) hE'.2
      have he' : e ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeFinset := by convert he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet] at he'
      exact Finset.mem_coe.mp he'.1

theorem card_powerset_filter_le {α : Type*} (P : Finset α) (k : ℕ) :
    (P.powerset.filter fun E => E.card ≤ k).card ≤ (P.card + 1) ^ k := by
  have hsub : P.powerset.filter (fun E => E.card ≤ k) ⊆
      (range (k + 1)).biUnion fun j => P.powersetCard j := by
    intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    rw [Finset.mem_biUnion]
    exact ⟨E.card, Finset.mem_range.mpr (by omega), Finset.mem_powersetCard.mpr ⟨hE.1, rfl⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ range (k + 1), (P.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ range (k + 1), P.card.choose j := by simp [Finset.card_powersetCard]
    _ ≤ ∑ j ∈ range (k + 1), P.card ^ j * 1 ^ (k - j) * k.choose j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := Nat.choose_le_pow P.card j
        have h2 : 1 ≤ k.choose j := Nat.choose_pos (by rw [Finset.mem_range] at hj; omega)
        rw [one_pow, mul_one]
        calc P.card.choose j ≤ P.card ^ j := h1
          _ = P.card ^ j * 1 := (mul_one _).symm
          _ ≤ P.card ^ j * k.choose j := Nat.mul_le_mul_left _ h2
    _ = (P.card + 1) ^ k := by simpa using (add_pow P.card 1 k).symm

omit [Fintype V] in
theorem card_offDiag_sym2_le (S : Finset V) (P : Finset (Sym2 V))
    (hP : ∀ e ∈ P, e ∈ S.sym2 ∧ ¬e.IsDiag) : P.card ≤ S.card.choose 2 := by
  have hsub : P ⊆ S.sym2.filter (fun e => ¬e.IsDiag) := fun e he =>
    Finset.mem_filter.mpr (hP e he)
  have hdiag : (S.sym2.filter (fun e => e.IsDiag)).card = S.card := by
    have : S.sym2.filter (fun e => e.IsDiag) = S.image (fun a => s(a, a)) := by
      ext e
      induction e using Sym2.ind with
      | h x y =>
        rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, Finset.mem_image]
        constructor
        · rintro ⟨⟨hx, -⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨z, hz, hzz⟩
          rcases Sym2.eq_iff.mp hzz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨⟨hz, hz⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => (Sym2.eq_iff.mp h).elim (·.1) (·.1))]
  have hsplit := Finset.card_filter_add_card_filter_not (s := S.sym2) (fun e : Sym2 V => e.IsDiag)
  rw [hdiag, Finset.card_sym2] at hsplit
  have hc : (S.card + 1).choose 2 = S.card.choose 1 + S.card.choose 2 :=
    Nat.choose_succ_succ' S.card 1
  rw [Nat.choose_one_right] at hc
  have := Finset.card_le_card hsub
  omega

theorem choose_two_le (k : ℕ) : (2 * k).choose 2 ≤ 2 * k ^ 2 := by
  rw [Nat.choose_two_right]
  apply Nat.div_le_of_le_mul
  calc 2 * k * (2 * k - 1) ≤ 2 * k * (2 * k) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2 * (2 * k ^ 2) := by ring

/-- Theorem 2 (search-space size for Strong-DBEA): at most `(2k^2+1)^k` candidates. -/
theorem card_addCandidates_le (G : SimpleGraph V) (k : ℕ) :
    (addCandidates G k).card ≤ (2 * k ^ 2 + 1) ^ k := by
  unfold addCandidates
  split_ifs with h
  · calc _ ≤ ((addPairs G (lockBase G k)).card + 1) ^ k := card_powerset_filter_le _ k
      _ ≤ (2 * k ^ 2 + 1) ^ k := by
        apply Nat.pow_le_pow_left
        have h1 := card_offDiag_sym2_le (lockBase G k) (addPairs G (lockBase G k))
          (fun e he => by
            have := Finset.mem_filter.mp he
            exact ⟨this.1, this.2.1⟩)
        have h2 : (lockBase G k).card.choose 2 ≤ (2 * k).choose 2 := Nat.choose_le_choose 2 h
        have h3 := choose_two_le k
        omega
  · simp

/-- Theorem 2 (search-space size for Strong-DBED): at most `(2k^2+1)^k` candidates. -/
theorem card_delCandidates_le (G : SimpleGraph V) (k : ℕ) :
    (delCandidates G k).card ≤ (2 * k ^ 2 + 1) ^ k := by
  unfold delCandidates
  split_ifs with h
  · calc _ ≤ ((delPairs G (delBase G k)).card + 1) ^ k := card_powerset_filter_le _ k
      _ ≤ (2 * k ^ 2 + 1) ^ k := by
        apply Nat.pow_le_pow_left
        have h1 := card_offDiag_sym2_le (delBase G k) (delPairs G (delBase G k))
          (fun e he => by
            have := Finset.mem_filter.mp he
            exact ⟨this.1, G.not_isDiag_of_mem_edgeSet this.2⟩)
        have h2 : (delBase G k).card.choose 2 ≤ (2 * k).choose 2 := Nat.choose_le_choose 2 h
        have h3 := choose_two_le k
        omega
  · simp

end Locking

/-! ## Theorem 1: the edge-addition reduction -/

section AddReduction

/-- Active vertices of the edge-addition gadget: the hub `z`, the shadow hubs `z'_i`, the
selectors `s_{i,a}`, their shadows `s'_{i,a}`, and the universe vertices `t_b`. -/
abbrev Act (k n m : ℕ) : Type := Unit ⊕ Fin k ⊕ (Fin k × Fin n) ⊕ (Fin k × Fin n) ⊕ Fin m

variable {k n m : ℕ} {X : Type*}

/-- The hub `z`. -/
def hub : Act k n m ⊕ X := Sum.inl (Sum.inl ())

/-- The shadow hub `z'_i`. -/
def shub (i : Fin k) : Act k n m ⊕ X := Sum.inl (Sum.inr (Sum.inl i))

/-- The selector `s_{i,a}`. -/
def sel (i : Fin k) (a : Fin n) : Act k n m ⊕ X := Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, a))))

/-- The shadow selector `s'_{i,a}`. -/
def shd (i : Fin k) (a : Fin n) : Act k n m ⊕ X :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, a)))))

/-- The universe vertex `t_b`. -/
def elt (b : Fin m) : Act k n m ⊕ X := Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr b))))

theorem shub_inj {i j : Fin k} : (shub i : Act k n m ⊕ X) = shub j ↔ i = j := by
  simp [shub]

theorem sel_inj {i j : Fin k} {a b : Fin n} : (sel i a : Act k n m ⊕ X) = sel j b ↔ i = j ∧ a = b := by
  simp [sel]

theorem shd_inj {i j : Fin k} {a b : Fin n} : (shd i a : Act k n m ⊕ X) = shd j b ↔ i = j ∧ a = b := by
  simp [shd]

theorem vertex_cases (w : Act k n m ⊕ X) : w = hub ∨ (∃ i, w = shub i) ∨ (∃ i c, w = sel i c) ∨
    (∃ i c, w = shd i c) ∨ (∃ b, w = elt b) ∨ ∃ x, w = Sum.inr x := by
  rcases w with ((⟨⟩ | i | ⟨i, c⟩ | ⟨i, c⟩ | b) | x)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, c, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, c, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))))

/-- The distance-3 pairs of the construction (Lemma 4), one orientation each. -/
def FarRel (u v : Act k n m ⊕ X) : Prop :=
  (u = hub ∧ ((∃ i a, v = shd i a) ∨ ∃ b, v = elt b)) ∨ ∃ i a, u = shub i ∧ v = sel i a

/-- The added edges `z s_{i,a_i}` and `z'_i s'_{i,a_i}` of the completeness direction. -/
def addSol (a : Fin k → Fin n) : SimpleGraph (Act k n m ⊕ X) :=
  SimpleGraph.fromRel fun u v => ∃ i, (u = hub ∧ v = sel i (a i)) ∨ (u = shub i ∧ v = shd i (a i))

/-- The distance-3 pairs that survive in `H + F` for the completeness direction. -/
def FarSol (a : Fin k → Fin n) (v u : Act k n m ⊕ X) : Prop :=
  ∃ i, (v = hub ∧ u = shd i (a i)) ∨ (v = shd i (a i) ∧ u = hub) ∨
    (v = shub i ∧ u = sel i (a i)) ∨ (v = sel i (a i) ∧ u = shub i)

theorem addSol_adj (a : Fin k → Fin n) (u v : Act k n m ⊕ X) : (addSol a).Adj u v ↔
    ∃ i, (u = hub ∧ v = sel i (a i)) ∨ (u = sel i (a i) ∧ v = hub) ∨
      (u = shub i ∧ v = shd i (a i)) ∨ (u = shd i (a i) ∧ v = shub i) := by
  rw [addSol, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨i, h | h⟩ | ⟨i, h | h⟩⟩
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨i, Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
    · exact ⟨i, Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨by simp [hub, sel], Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by simp [hub, sel], Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by simp [shub, shd], Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by simp [shub, shd], Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem addSol_hub (a : Fin k → Fin n) (u : Act k n m ⊕ X) :
    (addSol a).Adj hub u ↔ ∃ i, u = sel i (a i) := by
  rw [addSol_adj]
  constructor
  · rintro ⟨i, ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact ⟨i, rfl⟩
    all_goals simp [hub, sel, shub, shd] at h
  · rintro ⟨i, rfl⟩
    exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

theorem addSol_shub (a : Fin k → Fin n) (i : Fin k) (u : Act k n m ⊕ X) :
    (addSol a).Adj (shub i) u ↔ u = shd i (a i) := by
  rw [addSol_adj]
  constructor
  · rintro ⟨j, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, rfl⟩ | ⟨h, -⟩⟩
    · simp [hub, shub] at h
    · simp [sel, shub] at h
    · obtain rfl := shub_inj.mp h
      rfl
    · simp [shd, shub] at h
  · rintro rfl
    exact ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

theorem addSol_sel (a : Fin k → Fin n) (i : Fin k) (c : Fin n) (u : Act k n m ⊕ X) :
    (addSol a).Adj (sel i c) u ↔ c = a i ∧ u = hub := by
  rw [addSol_adj]
  constructor
  · rintro ⟨j, ⟨h, -⟩ | ⟨h, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
    · simp [hub, sel] at h
    · obtain ⟨rfl, rfl⟩ := sel_inj.mp h
      exact ⟨rfl, rfl⟩
    · simp [sel, shub] at h
    · simp [sel, shd] at h
  · rintro ⟨rfl, rfl⟩
    exact ⟨i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem addSol_shd (a : Fin k → Fin n) (i : Fin k) (c : Fin n) (u : Act k n m ⊕ X) :
    (addSol a).Adj (shd i c) u ↔ c = a i ∧ u = shub i := by
  rw [addSol_adj]
  constructor
  · rintro ⟨j, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, rfl⟩⟩
    · simp [hub, shd] at h
    · simp [sel, shd] at h
    · simp [shd, shub] at h
    · obtain ⟨rfl, rfl⟩ := shd_inj.mp h
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨i, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

theorem addSol_elt (a : Fin k → Fin n) (b : Fin m) (u : Act k n m ⊕ X) :
    ¬(addSol a).Adj (elt b) u := by
  rw [addSol_adj]
  rintro ⟨i, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ <;> simp [hub, sel, shub, shd, elt] at h

theorem addSol_aux (a : Fin k → Fin n) (x : X) (u : Act k n m ⊕ X) :
    ¬(addSol a).Adj (Sum.inr x) u := by
  rw [addSol_adj]
  rintro ⟨i, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ <;> simp [hub, sel, shub, shd] at h

theorem farSol_symm {a : Fin k → Fin n} {v u : Act k n m ⊕ X} (h : FarSol a v u) :
    FarSol a u v := by
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨i, Or.inr (Or.inl ⟨h2, h1⟩)⟩
  · exact ⟨i, Or.inl ⟨h2, h1⟩⟩
  · exact ⟨i, Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))⟩
  · exact ⟨i, Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩

theorem farSol_hub (a : Fin k → Fin n) (u : Act k n m ⊕ X) :
    FarSol a hub u ↔ ∃ i, u = shd i (a i) := by
  constructor
  · rintro ⟨i, ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact ⟨i, rfl⟩
    all_goals simp [hub, shd, shub, sel] at h
  · rintro ⟨i, rfl⟩
    exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

theorem farSol_shub (a : Fin k → Fin n) (i : Fin k) (u : Act k n m ⊕ X) :
    FarSol a (shub i) u ↔ u = sel i (a i) := by
  constructor
  · rintro ⟨j, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, rfl⟩ | ⟨h, -⟩⟩
    · simp [hub, shub] at h
    · simp [shub, shd] at h
    · obtain rfl := shub_inj.mp h
      rfl
    · simp [shub, sel] at h
  · rintro rfl
    exact ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

theorem farSol_sel (a : Fin k → Fin n) (i : Fin k) (c : Fin n) (u : Act k n m ⊕ X) :
    FarSol a (sel i c) u ↔ c = a i ∧ u = shub i := by
  constructor
  · rintro ⟨j, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, rfl⟩⟩
    · simp [hub, sel] at h
    · simp [sel, shd] at h
    · simp [sel, shub] at h
    · obtain ⟨rfl, rfl⟩ := sel_inj.mp h
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨i, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

theorem farSol_shd (a : Fin k → Fin n) (i : Fin k) (c : Fin n) (u : Act k n m ⊕ X) :
    FarSol a (shd i c) u ↔ c = a i ∧ u = hub := by
  constructor
  · rintro ⟨j, ⟨h, -⟩ | ⟨h, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
    · simp [hub, shd] at h
    · obtain ⟨rfl, rfl⟩ := shd_inj.mp h
      exact ⟨rfl, rfl⟩
    · simp [shd, shub] at h
    · simp [shd, sel] at h
  · rintro ⟨rfl, rfl⟩
    exact ⟨i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

theorem farSol_elt (a : Fin k → Fin n) (b : Fin m) (u : Act k n m ⊕ X) :
    ¬FarSol a (elt b) u := by
  rintro ⟨i, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ <;> simp [hub, sel, shub, shd, elt] at h

theorem farSol_aux (a : Fin k → Fin n) (x : X) (u : Act k n m ⊕ X) :
    ¬FarSol a (Sum.inr x) u := by
  rintro ⟨i, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ <;> simp [hub, sel, shub, shd] at h

variable [Fintype X]

/-- The structural properties of the graph `H(G_0,k)` of Theorem 1 that the correctness proof
uses: `D`-regular, diameter 3 with exactly the distance-3 pairs of Lemma 4, hubs adjacent only to
auxiliary vertices, the co-matching between `S_i` and `S'_i`, the domination incidences between
`S_i` and `U`, and the size conditions `n > m + 4k`, `|Aux| > 4k`. -/
structure AddFrame (G0 : SimpleGraph (Fin m)) (H : SimpleGraph (Act k n m ⊕ X)) (D : ℕ) :
    Prop where
  regular : ∀ v, H.degree v = D
  connected : H.Connected
  dist_le_three : ∀ u v, H.dist u v ≤ 3
  far_of_dist : ∀ u v, H.dist u v = 3 → FarRel u v ∨ FarRel v u
  dist_hub_shd : ∀ i a, H.dist hub (shd i a) = 3
  dist_hub_elt : ∀ b, H.dist hub (elt b) = 3
  dist_shub_sel : ∀ i a, H.dist (shub i) (sel i a) = 3
  hub_adj : ∀ w, H.Adj hub w → ∃ x, w = Sum.inr x
  shub_adj : ∀ i w, H.Adj (shub i) w → ∃ x, w = Sum.inr x
  sel_shd : ∀ i a j b, H.Adj (sel i a) (shd j b) ↔ i = j ∧ a ≠ b
  sel_elt : ∀ i a b, H.Adj (sel i a) (elt b) ↔
    ∃ h : a.val < m, (⟨a.val, h⟩ : Fin m) = b ∨ G0.Adj ⟨a.val, h⟩ b
  sel_act : ∀ i a y, H.Adj (sel i a) (Sum.inl y) →
    (∃ j b, (Sum.inl y : Act k n m ⊕ X) = shd j b) ∨ ∃ b, (Sum.inl y : Act k n m ⊕ X) = elt b
  shd_act : ∀ i a y, H.Adj (shd i a) (Sum.inl y) → ∃ b, (Sum.inl y : Act k n m ⊕ X) = sel i b
  slots : m + 4 * k < n
  aux_large : 4 * k < Fintype.card X

variable {G0 : SimpleGraph (Fin m)} {H : SimpleGraph (Act k n m ⊕ X)} {D : ℕ}

theorem addFrame_aux_le_two (fr : AddFrame G0 H D) (x : X) (u : Act k n m ⊕ X) :
    H.dist (Sum.inr x) u ≤ 2 := by
  have h3 := fr.dist_le_three (Sum.inr x) u
  by_contra h
  rcases fr.far_of_dist (Sum.inr x) u (by omega) with hf | hf <;>
    simp [FarRel, hub, shub, sel, shd, elt] at hf

/-- Theorem 1, soundness: a DBEA solution with at most `2k` edges yields a dominating set of
size at most `k`. -/
theorem addFrame_sound (fr : AddFrame G0 H D) {F : SimpleGraph (Act k n m ⊕ X)}
    (hdis : Disjoint H F) (hk : F.edgeFinset.card ≤ 2 * k)
    (hdb : IsDistanceBalanced (H ⊔ F)) : HasDominatingSetOfSize G0 k := by
  have hc' : (H ⊔ F).Connected := hdb.1
  have hmono : ∀ u v, (H ⊔ F).dist u v ≤ H.dist u v :=
    dist_anti_of_le le_sup_left fr.connected
  have hauxe : ∀ x, excess (H ⊔ F) (Sum.inr x) = 0 := fun x =>
    excess_eq_zero_iff.mpr fun u => (hmono _ _).trans (addFrame_aux_le_two fr x u)
  obtain ⟨x0w, hx0mem, hx0⟩ := exists_untouched (F := F)
    (S := univ.image (Sum.inr : X → Act k n m ⊕ X)) (by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
      have := fr.aux_large
      omega)
  obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hx0mem
  have hF0 := degree_zero_of_untouched hx0
  -- every vertex `v` satisfies `excess = deg_F` in `H + F`
  have hinv : ∀ v, excess (H ⊔ F) v = F.degree v := by
    intro v
    have h1 := transmission_add_degree hc' v
    have h2 := transmission_add_degree hc' (Sum.inr x0)
    have h3 := degree_sup_of_disjoint hdis v
    have h4 := degree_sup_of_disjoint hdis (Sum.inr x0)
    have h5 := hdb.2 v (Sum.inr x0)
    have h6 := hauxe x0
    have h7 := fr.regular v
    have h8 := fr.regular (Sum.inr x0)
    omega
  have hauxF : ∀ x w, ¬F.Adj (Sum.inr x) w := fun x =>
    untouched_of_degree_zero (by rw [← hinv]; exact hauxe x)
  have hclose : ∀ v, (∀ w, ¬F.Adj v w) → ∀ u, (H ⊔ F).dist v u ≤ 2 := fun v hv =>
    excess_eq_zero_iff.mp (by rw [hinv]; exact degree_zero_of_untouched hv)
  -- a vertex at distance 3 from a hub can only get closer through an added edge at the hub
  have hshort : ∀ h u, H.dist h u = 3 → (∀ w, H.Adj h w → ∃ x, w = Sum.inr x) →
      (∀ w, ¬F.Adj u w) → ∃ y, F.Adj h y ∧ H.Adj y u := by
    intro h u hd hh hu
    have hle2 := hclose u hu h
    rw [SimpleGraph.dist_comm] at hle2
    have hne : h ≠ u := by
      rintro rfl
      simp at hd
    have hpos := hc'.pos_dist_of_ne hne
    rcases (show (H ⊔ F).dist h u = 1 ∨ (H ⊔ F).dist h u = 2 by omega) with h1 | h2
    · rw [SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.sup_adj] at h1
      rcases h1 with h1 | h1
      · rw [SimpleGraph.dist_eq_one_iff_adj.mpr h1] at hd
        omega
      · exact absurd h1.symm (hu h)
    · obtain ⟨c, hhc, hcu⟩ := exists_adj_adj_of_dist_eq_two h2
      simp only [SimpleGraph.sup_adj] at hhc hcu
      have hcuH : H.Adj c u := hcu.resolve_right fun hF => hu c hF.symm
      rcases hhc with hhc | hhc
      · obtain ⟨x, rfl⟩ := hh _ hhc
        have := dist_le_two_of_adj_adj hhc hcuH
        omega
      · exact ⟨c, hhc, hcuH⟩
  -- Step 3: the hub has an added edge into every colour class
  have hS3 : ∀ i, ∃ c, F.Adj hub (sel i c) := by
    intro i
    by_contra hno
    push Not at hno
    have hsub : univ.image (fun c => (shd i c : Act k n m ⊕ X)) ⊆ touched F := by
      intro w hw
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hw
      simp only [touched, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hu
      push Not at hu
      obtain ⟨y, hy, hyu⟩ := hshort hub (shd i c) (fr.dist_hub_shd i c) fr.hub_adj hu
      rcases y with y | y
      · obtain ⟨b, hb⟩ := fr.shd_act i c y hyu.symm
        rw [hb] at hy
        exact hno b hy
      · exact hauxF y hub hy.symm
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun c1 c2 h => (shd_inj.mp h).2), Finset.card_univ,
      Fintype.card_fin] at h1
    have h2 := card_touched_le F
    have := fr.slots
    omega
  -- Step 4: every shadow hub has an added edge into its shadow class
  have hS4 : ∀ i, ∃ c, F.Adj (shub i) (shd i c) := by
    intro i
    have hslots := fr.slots
    obtain ⟨w, hwmem, hw⟩ := exists_untouched (F := F)
      (S := univ.image (fun j : Fin (n - m) =>
        (sel i ⟨m + j.val, by have := j.isLt; omega⟩ : Act k n m ⊕ X))) (by
        rw [Finset.card_image_of_injective _ (fun j1 j2 h => by
          have h' : m + j1.val = m + j2.val := congrArg Fin.val (sel_inj.mp h).2
          exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
        omega)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hwmem
    obtain ⟨y, hy, hyu⟩ := hshort (shub i) _ (fr.dist_shub_sel i _) (fr.shub_adj i) hw
    rcases y with y | y
    · rcases fr.sel_act i _ y hyu.symm with ⟨j', b, hb⟩ | ⟨b, hb⟩
      · rw [hb] at hyu hy
        obtain ⟨hij, -⟩ := (fr.sel_shd i _ j' b).mp hyu.symm
        rw [← hij] at hy
        exact ⟨b, hy⟩
      · rw [hb] at hyu
        obtain ⟨hlt, -⟩ := (fr.sel_elt i _ b).mp hyu.symm
        have : m + j.val < m := hlt
        omega
    · exact absurd hy.symm (hauxF y _)
  -- Step 5: these 2k edges are all of F
  choose a ha using hS3
  choose b hb using hS4
  let e : Fin k ⊕ Fin k → Sym2 (Act k n m ⊕ X) :=
    Sum.elim (fun i => s(hub, sel i (a i))) (fun i => s(shub i, shd i (b i)))
  have he_inj : Function.Injective e := by
    rintro (i | i) (j | j) h <;> simp [e, hub, shub, sel, shd] at h ⊢ <;> tauto
  have hsubE : univ.image e ⊆ F.edgeFinset := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    rw [SimpleGraph.mem_edgeFinset]
    rcases j with i | i
    · exact ha i
    · exact hb i
  have hcardE : (univ.image e).card = 2 * k := by
    rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
    ring
  have hEq : univ.image e = F.edgeFinset := Finset.eq_of_subset_of_card_le hsubE (by omega)
  have hclass : ∀ y, F.Adj hub y → ∃ i, y = sel i (a i) := by
    intro y hy
    have hmem : s(hub, y) ∈ univ.image e := by
      rw [hEq, SimpleGraph.mem_edgeFinset]
      exact hy
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    rcases j with i | i
    · have hj' : s(hub, sel i (a i)) = s(hub, y) := hj
      exact ⟨i, (Sym2.congr_right.mp hj').symm⟩
    · have hj' : s(shub i, shd i (b i)) = s(hub, y) := hj
      simp [hub, shub, shd] at hj'
  -- Step 6: domination
  refine ⟨univ.filter (fun b0 : Fin m => ∃ i, (a i).val = b0.val), ?_, ?_⟩
  · have h1 : (univ.filter (fun b0 : Fin m => ∃ i, (a i).val = b0.val)).card ≤
        (univ.image (fun i => (a i).val)).card := by
      apply Finset.card_le_card_of_injOn (fun b0 : Fin m => b0.val)
      · intro b0 hb0
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb0
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
        exact hb0
      · intro x _ y _ hxy
        exact Fin.ext hxy
    have h2 := Finset.card_image_le (s := (univ : Finset (Fin k))) (f := fun i => (a i).val)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  · intro b0
    have hu : ∀ w, ¬F.Adj (elt b0) w := by
      intro w hw
      have hmem : s(elt b0, w) ∈ univ.image e := by
        rw [hEq, SimpleGraph.mem_edgeFinset]
        exact hw
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      rcases j with i | i
      · have hj' : s(hub, sel i (a i)) = s(elt b0, w) := hj
        simp [hub, sel, elt] at hj'
      · have hj' : s(shub i, shd i (b i)) = s(elt b0, w) := hj
        simp [shub, shd, elt] at hj'
    obtain ⟨y, hy, hyu⟩ := hshort hub (elt b0) (fr.dist_hub_elt b0) fr.hub_adj hu
    obtain ⟨i, rfl⟩ := hclass y hy
    obtain ⟨hlt, hcase⟩ := (fr.sel_elt i (a i) b0).mp hyu
    have hmem : (⟨(a i).val, hlt⟩ : Fin m) ∈
        univ.filter (fun b0 : Fin m => ∃ i, (a i).val = b0.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩
    rcases hcase with h | h
    · left
      rw [← h]
      exact hmem
    · right
      exact ⟨_, hmem, h⟩

theorem addSol_disjoint (fr : AddFrame G0 H D) (a : Fin k → Fin n) : Disjoint H (addSol a) := by
  refine disjoint_of_adj fun u v hH hF => ?_
  rw [addSol_adj] at hF
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hF
  · obtain ⟨x, hx⟩ := fr.hub_adj _ hH
    simp [sel] at hx
  · obtain ⟨x, hx⟩ := fr.hub_adj _ hH.symm
    simp [sel] at hx
  · obtain ⟨x, hx⟩ := fr.shub_adj i _ hH
    simp [shd] at hx
  · obtain ⟨x, hx⟩ := fr.shub_adj i _ hH.symm
    simp [shd] at hx

theorem addSol_card (a : Fin k → Fin n) :
    (addSol (m := m) (X := X) a).edgeFinset.card ≤ 2 * k := by
  let e : Fin k ⊕ Fin k → Sym2 (Act k n m ⊕ X) :=
    Sum.elim (fun i => s(hub, sel i (a i))) (fun i => s(shub i, shd i (a i)))
  have hsub : (addSol (m := m) (X := X) a).edgeFinset ⊆ univ.image e := by
    intro x hx
    rw [SimpleGraph.mem_edgeFinset] at hx
    induction x using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet, addSol_adj] at hx
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hx
      · exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, Sym2.eq_swap⟩
      · exact Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, Sym2.eq_swap⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin k ⊕ Fin k)).card := Finset.card_image_le
    _ = 2 * k := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      ring

/-- In `H + F` (completeness direction) the distance-3 pairs are exactly `FarSol`. -/
theorem addFrame_far_iff (fr : AddFrame G0 H D) (a : Fin k → Fin n)
    (hdomA : ∀ b0, ∃ i, H.Adj (sel i (a i)) (elt b0)) (v u : Act k n m ⊕ X) :
    (H ⊔ addSol a).dist v u = 3 ↔ FarSol a v u := by
  have hc' : (H ⊔ addSol a).Connected := fr.connected.mono le_sup_left
  have hmono : ∀ u v, (H ⊔ addSol a).dist u v ≤ H.dist u v :=
    dist_anti_of_le le_sup_left fr.connected
  have L1 : ∀ i, (H ⊔ addSol a).dist hub (shd i (a i)) = 3 := by
    intro i
    refine le_antisymm ((hmono _ _).trans (fr.dist_le_three _ _))
      (three_le_dist hc' (by simp [hub, shd]) ?_ ?_)
    · rw [SimpleGraph.sup_adj, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := fr.dist_hub_shd i (a i)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at this
        omega
      · obtain ⟨j, hj⟩ := (addSol_hub a _).mp h
        simp [shd, sel] at hj
    · intro c h1 h2
      simp only [SimpleGraph.sup_adj] at h1 h2
      rcases h1 with h1 | h1
      · obtain ⟨x, rfl⟩ := fr.hub_adj c h1
        rcases h2 with h2 | h2
        · have := fr.dist_hub_shd i (a i)
          have := dist_le_two_of_adj_adj h1 h2
          omega
        · exact addSol_aux a x _ h2
      · obtain ⟨j, rfl⟩ := (addSol_hub a c).mp h1
        rcases h2 with h2 | h2
        · obtain ⟨rfl, h⟩ := (fr.sel_shd j (a j) i (a i)).mp h2
          exact h rfl
        · obtain ⟨-, h⟩ := (addSol_sel a j (a j) _).mp h2
          simp [shd, hub] at h
  have L2 : ∀ i, (H ⊔ addSol a).dist (shub i) (sel i (a i)) = 3 := by
    intro i
    refine le_antisymm ((hmono _ _).trans (fr.dist_le_three _ _))
      (three_le_dist hc' (by simp [shub, sel]) ?_ ?_)
    · rw [SimpleGraph.sup_adj, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := fr.dist_shub_sel i (a i)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at this
        omega
      · have := (addSol_shub a i _).mp h
        simp [shd, sel] at this
    · intro c h1 h2
      simp only [SimpleGraph.sup_adj] at h1 h2
      rcases h1 with h1 | h1
      · obtain ⟨x, rfl⟩ := fr.shub_adj i c h1
        rcases h2 with h2 | h2
        · have := fr.dist_shub_sel i (a i)
          have := dist_le_two_of_adj_adj h1 h2
          omega
        · exact addSol_aux a x _ h2
      · obtain rfl := (addSol_shub a i c).mp h1
        rcases h2 with h2 | h2
        · exact ((fr.sel_shd i (a i) i (a i)).mp h2.symm).2 rfl
        · obtain ⟨-, h⟩ := (addSol_shd a i (a i) _).mp h2
          simp [sel, shub] at h
  have hsel : ∀ i, (H ⊔ addSol a).Adj hub (sel i (a i)) := fun i =>
    (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr ((addSol_hub a _).mpr ⟨i, rfl⟩))
  have key : ∀ v u, (H ⊔ addSol a).dist v u = 3 → FarRel v u → FarSol a v u := by
    intro v u h3 hf
    rcases hf with ⟨rfl, ⟨i, c, rfl⟩ | ⟨b, rfl⟩⟩ | ⟨i, c, rfl, rfl⟩
    · by_cases hc : c = a i
      · subst hc
        exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · exfalso
        have h2 : (H ⊔ addSol a).Adj (sel i (a i)) (shd i c) :=
          (SimpleGraph.sup_adj _ _ _ _).mpr
            (Or.inl ((fr.sel_shd i (a i) i c).mpr ⟨rfl, Ne.symm hc⟩))
        have := dist_le_two_of_adj_adj (hsel i) h2
        omega
    · exfalso
      obtain ⟨i, hi⟩ := hdomA b
      have := dist_le_two_of_adj_adj (hsel i) ((SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl hi))
      omega
    · by_cases hc : c = a i
      · subst hc
        exact ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exfalso
        have h1 : (H ⊔ addSol a).Adj (shub i) (shd i (a i)) :=
          (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inr ((addSol_shub a i _).mpr rfl))
        have h2 : (H ⊔ addSol a).Adj (shd i (a i)) (sel i c) :=
          (SimpleGraph.sup_adj _ _ _ _).mpr
            (Or.inl ((fr.sel_shd i c i (a i)).mpr ⟨rfl, hc⟩).symm)
        have := dist_le_two_of_adj_adj h1 h2
        omega
  constructor
  · intro h3
    have hH3 : H.dist v u = 3 := by
      have := hmono v u
      have := fr.dist_le_three v u
      omega
    rcases fr.far_of_dist v u hH3 with hf | hf
    · exact key v u h3 hf
    · exact farSol_symm (key u v (by rw [SimpleGraph.dist_comm]; exact h3) hf)
  · intro hf
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hf
    · exact L1 i
    · rw [SimpleGraph.dist_comm]
      exact L1 i
    · exact L2 i
    · rw [SimpleGraph.dist_comm]
      exact L2 i

/-- Theorem 1, completeness: a dominating set of size at most `k` yields a DBEA solution with
at most `2k` edges. -/
theorem addFrame_complete (fr : AddFrame G0 H D) (hdom : HasDominatingSetOfSize G0 k) :
    DBEA H (2 * k) := by
  obtain ⟨U, hUk, hU⟩ := hdom
  have hslots := fr.slots
  obtain ⟨a, ha⟩ : ∃ a : Fin k → Fin n, ∀ u ∈ U, ∃ i, (a i).val = u.val := by
    refine ⟨fun i => match U.toList[i.val]? with
      | some u => ⟨u.val, by have := u.isLt; omega⟩
      | none => ⟨m, by omega⟩, fun u hu => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (Finset.mem_toList.mpr hu)
    obtain ⟨hjlt, -⟩ := List.getElem?_eq_some_iff.mp hj
    rw [Finset.length_toList] at hjlt
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp [hj]
  have hdomA : ∀ b0 : Fin m, ∃ i, H.Adj (sel i (a i)) (elt b0) := by
    intro b0
    have key : ∀ u ∈ U, (u = b0 ∨ G0.Adj u b0) → ∃ i, H.Adj (sel i (a i)) (elt b0) := by
      intro u hu huv
      obtain ⟨i, hi⟩ := ha u hu
      have hlt : (a i).val < m := by
        rw [hi]
        exact u.isLt
      have hfin : (⟨(a i).val, hlt⟩ : Fin m) = u := Fin.ext hi
      exact ⟨i, (fr.sel_elt i (a i) b0).mpr ⟨hlt, by rw [hfin]; exact huv⟩⟩
    rcases hU b0 with h | ⟨u, hu, huv⟩
    · exact key b0 h (Or.inl rfl)
    · exact key u hu (Or.inr huv)
  have hdis := addSol_disjoint fr a
  refine ⟨addSol a, hdis, addSol_card a, ?_⟩
  have hc' : (H ⊔ addSol a).Connected := fr.connected.mono le_sup_left
  have hmono : ∀ u v, (H ⊔ addSol a).dist u v ≤ H.dist u v :=
    dist_anti_of_le le_sup_left fr.connected
  have hd3 := addFrame_far_iff fr a hdomA
  have hexc : ∀ v, excess (H ⊔ addSol a) v = (addSol a).degree v := by
    intro v
    rw [excess_eq_card_of_le_three (fun u => (hmono v u).trans (fr.dist_le_three v u)),
      degree_eq_card_filter]
    rcases vertex_cases v with rfl | ⟨i, rfl⟩ | ⟨i, c, rfl⟩ | ⟨i, c, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩
    · rw [card_filter_eq_of_iff_univ _ (fun i => (shd i (a i) : Act k n m ⊕ X))
          (fun i j h => (shd_inj.mp h).1) (fun u => (hd3 hub u).trans (farSol_hub a u)),
        card_filter_eq_of_iff_univ _ (fun i => (sel i (a i) : Act k n m ⊕ X))
          (fun i j h => (sel_inj.mp h).1) (fun u => addSol_hub a u)]
    · rw [card_filter_eq_one_of_iff _ (sel i (a i))
          (fun u => (hd3 (shub i) u).trans (farSol_shub a i u)),
        card_filter_eq_one_of_iff _ (shd i (a i)) (fun u => addSol_shub a i u)]
    · by_cases hc : c = a i
      · subst hc
        rw [card_filter_eq_one_of_iff _ (shub i) (fun u => (hd3 _ u).trans
            ((farSol_sel a i (a i) u).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩)),
          card_filter_eq_one_of_iff _ hub (fun u => (addSol_sel a i (a i) u).trans
            ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩)]
      · rw [card_filter_eq_zero_of_iff _ (fun u h => hc ((farSol_sel a i c u).mp
            ((hd3 _ u).mp h)).1),
          card_filter_eq_zero_of_iff _ (fun u h => hc ((addSol_sel a i c u).mp h).1)]
    · by_cases hc : c = a i
      · subst hc
        rw [card_filter_eq_one_of_iff _ hub (fun u => (hd3 _ u).trans
            ((farSol_shd a i (a i) u).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩)),
          card_filter_eq_one_of_iff _ (shub i) (fun u => (addSol_shd a i (a i) u).trans
            ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩)]
      · rw [card_filter_eq_zero_of_iff _ (fun u h => hc ((farSol_shd a i c u).mp
            ((hd3 _ u).mp h)).1),
          card_filter_eq_zero_of_iff _ (fun u h => hc ((addSol_shd a i c u).mp h).1)]
    · rw [card_filter_eq_zero_of_iff _ (fun u h => farSol_elt a b u ((hd3 _ u).mp h)),
        card_filter_eq_zero_of_iff _ (fun u h => addSol_elt a b u h)]
    · rw [card_filter_eq_zero_of_iff _ (fun u h => farSol_aux a x u ((hd3 _ u).mp h)),
        card_filter_eq_zero_of_iff _ (fun u h => addSol_aux a x u h)]
  refine ⟨hc', fun u v => ?_⟩
  have h1 := transmission_add_degree hc' u
  have h2 := transmission_add_degree hc' v
  have h3 := degree_sup_of_disjoint hdis u
  have h4 := degree_sup_of_disjoint hdis v
  have h5 := hexc u
  have h6 := hexc v
  have h7 := fr.regular u
  have h8 := fr.regular v
  omega

/-- Theorem 1 (reduction correctness): for every graph with the structure of `H(G_0,k)`,
`G_0` has a dominating set of size at most `k` iff `H` is a YES-instance of DBEA with budget
`2k`. -/
theorem dbea_reduction_correct (fr : AddFrame G0 H D) :
    HasDominatingSetOfSize G0 k ↔ DBEA H (2 * k) :=
  ⟨addFrame_complete fr, fun ⟨_, hdis, hk, hdb⟩ => addFrame_sound fr hdis hk hdb⟩

theorem addFrame_not_strong (fr : AddFrame G0 H D) (hk : 0 < k) :
    ¬IsStronglyDistanceBalanced H := by
  intro hs
  have hX : 0 < Fintype.card X := by
    have := fr.aux_large
    omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hX
  have hslots := fr.slots
  have h1 : layer H hub 3 ≠ 0 := by
    rw [layer]
    exact Finset.card_ne_zero_of_mem (a := shd ⟨0, hk⟩ ⟨0, by omega⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fr.dist_hub_shd _ _⟩)
  have h2 : layer H (Sum.inr x) 3 = 0 := by
    rw [layer, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ h
    have := addFrame_aux_le_two fr x u
    omega
  exact h1 (by rw [hs.2 hub (Sum.inr x) 3]; exact h2)

/-- The graphs of Theorem 1 are NO-instances of Strong-DBEA with the same budget `2k`. -/
theorem addFrame_not_strongDBEA (fr : AddFrame G0 H D) (hk : 0 < k) : ¬StrongDBEA H (2 * k) :=
  not_strongDBEA_of_regular fr.regular (addFrame_not_strong fr hk) (by
    rw [Fintype.card_sum]
    have := fr.aux_large
    omega)

end AddReduction

/-! ## Theorem 3: the edge-deletion reduction -/

section DelReduction

/-- Active vertices of the edge-deletion gadget: `z`, `w_0`, and a copy of `V(G)`. -/
abbrev DAct (V : Type*) : Type _ := Unit ⊕ Unit ⊕ V

variable {V : Type*} {X : Type*}

/-- The vertex `z`. -/
def zv : DAct V ⊕ X := Sum.inl (Sum.inl ())

/-- The vertex `w_0`. -/
def wv : DAct V ⊕ X := Sum.inl (Sum.inr (Sum.inl ()))

/-- The copy of `v ∈ V(G)`. -/
def iv (v : V) : DAct V ⊕ X := Sum.inl (Sum.inr (Sum.inr v))

theorem iv_inj {u v : V} : (iv u : DAct V ⊕ X) = iv v ↔ u = v := by
  simp [iv]

theorem iv_injective : Function.Injective (iv : V → DAct V ⊕ X) := fun _ _ h => iv_inj.mp h

theorem dvertex_cases (w : DAct V ⊕ X) :
    w = zv ∨ w = wv ∨ (∃ v, w = iv v) ∨ ∃ x, w = Sum.inr x := by
  rcases w with ((⟨⟩ | ⟨⟩ | v) | x)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))

/-- The deleted edges `w_0 u` (`u ∈ U`) and `z x` (`x ∉ U`) of the completeness direction. -/
def delSol (U : Finset V) : SimpleGraph (DAct V ⊕ X) :=
  SimpleGraph.fromRel fun a b => ∃ v, (v ∈ U ∧ a = wv ∧ b = iv v) ∨ (v ∉ U ∧ a = zv ∧ b = iv v)

theorem delSol_adj (U : Finset V) (a b : DAct V ⊕ X) : (delSol U).Adj a b ↔
    ∃ v, (v ∈ U ∧ (a = wv ∧ b = iv v ∨ a = iv v ∧ b = wv)) ∨
      (v ∉ U ∧ (a = zv ∧ b = iv v ∨ a = iv v ∧ b = zv)) := by
  rw [delSol, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨v, ⟨hv, h1, h2⟩ | ⟨hv, h1, h2⟩⟩ | ⟨v, ⟨hv, h1, h2⟩ | ⟨hv, h1, h2⟩⟩⟩
    · exact ⟨v, Or.inl ⟨hv, Or.inl ⟨h1, h2⟩⟩⟩
    · exact ⟨v, Or.inr ⟨hv, Or.inl ⟨h1, h2⟩⟩⟩
    · exact ⟨v, Or.inl ⟨hv, Or.inr ⟨h2, h1⟩⟩⟩
    · exact ⟨v, Or.inr ⟨hv, Or.inr ⟨h2, h1⟩⟩⟩
  · rintro ⟨v, ⟨hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact ⟨by simp [wv, iv], Or.inl ⟨v, Or.inl ⟨hv, rfl, rfl⟩⟩⟩
    · exact ⟨by simp [wv, iv], Or.inr ⟨v, Or.inl ⟨hv, rfl, rfl⟩⟩⟩
    · exact ⟨by simp [zv, iv], Or.inl ⟨v, Or.inr ⟨hv, rfl, rfl⟩⟩⟩
    · exact ⟨by simp [zv, iv], Or.inr ⟨v, Or.inr ⟨hv, rfl, rfl⟩⟩⟩

theorem delSol_w (U : Finset V) (u : DAct V ⊕ X) :
    (delSol U).Adj wv u ↔ ∃ v ∈ U, iv v = u := by
  rw [delSol_adj]
  constructor
  · rintro ⟨v, ⟨hv, ⟨-, rfl⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
    · exact ⟨v, hv, rfl⟩
    · simp [wv, iv] at h
    · simp [zv, wv] at h
    · simp [wv, iv] at h
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, Or.inl ⟨hv, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem delSol_iv (U : Finset V) (v : V) (u : DAct V ⊕ X) :
    (delSol U).Adj (iv v) u ↔ (v ∈ U ∧ u = wv) ∨ (v ∉ U ∧ u = zv) := by
  rw [delSol_adj]
  constructor
  · rintro ⟨w, ⟨hw, ⟨h, -⟩ | ⟨h, rfl⟩⟩ | ⟨hw, ⟨h, -⟩ | ⟨h, rfl⟩⟩⟩
    · simp [iv, wv] at h
    · obtain rfl := iv_inj.mp h
      exact Or.inl ⟨hw, rfl⟩
    · simp [iv, zv] at h
    · obtain rfl := iv_inj.mp h
      exact Or.inr ⟨hw, rfl⟩
  · rintro (⟨hv, rfl⟩ | ⟨hv, rfl⟩)
    · exact ⟨v, Or.inl ⟨hv, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact ⟨v, Or.inr ⟨hv, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem delSol_aux (U : Finset V) (x : X) (u : DAct V ⊕ X) : ¬(delSol U).Adj (Sum.inr x) u := by
  rw [delSol_adj]
  rintro ⟨v, ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩ <;> simp [zv, wv, iv] at h

variable [Fintype V] [Fintype X]

/-- The structural properties of the graph `H_del(G,k)` of Theorem 3 that the correctness proof
uses (Lemma 6): the degrees, `z` and `w_0` complete to `V`, `z w_0` a non-edge, every common
neighbour of `z` and a vertex of `V` lies in `V`, at least `n+1` common neighbours for every
non-adjacent pair and for every pair `{w_0, v}`, `k ≤ n`, and `|Aux| > 2n`. -/
structure DelFrame (G : SimpleGraph V) (H : SimpleGraph (DAct V ⊕ X)) (D k : ℕ) : Prop where
  adj_iv : ∀ u v, H.Adj (iv u) (iv v) ↔ G.Adj u v
  z_adj : ∀ v, H.Adj zv (iv v)
  w_adj : ∀ v, H.Adj wv (iv v)
  not_zw : ¬H.Adj zv wv
  deg_z : H.degree zv = D + (Fintype.card V - k)
  deg_w : H.degree wv = D + k
  deg_iv : ∀ v, H.degree (iv v) = D + 1
  deg_aux : ∀ x, H.degree (Sum.inr x) = D
  mid : ∀ c x, H.Adj zv c → H.Adj c (iv x) → ∃ u, c = iv u
  common : ∀ a b, a ≠ b → ¬H.Adj a b → Fintype.card V + 1 ≤ (commonNbrs H a b).card
  common_w : ∀ v, Fintype.card V + 1 ≤ (commonNbrs H wv (iv v)).card
  k_le : k ≤ Fintype.card V
  aux_large : 2 * Fintype.card V < Fintype.card X

variable {G : SimpleGraph V} {H : SimpleGraph (DAct V ⊕ X)} {D k : ℕ}

/-- Theorem 3, soundness: a DBED solution with at most `n` edges yields a dominating set of
size at most `k`. -/
theorem delFrame_sound (fr : DelFrame G H D k) {F : SimpleGraph (DAct V ⊕ X)} (hle : F ≤ H)
    (hk : F.edgeFinset.card ≤ Fintype.card V) (hdb : IsDistanceBalanced (H \ F)) :
    HasDominatingSetOfSize G k := by
  have hc' : (H \ F).Connected := hdb.1
  have hlt : F.edgeFinset.card < Fintype.card V + 1 := by omega
  have hsd : ∀ a b, (H \ F).Adj a b ↔ H.Adj a b ∧ ¬F.Adj a b := fun a b =>
    SimpleGraph.sdiff_adj _ _ _ _
  have havoid : ∀ a b, Fintype.card V + 1 ≤ (commonNbrs H a b).card →
      ∃ c, (H \ F).Adj a c ∧ (H \ F).Adj c b := by
    intro a b h
    obtain ⟨c, h1, h2, h3, h4⟩ := exists_common_avoiding (lt_of_lt_of_le hlt h)
    exact ⟨c, (hsd _ _).mpr ⟨h1, h3⟩, (hsd _ _).mpr ⟨h2, h4⟩⟩
  have huntouched : ∀ v, (∀ w, ¬F.Adj v w) → excess (H \ F) v = 0 := by
    intro v hv
    refine excess_eq_zero_iff.mpr fun u => dist_le_two_of_close ?_
    by_cases hvu : v = u
    · exact Or.inl hvu
    by_cases hH : H.Adj v u
    · exact Or.inr (Or.inl ((hsd _ _).mpr ⟨hH, hv u⟩))
    · exact Or.inr (Or.inr (havoid v u (fr.common v u hvu hH)))
  obtain ⟨x0w, hx0mem, hx0⟩ := exists_untouched (F := F)
    (S := univ.image (Sum.inr : X → DAct V ⊕ X)) (by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
      have := fr.aux_large
      omega)
  obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hx0mem
  -- every vertex `v` satisfies `deg_H(v) = D + excess + deg_F(v)` in `H - F`
  have hinv : ∀ v, H.degree v = D + excess (H \ F) v + F.degree v := by
    intro v
    have h1 := transmission_add_degree hc' v
    have h2 := transmission_add_degree hc' (Sum.inr x0)
    have h3 := degree_sdiff_add hle v
    have h4 := degree_sdiff_add hle (Sum.inr x0)
    have h5 := hdb.2 v (Sum.inr x0)
    have h6 := huntouched _ hx0
    have h7 := degree_zero_of_untouched hx0
    have h8 := fr.deg_aux x0
    omega
  have hauxF : ∀ x w, ¬F.Adj (Sum.inr x) w := by
    intro x
    apply untouched_of_degree_zero
    have := hinv (Sum.inr x)
    have := fr.deg_aux x
    omega
  have hFzw : ∀ w, F.Adj zv w → w ≠ wv := fun w h hw => fr.not_zw (hle (hw ▸ h))
  have hFz : ∀ w, F.Adj zv w → ∃ v, w = iv v := by
    intro w h
    rcases dvertex_cases w with rfl | rfl | ⟨v, rfl⟩ | ⟨x, rfl⟩
    · exact absurd h F.irrefl
    · exact absurd rfl (hFzw _ h)
    · exact ⟨v, rfl⟩
    · exact absurd h.symm (hauxF x _)
  have hFw : ∀ w, F.Adj wv w → ∃ v, w = iv v := by
    intro w h
    rcases dvertex_cases w with rfl | rfl | ⟨v, rfl⟩ | ⟨x, rfl⟩
    · exact absurd rfl (hFzw _ h.symm)
    · exact absurd h F.irrefl
    · exact ⟨v, rfl⟩
    · exact absurd h.symm (hauxF x _)
  have hew : excess (H \ F) wv = 0 := by
    refine excess_eq_zero_iff.mpr fun u => dist_le_two_of_close ?_
    by_cases hu : wv = u
    · exact Or.inl hu
    by_cases hH : H.Adj wv u
    · by_cases hF : F.Adj wv u
      · obtain ⟨v, rfl⟩ := hFw u hF
        exact Or.inr (Or.inr (havoid _ _ (fr.common_w v)))
      · exact Or.inr (Or.inl ((hsd _ _).mpr ⟨hH, hF⟩))
    · exact Or.inr (Or.inr (havoid _ _ (fr.common _ _ hu hH)))
  have hdw : F.degree wv = k := by
    have := hinv wv
    have := fr.deg_w
    omega
  have hz2 : ∀ x, F.Adj zv (iv x) →
      ∃ u, G.Adj u x ∧ ¬F.Adj zv (iv u) ∧ ¬F.Adj (iv u) (iv x) := by
    intro x hx
    have he : excess (H \ F) (iv x) = 0 := by
      have := hinv (iv x)
      have := fr.deg_iv x
      have := hx.symm.degree_pos_left
      omega
    have hd := excess_eq_zero_iff.mp he zv
    have hne : (iv x : DAct V ⊕ X) ≠ zv := by simp [iv, zv]
    have hpos := hc'.pos_dist_of_ne hne
    have h1 : (H \ F).dist (iv x) zv ≠ 1 := fun h =>
      ((hsd _ _).mp (SimpleGraph.dist_eq_one_iff_adj.mp h)).2 hx.symm
    obtain ⟨c, hc1, hc2⟩ := exists_adj_adj_of_dist_eq_two
      (show (H \ F).dist (iv x) zv = 2 by omega)
    rw [hsd] at hc1 hc2
    obtain ⟨u, rfl⟩ := fr.mid c x hc2.1.symm hc1.1.symm
    exact ⟨u, (fr.adj_iv u x).mp hc1.1.symm, fun h => hc2.2 h.symm, fun h => hc1.2 h.symm⟩
  have hez : excess (H \ F) zv = 0 := by
    refine excess_eq_zero_iff.mpr fun u => dist_le_two_of_close ?_
    by_cases hu : zv = u
    · exact Or.inl hu
    by_cases hH : H.Adj zv u
    · by_cases hF : F.Adj zv u
      · obtain ⟨x, rfl⟩ := hFz u hF
        obtain ⟨w, hwx, h1, h2⟩ := hz2 x hF
        exact Or.inr (Or.inr ⟨iv w, (hsd _ _).mpr ⟨fr.z_adj w, h1⟩,
          (hsd _ _).mpr ⟨(fr.adj_iv w x).mpr hwx, h2⟩⟩)
      · exact Or.inr (Or.inl ((hsd _ _).mpr ⟨hH, hF⟩))
    · exact Or.inr (Or.inr (havoid _ _ (fr.common _ _ hu hH)))
  have hdz : F.degree zv = Fintype.card V - k := by
    have := hinv zv
    have := fr.deg_z
    omega
  -- every deleted edge is incident to `z` or `w_0`
  have hcover : ∀ a b, F.Adj a b → a = zv ∨ a = wv ∨ b = zv ∨ b = wv := by
    intro a b hab
    by_contra hno
    push Not at hno
    have hA : ((univ.filter (F.Adj zv)).image (fun y => s(zv, y))).card = F.degree zv := by
      rw [Finset.card_image_of_injective _ (fun y1 y2 h => Sym2.congr_right.mp h),
        ← degree_eq_card_filter]
    have hB : ((univ.filter (F.Adj wv)).image (fun y => s(wv, y))).card = F.degree wv := by
      rw [Finset.card_image_of_injective _ (fun y1 y2 h => Sym2.congr_right.mp h),
        ← degree_eq_card_filter]
    have hdisj : Disjoint ((univ.filter (F.Adj zv)).image (fun y => s(zv, y)))
        ((univ.filter (F.Adj wv)).image (fun y => s(wv, y))) := by
      rw [Finset.disjoint_left]
      intro e heA heB
      obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp heA
      obtain ⟨y2, -, h⟩ := Finset.mem_image.mp heB
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · simp [wv, zv] at h1
      · exact hFzw _ (Finset.mem_filter.mp hy1).2 h1.symm
    have hsub : insert s(a, b) (((univ.filter (F.Adj zv)).image (fun y => s(zv, y))) ∪
        ((univ.filter (F.Adj wv)).image (fun y => s(wv, y)))) ⊆ F.edgeFinset := by
      intro e he
      rw [Finset.mem_insert, Finset.mem_union] at he
      rw [SimpleGraph.mem_edgeFinset]
      rcases he with rfl | he | he
      · exact hab
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp hy).2
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp hy).2
    have hnot : s(a, b) ∉ ((univ.filter (F.Adj zv)).image (fun y => s(zv, y))) ∪
        ((univ.filter (F.Adj wv)).image (fun y => s(wv, y))) := by
      rw [Finset.mem_union]
      rintro (h | h)
      · obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h
        rcases Sym2.eq_iff.mp hy with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hno.1 h1.symm
        · exact hno.2.2.1 h1.symm
      · obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h
        rcases Sym2.eq_iff.mp hy with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hno.2.1 h1.symm
        · exact hno.2.2.2 h1.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj, hA, hB, hdz,
      hdw] at hcard
    have := fr.k_le
    omega
  have hiv : ∀ v, F.Adj zv (iv v) ∨ F.Adj wv (iv v) := by
    intro v
    have hpos : 0 < F.degree (iv v) := by
      by_contra h0
      have h0' : F.degree (iv v) = 0 := by omega
      have := huntouched _ (untouched_of_degree_zero h0')
      have := hinv (iv v)
      have := fr.deg_iv v
      omega
    obtain ⟨w, hw⟩ := (SimpleGraph.degree_pos_iff_exists_adj F (iv v)).mp hpos
    rcases hcover _ _ hw with h | h | h | h
    · simp [iv, zv] at h
    · simp [iv, wv] at h
    · subst h
      exact Or.inl hw.symm
    · subst h
      exact Or.inr hw.symm
  refine ⟨univ.filter (fun v => F.Adj wv (iv v)), ?_, ?_⟩
  · have hsub : (univ.filter (fun v => F.Adj wv (iv v))).image (iv (X := X)) ⊆
        univ.filter (F.Adj wv) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ iv_injective, ← degree_eq_card_filter, hdw] at this
    exact this
  · intro x
    by_cases hx : F.Adj wv (iv x)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    · obtain ⟨u, hux, hzu, -⟩ := hz2 x ((hiv x).resolve_right hx)
      exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiv u).resolve_left hzu⟩, hux⟩

omit [Fintype X] in
theorem delSol_z (U : Finset V) (u : DAct V ⊕ X) :
    (delSol U).Adj zv u ↔ ∃ v ∈ Uᶜ, iv v = u := by
  rw [delSol_adj]
  constructor
  · rintro ⟨v, ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨hv, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
    · simp [zv, wv] at h
    · simp [zv, iv] at h
    · exact ⟨v, Finset.mem_compl.mpr hv, rfl⟩
    · simp [zv, iv] at h
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, Or.inr ⟨Finset.mem_compl.mp hv, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- Theorem 3, completeness: a dominating set of size at most `k` yields a Strong-DBED solution
with `n` deleted edges whose result is `D`-regular of diameter 2. -/
theorem delFrame_complete (fr : DelFrame G H D k) (hdom : HasDominatingSetOfSize G k) :
    StrongDBED H (Fintype.card V) := by
  obtain ⟨U0, hU0k, hU0⟩ := hdom
  obtain ⟨U, hU0U, -, hUk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ U0) hU0k
    (by rw [Finset.card_univ]; exact fr.k_le)
  have hU : IsDominatingSet G U := fun v => by
    rcases hU0 v with h | ⟨u, hu, huv⟩
    · exact Or.inl (hU0U h)
    · exact Or.inr ⟨u, hU0U hu, huv⟩
  have hle : delSol (X := X) U ≤ H := by
    intro a b hab
    rw [delSol_adj] at hab
    obtain ⟨v, ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ := hab
    · exact fr.w_adj v
    · exact (fr.w_adj v).symm
    · exact fr.z_adj v
    · exact (fr.z_adj v).symm
  have hcardF : (delSol (X := X) U).edgeFinset.card ≤ Fintype.card V := by
    have hsub : (delSol (X := X) U).edgeFinset ⊆
        univ.image (fun v => if v ∈ U then s(wv, iv v) else s(zv, iv v)) := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet, delSol_adj] at he
        obtain ⟨v, ⟨hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ := he
        · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simp only [if_pos hv]⟩
        · refine Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ?_⟩
          simp only [if_pos hv]
          exact Sym2.eq_swap
        · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simp only [if_neg hv]⟩
        · refine Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ?_⟩
          simp only [if_neg hv]
          exact Sym2.eq_swap
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (univ : Finset V).card := Finset.card_image_le
      _ = Fintype.card V := Finset.card_univ
  refine ⟨delSol U, hle, hcardF, ?_⟩
  have hsd : ∀ a b, (H \ delSol U).Adj a b ↔ H.Adj a b ∧ ¬(delSol U).Adj a b := fun a b =>
    SimpleGraph.sdiff_adj _ _ _ _
  have hlt : (delSol (X := X) U).edgeFinset.card < Fintype.card V + 1 := by omega
  have havoid : ∀ a b, Fintype.card V + 1 ≤ (commonNbrs H a b).card →
      ∃ c, (H \ delSol U).Adj a c ∧ (H \ delSol U).Adj c b := by
    intro a b h
    obtain ⟨c, h1, h2, h3, h4⟩ := exists_common_avoiding (lt_of_lt_of_le hlt h)
    exact ⟨c, (hsd _ _).mpr ⟨h1, h3⟩, (hsd _ _).mpr ⟨h2, h4⟩⟩
  -- every pair is adjacent or has a common neighbour after deletion
  have hzpath : ∀ x, x ∉ U → ∃ c, (H \ delSol U).Adj zv c ∧ (H \ delSol U).Adj c (iv x) := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := (hU x).resolve_left hx
    refine ⟨iv u, (hsd _ _).mpr ⟨fr.z_adj u, fun h => ?_⟩,
      (hsd _ _).mpr ⟨(fr.adj_iv u x).mpr hux, fun h => ?_⟩⟩
    · obtain ⟨v, hv, hvu⟩ := (delSol_z U _).mp h
      rw [iv_inj] at hvu
      exact Finset.mem_compl.mp (hvu ▸ hv) hu
    · rcases (delSol_iv U u _).mp h with ⟨-, h'⟩ | ⟨-, h'⟩
      · simp [iv, wv] at h'
      · simp [iv, zv] at h'
  have hclose : ∀ a b, a = b ∨ (H \ delSol U).Adj a b ∨
      ∃ c, (H \ delSol U).Adj a c ∧ (H \ delSol U).Adj c b := by
    intro a b
    by_cases hab : a = b
    · exact Or.inl hab
    by_cases hH : H.Adj a b
    · by_cases hF : (delSol U).Adj a b
      · right; right
        rw [delSol_adj] at hF
        obtain ⟨v, ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ := hF
        · exact havoid _ _ (fr.common_w v)
        · obtain ⟨c, h1, h2⟩ := havoid _ _ (fr.common_w v)
          exact ⟨c, h2.symm, h1.symm⟩
        · exact hzpath v hv
        · obtain ⟨c, h1, h2⟩ := hzpath v hv
          exact ⟨c, h2.symm, h1.symm⟩
      · exact Or.inr (Or.inl ((hsd _ _).mpr ⟨hH, hF⟩))
    · exact Or.inr (Or.inr (havoid a b (fr.common a b hab hH)))
  have : Nonempty (DAct V ⊕ X) := ⟨zv⟩
  have hconn : (H \ delSol U).Connected := connected_of_close hclose
  have hdiam : ∀ a b, (H \ delSol U).dist a b ≤ 2 := fun a b => dist_le_two_of_close (hclose a b)
  have hreg : ∀ v, (H \ delSol U).degree v = D := by
    intro v
    have h := degree_sdiff_add hle v
    rcases dvertex_cases v with rfl | rfl | ⟨w, rfl⟩ | ⟨x, rfl⟩
    · have hF : (delSol (X := X) U).degree zv = Fintype.card V - k := by
        rw [degree_eq_card_filter, card_filter_eq_of_iff _ Uᶜ iv iv_injective (delSol_z U),
          Finset.card_compl, hUk]
      have := fr.deg_z
      have := fr.k_le
      omega
    · have hF : (delSol (X := X) U).degree wv = k := by
        rw [degree_eq_card_filter, card_filter_eq_of_iff _ U iv iv_injective (delSol_w U), hUk]
      have := fr.deg_w
      omega
    · have hF : (delSol (X := X) U).degree (iv w) = 1 := by
        rw [degree_eq_card_filter]
        by_cases hw : w ∈ U
        · exact card_filter_eq_one_of_iff _ wv (fun u => (delSol_iv U w u).trans
            ⟨fun h => h.elim (·.2) (fun h' => absurd hw h'.1), fun h => Or.inl ⟨hw, h⟩⟩)
        · exact card_filter_eq_one_of_iff _ zv (fun u => (delSol_iv U w u).trans
            ⟨fun h => h.elim (fun h' => absurd h'.1 hw) (·.2), fun h => Or.inr ⟨hw, h⟩⟩)
      have := fr.deg_iv w
      omega
    · have hF : (delSol (X := X) U).degree (Sum.inr x) = 0 :=
        degree_zero_of_untouched (delSol_aux U x)
      have := fr.deg_aux x
      omega
  exact (diam_two_isStronglyDistanceBalanced_iff hconn hdiam).mpr fun u v => by
    rw [hreg u, hreg v]

/-- Theorem 3 (reduction correctness): for every graph with the structure of `H_del(G,k)`, the
following are equivalent: `G` has a dominating set of size at most `k`; `H` is a YES-instance of
Strong-DBED with budget `n`; `H` is a YES-instance of DBED with budget `n`. -/
theorem dbed_reduction_correct (fr : DelFrame G H D k) :
    (HasDominatingSetOfSize G k ↔ StrongDBED H (Fintype.card V)) ∧
      (HasDominatingSetOfSize G k ↔ DBED H (Fintype.card V)) := by
  have hsound : DBED H (Fintype.card V) → HasDominatingSetOfSize G k := fun h => by
    obtain ⟨F, hle, hk, hdb⟩ := h
    exact delFrame_sound fr hle hk hdb
  exact ⟨⟨delFrame_complete fr, fun h => hsound (strongDBED_imp_DBED h)⟩,
    ⟨fun h => strongDBED_imp_DBED (delFrame_complete fr h), hsound⟩⟩

end DelReduction

end CabelloDistanceBalanced
