import Mathlib

/-!
# Convex subgraphs of k-median graphs

M. Hellmuth and S. Thekkumpadan Puthiyaveedu, *On a generalization of median graphs:
k-median graphs*, Ars Math. Contemp. 25 (2025) #P3.06 (arXiv:2304.06453).

* `I(u,v)` is the set of vertices on shortest `(u,v)`-paths, and
  `I(u,v,w) = I(u,v) ∩ I(u,w) ∩ I(v,w)`.
* Definition 3.1: `μ` is a *medico* vertex if `I(μ,v,w)` is a singleton for all distinct
  `v, w ∈ V \ {μ}`. A graph is a *k-median graph* if it has `k ≥ 1` medico vertices.
* A subgraph `H` is *convex* if all shortest paths between vertices of `H` lie in `H`.

**Problem 3.** Is every convex subgraph of a k-median graph a 1-median graph?
The paper answers this for modular k-median graphs (Proposition 5.19).

This file answers Problem 3 affirmatively for every connected graph, without modularity:
the vertex `v` of a nonempty convex set `S` closest to a medico vertex `μ` is a gate for `μ`
in `S` (`closest_is_gate`), and `v` is a medico vertex of `G[S]`
(`closest_is_medico_in_induce`). The main statements are `hellmuth_problem_3` (arbitrary
vertex type) and `hellmuth_problem_3_finite`.

Mathlib's `SimpleGraph.dist` is the length of a shortest walk on reachable pairs and `0` on
unreachable pairs, so the metric definitions below are only used for connected graphs; the
paper's k-median graphs are connected, and `IsKMedian` includes `G.Connected`.
`mem_interval_iff` checks that `interval` is the set of vertices on shortest walks, and
`isConvex_iff_geodesics` checks that `IsConvex` is the paper's path-based convexity.
-/

namespace HellmuthKMedianConvex

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The metric interval `I(u,v)`. -/
def interval (u v : V) : Set V := {x | G.dist u x + G.dist x v = G.dist u v}

/-- The median set `I(u,v,w) = I(u,v) ∩ I(v,w) ∩ I(u,w)`. -/
def medianSet (u v w : V) : Set V := interval G u v ∩ interval G v w ∩ interval G u w

/-- Definition 3.1: `med(μ,v,w)` is well defined for all distinct `v, w ∈ V \ {μ}`. -/
def IsMedico (μ : V) : Prop :=
  ∀ v w : V, v ≠ μ → w ≠ μ → v ≠ w → ∃ m, medianSet G μ v w = {m}

/-- The unrestricted variant: `I(μ,v,w)` is a singleton for all `v, w`. -/
def IsMedicoAll (μ : V) : Prop := ∀ v w : V, ∃ m, medianSet G μ v w = {m}

/-- A connected graph with at least `k` medico vertices. -/
def IsKMedian (k : ℕ) : Prop :=
  G.Connected ∧ ∃ M : Finset V, k ≤ M.card ∧ ∀ μ ∈ M, IsMedico G μ

/-- `S` contains the interval between any two of its vertices. -/
def IsConvex (S : Set V) : Prop := ∀ u ∈ S, ∀ v ∈ S, interval G u v ⊆ S

variable {G}

lemma left_mem_interval (u v : V) : u ∈ interval G u v := by
  simp [interval]

lemma right_mem_interval (u v : V) : v ∈ interval G u v := by
  simp [interval]

lemma interval_self (hG : G.Connected) (u : V) : interval G u u = {u} := by
  ext x
  simp only [interval, Set.mem_ofPred_eq, dist_self, Set.mem_singleton_iff]
  constructor
  · intro h
    have h0 : G.dist u x = 0 := by omega
    exact ((hG.dist_eq_zero_iff).1 h0).symm
  · rintro rfl
    simp

/-- Lemma 2.2 of the paper: `v ∈ I(μ,x)` and `t ∈ I(v,x)` give `t ∈ I(μ,x)`. -/
lemma interval_trans (hG : G.Connected) {μ v x t : V} (hv : v ∈ interval G μ x)
    (ht : t ∈ interval G v x) : t ∈ interval G μ x := by
  simp only [interval, Set.mem_ofPred_eq] at *
  have h1 := hG.dist_triangle (u := μ) (v := v) (w := t)
  have h2 := hG.dist_triangle (u := μ) (v := t) (w := x)
  omega

/-- Interval membership as lying on a shortest walk. -/
theorem mem_interval_iff (hG : G.Connected) {u v z : V} :
    z ∈ interval G u v ↔ ∃ p : G.Walk u v, p.length = G.dist u v ∧ z ∈ p.support := by
  constructor
  · intro hz
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u z
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist z v
    refine ⟨p.append q, ?_, ?_⟩
    · simp only [Walk.length_append, hp, hq]
      exact hz
    · simp
  · rintro ⟨p, hp, hz⟩
    obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.1 hz
    have h1 := SimpleGraph.dist_le q
    have h2 := SimpleGraph.dist_le r
    have h3 := hG.dist_triangle (u := u) (v := z) (w := v)
    simp only [Walk.length_append] at hp
    simp only [interval, Set.mem_ofPred_eq]
    omega

/-- `IsConvex` is the paper's convexity: every shortest walk between vertices of `S`
stays in `S` (such walks are paths, `SimpleGraph.Walk.isPath_of_length_eq_dist`). -/
theorem isConvex_iff_geodesics (hG : G.Connected) {S : Set V} :
    IsConvex G S ↔ ∀ u ∈ S, ∀ v ∈ S, ∀ p : G.Walk u v, p.length = G.dist u v →
      ∀ z ∈ p.support, z ∈ S := by
  constructor
  · intro hS u hu v hv p hp z hz
    exact hS u hu v hv ((mem_interval_iff hG).2 ⟨p, hp, hz⟩)
  · intro h u hu v hv z hz
    obtain ⟨p, hp, hzp⟩ := (mem_interval_iff hG).1 hz
    exact h u hu v hv p hp z hzp

/-- In a connected graph the two medico definitions agree: when `v = μ`, `w = μ` or
`v = w`, the median set is automatically a singleton. -/
theorem isMedico_iff_isMedicoAll (hG : G.Connected) (μ : V) :
    IsMedico G μ ↔ IsMedicoAll G μ := by
  constructor
  · intro h v w
    by_cases hv : v = μ
    · subst hv
      refine ⟨v, Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · exact left_mem_interval v v
      · exact left_mem_interval v w
      · exact left_mem_interval v w
      · rintro t ⟨⟨ht, -⟩, -⟩
        rw [interval_self hG] at ht
        exact ht
    by_cases hw : w = μ
    · subst hw
      refine ⟨w, Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · exact left_mem_interval w v
      · exact right_mem_interval v w
      · exact left_mem_interval w w
      · rintro t ⟨-, ht⟩
        rw [interval_self hG] at ht
        exact ht
    by_cases hvw : v = w
    · subst hvw
      refine ⟨v, Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · exact right_mem_interval μ v
      · exact left_mem_interval v v
      · exact right_mem_interval μ v
      · rintro t ⟨⟨-, ht⟩, -⟩
        rw [interval_self hG] at ht
        exact ht
    exact h v w hv hw hvw
  · intro h v w _ _ _
    exact h v w

/-- Gate property: the vertex of a convex set closest to a medico vertex `μ` lies on a
shortest path from `μ` to every vertex of the set. -/
theorem closest_is_gate (hG : G.Connected) {μ : V} (hμ : IsMedico G μ) {S : Set V}
    (hS : IsConvex G S) {v : V} (hv : v ∈ S) (hmin : ∀ w ∈ S, G.dist μ v ≤ G.dist μ w) :
    ∀ w ∈ S, v ∈ interval G μ w := by
  intro w hw
  obtain ⟨m, hm⟩ := (isMedico_iff_isMedicoAll hG μ).1 hμ v w
  have hmem : m ∈ medianSet G μ v w := hm ▸ rfl
  obtain ⟨⟨hm1, hm2⟩, hm3⟩ := hmem
  have hmS : m ∈ S := hS v hv w hw hm2
  have hle := hmin m hmS
  simp only [interval, Set.mem_ofPred_eq] at hm1
  have h0 : G.dist m v = 0 := by omega
  have hmv : m = v := (hG.dist_eq_zero_iff).1 h0
  exact hmv ▸ hm3

/-- The closest vertex is unique. -/
theorem closest_unique (hG : G.Connected) {μ : V} (hμ : IsMedico G μ) {S : Set V}
    (hS : IsConvex G S) {v v' : V} (hv : v ∈ S) (hv' : v' ∈ S)
    (hmin : ∀ w ∈ S, G.dist μ v ≤ G.dist μ w) (hmin' : ∀ w ∈ S, G.dist μ v' ≤ G.dist μ w) :
    v' = v := by
  have h := closest_is_gate hG hμ hS hv hmin v' hv'
  have h2 := hmin' v hv
  simp only [interval, Set.mem_ofPred_eq] at h
  have h0 : G.dist v v' = 0 := by omega
  exact ((hG.dist_eq_zero_iff).1 h0).symm

/-- Metric core: `I_G(v,x,y)` is a singleton for all `x, y ∈ S`. -/
theorem closest_medianSet_singleton (hG : G.Connected) {μ : V} (hμ : IsMedico G μ)
    {S : Set V} (hS : IsConvex G S) {v : V} (hv : v ∈ S)
    (hmin : ∀ w ∈ S, G.dist μ v ≤ G.dist μ w) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ z ∈ S, medianSet G v x y = {z} := by
  have gate := closest_is_gate hG hμ hS hv hmin
  obtain ⟨z, hz⟩ := (isMedico_iff_isMedicoAll hG μ).1 hμ x y
  have hzmem : z ∈ medianSet G μ x y := hz ▸ rfl
  obtain ⟨⟨hzx, hzxy⟩, hzy⟩ := hzmem
  have hzS : z ∈ S := hS x hx y hy hzxy
  have hvz := gate z hzS
  have hvx := gate x hx
  have hvy := gate y hy
  refine ⟨z, hzS, Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨?_, hzxy⟩, ?_⟩, ?_⟩⟩
  · simp only [interval, Set.mem_ofPred_eq] at hzx hvz hvx ⊢
    omega
  · simp only [interval, Set.mem_ofPred_eq] at hzy hvz hvy ⊢
    omega
  · rintro t ⟨⟨htx, htxy⟩, hty⟩
    have ht : t ∈ medianSet G μ x y :=
      ⟨⟨interval_trans hG hvx htx, htxy⟩, interval_trans hG hvy hty⟩
    rw [hz] at ht
    exact ht

/-- Every vertex of a shortest walk between vertices of a convex set lies in the set, so a
shortest `G`-walk lifts to `G[S]`. -/
lemma exists_induce_walk (hG : G.Connected) {S : Set V} (hS : IsConvex G S) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ q : (G.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩, q.length = G.dist x y := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  have hw : ∀ z ∈ p.support, z ∈ S := fun z hz =>
    hS x hx y hy ((mem_interval_iff hG).2 ⟨p, hp, hz⟩)
  refine ⟨p.induce S hw, ?_⟩
  have h1 := Walk.length_map (Embedding.induce S).toHom (p.induce S hw)
  have h2 := congrArg Walk.length (Walk.map_induce p hw)
  exact h1.symm.trans (h2.trans hp)

/-- A nonempty convex set induces a connected subgraph. -/
theorem convex_induce_connected (hG : G.Connected) {S : Set V} (hS : IsConvex G S)
    (hne : S.Nonempty) : (G.induce S).Connected := by
  have : Nonempty S := hne.to_subtype
  refine ⟨fun a b => ?_⟩
  obtain ⟨q, -⟩ := exists_induce_walk hG hS a.2 b.2
  exact ⟨q⟩

/-- Distances in `G[S]` agree with distances in `G` for convex `S`. -/
theorem convex_induce_dist (hG : G.Connected) {S : Set V} (hS : IsConvex G S) (a b : S) :
    (G.induce S).dist a b = G.dist a.1 b.1 := by
  obtain ⟨q, hq⟩ := exists_induce_walk hG hS a.2 b.2
  apply le_antisymm
  · rw [← hq]
    exact SimpleGraph.dist_le q
  · obtain ⟨r, hr⟩ := (Walk.reachable q).exists_walk_length_eq_dist
    rw [← hr, ← Walk.length_map (Embedding.induce S).toHom r]
    exact SimpleGraph.dist_le _

/-- Intervals in `G[S]` are the intervals of `G`. -/
lemma mem_interval_induce (hG : G.Connected) {S : Set V} (hS : IsConvex G S) (a b t : S) :
    t ∈ interval (G.induce S) a b ↔ t.1 ∈ interval G a.1 b.1 := by
  simp only [interval, Set.mem_ofPred_eq, convex_induce_dist hG hS]

/-- The closest vertex of `S` to a medico vertex of `G` is a medico vertex of `G[S]`. -/
theorem closest_is_medico_in_induce (hG : G.Connected) {μ : V} (hμ : IsMedico G μ)
    {S : Set V} (hS : IsConvex G S) {v : V} (hv : v ∈ S)
    (hmin : ∀ w ∈ S, G.dist μ v ≤ G.dist μ w) :
    IsMedico (G.induce S) ⟨v, hv⟩ := by
  intro x y _ _ _
  obtain ⟨z, hzS, hz⟩ := closest_medianSet_singleton hG hμ hS hv hmin x.2 y.2
  refine ⟨⟨z, hzS⟩, ?_⟩
  ext t
  have key : t ∈ medianSet (G.induce S) ⟨v, hv⟩ x y ↔ t.1 ∈ medianSet G v x.1 y.1 := by
    simp only [medianSet, Set.mem_inter_iff, mem_interval_induce hG hS]
  rw [key, hz, Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]

/-- Every nonempty set of vertices contains a vertex closest to `μ`. -/
lemma exists_closest (μ : V) {S : Set V} (hne : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, G.dist μ v ≤ G.dist μ w := by
  classical
  have h : ∃ n, ∃ v ∈ S, G.dist μ v = n := ⟨_, hne.some, hne.some_mem, rfl⟩
  obtain ⟨v, hv, hvn⟩ := Nat.find_spec h
  exact ⟨v, hv, fun w hw => hvn ▸ Nat.find_min' h ⟨w, hw, rfl⟩⟩

/-- **Problem 3, answered.** Every nonempty convex subgraph of a k-median graph (`k ≥ 1`)
is a 1-median graph. No finiteness or modularity is needed. -/
theorem hellmuth_problem_3 {k : ℕ} (hk : 1 ≤ k) (hG : IsKMedian G k) {S : Set V}
    (hS : IsConvex G S) (hne : S.Nonempty) : IsKMedian (G.induce S) 1 := by
  obtain ⟨hconn, M, hM, hmed⟩ := hG
  have hpos : 0 < M.card := by omega
  obtain ⟨μ, hμM⟩ := Finset.card_pos.1 hpos
  obtain ⟨v, hv, hmin⟩ := exists_closest (G := G) μ hne
  refine ⟨convex_induce_connected hconn hS hne, {⟨v, hv⟩}, by simp, ?_⟩
  intro a ha
  rw [Finset.mem_singleton] at ha
  subst ha
  exact closest_is_medico_in_induce hconn (hmed μ hμM) hS hv hmin

/-- Problem 3 for finite graphs, as stated in the paper. -/
theorem hellmuth_problem_3_finite [Finite V] {k : ℕ} (hk : 1 ≤ k) (hG : IsKMedian G k)
    {S : Set V} (hS : IsConvex G S) (hne : S.Nonempty) : IsKMedian (G.induce S) 1 :=
  hellmuth_problem_3 hk hG hS hne

/-- The conclusion cannot be strengthened to "k-median": `K₂` is a 2-median graph and the
convex singleton `{0}` induces `K₁`, which is not a 2-median graph. -/
theorem k_median_convex_not_necessarily_k_median :
    IsKMedian (completeGraph (Fin 2)) 2 ∧ IsConvex (completeGraph (Fin 2)) {0} ∧
      ¬ IsKMedian ((completeGraph (Fin 2)).induce {0}) 2 := by
  have hconn : (completeGraph (Fin 2)).Connected := connected_top
  refine ⟨⟨hconn, Finset.univ, by simp, ?_⟩, ?_, ?_⟩
  · intro μ _ v w hv hw hvw
    exfalso
    fin_cases μ <;> fin_cases v <;> fin_cases w <;> simp_all
  · intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv
    subst hu hv
    rw [interval_self hconn]
  · rintro ⟨-, M, hM, -⟩
    have : M.card ≤ 1 := Finset.card_le_one.2 fun a _ b _ =>
      Subtype.ext (a.2.trans b.2.symm)
    omega

end HellmuthKMedianConvex
