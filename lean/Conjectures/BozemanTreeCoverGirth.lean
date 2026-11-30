import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max

/-! # Induced tree covers of graphs with large girth

C. Bozeman, *On the tree cover number and the positive semidefinite maximum nullity of a
graph*, Australas. J. Combin. 92(2) (2025), 96–115, Conjecture 3.3: every connected
triangle-free graph on `n` vertices has tree cover number at most `⌈n / 3⌉`.

We prove the general bound `T(G) ≤ ⌈n / (g - 1)⌉` for connected graphs of girth at least
`g ≥ 3`, written as `(n + g - 2) / (g - 1)` in natural-number division, and show that it is
attained for every `g ≥ 3` and `n ≥ 1`.
-/

namespace BozemanTreeCoverGirth

open Finset SimpleGraph

variable {V : Type*}

/-! ## Definitions -/

/-- A tree cover: pairwise disjoint vertex sets covering `V`, each inducing a tree. -/
def IsTreeCover (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ p ∈ P, (G.induce (p : Set V)).IsTree) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ v, ∃ p ∈ P, v ∈ p

/-- The tree cover number `T(G)`: the least size of a tree cover. -/
noncomputable def treeCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ P, IsTreeCover G P ∧ P.card = k}

/-- `G` has no cycle of length less than `g`. -/
def HasGirthAtLeast (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → g ≤ c.length

theorem hasGirthAtLeast_iff_le_egirth (G : SimpleGraph V) (g : ℕ) :
    HasGirthAtLeast G g ↔ (g : ℕ∞) ≤ G.egirth := by
  rw [le_egirth]
  exact forall_congr' fun v => forall_congr' fun c => imp_congr_right fun _ => Nat.cast_le.symm

/-- Girth at least four is the same as being triangle-free. -/
theorem hasGirthAtLeast_four_iff (G : SimpleGraph V) :
    HasGirthAtLeast G 4 ↔ G.CliqueFree 3 := by
  constructor
  · intro h s hs
    obtain ⟨u, w, hw, hl⟩ := is3Clique_iff_exists_cycle_length_three.1 ⟨s, hs⟩
    have := h w hw
    omega
  · intro h v c hc
    by_contra hlt
    have h3 := hc.three_le_length
    obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.2 ⟨v, c, hc, by omega⟩
    exact h s hs

/-! ## Acyclicity from a potential -/

/-- No cycle inside `S` exists if, at every vertex of `S`, at most one neighbour in `S` has
potential not exceeding its own. -/
theorem not_isCycle_of_potential {W : Type*} {H : SimpleGraph W} (φ : W → ℕ) (S : Set W)
    (hφ : ∀ x ∈ S, ∀ a b, H.Adj x a → H.Adj x b → a ∈ S → b ∈ S → φ a ≤ φ x → φ b ≤ φ x →
      a = b)
    {u : W} (c : H.Walk u u) (hc : c.IsCycle) (hS : ∀ v ∈ c.support, v ∈ S) : False := by
  classical
  obtain ⟨x, hx, hmax⟩ :=
    c.support.toFinset.exists_max_image φ ⟨u, List.mem_toFinset.2 c.start_mem_support⟩
  have hxs : x ∈ c.support := List.mem_toFinset.1 hx
  set c' := c.rotate x hxs
  have hc' : c'.IsCycle := hc.rotate hxs
  have hnn := hc'.not_nil
  have hmem : ∀ w ∈ c'.support, w ∈ c.support := fun w hw =>
    (Walk.mem_support_rotate_iff c x hxs).1 hw
  have ha := hmem _ (c'.getVert_mem_support 1)
  have hb := hmem _ (c'.getVert_mem_support (c'.length - 1))
  exact hc'.snd_ne_penultimate <| hφ x (hS x hxs) _ _ (c'.adj_snd hnn)
    (c'.adj_penultimate hnn).symm (hS _ ha) (hS _ hb)
    (hmax _ (List.mem_toFinset.2 ha)) (hmax _ (List.mem_toFinset.2 hb))

theorem isAcyclic_of_potential {W : Type*} {H : SimpleGraph W} (φ : W → ℕ)
    (hφ : ∀ x a b, H.Adj x a → H.Adj x b → φ a ≤ φ x → φ b ≤ φ x → a = b) : H.IsAcyclic :=
  fun _ c hc => not_isCycle_of_potential φ Set.univ
    (fun x _ a b hxa hxb _ _ => hφ x a b hxa hxb) c hc (fun _ _ => trivial)

/-! ## Normal spanning trees -/

/-- A rooted spanning tree given by a parent map and exact depths. -/
structure IsRootedTree (G : SimpleGraph V) (r : V) (par : V → V) (dep : V → ℕ) : Prop where
  par_root : par r = r
  dep_root : dep r = 0
  dep_par : ∀ v, v ≠ r → dep (par v) + 1 = dep v
  adj_par : ∀ v, v ≠ r → G.Adj v (par v)

/-- `x` is an ancestor of `y` (reflexively). -/
def Anc (par : V → V) (x y : V) : Prop := ∃ k, par^[k] y = x

/-- A normal (depth-first) spanning tree: every edge of `G` joins comparable vertices. -/
structure NormalTree (G : SimpleGraph V) where
  root : V
  par : V → V
  dep : V → ℕ
  isRootedTree : IsRootedTree G root par dep
  normal : ∀ x y, G.Adj x y → Anc par x y ∨ Anc par y x

section Rooted

variable {G : SimpleGraph V} {r : V} {par : V → V} {dep : V → ℕ}

theorem IsRootedTree.eq_root_of_dep_eq_zero (h : IsRootedTree G r par dep) {v : V}
    (hv : dep v = 0) : v = r := by
  by_contra hne
  have := h.dep_par v hne
  omega

theorem IsRootedTree.dep_iterate (h : IsRootedTree G r par dep) (k : ℕ) (v : V) :
    dep (par^[k] v) = dep v - k := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    by_cases hv : v = r
    · subst hv
      rw [h.par_root, h.dep_root]
      simp
    · have := h.dep_par v hv
      omega

theorem IsRootedTree.iterate_dep (h : IsRootedTree G r par dep) (v : V) :
    par^[dep v] v = r :=
  h.eq_root_of_dep_eq_zero (by rw [h.dep_iterate]; simp)

theorem IsRootedTree.anc_root (h : IsRootedTree G r par dep) (v : V) : Anc par r v :=
  ⟨dep v, h.iterate_dep v⟩

theorem IsRootedTree.iterate_root (h : IsRootedTree G r par dep) (k : ℕ) : par^[k] r = r :=
  Function.iterate_fixed h.par_root k

theorem IsRootedTree.eq_root_of_anc_root (h : IsRootedTree G r par dep) {x : V}
    (hx : Anc par x r) : x = r := by
  obtain ⟨k, hk⟩ := hx
  rw [← hk, h.iterate_root]

/-- An ancestor is reached in exactly the depth difference. -/
theorem IsRootedTree.anc_exact (h : IsRootedTree G r par dep) {x y : V} (hxy : Anc par x y) :
    ∃ k, k ≤ dep y ∧ par^[k] y = x ∧ dep x + k = dep y := by
  obtain ⟨k, hk⟩ := hxy
  by_cases hle : k ≤ dep y
  · refine ⟨k, hle, hk, ?_⟩
    rw [← hk, h.dep_iterate]
    omega
  · have hx : x = r := h.eq_root_of_dep_eq_zero (by rw [← hk, h.dep_iterate]; omega)
    subst hx
    exact ⟨dep y, le_rfl, h.iterate_dep y, by rw [h.dep_root]; simp⟩

theorem anc_of_anc_par {x v : V} (hx : Anc par x (par v)) : Anc par x v := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem anc_par_of_anc {x v : V} (hx : Anc par x v) (hne : v ≠ x) : Anc par x (par v) := by
  obtain ⟨k, hk⟩ := hx
  cases k with
  | zero => exact absurd hk hne
  | succ k => exact ⟨k, by rw [Function.iterate_succ_apply] at hk; exact hk⟩

theorem IsRootedTree.dep_lt_card [Fintype V] (h : IsRootedTree G r par dep) (v : V) :
    dep v < Fintype.card V := by
  classical
  have hinj : Set.InjOn (fun k => par^[k] v) (range (dep v + 1) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have := congrArg dep hab
    simp only [h.dep_iterate] at this
    omega
  have := card_le_univ ((range (dep v + 1)).image fun k => par^[k] v)
  rw [card_image_of_injOn hinj, card_range] at this
  omega

/-- A walk from `v` up `k` parent steps. -/
def upWalk (h : IsRootedTree G r par dep) : (k : ℕ) → (v : V) → k ≤ dep v →
    G.Walk v (par^[k] v)
  | 0, _, _ => Walk.nil
  | k + 1, v, hk =>
    have hv : v ≠ r := fun hv => by rw [hv, h.dep_root] at hk; omega
    (Walk.cons (h.adj_par v hv) (upWalk h k (par v) (by have := h.dep_par v hv; omega))).copy
      rfl (Function.iterate_succ_apply par k v).symm

theorem upWalk_length (h : IsRootedTree G r par dep) :
    ∀ (k : ℕ) (v : V) (hk : k ≤ dep v), (upWalk h k v hk).length = k
  | 0, _, _ => rfl
  | k + 1, v, hk => by
    simp only [upWalk, Walk.length_copy, Walk.length_cons]
    rw [upWalk_length h k]

theorem upWalk_edges (h : IsRootedTree G r par dep) :
    ∀ (k : ℕ) (v : V) (hk : k ≤ dep v), ∀ e ∈ (upWalk h k v hk).edges,
      ∃ j < k, e = s(par^[j] v, par^[j + 1] v)
  | 0, _, _ => by simp [upWalk]
  | k + 1, v, hk => by
    intro e he
    simp only [upWalk, Walk.edges_copy, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨0, by omega, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := upWalk_edges h k (par v) _ e he
      exact ⟨j + 1, by omega, by simp only [Function.iterate_succ_apply]⟩

end Rooted

/-! ### Existence of normal spanning trees -/

section Existence

variable [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem exists_isRootedTree (hG : G.Connected) (r : V) :
    ∃ par dep, IsRootedTree G r par dep := by
  classical
  have key : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ G.dist w r + 1 = G.dist v r := by
    intro v hv
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
    have hnn : ¬p.Nil := fun hn => hv (Walk.Nil.eq hn)
    refine ⟨p.snd, p.adj_snd hnn, le_antisymm ?_ ?_⟩
    · have h1 := Walk.length_tail_add_one hnn
      have h2 := SimpleGraph.dist_le p.tail
      omega
    · obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist p.snd r
      have := SimpleGraph.dist_le (Walk.cons (p.adj_snd hnn) q)
      simp only [Walk.length_cons] at this
      omega
  choose f hf using key
  refine ⟨fun v => if hv : v = r then r else f v hv, fun v => G.dist v r, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro v hv
    simp only [hv, dite_false]
    exact (hf v hv).2
  · intro v hv
    simp only [hv, dite_false]
    exact (hf v hv).1

/-- Re-hanging step: if an edge joins incomparable vertices, attaching the shallower one below
the other gives a rooted tree with strictly larger total depth. -/
theorem rehang {r : V} {par : V → V} {dep : V → ℕ} (h : IsRootedTree G r par dep) {x y : V}
    (hxy : G.Adj x y) (hx : ¬Anc par x y) (hy : ¬Anc par y x) (hle : dep x ≤ dep y) :
    ∃ par' dep', IsRootedTree G r par' dep' ∧ ∑ v, dep v < ∑ v, dep' v := by
  classical
  have hxr : x ≠ r := fun hxr => hx (hxr ▸ h.anc_root y)
  set δ := dep y + 1 - dep x
  refine ⟨Function.update par x y, fun v => if Anc par x v then dep v + δ else dep v,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Function.update_of_ne (Ne.symm hxr), h.par_root]
  · have : ¬Anc par x r := fun ha => hxr (h.eq_root_of_anc_root ha)
    simp [this, h.dep_root]
  · intro v hv
    by_cases hvx : v = x
    · subst hvx
      simp only [Function.update_self, hx, if_false]
      have : Anc par v v := ⟨0, rfl⟩
      simp only [this, if_true]
      omega
    · rw [Function.update_of_ne hvx]
      have hpd := h.dep_par v hv
      by_cases ha : Anc par x v
      · have ha' : Anc par x (par v) := anc_par_of_anc ha hvx
        simp only [ha, ha', if_true]
        omega
      · have ha' : ¬Anc par x (par v) := fun h' => ha (anc_of_anc_par h')
        simp only [ha, ha', if_false]
        omega
  · intro v hv
    by_cases hvx : v = x
    · subst hvx
      simpa using hxy
    · rw [Function.update_of_ne hvx]
      exact h.adj_par v hv
  · apply Finset.sum_lt_sum
    · intro v _
      split_ifs <;> omega
    · refine ⟨x, mem_univ _, ?_⟩
      have : Anc par x x := ⟨0, rfl⟩
      simp only [this, if_true]
      omega

/-- Every finite connected graph has a normal spanning tree rooted at any vertex. -/
theorem exists_normalTree (hG : G.Connected) (r : V) : ∃ T : NormalTree G, T.root = r := by
  classical
  obtain ⟨par₀, dep₀, h₀⟩ := exists_isRootedTree hG r
  suffices ∀ m, ∀ par dep, IsRootedTree G r par dep →
      Fintype.card V * Fintype.card V - ∑ v, dep v = m → ∃ T : NormalTree G, T.root = r from
    this _ par₀ dep₀ h₀ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro par dep h hm
    by_cases hn : ∀ x y, G.Adj x y → Anc par x y ∨ Anc par y x
    · exact ⟨⟨r, par, dep, h, hn⟩, rfl⟩
    · push Not at hn
      obtain ⟨x, y, hxy, hx, hy⟩ := hn
      have hbound : ∀ par' dep', IsRootedTree G r par' dep' →
          ∑ v, dep' v ≤ Fintype.card V * Fintype.card V := fun par' dep' h' => by
        calc ∑ v, dep' v ≤ ∑ _v : V, Fintype.card V :=
              Finset.sum_le_sum fun v _ => (h'.dep_lt_card v).le
          _ = Fintype.card V * Fintype.card V := by simp
      obtain ⟨par', dep', h', hlt⟩ :=
        if hle : dep x ≤ dep y then rehang h hxy hx hy hle
        else rehang h hxy.symm hy hx (by omega)
      have hb := hbound par dep h
      have hb' := hbound par' dep' h'
      exact ih _ (by omega) par' dep' h' rfl

end Existence

/-! ### Branches of small height induce trees -/

section Branch

variable {G : SimpleGraph V} {g : ℕ}

/-- Inside a branch of height at most `g - 2`, every edge of `G` is a tree edge. -/
theorem NormalTree.adj_eq_par (T : NormalTree G) (hg : HasGirthAtLeast G g) {U : Finset V}
    {u : V} (hdesc : ∀ v ∈ U, Anc T.par u v) (hdep : ∀ v ∈ U, T.dep v ≤ T.dep u + (g - 2))
    {x y : V} (hx : x ∈ U) (hy : y ∈ U) (hxy : G.Adj x y) :
    (x ≠ T.root ∧ y = T.par x) ∨ (y ≠ T.root ∧ x = T.par y) := by
  classical
  have h := T.isRootedTree
  -- the ancestor-to-descendant case, stated for an arbitrary orientation
  have key : ∀ a b, a ∈ U → b ∈ U → G.Adj a b → Anc T.par a b → b ≠ T.root ∧ a = T.par b := by
    intro a b ha hb hab hanc
    obtain ⟨k, hk, hka, hdk⟩ := h.anc_exact hanc
    have hk0 : k ≠ 0 := by rintro rfl; exact hab.ne hka.symm
    have hbr : b ≠ T.root := fun hbr => by rw [hbr, h.dep_root] at hk; omega
    by_cases hk1 : k = 1
    · subst hk1
      exact ⟨hbr, hka.symm⟩
    · exfalso
      obtain ⟨ka, -, -, hda⟩ := h.anc_exact (hdesc a ha)
      subst hka
      have hdb := hdep b hb
      have hnot : s(T.par^[k] b, b) ∉ (upWalk h k b hk).edges := by
        intro he
        obtain ⟨j, hj, hje⟩ := upWalk_edges h k b hk _ he
        rw [Sym2.eq_iff] at hje
        rcases hje with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg T.dep h2
          simp only [h.dep_iterate] at this
          omega
        · have e1 := congrArg T.dep h1
          have e2 := congrArg T.dep h2
          simp only [h.dep_iterate] at e1 e2
          omega
      have hq : (Walk.cons hab (upWalk h k b hk).bypass).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        exact ⟨Walk.bypass_isPath _, fun he => hnot (Walk.edges_bypass_subset_edges _ he)⟩
      have hlen := hg _ hq
      have hql : (upWalk h k b hk).bypass.length ≤ k :=
        (Walk.length_bypass_le_length _).trans (upWalk_length h k b hk).le
      simp only [Walk.length_cons] at hlen
      omega
  rcases T.normal x y hxy with ha | ha
  · exact Or.inr (key x y hx hy hxy ha)
  · exact Or.inl (key y x hy hx hxy.symm ha)

/-- A branch of a normal spanning tree of height at most `g - 2`, closed under parents up to
its top vertex, induces a tree in `G`. -/
theorem NormalTree.induce_isTree (T : NormalTree G) (hg : HasGirthAtLeast G g) {U : Finset V}
    {u : V} (hu : u ∈ U) (hdesc : ∀ v ∈ U, Anc T.par u v)
    (hclosed : ∀ v ∈ U, v ≠ u → T.par v ∈ U) (hdep : ∀ v ∈ U, T.dep v ≤ T.dep u + (g - 2)) :
    (G.induce (U : Set V)).IsTree := by
  have h := T.isRootedTree
  have hreach : ∀ n, ∀ v (hv : v ∈ U), T.dep v = n →
      (G.induce (U : Set V)).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hn
      by_cases hvu : v = u
      · subst hvu; rfl
      · have hvr : v ≠ T.root := by
          rintro rfl
          exact hvu (h.eq_root_of_anc_root (hdesc _ hv)).symm
        have hp := hclosed v hv hvu
        have hd := h.dep_par v hvr
        refine Reachable.trans ?_ (ih _ (by omega) _ hp rfl)
        exact Adj.reachable (by simpa using h.adj_par v hvr)
  have : Nonempty (U : Set V) := ⟨⟨u, hu⟩⟩
  refine ⟨⟨fun a b => (hreach _ _ a.2 rfl).trans (hreach _ _ b.2 rfl).symm⟩, ?_⟩
  refine isAcyclic_of_potential (fun v => T.dep v.1) ?_
  rintro ⟨x, hx⟩ ⟨a, ha⟩ ⟨b, hb⟩ hxa hxb hax hbx
  simp only [comap_adj, Function.Embedding.coe_subtype] at hxa hxb hax hbx
  have pa := T.adj_eq_par hg hdesc hdep hx ha hxa
  have pb := T.adj_eq_par hg hdesc hdep hx hb hxb
  rcases pa with ⟨-, rfl⟩ | ⟨ha0, rfl⟩
  · rcases pb with ⟨-, rfl⟩ | ⟨hb0, rfl⟩
    · rfl
    · have := h.dep_par b hb0; omega
  · have := h.dep_par a ha0; omega

end Branch

/-! ## The upper bound -/

section Upper

variable [Fintype V] {G : SimpleGraph V} {g : ℕ}

omit [Fintype V] in
theorem NormalTree.iterate_mem (T : NormalTree G) {A : Finset V} (hroot : T.root ∈ A)
    (hA : ∀ v ∈ A, v ≠ T.root → T.par v ∈ A) : ∀ k v, v ∈ A → T.par^[k] v ∈ A := by
  intro k
  induction k with
  | zero => exact fun v hv => hv
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply]
    apply ih
    by_cases hvr : v = T.root
    · rw [hvr, T.isRootedTree.par_root]; exact hroot
    · exact hA v hv hvr

/-- Greedy cutting of deepest branches. -/
theorem NormalTree.exists_cut (T : NormalTree G) (hg : HasGirthAtLeast G g) (hg3 : 3 ≤ g) :
    ∀ (m : ℕ) (A : Finset V), A.card = m → T.root ∈ A → (∀ v ∈ A, v ≠ T.root → T.par v ∈ A) →
      ∃ P : Finset (Finset V), (∀ p ∈ P, (G.induce (p : Set V)).IsTree) ∧
        (P : Set (Finset V)).PairwiseDisjoint id ∧ (∀ v ∈ A, ∃ p ∈ P, v ∈ p) ∧
        (∀ p ∈ P, p ⊆ A) ∧ P.card * (g - 1) ≤ A.card + (g - 2) := by
  classical
  have h := T.isRootedTree
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hAm hroot hA
    by_cases hall : ∀ v ∈ A, T.dep v ≤ g - 2
    · refine ⟨{A}, ?_, by simp, fun v hv => ⟨A, mem_singleton_self _, hv⟩, ?_, ?_⟩
      · intro p hp
        rw [mem_singleton] at hp
        subst hp
        refine T.induce_isTree hg hroot (fun v _ => h.anc_root v) (fun v hv _ => ?_) ?_
        · by_cases hvr : v = T.root
          · rw [hvr, h.par_root]; exact hroot
          · exact hA v hv hvr
        · intro v hv; rw [h.dep_root]; simpa using hall v hv
      · intro p hp; rw [mem_singleton] at hp; rw [hp]
      · have : 1 ≤ A.card := card_pos.2 ⟨_, hroot⟩
        simp only [card_singleton, one_mul]
        omega
    · push Not at hall
      obtain ⟨w, hwA, hw⟩ := hall
      obtain ⟨l, hlA, hmax⟩ := A.exists_max_image T.dep ⟨_, hroot⟩
      have hl : g - 2 < T.dep l := lt_of_lt_of_le hw (hmax w hwA)
      set u := T.par^[g - 2] l with hu_def
      have hdu : T.dep u = T.dep l - (g - 2) := h.dep_iterate _ _
      have hur : u ≠ T.root := fun hur => by
        have := congrArg T.dep hur; rw [h.dep_root] at this; omega
      have huA : u ∈ A := T.iterate_mem hroot hA _ _ hlA
      set U := A.filter (Anc T.par u) with hU
      set A' := A.filter (fun v => ¬Anc T.par u v) with hA'
      have hrA' : T.root ∈ A' := by
        rw [hA', mem_filter]
        exact ⟨hroot, fun ha => hur (h.eq_root_of_anc_root ha)⟩
      have hA'cl : ∀ v ∈ A', v ≠ T.root → T.par v ∈ A' := by
        intro v hv hvr
        rw [hA', mem_filter] at hv ⊢
        exact ⟨hA v hv.1 hvr, fun ha => hv.2 (anc_of_anc_par ha)⟩
      have hlt : A'.card < m := by
        rw [← hAm]
        apply card_lt_card
        rw [hA']
        exact filter_ssubset.2 ⟨u, huA, fun ha => ha ⟨0, rfl⟩⟩
      obtain ⟨P', hPt, hPd, hPc, hPs, hPcard⟩ := ih _ hlt A' rfl hrA' hA'cl
      have hUtree : (G.induce (U : Set V)).IsTree := by
        refine T.induce_isTree hg (u := u) ?_ ?_ ?_ ?_
        · rw [hU, mem_filter]; exact ⟨huA, 0, rfl⟩
        · intro v hv; rw [hU, mem_filter] at hv; exact hv.2
        · intro v hv hvu
          rw [hU, mem_filter] at hv ⊢
          have hvr : v ≠ T.root := by
            rintro rfl; exact hur (h.eq_root_of_anc_root hv.2)
          exact ⟨hA v hv.1 hvr, anc_par_of_anc hv.2 hvu⟩
        · intro v hv
          rw [hU, mem_filter] at hv
          have := hmax v hv.1
          omega
      have hdisj : ∀ q ∈ P', Disjoint U q := by
        intro q hq
        refine disjoint_left.2 fun v hvU hvq => ?_
        have := hPs q hq hvq
        rw [hU, mem_filter] at hvU
        rw [hA', mem_filter] at this
        exact this.2 hvU.2
      have hUnot : U ∉ P' := by
        intro hUP
        have hu : u ∈ U := by rw [hU, mem_filter]; exact ⟨huA, 0, rfl⟩
        exact disjoint_left.1 (hdisj U hUP) hu hu
      have hUcard : g - 1 ≤ U.card := by
        have hinj : Set.InjOn (fun k => T.par^[k] l) (range (g - 1) : Set ℕ) := by
          intro a ha b hb hab
          simp only [coe_range, Set.mem_Iio] at ha hb
          have := congrArg T.dep hab
          simp only [h.dep_iterate] at this
          omega
        have hsub : (range (g - 1)).image (fun k => T.par^[k] l) ⊆ U := by
          intro v hv
          rw [mem_image] at hv
          obtain ⟨k, hk, rfl⟩ := hv
          rw [mem_range] at hk
          rw [hU, mem_filter]
          refine ⟨T.iterate_mem hroot hA _ _ hlA, g - 2 - k, ?_⟩
          rw [← Function.iterate_add_apply, hu_def]
          congr 1
          omega
        have := card_le_card hsub
        rwa [card_image_of_injOn hinj, card_range] at this
      have hsplit : U.card + A'.card = A.card := card_filter_add_card_filter_not _
      refine ⟨insert U P', ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [mem_insert] at hp
        rcases hp with rfl | hp
        · exact hUtree
        · exact hPt p hp
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hPd, fun q hq _ => hdisj q hq⟩
      · intro v hv
        by_cases ha : Anc T.par u v
        · exact ⟨U, mem_insert_self _ _, by rw [hU, mem_filter]; exact ⟨hv, ha⟩⟩
        · obtain ⟨p, hp, hvp⟩ := hPc v (by rw [hA', mem_filter]; exact ⟨hv, ha⟩)
          exact ⟨p, mem_insert_of_mem hp, hvp⟩
      · intro p hp
        rw [mem_insert] at hp
        rcases hp with rfl | hp
        · exact filter_subset _ _
        · exact (hPs p hp).trans (filter_subset _ _)
      · rw [card_insert_of_notMem hUnot, add_one_mul]
        omega

/-- Every finite connected graph of girth at least `g ≥ 3` on `n` vertices has a tree cover
with at most `⌈n / (g - 1)⌉` parts. -/
theorem exists_treeCover (hG : G.Connected) (hg3 : 3 ≤ g) (hg : HasGirthAtLeast G g) :
    ∃ P, IsTreeCover G P ∧ P.card * (g - 1) ≤ Fintype.card V + (g - 2) := by
  classical
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨T, -⟩ := exists_normalTree hG r
  obtain ⟨P, hPt, hPd, hPc, -, hcard⟩ :=
    T.exists_cut hg hg3 _ univ rfl (mem_univ _) (fun v _ _ => mem_univ _)
  exact ⟨P, ⟨hPt, hPd, fun v => hPc v (mem_univ v)⟩, by simpa using hcard⟩

/-- **Main theorem.** `T(G) ≤ ⌈n / (g - 1)⌉` for connected graphs of girth at least `g ≥ 3`. -/
theorem treeCoverNumber_le_ceil (hG : G.Connected) (hg3 : 3 ≤ g) (hg : HasGirthAtLeast G g) :
    treeCoverNumber G ≤ (Fintype.card V + g - 2) / (g - 1) := by
  obtain ⟨P, hP, hcard⟩ := exists_treeCover hG hg3 hg
  refine (Nat.sInf_le (show P.card ∈ {k | ∃ P, IsTreeCover G P ∧ P.card = k} from
    ⟨P, hP, rfl⟩)).trans ?_
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

/-- **Bozeman's Conjecture 3.3.** A connected triangle-free graph on `n` vertices has
`T(G) ≤ ⌈n / 3⌉`. -/
theorem bozeman_conjecture_3_3 (hG : G.Connected) (htf : G.CliqueFree 3) :
    treeCoverNumber G ≤ (Fintype.card V + 2) / 3 := by
  have := treeCoverNumber_le_ceil (g := 4) hG (by omega) ((hasGirthAtLeast_four_iff G).2 htf)
  have e : Fintype.card V + 4 - 2 = Fintype.card V + 2 := by omega
  rw [e] at this
  exact this

end Upper

/-! ## Sharpness: bouquets of cycles with a pendant path

`BV k m s` has a hub `none`, `k` petals `(i, t)` with `t < m`, and a pendant path `j < s`.
Each petal together with the hub is a cycle of length `m + 1`.
-/

/-- Vertex type of the bouquet. -/
abbrev BV (k m s : ℕ) := Option ((Fin k × Fin m) ⊕ Fin s)

section Bouquet

variable {k m s : ℕ}

/-- Petal index of a vertex (`none` for the hub and the pendant path). -/
def bBlk : BV k m s → Option (Fin k)
  | some (Sum.inl p) => some p.1
  | _ => none

/-- Position of a vertex along its petal or along the pendant path. -/
def bPos : BV k m s → ℕ
  | some (Sum.inl p) => p.2.val
  | some (Sum.inr j) => j.val
  | none => 0

/-- Neighbours of the hub: the two ends of each petal and the start of the pendant path. -/
def HubNbr (v : BV k m s) : Prop :=
  v ≠ none ∧ (bPos v = 0 ∨ (bBlk v ≠ none ∧ bPos v + 1 = m))

variable (k m s) in
/-- `k` cycles of length `m + 1` sharing the hub, plus a pendant path on `s` vertices. -/
def bouquet : SimpleGraph (BV k m s) where
  Adj a b := (a = none ∧ HubNbr b) ∨ (b = none ∧ HubNbr a) ∨
    (a ≠ none ∧ b ≠ none ∧ bBlk a = bBlk b ∧ (bPos a + 1 = bPos b ∨ bPos b + 1 = bPos a))
  symm := ⟨fun a b h => by
    rcases h with h | h | ⟨h1, h2, h3, h4⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm, h4.symm⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨-, -, -, h | h⟩
    · exact h rfl
    · exact h rfl
    · omega
    · omega⟩

theorem bouquet_ext {a b : BV k m s} (ha : a ≠ none) (hb : b ≠ none) (h1 : bBlk a = bBlk b)
    (h2 : bPos a = bPos b) : a = b := by
  rcases a with _ | (⟨i, t⟩ | j) <;> rcases b with _ | (⟨i', t'⟩ | j') <;>
    simp_all [bBlk, bPos, Fin.ext_iff]

theorem bouquet_step {a b : BV k m s} (h : (bouquet k m s).Adj a b) (ha : a ≠ none)
    (hb : b ≠ none) : bBlk a = bBlk b ∧ (bPos a + 1 = bPos b ∨ bPos b + 1 = bPos a) := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, h⟩
  · exact absurd rfl ha
  · exact absurd rfl hb
  · exact h

theorem bouquet_hub_adj {b : BV k m s} : (bouquet k m s).Adj none b ↔ HubNbr b := by
  constructor
  · rintro (⟨-, h⟩ | ⟨rfl, h, -⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd rfl h
    · exact absurd rfl h
  · exact fun h => Or.inl ⟨rfl, h⟩

theorem bouquet_pred {v : BV k m s} (hv : v ≠ none) {p : ℕ} (hp : bPos v = p + 1) :
    ∃ w : BV k m s, w ≠ none ∧ bBlk w = bBlk v ∧ bPos w = p := by
  rcases v with _ | (⟨i, t⟩ | j)
  · exact absurd rfl hv
  · exact ⟨some (Sum.inl (i, ⟨p, by have := t.isLt; simp only [bPos] at hp; omega⟩)),
      by simp, rfl, rfl⟩
  · exact ⟨some (Sum.inr ⟨p, by have := j.isLt; simp only [bPos] at hp; omega⟩), by simp, rfl, rfl⟩

/-- Inside a hub-containing union of blocks, every vertex is reachable from the hub. -/
theorem bouquet_reach_induce (S : Set (BV k m s)) (h0 : none ∈ S)
    (hS : ∀ v ∈ S, v ≠ none → ∀ w, w ≠ none → bBlk w = bBlk v → w ∈ S) :
    ∀ p v (hv : v ∈ S), v ≠ none → bPos v = p →
      ((bouquet k m s).induce S).Reachable ⟨none, h0⟩ ⟨v, hv⟩ := by
  intro p
  induction p with
  | zero =>
    intro v hv hvn hp
    exact Adj.reachable (induce_adj.2 (bouquet_hub_adj.2 ⟨hvn, Or.inl hp⟩))
  | succ p ih =>
    intro v hv hvn hp
    obtain ⟨w, hwn, hwb, hwp⟩ := bouquet_pred hvn hp
    have hwS := hS v hv hvn w hwn hwb
    refine (ih w hwS hwn hwp).trans (Adj.reachable (induce_adj.2 ?_))
    exact Or.inr (Or.inr ⟨hwn, hvn, hwb, Or.inl (by show bPos w + 1 = bPos v; omega)⟩)

theorem bouquet_connected : (bouquet k m s).Connected := by
  have hreach : ∀ v, (bouquet k m s).Reachable none v := by
    intro v
    by_cases hv : v = none
    · rw [hv]
    · have := bouquet_reach_induce Set.univ (Set.mem_univ _)
        (fun _ _ _ w _ _ => Set.mem_univ w) _ v (Set.mem_univ v) hv rfl
      exact this.map (Embedding.induce Set.univ).toHom
  exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩

theorem bouquet_walk_avoid {x y : BV k m s} (p : (bouquet k m s).Walk x y)
    (hp : none ∉ p.support) :
    bBlk x = bBlk y ∧ bPos y ≤ bPos x + p.length ∧ bPos x ≤ bPos y + p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hp
    obtain ⟨h1, h2, h3⟩ := ih hp.2
    obtain ⟨b1, b2⟩ := bouquet_step h (Ne.symm hp.1)
      (fun e => hp.2 (e ▸ q.start_mem_support))
    simp only [Walk.length_cons]
    exact ⟨b1.trans h1, by omega, by omega⟩

theorem bouquet_hub_path {a b : BV k m s} (mid : (bouquet k m s).Walk b a) (hp : mid.IsPath)
    (hn : none ∉ mid.support) (ha : HubNbr a) (hb : HubNbr b) (h1 : 1 ≤ mid.length) :
    m - 1 ≤ mid.length := by
  by_cases hab : a = b
  · subst hab
    rw [Walk.isPath_iff_nil, ← Walk.length_eq_zero_iff] at hp
    omega
  · obtain ⟨e1, e2, e3⟩ := bouquet_walk_avoid mid hn
    rcases ha with ⟨ha0, ha1 | ⟨-, ha3⟩⟩ <;> rcases hb with ⟨hb0, hb1 | ⟨-, hb3⟩⟩
    · exact absurd (bouquet_ext ha0 hb0 e1.symm (by omega)) hab
    · omega
    · omega
    · exact absurd (bouquet_ext ha0 hb0 e1.symm (by omega)) hab

/-- The bouquet has girth `m + 1`. -/
theorem bouquet_girth : HasGirthAtLeast (bouquet k m s) (m + 1) := by
  intro u c hc
  by_cases hhub : none ∈ c.support
  · set c' := c.rotate none hhub
    have hc' : c'.IsCycle := hc.rotate hhub
    have hlen : c'.length = c.length := Walk.length_rotate _ _ _
    have hnn := hc'.not_nil
    have h3 := hc'.three_le_length
    have ht := Walk.length_tail_add_one hnn
    have htnn : ¬c'.tail.Nil := Walk.not_nil_iff_lt_length.2 (by omega)
    have hrnn : ¬c'.tail.reverse.Nil :=
      Walk.not_nil_iff_lt_length.2 (by rw [Walk.length_reverse]; omega)
    have hr := Walk.length_tail_add_one hrnn
    rw [Walk.length_reverse] at hr
    have hnd : (none :: c'.tail.reverse.tail.support).Nodup := by
      rw [Walk.cons_support_tail hrnn, Walk.support_reverse, List.nodup_reverse,
        Walk.support_tail_of_not_nil _ hnn]
      exact hc'.support_nodup
    rw [List.nodup_cons] at hnd
    have hmid := bouquet_hub_path c'.tail.reverse.tail (Walk.isPath_def _ |>.2 hnd.2) hnd.1
      (bouquet_hub_adj.1 (c'.adj_snd hnn)) (bouquet_hub_adj.1 (c'.tail.reverse.adj_snd hrnn))
      (by omega)
    omega
  · exfalso
    refine not_isCycle_of_potential bPos {v | v ≠ none} ?_ c hc
      (fun v hv h => hhub (h ▸ hv))
    intro x hx a b hxa hxb ha hb hax hbx
    obtain ⟨ba, pa⟩ := bouquet_step hxa hx ha
    obtain ⟨bb, pb⟩ := bouquet_step hxb hx hb
    exact bouquet_ext ha hb (ba.symm.trans bb) (by omega)

theorem bouquet_petal_two_nbrs (hm : 2 ≤ m) (i : Fin k) (v : BV k m s)
    (hv : v = none ∨ bBlk v = some i) :
    ∃ a b, a ≠ b ∧ (a = none ∨ bBlk a = some i) ∧ (b = none ∨ bBlk b = some i) ∧
      (bouquet k m s).Adj v a ∧ (bouquet k m s).Adj v b := by
  rcases hv with rfl | hv
  · refine ⟨some (Sum.inl (i, ⟨0, by omega⟩)), some (Sum.inl (i, ⟨m - 1, by omega⟩)), ?_,
      Or.inr rfl, Or.inr rfl, bouquet_hub_adj.2 ⟨by simp, Or.inl rfl⟩,
      bouquet_hub_adj.2 ⟨by simp, Or.inr ⟨by simp [bBlk], by simp only [bPos]; omega⟩⟩⟩
    simp only [ne_eq, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and, Fin.ext_iff]
    omega
  · rcases v with _ | (⟨i', t⟩ | j)
    · simp [bBlk] at hv
    · simp only [bBlk, Option.some.injEq] at hv
      subst hv
      have hhub : HubNbr (some (Sum.inl (i', t)) : BV k m s) →
          (bouquet k m s).Adj (some (Sum.inl (i', t))) none :=
        fun h => Or.inr (Or.inl ⟨rfl, h⟩)
      have hpet : ∀ t' : Fin m, (t.val + 1 = t'.val ∨ t'.val + 1 = t.val) →
          (bouquet k m s).Adj (some (Sum.inl (i', t))) (some (Sum.inl (i', t'))) :=
        fun t' h => Or.inr (Or.inr ⟨by simp, by simp, rfl, h⟩)
      have htm := t.isLt
      by_cases h0 : t.val = 0
      · refine ⟨none, some (Sum.inl (i', ⟨1, by omega⟩)), by simp, Or.inl rfl, Or.inr rfl,
          hhub ⟨by simp, Or.inl h0⟩, hpet _ (Or.inl (by simp only; omega))⟩
      · by_cases h1 : t.val + 1 = m
        · refine ⟨some (Sum.inl (i', ⟨t.val - 1, by omega⟩)), none, by simp, Or.inr rfl,
            Or.inl rfl, hpet _ (Or.inr (by simp only; omega)),
            hhub ⟨by simp, Or.inr ⟨by simp [bBlk], h1⟩⟩⟩
        · refine ⟨some (Sum.inl (i', ⟨t.val - 1, by omega⟩)),
            some (Sum.inl (i', ⟨t.val + 1, by omega⟩)), ?_, Or.inr rfl, Or.inr rfl,
            hpet _ (Or.inr (by simp only; omega)), hpet _ (Or.inl rfl)⟩
          simp only [ne_eq, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and,
            Fin.ext_iff]
          omega
    · simp [bBlk] at hv

/-- A tree containing the hub misses a vertex of every petal. -/
theorem bouquet_not_petal_subset (hm : 2 ≤ m) {R : Finset (BV k m s)}
    (hR : ((bouquet k m s).induce (R : Set (BV k m s))).IsTree) (h0 : none ∈ R) (i : Fin k) :
    ∃ t : Fin m, some (Sum.inl (i, t)) ∉ R := by
  classical
  by_contra hall
  push Not at hall
  set S : Set (BV k m s) := {v | v = none ∨ bBlk v = some i} with hSdef
  have hSR : S ⊆ (R : Set (BV k m s)) := by
    rintro v (rfl | hv)
    · exact h0
    · rcases v with _ | (⟨i', t⟩ | j)
      · simp [bBlk] at hv
      · simp only [bBlk, Option.some.injEq] at hv
        subst hv
        exact hall t
      · simp [bBlk] at hv
  have h0S : none ∈ S := Or.inl rfl
  have hacyc : ((bouquet k m s).induce S).IsAcyclic :=
    IsAcyclic.embedding ((bouquet k m s).induceHomOfLE hSR) hR.isAcyclic
  have hconn : ((bouquet k m s).induce S).Connected := by
    have hreach : ∀ v : S, ((bouquet k m s).induce S).Reachable ⟨none, h0S⟩ v := by
      rintro ⟨v, hv⟩
      by_cases hvn : v = none
      · subst hvn; rfl
      · refine bouquet_reach_induce S h0S ?_ _ v hv hvn rfl
        intro x hx hxn w _ hw
        rcases hx with hx | hx
        · exact absurd hx hxn
        · exact Or.inr (hw.trans hx)
    have : Nonempty S := ⟨⟨none, h0S⟩⟩
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  have htree : ((bouquet k m s).induce S).IsTree := ⟨hconn, hacyc⟩
  have hi0 : (some (Sum.inl (i, ⟨0, by omega⟩)) : BV k m s) ∈ S := Or.inr rfl
  have : Nontrivial S := ⟨⟨⟨none, h0S⟩, ⟨_, hi0⟩, by simp⟩⟩
  obtain ⟨⟨v, hvS⟩, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
  obtain ⟨a, b, hab, haS, hbS, hva, hvb⟩ := bouquet_petal_two_nbrs hm i v hvS
  have : 1 < ((bouquet k m s).induce S).degree ⟨v, hvS⟩ := by
    rw [← card_neighborFinset_eq_degree, Finset.one_lt_card]
    refine ⟨⟨a, haS⟩, ?_, ⟨b, hbS⟩, ?_, fun h => hab (congrArg Subtype.val h)⟩
    · rw [mem_neighborFinset]; exact hva
    · rw [mem_neighborFinset]; exact hvb
  omega

theorem bouquet_walk_blk (S : Set (BV k m s)) (hS : none ∉ S) {x y : S}
    (w : ((bouquet k m s).induce S).Walk x y) : bBlk x.1 = bBlk y.1 := by
  induction w with
  | nil => rfl
  | @cons u v _ h _ ih =>
    exact (bouquet_step (induce_adj.1 h) (fun e => hS (e ▸ u.2))
      (fun e => hS (e ▸ v.2))).1.trans ih

/-- Every tree cover of the bouquet has at least `k + 1` parts. -/
theorem bouquet_lower (hm : 2 ≤ m) {P : Finset (Finset (BV k m s))}
    (hP : IsTreeCover (bouquet k m s) P) : k + 1 ≤ P.card := by
  classical
  obtain ⟨hPt, hPd, hPc⟩ := hP
  obtain ⟨R, hR, h0⟩ := hPc none
  have hx : ∀ i : Fin k, ∃ t : Fin m, some (Sum.inl (i, t)) ∉ R :=
    fun i => bouquet_not_petal_subset hm (hPt R hR) h0 i
  choose t ht using hx
  have hq : ∀ i : Fin k, ∃ Q ∈ P, some (Sum.inl (i, t i)) ∈ Q := fun i => hPc _
  choose Q hQP hQ using hq
  have hQR : ∀ i, Q i ≠ R := fun i h => ht i (h ▸ hQ i)
  have hnone : ∀ i, none ∉ Q i := by
    intro i hn
    have hd : Disjoint (Q i) R := hPd (mem_coe.2 (hQP i)) (mem_coe.2 hR) (hQR i)
    exact disjoint_left.1 hd hn h0
  have hinj : ∀ i j, Q i = Q j → i = j := by
    intro i j hij
    have hj : some (Sum.inl (j, t j)) ∈ Q i := hij ▸ hQ j
    obtain ⟨w⟩ := (hPt (Q i) (hQP i)).connected.preconnected
      (⟨_, hQ i⟩ : (Q i : Set (BV k m s))) ⟨_, hj⟩
    have := bouquet_walk_blk (Q i : Set (BV k m s)) (hnone i) w
    simpa [bBlk] using this
  have hcard := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin k)))
    (t := P.erase R) (fun i => Q i) (by intro i _; exact mem_erase.2 ⟨hQR i, hQP i⟩)
    (by intro i _ j _ h; exact hinj i j h)
  rw [card_univ, Fintype.card_fin, card_erase_of_mem hR] at hcard
  have := card_pos.2 ⟨R, hR⟩
  omega

end Bouquet

/-- **Sharpness.** For every `g ≥ 3` and `n ≥ 1` some connected graph on `n` vertices with girth
at least `g` has `T(G) = ⌈n / (g - 1)⌉`. -/
theorem treeCoverNumber_sharp (g n : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), Fintype.card W = n ∧ G.Connected ∧
      HasGirthAtLeast G g ∧ treeCoverNumber G = (n + g - 2) / (g - 1) := by
  classical
  have hm : 2 ≤ g - 1 := by omega
  have hdm := Nat.div_add_mod (n - 1) (g - 1)
  have hs := Nat.mod_lt (n - 1) (show 0 < g - 1 by omega)
  set m := g - 1 with hm_def
  set k := (n - 1) / m
  set s := (n - 1) % m
  have hcard : Fintype.card (BV k m s) = n := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_comm]
    omega
  have hval : (n + g - 2) / m = k + 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [add_one_mul, Nat.mul_comm]; omega
    · rw [add_mul, add_one_mul, one_mul, Nat.mul_comm]; omega
  have hgirth : HasGirthAtLeast (bouquet k m s) g := by
    have := bouquet_girth (k := k) (m := m) (s := s)
    rwa [show m + 1 = g by omega] at this
  refine ⟨BV k m s, inferInstance, bouquet k m s, hcard, bouquet_connected, hgirth, ?_⟩
  apply le_antisymm
  · have := treeCoverNumber_le_ceil bouquet_connected hg hgirth
    rwa [hcard] at this
  · rw [hval]
    obtain ⟨P, hP, -⟩ := exists_treeCover bouquet_connected hg hgirth
    exact le_csInf ⟨_, P, hP, rfl⟩ fun c ⟨P, hP, hc⟩ => hc ▸ bouquet_lower hm hP

end BozemanTreeCoverGirth
