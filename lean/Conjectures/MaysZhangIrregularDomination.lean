import Mathlib

/-!
# Irregular domination graphs of diameter at least 4

C. Mays and P. Zhang, *Irregular domination trees and forests*, Discrete Math. Lett. 11 (2023)
31–37, Conjecture 4.1 (first posed as Problem 5.2 in *Irregular domination graphs*,
Contrib. Math. 6 (2022) 5–14): every connected graph of diameter at least 4 is an irregular
domination graph.

A set `S` of vertices of a connected graph `G` with distinct positive labels `ℓ` is an irregular
dominating set if every vertex `v` has some `u ∈ S` with `d(u, v) = ℓ(u)`; it is minimal if every
`u ∈ S` dominates some vertex that no other vertex of `S` dominates. `H` is an irregular
domination graph if `H ≅ G[S]` for such a minimal set `S` of some connected graph `G`.

Construction (`extGraph`): add to `H` a hub `z` adjacent to `h` and to `W = V(H) - N_H[h]`, and a
pendant path `h - y_1 - ... - y_{n-1}`. With `i(u) = ℓ(u) - d(u, h)` a bijection onto
`{0, ..., n-1}`, the tail vertex `y_j` is dominated exactly by `i⁻¹(j)` and `h` exactly by
`i⁻¹(0) = v0`.
-/

namespace MaysZhangIrregularDomination

/-! ## Definitions -/

/-- `ι(β)` with labels `ℓ` is a minimal irregular dominating set of `G`. -/
structure MinIrrDom {α β : Type*} (G : SimpleGraph α) (ι : β ↪ α) (ℓ : β → ℕ) : Prop where
  pos : ∀ u, 0 < ℓ u
  inj : Function.Injective ℓ
  dom : ∀ v : α, ∃ u : β, G.dist (ι u) v = ℓ u
  priv : ∀ u : β, ∃ v : α, G.dist (ι u) v = ℓ u ∧ ∀ u' : β, G.dist (ι u') v = ℓ u' → u' = u

/-- `H` is an irregular domination graph: it is the induced subgraph `G[S]` (`G.comap ι = H`) of a
minimal irregular dominating set `S` of a finite connected graph `G`. -/
def IsIrrDomGraph {β : Type} [Fintype β] (H : SimpleGraph β) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (ι : β ↪ α) (ℓ : β → ℕ),
    G.Connected ∧ G.comap ι = H ∧ MinIrrDom G ι ℓ

/-- Diameter of a finite graph. -/
noncomputable def diam {β : Type} [Fintype β] (H : SimpleGraph β) : ℕ :=
  Finset.univ.sup (fun p : β × β => H.dist p.1 p.2)

/-! ## Distance tools -/

section Dist

variable {α : Type*} {G : SimpleGraph α}

lemma dist_le_of_walk {u v : α} (p : G.Walk u v) {k : ℕ} (hk : p.length = k) :
    G.dist u v ≤ k :=
  hk ▸ SimpleGraph.dist_le p

/-- A function increasing by at most one along each edge bounds the walk length from below. -/
lemma le_add_length (F : α → ℕ) (hF : ∀ x y, G.Adj x y → F y ≤ F x + 1) {u v : α}
    (p : G.Walk u v) : F v ≤ F u + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have := hF _ _ hadj
    omega

lemma le_add_dist (hG : G.Connected) (F : α → ℕ) (hF : ∀ x y, G.Adj x y → F y ≤ F x + 1)
    (u v : α) : F v ≤ F u + G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  rw [← hp]
  exact le_add_length F hF p

lemma dist_le_dist_add_one (hG : G.Connected) {u x y : α} (hxy : G.Adj x y) :
    G.dist u y ≤ G.dist u x + 1 := by
  have := hG.dist_triangle (u := u) (v := x) (w := y)
  rwa [SimpleGraph.dist_eq_one_iff_adj.2 hxy] at this

end Dist

/-! ## Ranking by an injective key -/

section Rank

variable {β : Type} [Fintype β]

/-- Number of elements with a smaller key. -/
def rank (key : β → ℕ) (u : β) : ℕ := (Finset.univ.filter fun x => key x < key u).card

lemma rank_lt_rank {key : β → ℕ} {x y : β} (hxy : key x < key y) : rank key x < rank key y := by
  have hsub : (Finset.univ.filter fun z => key z < key x) ⊆
      Finset.univ.filter fun z => key z < key y := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hxy
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨x, by simp [hxy], by simp⟩)

lemma rank_injective {key : β → ℕ} (hk : Function.Injective key) :
    Function.Injective (rank key) := by
  intro x y hxy
  rcases lt_trichotomy (key x) (key y) with hl | he | hg
  · exact absurd hxy (rank_lt_rank hl).ne
  · exact hk he
  · exact absurd hxy (rank_lt_rank hg).ne'

lemma rank_lt_card (key : β → ℕ) (u : β) : rank key u < Fintype.card β := by
  unfold rank
  rw [← Finset.card_univ]
  exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨u, Finset.mem_univ _, lt_irrefl _⟩)

/-- The rank is a bijection onto `{0, ..., |β| - 1}`. -/
lemma rank_surjective {key : β → ℕ} (hk : Function.Injective key) {j : ℕ}
    (hj : j < Fintype.card β) : ∃ u, rank key u = j := by
  let f : β → Fin (Fintype.card β) := fun u => ⟨rank key u, rank_lt_card key u⟩
  have hf : Function.Injective f := fun x y hxy => rank_injective hk (congrArg Fin.val hxy)
  obtain ⟨u, hu⟩ :=
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, (Fintype.card_fin _).symm⟩).2 ⟨j, hj⟩
  exact ⟨u, congrArg Fin.val hu⟩

end Rank

section Key

variable {β : Type} {n : ℕ} {p : β → ℕ} {e : β ≃ Fin n}

lemma key_lt {x y : β} (hxy : p x < p y) : p x * n + (e x).val < p y * n + (e y).val := by
  have h0 : p x + 1 ≤ p y := hxy
  have h1 : (p x + 1) * n ≤ p y * n := Nat.mul_le_mul h0 (le_refl n)
  have h2 := (e x).isLt
  rw [Nat.add_mul, one_mul] at h1
  generalize p x * n = A at h1 ⊢
  generalize p y * n = B at h1 ⊢
  omega

lemma key_inj : Function.Injective fun x => p x * n + (e x).val := by
  intro x y hxy
  have hxy' : p x * n + (e x).val = p y * n + (e y).val := hxy
  rcases lt_trichotomy (p x) (p y) with hl | he | hg
  · have := key_lt (e := e) hl
    omega
  · rw [he] at hxy'
    exact e.injective (Fin.ext (by omega))
  · have := key_lt (e := e) hg
    omega

end Key

/-! ## The extension graph -/

section Construction

variable {β : Type} (H : SimpleGraph β) (h : β)

/-- Adjacency of the extension graph: `inl (some b)` is `b ∈ V(H)`, `inl none` is the hub `z`
(adjacent to `h` and to every non-neighbour of `h`), and `inr k` is the tail vertex `y_{k+1}`. -/
def extAdj {m : ℕ} : Option β ⊕ Fin m → Option β ⊕ Fin m → Prop
  | .inl (some a), .inl (some b) => H.Adj a b
  | .inl (some a), .inl none => ¬ H.Adj h a
  | .inl none, .inl (some b) => ¬ H.Adj h b
  | .inl none, .inl none => False
  | .inl (some a), .inr k => a = h ∧ k.val = 0
  | .inr k, .inl (some a) => a = h ∧ k.val = 0
  | .inl none, .inr _ => False
  | .inr _, .inl none => False
  | .inr k, .inr k' => k.val + 1 = k'.val ∨ k'.val + 1 = k.val

/-- The inclusion `V(H) → V(G)`. -/
def emb {m : ℕ} : β ↪ Option β ⊕ Fin m :=
  ⟨fun b => .inl (some b), fun a b hab => by simpa using hab⟩

@[simp] lemma emb_apply {m : ℕ} (u : β) : (emb : β ↪ Option β ⊕ Fin m) u = .inl (some u) := rfl

variable [Fintype β]

/-- `G = H + z + tail h - y_1 - ... - y_m`, with `m = |V(H)| - 1` by default. -/
def extGraph (m : ℕ := Fintype.card β - 1) : SimpleGraph (Option β ⊕ Fin m) where
  Adj := extAdj H h
  symm := ⟨fun x y hxy => by
    rcases x with (_ | a) | k <;> rcases y with (_ | b) | k' <;>
      simp only [extAdj] at hxy ⊢ <;> first | exact hxy | exact hxy.symm⟩
  loopless := ⟨fun x hx => by
    rcases x with (_ | a) | k <;> simp only [extAdj] at hx <;>
      first | exact H.irrefl hx | omega⟩

lemma adj_vv {m : ℕ} {a b : β} :
    (extGraph H h m).Adj (.inl (some a)) (.inl (some b)) ↔ H.Adj a b := Iff.rfl

lemma adj_vz {m : ℕ} {a : β} :
    (extGraph H h m).Adj (.inl (some a)) (.inl none) ↔ ¬ H.Adj h a := Iff.rfl

lemma adj_zv {m : ℕ} {a : β} :
    (extGraph H h m).Adj (.inl none) (.inl (some a)) ↔ ¬ H.Adj h a := Iff.rfl

lemma adj_ht {m : ℕ} (hm : 0 < m) : (extGraph H h m).Adj (.inl (some h)) (.inr ⟨0, hm⟩) :=
  ⟨rfl, rfl⟩

lemma adj_tt {m k : ℕ} (hk : k + 1 < m) :
    (extGraph H h m).Adj (.inr ⟨k, by omega⟩) (.inr ⟨k + 1, hk⟩) := Or.inl rfl

/-- No edge is added inside `V(H)`: `G[V(H)] = H`. -/
theorem extGraph_comap (m : ℕ) : (extGraph H h m).comap (emb : β ↪ Option β ⊕ Fin m) = H := by
  ext a b
  exact Iff.rfl

lemma tail_walk (m k : ℕ) (hk : k < m) :
    ∃ p : (extGraph H h m).Walk (.inl (some h)) (.inr ⟨k, hk⟩), p.length = k + 1 := by
  induction k with
  | zero => exact ⟨.cons (adj_ht H h hk) .nil, rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    exact ⟨p.concat (adj_tt H h hk), by rw [SimpleGraph.Walk.length_concat, hp]⟩

theorem extGraph_connected (hH : H.Connected) (m : ℕ) : (extGraph H h m).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl (some h), ?_⟩
  rintro ((_ | b) | ⟨k, hk⟩)
  · exact SimpleGraph.Adj.reachable ((adj_vz H h).2 H.irrefl)
  · let f : H →g extGraph H h m := ⟨fun b => .inl (some b), fun hab => (adj_vv H h).2 hab⟩
    exact (hH h b).map f
  · obtain ⟨p, -⟩ := tail_walk H h m k hk
    exact p.reachable

/-- Distances to `h`: `0` for `h`, `1` for `N_H(h) ∪ {z}`, `2` for `W = V(H) - N_H[h]`. -/
theorem extGraph_dist_h (hH : H.Connected) (m : ℕ) :
    (extGraph H h m).dist (.inl (some h)) (.inl (some h)) = 0 ∧
    (∀ u, H.Adj h u → (extGraph H h m).dist (.inl (some u)) (.inl (some h)) = 1) ∧
    (extGraph H h m).dist (.inl none) (.inl (some h)) = 1 ∧
    (∀ w, w ≠ h → ¬ H.Adj h w → (extGraph H h m).dist (.inl (some w)) (.inl (some h)) = 2) := by
  have hG := extGraph_connected H h hH m
  refine ⟨SimpleGraph.dist_self, fun u hu => SimpleGraph.dist_eq_one_iff_adj.2 ((adj_vv H h).2 hu.symm),
    SimpleGraph.dist_eq_one_iff_adj.2 ((adj_zv H h).2 H.irrefl), fun w hw hnw => ?_⟩
  have h2 : (extGraph H h m).dist (.inl (some w)) (.inl (some h)) ≤ 2 :=
    dist_le_of_walk (.cons ((adj_vz H h).2 hnw) (.cons ((adj_zv H h).2 H.irrefl) .nil)) rfl
  have hne : (Sum.inl (some w) : Option β ⊕ Fin m) ≠ .inl (some h) := by simpa using hw
  have hna : ¬ (extGraph H h m).Adj (.inl (some w)) (.inl (some h)) :=
    fun e => hnw ((adj_vv H h).1 e).symm
  have h1 := hG.one_lt_dist_of_ne_of_not_adj hne hna
  omega

/-- The tail is a pendant path at `h`: `d(v, y_{j+1}) = d(v, h) + j + 1`. -/
theorem extGraph_dist_tail (hH : H.Connected) (m : ℕ) (u : β) (j : ℕ) (hj : j < m) :
    (extGraph H h m).dist (.inl (some u)) (.inr ⟨j, hj⟩) =
      (extGraph H h m).dist (.inl (some u)) (.inl (some h)) + j + 1 := by
  have hG := extGraph_connected H h hH m
  apply le_antisymm
  · obtain ⟨p, hp⟩ := tail_walk H h m j hj
    have h1 := hG.dist_triangle (u := .inl (some u)) (v := .inl (some h)) (w := .inr ⟨j, hj⟩)
    have h2 := dist_le_of_walk p hp
    omega
  · obtain ⟨F, hFl, hFr⟩ : ∃ F : Option β ⊕ Fin m → ℕ,
        (∀ y, F (.inl y) = (extGraph H h m).dist (.inl (some u)) (.inl y)) ∧
        ∀ k (hk : k < m), F (.inr ⟨k, hk⟩) =
          (extGraph H h m).dist (.inl (some u)) (.inl (some h)) + k + 1 :=
      ⟨Sum.elim (fun y => (extGraph H h m).dist (.inl (some u)) (.inl y))
        (fun k => (extGraph H h m).dist (.inl (some u)) (.inl (some h)) + k.val + 1),
        fun _ => rfl, fun _ _ => rfl⟩
    have hF : ∀ x y, (extGraph H h m).Adj x y → F y ≤ F x + 1 := by
      rintro (x | ⟨k, hk⟩) (y | ⟨k', hk'⟩) hxy
      · rw [hFl, hFl]
        exact dist_le_dist_add_one hG hxy
      · rcases x with _ | a
        · exact (show False from hxy).elim
        · obtain ⟨ha, hk0⟩ := hxy
          have hk0' : k' = 0 := hk0
          rw [hFl, hFr, ha]
          omega
      · rcases y with _ | b
        · exact (show False from hxy).elim
        · obtain ⟨hb, hk0⟩ := hxy
          have hk0' : k = 0 := hk0
          rw [hFl, hFr, hb]
          omega
      · have e : k + 1 = k' ∨ k' + 1 = k := hxy
        rw [hFr, hFr]
        omega
    have key := le_add_dist hG F hF (.inl (some u)) (.inr ⟨j, hj⟩)
    rw [hFl, hFr, SimpleGraph.dist_self] at key
    omega

/-- `d_G(v2, w) = 3` for `v2 ∈ N_H(h)` and `w ∈ W` with `d_H(v2, w) ≥ 3`. -/
theorem extGraph_dist_v2_W (hH : H.Connected) (m : ℕ) {v2 w : β} (hv2 : H.Adj h v2)
    (hw : ¬ H.Adj h w) (h3 : 3 ≤ H.dist v2 w) :
    (extGraph H h m).dist (.inl (some v2)) (.inl (some w)) = 3 := by
  have hG := extGraph_connected H h hH m
  apply le_antisymm
  · exact dist_le_of_walk (.cons ((adj_vv H h).2 hv2.symm) (.cons ((adj_vz H h).2 H.irrefl)
      (.cons ((adj_zv H h).2 hw) .nil))) rfl
  · obtain ⟨F, hFv, hFz, hFt⟩ : ∃ F : Option β ⊕ Fin m → ℕ,
        (∀ c, F (.inl (some c)) = min (H.dist v2 c) 3) ∧ F (.inl none) = 2 ∧
          ∀ k, F (.inr k) = 1 :=
      ⟨Sum.elim (fun o => Option.elim o 2 fun c => min (H.dist v2 c) 3) fun _ => 1,
        fun _ => rfl, rfl, fun _ => rfl⟩
    have hv2h : H.dist v2 h = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hv2.symm
    have hF : ∀ x y, (extGraph H h m).Adj x y → F y ≤ F x + 1 := by
      rintro ((_ | a) | k) ((_ | b) | k') hxy
      · exact (show False from hxy).elim
      · rw [hFv, hFz]
        omega
      · exact (show False from hxy).elim
      · have hxy' : ¬ H.Adj h a := hxy
        have hav : a ≠ v2 := fun e => hxy' (by rw [e]; exact hv2)
        have := hH.pos_dist_of_ne hav.symm
        rw [hFv, hFz]
        omega
      · have := dist_le_dist_add_one hH (u := v2) ((adj_vv H h).1 hxy)
        rw [hFv, hFv]
        omega
      · rw [hFt]
        omega
      · exact (show False from hxy).elim
      · obtain ⟨hb, -⟩ := hxy
        rw [hFv, hFt, hb, hv2h]
        omega
      · rw [hFt, hFt]
        omega
    have key := le_add_dist hG F hF (.inl (some v2)) (.inl (some w))
    rw [hFv, hFv, SimpleGraph.dist_self] at key
    omega

/-- `d_G(v0, w) = 2` for `v0, w ∈ W` with `w ∉ N_H[v0]` (path `v0 - z - w`). -/
theorem extGraph_dist_v0_W (hH : H.Connected) (m : ℕ) {v0 w : β} (hv0 : ¬ H.Adj h v0)
    (hw : ¬ H.Adj h w) (hne : w ≠ v0) (hnadj : ¬ H.Adj v0 w) :
    (extGraph H h m).dist (.inl (some v0)) (.inl (some w)) = 2 := by
  have hG := extGraph_connected H h hH m
  have hne' : (Sum.inl (some v0) : Option β ⊕ Fin m) ≠ .inl (some w) := by simpa using hne.symm
  have hna : ¬ (extGraph H h m).Adj (.inl (some v0)) (.inl (some w)) :=
    fun e => hnadj ((adj_vv H h).1 e)
  have h1 := hG.one_lt_dist_of_ne_of_not_adj hne' hna
  have h2 : (extGraph H h m).dist (.inl (some v0)) (.inl (some w)) ≤ 2 :=
    dist_le_of_walk (.cons ((adj_vz H h).2 hv0) (.cons ((adj_zv H h).2 hw) .nil)) rfl
  omega

end Construction

/-! ## Main results -/

/-- General sufficient condition: `h ~ v2`, `v0 ∉ N_H[h]`, and every `x ∈ N_H[v0] - N_H(h)` has
`d_H(v2, x) ≥ 3`. This covers every graph of diameter at least 4 and some of diameter 3. -/
theorem irrDomGraph_of_triple {β : Type} [Fintype β] [DecidableEq β] (H : SimpleGraph β)
    (hH : H.Connected)
    (htrip : ∃ h v2 v0 : β, H.Adj h v2 ∧ v0 ≠ h ∧ ¬ H.Adj h v0 ∧
      ∀ x, (x = v0 ∨ H.Adj v0 x) → ¬ H.Adj h x → 3 ≤ H.dist v2 x) :
    IsIrrDomGraph H := by
  obtain ⟨h, v2, v0, hv2, hv0h, hv0, hx3⟩ := htrip
  have hG := extGraph_connected H h hH (Fintype.card β - 1)
  have hv2h : v2 ≠ h := hv2.ne.symm
  have hv2v0 : v2 ≠ v0 := fun e => hv0 (by rw [← e]; exact hv2)
  -- `D u = d_G(u, h)`
  obtain ⟨D, hD⟩ : ∃ D : β → ℕ,
      ∀ u, (extGraph H h).dist (.inl (some u)) (.inl (some h)) = D u := ⟨_, fun _ => rfl⟩
  have hdh := extGraph_dist_h H h hH (Fintype.card β - 1)
  have hDh : D h = 0 := by rw [← hD]; exact hdh.1
  have hDadj : ∀ u, H.Adj h u → D u = 1 := fun u hu => by rw [← hD]; exact hdh.2.1 u hu
  have hDW : ∀ w, w ≠ h → ¬ H.Adj h w → D w = 2 := fun w hw hnw => by
    rw [← hD]; exact hdh.2.2.2 w hw hnw
  have hD1 : ∀ u, u ≠ h → 1 ≤ D u := fun u hu => by
    rw [← hD]; exact hG.pos_dist_of_ne (by simpa using hu)
  have hD2 : ∀ u, D u ≤ 2 := by
    intro u
    by_cases hu : u = h
    · rw [hu, hDh]; omega
    · by_cases hadj : H.Adj h u
      · have := hDadj u hadj; omega
      · have := hDW u hu hadj; omega
  have hDv2 : D v2 = 1 := hDadj v2 hv2
  have hDv0 : D v0 = 2 := hDW v0 hv0h hv0
  have hdt : ∀ u (j : ℕ) (hj : j < Fintype.card β - 1),
      (extGraph H h).dist (.inl (some u)) (.inr ⟨j, hj⟩) = D u + j + 1 := fun u j hj => by
    rw [← hD]; exact extGraph_dist_tail H h hH _ u j hj
  -- block order `v0 < h < v2 < N_H(h) - {v2} < W - {v0}`
  obtain ⟨p, hp0, hph, hpv2, hpo⟩ : ∃ p : β → ℕ, p v0 = 0 ∧ p h = 1 ∧ p v2 = 2 ∧
      ∀ x, x ≠ v0 → x ≠ h → x ≠ v2 → p x = D x + 2 :=
    ⟨fun x => if x = v0 then 0 else if x = h then 1 else if x = v2 then 2 else D x + 2,
      by simp, by simp [hv0h.symm], by simp [hv2v0, hv2h], fun x h1 h2 h3 => by simp [h1, h2, h3]⟩
  have hpc : ∀ x, x ≠ v0 → (p x = 1 ∧ D x = 0) ∨ (p x = 2 ∧ D x = 1) ∨
      (p x = D x + 2 ∧ 1 ≤ D x ∧ D x ≤ 2) := by
    intro x hx
    by_cases hxh : x = h
    · left; rw [hxh]; exact ⟨hph, hDh⟩
    · by_cases hxv : x = v2
      · right; left; rw [hxv]; exact ⟨hpv2, hDv2⟩
      · right; right; exact ⟨hpo x hx hxh hxv, hD1 x hxh, hD2 x⟩
  obtain ⟨key, hkey_inj, hkey_lt⟩ : ∃ key : β → ℕ, Function.Injective key ∧
      ∀ x y, p x < p y → key x < key y :=
    ⟨fun x => p x * Fintype.card β + (Fintype.equivFin β x).val, key_inj,
      fun _ _ hxy => key_lt hxy⟩
  have hrlt : ∀ x y, p x < p y → rank key x < rank key y :=
    fun x y hxy => rank_lt_rank (hkey_lt x y hxy)
  have hpv0 : ∀ x, x ≠ v0 → p v0 < p x := by
    intro x hx
    rcases hpc x hx with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have hph_lt : ∀ x, x ≠ v0 → x ≠ h → p h < p x := by
    intro x hx hxh
    have := hD1 x hxh
    rcases hpc x hx with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have hpv2_lt : ∀ x, x ≠ v0 → x ≠ h → x ≠ v2 → p v2 < p x := by
    intro x hx hxh hxv
    have := hD1 x hxh
    have := hpo x hx hxh hxv
    omega
  -- index values `i(v0) = 0`, `i(h) = 1`, `i(v2) = 2`
  have h01 := hrlt _ _ (hpv0 h hv0h.symm)
  have h12 := hrlt _ _ (hph_lt v2 hv2v0 hv2h)
  have hc2 := rank_lt_card key v2
  have hr0 : rank key v0 = 0 := by
    obtain ⟨x, hx⟩ := rank_surjective hkey_inj (j := 0) (by omega)
    by_cases hxv : x = v0
    · rw [← hxv]; exact hx
    · have := hrlt _ _ (hpv0 x hxv); omega
  have hrh : rank key h = 1 := by
    obtain ⟨x, hx⟩ := rank_surjective hkey_inj (j := 1) (by omega)
    by_cases hxh : x = h
    · rw [← hxh]; exact hx
    · have hxv : x ≠ v0 := fun e => by rw [e] at hx; omega
      have := hrlt _ _ (hph_lt x hxv hxh); omega
  have hrv2 : rank key v2 = 2 := by
    obtain ⟨x, hx⟩ := rank_surjective hkey_inj (j := 2) (by omega)
    by_cases hxv2 : x = v2
    · rw [← hxv2]; exact hx
    · have hxv : x ≠ v0 := fun e => by rw [e] at hx; omega
      have hxh : x ≠ h := fun e => by rw [e] at hx; omega
      have := hrlt _ _ (hpv2_lt x hxv hxh hxv2); omega
  have hrpos : ∀ x, x ≠ v0 → 1 ≤ rank key x := fun x hx => by
    have := hrlt _ _ (hpv0 x hx); omega
  have hr2 : ∀ x, x ≠ v0 → x ≠ h → 2 ≤ rank key x := fun x hx hxh => by
    have := hrlt _ _ (hph_lt x hx hxh); omega
  -- along the index order (away from `v0`), `d(·, h)` is nondecreasing
  have hmonoD : ∀ x y, x ≠ v0 → y ≠ v0 → rank key x < rank key y → D x ≤ D y := by
    intro x y hx hy hxy
    have hpxy : p x ≤ p y := by
      by_contra hc
      have := hrlt y x (by omega)
      omega
    rcases hpc x hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
      rcases hpc y hy with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ <;> omega
  -- labels `ℓ(u) = i(u) + d(u, h)`
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : β → ℕ, ∀ u, ℓ u = rank key u + D u := ⟨_, fun _ => rfl⟩
  refine ⟨Option β ⊕ Fin (Fintype.card β - 1), inferInstance, extGraph H h, emb, ℓ, hG,
    extGraph_comap H h _, ⟨fun u => ?_, fun x y hxy => ?_, fun v => ?_, fun u => ?_⟩⟩
  · -- positivity
    rw [hℓ]
    by_cases hu : u = h
    · rw [hu, hrh]; omega
    · have := hD1 u hu; omega
  · -- injectivity
    rw [hℓ, hℓ] at hxy
    have key3 : ∀ y, y ≠ v0 → rank key y + D y ≠ 2 := by
      intro y hy
      by_cases hyh : y = h
      · rw [hyh, hrh, hDh]; omega
      · have := hr2 y hy hyh; have := hD1 y hyh; omega
    have hmono : ∀ x y, x ≠ v0 → y ≠ v0 → rank key x < rank key y →
        rank key x + D x < rank key y + D y :=
      fun x y hx hy hxy => by have := hmonoD x y hx hy hxy; omega
    by_cases hx : x = v0 <;> by_cases hy : y = v0
    · rw [hx, hy]
    · exfalso; rw [hx, hr0, hDv0] at hxy; exact key3 y hy (by omega)
    · exfalso; rw [hy, hr0, hDv0] at hxy; exact key3 x hx (by omega)
    · rcases lt_trichotomy (rank key x) (rank key y) with hl | he | hg
      · exact absurd hxy (hmono x y hx hy hl).ne
      · exact rank_injective hkey_inj he
      · exact absurd hxy (hmono y x hy hx hg).ne'
  · -- domination
    simp only [emb_apply, hℓ]
    rcases v with (_ | b) | ⟨k, hk⟩
    · refine ⟨h, ?_⟩
      have : (extGraph H h).dist (.inl (some h)) (.inl none) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.2 ((adj_vz H h).2 H.irrefl)
      omega
    · by_cases hbh : b = h
      · refine ⟨v0, ?_⟩
        rw [hbh]
        have := hD v0
        omega
      · by_cases hbN : H.Adj h b
        · refine ⟨h, ?_⟩
          have : (extGraph H h).dist (.inl (some h)) (.inl (some b)) = 1 :=
            SimpleGraph.dist_eq_one_iff_adj.2 ((adj_vv H h).2 hbN)
          omega
        · by_cases h3 : 3 ≤ H.dist v2 b
          · refine ⟨v2, ?_⟩
            have := extGraph_dist_v2_W H h hH (Fintype.card β - 1) hv2 hbN h3
            omega
          · refine ⟨v0, ?_⟩
            have hb0 : b ≠ v0 := fun e => h3 (hx3 b (Or.inl e) hbN)
            have hbadj : ¬ H.Adj v0 b := fun e => h3 (hx3 b (Or.inr e) hbN)
            have := extGraph_dist_v0_W H h hH (Fintype.card β - 1) hv0 hbN hb0 hbadj
            omega
    · obtain ⟨u, hu⟩ := rank_surjective hkey_inj (j := k + 1) (by omega)
      refine ⟨u, ?_⟩
      have := hdt u k hk
      omega
  · -- privacy
    simp only [emb_apply, hℓ]
    by_cases hu : u = v0
    · refine ⟨.inl (some h), ?_, fun u' hu' => ?_⟩
      · rw [hu]
        have := hD v0
        omega
      · have := hD u'
        have hr : rank key u' = rank key v0 := by omega
        rw [hu]
        exact rank_injective hkey_inj hr
    · have h1 := hrpos u hu
      have h2 := rank_lt_card key u
      have hk : rank key u - 1 < Fintype.card β - 1 := by omega
      refine ⟨.inr ⟨rank key u - 1, hk⟩, ?_, fun u' hu' => ?_⟩
      · have := hdt u _ hk
        omega
      · have := hdt u' _ hk
        exact rank_injective hkey_inj (by omega)

/-- Contrib. Math. 6 (2022) Problem 5.2, distance form: a connected graph with two vertices at
distance at least 4 is an irregular domination graph. -/
theorem mays_zhang_problem_5_2 {β : Type} [Fintype β] [DecidableEq β] (H : SimpleGraph β)
    (hH : H.Connected) (huv : ∃ u v, 4 ≤ H.dist u v) : IsIrrDomGraph H := by
  obtain ⟨a, b, hd⟩ := huv
  have hab : a ≠ b := by
    rintro rfl
    simp at hd
  obtain ⟨c, hac⟩ : ∃ c, H.Adj a c := by
    obtain ⟨p⟩ := hH a b
    cases p with
    | nil => exact absurd rfl hab
    | cons hadj _ => exact ⟨_, hadj⟩
  have hac1 : H.dist a c = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hac
  refine irrDomGraph_of_triple H hH ⟨c, a, b, hac.symm, ?_, ?_, ?_⟩
  · intro e
    rw [e] at hd
    omega
  · intro hcb
    have := hH.dist_triangle (u := a) (v := c) (w := b)
    rw [hac1, SimpleGraph.dist_eq_one_iff_adj.2 hcb] at this
    omega
  · intro x hx _
    have h1 : H.dist x b ≤ 1 := by
      rcases hx with e | hbx
      · rw [e, SimpleGraph.dist_self]; omega
      · exact (SimpleGraph.dist_eq_one_iff_adj.2 hbx.symm).le
    have := hH.dist_triangle (u := a) (v := x) (w := b)
    omega

/-- **Mays–Zhang Conjecture 4.1** (DML 11 (2023)): every connected graph of diameter at least 4
is an irregular domination graph. -/
theorem mays_zhang_conjecture_4_1 {β : Type} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) (hH : H.Connected) (hd : 4 ≤ diam H) :
    IsIrrDomGraph H := by
  have := hH.nonempty
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (β × β))
    Finset.univ_nonempty (fun q : β × β => H.dist q.1 q.2)
  rw [diam, hq] at hd
  exact mays_zhang_problem_5_2 H hH ⟨q.1, q.2, hd⟩

/-! ## The prism `C5 □ K2`

Vertex `5 * l + i` is `(i, l)` with `i ∈ Z/5` and layer `l ∈ {0, 1}`. The triple condition holds
with `h = 0`, `v2 = 1`, `v0 = 9`, so this diameter-3 prism is an irregular domination graph. -/

/-- Adjacency of `C5 □ K2` on `Fin 10`. -/
def prismAdj (a b : Fin 10) : Bool :=
  (a.val / 5 == b.val / 5 && ((a.val % 5 + 1) % 5 == b.val % 5 || (b.val % 5 + 1) % 5 == a.val % 5))
    || (a.val % 5 == b.val % 5 && a.val / 5 != b.val / 5)

/-- The prism `C5 □ K2`. -/
def prismC5K2 : SimpleGraph (Fin 10) where
  Adj a b := prismAdj a b = true
  symm := ⟨fun a b (hab : prismAdj a b = true) =>
    (by decide : ∀ a b : Fin 10, prismAdj a b = true → prismAdj b a = true) a b hab⟩
  loopless := ⟨fun a (haa : prismAdj a a = true) =>
    (by decide : ∀ a : Fin 10, ¬ prismAdj a a = true) a haa⟩

instance : DecidableRel prismC5K2.Adj := fun a b => inferInstanceAs (Decidable (prismAdj a b = true))

theorem prismC5K2_connected : prismC5K2.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  have r : ∀ {a b : Fin 10}, prismC5K2.Adj a b → prismC5K2.Reachable a b := fun h => h.reachable
  have r1 : prismC5K2.Reachable 0 1 := r (by decide)
  have r2 : prismC5K2.Reachable 0 2 := r1.trans (r (by decide))
  have r3 : prismC5K2.Reachable 0 3 := r2.trans (r (by decide))
  have r4 : prismC5K2.Reachable 0 4 := r (by decide)
  fin_cases w
  · exact SimpleGraph.Reachable.refl _
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r (by decide)
  · exact r1.trans (r (by decide))
  · exact r2.trans (r (by decide))
  · exact r3.trans (r (by decide))
  · exact r4.trans (r (by decide))

/-- Distances from vertex `1` in `C5 □ K2`. -/
def prismDistFrom1 (x : Fin 10) : ℕ := [1, 0, 1, 2, 2, 2, 1, 2, 3, 3].getD x.val 0

/-- `C5 □ K2` is an irregular domination graph. -/
theorem prismC5K2_isIrrDomGraph : IsIrrDomGraph prismC5K2 := by
  have hF : ∀ x y, prismC5K2.Adj x y → prismDistFrom1 y ≤ prismDistFrom1 x + 1 := by decide
  have hx : ∀ x, (x = 9 ∨ prismC5K2.Adj 9 x) → ¬ prismC5K2.Adj 0 x → 3 ≤ prismDistFrom1 x := by
    decide
  refine irrDomGraph_of_triple prismC5K2 prismC5K2_connected
    ⟨0, 1, 9, by decide, by decide, by decide, fun x h1 h2 => ?_⟩
  have := le_add_dist prismC5K2_connected prismDistFrom1 hF 1 x
  have h3 := hx x h1 h2
  have h0 : prismDistFrom1 1 = 0 := rfl
  omega

end MaysZhangIrregularDomination
