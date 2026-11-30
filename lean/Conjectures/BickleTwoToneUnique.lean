import Mathlib

/-!
# Bickle's 2-tone uniqueness conjecture is false

A. Bickle, *2-tone coloring of planar graphs*, Bull. Inst. Combin. Appl. 103 (2025), 114–129,
Conjecture 3.5: if `G` is a maximal planar graph with `τ₂(G) = 7`, then the 2-tone 7-coloring of
`G` is unique.

Definitions.
* `IsToneColoring G t k f` (Fonger et al.): `f` assigns each vertex a `t`-subset of `Fin k`, and
  distinct vertices `u, v` in the same component satisfy `|f u ∩ f v| < d(u, v)`.
  `tau G t` is the least such `k`.
* `ColorEquivalent f g`: `g = π ∘ f` for a permutation `π` of the colours.
  `AutColorEquivalent G f g`: `g = π ∘ f ∘ φ` for a colour permutation `π` and an automorphism
  `φ` of `G` (the convention of Bickle's 2-tone cactus paper).
* `IsSphereTriangulation G rot`: `G` is connected, `rot v` lists the neighbours of `v` once each
  in cyclic order, every face orbit of the rotation system has three darts, and
  `V - E + F = 2`. Mathlib has no planar embedding theory, so maximal planarity is stated in this
  combinatorial-map form (`IsMaximalPlanar`). For simple graphs on at least three vertices it is
  equivalent to maximal planarity: a maximal planar graph has a triangular plane embedding, and
  a genus-0 triangular rotation system is a plane triangulation, which is edge-maximal.

Results.
* `not_isToneColoring_of_fan`: a vertex `v` with a path `w₀ w₁ w₂` in its neighbourhood forces
  `τ₂ ≥ 7`.
* `G45_is_triangulation`, `G45_tau2_eq_seven`, `G45_not_equiv`: a 45-vertex sphere triangulation
  with `τ₂ = 7` and two 2-tone 7-colorings that are not equivalent under any pair
  `(φ, π) ∈ Aut(G₄₅) × S₇`. The ordered count of vertex pairs at distance 4 with equal colour
  pairs is invariant under `(φ, π)` and equals `58` and `62` (`2 · 29`, `2 · 31`).
* `G30_is_triangulation`, `G30_tau2_eq_seven`, `G30_two_colorings_not_color_equiv`: the truncated
  cube with each octagon coned, with two 2-tone 7-colorings not related by a colour permutation.
* `bickle_conjecture_3_5_false`: the conjecture fails under both conventions.
* `petersen_merge`: the Petersen-graph lemma used in the gluing product rule. The product rule
  itself is proved on paper only.
-/

namespace BickleTwoToneUnique

open Finset SimpleGraph

variable {V : Type*}

/-! ## t-tone colorings -/

/-- A proper `t`-tone `k`-coloring: `t`-subsets of `Fin k`, with `|f u ∩ f v| < d(u, v)` for
distinct vertices in the same component. -/
def IsToneColoring (G : SimpleGraph V) (t k : ℕ) (f : V → Finset (Fin k)) : Prop :=
  (∀ v, (f v).card = t) ∧ ∀ u v, u ≠ v → G.Reachable u v → (f u ∩ f v).card < G.dist u v

/-- The `t`-tone chromatic number `τ_t(G)`. -/
noncomputable def tau (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {k | ∃ f : V → Finset (Fin k), IsToneColoring G t k f}

/-- Relabel the colours by `π`. -/
def mapColors {k : ℕ} (π : Equiv.Perm (Fin k)) (f : V → Finset (Fin k)) : V → Finset (Fin k) :=
  fun v => (f v).map π.toEmbedding

def ColorEquivalent {k : ℕ} (f g : V → Finset (Fin k)) : Prop :=
  ∃ π : Equiv.Perm (Fin k), g = mapColors π f

def AutColorEquivalent (G : SimpleGraph V) {k : ℕ} (f g : V → Finset (Fin k)) : Prop :=
  ∃ (φ : G ≃g G) (π : Equiv.Perm (Fin k)), g = mapColors π (f ∘ φ)

/-- All 2-tone 7-colorings are equivalent under colour permutations. -/
def TwoToneUnique (G : SimpleGraph V) : Prop :=
  ∀ f g : V → Finset (Fin 7), IsToneColoring G 2 7 f → IsToneColoring G 2 7 g →
    ColorEquivalent f g

/-- All 2-tone 7-colorings are equivalent under automorphisms and colour permutations. -/
def TwoToneUniqueUpToAut (G : SimpleGraph V) : Prop :=
  ∀ f g : V → Finset (Fin 7), IsToneColoring G 2 7 f → IsToneColoring G 2 7 g →
    AutColorEquivalent G f g

section Coloring

variable {G : SimpleGraph V} {k : ℕ} {f : V → Finset (Fin k)}

theorem inter_eq_empty_of_adj (hf : IsToneColoring G 2 k f) {u v : V} (h : G.Adj u v) :
    f u ∩ f v = ∅ := by
  have := hf.2 u v h.ne h.reachable
  rw [dist_eq_one_iff_adj.mpr h] at this
  exact card_eq_zero.mp (by omega)

/-- If `v` is adjacent to a path `w₀ w₁ w₂`, then `f w₀` and `f w₂` both equal the complement of
`f v ∪ f w₁`, which has at most `k - 4 ≤ 2` colours. They are at distance at most 2. -/
theorem not_isToneColoring_of_fan {v w₀ w₁ w₂ : V} (h₀ : G.Adj v w₀) (h₁ : G.Adj v w₁)
    (h₂ : G.Adj v w₂) (h₀₁ : G.Adj w₀ w₁) (h₁₂ : G.Adj w₁ w₂) (hne : w₀ ≠ w₂) (hk : k ≤ 6) :
    ¬ IsToneColoring G 2 k f := by
  intro hf
  set T := univ \ (f v ∪ f w₁) with hTdef
  have hT : T.card ≤ 2 := by
    have hd : Disjoint (f v) (f w₁) :=
      disjoint_iff_inter_eq_empty.mpr (inter_eq_empty_of_adj hf h₁)
    rw [hTdef, card_univ_sdiff, card_union_of_disjoint hd, hf.1, hf.1, Fintype.card_fin]
    omega
  have key : ∀ w, G.Adj v w → G.Adj w₁ w → f w = T := by
    intro w hv h1
    refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [hf.1]; exact hT)
    have e1 := disjoint_iff_inter_eq_empty.mpr (inter_eq_empty_of_adj hf hv)
    have e2 := disjoint_iff_inter_eq_empty.mpr (inter_eq_empty_of_adj hf h1)
    simp only [hTdef, mem_sdiff, mem_univ, mem_union, true_and, not_or]
    exact ⟨fun h => disjoint_left.mp e1 h hx, fun h => disjoint_left.mp e2 h hx⟩
  have e0 := key w₀ h₀ h₀₁.symm
  have e2 := key w₂ h₂ h₁₂
  have hd := dist_le (Walk.cons h₀.symm (Walk.cons h₂ Walk.nil))
  simp only [Walk.length_cons, Walk.length_nil] at hd
  have hlt := hf.2 w₀ w₂ hne (h₀.symm.reachable.trans h₂.reachable)
  rw [e0, e2, inter_self] at hlt
  have hc : T.card = 2 := by rw [← e0, hf.1]
  omega

/-- A graph with such a fan and a 2-tone 7-coloring has `τ₂ = 7`. -/
theorem tau_two_eq_seven_of_fan {v w₀ w₁ w₂ : V} (h₀ : G.Adj v w₀) (h₁ : G.Adj v w₁)
    (h₂ : G.Adj v w₂) (h₀₁ : G.Adj w₀ w₁) (h₁₂ : G.Adj w₁ w₂) (hne : w₀ ≠ w₂)
    (c : V → Finset (Fin 7)) (hc : IsToneColoring G 2 7 c) : tau G 2 = 7 := by
  have h7 : 7 ∈ {k | ∃ f : V → Finset (Fin k), IsToneColoring G 2 k f} := ⟨c, hc⟩
  unfold tau
  apply le_antisymm (Nat.sInf_le h7)
  apply le_csInf ⟨7, h7⟩
  rintro m ⟨g, hg⟩
  by_contra hlt
  exact not_isToneColoring_of_fan h₀ h₁ h₂ h₀₁ h₁₂ hne (by omega) hg

/-- For pairs, the tone condition only concerns adjacent vertices and vertices with a common
neighbour. -/
theorem isToneColoring_two_of_local (hcard : ∀ v, (f v).card = 2)
    (hadj : ∀ u v, G.Adj u v → Disjoint (f u) (f v))
    (hd2 : ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w → f u ≠ f w) : IsToneColoring G 2 k f := by
  refine ⟨hcard, fun u w hne hr => ?_⟩
  have hle : (f u ∩ f w).card ≤ 2 := (card_le_card inter_subset_left).trans (hcard u).le
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hne
  | cons h1 p =>
    cases p with
    | nil =>
      have hd : G.dist u w = 1 := by simp only [Walk.length_cons, Walk.length_nil] at hp; omega
      rw [hd, disjoint_iff_inter_eq_empty.mp (hadj _ _ h1), card_empty]
      exact Nat.one_pos
    | cons h2 p =>
      cases p with
      | nil =>
        have hd : G.dist u w = 2 := by simp only [Walk.length_cons, Walk.length_nil] at hp; omega
        rw [hd]
        refine lt_of_le_of_ne hle fun h22 => hd2 _ _ _ h1 h2 hne ?_
        have a := eq_of_subset_of_card_le inter_subset_left (by rw [hcard, h22])
        have b := eq_of_subset_of_card_le inter_subset_right (by rw [hcard, h22])
        exact a.symm.trans b
      | cons h3 p =>
        have hd : 3 ≤ G.dist u w := by simp only [Walk.length_cons] at hp; omega
        omega

end Coloring

/-! ## Invariance of the distance-4 count -/

section Invariant

variable {G : SimpleGraph V}

theorem dist_map_iso (hc : G.Connected) (φ : G ≃g G) (u v : V) :
    G.dist (φ u) (φ v) = G.dist u v := by
  have key : ∀ (ψ : G ≃g G) a b, G.dist (ψ a) (ψ b) ≤ G.dist a b := by
    intro ψ a b
    obtain ⟨p, hp⟩ := (hc.preconnected a b).exists_walk_length_eq_dist
    exact (dist_le (p.map ψ.toHom)).trans_eq (by rw [Walk.length_map, hp])
  apply le_antisymm (key φ u v)
  simpa using key φ.symm (φ u) (φ v)

variable [Fintype V] {k : ℕ}

/-- Ordered pairs of vertices at distance `r` with equal colour sets. -/
noncomputable def distPairCount (G : SimpleGraph V) (r : ℕ) (f : V → Finset (Fin k)) : ℕ :=
  (univ.filter fun p : V × V => G.dist p.1 p.2 = r ∧ f p.1 = f p.2).card

theorem distPairCount_iso (hc : G.Connected) (φ : G ≃g G) (π : Equiv.Perm (Fin k))
    (f : V → Finset (Fin k)) (r : ℕ) :
    distPairCount G r (mapColors π (f ∘ φ)) = distPairCount G r f := by
  unfold distPairCount mapColors
  refine card_equiv (φ.toEquiv.prodCongr φ.toEquiv) fun p => ?_
  simp [dist_map_iso hc]

theorem not_autColorEquivalent_of_count (hc : G.Connected) {f g : V → Finset (Fin k)} {r : ℕ}
    (h : distPairCount G r f ≠ distPairCount G r g) : ¬ AutColorEquivalent G f g := by
  rintro ⟨φ, π, rfl⟩
  exact h (distPairCount_iso hc φ π f r).symm

end Invariant

/-! ## Combinatorial sphere triangulations -/

section Triangulation

/-- The neighbour after `x` in the cyclic list `l`. -/
def cyclicNext {α : Type*} [DecidableEq α] (l : List α) (x : α) : α :=
  l.getD ((l.idxOf x + 1) % l.length) x

/-- The face permutation of a rotation system: traverse the dart `(u, v)`, then turn to the
neighbour of `v` following `u`. -/
def faceStep {α : Type*} [DecidableEq α] (rot : α → List α) (d : α × α) : α × α :=
  (d.2, cyclicNext (rot d.2) d.1)

/-- `rot v` lists the neighbours of `v`, each once. -/
def IsRotation (G : SimpleGraph V) (rot : V → List V) : Prop :=
  ∀ v, (rot v).Nodup ∧ ∀ w, w ∈ rot v ↔ G.Adj v w

variable {n : ℕ}

/-- Number of faces of a triangular rotation system: every face orbit `{d, F d, F² d}` has
three distinct darts (`(F d).1 = d.2 ≠ d.1`), and exactly one of them has the least code
`n * d.1.val + d.2.val`. -/
def triFaceCount (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (rot : Fin n → List (Fin n)) :
    ℕ :=
  let key : Fin n × Fin n → ℕ := fun d => n * d.1.val + d.2.val
  (univ.filter fun d : Fin n × Fin n => G.Adj d.1 d.2 ∧
    key d < key (faceStep rot d) ∧ key d < key (faceStep rot (faceStep rot d))).card

/-- A connected graph with a rotation system all of whose faces are triangles and whose Euler
characteristic is 2. -/
structure IsSphereTriangulation (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → List (Fin n)) : Prop where
  connected : G.Connected
  rotation : IsRotation G rot
  triangular : ∀ u v, G.Adj u v → faceStep rot (faceStep rot (faceStep rot (u, v))) = (u, v)
  euler : (n : ℤ) - G.edgeFinset.card + triFaceCount G rot = 2

/-- Maximal planar graphs, in the combinatorial form of `IsSphereTriangulation`. -/
def IsMaximalPlanar (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∃ rot, IsSphereTriangulation G rot

/-- The graph with neighbour lists `rot`. -/
def ofRot (rot : Fin n → List (Fin n)) : SimpleGraph (Fin n) :=
  fromRel fun u v => v ∈ rot u

instance (rot : Fin n → List (Fin n)) : DecidableRel (ofRot rot).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (v ∈ rot u ∨ u ∈ rot v)))

theorem connected_of_levels {G : SimpleGraph V} (r : V) (L : V → ℕ)
    (h : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ L w < L v) : G.Connected := by
  have key : ∀ m v, L v = m → G.Reachable v r := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr; exact Reachable.refl _
      · obtain ⟨w, hadj, hw⟩ := h v hvr
        exact hadj.reachable.trans (ih _ (hv ▸ hw) w rfl)
  exact (connected_iff_exists_forall_reachable G).mpr ⟨r, fun v => (key _ v rfl).symm⟩

/-- A table `D` with `D v v = 0`, a neighbour one step closer to `v` from every `u ≠ v`, and
`D` 1-Lipschitz along edges is the distance function. -/
theorem dist_eq_of_certificate {G : SimpleGraph V} (D : V → V → ℕ) (h0 : ∀ v, D v v = 0)
    (hpred : ∀ u v, u ≠ v → ∃ w, G.Adj u w ∧ D w v + 1 = D u v)
    (hlip : ∀ u w v, G.Adj u w → D u v ≤ D w v + 1) (u v : V) :
    G.Reachable u v ∧ G.dist u v = D u v := by
  have low : ∀ a b (p : G.Walk a b), D a b ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp [h0]
    | @cons a b c h p ih =>
      have := hlip a b c h
      simp only [Walk.length_cons]
      omega
  have up : ∀ m u, D u v = m → ∃ p : G.Walk u v, p.length = m := by
    intro m
    induction m with
    | zero =>
      intro u h
      by_cases huv : u = v
      · subst huv; exact ⟨Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hpred u v huv; omega
    | succ m ih =>
      intro u h
      by_cases huv : u = v
      · subst huv; rw [h0] at h; omega
      · obtain ⟨w, hadj, hw⟩ := hpred u v huv
        obtain ⟨p, hp⟩ := ih w (by omega)
        exact ⟨Walk.cons hadj p, by simp [hp]⟩
  obtain ⟨p, hp⟩ := up _ u rfl
  have hr : G.Reachable u v := ⟨p⟩
  refine ⟨hr, le_antisymm ((dist_le p).trans hp.le) ?_⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  rw [← hq]
  exact low u v q

theorem edge_card_of_degrees {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {m : ℕ}
    (h : ∑ v, G.degree v = 2 * m) : G.edgeFinset.card = m := by
  have hs := G.sum_degrees_eq_twice_card_edges
  omega

end Triangulation

/-! ## Colorings from pair codes -/

section Codes

variable {n k : ℕ}

theorem pair_eq_pair_iff {a b c d : Fin k} (hab : a < b) (hcd : c < d) :
    ({a, b} : Finset (Fin k)) = {c, d} ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset (Fin k)) := by rw [← h]; simp
    have hb : b ∈ ({c, d} : Finset (Fin k)) := by rw [← h]; simp
    have hc : c ∈ ({a, b} : Finset (Fin k)) := by rw [h]; simp
    have hd : d ∈ ({a, b} : Finset (Fin k)) := by rw [h]; simp
    clear h
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at ha hb hc hd
    rw [Fin.lt_def] at hab hcd
    rw [Fin.ext_iff, Fin.ext_iff]
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The coloring `v ↦ {a v, b v}` from a table of pairs `(a v, b v)`. -/
def pairColoring (code : Fin n → Fin k × Fin k) (v : Fin n) : Finset (Fin k) :=
  {(code v).1, (code v).2}

theorem pairColoring_eq_iff {code : Fin n → Fin k × Fin k} (hlt : ∀ v, (code v).1 < (code v).2)
    {u w : Fin n} : pairColoring code u = pairColoring code w ↔ code u = code w := by
  rw [pairColoring, pairColoring, pair_eq_pair_iff (hlt u) (hlt w), Prod.ext_iff]

/-- Kernel-checkable conditions on a pair table over neighbour lists. -/
def CodeOK (rot : Fin n → List (Fin n)) (code : Fin n → Fin k × Fin k) : Prop :=
  (∀ v, (code v).1 < (code v).2) ∧
  (∀ u, ∀ v ∈ rot u, (code u).1 ≠ (code v).1 ∧ (code u).1 ≠ (code v).2 ∧
    (code u).2 ≠ (code v).1 ∧ (code u).2 ≠ (code v).2) ∧
  (∀ u, ∀ v ∈ rot u, ∀ w ∈ rot v, w ≠ u → code u ≠ code w)

theorem isToneColoring_of_code {G : SimpleGraph (Fin n)} {rot : Fin n → List (Fin n)}
    (hrot : IsRotation G rot) {code : Fin n → Fin k × Fin k} (h : CodeOK rot code) :
    IsToneColoring G 2 k (pairColoring code) := by
  obtain ⟨hlt, hadj, hd2⟩ := h
  have mem : ∀ u v, v ∈ rot u ↔ G.Adj u v := fun u => (hrot u).2
  refine isToneColoring_two_of_local (fun v => card_pair (hlt v).ne) ?_ ?_
  · intro u v huv
    obtain ⟨h1, h2, h3, h4⟩ := hadj u v ((mem u v).2 huv)
    simp only [pairColoring, disjoint_insert_left, disjoint_singleton_left, mem_insert,
      mem_singleton, not_or]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · intro u v w huv hvw hne heq
    exact hd2 u v ((mem u v).2 huv) w ((mem v w).2 hvw) (Ne.symm hne)
      ((pairColoring_eq_iff hlt).1 heq)

end Codes

/-! ## The Petersen merge lemma -/

/-- The ten vertices of the Petersen graph on `Fin 5`: two pairs are adjacent iff disjoint. -/
def petersenVertices : List (Finset (Fin 5)) :=
  [{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

theorem petersenVertices_complete :
    ∀ s : Finset (Fin 5), s.card = 2 ↔ s ∈ petersenVertices := by
  decide +kernel

/-- `b c x y z` is a 5-cycle of the Petersen graph through `b = {0,1}`, `c = {2,3}`. -/
def IsLinkPath (x y z : Finset (Fin 5)) : Prop :=
  Disjoint {2, 3} x ∧ Disjoint x y ∧ Disjoint y z ∧ Disjoint z {0, 1} ∧
    [({0, 1} : Finset (Fin 5)), {2, 3}, x, y, z].Nodup

instance (x y z : Finset (Fin 5)) : Decidable (IsLinkPath x y z) :=
  inferInstanceAs (Decidable (Disjoint {2, 3} x ∧ Disjoint x y ∧ Disjoint y z ∧
    Disjoint z {0, 1} ∧ [({0, 1} : Finset (Fin 5)), {2, 3}, x, y, z].Nodup))

/-- The four 5-cycles through the edge `{0,1}{2,3}`. -/
def linkPaths : List (Finset (Fin 5) × Finset (Fin 5) × Finset (Fin 5)) :=
  [({0, 4}, {1, 2}, {3, 4}), ({0, 4}, {1, 3}, {2, 4}), ({1, 4}, {0, 2}, {3, 4}),
    ({1, 4}, {0, 3}, {2, 4})]

theorem linkPaths_spec : ∀ x ∈ petersenVertices, ∀ y ∈ petersenVertices,
    ∀ z ∈ petersenVertices, IsLinkPath x y z ↔ (x, y, z) ∈ linkPaths := by
  decide +kernel

/-- Two 5-cycles `b c x y z` and `b c x' y' z'` through the edge `b = {0,1}`, `c = {2,3}` with
`x ≠ x'` and `z ≠ z'` merge into the 8-cycle `c x y z b z' y' x'`. -/
theorem petersen_merge : ∀ x ∈ petersenVertices, ∀ y ∈ petersenVertices,
    ∀ z ∈ petersenVertices, ∀ x' ∈ petersenVertices, ∀ y' ∈ petersenVertices,
    ∀ z' ∈ petersenVertices, IsLinkPath x y z → IsLinkPath x' y' z' → x ≠ x' → z ≠ z' →
      [{2, 3}, x, y, z, {0, 1}, z', y', x'].Nodup := by
  intro x hx y hy z hz x' hx' y' hy' z' hz' h h' hne hne'
  have key : ∀ t ∈ linkPaths, ∀ t' ∈ linkPaths, t.1 ≠ t'.1 → t.2.2 ≠ t'.2.2 →
      [{2, 3}, t.1, t.2.1, t.2.2, {0, 1}, t'.2.2, t'.2.1, t'.1].Nodup := by
    simp only [linkPaths, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl) t' (rfl | rfl | rfl | rfl) h1 h2 <;>
      first | decide | exact absurd rfl h1 | exact absurd rfl h2
  exact key (x, y, z) ((linkPaths_spec x hx y hy z hz).1 h) (x', y', z')
    ((linkPaths_spec x' hx' y' hy' z' hz').1 h') hne hne'

/-! ## Data -/

def G30rot : Fin 30 → List (Fin 30) := ![
  [1, 2, 3, 4, 5], [0, 5, 6, 7, 8, 9, 10, 2], [0, 1, 10, 11, 3], [0, 2, 11, 12, 4],
  [0, 3, 12, 13, 14, 15, 16, 5], [0, 4, 16, 6, 1], [1, 5, 16, 17, 7], [1, 6, 17, 18, 8],
  [1, 7, 18, 19, 9], [1, 8, 19, 20, 10], [1, 9, 20, 11, 2], [2, 10, 20, 21, 22, 23, 12, 3],
  [3, 11, 23, 13, 4], [4, 12, 23, 24, 14], [4, 13, 24, 25, 15], [4, 14, 25, 17, 16],
  [4, 15, 17, 6, 5], [6, 16, 15, 25, 26, 27, 18, 7], [7, 17, 27, 19, 8], [8, 18, 27, 28, 29, 21, 20, 9],
  [9, 19, 21, 11, 10], [11, 20, 19, 29, 22], [11, 21, 29, 24, 23], [11, 22, 24, 13, 12],
  [13, 23, 22, 29, 28, 26, 25, 14], [14, 24, 26, 17, 15], [17, 25, 24, 28, 27], [17, 26, 28, 19, 18],
  [19, 27, 26, 24, 29], [19, 28, 24, 22, 21]]

def G45rot : Fin 45 → List (Fin 45) := ![
  [1, 2, 33, 32, 31, 30, 3, 4, 5], [0, 5, 6, 7, 8, 9, 10, 2], [3, 36, 35, 34, 33, 0, 1, 10, 11], [4, 0, 30, 37, 36, 2, 11, 12],
  [5, 0, 3, 12, 13, 14, 15, 16], [1, 0, 4, 16, 6], [7, 1, 5, 16, 17], [8, 1, 6, 17, 18],
  [9, 1, 7, 18, 19], [10, 1, 8, 19, 20], [2, 1, 9, 20, 11], [12, 3, 2, 10, 20, 21, 22, 23],
  [13, 4, 3, 11, 23], [14, 4, 12, 23, 24], [15, 4, 13, 24, 25], [16, 4, 14, 25, 17],
  [6, 5, 4, 15, 17], [18, 7, 6, 16, 15, 25, 26, 27], [19, 8, 7, 17, 27], [20, 9, 8, 18, 27, 28, 29, 21],
  [11, 10, 9, 19, 21], [22, 11, 20, 19, 29], [24, 23, 11, 21, 29], [22, 24, 13, 12, 11],
  [25, 14, 13, 23, 22, 29, 28, 26], [17, 15, 14, 24, 26], [28, 27, 17, 25, 24], [26, 28, 19, 18, 17],
  [29, 19, 27, 26, 24], [21, 19, 28, 24, 22], [31, 39, 38, 37, 3, 0], [32, 40, 39, 30, 0],
  [33, 41, 40, 31, 0], [2, 34, 41, 32, 0], [35, 43, 42, 41, 33, 2], [36, 44, 43, 34, 2],
  [37, 44, 35, 2, 3], [30, 38, 44, 36, 3], [39, 43, 44, 37, 30], [40, 42, 43, 38, 30, 31],
  [41, 42, 39, 31, 32], [34, 42, 40, 32, 33], [43, 39, 40, 41, 34], [44, 38, 39, 42, 34, 35],
  [38, 43, 35, 36, 37]]

def G30codeA : Fin 30 → Fin 7 × Fin 7 := ![
  (0, 1), (2, 3), (4, 5), (2, 6), (3, 4), (5, 6), (0, 4), (1, 5), (4, 6), (0, 5), (1, 6), (0, 3),
  (1, 5), (0, 2), (1, 6), (0, 5), (1, 2), (3, 6), (0, 2), (1, 3), (2, 4), (5, 6), (1, 2), (4, 6),
  (3, 5), (2, 4), (0, 1), (4, 5), (2, 6), (0, 4)]

def G30codeB : Fin 30 → Fin 7 × Fin 7 := ![
  (0, 1), (2, 3), (4, 5), (2, 6), (3, 4), (5, 6), (0, 4), (1, 6), (0, 5), (1, 4), (0, 6), (1, 3),
  (0, 5), (1, 6), (2, 5), (0, 6), (1, 2), (3, 5), (2, 4), (3, 6), (2, 5), (0, 4), (5, 6), (2, 4),
  (0, 3), (1, 4), (2, 6), (0, 1), (4, 5), (1, 2)]

def G45code1 : Fin 45 → Fin 7 × Fin 7 := ![
  (0, 1), (2, 3), (4, 5), (2, 6), (3, 4), (5, 6), (0, 4), (1, 5), (4, 6), (0, 5), (1, 6), (0, 3),
  (1, 5), (0, 2), (1, 6), (0, 5), (1, 2), (3, 6), (0, 2), (1, 3), (2, 4), (5, 6), (1, 2), (4, 6),
  (3, 5), (2, 4), (0, 1), (4, 5), (2, 6), (0, 4), (3, 5), (4, 6), (2, 5), (3, 6), (1, 2), (0, 6),
  (1, 3), (0, 4), (1, 6), (0, 2), (1, 3), (0, 4), (5, 6), (3, 4), (2, 5)]

def G45code2 : Fin 45 → Fin 7 × Fin 7 := ![
  (0, 1), (2, 3), (4, 5), (2, 6), (3, 4), (5, 6), (0, 4), (1, 6), (0, 5), (1, 4), (0, 6), (1, 3),
  (0, 5), (1, 6), (2, 5), (0, 6), (1, 2), (3, 5), (2, 4), (3, 6), (2, 5), (0, 4), (5, 6), (2, 4),
  (0, 3), (1, 4), (2, 6), (0, 1), (4, 5), (1, 2), (3, 5), (4, 6), (2, 5), (3, 6), (0, 2), (1, 6),
  (0, 3), (1, 4), (0, 6), (1, 2), (0, 3), (1, 4), (5, 6), (3, 4), (2, 5)]

def G45distData : List (List ℕ) := [
  [0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3],
  [1, 0, 1, 2, 2, 1, 1, 1, 1, 1, 1, 2, 3, 3, 3, 3, 2, 2, 2, 2, 2, 3, 3, 3, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3],
  [1, 1, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 3, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 2, 3, 3, 3, 2, 2, 2, 2],
  [1, 2, 1, 0, 1, 2, 3, 3, 3, 3, 2, 1, 1, 2, 2, 2, 2, 3, 4, 3, 2, 2, 2, 2, 3, 3, 4, 4, 4, 3, 1, 2, 2, 2, 2, 2, 1, 1, 2, 2, 3, 3, 3, 3, 2],
  [1, 2, 2, 1, 0, 1, 2, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 2, 3, 4, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 2, 2, 2, 2, 3, 3, 2, 2, 3, 3, 3, 3, 4, 4, 3],
  [1, 1, 2, 2, 1, 0, 1, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1, 2, 3, 3, 3, 4, 4, 3, 3, 3, 3, 3, 4, 4, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4],
  [2, 1, 2, 3, 2, 1, 0, 1, 2, 2, 2, 3, 3, 3, 3, 2, 1, 1, 2, 3, 3, 4, 4, 4, 3, 2, 2, 2, 3, 4, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4],
  [2, 1, 2, 3, 3, 2, 1, 0, 1, 2, 2, 3, 4, 4, 3, 2, 2, 1, 1, 2, 3, 3, 4, 4, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4],
  [2, 1, 2, 3, 3, 2, 2, 1, 0, 1, 2, 3, 4, 4, 4, 3, 3, 2, 1, 1, 2, 2, 3, 4, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4],
  [2, 1, 2, 3, 3, 2, 2, 2, 1, 0, 1, 2, 3, 4, 4, 4, 3, 3, 2, 1, 1, 2, 3, 3, 3, 4, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4],
  [2, 1, 1, 2, 3, 2, 2, 2, 2, 1, 0, 1, 2, 3, 4, 4, 3, 3, 3, 2, 1, 2, 2, 2, 3, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 3, 4, 4, 4, 3, 3, 3, 3],
  [2, 2, 1, 1, 2, 3, 3, 3, 3, 2, 1, 0, 1, 2, 3, 3, 3, 4, 3, 2, 1, 1, 1, 1, 2, 3, 3, 3, 3, 2, 2, 3, 3, 2, 2, 2, 2, 2, 3, 3, 4, 3, 3, 3, 3],
  [2, 3, 2, 1, 1, 2, 3, 4, 4, 3, 2, 1, 0, 1, 2, 2, 2, 3, 4, 3, 2, 2, 2, 1, 2, 3, 3, 4, 3, 3, 2, 3, 3, 3, 3, 3, 2, 2, 3, 3, 4, 4, 4, 4, 3],
  [2, 3, 3, 2, 1, 2, 3, 4, 4, 4, 3, 2, 1, 0, 1, 2, 2, 3, 4, 3, 3, 3, 2, 1, 1, 2, 2, 3, 2, 2, 3, 3, 3, 3, 4, 4, 3, 3, 4, 4, 4, 4, 5, 5, 4],
  [2, 3, 3, 2, 1, 2, 3, 3, 4, 4, 4, 3, 2, 1, 0, 1, 2, 2, 3, 3, 4, 3, 2, 2, 1, 1, 2, 3, 2, 2, 3, 3, 3, 3, 4, 4, 3, 3, 4, 4, 4, 4, 5, 5, 4],
  [2, 3, 3, 2, 1, 2, 2, 2, 3, 4, 4, 3, 2, 2, 1, 0, 1, 1, 2, 3, 4, 4, 3, 3, 2, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 4, 4, 4, 4, 5, 5, 4],
  [2, 2, 3, 2, 1, 1, 1, 2, 3, 3, 3, 3, 2, 2, 2, 1, 0, 1, 2, 3, 4, 4, 4, 3, 3, 2, 2, 2, 3, 4, 3, 3, 3, 3, 4, 4, 3, 3, 4, 4, 4, 4, 5, 5, 4],
  [3, 2, 3, 3, 2, 2, 1, 1, 2, 3, 3, 4, 3, 3, 2, 1, 1, 0, 1, 2, 3, 3, 3, 3, 2, 1, 1, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5],
  [3, 2, 3, 4, 3, 3, 2, 1, 1, 2, 3, 3, 4, 4, 3, 2, 2, 1, 0, 1, 2, 2, 3, 4, 3, 2, 2, 1, 2, 2, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5],
  [3, 2, 3, 3, 4, 3, 3, 2, 1, 1, 2, 2, 3, 3, 3, 3, 3, 2, 1, 0, 1, 1, 2, 3, 2, 3, 2, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5],
  [3, 2, 2, 2, 3, 3, 3, 3, 2, 1, 1, 1, 2, 3, 4, 4, 4, 3, 2, 1, 0, 1, 2, 2, 3, 4, 3, 2, 2, 2, 3, 4, 4, 3, 3, 3, 3, 3, 4, 4, 5, 4, 4, 4, 4],
  [3, 3, 2, 2, 3, 4, 4, 3, 2, 2, 2, 1, 2, 3, 3, 4, 4, 3, 2, 1, 1, 0, 1, 2, 2, 3, 3, 2, 2, 1, 3, 4, 4, 3, 3, 3, 3, 3, 4, 4, 5, 4, 4, 4, 4],
  [3, 3, 2, 2, 3, 4, 4, 4, 3, 3, 2, 1, 2, 2, 2, 3, 4, 3, 3, 2, 2, 1, 0, 1, 1, 2, 2, 3, 2, 1, 3, 4, 4, 3, 3, 3, 3, 3, 4, 4, 5, 4, 4, 4, 4],
  [3, 3, 2, 2, 2, 3, 4, 4, 4, 3, 2, 1, 1, 1, 2, 3, 3, 3, 4, 3, 2, 2, 1, 0, 1, 2, 2, 3, 2, 2, 3, 4, 4, 3, 3, 3, 3, 3, 4, 4, 5, 4, 4, 4, 4],
  [3, 4, 3, 3, 2, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 2, 3, 2, 3, 2, 3, 2, 1, 1, 0, 1, 1, 2, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5],
  [3, 3, 4, 3, 2, 3, 2, 2, 3, 4, 4, 3, 3, 2, 1, 1, 2, 1, 2, 3, 4, 3, 2, 2, 1, 0, 1, 2, 2, 2, 4, 4, 4, 4, 5, 5, 4, 4, 5, 5, 5, 5, 6, 6, 5],
  [4, 3, 4, 4, 3, 3, 2, 2, 3, 3, 4, 3, 3, 2, 2, 2, 2, 1, 2, 2, 3, 3, 2, 2, 1, 1, 0, 1, 1, 2, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6],
  [4, 3, 4, 4, 3, 3, 2, 2, 2, 2, 3, 3, 4, 3, 3, 2, 2, 1, 1, 1, 2, 2, 3, 3, 2, 2, 1, 0, 1, 2, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6],
  [4, 3, 4, 4, 3, 4, 3, 3, 2, 2, 3, 3, 3, 2, 2, 3, 3, 2, 2, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0, 1, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6],
  [4, 3, 3, 3, 3, 4, 4, 3, 2, 2, 3, 2, 3, 2, 2, 3, 4, 3, 2, 1, 2, 1, 1, 2, 1, 2, 2, 2, 1, 0, 4, 5, 5, 4, 4, 4, 4, 4, 5, 5, 6, 5, 5, 5, 5],
  [1, 2, 2, 1, 2, 2, 3, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 4, 4, 4, 3, 3, 3, 3, 4, 4, 5, 5, 5, 4, 0, 1, 2, 2, 3, 3, 2, 1, 1, 1, 2, 3, 2, 2, 2],
  [1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 1, 0, 1, 2, 3, 3, 3, 2, 2, 1, 1, 2, 2, 2, 3],
  [1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 2, 1, 0, 1, 2, 3, 3, 3, 3, 2, 1, 1, 2, 3, 4],
  [1, 2, 1, 2, 2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 3, 3, 3, 3, 4, 4, 5, 5, 5, 4, 2, 2, 1, 0, 1, 2, 2, 3, 3, 3, 2, 1, 2, 2, 3],
  [2, 2, 1, 2, 3, 3, 3, 3, 3, 3, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 4, 5, 5, 5, 5, 4, 3, 3, 2, 1, 0, 1, 2, 3, 2, 2, 2, 1, 1, 1, 2],
  [2, 2, 1, 2, 3, 3, 3, 3, 3, 3, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 4, 5, 5, 5, 5, 4, 3, 3, 3, 2, 1, 0, 1, 2, 2, 2, 3, 2, 2, 1, 1],
  [2, 2, 1, 1, 2, 3, 3, 3, 3, 3, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 3, 3, 3, 3, 4, 4, 5, 5, 5, 4, 2, 3, 3, 2, 2, 1, 0, 1, 2, 3, 4, 3, 3, 2, 1],
  [2, 3, 2, 1, 2, 3, 4, 4, 4, 4, 3, 2, 2, 3, 3, 3, 3, 4, 5, 4, 3, 3, 3, 3, 4, 4, 5, 5, 5, 4, 1, 2, 3, 3, 3, 2, 1, 0, 1, 2, 3, 4, 3, 2, 1],
  [2, 3, 3, 2, 3, 3, 4, 4, 4, 4, 4, 3, 3, 4, 4, 4, 4, 5, 5, 5, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 1, 2, 3, 3, 2, 2, 2, 1, 0, 1, 2, 3, 2, 1, 1],
  [2, 3, 3, 2, 3, 3, 4, 4, 4, 4, 4, 3, 3, 4, 4, 4, 4, 5, 5, 5, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 1, 1, 2, 3, 2, 2, 3, 2, 1, 0, 1, 2, 1, 1, 2],
  [2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 2, 1, 1, 2, 2, 3, 4, 3, 2, 1, 0, 1, 1, 2, 3],
  [2, 3, 2, 3, 3, 3, 4, 4, 4, 4, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 3, 2, 1, 1, 1, 2, 3, 4, 3, 2, 1, 0, 1, 2, 3],
  [3, 3, 2, 3, 4, 4, 4, 4, 4, 4, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 5, 6, 6, 6, 6, 5, 2, 2, 2, 2, 1, 2, 3, 3, 2, 1, 1, 1, 0, 1, 2],
  [3, 3, 2, 3, 4, 4, 4, 4, 4, 4, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 5, 6, 6, 6, 6, 5, 2, 2, 3, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 0, 1],
  [3, 3, 2, 2, 3, 4, 4, 4, 4, 4, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 2, 3, 4, 3, 2, 1, 1, 1, 1, 2, 3, 3, 2, 1, 0]]

def G30level : Fin 30 → ℕ :=
  ![0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4]

/-- The truncated cube with each octagonal face coned to a new vertex. -/
abbrev G30 : SimpleGraph (Fin 30) := ofRot G30rot

/-- A 3-sum of `G30` with an 18-vertex triangulation; it has no nontrivial automorphism. -/
abbrev G45 : SimpleGraph (Fin 45) := ofRot G45rot

def G30cA : Fin 30 → Finset (Fin 7) := pairColoring G30codeA
def G30cB : Fin 30 → Finset (Fin 7) := pairColoring G30codeB
def G45c1 : Fin 45 → Finset (Fin 7) := pairColoring G45code1
def G45c2 : Fin 45 → Finset (Fin 7) := pairColoring G45code2

def G45dist (u v : Fin 45) : ℕ := (G45distData.getD u []).getD v 0

/-! ## G30 -/

theorem G30_rotation : IsRotation G30 G30rot := by
  unfold IsRotation; decide +kernel

theorem G30_connected : G30.Connected := by
  refine connected_of_levels 0 G30level fun v hv => ?_
  have h : ∀ v : Fin 30, v ≠ 0 → ∃ w ∈ G30rot v, G30level w < G30level v := by decide +kernel
  obtain ⟨w, hw, hl⟩ := h v hv
  exact ⟨w, ((G30_rotation v).2 w).1 hw, hl⟩

theorem G30_edges : G30.edgeFinset.card = 84 :=
  edge_card_of_degrees (by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; decide +kernel)

theorem G30_faces : triFaceCount G30 G30rot = 56 := by decide +kernel

theorem G30_is_triangulation : IsSphereTriangulation G30 G30rot ∧
    G30.edgeFinset.card = 84 ∧ triFaceCount G30 G30rot = 56 := by
  refine ⟨⟨G30_connected, G30_rotation, by decide +kernel, ?_⟩, G30_edges, G30_faces⟩
  rw [G30_edges, G30_faces]
  norm_num

theorem G30cA_valid : IsToneColoring G30 2 7 G30cA :=
  isToneColoring_of_code G30_rotation ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem G30cB_valid : IsToneColoring G30 2 7 G30cB :=
  isToneColoring_of_code G30_rotation ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem G30_tau2_eq_seven : tau G30 2 = 7 :=
  tau_two_eq_seven_of_fan (v := 0) (w₀ := 1) (w₁ := 2) (w₂ := 3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) G30cA G30cA_valid

/-- Vertices 0 and 26 share a colour pair in `G30cA` but not in `G30cB`. -/
theorem G30_two_colorings_not_color_equiv : ¬ ColorEquivalent G30cA G30cB := by
  rintro ⟨π, h⟩
  have hA : ∀ v, (G30codeA v).1 < (G30codeA v).2 := by decide +kernel
  have hB : ∀ v, (G30codeB v).1 < (G30codeB v).2 := by decide +kernel
  have e : G30cA 0 = G30cA 26 := (pairColoring_eq_iff hA).2 (by decide +kernel)
  have ne : G30cB 0 ≠ G30cB 26 := fun e' => absurd ((pairColoring_eq_iff hB).1 e')
    (by decide +kernel)
  apply ne
  rw [h]
  simp only [mapColors, e]

/-! ## G45 -/

theorem G45_rotation : IsRotation G45 G45rot := by
  unfold IsRotation; decide +kernel

theorem G45dist_zero : ∀ v : Fin 45, G45dist v v = 0 := by decide +kernel

theorem G45dist_pred :
    ∀ u v : Fin 45, u ≠ v → ∃ w ∈ G45rot u, G45dist w v + 1 = G45dist u v := by
  decide +kernel

theorem G45dist_lip : ∀ u v : Fin 45, ∀ w ∈ G45rot u, G45dist u v ≤ G45dist w v + 1 := by
  decide +kernel

theorem G45_dist (u v : Fin 45) : G45.Reachable u v ∧ G45.dist u v = G45dist u v := by
  refine dist_eq_of_certificate G45dist G45dist_zero (fun a b hab => ?_)
    (fun a w b h => G45dist_lip a b w (((G45_rotation a).2 w).2 h)) u v
  obtain ⟨w, hw, e⟩ := G45dist_pred a b hab
  exact ⟨w, ((G45_rotation a).2 w).1 hw, e⟩

theorem G45_connected : G45.Connected :=
  (connected_iff_exists_forall_reachable G45).mpr ⟨0, fun v => (G45_dist 0 v).1⟩

theorem G45_edges : G45.edgeFinset.card = 129 :=
  edge_card_of_degrees (by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; decide +kernel)

theorem G45_faces : triFaceCount G45 G45rot = 86 := by decide +kernel

theorem G45_is_triangulation : IsSphereTriangulation G45 G45rot ∧
    G45.edgeFinset.card = 129 ∧ triFaceCount G45 G45rot = 86 := by
  refine ⟨⟨G45_connected, G45_rotation, by decide +kernel, ?_⟩, G45_edges, G45_faces⟩
  rw [G45_edges, G45_faces]
  norm_num

theorem G45c1_valid : IsToneColoring G45 2 7 G45c1 :=
  isToneColoring_of_code G45_rotation ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem G45c2_valid : IsToneColoring G45 2 7 G45c2 :=
  isToneColoring_of_code G45_rotation ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem G45_tau2_eq_seven : tau G45 2 = 7 :=
  tau_two_eq_seven_of_fan (v := 0) (w₀ := 1) (w₁ := 2) (w₂ := 33) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) G45c1 G45c1_valid

theorem G45_count_eq {code : Fin 45 → Fin 7 × Fin 7} (hlt : ∀ v, (code v).1 < (code v).2) :
    distPairCount G45 4 (pairColoring code) =
      (univ.filter fun p : Fin 45 × Fin 45 => G45dist p.1 p.2 = 4 ∧ code p.1 = code p.2).card :=
  congrArg card (filter_congr fun p _ => by rw [(G45_dist p.1 p.2).2, pairColoring_eq_iff hlt])

theorem G45c1_count : distPairCount G45 4 G45c1 = 58 := by
  rw [G45c1, G45_count_eq (code := G45code1) (by decide +kernel)]
  decide +kernel

theorem G45c2_count : distPairCount G45 4 G45c2 = 62 := by
  rw [G45c2, G45_count_eq (code := G45code2) (by decide +kernel)]
  decide +kernel

/-- No automorphism `φ` and colour permutation `π` carry `G45c1` to `G45c2`. -/
theorem G45_not_equiv :
    ∀ (φ : G45 ≃g G45) (π : Equiv.Perm (Fin 7)), G45c2 ≠ mapColors π (G45c1 ∘ φ) :=
  fun φ π h => not_autColorEquivalent_of_count G45_connected (f := G45c1) (g := G45c2) (r := 4)
    (by rw [G45c1_count, G45c2_count]; decide) ⟨φ, π, h⟩

/-! ## The conjecture -/

/-- Bickle's Conjecture 3.5, uniqueness up to colour permutations. -/
def Conjecture35 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsMaximalPlanar G → tau G 2 = 7 → TwoToneUnique G

/-- Bickle's Conjecture 3.5, uniqueness up to automorphisms and colour permutations. -/
def Conjecture35UpToAut : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsMaximalPlanar G → tau G 2 = 7 → TwoToneUniqueUpToAut G

theorem G30_not_unique : ¬ TwoToneUnique G30 :=
  fun h => G30_two_colorings_not_color_equiv (h _ _ G30cA_valid G30cB_valid)

theorem G45_not_unique_up_to_aut : ¬ TwoToneUniqueUpToAut G45 := by
  intro h
  obtain ⟨φ, π, e⟩ := h _ _ G45c1_valid G45c2_valid
  exact G45_not_equiv φ π e

theorem bickle_conjecture_3_5_false : ¬ Conjecture35 ∧ ¬ Conjecture35UpToAut := by
  have hAut : ¬ Conjecture35UpToAut := fun h =>
    G45_not_unique_up_to_aut (h 45 G45 ⟨_, G45_is_triangulation.1⟩ G45_tau2_eq_seven)
  refine ⟨fun h => hAut ?_, hAut⟩
  intro n G _ hp ht f g hf hg
  obtain ⟨π, e⟩ := h n G hp ht f g hf hg
  exact ⟨Iso.refl, π, e⟩

end BickleTwoToneUnique
