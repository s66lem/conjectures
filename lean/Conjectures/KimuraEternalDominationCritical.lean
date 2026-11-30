import Mathlib

/-!
# Kimura–Matsumoto–Sato, Conjecture 2.1 is false

K. Kimura, N. Matsumoto, T. Sato, *Note on the eternal domination number of planar graphs and
vertex-critical graphs*, Discrete Math. Lett. 17 (2026) 45–50, doi:10.47443/dml.2025.208.

**Conjecture 2.1.** Let `G` be a vertex-critical triangle-free graph of order `n`. If
`|E(G)| ≤ 2n - 3`, then `γ∞(G) = θ(G)` if and only if `γ∞(G - v) = θ(G - v)` for every vertex `v`.

Definitions (Section 1 of the paper).
* `cliqueCoverNumber G` (`θ`): the least number of pairwise disjoint nonempty cliques covering
  `V(G)`.
* `IsThetaVertexCritical G`: `θ(G - v) < θ(G)` for every vertex `v`, where `G - v` is the
  induced subgraph `deleteVertex G v` on the vertices different from `v`.
* `eternalDominationNumber G` (`γ∞`), one-guard-moves model with at most one guard per vertex.
  `EternalDominates G k` says that some nonempty family of `k`-sets of vertices consists of
  dominating sets and, for each set `D` of the family and each vertex `a ∉ D`, contains
  `D - u + a` for some guard position `u ∈ D` adjacent to `a`. The configurations reachable under
  a winning defender strategy form such a family, and such a family is a positional winning
  strategy, so this is the game of the paper. An attack on an occupied vertex needs no move.

Results.
* `G15`: the 13-vertex triangle-free graph `K13` (graph6 ``L?`@?boNAsOwYO``) with the ear
  `0 - 13 - 14 - 1`. `G15_triangleFree`, `G15_edgeCount` (`27 = 2 · 15 - 3`).
* `G15_theta_eq_eight`, `G15_del_theta_eq_seven`, `G15_vertexCritical`: by explicit covers
  and the bound `|V| ≤ 2 · |C|` for clique covers of triangle-free graphs.
* `G15_gammaInf_le_seven`: an explicit family of 2196 dominating 7-sets, closed under the
  responses, checked by the kernel (`famOK_true`).
* `G15_del_gammaInf_eq_seven`: `γ∞ ≤ θ` (`eternalDominates_of_cover`) and, for every `v`, an
  attacker certificate (`cert`) listing the dominating 6-sets of `G15 - v` with an attack each.
  `no_closed` shows that no listed set and no non-dominating set lies in a closed family, and the
  checker `certOK` confirms that every 6-subset is covered. Fewer guards reduce to 6 guards by
  adding idle guards.
* `kimura_conjecture_2_1_false`.
-/

namespace KimuraEternalDominationCritical

open Finset SimpleGraph

section General

variable {V : Type*}

/-- `D` dominates `G`: every vertex is in `D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ w, w ∈ D ∨ ∃ u ∈ D, G.Adj u w

/-- `k` guards defend `G` forever in the one-guard-moves model. -/
def EternalDominates [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Set (Finset V), F.Nonempty ∧ (∀ D ∈ F, D.card = k ∧ IsDominating G D) ∧
    ∀ D ∈ F, ∀ a, a ∉ D → ∃ u ∈ D, G.Adj u a ∧ insert a (D.erase u) ∈ F

/-- The eternal domination number `γ∞(G)`. -/
noncomputable def eternalDominationNumber [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k | EternalDominates G k}

/-- A clique cover: pairwise disjoint nonempty cliques covering every vertex. -/
def IsCliqueCover (G : SimpleGraph V) (C : Finset (Finset V)) : Prop :=
  (∀ X ∈ C, X.Nonempty ∧ G.IsClique (X : Set V)) ∧
    (∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Disjoint X Y) ∧ ∀ w, ∃ X ∈ C, w ∈ X

/-- The clique covering number `θ(G)`. -/
noncomputable def cliqueCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ C, IsCliqueCover G C ∧ C.card = k}

/-- `G - v`, the subgraph induced by the vertices other than `v`. -/
abbrev deleteVertex (G : SimpleGraph V) (v : V) : SimpleGraph ({w | w ≠ v} : Set V) :=
  G.induce {w | w ≠ v}

/-- Vertex-critical in the sense of the paper: `θ(G - v) < θ(G)` for every `v`. -/
def IsThetaVertexCritical (G : SimpleGraph V) : Prop :=
  ∀ v, cliqueCoverNumber (deleteVertex G v) < cliqueCoverNumber G

/-- Conjecture 2.1 of Kimura–Matsumoto–Sato. -/
def Conjecture21 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsThetaVertexCritical G → G.CliqueFree 3 → G.edgeSet.ncard ≤ 2 * Fintype.card V - 3 →
      (eternalDominationNumber G = cliqueCoverNumber G ↔
        ∀ v, eternalDominationNumber (deleteVertex G v) = cliqueCoverNumber (deleteVertex G v))

variable {G : SimpleGraph V}

theorem card_le_two_of_isClique (hG : G.CliqueFree 3) {X : Finset V}
    (hX : G.IsClique (X : Set V)) : X.card ≤ 2 := by
  by_contra h
  obtain ⟨Y, hYX, hY⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
  exact hG Y ⟨hX.subset (coe_subset.mpr hYX), hY⟩

/-- In a triangle-free graph every clique has at most two vertices. -/
theorem natCard_le_two_mul [Finite V] (hG : G.CliqueFree 3) {C : Finset (Finset V)}
    (hC : IsCliqueCover G C) : Nat.card V ≤ 2 * C.card := by
  classical
  have h1 : (Set.univ : Set V) ⊆ ↑(C.biUnion id) := fun w _ => by
    obtain ⟨X, hX, hw⟩ := hC.2.2 w
    exact mem_coe.mpr (mem_biUnion.mpr ⟨X, hX, hw⟩)
  calc Nat.card V = (Set.univ : Set V).ncard := (Set.ncard_univ V).symm
    _ ≤ (↑(C.biUnion id) : Set V).ncard := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    _ = (C.biUnion id).card := Set.ncard_coe_finset _
    _ ≤ ∑ X ∈ C, (id X).card := card_biUnion_le
    _ ≤ ∑ _X ∈ C, 2 := sum_le_sum fun X hX => card_le_two_of_isClique hG (hC.1 X hX).2
    _ = 2 * C.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem cliqueCoverNumber_le {C : Finset (Finset V)} (hC : IsCliqueCover G C) :
    cliqueCoverNumber G ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

theorem le_cliqueCoverNumber {m : ℕ} (hex : ∃ C, IsCliqueCover G C)
    (h : ∀ C, IsCliqueCover G C → m ≤ C.card) : m ≤ cliqueCoverNumber G := by
  obtain ⟨C, hC⟩ := hex
  exact le_csInf ⟨_, C, hC, rfl⟩ (by rintro _ ⟨D, hD, rfl⟩; exact h D hD)

theorem cliqueFree_three_induce (hG : G.CliqueFree 3) (s : Set V) :
    (G.induce s).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp ht
  exact hG {a.1, b.1, c.1} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- `γ∞ ≤ θ`: one guard on each clique of a cover. -/
theorem eternalDominates_of_cover [DecidableEq V] {C : Finset (Finset V)}
    (hC : IsCliqueCover G C) : EternalDominates G C.card := by
  obtain ⟨hcl, hdis, hcov⟩ := hC
  refine ⟨{D | ∀ X ∈ C, (D ∩ X).card = 1}, ?_, ?_, ?_⟩
  · choose p hp using fun X : C => (hcl X.1 X.2).1
    refine ⟨C.attach.image p, fun X hX => card_eq_one.mpr ⟨p ⟨X, hX⟩, ?_⟩⟩
    ext z
    simp only [mem_inter, mem_image, mem_attach, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨Y, rfl⟩, hz⟩
      have hYX : Y.1 = X := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis _ Y.2 _ hX hne) (hp Y) hz
      have : Y = ⟨X, hX⟩ := Subtype.ext hYX
      rw [this]
    · rintro rfl
      exact ⟨⟨_, rfl⟩, hp _⟩
  · intro D hD
    refine ⟨?_, fun w => ?_⟩
    · have hDeq : D = C.biUnion (fun X => D ∩ X) := by
        ext w
        simp only [mem_biUnion, mem_inter]
        constructor
        · intro hw
          obtain ⟨X, hX, hwX⟩ := hcov w
          exact ⟨X, hX, hw, hwX⟩
        · rintro ⟨X, -, hw, -⟩
          exact hw
      calc D.card = (C.biUnion fun X => D ∩ X).card := by rw [← hDeq]
        _ = ∑ X ∈ C, (D ∩ X).card := card_biUnion fun X hX Y hY hXY =>
            (hdis X hX Y hY hXY).mono inter_subset_right inter_subset_right
        _ = ∑ _X ∈ C, 1 := sum_congr rfl hD
        _ = C.card := by simp
    · obtain ⟨X, hX, hwX⟩ := hcov w
      obtain ⟨d, hd⟩ := card_eq_one.mp (hD X hX)
      have hdDX : d ∈ D ∩ X := by rw [hd]; exact mem_singleton_self d
      rw [mem_inter] at hdDX
      by_cases h : d = w
      · exact Or.inl (h ▸ hdDX.1)
      · exact Or.inr ⟨d, hdDX.1, (hcl X hX).2 hdDX.2 hwX h⟩
  · intro D hD a ha
    obtain ⟨X, hX, haX⟩ := hcov a
    obtain ⟨u, hu⟩ := card_eq_one.mp (hD X hX)
    have huDX : u ∈ D ∩ X := by rw [hu]; exact mem_singleton_self u
    rw [mem_inter] at huDX
    have hua : u ≠ a := fun h => ha (h ▸ huDX.1)
    refine ⟨u, huDX.1, (hcl X hX).2 huDX.2 haX hua, ?_⟩
    intro Y hY
    by_cases hXY : X = Y
    · subst hXY
      rw [card_eq_one]
      refine ⟨a, ?_⟩
      ext z
      simp only [mem_inter, mem_insert, mem_erase, mem_singleton]
      constructor
      · rintro ⟨h | ⟨hzu, hzD⟩, hzX⟩
        · exact h
        · exfalso
          apply hzu
          have hz : z ∈ D ∩ X := mem_inter.mpr ⟨hzD, hzX⟩
          rw [hu] at hz
          exact mem_singleton.mp hz
      · rintro rfl
        exact ⟨Or.inl rfl, haX⟩
    · have hd := hdis X hX Y hY hXY
      have haY : a ∉ Y := Finset.disjoint_left.mp hd haX
      have huY : u ∉ Y := Finset.disjoint_left.mp hd huDX.2
      have hDY : insert a (D.erase u) ∩ Y = D ∩ Y := by
        ext z
        simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | ⟨-, hzD⟩, hzY⟩
          · exact (haY (h ▸ hzY)).elim
          · exact ⟨hzD, hzY⟩
        · rintro ⟨hzD, hzY⟩
          exact ⟨Or.inr ⟨fun h => huY (h ▸ hzY), hzD⟩, hzY⟩
      show (insert a (D.erase u) ∩ Y).card = 1
      rw [hDY]
      exact hD Y hY

end General

/-! ## The graph `G15` -/

/-- The 27 edges of `G15`: the 24 edges of `K13`, then the ear `0 - 13 - 14 - 1`. -/
def edgeList : List (ℕ × ℕ) :=
  [(0, 4), (0, 8), (0, 11), (1, 5), (1, 8), (1, 10), (1, 12), (2, 6), (2, 8), (2, 9), (2, 12),
    (3, 7), (3, 8), (3, 9), (3, 10), (4, 9), (4, 10), (4, 12), (5, 9), (5, 11), (6, 10), (6, 11),
    (7, 11), (7, 12), (0, 13), (13, 14), (14, 1)]

/-- Neighbourhood bitmasks of `G15`, used by the certificate checkers. -/
def adjTab : List Nat := [0x2910, 0x5520, 0x1340, 0x780, 0x1601, 0xa02, 0xc04, 0x1808, 0xf, 0x3c, 0x5a, 0xe1, 0x96, 0x4001, 0x2002]

def adjM (x : ℕ) : ℕ := adjTab.getD x 0

theorem adjM_symm : ∀ i j : Fin 15, (adjM i).testBit j = true → (adjM j).testBit i = true := by
  decide

theorem adjM_irrefl : ∀ i : Fin 15, (adjM i).testBit i = false := by decide

def G15 : SimpleGraph (Fin 15) where
  Adj i j := (adjM i).testBit j = true
  symm := ⟨fun i j h => adjM_symm i j h⟩
  loopless := ⟨fun i h => by
    have h' : (adjM i).testBit i = true := h
    rw [adjM_irrefl i] at h'
    exact Bool.false_ne_true h'⟩

instance : DecidableRel G15.Adj := fun i j =>
  inferInstanceAs (Decidable ((adjM i).testBit j = true))

theorem G15_adj_iff : ∀ i j : Fin 15,
    G15.Adj i j ↔ (i.val, j.val) ∈ edgeList ∨ (j.val, i.val) ∈ edgeList := by
  decide +kernel

theorem G15_no_triangle :
    ∀ a b c : Fin 15, G15.Adj a b → G15.Adj a c → G15.Adj b c → False := by
  decide +kernel

theorem G15_triangleFree : G15.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp ht
  exact G15_no_triangle a b c hab hac hbc

theorem G15_degree_sum : ∑ v, (univ.filter (G15.Adj v)).card = 54 := by decide +kernel

theorem G15_edgeCount : G15.edgeSet.ncard = 27 := by
  have h := G15.sum_degrees_eq_twice_card_edges
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, G15_degree_sum] at h
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-! ## Clique covers -/

def pairSet (p : Fin 15 × Fin 15) : Finset (Fin 15) := {p.1, p.2}

/-- `L` lists disjoint edges and loops `(x, x)` covering the vertices selected by `S`. -/
abbrev PairsOK (L : List (Fin 15 × Fin 15)) (S : Fin 15 → Bool) : Prop :=
  (∀ p ∈ L, (p.1 ≠ p.2 → G15.Adj p.1 p.2) ∧ S p.1 = true ∧ S p.2 = true) ∧
    (∀ p ∈ L, ∀ q ∈ L, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    ∀ w, S w = true → ∃ p ∈ L, w = p.1 ∨ w = p.2

theorem pairs_cover {L : List (Fin 15 × Fin 15)} {S : Fin 15 → Bool} (h : PairsOK L S) :
    (∀ X ∈ (L.map pairSet).toFinset,
        X.Nonempty ∧ G15.IsClique (X : Set (Fin 15)) ∧ ∀ x ∈ X, S x = true) ∧
      (∀ X ∈ (L.map pairSet).toFinset, ∀ Y ∈ (L.map pairSet).toFinset, X ≠ Y → Disjoint X Y) ∧
      (∀ w, S w = true → ∃ X ∈ (L.map pairSet).toFinset, w ∈ X) ∧
      (L.map pairSet).toFinset.card ≤ L.length := by
  obtain ⟨h1, h2, h3⟩ := h
  have mem : ∀ X, X ∈ (L.map pairSet).toFinset ↔ ∃ p ∈ L, pairSet p = X := by
    intro X
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨p, hp, rfl⟩ := (mem X).mp hX
    obtain ⟨hadj, hs1, hs2⟩ := h1 p hp
    refine ⟨⟨p.1, by simp [pairSet]⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [pairSet, coe_insert, coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj hxy
      · exact G15.adj_symm (hadj (Ne.symm hxy))
      · exact absurd rfl hxy
    · intro x hx
      simp only [pairSet, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [hs1, hs2]
  · intro X hX Y hY hXY
    obtain ⟨p, hp, rfl⟩ := (mem X).mp hX
    obtain ⟨q, hq, rfl⟩ := (mem Y).mp hY
    have hpq : p ≠ q := fun h => hXY (by rw [h])
    obtain ⟨e1, e2, e3, e4⟩ := h2 p hp q hq hpq
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [pairSet, mem_insert, mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h
    exacts [e1 h, e2 h, e3 h, e4 h]
  · intro w hw
    obtain ⟨p, hp, h⟩ := h3 w hw
    refine ⟨pairSet p, (mem _).mpr ⟨p, hp, rfl⟩, ?_⟩
    rcases h with rfl | rfl <;> simp [pairSet]
  · exact (List.toFinset_card_le _).trans (by simp)

/-- A Boolean form of `PairsOK`. -/
def pairsB (L : List (Fin 15 × Fin 15)) (S : Fin 15 → Bool) : Bool :=
  (L.all fun p => (p.1 == p.2 || (adjM p.1).testBit p.2) && S p.1 && S p.2) &&
    (L.all fun p => L.all fun q =>
      p == q || (p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2)) &&
    (List.finRange 15).all fun w => !S w || L.any fun p => w == p.1 || w == p.2

theorem pairsOK_of {L : List (Fin 15 × Fin 15)} {S : Fin 15 → Bool} (h : pairsB L S = true) :
    PairsOK L S := by
  simp only [pairsB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', and_assoc] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun w hw => ?_⟩
  · obtain ⟨h | h, hs1, hs2⟩ := h1 p hp
    · exact ⟨fun hne => absurd h hne, hs1, hs2⟩
    · exact ⟨fun _ => h, hs1, hs2⟩
  · rcases h2 p hp q hq with h | h
    · exact absurd h hpq
    · exact h
  · rcases h3 w (List.mem_finRange w) with h | h
    · rw [hw] at h
      exact absurd h (by decide)
    · exact h

/-- Perfect matchings of `G15 - v`. -/
def pm : ℕ → List (Fin 15 × Fin 15)
  | 0 => [(1, 5), (2, 8), (3, 9), (4, 10), (6, 11), (7, 12), (13, 14)]
  | 1 => [(0, 4), (2, 8), (3, 9), (5, 11), (6, 10), (7, 12), (13, 14)]
  | 2 => [(0, 4), (1, 8), (3, 9), (5, 11), (6, 10), (7, 12), (13, 14)]
  | 3 => [(0, 4), (1, 8), (2, 9), (5, 11), (6, 10), (7, 12), (13, 14)]
  | 4 => [(0, 8), (1, 5), (2, 9), (3, 10), (6, 11), (7, 12), (13, 14)]
  | 5 => [(0, 4), (1, 8), (2, 9), (3, 10), (6, 11), (7, 12), (13, 14)]
  | 6 => [(0, 4), (1, 8), (2, 9), (3, 10), (5, 11), (7, 12), (13, 14)]
  | 7 => [(0, 4), (1, 8), (2, 12), (3, 9), (5, 11), (6, 10), (13, 14)]
  | 8 => [(0, 4), (1, 5), (2, 9), (3, 10), (6, 11), (7, 12), (13, 14)]
  | 9 => [(0, 4), (1, 5), (2, 8), (3, 10), (6, 11), (7, 12), (13, 14)]
  | 10 => [(0, 4), (1, 5), (2, 8), (3, 9), (6, 11), (7, 12), (13, 14)]
  | 11 => [(0, 4), (1, 5), (2, 8), (3, 9), (6, 10), (7, 12), (13, 14)]
  | 12 => [(0, 4), (1, 5), (2, 8), (3, 9), (6, 10), (7, 11), (13, 14)]
  | 13 => [(0, 4), (1, 14), (2, 8), (3, 9), (5, 11), (6, 10), (7, 12)]
  | 14 => [(0, 13), (1, 5), (2, 8), (3, 9), (4, 10), (6, 11), (7, 12)]
  | _ => []

theorem pm_okB : ∀ v : Fin 15, pairsB (pm v.val) (fun w => w != v) = true := by decide +kernel

theorem pm_ok (v : Fin 15) : PairsOK (pm v.val) (fun w => w != v) := pairsOK_of (pm_okB v)

theorem pm_length : ∀ v : Fin 15, (pm v.val).length = 7 := by decide

theorem pm_ok_full : PairsOK (pm 14 ++ [(14, 14)]) (fun _ => true) :=
  pairsOK_of (by decide +kernel)

theorem G15_cover : ∃ C, IsCliqueCover G15 C ∧ C.card ≤ 8 := by
  obtain ⟨hcl, hdis, hcov, hcard⟩ := pairs_cover pm_ok_full
  exact ⟨_, ⟨fun X hX => ⟨(hcl X hX).1, (hcl X hX).2.1⟩, hdis, fun w => hcov w rfl⟩,
    hcard.trans (by decide)⟩

theorem cover_del (v : Fin 15) : ∃ C, IsCliqueCover (deleteVertex G15 v) C ∧ C.card ≤ 7 := by
  obtain ⟨hcl, hdis, hcov, hcard⟩ := pairs_cover (pm_ok v)
  refine ⟨((pm v.val).map pairSet).toFinset.image
    fun X => X.subtype (· ∈ ({w | w ≠ v} : Set (Fin 15))), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [mem_image]
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨⟨x, hx⟩, hXc, hXS⟩ := hcl X hX
    have hxv : x ≠ v := by simpa using hXS x hx
    refine ⟨⟨⟨x, hxv⟩, mem_subtype.mpr hx⟩, ?_⟩
    intro y hy z hz hyz
    exact hXc (mem_subtype.mp hy) (mem_subtype.mp hz) (fun h => hyz (Subtype.ext h))
  · simp only [mem_image]
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne
    have hXY : X ≠ Y := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro z hzX hzY
    exact Finset.disjoint_left.mp (hdis X hX Y hY hXY) (mem_subtype.mp hzX) (mem_subtype.mp hzY)
  · intro w
    obtain ⟨X, hX, hwX⟩ := hcov w.1 (bne_iff_ne.mpr w.2)
    exact ⟨_, mem_image_of_mem _ hX, mem_subtype.mpr hwX⟩
  · exact card_image_le.trans (hcard.trans (pm_length v).le)

theorem natCard_del (v : Fin 15) : Nat.card ({w | w ≠ v} : Set (Fin 15)) = 14 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases v <;> rfl

theorem G15_theta_eq_eight : cliqueCoverNumber G15 = 8 := by
  obtain ⟨C, hC, hc⟩ := G15_cover
  refine le_antisymm ((cliqueCoverNumber_le hC).trans hc) ?_
  refine le_cliqueCoverNumber ⟨C, hC⟩ fun D hD => ?_
  have := natCard_le_two_mul G15_triangleFree hD
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

theorem G15_del_theta_eq_seven (v : Fin 15) : cliqueCoverNumber (deleteVertex G15 v) = 7 := by
  obtain ⟨C, hC, hc⟩ := cover_del v
  refine le_antisymm ((cliqueCoverNumber_le hC).trans hc) ?_
  refine le_cliqueCoverNumber ⟨C, hC⟩ fun D hD => ?_
  have := natCard_le_two_mul (cliqueFree_three_induce G15_triangleFree _) hD
  rw [natCard_del] at this
  omega

theorem G15_vertexCritical : IsThetaVertexCritical G15 := fun v => by
  rw [G15_del_theta_eq_seven, G15_theta_eq_eight]
  decide

/-! ## Bitmask sets -/

/-- The vertex set with bitmask `T`. -/
def ofMask (T : ℕ) : Finset (Fin 15) := univ.filter fun i => T.testBit i.val = true

@[simp] theorem mem_ofMask {T : ℕ} {i : Fin 15} : i ∈ ofMask T ↔ T.testBit i.val = true := by
  simp [ofMask]

/-- Move the guard on `u` to `a`. -/
def mv (T u a : ℕ) : ℕ := T ^^^ 2 ^ u ||| 2 ^ a

theorem ofMask_mv {T : ℕ} (u : Fin 15) (a : ℕ) (ha : a < 15) (hu : T.testBit u.val = true) :
    ofMask (mv T u.val a) = insert ⟨a, ha⟩ ((ofMask T).erase u) := by
  ext j
  rw [mem_ofMask, mem_insert, mem_erase, mem_ofMask]
  simp only [mv, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h1 : j.val = a
  · have hj : j = ⟨a, ha⟩ := Fin.ext h1
    simp [hj]
  · have h1' : j ≠ ⟨a, ha⟩ := fun h => h1 (by rw [h])
    have h1'' : ¬ a = j.val := fun h => h1 h.symm
    by_cases h2 : j = u
    · subst h2
      simp [hu, h1', h1'']
    · have h2' : ¬ u.val = j.val := fun h => h2 (Fin.ext h.symm)
      simp [h1', h1'', h2, h2']

theorem ofMask_or_two_pow (T : ℕ) (i : Fin 15) : ofMask (T ||| 2 ^ i.val) = insert i (ofMask T) := by
  ext j
  simp only [mem_ofMask, Nat.testBit_or, Nat.testBit_two_pow, mem_insert, Fin.ext_iff,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h

/-! ## Upper bound: seven guards defend `G15` -/

def famN : Nat := 2196

def famC : Nat := 0xbf017d02f905f10be117c12f815f01bd117a12f415e81bc917912f215e41bc517892f115e21bc317852f095e11bc19782af04de06bc0b780eed05d90bb117612eb05d50ba917512e985d28ba49748ae90dd18ba29744ae88dd0cba157426e835d05b9517292e515ca1b9317252e495c91b9157226e435c85b8d17192e315c61b8b17152e295c51b8957126e235c45b87170d2e195c31b85970aae14dc26b84b708ee0e5c1ab833705ae0adc13b81d7036e05dc07b7816e42dc45b82b6c16d42da45b44b6856d06d985b28b6456c62d8a5b12b6236c32d855b09b60d6c0ed645ac4b5856b06d4c5a94b5256a46d465a89b50d6a0ed345a64b4c56986d2c5a54b4a56946d265a4ab493691ad22da43b47168d2d195a31b45968a6d135a23b439686ad0cda16b42b684ed075a0db417681ecf059d0b3916712cd859a8b3456652cc9598cb315661acb85968b2c9658acb0d958b2a9654aca8d94cb2956526ca35945b27164d2c995931b25964aac94d926b2476472c8d5916b22b644ec87590db217641ec7458e4b1c56386c6c58d4b1a56346c6558c9b18d6316c5c58b4b16562c6c5658a9b14d628ec4e589ab12d6256c49d88eb11b622ec43d878b0d961aac34d85cb0b56166c27584db09760f2c1d5839b05d60b6c15d81eb03b606ec07d7c0af415e42bc45784af055e06bb05750ae915d12ba15741ae615ca2b925722ae435c46b84d705ae075b06b50d698ad295a4ab48d689ad0b5a0eb30d658aca9594ab28d649ac8b590eb1c5634ac6558c6b14d625ac475866b0ad613ac1b582eb03d5e0ab6156a2ad255a2ab43564aac55586aae155a2ab25562aac3554aaa55546aa7154d2a995531aa5954aaa94d526aa4b548ea89d50baa0f5386a5c54b4a96552c6a54d4a5a947526aa4b5493a917521ea3c5474a8e551c6a34d465a8c7516aa2b5453a897511ea1e543aa87350daa1ad42da857509ea0dd417a81f4f829e853c8a7894f0a9e0d394a7194e1a9b85368a6c94d8a9b0d358a6a94d4a9a8d34ca6954d269a35345a6874cd29965326a62b4c36983d2e1a5b14b5296952d1a5934b16961d29ca52d4a56946d287a4f149d29395271a4d34996931d25ca4b5496692b5253a49b492e923d23ca46d48d6916d227a43b485e907d1f0a3d147928f151e1a3a5472a8e351b4a359469a8cb518ea2f145d28b95171a2d945aa8b4d165a2c7456a8ab5153a29d452e8a3d13ca26d44d6897512da24f445e887d0f8a1e943ca878d0e9a1cb438e86d50d6a1a7432e863d0bca16d42d6856d0a7a13d425e847d07ca0f541e6836d06ba0bd416e827d03ea07b40be80fcfc09f413e427c44f849f053e067a84f449e853cc27924f229e313c527894f119e193c2a7834f059e073b227624ec29d833aa27524ea29d433a6274a4e929d233a327454e899d0d3a16741ce589ca9394a728ce4c9c953916721ce389c6938ca718ce2c9c553896711ce1c9c35386670b4e159c27383a706ce0b9c0f37826e84dc89b8936c26d44da49b4536866cc4d949b2536466c64d8a9b13361a6c2cd709ac9358a6ac4d529a99352a6a34d389a6934ca698cd2c9a55349a692cd239a39346a68ccd169a27343a686cd0b9a0f33a26724ce299c3336266a4cd299a3332a664ccc6998b32d26564ca6994b327264b4c95991d3236643cc7898e931ca638cc6c98d53196631cc5c98b5316662b4c53989d3136625cc47987930da61acc2e985b309e60f4c1d982f303e5f04bd097912f125e14bc197612ea25d14b9897292e4a5c8cb8c97152e265c34b8396e12d925b14b5896a92d4a5a8cb4c96952d1a5a2cb4396712cd25964b2a964d2c7258d4b19962d2c565874b0d96172c1e5744ae495c52b865694aca958d2b0e55c4ab495652ac65564aa9954d2a8e54d4a9695272a3a545ca8794f129d25394a7194d929aa532ca6394b5295a529ca4e9497291e51e4a3a947328da51aca2e945b28ae513ca1e9437285e507c9f093c327624ea49d293a327264e2c9b8936926ca4d8c9a9934726724cd4996932b264e4c6c98b930f25e24ba497292e325964b1c95c92b525664ab4953929b252e4a3c93c927524e649b4935925b24ae493c91e923b246e48bc90f91f123d247948f191d32396471c8da91ad234e465c8c7917922da45ac8ad914f227a44bc88f90f921ea43cc86d90d7217a42dc84f907d20f6417c81f8fc11f423e447c48f851f063d847a88f491e8a3d0c7988f291e4a3c8c78c8f151e263c347858f071d623a6474a8e711cb239547198e1b1c2e370c6d88da91b4a368c6c98d8b1b0e35c46b48d651ac6354c6a58d471a7234d46968d2b1a4e346c68b8d0f197232d46598c9b192e31e463a8c7318b6315c61d8c37183e2f845e88bc9178a2f0c5d28b95171a2dc45b48b6516c62d645a98b4d16962d1c59a8b2d164e2c7458b8b0f15e22b6456a8ab5153a29e453a8a7314ba296c52b8a37143e27c44f489e513c6274c4e589c7136a26b44d38997131e25e44b6896b12b6253c49e892f123e23e447a88f311b6235c45e88b7113e21f443d885f107e1f843e887c90f8a1f0c3d887a90f4a1e8c3ca87930f1a1e2c3c387690eb21d3439c872d0e561c7438d870f0de21b6436a86b90d6a1acc34e869b0d2e19e432e863b0c3e17c42f485e50bc6174c2e585c70b6a16b42d385970b1e15e42b6856b0ab6153c29e852f0a3e13e427a84f309b6135c25e84b7093e11f423d845f087e0fc41f483e507c60f4c1e583c7076a0eb41d38397071e0de41b6836b06b60d3c19e832f063e0be417a82f305b60b5c15e82b7053e09f413d825f047e07e40fa81f303da07ac0f381db03ae073c0de81b7035e067c0be817b02de057c09f80fd01f603dc06f80bf00fdfc03f407e40fc41f843f047e04fc05f443e847d04fa05f243e447c84f905f143e247c44f885f0c3e147c24f845f063e0a7c12f819f02be037b40f641ec43d847ac0f541ea43d447a60f4a1e923d227a42f461e8a3d127a22f431e853d097a0cf415e543ca47944f285e4c3c947924f245e453c89790cf215e343c6478c4f185e2c3c5478a4f145e253c49788cf115e1c3c347864f0c5e163c2a7852f099e12bc237838f069e0cbc16782af04de073c0d7816f01dde03b907710ee09db03b507690ed11da13b417660eca1d913b187628ec49d88bb0c7614ec25d833b037590eb11d613ac17530ea51d493a917518ea25d433a8374d0e991d313a6174b0e951d293a517498e929d24ba46748ae90dd1c3a347464e8c5d163a29744ce88dd0e3a1a7432e859d0aba13741ce835d05ba0773c0e741ce439c47360e6a1cd139947324e631cc5398672e0e5a1cb2396272c2e561caa395272a2e531ca53949728ce515c9c39347264e4c5c96392a7252e499c91b91c7234e459c8ab913721ce435c85b90771d0e391c7138e171b0e351c6938d17194e325c6338c57170e2d1c5938b17158e2a5c5338a37138e269c4b38957126e239c46b88b710ee1e1c36386a70d2e171c2d3859709ce135c25b83c7074e0e5c17382d7056e079c0eb81b701edf01bd037906f10de11bc137816ec0dd41ba437446e84dd05b9837286e48dc89b90b7116e12dc15b81b6c16d42da61b4a36926d22da25b42b6836cc2d961b2a36526ca2d925b22b6436c70d8d1b1936316c52d895b11b6196c2ad84db06b60b6c0ed781ad835a86b48d689ad0b5926b14d619ab835686ac8d589ab0b5526a94d519a9c35346a64d4c5a96352a6a52d499a92b5236a26d42da83b4e16970d2d1a5934b16952d295a51b49a692cd24da45b48768f0d1d1a39347168d2d195a31b45a68acd14da25b4476878d0e9a1cb436686ad0b5a15b4276836d05da07b3e067a0cf219e233c26782ce519c6338666e0cda19b2336266c2cd619aa335266a2cd319a53349668ccd159a1b3346658cc9998ab30d660ecb8596c32d465a4cb45964b2c56586ca7194b3295651aca1d93c327464e4c9c5934b26564c6c97192d325964acc94d926b24b648ec8f191b3235645ac89d90eb217641ec7c18f431e463c4c7858e931ca638cc6d18d631a6632cc6398bc317462e4c5c58b6316a62d2c5958b1b15a62acc54d8a7314b628ec4f189b3135625cc4b5893b117621ec3e187a30f261e2c3a5872b0e361b4c359869b0cb618ec2f185b30b5615ac29d84f3097611ec1f183d307960dac1ad82f305b609ec0f981eb02f603ebf017d02f905f10be117c12f815ea0bd117a12f305e48bc8978c2f145e24bc457862f0a5e0cbc15781aec85d88bb09760aea85d48ba89750ae985d28ba49748ae8c5d14ba257432e855d06b96172a2e525ca2b9317252e455c86b8e171a2e325c62b8b17152e255c46b87170d2e195c2cb855709ae0e5c1ab82d703ade05ba0b7216e22db05b50b6916d12da15b30b6516c92d915b18b6296c4ad865b0ab5c16b22d625ab0b5496a62d4a5a8cb4e169a2d325a62b4b16952d265a4ab48d68e2d1a5a32b459689ad0e5a1ab42d683ace859c8b389670acd859a8b349668acca5992b319662acb45958b299652ac9c592cb2556472c8d590eb1e163a2c7258e2b1b16352c6558c6b17162d2c5958acb14d6272c4d5896b11d61e2c36586ab0b9616ac27583cb07560bac0f57c0af415e42bc45784af055d82ba85744ae615ca2b925722ae315c52b89570cae0d5b82b6456c4ad615aa2b5256a2ad315a52b46568aad0d59c2b345658aca95932b1c5634ac6558b2b15561cac35585ab0755d0ab915712ae155a4ab295632ac35570aad15592ab15558aaa55532aa35534aa59549aa8e5516aa1d53c2a7454e4a9c55362a6a54caa98d52d2a5654a6a939525aa475478a8e951caa36546aa8b9516aa2b544ea87950daa17541ea7c14f0a9d853a8a7494e8a9c9538aa6e14da29b25362a6a54d1a99c5334a6594caa993531aa62d4c3a97852e8a5c94b8a96552c6a5714ad295952aca54d4a6a94b528ea4f149d2939526ca4d5496a92b524ea47948ea91b522ea43d47c28f451e4a3c5474a8e551c6a36946b28d35196a31d45e28b6516aa2b5453a89e512ea23d43e287a50f2a1b5435a85e50b6a13d41f283d505ea07d3f027d04f909f113e127c14f609ea13d227a24f429e613ca27924f229e313c527894f0c9e153c1a7584e989d2939c272c4e549c65386a70b4dc29b6136a26d24da29b25362a6c34d709ad135926b14d529a95351a69c4d349a5934aa6934d1a9a2d343a65c4cb49965326a64b4c7898e931ca62d4c56987530da60f4be097a12f225e24bc297492e525c64b7096d12d925b14b5896a52d325a54b4696692cb25934b1c962d2c3a5784ad895a92ad254e4a7894e929ca52e4a5a94ad28da50f49f093d127924f149d29395271a4da49ac934d265a4c7497892d925aa4ad494e927924ba48f48f891e923ca46d48d6917922da44f487c90f5217a41f47e08fa11f223e247c28f611ea23d247a28f291e4a3c6478a8f0d1da23ac474c8e711cb2395471c8e351c3a37846d88da91ae235a46b28d391a6a34b46788cb918ea30f45f08bd117922f145d28b95171a2da45ac8b4d165a2c745788ad915aa2ad454e8a7914ba28f44f889e913ca26d44d6897912da24f447c88f5117a21f43f087d10f921f143d287950f1a1da43ac874d0e5a1c7437886d90daa1ad434e86790cba18f42f885e90bca16d42d685790ada14f427c84f5097a11f41f883e907ca0f641ea83cd076a0eb41ce837906da0d7419e82f905ea0b7415e827d03f207d40f681bd02fa03f

def famMask : Nat := 0x10000000000000001000000010001011600000000000000000000000000000116000000000000011600000116011616680000000000000000000000010001011000000001000101100001011601161660000000000000000000000116011606600000011601160660011616681668688000000000000000010000000000010104000000010001011600010104011616480000000000000116000000000116124800000116011616680116124816686880000000010001011000010104001414400001011601161660011616481468688000000116011606600116124814686880010016001600680016006800680080000000000000000001000000010001011600000001000101160001011600020228000000000000000200000002011602280000000201160228011602280228288000000001000000000001011600040440000101160004044001161668000808800000000200000000011602280448088001160228044808801660288008808000000000010001011600000000001010400001011601161668001010400020208000000002011602280000000010602080011602281648288010602080208080000001011600040440001010400040400001161628044848801060608000808000011602280448088010602080408080001600280048008000600080008000000000000000000000010000000100010116000000000001001400010014011614680000000000000116000001160116166800000000011614280116142816686880000000010001011000010116011616600001001401041440011614681648688000000116011606600010106010606080011614281648688010606080608080000000000100010116000101040116164800010014011614680110144016606880000001160004044801161248044848800116142804484880166068804880800000010002011602200116020814682880011600281648288016602880688080000116022804480880106020804080800016002800480080006000800080000000000000010001011600010116011616680000000001001400010014000200280000000002011602280116022814682880000000001600280016002800280080000001011600040440011612680448488001001400040040001600680008008000011602280448088010602080408080001600280048008000600080008000000000010116011606680010104010606080010014001600680010004000200080000116022804480880106020804080800016002800480080006000800080000000011602280448088010602080408080001600280048008000600080008000000016682880488080006080800080000000680080008000000080000000000000000000000000000000000000000000000100000000000000010000000100010116000000000000000000000000000001160000000000000116000001160116166800000000000000000000000100010110000000010001011000010116011616600000000000000000000001160116066000000116011606600116166816686880000000000000000100000000000101040000000100010116000101040116164800000000000001160000000001161248000001160116166801161248166868800000000100010110000101040014144000010116011616600116164814686880000001160116066001161248146868800100160016006800160068006800800000000000000000010000000100010116000000010001011600010116000202280000000000000002000000020116022800000002011602280116022802282880000000010000000000010116000404400001011600040440011616680008088000000002000000000116022804480880011602280448088016602880088080000000000100010116000000000010104000010116011616680010104000202080000000020116022800000000106020800116022816482880106020802080800000010116000404400010104000404000011616280448488010606080008080000116022804480880106020804080800016002800480080006000800080000000000000000000000100000001000101160000000000010014000100140116146800000000000001160000011601161668000000000116142801161428166868800000000100010110000101160116166000010014010414400116146816486880000001160116066000101060106060800116142816486880106060806080800000000001000101160001010401161648000100140116146801101440166068800000011600040448011612480448488001161428044848801660688048808000000100020116022001160208146828800116002816482880166028806880800001160228044808801060208040808000160028004800800060008000800000000000000100010116000101160116166800000000010014000100140002002800000000020116022801160228146828800000000016002800160028002800800000010116000404400116126804484880010014000400400016006800080080000116022804480880106020804080800016002800480080006000800080000000000101160116066800101040106060800100140016006800100040002000800001160228044808801060208040808000160028004800800060008000800000000116022804480880106020804080800016002800480080006000800080000000166828804880800060808000800000006800800080000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Attacker certificates: `cert v = (n, C)`, `n` entries of 19 bits packed into `C`. -/
def cert : Nat → Nat × Nat
  | 0 => (851, 0x17c012f040de041bc0456d006d240d9501b01cb5e006ba00d7201a948d51a1ea160d3c02a584949a1e925150781a0d8341a8a7c00ce8419b203303965072c81e88f8051b0923523468638968312b062531c3e01859450b18e0f80c09e580bcb00f99f8023e0817c082f8089c072b78016e802dc805a5223468468582cb0919342324a260d82c1a896072aa0e5503d09b091352226863495829298d165122c6343e028279502f2a03e6d038b74806e8815d086ba08d70a12e1225c125b818d7029ee0335b101b610b6c096d220da424b430b68516d063da0a5b40cb64c0ec8a2d9126b20cb61a12c2c3d84a7b058f6071ec0d2d6881ad0875a08eb24156441ac84558a06b120d6222ab40355806a980d5281aa4834d80a9a80d3484a68454b20a962252582a49894782e8b80d168ba1d03439068711508e5a0b514139e81e4502e79e2033c1167812ce8819d0493861670a2ce0c69c14b3819669814d1859a24f3429665224c946990cd30b1a60e34c165978052e4065a80cb1869628f2c31656124a8659494b2869650b2c9d01936052652a4c94c970392b19254a649c64934a92395246a648b4c896c90b5520f263d01c79018f0891e08e364246c438d2871a3122f05c5b018b49713a062720c4e23892d11239a2272c43c8885cd0f40a1e15c2e8285c870b88a1695c2968851cb096a21272c22e683a5506d260cb4c178982b5304f2607c5c0f4b81e57036aa06b640bc9816d901f2603d53d2017a204f4219e8233c28478488f0495e0633c0a7780cced009d880bb0857604ae9211d2123a1457418ee8295d032b950372606e4515c8933906570d08e129dc163b81c67034ada205b421b68236c904d9105b211362816c482d8889ad00b56016a602d4a05a920b3c0266c04cd4059a413342263c16c5c058b45b0e8161c82c38898472b078b60b50c139d81e4302e75f006bc4057822af0255d088ba09170c2ae0c65c14ab81956c812d3025a30ab449d6852aca44590ccb0b1960e32c16557202ad40558c32b1475618aab0915432aa4a55434aa85954e80a9b0253294a64a54b81a958c52a52a4e3149a5291ca52352a45a544b6285aa507929f00d3d01a79014f0869e08d2f05a5b014b49693a052720a4e2349696925a12473244e54879090b991f05a3d02478568ba091721a2e2245a568a5a11472a25a8449ca88b990e9521b49432d285e250ad4a13c941f1683d2d0795a0daa41ad882f2505b6207c940f55f021fe0237a088f404be4417c842f8882f090fe0a0bc0c2f80c7f0145d4813a14274244e8445cd013924572443e4845c580b8431f0687e0945c0b1f70246e025da20bb411764236c443d8487b051760636c063d620dac09754416a822d4887a908f51116a185d428ba848b50646a0a2d40c7a64174a82e9302d230ba4517489168946d0b0f9e01334416684ccd0479680f252364863c894590b1b1e0262c84c58898b09714a1e28c4c50c78960b1262624a2c458d8349705a360963c0f0f8168b01e45c888b909171222e2245c224b830f7051ad4445a828b4511688a2d092d9905b310b65806ca43d9441b250f6488ac8c2d90c7b214f63206c620d8a82b144562606c4a358925b11836228ac434584c1b070f60a8aa91254a84a94495248ea45254868a8c8951892a291544a8a88c950e06a1a0d4322a8549509929a2252943a51914a1a2932252624a4a834948a923252341a4591489928c32d1644a2c494548a8a53d1464a268344b1e893250d25a1951431a285a350ac8a14d14258e72244e4289c491388a27092cda019b1033611a6a82cd4459a48d3488e68a2cd0c69a0cd332066620cc8c198c873188e62c3cc54198a4b3130662544c4639868d3098e5c42cb8259688b2d09659834b2269624d2c2965832cac81958832aa0a55114a981952832a4965460ca8a294c872988e52c0ca54194a4b293065231ca3879468d28c8a51644a2a2944c7287064cc0c9541926452360646a0c8d2a916992270643c5485c18f1091aa123512469818d2471a29232c1464c88c95118e063164462a48b509168922c91c58a48b0cd1529629c0c52c68a54913496265444c6888f0f11b222354445a2879090f1121ca6438c4870cb0d62a1a62434a58658d0b60616a0c2cc18568d0ab221534429c184f0f09b221354425c184782f2221e4243c48878890f0891e0c3bc14675110ea0a1d2223a28874450e861dd092b99057310ae5805ca43b94417250ee4889c8c2b90c77214ee3205c620b8a8271444e2605c4a33892571182e2289c4343858770982e0e1dc1513522469508d2891a491b48a4690d0d1911a3123452268950d1191a1c0b434168644d0a91a1323344465908cb11194a1b28c4650d0c991193123258264a82c948992623246464682c8b2191323186562c88c58918a91314a7628c8c4d058963b126461a4ac32a1863430b4661590c29a184b1ae8845c890b90a171242e2285c28cb84956d00ad8815b08cb54156a22ad2465a446b451568632d06659902b310564a32c8c158c86b188d62c3ac54158a4ab130562542c4635868cb098d5e012b8825704aad10d5a12ab3065644cac4995852ab06555504aa8895492aa8a254c86a988d5292aa4635470ea8d1951912a2c854544a898d4cc0a954152644a34a945a4a87894f1089b211362226a844d4489a60534a1a69234d1889a29132c1264c44c95098e053164262a44b508968912c91a58a44b0cc9529529c0a52c64a54893495265424c6848f0e91b212354245a2479088f1111ca1a38c4470ca8d6091a62234a54658c8ad19156422a6844f0e89b211354223c1)
  | 1 => (721, 0x5f000ae4014924a83494a1c0913812170240eac6853894a70f4020f803f0007c100f8101da003a4826e400c924983492f8005d086af00150e0289c050b80a07553429a4a5347a008b2491629a1f00d038b78216f022de014ba40574402e8405d040b68056c402d842da485b482568616d0a05a0c0b412b61622c24bd81c8b01b15a052b20a56214ac1255814ead0055600aa60554a0aa921d5216a8529509529e0153600a6a054d20a9a0952c15a2e0145a0a83c3d03c8a05af3e00e78804f0459d08b3a04e70c04e1459c1813815664a44c85698391303625e014b90096a012c60258a04b0c5958252a51652c2ca0d593a012652a4ac5491ca91b012350244aac88d590b2b2135641e447c038f4011e40a3c21c78138d82b16c022d21c4b468879110b5a1e0ac2e1885b050b50e168dc2c9b858b70a54e146a42592849a906d020bc0413c981e2503a4a0729c0bc080f8100f59f00a3d2047a200f4201e8203c28478488ec401d842ba44074824e8615d0a03a0c07412ae1a11c2c4384977058ee0721c06c378036e804da051b20a362146c124d814dad00356006a604d4a09a921b521668528d09519e013360066a04cd2099a0932c1564b14c78018b803168260f14c0f21816baf1005e08aba2017409ae1805c28ab8301702aaca4459290b215961632c1c8581b0ae4015a802b18056280ac3155642aac4555824aa5155462aa5855498aa83554e802994a52b14a472946c028d40512aaa235542caa84d5507909f00d3d00279034f0869e04d360aa694c4bc0096c012d21a4b4c4879090b591f0123c1545c348b62916a622d1b453908a54d146aa25c844b24893550da0217804279283e2907a620f1241d248394d05e0207c0407adf021fe0237a088f220be4217c44178487f0505e0617c063f8095ec025d4813a14274244e8425cd013924572443e4825c580b8343f02c7dc091b44176822ec846d8887b090f60a2ec0c6d80abac41b54416a443d430ba851750896a0c8d320ba5417498169185d228ba444b44a368587d01ad9e01334416684ccd0259680f2523642c6c78098b213162262c12c52878a31312c1624c4c458d88353070960b46c0f0f80f23016b5c880b908171202e2205c287b848d70852e0c3dc146b822d70302e04bdc056b510169116d1405a115b320b66216cb0159500b290f65102c98059287b230b64502c88ad90c7b212b63202c62058a80b130b62502c48ad88c0b112b61a1ec26058387b058f60a5ec0cad7803ae8055c052b08954a14a8c2950e1ea1a354312a68874a50293095258aa4a874944e9229d2340a42a7483628f0151640a2c2544d028963d0e1ba16813a21672204e2409c22b3680e6c804d8809b08d354166a22cd3009a48d3460268a2cd1159a18d3415666404cc409948d3230263204c58098a8b3145662604c4559868d30b1a612b4c1559710b2d11659834b1169590b2b11655404a9859522b2a316544aca64094a8b294565262ca4559470128d0251894a2c69432b285564d80499859322b262564b804954592a2b2515649c049340926252465648aac90d691c252346a464c48c589169921e2a416c478828d4271a60a34a6469128d1251960231c0461928c1b11780e2d4045a138a70114b1a270dc478087c050f2121e224394c871890d62a1a62432c6861a90ad0214e64278084b9508f22116b421d883c3704b5a07c540f4c816b902b6203cd406d879100f2101e2403c44078428f061de0a33c11678180f025de02b3a88074500e8455cc82b988572c04e5401ca43b944072600e4a1dc8c2b91407222ae431dc84ab8c8071880e2a01c4c2b89407122ae2301c44ab84c07070ee0a5dc0cab70146d100da101b240364406c500d8901b08934a8069480d2851a3403464068c28d0e1da1a33431268580cd111964032c4065280ca30193403264064c24c950d9289b24c0648a6c8d01916032153641b0c59018b09313406258ec3a01872030e1b61680c2b0183602e4405c480b84556d01ad9005b100b61196a82ad4455a600b491968c02d1455a22ab4319682aacc8059880b230163202c58058a8ab145562602c4555868cb095960aaab8855688aacc19588b2aa805530aaa455544aaa64054a8aa9455522aaa38054680a8c4951642a195542aaa6c014cc2a99155312aa5c014aa2a9515528aaa4e0149a0293125232aa4555486b28e1251a34a3261462c28b4c50f14a0b613c4226c804d8809aa01352026a134d3049a4493460268924cb009930131c0262c04c324983612d4025a134a70094b19274024e4049c3692b0123c0246c0479088f1111ca6238c446b148d3111963230d445d008b901166022b404558089e011360223c8445ac887610f0da12d6416b882b6103cd206d8)
  | 2 => (890, 0x2f800de080bc02370246ba0054291a492341a467c00cf1009d0233640261c04c1a0943412268241d0481b58d42d1a0ce2d80c4b11895230b0ce0f803f0007c100f8081e9003c28170340dd001a148b06915f000ba08d6d002c1a051340a168141d0281b54d06696c012548a4a334586687c0340d2de025ba40374402e8435c286b842370616e0905c0a0b68036c402d840db020b490369046d0c35a09db0b0f61246c1c458297b0351602e2b40c56414ac42958246b019d5a01aac0154c06a940d5211a942d4f0169b0053501a69034d08e9a0d52c14a486945c068b40d1611a0f13416a2825bcf0259d1033a09670c04e1259c22338282701acda019a6013461668904d0a5994233261a64934c9169912d30676605b4bc01972012d40258c34a92c951292a0d650cbca0b893a0126c024c94c958c92719246a645c048b209126b222d643c4485a990b2f20e5e415b47c038f4071e4063c11c781c8d8291a446344a45a1689c3112e062591c4a3b89267122d221c8c42b487a070f08e1e0ac2e1885a4b0b25212d4425918496b074820bc4c15a981f1303c460748c0e3381b4101e8203cec05b77c028f4401e8433c22078422f0619e0903c0a07812ced011d8803b08076040e9211d2123a0ae72240e2281c342384a770710e0a9dc14bb80b86f006dc805b40a364146c428d8245b019b5a016ac00d4c05a942352116942cd0e25a153b3c0066c00cd4059a42334246682ac92a9924a3243463c00c5c018b45b078960d4ec16a1825baf1005e04aba2017409ae1805c24ab8281701aad9005a600b460168902d0a55950cb28996508ac9265914cb0e1961532c0b655848aa4a15452aa8355494aa8a8150d42a0b853600a64a54a902938952352a2e014590289355116aa0e59415b27c004f4069e40d3c12278134d42c9a4b13452a5e014b42c9386525c4a4b2c49636926a12499a48b64875090e45215b23e0047a008f0ad169622ca544b50892d50e902178042b5283e25079620f1141d22838cd06d0207a040b6a682e0c15b942b426868492d0835a0c1b515168286d842da883b60f0681a2d01e1a02cb4f8111e8223d012f9105f210be2217c243f8287f030be029fc04af6013ea409d0a27a111f4213e6809c922b921272413e2c09c1a1f8253ee028da20bb221b6111ec187d824bb045760546b106d604baa2175412ea423d4447a861f5092ea115d414ba80d74c82e9505d260da4617489369115d130ba2497448ae8895d0b0fa0e1f40cae80b5cf0099a213341666813cb40992a13251264a13c9247922932252e4387c8549902d31e0262c84c584b8b04f12c3e24a5c1c278349703c3e05a8c096b72202e2405c226b822d6a202d4105a425b450168882d092da115b4141680d6cc82d9885b2c0365402ca43d9300b250f64882c8c2d9120b222b6429ec84ad8c80b150162882c4c2d8920b122b62282c44ad8687b094f60a82c0cad7803ae4035c052b089d5223a924151852a29054389a864750c4ea119d4133a81714985292c552525a4a27478068b1051520a294f4386e86904e4209c4413621a6a82cd2269a22b3320265434ca269914d3188262c04c52098a2b3129661934c3169854d308da609b4b8859704b2d09659834b2269624d2c45a5852cb036959032b096560ecaa80954412a606548eca8a094c41296065292ca5159494b290d651c04a3269462d28a82511b4a1369330b264564c4ac970092a41254564993493169246d24656489b490b591c2723606469648d1c9193122c72454c48a389132b212e23c40c69818d2591960231c0461988c171178062d4245a248b259162922a52c53898a549142d22690449ac88f01116a2225ac43a9883710f80e1e40c358a8694b0b606168ec278083c37052d6079640d3c8197101ae1e4403c4807822cea201d4143a41474500e88a1d0c3ba1257422ae825dd01ab99057310ae5805ca803948772600e4a1dc913b91857222ae429dc84ab8c8071500e28a1c4c2b89257122ae2255c2c3b84977032adc051b4403682e6c900d90b9b1403622e6c222d4891a54034a2e69246d22a1a3403462468c22d1495a2543432368626d08cda099b40b865900cb0b9960a3268064c48c985192c3b252564a22c58918b08b152a6294ec3a01871730e1b61a4ac32a172142e2285c22cb62196a82ad2265a22ab320164c32c9165912cb188d62c02c52558a22b12a161932c3165846cb0659609b2bc0357200ae2015c12ab5005684aacc1959132b1805624cac4595852ab03655500aa8a15311aa5255486aa8e0151932a3165446ca84d94e80299855322aa62554b802958052a22a4c99498b292365232aa44d9485aa8e1151a58a2c65454c28a3850f12a12e13c4226c804d85c9b04d354026a2e4d3029a4453448a65804c95098e013154261914c17096a112d122592c4b1489529529c4a52a44a16893a01271724d254995092a9123c0246a848b50912d520dc23c80478268d6011a52a2e8045c5c8b86d13c0226a843c36852d5069e20cb840f3281ae0f01c1c23838270702e0d81d1a83834870688e0d09a9923a3226a642d4c51c189353116a612e0c0da9703b2d070590e0b11c161382c176548d0a89a950b529470524d4a45a9463428a6a512d4a199941b525870498d0929a9163422a6a452d4871c10d352196a416d4781e0e8381c870388e0709c0e0bc1a478344d4685e0ca3819270322e0631a0c5351897030cd8615e0b83a168782c8d8589b0b0bc158702a8e0549c0a63414a6a292f0519b0a2bc13468264d44c5a0963412a6a252d0499b092b41236a238d0469c08cb41167022ad044da886b40e1761b0e0351c069380c97018ae030dc05a340b26a162d02a5a852b40a36a138e0269a84cb50967012ad024da846b808b6a10ee01a5e02e3805a7009ae012dc01e3403a6a072d00b5a015b501e7003ad006da807b8)
  | 3 => (890, 0x2f800de040bc02370146da00db100b482365402c1a058160af00150946930bd2432a2e0341c468328ca16090ac120d8240bac6851894a30b0ca0f803f0007c080f8081e9003c24176800e9089cb00381606f000d094592193170060ca2c18c960b02896050ac0a0d8140baa4a514586487c0340b2de025ba40374402e8235c246b842370516e0905c060b604b69106d212da140b424b68446d0305a035b2c0364c02c8a2d9120b20cb61846c2a3d8527b0a2f6115ec0aed8077ad02959062b10a56051ac06556802ab00d5301aa48354846a30bd3c02a6c054d4069a115341aa582949446922a51617a1c3141d0683915063ba0a65411d281a8d02749f0033c4027820cf0209d0833a04670a34e05d9928d3214661a44c256982d1301e25e00cb90096a012c51e52954a4549486b2855a503c49d009329525c024a94c934a922d322d2244b4c895690e8121c82429ac8475906ad209da3e02c7a008f2031e1063c114781c8d8291a0d22d80c5a418b42312d2624b44487687a050f08a1e0ac2e1885a4b0b15214b442951850eb074820da4c196981e9303c460728c0e3281ac102d8205aec09767c028f4401e8233c22078422f0519e0903c060780acec401d812ba44074824e8501d092ba0607406ae5401c9803914072240e4195c323b862770c22e149dc233b8347704cee01ddba01372016d028d9051b10a360516c064d6801ab00b53016a488d4845a30bb4349684cccf0019b013350266848cd049930bb252a648cac78058b0bb0e1960e92c1ca9838db056860a64c11dd81b430351604eebe01178802f0405e040ba11174122e06e5a240b291164332c46058690b0999612b2c07855848aa19552942a4655486aa898150b42a07853240a5c014a94a9349522d2a1d01439028535508eaa0d59413b27c004f4009e4053c22278244f02a9a1b1342a268344bc0096c012d25a4b49494cc925a1243b23e0047a008f0ad169522c65452d08a1d50e9021b40432d283d25079520f1141ca2838c906b020b60412ea605d4a13a13434248e8381e0613b0a474142ec225d441bb078340d0e8129d01e1a02c74f8091e80a3c882f8447f0445e051bc092f8115f00d1d804ba90274249e8445d084b9a0272444e4855c904b8b0270865e0c89c1893830970522e08c9c0d1b813270074dc091b80976882ed045d908db111761236c145d80cdb015758836b025d5045a91175212ea222d428da8497508aea065d406ba64174a82e9306d228ba449b488ae8946d0a8ba1497428ae8455d068da0557403ae7804cd0999a093340965a04c948d9219b1e0262c44c584b8b04b14a362865c1c258349705a360968c10eb72102e2205c227b822f6a082d11059905b288f6489ec88ad8c40b144162502c49058915b10cb6191ec313d8467b064f60c5ec133d8237b026f5d00ab900d7014ac2255488aa50a54920a8a4150d26a19154312a8465504caa03c53441a528149506929552340a42b1481e28f00d1865a2c89458928a9551464a269344992883a50d20a1681425a2843ad056aa06d3405e27412ce4409c8413890271104e1259c22b38182701acda019b2013611a6a82cd4459a6013491a69104d1459a2413445668334d055998813291a64334c64098c413151662904c515988c13115661304c1559704b2d1165a12cb3069644d2c49a588b4b0659606d2b1065612cac1d954412a5065492ca915950cb2a0d653204a62094a832947652304a3409464d28c5a51304a2369426d26c024c904991592a8b254564a2ac93269262d248da48aac9136920eb2384a46a0c8d2a91a3523162443c4871a90cb1218e242aac6a148d2991a496348945e018b441164822c3344e1b89a410f80a1e20c394c870cb0b506168ec2b4083c37061d6079540d3a818f1029e1e4203c4407822eea0a1d1143a1177320ae511dc913b911571880e2889c4a03892571222e21a1c2a3b8517708aee0c9dc18bb8237702aee04ddb80a368406d05cd9101b217362406c45cd8445a91234a4069448d2845a492b486868c80d18b9a2913446868644d0c49a11934132680f0cd111962032c2e65824ca50194343264064c5cc95059288b245164680c89a190a8b2078630cac59118b123152a628c8c4d2589323107461c80c38b98692b0c6861680c29a184b43087560cc8c05e1740a2e4405c850b890171142e1465c24ab8455702b2e0355b402b64016c232d5055a88ab4c0169232d2265a28ab445568332d05559880b2519642b2c64058c50b15156292ac515588aab05555e012b9005704aad4015a202b4255660cac89958a02b1265622cac195581b2aa225524aaa0d553202a62854680a8c99518b2a2365426ca74014d802994053222a55154a8aa94555264ca4c59491b291555226ca41d54708a8d2a51692a21e1438ca865850c709b101361726c144d4809a891350a269464d24a9a4452d1225a114b25896199272024e2e49c3693495263423c40478248e5011c32a2e4045c5c8b86d15a022a6843c36861d5069d20c78416b2829e0f01c1c23838270701e0d81d1a83834870688e0d09c1a07a32474644d4c83d18a343126a621e0c31c18538308f060cdcc13d1703b2d070590e0b11c161382c0f6548d0a89a9507529468524d4a43a9463828a6a511d4a19914175260f44b0e0943c1263824a70489e090bc1187522c68454d48a3a11274222ea438e0869a90c75214f0425d4839c1067420aea40de0781e0e8381c870388e0709a8d23c1a26a341d4643c0c63818a6a311d460ba8b83a168782c8d8589b0b07a158702a8d0549a8a87a14c70294e0519b0a27a13468264d44c3a0963412a6a251d0499b09274122ea238d0469c08c74114e821ce0433a085750d8701a8d0349a85a340b26a161d4271c04d35098ea125d41c3d02e3805a700a9e014bc01e3403a6a071d00d3a0197501e70039d006ba80b78)
  | 4 => (977, 0x3f000be0036d002d84059480ae023492468b40d06929f0013c1026c204bc00941c124b024870488e0909c120b823428c5a41894a70f8021e1142c3283d0107901f0403e0407c040f4801da00384a070580e0381b808b342062d04c1a898348af800590c0b0b0160702a86054940a83814870288e0509c0a0b813c1025a43494c6929451e15a2ca0458c08b0c90f10106b2094e7e031783416c0c5d118ba13174072e4a43c59058b10f16115e081bc0837808af008dd201ba10174102e108db020b490f69046d0605a095b2c0164a02c862d90a0b20c161a1ec254d8491b0595603a6c06d56818ac8315885ab048d6051ac06556806ab00d5281aa48354846a508d4611a85375096e9e0153600a69034d08a9a0952c15a486547802825bd02d8a01f13c08274234e8119c181381566d004d2409a18b3428268304ca46990d33214661664c0e9981b92e2025c104b440968412c31a58504b0609584b2a1b252554a0dd93c03272024e20498cd930c1253364a5048ca0918c122b1a4530488d690d8f21a82426bc82da901f31f00e3d00478418f0451e04e360ac68338bc01121da216c440f88783b0b86a164dc2c5b851b10a1d6126c424b5841f1078ae0f0d41ca0838c106b060d30416c182d4103a6a072dc0e32815bb023da036ec04f7805ecf8045e8403d0407850ef0919e1103c0a0780c0ec201d8103a48774880e9095d0603a0ae740c0e5801ca403928072440e4301c8503906071140e1a1dc153b78036e804dc805b40ab64156c42cd8245b028b60326b400d5801a941352436a422d0a9da148b4266684a2cf0019b003348266824c92a992493246064864c78018b11304b7605d0c0b5d807c2f0405e040ba20174232e8255c180b828170372da005b080b490169102d0c05a140b418165232c460584ccaf0015c102b42056180ac28158302ac2555140a918151502a26053c02a68814c502986052c40a52814a30292c052540a4981465028c6051580a29814360286a0501f29f0013d00278434f0269a2813436268534d066978012d11a4876485d090b59207c23e00451d08a1d51274224b5445c0883e10f45a1e4b43c32872810e3021ac0434c085b010b5020eaa41d22839b10728a0e32415dc823d50377204f5405ec682dcc15b980f62856e509d89a19124ba22c6440be0703b0c276181ee283e0487a888f6109ee20be03c198687c0b46610be01e1d82cba058f60a3e0127c01e3b01d74039ec057c006f8f810ff011bd0447a025f210be2217c24478287f014fe0257b00975209e850fd091ba11174212e6815c922b9221f2422e4825c580b8431f04a8e0591b81237012ed045d9091b111761236c066d80abac09b5442ea825d488ba909751116a0c8d414ba8197501969885d288ba488b4863690a5d20cba3223462468868d0951a0b23406b6780bcd1059a1333411e6812cb407921a32251642c8c78178b04b146462868c4991892a31163620d6c3c17861970a52e12c6c1d1583933071560e12c1951831a3056460a68c11d9821d70364606a8c09d5812d70174e02d6c01f172202e4205c480b888170a1ee1235c226b81817029ee04bdc066b80ad6a202d4105a445b484b68a02d1105a0a0b40cb680d6cc42d9440b244164256c64058c40b150162882c460588a0b112b62196c260582a0b052f602debc01d7402ae4035488aa119540b7a80ed4d106930952453a41b1481d68c31d1640a2c414584a8a5551460a259344982883ad0e1ba10eb3a2167412ce4409c8413890271104e0a59c0c1380d66c404d4459a4413415666404cc40991813190263104c4c09894b31182622acc260984ad301da59134b036959032b106560ecaa80954412a30654504a8959506b2990253104a4c1948c129156521aca2c6945412898251194a0b5940eb26a024d10498a09312b259024b1049460928ab24a82493049232921ad242d6483ac8e8a91c99238aa470948cc09193523172443e484ba8f1031a84e3449460d88c16b16a022d1045a138b141161b22a51452c98a541142d6270dc44b5879030f1061c60c386c869830d2aa1960c30d6845ad063b20c3ac14ea8296b04ba6096b410f981975031f2053e406ba79100f2101e2403c44078422f0301e04bbc05675100ea0a1d2093a28074450e825dd01ab988572880e4255c64038c4071500e28a1c46038891710d0e1301c24bb8297701aee02ddb440368406d05cd9201b2203642e6c500d8901b1173522969500d2901a51734a1169150d21a1a3403464068c5cd1845a2543446868580d08c9a05bb407666894cb201962032c2e65824ca30194343268064c80c98b99309324c0648a2c8b019134320d7640eac61958b203161162954c51a98964b1269620eac3a01872030e2e61c36c32a1863430ac0614d0c23b9843ab06c0609dcba04d72202e4285c480b88a1702b2e0355b100b5115682aacc8059880b2301642b2c64058c50b130162542c451584acb0359603b2b88056880ac899581b2aa8055450aa0d553202a6285486aa8b2151192a0b5540eaa72014e2029a8053180a62454b20294c0528a2a48c9486b290b5520eaa3a254724a8e2a51c22a21f1425d282d94f1169b201362026c2e4d8269aa01352026a2e4d4269a3013448a64c04c95098b013154260d64c16a96a012d08a58ac4b0d8952952964a52a94a16a93a01272024e2e49c36932a1263424ac0491dc91b012354244ee4896a8f2011e2023c12471808e1b11a60234aa4658c8c359174022e4045c5c8b86d156022a6844d8089aa1116b218ec430ea853a90a5aa12e9425ac843e5076020cee41974831f1056ca0a7c40db281ae8f01c1c23838170701e0d81d1a83834870688e0d03d1923a3216a641e8c51c188b5310f0612e0b81d968382c870588e0b05d9607b2a476542d4a83a94a382916a521d4a31c144b5288ea503d4983d12c38250f0498e0923a92278241f6461d48a5a91475224f4443d4871c10cb5218ea429e0847a904f51e0783a0e0721c0e2381c178348f0685e0d075190f0318e0625c0c475170742d0f0591b0b0bc160f42b0e0551c0a8b5150f4298e0525e0a47514578289e84d1d098b5130f4258f04a5e0947512578249e8471c08cb8118f0229e8435e070bb0d8701a8e0345a864b80c570183ec2c5a858750a96a14af0287a84e380996a131d4247a846b8089ea0e1e81a5e030fa05c700a9e0135c022f80396a071d40d3d018f502d78053d4097d00cf5)
  | 5 => (1120, 0x903c0fc00140f05f001bc10178102f008dd100ba10174102da00db100b610160702bc00d7401ae0235a046b208d4851a8923503469a08d2c14a4923474028ac0d1491a0b23413467c00cf1009e0813070254904a86094a412928250d34a167941c1282ca5039c994092b012472640ecc78118d8291a1462e80459418b0a3125462468c3d01878370b2461628c2c3283b03075060e88c0d9181aa30278204ec405e080bb1007d9f0103d1007a100f4101d8103a42072902e1605c0e0380e06f000dd001b808b48566892ed03459e003348164922c74018ac13149760b52c16458268b04b25e040ba0816c20ac94158380b03815c102b420550c0a92815070291c052340a45813e00278414d0a2974012ca1a5856492d2925452468a4873478448b0c90ec021d4043a408368106b0209e840bd0807d840fc009f600befe031f82c4704c7e0925b031b48c369146d039392523246364853c59058b10f161161d09c1b158352f04e4605c8bc0457061ee0a35c120b82237031ae048dc051b60476921ed220da423b48296861ad0a05a126b422368302d04eda060b406765406ca40d9187b22816431ec83058587b092360682c0cbd80e6b01af58246b028d6032ab20356206ac20d5501aa90355106a888d5091aa0a352446a448d4511a88a350646a0a8d3c02a6a034d2069a1152511a48a3490ca8a8951451a1a374324a862c509c0a0b8f416a6825dd01d8a01f13c08a7440ce8469d0453a05270c04e1469c24f3844670604e0a09c0bb380ca6c80cd8419a3013451a68634d0a09928d3214660b04c156981cd3035a5e014b900971032e0925a804b441968492c61a58a3cb0c69614d2c19e56124a89195065291465219ca197942ad283764e80c91a09232d2458248ab4896c912b3216aa42ccc80f88f8071e4063c20c78228d2231a2463419c59138b1231346e264c44c538938d125a6243dc45c0883b1103e21e1142d2a852d10a546146c4287884b5109646126c424b8841f1074ae0e4941c5383393065a60ae4c15a9823ad036aa06b640d3b81977031ee04be408f880b75013e1f043be0467c028f061de0a33c1207818cf0281e048bc060780a2ed009d8803b0807490ee8501d0933a0c07414ee8181d019b950072300e4501c890390c7720c0e12b9c248b81a7701aeda051b20a360916c0a2d80c9ac80358806b086d5401aa41354406a222d4245a828b4949690c0d1625a2503350166844cd049960db24aa64864c72098e25b14ce61b12c3525869030d1261940c3249863030c5b61380c23a182e4b04ea603aec03e17c01af1005e080ba11970c02e1275c180b828170332e0325b200b460168a02d1205a18cb428164372c851582ccb035958602b0a6560ceab09154942a83254a50a90cd50d42a16854178a81e94e80a994053240a56014a902896c50b54a03e13c80a78234f0269b06d3436268334b9169710d2c6724d8949a92934812689a4ca049936931812629a49c9491d8917012274241d6481f08f42d1e0da2d2a459548b1b114b4228e8450f0896a11274224b8441f0874490e4921c5343380865a50ae0215a9423ac834ed065da0c7b412f8823e102dd204f83416e606dcc07c1343224974454c88a5b908f620b74413dc703b0c176181f0286d850bb0a0f81236e245d844bc085b80f0661a1f02c9985876092f8123d8227b83c3b059740b1ec147c024f803a76065e40adc80dba01af9f0223e0247a088f4051e4427c843f8882f0911e061fc05178097ec031d2213a42474488e8889d044ba04a74054e6815c922b922272422e4825c540b8a43f1444e1911c312384a1f08c8e10c7c128b806c6e048dc051b442768236c848d8887b051b6031ec056d620dac09b54416a822d4887a908f50c3ea146d4245a844b50646a0a2d40c7a80cb4c84e9509d2245a444b44a4e8589d01b19e02f34426684ccd0479a04f2c81e5884cb08d93223262464863c8b05913232251640d8c78178b06f14a3628c8c50c78961f1264624a2c41ad865270ac4e10d4c1a558346b064c60c58c12c782567046c60876c0b4581667026c604b7c03b1803d2e4445c848b891171122e053dc066b51016a082d05059909b311365106c89059119b214f64266c640d8c41b130362526c49058919b118362282c44cd8866b09836129ec05bd6118a930352526a49054589a8a8351482a099540b4a80e94d10694a05258aa4a834948a90ac520d8a40e9472068e20d1949a31834618e8aa0d1520a29834528a8a3051159a21b3441d286c4d0d49a1a414258e84acd08d9a10ed3910272104e0609b103354266a24cd1209a2333419a682cccc81998833230664334c58998a8331482628ccc4c19894f31182622ccc0769624d2c45a581b4ac81958832b07654c0ca9419523b2a30654504a58194a83294765260ca46094383284ca4cc0c992093233262664aa0c952092a33251664899490d99216f241da46c0c8d4191a552346a464c48c589138322376443c485c1909bb212e23c40c69818d2991a48e32c0461988c1b1182d22e40c5c418b303164822c60c58a08b0c7156262a60c54a28a33314366285a44d8989a931348222d144599889b3112de1e40c3c41872990e3061c31c358a869830d28a186b42d8185a830b47614e0c25c1843b1065660c6cc187682b33053660a5bc10f481b8303375e4443c84878910f1121e088ba88075050e9111d2093a18774224e825dcc84b988972882e4465c853b909971902e3105c4c0b894971254e2445c460b88a271122e21a1c260b81917016eda201b4203682e6c900d9101b2173611169900d3101a4c0b492369222d2301a4523489168a82d1489a288b44c0688c8d1145a0c8b415168264d02d1a03a3344a65900cb10196173294065180ca1a192c3b254164a44c9445926032464648a2c8545906bb207463292c63258c333154162a44c54458a53b1464628a2c4545886cb107461980c258d84acb08d9610ecba2117409ae4405c850b85197089ae0565b102b54256a24ad1195a0ccb41656640acc4159182b162562a0ac52c58a22b130562542c463588a2b0545603b2bc0257200ae2015a802b44056300ac50158932b1165606caa2895231aa13253302a64454c48a954152a22a514548c8a915152264a4365485ba907651a54a21e1425c2788b4d9009b1013617269814d28c9a48d3488a68c04d1489a24532c0264c04c95098645306b260b44b3029648d2c88a58a44b122961992ac4a54c94a94e94645286ca50b4499809168922cca44d94896e8f2011e2023940471808e1b11ac0234c0469548c3590caca18d9430ec856650a6ca14b7421e8780e0e09c1c0b8380f06c0e8d41c1a43834270681e8c89d190ba320f4624e0c45a18878309705c0ecb41c164382c270582ecb03d9513b2a176541eca49c148b4290f0514e0a25c1447428376505eca07d9307a258704a1e0929c12474242f0483ec8c3b11474222f6443ec869c10cb8218f0425e080fd8f03c1d070390e0709c0e0bc1a278342f0683e0c87818a70312e0623a0b83a168782c4d8585e0b07a158702a4e0545a0a87a14a70292f0523a0993a13168261d04a9e094b4128e8243d0469c08cb4118e8223d0427a070bb0d8701a4e0345a064b80c370183ec2c5a054b70a376143ec269c04cb8098f0116e020fd8387a069780c3e8169c0297804b70087e00e5a01c74031e8053d008fd80cf4)
  | 6 => (1091, 0xfc00140f05f002bc02370146d8805b081b604168246c0d057801ae4015c046b409d2832a452f482ca8d8051381a252f40e468168d02b29f003381466c204b900963012868248e2c91a0903d5207563c09c6a118d0a3129461d8043922870650a4ca145941b808368306c8205a8c09e0807c1007d5f0203c24076200ec201d8103a0a572502e0e09c0d0378006e400dc045ad00342926506ac8a5d905931b0062704c4a5d81d3b0391605a2c0ac974202c86058580b058160702b82255244a86815070291a04f4009e089341924a51476008e4ad1c1aa29a5452d48a4c91459228734370086c8105e020b60413c080f8100fa881f5d818ba461740e3e4a43c360580f1ef042de041bc04b74806e8805d080ba0877090ee0a2dc120b80c16861ed0a05a125b422368316d052da032b260164a0ac8c3d9120b214f64182c1c3d8292b038f6065ec072d80d7b016f58852b04956051ac06556806a980d5281aa48354846a50dd429ba84a34e40e9c40d3822a66014ca06991053111a61294c0ca948ed2894a4325483528588d0a91a14694268281e4d03a7a036f403e278804f0419e0413a106740a4e1809c28f3830269224d0c59a1413419e65224c948990d33214661a44c2cc984a73072260b44c0e9981b9301e65c40cb822962812c4825862cb0a59524b2a24654194a195942c128396506aca0b593605265324c90493809232b2458244b64895990793203e23d01c79028f0831e08a341dc5b0b8b4831686e25a4c4968890f110f22216c440f8873050e50e1c89c389d856270aa521519c29a5852d50a54e146a4287b84741086d6107c41b1383523068ce0cd04196a8279304e8208dac0bc9816d902b6e053dc097c811f100f66017c3e0877c04af8051e900bd1007a100f410de143bc14578240f0281e0303c0537430ee8501d092ba0c074124e8181d0193930072300e4481c853b90607058ee0a49c0e0380e77016eda051b10a360926c0a2d80c9a980b52826a482d4845a50db42a7684a2ce4019c403382266600cca0999103311166124cc0c99495328a564714c8a9d8d40b1a226255cc2e25859530b1161522c28ed84d0303ca605cec06dd807c2f8035e200bc11178102e8255c300b851d70602e0a05c0cab81456c222d2445a240b431568502d06759488b25216428ac348584a6b0721606e2c07957200ac6015892ab0c05614aaa19554192a1605416aa6c094c902938052380a458144b6283c9501f09e4093c21a78134d4369a2813436268534b6169690d2d11a5a1b49692929b124b4248784879090ba1216c240f8475048e8891c5722b8a456548ac4d154da2a33451ca88e811170221b5441f086d2d0d88a1a9143466866810cb5213c942752846d505ada0adb414f6825f1047c203d9405f0682e0c0db980f72856e4a2d0915b912b72076e40bdc703a0c0f716264286d4507a891b7112f01e0ec343e05a33094f610be01c99838b4052e60a3d00d9d813b9016f800fe7e043fc048f4111e80a3c884f9087f1105e0a0bc0c3f80c7f0145e025fb00975209e850fd0913a11174212e5111ca0a3914472222e4225c8263901971302e250fc488b854170a22e1247c228b8431f0387e058fc0a8b814bf00b4dc091b80976882ed045d9091b090f60a2ec063d80abac42b5812ea882d5045a888b50c56a145d4245a844b50646a0a2d40c7a80cb4c84e9302d228ba448b488968949d01af9e02f34416684ccd04b9a04b2d01e4863c85918e4331c4263825c55058a88b14c162943c52478a44b1462628a2c51258a18f141ae2387c458f88a8b10c9620d4c41698648f09c4e10b4c16998258f043ae02d7c01e972202e4205c287b844970852e0c3dc117b81817029ee04bda888b505168a22d1145a065b321366226c91159140b22336431ec84cd8a82b144562606c4a05892ab123362302c45158899b10cb60b1ec15156112aa44552482a1c3d4341a864550c4aa11954132a816f501d294c552940a525548e2a91a052322a4625488ca90a9d2132a40e946a0a8d115192aa31454618e89a051322a262544b06895151260a2465444ca885d51074a171542d02859550963a1275422ea843ace8859d04b3890271104e1259c22b3829670304e0359b403364026c404d3009a4413460268a2cd1209a22b3415664604c260982ab2cc2a59154b11a960cb2c0ea55414aa22953032a506548eca8c1951452a19651c54a3409464528c4a5163ca2a2944c1288ca50e0ca15594265281d64cc0c99199313324d0249914931292465245564899490d792175241d645a6489c1911bb221e2416c478828d3051a5323492c69128d12518e0230c9460d88c16b16a022d10459208b1411618e29c0452c18a541142d61d4143a22871830e28a1c31c338a865830ca8a18cd430d4861750ae2a15a042b2a853830a64a11e0c239a845af08aea10eec193a83175061d609cd412d782575043d1e4403c84078448f0845e0c3bc11178180f025dd4443a82874510e88a1d0893990973112e4889c8a0391197218ee4265c54138a2271302e2501c4953891171180e2289c448b886870544e0645c06bb68806d080da0b9b140362406c45cd8449a914b4a8069480d28b9a492b48a8690d0d0e1da1a0b432268624d0b01a1323423268264d02dda03a32a8065450ca60994a03291265180ca24994373234064644c8c4991603226464464c864990a8b2132641a8c81d18c95318aa630cac4d018991313126258ec499189193113262174c41d185a030ac061544c29b984b1b093a611dcc22e9843aae8845d026b890171142e1255c226b80d56d00ad9005b100b4c016911ad1805a28ab4455682aac8c0584c6b05455c412b30a56454ac501588d2b06556074aaa0955112a8a254714a8d0151912a31254590a8a895131aa23254264a81d54cc0a994053222a624549a02932252624a48c948c8a915152264a435d485d2907551692a21e1416c2788b4d5009a9013517269824d2869a4953489268c04d12498e013160262a84c32498351305aa5a804b258962b12c36253804a59294aa5285aa4ac0491dc8e6091ca023912471808e2491c32a338a4658e8caa918c9230d4461748ad01156022aa2454dc88f0511cd222d744574864e90c5d218754273484b5d095d210f43c070708d0e09c1c0b8380f06c0e8d41c1a23834270681e8c91d1913a32174641e8c51a1893831168621e0c15a1703b2d070588e0b09c160bb2c0f6548eca89a950b52a0ea528e0a49a948b5290ea50cc8a13a141b5282ea503d49c1d1323a262764c2ec983d12a38252704a1e891991227424376485d4907d91a3a2326a462d48c3a91332224e8446d488ba910f52167042ad0853d109b5212ea423d480fa8f03c1d070388e0709a8e0bc1a478344d4685e0d075190f0309d060ba8b83a164742c2f0583d0aa34152702a2d0543d0a33214568289d050ba89a3413274262d04c3a0933212568249d048ba890f4114e8223d0417a070bb0d4701a4d4345a862b80c36a183ec2c9a858b50b0ea14af028da850f5092ea123d420fa83a3a070f40cae818dd830fa056700aad0153d029b50477008be810fd81ab4034e8066d40cba818f4025e8047d4057a009f5)
  | 7 => (1091, 0xfc00140f05f003bc02370246da00da091b29015d006b90057011ac8254d04a9308d2491a0d233c4027820cf0209c0a3305825a804b140942c12471648b0481ec903ab190ce312b460738ae0114d06292b44351885a3109ce1b804352286867094ca1239c178182e8105c8203c8c05e0807c1007d5f0403c28074900e1281c160381a0701c0dd001b900370116ac00d094d9b003342264866c1a4578802f0405e040b81956920ac343582c0ad0895291aa160541c0a4581321aa62564c0e695c0129a1a5256486cc90d452168a427346e008d4a91a1aa25aa44aca894c912592247342e8085c8103e0207a040bc080f8100fa881f5f018bc1a0b48a2e81c6c2e0580f1af040de045bc04b74806e8805d082ba08170a0ae0c2dc120b81416c402d840db020b490369052d0c35a140b418164a12c862d90a6b20c161a12c2c4584a9b092360e22c16558292b0391606a2c074d80dab017358852b048d6053ac06755806a980d5281aa48354846a30dd4291a84b74d80a9a81d3481a6845490ee8b85d1681a2c3741e2682d4504b8a079140b62807c4e1809c28d384967088ce0c59c0cb380ce69804d2439a28d3448268504d0669868d3094e60e34c156981cb3035a603b4b441968472c60258904b0c5960cb294965228ca43394341285565072ca0d5940eb25c0e4ac549520926812468248aac85aa90b3320f26407c475028e8831d08a3980472418e4411c446382a470338ca3b1915230a9c60d488e2311946231a445608879310d9a20bb440f886b050d50e1a894345d84e25099521319425aa84b2509596126a424bb846c1085d6107c4171282ca3058ca0ad5415608279304d8208bac07c980f5501b6e035dc05ba809f100f66017c3e0467c04af8051e900bd1007a104f4101e1233c18578240f0281e0493c06076804ec401d8423b0207484ae8619d0a03a0c07414ae8245d0303948472508e4481c862b90a6720c0e1a11c2c43849170710e0a49c0e4380da70172d9051b10a360916c0a6d80cda980b52816a486d4845a30db4291684cccd4099a413341264c36c92a992493246062e16c5a098b113161b60f12c1aa982d4304b860790c0ba1816c300f85c300b85197092ae0c05c140b814d7019ad3005a280b448168502d0665858cb094d60e02c0e6580ecad40158a02b12556180ac1955252aa43354340a81d54b81a952052680a470148d0285aa50792a03e13a80274404e8469cc013921a72204e2229c14d3819a652c4c8ca98d313133256414ac46949b923a4a472b48e2291945231da45604879890b9920bb240f846c868d8891a372274b44e5489c49132da2632449ca88d81117022175441f085e2d0b88a165142c64856a90ab0213c9426d2845d503cda06db40d76816e9027c203d9405f0682d0c07b1427626874492e88b19106ba205f0381e060bb0c0f616266285d4507a8917610b70191d0313b05276086ec10bd81a990347404b64093d00b9d0137900f7400fe7e0447c046f4111e8097c882f9085f0911e0a0bc0c2f80a2f012bd804fa904f4284e848dd088fa109f340ae4915c910f9212f2413e2c05c128b81646e048dc051b442768236c443d8487b051b60636c063d80adac42b5812ea443d4847a888b50c2ea14cd4245a844b50646a0a2d40c7a80cb4a84e9302d230ba448b488968589d01ad99123321466248cc4479844b302c66033ca6079491b2911e4643c8c479148b225164463c868d90b1b2131e4256c80e98d42b1a2263425c4c878988f12c162543c4a458944f1262624a2c48c78914f121ae2346c458d8898f10a9e20d4c40e98548b09a4e1074c0f158168b025ae02d6c01e971202e2205c246b844970852e0a35c116b81817019ae02b5a445b484b68a02d1105a125b422b68282d032da035b2c0365402ca2059300b244164616c8a059120b222b64256c260582a0b032b5844ea911d4520a870350d1aa191d4313a8467504cea05a54076a68874962a92a1d2525a4a274914e91a052153a41b1481d68b2051620a2a414528a8a3051340a258344982883ace4489c8513892271144e0a59aa13351266911cd1809a2333431a682ccc64398c473160262a0cc52c98a33313026252cc463988b330b1a6131cb30a964552c46a5852cb03a94c872988e52c0ca54194a3b293065252ca4639470128d3251914a3129458d28a825131ca232943832865650994a0b592a83254664a2cc93809264524c4a491949195922652435a485ac907c90f1521706426ec84b8905b11960232a64652c8c70118d323191c63138c4671864a3099c60b48ac871588e2a96454a28a8c714e022991c53138a58314a822931c52338a267142d2283e4478088e9911cb222d14453c8896b111f21b21c3623869830d28a1a31c334c865830c98e18ae430d4860f909e0213a64272c84b830954e11e0c235c845ad089f210eec153c8296b051f209ae412d6824f9043d1e2403c44078448f0845e0a33c11178180f0159d2223a41274500e88a1d092ba1127406ae5805ca803944072600e4889c8c2b91407222ae4255c260382a270322d9201b2203642e6c500d8901b117361136a452d1a01a3203462e68a4ad12a1a234343816868cd0c8da189b42c068548d08cda099b40b4680eccd12993403264064c5cc960992a1b252564a26c93019229b234064580c89a190a9b20d4640eac59018a95314aa628d4c4d018964b1269620eac1b0182772e4485c850b892171142e1135aa12b51256911ad1805a232b4319682cac64358c46b160162a0ac52c58a22b130162542c463588a2b098d60a8ac0d656886acc2959152b18056234ac295581d2a64354c46a918d51c02a34c54644a8c4951642a2a2544c6a88c950992a0b552b00a55054a88a945152700a4c8949892923252322a45454899290d65216aa41f143c4a84b8505b0999013314265804ca869944d3260264ae4c8a698e013191a63134c58098a913119a61914c2a6984cd306a260b44aa58952952a36253804a64694c4d2963252a44a466944cd285a2507c48f0091b0123572466348b44914f12277244b5488f88d6011aa1a3513469808d2951a29a334c4658c8c9b118a9a30d4460f889e011360226ae44cc688f0511ae222d6444f8854f10a5aa147c426b884b59093e210f43c070708d0e09c1c0b8380f06c0e8d21c1a2383426a681e8c91d191353216a641e8c25c182b43036a5c0ecb21c162382c270582ecb03d9523b2a26a542d4a83a9463828a6a512d4a23a9433328568506d4a0ba940f5260f4498e0929a92475244f0485d4907d915352296a451d4893d11175221ea416d4827a901f51e078390e0711c0e1381c178348f0689e0d0bc1a0f8318d0629c0c4b8188e8309d05a1e0b23a161782c1e8531a0a53814978291d051990a2b4144e8286d44b1a0953c12968251d04999092b4124e8246d4487a086b4109e820bd03a1e0723c0e2761c2ec383d866380ca70192f03199862b40c36a185ec307d8563c0aa6a152d42a3a853330a568146d428ba850f508e7011af0233a045b508aea113d420fa8363c069780c9e818bd830fb04e7009af0133a02575046f008bf010fd816b402ce8056d40aba814f4025e8047d4037a005f5)
  | 8 => (1003, 0xa0782f4005e400bc40178406f0095c300b4a014b04a924950781a0d2340b4674804a0d1903cb207563609c685389683129462168c2d2285865083d607c040f40803eafa001f2003e2007c200f8201f0203e02278500f0901d2403a420701c0cb08992513078160d22ba10174102c0e055844a838144b0285a0507809b08d3431a4b41494a28b489161920f20407c0807d4f01912c3224964207d4361986873fc009e900bd04276202e5805c920b83416e802dc089a831744a2e8585d03959b00f3421e4a43c5a058b08b0781603c6bc10378106f0115ca01b8c0370a06e120dc211b830170502e0905ac02b4c0169206d2115a412b430f68502d0905a0c5b412b61a06c2c3d8497b07016071ec0d0580e5b01af5a052b20a56214ac12358146b01954b01a942351c06a308d4291a84a34b40a938052582a4865483528785d0e1ba0b45412de81e0d00f99d8073a8027420ce8229d0273860270a34e1209c18b381566520cc946990ad30d0260e34c160981cb3035a56114ac12952412948250d04a160941cb23c26469048b40912d92255643c0485aa90b2b20f26416d480f98da071ac0234a1c68338c1a913c2e270dc4963890ed10f06207cc2f0b85c350b46e164a42c54852c70a54e146a4287584b450964a126a424b581e4103c4a0748c0e5181b410358205e0c0b60815bb025d6047a407c180f4101b7602dac04f4807ad00bd1f008bca0078c00f0c01e0c03c1407824cf029de0333ac0075040e9801d2803a22074300e8501d0903a0c07414ae8181c4903886070d0ee1601c253b83807058ee0701c0d0368236d028d9089b20a362226c428d8245b028b603269600d1c01a148b425165a00c9c0192493243261e16c38898708b0d2060d54c16a9825bb03c9605cec0b5d807caec005d400ba40172102e2205c300b850170902e0c05c140b819565232c940590ccb148162502c3405858cb070160b02a920550caa94815252aa2c054340a85814784a8d2051680a1e01407ca6d004d6009a14d3419a4f0b49c4693845269024a6c492d8921d921e4a42e6485ac903e51785a2e2245c248b2951632a296c451ca8a1d512d5224e54496a88b81107d20f8041e8083c4506d020d604178082db104f620975411ea81f0103d5205ea40b6a813d501eb202f638264702d0e03a1a43234168612dcc07b968332c864588c88719106ba205ee3a0cc703a0c876181ec2b0c8507a8897610b6e138cc253e042f605c640b4ec165a02c74052e60a3d012d9024f401e7602df003dd003f9f8409f041be043fc046f420be8097c482f8882f090fe0a0bc0c2f80c7f0145e0257b401f6402ec025d2813a30274302e8509d0913a11174212e4c05c940b9221f2422e4825c380b8431f04a2e058fb84177012ec846d8a0bb110f6121ec145d818db018f602aeac02d520baa20b54116a505d4887a908f51816a222d430ba851750916a112d4145a818f501968d0ad01ad9a80f348166882cd0479a04b2701e4863c894590b1b170162c84c58898b04b14a1e28c4c50c78960b1262624a2c458d88353070960d2ac16998258f043ae078ac0b45812d7016b600f4b920172202e4205c500b890171102e1125c116b81817029ee04bdc066b80ad6a402d4405a820b488b68c02d1405a220b422b68282d032da035b1c0363402c64058c40b160162a02c51058981b128162482c48ad88c0b114162256c432d84c0b094f60b1ec15058297b032b602deb481d6502ac6035844aa49054520a870350d06a19154312a8465504caa05a54074a52814984a92a0d2522a4a274914e91a052153a40e94348285a050963a10eb3a21672804e4409c84138c0271204e2209c22b3829670304e03599c033340266404cc40991813219a63804c64098c413160262a0cc52098a2b313026252cc460988ab30b1a61304c256982ab301da57014ad01959032b10655804aa80954412a60654a0ca915951832a282544aca8659506b29c0253204a62094b0329506528aca4c19494b29182522aca4359470128d0251914a3129458d28a8251304a232943832865650aaca1329416b281d6470948d8191a832346a464d48c5c9138322376443e485c1909bb212ea3509c69818d2471a44a3449465808c7011864a305a44d2088f011168a225ac2d8185a830ad0214e0c278084b8308f06116b421dd81c77034ea065d40c7c816b9029f204f64079a80d75017aa01f4bc90079100f2101e2803c48078880f0891e108bc11178180f025de02b3a90075100e9111d2093a30074500e8449d04bba03571c02e3401c64038c4071600e2a01c5113898171280e2445c460388a271122e1301c24bb82a27052ee0645c06bb80b76d800da801b481b68806d080d9801b281364806c880d8c05b140362406c222d3801a54034a4069448d2845a491b48a4690dcd1a01a3203462468c22d1489a2573446468702d0d05a1913431268580d0a91a1323423268264d02d1a03a32e0065900cb10196093294065180ca1b993403264064c48c984992c13254164a44c9445926032464648a2c8d01916032264642a2c8351903a30e8061c80c32b9863730b4061580c29b984b1b08ee610eac1b0182772e8845d026b940172202e3005c480b844d702b2e03559c02b340166402cc4059180b215963802c64058c46b160162a0ac51158980b118d6228ac263584acb0545606b2c07655c04aac0155402aa2255144aa0d553802a64054c46a918d521aaa38054680a8c8951892a2a2544c6a88c950992a0b5540eaa3845443e284ba505b29b801364026c404d8269aa01352026a244d4269a60534a1a69234d2229a3013452268914cb00993013257263804c58098a9130c8a60d44c16893a01272024cae498dc92b0124772478048d8091ab922d1244ee4896a8ba01172022b40455808a9b913c0226c044d5c88f05116b20e9b41cb6838ed069d20cba418f882d65056ca0a7c40f3281b65035d1c23435074688e8d09a9a07a31468624d4c45a1887a30568606d4b09d960bb2c0f6528d0a49a948b4290ea518d0a29a944b5288e850cc8a15a142742836a505d4a07a9287a24c68494d4923a12274242ea483ec869a90cb5218ea429e884ba908f520b6a413d480fa8e43c1c478384d4705e0c63418a6a312f0623a0c274182ea2a8d0549a8a8b4150f4298d0529a8a4bc148e828cc8515a0a2741436a285d4471a08d3a11968231d0453a088f410d68213d0417a06a340d26a1a2d0325e062b40c36a183ec269a84cb5098ea125d4247a846bc08b6a113d420fa82a7a04d7808be810fd80eb401ce8036d406ba80cf4015e8027d4037a005f5)
  | 9 => (890, 0x2ec005d400ba04174046c248d0692a0965321464e8048c32903c1207462529c487383e010748a069940cb2818e700f81ec003d4007a040f4045e0503c0607094ae038186193069260964b2195607028d20512c0a168140f024c33494a6921cd0f8021d20407c1f400b40e2dd202ba2057420ae821dc811b882370496e0505c094b80c170152e01ad9c01b2a056520aca12d9412b224164296c83058c12b0b0f61296c0e3d81a5b01cb6035ec05ad5a00aac0154c06a940d5241aa423520cea21954291a84a34708a8b8051681a286543862861dd0787a0b4540f22816bd00f49b8033640e6c21cd8259b0273448268504d065998273251a6432cc1c6982cb30396606b4c07593825265324c904958a92a412472a48d04916091a4b225b244aac887590b5521656425ac83c8901f11708a2d8045a418b06713862261dc4b46892c710f22216b440f483c35070ee0da04196382f010568a09e540f1281d250394e071940da281ac702f0205b040973811e901f0203d0405b2809e900f46017b3d2047a204f4209e821bc82479022f1091e208bc28478488f0495e0493c0537806ae7001ca81394827284ae5045c890390a5720c0e3095c4303868470924e0b1dc0e0381a57016ad6801ac11b56006a844d4c05a940b52416a422d20cda21934291684a2c78098e113170062d04c52898a1930e1260f14c1a9d82d4303c8605cec0b5d807a2dc005b204b610d6c12ad8115a240b42816832acc2559488b214d62502c2c658380b0595603aa9d0053240a548148e0291a0522c0a30e1443aa84b550790a03e12f01a5c234b6009690d2c31a583349c2692d2d2533249684879090b99216b240f443c24870ed0da02196c42f00856a909e520f8041e8083ca9071920daa41ad8834d5065aa0c754178082d8104f620973411ea81f0103d0205ea40b64813d501e8a02f63a068702d0e03a194323096e603dc835a102f41b066321d8607b0897510b6a207d4253a042f4f810ff011be0127c014f2805e4417c842f9022f1105e208bc243f8282f030be031fc05178095ea409d208fa21174284e8489d088ba10974032e2c05c508b8612f0863e0d0fc128b8163ed803da20bb41176811ec846d8887b108f6121ec145d818db018f602ae9905d2a0ba4c0b48c2e9145d2245a444b481968c12d128da161f406b65a03cb04793097252364863c894590b1b070960d25c187182d1b04b1e0875c0f0f8168b025ae03c8c05ad803d2e4405c840b904b71202e2205c425b850f7091ae1125c214b830f7051ae08b5c0c0b320b66216cc12d9602b288164c02c943d9220b230b64502c88ad90c7b212b640d6c64058c40b184b62a02c51058981b128162496c48ad88c0b114162256c432d8835b0d0f61302c1c3d82c7b054160a5ec0cad5823aa8455488aa81a54a14a924751852a29154381a868350c8aa18954232a8265502d2a03a51e02a30c7459028b1051612a2a454528a8a3051340a258344982883a50d25a16814258e843acda039b101354166a22cd4259a6013491a69104d1809a28b3445668634d0559a06b3320266204cc259948d3230263204c62098b01315066292cc515989813129662304c4559886b30d1a61634c260984ad305564d80499819322b262564c1ac970092a83254564a2ac94359270124d02499149312924652465648aac9132921ad242d6483ac8e1291b0323506468ec8c9d918bb22d3244e0c88dd90f1521706426ec82d88bc0716a022d1045a138b247162822c31c54a28a70114b062950450b489a4b11e0222d1444b5830eb052d6096b410f481f1503d32079540b5c815b1029e204f64079a80db101ae202f5401f879100f2101e2403c44078448f0851e0c3bc14678222f0301cc82b98857304ae5809ca20393007250ee4889c8c2b91407222ae431dc84ab903571900e3101c60938a8071444e2605c4a03892571222e2301c451388917106ae161dc2603838770544e0a5dc0c8b80d76a448d40d1a612b4a8069480d2891a50a3492369148d21b9a3403464068c48d1851a291344ae688c8d0e05a1a0b432268624d0b01a1523426468464d04c9a05a34074630cac59018b123161262a44c519189a0312c7624c8c41d1874030e4061c5cc3495865730c6e61680c2b01853430963611dcc21d58360304ee5b406b62016a82ad4455a84ab4c0169232d2235a300b4515688aad0c65a0aab40d566402cc4059826b251964602c64058c46b160162a0ac52558a22b13016231ac4515886ab0d196131ac256582a2b03594e0929b0053302a65014c88a98915306aa5c014ac02954152a22a51454a1aa938052680a4c8949892923252322a45454899290d65216aa41d5470928b4c50f14a0b612d4025a244b4269648d2c52254a54a70094b192952250b449d0093901271724d254995c931b92560248ee48f0091b012354245a2489dc912d50c3aa14b5425ac843d1078da0e9b41cb682d71056c20a7840f3481b61035c201f839070710e0e11a1c1383306a648e8c89a990b5320f4630e0c51a1893531168621e8c15a181b52b06a550d4a91a151352a16a541d4a61a94a342926a522d0a43a9463428a6a512d4a23a1433228568509d0a0da94175281ea470d48c3a9163422a6a452d48a3a11274222ea443d4871c10d352196a431d4853c10975211ea416d4827a901f51a86a348f0689a8d0bc1a0ea330e0631a0c53518978311d0613a0c17513868268d04c9a898b4130e8258d04a9a894b4128e824cc8495a092741236a245d4487a08e3411a70232d0463a08a74111e821ad0427a082f40b86a168d02c9a858b40b0ea152d4295a051b50a1ea138e0269a84cb5098ea125d4247a846b808b6a113d420fa81e3403a6a072d00e3a01a74032ea063d00b5a015b5029e804bd008fa80f3801d68039d006da80d75019e802de0057a009f500f7001bd002fa803f8)
  | 10 => (924, 0xb70016c802d820db011b4123681469248d0781a0d2340b465c20ca851941a32650248e2c81e0903a30f4021619c2a56850e7096820f8041b4182f0102d460568c05e077000ec801d8203b02076022e8181c163380e064940c69058b40b0a5160d22c0b455432aa0e051680a258142d0283c0503c08f0891619a2a53450e687c010da020b6040bc1ec013d0427a044f018dc920b81626a844d418ba07171429db401b62036c206d811da814b490369046d1095a185b428b6831ed0305a033b340164c06c940d9246b242564502c862d9060b0b0f61246c16358291b038f60682c073580d7a78054d8029a80d3481a68454d04a960a52858a4b05490ca9128d20d4a348345c068b40d1611a24a343846852dd05a8a096f40f06807a4bc01974012e4065c11cb81396a012c60258a04b0c5960cb2a1965419ca1a0942cb28396503ac9d00936012563249a0491a0922c122d1a452c4896c912ad221da43c4485a990b2f20f26416b480f8878450f0761d20c3943870b90d60a170c42d25859290b15214b1c2951851a909646126a424b5841e9078460e9041a5b832c7056a609e0c0f8981e2303a460728c0da081ac102f0605b1c0a76812e7023d203e0407a080f3b016ca027ac03d1805e8ed011d880bb08475088ea081d4093a48474848e8911d1103a2127428ae8301d052ba091740ace80cdcd003930372502e4919c908b914072240e4319c83338a46710c0e1a11c253b82917038ce0681c06b33c0067086cd8019a80b348266844cd0499920b2860650a6c924992193225163c02c5c0189673125161c22c298183c4b06a760b50c12dd81e4302e9601e8ae8015c80ab84657046ae04958a02b0c0560caab09155232a8335494aa8b0150d02a165540eaa6c014ca02992052a40a4d0148e0291a0522c0a2961443b282d6501f08f80d1e8023a43470dc8e14d1709a2d2b4594a8b195153022968451ca896a11272a24b5445c0883d10f08a1d20434b6865b10bc0215a94279283e0107a4a0f2041ca28368106b020bc9416ac82b59053b209ec412e6823d903e0207a040b64813d501f7203d1405ec6c0d0d05a1a07432464641d0c07b134322496841ad0817a0b833160e82a1d4507a8897510b6a207d41e1a03874059680b1d0147a024f4f404be8057c90179105f210be411bc44178846f090fe0a0bc0c2f80a2f012bcd0139421f2443e4845c904f912272053e2c09c4913852370863e0d0fc128b5c02eb106d608bac09754416a822d5027a910f5211ea243d4445a861750a2ea122d4225a828b5031ea055d4065a64174a82e9302d230ba4517489169112d20aba251b442b68587d01ad8f0131c2262c84c58898b0971609e2a46c52878a3131431e2582c49898928b1163620d4c1c278349705a360a58c12c7821db03c3e05a2c096b80f23016b600f4b51016a11ad4105a445b484b68a02d1235a220b424b68456d05059905b310b6611acb00d9500b290f65102c91059185b224164456c853d9095b20ad63202c62058a80b148d62882c50a58981b128d62482c48ad88c0b114162256c43358856b0d0f61302c253d8387b054160656c05bd3843a68834c906982a52943a4c2949506929152513a48a748d0690a9d2074a3c034618e8b2051620a2a414528a8a3051341a258344982883a50d20a168d4258e843b4b8859688b2d09659834b2469644d2c49a588b4b0a5960ad2c0da5640cac419584b2b07655404aa46954412a84e54c0ca9419524b2a4565460ca8a09512b2990253104a58194a8329496528aca4c19494b29182522aca4359470128d1a51914a3129458d28a8251304a256944652870650caca15594265282d64d09c998193241264564c4ac985692e01255064a9049515928ab24e02499149312924ad248ca48cac9155922652435a485ac907691c272360646a0c8d2c91a3923262462c489c1911bb21706426ec84b887c070f2061e20c38c1870c70d3061a51432c1861a90b60616a0c2d1d8568d0a70613c0425c18478308b5a10ec418768296b04b5a087a40f4c81e59038ee069e40cb8818f1027b2036c406b8807d3007e1d4403a44474828e8a01d0c3ba12574224e6415cc42b984672c02e5401ca43b944072444e4615c88ab90a77212ae4159c64038c4071500e2889c508b89817128ce2495c488b88c071144e2245c42b3858770980e125dc1c3b82a270322e02dd9a223305465900cb101961732c1465480ca50d94603268064c80c9891930a3258264a82c94899288b24c0648c8c914591a0b22c0644c8c8545906a32074630ccc59018b123161162a44c529d8a3231341624c8c41d1874030e4061c5cc3495865430c686168cc2b0184b1b08ee610ecc1b0182772bc0357100ad4015a202b4255660cac91959132b1805624cac4595852ab0565606caaa0155112aa135524aaa28953202a62354a4aa918d521aaa3805468ca8c8951892a2a2544c6a895951192a1325416aa74014d08a998153222a62454c2b2970052b00a55054a88a945152700a4c8949892925652464a464548a8a9132521aca42d5483b28e1151a58a1e25425c23c80478808f04d1ca1a38c046b008d3011a52a32c6461a88ba01172022e2e4568c8ab0113c0226c044d5088f05116b218764296a84b59087a20f1b41d36838ed069e20cb8418f081e65036c206b8403f06a0e0d21c1a2383426a644d4c85a98a343126a622d0c43c184b830568606d4983d92c38250f0498d0929a92474244e8485d4907d9187522c68454d48a5a91474224e8445d4887a90e3821a6a432d4863a90a78212ea423d482da904f5203ea2d0f0591b0b136161782b0e0551a0a93515168298d0529a8a4bc148e828cc8515a0a2741436a285d44d1a0993513168261d04b1a0953512968251d04999092b4124e8246d448ba890f411c68234e0465a08c74114e8223d0435a084f4105e80d2f0187d82e3805a700a9e014bc026b804b7008be010fc01e3403a6a072d00e3a01a74032ea063d00b5a015b5029e804bd008fa80f3801d68039d006da80d75019e802de0057a009f500f7001bd002fa803f8)
  | 11 => (757, 0x57800ae8015c802b880d7081ae0835c082b808d6091ac0a3492468348d01e08d0a31294620f043d00863810b0ca14b0425a0843d5083d60f80411e5813c10178201f0401f56f000dd001b900371016e100dc101b8103701166840c92818348b05a0603c09e081343024a51492c0907811e1122c32443c087c0108f2a09e040bc080f8100faf6082ec087d808b9241700e4cd08790393107256814ac82958852b0c2d6145ac24b580caad0055600aa60554a0aa921d5211aa24154282a83054291a84a350682a0b053c02a6c014d4069a40d3423a68254c5029862d3060a58294961e9219521c7a42c1483768b8051681a22c144396870c50787a0b51412de81e4502d7a01f31f00e3d00479018f0831e08a3c09c71808e18b1c282360a469468d0671871a30d0460dd8b6011690628d0450e589c3112d1a24b4448768879110b5a207cc3c228783b0e5361ac6c30e585c310b496164a42c54852a30a352143ac2591849a9092d610e8c1e1a83a4106d020cb4c178082b5304f2a0788c0e9181ca3038ca06d040d608178102d8204bac08f580f8101e8202dac04f5807ad00bd9b40a364146c428d8615b0a2b61256c14ad8245b032b60516c064d6801ab00353026a504d490da908b51206a140d4181a148b425168340d05819e003360066a02cd2119a093314066180cc18192493243264380c8581907731e0162e00c5a098a9031160621cac386583c4b06a76096ec0f218173b02d7601f29f0013d00279014f0889e04d38c0270c04e1409a14d3419a61c04c340983b92f00a5b004b4869648128d0250e549c3292d252533248764879090b99216b240f947c048f40118e0230e545c348b4a91652a2c65452d08a395143aa25a8449ca892d51170220fa43c32874810da02196942f00856a509e520f8941e9283ca90788a0e9141ca2838c906d020d604178082d8104baa08f540f8081e8102daa04f5407ac80bd8b81a160b42c0e84d0c8925a120f420d6840bd03c19868740c1e8129d0217a03c34059680b1d0147a024f4ee009d804ba90274284e8489d088ba10974122e8149d01939a0272443e4849c904b90a1f20c8e40c9c580b883270865e0d0fc129f8163e7804cd1059a093340966182cc191982932d01e50a4c948d9219b2252e42c6c78098c313164262c44c584b8b04b14a3628c4c50cb8961f1262624a5c458d88723106b60e12c1a4b82d1b04b460875c0f0f816a3025ae03c8c05ad807a3007c56112aa44552852a49054614a8a4150e1ea1a354322a8625508caa099540b7a80ed4d10694a052612a4a83494969289d2453a46814854e903ad1e01a30cb459028b1051612a2a414529e8a3051340a258f44982883ad0d20a1681425a2843ac78818d4271a6063492c69128d1251960231c0461928c16b178062d4045a208b427164822c50458668a94b14e022963452a08a16b1348223c0445a88896b0f80a1e40c3c41871830e1961a60c34a58658d0c35a16c0c2d4185a3b0ad0214e0c278084b8308f22116b418758296b04b5a087cc0f8a81e9903caa069d40cb8818f102d72056c40a7880f3501b62035c368806d080da0b9b240364406c85cd8a01b1203622e6c222d8301a91234a8069480d2891a508b492569148d21a1a3403464068c48d1845a292b44a8688c8d0e1da1a33432268624d0b01a1523426468464d04c9a077340b7680eccd111964032c406585ccb04994a0328c0650d0c9a0193203262464c24c961d92a0b252564a22c930192323245164680c8b01913232151641aec81d58c32b164062c48c58458a53b146462680c4b1d89323107561d00c3901871730d2561950c31a185a030ac0614d0c25a184773087560d80c13b93c4226c804d8809b0b93609a6a804d4809a8913509a69814d28c9a4953488a68c04d1489a24532c0264c04c95098e013160262a44c32298359305aa5a804b448968452c52258664a94a94e012963252a44a16a93a01272024e2e49a4a932a1263424ac0491dc91e012360246a848b50913b9225aa3c80478808f0491ca0238c0470ca8d6011a60234a54658c8c359174022e4045c5c8ad01156022a6844f0089b011354223c8445ac861d50a5aa12d6421f2834e9065c20c78416b282b61053c2079940db081ae0b41c164382c470584e0a91a151352a16a541d4a51a1493529168521d4a31a145352896a511d0a199142b4284e8506d4a0ba940f5260f44b0e0943c1263424a6a491d0913a12175230ea458d08a9a914b5228e8449d088ba910f521c70434d4865a90c75214f0425d4847a905b5209ea407d4385e06c380d4681a4d4345a064b80c568186d42d1a059350b168161d42a5a852b40a36a143d4271c04d350996a131d424ba848f508d70116d4227a841f5070f40d2f0187d02e3805a700a9e014bc026b804b7008be010fc01e3403a6a072d00e3a01a74032ea063d00b5a015b5029e804bd008fa80f3801d68039d006da80d75019e802de0057a009f500f7001bd002fa803f8)
  | 12 => (924, 0x9e8013c8027840cf0119c123381465a40ca491941a32560248e2c81e0903a31a14625a0c4a51885a30f40216194296084d2f092ca0f8041b4082f030278203c8c06d15e800bc80178402f0205e022b828161632c0e05494aa838144b02878050b40a0f0140f0268604b48295a052528a4691485a28f0891619226924496487c010bc0209e040f41bc01370426e044d818da92135062e81c5cd08790b1312494f8019e2033c10678114e8419d023390527109ce1859c28b3831a70504e0329ac0134c066943cd2419a427346026862cd0a09928d3214661634c2519838d3058260734c0d6978032e4025b004b501968452d04a58c04b1409618b2c2965252ca4329434b285825072ca0b593a012652a4b8049380923412458245a448969912ad21e1e434c485aa90b2f212de41e4c82d7901f11f00e3d00479018f0831e08a3c09c6c148d2871a0ce324c462918c1a916c062d20c5a118ad0314a462708c4968890ed11a6e21e0c40f4878450f0761ca1c368186b050d26a170c42d25859290b15214a8c28d4850eb0968a12c8c24d4841e9078460e904196982d370568a09e0c0f4981e2303a460728c0da081ac102f0205b040b5d812e7023d603e0c07a280d6f016ca027a403d1805e8be0117880af0445d088ba09172422e4205c826b8a1171102e2135c30ab8301704bae0655c0a2b80c96b002d3025a50eb49056908ad1805a240b431968532ca44590ccb1a1d62502c2515838cb0581606b2b60056a02ad21d5a112b41256300ac3015852aac24550caa9a1d52192a2c05434aa8581505aa992052e00a56014a902938052380a468148b0286985096ea0b5d407c27c004f4009e4053c21a78234f0269d2093940a68534d066992813249262914bc0296c0129672529149c2292d25253324968490ec91a8121e4242e9481e88f8091e80236824695c8d249170922d2a4594a8b19514b4228e5450ea89a8112d4224e5445c0883d10f08a1d2043680865a50b4da15aa4279283e2507a020f2041d228368106b020bc0416c0825cd047aa07c940f2e81b5d035ba05ea40b64813dd01f7203d1405ee3c0d0705a0e0741a464342d0607b0b43216168292d4507a8897510b6a207d43c1986874094e810bd01e1a034b4059680b1d0147a024f4dc04bb80576901ed105da10db411764236c487d8887b090f60a2ec063d80abad01758836b085d604baa20b54116a443d4847a904b51416a222d430ba851750916a112d4145a82575031ea032d320ba5417498169185d228ba448b488969095d128da161f424be80d7cf0099a20b3411e6812cc90598a13304965a04ca5099291b2431e4687c89458f0131a4262c84c58898b097160962943c51898a18f1343e2582c49898928b1163e20d4c1c258349705a360963c10eb81e1f034c605a2c096f80f23016be00f49d10b3a0967243ce4409c84138a1e71204e2209c24b3845670304da019b201362026c234d5059a90f3511669104d1459a24134456684bcd0669a0ab3320266204ca46991813219a6343cc64098c413185262c3cc54198a413145662604c4a79892f31182622acc346984c130556603b4b8859704b2d11659834b2879644d2c49a588b4b097960cb2c0da5640cac419584b2b07655404aa20953032a5065492ca915951832a282544aca8659506b29a1e53204a62094c252960652a0ca52594a2b2930652304a4559470f28d0251914a3129458f28a82514bca260944652870650caca15594265281d64d804998193241264564c4ac961292a83254824a8ac9497928ab24d024991493129252f248ca48cac9155922652435e485bc907591c252360646a0c8d2a91a3523262462c489c1911bb221e242e0c84dd8f1031d20a3940c70948d4291a6063491c69128d1251960a31c0c61928c169178062d4045a208b241162822c31c54a28a70314b062950450b489a4111e1e22d1444b787c050f2061e20c38c1870c70d3061a51432c1861a90b60616a0c2d1d856810a70613c3c25c18478308b5e10ec418758296f04b5e087a40f8a81e55038ee069d40cb8818f102b62053c405ea807d3007e174422e8145c880b890170a32e1255c226b68056c802d8805b08cb54156a43ad4455a446b4515688aad0975a0ccb415566402cc405928cb2301642b2c64058c46b184562c3ac54158a4ab144562602c497588c6b114561a32c263582a2b01d95e012b90057100ae0955a202b3065650eac89958a02b1265622cac25d5832ab03655500aa8895492aa8a25506aa99015311aa61254a4aa918d51c3aa34054644a8c4951512a297544c6a88c950992a07553a00a6c014cc0a994053222a62454b08a954152a22a525d4a28a934052644a4c49494ba923252322a45454899290d75216ea41d54708a8d2a51692a21e13c42270944d9009b101361726c144d5009a901351226a144d3029a50d3491a69114d1809a2913448a66804cb049930131c0a62c04c54898645306a260b44b500968912d08a59234b148961992a53a53814a548942d1274024e4049c5c93495265424c6849580923b923c3a46c048b44913b9225ba3c80478808f0491ca0238c0470ca8d6091a60232c7461a88ba01172022e2e456808ab0115342278744d8088f05116ba18754296e84b5d087a20f1b41cb6838ed069d20cb8418f082d65056c20a78403f03a0e0721c0e2381c26a344d4683a8c87818c68314d4625c0c474184e8305d45c1d0b2361626c2c1e8561c0aa341526a2a2d0543d0a63414a6a291d051990a2b4144e8286d450ba89a341326a262d04c3a0963412a6a252d04a3a0933212568249d048da89175121e8238d0469c08cb4118e8229d0447a086b4109e820bd0385d86c380d4681a4d4345a064b80c568186d4307d85a340b26a162d02c3a854b50a568146d4287a84e3809a6a132d4263a84975091ea11ae022da844f5083ea0e1e8187d02e3805a700a9e014bc026b804b7008be010fc01e3403a6a072d00e3a01a74032ea063d00b5a015b5029e804bd008fa80f3801d68039d006da80d75019e802de0057a009f500f7001bd002fa803f8)
  | 13 => (1004, 0x3e0417c002b90052492a0d252870244e0485c0903c1207563429c4a5387a0107c00f0191d2223a24074280e8301b42030b4060794c07b172202b44055880a991152a22a4c6548d8a15a1427425864492c88b90116a220f4441adc817a0f820192c030794607b0a96014b40287a0507a8996012b402479444f0085e0107c0207d43619868730b6401698c25b184a76085e80f4881e1902e3203e4006d800bd05e085bc08b7808af00a5d202ba20174202e8205c120b68056c402d842db020b490b6904ad0c2da140b418168256c83058588b092f60722c0d0580e5b01b15a052b20a56214ac1255814eb01955a00aac0154c0aa94155243aa42d50a52a12a53c02a6c014d40a9a4153422a68254b056921951700a2d0541e1e82d1504b7a079140b5e807a4f8039e2013c11678104e8459d0273860270a2ce0c09c0ab3428264a44c85698391305826072cc0d8978052e4025a804b180962812c31656094a94594b0b2868250b04a0e5941ab274024ca54958a923952468248b048d8091a81225a644aac88d590b5321656426ac83c8901f11f00e3d00479028f0871e08a3c09c6c158d06716c022d21c4b46892c7121da21e4442d6881e90f08a1e0ac2e1885b050b50e1692c2d1b859370b16e161dc2963852a70a352143ac25a284b2509352125ac20f483a4106d020cb1c178082b4504f26078940e9281ca70368206b040bc0816c1025ce047a407c080f41016ca027a403d6805e87829cf0331c2a7384cc708d0e0d39c16638264702dce03b1b1203614e6929cd2191a1a7342c06839cd05b9962232a406529cca30193203254e64580c8739896030d4e612dcc1d3982e73056e5e08cba11170342d068590d0b11a160b42c0e8528d0a31a143a7286cc4f0889b1113522269444d0c89319125a2241e8478888b1911360225ce438ec81f48f1201e0cc3a19874198e1a01c2cc38398703b0da231b240362806c330d3201a4cc3468068730ca66190ec3168061b30c2e6184ec2f0885c900b520163402c58058728ac321474028d80517009d201364025c8049d009360121ea2368046b008b6c112ec223d843d5085b7109ee20be03e1187a230f2461e18c3c1986a330d2c6183d02f1185a330a74014b98271d843e907c440e58c1ad102da205ac60b4ec165d82c7b052e60a3d012d9024f403c7604fa407d500f6c01e7603aec073d80be9016f802be003f4807ba00df000fe6e4405c840b890171102e143dc246b844970852e0c3dc146b822d70302e053dc097b80cd7015ad4405a820b488b69096d1405a220b424b68456d0505a065b406b66416cc42d9602b2a016521eca2059300b250f64882c8c2d9140b224164456c863d90a7b212b63202c62058a80b144162616c4a058920b122b62302c45058895b10cb61a1ec260584a7b070f60b1ec15058297b032b602debc01d7402ae0295844aa91154a14a924151852a29054387a868d50c8aa18954232a8265502d2a03a53443a52814984a92c552543a4a454944e9229d2340a42a748362903a51e02a30c7459028b1051612a2a414528a8a3051340a258f44982883a50e1ba1a4142d0284b1d08759d10b3a09672204e4209c481388827092ce1159c14b38182701acda039b201362026c234d5059a88b34c0269234d2209a3013451668904d1159a18d3419a682accc80998813291a64604c86698c813188262c04c54598a413145662604c4a5988c13115661a34c2c6984c13095a60aacc0769710b2e0965a22cb4259660d2c89a58934b1169614b2c196581b4ac859588b2b09655404aa209530b2a496548aca8c5951412a2565432ca83594c812988252a2ca52594a2b293165252ca460948ab290d651c04a3409464528c4a51634a2a0944c1288ca50caca15594265282d6503ac9b009330b264824c8ac989592e01255164a9049515928ab24e0249a04932292625248ca48cac9155922652435a485ac907591c25234aa468d48c98918b122d32443c4878a9097120b623c4146a138d3051a5323491c69128d1251960231c0461928c1b1182d22f01c5a808b4411684e2c90458a08b0c71528a29c0452c68a541142d2270dc4d2088f011168a225ac3e02879090f1121ca6438c4870c70d62a1a62434a28658d0c35215a0429cc84f010972a11e4422d6843b10786e0c3ac14b5825ad043d207c540f4c81e55038ee069d40cb8818f102d72056c40a78813d901e6a036c406b880bd500fa600fc1e8283c850788a0f0941ca283925072294e4329c62838a5071294e2329c328381ca6e0a8d9151b06a360746b0a0d5101a928351406a1a8d41d1a62834a5069194d1941a2a0344d4688e8d09a9a07a3345466494cc529986a324d4648e8c8d2991353216a641e8c71418d283194a63194c59418aa0314d4628e8c4d298935311ca622d4c43d184e53036a5a4a0b294163282c27056494ac52958652aa4a55294aa32951352a16a541d4a69014b282934a52594a49a948b5290ea51ca0a2d29456528a6a512d4a23a943322836a505d4a07a9386a268d44c9a8983d12d28252d04a1e893941256524a6a491d491b41227a242ea474948e5291c65234d4465948c729187522cc0456948ab291535229ca452d48a3a9127a222ea443d4879410da521aca434d4865a90c75216d0429e884f290975211ea4179482da904f5203ea3d0b079160f0ac1e0783b0a075140e9281d14a3988072940e4ac1c8c0390f071940e2ac1c4c0388f0709a8e0bc1ac58354946a560d4651a558348f068b28d1351a178341d467140cd281994a3319464728c72818d5831980631e0c56518a6a31394625e0c475182ea2e8a85c528b86a170742d8b05a560b465168782cc9859560b26a1646c2c4d8585e0b07a15c502b4a056528ac65156502aa8055350aa3a1534a2a4d454728a8b5150f429ca053560a66014c7829594529a8a4e514978291d451990a2bc144f4286d450ba89a3a1334a264d44c5a8987a12c78255944a9a894bc128ea24cc8495e0927a1236a245d4479408e3811a74232e0463c08a7a10d781e2b03a56072ac0e1781b4a03594069a50d26a1a2d432d4064bc0c75018af030da85d250b94a171942d50059a50b2ca164d42c72858b50b0ea15ab02ad2854e50a96a14af028da850f509e501369426b284d350996a131d424f284975091ea11ea0235e045e508b6a113d420fa83ca5078ca0e9a81c728387a06d580d3941a5e032ea061f40bca015b402a7a053d809ea0135e025ea047d008be810fc01da503aca074d40e5a81c75034f4067940cba818f502d78057940ada814f5025f4047d406f280db501aea033d404fa805f5)
  | 14 => (1026, 0xf808881f503e22fc011f040be0417c044e0395bc00b74016e402d2911a342342c165848c9a119251306c160d44b03955072a81e84d8489a9113431a4ac1494c68b2891631a1f01413ca8179501f31e0913c0a2780c8e9089d1123a12274144da089b111361226c0c8ca8999313322aa644d8c348981d53036a603d4bc08974112e42252958a34b942d12586a49a5c925911e1122e2245a6483c8906d120d643e04478888f0511e0643644869890d1951a26e3294460ea8c175181ea2e4445a888b196162ae2b0c850da8a175141ea274444d890995a1327225c4c4ace095391273824d6848ea891b6122ee225d442da883d60d86a1a958343985e110b6221696425a884ad1094e60f8481e8903c3a05a640b2c8163981d32036a205e4407c880f5101e64027d402fa803f67c022f4805e8813d0867a08cf0a11e1223c1257818cf029de0333b40276202ec215d812ba48474848e8515d063ba0a5740cae540dc981b91457224ce4195c342384a77058ee0719c0d2b68816d086da08db40a364826c882d9089b20a362816c482d8889b10a360916c0a2d80c9ad00b56016a602d4a05a920b521168522d09459e013360266a02cd2099a113341264924c90c98f05b170162d16c3a058720b0e22611cac1e2d834bb05a8609cec12dd81e4302e7605aec03d17c01af1015e08abc09574222e8245c30ab83197052ae0655b204b4c0968c2ad1275a14ab291164332c2c65838cb05955c80ab5015630cac51d5862aac24550caa929550d2aa16553a02a6c094ca52992952e06a56314a94a938c52694a472948d4a9169512d8a16a941e4a80f84f8069e80d3c80a78434f0469e04d3429a68334bc1696c052d25a4e8149c829388d25a5a4a56492d092399243b244e54879090b99216b240f447c168f4091e15a2e8245c868b8891695a2c35452d08a395143aa25a8449ca892d51173220f443a5486d250cb4a178942b5284f2507c5a0f4b41e56836a906b620bc9416d8825cd047aa07c940f54816c9027aa03d1405ec70a5ce12b1c197382ac704d4e06b1c0b7380ec6925cd21a9a197342aa684d4d06b9a0b5340ea65844ca4b994513252e648c8c86b990b7320ea62554c49a985973096e60e5cc16b968912d0a65a0ccb249164512c86458a44b128962322b42255844a988952912a4a250e44a1a893c1226c244d4489a491343224b24494c88a99114b7226a244b5c874890e5121c64423d482dd104f7207b240bdc742b0e8351c32a38558709a8e0d61c16a381d46d088d8911b0ac3495869190d0d61a16a341d864ab0c87618b2a314d461ab0c2d6178242e2445c1a8b4511686a2c354585a8b0751526a2a1d4529a8a4b51472c28d58469d08b5910f321f04c3d09879130f0a61e0cc34a9869330b266161d829c8852d609d221394427198497c091ec113d421ec842f6072a60e1d41ac9034b505d240b94c17190297c051ea096e8127a822f6032f8056e809ec80dba01af802f6405be007d900f74f2221e4243c48878890f0891e108bc1877828cf0445e04bbc05675110ea0a1d2223a41274510e88a1d0c3ba12574224e825dd01ab99057310ae5805ca43b94417250ee4889c8c2b91157218ee429dc84ab8c8171882e2a09c511389817128ce2495c488b88c171144e2245c4343858770982e125dc1c3b82a27052ee0645c06bb80b76e028d8445a91234a8469448d2845a491b48a4690d0d1911a3123461168a44d12a1a2323438168682d0c89a189342a4684c8d08c9a099340b4680e8cd111964232c4465824ca50d94623286864c88c989193093258264a82c94899288b24c4648c8c914591a0b22c8644c8c8545906a32074630cac59118b123161162a44c529d8a32313416258ec4991883a30e1b61a4ac32a1863430b4661590c29a184b1b08755d108ba04d72242e4285c490b88a170a32e1255c226b8159701aada015b102b61196a82ad4455a48cb488d68a2ad1155a18cb4199682aacc8159882b25196460ac85658c86b188d62c3ac54158a4ab14456260ac4a8588c6b114561a32c263584acb0545606b2c07657804ae2095c12ab4435684aacc1959132b1265622cac2955832ab03655504aa8895492aa8a25506aa990d5311aa525548c6a90d551c3aa34654644a8c4951642a2a2544c6a88c950992a0b5540eaa66054c88a989152a82a54454a28a932252624a48c948c8a915152264a4359485aa907551c22a34a945a4a887850f12a12e1416c278844d9089b1113609a6a844d4489a84d34c0a69434d2469a4453462268a44d122996093262264a84c70298b213152261914c1a8982d12d4225a244b4229648d2c52258664a94a94e052963252a44a1689386d2692a4ca8498d091e1d2364246a848b44912d51e4223c44478248e50d1c622386546b048d3111a52a32c6461a88b86d15a322ac8454d089e1d1364226a84478288b590f0da18754296a84b59087a20f1b41d368396d071da0d3a41970831e105aca0ad8414f081e65036c206b8403f07a060f20c1e2183c23072860e48c1c898390b071860e28c1c498388b070c60e11a1ac18352306a260d41c1a61834a3069150d18c1a2983447066454cc4a9919531c3063460c64a18c543163062a50c51a18991311a8622d0c43c184d4305685c46cb84d9705b2e0765b060b50c169182cc3059460b18c1619b2c2b6584ecb06d960bb2c0f6548d0a89d950bb2a0f653860a58c14a9429468524e0a45a1487828e3051950a31a1453828970511d0a199142b4284e8506eca0bd940fb268a84c56c986d9307b25c304b460964a12c54252b04a350943c1271824ca8498d092a8924d4248e848d60916c12274243b6485ec907d9187522ca8458d08a3a11274222f6443ec878c10d3821970431e085ac10ad8214f0425e080fd8ec181d4303a460744a0e5181c8b0390e0718c0e2581c470354546a2a8d15519c3033460664a0cc54191a831c60632a0c63418aa231350625c0c474184e82cc58591b0b13615c302ac60554a0aa341516829c60532a0a634148e828cc8516c0a2b4144e8278504e4a09c5413528268d04cc8898d413168261d04b2a0963412aa2253504a5a094741266424b50495a09274121e823c60474a08e5411c68232d0463a08ad4114e8223d0436a086b4109e820bd03c4a0719b0e1b61c2ec370c06d180d9281b150358c06a940d4681a644346a068b40cb3019350325c063980c5b018ad030ed861bb0c1f616a502d1a058b40a96a14ad028dd850fb09e30134e0265c04c7808f3011b60235c045b8083f60f2501e2a038d4069a80cb5818ed830fb05e300ad60156c02a7804f3009b60135c023d8043f607a500f2a01e3403968071d00d6a01a74031e805b500b5a014f4025e8047ec076a00eb401ce8033d0057a006f4)
  | _ => (0, 0)

def decode (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, C => C % 2 ^ b :: decode b n (C / 2 ^ b)

def famList : List ℕ := decode 15 famN famC

def foldOr : List ℕ → ℕ
  | [] => 0
  | T :: l => 2 ^ T ||| foldOr l

theorem mem_of_foldOr {x : ℕ} : ∀ l : List ℕ, (foldOr l).testBit x = true → x ∈ l
  | [], h => by simp [foldOr] at h
  | T :: l, h => by
    simp only [foldOr, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · simp [h]
    · simp [mem_of_foldOr l h]

/-- Each listed set has seven vertices, dominates, and has a response to each attack. -/
def famOK : Bool :=
  famMask == foldOr famList && famList.all fun T =>
    decide ((ofMask T).card = 7) &&
      (List.range 15).all (fun x =>
        T.testBit x || (List.range 15).any fun u => T.testBit u && (adjM x).testBit u) &&
      (List.range 15).all fun a =>
        T.testBit a || (List.range 15).any fun u =>
          T.testBit u && (adjM a).testBit u && famMask.testBit (mv T u a)

theorem famOK_true : famOK = true := by decide +kernel

theorem famList_ne_nil : famList ≠ [] := by decide +kernel

theorem G15_eternal_seven : EternalDominates G15 7 := by
  have h := famOK_true
  simp only [famOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hmask, hall⟩ := h
  refine ⟨{D | ∃ T ∈ famList, ofMask T = D}, ?_, ?_, ?_⟩
  · obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil famList famList_ne_nil
    exact ⟨_, T, hT, rfl⟩
  · rintro D ⟨T, hT, rfl⟩
    obtain ⟨⟨hc, hd⟩, -⟩ := hall T hT
    refine ⟨hc, fun w => ?_⟩
    have hw := hd w.val (List.mem_range.mpr w.isLt)
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hw
    rcases hw with hw | ⟨u, hu, hTu, hwu⟩
    · exact Or.inl (mem_ofMask.mpr hw)
    · exact Or.inr ⟨⟨u, hu⟩, mem_ofMask.mpr hTu, G15.adj_symm hwu⟩
  · rintro D ⟨T, hT, rfl⟩ a ha
    have haT : T.testBit a.val = false := by simpa using ha
    have h3 := (hall T hT).2 a.val (List.mem_range.mpr a.isLt)
    simp only [haT, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h3
    obtain ⟨u, hu, ⟨hTu, hau⟩, hm⟩ := h3
    refine ⟨⟨u, hu⟩, mem_ofMask.mpr hTu, G15.adj_symm hau, mv T u a, ?_, ?_⟩
    · exact mem_of_foldOr _ (by rw [← hmask]; exact hm)
    · exact ofMask_mv ⟨u, hu⟩ a.val a.isLt hTu

theorem G15_gammaInf_le_seven : eternalDominationNumber G15 ≤ 7 :=
  Nat.sInf_le G15_eternal_seven

/-! ## Lower bound: six guards do not defend `G15 - v` -/

def undomB (v T : ℕ) : Bool :=
  (List.range 15).any fun x => x != v && !T.testBit x && (adjM x &&& T == 0)

def lostB (v w T : ℕ) : Bool := w.testBit T || undomB v T

def respOK (v w T a : ℕ) : Bool :=
  (List.range 15).all fun u => !(T.testBit u && (adjM a).testBit u) || lostB v w (mv T u a)

/-- Entry `e = 16 T + a`: the set `T` loses, since the attack on `a` leaves only lost sets. -/
def entryOK (v w e : ℕ) : Bool :=
  undomB v (e / 16) ||
    (decide (e % 16 < 15) && e % 16 != v && !(e / 16).testBit (e % 16) &&
      respOK v w (e / 16) (e % 16))

def run (v : ℕ) : List ℕ → ℕ → Option ℕ
  | [], w => some w
  | e :: es, w => if entryOK v w e then run v es (w ||| 2 ^ (e / 16)) else none

def combs : List ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | [], _ + 1 => []
  | x :: r, k + 1 => combs r (k + 1) ++ (combs r k).map (· ||| 2 ^ x)

def mlist (v : ℕ) : List ℕ := (List.range 15).filter (· != v)

def certOK (v : ℕ) (d : ℕ × ℕ) : Bool :=
  match run v (decode 19 d.1 d.2) 0 with
  | some w => (combs (mlist v) 6).all (lostB v w)
  | none => false

def Mv (v : Fin 15) : Finset (Fin 15) := univ.erase v

/-- A family of guard sets that dominate `M` and answer every attack in `M`. -/
def ClosedOn (M : Finset (Fin 15)) (F : Set (Finset (Fin 15))) : Prop :=
  ∀ D ∈ F, (∀ w ∈ M, w ∈ D ∨ ∃ u ∈ D, G15.Adj u w) ∧
    ∀ a ∈ M, a ∉ D → ∃ u ∈ D, G15.Adj u a ∧ insert a (D.erase u) ∈ F

def Inv (F : Set (Finset (Fin 15))) (w : ℕ) : Prop := ∀ T, w.testBit T = true → ofMask T ∉ F

section Sound

variable {v : Fin 15} {F : Set (Finset (Fin 15))}

theorem undom_sound (hF : ClosedOn (Mv v) F) {T : ℕ} (h : undomB v T = true) : ofMask T ∉ F := by
  intro hT
  simp only [undomB, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨x, hx, ⟨hxv, hxT⟩, hand⟩ := h
  rcases (hF _ hT).1 ⟨x, hx⟩ (by simp [Mv, Fin.ext_iff, hxv]) with h | ⟨u, hu, hadj⟩
  · rw [mem_ofMask] at h
    simp [hxT] at h
  · have h1 : (adjM x &&& T).testBit u = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨G15.adj_symm hadj, mem_ofMask.mp hu⟩
    rw [hand, Nat.zero_testBit] at h1
    exact Bool.false_ne_true h1

theorem lost_sound (hF : ClosedOn (Mv v) F) {w T : ℕ} (hw : Inv F w) (h : lostB v w T = true) :
    ofMask T ∉ F := by
  simp only [lostB, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hw T h
  · exact undom_sound hF h

theorem entry_sound (hF : ClosedOn (Mv v) F) {w e : ℕ} (hw : Inv F w)
    (h : entryOK v w e = true) : ofMask (e / 16) ∉ F := by
  simp only [entryOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨⟨ha15, hav⟩, haT⟩, hresp⟩
  · exact undom_sound hF h
  · intro hD
    obtain ⟨u, hu, hadj, hmem⟩ := (hF _ hD).2 ⟨e % 16, ha15⟩
      (by simp [Mv, Fin.ext_iff, hav]) (by simp [haT])
    have hub : (e / 16).testBit u.val = true := mem_ofMask.mp hu
    have hr := List.all_eq_true.mp hresp u.val (List.mem_range.mpr u.isLt)
    have h2 : (adjM (e % 16)).testBit u.val = true := G15.adj_symm hadj
    have hl : lostB v w (mv (e / 16) u.val (e % 16)) = true := by simpa [hub, h2] using hr
    exact lost_sound hF hw hl (by rw [ofMask_mv u (e % 16) ha15 hub]; exact hmem)

theorem inv_step {w t : ℕ} (hw : Inv F w) (ht : ofMask t ∉ F) : Inv F (w ||| 2 ^ t) := by
  intro T hT
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hT
  rcases hT with h | rfl
  · exact hw T h
  · exact ht

theorem run_sound (hF : ClosedOn (Mv v) F) :
    ∀ (es : List ℕ) (w w' : ℕ), Inv F w → run v es w = some w' → Inv F w' := by
  intro es
  induction es with
  | nil =>
    intro w w' hw h
    simp only [run, Option.some.injEq] at h
    exact h ▸ hw
  | cons e es ih =>
    intro w w' hw h
    simp only [run] at h
    split at h
    · exact ih _ _ (inv_step hw (entry_sound hF hw ‹_›)) h
    · simp at h

end Sound

theorem combs_complete : ∀ (l : List ℕ) (k : ℕ) (D : Finset (Fin 15)),
    (∀ i ∈ D, i.val ∈ l) → D.card = k → ∃ T ∈ combs l k, ofMask T = D
  | l, 0, D, _, hk => ⟨0, by cases l <;> simp [combs], by
      rw [card_eq_zero.mp hk]
      ext
      simp⟩
  | [], k + 1, D, hD, hk => by
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < D.card by omega)
      simpa using hD i hi
  | x :: r, k + 1, D, hD, hk => by
      by_cases hx : ∃ i ∈ D, i.val = x
      · obtain ⟨i, hi, rfl⟩ := hx
        have hsub : ∀ j ∈ D.erase i, j.val ∈ r := fun j hj =>
          (List.mem_cons.mp (hD j (mem_of_mem_erase hj))).resolve_left
            (fun h => ne_of_mem_erase hj (Fin.ext h))
        obtain ⟨T, hT, hTD⟩ := combs_complete r k (D.erase i) hsub
          (by rw [card_erase_of_mem hi, hk]; rfl)
        refine ⟨T ||| 2 ^ i.val, ?_, ?_⟩
        · simp only [combs, List.mem_append, List.mem_map]
          exact Or.inr ⟨T, hT, rfl⟩
        · rw [ofMask_or_two_pow, hTD, insert_erase hi]
      · obtain ⟨T, hT, h⟩ := combs_complete r (k + 1) D (fun j hj =>
          (List.mem_cons.mp (hD j hj)).resolve_left (fun h => hx ⟨j, hj, h⟩)) hk
        exact ⟨T, by simp only [combs, List.mem_append]; exact Or.inl hT, h⟩

theorem no_closed (v : Fin 15) (hc : certOK v.val (cert v.val) = true)
    (F : Set (Finset (Fin 15))) (hF : ClosedOn (Mv v) F) (D : Finset (Fin 15))
    (hDM : D ⊆ Mv v) (hD : D.card = 6) : D ∉ F := by
  cases hrun : run v.val (decode 19 (cert v.val).1 (cert v.val).2) 0 with
  | none => simp [certOK, hrun] at hc
  | some w =>
    simp only [certOK, hrun, List.all_eq_true] at hc
    have hinv := run_sound hF _ 0 w (fun T h => by simp at h) hrun
    obtain ⟨T, hT, rfl⟩ := combs_complete (mlist v.val) 6 D (fun i hi => by
      have hne : i ≠ v := (mem_erase.mp (hDM hi)).1
      exact List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,
        bne_iff_ne.mpr (fun h => hne (Fin.ext h))⟩) hD
    exact lost_sound hF hinv (hc T hT)

theorem cert_0 : certOK 0 (cert 0) = true := by decide +kernel

theorem cert_1 : certOK 1 (cert 1) = true := by decide +kernel

theorem cert_2 : certOK 2 (cert 2) = true := by decide +kernel

theorem cert_3 : certOK 3 (cert 3) = true := by decide +kernel

theorem cert_4 : certOK 4 (cert 4) = true := by decide +kernel

theorem cert_5 : certOK 5 (cert 5) = true := by decide +kernel

theorem cert_6 : certOK 6 (cert 6) = true := by decide +kernel

theorem cert_7 : certOK 7 (cert 7) = true := by decide +kernel

theorem cert_8 : certOK 8 (cert 8) = true := by decide +kernel

theorem cert_9 : certOK 9 (cert 9) = true := by decide +kernel

theorem cert_10 : certOK 10 (cert 10) = true := by decide +kernel

theorem cert_11 : certOK 11 (cert 11) = true := by decide +kernel

theorem cert_12 : certOK 12 (cert 12) = true := by decide +kernel

theorem cert_13 : certOK 13 (cert 13) = true := by decide +kernel

theorem cert_14 : certOK 14 (cert 14) = true := by decide +kernel

theorem cert_all (v : Fin 15) : certOK v.val (cert v.val) = true := by
  fin_cases v
  exacts [cert_0, cert_1, cert_2, cert_3, cert_4, cert_5, cert_6, cert_7, cert_8, cert_9, cert_10, cert_11, cert_12, cert_13, cert_14]

theorem card_Mv (v : Fin 15) : (Mv v).card = 14 := by
  rw [Mv, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

theorem not_eternalDominates_del (v : Fin 15) (k : ℕ) (hk : k ≤ 6) :
    ¬ EternalDominates (deleteVertex G15 v) k := by
  rintro ⟨F, ⟨S0, hS0⟩, hdom, hcl⟩
  let e := Function.Embedding.subtype (· ∈ ({w | w ≠ v} : Set (Fin 15)))
  let F6 : Set (Finset (Fin 15)) :=
    {T | T ⊆ Mv v ∧ T.card = 6 ∧ ∃ S ∈ F, S.map e ⊆ T}
  have hF6 : ClosedOn (Mv v) F6 := by
    rintro T ⟨hTM, hTc, S, hS, hST⟩
    constructor
    · intro w hw
      have hwv : w ≠ v := (mem_erase.mp hw).1
      rcases (hdom S hS).2 ⟨w, hwv⟩ with h | ⟨u, hu, hadj⟩
      · exact Or.inl (hST (mem_map_of_mem e h))
      · exact Or.inr ⟨u.1, hST (mem_map_of_mem e hu), hadj⟩
    · intro a ha haT
      have hav : a ≠ v := (mem_erase.mp ha).1
      have haS : (⟨a, hav⟩ : ({w | w ≠ v} : Set (Fin 15))) ∉ S :=
        fun h => haT (hST (mem_map_of_mem e h))
      obtain ⟨u, hu, hadj, hmem⟩ := hcl S hS ⟨a, hav⟩ haS
      have huT : u.1 ∈ T := hST (mem_map_of_mem e hu)
      refine ⟨u.1, huT, hadj, ?_, ?_, _, hmem, ?_⟩
      · exact insert_subset ha ((erase_subset _ _).trans hTM)
      · rw [card_insert_of_notMem (fun h => haT (mem_of_mem_erase h)), card_erase_of_mem huT,
          hTc]
      · intro x hx
        simp only [mem_map, mem_insert, mem_erase] at hx ⊢
        obtain ⟨y, hy | ⟨hyu, hyS⟩, rfl⟩ := hx
        · left
          rw [hy]
          rfl
        · right
          exact ⟨fun h => hyu (Subtype.ext h), hST (mem_map_of_mem e hyS)⟩
  have hsub : S0.map e ⊆ Mv v := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact mem_erase.mpr ⟨y.2, mem_univ _⟩
  obtain ⟨T, hST, hTM, hTc⟩ := exists_subsuperset_card_eq (n := 6) hsub
    (by rw [card_map, (hdom S0 hS0).1]; omega) (by rw [card_Mv]; omega)
  exact no_closed v (cert_all v) F6 hF6 T hTM hTc ⟨hTM, hTc, S0, hS0, hST⟩

theorem G15_del_gammaInf_ge_seven (v : Fin 15) :
    7 ≤ eternalDominationNumber (deleteVertex G15 v) := by
  obtain ⟨C, hC, -⟩ := cover_del v
  refine le_csInf ⟨_, eternalDominates_of_cover hC⟩ fun k hk => ?_
  by_contra h
  exact not_eternalDominates_del v k (by omega) hk

theorem G15_del_gammaInf_eq_seven (v : Fin 15) :
    eternalDominationNumber (deleteVertex G15 v) = 7 := by
  obtain ⟨C, hC, hc⟩ := cover_del v
  exact le_antisymm ((Nat.sInf_le (eternalDominates_of_cover hC)).trans hc)
    (G15_del_gammaInf_ge_seven v)

/-- `G15` satisfies every hypothesis of Conjecture 2.1 and the right-hand side of the
equivalence, but `γ∞(G15) ≤ 7 < 8 = θ(G15)`. -/
theorem kimura_conjecture_2_1_false : ¬ Conjecture21 := by
  intro h
  have hrhs := (h (Fin 15) G15 G15_vertexCritical G15_triangleFree
    (by simp [G15_edgeCount])).mpr
    (fun v => by rw [G15_del_gammaInf_eq_seven, G15_del_theta_eq_seven])
  have h1 := G15_gammaInf_le_seven
  rw [hrhs, G15_theta_eq_eight] at h1
  omega

end KimuraEternalDominationCritical
