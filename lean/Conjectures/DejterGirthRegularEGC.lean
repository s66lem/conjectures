import Mathlib

/-!
# Dejter's conjecture on signature-3221 graphs is false

I. J. Dejter, *Tight factorizations of girth-g-regular graphs*, Open J. Discrete Appl. Math.
**8**(3) (2025) 59–92, Conjecture 1 (also Conjecture 12 of arXiv:2102.06956): graphs with
signatures 3221 and 433 are not edge-girth colorable. This file refutes the 3221 half.

Definitions (for a finite simple graph `G`).
* `fourCycles G`: the 4-cycles of `G`, each given by its set of four edges. A 4-cycle is a closed
  walk `a b c d a` with consecutive vertices adjacent and `a ≠ c`, `b ≠ d` (`IsQuad`).
* `fourCyclesThrough G e`: the number of 4-cycles whose edge set contains `e`.
* `signature G v`: the multiset of `fourCyclesThrough G s(v, w)` over the neighbours `w` of `v`.
  Signature 3221 means `signature G v = {3, 2, 2, 1}` at every vertex.
* `GirthFour G`: triangle-free and having a 4-cycle.
* `IsEGC G`: there is a proper edge colouring `c : Sym2 V → Fin 4` in which the four edges of
  every 4-cycle get four distinct colours.

Results.
* `gamma32_connected`, `gamma32_four_regular`, `gamma32_triangleFree`, `gamma32_girthFour`,
  `gamma32_signature_3221`, `gamma32_isEGC`: the 32-vertex prism `Γ₃₂ = K₂ □ Λ₁₆` of the
  toroidal truncated-square graph, with an explicit edge-girth colouring, checked by
  `decide +kernel` through the general counting lemmas `fourCyclesThrough_eq` and
  `rainbow_of_quads`.
* `dejter_conjecture_1_3221_false`.
* `prism_connected`, `prism_fourRegular`, `prism_girthFour`, `prism_signature_3221`,
  `prism_isEGC`: for every connected bipartite 4-regular multigraph `H` with a proper
  4-edge-colouring in which no two parallel edges have cyclically adjacent colours, the prism
  `K₂ □ T(H)` of its square truncation is a counterexample.
* `doubledCycle_counterexample`: the doubled cycles `H = 2C_{2(n+2)}` give counterexamples on
  `16(n + 2)` vertices for every `n`.
-/

namespace DejterGirthRegularEGC

open Finset SimpleGraph

/-! ## Definitions -/

section Defs

variable {V : Type*} (G : SimpleGraph V)

/-- `a b c d a` is a 4-cycle. Adjacency separates consecutive vertices. -/
abbrev IsQuad (a b c d : V) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d

/-- The edge set of the closed walk `a b c d a`. -/
def quadEdges [DecidableEq V] (a b c d : V) : Finset (Sym2 V) := {s(a, b), s(b, c), s(c, d), s(d, a)}

/-- The 4-cycles of `G`, each recorded by its edge set. -/
def fourCycles [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  (univ.filter fun q : V × V × V × V => IsQuad G q.1 q.2.1 q.2.2.1 q.2.2.2).image
    fun q => quadEdges q.1 q.2.1 q.2.2.1 q.2.2.2

/-- The number of 4-cycles containing the edge `e`. -/
def fourCyclesThrough [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (e : Sym2 V) : ℕ := ((fourCycles G).filter (e ∈ ·)).card

def FourRegular [Fintype V] [DecidableRel G.Adj] : Prop := ∀ v, G.degree v = 4

def GirthFour [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Prop := G.CliqueFree 3 ∧ (fourCycles G).Nonempty

/-- The 4-cycle counts of the edges at `v`, as a multiset. -/
def signature [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) : Multiset ℕ :=
  (G.neighborFinset v).val.map fun w => fourCyclesThrough G s(v, w)

def HasSignature3221 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Prop := ∀ v, signature G v = {3, 2, 2, 1}

def IsProperEdgeColoring (c : Sym2 V → Fin 4) : Prop :=
  ∀ v w w', G.Adj v w → G.Adj v w' → w ≠ w' → c s(v, w) ≠ c s(v, w')

/-- Edge-girth colourable: a proper 4-edge-colouring with every 4-cycle rainbow. -/
def IsEGC [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Prop :=
  ∃ c : Sym2 V → Fin 4, IsProperEdgeColoring G c ∧ ∀ S ∈ fourCycles G, (S.image c).card = 4

end Defs

/-- Dejter's Conjecture 1, signature-3221 half: a connected 4-regular graph of girth 4 with
signature 3221 at every vertex is not edge-girth colourable. -/
def DejterConjecture3221 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → FourRegular G → GirthFour G → HasSignature3221 G → ¬ IsEGC G

/-! ## Counting 4-cycles through an edge -/

section Counting

variable {V : Type*} {G : SimpleGraph V}

theorem mem_fourCycles [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {S : Finset (Sym2 V)} :
    S ∈ fourCycles G ↔ ∃ a b c d, IsQuad G a b c d ∧ quadEdges a b c d = S := by
  simp only [fourCycles, mem_image, mem_filter, mem_univ, true_and, Prod.exists]

theorem IsQuad.rot {a b c d : V} (h : IsQuad G a b c d) : IsQuad G b c d a :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1, h.2.2.2.2.2, h.2.2.2.2.1.symm⟩

theorem IsQuad.refl {a b c d : V} (h : IsQuad G a b c d) : IsQuad G b a d c :=
  ⟨h.1.symm, h.2.2.2.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩

theorem quadEdges_rot [DecidableEq V] (a b c d : V) : quadEdges a b c d = quadEdges b c d a := by
  ext e
  simp only [quadEdges, mem_insert, mem_singleton]
  tauto

theorem quadEdges_refl [DecidableEq V] (a b c d : V) : quadEdges a b c d = quadEdges b a d c := by
  ext e
  simp only [quadEdges, mem_insert, mem_singleton, show s(b, a) = s(a, b) from Sym2.eq_swap,
    show s(a, d) = s(d, a) from Sym2.eq_swap, show s(d, c) = s(c, d) from Sym2.eq_swap,
    show s(c, b) = s(b, c) from Sym2.eq_swap]
  tauto

theorem exists_pair_of_mem [DecidableEq V] {a b c d u v : V} (h : IsQuad G a b c d)
    (he : s(u, v) ∈ quadEdges a b c d) :
    ∃ x y, IsQuad G u v y x ∧ quadEdges u v y x = quadEdges a b c d := by
  have base : ∀ a b c d : V, IsQuad G a b c d → s(u, v) = s(a, b) →
      ∃ x y, IsQuad G u v y x ∧ quadEdges u v y x = quadEdges a b c d := by
    intro a b c d h e
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, h, rfl⟩
    · exact ⟨_, _, h.refl, (quadEdges_refl _ _ _ _).symm⟩
  simp only [quadEdges, mem_insert, mem_singleton] at he
  rcases he with e | e | e | e
  · exact base a b c d h e
  · rw [quadEdges_rot a b c d]
    exact base b c d a h.rot e
  · rw [quadEdges_rot a b c d, quadEdges_rot b c d a]
    exact base c d a b h.rot.rot e
  · rw [quadEdges_rot a b c d, quadEdges_rot b c d a, quadEdges_rot c d a b]
    exact base d a b c h.rot.rot.rot e

variable (G) in
/-- Pairs `(x, y)` closing the edge `uv` to the 4-cycle `u v y x`. -/
def quadPairs [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (u v : V) : Finset (V × V) :=
  ((univ.filter (G.Adj u)) ×ˢ (univ.filter (G.Adj v))).filter
    fun p => G.Adj p.1 p.2 ∧ p.1 ≠ v ∧ p.2 ≠ u

/-- The 4-cycles through `uv` correspond to the pairs `quadPairs G u v`. -/
theorem fourCyclesThrough_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    fourCyclesThrough G s(u, v) = (quadPairs G u v).card := by
  have himg : (fourCycles G).filter (s(u, v) ∈ ·) =
      (quadPairs G u v).image fun p => quadEdges u v p.2 p.1 := by
    ext S
    simp only [mem_filter, mem_image, mem_fourCycles, quadPairs, mem_product, mem_univ,
      true_and, Prod.exists]
    constructor
    · rintro ⟨⟨a, b, c, d, h, rfl⟩, he⟩
      obtain ⟨x, y, hq, hS⟩ := exists_pair_of_mem h he
      exact ⟨x, y, ⟨⟨hq.2.2.2.1.symm, hq.2.1⟩, hq.2.2.1.symm, hq.2.2.2.2.2.symm,
        hq.2.2.2.2.1.symm⟩, hS⟩
    · rintro ⟨x, y, ⟨⟨hux, hvy⟩, hxy, hxv, hyu⟩, rfl⟩
      exact ⟨⟨u, v, y, x, ⟨huv, hvy, hxy.symm, hux.symm, hyu.symm, hxv.symm⟩, rfl⟩,
        by simp [quadEdges]⟩
  unfold fourCyclesThrough
  rw [himg, card_image_of_injOn]
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' heq
  rw [mem_coe] at hp hp'
  simp only [quadPairs, mem_filter, mem_product, mem_univ, true_and] at hp hp'
  obtain ⟨⟨hux, hvy⟩, -, hxv, hyu⟩ := hp
  obtain ⟨⟨hux', hvy'⟩, -, -, hyu'⟩ := hp'
  have heq' : quadEdges u v y x = quadEdges u v y' x' := heq
  have h1 : s(x, u) ∈ quadEdges u v y' x' := by rw [← heq']; simp [quadEdges]
  have h2 : s(v, y) ∈ quadEdges u v y' x' := by rw [← heq']; simp [quadEdges]
  clear heq heq'
  have nux := hux.ne
  have nux' := hux'.ne
  have nuv := huv.ne
  have nvy := hvy.ne
  have nvy' := hvy'.ne
  simp only [quadEdges, mem_insert, mem_singleton, Sym2.eq_iff] at h1 h2
  have hx : x = x' := by
    rcases h1 with (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩) |
      (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp_all
  have hy : y = y' := by
    rcases h2 with (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩) |
      (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp_all
  rw [hx, hy]

theorem signature_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    signature G v = (univ.filter (G.Adj v)).val.map fun w => (quadPairs G v w).card := by
  rw [signature, neighborFinset_eq_filter]
  exact Multiset.map_congr rfl fun w hw => fourCyclesThrough_eq (by simpa using hw)

theorem fourCycles_nonempty_of_signature [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) (h : signature G v = {3, 2, 2, 1}) :
    (fourCycles G).Nonempty := by
  have h3 : 3 ∈ signature G v := by rw [h]; simp
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.mp h3
  have : ((fourCycles G).filter (s(v, w) ∈ ·)).Nonempty := by
    rw [← card_pos]
    unfold fourCyclesThrough at hw
    omega
  exact this.mono (filter_subset _ _)

abbrev Rainbow4 (p q r s : Fin 4) : Prop := p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s

theorem card_rainbow4 :
    ∀ p q r s : Fin 4, Rainbow4 p q r s → ({p, q, r, s} : Finset (Fin 4)).card = 4 := by
  decide +kernel

theorem rainbow_of_quads [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (c : Sym2 V → Fin 4)
    (h : ∀ a b x d, IsQuad G a b x d → Rainbow4 (c s(a, b)) (c s(b, x)) (c s(x, d)) (c s(d, a))) :
    ∀ S ∈ fourCycles G, (S.image c).card = 4 := by
  intro S hS
  obtain ⟨a, b, x, d, hq, rfl⟩ := mem_fourCycles.mp hS
  simp only [quadEdges, image_insert, image_singleton]
  exact card_rainbow4 _ _ _ _ (h a b x d hq)

theorem connected_of_levels (r : V) (L : V → ℕ)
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

end Counting

/-! ## The 32-vertex counterexample

Vertex `v : Fin 32` is `(i, j, k, l)` with `v = 8 (2i + j) + 2k + l`: `(i, j) ∈ Z₂²` is a vertex
of the 2×2 torus multigraph `H`, `k ∈ Z₄` an edge colour at it, `l ∈ Z₂` the prism layer. The
colour-`k` edge of `H` flips `i` for even `k` and `j` for odd `k`. Edges of `Γ₃₂`: spokes
`(h,k,0)(h,k,1)`, square edges `(h,k,l)(h,k+1,l)`, outer edges `(h,k,l)(h',k,l)` along the
colour-`k` edge `hh'` of `H`. -/

def hv (v : Fin 32) : ℕ := v.val / 8
def kv (v : Fin 32) : ℕ := v.val / 2 % 4
def lv (v : Fin 32) : ℕ := v.val % 2

def adj32 (x y : Fin 32) : Bool :=
  (hv x == hv y && kv x == kv y && lv x != lv y) ||
  (hv x == hv y && lv x == lv y && ((kv x + 1) % 4 == kv y || (kv y + 1) % 4 == kv x)) ||
  (kv x == kv y && lv x == lv y && hv y == hv x ^^^ (if kv x % 2 == 0 then 2 else 1))

theorem adj32_symm : ∀ x y : Fin 32, adj32 x y = true → adj32 y x = true := by decide +kernel

theorem adj32_irrefl : ∀ x : Fin 32, adj32 x x = false := by decide +kernel

def Gamma32 : SimpleGraph (Fin 32) where
  Adj x y := adj32 x y = true
  symm := ⟨fun x y h => adj32_symm x y h⟩
  loopless := ⟨fun x h => by
    have h' : adj32 x x = true := h
    rw [adj32_irrefl x] at h'
    exact Bool.false_ne_true h'⟩

instance : DecidableRel Gamma32.Adj := fun x y => inferInstanceAs (Decidable (adj32 x y = true))

/-- The colouring table. Side `A` of `H` is `i + j` even. Outer edges get `k + 2l`; spokes
`k + 1` on `A`, `k + 3` on `B`; the square edge `(k, k+1)` in layer 0 gets `k + 3` on `A`,
`k + 2` on `B`, and in layer 1 `k` on `A`, `k + 1` on `B`. -/
def col32N (x y : Fin 32) : ℕ :=
  if hv x == hv y then
    if kv x == kv y then (if hv x == 0 || hv x == 3 then kv x + 1 else kv x + 3)
    else
      let k := if (kv x + 1) % 4 == kv y then kv x else kv y
      if lv x == 0 then (if hv x == 0 || hv x == 3 then k + 3 else k + 2)
      else (if hv x == 0 || hv x == 3 then k else k + 1)
  else kv x + 2 * lv x

def col32F (x y : Fin 32) : Fin 4 := ⟨col32N (min x y) (max x y) % 4, Nat.mod_lt _ (by decide)⟩

def col32 : Sym2 (Fin 32) → Fin 4 :=
  Sym2.lift ⟨col32F, fun x y => by simp only [col32F, min_comm, max_comm]⟩

/-- BFS distances from vertex `0`. -/
def level32 : List ℕ :=
  [0, 1, 1, 2, 2, 3, 1, 2, 3, 4, 2, 3, 3, 4, 2, 3, 1, 2, 2, 3, 3, 4, 2, 3, 4, 5, 3, 4, 4, 5, 3, 4]

theorem gamma32_connected : Gamma32.Connected := by
  refine connected_of_levels 0 (fun v => level32.getD v.val 0) fun v hv => ?_
  have h : ∀ v : Fin 32, v ≠ 0 → ∃ w, adj32 v w = true ∧
      level32.getD w.val 0 < level32.getD v.val 0 := by decide +kernel
  exact h v hv

theorem gamma32_four_regular : FourRegular Gamma32 := by
  intro v
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  revert v
  decide +kernel

theorem gamma32_no_triangle :
    ∀ a b c : Fin 32, adj32 a b = true → adj32 a c = true → adj32 b c = true → False := by
  decide +kernel

theorem gamma32_triangleFree : Gamma32.CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp ht
  exact gamma32_no_triangle a b c hab hac hbc

theorem gamma32_signature_3221 : HasSignature3221 Gamma32 := by
  intro v
  rw [signature_eq]
  revert v
  decide +kernel

theorem gamma32_girthFour : GirthFour Gamma32 :=
  ⟨gamma32_triangleFree, fourCycles_nonempty_of_signature 0 (gamma32_signature_3221 0)⟩

/-- Neighbour lists of `Γ₃₂`, used to shorten the kernel checks below. -/
def nbTab : List (List (Fin 32)) :=
  [[1, 2, 6, 16], [0, 3, 7, 17], [0, 3, 4, 10], [1, 2, 5, 11], [2, 5, 6, 20], [3, 4, 7, 21],
    [0, 4, 7, 14], [1, 5, 6, 15], [9, 10, 14, 24], [8, 11, 15, 25], [2, 8, 11, 12], [3, 9, 10, 13],
    [10, 13, 14, 28], [11, 12, 15, 29], [6, 8, 12, 15], [7, 9, 13, 14], [0, 17, 18, 22], [1, 16, 19, 23],
    [16, 19, 20, 26], [17, 18, 21, 27], [4, 18, 21, 22], [5, 19, 20, 23], [16, 20, 23, 30], [17, 21, 22, 31],
    [8, 25, 26, 30], [9, 24, 27, 31], [18, 24, 27, 28], [19, 25, 26, 29], [12, 26, 29, 30], [13, 27, 28, 31],
    [22, 24, 28, 31], [23, 25, 29, 30]]

def nbT (x : Fin 32) : List (Fin 32) := nbTab.getD x.val []

theorem mem_nbT : ∀ x y : Fin 32, adj32 x y = true → y ∈ nbT x := by decide +kernel

theorem col32_proper_check : ∀ v : Fin 32, ∀ w ∈ nbT v, ∀ w' ∈ nbT v,
    w ≠ w' → col32F v w ≠ col32F v w' := by
  decide +kernel

theorem col32_rainbow_check : ∀ a : Fin 32, ∀ b ∈ nbT a, ∀ c ∈ nbT b, ∀ d ∈ nbT c,
    adj32 d a = true → a ≠ c → b ≠ d →
    Rainbow4 (col32F a b) (col32F b c) (col32F c d) (col32F d a) := by
  decide +kernel

theorem gamma32_isEGC : IsEGC Gamma32 := by
  refine ⟨col32, fun v w w' h h' hne => ?_, rainbow_of_quads col32 fun a b c d h => ?_⟩
  · simp only [col32, Sym2.lift_mk]
    exact col32_proper_check v w (mem_nbT v w h) w' (mem_nbT v w' h') hne
  · simp only [col32, Sym2.lift_mk]
    exact col32_rainbow_check a b (mem_nbT a b h.1) c (mem_nbT b c h.2.1) d
      (mem_nbT c d h.2.2.1) h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem dejter_conjecture_1_3221_false : ¬ DejterConjecture3221 := fun h =>
  h (Fin 32) Gamma32 gamma32_connected gamma32_four_regular gamma32_girthFour
    gamma32_signature_3221 gamma32_isEGC

/-! ## The general family `K₂ □ T(H)`

`H` is a 4-regular multigraph on `W` with a proper 4-edge-colouring: `nb v k` is the other end
of the colour-`k` edge at `v`. It is bipartite with sides `side`, and no two parallel edges have
cyclically adjacent colours. `T(H)` replaces `v` by the square `(v,0)(v,1)(v,2)(v,3)`, and
`prism D = K₂ □ T(H)` has vertices `(v, k, l)`. -/

structure ColouredBipartite (W : Type*) where
  nb : W → Fin 4 → W
  side : W → Bool
  inv : ∀ v k, nb (nb v k) k = v
  bip : ∀ v k, side (nb v k) = !side v
  par : ∀ v k, nb v (k + 1) ≠ nb v k

section Family

variable {W : Type*} (D : ColouredBipartite W)

theorem ColouredBipartite.loop (v : W) (k : Fin 4) : D.nb v k ≠ v := by
  intro h
  have := D.bip v k
  rw [h] at this
  revert this
  cases D.side v <;> decide

/-- A vertex near `(v, k, l)`, in relative form `(H-part, k-offset, l-offset)`: H-part `none`
is `v`, `some j` is `nb v (k + j)`. -/
abbrev RelPos := Option (Fin 4) × Fin 4 × Fin 2

def hpart (v : W) (k : Fin 4) : Option (Fin 4) → W
  | none => v
  | some j => D.nb v (k + j)

def interp (x : W × Fin 4 × Fin 2) (s : RelPos) : W × Fin 4 × Fin 2 :=
  (hpart D x.1 x.2.1 s.1, x.2.1 + s.2.1, x.2.2 + s.2.2)

def idS : RelPos := (none, 0, 0)

/-- Steps: `0` outer edge, `1` spoke, `2` square edge to `k + 1`, `3` square edge to `k - 1`. -/
def sym1 : Fin 4 → RelPos := ![(some 0, 0, 0), (none, 0, 1), (none, 1, 0), (none, 3, 0)]

/-- Composition of relative positions; two H-steps are only composed when they backtrack. -/
def comp (s s' : RelPos) : RelPos :=
  ((match s.1, s'.1 with
    | none, none => none
    | none, some j => some (s.2.1 + j)
    | some i, none => some i
    | some _, some _ => none), s.2.1 + s'.2.1, s.2.2 + s'.2.2)

def compOK (s s' : RelPos) : Bool :=
  match s.1, s'.1 with
  | some i, some j => s.2.1 + j == i
  | _, _ => true

/-- Relative positions that `interp` separates: `some j` occurs only for `j = 0`, or with
`k`-offset `j ∈ {1, 3}`. -/
def validB (s : RelPos) : Bool :=
  match s.1 with
  | none => true
  | some j => j == 0 || (j == s.2.1 && (j == 1 || j == 3))

def sym2 (t t' : Fin 4) : RelPos := comp (sym1 t) (sym1 t')

def rev : Fin 4 → Fin 4 := ![0, 1, 3, 2]

theorem compOK_sym1 : ∀ t t', compOK (sym1 t) (sym1 t') = true := by decide +kernel
theorem valid_sym1 : ∀ t, validB (sym1 t) = true := by decide +kernel
theorem valid_sym2 : ∀ t t', validB (sym2 t t') = true := by decide +kernel
theorem valid_id : validB idS = true := by decide +kernel
theorem sym1_injective : ∀ t t', sym1 t = sym1 t' → t = t' := by decide +kernel
theorem sym1_ne_id : ∀ t, sym1 t ≠ idS := by decide +kernel
theorem sym2_rev : ∀ t, sym2 t (rev t) = idS := by decide +kernel
theorem sym2_ne_sym1 : ∀ t t' t'', sym2 t t' ≠ sym1 t'' := by decide +kernel
theorem valid_adjacent : ∀ (i j dk : Fin 4) (dl dl' : Fin 2), validB (some i, dk, dl) = true →
    validB (some j, dk, dl') = true → i ≠ j → j = i + 1 ∨ i = j + 1 := by decide +kernel

theorem interp_id (x : W × Fin 4 × Fin 2) : interp D x idS = x := by
  obtain ⟨v, k, l⟩ := x
  simp [interp, hpart, idS]

theorem interp_comp (x : W × Fin 4 × Fin 2) (s s' : RelPos) (h : compOK s s' = true) :
    interp D (interp D x s) s' = interp D x (comp s s') := by
  obtain ⟨v, k, l⟩ := x
  obtain ⟨a, dk, dl⟩ := s
  obtain ⟨b, dk', dl'⟩ := s'
  cases a with
  | none => cases b <;> simp [interp, hpart, comp, add_assoc]
  | some i =>
    cases b with
    | none => simp [interp, hpart, comp, add_assoc]
    | some j =>
      simp only [compOK, beq_iff_eq] at h
      simp [interp, hpart, comp, add_assoc, h, D.inv]

theorem interp_inj (x : W × Fin 4 × Fin 2) {s s' : RelPos} (hs : validB s = true)
    (hs' : validB s' = true) (h : interp D x s = interp D x s') : s = s' := by
  obtain ⟨v, k, l⟩ := x
  obtain ⟨a, dk, dl⟩ := s
  obtain ⟨b, dk', dl'⟩ := s'
  simp only [interp, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨h1, rfl, rfl⟩ := h
  suffices a = b by rw [this]
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => exact absurd h1.symm (D.loop v _)
  | some i =>
    cases b with
    | none => exact absurd h1 (D.loop v _)
    | some j =>
      by_contra hij
      have hne : i ≠ j := fun e => hij (by rw [e])
      simp only [hpart] at h1
      rcases valid_adjacent i j dk dl dl hs hs' hne with rfl | rfl
      · rw [← add_assoc] at h1
        exact D.par v (k + i) h1.symm
      · rw [← add_assoc] at h1
        exact D.par v (k + j) h1

def nbr (x : W × Fin 4 × Fin 2) (t : Fin 4) : W × Fin 4 × Fin 2 := interp D x (sym1 t)

theorem nbr2 (x : W × Fin 4 × Fin 2) (t t' : Fin 4) :
    nbr D (nbr D x t) t' = interp D x (sym2 t t') :=
  interp_comp D x _ _ (compOK_sym1 t t')

theorem nbr_injective (x : W × Fin 4 × Fin 2) : Function.Injective (nbr D x) :=
  fun _ _ h => sym1_injective _ _ (interp_inj D x (valid_sym1 _) (valid_sym1 _) h)

/-- `K₂ □ T(H)`. -/
def prism : SimpleGraph (W × Fin 4 × Fin 2) where
  Adj x y := ∃ t, nbr D x t = y
  symm := ⟨fun x y ⟨t, ht⟩ => ⟨rev t, by rw [← ht, nbr2, sym2_rev, interp_id]⟩⟩
  loopless := ⟨fun x ⟨t, ht⟩ =>
    sym1_ne_id t (interp_inj D x (valid_sym1 t) valid_id (ht.trans (interp_id D x).symm))⟩

theorem prism_adj {x y : W × Fin 4 × Fin 2} : (prism D).Adj x y ↔ ∃ t, nbr D x t = y := Iff.rfl

theorem prism_cliqueFree [DecidableEq W] : (prism D).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  obtain ⟨t1, rfl⟩ := hab
  obtain ⟨t2, h2⟩ := hbc
  obtain ⟨t', h'⟩ := hac
  rw [← h', nbr2] at h2
  exact sym2_ne_sym1 t1 t2 t' (interp_inj D a (valid_sym2 _ _) (valid_sym1 _) h2)

theorem prism_connected
    (hconn : ∃ v₀, ∀ w, Relation.ReflTransGen (fun a b => ∃ k, D.nb a k = b) v₀ w) :
    (prism D).Connected := by
  have sq : ∀ v k l, (prism D).Reachable (v, k, l) (v, k + 1, l) := fun v k l =>
    Adj.reachable ⟨2, by simp [nbr, interp, hpart, sym1]⟩
  have sp : ∀ v k, (prism D).Reachable (v, k, 0) (v, k, 1) := fun v k =>
    Adj.reachable ⟨1, by simp [nbr, interp, hpart, sym1]⟩
  have fiber : ∀ v k l, (prism D).Reachable (v, 0, 0) (v, k, l) := by
    intro v k l
    have hk : (prism D).Reachable (v, 0, 0) (v, k, 0) := by
      fin_cases k
      · exact Reachable.refl _
      · exact sq v 0 0
      · exact (sq v 0 0).trans (sq v 1 0)
      · exact ((sq v 0 0).trans (sq v 1 0)).trans (sq v 2 0)
    fin_cases l
    · exact hk
    · exact hk.trans (sp v k)
  have step : ∀ v k, (prism D).Reachable (v, 0, 0) (D.nb v k, 0, 0) := fun v k =>
    (fiber v k 0).trans ((Adj.reachable (G := prism D) ⟨0, by simp [nbr, interp, hpart, sym1]⟩
      : (prism D).Reachable (v, k, 0) (D.nb v k, k, 0)).trans (fiber _ k 0).symm)
  obtain ⟨v₀, hv₀⟩ := hconn
  have base : ∀ w, (prism D).Reachable (v₀, 0, 0) (w, 0, 0) := by
    intro w
    induction hv₀ w with
    | refl => exact Reachable.refl _
    | tail _ hbc ih =>
      obtain ⟨k, rfl⟩ := hbc
      exact ih.trans (step _ k)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨(v₀, 0, 0), ?_⟩
  rintro ⟨w, k, l⟩
  exact (base w).trans (fiber w k l)

/-! ### The colouring, pulled back from `Q₄`

`proj` maps `(v, k, l)` to `(side v, k, l)` in `Q₄ = K₂ □ T(dipole)`. It commutes with the four
steps, so it is injective on neighbourhoods and sends 4-cycles to 4-cycles. -/

abbrev QV := Bool × Fin 4 × Fin 2

def nbrQ (q : QV) : Fin 4 → QV :=
  ![(!q.1, q.2.1, q.2.2), (q.1, q.2.1, q.2.2 + 1), (q.1, q.2.1 + 1, q.2.2), (q.1, q.2.1 + 3, q.2.2)]

def adjQ (a b : QV) : Bool := decide (∃ t, nbrQ a t = b)

/-- The table of `col32N`, with side `A` = `false`. -/
def colQ (a b : QV) : Fin 4 :=
  if a.1 ≠ b.1 then a.2.1 + (if a.2.2 = 0 then 0 else 2)
  else if a.2.1 = b.2.1 then (if a.1 then a.2.1 + 3 else a.2.1 + 1)
  else
    let k := if a.2.1 + 1 = b.2.1 then a.2.1 else b.2.1
    if a.2.2 = 0 then (if a.1 then k + 2 else k + 3) else (if a.1 then k + 1 else k)

def colQS (a b : QV) : Fin 4 := if adjQ a b then colQ a b else 0

theorem colQS_symm : ∀ a b : QV, colQS a b = colQS b a := by decide +kernel

theorem colQ_proper : ∀ (q : QV) (t t' : Fin 4), t ≠ t' →
    colQS q (nbrQ q t) ≠ colQS q (nbrQ q t') := by
  decide +kernel

theorem colQ_rainbow : ∀ (q : QV) (t t2 t1 t3 : Fin 4), t ≠ t1 → sym2 t t2 ≠ idS →
    nbrQ (nbrQ q t) t2 = nbrQ (nbrQ q t1) t3 →
    Rainbow4 (colQS q (nbrQ q t)) (colQS (nbrQ q t) (nbrQ (nbrQ q t) t2))
      (colQS (nbrQ (nbrQ q t) t2) (nbrQ q t1)) (colQS (nbrQ q t1) q) := by
  decide +kernel

def proj (x : W × Fin 4 × Fin 2) : QV := (D.side x.1, x.2.1, x.2.2)

theorem proj_nbr (x : W × Fin 4 × Fin 2) (t : Fin 4) : proj D (nbr D x t) = nbrQ (proj D x) t := by
  obtain ⟨v, k, l⟩ := x
  fin_cases t <;> simp [proj, nbr, interp, hpart, sym1, nbrQ, D.bip]

def prismCol : Sym2 (W × Fin 4 × Fin 2) → Fin 4 :=
  Sym2.lift ⟨fun x y => colQS (proj D x) (proj D y), fun _ _ => colQS_symm _ _⟩

variable [Fintype W] [DecidableEq W]

instance : DecidableRel (prism D).Adj := fun x y =>
  inferInstanceAs (Decidable (∃ t, nbr D x t = y))

theorem filter_adj_eq_map (x : W × Fin 4 × Fin 2) :
    univ.filter ((prism D).Adj x) = univ.map ⟨nbr D x, nbr_injective D x⟩ := by
  ext y
  simp [prism_adj]

theorem prism_fourRegular : FourRegular (prism D) := fun x => by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, filter_adj_eq_map, card_map,
    card_univ, Fintype.card_fin]

/-- Directions `(t₁, t₂)` closing the edge from `u` in direction `t` to a 4-cycle. -/
abbrev Closes (t : Fin 4) (p : Fin 4 × Fin 4) : Prop :=
  p.1 ≠ t ∧ sym2 t p.2 ≠ idS ∧ ∃ t3, sym2 p.1 t3 = sym2 t p.2

def closeCount (t : Fin 4) : ℕ := (univ.filter (Closes t)).card

theorem quadPairs_card (u : W × Fin 4 × Fin 2) (t : Fin 4) :
    (quadPairs (prism D) u (nbr D u t)).card = closeCount t := by
  have : quadPairs (prism D) u (nbr D u t) = (univ.filter (Closes t)).image
      fun p => (nbr D u p.1, nbr D (nbr D u t) p.2) := by
    ext ⟨x, y⟩
    simp only [quadPairs, mem_filter, mem_product, mem_univ, true_and, mem_image,
      Prod.exists, Prod.mk.injEq, prism_adj]
    constructor
    · rintro ⟨⟨⟨t1, rfl⟩, ⟨t2, rfl⟩⟩, ⟨t3, h3⟩, hxv, hyu⟩
      refine ⟨t1, t2, ⟨fun e => hxv (congrArg (nbr D u) e), fun e => hyu
        ((nbr2 D u t t2).trans ((congrArg (interp D u) e).trans (interp_id D u))), t3, ?_⟩, rfl, rfl⟩
      rw [nbr2, nbr2] at h3
      exact interp_inj D u (valid_sym2 _ _) (valid_sym2 _ _) h3
    · rintro ⟨t1, t2, ⟨h1, h2, t3, h3⟩, rfl, rfl⟩
      refine ⟨⟨⟨t1, rfl⟩, ⟨t2, rfl⟩⟩, ⟨t3, by rw [nbr2, nbr2]; exact congrArg _ h3⟩,
        fun e => h1 (nbr_injective D u e), fun e => h2 ?_⟩
      exact interp_inj D u (valid_sym2 _ _) valid_id
        ((nbr2 D u t t2).symm.trans (e.trans (interp_id D u).symm))
  rw [this, card_image_of_injective, closeCount]
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  rw [nbr_injective D u h.1, nbr_injective D _ h.2]

theorem closeCount_multiset :
    (univ : Finset (Fin 4)).val.map closeCount = {3, 2, 2, 1} := by
  decide +kernel

theorem prism_signature_3221 : HasSignature3221 (prism D) := fun u => by
  rw [signature_eq, filter_adj_eq_map, map_val, Multiset.map_map]
  simpa only [Function.comp_def, Function.Embedding.coeFn_mk, quadPairs_card] using
    closeCount_multiset

theorem prism_girthFour [Nonempty W] : GirthFour (prism D) := by
  obtain ⟨v⟩ := ‹Nonempty W›
  exact ⟨prism_cliqueFree D, fourCycles_nonempty_of_signature (v, 0, 0)
    (prism_signature_3221 D _)⟩

theorem prism_isEGC : IsEGC (prism D) := by
  refine ⟨prismCol D, ?_, rainbow_of_quads _ ?_⟩
  · rintro v _ _ ⟨t, rfl⟩ ⟨t', rfl⟩ hne
    simp only [prismCol, Sym2.lift_mk, proj_nbr]
    exact colQ_proper _ t t' fun e => hne (congrArg (nbr D v) e)
  · rintro a b c d ⟨⟨t, rfl⟩, ⟨t2, rfl⟩, hcd, hda, hac, hbd⟩
    obtain ⟨t1, rfl⟩ := hda.symm
    obtain ⟨t3, h3⟩ := hcd.symm
    have hQ := congrArg (proj D) h3
    simp only [proj_nbr] at hQ
    simp only [prismCol, Sym2.lift_mk, proj_nbr]
    refine colQ_rainbow _ t t2 t1 t3 (fun e => hbd (congrArg (nbr D a) e)) (fun e => hac ?_) hQ.symm
    rw [nbr2, e, interp_id]

theorem prism_counterexample [Nonempty W]
    (hconn : ∃ v₀, ∀ w, Relation.ReflTransGen (fun a b => ∃ k, D.nb a k = b) v₀ w) :
    (prism D).Connected ∧ FourRegular (prism D) ∧ GirthFour (prism D) ∧
      HasSignature3221 (prism D) ∧ IsEGC (prism D) :=
  ⟨prism_connected D hconn, prism_fourRegular D, prism_girthFour D, prism_signature_3221 D,
    prism_isEGC D⟩

end Family

/-! ## Doubled cycles

`H = 2C_{2(n+2)}` on `Fin (n + 2) × Bool`: `(i, false)` is joined to `(i, true)` by the edges of
colours `0, 2` and to `(i + 1, true)` by the edges of colours `1, 3`. -/

def dcOff (n : ℕ) (k : Fin 4) : Fin (n + 2) := if k.val % 2 = 0 then 0 else 1

def dcNb (n : ℕ) (x : Fin (n + 2) × Bool) (k : Fin 4) : Fin (n + 2) × Bool :=
  if x.2 then (x.1 - dcOff n k, false) else (x.1 + dcOff n k, true)

theorem parity_succ : ∀ k : Fin 4, ((k + 1).val % 2 = 0) ↔ ¬ (k.val % 2 = 0) := by decide

theorem dcOff_succ (n : ℕ) (k : Fin 4) : dcOff n (k + 1) ≠ dcOff n k := by
  unfold dcOff
  by_cases h : k.val % 2 = 0
  · rw [if_neg ((parity_succ k).not.mpr (not_not.mpr h)), if_pos h]
    exact one_ne_zero
  · rw [if_pos ((parity_succ k).mpr h), if_neg h]
    exact zero_ne_one

def doubledCycle (n : ℕ) : ColouredBipartite (Fin (n + 2) × Bool) where
  nb := dcNb n
  side := Prod.snd
  inv := by
    rintro ⟨i, b⟩ k
    cases b <;> simp [dcNb]
  bip := by
    rintro ⟨i, b⟩ k
    cases b <;> simp [dcNb]
  par := by
    rintro ⟨i, b⟩ k h
    cases b <;> simp [dcNb] at h <;> exact dcOff_succ n k h

theorem doubledCycle_connected (n : ℕ) :
    ∃ v₀, ∀ w, Relation.ReflTransGen (fun a b => ∃ k, (doubledCycle n).nb a k = b) v₀ w := by
  refine ⟨(0, false), ?_⟩
  have up : ∀ i : Fin (n + 2), Relation.ReflTransGen
      (fun a b => ∃ k, (doubledCycle n).nb a k = b) (0, false) (i, false) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih =>
      refine (ih.tail ⟨1, rfl⟩).tail ⟨0, ?_⟩
      simp [doubledCycle, dcNb, dcOff, Fin.coeSucc_eq_succ]
  rintro ⟨i, b⟩
  have hi := up i
  cases b
  · exact hi
  · exact hi.tail ⟨0, by simp [doubledCycle, dcNb, dcOff]⟩

theorem doubledCycle_card (n : ℕ) :
    Fintype.card ((Fin (n + 2) × Bool) × Fin 4 × Fin 2) = 16 * (n + 2) := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- For every `n`, a counterexample to the 3221 half of Dejter's conjecture on `16(n + 2)`
vertices. -/
theorem doubledCycle_counterexample (n : ℕ) :
    Fintype.card ((Fin (n + 2) × Bool) × Fin 4 × Fin 2) = 16 * (n + 2) ∧
      (prism (doubledCycle n)).Connected ∧ FourRegular (prism (doubledCycle n)) ∧
      GirthFour (prism (doubledCycle n)) ∧ HasSignature3221 (prism (doubledCycle n)) ∧
      IsEGC (prism (doubledCycle n)) :=
  ⟨doubledCycle_card n, prism_counterexample _ (doubledCycle_connected n)⟩

end DejterGirthRegularEGC
