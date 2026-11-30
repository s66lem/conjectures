import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# Pereira–Campos Conjecture 3.1 on LP0-snarks is false

A. A. Pereira and C. N. Campos, *The domination and independent domination numbers of some
families of snarks*, Ars Math. Contemp. 25 (2025) #P3.01, conjecture that every LP0-snark `G`
with `7k + σ` vertices, `0 < σ ≤ ⌊k/3⌋`, satisfies `γ(G) = 2k − µ`, where `µ` is the maximum
number of disjoint copies of the 50-vertex graph `G_T^3`.

For every `j ≥ 1` we build the LP0-snark `lp0Snark j`: `k = 6j + 7` blocks (Petersen graph minus
a path on three vertices) joined in a cycle by parallel link edges, central graph made of
`3j + 2` copies of `K_2` on consecutive blocks and one `K_{1,3}` on the last three blocks
(`σ = 1`). We prove it is a snark and exhibit an independent dominating set of size
`11j + 13 = 2k − (j + 1)`. Any family of disjoint 50-vertex sets has `50µ ≤ 7k + 1`, so
`γ ≤ 2k − µ − ⌈4j/25⌉` whatever reading of `G_T^3` is used.
-/

namespace PereiraCamposLP0Snark

open Finset SimpleGraph

/-! ## Graph notions -/

section Notions

variable {V : Type*}

/-- Every vertex has degree three. -/
def IsCubic (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] : Prop :=
  ∀ v, G.degree v = 3

/-- Connected, and deleting any single edge leaves a connected graph. -/
def IsBridgeless (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Connected

/-- A proper edge colouring with three colours: edges sharing an end get different colours. -/
def IsThreeEdgeColorable (G : SimpleGraph V) : Prop :=
  ∃ c : Sym2 V → Fin 3, ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- Snark (Pereira–Campos §2): connected bridgeless cubic graph, not 3-edge-colourable. -/
def IsSnark (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] : Prop :=
  IsCubic G ∧ IsBridgeless G ∧ ¬ IsThreeEdgeColorable G

/-- Every vertex is in `D` or adjacent to a vertex of `D`. -/
def IsDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- A dominating set with no edge inside. -/
def IsIndependentDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsDominatingSet G D ∧ ∀ u ∈ D, ∀ v ∈ D, ¬ G.Adj u v

/-- Domination number `γ(G)`. -/
noncomputable def domNum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ D : Finset V, IsDominatingSet G D ∧ D.card = n}

/-- Independent domination number `i(G)`. -/
noncomputable def indepDomNum (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ D : Finset V, IsIndependentDominatingSet G D ∧ D.card = n}

/-- `µ` pairwise disjoint vertex sets of size `m` (e.g. vertex sets of disjoint copies of a
graph on `m` vertices). -/
def HasDisjointCopies (V : Type*) (m μ : ℕ) : Prop :=
  ∃ S : Fin μ → Finset V, (∀ a, (S a).card = m) ∧ ∀ a b, a ≠ b → Disjoint (S a) (S b)

theorem disjointCopies_bound [Fintype V] [DecidableEq V] {m μ : ℕ}
    (h : HasDisjointCopies V m μ) : m * μ ≤ Fintype.card V := by
  obtain ⟨S, hS, hd⟩ := h
  have hU : (Finset.univ.biUnion S).card = ∑ a, (S a).card :=
    Finset.card_biUnion (by intro a _ b _ hab; exact hd a b hab)
  simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hU
  rw [Nat.mul_comm, ← hU]
  exact Finset.card_le_univ _

theorem reach_step {G : SimpleGraph V} {a b c : V} (h : G.Adj a b) (h' : G.Reachable b c) :
    G.Reachable a c :=
  h.reachable.trans h'

/-- An edge whose ends stay joined after deleting it is not a bridge. -/
theorem isBridgeless_of {G : SimpleGraph V} (hc : G.Connected)
    (h : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v) : IsBridgeless G := by
  refine ⟨hc, fun u v huv => ?_⟩
  have hstep : ∀ a b, G.Adj a b → (G.deleteEdges {s(u, v)}).Reachable a b := by
    intro a b hab
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h _ _ huv
      · exact (h _ _ huv).symm
    · exact (show (G.deleteEdges {s(u, v)}).Adj a b from
        deleteEdges_adj.mpr ⟨hab, by simpa using he⟩).reachable
  have hlift : ∀ a b (p : G.Walk a b), (G.deleteEdges {s(u, v)}).Reachable a b := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
  obtain ⟨v₀⟩ := hc.nonempty
  exact (connected_iff_exists_forall_reachable _).mpr
    ⟨v₀, fun w => hlift _ _ (hc.preconnected v₀ w).some⟩

theorem proper_at {G : SimpleGraph V} {c : Sym2 V → Fin 3}
    (hc : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))
    {u v w : V} (h1 : G.Adj u v) (h2 : G.Adj u w) (hne : v ≠ w) :
    c s(u, v) ≠ c s(u, w) ∧ c s(v, u) ≠ c s(u, w) ∧ c s(u, v) ≠ c s(w, u) ∧
      c s(v, u) ≠ c s(w, u) := by
  have h := hc u v w h1 h2 hne
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [@Sym2.eq_swap _ v u]; exact h
  · rw [@Sym2.eq_swap _ w u]; exact h
  · rw [@Sym2.eq_swap _ v u, @Sym2.eq_swap _ w u]; exact h

end Notions

/-! ## Blocks -/

/-- Vertices of a block `B` = Petersen graph minus a path `p q r` (Pereira–Campos Fig. 5b):
`u v` were adjacent to `p`, `w` to `q`, `x y` to `r`. -/
inductive Lbl
  | u | v | x | y | w | s | t
  deriving DecidableEq

instance : Fintype Lbl :=
  ⟨⟨↑[Lbl.u, Lbl.v, Lbl.x, Lbl.y, Lbl.w, Lbl.s, Lbl.t], by decide⟩, fun a => by cases a <;> decide⟩

theorem card_lbl : Fintype.card Lbl = 7 := rfl

/-- The eight edges of a block. -/
def blockEdge : Lbl → Lbl → Bool
  | .w, .s | .w, .t | .v, .x | .v, .t | .x, .s | .s, .u | .t, .y | .u, .y => true
  | _, _ => false

theorem blockEdge_irrefl (p : Lbl) : blockEdge p p = false := by cases p <;> rfl

/-- Attachment of the deleted path `p q r` (indices `0 1 2`). -/
def pathAttach (a : Lbl) (r : Fin 3) : Bool :=
  match a with
  | .u | .v => r.val == 0
  | .w => r.val == 1
  | .x | .y => r.val == 2
  | _ => false

/-- The block with the path `p q r` put back. -/
def restoredAdj : Lbl ⊕ Fin 3 → Lbl ⊕ Fin 3 → Bool
  | .inl a, .inl b => blockEdge a b || blockEdge b a
  | .inl a, .inr r => pathAttach a r
  | .inr r, .inl a => pathAttach a r
  | .inr r, .inr r' => r.val + 1 == r'.val || r'.val + 1 == r.val

/-- Labels by 2-subsets `{a < b}` of `{0,…,4}`. -/
def petersenLabel : Lbl ⊕ Fin 3 → Fin 5 × Fin 5
  | .inl .u => (0, 1) | .inl .v => (0, 2) | .inl .x => (1, 3) | .inl .y => (2, 3)
  | .inl .w => (0, 3) | .inl .s => (2, 4) | .inl .t => (1, 4)
  | .inr r => ![(3, 4), (1, 2), (0, 4)] r

/-- Disjointness of two 2-subsets: adjacency in the Kneser graph `K(5,2)`. -/
def kneserAdj (e f : Fin 5 × Fin 5) : Bool :=
  e.1 != f.1 && e.1 != f.2 && e.2 != f.1 && e.2 != f.2

/-- The ten vertices of the restored block. -/
def restoredVerts : List (Lbl ⊕ Fin 3) :=
  [.inl .u, .inl .v, .inl .x, .inl .y, .inl .w, .inl .s, .inl .t, .inr 0, .inr 1, .inr 2]

theorem mem_restoredVerts (a : Lbl ⊕ Fin 3) : a ∈ restoredVerts := by
  rcases a with a | r
  · cases a <;> simp [restoredVerts]
  · fin_cases r <;> simp [restoredVerts]

/-- The restored block is the Kneser graph `K(5,2)`, i.e. the Petersen graph (ten distinct
2-subsets, adjacency = disjointness), so the block is the Petersen graph minus the path `p q r`. -/
theorem block_is_petersen_minus_path :
    (∀ a ∈ restoredVerts, ∀ b ∈ restoredVerts,
      restoredAdj a b = kneserAdj (petersenLabel a) (petersenLabel b)) ∧
    (∀ a ∈ restoredVerts, ∀ b ∈ restoredVerts, petersenLabel a = petersenLabel b → a = b) ∧
    (∀ a ∈ restoredVerts, (petersenLabel a).1 < (petersenLabel a).2) := by
  decide +kernel

private def BlockTail (su uy ty ev ex : Fin 3) : Prop :=
  ∀ eu : Fin 3, su ≠ eu → uy ≠ eu → ∀ ey : Fin 3, ty ≠ ey → uy ≠ ey → (ev = eu ↔ ¬ ex = ey)

private instance (su uy ty ev ex : Fin 3) : Decidable (BlockTail su uy ty ev ex) :=
  inferInstanceAs (Decidable (∀ eu : Fin 3, su ≠ eu → uy ≠ eu → ∀ ey : Fin 3, ty ≠ ey →
    uy ≠ ey → (ev = eu ↔ ¬ ex = ey)))

private def BlockMid (wt su vx vt ex : Fin 3) : Prop :=
  ∀ ev : Fin 3, vx ≠ ev → vt ≠ ev → ∀ ty : Fin 3, wt ≠ ty → vt ≠ ty →
    ∀ uy : Fin 3, su ≠ uy → ty ≠ uy → BlockTail su uy ty ev ex

private instance (wt su vx vt ex : Fin 3) : Decidable (BlockMid wt su vx vt ex) :=
  inferInstanceAs (Decidable (∀ ev : Fin 3, vx ≠ ev → vt ≠ ev → ∀ ty : Fin 3, wt ≠ ty →
    vt ≠ ty → ∀ uy : Fin 3, su ≠ uy → ty ≠ uy → BlockTail su uy ty ev ex))

private theorem blockAux : ∀ ws wt : Fin 3, ws ≠ wt → ∀ xs su : Fin 3, ws ≠ xs → ws ≠ su →
    xs ≠ su → ∀ vx : Fin 3, vx ≠ xs → ∀ ex : Fin 3, vx ≠ ex → xs ≠ ex →
    ∀ vt : Fin 3, vx ≠ vt → wt ≠ vt → BlockMid wt su vx vt ex := by
  decide +kernel

/-- **Block lemma.** In every proper 3-edge-colouring of a block with its four link half-edges
`e_u, e_v, e_x, e_y` (the half-edge at `w` only needs `ws ≠ wt`), exactly one of the pairs
`{e_u, e_v}`, `{e_x, e_y}` is monochromatic. -/
theorem block_monochromatic_parity {ws wt vx vt xs su ty uy eu ev ex ey : Fin 3}
    (hw : ws ≠ wt) (hs1 : ws ≠ xs) (hs2 : ws ≠ su) (hs3 : xs ≠ su)
    (ht1 : wt ≠ vt) (ht2 : wt ≠ ty) (ht3 : vt ≠ ty)
    (hu1 : su ≠ uy) (hu2 : su ≠ eu) (hu3 : uy ≠ eu)
    (hv1 : vx ≠ vt) (hv2 : vx ≠ ev) (hv3 : vt ≠ ev)
    (hx1 : vx ≠ xs) (hx2 : vx ≠ ex) (hx3 : xs ≠ ex)
    (hy1 : ty ≠ uy) (hy2 : ty ≠ ey) (hy3 : uy ≠ ey) :
    (ev = eu ↔ ¬ ex = ey) :=
  blockAux ws wt hw xs su hs1 hs2 hs3 vx hx1 ex hx2 hx3 vt hv1 ht1 ev hv2 hv3 ty ht2 ht3
    uy hu1 hy1 eu hu2 hu3 ey hy2 hy3

/-! ## The LP construction (Pereira–Campos §2.2) -/

/-- `i'` follows `i` on the cycle of blocks (indices modulo `k`). -/
def IsNext {k : ℕ} (i i' : Fin k) : Prop :=
  i'.val = i.val + 1 ∨ (i.val + 1 = k ∧ i'.val = 0)

instance {k : ℕ} (i i' : Fin k) : Decidable (IsNext i i') := by
  unfold IsNext; infer_instance

def nxt {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if i.val + 1 < k then i.val + 1 else 0, by have := i.isLt; split <;> omega⟩

theorem val_nxt {k : ℕ} (i : Fin k) : (nxt i).val = if i.val + 1 < k then i.val + 1 else 0 :=
  rfl

theorem isNext_nxt {k : ℕ} (i : Fin k) : IsNext i (nxt i) := by
  unfold IsNext; rw [val_nxt]; split_ifs <;> omega

theorem nxt_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : nxt i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_nxt] at h'
  split_ifs at h' <;> omega

theorem exists_prev {k : ℕ} (i : Fin k) :
    ∃ i₀ : Fin k, i.val = i₀.val + 1 ∨ (i₀.val + 1 = k ∧ i.val = 0) := by
  by_cases h : i.val = 0
  · exact ⟨⟨k - 1, by omega⟩, Or.inr ⟨by show k - 1 + 1 = k; omega, h⟩⟩
  · exact ⟨⟨i.val - 1, by omega⟩, Or.inl (by show i.val = i.val - 1 + 1; omega)⟩

theorem exists_next {k : ℕ} (i : Fin k) :
    ∃ i₁ : Fin k, i₁.val = i.val + 1 ∨ (i.val + 1 = k ∧ i₁.val = 0) := by
  by_cases h : i.val + 1 < k
  · exact ⟨⟨i.val + 1, h⟩, Or.inl rfl⟩
  · exact ⟨⟨0, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩

/-- Vertices of `G_L`: block vertices `(i, a)` (so `w_i = (i, w)`, identified with `z_i`) and
the `σ` link vertices of the central graph. -/
abbrev LPVertex (k σ : ℕ) := (Fin k × Lbl) ⊕ Fin σ

theorem card_vertices (k σ : ℕ) : Fintype.card (LPVertex k σ) = 7 * k + σ := by
  show Fintype.card ((Fin k × Lbl) ⊕ Fin σ) = _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_lbl]
  omega

/-- Edges of `G_L`: block edges; link edges between `B_i` and `B_{i+1}`, parallel
`{x_i v_{i+1}, y_i u_{i+1}}` or crossing `{x_i u_{i+1}, y_i v_{i+1}}` according to `cross i`;
edges of the central graph `C` on `{z_i = w_i} ∪ V_L`. -/
def lpRel {k σ : ℕ} (cross : Fin k → Bool) (C : SimpleGraph (Fin k ⊕ Fin σ)) :
    LPVertex k σ → LPVertex k σ → Prop
  | .inl (i, p), .inl (i', q) =>
      (i = i' ∧ blockEdge p q = true) ∨
      (IsNext i i' ∧ ((cross i = true ∧ ((p = .x ∧ q = .u) ∨ (p = .y ∧ q = .v))) ∨
        (cross i = false ∧ ((p = .x ∧ q = .v) ∨ (p = .y ∧ q = .u))))) ∨
      (p = .w ∧ q = .w ∧ C.Adj (.inl i) (.inl i'))
  | .inr l, .inl (i, q) => q = .w ∧ C.Adj (.inr l) (.inl i)
  | .inl _, .inr _ => False
  | .inr _, .inr _ => False

instance {k σ : ℕ} (cross : Fin k → Bool) (C : SimpleGraph (Fin k ⊕ Fin σ)) [DecidableRel C.Adj] :
    DecidableRel (lpRel cross C) := fun a b => by
  rcases a with ⟨i, p⟩ | l <;> rcases b with ⟨i', q⟩ | l' <;> dsimp only [lpRel] <;>
    infer_instance

/-- The graph `G_L` of the LP construction. -/
def lpGraph {k σ : ℕ} (cross : Fin k → Bool) (C : SimpleGraph (Fin k ⊕ Fin σ)) :
    SimpleGraph (LPVertex k σ) :=
  SimpleGraph.fromRel (lpRel cross C)

theorem lpGraph_adj {k σ : ℕ} {cross : Fin k → Bool} {C : SimpleGraph (Fin k ⊕ Fin σ)}
    {a b : LPVertex k σ} :
    (lpGraph cross C).Adj a b ↔ a ≠ b ∧ (lpRel cross C a b ∨ lpRel cross C b a) :=
  Iff.rfl

instance {k σ : ℕ} (cross : Fin k → Bool) (C : SimpleGraph (Fin k ⊕ Fin σ)) [DecidableRel C.Adj] :
    DecidableRel (lpGraph cross C).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (lpRel cross C a b ∨ lpRel cross C b a)))

/-- Central graph conditions of an LP0-snark: components of `C` are `K_2` or `K_{1,3}`, the
degree-one vertices are exactly `z_0, …, z_{k-1}`, the degree-three vertices are the `σ` link
vertices, and each component meets consecutively indexed blocks. -/
structure IsLP0Central {k σ : ℕ} (C : SimpleGraph (Fin k ⊕ Fin σ)) [DecidableRel C.Adj] :
    Prop where
  leaf_degree : ∀ i, C.degree (.inl i) = 1
  link_degree : ∀ l, C.degree (.inr l) = 3
  no_link_link : ∀ l l', ¬ C.Adj (.inr l) (.inr l')
  pair_consecutive : ∀ i i', C.Adj (.inl i) (.inl i') → IsNext i i' ∨ IsNext i' i
  hub_consecutive : ∀ l, ∃ i₀ i₁ i₂, IsNext i₀ i₁ ∧ IsNext i₁ i₂ ∧
    ∀ z, C.Adj (.inr l) (.inl z) ↔ z = i₀ ∨ z = i₁ ∨ z = i₂

/-- LP0-snark: an LP construction with LP0 central graph that is a snark. -/
def IsLP0Snark {k σ : ℕ} (cross : Fin k → Bool) (C : SimpleGraph (Fin k ⊕ Fin σ))
    [DecidableRel C.Adj] : Prop :=
  IsLP0Central C ∧ IsSnark (lpGraph cross C)

/-! ## Odd cycles of blocks with parallel links are not 3-edge-colourable -/

section Colouring

variable {k σ : ℕ}

theorem adj_blk (cross : Fin k → Bool) (C : SimpleGraph (Fin k ⊕ Fin σ)) (i : Fin k)
    {p q : Lbl} (h : blockEdge p q = true) :
    (lpGraph cross C).Adj (.inl (i, p)) (.inl (i, q)) := by
  rw [lpGraph_adj]
  refine ⟨fun he => ?_, Or.inl (Or.inl ⟨rfl, h⟩)⟩
  simp at he
  subst he
  rw [blockEdge_irrefl] at h
  exact Bool.false_ne_true h

theorem adj_xv (C : SimpleGraph (Fin k ⊕ Fin σ)) {i i' : Fin k} (h : IsNext i i') :
    (lpGraph (fun _ => false) C).Adj (.inl (i, .x)) (.inl (i', .v)) := by
  rw [lpGraph_adj]
  exact ⟨by simp, Or.inl (Or.inr (Or.inl ⟨h, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩))⟩

theorem adj_yu (C : SimpleGraph (Fin k ⊕ Fin σ)) {i i' : Fin k} (h : IsNext i i') :
    (lpGraph (fun _ => false) C).Adj (.inl (i, .y)) (.inl (i', .u)) := by
  rw [lpGraph_adj]
  exact ⟨by simp, Or.inl (Or.inr (Or.inl ⟨h, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩))⟩

/-- The link pair between `B_i` and `B_{i+1}` is monochromatic. -/
def linkMono (c : Sym2 (LPVertex k σ) → Fin 3) (i : Fin k) : Prop :=
  c s(.inl (i, .x), .inl (nxt i, .v)) = c s(.inl (i, .y), .inl (nxt i, .u))

theorem block_step {C : SimpleGraph (Fin k ⊕ Fin σ)} {c : Sym2 (LPVertex k σ) → Fin 3}
    (hc : ∀ u v w, (lpGraph (fun _ => false) C).Adj u v →
      (lpGraph (fun _ => false) C).Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))
    {i b n : Fin k} (hib : IsNext i b) (hbn : IsNext b n) (h1 : b ≠ i) (h2 : b ≠ n) :
    (c s(.inl (i, .x), .inl (b, .v)) = c s(.inl (i, .y), .inl (b, .u)) ↔
      ¬ c s(.inl (b, .x), .inl (n, .v)) = c s(.inl (b, .y), .inl (n, .u))) := by
  have e : ∀ {p q : Lbl}, blockEdge p q = true →
      (lpGraph (fun _ => false) C).Adj (.inl (b, p)) (.inl (b, q)) := fun h => adj_blk _ C b h
  have ws := e (p := .w) (q := .s) rfl
  have wt := e (p := .w) (q := .t) rfl
  have vx := e (p := .v) (q := .x) rfl
  have vt := e (p := .v) (q := .t) rfl
  have xs := e (p := .x) (q := .s) rfl
  have su := e (p := .s) (q := .u) rfl
  have ty := e (p := .t) (q := .y) rfl
  have uy := e (p := .u) (q := .y) rfl
  have lu := (adj_yu C hib).symm
  have lv := (adj_xv C hib).symm
  have rx := adj_xv C hbn
  have ry := adj_yu C hbn
  exact block_monochromatic_parity
    (proper_at hc ws wt (by simp)).1
    (proper_at hc ws.symm xs.symm (by simp)).2.2.2
    (proper_at hc ws.symm su (by simp)).2.1
    (proper_at hc xs.symm su (by simp)).2.1
    (proper_at hc wt.symm vt.symm (by simp)).2.2.2
    (proper_at hc wt.symm ty (by simp)).2.1
    (proper_at hc vt.symm ty (by simp)).2.1
    (proper_at hc su.symm uy (by simp)).2.1
    (proper_at hc su.symm lu (by simp)).2.2.2
    (proper_at hc uy lu (by simp [h1])).2.2.1
    (proper_at hc vx vt (by simp)).1
    (proper_at hc vx lv (by simp [h1])).2.2.1
    (proper_at hc vt lv (by simp)).2.2.1
    (proper_at hc vx.symm xs (by simp)).2.1
    (proper_at hc vx.symm rx (by simp [h2])).2.1
    (proper_at hc xs rx (by simp)).1
    (proper_at hc ty.symm uy.symm (by simp)).2.2.2
    (proper_at hc ty.symm ry (by simp)).2.1
    (proper_at hc uy.symm ry (by simp [h2])).2.1

/-- With all links parallel and `k` odd, `G_L` is not 3-edge-colourable, whatever `C` is. -/
theorem lpGraph_not_colorable (C : SimpleGraph (Fin k ⊕ Fin σ)) (hodd : k % 2 = 1)
    (hk : 3 ≤ k) : ¬ IsThreeEdgeColorable (lpGraph (fun _ => false) C) := by
  rintro ⟨c, hc⟩
  have key : ∀ i : Fin k, linkMono c i ↔ ¬ linkMono c (nxt i) := fun i =>
    block_step hc (isNext_nxt i) (isNext_nxt (nxt i)) (nxt_ne (by omega) i)
      (nxt_ne (by omega) (nxt i)).symm
  have hall : ∀ n (h : n < k), (linkMono c ⟨n, h⟩ ↔ (linkMono c ⟨0, by omega⟩ ↔ n % 2 = 0)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      have e : nxt (⟨n, by omega⟩ : Fin k) = ⟨n + 1, h⟩ :=
        Fin.ext (by rw [val_nxt]; exact if_pos h)
      have hn := key ⟨n, by omega⟩
      rw [e, ih (by omega)] at hn
      have hp : (n + 1) % 2 = 0 ↔ ¬ n % 2 = 0 := by omega
      rw [hp]
      tauto
  have e : nxt (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
    Fin.ext (by rw [val_nxt]; exact if_neg (by show ¬ (k - 1 + 1 < k); omega))
  have hw := key ⟨k - 1, by omega⟩
  rw [e, hall (k - 1) (by omega)] at hw
  have hev : (k - 1) % 2 = 0 := by omega
  by_cases hm : linkMono c ⟨0, by omega⟩
  · exact hw.mp ⟨fun _ => hev, fun _ => hm⟩ hm
  · exact hm ((hw.mpr hm).mpr hev)

end Colouring

/-! ## The counterexample family -/

/-- Central graph for `k = 6j + 7`: `K_2` on `{z_{2m}, z_{2m+1}}` for `2m + 1 < k − 3`, and one
`K_{1,3}` with link vertex `h` on `{z_{k-3}, z_{k-2}, z_{k-1}}`. -/
def centralRel (j : ℕ) : Fin (6 * j + 7) ⊕ Fin 1 → Fin (6 * j + 7) ⊕ Fin 1 → Prop
  | .inl i, .inl i' => i.val % 2 = 0 ∧ i'.val = i.val + 1 ∧ i'.val < 6 * j + 4
  | .inr _, .inl i => 6 * j + 4 ≤ i.val
  | .inl _, .inr _ => False
  | .inr _, .inr _ => False

instance (j : ℕ) : DecidableRel (centralRel j) := fun a b => by
  rcases a with i | l <;> rcases b with i' | l' <;> dsimp only [centralRel] <;> infer_instance

def central (j : ℕ) : SimpleGraph (Fin (6 * j + 7) ⊕ Fin 1) :=
  SimpleGraph.fromRel (centralRel j)

instance (j : ℕ) : DecidableRel (central j).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (centralRel j a b ∨ centralRel j b a)))

/-- The LP0-snark `G_j`: `k = 6j + 7` blocks, all links parallel, central graph `central j`. -/
abbrev lp0Snark (j : ℕ) : SimpleGraph (LPVertex (6 * j + 7) 1) :=
  lpGraph (fun _ => false) (central j)

/-- Block vertex `(i, p)`. -/
abbrev bv {k : ℕ} (i : Fin k) (p : Lbl) : LPVertex k 1 := .inl (i, p)

/-- Membership in the dominating set: block `i ≤ k − 2` contributes `w_i`, `{u_i, v_i}` or
`{x_i, y_i}` according to `i mod 3`; block `k − 1` contributes `{x, y}`; each `K_2` pair of type
`(uv, xy)` contributes `w_{2m+1}`; plus the link vertex. -/
def inD (j : ℕ) : LPVertex (6 * j + 7) 1 → Prop
  | .inl (i, .w) => (i.val % 3 = 0 ∧ i.val < 6 * j + 6) ∨ (i.val % 6 = 5 ∧ i.val < 6 * j + 4)
  | .inl (i, .u) => i.val % 3 = 1
  | .inl (i, .v) => i.val % 3 = 1
  | .inl (i, .x) => i.val % 3 = 2 ∨ i.val = 6 * j + 6
  | .inl (i, .y) => i.val % 3 = 2 ∨ i.val = 6 * j + 6
  | .inl (_, .s) => False
  | .inl (_, .t) => False
  | .inr _ => True

/-- Reduces adjacency, membership and edge-deletion goals for `lp0Snark j` to linear arithmetic
on block indices. -/
macro "lp_arith" : tactic => `(tactic| (simp [bv, lp0Snark, lpGraph_adj, lpRel, IsNext, central,
  centralRel, blockEdge, inD, SimpleGraph.fromRel_adj, SimpleGraph.deleteEdges_adj, Sym2.eq_iff,
  Fin.ext_iff, -Fin.val_eq_zero_iff] <;> omega))

/-- Neighbour-set equality, by cases on the other vertex. -/
macro "nbr_tac" : tactic => `(tactic| (
  ext b
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases b with ⟨i', q⟩ | l'
  · cases q <;> lp_arith
  · lp_arith))

/-- Neighbour-set equality in the central graph. -/
macro "cnbr_tac" : tactic => `(tactic| (
  ext b
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rcases b with i' | l' <;> lp_arith))

section Family

variable (j : ℕ)

theorem lp0Snark_cubic : IsCubic (lp0Snark j) := by
  intro a
  rw [← card_neighborFinset_eq_degree, card_eq_three]
  rcases a with ⟨i, p⟩ | l
  · cases p
    · obtain ⟨i₀, h₀⟩ := exists_prev i
      exact ⟨bv i .s, bv i .y, bv i₀ .y, by lp_arith, by lp_arith, by lp_arith, by nbr_tac⟩
    · obtain ⟨i₀, h₀⟩ := exists_prev i
      exact ⟨bv i .x, bv i .t, bv i₀ .x, by lp_arith, by lp_arith, by lp_arith, by nbr_tac⟩
    · obtain ⟨i₁, h₁⟩ := exists_next i
      exact ⟨bv i .v, bv i .s, bv i₁ .v, by lp_arith, by lp_arith, by lp_arith, by nbr_tac⟩
    · obtain ⟨i₁, h₁⟩ := exists_next i
      exact ⟨bv i .t, bv i .u, bv i₁ .u, by lp_arith, by lp_arith, by lp_arith, by nbr_tac⟩
    · by_cases hA : 6 * j + 4 ≤ i.val
      · exact ⟨bv i .s, bv i .t, .inr 0, by lp_arith, by lp_arith, by lp_arith, by nbr_tac⟩
      by_cases hB : i.val % 2 = 0
      · exact ⟨bv i .s, bv i .t, bv ⟨i.val + 1, by omega⟩ .w, by lp_arith, by lp_arith,
          by lp_arith, by nbr_tac⟩
      · exact ⟨bv i .s, bv i .t, bv ⟨i.val - 1, by omega⟩ .w, by lp_arith, by lp_arith,
          by lp_arith, by nbr_tac⟩
    · exact ⟨bv i .w, bv i .x, bv i .u, by lp_arith, by lp_arith, by lp_arith, by nbr_tac⟩
    · exact ⟨bv i .w, bv i .v, bv i .y, by lp_arith, by lp_arith, by lp_arith, by nbr_tac⟩
  · exact ⟨bv ⟨6 * j + 4, by omega⟩ .w, bv ⟨6 * j + 5, by omega⟩ .w, bv ⟨6 * j + 6, by omega⟩ .w,
      by lp_arith, by lp_arith, by lp_arith, by nbr_tac⟩

theorem lp0Snark_connected : (lp0Snark j).Connected := by
  have blk : ∀ (i : Fin (6 * j + 7)) (p : Lbl), (lp0Snark j).Reachable (bv i p) (bv i .u) := by
    intro i p
    cases p
    · exact Reachable.refl _
    · exact reach_step (b := bv i .x) (by lp_arith) <|
        reach_step (b := bv i .s) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
    · exact reach_step (b := bv i .s) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
    · exact reach_step (by lp_arith) (Reachable.refl _)
    · exact reach_step (b := bv i .s) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
    · exact reach_step (by lp_arith) (Reachable.refl _)
    · exact reach_step (b := bv i .y) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
  have hring : ∀ n (h : n < 6 * j + 7),
      (lp0Snark j).Reachable (bv ⟨0, by omega⟩ .u) (bv ⟨n, h⟩ .u) := by
    intro n
    induction n with
    | zero => intro _; exact Reachable.refl _
    | succ n ih =>
      intro h
      exact (ih (by omega)).trans <| reach_step (b := bv ⟨n, by omega⟩ .y) (by lp_arith) <|
        reach_step (by lp_arith) (Reachable.refl _)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨bv ⟨0, by omega⟩ .u, ?_⟩
  rintro (⟨i, p⟩ | l)
  · exact (hring i.val i.isLt).trans (blk i p).symm
  · exact (hring (6 * j + 4) (by omega)).trans <| (blk ⟨6 * j + 4, by omega⟩ .w).symm.trans <|
      reach_step (by lp_arith) (Reachable.refl _)

theorem lp0Snark_local :
    ∀ u v, (lp0Snark j).Adj u v → ((lp0Snark j).deleteEdges {s(u, v)}).Reachable u v := by
  suffices H : ∀ u v, lpRel (fun _ => false) (central j) u v →
      ((lp0Snark j).deleteEdges {s(u, v)}).Reachable u v by
    rintro u v ⟨-, h | h⟩
    · exact H u v h
    · rw [Sym2.eq_swap]; exact (H v u h).symm
  rintro (⟨i, p⟩ | l) (⟨i', q⟩ | l') h
  · simp only [lpRel] at h
    rcases h with ⟨rfl, hb⟩ | ⟨hn, hl⟩ | ⟨rfl, rfl, hc⟩
    · cases p <;> cases q <;> simp [blockEdge] at hb
      -- (u,y): u s w t y
      · exact reach_step (b := bv i .s) (by lp_arith) <| reach_step (b := bv i .w) (by lp_arith) <|
          reach_step (b := bv i .t) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
      -- (v,x): v t w s x
      · exact reach_step (b := bv i .t) (by lp_arith) <| reach_step (b := bv i .w) (by lp_arith) <|
          reach_step (b := bv i .s) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
      -- (v,t): v x s w t
      · exact reach_step (b := bv i .x) (by lp_arith) <| reach_step (b := bv i .s) (by lp_arith) <|
          reach_step (b := bv i .w) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
      -- (x,s): x v t w s
      · exact reach_step (b := bv i .v) (by lp_arith) <| reach_step (b := bv i .t) (by lp_arith) <|
          reach_step (b := bv i .w) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
      -- (w,s): w t v x s
      · exact reach_step (b := bv i .t) (by lp_arith) <| reach_step (b := bv i .v) (by lp_arith) <|
          reach_step (b := bv i .x) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
      -- (w,t): w s x v t
      · exact reach_step (b := bv i .s) (by lp_arith) <| reach_step (b := bv i .x) (by lp_arith) <|
          reach_step (b := bv i .v) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
      -- (s,u): s w t y u
      · exact reach_step (b := bv i .w) (by lp_arith) <| reach_step (b := bv i .t) (by lp_arith) <|
          reach_step (b := bv i .y) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
      -- (t,y): t w s u y
      · exact reach_step (b := bv i .w) (by lp_arith) <| reach_step (b := bv i .s) (by lp_arith) <|
          reach_step (b := bv i .u) (by lp_arith) <| reach_step (by lp_arith) (Reachable.refl _)
    · simp only [IsNext] at hn
      simp at hl
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      -- x_i s_i u_i y_i u_i' s_i' x_i' v_i'
      · exact reach_step (b := bv i .s) (by lp_arith) <| reach_step (b := bv i .u) (by lp_arith) <|
          reach_step (b := bv i .y) (by lp_arith) <| reach_step (b := bv i' .u) (by lp_arith) <|
          reach_step (b := bv i' .s) (by lp_arith) <| reach_step (b := bv i' .x) (by lp_arith) <|
          reach_step (by lp_arith) (Reachable.refl _)
      -- y_i u_i s_i x_i v_i' x_i' s_i' u_i'
      · exact reach_step (b := bv i .u) (by lp_arith) <| reach_step (b := bv i .s) (by lp_arith) <|
          reach_step (b := bv i .x) (by lp_arith) <| reach_step (b := bv i' .v) (by lp_arith) <|
          reach_step (b := bv i' .x) (by lp_arith) <| reach_step (b := bv i' .s) (by lp_arith) <|
          reach_step (by lp_arith) (Reachable.refl _)
    · simp [central, centralRel, Fin.ext_iff] at hc
      by_cases hd : i'.val = i.val + 1
      -- w_i s_i x_i v_i' t_i' w_i'
      · exact reach_step (b := bv i .s) (by lp_arith) <| reach_step (b := bv i .x) (by lp_arith) <|
          reach_step (b := bv i' .v) (by lp_arith) <| reach_step (b := bv i' .t) (by lp_arith) <|
          reach_step (by lp_arith) (Reachable.refl _)
      -- w_i t_i v_i x_i' s_i' w_i'
      · exact reach_step (b := bv i .t) (by lp_arith) <| reach_step (b := bv i .v) (by lp_arith) <|
          reach_step (b := bv i' .x) (by lp_arith) <| reach_step (b := bv i' .s) (by lp_arith) <|
          reach_step (by lp_arith) (Reachable.refl _)
  · simp only [lpRel] at h
  · simp only [lpRel] at h
    obtain ⟨rfl, hc⟩ := h
    simp [central, centralRel] at hc
    by_cases hd : i'.val = 6 * j + 4
    -- h w_{i'+1} s u_{i'+1} y_i' t_i' w_i'
    · exact reach_step (b := bv ⟨i'.val + 1, by omega⟩ .w) (by lp_arith) <|
        reach_step (b := bv ⟨i'.val + 1, by omega⟩ .s) (by lp_arith) <|
        reach_step (b := bv ⟨i'.val + 1, by omega⟩ .u) (by lp_arith) <|
        reach_step (b := bv i' .y) (by lp_arith) <| reach_step (b := bv i' .t) (by lp_arith) <|
        reach_step (by lp_arith) (Reachable.refl _)
    -- h w_{i'-1} s x_{i'-1} v_i' t_i' w_i'
    · exact reach_step (b := bv ⟨i'.val - 1, by omega⟩ .w) (by lp_arith) <|
        reach_step (b := bv ⟨i'.val - 1, by omega⟩ .s) (by lp_arith) <|
        reach_step (b := bv ⟨i'.val - 1, by omega⟩ .x) (by lp_arith) <|
        reach_step (b := bv i' .v) (by lp_arith) <| reach_step (b := bv i' .t) (by lp_arith) <|
        reach_step (by lp_arith) (Reachable.refl _)
  · simp only [lpRel] at h

theorem lp0Snark_bridgeless : IsBridgeless (lp0Snark j) :=
  isBridgeless_of (lp0Snark_connected j) (lp0Snark_local j)

theorem lp0Snark_not_threeEdgeColorable : ¬ IsThreeEdgeColorable (lp0Snark j) :=
  lpGraph_not_colorable (central j) (by omega) (by omega)

theorem lp0Snark_isSnark : IsSnark (lp0Snark j) :=
  ⟨lp0Snark_cubic j, lp0Snark_bridgeless j, lp0Snark_not_threeEdgeColorable j⟩

theorem central_isLP0 : IsLP0Central (central j) where
  leaf_degree i := by
    rw [← card_neighborFinset_eq_degree, card_eq_one]
    by_cases hA : 6 * j + 4 ≤ i.val
    · exact ⟨.inr 0, by cnbr_tac⟩
    by_cases hB : i.val % 2 = 0
    · exact ⟨.inl ⟨i.val + 1, by omega⟩, by cnbr_tac⟩
    · exact ⟨.inl ⟨i.val - 1, by omega⟩, by cnbr_tac⟩
  link_degree l := by
    rw [← card_neighborFinset_eq_degree, card_eq_three]
    exact ⟨.inl ⟨6 * j + 4, by omega⟩, .inl ⟨6 * j + 5, by omega⟩, .inl ⟨6 * j + 6, by omega⟩,
      by lp_arith, by lp_arith, by lp_arith, by cnbr_tac⟩
  no_link_link l l' := by lp_arith
  pair_consecutive i i' h := by
    revert h; lp_arith
  hub_consecutive l := ⟨⟨6 * j + 4, by omega⟩, ⟨6 * j + 5, by omega⟩, ⟨6 * j + 6, by omega⟩,
    by lp_arith, by lp_arith, fun z => by lp_arith⟩

theorem lp0Snark_isLP0Snark : IsLP0Snark (fun _ => false) (central j) :=
  ⟨central_isLP0 j, lp0Snark_isSnark j⟩

/-! ### The dominating set -/

/-- Enumeration of the dominating set by `5(2j+2) + j + 3 = 11j + 13` indices. -/
def dsMap : (Fin (2 * j + 2) × Fin 5) ⊕ (Fin j ⊕ Fin 3) → LPVertex (6 * j + 7) 1
  | .inl (a, t) => ![bv ⟨3 * a.val, by omega⟩ .w, bv ⟨3 * a.val + 1, by omega⟩ .u,
      bv ⟨3 * a.val + 1, by omega⟩ .v, bv ⟨3 * a.val + 2, by omega⟩ .x,
      bv ⟨3 * a.val + 2, by omega⟩ .y] t
  | .inr (.inl b) => bv ⟨6 * b.val + 5, by omega⟩ .w
  | .inr (.inr t) => ![bv ⟨6 * j + 6, by omega⟩ .x, bv ⟨6 * j + 6, by omega⟩ .y, .inr 0] t

def domSet : Finset (LPVertex (6 * j + 7) 1) := Finset.univ.image (dsMap j)

macro "ds_tac" : tactic => `(tactic| (simp [dsMap, bv, inD, Fin.ext_iff, -Fin.val_eq_zero_iff] at * <;> omega))

theorem dsMap_injective : Function.Injective (dsMap j) := by
  rintro (⟨a, t⟩ | b | t) (⟨a', t'⟩ | b' | t') h
  · fin_cases t <;> fin_cases t' <;> ds_tac
  · fin_cases t <;> ds_tac
  · fin_cases t <;> fin_cases t' <;> ds_tac
  · fin_cases t' <;> ds_tac
  · ds_tac
  · fin_cases t' <;> ds_tac
  · fin_cases t <;> fin_cases t' <;> ds_tac
  · fin_cases t <;> ds_tac
  · fin_cases t <;> fin_cases t' <;> ds_tac

theorem domSet_card : (domSet j).card = 11 * j + 13 := by
  rw [domSet, Finset.card_image_of_injective _ (dsMap_injective j)]
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

variable {j}

theorem mem_domSet {a : LPVertex (6 * j + 7) 1} (h : inD j a) : a ∈ domSet j := by
  simp only [domSet, Finset.mem_image, Finset.mem_univ, true_and]
  rcases a with ⟨i, p⟩ | l
  · cases p <;> simp only [inD] at h
    · exact ⟨.inl (⟨i.val / 3, by omega⟩, 1), by ds_tac⟩
    · exact ⟨.inl (⟨i.val / 3, by omega⟩, 2), by ds_tac⟩
    · rcases h with h | h
      · exact ⟨.inl (⟨i.val / 3, by omega⟩, 3), by ds_tac⟩
      · exact ⟨.inr (.inr 0), by ds_tac⟩
    · rcases h with h | h
      · exact ⟨.inl (⟨i.val / 3, by omega⟩, 4), by ds_tac⟩
      · exact ⟨.inr (.inr 1), by ds_tac⟩
    · rcases h with h | h
      · exact ⟨.inl (⟨i.val / 3, by omega⟩, 0), by ds_tac⟩
      · exact ⟨.inr (.inl ⟨i.val / 6, by omega⟩), by ds_tac⟩
  · exact ⟨.inr (.inr 2), by ds_tac⟩

theorem inD_of_mem {a : LPVertex (6 * j + 7) 1} (h : a ∈ domSet j) : inD j a := by
  simp only [domSet, Finset.mem_image, Finset.mem_univ, true_and] at h
  obtain ⟨x, rfl⟩ := h
  rcases x with ⟨b, t⟩ | b | t
  · fin_cases t <;> ds_tac
  · ds_tac
  · fin_cases t <;> ds_tac

variable (j)

theorem domSet_dominating : IsDominatingSet (lp0Snark j) (domSet j) := by
  intro a
  by_cases hv : inD j a
  · exact Or.inl (mem_domSet hv)
  right
  rcases a with ⟨i, p⟩ | l
  · cases p
    · simp only [inD] at hv
      by_cases h : i.val % 3 = 2 ∨ i.val = 6 * j + 6
      · exact ⟨bv i .y, mem_domSet (by lp_arith), by lp_arith⟩
      · obtain ⟨i₀, h₀⟩ := exists_prev i
        exact ⟨bv i₀ .y, mem_domSet (by lp_arith), by lp_arith⟩
    · simp only [inD] at hv
      by_cases h : i.val % 3 = 2 ∨ i.val = 6 * j + 6
      · exact ⟨bv i .x, mem_domSet (by lp_arith), by lp_arith⟩
      · obtain ⟨i₀, h₀⟩ := exists_prev i
        exact ⟨bv i₀ .x, mem_domSet (by lp_arith), by lp_arith⟩
    · simp only [inD] at hv
      by_cases h : i.val % 3 = 1
      · exact ⟨bv i .v, mem_domSet (by lp_arith), by lp_arith⟩
      · obtain ⟨i₁, h₁⟩ := exists_next i
        exact ⟨bv i₁ .v, mem_domSet (by lp_arith), by lp_arith⟩
    · simp only [inD] at hv
      by_cases h : i.val % 3 = 1
      · exact ⟨bv i .u, mem_domSet (by lp_arith), by lp_arith⟩
      · obtain ⟨i₁, h₁⟩ := exists_next i
        exact ⟨bv i₁ .u, mem_domSet (by lp_arith), by lp_arith⟩
    · simp only [inD] at hv
      by_cases hA : 6 * j + 4 ≤ i.val
      · exact ⟨.inr 0, mem_domSet (by lp_arith), by lp_arith⟩
      by_cases hB : i.val % 6 = 1
      · exact ⟨bv ⟨i.val - 1, by omega⟩ .w, mem_domSet (by lp_arith), by lp_arith⟩
      · exact ⟨bv ⟨i.val + 1, by omega⟩ .w, mem_domSet (by lp_arith), by lp_arith⟩
    · by_cases h0 : i.val % 3 = 0 ∧ i.val < 6 * j + 6
      · exact ⟨bv i .w, mem_domSet (by lp_arith), by lp_arith⟩
      by_cases h1 : i.val % 3 = 1
      · exact ⟨bv i .u, mem_domSet (by lp_arith), by lp_arith⟩
      · exact ⟨bv i .x, mem_domSet (by lp_arith), by lp_arith⟩
    · by_cases h0 : i.val % 3 = 0 ∧ i.val < 6 * j + 6
      · exact ⟨bv i .w, mem_domSet (by lp_arith), by lp_arith⟩
      by_cases h1 : i.val % 3 = 1
      · exact ⟨bv i .v, mem_domSet (by lp_arith), by lp_arith⟩
      · exact ⟨bv i .y, mem_domSet (by lp_arith), by lp_arith⟩
  · exact absurd trivial hv

theorem domSet_independent : ∀ a ∈ domSet j, ∀ b ∈ domSet j, ¬ (lp0Snark j).Adj a b := by
  intro a ha b hb
  have hA := inD_of_mem ha
  have hB := inD_of_mem hb
  rcases a with ⟨i, p⟩ | l <;> rcases b with ⟨i', q⟩ | l'
  · cases p <;> cases q <;> simp only [inD] at hA hB <;> lp_arith
  · cases p <;> simp only [inD] at hA <;> lp_arith
  · cases q <;> simp only [inD] at hB <;> lp_arith
  · lp_arith

/-- An independent dominating set of size `11j + 13 = 2k − (j + 1)`. -/
theorem lp0Snark_domSet :
    IsIndependentDominatingSet (lp0Snark j) (domSet j) ∧ (domSet j).card = 11 * j + 13 ∧
    domNum (lp0Snark j) ≤ 11 * j + 13 ∧ indepDomNum (lp0Snark j) ≤ 11 * j + 13 := by
  have hI : IsIndependentDominatingSet (lp0Snark j) (domSet j) :=
    ⟨domSet_dominating j, domSet_independent j⟩
  refine ⟨hI, domSet_card j, ?_, ?_⟩
  · calc domNum (lp0Snark j) ≤ (domSet j).card := Nat.sInf_le ⟨domSet j, hI.1, rfl⟩
      _ = 11 * j + 13 := domSet_card j
  · calc indepDomNum (lp0Snark j) ≤ (domSet j).card := Nat.sInf_le ⟨domSet j, hI, rfl⟩
      _ = 11 * j + 13 := domSet_card j

end Family

/-! ## Main results -/

/-- **Conjecture 3.1 fails for every `j ≥ 1`.** `lp0Snark j` is an LP0-snark on `7k + 1`
vertices with `k = 6j + 7`, `σ = 1`, `0 < σ ≤ ⌊k/3⌋`, and for every `µ` with `50µ ≤ 7k + 1`
(in particular the paper's `µ`, by `pereira_campos_mu_bound`),
`γ + ⌊(4j + 24)/25⌋ ≤ 2k − µ`; the gap `⌈4j/25⌉` is unbounded. -/
theorem pereira_campos_conjecture_3_1_false_infinite (j : ℕ) (hj : 1 ≤ j) :
    IsLP0Snark (fun _ => false) (central j) ∧
    Fintype.card (LPVertex (6 * j + 7) 1) = 7 * (6 * j + 7) + 1 ∧
    (0 < 1 ∧ 1 ≤ (6 * j + 7) / 3) ∧
    ∀ μ : ℕ, 50 * μ ≤ 7 * (6 * j + 7) + 1 →
      domNum (lp0Snark j) + (4 * j + 24) / 25 ≤ 2 * (6 * j + 7) - μ ∧
      domNum (lp0Snark j) < 2 * (6 * j + 7) - μ := by
  have hD := (lp0Snark_domSet j).2.2.1
  refine ⟨lp0Snark_isLP0Snark j, card_vertices _ _, ⟨Nat.one_pos, by omega⟩, fun μ hμ => ?_⟩
  constructor <;> omega

/-- Any `µ` disjoint copies of a 50-vertex graph (such as `G_T^3`) in `lp0Snark j` satisfy
`50µ ≤ 7k + 1`. -/
theorem pereira_campos_mu_bound (j μ : ℕ) (h : HasDisjointCopies (LPVertex (6 * j + 7) 1) 50 μ) :
    50 * μ ≤ 7 * (6 * j + 7) + 1 := by
  have := disjointCopies_bound h
  rwa [card_vertices] at this

theorem pereira_campos_conjecture_3_1_false_packing (j : ℕ) (hj : 1 ≤ j) (μ : ℕ)
    (h : HasDisjointCopies (LPVertex (6 * j + 7) 1) 50 μ) :
    domNum (lp0Snark j) + (4 * j + 24) / 25 ≤ 2 * (6 * j + 7) - μ ∧
    domNum (lp0Snark j) < 2 * (6 * j + 7) - μ :=
  (pereira_campos_conjecture_3_1_false_infinite j hj).2.2.2 μ (pereira_campos_mu_bound j μ h)

/-- **Smallest member** (`j = 1`, `k = 13`, `n = 92`, `σ = 1`): `γ ≤ 24 < 25 ≤ 26 − µ`. -/
theorem pereira_campos_conjecture_3_1_false_n92 :
    IsLP0Snark (fun _ => false) (central 1) ∧
    Fintype.card (LPVertex (6 * 1 + 7) 1) = 92 ∧
    domNum (lp0Snark 1) ≤ 24 ∧
    ∀ μ : ℕ, 50 * μ ≤ 92 → μ ≤ 1 ∧ domNum (lp0Snark 1) < 25 ∧ 25 ≤ 26 - μ := by
  have hD := (lp0Snark_domSet 1).2.2.1
  refine ⟨lp0Snark_isLP0Snark 1, by rw [card_vertices], by omega,
    fun μ hμ => ⟨by omega, by omega, by omega⟩⟩

end PereiraCamposLP0Snark
