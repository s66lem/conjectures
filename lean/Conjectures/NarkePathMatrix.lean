import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-! # Two positive path eigenvalues on seven vertices -/

namespace NarkePathMatrix

open SimpleGraph Matrix

variable {V : Type*}

/-- The list records the internal vertices in order. The empty list represents an edge. -/
structure SimplePath (G : SimpleGraph V) (u v : V) (p : List V) : Prop where
  distinct : u ≠ v
  avoidsLeft : u ∉ p
  avoidsRight : v ∉ p
  nodup : p.Nodup
  chain : p.IsChain G.Adj
  firstEdge : G.Adj u (p.headD v)
  lastEdge : G.Adj (p.getLastD u) v

def InternallyDisjointPaths (G : SimpleGraph V) (u v : V) (F : Finset (List V)) : Prop :=
  (∀ p ∈ F, SimplePath G u v p) ∧
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ w ∈ p, w ∉ q

noncomputable def maxDisjointPaths [Finite V] (G : SimpleGraph V) (u v : V) : ℕ :=
  sSup {k | ∃ F : Finset (List V), InternallyDisjointPaths G u v F ∧ F.card = k}

noncomputable def pathMatrix [Finite V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ :=
  fun u v => if u = v then 0 else (maxDisjointPaths G u v : ℝ)

def IsTwoConnected [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ x : V, (G.induce {x}ᶜ).Connected

private lemma bound_by_neighbors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {F : Finset (List V)} (hF : InternallyDisjointPaths G u v F)
    (a d : V) (pick : List V → V) (hadj : ∀ p ∈ F, G.Adj a (pick p))
    (havoid : ∀ p ∈ F, d ∉ p) (hnil : pick [] = d)
    (hmem : ∀ p, p ≠ [] → pick p ∈ p) : F.card ≤ (G.neighborFinset a).card := by
  apply Finset.card_le_card_of_injOn pick
  · intro p hp
    exact (G.mem_neighborFinset _ _).mpr (hadj p hp)
  · intro p hp q hq heq
    by_contra hpq
    by_cases hp0 : p = []
    · subst p
      apply havoid q hq
      simpa only [← heq, hnil] using hmem q (Ne.symm hpq)
    by_cases hq0 : q = []
    · subst q
      apply havoid p hp
      simpa only [heq, hnil] using hmem p hp0
    exact hF.2 p hp q hq hpq (pick p) (hmem p hp0) (heq ▸ hmem q hq0)

private lemma endpoint_bounds [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {F : Finset (List V)} (h : InternallyDisjointPaths G u v F) :
    F.card ≤ (G.neighborFinset u).card ∧ F.card ≤ (G.neighborFinset v).card := by
  constructor
  · apply bound_by_neighbors h u v (fun p => p.headD v) (fun p hp => (h.1 p hp).firstEdge)
      (fun p hp => (h.1 p hp).avoidsRight) rfl
    intro p hp
    cases p <;> simp_all
  · apply bound_by_neighbors h v u (fun p => p.getLastD u) (fun p hp => (h.1 p hp).lastEdge.symm)
      (fun p hp => (h.1 p hp).avoidsLeft) rfl
    intro p hp
    simp [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hp]

/-- The supremum is an attained maximum for every finite graph. -/
theorem maxDisjointPaths_isGreatest [Fintype V] (G : SimpleGraph V) (u v : V) :
    IsGreatest {k | ∃ F : Finset (List V), InternallyDisjointPaths G u v F ∧ F.card = k}
      (maxDisjointPaths G u v) := by
  classical
  suffices hb : BddAbove {k | ∃ F : Finset (List V), InternallyDisjointPaths G u v F ∧ F.card = k} by
    exact ⟨Nat.sSup_mem ⟨0, ∅, by simp [InternallyDisjointPaths], rfl⟩ hb, fun _ => le_csSup hb⟩

  refine ⟨(G.neighborFinset u).card, ?_⟩
  rintro k ⟨F, hF, rfl⟩
  exact (endpoint_bounds hF).1

/-- The direct edge and the paths using one common neighbor. -/
private def shortFamily [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : Finset (List V) :=
  (if G.Adj u v then {[]} else ∅) ∪
    ((G.neighborFinset u ∩ G.neighborFinset v).image fun w => [w])

private lemma shortFamily_valid [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) :
    InternallyDisjointPaths G u v (shortFamily G u v) := by
  have describe (p : List V) (hp : p ∈ shortFamily G u v) :
      (p = [] ∧ G.Adj u v) ∨ ∃ w, p = [w] ∧ G.Adj u w ∧ G.Adj v w := by
    rcases Finset.mem_union.mp hp with hd | hs
    · by_cases ha : G.Adj u v
      · exact Or.inl ⟨by simpa [ha] using hd, ha⟩
      · simp [ha] at hd
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
      exact Or.inr ⟨w, rfl, (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1,
        (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).2⟩
  constructor
  · intro p hp
    rcases describe p hp with ⟨rfl, huv⟩ | ⟨w, rfl, hu, hv⟩
    · exact ⟨hne, by simp, by simp, by simp, by simp, huv, huv⟩
    · exact ⟨hne, by simpa using hu.ne, by simpa using hv.ne, by simp, by simp, hu, hv.symm⟩
  · intro p hp q hq hpq w hw
    rcases describe p hp with ⟨rfl, _⟩ | ⟨a, rfl, _⟩ <;>
      rcases describe q hq with ⟨rfl, _⟩ | ⟨b, rfl, _⟩ <;> simp_all

abbrev Vertex := Fin 7

def G7 : SimpleGraph Vertex where
  Adj i j := i ≠ j ∧ (i.val < 2 ∨ j.val < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G7.Adj := fun i j => inferInstanceAs
  (Decidable (i ≠ j ∧ (i.val < 2 ∨ j.val < 2)))

private lemma connected_of_hub {W : Type*} {G : SimpleGraph W} (a : W)
    (ha : ∀ w, a ≠ w → G.Adj a w) : G.Connected := by
  apply (connected_iff_exists_forall_reachable G).mpr
  refine ⟨a, fun w => ?_⟩
  by_cases h : a = w
  · subst w; exact Reachable.rfl
  · exact (ha w h).reachable

theorem G7_twoConnected : IsTwoConnected G7 := by
  refine ⟨by decide, connected_of_hub 0 (fun _ h => ⟨h, Or.inl (by decide)⟩), fun x => ?_⟩
  obtain ⟨a, hax, ha⟩ : ∃ a : Vertex, a ≠ x ∧ a.val < 2 := by
    by_cases hx : x = 0
    · subst x; exact ⟨1, by decide, by decide⟩
    · exact ⟨0, Ne.symm hx, by decide⟩
  apply connected_of_hub (⟨a, hax⟩ : {z : Vertex // z ∈ ({x} : Set Vertex)ᶜ})
  intro w hw
  exact ⟨fun h => hw (Subtype.ext h), Or.inl ha⟩

private def entry (i j : Vertex) : ℕ :=
  if i = j then 0 else if i.val < 2 ∧ j.val < 2 then 6 else 2

private lemma entries_off_diagonal : ∀ i j : Vertex, i ≠ j →
    (shortFamily G7 i j).card = entry i j ∧
    min (G7.neighborFinset i).card (G7.neighborFinset j).card = entry i j := by decide

theorem pathMatrix_G7 (i j : Vertex) : pathMatrix G7 i j =
    (if i = j then 0 else if i.val < 2 ∧ j.val < 2 then 6 else 2 : ℝ) := by
  by_cases h : i = j
  · simp [pathMatrix, h]
  have hm := maxDisjointPaths_isGreatest G7 i j
  obtain ⟨F, hF, hcard⟩ := hm.1
  obtain ⟨hshort, hmin⟩ := entries_off_diagonal i j h
  have hlow := hm.2 ⟨shortFamily G7 i j, shortFamily_valid G7 h, hshort⟩
  have hu := endpoint_bounds hF
  have hhi := le_min hu.1 hu.2
  rw [hcard, hmin] at hhi
  have heq := le_antisymm hhi hlow
  simp [pathMatrix, h, heq, entry]

theorem pathMatrix_G7_symmetric : (pathMatrix G7).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [pathMatrix_G7, eq_comm, and_comm]

/-- Coordinates on the subspace constant on each of the two vertex classes. -/
def blockVector (a b : ℝ) (i : Vertex) : ℝ := if i.val < 2 then a else b

private lemma mulVec_blockVector (a b : ℝ) :
    (pathMatrix G7).mulVec (blockVector a b) = blockVector (6 * a + 10 * b) (4 * a + 8 * b) := by
  funext i
  fin_cases i <;> simp (config := { decide := true }) [Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, pathMatrix_G7, blockVector] <;> ring

/-- The Gram matrix in the hub and leaf indicator basis has entries 12, 20, 20, 40. -/
theorem gram_certificate (a b : ℝ) :
    dotProduct (blockVector a b) ((pathMatrix G7).mulVec (blockVector a b)) =
      12 * a ^ 2 + 40 * a * b + 40 * b ^ 2 ∧
    (a ≠ 0 ∨ b ≠ 0 → 0 < dotProduct (blockVector a b) ((pathMatrix G7).mulVec (blockVector a b))) := by
  rw [mulVec_blockVector]
  have h : dotProduct (blockVector a b) (blockVector (6 * a + 10 * b) (4 * a + 8 * b)) =
      12 * a ^ 2 + 40 * a * b + 40 * b ^ 2 := by
    simp (config := { decide := true }) [dotProduct, Fin.sum_univ_succ, blockVector]
    ring
  refine ⟨h, fun hn => ?_⟩
  rw [h]
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := hn.resolve_right (by simp)
    nlinarith [sq_pos_of_ne_zero ha]
  · nlinarith [sq_nonneg (3 * a + 5 * b), sq_pos_of_ne_zero hb]

noncomputable def eigenVector (a : ℝ) : Vertex → ℝ := blockVector 10 (a - 6)

private lemma eigen_eq (a : ℝ) (ha : a ^ 2 - 14 * a + 8 = 0) :
    (pathMatrix G7).mulVec (eigenVector a) = a • eigenVector a := by
  unfold eigenVector
  rw [mulVec_blockVector]
  funext i
  by_cases hi : i.val < 2 <;> simp [blockVector, hi] <;> nlinarith

private lemma eigen_nonzero (a : ℝ) : eigenVector a ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [eigenVector, blockVector] at h0

theorem explicit_positive_eigenpairs : ∀ a ∈ ({7 + Real.sqrt 41, 7 - Real.sqrt 41} : Finset ℝ),
    0 < a ∧ eigenVector a ≠ 0 ∧ (pathMatrix G7).mulVec (eigenVector a) = a • eigenVector a := by
  intro a ha
  have hs : Real.sqrt 41 ^ 2 = 41 := by norm_num
  have hp : 0 < Real.sqrt 41 := by positivity
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> exact ⟨by nlinarith, eigen_nonzero _, eigen_eq _ (by nlinarith)⟩

theorem hermitian_positive_count_ge_two :
    2 ≤ (Finset.univ.filter (fun i => 0 < pathMatrix_G7_symmetric.eigenvalues i)).card := by
  classical
  let vals : Finset ℝ := {7 + Real.sqrt 41, 7 - Real.sqrt 41}
  let pos := Finset.univ.filter (fun i => 0 < pathMatrix_G7_symmetric.eigenvalues i)
  have hsub : vals ⊆ pos.image pathMatrix_G7_symmetric.eigenvalues := by
    intro a ha
    obtain ⟨hpos, hx, he⟩ := explicit_positive_eigenpairs a ha
    have hv : Module.End.HasEigenvector (pathMatrix G7).toLin' a (eigenVector a) :=
      ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩
    have hm := (Module.End.hasEigenvalue_of_hasEigenvector hv).mem_spectrum
    rw [Matrix.spectrum_toLin', pathMatrix_G7_symmetric.spectrum_real_eq_range_eigenvalues] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hpos⟩, hi⟩
  have hne : 7 + Real.sqrt 41 ≠ 7 - Real.sqrt 41 := by
    have hs : 0 < Real.sqrt 41 := by positivity
    linarith
  calc
    2 = vals.card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ pos.card := Finset.card_image_le

/-- Both conjectures predict one positive eigenvalue for this single 2-connected block. -/
theorem single_block_counterexample : IsTwoConnected G7 ∧
    (Finset.univ.filter (fun i => 0 < pathMatrix_G7_symmetric.eigenvalues i)).card ≠ 1 :=
  ⟨G7_twoConnected, by have := hermitian_positive_count_ge_two; omega⟩

end NarkePathMatrix
