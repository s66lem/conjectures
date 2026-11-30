import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Choose

/-! # Super ASD-antimagic labelings (Pancahayani et al., Conjecture 3.1) -/

namespace PancahayaniASDAntimagic

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Only endpoints occur, and a shared endpoint counts once within each part. -/
noncomputable def endpoints (A : Finset G.edgeSet) : Finset V := by
  classical
  exact univ.filter fun v => ∃ e ∈ A, v ∈ (e : Sym2 V)

/-- The graph on the endpoints with exactly the specified edges. -/
noncomputable def partGraph (A : Finset G.edgeSet) : SimpleGraph (endpoints A) :=
  (SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))).induce
    (endpoints A : Set V)

variable {t : ℕ}

def IsEdgePartition (A : Fin t → Finset G.edgeSet) : Prop :=
  (∀ i, (A i).Nonempty) ∧ ∀ e, ∃! i, e ∈ A i

variable [Fintype G.edgeSet]

abbrev TotalLabeling (G : SimpleGraph V) [Fintype G.edgeSet] :=
  V ⊕ G.edgeSet ≃ Fin (Fintype.card V + Fintype.card G.edgeSet)

def label (f : TotalLabeling G) (x : V ⊕ G.edgeSet) : ℕ := (f x).val + 1

def ExtendsVertices (f : TotalLabeling G) (v : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ x, label f (.inl x) = (v x).val + 1

def IsSuper (f : TotalLabeling G) : Prop := ∃ v, ExtendsVertices f v

noncomputable def weight (f : TotalLabeling G) (A : Finset G.edgeSet) : ℕ :=
  (∑ x ∈ endpoints A, label f (.inl x)) + ∑ e ∈ A, label f (.inr e)

/-- Omit one edge label while retaining all endpoint labels. -/
noncomputable def remainder (f : TotalLabeling G) (A : Finset G.edgeSet)
    (r : G.edgeSet) : ℕ :=
  (∑ x ∈ endpoints A, label f (.inl x)) + ∑ e ∈ A.erase r, label f (.inr e)

private noncomputable def edgeSplit {E : Type*} (r : Fin t → E)
    (hr : Function.Injective r) : {e // e ∉ Set.range r} ⊕ Fin t ≃ E := by
  classical
  exact ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective r hr)).trans
    (Equiv.sumComm _ _)).trans (Equiv.Set.sumCompl (Set.range r))

/-- Every prescribed vertex numbering extends. Sorting by the weights with a reserved
edge omitted gives strictly increasing completed weights. -/
theorem edge_partition_super_labeling (A : Fin t → Finset G.edgeSet)
    (hA : IsEdgePartition A) (v : V ≃ Fin (Fintype.card V)) :
    ∃ f : TotalLabeling G, ExtendsVertices f v ∧ IsSuper f ∧
      Function.Injective (fun i => weight f (A i)) ∧
      ∃ r : Fin t → G.edgeSet, (∀ i, r i ∈ A i) ∧
        StrictMono ((fun i => weight f (A i)) ∘
          Tuple.sort (fun i => remainder f (A i) (r i))) := by
  classical
  obtain ⟨hne, hcover⟩ := hA
  choose r hr using hne
  have uniquePart {e : G.edgeSet} {i j : Fin t} (hi : e ∈ A i) (hj : e ∈ A j) :
      i = j := (hcover e).unique hi hj
  have hinj : Function.Injective r := fun i j h =>
    uniquePart (hr i) (h ▸ hr j)
  let U := {e : G.edgeSet // e ∉ Set.range r}
  let split : U ⊕ Fin t ≃ G.edgeSet := edgeSplit r hinj
  have hcard : Fintype.card U + t = Fintype.card G.edgeSet := by
    simpa using Fintype.card_congr split
  let number := Fintype.equivFin U
  let p := Fintype.card V
  let k := Fintype.card U
  let low (e : G.edgeSet) : ℕ :=
    if h : e ∉ Set.range r then p + (number ⟨e, h⟩).val + 1 else 0
  let base (i : Fin t) :=
    (∑ x ∈ endpoints (A i), ((v x).val + 1)) + ∑ e ∈ (A i).erase (r i), low e
  let σ := Tuple.sort base
  let edgeNumber : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) :=
    ((split.symm.trans (Equiv.sumCongr number σ.symm)).trans finSumFinEquiv).trans
      (finCongr hcard)
  let f : TotalLabeling G := (Equiv.sumCongr v edgeNumber).trans finSumFinEquiv
  have hv : ExtendsVertices f v := fun _ => rfl
  have hfree {i : Fin t} {e : G.edgeSet} (he : e ∈ (A i).erase (r i)) :
      e ∉ Set.range r := by
    obtain ⟨hneq, hmem⟩ := mem_erase.mp he
    rintro ⟨j, rfl⟩
    exact hneq (congrArg r (uniquePart (hr j) hmem))
  have hlo {i : Fin t} {e : G.edgeSet} (he : e ∈ (A i).erase (r i)) :
      label f (.inr e) = low e := by
    have h := hfree he
    have hs : split.symm e = .inl ⟨e, h⟩ := split.symm_apply_eq.mpr rfl
    unfold low
    rw [dif_pos h]
    simp [label, f, edgeNumber, hs, p]
  have hhi (i : Fin t) : label f (.inr (r i)) = p + (k + (σ.symm i).val) + 1 := by
    have hs : split.symm (r i) = .inr i := split.symm_apply_eq.mpr rfl
    simp [label, f, edgeNumber, hs, p, k]
  have hbase (i : Fin t) : remainder f (A i) (r i) = base i := by
    unfold remainder base
    simp only [hv _]
    exact congrArg (_ + ·) (sum_congr rfl fun _ he => hlo he)
  have hw (i : Fin t) : weight f (A i) = base i + (p + (k + (σ.symm i).val) + 1) := by
    rw [← hbase, ← hhi]
    unfold weight remainder
    rw [Nat.add_assoc, sum_erase_add _ _ (hr i)]
  have hmono : StrictMono ((fun i => weight f (A i)) ∘ σ) := by
    intro i j hij
    have hb : base (σ i) ≤ base (σ j) := Tuple.monotone_sort base hij.le
    simp only [Function.comp_apply, hw, Equiv.symm_apply_apply]
    have hij' : i.val < j.val := hij
    omega
  refine ⟨f, hv, ⟨v, hv⟩, ?_, r, hr, ?_⟩
  · intro i j hij
    have he : σ.symm i = σ.symm j := hmono.injective (by simpa using hij)
    exact σ.symm.injective he
  · simpa only [hbase] using hmono

/-- The triangular size bounds and the successive proper-subgraph condition of an ASD. -/
def IsASD (A : Fin t → Finset G.edgeSet) : Prop :=
  0 < t ∧ (t + 1).choose 2 ≤ Fintype.card G.edgeSet ∧
    Fintype.card G.edgeSet < (t + 2).choose 2 ∧ IsEdgePartition A ∧
    ∀ (i : Fin t) (h : i.val + 1 < t), ∃ B ⊂ A ⟨i.val + 1, h⟩,
      Nonempty (partGraph (A i) ≃g partGraph B)

def IsASDGraph (G : SimpleGraph V) [Fintype G.edgeSet] : Prop :=
  ∃ t, ∃ A : Fin t → Finset G.edgeSet, IsASD A

def IsASDAntimagic (G : SimpleGraph V) [Fintype G.edgeSet] : Prop :=
  ∃ t, ∃ A : Fin t → Finset G.edgeSet, IsASD A ∧
    ∃ f : TotalLabeling G, Function.Injective (fun i => weight f (A i))

def IsSuperASDAntimagic (G : SimpleGraph V) [Fintype G.edgeSet] : Prop :=
  ∃ t, ∃ A : Fin t → Finset G.edgeSet, IsASD A ∧
    ∃ f : TotalLabeling G, IsSuper f ∧ Function.Injective (fun i => weight f (A i))

theorem asd_super_antimagic (h : IsASDGraph G) : IsSuperASDAntimagic G := by
  obtain ⟨t, A, hA⟩ := h
  obtain ⟨f, _, hs, hi, _⟩ :=
    edge_partition_super_labeling A hA.2.2.2.1 (Fintype.equivFin V)
  exact ⟨t, A, hA, f, hs, hi⟩

theorem conjecture_3_1 (h : IsASDGraph G) : IsASDAntimagic G := by
  obtain ⟨t, A, hA, f, _, hi⟩ := asd_super_antimagic h
  exact ⟨t, A, hA, f, hi⟩

/-- The null first part has weight zero. The remaining parts partition all edges. -/
theorem empty_first_super_labeling (A : Fin (t + 1) → Finset G.edgeSet)
    (h0 : A 0 = ∅) (hA : IsEdgePartition (fun i : Fin t => A i.succ))
    (v : V ≃ Fin (Fintype.card V)) : ∃ f : TotalLabeling G,
    ExtendsVertices f v ∧ IsSuper f ∧ Function.Injective (fun i => weight f (A i)) := by
  classical
  obtain ⟨f, hv, hs, hi, _⟩ := edge_partition_super_labeling _ hA v
  have hz : weight f (A 0) = 0 := by simp [h0, weight, endpoints]
  have hp (i : Fin t) : 0 < weight f (A i.succ) := by
    obtain ⟨e, he⟩ := hA.1 i
    have hle : label f (.inr e) ≤ ∑ a ∈ A i.succ, label f (.inr a) :=
      single_le_sum (s := A i.succ) (f := fun a => label f (.inr a)) (fun _ _ => Nat.zero_le _) he
    exact (Nat.succ_pos _).trans_le (hle.trans (Nat.le_add_left _ _))
  refine ⟨f, hv, hs, ?_⟩
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · exact fun _ => rfl
  · intro he
    exact False.elim ((hp b).ne' (he.symm.trans hz))
  · intro he
    exact False.elim ((hp a).ne' (he.trans hz))
  · exact fun he => congrArg Fin.succ (hi he)

end PancahayaniASDAntimagic
