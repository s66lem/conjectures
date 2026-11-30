import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A counterexample to Miotk's Conjecture 4.1, DML 16 (2025), 29–34. -/

namespace MiotkCertifiedDomination

open Finset SimpleGraph

variable {V : Type*}

/-- A dominating set meets the closed neighbourhood of every vertex. -/
def IsDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, ∃ w ∈ D, v = w ∨ G.Adj v w

/-- Each selected vertex has zero or at least two neighbours outside the set. -/
def IsCertifiedDominating [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V) : Prop :=
  IsDominating G D ∧ ∀ v ∈ D, (univ.filter (fun w => G.Adj v w ∧ w ∉ D)).card ≠ 1

/-- Infimum of the cardinalities of the sets satisfying the predicate. -/
noncomputable def minimumSize (P : Finset V → Prop) : ℕ := by
  classical
  exact sInf {n | ∃ D, P D ∧ D.card = n}

noncomputable def dominationNumber (G : SimpleGraph V) : ℕ :=
  minimumSize (IsDominating G)

noncomputable def certifiedDominationNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  minimumSize (IsCertifiedDominating G)

private theorem minimum_eq {P : Finset V → Prop} {k : ℕ}
    (hw : ∃ D, P D ∧ D.card = k) (hl : ∀ D, P D → k ≤ D.card) :
    minimumSize P = k := by
  apply le_antisymm (Nat.sInf_le hw)
  apply le_csInf
  · exact ⟨k, hw⟩
  · rintro n ⟨D, hD, rfl⟩
    exact hl D hD

private def edges : List (Fin 12 × Fin 12) :=
  [(0,1), (1,2), (1,9), (3,4), (4,5), (3,6), (6,7), (3,8), (8,9), (5,10), (10,11)]

def T12 : SimpleGraph (Fin 12) := fromRel (fun x y => (x,y) ∈ edges)

instance : DecidableRel T12.Adj := by unfold T12; infer_instance

theorem T12_edge_count : T12.edgeFinset.card = 11 := by decide

theorem T12_isTree : T12.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  constructor
  · apply (connected_iff_exists_forall_reachable T12).mpr
    refine ⟨3, ?_⟩
    have r3 : T12.Reachable 3 3 := .refl _
    have r4 := r3.trans (show T12.Adj 3 4 by decide).reachable
    have r5 := r4.trans (show T12.Adj 4 5 by decide).reachable
    have r6 := r3.trans (show T12.Adj 3 6 by decide).reachable
    have r7 := r6.trans (show T12.Adj 6 7 by decide).reachable
    have r8 := r3.trans (show T12.Adj 3 8 by decide).reachable
    have r9 := r8.trans (show T12.Adj 8 9 by decide).reachable
    have r1 := r9.trans (show T12.Adj 9 1 by decide).reachable
    have r0 := r1.trans (show T12.Adj 1 0 by decide).reachable
    have r2 := r1.trans (show T12.Adj 1 2 by decide).reachable
    have r10 := r5.trans (show T12.Adj 5 10 by decide).reachable
    have r11 := r10.trans (show T12.Adj 10 11 by decide).reachable
    intro v
    fin_cases v <;> assumption
  · rw [Nat.card_eq_fintype_card, T12.card_edgeSet, T12_edge_count, Nat.card_fin]

private abbrev A : Finset (Fin 12) := {0,1}
private abbrev B : Finset (Fin 12) := {6,7}
private abbrev C : Finset (Fin 12) := {10,11}
private abbrev E : Finset (Fin 12) := {3,4,5}

private theorem hits {D : Finset (Fin 12)} (h : IsDominating T12 D)
    (v : Fin 12) (s : Finset (Fin 12)) (hs : ∀ w, v = w ∨ T12.Adj v w → w ∈ s) :
    ∃ w ∈ s, w ∈ D := by
  obtain ⟨w, hw, hnear⟩ := h v
  exact ⟨w, hs w hnear, hw⟩

/-- Selecting one representative from each of four disjoint neighbourhoods
gives a four-element subset of every dominating set. -/
private theorem packing {D : Finset (Fin 12)} (h : IsDominating T12 D) :
    ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, ∃ l ∈ E,
      ({i,j,k,l} : Finset (Fin 12)) ⊆ D ∧ ({i,j,k,l} : Finset (Fin 12)).card = 4 := by
  obtain ⟨i, hi, hiD⟩ := hits h 0 A (by decide)
  obtain ⟨j, hj, hjD⟩ := hits h 7 B (by decide)
  obtain ⟨k, hk, hkD⟩ := hits h 11 C (by decide)
  obtain ⟨l, hl, hlD⟩ := hits h 4 E (by decide)
  have sizes : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, ∀ l ∈ E,
      ({i,j,k,l} : Finset (Fin 12)).card = 4 := by decide
  exact ⟨i, hi, j, hj, k, hk, l, hl,
    insert_subset hiD (insert_subset hjD (insert_subset hkD (singleton_subset_iff.mpr hlD))),
    sizes i hi j hj k hk l hl⟩

theorem T12_domination_number : dominationNumber T12 = 4 := by
  apply minimum_eq
  · exact ⟨{1,3,6,10}, by unfold IsDominating; decide, by decide⟩
  · intro D h
    obtain ⟨_, _, _, _, _, _, _, _, hs, hc⟩ := packing h
    exact hc ▸ card_le_card hs

theorem T12_certified_domination_number : certifiedDominationNumber T12 = 5 := by
  apply minimum_eq
  · exact ⟨{1,4,6,8,10}, by unfold IsCertifiedDominating IsDominating; decide, by decide⟩
  · intro D h
    obtain ⟨i, hi, j, hj, k, hk, l, hl, hs, hc⟩ := packing h.1
    by_contra! hsmall
    have heq : {i,j,k,l} = D := eq_of_subset_of_card_le hs (by omega)
    have ruledOut : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, ∀ l ∈ E,
        ¬ IsCertifiedDominating T12 {i,j,k,l} := by
      unfold IsCertifiedDominating IsDominating
      decide
    exact ruledOut i hi j hj k hk l hl (heq.symm ▸ h)

def F12 : SimpleGraph (Fin 12) := T12.deleteEdges {s(1,9)}

instance : DecidableRel F12.Adj := by
  intro a b
  unfold F12
  infer_instance

/-- The centre of the star is vertex zero. -/
def starGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) :=
  fromRel (fun x y => x = 0 ∧ y ≠ 0)

/-- A hub, its leaves, and a subdivision vertex on each pendant edge. -/
def subdivCorK1 (a : ℕ) : SimpleGraph (Option (Fin a) ⊕ Fin a) :=
  fromRel (fun x y => match x, y with
    | .inl none, .inr _ => True
    | .inl (some i), .inr j => i = j
    | _, _ => False)

abbrev Legs (a b : ℕ) := Fin a ⊕ Fin b
abbrev Originals (a b : ℕ) := Bool ⊕ Legs a b
abbrev CoronaEdges (a b : ℕ) := Option (Legs a b)

/-- The two hubs are the endpoints of the core edge. Each leg names both
its leaf and the pendant edge incident to that leaf. -/
private def incident {a b : ℕ} : Originals a b → CoronaEdges a b → Prop
  | .inl _, none => True
  | .inl t, some (.inl _) => t = false
  | .inl t, some (.inr _) => t = true
  | .inr i, some j => i = j
  | .inr _, none => False

private instance {a b : ℕ} (x : Originals a b) (y : CoronaEdges a b) :
    Decidable (incident x y) := by
  rcases x with t | i <;> rcases y with _ | (j | j) <;> unfold incident <;> infer_instance

private def coronaArc {a b : ℕ} :
    (Originals a b ⊕ CoronaEdges a b) → (Originals a b ⊕ CoronaEdges a b) → Prop
  | .inl x, .inr e => incident x e
  | _, _ => False

private instance {a b : ℕ} : DecidableRel (@coronaArc a b) := by
  rintro (x | x) (y | y) <;> unfold coronaArc <;> infer_instance

/-- Each edge of the corona of the core edge becomes a vertex adjacent to its endpoints. -/
def subdivCorK2 (a b : ℕ) : SimpleGraph (Originals a b ⊕ CoronaEdges a b) :=
  fromRel coronaArc

def IsAllowedDD2Component {W : Type*} (H : SimpleGraph W) : Prop :=
  (∃ n, 2 ≤ n ∧ Nonempty (H ≃g starGraph n)) ∨
  (∃ a, 1 ≤ a ∧ Nonempty (H ≃g subdivCorK1 a)) ∨
  (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ Nonempty (H ≃g subdivCorK2 a b))

/-- The forest has the same vertex type as the original graph, including all leaves. -/
def HasAllowedDD2Decomposition (T : SimpleGraph V) : Prop :=
  ∃ F : SimpleGraph V, F ≤ T ∧ F.IsAcyclic ∧
    ∀ c : F.ConnectedComponent, IsAllowedDD2Component (F.induce c.supp)

private def rootLabel (v : Fin 12) : Fin 12 := if v < 3 then 1 else 3

private lemma reachRoot (v : Fin 12) : F12.Reachable (rootLabel v) v := by
  have r1 : F12.Reachable 1 1 := .refl _
  have r0 := r1.trans (show F12.Adj 1 0 by decide).reachable
  have r2 := r1.trans (show F12.Adj 1 2 by decide).reachable
  have r3 : F12.Reachable 3 3 := .refl _
  have r4 := r3.trans (show F12.Adj 3 4 by decide).reachable
  have r5 := r4.trans (show F12.Adj 4 5 by decide).reachable
  have r6 := r3.trans (show F12.Adj 3 6 by decide).reachable
  have r7 := r6.trans (show F12.Adj 6 7 by decide).reachable
  have r8 := r3.trans (show F12.Adj 3 8 by decide).reachable
  have r9 := r8.trans (show F12.Adj 8 9 by decide).reachable
  have r10 := r5.trans (show F12.Adj 5 10 by decide).reachable
  have r11 := r10.trans (show F12.Adj 10 11 by decide).reachable
  fin_cases v <;> assumption

private lemma walkRoot {v w : Fin 12} (p : F12.Walk v w) : rootLabel v = rootLabel w := by
  have step : ∀ x y, F12.Adj x y → rootLabel x = rootLabel y := by decide
  induction p with
  | nil => rfl
  | cons h _ ih => exact (step _ _ h).trans ih

private lemma memComponent (v w : Fin 12) :
    w ∈ (F12.connectedComponentMk v).supp ↔ rootLabel w = rootLabel v := by
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  constructor
  · exact fun h => h.elim walkRoot
  · intro h
    exact (reachRoot w).symm.trans (h ▸ reachRoot v)

/-- Relabel the induced component using a bijective list of its vertices. -/
private noncomputable def componentIso {W : Type*} {S : Set (Fin 12)}
    (H : SimpleGraph W) (f : W → Fin 12) (hi : Function.Injective f)
    (hs : ∀ v, v ∈ S ↔ ∃ w, f w = v)
    (ha : ∀ x y, F12.Adj (f x) (f y) ↔ H.Adj x y) : F12.induce S ≃g H := by
  let g (w : W) : S := ⟨f w, (hs _).2 ⟨w, rfl⟩⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩
    intro v
    obtain ⟨w, hw⟩ := (hs v).1 v.property
    exact ⟨w, Subtype.ext hw⟩
  let e : W ≃ S := Equiv.ofBijective g bij
  exact (show H ≃g F12.induce S from ⟨e, fun {x y} => ha x y⟩).symm

private def starLabel : Fin 3 → Fin 12 := ![1, 0, 2]

private def coronaLabel : (Originals 2 1 ⊕ CoronaEdges 2 1) → Fin 12
  | .inl (.inl false) => 3
  | .inl (.inl true) => 5
  | .inl (.inr (.inl i)) => ![9, 7] i
  | .inl (.inr (.inr _)) => 11
  | .inr none => 4
  | .inr (some (.inl i)) => ![8, 6] i
  | .inr (some (.inr _)) => 10

theorem T12_hasAllowedDD2Decomposition : HasAllowedDD2Decomposition T12 := by
  have hle : F12 ≤ T12 := fun _ _ h => h.1
  refine ⟨F12, hle, IsAcyclic.anti hle T12_isTree.isAcyclic, ConnectedComponent.forall.mpr ?_⟩
  intro v
  by_cases hv : v < 3
  · left
    refine ⟨2, by decide, ⟨componentIso _ starLabel ?_ ?_ ?_⟩⟩
    · intro x y
      exact (by decide : ∀ x y, starLabel x = starLabel y → x = y) x y
    · intro w
      rw [memComponent, show rootLabel v = 1 by simp [rootLabel, hv]]
      exact (by decide : ∀ w, rootLabel w = 1 ↔ ∃ x, starLabel x = w) w
    · unfold starGraph
      decide
  · right; right
    refine ⟨2, 1, by decide, by decide, ⟨componentIso _ coronaLabel ?_ ?_ ?_⟩⟩
    · intro x y
      exact (by decide : ∀ x y, coronaLabel x = coronaLabel y → x = y) x y
    · intro w
      rw [memComponent, show rootLabel v = 3 by simp [rootLabel, hv]]
      exact (by decide : ∀ w, rootLabel w = 3 ↔ ∃ x, coronaLabel x = w) w
    · unfold subdivCorK2
      decide

theorem conjecture_4_1_disproved :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : SimpleGraph W)
      (_ : DecidableRel T.Adj), T.IsTree ∧ HasAllowedDD2Decomposition T ∧
        dominationNumber T < certifiedDominationNumber T := by
  refine ⟨Fin 12, inferInstance, inferInstance, T12, inferInstance, T12_isTree,
    T12_hasAllowedDD2Decomposition, ?_⟩
  rw [T12_domination_number, T12_certified_domination_number]
  decide

theorem conjecture_4_1_not_iff :
    ¬ ∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
      T.IsTree → (dominationNumber T = certifiedDominationNumber T ↔
        HasAllowedDD2Decomposition T) := by
  intro h
  obtain ⟨W, _, _, T, _, ht, hd, hg⟩ := conjecture_4_1_disproved
  exact hg.ne ((h W T ht).2 hd)

end MiotkCertifiedDomination
