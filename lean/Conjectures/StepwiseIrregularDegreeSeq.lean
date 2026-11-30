import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic
/-! # Counterexamples to Bera–Paul–Subramanian, Conjecture 1 (EJGTA 14, p. 223) -/

namespace StepwiseIrregularDegreeSeq

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def IsStepwiseIrregular : Prop :=
  ∀ u v, G.Adj u v →
    (G.degree u : ℤ) - G.degree v = 1 ∨ (G.degree v : ℤ) - G.degree u = 1

private def level (d : ℕ) : Finset V := univ.filter fun v => G.degree v = d

def HasDegreeCounts (cnt : ℕ → ℕ) : Prop :=
  ∀ d, (univ.filter fun v => G.degree v = d).card = cnt d

/-- Exact support records the endpoints of the stated sequence. The two sums group the
terms by the parity of their distance from the maximum degree. -/
def MeetsConj1Hypotheses (m M : ℕ) (cnt : ℕ → ℕ) : Prop :=
  (∀ d, 1 ≤ cnt d ↔ m ≤ d ∧ d ≤ M) ∧
  max M (cnt M) ≤ cnt (M - 1) ∧
  (∑ d ∈ (Icc m M).filter (fun d => (M - d) % 2 = 0), d * cnt d) =
    ∑ d ∈ (Icc m M).filter (fun d => (M - d) % 2 = 1), d * cnt d

def countsA (k d : ℕ) : ℕ :=
  if d = 1 then 3*k else if d = 2 then k else if d = 3 then 5*k else if d = 4 then 4*k else 0

def countsB (k d : ℕ) : ℕ :=
  if d = 1 then 1 else if d = 2 then 2 else if d = 3 then 1 else
  if d = 4 then 5*k else if d = 5 then 4*k else 0

def countsC (d : ℕ) : ℕ :=
  if d = 2 then 2 else if d = 3 then 1 else if d = 4 then 6 else if d = 5 then 5 else 0

def countsD (d : ℕ) : ℕ := if d = 1 then 4 else if d = 2 then 2 else 0

/-- The flow indexed by i counts edges from degree i to degree i+1. -/
def HasLayerFlows (m M : ℕ) (cnt flow : ℕ → ℕ) : Prop :=
  flow (m - 1) = 0 ∧ flow M = 0 ∧
    ∀ d ∈ Icc m M, flow (d - 1) + flow d = d * cnt d

private lemma mem_level {v : V} {d : ℕ} : v ∈ level G d ↔ G.degree v = d := by
  simp [level]

private lemma count_pos {cnt : ℕ → ℕ} (h : HasDegreeCounts G cnt) (v : V) :
    0 < cnt (G.degree v) := by
  rw [← h]
  exact card_pos.mpr ⟨v, by simp⟩

/-- Count the edges from an arbitrary vertex set into degree class b. -/
private lemma capacity (s : Finset V) (b : ℕ) :
    (∑ v ∈ s, (bipartiteAbove G.Adj (level G b) v).card) ≤ (level G b).card * b := by
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj]
  calc
    _ ≤ ∑ _w ∈ level G b, b := by
      apply sum_le_sum
      intro w hw
      have sub : bipartiteBelow G.Adj s w ⊆ G.neighborFinset w := by
        intro v hv
        exact (G.mem_neighborFinset w v).2 ((mem_filter.mp hv).2.symm)
      exact (card_le_card sub).trans_eq ((G.card_neighborFinset_eq_degree w).trans
        ((mem_level G).mp hw))
    _ = _ := by simp

private lemma all_into {v : V} {b : ℕ} (h : ∀ w, G.Adj v w → G.degree w = b) :
    (bipartiteAbove G.Adj (level G b) v).card = G.degree v := by
  have heq : bipartiteAbove G.Adj (level G b) v = G.neighborFinset v := by
    ext w
    simp [bipartiteAbove, mem_level, G.mem_neighborFinset, and_iff_right_of_imp (h w)]
  rw [heq, G.card_neighborFinset_eq_degree]

private lemma top_into_four {cnt : ℕ → ℕ} (hc : HasDegreeCounts G cnt) (h6 : cnt 6 = 0)
    (si : IsStepwiseIrregular G) {v : V} (hv : v ∈ level G 5) :
    (bipartiteAbove G.Adj (level G 4) v).card = 5 := by
  have hd := (mem_level G).mp hv
  rw [← hd]
  apply all_into
  intro w hw
  have h := si v w hw
  have hn : G.degree w ≠ 6 := by
    intro h6w
    have hp := count_pos G hc w
    rw [h6w, h6] at hp
    omega
  omega

theorem family_A (k : ℕ) (hk : 1 ≤ k) :
    MeetsConj1Hypotheses 1 4 (countsA k) ∧ ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsStepwiseIrregular G ∧ HasDegreeCounts G (countsA k) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro d
      simp only [countsA]
      split_ifs <;> omega
    · simp [countsA]
      omega
    · rw [show (Icc 1 4).filter (fun d => (4 - d) % 2 = 0) = ({2,4} : Finset ℕ) by decide,
        show (Icc 1 4).filter (fun d => (4 - d) % 2 = 1) = ({1,3} : Finset ℕ) by decide]
      simp [countsA]
      omega
  · rintro ⟨V, _, _, G, _, si, hc⟩
    have h (v : V) (hv : v ∈ level G 1) :
        (bipartiteAbove G.Adj (level G 2) v).card = 1 := by
      have hd := (mem_level G).mp hv
      rw [← hd]
      apply all_into
      intro w hw
      have hstep := si v w hw
      have hpos := (G.degree_pos w).2 (fun hi => hi v hw.symm)
      omega
    have bound := capacity G (level G 1) 2
    rw [sum_const_nat h, show (level G 1).card = 3*k from hc 1,
      show (level G 2).card = k from hc 2] at bound
    omega

theorem counterexample_A :
    MeetsConj1Hypotheses 1 4 (countsA 1) ∧ ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsStepwiseIrregular G ∧ HasDegreeCounts G (countsA 1) :=
  family_A 1 (by decide)

theorem family_B (k : ℕ) (hk : 1 ≤ k) :
    MeetsConj1Hypotheses 1 5 (countsB k) ∧
      (¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        IsStepwiseIrregular G ∧ HasDegreeCounts G (countsB k)) ∧
    countsB k 1 ≤ countsB k 2 ∧
    HasLayerFlows 1 5 (countsB k) (fun i => if i = 1 then 1 else if i = 2 then 3
      else if i = 4 then 20*k else 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, by change 1 ≤ 2; decide, ?_⟩
  · intro d
    simp only [countsB]
    split_ifs <;> omega
  · simp [countsB]
    omega
  · rw [show (Icc 1 5).filter (fun d => (5 - d) % 2 = 0) = ({1,3,5} : Finset ℕ) by decide,
      show (Icc 1 5).filter (fun d => (5 - d) % 2 = 1) = ({2,4} : Finset ℕ) by decide]
    simp [countsB]
    omega
  · rintro ⟨V, _, _, G, _, si, hc⟩
    have h3 : (level G 3).card = 1 := hc 3
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (level G 3).card by omega)
    have hd := (mem_level G).mp hv
    have extra : 0 < (bipartiteAbove G.Adj (level G 4) v).card := by
      by_contra! h
      have sub : G.neighborFinset v ⊆ level G 2 := by
        intro w hw
        have hadj := (G.mem_neighborFinset v w).mp hw
        have step := si v w hadj
        have hn : G.degree w ≠ 4 := by
          intro he
          have hp : 0 < (bipartiteAbove G.Adj (level G 4) v).card :=
            card_pos.mpr ⟨w, mem_filter.mpr ⟨(mem_level G).mpr he, hadj⟩⟩
          omega
        apply (mem_level G).mpr
        omega
      have h2 : (level G 2).card = 2 := hc 2
      have := card_le_card sub
      rw [G.card_neighborFinset_eq_degree] at this
      omega
    have bound := capacity G (insert v (level G 5)) 4
    have hnot : v ∉ level G 5 := by simp [mem_level, hd]
    rw [sum_insert hnot, sum_const_nat (fun w hw => top_into_four G hc (by rfl) si hw),
      show (level G 5).card = 4*k from hc 5, show (level G 4).card = 5*k from hc 4] at bound
    omega
  · refine ⟨rfl, rfl, ?_⟩
    intro d hd
    obtain ⟨hl, hu⟩ := mem_Icc.mp hd
    interval_cases d <;> simp [countsB] <;> omega

theorem counterexample_B :
    MeetsConj1Hypotheses 1 5 (countsB 1) ∧ ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsStepwiseIrregular G ∧ HasDegreeCounts G (countsB 1) :=
  ⟨(family_B 1 (by decide)).1, (family_B 1 (by decide)).2.1⟩

theorem counterexample_C :
    MeetsConj1Hypotheses 2 5 countsC ∧ ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsStepwiseIrregular G ∧ HasDegreeCounts G countsC := by
  constructor
  · refine ⟨?_, by decide, ?_⟩
    · intro d
      simp only [countsC]
      split_ifs <;> omega
    · rw [show Icc 2 5 = ({2,3,4,5} : Finset ℕ) by decide]
      decide
  · rintro ⟨V, _, _, G, _, si, hc⟩
    have bound := capacity G (level G 5) 4
    rw [sum_const_nat (fun w hw => top_into_four G hc (by rfl) si hw),
      show (level G 5).card = 5 from hc 5, show (level G 4).card = 6 from hc 4] at bound
    omega

theorem connected_counterexample :
    MeetsConj1Hypotheses 1 2 countsD ∧ ¬ ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsStepwiseIrregular G ∧ HasDegreeCounts G countsD := by
  constructor
  · refine ⟨?_, by decide, ?_⟩
    · intro d
      simp only [countsD]
      split_ifs <;> omega
    · rw [show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
      decide
  · rintro ⟨V, _, _, G, _, conn, _, hc⟩
    have split : level G 1 ∪ level G 2 = univ := by
      ext v
      have hp := count_pos G hc v
      simp only [countsD] at hp
      simp only [mem_union, mem_level, mem_univ, iff_true]
      split_ifs at hp <;> omega
    have disj : Disjoint (level G 1) (level G 2) := by
      apply disjoint_left.mpr
      intro v hv hw
      have := (mem_level G).mp hv
      have := (mem_level G).mp hw
      omega
    have h1 : (level G 1).card = 4 := hc 1
    have h2 : (level G 2).card = 2 := hc 2
    have order := congrArg Finset.card split
    rw [card_union_of_disjoint disj, card_univ, h1, h2] at order
    have handshake := G.sum_degrees_eq_twice_card_edges
    rw [← split, sum_union disj, sum_const_nat (fun _ h => (mem_level G).mp h),
      sum_const_nat (fun _ h => (mem_level G).mp h), h1, h2] at handshake
    have bound := conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at bound
    omega

end StepwiseIrregularDegreeSeq
