import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Skew irredundance parameters of forests

B. Curtis, M. Flagg and L. Hogben, *Universal perspectives on irredundance for X-set
parameters*, Australas. J. Combin. 96(2) (2026), 335–373, Question 3.47: are the parameters
`z-ir`, `Z-`, `\bar{Z}-` and `Z-IR` equal for every forest?

For a finite acyclic graph `G` with adjacency matrix `A` over `ℚ` we prove that every
inclusion-maximal `Z-Ir`-set and every inclusion-minimal skew forcing set has
`finrank ℚ (ker A)` elements, so all four parameters equal the nullity of `A`.

The proof identifies the skew closure `cl Y` with
`Lin Y = {w | every null vector of A vanishing on Y vanishes at w}`.
The inclusion `cl Y ⊆ Lin Y` holds in every graph; the reverse inclusion is the only place
where acyclicity is used.
-/

namespace CurtisFlaggHogbenSkewIrredundance

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Definitions (paper, §1.3 and §3.2) -/

/-- One round of the skew colour change rule: a vertex `z` (blue or white) whose set of white
neighbours is exactly `{w}` turns `w` blue. Here `B` is the current blue set. -/
def skewStep (B : Finset V) : Finset V :=
  B ∪ univ.filter (fun w => ∃ z, univ.filter (fun y => G.Adj z y ∧ y ∉ B) = {w})

/-- The final blue set obtained from `Y` by repeated application of the skew colour change
rule. Each round either adds a vertex or is stationary, so `Fintype.card V` rounds suffice
(`skewStep_skewClosure`). -/
def skewClosure (Y : Finset V) : Finset V :=
  (skewStep G)^[Fintype.card V] Y

/-- `S` is a skew forcing set if its skew closure is the whole vertex set. -/
def IsSkewForcing (S : Finset V) : Prop :=
  skewClosure G S = univ

/-- A skew fort is a nonempty set `F` such that no vertex has exactly one neighbour in `F`. -/
def IsSkewFort (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ v, (F.filter (G.Adj v)).card ≠ 1

/-- `S` is a `Z-Ir`-set if every `u ∈ S` has a private skew fort: a skew fort meeting `S`
exactly in `u`. -/
def IsSkewIr (S : Finset V) : Prop :=
  ∀ u ∈ S, ∃ F, IsSkewFort G F ∧ F ∩ S = {u}

/-- `Z-(G)`: the minimum size of a skew forcing set. -/
noncomputable def skewZ : ℕ :=
  sInf {k | ∃ S, IsSkewForcing G S ∧ S.card = k}

/-- `\bar{Z}-(G)`: the maximum size of an inclusion-minimal skew forcing set. -/
noncomputable def upperSkewZ : ℕ :=
  sSup {k | ∃ S, Minimal (IsSkewForcing G) S ∧ S.card = k}

/-- `Z-IR(G)`: the maximum size of an inclusion-maximal `Z-Ir`-set. -/
noncomputable def skewIR : ℕ :=
  sSup {k | ∃ S, Maximal (IsSkewIr G) S ∧ S.card = k}

/-- `z-ir(G)`: the minimum size of an inclusion-maximal `Z-Ir`-set. -/
noncomputable def skewir : ℕ :=
  sInf {k | ∃ S, Maximal (IsSkewIr G) S ∧ S.card = k}

/-- The null space of the adjacency matrix over `ℚ`. -/
abbrev nullSpace : Submodule ℚ (V → ℚ) :=
  LinearMap.ker (Matrix.toLin' (G.adjMatrix ℚ))

/-- `w` is determined by `Y` on the null space: every null vector vanishing on `Y` vanishes
at `w`. -/
def InLin (Y : Finset V) (w : V) : Prop :=
  ∀ x ∈ nullSpace G, (∀ y ∈ Y, x y = 0) → x w = 0

/-! ## The skew closure -/

/-- A set closed under the skew colour change rule. -/
def Closed (C : Finset V) : Prop :=
  ∀ z w, G.Adj z w → (∀ y, G.Adj z y → y ≠ w → y ∈ C) → w ∈ C

theorem subset_skewStep (B : Finset V) : B ⊆ skewStep G B :=
  subset_union_left

theorem mem_skewStep_of {B : Finset V} {z w : V} (hzw : G.Adj z w)
    (h : ∀ y, G.Adj z y → y ≠ w → y ∈ B) : w ∈ skewStep G B := by
  by_cases hw : w ∈ B
  · exact subset_skewStep G B hw
  refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, z, ?_⟩)
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hy, hyB⟩
    by_contra hne
    exact hyB (h y hy hne)
  · rintro rfl
    exact ⟨hzw, hw⟩

theorem skewStep_subset {B C : Finset V} (hC : Closed G C) (hBC : B ⊆ C) :
    skewStep G B ⊆ C := by
  intro w hw
  rcases mem_union.1 hw with hw | hw
  · exact hBC hw
  obtain ⟨z, hz⟩ := (mem_filter.1 hw).2
  have hmem : ∀ y, y ∈ univ.filter (fun y => G.Adj z y ∧ y ∉ B) ↔ y = w := by
    intro y; rw [hz, mem_singleton]
  have hzw : G.Adj z w := ((mem_filter.1 ((hmem w).2 rfl)).2).1
  refine hC z w hzw fun y hy hyw => hBC ?_
  by_contra hyB
  exact hyw ((hmem y).1 (mem_filter.2 ⟨mem_univ _, hy, hyB⟩))

theorem subset_iterate (Y : Finset V) (k : ℕ) : Y ⊆ (skewStep G)^[k] Y := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_skewStep G _)

theorem subset_skewClosure (Y : Finset V) : Y ⊆ skewClosure G Y :=
  subset_iterate G Y _

theorem iterate_stable {Y : Finset V} {j : ℕ}
    (hj : (skewStep G)^[j + 1] Y = (skewStep G)^[j] Y) (m : ℕ) :
    (skewStep G)^[j + m] Y = (skewStep G)^[j] Y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ih]
    rw [Function.iterate_succ_apply'] at hj
    exact hj

theorem card_iterate (Y : Finset V) :
    ∀ k, (∀ j < k, (skewStep G)^[j + 1] Y ≠ (skewStep G)^[j] Y) →
      k ≤ ((skewStep G)^[k] Y).card := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro h
    have h1 := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hsub : (skewStep G)^[k] Y ⊆ (skewStep G)^[k + 1] Y := by
      rw [Function.iterate_succ_apply']; exact subset_skewStep G _
    have hlt := card_lt_card (ssubset_of_subset_of_ne hsub (h k (Nat.lt_succ_self k)).symm)
    omega

/-- The skew closure is a fixed point of one round of the rule. -/
theorem skewStep_skewClosure (Y : Finset V) :
    skewStep G (skewClosure G Y) = skewClosure G Y := by
  by_contra hne
  have hne' : (skewStep G)^[Fintype.card V + 1] Y ≠ (skewStep G)^[Fintype.card V] Y := by
    rw [Function.iterate_succ_apply']; exact hne
  have hall : ∀ j < Fintype.card V + 1,
      (skewStep G)^[j + 1] Y ≠ (skewStep G)^[j] Y := by
    intro j hj hjeq
    have hle : j ≤ Fintype.card V := Nat.lt_succ_iff.1 hj
    have e1 := iterate_stable G hjeq (Fintype.card V - j)
    have e2 := iterate_stable G hjeq (Fintype.card V + 1 - j)
    rw [Nat.add_sub_cancel' hle] at e1
    rw [Nat.add_sub_cancel' (Nat.le_succ_of_le hle)] at e2
    exact hne' (e2.trans e1.symm)
  have := card_iterate G Y _ hall
  have := card_le_univ ((skewStep G)^[Fintype.card V + 1] Y)
  omega

theorem skewClosure_closed (Y : Finset V) : Closed G (skewClosure G Y) := by
  intro z w hzw h
  rw [← skewStep_skewClosure]
  exact mem_skewStep_of G hzw h

theorem skewClosure_subset {Y C : Finset V} (hC : Closed G C) (hYC : Y ⊆ C) :
    skewClosure G Y ⊆ C := by
  suffices ∀ k, (skewStep G)^[k] Y ⊆ C from this _
  intro k
  induction k with
  | zero => exact hYC
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact skewStep_subset G hC ih

/-! ## Skew forts and the closure (any graph) -/

omit [Fintype V] in
theorem card_filter_ne_one_iff {F : Finset V} {v : V} :
    (F.filter (G.Adj v)).card ≠ 1 ↔ ∀ a ∈ F, G.Adj v a → ∃ b ∈ F, G.Adj v b ∧ b ≠ a := by
  constructor
  · intro h a ha hva
    by_contra hno
    push Not at hno
    refine h (card_eq_one.2 ⟨a, ?_⟩)
    ext b
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hb, hvb⟩; exact hno b hb hvb
    · rintro rfl; exact ⟨ha, hva⟩
  · intro h hcard
    obtain ⟨a, ha⟩ := card_eq_one.1 hcard
    have haF : a ∈ F.filter (G.Adj v) := by rw [ha]; exact mem_singleton_self a
    obtain ⟨b, hb, hvb, hba⟩ := h a (mem_filter.1 haF).1 (mem_filter.1 haF).2
    have hbF : b ∈ F.filter (G.Adj v) := mem_filter.2 ⟨hb, hvb⟩
    rw [ha, mem_singleton] at hbF
    exact hba hbF

/-- A skew fort disjoint from `Y` stays white. -/
theorem fort_disjoint_skewClosure {F Y : Finset V} (hF : IsSkewFort G F)
    (hFY : ∀ v ∈ F, v ∉ Y) : ∀ v ∈ F, v ∉ skewClosure G Y := by
  have hC : Closed G (univ.filter (· ∉ F)) := by
    intro z w hzw h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    intro hwF
    obtain ⟨b, hb, hzb, hbw⟩ := (card_filter_ne_one_iff G).1 (hF.2 z) w hwF hzw
    exact h b hzb hbw hb
  have hsub := skewClosure_subset G hC fun y hy => by
    simp only [mem_filter, mem_univ, true_and]
    exact fun hyF => hFY y hyF hy
  intro v hv hvc
  simpa [hv] using hsub hvc

/-- Every vertex outside the closure lies in the skew fort of white vertices. -/
theorem compl_skewClosure_fort (Y : Finset V) (v : V) :
    ∀ a ∉ skewClosure G Y, G.Adj v a → ∃ b ∉ skewClosure G Y, G.Adj v b ∧ b ≠ a := by
  intro a ha hva
  by_contra hno
  push Not at hno
  exact ha (skewClosure_closed G Y v a hva fun y hy hya => by
    by_contra hy'
    exact hya (hno y hy' hy))

theorem isSkewIr_iff (S : Finset V) :
    IsSkewIr G S ↔ ∀ u ∈ S, u ∉ skewClosure G (S.erase u) := by
  constructor
  · intro h u hu
    obtain ⟨F, hF, hFS⟩ := h u hu
    have huF : u ∈ F := (mem_inter.1 (hFS ▸ mem_singleton_self u)).1
    refine fort_disjoint_skewClosure G hF (fun v hvF hvS => ?_) u huF
    have : v ∈ F ∩ S := mem_inter.2 ⟨hvF, mem_of_mem_erase hvS⟩
    rw [hFS, mem_singleton] at this
    exact ne_of_mem_erase hvS this
  · intro h u hu
    refine ⟨(skewClosure G (S.erase u))ᶜ, ⟨⟨u, mem_compl.2 (h u hu)⟩, fun v => ?_⟩, ?_⟩
    · refine (card_filter_ne_one_iff G).2 fun a ha hva => ?_
      obtain ⟨b, hb, hvb, hba⟩ := compl_skewClosure_fort G _ v a (mem_compl.1 ha) hva
      exact ⟨b, mem_compl.2 hb, hvb, hba⟩
    · ext v
      simp only [mem_inter, mem_compl, mem_singleton]
      constructor
      · rintro ⟨hv, hvS⟩
        by_contra hvu
        exact hv (subset_skewClosure G _ (mem_erase.2 ⟨hvu, hvS⟩))
      · intro hvu
        rw [hvu]
        exact ⟨h u hu, hu⟩

/-! ## The closure is contained in `Lin` (any graph) -/

theorem mem_nullSpace {x : V → ℚ} :
    x ∈ nullSpace G ↔ ∀ v, ∑ u ∈ G.neighborFinset v, x u = 0 := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, funext_iff]
  simp only [SimpleGraph.adjMatrix_mulVec_apply, Pi.zero_apply]

theorem skewClosure_subset_lin (Y : Finset V) {w : V} (hw : w ∈ skewClosure G Y) :
    InLin G Y w := by
  classical
  have hC : Closed G (univ.filter (InLin G Y)) := by
    intro z w hzw h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    intro x hx hxY
    have hsum := (mem_nullSpace G).1 hx z
    rwa [sum_eq_single_of_mem w ((G.mem_neighborFinset z w).2 hzw) fun y hy hyw =>
      h y ((G.mem_neighborFinset z y).1 hy) hyw x hx hxY] at hsum
  have hsub := skewClosure_subset G hC fun y hy => by
    simp only [mem_filter, mem_univ, true_and]
    exact fun x _ hxY => hxY y hy
  simpa using hsub hw

/-! ## `Lin` is contained in the closure (forests) -/

omit [DecidableRel G.Adj] in
/-- In a finite acyclic graph, there is no nonempty vertex set `U` in which every vertex other
than `w` has two neighbours in `U`, provided `w` itself (if in `U`) has a neighbour in `U`. -/
theorem acyclic_core (hG : G.IsAcyclic) (U : Finset V) (w : V)
    (hdeg : ∀ v ∈ U, v ≠ w → ∃ a ∈ U, ∃ b ∈ U, G.Adj v a ∧ G.Adj v b ∧ a ≠ b)
    (hw : w ∈ U → ∃ c ∈ U, G.Adj w c) (hU : U.Nonempty) : False := by
  have key : ∀ n : ℕ, ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ (∀ x ∈ p.support, x ∈ U) ∧
      b ≠ w ∧ (w ∈ U → w ∈ p.support) ∧ n ≤ p.length := by
    intro n
    induction n with
    | zero =>
      by_cases hwU : w ∈ U
      · obtain ⟨c, hc, hwc⟩ := hw hwU
        refine ⟨w, c, SimpleGraph.Walk.cons hwc SimpleGraph.Walk.nil, ?_, ?_, hwc.ne.symm,
          fun _ => by simp, Nat.zero_le _⟩
        · exact SimpleGraph.Walk.IsPath.mk' (by simp [hwc.ne])
        · intro x hx
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hwU
          · exact hc
      · obtain ⟨u, hu⟩ := hU
        refine ⟨u, u, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_,
          fun h => hwU (h ▸ hu), fun h => absurd h hwU, Nat.zero_le _⟩
        intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ hu
    | succ n ih =>
      obtain ⟨a, b, p, hp, hpU, hbw, hwp, hn⟩ := ih
      have hbU : b ∈ U := hpU b p.end_mem_support
      obtain ⟨c₁, hc₁, c₂, hc₂, hb₁, hb₂, h12⟩ := hdeg b hbU hbw
      obtain ⟨c, hcU, hbc, hcpen⟩ : ∃ c ∈ U, G.Adj b c ∧ c ≠ p.penultimate := by
        by_cases h : c₁ = p.penultimate
        · exact ⟨c₂, hc₂, hb₂, fun h' => h12 (h.trans h'.symm)⟩
        · exact ⟨c₁, hc₁, hb₁, h⟩
      have hcp : c ∉ p.support := fun hc => hcpen (hG.eq_penultimate_of_adj_end hp hbc hc)
      refine ⟨a, c, p.concat hbc, hp.concat hcp hbc, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hpU x hx
        · exact hcU
      · rintro rfl
        by_cases hwU : c ∈ U
        · exact hcp (hwp hwU)
        · exact hwU hcU
      · intro hwU
        rw [SimpleGraph.Walk.support_concat]
        exact List.mem_append_left _ (hwp hwU)
      · rw [SimpleGraph.Walk.length_concat]
        omega
  obtain ⟨a, b, p, hp, -, -, -, hn⟩ := key (Fintype.card V)
  have := hp.length_lt
  omega

omit [DecidableRel G.Adj] in
/-- In a finite acyclic graph, no nonempty vertex set has all its vertices with two neighbours
inside it. -/
theorem acyclic_core' (hG : G.IsAcyclic) (U : Finset V)
    (hdeg : ∀ v ∈ U, ∃ a ∈ U, ∃ b ∈ U, G.Adj v a ∧ G.Adj v b ∧ a ≠ b) : U = ∅ := by
  by_contra hne
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hne
  refine acyclic_core G hG U w (fun v hv _ => hdeg v hv) (fun _ => ?_) ⟨w, hw⟩
  obtain ⟨a, ha, -, -, hwa, -, -⟩ := hdeg w hw
  exact ⟨a, ha, hwa⟩

/-- A null vector supported on a fort `W` relative to `U`, nonzero at a prescribed vertex.
The proof strips a vertex of `U \ W` with no neighbour in `W`, or a vertex of `W \ {w}` with at
most one neighbour in `U`; if neither exists, `acyclic_core` applies. -/
theorem exists_null_vector (hG : G.IsAcyclic) :
    ∀ (n : ℕ) (U W : Finset V), U.card ≤ n → W ⊆ U →
      (∀ a ∈ W, ∀ b ∈ W, ¬G.Adj a b) →
      (∀ v ∈ U, ∀ a ∈ W, G.Adj v a → ∃ b ∈ W, G.Adj v b ∧ b ≠ a) →
      ∀ w ∈ W, ∃ x : V → ℚ, (∀ v ∉ W, x v = 0) ∧
        (∀ v ∈ U, ∑ u ∈ G.neighborFinset v, x u = 0) ∧ x w ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro U W hU hWU _ _ w hw
    have : U = ∅ := card_eq_zero.1 (Nat.le_zero.1 hU)
    exact absurd (hWU hw) (by simp [this])
  | succ n ih =>
    intro U W hU hWU hind hfort w hw
    -- support vanishing outside `W` kills the neighbourhood sum of any vertex with no
    -- neighbour in `W`
    have sum_zero : ∀ (x : V → ℚ) (v : V), (∀ u ∉ W, x u = 0) →
        (∀ a ∈ W, ¬G.Adj v a) → ∑ u ∈ G.neighborFinset v, x u = 0 := by
      intro x v hx hv
      refine sum_eq_zero fun u hu => hx u fun huW => hv u huW ?_
      exact (G.mem_neighborFinset v u).1 hu
    -- Case 1: `w` has no neighbour in `U`.
    by_cases h1 : ∀ c ∈ U, ¬G.Adj w c
    · refine ⟨fun u => if u = w then 1 else 0, fun v hv => ?_, fun v hv => ?_, by simp⟩
      · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        rintro rfl; exact hv hw
      · rw [sum_ite_eq']
        simp only [ite_eq_right_iff, one_ne_zero, imp_false, SimpleGraph.mem_neighborFinset]
        exact fun hvw => h1 v hv hvw.symm
    push Not at h1
    -- Case 2: some `u ∈ U \ W` has no neighbour in `W`.
    by_cases h2 : ∃ u ∈ U, u ∉ W ∧ ∀ a ∈ W, ¬G.Adj u a
    · obtain ⟨u, huU, huW, hu⟩ := h2
      have hcard : (U.erase u).card ≤ n := by
        have := card_erase_of_mem huU; omega
      obtain ⟨x, hxW, hxU, hxw⟩ := ih (U.erase u) W hcard
        (fun a ha => mem_erase.2 ⟨fun h => huW (h ▸ ha), hWU ha⟩) hind
        (fun v hv => hfort v (mem_of_mem_erase hv)) w hw
      refine ⟨x, hxW, fun v hv => ?_, hxw⟩
      by_cases hvu : v = u
      · subst hvu; exact sum_zero x v hxW hu
      · exact hxU v (mem_erase.2 ⟨hvu, hv⟩)
    push Not at h2
    -- Case 3: some `w' ∈ W \ {w}` has no neighbour in `U`.
    by_cases h3 : ∃ w' ∈ W, w' ≠ w ∧ ∀ c ∈ U, ¬G.Adj w' c
    · obtain ⟨w', hw'W, hw'w, hw'⟩ := h3
      have hcard : (U.erase w').card ≤ n := by
        have := card_erase_of_mem (hWU hw'W); omega
      obtain ⟨x, hxW, hxU, hxw⟩ := ih (U.erase w') (W.erase w') hcard
        (erase_subset_erase w' hWU)
        (fun a ha b hb => hind a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
        (fun v hv a ha hva => by
          obtain ⟨b, hb, hvb, hba⟩ := hfort v (mem_of_mem_erase hv) a (mem_of_mem_erase ha) hva
          refine ⟨b, mem_erase.2 ⟨?_, hb⟩, hvb, hba⟩
          rintro rfl
          exact hw' v (mem_of_mem_erase hv) hvb.symm)
        w (mem_erase.2 ⟨hw'w.symm, hw⟩)
      have hxW' : ∀ v ∉ W, x v = 0 := fun v hv => hxW v fun h => hv (mem_of_mem_erase h)
      refine ⟨x, hxW', fun v hv => ?_, hxw⟩
      by_cases hvw' : v = w'
      · subst hvw'; exact sum_zero x v hxW' (hind v hw'W)
      · exact hxU v (mem_erase.2 ⟨hvw', hv⟩)
    push Not at h3
    -- Case 4: some `w' ∈ W \ {w}` has exactly one neighbour `z` in `U`.
    by_cases h4 : ∃ w' ∈ W, w' ≠ w ∧ ∃ z ∈ U, G.Adj w' z ∧ ∀ c ∈ U, G.Adj w' c → c = z
    · obtain ⟨w', hw'W, hw'w, z, hzU, hw'z, hz⟩ := h4
      have hzW : z ∉ W := fun h => hind w' hw'W z h hw'z
      have hzw' : z ≠ w' := hw'z.ne.symm
      have hcard : ((U.erase w').erase z).card ≤ n := by
        have h₁ := card_erase_of_mem (hWU hw'W)
        have h₂ := card_erase_of_mem (mem_erase.2 ⟨hzw', hzU⟩)
        have := card_pos.2 ⟨z, hzU⟩
        omega
      have hnot : ∀ v ∈ U, v ≠ z → ¬G.Adj v w' := fun v hv hvz hvw' =>
        hvz (hz v hv hvw'.symm)
      obtain ⟨x, hxW, hxU, hxw⟩ := ih ((U.erase w').erase z) (W.erase w') hcard
        (fun a ha => by
          have ha' := mem_erase.1 ha
          exact mem_erase.2 ⟨fun h => hzW (h ▸ ha'.2), mem_erase.2 ⟨ha'.1, hWU ha'.2⟩⟩)
        (fun a ha b hb => hind a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
        (fun v hv a ha hva => by
          have hv' := mem_erase.1 hv
          have hvU := mem_of_mem_erase hv'.2
          obtain ⟨b, hb, hvb, hba⟩ := hfort v hvU a (mem_of_mem_erase ha) hva
          refine ⟨b, mem_erase.2 ⟨?_, hb⟩, hvb, hba⟩
          rintro rfl
          exact hnot v hvU hv'.1 hvb)
        w (mem_erase.2 ⟨hw'w.symm, hw⟩)
      have hxW' : ∀ v ∉ W, x v = 0 := fun v hv => hxW v fun h => hv (mem_of_mem_erase h)
      have hxw' : x w' = 0 := hxW w' (fun h => (mem_erase.1 h).1 rfl)
      set t : ℚ := -∑ u ∈ G.neighborFinset z, x u with ht
      refine ⟨fun u => x u + if u = w' then t else 0, fun v hv => ?_, fun v hv => ?_, ?_⟩
      · have hvw' : v ≠ w' := fun h => hv (h ▸ hw'W)
        simp [hxW' v hv, hvw']
      · rw [sum_add_distrib, sum_ite_eq']
        by_cases hvz : v = z
        · subst hvz
          simp [(G.mem_neighborFinset v w').2 hw'z.symm, ht]
        by_cases hvw' : v = w'
        · subst hvw'
          rw [sum_zero x v hxW' (hind v hw'W)]
          simp
        rw [hxU v (mem_erase.2 ⟨hvz, mem_erase.2 ⟨hvw', hv⟩⟩)]
        simp [SimpleGraph.mem_neighborFinset, hnot v hv hvz]
      · simp [hw'w.symm, hxw]
    push Not at h4
    -- Case 5: every vertex of `U` other than `w` has two neighbours in `U`.
    refine (acyclic_core G hG U w (fun v hv hvw => ?_) (fun _ => ?_) ⟨w, hWU hw⟩).elim
    · by_cases hvW : v ∈ W
      · obtain ⟨c, hc, hvc⟩ := h3 v hvW hvw
        obtain ⟨c', hc', hvc', hne⟩ := h4 v hvW hvw c hc hvc
        exact ⟨c, hc, c', hc', hvc, hvc', hne.symm⟩
      · obtain ⟨a, ha, hva⟩ := h2 v hv hvW
        obtain ⟨b, hb, hvb, hba⟩ := hfort v hv a ha hva
        exact ⟨a, hWU ha, b, hWU hb, hva, hvb, hba.symm⟩
    · obtain ⟨c, hc, hwc⟩ := h1
      exact ⟨c, hc, hwc⟩

theorem lin_subset_skewClosure (hG : G.IsAcyclic) (Y : Finset V) {w : V}
    (hw : InLin G Y w) : w ∈ skewClosure G Y := by
  by_contra hwc
  set W := (skewClosure G Y)ᶜ with hWdef
  have hind : ∀ a ∈ W, ∀ b ∈ W, ¬G.Adj a b := by
    have hcore := acyclic_core' G hG (W.filter fun a => ∃ b ∈ W, G.Adj a b) (fun v hv => by
      obtain ⟨hvW, b, hb, hvb⟩ := mem_filter.1 hv
      obtain ⟨c, hc, hvc, hcb⟩ :=
        compl_skewClosure_fort G Y v b (mem_compl.1 hb) hvb
      exact ⟨b, mem_filter.2 ⟨hb, v, hvW, hvb.symm⟩, c,
        mem_filter.2 ⟨mem_compl.2 hc, v, hvW, hvc.symm⟩, hvb, hvc, hcb.symm⟩)
    intro a ha b hb hab
    have : a ∈ W.filter fun a => ∃ b ∈ W, G.Adj a b := mem_filter.2 ⟨ha, b, hb, hab⟩
    rw [hcore] at this
    exact notMem_empty a this
  obtain ⟨x, hxW, hxU, hxw⟩ := exists_null_vector G hG (Fintype.card V) univ W
    (card_le_univ _) (subset_univ _) hind
    (fun v _ a ha hva => by
      obtain ⟨b, hb, hvb, hba⟩ := compl_skewClosure_fort G Y v a (mem_compl.1 ha) hva
      exact ⟨b, mem_compl.2 hb, hvb, hba⟩)
    w (mem_compl.2 hwc)
  refine hxw (hw x ((mem_nullSpace G).2 fun v => hxU v (mem_univ v)) fun y hy => hxW y ?_)
  exact fun h => mem_compl.1 h (subset_skewClosure G Y hy)

/-- On a forest the skew closure is the linear closure `Lin`. -/
theorem mem_skewClosure_iff (hG : G.IsAcyclic) (Y : Finset V) (w : V) :
    w ∈ skewClosure G Y ↔ InLin G Y w :=
  ⟨skewClosure_subset_lin G Y, lin_subset_skewClosure G hG Y⟩

/-! ## Linear characterizations on forests -/

theorem isSkewIr_iff_lin (hG : G.IsAcyclic) (S : Finset V) :
    IsSkewIr G S ↔ ∀ u ∈ S, ∃ x ∈ nullSpace G, (∀ y ∈ S, y ≠ u → x y = 0) ∧ x u ≠ 0 := by
  rw [isSkewIr_iff]
  refine forall₂_congr fun u _ => ?_
  rw [mem_skewClosure_iff G hG, InLin]
  push Not
  simp only [mem_erase]
  exact exists_congr fun x => and_congr_right fun _ =>
    and_congr_left fun _ => ⟨fun h y hy hyu => h y ⟨hyu, hy⟩, fun h y hy => h y hy.2 hy.1⟩

theorem isSkewForcing_iff_lin (hG : G.IsAcyclic) (S : Finset V) :
    IsSkewForcing G S ↔ ∀ x ∈ nullSpace G, (∀ y ∈ S, x y = 0) → x = 0 := by
  rw [IsSkewForcing, eq_univ_iff_forall]
  simp only [mem_skewClosure_iff G hG, InLin]
  exact ⟨fun h x hx hxS => funext fun w => h w x hx hxS,
    fun h w x hx hxS => by rw [h x hx hxS]; rfl⟩

/-! ## Dimension counting -/

theorem finrank_le_card (S : Finset V)
    (h : ∀ x ∈ nullSpace G, (∀ y ∈ S, x y = 0) → x = 0) :
    Module.finrank ℚ (nullSpace G) ≤ S.card := by
  let r : nullSpace G →ₗ[ℚ] (S → ℚ) :=
    LinearMap.funLeft ℚ ℚ (Subtype.val : S → V) ∘ₗ (nullSpace G).subtype
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := h x x.2 fun y hy => congrFun hx ⟨y, hy⟩
    exact Subtype.ext this
  have := LinearMap.finrank_le_finrank_of_injective hr
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

theorem card_le_finrank (S : Finset V)
    (h : ∀ u ∈ S, ∃ x ∈ nullSpace G, (∀ y ∈ S, y ≠ u → x y = 0) ∧ x u ≠ 0) :
    S.card ≤ Module.finrank ℚ (nullSpace G) := by
  choose x hxK hxS hxu using h
  let b : S → nullSpace G := fun u => ⟨x u u.2, hxK u u.2⟩
  have hb : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun (congrArg Subtype.val hg) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, b] at hi
    rw [sum_eq_single i (fun j _ hji => by
      rw [hxS j j.2 i i.2 (fun h => hji (Subtype.ext h).symm), mul_zero])
      (fun h => absurd (mem_univ i) h)] at hi
    exact (mul_eq_zero.1 hi).resolve_right (hxu i i.2)
  have := hb.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

/-! ## Main theorem -/

/-- Every inclusion-maximal `Z-Ir`-set of a forest has `dim ker A` elements. -/
theorem card_eq_finrank_of_maximal (hG : G.IsAcyclic) {S : Finset V}
    (hS : Maximal (IsSkewIr G) S) : S.card = Module.finrank ℚ (nullSpace G) := by
  have hIr := (isSkewIr_iff_lin G hG S).1 hS.1
  refine le_antisymm (card_le_finrank G S hIr) (finrank_le_card G S fun x hx hxS => ?_)
  by_contra hx0
  obtain ⟨w, hxw⟩ := Function.ne_iff.1 hx0
  replace hxw : x w ≠ 0 := hxw
  have hwS : w ∉ S := fun h => hxw (hxS w h)
  have hins : IsSkewIr G (insert w S) := by
    refine (isSkewIr_iff_lin G hG _).2 fun u hu => ?_
    rcases mem_insert.1 hu with rfl | huS
    · exact ⟨x, hx, fun y hy hyu => hxS y ((mem_insert.1 hy).resolve_left hyu), hxw⟩
    · obtain ⟨x₁, hx₁, hx₁S, hx₁u⟩ := hIr u huS
      have huw : u ≠ w := fun h => hwS (h ▸ huS)
      refine ⟨x₁ - (x₁ w / x w) • x, sub_mem hx₁ (Submodule.smul_mem _ _ hx), ?_, ?_⟩
      · intro y hy hyu
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases mem_insert.1 hy with rfl | hyS
        · rw [div_mul_cancel₀ _ hxw, sub_self]
        · rw [hx₁S y hyS hyu, hxS y hyS]; ring
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxS u huS, mul_zero, sub_zero]
        exact hx₁u
  exact hwS (hS.2 hins (subset_insert w S) (mem_insert_self w S))

/-- Every inclusion-minimal skew forcing set of a forest has `dim ker A` elements. -/
theorem card_eq_finrank_of_minimal (hG : G.IsAcyclic) {S : Finset V}
    (hS : Minimal (IsSkewForcing G) S) : S.card = Module.finrank ℚ (nullSpace G) := by
  have hF := (isSkewForcing_iff_lin G hG S).1 hS.1
  refine le_antisymm (card_le_finrank G S fun u hu => ?_) (finrank_le_card G S hF)
  have hnot : ¬IsSkewForcing G (S.erase u) := fun h =>
    notMem_erase u S (hS.2 h (erase_subset u S) hu)
  rw [isSkewForcing_iff_lin G hG] at hnot
  push Not at hnot
  obtain ⟨x, hx, hxS, hx0⟩ := hnot
  refine ⟨x, hx, fun y hy hyu => hxS y (mem_erase.2 ⟨hyu, hy⟩), fun hxu => hx0 ?_⟩
  refine hF x hx fun y hy => ?_
  by_cases hyu : y = u
  · rw [hyu]; exact hxu
  · exact hxS y (mem_erase.2 ⟨hyu, hy⟩)

omit [DecidableEq V] in
private theorem exists_max_card (P : Finset V → Prop) (h : ∃ A, P A) :
    ∃ S, P S ∧ ∀ T, P T → T.card ≤ S.card := by
  classical
  obtain ⟨A, hA⟩ := h
  obtain ⟨S, hS, bound⟩ := (univ.filter P).exists_max_image card ⟨A, mem_filter.2 ⟨mem_univ _, hA⟩⟩
  exact ⟨S, (mem_filter.1 hS).2, fun T hT => bound T (mem_filter.2 ⟨mem_univ _, hT⟩)⟩

omit [DecidableEq V] in
private theorem exists_min_card (P : Finset V → Prop) (h : ∃ A, P A) :
    ∃ S, P S ∧ ∀ T, P T → S.card ≤ T.card := by
  classical
  obtain ⟨A, hA⟩ := h
  obtain ⟨S, hS, bound⟩ := (univ.filter P).exists_min_image card ⟨A, mem_filter.2 ⟨mem_univ _, hA⟩⟩
  exact ⟨S, (mem_filter.1 hS).2, fun T hT => bound T (mem_filter.2 ⟨mem_univ _, hT⟩)⟩

theorem exists_maximal_skewIr : ∃ S, Maximal (IsSkewIr G) S := by
  obtain ⟨S, hS, hmax⟩ := exists_max_card (IsSkewIr G) ⟨∅, fun u hu => absurd hu (notMem_empty u)⟩
  exact ⟨S, hS, fun T hT hST => (eq_of_subset_of_card_le hST (hmax T hT)).symm.le⟩

theorem exists_minimal_skewForcing : ∃ S, Minimal (IsSkewForcing G) S := by
  obtain ⟨S, hS, hmin⟩ := exists_min_card (IsSkewForcing G)
    ⟨univ, eq_univ_of_forall fun v => subset_skewClosure G univ (mem_univ v)⟩
  exact ⟨S, hS, fun T hT hTS => (eq_of_subset_of_card_le hTS (hmin T hT)).symm.le⟩

theorem skewIR_eq (hG : G.IsAcyclic) : skewIR G = Module.finrank ℚ (nullSpace G) := by
  have : {k | ∃ S, Maximal (IsSkewIr G) S ∧ S.card = k} = {Module.finrank ℚ (nullSpace G)} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hS, rfl⟩; exact card_eq_finrank_of_maximal G hG hS
    · rintro rfl
      obtain ⟨S, hS⟩ := exists_maximal_skewIr G
      exact ⟨S, hS, card_eq_finrank_of_maximal G hG hS⟩
  rw [skewIR, this, csSup_singleton]

theorem skewir_eq (hG : G.IsAcyclic) : skewir G = Module.finrank ℚ (nullSpace G) := by
  have : {k | ∃ S, Maximal (IsSkewIr G) S ∧ S.card = k} = {Module.finrank ℚ (nullSpace G)} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hS, rfl⟩; exact card_eq_finrank_of_maximal G hG hS
    · rintro rfl
      obtain ⟨S, hS⟩ := exists_maximal_skewIr G
      exact ⟨S, hS, card_eq_finrank_of_maximal G hG hS⟩
  rw [skewir, this, csInf_singleton]

theorem upperSkewZ_eq (hG : G.IsAcyclic) : upperSkewZ G = Module.finrank ℚ (nullSpace G) := by
  have : {k | ∃ S, Minimal (IsSkewForcing G) S ∧ S.card = k} =
      {Module.finrank ℚ (nullSpace G)} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hS, rfl⟩; exact card_eq_finrank_of_minimal G hG hS
    · rintro rfl
      obtain ⟨S, hS⟩ := exists_minimal_skewForcing G
      exact ⟨S, hS, card_eq_finrank_of_minimal G hG hS⟩
  rw [upperSkewZ, this, csSup_singleton]

theorem skewZ_eq (hG : G.IsAcyclic) : skewZ G = Module.finrank ℚ (nullSpace G) := by
  obtain ⟨S, hS⟩ := exists_minimal_skewForcing G
  refine le_antisymm (Nat.sInf_le ⟨S, hS.1, card_eq_finrank_of_minimal G hG hS⟩) ?_
  refine le_csInf ⟨_, S, hS.1, rfl⟩ ?_
  rintro k ⟨T, hT, rfl⟩
  exact finrank_le_card G T ((isSkewForcing_iff_lin G hG T).1 hT)

/-- **Curtis–Flagg–Hogben, Question 3.47.** For every finite forest,
`z-ir = Z- = \bar{Z}- = Z-IR`, and the common value is the nullity of the adjacency matrix. -/
theorem curtis_flagg_hogben_q347 (hG : G.IsAcyclic) :
    skewir G = skewZ G ∧ skewZ G = upperSkewZ G ∧ upperSkewZ G = skewIR G ∧
      skewIR G = Module.finrank ℚ (nullSpace G) := by
  rw [skewir_eq G hG, skewZ_eq G hG, upperSkewZ_eq G hG, skewIR_eq G hG]
  exact ⟨rfl, rfl, rfl, rfl⟩

end CurtisFlaggHogbenSkewIrredundance
