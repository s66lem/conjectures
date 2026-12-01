import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-! # Complexity of Type-A (Odd-Majority) and Type-B (Odd-Even) Vertex Orderings

Formalization of the complete graph-theoretic resolution of Zsolt Tuza's Problems 7.1 and 7.2
(`ARXM-30134`, *Open problems of the 32nd Workshop on Cycles and Colourings*, arXiv:2411.10046v1,
Section 7; originally posed in Y. Caro and Z. Tuza, *Monochromatic graph decompositions inspired
by anti-Ramsey theory and the odd-coloring problem*, arXiv:2408.04257, Section 6.2, as
`Odd-Majority Orientation (OMO)` and `Odd-Even Ordering (OEO)`).

For a finite simple undirected graph `G` on `V` and a linear ordering `π : V ≃ Fin (Fintype.card V)`:
* `dMinus G π v` is the number of neighbors `u` of `v` with `π u < π v`.
* `dPlus G π v` is the number of neighbors `u` of `v` with `π v < π u`.
* `IsTypeAOrder G π`: for every `v`, `dMinus G π v = 0` or `Odd (dMinus G π v)`.
* `IsTypeBOrder G π`: for every `v`, either `dMinus G π v = 0 ∨ Odd (dMinus G π v)` or
  `Even (dMinus G π v) ∧ dPlus G π v = 0`.
* `IsTaggedTypeAOrder G R π`: for `v ∈ R`, `Odd (dMinus G π v)`; for `v ∉ R`,
  `dMinus G π v = 0 ∨ Odd (dMinus G π v)`.

Main results formalized:
* `hasTypeAOrder_iff_oddPeeling` (Lemma 1): Type-A orderability is equivalent to backward
  odd-peeling (iteratively deleting vertices of degree `0` or odd).
* `hasTypeBOrder_iff_indepEvenSink` (Lemma 2): Type-B orderability is equivalent to the existence
  of an independent set `B` of even-degree vertices whose deletion leaves a Type-A-orderable graph.
* `IsBipartite.hasTypeBOrder`: every bipartite graph has a Type-B order (Caro–Tuza Thm 3.7(i)).
* `hasTypeAOrder_pendantK3_iff`, `hasTypeAOrder_pendantC4_iff`, `hasTypeAOrder_pendantK4_iff`,
  `hasTypeBOrder_pendantK4_iff` (Lemma 3): Pendant-`K_3`, Pendant-`C_4` (preserving bipartiteness),
  and Pendant-`K_4` (locking `B = ∅` when untagged vertices have odd degree) gadget equivalences.
* `satisfiable_iff_hasTypeAOrder_and_hasTypeBOrder`, `satisfiable_iff_hasTypeAOrder_bip`:
  exact reductions from arbitrary nonempty-clause CNF satisfiability to `HasTypeAOrder`,
  `HasTypeBOrder`, and bipartite `HasTypeAOrder`, with explicit polynomial size bounds.
* `toveySplit`: Tovey's cycle-of-implications reduction from `3-CNF` to `(2,1)-CNF`, proving
  `satisfiable_toveySplit_iff`, `is21CNF_toveySplit`, and `totalLiterals_toveySplit_le`.
* `degree_GBipTypeAGraph_le_five`, `degree_GTypeBGraph_le_six`, `end_to_end_3SAT_to_bipTypeA`,
  `end_to_end_3SAT_to_typeB`: linear-size bounded-degree reductions (`Δ ≤ 5` bipartite Type-A,
  `Δ ≤ 6` Type-B) from arbitrary `3-CNF`.
* `dichotomyGraph_*`: explicit 18-vertex bipartite graph having a Type-B order yet no Type-A
  order.
-/

namespace CaroTuzaOddOrderingComplexity

open SimpleGraph Classical

section CoreDefinitions

variable {V : Type*}

/-- Backward degree `d^-(v)` of `v` in `G` under linear order `π`. -/
noncomputable def dMinus [Fintype V] (G : SimpleGraph V) (π : V ≃ Fin (Fintype.card V))
    (v : V) : ℕ :=
  (Finset.univ.filter fun u => G.Adj u v ∧ π u < π v).card

/-- Forward degree `d^+(v)` of `v` in `G` under linear order `π`. -/
noncomputable def dPlus [Fintype V] (G : SimpleGraph V) (π : V ≃ Fin (Fintype.card V))
    (v : V) : ℕ :=
  (Finset.univ.filter fun u => G.Adj u v ∧ π v < π u).card

/-- A linear order `π` is a Type-A order (OMO) if every vertex has `d^-(v) = 0` or `d^-(v)` odd. -/
def IsTypeAOrder [Fintype V] (G : SimpleGraph V) (π : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ v : V, dMinus G π v = 0 ∨ Odd (dMinus G π v)

/-- `G` has a Type-A order. -/
def HasTypeAOrder [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ π : V ≃ Fin (Fintype.card V), IsTypeAOrder G π

/-- A linear order `π` is a Type-B order (OEO) if every vertex satisfies the Type-A condition
or has even `d^-(v)` and `d^+(v) = 0`. -/
def IsTypeBOrder [Fintype V] (G : SimpleGraph V) (π : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ v : V, (dMinus G π v = 0 ∨ Odd (dMinus G π v)) ∨ (Even (dMinus G π v) ∧ dPlus G π v = 0)

/-- `G` has a Type-B order. -/
def HasTypeBOrder [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ π : V ≃ Fin (Fintype.card V), IsTypeBOrder G π

/-- A linear order `π` is a Tagged Type-A order of `(G, R)` if tagged vertices in `R` have odd
`d^-(v)` and untagged vertices outside `R` have `d^-(v) = 0` or odd. -/
def IsTaggedTypeAOrder [Fintype V] (G : SimpleGraph V) (R : Set V)
    (π : V ≃ Fin (Fintype.card V)) : Prop :=
  (∀ v ∈ R, Odd (dMinus G π v)) ∧ (∀ v ∉ R, dMinus G π v = 0 ∨ Odd (dMinus G π v))

/-- `(G, R)` has a Tagged Type-A order. -/
def HasTaggedTypeAOrder [Fintype V] (G : SimpleGraph V) (R : Set V) : Prop :=
  ∃ π : V ≃ Fin (Fintype.card V), IsTaggedTypeAOrder G R π

/-- A simple graph is bipartite if it has a proper 2-coloring into `Bool`. -/
def IsBipartite (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

lemma IsTypeAOrder.isTypeBOrder [Fintype V] {G : SimpleGraph V}
    {π : V ≃ Fin (Fintype.card V)} (h : IsTypeAOrder G π) : IsTypeBOrder G π :=
  fun v => Or.inl (h v)

lemma HasTypeAOrder.hasTypeBOrder [Fintype V] {G : SimpleGraph V}
    (h : HasTypeAOrder G) : HasTypeBOrder G :=
  let ⟨π, hπ⟩ := h
  ⟨π, hπ.isTypeBOrder⟩

lemma dMinus_add_dPlus_eq_degree [Fintype V] (G : SimpleGraph V)
    (π : V ≃ Fin (Fintype.card V)) (v : V) :
    dMinus G π v + dPlus G π v = G.degree v := by
  unfold dMinus dPlus
  rw [← Finset.card_union_of_disjoint]
  · rw [SimpleGraph.degree]
    congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h.symm
      · exact h.symm
    · intro h
      have hne : u ≠ v := h.ne.symm
      rcases lt_or_gt_of_ne (π.injective.ne hne) with hlt | hgt
      · exact Or.inl ⟨h.symm, hlt⟩
      · exact Or.inr ⟨h.symm, hgt⟩
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    exact lt_asymm hu1.2 hu2.2

/-- Every injective map from a finite type into a linear order induces a position bijection
preserving strict order. -/
lemma exists_equiv_fin_of_injective {V α : Type*} [Fintype V] [LinearOrder α]
    (f : V → α) (hf : Function.Injective f) :
    ∃ π : V ≃ Fin (Fintype.card V), ∀ u v : V, π u < π v ↔ f u < f v := by
  let S : Finset α := Finset.univ.image f
  have hcard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let eFin : Fin (Fintype.card V) ≃o S := S.orderIsoOfFin hcard
  let eImg : V ≃ S :=
    Equiv.ofBijective (fun v => ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩)
      ⟨fun u v h => hf (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
        exact ⟨v, rfl⟩⟩
  refine ⟨eImg.trans eFin.symm.toEquiv, fun u v => ?_⟩
  have hiff : (eImg.trans eFin.symm.toEquiv) u < (eImg.trans eFin.symm.toEquiv) v ↔
      eFin ((eImg.trans eFin.symm.toEquiv) u) < eFin ((eImg.trans eFin.symm.toEquiv) v) :=
    eFin.lt_iff_lt.symm
  rw [hiff]
  simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.apply_symm_apply]
  rfl

lemma dMinus_eq_card_filter_of_order {V α : Type*} [Fintype V] [LinearOrder α]
    {G : SimpleGraph V} {π : V ≃ Fin (Fintype.card V)} {f : V → α}
    (hord : ∀ u v : V, π u < π v ↔ f u < f v) (v : V) :
    dMinus G π v = (Finset.univ.filter fun u => G.Adj u v ∧ f u < f v).card := by
  unfold dMinus
  congr 1
  ext u
  simp [hord]

lemma dPlus_eq_card_filter_of_order {V α : Type*} [Fintype V] [LinearOrder α]
    {G : SimpleGraph V} {π : V ≃ Fin (Fintype.card V)} {f : V → α}
    (hord : ∀ u v : V, π u < π v ↔ f u < f v) (v : V) :
    dPlus G π v = (Finset.univ.filter fun u => G.Adj u v ∧ f v < f u).card := by
  unfold dPlus
  congr 1
  ext u
  simp [hord]

/-- Every bipartite graph has a Type-B order (Caro–Tuza 2024, Theorem 3.7(i)). -/
theorem IsBipartite.hasTypeBOrder [Fintype V] {G : SimpleGraph V}
    (hBip : IsBipartite G) : HasTypeBOrder G := by
  rcases hBip with ⟨c, hc⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let n : ℕ := Fintype.card V + 1
  let f : V → ℕ := fun v => (if c v then 1 else 0) * n + (e v).1
  have hf : Function.Injective f := by
    intro u v huv
    have h1 : (e u).1 < n := Nat.lt_succ_of_lt (e u).2
    have h2 : (e v).1 < n := Nat.lt_succ_of_lt (e v).2
    have hmod : (e u).1 = (e v).1 := by
      have hcu : (if c u then 1 else 0) = (if c v then 1 else 0) := by
        dsimp only [f] at huv
        cases hu : c u <;> cases hv : c v <;> simp only [hu, hv, ↓reduceIte,
          Bool.false_eq_true, one_mul, zero_mul, zero_add] at huv ⊢ <;> omega
      dsimp only [f] at huv
      rw [hcu] at huv
      omega
    exact e.injective (Fin.ext hmod)
  obtain ⟨π, hπ⟩ := exists_equiv_fin_of_injective f hf
  refine ⟨π, fun v => ?_⟩
  by_cases hcv : c v = false
  · left; left
    rw [dMinus_eq_card_filter_of_order hπ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ ⟨hadj, hlt⟩
    have hcu : c u = true := by
      have hne := hc u v hadj
      rw [hcv] at hne
      cases h : c u <;> simp_all
    dsimp only [f] at hlt
    rw [hcu, hcv] at hlt
    have h2 : (e v).1 < n := Nat.lt_succ_of_lt (e v).2
    simp only [↓reduceIte, one_mul, zero_mul, zero_add, Bool.false_eq_true] at hlt
    omega
  · have hcv' : c v = true := by cases h : c v <;> simp_all
    have hdp : dPlus G π v = 0 := by
      rw [dPlus_eq_card_filter_of_order hπ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ ⟨hadj, hlt⟩
      have hcu : c u = false := by
        have hne := hc u v hadj
        rw [hcv'] at hne
        cases h : c u <;> simp_all
      dsimp only [f] at hlt
      rw [hcu, hcv'] at hlt
      have h1 : (e u).1 < n := Nat.lt_succ_of_lt (e u).2
      simp only [↓reduceIte, one_mul, zero_mul, zero_add, Bool.false_eq_true] at hlt
      omega
    rcases Nat.even_or_odd (dMinus G π v) with hev | hodd
    · exact Or.inr ⟨hev, hdp⟩
    · exact Or.inl (Or.inr hodd)

end CoreDefinitions

/-! ## Section 1: Structural Characterizations (Lemmas 1 and 2) -/

section StructuralCharacterizations

variable {V : Type*}

/-- Inductive backward odd-peeling predicate: `S` can be reduced to `∅` by repeatedly deleting
a vertex whose degree inside the remaining induced subgraph is `0` or odd. -/
inductive OddPeelable (G : SimpleGraph V) : Finset V → Prop where
  | empty : OddPeelable G ∅
  | step {S : Finset V} {v : V} (hv : v ∈ S)
      (hdeg : (S.filter fun u => G.Adj u v).card = 0 ∨ Odd (S.filter fun u => G.Adj u v).card)
      (hrest : OddPeelable G (S.erase v)) : OddPeelable G S

private lemma hasTypeAOrder_induce_iff_oddPeelable [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    HasTypeAOrder (G.induce (S : Set V)) ↔ OddPeelable G S := by
  constructor
  · intro hA
    induction hcard : S.card generalizing S with
    | zero =>
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      exact OddPeelable.empty
    | succ k ih =>
      rcases hA with ⟨π, hπ⟩
      have hcardV : Fintype.card ↥(S : Set V) = k + 1 := by
        rw [← hcard]
        exact Fintype.card_ofFinset S (fun _ => Iff.rfl)
      let vmax : ↥(S : Set V) := π.symm ⟨k, by omega⟩
      have hv_mem : vmax.1 ∈ S := vmax.2
      have hmax : ∀ x : ↥(S : Set V), x ≠ vmax → π x < π vmax := by
        intro x hx
        have hlt : (π x).1 ≤ k := by have := (π x).2; omega
        have hne : π x ≠ π vmax := π.injective.ne hx
        have hvval : (π vmax).1 = k := by simp [vmax]
        exact Fin.lt_def.mpr (by
          have : (π x).1 ≠ k := fun heq => hne (Fin.ext (by omega))
          omega)
      have hdm_eq : dMinus (G.induce (S : Set V)) π vmax =
          (S.filter fun u => G.Adj u vmax.1).card := by
        unfold dMinus
        refine Finset.card_bij (fun (x : ↥(S : Set V)) _ => x.1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hx ⊢
          exact ⟨x.2, hx.1⟩
        · intro x₁ _ x₂ _ h
          exact Subtype.ext h
        · intro u hu
          simp only [Finset.mem_filter] at hu
          refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj]
          exact ⟨hu.2, hmax ⟨u, hu.1⟩ (fun h => G.ne_of_adj hu.2 (congrArg Subtype.val h))⟩
      have hdeg : (S.filter fun u => G.Adj u vmax.1).card = 0 ∨
          Odd (S.filter fun u => G.Adj u vmax.1).card := by
        rw [← hdm_eq]
        exact hπ vmax
      have hcard_erase : (S.erase vmax.1).card = k := by
        rw [Finset.card_erase_of_mem hv_mem, hcard]
        omega
      have hA_erase : HasTypeAOrder (G.induce ((S.erase vmax.1 : Finset V) : Set V)) := by
        let f : ↥((S.erase vmax.1 : Finset V) : Set V) → Fin (Fintype.card ↥(S : Set V)) :=
          fun x => π ⟨x.1, Finset.mem_of_mem_erase x.2⟩
        have hf : Function.Injective f := fun x y h =>
          Subtype.ext (Subtype.mk.inj (π.injective h))
        obtain ⟨π', hπ'⟩ := exists_equiv_fin_of_injective f hf
        refine ⟨π', fun x => ?_⟩
        let xS : ↥(S : Set V) := ⟨x.1, Finset.mem_of_mem_erase x.2⟩
        have hEq : dMinus (G.induce ((S.erase vmax.1 : Finset V) : Set V)) π' x =
            dMinus (G.induce (S : Set V)) π xS := by
          rw [dMinus_eq_card_filter_of_order hπ']
          unfold dMinus
          refine Finset.card_bij (fun y _ => ⟨y.1, Finset.mem_of_mem_erase y.2⟩) ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hy ⊢
            exact hy
          · intro y₁ _ y₂ _ h
            exact Subtype.ext (Subtype.mk.inj h)
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hy
            have hyne : y.1 ≠ vmax.1 := by
              intro heq
              have hyvmax : y = vmax := Subtype.ext heq
              subst hyvmax
              have hlt := hmax xS (fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h))
              exact lt_asymm hy.2 hlt
            refine ⟨⟨y.1, Finset.mem_erase.mpr ⟨hyne, y.2⟩⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj]
            exact hy
        rw [hEq]
        exact hπ xS
      exact OddPeelable.step hv_mem hdeg (ih (S.erase vmax.1) hA_erase hcard_erase)
  · intro hP
    induction hP with
    | empty =>
      have : IsEmpty ↥((∅ : Finset V) : Set V) := ⟨fun v => Finset.notMem_empty v.1 v.2⟩
      have : IsEmpty (Fin (Fintype.card ↥((∅ : Finset V) : Set V))) := by
        rw [Fintype.card_eq_zero]; infer_instance
      exact ⟨Equiv.equivOfIsEmpty _ _, fun v => isEmptyElim v⟩
    | @step S v hv hdeg _ ih =>
      rcases ih with ⟨π', hπ'⟩
      let M : ℕ := Fintype.card ↥((S.erase v : Finset V) : Set V)
      let f : ↥(S : Set V) → ℕ := fun x =>
        if h : x.1 = v then M else (π' ⟨x.1, Finset.mem_erase.mpr ⟨h, x.2⟩⟩).1
      have hf : Function.Injective f := by
        intro x y hxy
        by_cases hx : x.1 = v <;> by_cases hy : y.1 = v
        · exact Subtype.ext (hx.trans hy.symm)
        · dsimp only [f] at hxy
          rw [dif_pos hx, dif_neg hy] at hxy
          have := (π' ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2
          omega
        · dsimp only [f] at hxy
          rw [dif_neg hx, dif_pos hy] at hxy
          have := (π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2
          omega
        · dsimp only [f] at hxy
          rw [dif_neg hx, dif_neg hy] at hxy
          have hfin := π'.injective (Fin.ext hxy)
          exact Subtype.ext (Subtype.mk.inj hfin)
      obtain ⟨π, hπ⟩ := exists_equiv_fin_of_injective f hf
      refine ⟨π, fun x => ?_⟩
      by_cases hx : x.1 = v
      · have hEq : dMinus (G.induce (S : Set V)) π x = (S.filter fun u => G.Adj u v).card := by
          rw [dMinus_eq_card_filter_of_order hπ]
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hy ⊢
            exact ⟨y.2, by simpa [hx] using hy.1⟩
          · intro y₁ _ y₂ _ h
            exact Subtype.ext h
          · intro u hu
            simp only [Finset.mem_filter] at hu
            refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj]
            have hne : u ≠ v := hu.2.ne
            refine ⟨by simpa [hx] using hu.2, ?_⟩
            dsimp only [f]
            rw [dif_neg hne, dif_pos hx]
            exact (π' ⟨u, Finset.mem_erase.mpr ⟨hne, hu.1⟩⟩).2
        rw [hEq]
        exact hdeg
      · let x' : ↥((S.erase v : Finset V) : Set V) := ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
        have hEq : dMinus (G.induce (S : Set V)) π x =
            dMinus (G.induce ((S.erase v : Finset V) : Set V)) π' x' := by
          rw [dMinus_eq_card_filter_of_order hπ]
          unfold dMinus
          refine Finset.card_bij
            (fun y hy => ⟨y.1, Finset.mem_erase.mpr ⟨by
              intro hyv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              have hlt := hy.2
              dsimp only [f] at hlt
              rw [dif_pos hyv, dif_neg hx] at hlt
              have := (π' x').2
              omega, y.2⟩⟩)
            ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hy ⊢
            have hyne : y.1 ≠ v := by
              intro hyv
              have hlt := hy.2
              dsimp only [f] at hlt
              rw [dif_pos hyv, dif_neg hx] at hlt
              have := (π' x').2
              omega
            refine ⟨hy.1, ?_⟩
            have hlt := hy.2
            dsimp only [f] at hlt
            rw [dif_neg hyne, dif_neg hx] at hlt
            exact Fin.lt_def.mpr hlt
          · intro y₁ _ y₂ _ h
            exact Subtype.ext (Subtype.mk.inj h)
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hy
            refine ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩, ?_, Subtype.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj]
            refine ⟨hy.1, ?_⟩
            dsimp only [f]
            rw [dif_neg (Finset.mem_erase.mp y.2).1, dif_neg hx]
            exact Fin.lt_def.mp hy.2
        rw [hEq]
        exact hπ' x'

/-- **Lemma 1 (Backward Odd-Peeling Characterization of Type-A Orders):**
A finite simple graph has a Type-A order iff it can be reduced to the empty graph by repeatedly
deleting a vertex of current degree `0` or odd. -/
theorem hasTypeAOrder_iff_oddPeeling [Fintype V] (G : SimpleGraph V) :
    HasTypeAOrder G ↔ OddPeelable G Finset.univ := by
  rw [← hasTypeAOrder_induce_iff_oddPeelable G Finset.univ]
  let e : ↥((Finset.univ : Finset V) : Set V) ≃ V :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, Finset.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨π', hπ'⟩ := exists_equiv_fin_of_injective (fun x : ↥((Finset.univ : Finset V) : Set V) => π x.1)
      (π.injective.comp Subtype.val_injective)
    refine ⟨π', fun x => ?_⟩
    have hEq : dMinus (G.induce ((Finset.univ : Finset V) : Set V)) π' x = dMinus G π x.1 := by
      rw [dMinus_eq_card_filter_of_order hπ']
      unfold dMinus
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨⟨u, Finset.mem_univ u⟩, by simp [hu], rfl⟩
    rw [hEq]
    exact hπ x.1
  · rintro ⟨π, hπ⟩
    obtain ⟨π', hπ'⟩ := exists_equiv_fin_of_injective (fun v : V => π (e.symm v))
      (π.injective.comp e.symm.injective)
    refine ⟨π', fun v => ?_⟩
    have hEq : dMinus G π' v = dMinus (G.induce ((Finset.univ : Finset V) : Set V)) π (e.symm v) := by
      rw [dMinus_eq_card_filter_of_order hπ']
      unfold dMinus
      refine Finset.card_bij (fun u _ => e.symm u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hu ⊢
        exact hu
      · intro u₁ _ u₂ _ h
        exact e.symm.injective h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hu
        exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1, hu.2⟩, Subtype.ext rfl⟩
    rw [hEq]
    exact hπ (e.symm v)

/-- **Lemma 2 (Independent Even-Sink Characterization of Type-B Orders):**
A finite simple graph `G` has a Type-B order iff there exists an independent set `B` of
even-degree vertices such that `G - B` has a Type-A order. -/
theorem hasTypeBOrder_iff_indepEvenSink [Fintype V] (G : SimpleGraph V) :
    HasTypeBOrder G ↔
      ∃ B : Set V, G.IsIndepSet B ∧ (∀ v ∈ B, Even (G.degree v)) ∧ HasTypeAOrder (G.induce Bᶜ) := by
  constructor
  · rintro ⟨π, hπ⟩
    let B : Set V := {v : V | dMinus G π v ≠ 0 ∧ Even (dMinus G π v)}
    have hdp_zero : ∀ v ∈ B, dPlus G π v = 0 := by
      intro v hv
      rcases hπ v with (h0 | hodd) | ⟨_, hdp⟩
      · exact False.elim (hv.1 h0)
      · exact False.elim ((Nat.not_odd_iff_even.mpr hv.2) hodd)
      · exact hdp
    have hIndep : G.IsIndepSet B := by
      intro u hu v hv hne hadj
      rcases lt_or_gt_of_ne (π.injective.ne hne) with hlt | hgt
      · have hpos : 0 < dPlus G π u := by
          unfold dPlus
          exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hlt⟩⟩
        have h0 := hdp_zero u hu
        omega
      · have hpos : 0 < dPlus G π v := by
          unfold dPlus
          exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hgt⟩⟩
        have h0 := hdp_zero v hv
        omega
    have hEven : ∀ v ∈ B, Even (G.degree v) := by
      intro v hv
      have hsum := dMinus_add_dPlus_eq_degree G π v
      rw [hdp_zero v hv, add_zero] at hsum
      rw [← hsum]
      exact hv.2
    obtain ⟨π', hπ'⟩ := exists_equiv_fin_of_injective (fun x : ↥Bᶜ => π x.1)
      (π.injective.comp Subtype.val_injective)
    refine ⟨B, hIndep, hEven, ?_⟩
    have hA : HasTypeAOrder (G.induce Bᶜ) := by
      refine ⟨π', fun x => ?_⟩
      have hEq : dMinus (G.induce Bᶜ) π' x = dMinus G π x.1 := by
        rw [dMinus_eq_card_filter_of_order hπ']
        unfold dMinus
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hy ⊢
          exact hy
        · intro y₁ _ y₂ _ h
          exact Subtype.ext h
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have huBc : u ∈ Bᶜ := by
            intro huB
            have hpos : 0 < dPlus G π u := by
              unfold dPlus
              exact Finset.card_pos.mpr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1.symm, hu.2⟩⟩
            have h0 := hdp_zero u huB
            omega
          exact ⟨⟨u, huBc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1, hu.2⟩, rfl⟩
      rw [hEq]
      by_contra hnot
      push Not at hnot
      have hev : Even (dMinus G π x.1) := Nat.not_odd_iff_even.mp hnot.2
      exact x.2 ⟨hnot.1, hev⟩
    convert hA
  · rintro ⟨B, hIndep, hEven, π', hπ'⟩
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let M : ℕ := Fintype.card (↥Bᶜ) + Fintype.card V + 1
    let f : V → ℕ := fun v =>
      if hv : v ∈ Bᶜ then (π' ⟨v, hv⟩).1 else M + (eV v).1
    have hf : Function.Injective f := by
      intro u v huv
      by_cases hu : u ∈ Bᶜ <;> by_cases hv : v ∈ Bᶜ
      · dsimp only [f] at huv
        rw [dif_pos hu, dif_pos hv] at huv
        exact congrArg Subtype.val (π'.injective (Fin.ext huv))
      · dsimp only [f] at huv
        rw [dif_pos hu, dif_neg hv] at huv
        have := (π' ⟨u, hu⟩).2
        omega
      · dsimp only [f] at huv
        rw [dif_neg hu, dif_pos hv] at huv
        have := (π' ⟨v, hv⟩).2
        omega
      · dsimp only [f] at huv
        rw [dif_neg hu, dif_neg hv] at huv
        exact eV.injective (Fin.ext (by omega))
    obtain ⟨π, hπ⟩ := exists_equiv_fin_of_injective f hf
    refine ⟨π, fun v => ?_⟩
    by_cases hv : v ∈ Bᶜ
    · left
      have hEq : dMinus G π v = dMinus (G.induce Bᶜ) π' ⟨v, hv⟩ := by
        rw [dMinus_eq_card_filter_of_order hπ]
        unfold dMinus
        refine Finset.card_bij
          (fun u hu => ⟨u, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            by_contra huB
            have hlt := hu.2
            dsimp only [f] at hlt
            rw [dif_neg huB, dif_pos hv] at hlt
            have := (π' ⟨v, hv⟩).2
            omega⟩) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hu ⊢
          have huBc : u ∈ Bᶜ := by
            by_contra huB
            have hlt := hu.2
            dsimp only [f] at hlt
            rw [dif_neg huB, dif_pos hv] at hlt
            have := (π' ⟨v, hv⟩).2
            omega
          refine ⟨hu.1, ?_⟩
          have hlt := hu.2
          dsimp only [f] at hlt
          rw [dif_pos huBc, dif_pos hv] at hlt
          exact Fin.lt_def.mpr hlt
        · intro u₁ _ u₂ _ h
          exact congrArg Subtype.val h
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.induce_adj] at hu
          refine ⟨u.1, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hu.1, ?_⟩
          dsimp only [f]
          rw [dif_pos u.2, dif_pos hv]
          exact Fin.lt_def.mp hu.2
      rw [hEq]
      exact hπ' ⟨v, hv⟩
    · right
      have hvB : v ∈ B := by simpa using hv
      have hdp : dPlus G π v = 0 := by
        rw [dPlus_eq_card_filter_of_order hπ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨hadj, hlt⟩
        have huBc : u ∈ Bᶜ := by
          intro huB
          exact hIndep huB hvB hadj.ne hadj
        dsimp only [f] at hlt
        rw [dif_neg hv, dif_pos huBc] at hlt
        have := (π' ⟨u, huBc⟩).2
        omega
      have hdm : dMinus G π v = G.degree v := by
        have hsum := dMinus_add_dPlus_eq_degree G π v
        omega
      rw [hdm]
      exact ⟨hEven v hvB, hdp⟩

end StructuralCharacterizations

/-! ## Section 2: Gadget Tagging Lemmas (Lemma 3: Pendant-K3, Pendant-C4, Pendant-K4) -/

section GadgetTagging

variable {V : Type*}

/-- Vertex type for the Pendant-`K_3` construction on `(H, R)`. -/
abbrev PendantK3V (V : Type*) (R : Set V) := V ⊕ (R × Fin 2)

/-- Vertex type for the Pendant-`C_4` construction on `(H, R)`. -/
abbrev PendantC4V (V : Type*) (R : Set V) := V ⊕ (R × Fin 3)

/-- Vertex type for the Pendant-`K_4` construction on `(H, R)`. -/
abbrev PendantK4V (V : Type*) (R : Set V) := V ⊕ (R × Fin 3)

/-- Pendant-`K_3` graph `G_{K_3}(H, R)`: attaches a private triangle `(v, b_v, c_v)` to each `v ∈ R`. -/
def pendantK3Graph (H : SimpleGraph V) (R : Set V) : SimpleGraph (PendantK3V V R) where
  Adj x y := match x, y with
    | .inl u, .inl v => H.Adj u v
    | .inl v, .inr (r, _) => v = r.1
    | .inr (r, _), .inl v => r.1 = v
    | .inr (r₁, i), .inr (r₂, j) => r₁ = r₂ ∧ i ≠ j
  symm := ⟨by
    rintro (u | ⟨r₁, i⟩) (v | ⟨r₂, j⟩) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨r, i⟩) h
    · exact H.loopless.irrefl u h
    · exact h.2 rfl⟩

/-- Pendant-`C_4` graph `G_{C_4}(H, R)`: attaches a private 4-cycle `(v, a_v, b_v, c_v)` to each `v ∈ R`. -/
def pendantC4Graph (H : SimpleGraph V) (R : Set V) : SimpleGraph (PendantC4V V R) where
  Adj x y := match x, y with
    | .inl u, .inl v => H.Adj u v
    | .inl v, .inr (r, i) => v = r.1 ∧ (i = 0 ∨ i = 2)
    | .inr (r, i), .inl v => r.1 = v ∧ (i = 0 ∨ i = 2)
    | .inr (r₁, i), .inr (r₂, j) =>
        r₁ = r₂ ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
  symm := ⟨by
    rintro (u | ⟨r₁, i⟩) (v | ⟨r₂, j⟩) h
    · exact h.symm
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · rcases h with ⟨rfl, h | h | h | h⟩
      · exact ⟨rfl, Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
      · exact ⟨rfl, Or.inl ⟨h.2, h.1⟩⟩
      · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))⟩
      · exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))⟩⟩
  loopless := ⟨by
    rintro (u | ⟨r, i⟩) h
    · exact H.loopless.irrefl u h
    · rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩

/-- Pendant-`K_4` graph `G_{K_4}(H, R)`: attaches a private 4-clique `{v, a_v, b_v, c_v}` to each `v ∈ R`. -/
def pendantK4Graph (H : SimpleGraph V) (R : Set V) : SimpleGraph (PendantK4V V R) where
  Adj x y := match x, y with
    | .inl u, .inl v => H.Adj u v
    | .inl v, .inr (r, _) => v = r.1
    | .inr (r, _), .inl v => r.1 = v
    | .inr (r₁, i), .inr (r₂, j) => r₁ = r₂ ∧ i ≠ j
  symm := ⟨by
    rintro (u | ⟨r₁, i⟩) (v | ⟨r₂, j⟩) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨r, i⟩) h
    · exact H.loopless.irrefl u h
    · exact h.2 rfl⟩

/-- Attaching pendant `C_4` gadgets preserves bipartiteness. -/
theorem isBipartite_pendantC4Graph {H : SimpleGraph V} {R : Set V}
    (hBip : IsBipartite H) : IsBipartite (pendantC4Graph H R) := by
  rcases hBip with ⟨c, hc⟩
  refine ⟨fun x => match x with
    | .inl v => c v
    | .inr (r, i) => if i = 1 then c r.1 else !(c r.1), ?_⟩
  rintro (u | ⟨r₁, i⟩) (v | ⟨r₂, j⟩) h
  · exact hc u v h
  · rcases h with ⟨rfl, rfl | rfl⟩ <;> simp
  · rcases h with ⟨rfl, rfl | rfl⟩ <;> simp
  · rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp

/-- Degree formulas in `pendantC4Graph`. -/
lemma degree_pendantC4_inl [Fintype V] (H : SimpleGraph V) (R : Set V) (v : V) :
    (pendantC4Graph H R).degree (.inl v) = H.degree v + if v ∈ R then 2 else 0 := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  have hsplit : (pendantC4Graph H R).neighborFinset (.inl v) =
      (H.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      Finset.univ.filter fun x : PendantC4V V R =>
        ∃ (r : R) (i : Fin 3), x = .inr (r, i) ∧ v = r.1 ∧ (i = 0 ∨ i = 2) := by
    ext x
    rcases x with u | ⟨r, i⟩
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, Finset.mem_filter,
        Finset.mem_univ, true_and, reduceCtorEq, false_and, exists_false, or_false]
      rfl
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_or,
        Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq]
      simp [pendantC4Graph]
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
  · congr 1
    by_cases hv : v ∈ R
    · rw [if_pos hv]
      have hset : (Finset.univ.filter fun x : PendantC4V V R =>
          ∃ (r : R) (i : Fin 3), x = .inr (r, i) ∧ v = r.1 ∧ (i = 0 ∨ i = 2)) =
          {Sum.inr (⟨v, hv⟩, (0 : Fin 3)), Sum.inr (⟨v, hv⟩, (2 : Fin 3))} := by
        ext x
        rcases x with u | ⟨r, i⟩
        · simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨r', i', ⟨rfl, rfl⟩, hvr, hi⟩
            have hr : r = ⟨v, hv⟩ := Subtype.ext hvr.symm
            subst hr
            rcases hi with rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨v, hv⟩, 0, ⟨rfl, rfl⟩, rfl, Or.inl rfl⟩
            · exact ⟨⟨v, hv⟩, 2, ⟨rfl, rfl⟩, rfl, Or.inr rfl⟩
      rw [hset, Finset.card_pair]
      intro h; simp at h
    · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ ⟨r, i, _, hvr, _⟩
      exact hv (hvr ▸ r.2)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    rcases hx1 with ⟨u, _, rfl⟩
    rcases hx2 with ⟨r, i, h, _, _⟩
    exact Sum.inl_ne_inr h

lemma degree_pendantC4_inr [Fintype V] (H : SimpleGraph V) (R : Set V) (r : R) (i : Fin 3) :
    (pendantC4Graph H R).degree (.inr (r, i)) = 2 := by
  rw [SimpleGraph.degree]
  fin_cases i
  · change ((pendantC4Graph H R).neighborFinset (.inr (r, (0 : Fin 3)))).card = 2
    have hset : (pendantC4Graph H R).neighborFinset (.inr (r, (0 : Fin 3))) =
        {Sum.inl r.1, Sum.inr (r, (1 : Fin 3))} := by
      ext x; rcases x with u | ⟨r', j⟩
      · rw [SimpleGraph.mem_neighborFinset]; simp [pendantC4Graph, eq_comm]
      · rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [pendantC4Graph, eq_comm]
    rw [hset, Finset.card_pair (by simp)]
  · change ((pendantC4Graph H R).neighborFinset (.inr (r, (1 : Fin 3)))).card = 2
    have hset : (pendantC4Graph H R).neighborFinset (.inr (r, (1 : Fin 3))) =
        {Sum.inr (r, (0 : Fin 3)), Sum.inr (r, (2 : Fin 3))} := by
      ext x; rcases x with u | ⟨r', j⟩
      · rw [SimpleGraph.mem_neighborFinset]; simp [pendantC4Graph]
      · rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [pendantC4Graph, eq_comm]
    rw [hset, Finset.card_pair (by simp)]
  · change ((pendantC4Graph H R).neighborFinset (.inr (r, (2 : Fin 3)))).card = 2
    have hset : (pendantC4Graph H R).neighborFinset (.inr (r, (2 : Fin 3))) =
        {Sum.inl r.1, Sum.inr (r, (1 : Fin 3))} := by
      ext x; rcases x with u | ⟨r', j⟩
      · rw [SimpleGraph.mem_neighborFinset]; simp [pendantC4Graph, eq_comm]
      · rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [pendantC4Graph, eq_comm]
    rw [hset, Finset.card_pair (by simp)]

/-- Degree formulas in `pendantK4Graph`. -/
lemma degree_pendantK4_inl [Fintype V] (H : SimpleGraph V) (R : Set V) (v : V) :
    (pendantK4Graph H R).degree (.inl v) = H.degree v + if v ∈ R then 3 else 0 := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  have hsplit : (pendantK4Graph H R).neighborFinset (.inl v) =
      (H.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      Finset.univ.filter fun x : PendantK4V V R =>
        ∃ (r : R) (i : Fin 3), x = .inr (r, i) ∧ v = r.1 := by
    ext x
    rcases x with u | ⟨r, i⟩
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, Finset.mem_filter,
        Finset.mem_univ, true_and, reduceCtorEq, false_and, exists_false, or_false]
      rfl
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_or,
        Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq]
      simp [pendantK4Graph]
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
  · congr 1
    by_cases hv : v ∈ R
    · rw [if_pos hv]
      have hset : (Finset.univ.filter fun x : PendantK4V V R =>
          ∃ (r : R) (i : Fin 3), x = .inr (r, i) ∧ v = r.1) =
          {Sum.inr (⟨v, hv⟩, (0 : Fin 3)), Sum.inr (⟨v, hv⟩, (1 : Fin 3)),
           Sum.inr (⟨v, hv⟩, (2 : Fin 3))} := by
        ext x
        rcases x with u | ⟨r, i⟩
        · simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨r', i', ⟨rfl, rfl⟩, hvr⟩
            have hr : r = ⟨v, hv⟩ := Subtype.ext hvr.symm
            subst hr
            fin_cases i <;> simp
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨v, hv⟩, 0, ⟨rfl, rfl⟩, rfl⟩
            · exact ⟨⟨v, hv⟩, 1, ⟨rfl, rfl⟩, rfl⟩
            · exact ⟨⟨v, hv⟩, 2, ⟨rfl, rfl⟩, rfl⟩
      rw [hset]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
    · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ ⟨r, i, _, hvr⟩
      exact hv (hvr ▸ r.2)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    rcases hx1 with ⟨u, _, rfl⟩
    rcases hx2 with ⟨r, i, h, _⟩
    exact Sum.inl_ne_inr h

lemma degree_pendantK4_inr [Fintype V] (H : SimpleGraph V) (R : Set V) (r : R) (i : Fin 3) :
    (pendantK4Graph H R).degree (.inr (r, i)) = 3 := by
  rw [SimpleGraph.degree]
  fin_cases i
  · change ((pendantK4Graph H R).neighborFinset (.inr (r, (0 : Fin 3)))).card = 3
    have hset : (pendantK4Graph H R).neighborFinset (.inr (r, (0 : Fin 3))) =
        {Sum.inl r.1, Sum.inr (r, (1 : Fin 3)), Sum.inr (r, (2 : Fin 3))} := by
      ext x; rcases x with u | ⟨r', j⟩
      · rw [SimpleGraph.mem_neighborFinset]; simp [pendantK4Graph, eq_comm]
      · rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [pendantK4Graph, eq_comm]
    rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  · change ((pendantK4Graph H R).neighborFinset (.inr (r, (1 : Fin 3)))).card = 3
    have hset : (pendantK4Graph H R).neighborFinset (.inr (r, (1 : Fin 3))) =
        {Sum.inl r.1, Sum.inr (r, (0 : Fin 3)), Sum.inr (r, (2 : Fin 3))} := by
      ext x; rcases x with u | ⟨r', j⟩
      · rw [SimpleGraph.mem_neighborFinset]; simp [pendantK4Graph, eq_comm]
      · rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [pendantK4Graph, eq_comm]
    rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  · change ((pendantK4Graph H R).neighborFinset (.inr (r, (2 : Fin 3)))).card = 3
    have hset : (pendantK4Graph H R).neighborFinset (.inr (r, (2 : Fin 3))) =
        {Sum.inl r.1, Sum.inr (r, (0 : Fin 3)), Sum.inr (r, (1 : Fin 3))} := by
      ext x; rcases x with u | ⟨r', j⟩
      · rw [SimpleGraph.mem_neighborFinset]; simp [pendantK4Graph, eq_comm]
      · rw [SimpleGraph.mem_neighborFinset]; fin_cases j <;> simp [pendantK4Graph, eq_comm]
    rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

/-- Helper: counting predecessors in a 2-element neighbor set `{a, b}` (`a ≠ b`). -/
private lemma card_filter_two {α : Type*} [Fintype α] {P : α → Prop} {a b : α}
    (hab : a ≠ b) (hiff : ∀ x, P x ↔ x = a ∨ x = b) (Q : α → Prop)
    [DecidablePred (fun x => P x ∧ Q x)] [Decidable (Q a)] [Decidable (Q b)] :
    (Finset.univ.filter fun x => P x ∧ Q x).card =
      (if Q a then 1 else 0) + (if Q b then 1 else 0) := by
  have h1 : Finset.univ.filter (fun x => P x ∧ Q x) =
      ({a, b} : Finset α).filter Q := by
    ext x; simp [hiff]
  rw [h1, Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : Q a <;> by_cases hb : Q b
  · rw [if_pos ha, if_pos hb, if_pos ha, if_pos hb,
        Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  · rw [if_pos ha, if_neg hb, if_pos ha, if_neg hb,
        Finset.card_insert_of_notMem (by simp), Finset.card_empty]
  · rw [if_neg ha, if_pos hb, if_neg ha, if_pos hb, Finset.card_singleton]
  · rw [if_neg ha, if_neg hb, if_neg ha, if_neg hb, Finset.card_empty]

/-- Helper: counting predecessors in a 3-element neighbor set `{a, b, c}` (pairwise distinct). -/
private lemma card_filter_three {α : Type*} [Fintype α] {P : α → Prop} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hiff : ∀ x, P x ↔ x = a ∨ x = b ∨ x = c) (Q : α → Prop)
    [DecidablePred (fun x => P x ∧ Q x)] [Decidable (Q a)] [Decidable (Q b)] [Decidable (Q c)] :
    (Finset.univ.filter fun x => P x ∧ Q x).card =
      (if Q a then 1 else 0) + (if Q b then 1 else 0) + (if Q c then 1 else 0) := by
  have h1 : Finset.univ.filter (fun x => P x ∧ Q x) =
      ({a, b, c} : Finset α).filter Q := by
    ext x; simp [hiff]
  rw [h1, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  by_cases ha : Q a <;> by_cases hb : Q b <;> by_cases hc : Q c
  · rw [if_pos ha, if_pos hb, if_pos hc, if_pos ha, if_pos hb, if_pos hc,
        Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  · rw [if_pos ha, if_pos hb, if_neg hc, if_pos ha, if_pos hb, if_neg hc,
        Finset.card_insert_of_notMem (by simp [hab]),
        Finset.card_insert_of_notMem (by simp), Finset.card_empty]
  · rw [if_pos ha, if_neg hb, if_pos hc, if_pos ha, if_neg hb, if_pos hc,
        Finset.card_insert_of_notMem (by simp [hac]), Finset.card_singleton]
  · rw [if_pos ha, if_neg hb, if_neg hc, if_pos ha, if_neg hb, if_neg hc,
        Finset.card_insert_of_notMem (by simp), Finset.card_empty]
  · rw [if_neg ha, if_pos hb, if_pos hc, if_neg ha, if_pos hb, if_pos hc,
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  · rw [if_neg ha, if_pos hb, if_neg hc, if_neg ha, if_pos hb, if_neg hc,
        Finset.card_insert_of_notMem (by simp), Finset.card_empty]
  · rw [if_neg ha, if_neg hb, if_pos hc, if_neg ha, if_neg hb, if_pos hc,
        Finset.card_singleton]
  · rw [if_neg ha, if_neg hb, if_neg hc, if_neg ha, if_neg hb, if_neg hc,
        Finset.card_empty]

private lemma not_zero_or_odd_two : ¬ ((2 : ℕ) = 0 ∨ Odd (2 : ℕ)) := by
  rintro (h | ⟨k, hk⟩) <;> omega

private lemma k3_sat_lt {x a b : ℕ} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (ha : (if x < a then 1 else 0) + (if b < a then 1 else 0) ≠ 2)
    (hb : (if x < b then 1 else 0) + (if a < b then 1 else 0) ≠ 2) :
    a < x ∧ b < x := by
  have h1 : ¬ (x < a ∧ b < a) := fun ⟨h1, h2⟩ => ha (by rw [if_pos h1, if_pos h2])
  have h2 : ¬ (x < b ∧ a < b) := fun ⟨h1, h2⟩ => hb (by rw [if_pos h1, if_pos h2])
  omega

private lemma c4_sat_lt {x a b c : ℕ}
    (hxa : x ≠ a) (hxc : x ≠ c) (hab : a ≠ b) (hbc : b ≠ c)
    (ha : (if x < a then 1 else 0) + (if b < a then 1 else 0) ≠ 2)
    (hb : (if a < b then 1 else 0) + (if c < b then 1 else 0) ≠ 2)
    (hc : (if x < c then 1 else 0) + (if b < c then 1 else 0) ≠ 2) :
    a < x ∧ c < x := by
  have h1 : ¬ (x < a ∧ b < a) := fun ⟨h1, h2⟩ => ha (by rw [if_pos h1, if_pos h2])
  have h2 : ¬ (a < b ∧ c < b) := fun ⟨h1, h2⟩ => hb (by rw [if_pos h1, if_pos h2])
  have h3 : ¬ (x < c ∧ b < c) := fun ⟨h1, h2⟩ => hc (by rw [if_pos h1, if_pos h2])
  omega

private lemma k4_third_is_root {x a b c : ℕ}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (if x < a then 1 else 0) + (if b < a then 1 else 0) + (if c < a then 1 else 0) ≠ 2)
    (hb : (if x < b then 1 else 0) + (if a < b then 1 else 0) + (if c < b then 1 else 0) ≠ 2)
    (hc : (if x < c then 1 else 0) + (if a < c then 1 else 0) + (if b < c then 1 else 0) ≠ 2) :
    (if a < x then 1 else 0) + (if b < x then 1 else 0) + (if c < x then 1 else 0) = 2 := by
  wlog h1 : a < b generalizing a b c
  · have := this hxb hxa hxc hab.symm hbc hac (by omega) (by omega) (by omega) (by omega)
    omega
  wlog h2 : b < c generalizing a b c
  · rcases lt_or_gt_of_ne hac with hlt | hgt
    · have := this hxa hxc hxb hac hab hbc.symm (by omega) (by omega) (by omega) hlt (by omega)
      omega
    · have := this hxc hxa hxb hac.symm hbc.symm hab (by omega) (by omega) (by omega) hgt h1
      omega
  -- Now `a < b < c`. Case split on the 4 positions of `x` relative to `b` and `c`:
  by_cases hxb' : x < b
  · exfalso
    apply hb
    rw [if_pos hxb', if_pos h1, if_neg (by omega)]
  · by_cases hcx : c < x
    · exfalso
      apply hc
      rw [if_neg (by omega), if_pos (by omega), if_pos h2]
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]

/-- **Lemma 3(1) (Pendant-`K_3` Tagging Lemma):**
`G_{K_3}(H, R)` has a Type-A order iff `(H, R)` has a Tagged Type-A order. -/
theorem hasTypeAOrder_pendantK3_iff [Fintype V] (H : SimpleGraph V) (R : Set V) :
    HasTypeAOrder (pendantK3Graph H R) ↔ HasTaggedTypeAOrder H R := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨πH, hπH⟩ := exists_equiv_fin_of_injective (fun v : V => π (.inl v))
      (π.injective.comp Sum.inl_injective)
    have hsat_lt : ∀ r : R, π (.inr (r, 0)) < π (.inl r.1) ∧ π (.inr (r, 1)) < π (.inl r.1) := by
      intro r
      have hdm0 : dMinus (pendantK3Graph H R) π (.inr (r, 0)) =
          (if π (.inl r.1) < π (.inr (r, 0)) then 1 else 0) +
          (if π (.inr (r, 1)) < π (.inr (r, 0)) then 1 else 0) := by
        unfold dMinus
        exact card_filter_two (P := fun u => (pendantK3Graph H R).Adj u (.inr (r, 0)))
          (a := .inl r.1) (b := .inr (r, 1)) (by simp) (by
            rintro (u | ⟨r', j⟩)
            · simp [pendantK3Graph]
            · fin_cases j <;> simp [pendantK3Graph]) (fun u => π u < π (.inr (r, 0)))
      have hdm1 : dMinus (pendantK3Graph H R) π (.inr (r, 1)) =
          (if π (.inl r.1) < π (.inr (r, 1)) then 1 else 0) +
          (if π (.inr (r, 0)) < π (.inr (r, 1)) then 1 else 0) := by
        unfold dMinus
        exact card_filter_two (P := fun u => (pendantK3Graph H R).Adj u (.inr (r, 1)))
          (a := .inl r.1) (b := .inr (r, 0)) (by simp) (by
            rintro (u | ⟨r', j⟩)
            · simp [pendantK3Graph]
            · fin_cases j <;> simp [pendantK3Graph]) (fun u => π u < π (.inr (r, 1)))
      have hA0 := hπ (.inr (r, 0))
      have hA1 := hπ (.inr (r, 1))
      rw [hdm0] at hA0
      rw [hdm1] at hA1
      have hne0 : (π (.inl r.1)).1 ≠ (π (.inr (r, 0))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne1 : (π (.inl r.1)).1 ≠ (π (.inr (r, 1))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne01 : (π (.inr (r, 0))).1 ≠ (π (.inr (r, 1))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      simp only [Fin.lt_def] at hA0 hA1 ⊢
      exact k3_sat_lt hne0 hne1 hne01
        (fun h => not_zero_or_odd_two (h ▸ hA0))
        (fun h => not_zero_or_odd_two (h ▸ hA1))
    have hdm_inl : ∀ v : V, dMinus (pendantK3Graph H R) π (.inl v) =
        dMinus H πH v + if v ∈ R then 2 else 0 := by
      intro v
      rw [dMinus_eq_card_filter_of_order hπH]
      unfold dMinus
      have hsplit : (Finset.univ.filter fun u : PendantK3V V R =>
          (pendantK3Graph H R).Adj u (.inl v) ∧ π u < π (.inl v)) =
          (Finset.univ.filter fun u : V => H.Adj u v ∧ π (.inl u) < π (.inl v)).map
            ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ.filter fun u : PendantK3V V R =>
            ∃ (r : R) (i : Fin 2), u = .inr (r, i) ∧ r.1 = v ∧ π (.inr (r, i)) < π (.inl v)) := by
        ext x
        rcases x with u | ⟨r, i⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
            reduceCtorEq, false_and, exists_false, or_false]
          rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
            exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq]
          simp [pendantK3Graph]
      rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
      · congr 1
        by_cases hv : v ∈ R
        · rw [if_pos hv]
          have hpair : (Finset.univ.filter fun u : PendantK3V V R =>
              ∃ (r : R) (i : Fin 2), u = .inr (r, i) ∧ r.1 = v ∧ π (.inr (r, i)) < π (.inl v)) =
              {Sum.inr (⟨v, hv⟩, (0 : Fin 2)), Sum.inr (⟨v, hv⟩, (1 : Fin 2))} := by
            ext x
            rcases x with u | ⟨r, i⟩
            · simp
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
              constructor
              · rintro ⟨r', i', ⟨rfl, rfl⟩, hrv, _⟩
                have hr : r = ⟨v, hv⟩ := Subtype.ext hrv
                subst hr
                fin_cases i <;> simp
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨v, hv⟩, 0, ⟨rfl, rfl⟩, rfl, (hsat_lt ⟨v, hv⟩).1⟩
                · exact ⟨⟨v, hv⟩, 1, ⟨rfl, rfl⟩, rfl, (hsat_lt ⟨v, hv⟩).2⟩
          rw [hpair, Finset.card_pair (by simp)]
        · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ ⟨r, _, _, hrv, _⟩
          exact hv (hrv ▸ r.2)
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, h, _, _⟩
        exact Sum.inl_ne_inr h
    refine ⟨πH, fun v hv => ?_, fun v hv => ?_⟩
    · have hAv := hπ (.inl v)
      rw [hdm_inl v, if_pos hv] at hAv
      rcases hAv with h0 | ⟨k, hk⟩
      · omega
      · exact ⟨k - 1, by omega⟩
    · have hAv := hπ (.inl v)
      rw [hdm_inl v, if_neg hv, add_zero] at hAv
      exact hAv
  · rintro ⟨πH, hR, hNR⟩
    let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
    let M : ℕ := 2 * Fintype.card R + 1
    let f : PendantK3V V R → ℕ := fun x => match x with
      | .inr (r, i) => 2 * (eR r).1 + i.1
      | .inl v => M + (πH v).1
    have hf : Function.Injective f := by
      rintro (u | ⟨r₁, i₁⟩) (v | ⟨r₂, i₂⟩) h
      · dsimp only [f] at h
        exact congrArg Sum.inl (πH.injective (Fin.ext (by omega)))
      · dsimp only [f] at h
        have := (eR r₂).2; have := i₂.2; omega
      · dsimp only [f] at h
        have := (eR r₁).2; have := i₁.2; omega
      · dsimp only [f] at h
        have h1 : i₁.1 < 2 := i₁.2
        have h2 : i₂.1 < 2 := i₂.2
        have hr : eR r₁ = eR r₂ := Fin.ext (by omega)
        have hi : i₁ = i₂ := Fin.ext (by omega)
        rw [eR.injective hr, hi]
    obtain ⟨π, hπ⟩ := exists_equiv_fin_of_injective f hf
    refine ⟨π, ?_⟩
    rintro (v | ⟨r, i⟩)
    · have hEq : dMinus (pendantK3Graph H R) π (.inl v) =
          dMinus H πH v + if v ∈ R then 2 else 0 := by
        rw [dMinus_eq_card_filter_of_order hπ]
        unfold dMinus
        have hsplit : (Finset.univ.filter fun u : PendantK3V V R =>
            (pendantK3Graph H R).Adj u (.inl v) ∧ f u < f (.inl v)) =
            (Finset.univ.filter fun u : V => H.Adj u v ∧ πH u < πH v).map
              ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter fun u : PendantK3V V R =>
              ∃ (r : R) (i : Fin 2), u = .inr (r, i) ∧ r.1 = v) := by
          ext x
          rcases x with u | ⟨r, i⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
              reduceCtorEq, false_and, exists_false, or_false]
            simp only [pendantK3Graph]
            constructor <;> rintro ⟨h1, h2⟩ <;>
              exact ⟨h1, by dsimp only [f] at *; rw [Fin.lt_def] at *; omega⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl_ne_inr, and_false,
              exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq]
            simp only [pendantK3Graph]
            constructor
            · rintro ⟨hrv, _⟩; exact ⟨r, i, ⟨rfl, rfl⟩, hrv⟩
            · rintro ⟨r', i', ⟨rfl, rfl⟩, hrv⟩
              refine ⟨hrv, ?_⟩
              dsimp only [f]; have := (eR r).2; have := i.2; omega
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
        · congr 1
          by_cases hv : v ∈ R
          · rw [if_pos hv]
            have hpair : (Finset.univ.filter fun u : PendantK3V V R =>
                ∃ (r : R) (i : Fin 2), u = .inr (r, i) ∧ r.1 = v) =
                {Sum.inr (⟨v, hv⟩, (0 : Fin 2)), Sum.inr (⟨v, hv⟩, (1 : Fin 2))} := by
              ext x; rcases x with u | ⟨r, i⟩
              · simp
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨r', i', ⟨rfl, rfl⟩, hrv⟩
                  have hr : r = ⟨v, hv⟩ := Subtype.ext hrv
                  subst hr; fin_cases i <;> simp
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact ⟨⟨v, hv⟩, 0, ⟨rfl, rfl⟩, rfl⟩
                  · exact ⟨⟨v, hv⟩, 1, ⟨rfl, rfl⟩, rfl⟩
            rw [hpair, Finset.card_pair (by simp)]
          · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ ⟨r, _, _, hrv⟩; exact hv (hrv ▸ r.2)
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, h, _⟩
          exact Sum.inl_ne_inr h
      rw [hEq]
      by_cases hv : v ∈ R
      · rw [if_pos hv]
        right
        rcases hR v hv with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      · rw [if_neg hv, add_zero]
        exact hNR v hv
    · rw [dMinus_eq_card_filter_of_order hπ]
      fin_cases i <;> dsimp only
      · left
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro (u | ⟨r', j⟩) _ ⟨hadj, hlt⟩
        · dsimp only [f] at hlt; have := (eR r).2; omega
        · simp only [pendantK3Graph] at hadj
          rcases hadj with ⟨rfl, hne⟩
          dsimp only [f] at hlt; omega
      · right
        change Odd (Finset.univ.filter fun u : PendantK3V V R =>
            (pendantK3Graph H R).Adj u (.inr (r, 1)) ∧ f u < f (.inr (r, 1))).card
        have hdm1 : (Finset.univ.filter fun u : PendantK3V V R =>
            (pendantK3Graph H R).Adj u (.inr (r, 1)) ∧ f u < f (.inr (r, 1))).card =
            (if f (.inl r.1) < f (.inr (r, 1)) then 1 else 0) +
            (if f (.inr (r, 0)) < f (.inr (r, 1)) then 1 else 0) :=
          card_filter_two (P := fun u => (pendantK3Graph H R).Adj u (.inr (r, 1)))
            (a := .inl r.1) (b := .inr (r, 0)) (by simp) (by
              rintro (u | ⟨r', j⟩)
              · simp [pendantK3Graph]
              · fin_cases j <;> simp [pendantK3Graph]) (fun u => f u < f (.inr (r, 1)))
        rw [hdm1]
        have h1 : ¬ f (.inl r.1) < f (.inr (r, 1)) := by
          dsimp only [f]; have := (eR r).2; omega
        have h2 : f (.inr (r, 0)) < f (.inr (r, 1)) := by dsimp only [f]; omega
        rw [if_neg h1, if_pos h2]
        exact ⟨0, rfl⟩

/-- **Lemma 3(2) (Pendant-`C_4` Tagging Lemma):**
`G_{C_4}(H, R)` has a Type-A order iff `(H, R)` has a Tagged Type-A order. -/
theorem hasTypeAOrder_pendantC4_iff [Fintype V] (H : SimpleGraph V) (R : Set V) :
    HasTypeAOrder (pendantC4Graph H R) ↔ HasTaggedTypeAOrder H R := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨πH, hπH⟩ := exists_equiv_fin_of_injective (fun v : V => π (.inl v))
      (π.injective.comp Sum.inl_injective)
    have hsat_lt : ∀ r : R, π (.inr (r, 0)) < π (.inl r.1) ∧ π (.inr (r, 2)) < π (.inl r.1) := by
      intro r
      have hdm0 : dMinus (pendantC4Graph H R) π (.inr (r, 0)) =
          (if π (.inl r.1) < π (.inr (r, 0)) then 1 else 0) +
          (if π (.inr (r, 1)) < π (.inr (r, 0)) then 1 else 0) := by
        unfold dMinus
        exact card_filter_two (P := fun u => (pendantC4Graph H R).Adj u (.inr (r, 0)))
          (a := .inl r.1) (b := .inr (r, 1)) (by simp) (by
            rintro (u | ⟨r', j⟩)
            · simp [pendantC4Graph]
            · fin_cases j <;> simp [pendantC4Graph]) (fun u => π u < π (.inr (r, 0)))
      have hdm1 : dMinus (pendantC4Graph H R) π (.inr (r, 1)) =
          (if π (.inr (r, 0)) < π (.inr (r, 1)) then 1 else 0) +
          (if π (.inr (r, 2)) < π (.inr (r, 1)) then 1 else 0) := by
        unfold dMinus
        exact card_filter_two (P := fun u => (pendantC4Graph H R).Adj u (.inr (r, 1)))
          (a := .inr (r, 0)) (b := .inr (r, 2)) (by simp) (by
            rintro (u | ⟨r', j⟩)
            · simp [pendantC4Graph]
            · fin_cases j <;> simp [pendantC4Graph]) (fun u => π u < π (.inr (r, 1)))
      have hdm2 : dMinus (pendantC4Graph H R) π (.inr (r, 2)) =
          (if π (.inl r.1) < π (.inr (r, 2)) then 1 else 0) +
          (if π (.inr (r, 1)) < π (.inr (r, 2)) then 1 else 0) := by
        unfold dMinus
        exact card_filter_two (P := fun u => (pendantC4Graph H R).Adj u (.inr (r, 2)))
          (a := .inl r.1) (b := .inr (r, 1)) (by simp) (by
            rintro (u | ⟨r', j⟩)
            · simp [pendantC4Graph]
            · fin_cases j <;> simp [pendantC4Graph]) (fun u => π u < π (.inr (r, 2)))
      have hA0 := hπ (.inr (r, 0))
      have hA1 := hπ (.inr (r, 1))
      have hA2 := hπ (.inr (r, 2))
      rw [hdm0] at hA0; rw [hdm1] at hA1; rw [hdm2] at hA2
      have hne_x0 : (π (.inl r.1)).1 ≠ (π (.inr (r, 0))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne_x2 : (π (.inl r.1)).1 ≠ (π (.inr (r, 2))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne_01 : (π (.inr (r, 0))).1 ≠ (π (.inr (r, 1))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne_12 : (π (.inr (r, 1))).1 ≠ (π (.inr (r, 2))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      simp only [Fin.lt_def] at hA0 hA1 hA2 ⊢
      exact c4_sat_lt hne_x0 hne_x2 hne_01 hne_12
        (fun h => not_zero_or_odd_two (h ▸ hA0))
        (fun h => not_zero_or_odd_two (h ▸ hA1))
        (fun h => not_zero_or_odd_two (h ▸ hA2))
    have hdm_inl : ∀ v : V, dMinus (pendantC4Graph H R) π (.inl v) =
        dMinus H πH v + if v ∈ R then 2 else 0 := by
      intro v
      rw [dMinus_eq_card_filter_of_order hπH]
      unfold dMinus
      have hsplit : (Finset.univ.filter fun u : PendantC4V V R =>
          (pendantC4Graph H R).Adj u (.inl v) ∧ π u < π (.inl v)) =
          (Finset.univ.filter fun u : V => H.Adj u v ∧ π (.inl u) < π (.inl v)).map
            ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ.filter fun u : PendantC4V V R =>
            ∃ (r : R) (i : Fin 3), u = .inr (r, i) ∧ r.1 = v ∧ (i = 0 ∨ i = 2) ∧
              π (.inr (r, i)) < π (.inl v)) := by
        ext x
        rcases x with u | ⟨r, i⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
            reduceCtorEq, false_and, exists_false, or_false]
          rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
            exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq]
          simp [pendantC4Graph, and_assoc]
      rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
      · congr 1
        by_cases hv : v ∈ R
        · rw [if_pos hv]
          have hpair : (Finset.univ.filter fun u : PendantC4V V R =>
              ∃ (r : R) (i : Fin 3), u = .inr (r, i) ∧ r.1 = v ∧ (i = 0 ∨ i = 2) ∧
                π (.inr (r, i)) < π (.inl v)) =
              {Sum.inr (⟨v, hv⟩, (0 : Fin 3)), Sum.inr (⟨v, hv⟩, (2 : Fin 3))} := by
            ext x; rcases x with u | ⟨r, i⟩
            · simp
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
              constructor
              · rintro ⟨r', i', ⟨rfl, rfl⟩, hrv, hi, _⟩
                have hr : r = ⟨v, hv⟩ := Subtype.ext hrv
                subst hr
                rcases hi with rfl | rfl <;> simp
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨v, hv⟩, 0, ⟨rfl, rfl⟩, rfl, Or.inl rfl, (hsat_lt ⟨v, hv⟩).1⟩
                · exact ⟨⟨v, hv⟩, 2, ⟨rfl, rfl⟩, rfl, Or.inr rfl, (hsat_lt ⟨v, hv⟩).2⟩
          rw [hpair, Finset.card_pair (by simp)]
        · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ ⟨r, _, _, hrv, _, _⟩; exact hv (hrv ▸ r.2)
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, h, _, _, _⟩
        exact Sum.inl_ne_inr h
    refine ⟨πH, fun v hv => ?_, fun v hv => ?_⟩
    · have hAv := hπ (.inl v)
      rw [hdm_inl v, if_pos hv] at hAv
      rcases hAv with h0 | ⟨k, hk⟩
      · omega
      · exact ⟨k - 1, by omega⟩
    · have hAv := hπ (.inl v)
      rw [hdm_inl v, if_neg hv, add_zero] at hAv
      exact hAv
  · rintro ⟨πH, hR, hNR⟩
    let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
    let M : ℕ := 3 * Fintype.card R + 1
    -- Place b_v (i=1) first, then a_v (i=0), then c_v (i=2), then H.
    let satOrd : Fin 3 → ℕ := fun i => if i = 1 then 0 else if i = 0 then 1 else 2
    let f : PendantC4V V R → ℕ := fun x => match x with
      | .inr (r, i) => 3 * (eR r).1 + satOrd i
      | .inl v => M + (πH v).1
    have hsat_lt3 : ∀ i : Fin 3, satOrd i < 3 := by intro i; fin_cases i <;> decide
    have hsat_inj : Function.Injective satOrd := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [satOrd]
    have hf : Function.Injective f := by
      rintro (u | ⟨r₁, i₁⟩) (v | ⟨r₂, i₂⟩) h
      · dsimp only [f] at h
        exact congrArg Sum.inl (πH.injective (Fin.ext (by omega)))
      · dsimp only [f] at h
        have := (eR r₂).2; have := hsat_lt3 i₂; omega
      · dsimp only [f] at h
        have := (eR r₁).2; have := hsat_lt3 i₁; omega
      · dsimp only [f] at h
        have h1 := hsat_lt3 i₁; have h2 := hsat_lt3 i₂
        have hr : eR r₁ = eR r₂ := Fin.ext (by omega)
        have hi : satOrd i₁ = satOrd i₂ := by omega
        rw [eR.injective hr, hsat_inj hi]
    obtain ⟨π, hπ⟩ := exists_equiv_fin_of_injective f hf
    refine ⟨π, ?_⟩
    rintro (v | ⟨r, i⟩)
    · have hEq : dMinus (pendantC4Graph H R) π (.inl v) =
          dMinus H πH v + if v ∈ R then 2 else 0 := by
        rw [dMinus_eq_card_filter_of_order hπ]
        unfold dMinus
        have hsplit : (Finset.univ.filter fun u : PendantC4V V R =>
            (pendantC4Graph H R).Adj u (.inl v) ∧ f u < f (.inl v)) =
            (Finset.univ.filter fun u : V => H.Adj u v ∧ πH u < πH v).map
              ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter fun u : PendantC4V V R =>
              ∃ (r : R) (i : Fin 3), u = .inr (r, i) ∧ r.1 = v ∧ (i = 0 ∨ i = 2)) := by
          ext x
          rcases x with u | ⟨r, i⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
              reduceCtorEq, false_and, exists_false, or_false]
            simp only [pendantC4Graph]
            constructor <;> rintro ⟨h1, h2⟩ <;>
              exact ⟨h1, by dsimp only [f] at *; rw [Fin.lt_def] at *; omega⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl_ne_inr, and_false,
              exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq]
            simp only [pendantC4Graph]
            constructor
            · rintro ⟨⟨hrv, hi⟩, _⟩; exact ⟨r, i, ⟨rfl, rfl⟩, hrv, hi⟩
            · rintro ⟨r', i', ⟨rfl, rfl⟩, hrv, hi⟩
              refine ⟨⟨hrv, hi⟩, ?_⟩
              dsimp only [f]; have := (eR r).2; have := hsat_lt3 i; omega
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
        · congr 1
          by_cases hv : v ∈ R
          · rw [if_pos hv]
            have hpair : (Finset.univ.filter fun u : PendantC4V V R =>
                ∃ (r : R) (i : Fin 3), u = .inr (r, i) ∧ r.1 = v ∧ (i = 0 ∨ i = 2)) =
                {Sum.inr (⟨v, hv⟩, (0 : Fin 3)), Sum.inr (⟨v, hv⟩, (2 : Fin 3))} := by
              ext x; rcases x with u | ⟨r, i⟩
              · simp
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨r', i', ⟨rfl, rfl⟩, hrv, hi⟩
                  have hr : r = ⟨v, hv⟩ := Subtype.ext hrv
                  subst hr; rcases hi with rfl | rfl <;> simp
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact ⟨⟨v, hv⟩, 0, ⟨rfl, rfl⟩, rfl, Or.inl rfl⟩
                  · exact ⟨⟨v, hv⟩, 2, ⟨rfl, rfl⟩, rfl, Or.inr rfl⟩
            rw [hpair, Finset.card_pair (by simp)]
          · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ ⟨r, _, _, hrv, _⟩; exact hv (hrv ▸ r.2)
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, h, _, _⟩
          exact Sum.inl_ne_inr h
      rw [hEq]
      by_cases hv : v ∈ R
      · rw [if_pos hv]; right
        rcases hR v hv with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      · rw [if_neg hv, add_zero]
        exact hNR v hv
    · rw [dMinus_eq_card_filter_of_order hπ]
      fin_cases i
      · right
        change Odd (Finset.univ.filter fun u : PendantC4V V R =>
            (pendantC4Graph H R).Adj u (.inr (r, 0)) ∧ f u < f (.inr (r, 0))).card
        have hdm0 : (Finset.univ.filter fun u : PendantC4V V R =>
            (pendantC4Graph H R).Adj u (.inr (r, 0)) ∧ f u < f (.inr (r, 0))).card =
            (if f (.inl r.1) < f (.inr (r, 0)) then 1 else 0) +
            (if f (.inr (r, 1)) < f (.inr (r, 0)) then 1 else 0) :=
          card_filter_two (P := fun u => (pendantC4Graph H R).Adj u (.inr (r, 0)))
            (a := .inl r.1) (b := .inr (r, 1)) (by simp) (by
              rintro (u | ⟨r', j⟩)
              · simp [pendantC4Graph]
              · fin_cases j <;> simp [pendantC4Graph]) (fun u => f u < f (.inr (r, 0)))
        rw [hdm0]
        have h1 : ¬ f (.inl r.1) < f (.inr (r, 0)) := by
          dsimp only [f, satOrd]; simp; have := (eR r).2; omega
        have h2 : f (.inr (r, 1)) < f (.inr (r, 0)) := by dsimp only [f, satOrd]; simp
        rw [if_neg h1, if_pos h2]
        exact ⟨0, rfl⟩
      · left
        change (Finset.univ.filter fun u : PendantC4V V R =>
            (pendantC4Graph H R).Adj u (.inr (r, 1)) ∧ f u < f (.inr (r, 1))).card = 0
        have hdm1 : (Finset.univ.filter fun u : PendantC4V V R =>
            (pendantC4Graph H R).Adj u (.inr (r, 1)) ∧ f u < f (.inr (r, 1))).card =
            (if f (.inr (r, 0)) < f (.inr (r, 1)) then 1 else 0) +
            (if f (.inr (r, 2)) < f (.inr (r, 1)) then 1 else 0) :=
          card_filter_two (P := fun u => (pendantC4Graph H R).Adj u (.inr (r, 1)))
            (a := .inr (r, 0)) (b := .inr (r, 2)) (by simp) (by
              rintro (u | ⟨r', j⟩)
              · simp [pendantC4Graph]
              · fin_cases j <;> simp [pendantC4Graph]) (fun u => f u < f (.inr (r, 1)))
        rw [hdm1]
        have h1 : ¬ f (.inr (r, 0)) < f (.inr (r, 1)) := by dsimp only [f, satOrd]; simp
        have h2 : ¬ f (.inr (r, 2)) < f (.inr (r, 1)) := by dsimp only [f, satOrd]; simp
        rw [if_neg h1, if_neg h2]
      · right
        change Odd (Finset.univ.filter fun u : PendantC4V V R =>
            (pendantC4Graph H R).Adj u (.inr (r, 2)) ∧ f u < f (.inr (r, 2))).card
        have hdm2 : (Finset.univ.filter fun u : PendantC4V V R =>
            (pendantC4Graph H R).Adj u (.inr (r, 2)) ∧ f u < f (.inr (r, 2))).card =
            (if f (.inl r.1) < f (.inr (r, 2)) then 1 else 0) +
            (if f (.inr (r, 1)) < f (.inr (r, 2)) then 1 else 0) :=
          card_filter_two (P := fun u => (pendantC4Graph H R).Adj u (.inr (r, 2)))
            (a := .inl r.1) (b := .inr (r, 1)) (by simp) (by
              rintro (u | ⟨r', j⟩)
              · simp [pendantC4Graph]
              · fin_cases j <;> simp [pendantC4Graph]) (fun u => f u < f (.inr (r, 2)))
        rw [hdm2]
        have h1 : ¬ f (.inl r.1) < f (.inr (r, 2)) := by
          dsimp only [f, satOrd]; simp; have := (eR r).2; omega
        have h2 : f (.inr (r, 1)) < f (.inr (r, 2)) := by dsimp only [f, satOrd]; simp
        rw [if_neg h1, if_pos h2]
        exact ⟨0, rfl⟩

/-- **Lemma 3(3a) (Pendant-`K_4` Type-A Tagging Lemma):**
`G_{K_4}(H, R)` has a Type-A order iff `(H, R)` has a Tagged Type-A order. -/
theorem hasTypeAOrder_pendantK4_iff [Fintype V] (H : SimpleGraph V) (R : Set V) :
    HasTypeAOrder (pendantK4Graph H R) ↔ HasTaggedTypeAOrder H R := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨πH, hπH⟩ := exists_equiv_fin_of_injective (fun v : V => π (.inl v))
      (π.injective.comp Sum.inl_injective)
    have hsat_two : ∀ r : R,
        (Finset.univ.filter fun i : Fin 3 => π (.inr (r, i)) < π (.inl r.1)).card = 2 := by
      intro r
      have hdm0 : dMinus (pendantK4Graph H R) π (.inr (r, 0)) =
          (if π (.inl r.1) < π (.inr (r, 0)) then 1 else 0) +
          (if π (.inr (r, 1)) < π (.inr (r, 0)) then 1 else 0) +
          (if π (.inr (r, 2)) < π (.inr (r, 0)) then 1 else 0) := by
        unfold dMinus
        exact card_filter_three (P := fun u => (pendantK4Graph H R).Adj u (.inr (r, 0)))
          (a := .inl r.1) (b := .inr (r, 1)) (c := .inr (r, 2))
          (by simp) (by simp) (by simp) (by
            rintro (u | ⟨r', j⟩)
            · simp [pendantK4Graph]
            · fin_cases j <;> simp [pendantK4Graph]) (fun u => π u < π (.inr (r, 0)))
      have hdm1 : dMinus (pendantK4Graph H R) π (.inr (r, 1)) =
          (if π (.inl r.1) < π (.inr (r, 1)) then 1 else 0) +
          (if π (.inr (r, 0)) < π (.inr (r, 1)) then 1 else 0) +
          (if π (.inr (r, 2)) < π (.inr (r, 1)) then 1 else 0) := by
        unfold dMinus
        exact card_filter_three (P := fun u => (pendantK4Graph H R).Adj u (.inr (r, 1)))
          (a := .inl r.1) (b := .inr (r, 0)) (c := .inr (r, 2))
          (by simp) (by simp) (by simp) (by
            rintro (u | ⟨r', j⟩)
            · simp [pendantK4Graph]
            · fin_cases j <;> simp [pendantK4Graph]) (fun u => π u < π (.inr (r, 1)))
      have hdm2 : dMinus (pendantK4Graph H R) π (.inr (r, 2)) =
          (if π (.inl r.1) < π (.inr (r, 2)) then 1 else 0) +
          (if π (.inr (r, 0)) < π (.inr (r, 2)) then 1 else 0) +
          (if π (.inr (r, 1)) < π (.inr (r, 2)) then 1 else 0) := by
        unfold dMinus
        exact card_filter_three (P := fun u => (pendantK4Graph H R).Adj u (.inr (r, 2)))
          (a := .inl r.1) (b := .inr (r, 0)) (c := .inr (r, 1))
          (by simp) (by simp) (by simp) (by
            rintro (u | ⟨r', j⟩)
            · simp [pendantK4Graph]
            · fin_cases j <;> simp [pendantK4Graph]) (fun u => π u < π (.inr (r, 2)))
      have hA0 := hπ (.inr (r, 0)); rw [hdm0] at hA0
      have hA1 := hπ (.inr (r, 1)); rw [hdm1] at hA1
      have hA2 := hπ (.inr (r, 2)); rw [hdm2] at hA2
      have hne_x0 : (π (.inl r.1)).1 ≠ (π (.inr (r, 0))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne_x1 : (π (.inl r.1)).1 ≠ (π (.inr (r, 1))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne_x2 : (π (.inl r.1)).1 ≠ (π (.inr (r, 2))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne_01 : (π (.inr (r, 0))).1 ≠ (π (.inr (r, 1))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne_02 : (π (.inr (r, 0))).1 ≠ (π (.inr (r, 2))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hne_12 : (π (.inr (r, 1))).1 ≠ (π (.inr (r, 2))).1 :=
        fun h => by have := π.injective (Fin.ext h); simp at this
      have hcnt : (Finset.univ.filter fun i : Fin 3 => π (.inr (r, i)) < π (.inl r.1)).card =
          (if π (.inr (r, 0)) < π (.inl r.1) then 1 else 0) +
          (if π (.inr (r, 1)) < π (.inl r.1) then 1 else 0) +
          (if π (.inr (r, 2)) < π (.inl r.1) then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_three]
      rw [hcnt]
      simp only [Fin.lt_def] at hA0 hA1 hA2 ⊢
      exact k4_third_is_root hne_x0 hne_x1 hne_x2 hne_01 hne_02 hne_12
        (fun h => not_zero_or_odd_two (h ▸ hA0))
        (fun h => not_zero_or_odd_two (h ▸ hA1))
        (fun h => not_zero_or_odd_two (h ▸ hA2))
    have hdm_inl : ∀ v : V, dMinus (pendantK4Graph H R) π (.inl v) =
        dMinus H πH v + if v ∈ R then 2 else 0 := by
      intro v
      rw [dMinus_eq_card_filter_of_order hπH]
      unfold dMinus
      have hsplit : (Finset.univ.filter fun u : PendantK4V V R =>
          (pendantK4Graph H R).Adj u (.inl v) ∧ π u < π (.inl v)) =
          (Finset.univ.filter fun u : V => H.Adj u v ∧ π (.inl u) < π (.inl v)).map
            ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ.filter fun u : PendantK4V V R =>
            ∃ (r : R) (i : Fin 3), u = .inr (r, i) ∧ r.1 = v ∧ π (.inr (r, i)) < π (.inl v)) := by
        ext x; rcases x with u | ⟨r, i⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
            reduceCtorEq, false_and, exists_false, or_false]
          rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
            exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq]
          simp [pendantK4Graph]
      rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
      · congr 1
        by_cases hv : v ∈ R
        · rw [if_pos hv, ← hsat_two ⟨v, hv⟩]
          refine Finset.card_bij (fun x hx => by
            match x with
            | .inl _ => exact 0
            | .inr (_, i) => exact i) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases hx with ⟨r, i, rfl, hrv, hlt⟩
            have hr : r = ⟨v, hv⟩ := Subtype.ext hrv
            subst hr
            simpa using hlt
          · intro x₁ hx₁ x₂ hx₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
            rcases hx₁ with ⟨r₁, i₁, rfl, hr₁, _⟩
            rcases hx₂ with ⟨r₂, i₂, rfl, hr₂, _⟩
            have hreq : r₁ = r₂ := Subtype.ext (hr₁.trans hr₂.symm)
            subst hreq
            exact congrArg (fun j => Sum.inr (r₁, j)) h
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨Sum.inr (⟨v, hv⟩, i),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨v, hv⟩, i, rfl, rfl, hi⟩⟩, rfl⟩
        · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ ⟨r, _, _, hrv, _⟩; exact hv (hrv ▸ r.2)
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, h, _, _⟩
        exact Sum.inl_ne_inr h
    refine ⟨πH, fun v hv => ?_, fun v hv => ?_⟩
    · have hAv := hπ (.inl v)
      rw [hdm_inl v, if_pos hv] at hAv
      rcases hAv with h0 | ⟨k, hk⟩
      · omega
      · exact ⟨k - 1, by omega⟩
    · have hAv := hπ (.inl v)
      rw [hdm_inl v, if_neg hv, add_zero] at hAv
      exact hAv
  · rintro ⟨πH, hR, hNR⟩
    let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
    let M1 : ℕ := 2 * Fintype.card R + 1
    let M2 : ℕ := M1 + Fintype.card V + 1
    -- Place (a_v, b_v) = (i=0, i=1) first, then H, then c_v (i=2) last.
    let f : PendantK4V V R → ℕ := fun x => match x with
      | .inr (r, i) => if i = 2 then M2 + (eR r).1 else 2 * (eR r).1 + i.1
      | .inl v => M1 + (πH v).1
    have hf : Function.Injective f := by
      rintro (u | ⟨r₁, i₁⟩) (v | ⟨r₂, i₂⟩) h
      · dsimp only [f] at h
        exact congrArg Sum.inl (πH.injective (Fin.ext (by omega)))
      · dsimp only [f] at h
        have := (eR r₂).2; have := (πH u).2
        fin_cases i₂ <;> simp at h <;> omega
      · dsimp only [f] at h
        have := (eR r₁).2; have := (πH v).2
        fin_cases i₁ <;> simp at h <;> omega
      · dsimp only [f] at h
        have := (eR r₁).2; have := (eR r₂).2
        fin_cases i₁ <;> fin_cases i₂ <;> simp at h
        all_goals
          try omega
          try (have hr : eR r₁ = eR r₂ := Fin.ext (by omega); rw [eR.injective hr])
    obtain ⟨π, hπ⟩ := exists_equiv_fin_of_injective f hf
    refine ⟨π, ?_⟩
    rintro (v | ⟨r, i⟩)
    · have hEq : dMinus (pendantK4Graph H R) π (.inl v) =
          dMinus H πH v + if v ∈ R then 2 else 0 := by
        rw [dMinus_eq_card_filter_of_order hπ]
        unfold dMinus
        have hsplit : (Finset.univ.filter fun u : PendantK4V V R =>
            (pendantK4Graph H R).Adj u (.inl v) ∧ f u < f (.inl v)) =
            (Finset.univ.filter fun u : V => H.Adj u v ∧ πH u < πH v).map
              ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ.filter fun u : PendantK4V V R =>
              ∃ (r : R) (i : Fin 3), u = .inr (r, i) ∧ r.1 = v ∧ i ≠ 2) := by
          ext x; rcases x with u | ⟨r, i⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right,
              reduceCtorEq, false_and, exists_false, or_false]
            simp only [pendantK4Graph]
            constructor <;> rintro ⟨h1, h2⟩ <;>
              exact ⟨h1, by dsimp only [f] at *; rw [Fin.lt_def] at *; omega⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl_ne_inr, and_false,
              exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq]
            simp only [pendantK4Graph]
            constructor
            · rintro ⟨hrv, hlt⟩
              refine ⟨r, i, ⟨rfl, rfl⟩, hrv, fun hi => ?_⟩
              subst hi; dsimp only [f] at hlt; simp at hlt
              have := (πH v).2; omega
            · rintro ⟨r', i', ⟨rfl, rfl⟩, hrv, hi⟩
              refine ⟨hrv, ?_⟩
              dsimp only [f]; rw [if_neg hi]
              have := (eR r).2
              fin_cases i <;> simp_all <;> omega
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map]
        · congr 1
          by_cases hv : v ∈ R
          · rw [if_pos hv]
            have hpair : (Finset.univ.filter fun u : PendantK4V V R =>
                ∃ (r : R) (i : Fin 3), u = .inr (r, i) ∧ r.1 = v ∧ i ≠ 2) =
                {Sum.inr (⟨v, hv⟩, (0 : Fin 3)), Sum.inr (⟨v, hv⟩, (1 : Fin 3))} := by
              ext x; rcases x with u | ⟨r, i⟩
              · simp
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨r', i', ⟨rfl, rfl⟩, hrv, hi⟩
                  have hr : r = ⟨v, hv⟩ := Subtype.ext hrv
                  subst hr; fin_cases i <;> simp_all
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact ⟨⟨v, hv⟩, 0, ⟨rfl, rfl⟩, rfl, by decide⟩
                  · exact ⟨⟨v, hv⟩, 1, ⟨rfl, rfl⟩, rfl, by decide⟩
            rw [hpair, Finset.card_pair (by simp)]
          · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ ⟨r, _, _, hrv, _⟩; exact hv (hrv ▸ r.2)
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, h, _, _⟩
          exact Sum.inl_ne_inr h
      rw [hEq]
      by_cases hv : v ∈ R
      · rw [if_pos hv]; right
        rcases hR v hv with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      · rw [if_neg hv, add_zero]
        exact hNR v hv
    · rw [dMinus_eq_card_filter_of_order hπ]
      fin_cases i
      · left
        change (Finset.univ.filter fun u : PendantK4V V R =>
            (pendantK4Graph H R).Adj u (.inr (r, 0)) ∧ f u < f (.inr (r, 0))).card = 0
        have hdm : (Finset.univ.filter fun u : PendantK4V V R =>
            (pendantK4Graph H R).Adj u (.inr (r, 0)) ∧ f u < f (.inr (r, 0))).card =
            (if f (.inl r.1) < f (.inr (r, 0)) then 1 else 0) +
            (if f (.inr (r, 1)) < f (.inr (r, 0)) then 1 else 0) +
            (if f (.inr (r, 2)) < f (.inr (r, 0)) then 1 else 0) :=
          card_filter_three (P := fun u => (pendantK4Graph H R).Adj u (.inr (r, 0)))
            (a := .inl r.1) (b := .inr (r, 1)) (c := .inr (r, 2))
            (by simp) (by simp) (by simp) (by
              rintro (u | ⟨r', j⟩)
              · simp [pendantK4Graph]
              · fin_cases j <;> simp [pendantK4Graph]) (fun u => f u < f (.inr (r, 0)))
        rw [hdm]
        have h1 : ¬ f (.inl r.1) < f (.inr (r, 0)) := by
          dsimp only [f]; simp; have := (eR r).2; omega
        have h2 : ¬ f (.inr (r, 1)) < f (.inr (r, 0)) := by dsimp only [f]; simp
        have h3 : ¬ f (.inr (r, 2)) < f (.inr (r, 0)) := by
          dsimp only [f]; simp; have := (eR r).2; omega
        rw [if_neg h1, if_neg h2, if_neg h3]
      · right
        change Odd (Finset.univ.filter fun u : PendantK4V V R =>
            (pendantK4Graph H R).Adj u (.inr (r, 1)) ∧ f u < f (.inr (r, 1))).card
        have hdm : (Finset.univ.filter fun u : PendantK4V V R =>
            (pendantK4Graph H R).Adj u (.inr (r, 1)) ∧ f u < f (.inr (r, 1))).card =
            (if f (.inl r.1) < f (.inr (r, 1)) then 1 else 0) +
            (if f (.inr (r, 0)) < f (.inr (r, 1)) then 1 else 0) +
            (if f (.inr (r, 2)) < f (.inr (r, 1)) then 1 else 0) :=
          card_filter_three (P := fun u => (pendantK4Graph H R).Adj u (.inr (r, 1)))
            (a := .inl r.1) (b := .inr (r, 0)) (c := .inr (r, 2))
            (by simp) (by simp) (by simp) (by
              rintro (u | ⟨r', j⟩)
              · simp [pendantK4Graph]
              · fin_cases j <;> simp [pendantK4Graph]) (fun u => f u < f (.inr (r, 1)))
        rw [hdm]
        have h1 : ¬ f (.inl r.1) < f (.inr (r, 1)) := by
          dsimp only [f]; simp; have := (eR r).2; omega
        have h2 : f (.inr (r, 0)) < f (.inr (r, 1)) := by dsimp only [f]; simp
        have h3 : ¬ f (.inr (r, 2)) < f (.inr (r, 1)) := by
          dsimp only [f]; simp; have := (eR r).2; omega
        rw [if_neg h1, if_pos h2, if_neg h3]
        exact ⟨0, rfl⟩
      · right
        change Odd (Finset.univ.filter fun u : PendantK4V V R =>
            (pendantK4Graph H R).Adj u (.inr (r, 2)) ∧ f u < f (.inr (r, 2))).card
        have hdm : (Finset.univ.filter fun u : PendantK4V V R =>
            (pendantK4Graph H R).Adj u (.inr (r, 2)) ∧ f u < f (.inr (r, 2))).card =
            (if f (.inl r.1) < f (.inr (r, 2)) then 1 else 0) +
            (if f (.inr (r, 0)) < f (.inr (r, 2)) then 1 else 0) +
            (if f (.inr (r, 1)) < f (.inr (r, 2)) then 1 else 0) :=
          card_filter_three (P := fun u => (pendantK4Graph H R).Adj u (.inr (r, 2)))
            (a := .inl r.1) (b := .inr (r, 0)) (c := .inr (r, 1))
            (by simp) (by simp) (by simp) (by
              rintro (u | ⟨r', j⟩)
              · simp [pendantK4Graph]
              · fin_cases j <;> simp [pendantK4Graph]) (fun u => f u < f (.inr (r, 2)))
        rw [hdm]
        have h1 : f (.inl r.1) < f (.inr (r, 2)) := by
          dsimp only [f]; simp; have := (πH r.1).2; omega
        have h2 : f (.inr (r, 0)) < f (.inr (r, 2)) := by
          dsimp only [f]; simp; have := (eR r).2; omega
        have h3 : f (.inr (r, 1)) < f (.inr (r, 2)) := by
          dsimp only [f]; simp; have := (eR r).2; omega
        rw [if_pos h1, if_pos h2, if_pos h3]
        exact ⟨1, rfl⟩

/-- **Lemma 3(3b) (Pendant-`K_4` Type-B Locking Lemma):**
When every untagged vertex `u ∉ R` has odd degree in `H`, every Type-B order of `G_{K_4}(H, R)`
is automatically a Type-A order. -/
theorem isTypeBOrder_pendantK4_imp_isTypeAOrder [Fintype V] (H : SimpleGraph V) (R : Set V)
    (hOdd : ∀ u, u ∉ R → Odd (H.degree u))
    {π : PendantK4V V R ≃ Fin (Fintype.card (PendantK4V V R))}
    (hB : IsTypeBOrder (pendantK4Graph H R) π) :
    IsTypeAOrder (pendantK4Graph H R) π := by
  intro x
  rcases hB x with hA | ⟨hev, hdp⟩
  · exact hA
  · exfalso
    have hdeg_ev : Even ((pendantK4Graph H R).degree x) := by
      have hsum := dMinus_add_dPlus_eq_degree (pendantK4Graph H R) π x
      rw [hdp, add_zero] at hsum
      rw [← hsum]
      exact hev
    rcases x with v | ⟨r, i⟩
    · by_cases hv : v ∈ R
      · -- All three satellites of `r = ⟨v, hv⟩` must precede `inl v` since `dPlus (inl v) = 0`.
        let r : R := ⟨v, hv⟩
        have hlt_sat : ∀ i : Fin 3, π (.inr (r, i)) < π (.inl v) := by
          intro i
          rcases lt_or_gt_of_ne (π.injective.ne (fun h => Sum.inr_ne_inl h)) with hlt | hgt
          · exact hlt
          · have hpos : 0 < dPlus (pendantK4Graph H R) π (.inl v) := by
              unfold dPlus
              exact Finset.card_pos.mpr ⟨.inr (r, i), Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, rfl, hgt⟩⟩
            omega
        -- Pick the satellite `i*` among `{0, 1, 2}` with largest position in `π`.
        have ⟨istar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
          (fun i => (π (.inr (r, i))).1) ⟨0, Finset.mem_univ _⟩
        have hdm_istar : dMinus (pendantK4Graph H R) π (.inr (r, istar)) = 2 := by
          have h3 : dMinus (pendantK4Graph H R) π (.inr (r, istar)) =
              (Finset.univ.filter fun j : Fin 3 => j ≠ istar).card := by
            unfold dMinus
            refine Finset.card_bij (fun x _ => match x with
              | .inl _ => istar
              | .inr (_, j) => j) ?_ ?_ ?_
            · rintro (u | ⟨r', j⟩) hx
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                simp only [pendantK4Graph] at hx
                exfalso
                have hlti := hlt_sat istar
                have huv : u = v := hx.1
                subst huv
                exact lt_asymm hx.2 hlti
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                simp only [pendantK4Graph] at hx
                exact hx.1.2
            · rintro (u₁ | ⟨r₁, j₁⟩) hx₁ (u₂ | ⟨r₂, j₂⟩) hx₂ h
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
                simp only [pendantK4Graph] at hx₁
                exfalso; have hlti := hlt_sat istar; have huv : u₁ = v := hx₁.1; subst huv; exact lt_asymm hx₁.2 hlti
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
                simp only [pendantK4Graph] at hx₁
                exfalso; have hlti := hlt_sat istar; have huv : u₁ = v := hx₁.1; subst huv; exact lt_asymm hx₁.2 hlti
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₂
                simp only [pendantK4Graph] at hx₂
                exfalso; have hlti := hlt_sat istar; have huv : u₂ = v := hx₂.1; subst huv; exact lt_asymm hx₂.2 hlti
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
                simp only [pendantK4Graph] at hx₁ hx₂
                dsimp only at h
                rw [hx₁.1.1, hx₂.1.1, h]
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨.inr (r, j), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨rfl, hj⟩, ?_⟩
              have hle := hmax j (Finset.mem_univ _)
              have hne : (π (.inr (r, j))).1 ≠ (π (.inr (r, istar))).1 :=
                fun h => hj (by
                  have := π.injective (Fin.ext h)
                  simp at this
                  exact this)
              exact Fin.lt_def.mpr (by omega)
          rw [h3]
          fin_cases istar <;> decide
        have hdp_istar : 0 < dPlus (pendantK4Graph H R) π (.inr (r, istar)) := by
          unfold dPlus
          exact Finset.card_pos.mpr ⟨.inl v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, rfl, hlt_sat istar⟩⟩
        rcases hB (.inr (r, istar)) with (h0 | ⟨k, hk⟩) | ⟨_, hdp0⟩ <;> omega
      · rw [degree_pendantK4_inl, if_neg hv, add_zero] at hdeg_ev
        exact (Nat.not_odd_iff_even.mpr hdeg_ev) (hOdd v hv)
    · rw [degree_pendantK4_inr] at hdeg_ev
      rcases hdeg_ev with ⟨k, hk⟩
      omega

/-- **Lemma 3(3) Combined:** Under the odd-degree condition on untagged vertices, Type-B
orderability, Type-A orderability, and Tagged Type-A orderability all coincide for `G_{K_4}(H, R)`. -/
theorem hasTypeBOrder_pendantK4_iff [Fintype V] (H : SimpleGraph V) (R : Set V)
    (hOdd : ∀ u, u ∉ R → Odd (H.degree u)) :
    HasTypeBOrder (pendantK4Graph H R) ↔ HasTaggedTypeAOrder H R := by
  constructor
  · rintro ⟨π, hB⟩
    exact (hasTypeAOrder_pendantK4_iff H R).mp ⟨π, isTypeBOrder_pendantK4_imp_isTypeAOrder H R hOdd hB⟩
  · intro hT
    exact ((hasTypeAOrder_pendantK4_iff H R).mpr hT).hasTypeBOrder

end GadgetTagging

/-! ## Section 3: CNF Formulas and Tovey's (2,1)-SAT Reduction -/

section CNFFormulas

/-- A Boolean literal over variable indices in `ℕ`. -/
structure Literal where
  var : ℕ
  pos : Bool
deriving DecidableEq, Repr

/-- Complementary polarity check between two literals. -/
def Literal.complementary (l₁ l₂ : Literal) : Prop :=
  l₁.var = l₂.var ∧ l₁.pos ≠ l₂.pos

/-- Evaluation of a literal under a truth assignment `α : ℕ → Bool`. -/
def Literal.eval (α : ℕ → Bool) (l : Literal) : Bool :=
  if l.pos then α l.var else !(α l.var)

lemma Literal.eval_complementary_ne (α : ℕ → Bool) {l₁ l₂ : Literal}
    (h : Literal.complementary l₁ l₂) : l₁.eval α ≠ l₂.eval α := by
  rcases l₁ with ⟨v₁, p₁⟩
  rcases l₂ with ⟨v₂, p₂⟩
  rcases h with ⟨rfl, hne⟩
  cases p₁ <;> cases p₂ <;> simp_all [Literal.eval]

/-- A CNF formula with nonempty clauses. -/
structure CNF where
  clauses : List (List Literal)
  nonempty_clauses : ∀ c ∈ clauses, c ≠ []

/-- A clause is satisfied by `α` if at least one literal evaluates to `true`. -/
def EvalClause (α : ℕ → Bool) (c : List Literal) : Prop :=
  ∃ l ∈ c, l.eval α = true

/-- `α` satisfies `Φ` if it satisfies every clause of `Φ`. -/
def Satisfies (α : ℕ → Bool) (Φ : CNF) : Prop :=
  ∀ c ∈ Φ.clauses, EvalClause α c

/-- `Φ` is satisfiable if some truth assignment satisfies all its clauses. -/
def Satisfiable (Φ : CNF) : Prop :=
  ∃ α : ℕ → Bool, Satisfies α Φ

/-- Total number of literal occurrences across all clauses of `Φ`. -/
def totalLiterals (Φ : CNF) : ℕ :=
  (Φ.clauses.map List.length).sum

/-- Number of occurrences of literal `l` across all clauses of `Φ`. -/
def occCount (Φ : CNF) (l : Literal) : ℕ :=
  (Φ.clauses.map fun c => c.count l).sum

/-- A `3-CNF` formula has every clause of length `3`. -/
def Is3CNF (Φ : CNF) : Prop :=
  ∀ c ∈ Φ.clauses, c.length = 3

/-- A `(2,1)-CNF` formula has every clause of length `2` or `3`, and every variable occurring at
most `3` times in total with at most `2` occurrences of either sign. -/
def Is21CNF (Φ : CNF) : Prop :=
  (∀ c ∈ Φ.clauses, 2 ≤ c.length ∧ c.length ≤ 3) ∧
  (∀ x : ℕ, occCount Φ ⟨x, true⟩ + occCount Φ ⟨x, false⟩ ≤ 3 ∧
            occCount Φ ⟨x, true⟩ ≤ 2 ∧ occCount Φ ⟨x, false⟩ ≤ 2)

/-- An occurrence of a literal in `Φ`: clause index `j` and position `k` inside clause `j`. -/
abbrev Occ (Φ : CNF) := Σ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length

/-- The literal at occurrence `o`. -/
def Occ.lit {Φ : CNF} (o : Occ Φ) : Literal :=
  (Φ.clauses[o.1])[o.2]

/-- Canonical strict lexicographic order on `Occ Φ`. -/
def Occ.lt {Φ : CNF} (o₁ o₂ : Occ Φ) : Prop :=
  o₁.1.1 < o₂.1.1 ∨ (o₁.1.1 = o₂.1.1 ∧ o₁.2.1 < o₂.2.1)

lemma Occ.lt_irrefl {Φ : CNF} (o : Occ Φ) : ¬ Occ.lt o o := by
  unfold Occ.lt; omega

lemma Occ.lt_asymm {Φ : CNF} {o₁ o₂ : Occ Φ} (h : Occ.lt o₁ o₂) : ¬ Occ.lt o₂ o₁ := by
  unfold Occ.lt at *; omega

lemma Occ.lt_or_gt_of_ne {Φ : CNF} {o₁ o₂ : Occ Φ} (hne : o₁ ≠ o₂) :
    Occ.lt o₁ o₂ ∨ Occ.lt o₂ o₁ := by
  rcases o₁ with ⟨j₁, k₁⟩
  rcases o₂ with ⟨j₂, k₂⟩
  by_cases hj : j₁.1 = j₂.1
  · have hjeq : j₁ = j₂ := Fin.ext hj
    subst hjeq
    have hkne : k₁.1 ≠ k₂.1 := fun hk => hne (by congr 1; exact Fin.ext hk)
    dsimp only [Occ.lt]
    omega
  · dsimp only [Occ.lt]; omega

private lemma sum_fin_length_eq_sum_map_length (cs : List (List Literal)) :
    ∑ j : Fin cs.length, (cs[j]).length = (cs.map List.length).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

lemma card_occ_eq_totalLiterals (Φ : CNF) : Fintype.card (Occ Φ) = totalLiterals Φ := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_fin_length_eq_sum_map_length Φ.clauses

private lemma card_sigma_filter_eq_sum_count (cs : List (List Literal)) (l : Literal) :
    (Finset.univ.filter fun o : (Σ j : Fin cs.length, Fin (cs[j]).length) =>
      (cs[o.1])[o.2] = l).card = (cs.map fun c => c.count l).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    let f_head : Fin c.length → (Σ j : Fin (c :: cs).length, Fin ((c :: cs)[j]).length) :=
      fun k => ⟨⟨0, by simp⟩, k⟩
    let f_tail : (Σ j : Fin cs.length, Fin (cs[j]).length) →
        (Σ j : Fin (c :: cs).length, Fin ((c :: cs)[j]).length) :=
      fun o => ⟨o.1.succ, o.2⟩
    have hf_head_inj : Function.Injective f_head := fun k₁ k₂ h =>
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hf_tail_inj : Function.Injective f_tail := by
      rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
      simp only [f_tail, Sigma.mk.inj_iff] at h
      rcases h with ⟨hj, hk⟩
      have hj' : j₁ = j₂ := Fin.succ_injective _ hj
      subst hj'
      exact Sigma.ext rfl hk
    have hsplit : (Finset.univ.filter fun o : (Σ j : Fin (c :: cs).length, Fin ((c :: cs)[j]).length) =>
        ((c :: cs)[o.1])[o.2] = l) =
        (Finset.univ.filter fun k : Fin c.length => c[k] = l).map ⟨f_head, hf_head_inj⟩ ∪
        (Finset.univ.filter fun o : (Σ j : Fin cs.length, Fin (cs[j]).length) =>
          (cs[o.1])[o.2] = l).map ⟨f_tail, hf_tail_inj⟩ := by
      ext ⟨j, k⟩
      rcases j with ⟨_ | j', hj'⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro h; left; exact ⟨k, h, rfl⟩
        · rintro (⟨k', hk', h⟩ | ⟨o', _, h⟩)
          · have hk : k' = k := eq_of_heq (Sigma.mk.inj_iff.mp h).2
            subst hk; exact hk'
          · exfalso
            have := congrArg Fin.val (Sigma.mk.inj_iff.mp h).1
            simp at this
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro h; right
          exact ⟨⟨⟨j', Nat.lt_of_succ_lt_succ hj'⟩, k⟩, h, rfl⟩
        · rintro (⟨k', _, h⟩ | ⟨⟨j'', k''⟩, ho', h⟩)
          · exfalso
            have := congrArg Fin.val (Sigma.mk.inj_iff.mp h).1
            simp at this
          · simp only [f_tail, Sigma.mk.inj_iff] at h
            rcases h with ⟨hj, hk⟩
            have hj'' : j'' = ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ := Fin.ext (by
              have := congrArg Fin.val hj; simp at this; exact this)
            subst hj''
            have hk'' : k'' = k := eq_of_heq hk
            subst hk''
            exact ho'
    have hdisj : Disjoint
        ((Finset.univ.filter fun k : Fin c.length => c[k] = l).map ⟨f_head, hf_head_inj⟩)
        ((Finset.univ.filter fun o : (Σ j : Fin cs.length, Fin (cs[j]).length) =>
          (cs[o.1])[o.2] = l).map ⟨f_tail, hf_tail_inj⟩) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨k, _, rfl⟩
      rcases hx2 with ⟨o, _, h⟩
      have := congrArg Fin.val (Sigma.mk.inj_iff.mp h).1
      simp at this
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    congr 1
    clear ih hsplit hdisj hf_head_inj hf_tail_inj f_head f_tail
    induction c with
    | nil => simp
    | cons a as iha =>
      rw [List.count_cons]
      have hsplit2 : (Finset.univ.filter fun k : Fin (a :: as).length => (a :: as)[k] = l) =
          (if a = l then {0} else ∅) ∪
          (Finset.univ.filter fun k : Fin as.length => as[k] = l).map
            ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext k
        refine Fin.cases ?_ ?_ k
        · by_cases h : a = l <;> simp [h]
        · intro k'; by_cases h : a = l <;> simp [h]
      rw [hsplit2, Finset.card_union_of_disjoint, Finset.card_map, iha]
      · by_cases h : a = l <;> simp [h, Nat.add_comm]
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hk2
        rcases hk2 with ⟨k', _, rfl⟩
        by_cases h : a = l <;> simp [h] at hk1

lemma card_occ_filter_lit_eq_occCount (Φ : CNF) (l : Literal) :
    (Finset.univ.filter fun o : Occ Φ => o.lit = l).card = occCount Φ l :=
  card_sigma_filter_eq_sum_count Φ.clauses l

/-! ### Tovey's Cycle-of-Implications Reduction (`3-CNF` → `(2,1)-CNF`) -/

/-- Canonical cyclic successor within fibers of `f : Fin n → ℕ`. -/
private noncomputable def fiberCycNext {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : Fin n :=
  if h : (Finset.univ.filter fun j : Fin n => f j = f i ∧ i < j).Nonempty then
    (Finset.univ.filter fun j : Fin n => f j = f i ∧ i < j).min' h
  else
    (Finset.univ.filter fun j : Fin n => f j = f i).min'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma fiberCycNext_eq {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    f (fiberCycNext f i) = f i := by
  unfold fiberCycNext
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
  · exact (Finset.mem_filter.mp
      (Finset.min'_mem (Finset.univ.filter fun j : Fin n => f j = f i) _)).2

private lemma fiberCycNext_injective {n : ℕ} (f : Fin n → ℕ) :
    Function.Injective (fiberCycNext f) := by
  have hlt_case : ∀ i₁ i₂ : Fin n, i₁ < i₂ → fiberCycNext f i₁ = fiberCycNext f i₂ → False := by
    intro i₁ i₂ hlt heq
    have hf : f i₁ = f i₂ := by
      rw [← fiberCycNext_eq f i₁, heq, fiberCycNext_eq f i₂]
    have hne1 : (Finset.univ.filter fun j : Fin n => f j = f i₁ ∧ i₁ < j).Nonempty :=
      ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.symm, hlt⟩⟩
    have hk1 : fiberCycNext f i₁ =
        (Finset.univ.filter fun j : Fin n => f j = f i₁ ∧ i₁ < j).min' hne1 := by
      unfold fiberCycNext; rw [dif_pos hne1]
    have hk_gt : i₁ < fiberCycNext f i₁ := by
      rw [hk1]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne1)).2.2
    have hk_le : fiberCycNext f i₁ ≤ i₂ := by
      rw [hk1]
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.symm, hlt⟩)
    by_cases hne2 : (Finset.univ.filter fun j : Fin n => f j = f i₂ ∧ i₂ < j).Nonempty
    · have hk2 : fiberCycNext f i₂ =
          (Finset.univ.filter fun j : Fin n => f j = f i₂ ∧ i₂ < j).min' hne2 := by
        unfold fiberCycNext; rw [dif_pos hne2]
      have hgt2 : i₂ < fiberCycNext f i₁ := by
        rw [heq, hk2]
        exact (Finset.mem_filter.mp (Finset.min'_mem _ hne2)).2.2
      exact not_lt_of_ge hk_le hgt2
    · have hk2 : fiberCycNext f i₂ =
          (Finset.univ.filter fun j : Fin n => f j = f i₂).min'
            ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ := by
        unfold fiberCycNext; rw [dif_neg hne2]
      have hle1 : fiberCycNext f i₁ ≤ i₁ := by
        rw [heq, hk2]
        exact Finset.min'_le (Finset.univ.filter fun j : Fin n => f j = f i₂) i₁
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hf⟩)
      exact not_lt_of_ge hle1 hk_gt
  intro i₁ i₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case i₁ i₂ hlt heq
  · exact hlt_case i₂ i₁ hgt heq.symm

private lemma fiberCycNext_reach {n : ℕ} (f : Fin n → ℕ)
    (P : Fin n → Prop) (hstep : ∀ i, P i → P (fiberCycNext f i)) :
    ∀ i j : Fin n, f i = f j → P i → P j := by
  have hup : ∀ d i j : Fin n, j.1 - i.1 ≤ d.1 → i ≤ j → f i = f j → P i → P j := by
    intro d
    induction hdv : d.1 using Nat.strong_induction_on generalizing d with
    | h m ih =>
      intro i j hdiff hij hfij hPi
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact hPi
      · have hne : (Finset.univ.filter fun k : Fin n => f k = f i ∧ i < k).Nonempty :=
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfij.symm, hlt⟩⟩
        have hnxt_eq : fiberCycNext f i =
            (Finset.univ.filter fun k : Fin n => f k = f i ∧ i < k).min' hne := by
          unfold fiberCycNext; rw [dif_pos hne]
        have hi_lt : i < fiberCycNext f i := by
          rw [hnxt_eq]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2
        have hnxt_le : fiberCycNext f i ≤ j := by
          rw [hnxt_eq]
          exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfij.symm, hlt⟩)
        have hdiff' : j.1 - (fiberCycNext f i).1 < m := by
          have : i.1 < (fiberCycNext f i).1 := hi_lt
          have : i.1 < j.1 := hlt
          omega
        exact ih (j.1 - (fiberCycNext f i).1) hdiff' ⟨j.1 - (fiberCycNext f i).1, by omega⟩ rfl
          (fiberCycNext f i) j (le_refl _) hnxt_le ((fiberCycNext_eq f i).trans hfij) (hstep i hPi)
  intro i j hfij hPi
  rcases le_total i j with hij | hji
  · exact hup j i j (by omega) hij hfij hPi
  · let S := Finset.univ.filter fun k : Fin n => f k = f i
    have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let smax := S.max' hS
    let smin := S.min' hS
    have hmax_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
    have hi_le_max : i ≤ smax := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    have hPmax : P smax := hup smax i smax (by omega) hi_le_max hmax_mem.2.symm hPi
    have hnxt_max : fiberCycNext f smax = smin := by
      unfold fiberCycNext
      have hnone : ¬ (Finset.univ.filter fun k : Fin n => f k = f smax ∧ smax < k).Nonempty := by
        rintro ⟨k, hk⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1.trans hmax_mem.2⟩)
        exact not_lt_of_ge hle hk.2
      rw [dif_neg hnone]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      dsimp only [smax]
      rw [hmax_mem.2]
    have hPmin : P smin := hnxt_max ▸ hstep smax hPmax
    have hmin_le_j : smin ≤ j :=
      Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfij.symm⟩)
    exact hup j smin j (by omega) hmin_le_j (hmin_mem.2.trans hfij) hPmin

/-- Renaming a list of clauses by assigning each literal occurrence a sequential fresh variable
starting at `offset`. -/
private def renameClauses : List (List Literal) → ℕ → List (List Literal)
  | [], _ => []
  | c :: cs, off =>
      (List.ofFn fun k : Fin c.length => ⟨off + k.1, (c[k]).pos⟩) ::
      renameClauses cs (off + c.length)

private lemma renameClauses_length (cs : List (List Literal)) (off : ℕ) :
    (renameClauses cs off).length = cs.length := by
  induction cs generalizing off with
  | nil => rfl
  | cons c cs ih => simp [renameClauses, ih]

private lemma renameClauses_getElem_length (cs : List (List Literal)) (off : ℕ)
    (j : ℕ) (hj : j < cs.length) :
    ((renameClauses cs off)[j]'(by rw [renameClauses_length]; exact hj)).length = (cs[j]).length := by
  induction cs generalizing off j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero => simp [renameClauses]
    | succ j' => exact ih (off + c.length) j' (Nat.lt_of_succ_lt_succ hj)

private lemma renameClauses_nonempty (cs : List (List Literal)) (off : ℕ)
    (h : ∀ c ∈ cs, c ≠ []) : ∀ c ∈ renameClauses cs off, c ≠ [] := by
  intro c hc
  rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
  have hj' : j < cs.length := by rwa [renameClauses_length] at hj
  intro hemp
  have hlen := renameClauses_getElem_length cs off j hj'
  rw [hemp, List.length_nil] at hlen
  exact h (cs[j]) (List.getElem_mem hj') (List.eq_nil_of_length_eq_zero hlen.symm)

private lemma renameClauses_sum_length (cs : List (List Literal)) (off : ℕ) :
    ((renameClauses cs off).map List.length).sum = (cs.map List.length).sum := by
  induction cs generalizing off with
  | nil => rfl
  | cons c cs ih => simp [renameClauses, ih]

private lemma renameClauses_count (cs : List (List Literal)) (off : ℕ) (l : Literal) :
    ((renameClauses cs off).map fun c => c.count l).sum =
      if h : off ≤ l.var ∧ l.var < off + (cs.map List.length).sum then
        if ((cs.flatten)[l.var - off]'(by rw [List.length_flatten]; omega)).pos = l.pos then 1 else 0
      else 0 := by
  induction cs generalizing off with
  | nil => simp [renameClauses]
  | cons c cs ih =>
    rw [renameClauses, List.map_cons, List.sum_cons, ih (off + c.length)]
    have hhead : (List.ofFn fun k : Fin c.length => (⟨off + k.1, (c[k]).pos⟩ : Literal)).count l =
        if h : off ≤ l.var ∧ l.var < off + c.length then
          if (c[l.var - off]'(by omega)).pos = l.pos then 1 else 0
        else 0 := by
      have hcnt : ∀ (n : ℕ) (g : Fin n → Literal),
          (∀ i j, (g i).var = (g j).var → i = j) →
          (List.ofFn g).count l =
            if ∃ i : Fin n, g i = l then 1 else 0 := by
        intro n g hginj
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [List.ofFn_succ, List.count_cons, ihm (fun i => g i.succ)
            (fun i j h => Fin.succ_injective _ (hginj _ _ h))]
          by_cases h0 : g 0 = l
          · have hnot : ¬ ∃ i : Fin m, g i.succ = l := by
              rintro ⟨i, hi⟩
              have := hginj i.succ 0 (by rw [hi, h0])
              exact Fin.succ_ne_zero i this
            have hex : ∃ i : Fin (m + 1), g i = l := ⟨0, h0⟩
            rw [if_neg hnot, if_pos hex]
            simp [h0]
          · simp only [beq_iff_eq, h0, ↓reduceIte, add_zero]
            have hiff : (∃ i : Fin m, g i.succ = l) ↔ (∃ i : Fin (m + 1), g i = l) := by
              constructor
              · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
              · rintro ⟨i, hi⟩
                revert hi
                refine Fin.cases ?_ ?_ i
                · intro hi; exact False.elim (h0 hi)
                · intro i' hi; exact ⟨i', hi⟩
            by_cases h : ∃ i : Fin m, g i.succ = l
            · rw [if_pos h, if_pos (hiff.mp h)]
            · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      rw [hcnt c.length (fun k => ⟨off + k.1, (c[k]).pos⟩) (fun i j h => Fin.ext (by simpa using h))]
      by_cases hrange : off ≤ l.var ∧ l.var < off + c.length
      · rw [dif_pos hrange]
        by_cases hpos : (c[l.var - off]'(by omega)).pos = l.pos
        · rw [if_pos hpos, if_pos]
          refine ⟨⟨l.var - off, by omega⟩, ?_⟩
          cases l with | mk v p =>
          dsimp only at hrange hpos ⊢
          simp only [Literal.mk.injEq]
          exact ⟨by omega, hpos⟩
        · rw [if_neg hpos, if_neg]
          rintro ⟨k, hk⟩
          have hkv : off + k.1 = l.var := by simpa using congrArg Literal.var hk
          have hkp : (c[k]).pos = l.pos := by simpa using congrArg Literal.pos hk
          have hkeq : k.1 = l.var - off := by omega
          exact hpos (by simpa [hkeq] using hkp)
      · rw [dif_neg hrange, if_neg]
        rintro ⟨k, hk⟩
        have hkv : off + k.1 = l.var := by simpa using congrArg Literal.var hk
        have := k.2; omega
    rw [hhead]
    simp only [List.map_cons, List.sum_cons, List.flatten_cons]
    by_cases h1 : off ≤ l.var ∧ l.var < off + c.length
    · have h2 : ¬ (off + c.length ≤ l.var ∧ l.var < off + c.length + (cs.map List.length).sum) := by omega
      have h3 : off ≤ l.var ∧ l.var < off + (c.length + (cs.map List.length).sum) := by omega
      rw [dif_pos h1, dif_neg h2, dif_pos h3, add_zero]
      have hlt : l.var - off < c.length := by omega
      simp only [List.getElem_append_left hlt]
    · by_cases h2 : off + c.length ≤ l.var ∧ l.var < off + c.length + (cs.map List.length).sum
      · have h3 : off ≤ l.var ∧ l.var < off + (c.length + (cs.map List.length).sum) := by omega
        rw [dif_neg h1, dif_pos h2, dif_pos h3, zero_add]
        have hge : c.length ≤ l.var - off := by omega
        simp only [List.getElem_append_right hge]
        have hidx : l.var - off - c.length = l.var - (off + c.length) := by omega
        simp only [hidx]
      · have h3 : ¬ (off ≤ l.var ∧ l.var < off + (c.length + (cs.map List.length).sum)) := by omega
        rw [dif_neg h1, dif_neg h2, dif_neg h3]

private lemma renameClauses_eval_iff (cs : List (List Literal)) (off : ℕ)
    (α β : ℕ → Bool)
    (hagree : ∀ k (hk : k < (cs.map List.length).sum),
      β (off + k) = α ((cs.flatten)[k]'(by rw [List.length_flatten]; exact hk)).var) :
    (∀ c ∈ renameClauses cs off, EvalClause β c) ↔ (∀ c ∈ cs, EvalClause α c) := by
  induction cs generalizing off with
  | nil => simp [renameClauses]
  | cons c cs ih =>
    simp only [renameClauses, List.mem_cons, forall_eq_or_imp]
    have hhead : EvalClause β (List.ofFn fun k : Fin c.length => ⟨off + k.1, (c[k]).pos⟩) ↔
        EvalClause α c := by
      unfold EvalClause
      constructor
      · rintro ⟨l, hl, hev⟩
        rcases List.mem_ofFn.mp hl with ⟨k, rfl⟩
        refine ⟨c[k], List.getElem_mem k.2, ?_⟩
        have hlt : k.1 < ((c :: cs).map List.length).sum := by
          simp only [List.map_cons, List.sum_cons]; omega
        have hag := hagree k.1 hlt
        simp only [List.flatten_cons, List.getElem_append_left k.2] at hag
        simp only [Literal.eval] at hev ⊢
        simpa [hag] using hev
      · rintro ⟨l, hl, hev⟩
        rcases List.mem_iff_getElem.mp hl with ⟨k, hk, rfl⟩
        refine ⟨⟨off + k, (c[k]).pos⟩, List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩, ?_⟩
        have hlt : k < ((c :: cs).map List.length).sum := by
          simp only [List.map_cons, List.sum_cons]; omega
        have hag := hagree k hlt
        simp only [List.flatten_cons, List.getElem_append_left hk] at hag
        simp only [Literal.eval] at hev ⊢
        rw [hag]
        exact hev
    have htail : (∀ c' ∈ renameClauses cs (off + c.length), EvalClause β c') ↔
        (∀ c' ∈ cs, EvalClause α c') := by
      apply ih (off + c.length)
      intro k hk
      have hlt : c.length + k < ((c :: cs).map List.length).sum := by
        simp only [List.map_cons, List.sum_cons]; omega
      have hag := hagree (c.length + k) hlt
      simp only [List.flatten_cons, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hag
      simpa [Nat.add_assoc] using hag
    exact ⟨fun ⟨h1, h2⟩ => ⟨hhead.mp h1, htail.mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨hhead.mpr h1, htail.mpr h2⟩⟩

/-- Tovey's cycle-of-implications variable splitting (`toveySplit Φ`):
each occurrence `i ∈ Fin (totalLiterals Φ)` becomes a fresh variable `i`, and for each `i`
belonging to a variable occurring at least twice, adds the binary implication clause
`(¬ i ∨ fiberCycNext i)`. -/
noncomputable def toveySplit (Φ : CNF) : CNF :=
  let flat := Φ.clauses.flatten
  let f : Fin flat.length → ℕ := fun i => (flat[i]).var
  let cycClauses : List (List Literal) :=
    ((List.finRange flat.length).filter fun i => decide (fiberCycNext f i ≠ i)).map
      fun i => [⟨i.1, false⟩, ⟨(fiberCycNext f i).1, true⟩]
  { clauses := renameClauses Φ.clauses 0 ++ cycClauses
    nonempty_clauses := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact renameClauses_nonempty Φ.clauses 0 Φ.nonempty_clauses c h1
      · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
        simp }

/-- **Tovey Reduction Equisatisfiability:** `Φ` is satisfiable iff `toveySplit Φ` is satisfiable. -/
theorem satisfiable_toveySplit_iff (Φ : CNF) :
    Satisfiable Φ ↔ Satisfiable (toveySplit Φ) := by
  let flat := Φ.clauses.flatten
  let f : Fin flat.length → ℕ := fun i => (flat[i]).var
  have hflen : flat.length = (Φ.clauses.map List.length).sum := List.length_flatten
  constructor
  · rintro ⟨α, hα⟩
    let β : ℕ → Bool := fun k =>
      if h : k < flat.length then α (flat[k]).var else false
    refine ⟨β, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with h1 | h2
    · exact ((renameClauses_eval_iff Φ.clauses 0 α β (fun k hk => by
        dsimp only [β]
        rw [Nat.zero_add, dif_pos (by omega)])).mpr hα) c h1
    · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
      have hfeq : f (fiberCycNext f i) = f i := fiberCycNext_eq f i
      have hβeq : β (fiberCycNext f i).1 = β i.1 := by
        dsimp only [β]
        rw [dif_pos (fiberCycNext f i).2, dif_pos i.2]
        exact congrArg α hfeq
      cases hbi : β i.1
      · exact ⟨⟨i.1, false⟩, List.mem_cons_self, by simp [Literal.eval, hbi]⟩
      · exact ⟨⟨(fiberCycNext f i).1, true⟩,
          List.mem_cons_of_mem _ List.mem_cons_self,
          by simp [Literal.eval, hβeq, hbi]⟩
  · rintro ⟨β, hβ⟩
    have hstep_true : ∀ i : Fin flat.length, β i.1 = true → β (fiberCycNext f i).1 = true := by
      intro i hbi
      by_cases hfix : fiberCycNext f i = i
      · rw [hfix]; exact hbi
      · have hmem : [⟨i.1, false⟩, ⟨(fiberCycNext f i).1, true⟩] ∈ (toveySplit Φ).clauses := by
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hfix⟩, rfl⟩
        rcases hβ _ hmem with ⟨l, hl, hev⟩
        simp at hl
        rcases hl with rfl | rfl
        · simp [Literal.eval, hbi] at hev
        · simpa [Literal.eval] using hev
    have hconst : ∀ i j : Fin flat.length, f i = f j → β i.1 = β j.1 := by
      intro i j hfij
      cases hbi : β i.1
      · cases hbj : β j.1
        · rfl
        · exfalso
          have hti : β i.1 = true :=
            fiberCycNext_reach f (fun k => β k.1 = true) hstep_true j i hfij.symm hbj
          rw [hbi] at hti; exact Bool.false_ne_true hti
      · exact (fiberCycNext_reach f (fun k => β k.1 = true) hstep_true i j hfij hbi).symm
    let α : ℕ → Bool := fun x =>
      if h : ∃ i : Fin flat.length, f i = x then
        β ((Finset.univ.filter fun i : Fin flat.length => f i = x).min'
          (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)).1
      else false
    refine ⟨α, ?_⟩
    have hagree : ∀ k (hk : k < (Φ.clauses.map List.length).sum),
        β (0 + k) = α ((Φ.clauses.flatten)[k]'(by rw [List.length_flatten]; exact hk)).var := by
      intro k hk
      have hkf : k < flat.length := by omega
      have hex : ∃ i : Fin flat.length, f i = f ⟨k, hkf⟩ := ⟨⟨k, hkf⟩, rfl⟩
      rw [Nat.zero_add]
      change β k = α (f ⟨k, hkf⟩)
      dsimp only [α]
      rw [dif_pos hex]
      have hne_fib : (Finset.univ.filter fun i : Fin flat.length => f i = f ⟨k, hkf⟩).Nonempty :=
        ⟨⟨k, hkf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hmin_eq : f ((Finset.univ.filter fun i : Fin flat.length => f i = f ⟨k, hkf⟩).min' hne_fib) =
          f ⟨k, hkf⟩ :=
        (Finset.mem_filter.mp
          (Finset.min'_mem (Finset.univ.filter fun i : Fin flat.length => f i = f ⟨k, hkf⟩) hne_fib)).2
      exact hconst ⟨k, hkf⟩ _ hmin_eq.symm
    exact (renameClauses_eval_iff Φ.clauses 0 α β hagree).mp
      (fun c hc => hβ c (List.mem_append_left _ hc))

/-- **Tovey Reduction `(2,1)`-CNF Guarantee:** For any `3-CNF` formula `Φ`, `toveySplit Φ` is a
`(2,1)-CNF` formula. -/
theorem is21CNF_toveySplit (Φ : CNF) (h3 : Is3CNF Φ) : Is21CNF (toveySplit Φ) := by
  let flat := Φ.clauses.flatten
  let f : Fin flat.length → ℕ := fun i => (flat[i]).var
  have hflen : flat.length = (Φ.clauses.map List.length).sum := List.length_flatten
  constructor
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, rfl⟩
      have hj' : j < Φ.clauses.length := by rwa [renameClauses_length] at hj
      rw [renameClauses_getElem_length Φ.clauses 0 j hj', h3 _ (List.getElem_mem hj')]
      omega
    · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
      simp
  · intro x
    let cycClauses : List (List Literal) :=
      ((List.finRange flat.length).filter fun i => decide (fiberCycNext f i ≠ i)).map
        fun i => [⟨i.1, false⟩, ⟨(fiberCycNext f i).1, true⟩]
    have hocc_split : ∀ p : Bool,
        occCount (toveySplit Φ) ⟨x, p⟩ =
          ((renameClauses Φ.clauses 0).map fun c => c.count ⟨x, p⟩).sum +
          (cycClauses.map fun c => c.count ⟨x, p⟩).sum := by
      intro p
      dsimp only [occCount, toveySplit, cycClauses]
      rw [List.map_append, List.sum_append]
    have hren_le : ((renameClauses Φ.clauses 0).map fun c => c.count ⟨x, true⟩).sum +
        ((renameClauses Φ.clauses 0).map fun c => c.count ⟨x, false⟩).sum ≤ 1 := by
      rw [renameClauses_count, renameClauses_count]
      split_ifs <;> simp_all
    have hcyc_false : (cycClauses.map fun c => c.count ⟨x, false⟩).sum ≤ 1 := by
      have hle : ∀ (L : List (Fin flat.length)), L.Nodup →
          ((L.map fun i => ([⟨i.1, false⟩, ⟨(fiberCycNext f i).1, true⟩] : List Literal)).map
            fun c => c.count ⟨x, false⟩).sum ≤ 1 := by
        intro L hnd
        induction L with
        | nil => simp
        | cons a as ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          have hc : ([⟨a.1, false⟩, ⟨(fiberCycNext f a).1, true⟩] : List Literal).count ⟨x, false⟩ =
              if a.1 = x then 1 else 0 := by
            by_cases ha : a.1 = x <;> simp [ha]
          rw [hc]
          by_cases ha : a.1 = x
          · rw [if_pos ha]
            have hzero : ∀ L' : List (Fin flat.length), a ∉ L' →
                ((L'.map fun i => ([⟨i.1, false⟩, ⟨(fiberCycNext f i).1, true⟩] : List Literal)).map
                  fun c => c.count ⟨x, false⟩).sum = 0 := by
              intro L' haL'
              induction L' with
              | nil => simp
              | cons b bs ihb =>
                simp only [List.mem_cons, not_or] at haL'
                simp only [List.map_cons, List.sum_cons, ihb haL'.2, add_zero]
                have hbx : b.1 ≠ x := fun h => haL'.1 (Fin.ext (ha.trans h.symm))
                simp [hbx]
            rw [hzero as hnd.1]
          · rw [if_neg ha, zero_add]
            exact ih hnd.2
      exact hle _ ((List.nodup_finRange flat.length).filter _)
    have hcyc_true : (cycClauses.map fun c => c.count ⟨x, true⟩).sum ≤ 1 := by
      have hle : ∀ (L : List (Fin flat.length)), L.Nodup →
          ((L.map fun i => ([⟨i.1, false⟩, ⟨(fiberCycNext f i).1, true⟩] : List Literal)).map
            fun c => c.count ⟨x, true⟩).sum ≤ 1 := by
        intro L hnd
        induction L with
        | nil => simp
        | cons a as ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          have hc : ([⟨a.1, false⟩, ⟨(fiberCycNext f a).1, true⟩] : List Literal).count ⟨x, true⟩ =
              if (fiberCycNext f a).1 = x then 1 else 0 := by
            by_cases ha : (fiberCycNext f a).1 = x <;> simp [ha]
          rw [hc]
          by_cases ha : (fiberCycNext f a).1 = x
          · rw [if_pos ha]
            have hzero : ∀ L' : List (Fin flat.length), a ∉ L' →
                ((L'.map fun i => ([⟨i.1, false⟩, ⟨(fiberCycNext f i).1, true⟩] : List Literal)).map
                  fun c => c.count ⟨x, true⟩).sum = 0 := by
              intro L' haL'
              induction L' with
              | nil => simp
              | cons b bs ihb =>
                simp only [List.mem_cons, not_or] at haL'
                simp only [List.map_cons, List.sum_cons, ihb haL'.2, add_zero]
                have hbx : (fiberCycNext f b).1 ≠ x := fun h =>
                  haL'.1 (fiberCycNext_injective f (Fin.ext (ha.trans h.symm)))
                simp [hbx]
            rw [hzero as hnd.1]
          · rw [if_neg ha, zero_add]
            exact ih hnd.2
      exact hle _ ((List.nodup_finRange flat.length).filter _)
    rw [hocc_split true, hocc_split false]
    omega

/-- **Tovey Reduction Linear Size Bound:** `totalLiterals (toveySplit Φ) ≤ 3 * totalLiterals Φ`. -/
theorem totalLiterals_toveySplit_le (Φ : CNF) :
    totalLiterals (toveySplit Φ) ≤ 3 * totalLiterals Φ := by
  let f : Fin Φ.clauses.flatten.length → ℕ := fun j => (Φ.clauses.flatten[j]).var
  unfold totalLiterals toveySplit
  rw [List.map_append, List.sum_append, renameClauses_sum_length]
  have hcyc : (((((List.finRange Φ.clauses.flatten.length).filter
      fun i => decide (fiberCycNext f i ≠ i)).map
      fun i => ([⟨i.1, false⟩, ⟨(fiberCycNext f i).1, true⟩] : List Literal)).map List.length).sum) ≤
      2 * (Φ.clauses.map List.length).sum := by
    rw [List.map_map]
    have hsum : ∀ (L : List (Fin Φ.clauses.flatten.length)),
        (L.map (List.length ∘ fun i => ([⟨i.1, false⟩, ⟨(fiberCycNext f i).1, true⟩] : List Literal))).sum =
          2 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih => simp [ih]; omega
    rw [hsum]
    have hle := List.length_filter_le
      (fun i => decide (fiberCycNext f i ≠ i))
      (List.finRange Φ.clauses.flatten.length)
    rw [List.length_finRange] at hle
    have hfl : Φ.clauses.flatten.length = (Φ.clauses.map List.length).sum := List.length_flatten
    omega
  dsimp only [f] at hcyc
  omega

end CNFFormulas

/-! ## Section 4: The Reduction Graphs `HGraph`, `HBipGraph`, `GTypeBGraph`, `GBipTypeAGraph` -/

section ReductionGraphs

/-- Ordered pairs of complementary literal occurrences in `Φ`. -/
abbrev CompPair (Φ : CNF) :=
  { p : Occ Φ × Occ Φ // Occ.lt p.1 p.2 ∧ Literal.complementary p.1.lit p.2.lit }

/-- Subdivider indices for the bipartite clause paths of `Φ`. -/
abbrev Subdiv (Φ : CNF) :=
  Σ j : Fin Φ.clauses.length, Fin ((Φ.clauses[j]).length - 1)

/-- Vertex type of the general tagged graph `H(Φ)`. -/
inductive HVert (Φ : CNF) where
  | u (o : Occ Φ)
  | w (o : Occ Φ)
  | br (p : CompPair Φ) (b : Fin 2)
deriving DecidableEq

/-- Vertex type of the bipartite tagged graph `H_bip(Φ)`. -/
inductive HBipVert (Φ : CNF) where
  | u (o : Occ Φ)
  | w (o : Occ Φ)
  | z (s : Subdiv Φ)
  | br (p : CompPair Φ) (b : Fin 2)
deriving DecidableEq

/-- Explicit equivalence giving `Fintype (HVert Φ)`. -/
def HVert.equivSum (Φ : CNF) : HVert Φ ≃ Occ Φ ⊕ Occ Φ ⊕ (CompPair Φ × Fin 2) where
  toFun
    | .u o => .inl o
    | .w o => .inr (.inl o)
    | .br p b => .inr (.inr (p, b))
  invFun
    | .inl o => .u o
    | .inr (.inl o) => .w o
    | .inr (.inr (p, b)) => .br p b
  left_inv := by rintro (o | o | ⟨p, b⟩) <;> rfl
  right_inv := by rintro (o | o | ⟨p, b⟩) <;> rfl

noncomputable instance instFintypeHVert (Φ : CNF) : Fintype (HVert Φ) :=
  Fintype.ofEquiv _ (HVert.equivSum Φ).symm

/-- Explicit equivalence giving `Fintype (HBipVert Φ)`. -/
def HBipVert.equivSum (Φ : CNF) :
    HBipVert Φ ≃ Occ Φ ⊕ Occ Φ ⊕ Subdiv Φ ⊕ (CompPair Φ × Fin 2) where
  toFun
    | .u o => .inl o
    | .w o => .inr (.inl o)
    | .z s => .inr (.inr (.inl s))
    | .br p b => .inr (.inr (.inr (p, b)))
  invFun
    | .inl o => .u o
    | .inr (.inl o) => .w o
    | .inr (.inr (.inl s)) => .z s
    | .inr (.inr (.inr (p, b))) => .br p b
  left_inv := by rintro (o | o | s | ⟨p, b⟩) <;> rfl
  right_inv := by rintro (o | o | s | ⟨p, b⟩) <;> rfl

noncomputable instance instFintypeHBipVert (Φ : CNF) : Fintype (HBipVert Φ) :=
  Fintype.ofEquiv _ (HBipVert.equivSum Φ).symm

/-- Tagged vertex set `R` of `H(Φ)`: all clause-path and 2-bridge vertices. -/
def HTagged (Φ : CNF) : Set (HVert Φ) :=
  { v | match v with | .u _ => False | .w _ => True | .br _ _ => True }

/-- Tagged vertex set `R` of `H_bip(Φ)`: all clause-path, subdivider, and 2-bridge vertices. -/
def HBipTagged (Φ : CNF) : Set (HBipVert Φ) :=
  { v | match v with | .u _ => False | .w _ => True | .z _ => True | .br _ _ => True }

/-- General tagged simple graph `H(Φ)` (with `s`-vertex clause paths and 2-bridges). -/
def HGraph (Φ : CNF) : SimpleGraph (HVert Φ) where
  Adj x y := match x, y with
    | .u o₁, .w o₂ => o₁ = o₂
    | .w o₁, .u o₂ => o₁ = o₂
    | .w o₁, .w o₂ => o₁.1 = o₂.1 ∧ (o₁.2.1 + 1 = o₂.2.1 ∨ o₂.2.1 + 1 = o₁.2.1)
    | .u o, .br p _ => o = p.1.1 ∨ o = p.1.2
    | .br p _, .u o => o = p.1.1 ∨ o = p.1.2
    | _, _ => False
  symm := ⟨by
    rintro (o₁ | o₁ | ⟨p₁, b₁⟩) (o₂ | o₂ | ⟨p₂, b₂⟩) h
    · exact h
    · exact h.symm
    · exact h
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (o | o | ⟨p, b⟩) h
    · exact h
    · omega
    · exact h⟩

/-- Bipartite tagged simple graph `H_bip(Φ)` (with `(2s-1)`-vertex subdivided clause paths). -/
def HBipGraph (Φ : CNF) : SimpleGraph (HBipVert Φ) where
  Adj x y := match x, y with
    | .u o₁, .w o₂ => o₁ = o₂
    | .w o₁, .u o₂ => o₁ = o₂
    | .w o, .z s => o.1 = s.1 ∧ (o.2.1 = s.2.1 ∨ o.2.1 = s.2.1 + 1)
    | .z s, .w o => o.1 = s.1 ∧ (o.2.1 = s.2.1 ∨ o.2.1 = s.2.1 + 1)
    | .u o, .br p _ => o = p.1.1 ∨ o = p.1.2
    | .br p _, .u o => o = p.1.1 ∨ o = p.1.2
    | _, _ => False
  symm := ⟨by
    rintro (o₁ | o₁ | s₁ | ⟨p₁, b₁⟩) (o₂ | o₂ | s₂ | ⟨p₂, b₂⟩) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (o | o | s | ⟨p, b⟩) h <;> exact h⟩

/-- Expanded Type-B / Type-A reduction graph `G_B(Φ) = G_{K_4}(H(Φ), R)`. -/
abbrev GTypeBVert (Φ : CNF) := PendantK4V (HVert Φ) (HTagged Φ)
noncomputable def GTypeBGraph (Φ : CNF) : SimpleGraph (GTypeBVert Φ) :=
  pendantK4Graph (HGraph Φ) (HTagged Φ)

/-- Expanded bipartite Type-A reduction graph `G_{bip,A}(Φ) = G_{C_4}(H_bip(Φ), R)`. -/
abbrev GBipTypeAVert (Φ : CNF) := PendantC4V (HBipVert Φ) (HBipTagged Φ)
noncomputable def GBipTypeAGraph (Φ : CNF) : SimpleGraph (GBipTypeAVert Φ) :=
  pendantC4Graph (HBipGraph Φ) (HBipTagged Φ)

/-- `HBipGraph Φ` is bipartite. -/
theorem isBipartite_HBipGraph (Φ : CNF) : IsBipartite (HBipGraph Φ) := by
  refine ⟨fun v => match v with
    | .u _ => false
    | .z _ => false
    | .w _ => true
    | .br _ _ => true, ?_⟩
  rintro (o₁ | o₁ | s₁ | ⟨p₁, b₁⟩) (o₂ | o₂ | s₂ | ⟨p₂, b₂⟩) h <;>
    first | exact False.elim h | (dsimp only; decide)

/-- `GBipTypeAGraph Φ` is bipartite. -/
theorem isBipartite_GBipTypeAGraph (Φ : CNF) : IsBipartite (GBipTypeAGraph Φ) :=
  isBipartite_pendantC4Graph (isBipartite_HBipGraph Φ)

/-- Helper: pack three bounded natural numbers into one `ℕ` preserving strict lexicographic order. -/
private def pack3 (B C a b c : ℕ) : ℕ := (a * B + b) * C + c

private lemma pack3_lt_iff {B C a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (hb₁ : b₁ < B) (hb₂ : b₂ < B) (hc₁ : c₁ < C) (hc₂ : c₂ < C) :
    pack3 B C a₁ b₁ c₁ < pack3 B C a₂ b₂ c₂ ↔
      a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) ∨ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ < c₂) := by
  unfold pack3
  have hlt_inner : ∀ x y : ℕ, x < y → x * C + c₁ < y * C + c₂ := by
    intro x y hxy
    have hle : (x + 1) * C ≤ y * C := Nat.mul_le_mul_right C hxy
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  have hlt_inner_rev : ∀ x y : ℕ, x * C + c₁ < y * C + c₂ → x ≤ y := by
    intro x y h
    by_contra hgt
    have hyx : y + 1 ≤ x := by omega
    have hle : (y + 1) * C ≤ x * C := Nat.mul_le_mul_right C hyx
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  have hlt_ab : ∀ x y : ℕ, x < y → x * B + b₁ < y * B + b₂ := by
    intro x y hxy
    have hle : (x + 1) * B ≤ y * B := Nat.mul_le_mul_right B hxy
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  have hlt_ab_rev : ∀ x y : ℕ, x * B + b₁ < y * B + b₂ → x ≤ y := by
    intro x y h
    by_contra hgt
    have hyx : y + 1 ≤ x := by omega
    have hle : (y + 1) * B ≤ x * B := Nat.mul_le_mul_right B hyx
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  constructor
  · intro h
    have hle1 := hlt_inner_rev _ _ h
    rcases eq_or_lt_of_le hle1 with heq | hlt
    · have ha1 : a₁ ≤ a₂ := by
        by_contra hgt
        have hlt2 := hlt_ab a₂ a₁ (by omega)
        have : a₂ * B + b₂ < a₁ * B + b₁ := by
          have hle2 : (a₂ + 1) * B ≤ a₁ * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hle2; omega
        omega
      have ha2 : a₂ ≤ a₁ := by
        by_contra hgt
        have hle2 : (a₁ + 1) * B ≤ a₂ * B := Nat.mul_le_mul_right B (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hle2; omega
      have ha : a₁ = a₂ := le_antisymm ha1 ha2
      subst ha
      have hb : b₁ = b₂ := by omega
      subst hb
      right; right; exact ⟨rfl, rfl, by omega⟩
    · have ha_le := hlt_ab_rev _ _ hlt
      rcases eq_or_lt_of_le ha_le with rfl | ha_lt
      · right; left; exact ⟨rfl, by omega⟩
      · left; exact ha_lt
  · rintro (ha | ⟨rfl, hb⟩ | ⟨rfl, rfl, hc⟩)
    · exact hlt_inner _ _ (hlt_ab _ _ ha)
    · exact hlt_inner _ _ (by omega)
    · omega

private lemma pack3_inj {B C a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (hb₁ : b₁ < B) (hb₂ : b₂ < B) (hc₁ : c₁ < C) (hc₂ : c₂ < C)
    (h : pack3 B C a₁ b₁ c₁ = pack3 B C a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h1 : ¬ pack3 B C a₁ b₁ c₁ < pack3 B C a₂ b₂ c₂ := by omega
  have h2 : ¬ pack3 B C a₂ b₂ c₂ < pack3 B C a₁ b₁ c₁ := by omega
  rw [pack3_lt_iff hb₁ hb₂ hc₁ hc₂] at h1
  rw [pack3_lt_iff hb₂ hb₁ hc₂ hc₁] at h2
  omega

/-- Every untagged vertex `u o` in `H(Φ)` has degree `1 + 2 * |{p : CompPair Φ | o ∈ p}|`,
which is always odd. -/
lemma degree_HGraph_u (Φ : CNF) (o : Occ Φ) :
    (HGraph Φ).degree (.u o) =
      1 + 2 * (Finset.univ.filter fun p : CompPair Φ => o = p.1.1 ∨ o = p.1.2).card := by
  rw [SimpleGraph.degree]
  have hsplit : (HGraph Φ).neighborFinset (.u o) =
      {HVert.w o} ∪
      ((Finset.univ.filter fun p : CompPair Φ => o = p.1.1 ∨ o = p.1.2) ×ˢ (Finset.univ : Finset (Fin 2))).map
        ⟨fun pb => HVert.br pb.1 pb.2, fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by simpa using h⟩ := by
    ext x
    rcases x with o' | o' | ⟨p, b⟩
    · rw [SimpleGraph.mem_neighborFinset]; simp [HGraph]
    · rw [SimpleGraph.mem_neighborFinset]; simp [HGraph, eq_comm]
    · rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_union, Finset.mem_singleton, reduceCtorEq, false_or, Finset.mem_map,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Prod.exists]
      simp only [HGraph]
      constructor
      · intro h; exact ⟨p, b, h, rfl⟩
      · rintro ⟨p', b', h, heq⟩
        rcases HVert.br.inj heq with ⟨rfl, rfl⟩
        exact h
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_singleton, Finset.card_map,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_singleton] at hx1
  subst hx1
  simp at hx2

lemma odd_degree_HGraph_untagged (Φ : CNF) :
    ∀ v : HVert Φ, v ∉ HTagged Φ → Odd ((HGraph Φ).degree v) := by
  rintro (o | o | ⟨p, b⟩) hv
  · rw [degree_HGraph_u]
    exact ⟨_, by ring⟩
  · exact False.elim (hv trivial)
  · exact False.elim (hv trivial)

/-- Number of `CompPair`s incident to `o` equals the number of complementary occurrences in `Φ`. -/
lemma card_compPair_incident_eq_occCount (Φ : CNF) (o : Occ Φ) :
    (Finset.univ.filter fun p : CompPair Φ => o = p.1.1 ∨ o = p.1.2).card =
      occCount Φ ⟨o.lit.var, !o.lit.pos⟩ := by
  rw [← card_occ_filter_lit_eq_occCount]
  refine Finset.card_bij
    (fun p _ => if o = p.1.1 then p.1.2 else p.1.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases p with ⟨⟨o₁, o₂⟩, hlt, hcomp⟩
    dsimp only at hp ⊢
    rcases hp with rfl | rfl
    · simp only [↓reduceIte]
      rcases hcomp with ⟨hv, hp⟩
      cases h1 : o.lit with | mk v₁ p₁ =>
      cases h2 : o₂.lit with | mk v₂ p₂ =>
      simp only [h1, h2] at hv hp
      subst hv
      cases p₁ <;> cases p₂ <;> simp_all
    · have hne : o ≠ o₁ := fun h => Occ.lt_irrefl o₁ (h ▸ hlt)
      rw [if_neg hne]
      rcases hcomp with ⟨hv, hp⟩
      cases h1 : o₁.lit with | mk v₁ p₁ =>
      cases h2 : o.lit with | mk v₂ p₂ =>
      simp only [h1, h2] at hv hp
      subst hv
      cases p₁ <;> cases p₂ <;> simp_all
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases p₁ with ⟨⟨a₁, b₁⟩, hlt₁, hcomp₁⟩
    rcases p₂ with ⟨⟨a₂, b₂⟩, hlt₂, hcomp₂⟩
    dsimp only at h hp₁ hp₂ hlt₁ hlt₂
    apply Subtype.ext
    dsimp only
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h2 | h2
    · rw [if_pos rfl, if_pos h2] at h
      exact Prod.ext h2 h
    · have hne2 : o ≠ a₂ := fun he => Occ.lt_irrefl o (by rw [← he, ← h2] at hlt₂; exact hlt₂)
      rw [if_pos rfl, if_neg hne2] at h
      exfalso; subst h; rw [← h2] at hlt₂; exact Occ.lt_asymm hlt₁ hlt₂
    · have hne1 : o ≠ a₁ := fun he => Occ.lt_irrefl o (by rw [← he] at hlt₁; exact hlt₁)
      rw [if_neg hne1, if_pos h2] at h
      exfalso; subst h; rw [← h2] at hlt₂; exact Occ.lt_asymm hlt₁ hlt₂
    · have hne1 : o ≠ a₁ := fun he => Occ.lt_irrefl o (by rw [← he] at hlt₁; exact hlt₁)
      have hne2 : o ≠ a₂ := fun he => Occ.lt_irrefl o (by rw [← he, ← h2] at hlt₂; exact hlt₂)
      rw [if_neg hne1, if_neg hne2] at h
      exact Prod.ext h h2
  · intro o' ho'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho'
    have hcomp : Literal.complementary o.lit o'.lit := by
      rw [ho']
      refine ⟨rfl, ?_⟩
      cases hpos : o.lit.pos <;> simp
    have hne : o ≠ o' := by
      intro h; subst h; exact hcomp.2 rfl
    rcases Occ.lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨⟨(o, o'), hlt, hcomp⟩, ?_, by simp⟩
      simp
    · refine ⟨⟨(o', o), hgt, ⟨hcomp.1.symm, hcomp.2.symm⟩⟩, ?_, by simp [hne]⟩
      simp

/-! ### Exact Equisatisfiability Theorems (General `HGraph` and Bipartite `HBipGraph`) -/

private lemma HGraph_adj_br_iff (Φ : CNF) (p : CompPair Φ) (b : Fin 2) (x : HVert Φ) :
    (HGraph Φ).Adj x (.br p b) ↔ x = .u p.1.1 ∨ x = .u p.1.2 := by
  rcases x with o | o | ⟨p', b'⟩
  · simp only [HGraph, HVert.u.injEq]
  · exact ⟨False.elim, by rintro (h | h) <;> cases h⟩
  · exact ⟨False.elim, by rintro (h | h) <;> cases h⟩

private noncomputable def hKeyB (Φ : CNF) : ℕ :=
  2 * Fintype.card (Occ Φ) + Fintype.card (CompPair Φ) + Φ.clauses.length + 5

private noncomputable def hKeyC (Φ : CNF) : ℕ :=
  2 * Fintype.card (Occ Φ) + 2 * (totalLiterals Φ + 1) + 5

private def hDistW {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (o : Occ Φ) : ℕ :=
  if o.2.1 ≤ (kSel o.1).1 then 2 * ((kSel o.1).1 - o.2.1)
  else 2 * (o.2.1 - (kSel o.1).1) + 1

private lemma hDistW_lt {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (o : Occ Φ) : hDistW kSel o < hKeyC Φ := by
  have hlen : (Φ.clauses[o.1]).length ≤ totalLiterals Φ := by
    unfold totalLiterals
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨Φ.clauses[o.1], List.getElem_mem o.1.2, rfl⟩)
  have h1 := o.2.2; have h2 := (kSel o.1).2
  unfold hDistW hKeyC
  split_ifs <;> omega

private lemma hDistW_inj {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    {o₁ o₂ : Occ Φ} (hj : o₁.1 = o₂.1) (hd : hDistW kSel o₁ = hDistW kSel o₂) : o₁ = o₂ := by
  rcases o₁ with ⟨j₁, k₁⟩
  rcases o₂ with ⟨j₂, k₂⟩
  dsimp only at hj; subst hj
  dsimp only [hDistW] at hd
  congr 1; apply Fin.ext
  split_ifs at hd <;> omega

private noncomputable def hKey {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)))
    (v : HVert Φ) : ℕ :=
  match v with
  | .u o =>
      if o.2 = kSel o.1 then pack3 (hKeyB Φ) (hKeyC Φ) 0 (rOcc o).1 0
      else pack3 (hKeyB Φ) (hKeyC Φ) 3 (2 * (rOcc o).1) 0
  | .w o => pack3 (hKeyB Φ) (hKeyC Φ) 2 o.1.1 (hDistW kSel o)
  | .br p b =>
      if p.1.1.2 = kSel p.1.1.1 ∨ p.1.2.2 = kSel p.1.2.1 then
        pack3 (hKeyB Φ) (hKeyC Φ) 1 (rPair p).1 b.1
      else
        pack3 (hKeyB Φ) (hKeyC Φ) 3
          (2 * min (rOcc p.1.1).1 (rOcc p.1.2).1 + 1)
          (2 * max (rOcc p.1.1).1 (rOcc p.1.2).1 + b.1)

private lemma hKey_injective {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ))) :
    Function.Injective (hKey kSel rOcc rPair) := by
  have hb_uS : ∀ o : Occ Φ, (rOcc o).1 < hKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hKeyB; omega
  have hb_uNS : ∀ o : Occ Φ, 2 * (rOcc o).1 < hKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hKeyB; omega
  have hb_w : ∀ o : Occ Φ, o.1.1 < hKeyB Φ := fun o => by
    have := o.1.2; unfold hKeyB; omega
  have hb_br1 : ∀ p : CompPair Φ, (rPair p).1 < hKeyB Φ := fun p => by
    have := (rPair p).2; unfold hKeyB; omega
  have hb_br3 : ∀ p : CompPair Φ, 2 * min (rOcc p.1.1).1 (rOcc p.1.2).1 + 1 < hKeyB Φ := fun p => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; unfold hKeyB; omega
  have hc_0 : (0 : ℕ) < hKeyC Φ := by unfold hKeyC; omega
  have hc_b : ∀ b : Fin 2, b.1 < hKeyC Φ := fun b => by have := b.2; unfold hKeyC; omega
  have hc_br3 : ∀ (p : CompPair Φ) (b : Fin 2),
      2 * max (rOcc p.1.1).1 (rOcc p.1.2).1 + b.1 < hKeyC Φ := fun p b => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; have := b.2; unfold hKeyC; omega
  intro v₁ v₂ hv
  rcases v₁ with o₁ | o₁ | ⟨p₁, b₁⟩ <;> rcases v₂ with o₂ | o₂ | ⟨p₂, b₂⟩
  · dsimp only [hKey] at hv
    split_ifs at hv with h1 h2 h2
    · have ⟨_, hEq, _⟩ := pack3_inj (hb_uS o₁) (hb_uS o₂) hc_0 hc_0 hv
      exact congrArg HVert.u (rOcc.injective (Fin.ext hEq))
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uS o₁) (hb_uNS o₂) hc_0 hc_0 hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uNS o₁) (hb_uS o₂) hc_0 hc_0 hv; omega
    · have ⟨_, hEq, _⟩ := pack3_inj (hb_uNS o₁) (hb_uNS o₂) hc_0 hc_0 hv
      exact congrArg HVert.u (rOcc.injective (Fin.ext (by omega)))
  · dsimp only [hKey] at hv
    split_ifs at hv with h1
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uS o₁) (hb_w o₂) hc_0 (hDistW_lt kSel o₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uNS o₁) (hb_w o₂) hc_0 (hDistW_lt kSel o₂) hv; omega
  · dsimp only [hKey] at hv
    split_ifs at hv with h1 h2 h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uS o₁) (hb_br1 p₂) hc_0 (hc_b b₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uS o₁) (hb_br3 p₂) hc_0 (hc_br3 p₂ b₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uNS o₁) (hb_br1 p₂) hc_0 (hc_b b₂) hv; omega
    · have ⟨_, hEq, _⟩ := pack3_inj (hb_uNS o₁) (hb_br3 p₂) hc_0 (hc_br3 p₂ b₂) hv; omega
  · dsimp only [hKey] at hv
    split_ifs at hv with h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_w o₁) (hb_uS o₂) (hDistW_lt kSel o₁) hc_0 hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_w o₁) (hb_uNS o₂) (hDistW_lt kSel o₁) hc_0 hv; omega
  · dsimp only [hKey] at hv
    have ⟨_, hj, hd⟩ := pack3_inj (hb_w o₁) (hb_w o₂) (hDistW_lt kSel o₁) (hDistW_lt kSel o₂) hv
    exact congrArg HVert.w (hDistW_inj kSel (Fin.ext hj) hd)
  · dsimp only [hKey] at hv
    split_ifs at hv with h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_w o₁) (hb_br1 p₂) (hDistW_lt kSel o₁) (hc_b b₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_w o₁) (hb_br3 p₂) (hDistW_lt kSel o₁) (hc_br3 p₂ b₂) hv; omega
  · dsimp only [hKey] at hv
    split_ifs at hv with h1 h2 h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br1 p₁) (hb_uS o₂) (hc_b b₁) hc_0 hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br1 p₁) (hb_uNS o₂) (hc_b b₁) hc_0 hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br3 p₁) (hb_uS o₂) (hc_br3 p₁ b₁) hc_0 hv; omega
    · have ⟨_, hEq, _⟩ := pack3_inj (hb_br3 p₁) (hb_uNS o₂) (hc_br3 p₁ b₁) hc_0 hv; omega
  · dsimp only [hKey] at hv
    split_ifs at hv with h1
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br1 p₁) (hb_w o₂) (hc_b b₁) (hDistW_lt kSel o₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br3 p₁) (hb_w o₂) (hc_br3 p₁ b₁) (hDistW_lt kSel o₂) hv; omega
  · dsimp only [hKey] at hv
    split_ifs at hv with h1 h2 h2
    · have ⟨_, hp, hb⟩ := pack3_inj (hb_br1 p₁) (hb_br1 p₂) (hc_b b₁) (hc_b b₂) hv
      rw [rPair.injective (Fin.ext hp), Fin.ext hb]
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br1 p₁) (hb_br3 p₂) (hc_b b₁) (hc_br3 p₂ b₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br3 p₁) (hb_br1 p₂) (hc_br3 p₁ b₁) (hc_b b₂) hv; omega
    · have ⟨_, hmin, hmax⟩ := pack3_inj (hb_br3 p₁) (hb_br3 p₂) (hc_br3 p₁ b₁) (hc_br3 p₂ b₂) hv
      have hb12 : b₁ = b₂ := Fin.ext (by have := b₁.2; have := b₂.2; omega)
      have hmin' : min (rOcc p₁.1.1).1 (rOcc p₁.1.2).1 = min (rOcc p₂.1.1).1 (rOcc p₂.1.2).1 := by omega
      have hmax' : max (rOcc p₁.1.1).1 (rOcc p₁.1.2).1 = max (rOcc p₂.1.1).1 (rOcc p₂.1.2).1 := by omega
      have hp_eq : p₁ = p₂ := by
        rcases p₁ with ⟨⟨a₁, c₁⟩, hlt₁, hcomp₁⟩
        rcases p₂ with ⟨⟨a₂, c₂⟩, hlt₂, hcomp₂⟩
        dsimp only at hmin' hmax'
        apply Subtype.ext
        dsimp only
        have hcases : ((rOcc a₁).1 = (rOcc a₂).1 ∧ (rOcc c₁).1 = (rOcc c₂).1) ∨
            ((rOcc a₁).1 = (rOcc c₂).1 ∧ (rOcc c₁).1 = (rOcc a₂).1) := by omega
        rcases hcases with ⟨ha, hc⟩ | ⟨ha, hc⟩
        · exact Prod.ext (rOcc.injective (Fin.ext ha)) (rOcc.injective (Fin.ext hc))
        · exfalso
          have ha' := rOcc.injective (Fin.ext ha)
          have hc' := rOcc.injective (Fin.ext hc)
          subst ha'; subst hc'
          exact Occ.lt_asymm hlt₁ hlt₂
      rw [hp_eq, hb12]

private lemma hKey_card_pred_w_odd {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)))
    (o : Occ Φ) :
    Odd (Finset.univ.filter fun x : HVert Φ =>
      (HGraph Φ).Adj x (.w o) ∧ hKey kSel rOcc rPair x < hKey kSel rOcc rPair (.w o)).card := by
  have hb_uS : ∀ o : Occ Φ, (rOcc o).1 < hKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hKeyB; omega
  have hb_uNS : ∀ o : Occ Φ, 2 * (rOcc o).1 < hKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hKeyB; omega
  have hb_w : ∀ o : Occ Φ, o.1.1 < hKeyB Φ := fun o => by
    have := o.1.2; unfold hKeyB; omega
  have hc_0 : (0 : ℕ) < hKeyC Φ := by unfold hKeyC; omega
  by_cases hsel : o.2 = kSel o.1
  · have hsing : (Finset.univ.filter fun x : HVert Φ =>
        (HGraph Φ).Adj x (.w o) ∧ hKey kSel rOcc rPair x < hKey kSel rOcc rPair (.w o)) =
        {HVert.u o} := by
      ext x
      rcases x with o' | o' | ⟨p, b⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          HVert.u.injEq]
        simp only [HGraph]
        constructor
        · rintro ⟨h, _⟩; exact h
        · rintro h; rw [h]
          refine ⟨rfl, ?_⟩
          dsimp only [hKey]
          rw [if_pos hsel, pack3_lt_iff (hb_uS o) (hb_w o) hc_0 (hDistW_lt kSel o)]
          omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          reduceCtorEq, iff_false, not_and]
        simp only [HGraph]
        rintro ⟨hj, hstep⟩ hlt
        dsimp only [hKey] at hlt
        rw [pack3_lt_iff (hb_w o') (hb_w o) (hDistW_lt kSel o') (hDistW_lt kSel o)] at hlt
        have hjeq : o'.1.1 = o.1.1 := congrArg Fin.val hj
        have hd : hDistW kSel o' < hDistW kSel o := by omega
        rcases o' with ⟨j', k'⟩
        dsimp only [hDistW] at hj hstep hd
        subst hj
        rw [hsel] at hd
        split_ifs at hd <;> omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          reduceCtorEq, iff_false, not_and]
        exact fun h _ => False.elim h
    rw [hsing, Finset.card_singleton]; exact ⟨0, rfl⟩
  · by_cases hlt_k : o.2.1 < (kSel o.1).1
    · let oPar : Occ Φ := ⟨o.1, ⟨o.2.1 + 1, by have := (kSel o.1).2; omega⟩⟩
      have hsing : (Finset.univ.filter fun x : HVert Φ =>
          (HGraph Φ).Adj x (.w o) ∧ hKey kSel rOcc rPair x < hKey kSel rOcc rPair (.w o)) =
          {HVert.w oPar} := by
        ext x
        rcases x with o' | o' | ⟨p, b⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          simp only [HGraph]
          rintro h hlt
          subst h
          dsimp only [hKey] at hlt
          rw [if_neg hsel, pack3_lt_iff (hb_uNS o') (hb_w o') hc_0 (hDistW_lt kSel o')] at hlt
          omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            HVert.w.injEq]
          simp only [HGraph]
          constructor
          · rintro ⟨⟨hj, hstep⟩, hlt⟩
            dsimp only [hKey] at hlt
            rw [pack3_lt_iff (hb_w o') (hb_w o) (hDistW_lt kSel o') (hDistW_lt kSel o)] at hlt
            have hjeq : o'.1.1 = o.1.1 := congrArg Fin.val hj
            have hd : hDistW kSel o' < hDistW kSel o := by omega
            rcases o' with ⟨j', k'⟩
            dsimp only [hDistW] at hj hstep hd
            subst hj
            have hk' : k'.1 = o.2.1 + 1 := by split_ifs at hd <;> omega
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hk'))
          · rintro rfl
            refine ⟨⟨rfl, Or.inr rfl⟩, ?_⟩
            dsimp only [hKey]
            rw [pack3_lt_iff (hb_w oPar) (hb_w o) (hDistW_lt kSel oPar) (hDistW_lt kSel o)]
            right; right; refine ⟨rfl, rfl, ?_⟩
            dsimp only [hDistW, oPar]
            split_ifs <;> omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          exact fun h _ => False.elim h
      rw [hsing, Finset.card_singleton]; exact ⟨0, rfl⟩
    · have hgt_k : (kSel o.1).1 < o.2.1 := by
        have hne : o.2.1 ≠ (kSel o.1).1 := fun h => hsel (Fin.ext h)
        omega
      let oPar : Occ Φ := ⟨o.1, ⟨o.2.1 - 1, by have := o.2.2; omega⟩⟩
      have hsing : (Finset.univ.filter fun x : HVert Φ =>
          (HGraph Φ).Adj x (.w o) ∧ hKey kSel rOcc rPair x < hKey kSel rOcc rPair (.w o)) =
          {HVert.w oPar} := by
        ext x
        rcases x with o' | o' | ⟨p, b⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          simp only [HGraph]
          rintro h hlt
          subst h
          dsimp only [hKey] at hlt
          rw [if_neg hsel, pack3_lt_iff (hb_uNS o') (hb_w o') hc_0 (hDistW_lt kSel o')] at hlt
          omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            HVert.w.injEq]
          simp only [HGraph]
          constructor
          · rintro ⟨⟨hj, hstep⟩, hlt⟩
            dsimp only [hKey] at hlt
            rw [pack3_lt_iff (hb_w o') (hb_w o) (hDistW_lt kSel o') (hDistW_lt kSel o)] at hlt
            have hjeq : o'.1.1 = o.1.1 := congrArg Fin.val hj
            have hd : hDistW kSel o' < hDistW kSel o := by omega
            rcases o' with ⟨j', k'⟩
            dsimp only [hDistW] at hj hstep hd
            subst hj
            have hk' : k'.1 = o.2.1 - 1 := by split_ifs at hd <;> omega
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hk'))
          · rintro rfl
            refine ⟨⟨rfl, Or.inl (by dsimp only [oPar]; omega)⟩, ?_⟩
            dsimp only [hKey]
            rw [pack3_lt_iff (hb_w oPar) (hb_w o) (hDistW_lt kSel oPar) (hDistW_lt kSel o)]
            right; right; refine ⟨rfl, rfl, ?_⟩
            dsimp only [hDistW, oPar]
            split_ifs <;> omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          exact fun h _ => False.elim h
      rw [hsing, Finset.card_singleton]; exact ⟨0, rfl⟩

private lemma hKey_card_pred_br_odd {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (hS_no_comp : ∀ o₁ o₂ : Occ Φ, o₁.2 = kSel o₁.1 → o₂.2 = kSel o₂.1 →
      ¬ Literal.complementary o₁.lit o₂.lit)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)))
    (p : CompPair Φ) (b : Fin 2) :
    Odd (Finset.univ.filter fun x : HVert Φ =>
      (HGraph Φ).Adj x (.br p b) ∧
        hKey kSel rOcc rPair x < hKey kSel rOcc rPair (.br p b)).card := by
  have hb_uS : ∀ o : Occ Φ, (rOcc o).1 < hKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hKeyB; omega
  have hb_uNS : ∀ o : Occ Φ, 2 * (rOcc o).1 < hKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hKeyB; omega
  have hb_br1 : ∀ p : CompPair Φ, (rPair p).1 < hKeyB Φ := fun p => by
    have := (rPair p).2; unfold hKeyB; omega
  have hb_br3 : ∀ p : CompPair Φ, 2 * min (rOcc p.1.1).1 (rOcc p.1.2).1 + 1 < hKeyB Φ := fun p => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; unfold hKeyB; omega
  have hc_0 : (0 : ℕ) < hKeyC Φ := by unfold hKeyC; omega
  have hc_b : ∀ b : Fin 2, b.1 < hKeyC Φ := fun b => by have := b.2; unfold hKeyC; omega
  have hc_br3 : ∀ (p : CompPair Φ) (b : Fin 2),
      2 * max (rOcc p.1.1).1 (rOcc p.1.2).1 + b.1 < hKeyC Φ := fun p b => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; have := b.2; unfold hKeyC; omega
  have hne12 : HVert.u p.1.1 ≠ HVert.u p.1.2 := fun h =>
    Occ.lt_irrefl p.1.1 (by have h' := p.2.1; rw [← HVert.u.inj h] at h'; exact h')
  have h2 : (Finset.univ.filter fun x : HVert Φ =>
      (HGraph Φ).Adj x (.br p b) ∧ hKey kSel rOcc rPair x < hKey kSel rOcc rPair (.br p b)).card =
      (if hKey kSel rOcc rPair (.u p.1.1) < hKey kSel rOcc rPair (.br p b) then 1 else 0) +
      (if hKey kSel rOcc rPair (.u p.1.2) < hKey kSel rOcc rPair (.br p b) then 1 else 0) :=
    card_filter_two (P := fun x => (HGraph Φ).Adj x (.br p b)) hne12 (HGraph_adj_br_iff Φ p b) _
  rw [h2]
  by_cases h1 : p.1.1.2 = kSel p.1.1.1
  · have h2n : ¬ p.1.2.2 = kSel p.1.2.1 := fun h2 => hS_no_comp p.1.1 p.1.2 h1 h2 p.2.2
    have hlt1 : hKey kSel rOcc rPair (.u p.1.1) < hKey kSel rOcc rPair (.br p b) := by
      dsimp only [hKey]
      rw [if_pos h1, if_pos (Or.inl h1), pack3_lt_iff (hb_uS p.1.1) (hb_br1 p) hc_0 (hc_b b)]
      omega
    have hlt2 : ¬ hKey kSel rOcc rPair (.u p.1.2) < hKey kSel rOcc rPair (.br p b) := by
      dsimp only [hKey]
      rw [if_neg h2n, if_pos (Or.inl h1), pack3_lt_iff (hb_uNS p.1.2) (hb_br1 p) hc_0 (hc_b b)]
      omega
    rw [if_pos hlt1, if_neg hlt2]; exact ⟨0, rfl⟩
  · by_cases h2s : p.1.2.2 = kSel p.1.2.1
    · have hlt1 : ¬ hKey kSel rOcc rPair (.u p.1.1) < hKey kSel rOcc rPair (.br p b) := by
        dsimp only [hKey]
        rw [if_neg h1, if_pos (Or.inr h2s), pack3_lt_iff (hb_uNS p.1.1) (hb_br1 p) hc_0 (hc_b b)]
        omega
      have hlt2 : hKey kSel rOcc rPair (.u p.1.2) < hKey kSel rOcc rPair (.br p b) := by
        dsimp only [hKey]
        rw [if_pos h2s, if_pos (Or.inr h2s), pack3_lt_iff (hb_uS p.1.2) (hb_br1 p) hc_0 (hc_b b)]
        omega
      rw [if_neg hlt1, if_pos hlt2]; exact ⟨0, rfl⟩
    · have hneither : ¬ (p.1.1.2 = kSel p.1.1.1 ∨ p.1.2.2 = kSel p.1.2.1) := by tauto
      have hne_r : (rOcc p.1.1).1 ≠ (rOcc p.1.2).1 := fun h =>
        hne12 (congrArg HVert.u (rOcc.injective (Fin.ext h)))
      have hlt1 : hKey kSel rOcc rPair (.u p.1.1) < hKey kSel rOcc rPair (.br p b) ↔
          (rOcc p.1.1).1 < (rOcc p.1.2).1 := by
        dsimp only [hKey]
        rw [if_neg h1, if_neg hneither, pack3_lt_iff (hb_uNS p.1.1) (hb_br3 p) hc_0 (hc_br3 p b)]
        omega
      have hlt2 : hKey kSel rOcc rPair (.u p.1.2) < hKey kSel rOcc rPair (.br p b) ↔
          (rOcc p.1.2).1 < (rOcc p.1.1).1 := by
        dsimp only [hKey]
        rw [if_neg h2s, if_neg hneither, pack3_lt_iff (hb_uNS p.1.2) (hb_br3 p) hc_0 (hc_br3 p b)]
        omega
      by_cases hr : (rOcc p.1.1).1 < (rOcc p.1.2).1
      · rw [if_pos (hlt1.mpr hr), if_neg (by rw [hlt2]; omega)]; exact ⟨0, rfl⟩
      · rw [if_neg (by rw [hlt1]; omega), if_pos (hlt2.mpr (by omega))]; exact ⟨0, rfl⟩

private lemma hKey_card_pred_u_ok {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)))
    (o : Occ Φ) :
    (Finset.univ.filter fun x : HVert Φ =>
      (HGraph Φ).Adj x (.u o) ∧ hKey kSel rOcc rPair x < hKey kSel rOcc rPair (.u o)).card = 0 ∨
    Odd (Finset.univ.filter fun x : HVert Φ =>
      (HGraph Φ).Adj x (.u o) ∧ hKey kSel rOcc rPair x < hKey kSel rOcc rPair (.u o)).card := by
  have hb_uS : ∀ o : Occ Φ, (rOcc o).1 < hKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hKeyB; omega
  have hb_uNS : ∀ o : Occ Φ, 2 * (rOcc o).1 < hKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hKeyB; omega
  have hb_w : ∀ o : Occ Φ, o.1.1 < hKeyB Φ := fun o => by
    have := o.1.2; unfold hKeyB; omega
  have hb_br1 : ∀ p : CompPair Φ, (rPair p).1 < hKeyB Φ := fun p => by
    have := (rPair p).2; unfold hKeyB; omega
  have hb_br3 : ∀ p : CompPair Φ, 2 * min (rOcc p.1.1).1 (rOcc p.1.2).1 + 1 < hKeyB Φ := fun p => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; unfold hKeyB; omega
  have hc_0 : (0 : ℕ) < hKeyC Φ := by unfold hKeyC; omega
  have hc_b : ∀ b : Fin 2, b.1 < hKeyC Φ := fun b => by have := b.2; unfold hKeyC; omega
  have hc_br3 : ∀ (p : CompPair Φ) (b : Fin 2),
      2 * max (rOcc p.1.1).1 (rOcc p.1.2).1 + b.1 < hKeyC Φ := fun p b => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; have := b.2; unfold hKeyC; omega
  by_cases hsel : o.2 = kSel o.1
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro (o' | o' | ⟨p, b⟩) _ ⟨hadj, hlt⟩
    · exact hadj
    · dsimp only [hKey] at hlt
      rw [if_pos hsel, pack3_lt_iff (hb_w o') (hb_uS o) (hDistW_lt kSel o') hc_0] at hlt
      omega
    · dsimp only [hKey] at hlt
      rw [if_pos hsel] at hlt
      split_ifs at hlt with hp
      · rw [pack3_lt_iff (hb_br1 p) (hb_uS o) (hc_b b) hc_0] at hlt; omega
      · rw [pack3_lt_iff (hb_br3 p) (hb_uS o) (hc_br3 p b) hc_0] at hlt; omega
  · right
    let Pset : Finset (CompPair Φ) := Finset.univ.filter fun p : CompPair Φ =>
      (o = p.1.1 ∨ o = p.1.2) ∧ hKey kSel rOcc rPair (.br p 0) < hKey kSel rOcc rPair (.u o)
    have hsame_b : ∀ (p : CompPair Φ) (b : Fin 2),
        (o = p.1.1 ∨ o = p.1.2) →
        (hKey kSel rOcc rPair (.br p b) < hKey kSel rOcc rPair (.u o) ↔
         hKey kSel rOcc rPair (.br p 0) < hKey kSel rOcc rPair (.u o)) := by
      intro p b _
      dsimp only [hKey]
      rw [if_neg hsel]
      split_ifs with hp
      · rw [pack3_lt_iff (hb_br1 p) (hb_uNS o) (hc_b b) hc_0,
            pack3_lt_iff (hb_br1 p) (hb_uNS o) (hc_b 0) hc_0]
        omega
      · rw [pack3_lt_iff (hb_br3 p) (hb_uNS o) (hc_br3 p b) hc_0,
            pack3_lt_iff (hb_br3 p) (hb_uNS o) (hc_br3 p 0) hc_0]
        omega
    have hsplit : (Finset.univ.filter fun x : HVert Φ =>
        (HGraph Φ).Adj x (.u o) ∧ hKey kSel rOcc rPair x < hKey kSel rOcc rPair (.u o)) =
        {HVert.w o} ∪
        (Pset ×ˢ (Finset.univ : Finset (Fin 2))).map
          ⟨fun pb => HVert.br pb.1 pb.2, fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by simpa using h⟩ := by
      ext x
      rcases x with o' | o' | ⟨p, b⟩
      · constructor
        · intro h; exact False.elim (Finset.mem_filter.mp h).2.1
        · intro h
          rcases Finset.mem_union.mp h with h | h
          · cases Finset.mem_singleton.mp h
          · rcases Finset.mem_map.mp h with ⟨⟨_, _⟩, _, h⟩; cases h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, HVert.w.injEq, Finset.mem_map, Finset.mem_product,
          reduceCtorEq, and_false, exists_false, or_false]
        simp only [HGraph]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl
          refine ⟨rfl, ?_⟩
          dsimp only [hKey]
          rw [if_neg hsel, pack3_lt_iff (hb_w _) (hb_uNS _) (hDistW_lt kSel _) hc_0]
          omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, reduceCtorEq, false_or, Finset.mem_map, Finset.mem_product,
          Prod.exists, Pset]
        simp only [HGraph]
        constructor
        · rintro ⟨hinc, hlt⟩
          exact ⟨p, b, ⟨⟨hinc, (hsame_b p b hinc).mp hlt⟩, trivial⟩, rfl⟩
        · rintro ⟨p', b', ⟨⟨hinc, hlt⟩, _⟩, heq⟩
          rcases HVert.br.inj heq with ⟨rfl, rfl⟩
          exact ⟨hinc, (hsame_b _ _ hinc).mpr hlt⟩
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_singleton, Finset.card_map,
        Finset.card_product, Finset.card_univ, Fintype.card_fin]
    · exact ⟨Pset.card, by ring⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_singleton] at hx1
      subst hx1; simp at hx2

private lemma satisfiable_to_hasTaggedTypeAOrder_HGraph (Φ : CNF) :
    Satisfiable Φ → HasTaggedTypeAOrder (HGraph Φ) (HTagged Φ) := by
  rintro ⟨α, hα⟩
  have hchoose : ∀ j : Fin Φ.clauses.length,
      ∃ k : Fin (Φ.clauses[j]).length, ((Φ.clauses[j])[k]).eval α = true := by
    intro j
    rcases hα (Φ.clauses[j]) (List.getElem_mem j.2) with ⟨l, hl, hev⟩
    rcases List.mem_iff_getElem.mp hl with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, hev⟩
  choose kSel hkSel using hchoose
  have hS_no_comp : ∀ o₁ o₂ : Occ Φ, o₁.2 = kSel o₁.1 → o₂.2 = kSel o₂.1 →
      ¬ Literal.complementary o₁.lit o₂.lit := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h1 h2 hcomp
    dsimp only at h1 h2
    subst h1; subst h2
    exact Literal.eval_complementary_ne α hcomp ((hkSel j₁).trans (hkSel j₂).symm)
  let rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)) := Fintype.equivFin (Occ Φ)
  let rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)) := Fintype.equivFin (CompPair Φ)
  obtain ⟨π, hπ⟩ := exists_equiv_fin_of_injective (hKey kSel rOcc rPair)
    (hKey_injective kSel rOcc rPair)
  refine ⟨π, ?_, ?_⟩
  · rintro (o | o | ⟨p, b⟩) hv
    · exact False.elim hv
    · rw [dMinus_eq_card_filter_of_order hπ]
      exact hKey_card_pred_w_odd kSel rOcc rPair o
    · rw [dMinus_eq_card_filter_of_order hπ]
      exact hKey_card_pred_br_odd kSel hS_no_comp rOcc rPair p b
  · rintro (o | o | ⟨p, b⟩) hv
    · rw [dMinus_eq_card_filter_of_order hπ]
      exact hKey_card_pred_u_ok kSel rOcc rPair o
    · exact False.elim (hv trivial)
    · exact False.elim (hv trivial)

private lemma hasTaggedTypeAOrder_HGraph_to_satisfiable (Φ : CNF) :
    HasTaggedTypeAOrder (HGraph Φ) (HTagged Φ) → Satisfiable Φ := by
  rintro ⟨π, hR, hNR⟩
  let S : Occ Φ → Prop := fun o => π (.u o) < π (.w o)
  have hclause : ∀ j : Fin Φ.clauses.length, ∃ k : Fin (Φ.clauses[j]).length, S ⟨j, k⟩ := by
    intro j
    have hne : 0 < (Φ.clauses[j]).length :=
      List.length_pos_iff.mpr (Φ.nonempty_clauses _ (List.getElem_mem j.2))
    have ⟨kmin, _, hkmin⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin (Φ.clauses[j]).length))
      (fun k => (π (.w ⟨j, k⟩)).1) ⟨⟨0, hne⟩, Finset.mem_univ _⟩
    refine ⟨kmin, ?_⟩
    have hodd := hR (.w ⟨j, kmin⟩) trivial
    have hpos : 0 < dMinus (HGraph Φ) π (.w ⟨j, kmin⟩) := by
      rcases hodd with ⟨m, hm⟩; omega
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases x with o' | o' | ⟨p, b⟩
    · simp only [HGraph] at hx
      rcases hx with ⟨rfl, hlt⟩
      exact hlt
    · exfalso
      simp only [HGraph] at hx
      rcases hx with ⟨⟨hj, _⟩, hlt⟩
      rcases o' with ⟨j', k'⟩
      dsimp only at hj; subst hj
      have hle := hkmin k' (Finset.mem_univ _)
      exact not_lt_of_ge hle hlt
    · exact False.elim hx.1
  have hbridge : ∀ (p : CompPair Φ) (b : Fin 2),
      (π (.br p b) < π (.u p.1.1) ↔ π (.u p.1.2) < π (.u p.1.1)) ∧
      (π (.br p b) < π (.u p.1.2) ↔ π (.u p.1.1) < π (.u p.1.2)) := by
    intro p b
    have hodd := hR (.br p b) trivial
    have hne12 : HVert.u p.1.1 ≠ HVert.u p.1.2 := fun h =>
      Occ.lt_irrefl p.1.1 (by have h' := p.2.1; rw [← HVert.u.inj h] at h'; exact h')
    have hdm : dMinus (HGraph Φ) π (.br p b) =
        (if π (.u p.1.1) < π (.br p b) then 1 else 0) +
        (if π (.u p.1.2) < π (.br p b) then 1 else 0) := by
      unfold dMinus
      exact card_filter_two (P := fun x => (HGraph Φ).Adj x (.br p b)) hne12
        (HGraph_adj_br_iff Φ p b) _
    rw [hdm] at hodd
    have hne_1b : (π (.u p.1.1)).1 ≠ (π (.br p b)).1 :=
      fun h => by have := π.injective (Fin.ext h); cases this
    have hne_2b : (π (.u p.1.2)).1 ≠ (π (.br p b)).1 :=
      fun h => by have := π.injective (Fin.ext h); cases this
    have hne_12 : (π (.u p.1.1)).1 ≠ (π (.u p.1.2)).1 :=
      fun h => hne12 (π.injective (Fin.ext h))
    simp only [Fin.lt_def] at hodd ⊢
    split_ifs at hodd <;> rcases hodd with ⟨m, hm⟩ <;> omega
  have hcons : ∀ o₁ o₂ : Occ Φ, S o₁ → S o₂ → ¬ Literal.complementary o₁.lit o₂.lit := by
    intro o₁ o₂ hS1 hS2 hcomp
    have hne : o₁ ≠ o₂ := fun h => hcomp.2 (by rw [h])
    wlog hlt : π (.u o₁) < π (.u o₂) generalizing o₁ o₂
    · exact this o₂ o₁ hS2 hS1 ⟨hcomp.1.symm, hcomp.2.symm⟩ hne.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (π.injective.ne (fun h => hne (HVert.u.inj h))).symm)
    let Ppre : Finset (CompPair Φ) := Finset.univ.filter fun p : CompPair Φ =>
      (o₂ = p.1.1 ∧ π (.u p.1.2) < π (.u o₂)) ∨ (o₂ = p.1.2 ∧ π (.u p.1.1) < π (.u o₂))
    have hdm_eq : dMinus (HGraph Φ) π (.u o₂) = 2 * Ppre.card := by
      unfold dMinus
      have hset : (Finset.univ.filter fun x : HVert Φ =>
          (HGraph Φ).Adj x (.u o₂) ∧ π x < π (.u o₂)) =
          (Ppre ×ˢ (Finset.univ : Finset (Fin 2))).map
            ⟨fun pb => HVert.br pb.1 pb.2, fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by simpa using h⟩ := by
        ext x
        rcases x with o' | o' | ⟨p, b⟩
        · constructor
          · intro h; exact False.elim (Finset.mem_filter.mp h).2.1
          · intro h
            rcases Finset.mem_map.mp h with ⟨⟨_, _⟩, _, h⟩; cases h
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_product, reduceCtorEq, and_false, exists_false, iff_false, not_and]
          simp only [HGraph]
          rintro rfl hltw
          exact lt_asymm hS2 hltw
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_product, Prod.exists, Ppre]
          simp only [HGraph]
          constructor
          · rintro ⟨hinc, hltb⟩
            refine ⟨p, b, ⟨?_, trivial⟩, rfl⟩
            rcases hinc with rfl | rfl
            · exact Or.inl ⟨rfl, (hbridge p b).1.mp hltb⟩
            · exact Or.inr ⟨rfl, (hbridge p b).2.mp hltb⟩
          · rintro ⟨p', b', ⟨hmem, _⟩, heq⟩
            rcases HVert.br.inj heq with ⟨rfl, rfl⟩
            rcases hmem with ⟨rfl, hlt'⟩ | ⟨rfl, hlt'⟩
            · exact ⟨Or.inl rfl, (hbridge _ _).1.mpr hlt'⟩
            · exact ⟨Or.inr rfl, (hbridge _ _).2.mpr hlt'⟩
      rw [hset, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Nat.mul_comm]
    have hpos : 0 < Ppre.card := by
      rcases Occ.lt_or_gt_of_ne hne with hord | hord
      · exact Finset.card_pos.mpr ⟨⟨(o₁, o₂), hord, hcomp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, hlt⟩⟩⟩
      · exact Finset.card_pos.mpr ⟨⟨(o₂, o₁), hord, ⟨hcomp.1.symm, hcomp.2.symm⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, hlt⟩⟩⟩
    have hA := hNR (.u o₂) (by simp [HTagged])
    rw [hdm_eq] at hA
    rcases hA with h0 | ⟨m, hm⟩ <;> omega
  let α : ℕ → Bool := fun x => decide (∃ o : Occ Φ, S o ∧ o.lit = ⟨x, true⟩)
  refine ⟨α, fun c hc => ?_⟩
  rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
  rcases hclause ⟨j, hj⟩ with ⟨k, hS⟩
  refine ⟨(Φ.clauses[j])[k], List.getElem_mem k.2, ?_⟩
  let o : Occ Φ := ⟨⟨j, hj⟩, k⟩
  change o.lit.eval α = true
  unfold Literal.eval
  dsimp only [α]
  cases hp : o.lit.pos
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨o', hS', ho'⟩
    have hcomp : Literal.complementary o.lit o'.lit := by
      rw [ho']; exact ⟨rfl, by simp [hp]⟩
    exact hcons o o' hS hS' hcomp
  · simp only [↓reduceIte, decide_eq_true_eq]
    refine ⟨o, hS, ?_⟩
    cases hlit : o.lit with | mk v p =>
    simp only [hlit] at hp
    subst hp; rfl

/-- Forward + backward characterization for the general tagged graph `(H(Φ), R)`. -/
theorem satisfiable_iff_hasTaggedTypeAOrder_HGraph (Φ : CNF) :
    Satisfiable Φ ↔ HasTaggedTypeAOrder (HGraph Φ) (HTagged Φ) :=
  ⟨satisfiable_to_hasTaggedTypeAOrder_HGraph Φ, hasTaggedTypeAOrder_HGraph_to_satisfiable Φ⟩

private lemma HBipGraph_adj_br_iff (Φ : CNF) (p : CompPair Φ) (b : Fin 2) (x : HBipVert Φ) :
    (HBipGraph Φ).Adj x (.br p b) ↔ x = .u p.1.1 ∨ x = .u p.1.2 := by
  rcases x with o | o | s | ⟨p', b'⟩
  · simp only [HBipGraph, HBipVert.u.injEq]
  · exact ⟨False.elim, by rintro (h | h) <;> cases h⟩
  · exact ⟨False.elim, by rintro (h | h) <;> cases h⟩
  · exact ⟨False.elim, by rintro (h | h) <;> cases h⟩

private lemma HBipGraph_adj_z_iff (Φ : CNF) (s : Subdiv Φ) (x : HBipVert Φ) :
    (HBipGraph Φ).Adj x (.z s) ↔
      x = .w ⟨s.1, ⟨s.2.1, by have := s.2.2; omega⟩⟩ ∨
      x = .w ⟨s.1, ⟨s.2.1 + 1, by have := s.2.2; omega⟩⟩ := by
  rcases x with o | o | s' | ⟨p', b'⟩
  · exact ⟨False.elim, by rintro (h | h) <;> cases h⟩
  · simp only [HBipGraph, HBipVert.w.injEq]
    constructor
    · rintro ⟨hj, hk⟩
      rcases o with ⟨j', k'⟩
      dsimp only at hj hk; subst hj
      rcases hk with hk | hk
      · left; exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
      · right; exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
    · rintro (rfl | rfl)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr rfl⟩
  · exact ⟨False.elim, by rintro (h | h) <;> cases h⟩
  · exact ⟨False.elim, by rintro (h | h) <;> cases h⟩

private noncomputable def hbKeyB (Φ : CNF) : ℕ :=
  2 * Fintype.card (Occ Φ) + Fintype.card (CompPair Φ) + Φ.clauses.length + 5

private noncomputable def hbKeyC (Φ : CNF) : ℕ :=
  2 * Fintype.card (Occ Φ) + 4 * (totalLiterals Φ + 1) + 10

private def hbDistW {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (o : Occ Φ) : ℕ :=
  if o.2.1 ≤ (kSel o.1).1 then 4 * ((kSel o.1).1 - o.2.1)
  else 4 * (o.2.1 - (kSel o.1).1) + 1

private def hbDistZ {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (s : Subdiv Φ) : ℕ :=
  if s.2.1 < (kSel s.1).1 then 4 * ((kSel s.1).1 - s.2.1) - 2
  else 4 * (s.2.1 - (kSel s.1).1) + 3

private lemma hbDistW_lt {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (o : Occ Φ) : hbDistW kSel o < hbKeyC Φ := by
  have hlen : (Φ.clauses[o.1]).length ≤ totalLiterals Φ := by
    unfold totalLiterals
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨Φ.clauses[o.1], List.getElem_mem o.1.2, rfl⟩)
  have h1 := o.2.2; have h2 := (kSel o.1).2
  unfold hbDistW hbKeyC; split_ifs <;> omega

private lemma hbDistZ_lt {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (s : Subdiv Φ) : hbDistZ kSel s < hbKeyC Φ := by
  have hlen : (Φ.clauses[s.1]).length ≤ totalLiterals Φ := by
    unfold totalLiterals
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨Φ.clauses[s.1], List.getElem_mem s.1.2, rfl⟩)
  have h1 := s.2.2; have h2 := (kSel s.1).2
  unfold hbDistZ hbKeyC; split_ifs <;> omega

private lemma hbDistW_ne_Z {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (o : Occ Φ) (s : Subdiv Φ) (hj : o.1 = s.1) : hbDistW kSel o ≠ hbDistZ kSel s := by
  rcases o with ⟨jo, ko⟩
  rcases s with ⟨js, rs⟩
  dsimp only at hj; subst hj
  unfold hbDistW hbDistZ
  split_ifs <;> omega

private lemma hbDistW_inj {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    {o₁ o₂ : Occ Φ} (hj : o₁.1 = o₂.1) (hd : hbDistW kSel o₁ = hbDistW kSel o₂) : o₁ = o₂ := by
  rcases o₁ with ⟨j₁, k₁⟩
  rcases o₂ with ⟨j₂, k₂⟩
  dsimp only at hj; subst hj
  dsimp only [hbDistW] at hd
  congr 1; apply Fin.ext; split_ifs at hd <;> omega

private lemma hbDistZ_inj {Φ : CNF} (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    {s₁ s₂ : Subdiv Φ} (hj : s₁.1 = s₂.1) (hd : hbDistZ kSel s₁ = hbDistZ kSel s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨j₁, r₁⟩
  rcases s₂ with ⟨j₂, r₂⟩
  dsimp only at hj; subst hj
  dsimp only [hbDistZ] at hd
  congr 1; apply Fin.ext; split_ifs at hd <;> omega

private noncomputable def hbKey {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)))
    (v : HBipVert Φ) : ℕ :=
  match v with
  | .u o =>
      if o.2 = kSel o.1 then pack3 (hbKeyB Φ) (hbKeyC Φ) 0 (rOcc o).1 0
      else pack3 (hbKeyB Φ) (hbKeyC Φ) 3 (2 * (rOcc o).1) 0
  | .w o => pack3 (hbKeyB Φ) (hbKeyC Φ) 2 o.1.1 (hbDistW kSel o)
  | .z s => pack3 (hbKeyB Φ) (hbKeyC Φ) 2 s.1.1 (hbDistZ kSel s)
  | .br p b =>
      if p.1.1.2 = kSel p.1.1.1 ∨ p.1.2.2 = kSel p.1.2.1 then
        pack3 (hbKeyB Φ) (hbKeyC Φ) 1 (rPair p).1 b.1
      else
        pack3 (hbKeyB Φ) (hbKeyC Φ) 3
          (2 * min (rOcc p.1.1).1 (rOcc p.1.2).1 + 1)
          (2 * max (rOcc p.1.1).1 (rOcc p.1.2).1 + b.1)

private lemma hbKey_injective {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ))) :
    Function.Injective (hbKey kSel rOcc rPair) := by
  have hb_uS : ∀ o : Occ Φ, (rOcc o).1 < hbKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hbKeyB; omega
  have hb_uNS : ∀ o : Occ Φ, 2 * (rOcc o).1 < hbKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hbKeyB; omega
  have hb_w : ∀ o : Occ Φ, o.1.1 < hbKeyB Φ := fun o => by
    have := o.1.2; unfold hbKeyB; omega
  have hb_z : ∀ s : Subdiv Φ, s.1.1 < hbKeyB Φ := fun s => by
    have := s.1.2; unfold hbKeyB; omega
  have hb_br1 : ∀ p : CompPair Φ, (rPair p).1 < hbKeyB Φ := fun p => by
    have := (rPair p).2; unfold hbKeyB; omega
  have hb_br3 : ∀ p : CompPair Φ, 2 * min (rOcc p.1.1).1 (rOcc p.1.2).1 + 1 < hbKeyB Φ := fun p => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; unfold hbKeyB; omega
  have hc_0 : (0 : ℕ) < hbKeyC Φ := by unfold hbKeyC; omega
  have hc_b : ∀ b : Fin 2, b.1 < hbKeyC Φ := fun b => by have := b.2; unfold hbKeyC; omega
  have hc_br3 : ∀ (p : CompPair Φ) (b : Fin 2),
      2 * max (rOcc p.1.1).1 (rOcc p.1.2).1 + b.1 < hbKeyC Φ := fun p b => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; have := b.2; unfold hbKeyC; omega
  intro v₁ v₂ hv
  rcases v₁ with o₁ | o₁ | s₁ | ⟨p₁, b₁⟩ <;> rcases v₂ with o₂ | o₂ | s₂ | ⟨p₂, b₂⟩
  · dsimp only [hbKey] at hv
    split_ifs at hv with h1 h2 h2
    · have ⟨_, hEq, _⟩ := pack3_inj (hb_uS o₁) (hb_uS o₂) hc_0 hc_0 hv
      exact congrArg HBipVert.u (rOcc.injective (Fin.ext hEq))
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uS o₁) (hb_uNS o₂) hc_0 hc_0 hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uNS o₁) (hb_uS o₂) hc_0 hc_0 hv; omega
    · have ⟨_, hEq, _⟩ := pack3_inj (hb_uNS o₁) (hb_uNS o₂) hc_0 hc_0 hv
      exact congrArg HBipVert.u (rOcc.injective (Fin.ext (by omega)))
  · dsimp only [hbKey] at hv
    split_ifs at hv with h1
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uS o₁) (hb_w o₂) hc_0 (hbDistW_lt kSel o₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uNS o₁) (hb_w o₂) hc_0 (hbDistW_lt kSel o₂) hv; omega
  · dsimp only [hbKey] at hv
    split_ifs at hv with h1
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uS o₁) (hb_z s₂) hc_0 (hbDistZ_lt kSel s₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uNS o₁) (hb_z s₂) hc_0 (hbDistZ_lt kSel s₂) hv; omega
  · dsimp only [hbKey] at hv
    split_ifs at hv with h1 h2 h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uS o₁) (hb_br1 p₂) hc_0 (hc_b b₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uS o₁) (hb_br3 p₂) hc_0 (hc_br3 p₂ b₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_uNS o₁) (hb_br1 p₂) hc_0 (hc_b b₂) hv; omega
    · have ⟨_, hEq, _⟩ := pack3_inj (hb_uNS o₁) (hb_br3 p₂) hc_0 (hc_br3 p₂ b₂) hv; omega
  · dsimp only [hbKey] at hv
    split_ifs at hv with h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_w o₁) (hb_uS o₂) (hbDistW_lt kSel o₁) hc_0 hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_w o₁) (hb_uNS o₂) (hbDistW_lt kSel o₁) hc_0 hv; omega
  · dsimp only [hbKey] at hv
    have ⟨_, hj, hd⟩ := pack3_inj (hb_w o₁) (hb_w o₂) (hbDistW_lt kSel o₁) (hbDistW_lt kSel o₂) hv
    exact congrArg HBipVert.w (hbDistW_inj kSel (Fin.ext hj) hd)
  · dsimp only [hbKey] at hv
    have ⟨_, hj, hd⟩ := pack3_inj (hb_w o₁) (hb_z s₂) (hbDistW_lt kSel o₁) (hbDistZ_lt kSel s₂) hv
    exact False.elim (hbDistW_ne_Z kSel o₁ s₂ (Fin.ext hj) hd)
  · dsimp only [hbKey] at hv
    split_ifs at hv with h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_w o₁) (hb_br1 p₂) (hbDistW_lt kSel o₁) (hc_b b₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_w o₁) (hb_br3 p₂) (hbDistW_lt kSel o₁) (hc_br3 p₂ b₂) hv; omega
  · dsimp only [hbKey] at hv
    split_ifs at hv with h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_z s₁) (hb_uS o₂) (hbDistZ_lt kSel s₁) hc_0 hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_z s₁) (hb_uNS o₂) (hbDistZ_lt kSel s₁) hc_0 hv; omega
  · dsimp only [hbKey] at hv
    have ⟨_, hj, hd⟩ := pack3_inj (hb_z s₁) (hb_w o₂) (hbDistZ_lt kSel s₁) (hbDistW_lt kSel o₂) hv
    exact False.elim (hbDistW_ne_Z kSel o₂ s₁ (Fin.ext hj.symm) hd.symm)
  · dsimp only [hbKey] at hv
    have ⟨_, hj, hd⟩ := pack3_inj (hb_z s₁) (hb_z s₂) (hbDistZ_lt kSel s₁) (hbDistZ_lt kSel s₂) hv
    exact congrArg HBipVert.z (hbDistZ_inj kSel (Fin.ext hj) hd)
  · dsimp only [hbKey] at hv
    split_ifs at hv with h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_z s₁) (hb_br1 p₂) (hbDistZ_lt kSel s₁) (hc_b b₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_z s₁) (hb_br3 p₂) (hbDistZ_lt kSel s₁) (hc_br3 p₂ b₂) hv; omega
  · dsimp only [hbKey] at hv
    split_ifs at hv with h1 h2 h2
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br1 p₁) (hb_uS o₂) (hc_b b₁) hc_0 hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br1 p₁) (hb_uNS o₂) (hc_b b₁) hc_0 hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br3 p₁) (hb_uS o₂) (hc_br3 p₁ b₁) hc_0 hv; omega
    · have ⟨_, hEq, _⟩ := pack3_inj (hb_br3 p₁) (hb_uNS o₂) (hc_br3 p₁ b₁) hc_0 hv; omega
  · dsimp only [hbKey] at hv
    split_ifs at hv with h1
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br1 p₁) (hb_w o₂) (hc_b b₁) (hbDistW_lt kSel o₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br3 p₁) (hb_w o₂) (hc_br3 p₁ b₁) (hbDistW_lt kSel o₂) hv; omega
  · dsimp only [hbKey] at hv
    split_ifs at hv with h1
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br1 p₁) (hb_z s₂) (hc_b b₁) (hbDistZ_lt kSel s₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br3 p₁) (hb_z s₂) (hc_br3 p₁ b₁) (hbDistZ_lt kSel s₂) hv; omega
  · dsimp only [hbKey] at hv
    split_ifs at hv with h1 h2 h2
    · have ⟨_, hp, hb⟩ := pack3_inj (hb_br1 p₁) (hb_br1 p₂) (hc_b b₁) (hc_b b₂) hv
      rw [rPair.injective (Fin.ext hp), Fin.ext hb]
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br1 p₁) (hb_br3 p₂) (hc_b b₁) (hc_br3 p₂ b₂) hv; omega
    · have ⟨h0, _, _⟩ := pack3_inj (hb_br3 p₁) (hb_br1 p₂) (hc_br3 p₁ b₁) (hc_b b₂) hv; omega
    · have ⟨_, hmin, hmax⟩ := pack3_inj (hb_br3 p₁) (hb_br3 p₂) (hc_br3 p₁ b₁) (hc_br3 p₂ b₂) hv
      have hb12 : b₁ = b₂ := Fin.ext (by have := b₁.2; have := b₂.2; omega)
      have hmin' : min (rOcc p₁.1.1).1 (rOcc p₁.1.2).1 = min (rOcc p₂.1.1).1 (rOcc p₂.1.2).1 := by omega
      have hmax' : max (rOcc p₁.1.1).1 (rOcc p₁.1.2).1 = max (rOcc p₂.1.1).1 (rOcc p₂.1.2).1 := by omega
      have hp_eq : p₁ = p₂ := by
        rcases p₁ with ⟨⟨a₁, c₁⟩, hlt₁, hcomp₁⟩
        rcases p₂ with ⟨⟨a₂, c₂⟩, hlt₂, hcomp₂⟩
        dsimp only at hmin' hmax'
        apply Subtype.ext
        dsimp only
        have hcases : ((rOcc a₁).1 = (rOcc a₂).1 ∧ (rOcc c₁).1 = (rOcc c₂).1) ∨
            ((rOcc a₁).1 = (rOcc c₂).1 ∧ (rOcc c₁).1 = (rOcc a₂).1) := by omega
        rcases hcases with ⟨ha, hc⟩ | ⟨ha, hc⟩
        · exact Prod.ext (rOcc.injective (Fin.ext ha)) (rOcc.injective (Fin.ext hc))
        · exfalso
          have ha' := rOcc.injective (Fin.ext ha)
          have hc' := rOcc.injective (Fin.ext hc)
          subst ha'; subst hc'
          exact Occ.lt_asymm hlt₁ hlt₂
      rw [hp_eq, hb12]

private lemma hbKey_card_pred_w_odd {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)))
    (o : Occ Φ) :
    Odd (Finset.univ.filter fun x : HBipVert Φ =>
      (HBipGraph Φ).Adj x (.w o) ∧ hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.w o)).card := by
  have hb_uS : ∀ o : Occ Φ, (rOcc o).1 < hbKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hbKeyB; omega
  have hb_uNS : ∀ o : Occ Φ, 2 * (rOcc o).1 < hbKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hbKeyB; omega
  have hb_w : ∀ o : Occ Φ, o.1.1 < hbKeyB Φ := fun o => by
    have := o.1.2; unfold hbKeyB; omega
  have hb_z : ∀ s : Subdiv Φ, s.1.1 < hbKeyB Φ := fun s => by
    have := s.1.2; unfold hbKeyB; omega
  have hc_0 : (0 : ℕ) < hbKeyC Φ := by unfold hbKeyC; omega
  by_cases hsel : o.2 = kSel o.1
  · have hsing : (Finset.univ.filter fun x : HBipVert Φ =>
        (HBipGraph Φ).Adj x (.w o) ∧ hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.w o)) =
        {HBipVert.u o} := by
      ext x; rcases x with o' | o' | s | ⟨p, b⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          HBipVert.u.injEq]
        simp only [HBipGraph]
        constructor
        · rintro ⟨h, _⟩; exact h
        · rintro h; rw [h]; refine ⟨rfl, ?_⟩
          dsimp only [hbKey]
          rw [if_pos hsel, pack3_lt_iff (hb_uS o) (hb_w o) hc_0 (hbDistW_lt kSel o)]; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          reduceCtorEq, iff_false, not_and]
        exact fun h _ => False.elim h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          reduceCtorEq, iff_false, not_and]
        simp only [HBipGraph]
        rintro ⟨hj, hstep⟩ hlt
        dsimp only [hbKey] at hlt
        rw [pack3_lt_iff (hb_z s) (hb_w o) (hbDistZ_lt kSel s) (hbDistW_lt kSel o)] at hlt
        have hjeq : s.1.1 = o.1.1 := congrArg Fin.val hj.symm
        have hd : hbDistZ kSel s < hbDistW kSel o := by omega
        rcases s with ⟨js, rs⟩
        dsimp only [hbDistZ, hbDistW] at hj hstep hd
        subst hj
        rw [hsel] at hd
        split_ifs at hd <;> omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          reduceCtorEq, iff_false, not_and]
        exact fun h _ => False.elim h
    rw [hsing, Finset.card_singleton]; exact ⟨0, rfl⟩
  · by_cases hlt_k : o.2.1 < (kSel o.1).1
    · let sPar : Subdiv Φ := ⟨o.1, ⟨o.2.1, by have := (kSel o.1).2; omega⟩⟩
      have hsing : (Finset.univ.filter fun x : HBipVert Φ =>
          (HBipGraph Φ).Adj x (.w o) ∧ hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.w o)) =
          {HBipVert.z sPar} := by
        ext x; rcases x with o' | o' | s | ⟨p, b⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          simp only [HBipGraph]
          rintro h hlt; subst h
          dsimp only [hbKey] at hlt
          rw [if_neg hsel, pack3_lt_iff (hb_uNS o') (hb_w o') hc_0 (hbDistW_lt kSel o')] at hlt; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          exact fun h _ => False.elim h
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            HBipVert.z.injEq]
          simp only [HBipGraph]
          constructor
          · rintro ⟨⟨hj, hstep⟩, hlt⟩
            dsimp only [hbKey] at hlt
            rw [pack3_lt_iff (hb_z s) (hb_w o) (hbDistZ_lt kSel s) (hbDistW_lt kSel o)] at hlt
            have hjeq : s.1.1 = o.1.1 := congrArg Fin.val hj.symm
            have hd : hbDistZ kSel s < hbDistW kSel o := by omega
            rcases s with ⟨js, rs⟩
            dsimp only [hbDistZ, hbDistW] at hj hstep hd
            subst hj
            have hr : rs.1 = o.2.1 := by split_ifs at hd <;> omega
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
          · rintro rfl
            refine ⟨⟨rfl, Or.inl rfl⟩, ?_⟩
            dsimp only [hbKey]
            rw [pack3_lt_iff (hb_z sPar) (hb_w o) (hbDistZ_lt kSel sPar) (hbDistW_lt kSel o)]
            right; right; refine ⟨rfl, rfl, ?_⟩
            dsimp only [hbDistZ, hbDistW, sPar]; split_ifs <;> omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          exact fun h _ => False.elim h
      rw [hsing, Finset.card_singleton]; exact ⟨0, rfl⟩
    · have hgt_k : (kSel o.1).1 < o.2.1 := by
        have hne : o.2.1 ≠ (kSel o.1).1 := fun h => hsel (Fin.ext h)
        omega
      let sPar : Subdiv Φ := ⟨o.1, ⟨o.2.1 - 1, by have := o.2.2; omega⟩⟩
      have hsing : (Finset.univ.filter fun x : HBipVert Φ =>
          (HBipGraph Φ).Adj x (.w o) ∧ hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.w o)) =
          {HBipVert.z sPar} := by
        ext x; rcases x with o' | o' | s | ⟨p, b⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          simp only [HBipGraph]
          rintro h hlt; subst h
          dsimp only [hbKey] at hlt
          rw [if_neg hsel, pack3_lt_iff (hb_uNS o') (hb_w o') hc_0 (hbDistW_lt kSel o')] at hlt; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          exact fun h _ => False.elim h
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            HBipVert.z.injEq]
          simp only [HBipGraph]
          constructor
          · rintro ⟨⟨hj, hstep⟩, hlt⟩
            dsimp only [hbKey] at hlt
            rw [pack3_lt_iff (hb_z s) (hb_w o) (hbDistZ_lt kSel s) (hbDistW_lt kSel o)] at hlt
            have hjeq : s.1.1 = o.1.1 := congrArg Fin.val hj.symm
            have hd : hbDistZ kSel s < hbDistW kSel o := by omega
            rcases s with ⟨js, rs⟩
            dsimp only [hbDistZ, hbDistW] at hj hstep hd
            subst hj
            have hr : rs.1 = o.2.1 - 1 := by split_ifs at hd <;> omega
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
          · rintro rfl
            refine ⟨⟨rfl, Or.inr (by dsimp only [sPar]; omega)⟩, ?_⟩
            dsimp only [hbKey]
            rw [pack3_lt_iff (hb_z sPar) (hb_w o) (hbDistZ_lt kSel sPar) (hbDistW_lt kSel o)]
            right; right; refine ⟨rfl, rfl, ?_⟩
            dsimp only [hbDistZ, hbDistW, sPar]; split_ifs <;> omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            reduceCtorEq, iff_false, not_and]
          exact fun h _ => False.elim h
      rw [hsing, Finset.card_singleton]; exact ⟨0, rfl⟩

private lemma hbKey_card_pred_z_odd {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)))
    (s : Subdiv Φ) :
    Odd (Finset.univ.filter fun x : HBipVert Φ =>
      (HBipGraph Φ).Adj x (.z s) ∧ hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.z s)).card := by
  have hb_w : ∀ o : Occ Φ, o.1.1 < hbKeyB Φ := fun o => by
    have := o.1.2; unfold hbKeyB; omega
  have hb_z : ∀ s : Subdiv Φ, s.1.1 < hbKeyB Φ := fun s => by
    have := s.1.2; unfold hbKeyB; omega
  let oL : Occ Φ := ⟨s.1, ⟨s.2.1, by have := s.2.2; omega⟩⟩
  let oR : Occ Φ := ⟨s.1, ⟨s.2.1 + 1, by have := s.2.2; omega⟩⟩
  have hneLR : HBipVert.w oL ≠ HBipVert.w oR := by
    intro h
    have := HBipVert.w.inj h
    have : oL.2.1 = oR.2.1 := by rw [this]
    dsimp only [oL, oR] at this; omega
  have h2 : (Finset.univ.filter fun x : HBipVert Φ =>
      (HBipGraph Φ).Adj x (.z s) ∧ hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.z s)).card =
      (if hbKey kSel rOcc rPair (.w oL) < hbKey kSel rOcc rPair (.z s) then 1 else 0) +
      (if hbKey kSel rOcc rPair (.w oR) < hbKey kSel rOcc rPair (.z s) then 1 else 0) :=
    card_filter_two (P := fun x => (HBipGraph Φ).Adj x (.z s)) hneLR (HBipGraph_adj_z_iff Φ s) _
  rw [h2]
  have hltL : hbKey kSel rOcc rPair (.w oL) < hbKey kSel rOcc rPair (.z s) ↔
      ¬ s.2.1 < (kSel s.1).1 := by
    dsimp only [hbKey]
    rw [pack3_lt_iff (hb_w oL) (hb_z s) (hbDistW_lt kSel oL) (hbDistZ_lt kSel s)]
    dsimp only [hbDistW, hbDistZ, oL]
    split_ifs <;> omega
  have hltR : hbKey kSel rOcc rPair (.w oR) < hbKey kSel rOcc rPair (.z s) ↔
      s.2.1 < (kSel s.1).1 := by
    dsimp only [hbKey]
    rw [pack3_lt_iff (hb_w oR) (hb_z s) (hbDistW_lt kSel oR) (hbDistZ_lt kSel s)]
    dsimp only [hbDistW, hbDistZ, oR]
    split_ifs <;> omega
  by_cases hsk : s.2.1 < (kSel s.1).1
  · rw [if_neg (by rw [hltL]; exact not_not.mpr hsk), if_pos (hltR.mpr hsk)]; exact ⟨0, rfl⟩
  · rw [if_pos (hltL.mpr hsk), if_neg (by rw [hltR]; exact hsk)]; exact ⟨0, rfl⟩

private lemma hbKey_card_pred_br_odd {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (hS_no_comp : ∀ o₁ o₂ : Occ Φ, o₁.2 = kSel o₁.1 → o₂.2 = kSel o₂.1 →
      ¬ Literal.complementary o₁.lit o₂.lit)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)))
    (p : CompPair Φ) (b : Fin 2) :
    Odd (Finset.univ.filter fun x : HBipVert Φ =>
      (HBipGraph Φ).Adj x (.br p b) ∧
        hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.br p b)).card := by
  have hb_uS : ∀ o : Occ Φ, (rOcc o).1 < hbKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hbKeyB; omega
  have hb_uNS : ∀ o : Occ Φ, 2 * (rOcc o).1 < hbKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hbKeyB; omega
  have hb_br1 : ∀ p : CompPair Φ, (rPair p).1 < hbKeyB Φ := fun p => by
    have := (rPair p).2; unfold hbKeyB; omega
  have hb_br3 : ∀ p : CompPair Φ, 2 * min (rOcc p.1.1).1 (rOcc p.1.2).1 + 1 < hbKeyB Φ := fun p => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; unfold hbKeyB; omega
  have hc_0 : (0 : ℕ) < hbKeyC Φ := by unfold hbKeyC; omega
  have hc_b : ∀ b : Fin 2, b.1 < hbKeyC Φ := fun b => by have := b.2; unfold hbKeyC; omega
  have hc_br3 : ∀ (p : CompPair Φ) (b : Fin 2),
      2 * max (rOcc p.1.1).1 (rOcc p.1.2).1 + b.1 < hbKeyC Φ := fun p b => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; have := b.2; unfold hbKeyC; omega
  have hne12 : HBipVert.u p.1.1 ≠ HBipVert.u p.1.2 := fun h =>
    Occ.lt_irrefl p.1.1 (by have h' := p.2.1; rw [← HBipVert.u.inj h] at h'; exact h')
  have h2 : (Finset.univ.filter fun x : HBipVert Φ =>
      (HBipGraph Φ).Adj x (.br p b) ∧
        hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.br p b)).card =
      (if hbKey kSel rOcc rPair (.u p.1.1) < hbKey kSel rOcc rPair (.br p b) then 1 else 0) +
      (if hbKey kSel rOcc rPair (.u p.1.2) < hbKey kSel rOcc rPair (.br p b) then 1 else 0) :=
    card_filter_two (P := fun x => (HBipGraph Φ).Adj x (.br p b)) hne12
      (HBipGraph_adj_br_iff Φ p b) _
  rw [h2]
  by_cases h1 : p.1.1.2 = kSel p.1.1.1
  · have h2n : ¬ p.1.2.2 = kSel p.1.2.1 := fun h2 => hS_no_comp p.1.1 p.1.2 h1 h2 p.2.2
    have hlt1 : hbKey kSel rOcc rPair (.u p.1.1) < hbKey kSel rOcc rPair (.br p b) := by
      dsimp only [hbKey]
      rw [if_pos h1, if_pos (Or.inl h1), pack3_lt_iff (hb_uS p.1.1) (hb_br1 p) hc_0 (hc_b b)]; omega
    have hlt2 : ¬ hbKey kSel rOcc rPair (.u p.1.2) < hbKey kSel rOcc rPair (.br p b) := by
      dsimp only [hbKey]
      rw [if_neg h2n, if_pos (Or.inl h1), pack3_lt_iff (hb_uNS p.1.2) (hb_br1 p) hc_0 (hc_b b)]; omega
    rw [if_pos hlt1, if_neg hlt2]; exact ⟨0, rfl⟩
  · by_cases h2s : p.1.2.2 = kSel p.1.2.1
    · have hlt1 : ¬ hbKey kSel rOcc rPair (.u p.1.1) < hbKey kSel rOcc rPair (.br p b) := by
        dsimp only [hbKey]
        rw [if_neg h1, if_pos (Or.inr h2s), pack3_lt_iff (hb_uNS p.1.1) (hb_br1 p) hc_0 (hc_b b)]; omega
      have hlt2 : hbKey kSel rOcc rPair (.u p.1.2) < hbKey kSel rOcc rPair (.br p b) := by
        dsimp only [hbKey]
        rw [if_pos h2s, if_pos (Or.inr h2s), pack3_lt_iff (hb_uS p.1.2) (hb_br1 p) hc_0 (hc_b b)]; omega
      rw [if_neg hlt1, if_pos hlt2]; exact ⟨0, rfl⟩
    · have hneither : ¬ (p.1.1.2 = kSel p.1.1.1 ∨ p.1.2.2 = kSel p.1.2.1) := by tauto
      have hne_r : (rOcc p.1.1).1 ≠ (rOcc p.1.2).1 := fun h =>
        hne12 (congrArg HBipVert.u (rOcc.injective (Fin.ext h)))
      have hlt1 : hbKey kSel rOcc rPair (.u p.1.1) < hbKey kSel rOcc rPair (.br p b) ↔
          (rOcc p.1.1).1 < (rOcc p.1.2).1 := by
        dsimp only [hbKey]
        rw [if_neg h1, if_neg hneither, pack3_lt_iff (hb_uNS p.1.1) (hb_br3 p) hc_0 (hc_br3 p b)]; omega
      have hlt2 : hbKey kSel rOcc rPair (.u p.1.2) < hbKey kSel rOcc rPair (.br p b) ↔
          (rOcc p.1.2).1 < (rOcc p.1.1).1 := by
        dsimp only [hbKey]
        rw [if_neg h2s, if_neg hneither, pack3_lt_iff (hb_uNS p.1.2) (hb_br3 p) hc_0 (hc_br3 p b)]; omega
      by_cases hr : (rOcc p.1.1).1 < (rOcc p.1.2).1
      · rw [if_pos (hlt1.mpr hr), if_neg (by rw [hlt2]; omega)]; exact ⟨0, rfl⟩
      · rw [if_neg (by rw [hlt1]; omega), if_pos (hlt2.mpr (by omega))]; exact ⟨0, rfl⟩

private lemma hbKey_card_pred_u_ok {Φ : CNF}
    (kSel : ∀ j : Fin Φ.clauses.length, Fin (Φ.clauses[j]).length)
    (rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)))
    (rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)))
    (o : Occ Φ) :
    (Finset.univ.filter fun x : HBipVert Φ =>
      (HBipGraph Φ).Adj x (.u o) ∧ hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.u o)).card = 0 ∨
    Odd (Finset.univ.filter fun x : HBipVert Φ =>
      (HBipGraph Φ).Adj x (.u o) ∧ hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.u o)).card := by
  have hb_uS : ∀ o : Occ Φ, (rOcc o).1 < hbKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hbKeyB; omega
  have hb_uNS : ∀ o : Occ Φ, 2 * (rOcc o).1 < hbKeyB Φ := fun o => by
    have := (rOcc o).2; unfold hbKeyB; omega
  have hb_w : ∀ o : Occ Φ, o.1.1 < hbKeyB Φ := fun o => by
    have := o.1.2; unfold hbKeyB; omega
  have hb_br1 : ∀ p : CompPair Φ, (rPair p).1 < hbKeyB Φ := fun p => by
    have := (rPair p).2; unfold hbKeyB; omega
  have hb_br3 : ∀ p : CompPair Φ, 2 * min (rOcc p.1.1).1 (rOcc p.1.2).1 + 1 < hbKeyB Φ := fun p => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; unfold hbKeyB; omega
  have hc_0 : (0 : ℕ) < hbKeyC Φ := by unfold hbKeyC; omega
  have hc_b : ∀ b : Fin 2, b.1 < hbKeyC Φ := fun b => by have := b.2; unfold hbKeyC; omega
  have hc_br3 : ∀ (p : CompPair Φ) (b : Fin 2),
      2 * max (rOcc p.1.1).1 (rOcc p.1.2).1 + b.1 < hbKeyC Φ := fun p b => by
    have := (rOcc p.1.1).2; have := (rOcc p.1.2).2; have := b.2; unfold hbKeyC; omega
  by_cases hsel : o.2 = kSel o.1
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro (o' | o' | s | ⟨p, b⟩) _ ⟨hadj, hlt⟩
    · exact hadj
    · dsimp only [hbKey] at hlt
      rw [if_pos hsel, pack3_lt_iff (hb_w o') (hb_uS o) (hbDistW_lt kSel o') hc_0] at hlt; omega
    · exact hadj
    · dsimp only [hbKey] at hlt
      rw [if_pos hsel] at hlt
      split_ifs at hlt with hp
      · rw [pack3_lt_iff (hb_br1 p) (hb_uS o) (hc_b b) hc_0] at hlt; omega
      · rw [pack3_lt_iff (hb_br3 p) (hb_uS o) (hc_br3 p b) hc_0] at hlt; omega
  · right
    let Pset : Finset (CompPair Φ) := Finset.univ.filter fun p : CompPair Φ =>
      (o = p.1.1 ∨ o = p.1.2) ∧ hbKey kSel rOcc rPair (.br p 0) < hbKey kSel rOcc rPair (.u o)
    have hsame_b : ∀ (p : CompPair Φ) (b : Fin 2),
        (o = p.1.1 ∨ o = p.1.2) →
        (hbKey kSel rOcc rPair (.br p b) < hbKey kSel rOcc rPair (.u o) ↔
         hbKey kSel rOcc rPair (.br p 0) < hbKey kSel rOcc rPair (.u o)) := by
      intro p b _
      dsimp only [hbKey]; rw [if_neg hsel]
      split_ifs with hp
      · rw [pack3_lt_iff (hb_br1 p) (hb_uNS o) (hc_b b) hc_0,
            pack3_lt_iff (hb_br1 p) (hb_uNS o) (hc_b 0) hc_0]; omega
      · rw [pack3_lt_iff (hb_br3 p) (hb_uNS o) (hc_br3 p b) hc_0,
            pack3_lt_iff (hb_br3 p) (hb_uNS o) (hc_br3 p 0) hc_0]; omega
    have hsplit : (Finset.univ.filter fun x : HBipVert Φ =>
        (HBipGraph Φ).Adj x (.u o) ∧ hbKey kSel rOcc rPair x < hbKey kSel rOcc rPair (.u o)) =
        {HBipVert.w o} ∪
        (Pset ×ˢ (Finset.univ : Finset (Fin 2))).map
          ⟨fun pb => HBipVert.br pb.1 pb.2, fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by simpa using h⟩ := by
      ext x; rcases x with o' | o' | s | ⟨p, b⟩
      · constructor
        · intro h; exact False.elim (Finset.mem_filter.mp h).2.1
        · intro h
          rcases Finset.mem_union.mp h with h | h
          · cases Finset.mem_singleton.mp h
          · rcases Finset.mem_map.mp h with ⟨⟨_, _⟩, _, h⟩; cases h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, HBipVert.w.injEq, Finset.mem_map, Finset.mem_product,
          reduceCtorEq, and_false, exists_false, or_false]
        simp only [HBipGraph]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; refine ⟨rfl, ?_⟩
          dsimp only [hbKey]
          rw [if_neg hsel, pack3_lt_iff (hb_w _) (hb_uNS _) (hbDistW_lt kSel _) hc_0]; omega
      · constructor
        · intro h; exact False.elim (Finset.mem_filter.mp h).2.1
        · intro h
          rcases Finset.mem_union.mp h with h | h
          · cases Finset.mem_singleton.mp h
          · rcases Finset.mem_map.mp h with ⟨⟨_, _⟩, _, h⟩; cases h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, reduceCtorEq, false_or, Finset.mem_map, Finset.mem_product,
          Prod.exists, Pset]
        simp only [HBipGraph]
        constructor
        · rintro ⟨hinc, hlt⟩
          exact ⟨p, b, ⟨⟨hinc, (hsame_b p b hinc).mp hlt⟩, trivial⟩, rfl⟩
        · rintro ⟨p', b', ⟨⟨hinc, hlt⟩, _⟩, heq⟩
          rcases HBipVert.br.inj heq with ⟨rfl, rfl⟩
          exact ⟨hinc, (hsame_b _ _ hinc).mpr hlt⟩
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_singleton, Finset.card_map,
        Finset.card_product, Finset.card_univ, Fintype.card_fin]
    · exact ⟨Pset.card, by ring⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_singleton] at hx1
      subst hx1; simp at hx2

private lemma satisfiable_to_hasTaggedTypeAOrder_HBipGraph (Φ : CNF) :
    Satisfiable Φ → HasTaggedTypeAOrder (HBipGraph Φ) (HBipTagged Φ) := by
  rintro ⟨α, hα⟩
  have hchoose : ∀ j : Fin Φ.clauses.length,
      ∃ k : Fin (Φ.clauses[j]).length, ((Φ.clauses[j])[k]).eval α = true := by
    intro j
    rcases hα (Φ.clauses[j]) (List.getElem_mem j.2) with ⟨l, hl, hev⟩
    rcases List.mem_iff_getElem.mp hl with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, hev⟩
  choose kSel hkSel using hchoose
  have hS_no_comp : ∀ o₁ o₂ : Occ Φ, o₁.2 = kSel o₁.1 → o₂.2 = kSel o₂.1 →
      ¬ Literal.complementary o₁.lit o₂.lit := by
    rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h1 h2 hcomp
    dsimp only at h1 h2
    subst h1; subst h2
    exact Literal.eval_complementary_ne α hcomp ((hkSel j₁).trans (hkSel j₂).symm)
  let rOcc : Occ Φ ≃ Fin (Fintype.card (Occ Φ)) := Fintype.equivFin (Occ Φ)
  let rPair : CompPair Φ ≃ Fin (Fintype.card (CompPair Φ)) := Fintype.equivFin (CompPair Φ)
  obtain ⟨π, hπ⟩ := exists_equiv_fin_of_injective (hbKey kSel rOcc rPair)
    (hbKey_injective kSel rOcc rPair)
  refine ⟨π, ?_, ?_⟩
  · rintro (o | o | s | ⟨p, b⟩) hv
    · exact False.elim hv
    · rw [dMinus_eq_card_filter_of_order hπ]
      exact hbKey_card_pred_w_odd kSel rOcc rPair o
    · rw [dMinus_eq_card_filter_of_order hπ]
      exact hbKey_card_pred_z_odd kSel rOcc rPair s
    · rw [dMinus_eq_card_filter_of_order hπ]
      exact hbKey_card_pred_br_odd kSel hS_no_comp rOcc rPair p b
  · rintro (o | o | s | ⟨p, b⟩) hv
    · rw [dMinus_eq_card_filter_of_order hπ]
      exact hbKey_card_pred_u_ok kSel rOcc rPair o
    · exact False.elim (hv trivial)
    · exact False.elim (hv trivial)
    · exact False.elim (hv trivial)

private lemma hasTaggedTypeAOrder_HBipGraph_to_satisfiable (Φ : CNF) :
    HasTaggedTypeAOrder (HBipGraph Φ) (HBipTagged Φ) → Satisfiable Φ := by
  rintro ⟨π, hR, hNR⟩
  let S : Occ Φ → Prop := fun o => π (.u o) < π (.w o)
  have hclause : ∀ j : Fin Φ.clauses.length, ∃ k : Fin (Φ.clauses[j]).length, S ⟨j, k⟩ := by
    intro j
    have hne : 0 < (Φ.clauses[j]).length :=
      List.length_pos_iff.mpr (Φ.nonempty_clauses _ (List.getElem_mem j.2))
    let Wj : Finset (HBipVert Φ) := Finset.univ.filter fun v => match v with
      | .w o => o.1 = j
      | .z s => s.1 = j
      | _ => False
    have hWj_ne : Wj.Nonempty :=
      ⟨.w ⟨j, ⟨0, hne⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have ⟨ymin, hymin_mem, hymin⟩ := Finset.exists_min_image Wj (fun v => (π v).1) hWj_ne
    simp only [Wj, Finset.mem_filter, Finset.mem_univ, true_and] at hymin_mem
    rcases ymin with o | o | s | ⟨p, b⟩
    · exact False.elim hymin_mem
    · rcases o with ⟨j', k'⟩
      dsimp only at hymin_mem; subst hymin_mem
      refine ⟨k', ?_⟩
      have hodd := hR (.w ⟨j', k'⟩) trivial
      have hpos : 0 < dMinus (HBipGraph Φ) π (.w ⟨j', k'⟩) := by
        rcases hodd with ⟨m, hm⟩; omega
      rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with o' | o' | s' | ⟨p', b'⟩
      · simp only [HBipGraph] at hx; rcases hx with ⟨rfl, hlt⟩; exact hlt
      · exact False.elim hx.1
      · exfalso
        simp only [HBipGraph] at hx
        have hmem : HBipVert.z s' ∈ Wj :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1.1.symm⟩
        exact not_lt_of_ge (hymin _ hmem) hx.2
      · exact False.elim hx.1
    · exfalso
      have hodd := hR (.z s) trivial
      have hpos : 0 < dMinus (HBipGraph Φ) π (.z s) := by
        rcases hodd with ⟨m, hm⟩; omega
      rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases x with o' | o' | s' | ⟨p', b'⟩
      · exact False.elim hx.1
      · simp only [HBipGraph] at hx
        have hmem : HBipVert.w o' ∈ Wj :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1.1.trans hymin_mem⟩
        exact not_lt_of_ge (hymin _ hmem) hx.2
      · exact False.elim hx.1
      · exact False.elim hx.1
    · exact False.elim hymin_mem
  have hbridge : ∀ (p : CompPair Φ) (b : Fin 2),
      (π (.br p b) < π (.u p.1.1) ↔ π (.u p.1.2) < π (.u p.1.1)) ∧
      (π (.br p b) < π (.u p.1.2) ↔ π (.u p.1.1) < π (.u p.1.2)) := by
    intro p b
    have hodd := hR (.br p b) trivial
    have hne12 : HBipVert.u p.1.1 ≠ HBipVert.u p.1.2 := fun h =>
      Occ.lt_irrefl p.1.1 (by have h' := p.2.1; rw [← HBipVert.u.inj h] at h'; exact h')
    have hdm : dMinus (HBipGraph Φ) π (.br p b) =
        (if π (.u p.1.1) < π (.br p b) then 1 else 0) +
        (if π (.u p.1.2) < π (.br p b) then 1 else 0) := by
      unfold dMinus
      exact card_filter_two (P := fun x => (HBipGraph Φ).Adj x (.br p b)) hne12
        (HBipGraph_adj_br_iff Φ p b) _
    rw [hdm] at hodd
    have hne_1b : (π (.u p.1.1)).1 ≠ (π (.br p b)).1 :=
      fun h => by have := π.injective (Fin.ext h); cases this
    have hne_2b : (π (.u p.1.2)).1 ≠ (π (.br p b)).1 :=
      fun h => by have := π.injective (Fin.ext h); cases this
    have hne_12 : (π (.u p.1.1)).1 ≠ (π (.u p.1.2)).1 :=
      fun h => hne12 (π.injective (Fin.ext h))
    simp only [Fin.lt_def] at hodd ⊢
    split_ifs at hodd <;> rcases hodd with ⟨m, hm⟩ <;> omega
  have hcons : ∀ o₁ o₂ : Occ Φ, S o₁ → S o₂ → ¬ Literal.complementary o₁.lit o₂.lit := by
    intro o₁ o₂ hS1 hS2 hcomp
    have hne : o₁ ≠ o₂ := fun h => hcomp.2 (by rw [h])
    wlog hlt : π (.u o₁) < π (.u o₂) generalizing o₁ o₂
    · exact this o₂ o₁ hS2 hS1 ⟨hcomp.1.symm, hcomp.2.symm⟩ hne.symm
        (lt_of_le_of_ne (not_lt.mp hlt) (π.injective.ne (fun h => hne (HBipVert.u.inj h))).symm)
    let Ppre : Finset (CompPair Φ) := Finset.univ.filter fun p : CompPair Φ =>
      (o₂ = p.1.1 ∧ π (.u p.1.2) < π (.u o₂)) ∨ (o₂ = p.1.2 ∧ π (.u p.1.1) < π (.u o₂))
    have hdm_eq : dMinus (HBipGraph Φ) π (.u o₂) = 2 * Ppre.card := by
      unfold dMinus
      have hset : (Finset.univ.filter fun x : HBipVert Φ =>
          (HBipGraph Φ).Adj x (.u o₂) ∧ π x < π (.u o₂)) =
          (Ppre ×ˢ (Finset.univ : Finset (Fin 2))).map
            ⟨fun pb => HBipVert.br pb.1 pb.2, fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by simpa using h⟩ := by
        ext x; rcases x with o' | o' | s | ⟨p, b⟩
        · constructor
          · intro h; exact False.elim (Finset.mem_filter.mp h).2.1
          · intro h
            rcases Finset.mem_map.mp h with ⟨⟨_, _⟩, _, h⟩; cases h
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_product, reduceCtorEq, and_false, exists_false, iff_false, not_and]
          simp only [HBipGraph]
          rintro rfl hltw; exact lt_asymm hS2 hltw
        · constructor
          · intro h; exact False.elim (Finset.mem_filter.mp h).2.1
          · intro h
            rcases Finset.mem_map.mp h with ⟨⟨_, _⟩, _, h⟩; cases h
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_product, Prod.exists, Ppre]
          simp only [HBipGraph]
          constructor
          · rintro ⟨hinc, hltb⟩
            refine ⟨p, b, ⟨?_, trivial⟩, rfl⟩
            rcases hinc with rfl | rfl
            · exact Or.inl ⟨rfl, (hbridge p b).1.mp hltb⟩
            · exact Or.inr ⟨rfl, (hbridge p b).2.mp hltb⟩
          · rintro ⟨p', b', ⟨hmem, _⟩, heq⟩
            rcases HBipVert.br.inj heq with ⟨rfl, rfl⟩
            rcases hmem with ⟨rfl, hlt'⟩ | ⟨rfl, hlt'⟩
            · exact ⟨Or.inl rfl, (hbridge _ _).1.mpr hlt'⟩
            · exact ⟨Or.inr rfl, (hbridge _ _).2.mpr hlt'⟩
      rw [hset, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Nat.mul_comm]
    have hpos : 0 < Ppre.card := by
      rcases Occ.lt_or_gt_of_ne hne with hord | hord
      · exact Finset.card_pos.mpr ⟨⟨(o₁, o₂), hord, hcomp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, hlt⟩⟩⟩
      · exact Finset.card_pos.mpr ⟨⟨(o₂, o₁), hord, ⟨hcomp.1.symm, hcomp.2.symm⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, hlt⟩⟩⟩
    have hA := hNR (.u o₂) (by simp [HBipTagged])
    rw [hdm_eq] at hA
    rcases hA with h0 | ⟨m, hm⟩ <;> omega
  let α : ℕ → Bool := fun x => decide (∃ o : Occ Φ, S o ∧ o.lit = ⟨x, true⟩)
  refine ⟨α, fun c hc => ?_⟩
  rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
  rcases hclause ⟨j, hj⟩ with ⟨k, hS⟩
  refine ⟨(Φ.clauses[j])[k], List.getElem_mem k.2, ?_⟩
  let o : Occ Φ := ⟨⟨j, hj⟩, k⟩
  change o.lit.eval α = true
  unfold Literal.eval
  dsimp only [α]
  cases hp : o.lit.pos
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨o', hS', ho'⟩
    have hcomp : Literal.complementary o.lit o'.lit := by
      rw [ho']; exact ⟨rfl, by simp [hp]⟩
    exact hcons o o' hS hS' hcomp
  · simp only [↓reduceIte, decide_eq_true_eq]
    refine ⟨o, hS, ?_⟩
    cases hlit : o.lit with | mk v p =>
    simp only [hlit] at hp
    subst hp; rfl

/-- Forward + backward characterization for the bipartite tagged graph `(H_bip(Φ), R)`. -/
theorem satisfiable_iff_hasTaggedTypeAOrder_HBipGraph (Φ : CNF) :
    Satisfiable Φ ↔ HasTaggedTypeAOrder (HBipGraph Φ) (HBipTagged Φ) :=
  ⟨satisfiable_to_hasTaggedTypeAOrder_HBipGraph Φ, hasTaggedTypeAOrder_HBipGraph_to_satisfiable Φ⟩

/-- **Main Reduction Theorem 1 (Type-A and Type-B simultaneous reduction from arbitrary CNF):**
For any CNF formula `Φ` with nonempty clauses, `GTypeBGraph Φ` satisfies:
`Satisfiable Φ ↔ HasTypeAOrder (GTypeBGraph Φ)` and `Satisfiable Φ ↔ HasTypeBOrder (GTypeBGraph Φ)`. -/
theorem satisfiable_iff_hasTypeAOrder_and_hasTypeBOrder (Φ : CNF) :
    (Satisfiable Φ ↔ HasTypeAOrder (GTypeBGraph Φ)) ∧
    (Satisfiable Φ ↔ HasTypeBOrder (GTypeBGraph Φ)) := by
  refine ⟨?_, ?_⟩
  · rw [satisfiable_iff_hasTaggedTypeAOrder_HGraph, ← hasTypeAOrder_pendantK4_iff]; rfl
  · rw [satisfiable_iff_hasTaggedTypeAOrder_HGraph,
        ← hasTypeBOrder_pendantK4_iff (HGraph Φ) (HTagged Φ) (odd_degree_HGraph_untagged Φ)]; rfl

/-- **Main Reduction Theorem 2 (Bipartite Type-A reduction from arbitrary CNF):**
For any CNF formula `Φ` with nonempty clauses, `GBipTypeAGraph Φ` is bipartite and satisfies
`Satisfiable Φ ↔ HasTypeAOrder (GBipTypeAGraph Φ)`. -/
theorem satisfiable_iff_hasTypeAOrder_bip (Φ : CNF) :
    (Satisfiable Φ ↔ HasTypeAOrder (GBipTypeAGraph Φ)) ∧ IsBipartite (GBipTypeAGraph Φ) := by
  refine ⟨?_, isBipartite_GBipTypeAGraph Φ⟩
  rw [satisfiable_iff_hasTaggedTypeAOrder_HBipGraph, ← hasTypeAOrder_pendantC4_iff]; rfl

/-! ## Section 5: Polynomial Size Bounds, Linear Size Bounds, and Exact Degree Bounds (`Δ ≤ 5`, `Δ ≤ 6`) -/

lemma card_subdiv_le_totalLiterals (Φ : CNF) :
    Fintype.card (Subdiv Φ) ≤ totalLiterals Φ := by
  rw [← card_occ_eq_totalLiterals, Fintype.card_sigma, Fintype.card_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Fintype.card_fin]
  omega

lemma card_compPair_le_sq (Φ : CNF) :
    Fintype.card (CompPair Φ) ≤ (totalLiterals Φ) ^ 2 := by
  calc Fintype.card (CompPair Φ)
      ≤ Fintype.card (Occ Φ × Occ Φ) := Fintype.card_subtype_le _
    _ = Fintype.card (Occ Φ) * Fintype.card (Occ Φ) := Fintype.card_prod _ _
    _ = (totalLiterals Φ) ^ 2 := by rw [card_occ_eq_totalLiterals, sq]

lemma card_compPair_le_of_is21CNF (Φ : CNF) (h21 : Is21CNF Φ) :
    Fintype.card (CompPair Φ) ≤ totalLiterals Φ := by
  -- Double counting: each `p : CompPair Φ` is incident to 2 occurrences, and each `o : Occ Φ`
  -- is incident to at most 2 `CompPair`s.
  have hdouble : 2 * Fintype.card (CompPair Φ) =
      ∑ o : Occ Φ, (Finset.univ.filter fun p : CompPair Φ => o = p.1.1 ∨ o = p.1.2).card := by
    have hsum : ∀ p : CompPair Φ,
        (Finset.univ.filter fun o : Occ Φ => o = p.1.1 ∨ o = p.1.2).card = 2 := by
      intro p
      have hne : p.1.1 ≠ p.1.2 := fun h => Occ.lt_irrefl p.1.1 (h ▸ p.2.1)
      have hset : (Finset.univ.filter fun o : Occ Φ => o = p.1.1 ∨ o = p.1.2) = {p.1.1, p.1.2} := by
        ext o; simp
      rw [hset, Finset.card_pair hne]
    calc 2 * Fintype.card (CompPair Φ)
        = ∑ _p : CompPair Φ, 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ = ∑ p : CompPair Φ, (Finset.univ.filter fun o : Occ Φ => o = p.1.1 ∨ o = p.1.2).card :=
          Finset.sum_congr rfl fun p _ => (hsum p).symm
      _ = ∑ p : CompPair Φ, ∑ o : Occ Φ, if (o = p.1.1 ∨ o = p.1.2) then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
      _ = ∑ o : Occ Φ, ∑ p : CompPair Φ, if (o = p.1.1 ∨ o = p.1.2) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ o : Occ Φ, (Finset.univ.filter fun p : CompPair Φ => o = p.1.1 ∨ o = p.1.2).card := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [Finset.card_filter]
  have hle : ∑ o : Occ Φ, (Finset.univ.filter fun p : CompPair Φ => o = p.1.1 ∨ o = p.1.2).card ≤
      ∑ _o : Occ Φ, 2 := by
    refine Finset.sum_le_sum fun o _ => ?_
    rw [card_compPair_incident_eq_occCount]
    have hvar := h21.2 o.lit.var
    cases o.lit.pos <;> simp_all
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_occ_eq_totalLiterals] at hle
  omega

lemma card_HVert (Φ : CNF) :
    Fintype.card (HVert Φ) = 2 * totalLiterals Φ + 2 * Fintype.card (CompPair Φ) := by
  rw [Fintype.card_congr (HVert.equivSum Φ), Fintype.card_sum, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, card_occ_eq_totalLiterals]
  omega

lemma card_HTagged (Φ : CNF) :
    Fintype.card (HTagged Φ) = totalLiterals Φ + 2 * Fintype.card (CompPair Φ) := by
  let e : HTagged Φ ≃ Occ Φ ⊕ (CompPair Φ × Fin 2) :=
    { toFun := fun ⟨v, hv⟩ => match v, hv with
        | .u _, hv => False.elim hv
        | .w o, _ => .inl o
        | .br p b, _ => .inr (p, b)
      invFun := fun
        | .inl o => ⟨.w o, trivial⟩
        | .inr (p, b) => ⟨.br p b, trivial⟩
      left_inv := by rintro ⟨o | o | ⟨p, b⟩, hv⟩; exact False.elim hv; rfl; rfl
      right_inv := by rintro (o | ⟨p, b⟩) <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      card_occ_eq_totalLiterals]
  omega

lemma card_HBipVert (Φ : CNF) :
    Fintype.card (HBipVert Φ) =
      2 * totalLiterals Φ + Fintype.card (Subdiv Φ) + 2 * Fintype.card (CompPair Φ) := by
  rw [Fintype.card_congr (HBipVert.equivSum Φ), Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_occ_eq_totalLiterals]
  omega

lemma card_HBipTagged (Φ : CNF) :
    Fintype.card (HBipTagged Φ) =
      totalLiterals Φ + Fintype.card (Subdiv Φ) + 2 * Fintype.card (CompPair Φ) := by
  let e : HBipTagged Φ ≃ Occ Φ ⊕ Subdiv Φ ⊕ (CompPair Φ × Fin 2) :=
    { toFun := fun ⟨v, hv⟩ => match v, hv with
        | .u _, hv => False.elim hv
        | .w o, _ => .inl o
        | .z s, _ => .inr (.inl s)
        | .br p b, _ => .inr (.inr (p, b))
      invFun := fun
        | .inl o => ⟨.w o, trivial⟩
        | .inr (.inl s) => ⟨.z s, trivial⟩
        | .inr (.inr (p, b)) => ⟨.br p b, trivial⟩
      left_inv := by rintro ⟨o | o | s | ⟨p, b⟩, hv⟩; exact False.elim hv; rfl; rfl; rfl
      right_inv := by rintro (o | s | ⟨p, b⟩) <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, card_occ_eq_totalLiterals]
  omega

/-- Exact vertex count of `GTypeBGraph Φ`: `5 L + 8 |CompPair|`. -/
theorem card_GTypeBVert (Φ : CNF) :
    Fintype.card (GTypeBVert Φ) = 5 * totalLiterals Φ + 8 * Fintype.card (CompPair Φ) := by
  unfold GTypeBVert PendantK4V
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_HVert, card_HTagged]
  omega

/-- Exact vertex count of `GBipTypeAGraph Φ`: `5 L + 4 |Subdiv| + 8 |CompPair|`. -/
theorem card_GBipTypeAVert (Φ : CNF) :
    Fintype.card (GBipTypeAVert Φ) =
      5 * totalLiterals Φ + 4 * Fintype.card (Subdiv Φ) + 8 * Fintype.card (CompPair Φ) := by
  unfold GBipTypeAVert PendantC4V
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_HBipVert, card_HBipTagged]
  omega

/-- Polynomial vertex bound for `GTypeBGraph Φ` on arbitrary CNF. -/
theorem card_GTypeBVert_poly (Φ : CNF) :
    Fintype.card (GTypeBVert Φ) ≤ 5 * totalLiterals Φ + 8 * (totalLiterals Φ) ^ 2 := by
  rw [card_GTypeBVert]
  have := card_compPair_le_sq Φ
  omega

/-- Polynomial vertex bound for `GBipTypeAGraph Φ` on arbitrary CNF. -/
theorem card_GBipTypeAVert_poly (Φ : CNF) :
    Fintype.card (GBipTypeAVert Φ) ≤ 9 * totalLiterals Φ + 8 * (totalLiterals Φ) ^ 2 := by
  rw [card_GBipTypeAVert]
  have h1 := card_subdiv_le_totalLiterals Φ
  have h2 := card_compPair_le_sq Φ
  omega

/-- Linear vertex bound for `GTypeBGraph Φ` on `(2,1)`-CNF. -/
theorem card_GTypeBVert_linear (Φ : CNF) (h21 : Is21CNF Φ) :
    Fintype.card (GTypeBVert Φ) ≤ 13 * totalLiterals Φ := by
  rw [card_GTypeBVert]
  have := card_compPair_le_of_is21CNF Φ h21
  omega

/-- Linear vertex bound for `GBipTypeAGraph Φ` on `(2,1)`-CNF. -/
theorem card_GBipTypeAVert_linear (Φ : CNF) (h21 : Is21CNF Φ) :
    Fintype.card (GBipTypeAVert Φ) ≤ 17 * totalLiterals Φ := by
  rw [card_GBipTypeAVert]
  have h1 := card_subdiv_le_totalLiterals Φ
  have h2 := card_compPair_le_of_is21CNF Φ h21
  omega

/-- **Exact Maximum Degree Bound (`Δ ≤ 6`) for `GTypeBGraph Φ` on `(2,1)`-CNF.** -/
theorem degree_GTypeBGraph_le_six (Φ : CNF) (h21 : Is21CNF Φ) :
    ∀ v : GTypeBVert Φ, (GTypeBGraph Φ).degree v ≤ 6 := by
  rintro ((o | o | ⟨p, b⟩) | ⟨r, i⟩)
  · -- `inl (u o)`: untagged, degree = `1 + 2 * count ≤ 1 + 2 * 2 = 5 ≤ 6`.
    rw [GTypeBGraph, degree_pendantK4_inl, if_neg (by simp [HTagged]), add_zero,
        degree_HGraph_u, card_compPair_incident_eq_occCount]
    have hvar := h21.2 o.lit.var
    cases o.lit.pos <;> simp_all <;> omega
  · -- `inl (w o)`: tagged, `HGraph`-degree ≤ 3, plus 3 from `K_4` → ≤ 6.
    rw [GTypeBGraph, degree_pendantK4_inl, if_pos (by simp [HTagged])]
    have hdegW : (HGraph Φ).degree (.w o) ≤ 3 := by
      rw [SimpleGraph.degree]
      let K : Finset (Fin (Φ.clauses[o.1]).length) :=
        Finset.univ.filter fun k : Fin (Φ.clauses[o.1]).length =>
          o.2.1 + 1 = k.1 ∨ k.1 + 1 = o.2.1
      let emb : Fin (Φ.clauses[o.1]).length ↪ HVert Φ :=
        ⟨fun k => HVert.w ⟨o.1, k⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (HVert.w.inj h)).2⟩
      have hsub : (HGraph Φ).neighborFinset (.w o) ⊆ {HVert.u o} ∪ K.map emb := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        rcases x with o' | ⟨j', k'⟩ | ⟨p', b'⟩
        · simp only [HGraph] at hx; subst hx; simp
        · simp only [HGraph] at hx
          rcases hx with ⟨hj, hstep⟩
          subst hj
          apply Finset.mem_union_right
          rw [Finset.mem_map]
          exact ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩, rfl⟩
        · exact False.elim hx
      have hcard2 : K.card ≤ 2 := by
        have hsub2 : K.image Fin.val ⊆ {o.2.1 + 1, o.2.1 - 1} := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        calc K.card
            = (K.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ ({o.2.1 + 1, o.2.1 - 1} : Finset ℕ).card := Finset.card_le_card hsub2
          _ ≤ 2 := Finset.card_le_two
      calc ((HGraph Φ).neighborFinset (.w o)).card
          ≤ ({HVert.u o} ∪ K.map emb).card := Finset.card_le_card hsub
        _ ≤ ({HVert.u o} : Finset (HVert Φ)).card + (K.map emb).card := Finset.card_union_le _ _
        _ = 1 + K.card := by rw [Finset.card_singleton, Finset.card_map]
        _ ≤ 3 := by omega
    omega
  · -- `inl (br p b)`: tagged, `HGraph`-degree = 2, plus 3 from `K_4` → 5 ≤ 6.
    rw [GTypeBGraph, degree_pendantK4_inl, if_pos (by simp [HTagged])]
    have hdegBr : (HGraph Φ).degree (.br p b) ≤ 2 := by
      rw [SimpleGraph.degree]
      have hsub : (HGraph Φ).neighborFinset (.br p b) ⊆ {HVert.u p.1.1, HVert.u p.1.2} := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        have hx' := (HGraph_adj_br_iff Φ p b x).mp hx.symm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hx'
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · -- `K_4`-satellite: degree = 3 ≤ 6.
    rw [GTypeBGraph, degree_pendantK4_inr]
    omega

private lemma degree_HBipGraph_u (Φ : CNF) (o : Occ Φ) :
    (HBipGraph Φ).degree (.u o) =
      1 + 2 * (Finset.univ.filter fun p : CompPair Φ => o = p.1.1 ∨ o = p.1.2).card := by
  rw [SimpleGraph.degree]
  have hsplit : (HBipGraph Φ).neighborFinset (.u o) =
      {HBipVert.w o} ∪
      ((Finset.univ.filter fun p : CompPair Φ => o = p.1.1 ∨ o = p.1.2) ×ˢ
        (Finset.univ : Finset (Fin 2))).map
        ⟨fun pb => HBipVert.br pb.1 pb.2, fun ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h => by simpa using h⟩ := by
    ext x; rcases x with o' | o' | s | ⟨p, b⟩
    · rw [SimpleGraph.mem_neighborFinset]; simp [HBipGraph]
    · rw [SimpleGraph.mem_neighborFinset]; simp [HBipGraph, eq_comm]
    · rw [SimpleGraph.mem_neighborFinset]; simp [HBipGraph]
    · rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_union, Finset.mem_singleton, reduceCtorEq, false_or, Finset.mem_map,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Prod.exists]
      simp only [HBipGraph]
      constructor
      · intro h; exact ⟨p, b, h, rfl⟩
      · rintro ⟨p', b', h, heq⟩
        rcases HBipVert.br.inj heq with ⟨rfl, rfl⟩
        exact h
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_singleton, Finset.card_map,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  rw [Finset.disjoint_left]
  intro x hx1 hx2; simp only [Finset.mem_singleton] at hx1; subst hx1; simp at hx2

private lemma degree_HBipGraph_w_le (Φ : CNF) (o : Occ Φ) :
    (HBipGraph Φ).degree (.w o) ≤ 3 := by
  rw [SimpleGraph.degree]
  let Rset : Finset (Fin ((Φ.clauses[o.1]).length - 1)) :=
    Finset.univ.filter fun r : Fin ((Φ.clauses[o.1]).length - 1) =>
      o.2.1 = r.1 ∨ o.2.1 = r.1 + 1
  let emb : Fin ((Φ.clauses[o.1]).length - 1) ↪ HBipVert Φ :=
    ⟨fun r => HBipVert.z ⟨o.1, r⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (HBipVert.z.inj h)).2⟩
  have hsub : (HBipGraph Φ).neighborFinset (.w o) ⊆ {HBipVert.u o} ∪ Rset.map emb := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    rcases x with o' | o' | ⟨j', r'⟩ | ⟨p', b'⟩
    · simp only [HBipGraph] at hx; subst hx; simp
    · exact False.elim hx
    · simp only [HBipGraph] at hx
      rcases hx with ⟨hj, hstep⟩
      subst hj
      apply Finset.mem_union_right
      rw [Finset.mem_map]
      exact ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep⟩, rfl⟩
    · exact False.elim hx
  have hcard2 : Rset.card ≤ 2 := by
    have hsub2 : Rset.image Fin.val ⊆ {o.2.1, o.2.1 - 1} := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc Rset.card
        = (Rset.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ ({o.2.1, o.2.1 - 1} : Finset ℕ).card := Finset.card_le_card hsub2
      _ ≤ 2 := Finset.card_le_two
  calc ((HBipGraph Φ).neighborFinset (.w o)).card
      ≤ ({HBipVert.u o} ∪ Rset.map emb).card := Finset.card_le_card hsub
    _ ≤ ({HBipVert.u o} : Finset (HBipVert Φ)).card + (Rset.map emb).card := Finset.card_union_le _ _
    _ = 1 + Rset.card := by rw [Finset.card_singleton, Finset.card_map]
    _ ≤ 3 := by omega

private lemma degree_HBipGraph_z_le (Φ : CNF) (s : Subdiv Φ) :
    (HBipGraph Φ).degree (.z s) ≤ 2 := by
  rw [SimpleGraph.degree]
  let oL : Occ Φ := ⟨s.1, ⟨s.2.1, by have := s.2.2; omega⟩⟩
  let oR : Occ Φ := ⟨s.1, ⟨s.2.1 + 1, by have := s.2.2; omega⟩⟩
  have hsub : (HBipGraph Φ).neighborFinset (.z s) ⊆ {HBipVert.w oL, HBipVert.w oR} := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hx' := (HBipGraph_adj_z_iff Φ s x).mp hx.symm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hx'
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma degree_HBipGraph_br_le (Φ : CNF) (p : CompPair Φ) (b : Fin 2) :
    (HBipGraph Φ).degree (.br p b) ≤ 2 := by
  rw [SimpleGraph.degree]
  have hsub : (HBipGraph Φ).neighborFinset (.br p b) ⊆ {HBipVert.u p.1.1, HBipVert.u p.1.2} := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    have hx' := (HBipGraph_adj_br_iff Φ p b x).mp hx.symm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hx'
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- **Exact Maximum Degree Bound (`Δ ≤ 5`) for `GBipTypeAGraph Φ` on `(2,1)`-CNF.** -/
theorem degree_GBipTypeAGraph_le_five (Φ : CNF) (h21 : Is21CNF Φ) :
    ∀ v : GBipTypeAVert Φ, (GBipTypeAGraph Φ).degree v ≤ 5 := by
  rintro ((o | o | s | ⟨p, b⟩) | ⟨r, i⟩)
  · -- `inl (u o)`: untagged, degree = `1 + 2 * count ≤ 5`.
    rw [GBipTypeAGraph, degree_pendantC4_inl, if_neg (by simp [HBipTagged]), add_zero,
        degree_HBipGraph_u, card_compPair_incident_eq_occCount]
    have hvar := h21.2 o.lit.var
    cases o.lit.pos <;> simp_all <;> omega
  · -- `inl (w o)`: tagged, `HBipGraph`-degree ≤ 3, plus 2 from `C_4` → ≤ 5.
    rw [GBipTypeAGraph, degree_pendantC4_inl, if_pos (by simp [HBipTagged])]
    have := degree_HBipGraph_w_le Φ o
    omega
  · -- `inl (z s)`: tagged, `HBipGraph`-degree ≤ 2, plus 2 from `C_4` → ≤ 4 ≤ 5.
    rw [GBipTypeAGraph, degree_pendantC4_inl, if_pos (by simp [HBipTagged])]
    have := degree_HBipGraph_z_le Φ s
    omega
  · -- `inl (br p b)`: tagged, `HBipGraph`-degree ≤ 2, plus 2 from `C_4` → ≤ 4 ≤ 5.
    rw [GBipTypeAGraph, degree_pendantC4_inl, if_pos (by simp [HBipTagged])]
    have := degree_HBipGraph_br_le Φ p b
    omega
  · -- `C_4`-satellite: degree = 2 ≤ 5.
    rw [GBipTypeAGraph, degree_pendantC4_inr]
    omega

/-- **End-to-End Bounded-Degree Bipartite Type-A Reduction from `3-SAT` (`Δ ≤ 5`, linear size):**
Composing `toveySplit` with `GBipTypeAGraph` reduces any `3-CNF` formula `Φ` to a bipartite simple
graph on at most `51 * totalLiterals Φ` vertices of maximum degree `≤ 5`. -/
theorem end_to_end_3SAT_to_bipTypeA (Φ : CNF) (h3 : Is3CNF Φ) :
    let Φ' := toveySplit Φ
    (Satisfiable Φ ↔ HasTypeAOrder (GBipTypeAGraph Φ')) ∧
    IsBipartite (GBipTypeAGraph Φ') ∧
    (∀ v : GBipTypeAVert Φ', (GBipTypeAGraph Φ').degree v ≤ 5) ∧
    Fintype.card (GBipTypeAVert Φ') ≤ 51 * totalLiterals Φ := by
  have h21 : Is21CNF (toveySplit Φ) := is21CNF_toveySplit Φ h3
  have hlin := card_GBipTypeAVert_linear (toveySplit Φ) h21
  have htov := totalLiterals_toveySplit_le Φ
  refine ⟨?_, isBipartite_GBipTypeAGraph _, degree_GBipTypeAGraph_le_five _ h21, by omega⟩
  rw [satisfiable_toveySplit_iff, (satisfiable_iff_hasTypeAOrder_bip _).1]

/-- **End-to-End Bounded-Degree Type-B / Type-A Reduction from `3-SAT` (`Δ ≤ 6`, linear size):**
Composing `toveySplit` with `GTypeBGraph` reduces any `3-CNF` formula `Φ` to a simple graph on at
most `39 * totalLiterals Φ` vertices of maximum degree `≤ 6` whose Type-A and Type-B orderability
are both equivalent to `Satisfiable Φ`. -/
theorem end_to_end_3SAT_to_typeB (Φ : CNF) (h3 : Is3CNF Φ) :
    let Φ' := toveySplit Φ
    (Satisfiable Φ ↔ HasTypeAOrder (GTypeBGraph Φ')) ∧
    (Satisfiable Φ ↔ HasTypeBOrder (GTypeBGraph Φ')) ∧
    (∀ v : GTypeBVert Φ', (GTypeBGraph Φ').degree v ≤ 6) ∧
    Fintype.card (GTypeBVert Φ') ≤ 39 * totalLiterals Φ := by
  have h21 : Is21CNF (toveySplit Φ) := is21CNF_toveySplit Φ h3
  have hlin := card_GTypeBVert_linear (toveySplit Φ) h21
  have htov := totalLiterals_toveySplit_le Φ
  have hiff := satisfiable_iff_hasTypeAOrder_and_hasTypeBOrder (toveySplit Φ)
  refine ⟨?_, ?_, degree_GTypeBGraph_le_six _ h21, by omega⟩
  · rw [satisfiable_toveySplit_iff, hiff.1]
  · rw [satisfiable_toveySplit_iff, hiff.2]

end ReductionGraphs

/-! ## Section 6: Explicit 18-Vertex Bipartite Type-A / Type-B Dichotomy Witness -/

section BipartiteDichotomy

/-- The unsatisfiable 2-clause CNF formula `(x_0) ∧ (¬ x_0)`. -/
def unsatFormula : CNF where
  clauses := [[⟨0, true⟩], [⟨0, false⟩]]
  nonempty_clauses := by
    intro c hc
    simp at hc
    rcases hc with rfl | rfl <;> simp

lemma not_satisfiable_unsatFormula : ¬ Satisfiable unsatFormula := by
  rintro ⟨α, hα⟩
  have h1 := hα [⟨0, true⟩] (by simp [unsatFormula])
  have h2 := hα [⟨0, false⟩] (by simp [unsatFormula])
  rcases h1 with ⟨l₁, hl₁, hev1⟩
  rcases h2 with ⟨l₂, hl₂, hev2⟩
  simp only [List.mem_singleton] at hl₁ hl₂
  subst hl₁; subst hl₂
  simp only [Literal.eval, ↓reduceIte, Bool.false_eq_true, Bool.not_eq_true'] at hev1 hev2
  rw [hev1] at hev2
  exact Bool.false_ne_true hev2.symm

/-- The 18-vertex bipartite graph `G_{bip,A}((x_0) ∧ (¬ x_0))` witnessing the sharp bipartite
complexity dichotomy (has a Type-B order yet has no Type-A order). -/
abbrev DichotomyVert := GBipTypeAVert unsatFormula
noncomputable def dichotomyGraph : SimpleGraph DichotomyVert := GBipTypeAGraph unsatFormula

theorem dichotomyGraph_card : Fintype.card DichotomyVert = 18 := by
  change Fintype.card (GBipTypeAVert unsatFormula) = 18
  rw [card_GBipTypeAVert]
  have hL : totalLiterals unsatFormula = 2 := by
    simp [totalLiterals, unsatFormula]
  have hS : Fintype.card (Subdiv unsatFormula) = 0 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    change (∑ j : Fin 2, ((unsatFormula.clauses[j]).length - 1)) = 0
    rw [Fin.sum_univ_two]
    decide
  have hP : Fintype.card (CompPair unsatFormula) = 1 := by
    let o0 : Occ unsatFormula := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let o1 : Occ unsatFormula := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
    have hlt01 : Occ.lt o0 o1 := Or.inl (by decide)
    have hcomp01 : Literal.complementary o0.lit o1.lit := ⟨rfl, by decide⟩
    let p0 : CompPair unsatFormula := ⟨(o0, o1), hlt01, hcomp01⟩
    rw [Fintype.card_eq_one_iff]
    refine ⟨p0, fun p => ?_⟩
    rcases p with ⟨⟨⟨j₁, k₁⟩, ⟨j₂, k₂⟩⟩, hlt, hcomp⟩
    apply Subtype.ext
    fin_cases j₁ <;> fin_cases j₂
    · exfalso
      have hk1 : k₁ = ⟨0, by decide⟩ := Fin.ext (by have := k₁.2; simp [unsatFormula] at this; omega)
      have hk2 : k₂ = ⟨0, by decide⟩ := Fin.ext (by have := k₂.2; simp [unsatFormula] at this; omega)
      subst hk1; subst hk2
      simp [Occ.lit, unsatFormula, Literal.complementary] at hcomp
    · have hk1 : k₁ = ⟨0, by decide⟩ := Fin.ext (by have := k₁.2; simp [unsatFormula] at this; omega)
      have hk2 : k₂ = ⟨0, by decide⟩ := Fin.ext (by have := k₂.2; simp [unsatFormula] at this; omega)
      subst hk1; subst hk2; rfl
    · exfalso; simp [Occ.lt] at hlt
    · exfalso
      have hk1 : k₁ = ⟨0, by decide⟩ := Fin.ext (by have := k₁.2; simp [unsatFormula] at this; omega)
      have hk2 : k₂ = ⟨0, by decide⟩ := Fin.ext (by have := k₂.2; simp [unsatFormula] at this; omega)
      subst hk1; subst hk2
      simp [Occ.lit, unsatFormula, Literal.complementary] at hcomp
  rw [hL, hS, hP]

theorem dichotomyGraph_isBipartite : IsBipartite dichotomyGraph :=
  isBipartite_GBipTypeAGraph unsatFormula

theorem dichotomyGraph_hasTypeBOrder : HasTypeBOrder dichotomyGraph :=
  dichotomyGraph_isBipartite.hasTypeBOrder

theorem dichotomyGraph_not_hasTypeAOrder : ¬ HasTypeAOrder dichotomyGraph := by
  intro hA
  exact not_satisfiable_unsatFormula ((satisfiable_iff_hasTypeAOrder_bip unsatFormula).1.mpr hA)

end BipartiteDichotomy

end CaroTuzaOddOrderingComplexity
