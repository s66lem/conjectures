import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Non-Convex Riemann-Sum Limit Set in c_0 (Kadets-Kadets / Rodriguez Problem 3.3, ARXM-30107)

This module gives an unconditional Lean 4 formalization of the disproof of Problem 3.3 from
J. Rodriguez, *Open problems in Banach spaces and measure theory* (`arXiv:1607.07787v1`,
Section 3.1; originally posed by M. I. Kadets and V. M. Kadets, *Series in Banach Spaces*,
Birkhauser, 1997, Appendix):

> Is the Riemann-sum limit set `I(f)` convex for every bounded function `f : [0, 1] → c_0`?

We construct an explicit function `fSeq : ℝ → ZeroAtInftyContinuousMap ℕ ℝ` (where `ZeroAtInftyContinuousMap ℕ ℝ` is the standard real
Banach space `c_0` of sequences vanishing at infinity with the supremum norm) and prove:

1. `fSeq_norm_le_one`, `fSeq_finite_support`, `fSeq_measurable`, `fSeq_integrableOn`,
   `fSeq_setIntegral_eq_zero`: `fSeq` has norm at most `1`, takes values in `c_{00} ⊂ c_0`,
   vanishes outside a countable subset of `(0, 1)`, is Borel measurable, and is Bochner
   integrable on `[0, 1]` with integral `0`.
2. `limitSet_fSeq_eq`: the Riemann-sum limit set is identically
   `I(fSeq) = [0, e_1] ∪ [0, e_2]`.
3. `riemannSum_fSeq_dist_midpoint_gt`: for every tagged partition `P` of `[0, 1]` whose first
   two Riemann-sum coordinates lie within `1/100` of `1/2`,
   `‖riemannSum fSeq P - (1/2) • (e_1 + e_2)‖ > 1/17`.
4. `not_convex_limitSet_fSeq`: `I(fSeq)` is not convex.
5. `exists_nonconvex_limitSet_of_c0_embedding`: for every Banach space `X` containing a continuous
   linear isomorphic embedding of `c_0`, there exists a bounded, Borel-measurable, Bochner-integrable
   function `g : ℝ → X` whose limit set `I(g)` is not convex.
-/

namespace KadetsRiemannSumNonConvex

open scoped BigOperators Topology
open Filter MeasureTheory

/-! ## Section 1: Tagged Partitions, Riemann Sums, and Limit Sets -/

/-- A tagged partition of `[0, 1]`, allowing non-decreasing partition points `0 = t_0 ≤ ... ≤ t_M = 1`. -/
structure TaggedPartition where
  M : ℕ
  hM : 0 < M
  t : Fin (M + 1) → ℝ
  t_mono : Monotone t
  t_zero : t 0 = 0
  t_last : t ⟨M, Nat.lt_succ_self M⟩ = 1
  xi : Fin M → ℝ
  xi_mem : ∀ j : Fin M, t j.castSucc ≤ xi j ∧ xi j ≤ t j.succ

/-- The mesh (diameter) `max_{j} (t_{j+1} - t_j)` of a tagged partition. -/
noncomputable def TaggedPartition.mesh (P : TaggedPartition) : ℝ :=
  Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.hM⟩⟩)
    (fun j : Fin P.M => P.t j.succ - P.t j.castSucc)

lemma TaggedPartition.sub_le_mesh (P : TaggedPartition) (j : Fin P.M) :
    P.t j.succ - P.t j.castSucc ≤ P.mesh :=
  Finset.le_sup' (f := fun i : Fin P.M => P.t i.succ - P.t i.castSucc) (Finset.mem_univ j)

lemma TaggedPartition.mesh_le_iff (P : TaggedPartition) {δ : ℝ} :
    P.mesh ≤ δ ↔ ∀ j : Fin P.M, P.t j.succ - P.t j.castSucc ≤ δ := by
  simp [TaggedPartition.mesh]

lemma TaggedPartition.sub_nonneg (P : TaggedPartition) (j : Fin P.M) :
    0 ≤ P.t j.succ - P.t j.castSucc :=
  _root_.sub_nonneg.mpr (P.t_mono (Fin.castSucc_le_succ j))

lemma TaggedPartition.mesh_nonneg (P : TaggedPartition) : 0 ≤ P.mesh :=
  le_trans (P.sub_nonneg ⟨0, P.hM⟩) (P.sub_le_mesh ⟨0, P.hM⟩)

lemma TaggedPartition.t_nonneg (P : TaggedPartition) (i : Fin (P.M + 1)) : 0 ≤ P.t i := by
  rw [← P.t_zero]
  exact P.t_mono (Fin.zero_le i)

lemma TaggedPartition.t_le_one (P : TaggedPartition) (i : Fin (P.M + 1)) : P.t i ≤ 1 := by
  rw [← P.t_last]
  exact P.t_mono (Fin.le_last i)

lemma fin_sum_sub_telescope :
    ∀ (M : ℕ) (g : Fin (M + 1) → ℝ),
      ∑ j : Fin M, (g j.succ - g j.castSucc) = g ⟨M, Nat.lt_succ_self M⟩ - g 0
  | 0, g => by simp
  | M + 1, g => by
      rw [Fin.sum_univ_castSucc]
      have ih := fin_sum_sub_telescope M (fun i : Fin (M + 1) => g i.castSucc)
      have h1 : ∀ j : Fin M, g j.castSucc.succ - g j.castSucc.castSucc =
          g j.succ.castSucc - g j.castSucc.castSucc := fun j => by rw [Fin.succ_castSucc]
      simp_rw [h1]
      rw [ih]
      have hlast : (Fin.last M).castSucc = (⟨M, by omega⟩ : Fin (M + 2)) := rfl
      have hlasts : (Fin.last M).succ = (⟨M + 1, Nat.lt_succ_self (M + 1)⟩ : Fin (M + 2)) := rfl
      have hmid : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)).castSucc = (⟨M, by omega⟩ : Fin (M + 2)) := rfl
      rw [hlast, hlasts, hmid, Fin.castSucc_zero]
      ring

lemma TaggedPartition.sum_lengths (P : TaggedPartition) :
    ∑ j : Fin P.M, (P.t j.succ - P.t j.castSucc) = 1 := by
  rw [fin_sum_sub_telescope P.M P.t, P.t_last, P.t_zero, sub_zero]

/-- The Riemann sum `S(f, P) = ∑_j (t_{j+1} - t_j) • f(ξ_j)`. -/
def riemannSum {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (f : ℝ → X) (P : TaggedPartition) : X :=
  ∑ j : Fin P.M, (P.t j.succ - P.t j.castSucc) • f (P.xi j)

lemma riemannSum_comp_linearMap {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (T : X →ₗ[ℝ] Y) (f : ℝ → X) (P : TaggedPartition) :
    riemannSum (fun t => T (f t)) P = T (riemannSum f P) := by
  simp [riemannSum, map_sum, map_smul]

/-- The Riemann-sum limit set `I(f)` of a function `f : [0, 1] → X`. -/
def LimitSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : ℝ → X) : Set X :=
  { x : X | ∃ P : ℕ → TaggedPartition,
      Tendsto (fun q => (P q).mesh) atTop (nhds 0) ∧
      Tendsto (fun q => riemannSum f (P q)) atTop (nhds x) }

/-- Transport of `LimitSet` under any continuous linear map bounded below (isomorphic embedding). -/
lemma limitSet_comp_of_bounded_below {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : E →L[ℝ] X) (c : ℝ) (hc : 0 < c) (hT : ∀ x : E, c * ‖x‖ ≤ ‖T x‖)
    (f : ℝ → E) :
    LimitSet (fun t => T (f t)) = T '' LimitSet f := by
  ext y
  constructor
  · rintro ⟨P, hmesh, hlim⟩
    have hT_cauchy : CauchySeq (fun q => T (riemannSum f (P q))) := by
      have heq : (fun q => T (riemannSum f (P q))) = (fun q => riemannSum (fun t => T (f t)) (P q)) := by
        ext q
        exact (riemannSum_comp_linearMap T.toLinearMap f (P q)).symm
      rw [heq]
      exact hlim.cauchySeq
    have h_cauchy : CauchySeq (fun q => riemannSum f (P q)) := by
      rw [Metric.cauchySeq_iff] at hT_cauchy ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hT_cauchy (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm, ← map_sub] at hdist
      have hle := hT (riemannSum f (P m) - riemannSum f (P n))
      rw [dist_eq_norm]
      have : c * ‖riemannSum f (P m) - riemannSum f (P n)‖ < c * ε := lt_of_le_of_lt hle hdist
      exact lt_of_mul_lt_mul_left this (le_of_lt hc)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h_cauchy
    have hTx : Tendsto (fun q => T (riemannSum f (P q))) atTop (nhds (T x)) :=
      (T.continuous.tendsto x).comp hx
    have hTx' : Tendsto (fun q => riemannSum (fun t => T (f t)) (P q)) atTop (nhds (T x)) := by
      have heq : (fun q => riemannSum (fun t => T (f t)) (P q)) =
          (fun q => T (riemannSum f (P q))) :=
        funext (fun q => riemannSum_comp_linearMap T.toLinearMap f (P q))
      rw [heq]
      exact hTx
    have hy : y = T x := tendsto_nhds_unique hlim hTx'
    exact ⟨x, ⟨P, hmesh, hx⟩, hy.symm⟩
  · rintro ⟨x, ⟨P, hmesh, hx⟩, rfl⟩
    refine ⟨P, hmesh, ?_⟩
    have hTx : Tendsto (fun q => T (riemannSum f (P q))) atTop (nhds (T x)) :=
      (T.continuous.tendsto x).comp hx
    have heq : (fun q => riemannSum (fun t => T (f t)) (P q)) =
        (fun q => T (riemannSum f (P q))) :=
      funext (fun q => riemannSum_comp_linearMap T.toLinearMap f (P q))
    rw [heq]
    exact hTx

/-! ## Section 2: Coordinate Index Set and the Banach Space `c_0` -/

/-- Countable coordinate index set `Γ = {e_1, e_2} ∪ ({A, B} × {(k, D) : k ≥ 1, D ∈ F_k})`.
Here `k : ℕ` represents dyadic level `k + 1 ≥ 1`. -/
inductive Coord : Type
  | e1 : Coord
  | e2 : Coord
  | aux : Bool → (k : ℕ) → Finset (Fin (2 ^ (k + 1))) → Coord
  deriving DecidableEq

instance : TopologicalSpace Coord := ⊥

instance : DiscreteTopology Coord := ⟨rfl⟩

/-- Helper type for auxiliary coordinates, enabling a constructive equivalence `Coord ≃ ℕ`
sending `e1 ↦ 0` and `e2 ↦ 1`. -/
abbrev AuxCoord := Bool × (k : ℕ) × Finset (Fin (2 ^ (k + 1)))

instance : Infinite AuxCoord :=
  Infinite.of_injective (fun k : ℕ => (false, ⟨k, ∅⟩)) (fun _ _ h => by
    have h2 := (Prod.mk.inj h).2
    exact (Sigma.mk.inj_iff.mp h2).1)

noncomputable def auxEquivNat : AuxCoord ≃ ℕ :=
  @Denumerable.eqv AuxCoord (Denumerable.ofEncodableOfInfinite AuxCoord)

/-- Explicit bijection `Coord ≃ ℕ` mapping `Coord.e1 ↦ 0` and `Coord.e2 ↦ 1`. -/
noncomputable def coordEquivNat : Coord ≃ ℕ where
  toFun
    | .e1 => 0
    | .e2 => 1
    | .aux b k S => auxEquivNat (b, ⟨k, S⟩) + 2
  invFun
    | 0 => .e1
    | 1 => .e2
    | n + 2 =>
        let p := auxEquivNat.symm n
        .aux p.1 p.2.1 p.2.2
  left_inv c := by
    cases c with
    | e1 => rfl
    | e2 => rfl
    | aux b k S =>
        dsimp
        rw [Equiv.symm_apply_apply]
  right_inv n := by
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => simp

lemma cocompact_eq_cofinite_of_discrete (α : Type*) [TopologicalSpace α] [DiscreteTopology α] :
    cocompact α = cofinite := by
  ext s
  rw [Filter.mem_cocompact, Filter.mem_cofinite]
  constructor
  · rintro ⟨K, hK, hKs⟩
    exact (isCompact_iff_finite.mp hK).subset (Set.compl_subset_comm.mp hKs)
  · intro hs
    exact ⟨sᶜ, isCompact_iff_finite.mpr hs, by simp⟩

/-- Construct an element of `ZeroAtInftyContinuousMap α ℝ` on a discrete space from a function tending to `0`
along `Filter.cofinite`. -/
def mkC0 {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (g : α → ℝ) (hg : Tendsto g cofinite (nhds 0)) : ZeroAtInftyContinuousMap α ℝ where
  toFun := g
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by rwa [cocompact_eq_cofinite_of_discrete]

/-- Construct an element of `ZeroAtInftyContinuousMap α ℝ` from a finitely supported function (an element of `c_{00}`). -/
def mkC0OfFiniteSupport {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (g : α → ℝ) (hg : (Function.support g).Finite) : ZeroAtInftyContinuousMap α ℝ :=
  mkC0 g (by
    rw [Filter.tendsto_def]
    intro s hs
    rw [Filter.mem_cofinite]
    have h0 : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
    refine hg.subset ?_
    intro a ha
    exact fun hga => ha (by rw [Set.mem_preimage, hga]; exact h0))

lemma c0_eval_sum {α ι : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (s : Finset ι) (F : ι → ZeroAtInftyContinuousMap α ℝ) (a : α) :
    (∑ i ∈ s, F i) a = ∑ i ∈ s, F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

lemma c0_abs_eval_le_norm {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (x : ZeroAtInftyContinuousMap α ℝ) (a : α) : |x a| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm x.toBCF a

lemma c0_norm_le {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (x : ZeroAtInftyContinuousMap α ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ a : α, |x a| ≤ C) : ‖x‖ ≤ C := by
  change ‖x.toBCF‖ ≤ C
  rw [BoundedContinuousFunction.norm_le hC]
  intro a
  simpa [Real.norm_eq_abs] using h a

/-- Isometric linear isomorphism `ZeroAtInftyContinuousMap Coord ℝ ≃ₗᵢ[ℝ] ZeroAtInftyContinuousMap ℕ ℝ` induced by `coordEquivNat`. -/
noncomputable def c0CoordEquiv : ZeroAtInftyContinuousMap Coord ℝ ≃ₗᵢ[ℝ] ZeroAtInftyContinuousMap ℕ ℝ where
  toFun x := mkC0 (fun n => x (coordEquivNat.symm n)) (by
    have hx : Tendsto x cofinite (nhds 0) := by
      have := x.zero_at_infty'
      rwa [cocompact_eq_cofinite_of_discrete] at this
    exact hx.comp coordEquivNat.symm.injective.tendsto_cofinite)
  invFun y := mkC0 (fun c => y (coordEquivNat c)) (by
    have hy : Tendsto y cofinite (nhds 0) := by
      have := y.zero_at_infty'
      rwa [cocompact_eq_cofinite_of_discrete] at this
    exact hy.comp coordEquivNat.injective.tendsto_cofinite)
  map_add' x y := by ext n; rfl
  map_smul' r x := by ext n; rfl
  left_inv x := by ext c; simp [mkC0]
  right_inv y := by ext n; simp [mkC0]
  norm_map' x := by
    apply le_antisymm
    · refine c0_norm_le _ (norm_nonneg x) (fun n => ?_)
      exact c0_abs_eval_le_norm x (coordEquivNat.symm n)
    · refine c0_norm_le x (norm_nonneg _) (fun c => ?_)
      have h := c0_abs_eval_le_norm (mkC0 (fun n => x (coordEquivNat.symm n)) (by
        have hx : Tendsto x cofinite (nhds 0) := by
          have := x.zero_at_infty'
          rwa [cocompact_eq_cofinite_of_discrete] at this
        exact hx.comp coordEquivNat.symm.injective.tendsto_cofinite)) (coordEquivNat c)
      simpa [mkC0] using h

/-- Standard basis vectors `e_1, e_2` in `ZeroAtInftyContinuousMap Coord ℝ` and `ZeroAtInftyContinuousMap ℕ ℝ`. -/
def e1Coord : ZeroAtInftyContinuousMap Coord ℝ :=
  mkC0OfFiniteSupport (fun c => if c = .e1 then 1 else 0)
    ((Set.finite_singleton Coord.e1).subset (by intro c hc; simp_all [Function.mem_support]))

def e2Coord : ZeroAtInftyContinuousMap Coord ℝ :=
  mkC0OfFiniteSupport (fun c => if c = .e2 then 1 else 0)
    ((Set.finite_singleton Coord.e2).subset (by intro c hc; simp_all [Function.mem_support]))

noncomputable def e1Seq : ZeroAtInftyContinuousMap ℕ ℝ := c0CoordEquiv e1Coord
noncomputable def e2Seq : ZeroAtInftyContinuousMap ℕ ℝ := c0CoordEquiv e2Coord

lemma e1Seq_apply (n : ℕ) : e1Seq n = if n = 0 then 1 else 0 := by
  change (if coordEquivNat.symm n = .e1 then (1 : ℝ) else 0) = if n = 0 then 1 else 0
  have : coordEquivNat.symm n = .e1 ↔ n = 0 := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [this]

lemma e2Seq_apply (n : ℕ) : e2Seq n = if n = 1 then 1 else 0 := by
  change (if coordEquivNat.symm n = .e2 then (1 : ℝ) else 0) = if n = 1 then 1 else 0
  have : coordEquivNat.symm n = .e2 ↔ n = 1 := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [this]

/-- Elements of `ZeroAtInftyContinuousMap ℕ ℝ` are precisely sequences `ℕ → ℝ` tending to `0` at `Filter.atTop`. -/
lemma c0Seq_tendsto_atTop (x : ZeroAtInftyContinuousMap ℕ ℝ) : Tendsto x atTop (nhds 0) := by
  have hx := x.zero_at_infty'
  rw [cocompact_eq_cofinite_of_discrete, Nat.cofinite_eq_atTop] at hx
  exact hx

/-! ## Section 3: Interleaved Dyadic Scales and Explicit Counterexample `f` -/

/-- Interleaved dyadic exponents `n_r = (2r + 6)^2` and `m_r = (2r + 7)^2` (0-indexed: `r = 0` gives `36, 49`). -/
def nExp (r : ℕ) : ℕ := (2 * r + 6) ^ 2
def mExp (r : ℕ) : ℕ := (2 * r + 7) ^ 2

lemma nExp_ge_36 (r : ℕ) : 36 ≤ nExp r := by
  unfold nExp
  have : (2 * r + 6) ^ 2 = 4 * r ^ 2 + 24 * r + 36 := by ring
  omega

lemma mExp_ge_49 (r : ℕ) : 49 ≤ mExp r := by
  unfold mExp
  have : (2 * r + 7) ^ 2 = 4 * r ^ 2 + 28 * r + 49 := by ring
  omega

lemma nExp_strictMono : StrictMono nExp := by
  intro a b hab
  unfold nExp
  exact Nat.pow_lt_pow_left (by omega) (by omega)

lemma mExp_strictMono : StrictMono mExp := by
  intro a b hab
  unfold mExp
  exact Nat.pow_lt_pow_left (by omega) (by omega)

lemma mExp_sub_nExp (r : ℕ) : mExp r - nExp r = 4 * r + 13 := by
  unfold mExp nExp
  have : (2 * r + 6) ^ 2 + (4 * r + 13) = (2 * r + 7) ^ 2 := by ring
  omega

lemma nExp_succ_sub_mExp (r : ℕ) : nExp (r + 1) - mExp r = 4 * r + 15 := by
  unfold mExp nExp
  have : (2 * r + 7) ^ 2 + (4 * r + 15) = (2 * (r + 1) + 6) ^ 2 := by ring
  omega

lemma nExp_lt_mExp (r : ℕ) : nExp r < mExp r := by
  unfold nExp mExp
  exact Nat.pow_lt_pow_left (by omega) (by omega)

lemma mExp_lt_nExp_succ (r : ℕ) : mExp r < nExp (r + 1) := by
  unfold nExp mExp
  exact Nat.pow_lt_pow_left (by omega) (by omega)

lemma nExp_ne_mExp (r s : ℕ) : nExp r ≠ mExp s := by
  intro h
  have h1 : Even (nExp r) := by
    unfold nExp
    exact ⟨(2 * r + 6) * (r + 3), by ring⟩
  have h2 : Odd (mExp s) := by
    unfold mExp
    exact ⟨2 * s ^ 2 + 14 * s + 24, by ring⟩
  rw [h] at h1
  exact (Nat.not_even_iff_odd.mpr h2) h1

/-- Exact dyadic rational `(2j + 1) / 2^e`. -/
noncomputable def dyadicPoint (e j : ℕ) : ℝ := (2 * j + 1 : ℝ) / (2 ^ e : ℝ)

lemma dyadicPoint_injective (e : ℕ) : Function.Injective (dyadicPoint e) := by
  intro j₁ j₂ h
  unfold dyadicPoint at h
  have hpos : (2 ^ e : ℝ) ≠ 0 := by positivity
  have h1 : (2 * j₁ + 1 : ℝ) = (2 * j₂ + 1 : ℝ) := (div_left_inj' hpos).mp h
  have h2 : 2 * j₁ + 1 = 2 * j₂ + 1 := by exact_mod_cast h1
  omega

/-- Finite set `L(e) = {(2j + 1) / 2^e : 0 ≤ j < 2^(e-1)}` of dyadic points of exact level `e`. -/
noncomputable def levelFinset (e : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ (e - 1))).image (dyadicPoint e)

lemma card_levelFinset (e : ℕ) : (levelFinset e).card = 2 ^ (e - 1) := by
  unfold levelFinset
  rw [Finset.card_image_of_injective _ (dyadicPoint_injective e), Finset.card_range]

lemma mem_levelFinset_bounds {e : ℕ} (he : 1 ≤ e) {x : ℝ} (hx : x ∈ levelFinset e) :
    0 < x ∧ x < 1 := by
  unfold levelFinset at hx
  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  unfold dyadicPoint
  have hpow : (2 : ℕ) ^ e = 2 * 2 ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  have hj2 : 2 * j + 1 < 2 ^ e := by omega
  have hj2' : (2 * j + 1 : ℝ) < (2 ^ e : ℝ) := by exact_mod_cast hj2
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr hj2'

lemma disjoint_levelFinset {e₁ e₂ : ℕ} (h : e₁ ≠ e₂) :
    Disjoint (levelFinset e₁) (levelFinset e₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, hEq⟩
  unfold dyadicPoint at hEq
  have aux : ∀ a b ja jb : ℕ, a < b →
      (2 * ja + 1 : ℝ) / (2 ^ a : ℝ) = (2 * jb + 1 : ℝ) / (2 ^ b : ℝ) → False := by
    intro a b ja jb hab heq
    have ha0 : (2 ^ a : ℝ) ≠ 0 := by positivity
    have hb0 : (2 ^ b : ℝ) ≠ 0 := by positivity
    have hmul : (2 * ja + 1 : ℝ) * (2 ^ b : ℝ) = (2 * jb + 1 : ℝ) * (2 ^ a : ℝ) := by
      rwa [div_eq_div_iff ha0 hb0] at heq
    have hnat : (2 * ja + 1) * 2 ^ b = (2 * jb + 1) * 2 ^ a := by exact_mod_cast hmul
    have hpow : 2 ^ b = 2 ^ (b - a) * 2 ^ a := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hab)]
    rw [hpow, ← mul_assoc] at hnat
    have hcancel : (2 * ja + 1) * 2 ^ (b - a) = 2 * jb + 1 :=
      Nat.eq_of_mul_eq_mul_right (by positivity) hnat
    have hge : 1 ≤ b - a := by omega
    have h2dvd : 2 ∣ 2 ^ (b - a) := by
      rw [← Nat.sub_add_cancel hge, pow_succ']
      exact dvd_mul_right 2 _
    have h2lhs : 2 ∣ (2 * ja + 1) * 2 ^ (b - a) := dvd_mul_of_dvd_right h2dvd _
    rw [hcancel] at h2lhs
    omega
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact aux e₁ e₂ j₁ j₂ hlt hEq.symm
  · exact aux e₂ e₁ j₂ j₁ hgt hEq

noncomputable def setA (r : ℕ) : Set ℝ := (levelFinset (nExp r) : Set ℝ)
noncomputable def setB (s : ℕ) : Set ℝ := (levelFinset (mExp s) : Set ℝ)
noncomputable def unionA : Set ℝ := ⋃ r : ℕ, setA r
noncomputable def unionB : Set ℝ := ⋃ s : ℕ, setB s

lemma disjoint_setA {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) : Disjoint (setA r₁) (setA r₂) :=
  Finset.disjoint_coe.mpr (disjoint_levelFinset (nExp_strictMono.injective.ne h))

lemma disjoint_setB {s₁ s₂ : ℕ} (h : s₁ ≠ s₂) : Disjoint (setB s₁) (setB s₂) :=
  Finset.disjoint_coe.mpr (disjoint_levelFinset (mExp_strictMono.injective.ne h))

lemma disjoint_setA_setB (r s : ℕ) : Disjoint (setA r) (setB s) :=
  Finset.disjoint_coe.mpr (disjoint_levelFinset (nExp_ne_mExp r s))

lemma disjoint_unionA_unionB : Disjoint unionA unionB := by
  rw [Set.disjoint_left]
  intro t htA htB
  rcases Set.mem_iUnion.mp htA with ⟨r, hr⟩
  rcases Set.mem_iUnion.mp htB with ⟨s, hs⟩
  exact Set.disjoint_left.mp (disjoint_setA_setB r s) hr hs

lemma countable_unionA_union_unionB : (unionA ∪ unionB).Countable := by
  apply Set.Countable.union
  · exact Set.countable_iUnion (fun r => (levelFinset (nExp r)).countable_toSet)
  · exact Set.countable_iUnion (fun s => (levelFinset (mExp s)).countable_toSet)

/-- Membership in the dyadic union `D = ⋃_{i ∈ S} [i / 2^(k+1), (i+1) / 2^(k+1))`. -/
def inDyadicSet (k : ℕ) (S : Finset (Fin (2 ^ (k + 1)))) (t : ℝ) : Prop :=
  ∃ i ∈ S, (i.val : ℝ) / (2 ^ (k + 1) : ℝ) ≤ t ∧ t < ((i.val : ℝ) + 1) / (2 ^ (k + 1) : ℝ)

/-- Lebesgue measure `λ(D) = |S| / 2^(k+1)` of a level-`(k+1)` dyadic union. -/
noncomputable def dyadicMeasure (k : ℕ) (S : Finset (Fin (2 ^ (k + 1)))) : ℝ :=
  (S.card : ℝ) / (2 ^ (k + 1) : ℝ)

lemma dyadicMeasure_nonneg (k : ℕ) (S : Finset (Fin (2 ^ (k + 1)))) : 0 ≤ dyadicMeasure k S := by
  unfold dyadicMeasure; positivity

lemma dyadicMeasure_le_one (k : ℕ) (S : Finset (Fin (2 ^ (k + 1)))) : dyadicMeasure k S ≤ 1 := by
  unfold dyadicMeasure
  rw [div_le_one (by positivity)]
  have h : S.card ≤ 2 ^ (k + 1) := by
    calc S.card ≤ (Finset.univ : Finset (Fin (2 ^ (k + 1)))).card := Finset.card_le_univ S
      _ = 2 ^ (k + 1) := by simp
  exact_mod_cast h

/-- Coordinatewise definition of the counterexample `f : ℝ → ZeroAtInftyContinuousMap Coord ℝ`. -/
noncomputable def fCoordVal (t : ℝ) : Coord → ℝ
  | .e1 => open Classical in if t ∈ unionA then 1 else 0
  | .e2 => open Classical in if t ∈ unionB then 1 else 0
  | .aux false k S =>
      open Classical in
      if ∃ r, t ∈ setA r ∧ k + 1 < nExp r then
        (if inDyadicSet k S t then 1 else 0) - dyadicMeasure k S
      else 0
  | .aux true k S =>
      open Classical in
      if ∃ s, t ∈ setB s ∧ k + 1 < mExp s then
        (if inDyadicSet k S t then 1 else 0) - dyadicMeasure k S
      else 0

lemma fCoordVal_abs_le_one (t : ℝ) (c : Coord) : |fCoordVal t c| ≤ 1 := by
  cases c with
  | e1 =>
      unfold fCoordVal; split_ifs <;> norm_num
  | e2 =>
      unfold fCoordVal; split_ifs <;> norm_num
  | aux b k S =>
      have h0 : 0 ≤ dyadicMeasure k S := dyadicMeasure_nonneg k S
      have h1 : dyadicMeasure k S ≤ 1 := dyadicMeasure_le_one k S
      cases b <;> dsimp [fCoordVal] <;> split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma fCoordVal_finite_support (t : ℝ) : (Function.support (fCoordVal t)).Finite := by
  by_cases htA : t ∈ unionA
  · rcases Set.mem_iUnion.mp htA with ⟨r, hr⟩
    have hnotB : t ∉ unionB := Set.disjoint_left.mp disjoint_unionA_unionB htA
    let S_fin : Set Coord :=
      {.e1} ∪ ⋃ k ∈ Finset.range (nExp r),
        Set.range (fun S : Finset (Fin (2 ^ (k + 1))) => Coord.aux false k S)
    have hS_fin : S_fin.Finite := by
      refine (Set.finite_singleton _).union ?_
      refine (Finset.finite_toSet _).biUnion (fun k _ => Set.finite_range _)
    refine hS_fin.subset ?_
    intro c hc
    rw [Function.mem_support] at hc
    cases c with
    | e1 => exact Or.inl rfl
    | e2 =>
        exfalso; apply hc; simp [fCoordVal, hnotB]
    | aux b k S =>
        cases b with
        | true =>
            exfalso; apply hc
            have : ¬ ∃ s, t ∈ setB s ∧ k + 1 < mExp s := by
              rintro ⟨s, hs, _⟩; exact hnotB (Set.mem_iUnion.mpr ⟨s, hs⟩)
            simp [fCoordVal, this]
        | false =>
            have hex : ∃ r', t ∈ setA r' ∧ k + 1 < nExp r' := by
              by_contra h
              exact hc (by simp [fCoordVal, h])
            rcases hex with ⟨r', hr', hk⟩
            have hrr' : r' = r := by
              by_contra hne
              exact Set.disjoint_left.mp (disjoint_setA hne) hr' hr
            subst hrr'
            refine Or.inr ?_
            refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), ⟨S, rfl⟩⟩
  · by_cases htB : t ∈ unionB
    · rcases Set.mem_iUnion.mp htB with ⟨s, hs⟩
      let S_fin : Set Coord :=
        {.e2} ∪ ⋃ k ∈ Finset.range (mExp s),
          Set.range (fun S : Finset (Fin (2 ^ (k + 1))) => Coord.aux true k S)
      have hS_fin : S_fin.Finite := by
        refine (Set.finite_singleton _).union ?_
        refine (Finset.finite_toSet _).biUnion (fun k _ => Set.finite_range _)
      refine hS_fin.subset ?_
      intro c hc
      rw [Function.mem_support] at hc
      cases c with
      | e1 => exfalso; apply hc; simp [fCoordVal, htA]
      | e2 => exact Or.inl rfl
      | aux b k S =>
          cases b with
          | false =>
              exfalso; apply hc
              have : ¬ ∃ r, t ∈ setA r ∧ k + 1 < nExp r := by
                rintro ⟨r, hr, _⟩; exact htA (Set.mem_iUnion.mpr ⟨r, hr⟩)
              simp [fCoordVal, this]
          | true =>
              have hex : ∃ s', t ∈ setB s' ∧ k + 1 < mExp s' := by
                by_contra h
                exact hc (by simp [fCoordVal, h])
              rcases hex with ⟨s', hs', hk⟩
              have hss' : s' = s := by
                by_contra hne
                exact Set.disjoint_left.mp (disjoint_setB hne) hs' hs
              subst hss'
              refine Or.inr ?_
              refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), ⟨S, rfl⟩⟩
    · refine Set.finite_empty.subset ?_
      intro c hc
      rw [Function.mem_support] at hc
      exfalso; apply hc
      cases c with
      | e1 => simp [fCoordVal, htA]
      | e2 => simp [fCoordVal, htB]
      | aux b k S =>
          cases b with
          | false =>
              have : ¬ ∃ r, t ∈ setA r ∧ k + 1 < nExp r := by
                rintro ⟨r, hr, _⟩; exact htA (Set.mem_iUnion.mpr ⟨r, hr⟩)
              simp [fCoordVal, this]
          | true =>
              have : ¬ ∃ s, t ∈ setB s ∧ k + 1 < mExp s := by
                rintro ⟨s, hs, _⟩; exact htB (Set.mem_iUnion.mpr ⟨s, hs⟩)
              simp [fCoordVal, this]

/-- The explicit counterexample `fCoord : ℝ → ZeroAtInftyContinuousMap Coord ℝ`. -/
noncomputable def fCoord (t : ℝ) : ZeroAtInftyContinuousMap Coord ℝ :=
  mkC0OfFiniteSupport (fCoordVal t) (fCoordVal_finite_support t)

/-- The explicit counterexample `fSeq : ℝ → ZeroAtInftyContinuousMap ℕ ℝ` in the standard sequence space `c_0`. -/
noncomputable def fSeq (t : ℝ) : ZeroAtInftyContinuousMap ℕ ℝ :=
  c0CoordEquiv (fCoord t)

/-! ### Simplification lemmas for `fCoord` -/

lemma fCoord_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ unionA ∪ unionB) : fCoord t = 0 := by
  ext c
  have htA : t ∉ unionA := fun h => ht (Or.inl h)
  have htB : t ∉ unionB := fun h => ht (Or.inr h)
  cases c with
  | e1 => simp [fCoord, mkC0OfFiniteSupport, mkC0, fCoordVal, htA]
  | e2 => simp [fCoord, mkC0OfFiniteSupport, mkC0, fCoordVal, htB]
  | aux b k S =>
      cases b with
      | false =>
          have : ¬ ∃ r, t ∈ setA r ∧ k + 1 < nExp r := by
            rintro ⟨r, hr, _⟩; exact htA (Set.mem_iUnion.mpr ⟨r, hr⟩)
          simp [fCoord, mkC0OfFiniteSupport, mkC0, fCoordVal, this]
      | true =>
          have : ¬ ∃ s, t ∈ setB s ∧ k + 1 < mExp s := by
            rintro ⟨s, hs, _⟩; exact htB (Set.mem_iUnion.mpr ⟨s, hs⟩)
          simp [fCoord, mkC0OfFiniteSupport, mkC0, fCoordVal, this]

lemma fCoord_apply_e1 (t : ℝ) :
    fCoord t .e1 = open Classical in if t ∈ unionA then 1 else 0 := rfl

lemma fCoord_apply_e2 (t : ℝ) :
    fCoord t .e2 = open Classical in if t ∈ unionB then 1 else 0 := rfl

lemma fCoord_apply_aux_A_of_mem_setA {t : ℝ} {r : ℕ} (hr : t ∈ setA r)
    (k : ℕ) (S : Finset (Fin (2 ^ (k + 1)))) :
    fCoord t (.aux false k S) =
      open Classical in
      if k + 1 < nExp r then
        (if inDyadicSet k S t then 1 else 0) - dyadicMeasure k S
      else 0 := by
  change (open Classical in
      if ∃ r', t ∈ setA r' ∧ k + 1 < nExp r' then
        (if inDyadicSet k S t then 1 else 0) - dyadicMeasure k S
      else 0) = _
  have hiff : (∃ r', t ∈ setA r' ∧ k + 1 < nExp r') ↔ k + 1 < nExp r := by
    constructor
    · rintro ⟨r', hr', hk⟩
      have hrr' : r' = r := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_setA hne) hr' hr
      rwa [← hrr']
    · intro hk
      exact ⟨r, hr, hk⟩
  simp [hiff]

lemma fCoord_apply_aux_B_of_mem_setB {t : ℝ} {s : ℕ} (hs : t ∈ setB s)
    (k : ℕ) (S : Finset (Fin (2 ^ (k + 1)))) :
    fCoord t (.aux true k S) =
      open Classical in
      if k + 1 < mExp s then
        (if inDyadicSet k S t then 1 else 0) - dyadicMeasure k S
      else 0 := by
  change (open Classical in
      if ∃ s', t ∈ setB s' ∧ k + 1 < mExp s' then
        (if inDyadicSet k S t then 1 else 0) - dyadicMeasure k S
      else 0) = _
  have hiff : (∃ s', t ∈ setB s' ∧ k + 1 < mExp s') ↔ k + 1 < mExp s := by
    constructor
    · rintro ⟨s', hs', hk⟩
      have hss' : s' = s := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_setB hne) hs' hs
      rwa [← hss']
    · intro hk
      exact ⟨s, hs, hk⟩
  simp [hiff]

lemma fCoord_apply_aux_A_of_not_unionA {t : ℝ} (ht : t ∉ unionA)
    (k : ℕ) (S : Finset (Fin (2 ^ (k + 1)))) :
    fCoord t (.aux false k S) = 0 := by
  have : ¬ ∃ r, t ∈ setA r ∧ k + 1 < nExp r := by
    rintro ⟨r, hr, _⟩; exact ht (Set.mem_iUnion.mpr ⟨r, hr⟩)
  simp [fCoord, mkC0OfFiniteSupport, mkC0, fCoordVal, this]

lemma fCoord_apply_aux_B_of_not_unionB {t : ℝ} (ht : t ∉ unionB)
    (k : ℕ) (S : Finset (Fin (2 ^ (k + 1)))) :
    fCoord t (.aux true k S) = 0 := by
  have : ¬ ∃ s, t ∈ setB s ∧ k + 1 < mExp s := by
    rintro ⟨s, hs, _⟩; exact ht (Set.mem_iUnion.mpr ⟨s, hs⟩)
  simp [fCoord, mkC0OfFiniteSupport, mkC0, fCoordVal, this]

/-! ## Section 4: Lemma 1 — Boundedness, `c_{00}`-Values, Measurability, and Bochner Integrability -/

theorem fCoord_norm_le_one (t : ℝ) : ‖fCoord t‖ ≤ 1 :=
  c0_norm_le (fCoord t) zero_le_one (fCoordVal_abs_le_one t)

theorem fSeq_norm_le_one (t : ℝ) : ‖fSeq t‖ ≤ 1 := by
  rw [fSeq, c0CoordEquiv.norm_map]
  exact fCoord_norm_le_one t

theorem fSeq_finite_support (t : ℝ) : (Function.support (fSeq t)).Finite := by
  have h : Function.support (fSeq t) = coordEquivNat '' Function.support (fCoordVal t) := by
    ext n
    simp only [Function.mem_support, Set.mem_image]
    constructor
    · intro hn
      exact ⟨coordEquivNat.symm n, hn, by simp⟩
    · rintro ⟨c, hc, rfl⟩
      simpa [fSeq, c0CoordEquiv, mkC0, fCoord, mkC0OfFiniteSupport] using hc
  rw [h]
  exact (fCoordVal_finite_support t).image coordEquivNat

/-- Any function `ℝ → Y` vanishing outside a countable set is measurable for any measurable space
structure on `Y` (in particular Borel measurable). -/
lemma measurable_of_vanishes_outside_countable {Y : Type*} [Zero Y] [MeasurableSpace Y]
    {g : ℝ → Y} {S : Set ℝ} (hS : S.Countable) (hg : ∀ t ∉ S, g t = 0) :
    Measurable g := by
  classical
  intro U _
  have heq : g ⁻¹' U = (if (0 : Y) ∈ U then Sᶜ else ∅) ∪ (S ∩ g ⁻¹' U) := by
    ext t
    by_cases ht : t ∈ S
    · simp [ht]
    · simp [ht, hg t ht]
  rw [heq]
  apply MeasurableSet.union
  · split_ifs
    · exact hS.measurableSet.compl
    · exact MeasurableSet.empty
  · exact (hS.mono Set.inter_subset_left).measurableSet

theorem fSeq_measurable [MeasurableSpace (ZeroAtInftyContinuousMap ℕ ℝ)] : Measurable fSeq := by
  refine measurable_of_vanishes_outside_countable countable_unionA_union_unionB ?_
  intro t ht
  simp [fSeq, fCoord_eq_zero_of_not_mem ht]

lemma fSeq_ae_eq_zero : fSeq =ᵐ[volume] (0 : ℝ → ZeroAtInftyContinuousMap ℕ ℝ) := by
  have hzero : volume (unionA ∪ unionB) = 0 := countable_unionA_union_unionB.measure_zero volume
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {t : ℝ | ¬ fSeq t = 0} ⊆ unionA ∪ unionB := by
    intro t ht
    by_contra hnot
    exact ht (by simp [fSeq, fCoord_eq_zero_of_not_mem hnot])
  exact measure_mono_null hsub hzero

theorem fSeq_integrableOn : IntegrableOn fSeq (Set.Icc (0 : ℝ) 1) volume := by
  have h : Integrable fSeq volume :=
    (integrable_zero ℝ (ZeroAtInftyContinuousMap ℕ ℝ) volume).congr fSeq_ae_eq_zero.symm
  exact h.integrableOn

theorem fSeq_setIntegral_eq_zero : ∫ t in Set.Icc (0 : ℝ) 1, fSeq t = 0 := by
  have h : fSeq =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (0 : ℝ → ZeroAtInftyContinuousMap ℕ ℝ) :=
    ae_restrict_of_ae fSeq_ae_eq_zero
  rw [integral_congr_ae h]
  simp

/-! ## Section 5: Lemma 2 — Exact Inclusion `[0, e_1] ∪ [0, e_2] ⊆ I(f)` -/

/-- Explicit selector of a point in `(a, b) \ (unionA ∪ unionB)` whenever `a < b`. -/
noncomputable def pickC (a b : ℝ) : ℝ :=
  open Classical in
  if (a + b) / 2 ∉ unionA ∪ unionB then (a + b) / 2
  else if (3 * a + b) / 4 ∉ unionA ∪ unionB then (3 * a + b) / 4
  else a + (b - a) / (2 + Real.sqrt 2)

lemma unionA_union_unionB_subset_rat {x : ℝ} (hx : x ∈ unionA ∪ unionB) :
    ∃ q : ℚ, (q : ℝ) = x := by
  rcases hx with hxA | hxB
  · rcases Set.mem_iUnion.mp hxA with ⟨r, hr⟩
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    refine ⟨((2 * j + 1 : ℕ) : ℚ) / ((2 ^ nExp r : ℕ) : ℚ), ?_⟩
    simp [dyadicPoint]
  · rcases Set.mem_iUnion.mp hxB with ⟨s, hs⟩
    rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
    refine ⟨((2 * j + 1 : ℕ) : ℚ) / ((2 ^ mExp s : ℕ) : ℚ), ?_⟩
    simp [dyadicPoint]

lemma sqrt_two_ne_rat (q : ℚ) : (q : ℝ) ≠ Real.sqrt 2 := by
  intro h
  have hsq : (q : ℝ) ^ 2 = 2 := by
    rw [h, Real.sq_sqrt (by norm_num)]
  have hq : q ^ 2 = 2 := by exact_mod_cast hsq
  have hnum : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden_ne : ((q.den : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (ne_of_gt q.pos))
    have h2 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      rw [hq_eq, div_pow, div_eq_iff hden_ne] at hq
      exact hq
    exact_mod_cast h2
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h1 := congrArg Int.natAbs hnum
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have h2dvd_of_sq : ∀ n : ℕ, 2 ∣ n ^ 2 → 2 ∣ n := by
    intro n ⟨m, hm⟩
    by_cases hmod : n % 2 = 0
    · exact Nat.dvd_of_mod_eq_zero hmod
    · have hodd : n = 2 * (n / 2) + 1 := by omega
      have hsq_odd : (2 * (n / 2) + 1) ^ 2 = 2 * (2 * (n / 2) ^ 2 + 2 * (n / 2)) + 1 := by ring
      rw [hodd, hsq_odd] at hm
      omega
  have h2a : 2 ∣ q.num.natAbs := h2dvd_of_sq _ ⟨q.den ^ 2, hnat⟩
  rcases h2a with ⟨k, hk⟩
  have hnat2 : 2 * k ^ 2 = q.den ^ 2 := by
    have hk2 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [hk, hk2] at hnat
    omega
  have h2b : 2 ∣ q.den := h2dvd_of_sq _ ⟨k ^ 2, hnat2.symm⟩
  have hg : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2b
  rw [q.reduced] at hg
  omega

lemma pickC_mem {a b : ℝ} (hab : a < b) :
    a < pickC a b ∧ pickC a b < b ∧ pickC a b ∉ unionA ∪ unionB := by
  classical
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdenom_gt : 1 < 2 + Real.sqrt 2 := by linarith
  unfold pickC
  by_cases h1 : (a + b) / 2 ∉ unionA ∪ unionB
  · rw [if_pos h1]
    exact ⟨by linarith, by linarith, h1⟩
  · rw [if_neg h1]
    by_cases h2 : (3 * a + b) / 4 ∉ unionA ∪ unionB
    · rw [if_pos h2]
      exact ⟨by linarith, by linarith, h2⟩
    · rw [if_neg h2]
      push Not at h1 h2
      refine ⟨?_, ?_, ?_⟩
      · have : 0 < (b - a) / (2 + Real.sqrt 2) := div_pos (by linarith) (by linarith)
        linarith
      · have : (b - a) / (2 + Real.sqrt 2) < b - a := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      · intro h3
        obtain ⟨q1, hq1⟩ := unionA_union_unionB_subset_rat h1
        obtain ⟨q2, hq2⟩ := unionA_union_unionB_subset_rat h2
        obtain ⟨q3, hq3⟩ := unionA_union_unionB_subset_rat h3
        have hba : b - a = ((4 * (q1 - q2) : ℚ) : ℝ) := by
          push_cast; linarith
        have ha : a = ((2 * q2 - q1 : ℚ) : ℝ) := by
          push_cast; linarith
        have hq3_sub : (q3 - (2 * q2 - q1) : ℝ) = (b - a) / (2 + Real.sqrt 2) := by
          linarith
        have hq3_ne : (q3 - (2 * q2 - q1) : ℝ) ≠ 0 := by
          rw [hq3_sub]
          exact ne_of_gt (div_pos (by linarith) (by linarith))
        have hsqrt_eq : Real.sqrt 2 = (((4 * (q1 - q2)) / (q3 - (2 * q2 - q1)) - 2 : ℚ) : ℝ) := by
          push_cast
          have h1' : (2 + Real.sqrt 2) * (q3 - (2 * q2 - q1) : ℝ) = ((4 * (q1 - q2) : ℚ) : ℝ) := by
            rw [hq3_sub, mul_div_cancel₀ _ (by linarith), hba]
          have h2' : 2 + Real.sqrt 2 = ((4 * (q1 - q2) : ℚ) : ℝ) / (q3 - (2 * q2 - q1) : ℝ) :=
            eq_div_of_mul_eq hq3_ne h1'
          push_cast at h2'
          linarith
        exact sqrt_two_ne_rat ((4 * (q1 - q2)) / (q3 - (2 * q2 - q1)) - 2) hsqrt_eq.symm

/-- Exact uniform partition with tags in `C` witnessing `0 ∈ LimitSet fCoord`. -/
noncomputable def zeroPartition (q : ℕ) : TaggedPartition where
  M := q + 1
  hM := Nat.succ_pos q
  t := fun i => (i.val : ℝ) / ((q + 1 : ℕ) : ℝ)
  t_mono := fun i j hij => by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hij
  t_zero := by simp
  t_last := div_self (by positivity)
  xi := fun j => pickC ((j.val : ℝ) / ((q + 1 : ℕ) : ℝ)) (((j.val + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ))
  xi_mem := fun j => by
    have hlt : (j.val : ℝ) / ((q + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) := by
      apply div_lt_div_of_pos_right _ (by positivity)
      push_cast; linarith
    have hm := pickC_mem hlt
    exact ⟨le_of_lt hm.1, le_of_lt hm.2.1⟩

lemma zero_mem_limitSet_fCoord : (0 : ZeroAtInftyContinuousMap Coord ℝ) ∈ LimitSet fCoord := by
  refine ⟨zeroPartition, ?_, ?_⟩
  · have hmesh : ∀ q : ℕ, (zeroPartition q).mesh = 1 / ((q + 1 : ℕ) : ℝ) := by
      intro q
      apply le_antisymm
      · rw [TaggedPartition.mesh_le_iff]
        intro j
        show (((j.val + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) - (j.val : ℝ) / ((q + 1 : ℕ) : ℝ) ≤ _
        rw [← sub_div]; push_cast; ring_nf; exact le_rfl
      · have h := (zeroPartition q).sub_le_mesh ⟨0, Nat.succ_pos q⟩
        simpa [zeroPartition] using h
    simp_rw [hmesh]
    have ht : Tendsto (fun q : ℕ => (1 : ℝ) / ((q : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Nat.cast_add, Nat.cast_one] using ht
  · have hsum : ∀ q : ℕ, riemannSum fCoord (zeroPartition q) = 0 := by
      intro q
      unfold riemannSum
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hlt : (j.val : ℝ) / ((q + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        push_cast; linarith
      have hnot : (zeroPartition q).xi j ∉ unionA ∪ unionB := (pickC_mem hlt).2.2
      simp [fCoord_eq_zero_of_not_mem hnot]
    simp_rw [hsum]
    exact tendsto_const_nhds

/-- Exact count lemma: when `k + 1 < e`, each level-`(k+1)` dyadic interval contains exactly
`2^(e - k - 2)` points of `L(e)`, so summing `1_D(ξ_j) - λ(D)` over `L(e)` vanishes identically. -/
lemma sum_dyadic_cancel {e k : ℕ} (hke : k + 1 < e) (S : Finset (Fin (2 ^ (k + 1)))) :
    ∑ j : Fin (2 ^ (e - 1)),
      ((open Classical in if inDyadicSet k S (dyadicPoint e j.val) then (1 : ℝ) else 0)
        - dyadicMeasure k S) = 0 := by
  classical
  set q : ℕ := 2 ^ (e - 1 - (k + 1))
  have hq_pos : 0 < q := by positivity
  have heq_pow : 2 ^ (e - 1) = 2 ^ (k + 1) * q := by
    rw [← pow_add]
    congr 1
    omega
  have heq_pow2 : 2 ^ e = 2 ^ (k + 1) * (2 * q) := by
    have h1 : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']
    rw [h1, heq_pow]; ring
  have hmem_iff : ∀ j : Fin (2 ^ (e - 1)),
      inDyadicSet k S (dyadicPoint e j.val) ↔
        (⟨j.val / q, by
          rw [Nat.div_lt_iff_lt_mul hq_pos, ← heq_pow]
          exact j.isLt⟩ : Fin (2 ^ (k + 1))) ∈ S := by
    intro j
    set i0 : Fin (2 ^ (k + 1)) :=
      ⟨j.val / q, by
        rw [Nat.div_lt_iff_lt_mul hq_pos, ← heq_pow]
        exact j.isLt⟩
    have hcell : ∀ i : Fin (2 ^ (k + 1)),
        ((i.val : ℝ) / (2 ^ (k + 1) : ℝ) ≤ dyadicPoint e j.val ∧
          dyadicPoint e j.val < ((i.val : ℝ) + 1) / (2 ^ (k + 1) : ℝ)) ↔ i = i0 := by
      intro i
      unfold dyadicPoint
      have hpos1 : (0 : ℝ) < (2 ^ (k + 1) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < (2 ^ e : ℝ) := by positivity
      have hcast : (2 ^ e : ℝ) = (2 ^ (k + 1) : ℝ) * ((2 * q : ℕ) : ℝ) := by
        exact_mod_cast heq_pow2
      have hle_iff : (i.val : ℝ) / (2 ^ (k + 1) : ℝ) ≤ (2 * j.val + 1 : ℝ) / (2 ^ e : ℝ) ↔
          i.val * (2 * q) ≤ 2 * j.val + 1 := by
        rw [div_le_div_iff₀ hpos1 hpos2, hcast,
          show (i.val : ℝ) * ((2 ^ (k + 1) : ℝ) * ((2 * q : ℕ) : ℝ)) =
            ((i.val * (2 * q) : ℕ) : ℝ) * (2 ^ (k + 1) : ℝ) by push_cast; ring,
          mul_le_mul_iff_left₀ hpos1]
        have h' : ((i.val * (2 * q) : ℕ) : ℝ) ≤ ((2 * j.val + 1 : ℕ) : ℝ) ↔
            i.val * (2 * q) ≤ 2 * j.val + 1 := Nat.cast_le
        simpa [Nat.cast_add, Nat.cast_mul] using h'
      have hlt_iff : (2 * j.val + 1 : ℝ) / (2 ^ e : ℝ) < ((i.val : ℝ) + 1) / (2 ^ (k + 1) : ℝ) ↔
          2 * j.val + 1 < (i.val + 1) * (2 * q) := by
        rw [div_lt_div_iff₀ hpos2 hpos1, hcast,
          show ((i.val : ℝ) + 1) * ((2 ^ (k + 1) : ℝ) * ((2 * q : ℕ) : ℝ)) =
            (((i.val + 1) * (2 * q) : ℕ) : ℝ) * (2 ^ (k + 1) : ℝ) by push_cast; ring,
          mul_lt_mul_iff_left₀ hpos1]
        have h' : ((2 * j.val + 1 : ℕ) : ℝ) < (((i.val + 1) * (2 * q) : ℕ) : ℝ) ↔
            2 * j.val + 1 < (i.val + 1) * (2 * q) := Nat.cast_lt
        simpa [Nat.cast_add, Nat.cast_mul] using h'
      rw [hle_iff, hlt_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have hm1 : i.val * (2 * q) = 2 * (i.val * q) := by ring
        have hm2 : (i.val + 1) * (2 * q) = 2 * ((i.val + 1) * q) := by ring
        have h1' : i.val * q ≤ j.val := by omega
        have h2' : j.val < (i.val + 1) * q := by omega
        ext
        show i.val = j.val / q
        symm
        exact Nat.div_eq_of_lt_le h1' h2'
      · rintro rfl
        have hdiv : i0.val * q ≤ j.val := Nat.div_mul_le_self j.val q
        have hmod : j.val < (i0.val + 1) * q := by
          have := Nat.lt_div_mul_add (a := j.val) hq_pos
          have hm : (j.val / q + 1) * q = j.val / q * q + q := by ring
          dsimp [i0]
          omega
        have hm1 : i0.val * (2 * q) = 2 * (i0.val * q) := by ring
        have hm2 : (i0.val + 1) * (2 * q) = 2 * ((i0.val + 1) * q) := by ring
        omega
    constructor
    · rintro ⟨i, hiS, hbounds⟩
      rwa [← (hcell i).mp hbounds]
    · intro hi0
      exact ⟨i0, hi0, (hcell i0).mpr rfl⟩
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcount :
      (∑ j : Fin (2 ^ (e - 1)), if inDyadicSet k S (dyadicPoint e j.val) then (1 : ℝ) else 0) =
        (S.card : ℝ) * (q : ℝ) := by
    simp_rw [hmem_iff]
    rw [Finset.sum_boole]
    have hcard_eq : (Finset.univ.filter (fun j : Fin (2 ^ (e - 1)) =>
        (⟨j.val / q, by
          rw [Nat.div_lt_iff_lt_mul hq_pos, ← heq_pow]
          exact j.isLt⟩ : Fin (2 ^ (k + 1))) ∈ S)).card = S.card * q := by
      let φ : Fin (2 ^ (e - 1)) ≃ Fin (2 ^ (k + 1)) × Fin q :=
        (finCongr heq_pow).trans finProdFinEquiv.symm
      have hφ_fst : ∀ j : Fin (2 ^ (e - 1)), (φ j).1.val = j.val / q := by
        intro j
        simp [φ, finProdFinEquiv]
      have hcard_prod : (S ×ˢ (Finset.univ : Finset (Fin q))).card = S.card * q := by
        simp [Finset.card_product]
      rw [← hcard_prod]
      refine Finset.card_bij (fun j _ => φ j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_product, Finset.mem_univ, and_true]
        convert hj using 1
        ext
        exact hφ_fst j
      · intro j₁ _ j₂ _ h
        exact φ.injective h
      · intro p hp
        refine ⟨φ.symm p, ?_, by simp⟩
        simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (φ (φ.symm p)).1.val = (φ.symm p).val / q := hφ_fst (φ.symm p)
        simp only [Equiv.apply_symm_apply] at h1
        convert hp using 1
        ext
        exact h1.symm
    exact_mod_cast hcard_eq
  rw [hcount]
  unfold dyadicMeasure
  have hcast : ((2 ^ (e - 1) : ℕ) : ℝ) = (2 ^ (k + 1) : ℝ) * (q : ℝ) := by
    exact_mod_cast heq_pow
  rw [hcast]
  field_simp
  ring

/-- Uniform dyadic midpoint partition `P_e^(1)` of `[0, 1]` at level `e ≥ 1` with tags in `L(e)`. -/
noncomputable def fullDyadicPartition (e : ℕ) (he : 1 ≤ e) : TaggedPartition where
  M := 2 ^ (e - 1)
  hM := by positivity
  t := fun i => (i.val : ℝ) / (2 ^ (e - 1) : ℝ)
  t_mono := fun i j hij => by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hij
  t_zero := by simp
  t_last := by simp
  xi := fun j => dyadicPoint e j.val
  xi_mem := fun j => by
    unfold dyadicPoint
    have hpow : (2 ^ e : ℝ) = 2 * (2 ^ (e - 1) : ℝ) := by
      have : (2 : ℕ) ^ e = 2 * 2 ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
      exact_mod_cast this
    rw [hpow]
    have hpos : (0 : ℝ) < (2 ^ (e - 1) : ℝ) := by positivity
    constructor
    · rw [div_le_div_iff₀ hpos (by positivity)]; simp only [Fin.val_castSucc]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) hpos]; simp only [Fin.val_succ]; push_cast; nlinarith

lemma fullDyadicPartition_mesh (e : ℕ) (he : 1 ≤ e) :
    (fullDyadicPartition e he).mesh = 1 / (2 ^ (e - 1) : ℝ) := by
  apply le_antisymm
  · rw [TaggedPartition.mesh_le_iff]
    intro j
    show (((j.val + 1 : ℕ) : ℝ) / (2 ^ (e - 1) : ℝ)) - (j.val : ℝ) / (2 ^ (e - 1) : ℝ) ≤ _
    rw [← sub_div]; push_cast; ring_nf; exact le_rfl
  · have h := (fullDyadicPartition e he).sub_le_mesh ⟨0, Nat.two_pow_pos _⟩
    change ((1 : ℕ) : ℝ) / (2 ^ (e - 1) : ℝ) - ((0 : ℕ) : ℝ) / (2 ^ (e - 1) : ℝ) ≤
      (fullDyadicPartition e he).mesh at h
    push_cast at h
    rw [zero_div, sub_zero] at h
    exact h

/-- Grid points for the three-piece symmetric dyadic partition `P_e^(α)`. -/
noncomputable def scaledGrid (N : ℕ) (α : ℝ) (m : ℕ) : ℝ :=
  if m % 3 = 0 then (m / 3 : ℕ) * (1 / (N : ℝ))
  else if m % 3 = 1 then ((m / 3 : ℕ) + (1 - α) / 2) * (1 / (N : ℝ))
  else ((m / 3 : ℕ) + (1 + α) / 2) * (1 / (N : ℝ))

lemma scaledGrid_step {N : ℕ} (hN : 0 < N) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m : ℕ) :
    scaledGrid N α m < scaledGrid N α (m + 1) := by
  have hh_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  unfold scaledGrid
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0m | h1m | h2m
  · have hd : (m + 1) / 3 = m / 3 := by omega
    have hr : (m + 1) % 3 = 1 := by omega
    simp only [h0m, hr, hd, ite_true, ite_false, one_ne_zero]
    nlinarith
  · have hd : (m + 1) / 3 = m / 3 := by omega
    have hr : (m + 1) % 3 = 2 := by omega
    have hne1 : (2 : ℕ) ≠ 0 := by omega
    have hne2 : (2 : ℕ) ≠ 1 := by omega
    simp only [h1m, hr, hd, ite_true, ite_false, one_ne_zero, hne1, hne2]
    nlinarith
  · have hd : (m + 1) / 3 = m / 3 + 1 := by omega
    have hr : (m + 1) % 3 = 0 := by omega
    have hne1 : (2 : ℕ) ≠ 0 := by omega
    have hne2 : (2 : ℕ) ≠ 1 := by omega
    simp only [h2m, hr, hd, ite_true, ite_false, hne1, hne2]
    push_cast
    nlinarith

lemma scaledGrid_sub_le {N : ℕ} (hN : 0 < N) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (m : ℕ) :
    scaledGrid N α (m + 1) - scaledGrid N α m ≤ 1 / (N : ℝ) := by
  have hh_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  unfold scaledGrid
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0m | h1m | h2m
  · have hd : (m + 1) / 3 = m / 3 := by omega
    have hr : (m + 1) % 3 = 1 := by omega
    simp only [h0m, hr, hd, ite_true, ite_false, one_ne_zero]
    nlinarith
  · have hd : (m + 1) / 3 = m / 3 := by omega
    have hr : (m + 1) % 3 = 2 := by omega
    have hne1 : (2 : ℕ) ≠ 0 := by omega
    have hne2 : (2 : ℕ) ≠ 1 := by omega
    simp only [h1m, hr, hd, ite_true, ite_false, one_ne_zero, hne1, hne2]
    nlinarith
  · have hd : (m + 1) / 3 = m / 3 + 1 := by omega
    have hr : (m + 1) % 3 = 0 := by omega
    have hne1 : (2 : ℕ) ≠ 0 := by omega
    have hne2 : (2 : ℕ) ≠ 1 := by omega
    simp only [h2m, hr, hd, ite_true, ite_false, hne1, hne2]
    push_cast
    nlinarith

lemma scaledGrid_mono {N : ℕ} (hN : 0 < N) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Monotone (scaledGrid N α) := by
  refine monotone_nat_of_le_succ (fun m => le_of_lt (scaledGrid_step hN h0 h1 m))

/-- Three-piece symmetric dyadic partition `P_e^(α)` for `0 < α < 1`, placing length `α / 2^(e-1)`
on each tag `ξ_j ∈ L(e)` and filling the flanking pieces with `C`-tags. -/
noncomputable def scaledDyadicPartition (e : ℕ) (he : 1 ≤ e) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    TaggedPartition where
  M := 3 * 2 ^ (e - 1)
  hM := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  t := fun idx => scaledGrid (2 ^ (e - 1)) α idx.val
  t_mono := fun a b hab => scaledGrid_mono (Nat.two_pow_pos _) h0 h1 hab
  t_zero := by simp [scaledGrid]
  t_last := by
    have hd : (3 * 2 ^ (e - 1)) / 3 = 2 ^ (e - 1) := by omega
    have hr : (3 * 2 ^ (e - 1)) % 3 = 0 := by omega
    dsimp
    unfold scaledGrid
    simp only [hr, hd, ite_true]
    have hNne : ((2 ^ (e - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  xi := fun idx =>
    if idx.val % 3 = 1 then dyadicPoint e (idx.val / 3)
    else pickC (scaledGrid (2 ^ (e - 1)) α idx.val) (scaledGrid (2 ^ (e - 1)) α (idx.val + 1))
  xi_mem := fun idx => by
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs with hr
    · have hd1 : (idx.val + 1) / 3 = idx.val / 3 := by omega
      have hr1 : (idx.val + 1) % 3 = 2 := by omega
      have hne1 : (2 : ℕ) ≠ 0 := by omega
      have hne2 : (2 : ℕ) ≠ 1 := by omega
      have hpow : (2 ^ e : ℝ) = 2 * ((2 ^ (e - 1) : ℕ) : ℝ) := by
        have : (2 : ℕ) ^ e = 2 * 2 ^ (e - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
        exact_mod_cast this
      have hh_pos : (0 : ℝ) < 1 / ((2 ^ (e - 1) : ℕ) : ℝ) := by positivity
      have hxi_eq : dyadicPoint e (idx.val / 3) =
          ((idx.val / 3 : ℕ) + 1 / 2 : ℝ) * (1 / ((2 ^ (e - 1) : ℕ) : ℝ)) := by
        unfold dyadicPoint
        rw [hpow]
        have hNne : ((2 ^ (e - 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      unfold scaledGrid
      simp only [hr, hr1, hd1, ite_true, ite_false, one_ne_zero, hne1, hne2, hxi_eq]
      constructor <;> nlinarith
    · have hlt := scaledGrid_step (Nat.two_pow_pos (e - 1)) h0 h1 idx.val
      have hm := pickC_mem hlt
      exact ⟨le_of_lt hm.1, le_of_lt hm.2.1⟩

lemma scaledDyadicPartition_mesh_le (e : ℕ) (he : 1 ≤ e) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    (scaledDyadicPartition e he α h0 h1).mesh ≤ 1 / (2 ^ (e - 1) : ℝ) := by
  rw [TaggedPartition.mesh_le_iff]
  intro idx
  change scaledGrid (2 ^ (e - 1)) α idx.succ.val - scaledGrid (2 ^ (e - 1)) α idx.castSucc.val ≤ _
  rw [Fin.val_succ, Fin.val_castSucc]
  simpa using scaledGrid_sub_le (Nat.two_pow_pos (e - 1)) h0 h1 idx.val

lemma riemannSum_scaledDyadicPartition (e : ℕ) (he : 1 ≤ e) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    riemannSum fCoord (scaledDyadicPartition e he α h0 h1) =
      (α / (2 ^ (e - 1) : ℝ)) • ∑ j : Fin (2 ^ (e - 1)), fCoord (dyadicPoint e j.val) := by
  classical
  set P := scaledDyadicPartition e he α h0 h1
  have hmid_zero : ∀ idx : Fin P.M, idx.val % 3 ≠ 1 → fCoord (P.xi idx) = 0 := by
    intro idx hr
    have hxi : P.xi idx =
        pickC (scaledGrid (2 ^ (e - 1)) α idx.val) (scaledGrid (2 ^ (e - 1)) α (idx.val + 1)) := by
      change (if idx.val % 3 = 1 then _ else _) = _
      rw [if_neg hr]
    rw [hxi]
    exact fCoord_eq_zero_of_not_mem
      (pickC_mem (scaledGrid_step (Nat.two_pow_pos (e - 1)) h0 h1 idx.val)).2.2
  unfold riemannSum
  rw [← Finset.sum_filter_of_ne (p := fun idx : Fin P.M => idx.val % 3 = 1)]
  · rw [Finset.smul_sum]
    refine Finset.sum_bij (fun idx _ => ⟨idx.val / 3, by
      have : idx.val < 3 * 2 ^ (e - 1) := idx.isLt
      omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hdiv : i₁.val / 3 = i₂.val / 3 := congrArg Fin.val hEq
      ext; omega
    · intro j _
      refine ⟨⟨3 * j.val + 1, by
        have := j.isLt
        change 3 * j.val + 1 < 3 * 2 ^ (e - 1)
        omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      have hlen : P.t idx.succ - P.t idx.castSucc = α / (2 ^ (e - 1) : ℝ) := by
        have hd : (idx.val + 1) / 3 = idx.val / 3 := by omega
        have hr : (idx.val + 1) % 3 = 2 := by omega
        have hne1 : (2 : ℕ) ≠ 0 := by omega
        have hne2 : (2 : ℕ) ≠ 1 := by omega
        change scaledGrid (2 ^ (e - 1)) α (idx.val + 1) - scaledGrid (2 ^ (e - 1)) α idx.val = _
        unfold scaledGrid
        simp only [hidx, hr, hd, ite_true, ite_false, one_ne_zero, hne1, hne2]
        push_cast
        ring
      have hxi : P.xi idx = dyadicPoint e (idx.val / 3) := by
        change (if idx.val % 3 = 1 then dyadicPoint e (idx.val / 3) else _) = _
        rw [if_pos hidx]
      rw [hlen, hxi]
  · intro idx _ hne
    by_contra hr
    exact hne (by simp [hmid_zero idx hr])

lemma sum_fCoord_setA (r : ℕ) :
    (1 / (2 ^ (nExp r - 1) : ℝ)) • ∑ j : Fin (2 ^ (nExp r - 1)), fCoord (dyadicPoint (nExp r) j.val) =
      e1Coord := by
  ext c
  rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, c0_eval_sum]
  have hmemA : ∀ j : Fin (2 ^ (nExp r - 1)), dyadicPoint (nExp r) j.val ∈ setA r := by
    intro j
    exact Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩
  cases c with
  | e1 =>
      have h1 : ∀ j : Fin (2 ^ (nExp r - 1)), fCoord (dyadicPoint (nExp r) j.val) .e1 = 1 := by
        intro j
        simp [fCoord_apply_e1, unionA, Set.mem_iUnion.mpr ⟨r, hmemA j⟩]
      simp_rw [h1]
      simp [e1Coord, mkC0OfFiniteSupport, mkC0]
  | e2 =>
      have h2 : ∀ j : Fin (2 ^ (nExp r - 1)), fCoord (dyadicPoint (nExp r) j.val) .e2 = 0 := by
        intro j
        have hnotB : dyadicPoint (nExp r) j.val ∉ unionB :=
          Set.disjoint_left.mp disjoint_unionA_unionB (Set.mem_iUnion.mpr ⟨r, hmemA j⟩)
        simp [fCoord_apply_e2, hnotB]
      simp [h2, e1Coord, mkC0OfFiniteSupport, mkC0]
  | aux b k S =>
      cases b with
      | true =>
          have h0 : ∀ j : Fin (2 ^ (nExp r - 1)),
              fCoord (dyadicPoint (nExp r) j.val) (.aux true k S) = 0 := by
            intro j
            have hnotB : dyadicPoint (nExp r) j.val ∉ unionB :=
              Set.disjoint_left.mp disjoint_unionA_unionB (Set.mem_iUnion.mpr ⟨r, hmemA j⟩)
            exact fCoord_apply_aux_B_of_not_unionB hnotB k S
          simp [h0, e1Coord, mkC0OfFiniteSupport, mkC0]
      | false =>
          by_cases hkn : k + 1 < nExp r
          · have hval : ∀ j : Fin (2 ^ (nExp r - 1)),
                fCoord (dyadicPoint (nExp r) j.val) (.aux false k S) =
                  (open Classical in if inDyadicSet k S (dyadicPoint (nExp r) j.val) then 1 else 0)
                    - dyadicMeasure k S := by
              intro j
              rw [fCoord_apply_aux_A_of_mem_setA (hmemA j) k S, if_pos hkn]
            simp_rw [hval]
            rw [sum_dyadic_cancel hkn S, mul_zero]
            simp [e1Coord, mkC0OfFiniteSupport, mkC0]
          · have hval : ∀ j : Fin (2 ^ (nExp r - 1)),
                fCoord (dyadicPoint (nExp r) j.val) (.aux false k S) = 0 := by
              intro j
              rw [fCoord_apply_aux_A_of_mem_setA (hmemA j) k S, if_neg hkn]
            simp [hval, e1Coord, mkC0OfFiniteSupport, mkC0]

lemma sum_fCoord_setB (s : ℕ) :
    (1 / (2 ^ (mExp s - 1) : ℝ)) • ∑ j : Fin (2 ^ (mExp s - 1)), fCoord (dyadicPoint (mExp s) j.val) =
      e2Coord := by
  ext c
  rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, c0_eval_sum]
  have hmemB : ∀ j : Fin (2 ^ (mExp s - 1)), dyadicPoint (mExp s) j.val ∈ setB s := by
    intro j
    exact Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩
  cases c with
  | e1 =>
      have h1 : ∀ j : Fin (2 ^ (mExp s - 1)), fCoord (dyadicPoint (mExp s) j.val) .e1 = 0 := by
        intro j
        have hnotA : dyadicPoint (mExp s) j.val ∉ unionA :=
          Set.disjoint_right.mp disjoint_unionA_unionB (Set.mem_iUnion.mpr ⟨s, hmemB j⟩)
        simp [fCoord_apply_e1, hnotA]
      simp [h1, e2Coord, mkC0OfFiniteSupport, mkC0]
  | e2 =>
      have h2 : ∀ j : Fin (2 ^ (mExp s - 1)), fCoord (dyadicPoint (mExp s) j.val) .e2 = 1 := by
        intro j
        simp [fCoord_apply_e2, unionB, Set.mem_iUnion.mpr ⟨s, hmemB j⟩]
      simp_rw [h2]
      simp [e2Coord, mkC0OfFiniteSupport, mkC0]
  | aux b k S =>
      cases b with
      | false =>
          have h0 : ∀ j : Fin (2 ^ (mExp s - 1)),
              fCoord (dyadicPoint (mExp s) j.val) (.aux false k S) = 0 := by
            intro j
            have hnotA : dyadicPoint (mExp s) j.val ∉ unionA :=
              Set.disjoint_right.mp disjoint_unionA_unionB (Set.mem_iUnion.mpr ⟨s, hmemB j⟩)
            exact fCoord_apply_aux_A_of_not_unionA hnotA k S
          simp [h0, e2Coord, mkC0OfFiniteSupport, mkC0]
      | true =>
          by_cases hkm : k + 1 < mExp s
          · have hval : ∀ j : Fin (2 ^ (mExp s - 1)),
                fCoord (dyadicPoint (mExp s) j.val) (.aux true k S) =
                  (open Classical in if inDyadicSet k S (dyadicPoint (mExp s) j.val) then 1 else 0)
                    - dyadicMeasure k S := by
              intro j
              rw [fCoord_apply_aux_B_of_mem_setB (hmemB j) k S, if_pos hkm]
            simp_rw [hval]
            rw [sum_dyadic_cancel hkm S, mul_zero]
            simp [e2Coord, mkC0OfFiniteSupport, mkC0]
          · have hval : ∀ j : Fin (2 ^ (mExp s - 1)),
                fCoord (dyadicPoint (mExp s) j.val) (.aux true k S) = 0 := by
              intro j
              rw [fCoord_apply_aux_B_of_mem_setB (hmemB j) k S, if_neg hkm]
            simp [hval, e2Coord, mkC0OfFiniteSupport, mkC0]

lemma tendsto_inv_two_pow_sub_one (exp : ℕ → ℕ) (hmono : StrictMono exp) :
    Tendsto (fun r => (1 : ℝ) / (2 ^ (exp r - 1) : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun r => exp r - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun r hr => ?_⟩
    have hle : r ≤ exp r := hmono.id_le r
    omega
  have hcomp := h1.comp h2
  convert hcomp using 1
  ext r
  simp [one_div, inv_pow]

lemma smul_e1Coord_mem_limitSet {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α • e1Coord ∈ LimitSet fCoord := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simpa using zero_mem_limitSet_fCoord
  · rcases eq_or_lt_of_le h1 with rfl | h1'
    · refine ⟨fun r => fullDyadicPartition (nExp r) (by have := nExp_ge_36 r; omega), ?_, ?_⟩
      · simp_rw [fullDyadicPartition_mesh]
        exact tendsto_inv_two_pow_sub_one nExp nExp_strictMono
      · have hsum : ∀ r, riemannSum fCoord
            (fullDyadicPartition (nExp r) (by have := nExp_ge_36 r; omega)) = e1Coord := by
          intro r
          rw [← sum_fCoord_setA r]
          unfold riemannSum
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          congr 1
          show (((j.val + 1 : ℕ) : ℝ) / (2 ^ (nExp r - 1) : ℝ)) -
              (j.val : ℝ) / (2 ^ (nExp r - 1) : ℝ) = 1 / (2 ^ (nExp r - 1) : ℝ)
          rw [← sub_div]; push_cast; ring
        simp_rw [hsum, one_smul]
        exact tendsto_const_nhds
    · refine ⟨fun r => scaledDyadicPartition (nExp r) (by have := nExp_ge_36 r; omega) α h0' h1',
        ?_, ?_⟩
      · refine squeeze_zero (fun r => (scaledDyadicPartition _ _ α h0' h1').mesh_nonneg)
          (fun r => scaledDyadicPartition_mesh_le _ _ α h0' h1')
          (tendsto_inv_two_pow_sub_one nExp nExp_strictMono)
      · have hsum : ∀ r, riemannSum fCoord
            (scaledDyadicPartition (nExp r) (by have := nExp_ge_36 r; omega) α h0' h1') =
            α • e1Coord := by
          intro r
          rw [riemannSum_scaledDyadicPartition, ← sum_fCoord_setA r, smul_smul]
          congr 1
          ring
        simp_rw [hsum]
        exact tendsto_const_nhds

lemma smul_e2Coord_mem_limitSet {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    β • e2Coord ∈ LimitSet fCoord := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simpa using zero_mem_limitSet_fCoord
  · rcases eq_or_lt_of_le h1 with rfl | h1'
    · refine ⟨fun s => fullDyadicPartition (mExp s) (by have := mExp_ge_49 s; omega), ?_, ?_⟩
      · simp_rw [fullDyadicPartition_mesh]
        exact tendsto_inv_two_pow_sub_one mExp mExp_strictMono
      · have hsum : ∀ s, riemannSum fCoord
            (fullDyadicPartition (mExp s) (by have := mExp_ge_49 s; omega)) = e2Coord := by
          intro s
          rw [← sum_fCoord_setB s]
          unfold riemannSum
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          congr 1
          show (((j.val + 1 : ℕ) : ℝ) / (2 ^ (mExp s - 1) : ℝ)) -
              (j.val : ℝ) / (2 ^ (mExp s - 1) : ℝ) = 1 / (2 ^ (mExp s - 1) : ℝ)
          rw [← sub_div]; push_cast; ring
        simp_rw [hsum, one_smul]
        exact tendsto_const_nhds
    · refine ⟨fun s => scaledDyadicPartition (mExp s) (by have := mExp_ge_49 s; omega) β h0' h1',
        ?_, ?_⟩
      · refine squeeze_zero (fun s => (scaledDyadicPartition _ _ β h0' h1').mesh_nonneg)
          (fun s => scaledDyadicPartition_mesh_le _ _ β h0' h1')
          (tendsto_inv_two_pow_sub_one mExp mExp_strictMono)
      · have hsum : ∀ s, riemannSum fCoord
            (scaledDyadicPartition (mExp s) (by have := mExp_ge_49 s; omega) β h0' h1') =
            β • e2Coord := by
          intro s
          rw [riemannSum_scaledDyadicPartition, ← sum_fCoord_setB s, smul_smul]
          congr 1
          ring
        simp_rw [hsum]
        exact tendsto_const_nhds

/-! ## Section 6: Lemma 3 — Non-Degenerate Tag Intervals and Inner Dyadic Approximation -/

/-- Non-degenerate intervals of `P` whose tag equals a fixed point `x` number at most two,
and if two exist they meet at `x`. -/
lemma tag_fiber_structure (P : TaggedPartition) (x : ℝ) :
    let Sx := Finset.univ.filter (fun j : Fin P.M => P.t j.castSucc < P.t j.succ ∧ P.xi j = x)
    ∀ hne : Sx.Nonempty,
      let jmin := Sx.min' hne
      let jmax := Sx.max' hne
      (∀ j ∈ Sx, j = jmin ∨ j = jmax) ∧
      (jmin < jmax → P.t jmin.succ = P.t jmax.castSucc) ∧
      (∑ j ∈ Sx, (P.t j.succ - P.t j.castSucc) = P.t jmax.succ - P.t jmin.castSucc) ∧
      (∑ j ∈ Sx, (P.t j.succ - P.t j.castSucc) ≤ 2 * P.mesh) := by
  intro Sx hne jmin jmax
  have hjmin_mem : jmin ∈ Sx := Finset.min'_mem Sx hne
  have hjmax_mem : jmax ∈ Sx := Finset.max'_mem Sx hne
  have hjmin_xi : P.xi jmin = x := (Finset.mem_filter.mp hjmin_mem).2.2
  have hjmax_xi : P.xi jmax = x := (Finset.mem_filter.mp hjmax_mem).2.2
  have h1 : ∀ j ∈ Sx, j = jmin ∨ j = jmax := by
    intro j hj
    have hle1 : jmin ≤ j := Finset.min'_le Sx j hj
    have hle2 : j ≤ jmax := Finset.le_max' Sx j hj
    by_contra hneither
    push Not at hneither
    have hlt1 : jmin < j := lt_of_le_of_ne hle1 (Ne.symm hneither.1)
    have hlt2 : j < jmax := lt_of_le_of_ne hle2 hneither.2
    have hpos : P.t j.castSucc < P.t j.succ := (Finset.mem_filter.mp hj).2.1
    have ha : x ≤ P.t j.castSucc := by
      calc x = P.xi jmin := hjmin_xi.symm
        _ ≤ P.t jmin.succ := (P.xi_mem jmin).2
        _ ≤ P.t j.castSucc := P.t_mono (Nat.succ_le_of_lt hlt1)
    have hb : P.t j.succ ≤ x := by
      calc P.t j.succ ≤ P.t jmax.castSucc := P.t_mono (Nat.succ_le_of_lt hlt2)
        _ ≤ P.xi jmax := (P.xi_mem jmax).1
        _ = x := hjmax_xi
    linarith
  have h2 : jmin < jmax → P.t jmin.succ = P.t jmax.castSucc := by
    intro hlt
    have ha : x ≤ P.t jmin.succ := hjmin_xi ▸ (P.xi_mem jmin).2
    have hb : P.t jmin.succ ≤ P.t jmax.castSucc := P.t_mono (Nat.succ_le_of_lt hlt)
    have hc : P.t jmax.castSucc ≤ x := hjmax_xi ▸ (P.xi_mem jmax).1
    linarith
  have h3 : ∑ j ∈ Sx, (P.t j.succ - P.t j.castSucc) = P.t jmax.succ - P.t jmin.castSucc := by
    by_cases heq : jmin = jmax
    · have hSx : Sx = {jmin} := by
        ext j
        simp only [Finset.mem_singleton]
        exact ⟨fun hj => (h1 j hj).elim id (fun h => h.trans heq.symm), fun h => h ▸ hjmin_mem⟩
      rw [hSx, Finset.sum_singleton, heq]
    · have hlt : jmin < jmax := lt_of_le_of_ne (Finset.min'_le Sx jmax hjmax_mem) heq
      have hSx : Sx = {jmin, jmax} := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨h1 j, fun h => h.elim (fun e => e ▸ hjmin_mem) (fun e => e ▸ hjmax_mem)⟩
      rw [hSx, Finset.sum_pair heq, h2 hlt]
      ring
  have h4 : ∑ j ∈ Sx, (P.t j.succ - P.t j.castSucc) ≤ 2 * P.mesh := by
    by_cases heq : jmin = jmax
    · have hSx : Sx = {jmin} := by
        ext j
        simp only [Finset.mem_singleton]
        exact ⟨fun hj => (h1 j hj).elim id (fun h => h.trans heq.symm), fun h => h ▸ hjmin_mem⟩
      rw [hSx, Finset.sum_singleton]
      linarith [P.sub_le_mesh jmin, P.mesh_nonneg]
    · have hSx : Sx = {jmin, jmax} := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨h1 j, fun h => h.elim (fun e => e ▸ hjmin_mem) (fun e => e ▸ hjmax_mem)⟩
      rw [hSx, Finset.sum_pair heq]
      linarith [P.sub_le_mesh jmin, P.sub_le_mesh jmax]
  exact ⟨h1, h2, h3, h4⟩

/-- Total length of intervals of `P` whose tags lie in a finite set `F` is at most `2 * |F| * δ(P)`. -/
lemma sum_lengths_mem_finset_le (P : TaggedPartition) (F : Finset ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ F), (P.t j.succ - P.t j.castSucc) ≤
      2 * (F.card : ℝ) * P.mesh := by
  classical
  let SU := Finset.univ.filter (fun j : Fin P.M => P.t j.castSucc < P.t j.succ ∧ P.xi j ∈ F)
  have hEq : ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ F),
      (P.t j.succ - P.t j.castSucc) = ∑ j ∈ SU, (P.t j.succ - P.t j.castSucc) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      simp only [SU, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2
    · intro j hj hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [SU, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hle : P.t j.castSucc ≤ P.t j.succ := P.t_mono (Fin.castSucc_le_succ j)
      have hge : P.t j.succ ≤ P.t j.castSucc := le_of_not_gt (fun hlt => hnot ⟨hlt, hj⟩)
      linarith
  rw [hEq]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := SU) (t := F) (g := P.xi)
    (fun j hj => (Finset.mem_filter.mp hj).2.2)
    (fun j => P.t j.succ - P.t j.castSucc)
  rw [← hfib]
  calc ∑ x ∈ F, ∑ j ∈ SU.filter (fun j => P.xi j = x), (P.t j.succ - P.t j.castSucc)
      ≤ ∑ _x ∈ F, (2 * P.mesh) := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        have hSx_eq : SU.filter (fun j => P.xi j = x) =
            Finset.univ.filter (fun j : Fin P.M => P.t j.castSucc < P.t j.succ ∧ P.xi j = x) := by
          ext j
          simp only [SU, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨hlt, _⟩, hxi⟩ => ⟨hlt, hxi⟩, fun ⟨hlt, hxi⟩ => ⟨⟨hlt, hxi ▸ hx⟩, hxi⟩⟩
        rw [hSx_eq]
        by_cases hne : (Finset.univ.filter (fun j : Fin P.M =>
            P.t j.castSucc < P.t j.succ ∧ P.xi j = x)).Nonempty
        · exact (tag_fiber_structure P x hne).2.2.2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          linarith [P.mesh_nonneg]
    _ = 2 * (F.card : ℝ) * P.mesh := by
        simp [nsmul_eq_mul]; ring

/-- Lemma 3 (Inner Dyadic Approximation & Tag Separation):
For any tagged partition `P`, finite tag set `F`, and level `k + 1 ≥ 1`, there exists
`D_out ⊆ Fin (2^(k+1))` whose complement `D` satisfies:
1. `dyadicMeasure k D_out ≥ (∑_{ξ_j ∈ F} (t_{j+1} - t_j)) - 2 * |F| / 2^(k+1)`;
2. Every non-degenerate interval of `P` with tag `ξ_j ∈ [0, 1) \ F` satisfies `inDyadicSet k D (ξ_j)`. -/
lemma inner_dyadic_approx (P : TaggedPartition) (F : Finset ℝ) (k : ℕ) :
    ∃ D_out : Finset (Fin (2 ^ (k + 1))),
      let D := Finset.univ \ D_out
      (∑ j ∈ Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ F), (P.t j.succ - P.t j.castSucc))
        - 2 * (F.card : ℝ) / (2 ^ (k + 1) : ℝ) ≤ dyadicMeasure k D_out ∧
      ∀ j : Fin P.M, P.t j.castSucc < P.t j.succ → P.xi j ∉ F →
        0 ≤ P.xi j → P.xi j < 1 → inDyadicSet k D (P.xi j) := by
  classical
  let SU := Finset.univ.filter (fun j : Fin P.M => P.t j.castSucc < P.t j.succ ∧ P.xi j ∈ F)
  let Sx (x : ℝ) := Finset.univ.filter (fun j : Fin P.M => P.t j.castSucc < P.t j.succ ∧ P.xi j = x)
  let F_act := F.filter (fun x => (Sx x).Nonempty)
  let L (x : ℝ) : ℝ := if h : (Sx x).Nonempty then P.t ((Sx x).min' h).castSucc else 0
  let R (x : ℝ) : ℝ := if h : (Sx x).Nonempty then P.t ((Sx x).max' h).succ else 0
  let Jx (x : ℝ) : Finset (Fin (2 ^ (k + 1))) :=
    Finset.univ.filter (fun i : Fin (2 ^ (k + 1)) =>
      L x < (i.val : ℝ) / (2 ^ (k + 1) : ℝ) ∧ ((i.val : ℝ) + 1) / (2 ^ (k + 1) : ℝ) < R x)
  let D_out : Finset (Fin (2 ^ (k + 1))) := F_act.biUnion Jx
  refine ⟨D_out, ?_, ?_⟩
  · -- Part 1: measure lower bound
    have hLR_order : ∀ x ∈ F_act, ∀ y ∈ F_act, x < y → R x ≤ L y := by
      intro x hx y hy hxy
      have hnex : (Sx x).Nonempty := (Finset.mem_filter.mp hx).2
      have hney : (Sx y).Nonempty := (Finset.mem_filter.mp hy).2
      simp only [L, R, dif_pos hnex, dif_pos hney]
      set j1 := (Sx x).max' hnex
      set j2 := (Sx y).min' hney
      have hj1_xi : P.xi j1 = x := (Finset.mem_filter.mp (Finset.max'_mem _ hnex)).2.2
      have hj2_xi : P.xi j2 = y := (Finset.mem_filter.mp (Finset.min'_mem _ hney)).2.2
      have hj12 : j1 < j2 := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at hj2_xi; linarith
        · have : y ≤ x := by
            calc y = P.xi j2 := hj2_xi.symm
              _ ≤ P.t j2.succ := (P.xi_mem j2).2
              _ ≤ P.t j1.castSucc := P.t_mono (Nat.succ_le_of_lt hlt)
              _ ≤ P.xi j1 := (P.xi_mem j1).1
              _ = x := hj1_xi
          linarith
      exact P.t_mono (Nat.succ_le_of_lt hj12)
    have hdisj : Set.PairwiseDisjoint (F_act : Set ℝ) Jx := by
      intro x hx y hy hne
      change Disjoint (Jx x) (Jx y)
      rw [Finset.disjoint_left]
      intro i hix hiy
      have h1 := (Finset.mem_filter.mp hix).2
      have h2 := (Finset.mem_filter.mp hiy).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hRL := hLR_order x hx y hy hlt
        have : (i.val : ℝ) / (2 ^ (k + 1) : ℝ) < ((i.val : ℝ) + 1) / (2 ^ (k + 1) : ℝ) := by
          apply div_lt_div_of_pos_right _ (by positivity); linarith
        linarith
      · have hRL := hLR_order y hy x hx hgt
        have : (i.val : ℝ) / (2 ^ (k + 1) : ℝ) < ((i.val : ℝ) + 1) / (2 ^ (k + 1) : ℝ) := by
          apply div_lt_div_of_pos_right _ (by positivity); linarith
        linarith
    have hcard_Dout : (D_out.card : ℝ) = ∑ x ∈ F_act, ((Jx x).card : ℝ) := by
      have hnat : D_out.card = ∑ x ∈ F_act, (Jx x).card := Finset.card_biUnion hdisj
      exact_mod_cast hnat
    have hJx_lb : ∀ x ∈ F_act,
        (2 ^ (k + 1) : ℝ) * (R x - L x) - 2 ≤ ((Jx x).card : ℝ) := by
      intro x hx
      have hne : (Sx x).Nonempty := (Finset.mem_filter.mp hx).2
      have hL0 : 0 ≤ L x := by simp only [L, dif_pos hne]; exact P.t_nonneg _
      have hR1 : R x ≤ 1 := by simp only [R, dif_pos hne]; exact P.t_le_one _
      let N : ℕ := 2 ^ (k + 1)
      have hNpos : (0 : ℝ) < (2 ^ (k + 1) : ℝ) := by positivity
      set p : ℤ := Int.floor ((2 ^ (k + 1) : ℝ) * L x) + 1
      set q : ℤ := Int.ceil ((2 ^ (k + 1) : ℝ) * R x) - 1
      have hp_nonneg : 0 ≤ p := by
        have : (0 : ℤ) ≤ Int.floor ((2 ^ (k + 1) : ℝ) * L x) := Int.floor_nonneg.mpr (by positivity)
        omega
      have hq_le : q ≤ (N : ℤ) - 1 := by
        have h1 : (2 ^ (k + 1) : ℝ) * R x ≤ (N : ℝ) := by dsimp [N]; push_cast; nlinarith
        have h2 : Int.ceil ((2 ^ (k + 1) : ℝ) * R x) ≤ (N : ℤ) := Int.ceil_le.mpr (by exact_mod_cast h1)
        omega
      have hcard_ge : (q - p).toNat ≤ (Jx x).card := by
        let φ : Fin (q - p).toNat → Fin (2 ^ (k + 1)) := fun m =>
          ⟨p.toNat + m.val, by
            have hm' : (m.val : ℤ) < ((q - p).toNat : ℤ) := Int.ofNat_lt.mpr m.isLt
            have hsum : (p.toNat : ℤ) + ((q - p).toNat : ℤ) ≤ q := by
              by_cases hpq : p ≤ q
              · rw [Int.toNat_of_nonneg hp_nonneg, Int.toNat_of_nonneg (by omega)]; omega
              · have h0 : (q - p).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
                rw [h0]; omega
            have hlt : (p.toNat : ℤ) + (m.val : ℤ) < (N : ℤ) := by omega
            have hlt' : p.toNat + m.val < N := by exact_mod_cast hlt
            exact hlt'⟩
        have hφ_inj : Function.Injective φ := by
          intro m₁ m₂ h
          ext
          have := congrArg Fin.val h
          dsimp [φ] at this
          omega
        have hφ_mem : ∀ m : Fin (q - p).toNat, φ m ∈ Jx x := by
          intro m
          simp only [Jx, Finset.mem_filter, Finset.mem_univ, true_and]
          have hm := m.isLt
          have hpq : p ≤ q := by
            by_contra hlt
            have h0 : (q - p).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
            omega
          have hm_ge : (p : ℝ) ≤ ((φ m).val : ℝ) := by
            have h1 : p ≤ ((φ m).val : ℤ) := by
              dsimp [φ]
              rw [Int.toNat_of_nonneg hp_nonneg]
              omega
            exact_mod_cast h1
          have hm_lt : ((φ m).val : ℝ) + 1 ≤ (q : ℝ) := by
            have h1 : ((φ m).val : ℤ) + 1 ≤ q := by
              dsimp [φ]
              rw [Int.toNat_of_nonneg hp_nonneg]
              have : (m.val : ℤ) < q - p := by
                have := Int.ofNat_lt.mpr hm
                rwa [Int.toNat_of_nonneg (by omega)] at this
              omega
            exact_mod_cast h1
          have hp_gt : (2 ^ (k + 1) : ℝ) * L x < (p : ℝ) := by
            dsimp [p]; push_cast; exact Int.lt_floor_add_one _
          have hq_lt : (q : ℝ) < (2 ^ (k + 1) : ℝ) * R x := by
            dsimp [q]; push_cast
            have := Int.ceil_lt_add_one ((2 ^ (k + 1) : ℝ) * R x)
            linarith
          constructor
          · rw [lt_div_iff₀ hNpos]; linarith
          · rw [div_lt_iff₀ hNpos]; linarith
        calc (q - p).toNat = (Finset.univ : Finset (Fin (q - p).toNat)).card := by simp
          _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
          _ ≤ (Jx x).card := Finset.card_le_card (by
              intro i hi
              rcases Finset.mem_image.mp hi with ⟨m, _, rfl⟩
              exact hφ_mem m)
      have hqp_lb : (2 ^ (k + 1) : ℝ) * (R x - L x) - 2 ≤ (q - p : ℝ) := by
        have hfl : (Int.floor ((2 ^ (k + 1) : ℝ) * L x) : ℝ) ≤ (2 ^ (k + 1) : ℝ) * L x := Int.floor_le _
        have hcl : (2 ^ (k + 1) : ℝ) * R x ≤ (Int.ceil ((2 ^ (k + 1) : ℝ) * R x) : ℝ) := Int.le_ceil _
        dsimp [p, q]
        push_cast
        linarith
      have htoNat : (q - p : ℝ) ≤ ((q - p).toNat : ℝ) := by
        have h1 : q - p ≤ ((q - p).toNat : ℤ) := Int.self_le_toNat (q - p)
        exact_mod_cast h1
      have hcard_ge' : ((q - p).toNat : ℝ) ≤ ((Jx x).card : ℝ) := by exact_mod_cast hcard_ge
      linarith
    have hsum_SU : ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ F),
        (P.t j.succ - P.t j.castSucc) = ∑ x ∈ F_act, (R x - L x) := by
      have hEq : ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ F),
          (P.t j.succ - P.t j.castSucc) = ∑ j ∈ SU, (P.t j.succ - P.t j.castSucc) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro j hj
          simp only [SU, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj.2
        · intro j hj hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [SU, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have hle := P.t_mono (Fin.castSucc_le_succ j)
          have hge := le_of_not_gt (fun hlt => hnot ⟨hlt, hj⟩)
          linarith
      rw [hEq]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := SU) (t := F_act) (g := P.xi)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨hj'.2, ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'.1, rfl⟩⟩⟩)
        (fun j => P.t j.succ - P.t j.castSucc)
      rw [← hfib]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
      have hne : (Sx x).Nonempty := (Finset.mem_filter.mp hx).2
      have hSx_eq : SU.filter (fun j => P.xi j = x) = Sx x := by
        ext j
        simp only [SU, Sx, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨hlt, _⟩, hxi⟩ => ⟨hlt, hxi⟩, fun ⟨hlt, hxi⟩ => ⟨⟨hlt, hxi ▸ hxF⟩, hxi⟩⟩
      rw [hSx_eq]
      simp only [L, R, dif_pos hne]
      exact (tag_fiber_structure P x hne).2.2.1
    have hF_act_card : (F_act.card : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le F _
    have hsum_lb : (2 ^ (k + 1) : ℝ) * (∑ x ∈ F_act, (R x - L x)) - 2 * (F.card : ℝ) ≤
        (D_out.card : ℝ) := by
      rw [hcard_Dout]
      calc (2 ^ (k + 1) : ℝ) * (∑ x ∈ F_act, (R x - L x)) - 2 * (F.card : ℝ)
          ≤ (2 ^ (k + 1) : ℝ) * (∑ x ∈ F_act, (R x - L x)) - 2 * (F_act.card : ℝ) := by linarith
        _ = ∑ x ∈ F_act, ((2 ^ (k + 1) : ℝ) * (R x - L x) - 2) := by
            symm
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ x ∈ F_act, ((Jx x).card : ℝ) := Finset.sum_le_sum hJx_lb
    rw [hsum_SU]
    unfold dyadicMeasure
    have hpos : (0 : ℝ) < (2 ^ (k + 1) : ℝ) := by positivity
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
    linarith
  · -- Part 2: tag separation
    intro j hjpos hjnotF hj0 hj1
    have hNpos : (0 : ℝ) < (2 ^ (k + 1) : ℝ) := by positivity
    set m : ℕ := Int.toNat (Int.floor ((2 ^ (k + 1) : ℝ) * P.xi j))
    have hm_lt : m < 2 ^ (k + 1) := by
      have h1 : (2 ^ (k + 1) : ℝ) * P.xi j < (2 ^ (k + 1) : ℝ) := by nlinarith
      have h2 : Int.floor ((2 ^ (k + 1) : ℝ) * P.xi j) < ((2 ^ (k + 1) : ℕ) : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast h1)
      have h0' : 0 ≤ Int.floor ((2 ^ (k + 1) : ℝ) * P.xi j) := Int.floor_nonneg.mpr (by positivity)
      have h2' : (m : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by
        dsimp [m]; rw [Int.toNat_of_nonneg h0']; exact h2
      exact_mod_cast h2'
    set i0 : Fin (2 ^ (k + 1)) := ⟨m, hm_lt⟩
    have hi0_le : (i0.val : ℝ) / (2 ^ (k + 1) : ℝ) ≤ P.xi j := by
      rw [div_le_iff₀ hNpos]
      have h0' : 0 ≤ Int.floor ((2 ^ (k + 1) : ℝ) * P.xi j) := Int.floor_nonneg.mpr (by positivity)
      have hcast : (i0.val : ℝ) = (Int.floor ((2 ^ (k + 1) : ℝ) * P.xi j) : ℝ) := by
        dsimp [i0, m]
        exact_mod_cast Int.toNat_of_nonneg h0'
      rw [hcast, mul_comm]
      exact Int.floor_le _
    have hi0_lt : P.xi j < ((i0.val : ℝ) + 1) / (2 ^ (k + 1) : ℝ) := by
      rw [lt_div_iff₀ hNpos]
      have h0' : 0 ≤ Int.floor ((2 ^ (k + 1) : ℝ) * P.xi j) := Int.floor_nonneg.mpr (by positivity)
      have hcast : (i0.val : ℝ) = (Int.floor ((2 ^ (k + 1) : ℝ) * P.xi j) : ℝ) := by
        dsimp [i0, m]
        exact_mod_cast Int.toNat_of_nonneg h0'
      rw [hcast, mul_comm]
      exact Int.lt_floor_add_one _
    refine ⟨i0, ?_, hi0_le, hi0_lt⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ i0, ?_⟩
    intro hi0_Dout
    rcases Finset.mem_biUnion.mp hi0_Dout with ⟨x, hx, hi0_Jx⟩
    have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
    have hne : (Sx x).Nonempty := (Finset.mem_filter.mp hx).2
    have hbounds := (Finset.mem_filter.mp hi0_Jx).2
    have hxi_in : L x < P.xi j ∧ P.xi j < R x := ⟨lt_of_lt_of_le hbounds.1 hi0_le, lt_trans hi0_lt hbounds.2⟩
    simp only [L, R, dif_pos hne] at hxi_in
    set jmin := (Sx x).min' hne
    set jmax := (Sx x).max' hne
    have hjmin_xi : P.xi jmin = x := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2
    have hjmax_xi : P.xi jmax = x := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2.2
    have hj_ne_min : j ≠ jmin := fun h => hjnotF (h ▸ hjmin_xi ▸ hxF)
    have hj_ne_max : j ≠ jmax := fun h => hjnotF (h ▸ hjmax_xi ▸ hxF)
    by_cases hlt1 : j < jmin
    · have hle_fin : j.succ ≤ jmin.castSucc :=
        Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt1))
      have : P.xi j ≤ P.t jmin.castSucc := le_trans (P.xi_mem j).2 (P.t_mono hle_fin)
      linarith
    · by_cases hlt2 : jmax < j
      · have hle_fin : jmax.succ ≤ j.castSucc :=
          Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt2))
        have : P.t jmax.succ ≤ P.xi j := le_trans (P.t_mono hle_fin) (P.xi_mem j).1
        linarith
      · have hjmin_lt : jmin < j := lt_of_le_of_ne (le_of_not_gt hlt1) (Ne.symm hj_ne_min)
        have hj_lt_max : j < jmax := lt_of_le_of_ne (le_of_not_gt hlt2) hj_ne_max
        have htouch := (tag_fiber_structure P x hne).2.1 (lt_trans hjmin_lt hj_lt_max)
        have h1 : P.t jmin.succ ≤ P.t j.castSucc :=
          P.t_mono (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hjmin_lt)))
        have h2 : P.t j.succ ≤ P.t jmax.castSucc :=
          P.t_mono (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hj_lt_max)))
        linarith

/-! ## Section 7: Lemma 4 — Key Interleaving Separation Lemma -/

lemma sum_two_pow_lt_two_pow_strictMono (e : ℕ → ℕ) (hmono : StrictMono e) (h1 : ∀ r, 1 ≤ e r)
    (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), 2 ^ (e r - 1) < 2 ^ (e R) := by
  induction R with
  | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      have := h1 0
      exact Nat.pow_lt_pow_right (by omega) (by omega)
  | succ R ih =>
      rw [Finset.sum_range_succ]
      have hlt : e R < e (R + 1) := hmono (Nat.lt_succ_self R)
      have hle : e R ≤ e (R + 1) - 1 := by omega
      have hpow1 : 2 ^ (e R) ≤ 2 ^ (e (R + 1) - 1) := Nat.pow_le_pow_right (by omega) hle
      have hpow2 : 2 ^ (e (R + 1)) = 2 ^ (e (R + 1) - 1) + 2 ^ (e (R + 1) - 1) := by
        have hpos := h1 (R + 1)
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
        omega
      omega

/-- Prefix weight on `A_0 ∪ ... ∪ A_r` and `B_0 ∪ ... ∪ B_s` in a tagged partition `P`. -/
noncomputable def weightA (P : TaggedPartition) (r : ℕ) : ℝ :=
  open Classical in
  ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ setA r), (P.t j.succ - P.t j.castSucc)

noncomputable def weightB (P : TaggedPartition) (s : ℕ) : ℝ :=
  open Classical in
  ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ setB s), (P.t j.succ - P.t j.castSucc)

lemma weightA_nonneg (P : TaggedPartition) (r : ℕ) : 0 ≤ weightA P r :=
  Finset.sum_nonneg (fun j _ => P.sub_nonneg j)

lemma weightB_nonneg (P : TaggedPartition) (s : ℕ) : 0 ≤ weightB P s :=
  Finset.sum_nonneg (fun j _ => P.sub_nonneg j)

lemma exists_bound_tags (P : TaggedPartition) :
    ∃ R : ℕ, (∀ j : Fin P.M, ∀ r, P.xi j ∈ setA r → r < R) ∧
             (∀ j : Fin P.M, ∀ s, P.xi j ∈ setB s → s < R) := by
  classical
  let fA : Fin P.M → ℕ := fun j =>
    if h : ∃ r, P.xi j ∈ setA r then Nat.find h + 1 else 0
  let fB : Fin P.M → ℕ := fun j =>
    if h : ∃ s, P.xi j ∈ setB s then Nat.find h + 1 else 0
  refine ⟨(Finset.univ.sup fA) + (Finset.univ.sup fB) + 1, ?_, ?_⟩
  · intro j r hr
    have h : ∃ r', P.xi j ∈ setA r' := ⟨r, hr⟩
    have hspec : P.xi j ∈ setA (Nat.find h) := Nat.find_spec h
    have heq : r = Nat.find h := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_setA hne) hr hspec
    have hle : fA j ≤ Finset.univ.sup fA := Finset.le_sup (Finset.mem_univ j)
    have hval : fA j = r + 1 := by simp [fA, dif_pos h, heq]
    omega
  · intro j s hs
    have h : ∃ s', P.xi j ∈ setB s' := ⟨s, hs⟩
    have hspec : P.xi j ∈ setB (Nat.find h) := Nat.find_spec h
    have heq : s = Nat.find h := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_setB hne) hs hspec
    have hle : fB j ≤ Finset.univ.sup fB := Finset.le_sup (Finset.mem_univ j)
    have hval : fB j = s + 1 := by simp [fB, dif_pos h, heq]
    omega

lemma riemannSum_e1_eq_sum_weightA (P : TaggedPartition) {R : ℕ}
    (hR : ∀ j : Fin P.M, ∀ r, P.xi j ∈ setA r → r < R) :
    riemannSum fCoord P .e1 = ∑ r ∈ Finset.range R, weightA P r := by
  classical
  rw [riemannSum, c0_eval_sum]
  have h1 : ∀ j : Fin P.M, ((P.t j.succ - P.t j.castSucc) • fCoord (P.xi j)) .e1 =
      if P.xi j ∈ unionA then P.t j.succ - P.t j.castSucc else 0 := by
    intro j
    rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fCoord_apply_e1]
    split_ifs <;> ring
  simp_rw [h1, ← Finset.sum_filter]
  have hunion : Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ unionA) =
      (Finset.range R).biUnion (fun r => Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ setA r)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hj
      rcases Set.mem_iUnion.mp hj with ⟨r, hr⟩
      exact ⟨r, hR j r hr, hr⟩
    · rintro ⟨r, _, hr⟩
      exact Set.mem_iUnion.mpr ⟨r, hr⟩
  rw [hunion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    unfold weightA; congr 1
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact Set.disjoint_left.mp (disjoint_setA hne) (Finset.mem_filter.mp hj₁).2
      (Finset.mem_filter.mp hj₂).2

lemma riemannSum_e2_eq_sum_weightB (P : TaggedPartition) {R : ℕ}
    (hR : ∀ j : Fin P.M, ∀ s, P.xi j ∈ setB s → s < R) :
    riemannSum fCoord P .e2 = ∑ s ∈ Finset.range R, weightB P s := by
  classical
  rw [riemannSum, c0_eval_sum]
  have h1 : ∀ j : Fin P.M, ((P.t j.succ - P.t j.castSucc) • fCoord (P.xi j)) .e2 =
      if P.xi j ∈ unionB then P.t j.succ - P.t j.castSucc else 0 := by
    intro j
    rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fCoord_apply_e2]
    split_ifs <;> ring
  simp_rw [h1, ← Finset.sum_filter]
  have hunion : Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ unionB) =
      (Finset.range R).biUnion (fun s => Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ setB s)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hj
      rcases Set.mem_iUnion.mp hj with ⟨s, hs⟩
      exact ⟨s, hR j s hs, hs⟩
    · rintro ⟨s, _, hs⟩
      exact Set.mem_iUnion.mpr ⟨s, hs⟩
  rw [hunion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun s _ => ?_)
    unfold weightB; congr 1
  · intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact Set.disjoint_left.mp (disjoint_setB hne) (Finset.mem_filter.mp hj₁).2
      (Finset.mem_filter.mp hj₂).2

/-- Lemma 4 (Key Interleaving Separation Lemma):
If `P` has `η := min(S_1(f, P), S_2(f, P)) > 0`, and `t₀` is any lower bound on the half-mass
threshold indices (`∑_{r < t₀} α_r < η/2` and `∑_{s < t₀} β_s < η/2`), then there exists an
auxiliary coordinate `γ* = .aux isB k* D*` with `k* + 1 ≥ 4 * t₀ + 16` such that
`S_{γ*}(f, P) > (η / 2) * (η / 2 - 1 / 2^(4 * t₀ + 11))`. -/
lemma interleaving_separation (P : TaggedPartition) {η : ℝ} (hη : 0 < η)
    (h1 : η ≤ riemannSum fCoord P .e1) (h2 : η ≤ riemannSum fCoord P .e2)
    (t₀ : ℕ)
    (htA : ∑ r ∈ Finset.range t₀, weightA P r < η / 2)
    (htB : ∑ s ∈ Finset.range t₀, weightB P s < η / 2) :
    ∃ (isB : Bool) (k : ℕ) (S : Finset (Fin (2 ^ (k + 1)))),
      4 * t₀ + 16 ≤ k + 1 ∧
      (η / 2) * (η / 2 - 1 / (2 ^ (4 * t₀ + 11) : ℝ)) < riemannSum fCoord P (.aux isB k S) := by
  classical
  obtain ⟨R, hRA, hRB⟩ := exists_bound_tags P
  have hS1 := riemannSum_e1_eq_sum_weightA P hRA
  have hS2 := riemannSum_e2_eq_sum_weightB P hRB
  have hex_r : ∃ r : ℕ, η / 2 ≤ ∑ i ∈ Finset.range (r + 1), weightA P i := by
    refine ⟨R, ?_⟩
    have hle : ∑ i ∈ Finset.range R, weightA P i ≤ ∑ i ∈ Finset.range (R + 1), weightA P i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ R))
        (fun i _ _ => weightA_nonneg P i)
    linarith
  have hex_s : ∃ s : ℕ, η / 2 ≤ ∑ i ∈ Finset.range (s + 1), weightB P i := by
    refine ⟨R, ?_⟩
    have hle : ∑ i ∈ Finset.range R, weightB P i ≤ ∑ i ∈ Finset.range (R + 1), weightB P i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ R))
        (fun i _ _ => weightB_nonneg P i)
    linarith
  set r0 := Nat.find hex_r
  set s0 := Nat.find hex_s
  have hr0_ge : η / 2 ≤ ∑ i ∈ Finset.range (r0 + 1), weightA P i := Nat.find_spec hex_r
  have hs0_ge : η / 2 ≤ ∑ i ∈ Finset.range (s0 + 1), weightB P i := Nat.find_spec hex_s
  have hr0_lt : ∑ i ∈ Finset.range r0, weightA P i < η / 2 := by
    cases h : r0 with
    | zero => simp; linarith
    | succ r' =>
        have hmin := Nat.find_min hex_r (show r' < r0 by omega)
        linarith
  have hs0_lt : ∑ i ∈ Finset.range s0, weightB P i < η / 2 := by
    cases h : s0 with
    | zero => simp; linarith
    | succ s' =>
        have hmin := Nat.find_min hex_s (show s' < s0 by omega)
        linarith
  have ht0_le_r0 : t₀ ≤ r0 := by
    by_contra hlt
    push Not at hlt
    have hle : ∑ i ∈ Finset.range (r0 + 1), weightA P i ≤ ∑ i ∈ Finset.range t₀, weightA P i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => weightA_nonneg P i)
    linarith
  have ht0_le_s0 : t₀ ≤ s0 := by
    by_contra hlt
    push Not at hlt
    have hle : ∑ i ∈ Finset.range (s0 + 1), weightB P i ≤ ∑ i ∈ Finset.range t₀, weightB P i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => weightB_nonneg P i)
    linarith
  by_cases hrs : r0 ≤ s0
  · -- Case 1: r0 ≤ s0, active kind = B, level k* = mExp r0 - 1
    set k : ℕ := mExp r0 - 2
    have hk1 : k + 1 = mExp r0 - 1 := by have := mExp_ge_49 r0; omega
    have hk_ge : 4 * t₀ + 16 ≤ k + 1 := by
      rw [hk1]; unfold mExp
      have : (2 * r0 + 7) ^ 2 = 4 * r0 ^ 2 + 28 * r0 + 49 := by ring
      omega
    set F : Finset ℝ := (Finset.range (r0 + 1)).biUnion (fun r => levelFinset (nExp r))
    have hF_card : F.card < 2 ^ (nExp r0) := by
      calc F.card ≤ ∑ r ∈ Finset.range (r0 + 1), (levelFinset (nExp r)).card :=
            Finset.card_biUnion_le
        _ = ∑ r ∈ Finset.range (r0 + 1), 2 ^ (nExp r - 1) := by
            simp_rw [card_levelFinset]
        _ < 2 ^ (nExp r0) := sum_two_pow_lt_two_pow_strictMono nExp nExp_strictMono
            (fun r => by have := nExp_ge_36 r; omega) r0
    obtain ⟨D_out, hmeas, hsep⟩ := inner_dyadic_approx P F k
    set D := Finset.univ \ D_out
    have hF_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ F),
        (P.t j.succ - P.t j.castSucc) = ∑ r ∈ Finset.range (r0 + 1), weightA P r := by
      have hfilt : Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ F) =
          (Finset.range (r0 + 1)).biUnion (fun r =>
            Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ setA r)) := by
        ext j
        simp [F, setA]
      rw [hfilt, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun r _ => ?_)
        unfold weightA; congr 1
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        exact Set.disjoint_left.mp (disjoint_setA hne) (Finset.mem_filter.mp hj₁).2
          (Finset.mem_filter.mp hj₂).2
    have herr_lt : 2 * (F.card : ℝ) / (2 ^ (k + 1) : ℝ) < 1 / (2 ^ (4 * t₀ + 11) : ℝ) := by
      have hFc : (F.card : ℝ) < (2 ^ (nExp r0) : ℝ) := by exact_mod_cast hF_card
      have hgap : mExp r0 - nExp r0 = 4 * r0 + 13 := mExp_sub_nExp r0
      have hpow_eq : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ (nExp r0) * 2 ^ (4 * r0 + 11) := by
        rw [hk1]
        have hsum_e : nExp r0 + (4 * r0 + 11) + 1 = mExp r0 - 1 := by
          have := mExp_ge_49 r0; omega
        calc 2 ^ (mExp r0 - 1) = 2 ^ (nExp r0 + (4 * r0 + 11) + 1) := by rw [hsum_e]
          _ = 2 * 2 ^ (nExp r0) * 2 ^ (4 * r0 + 11) := by rw [pow_succ, pow_add]; ring
      have hpow_r : (2 ^ (k + 1) : ℝ) = 2 * (2 ^ (nExp r0) : ℝ) * (2 ^ (4 * r0 + 11) : ℝ) := by
        exact_mod_cast hpow_eq
      have hmono_pow : (2 ^ (4 * t₀ + 11) : ℝ) ≤ (2 ^ (4 * r0 + 11) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 * (F.card : ℝ) / (2 ^ (k + 1) : ℝ)
          < 2 * (2 ^ (nExp r0) : ℝ) / (2 ^ (k + 1) : ℝ) := by
            apply div_lt_div_of_pos_right _ (by positivity); linarith
        _ = 1 / (2 ^ (4 * r0 + 11) : ℝ) := by rw [hpow_r]; field_simp
        _ ≤ 1 / (2 ^ (4 * t₀ + 11) : ℝ) := one_div_le_one_div_of_le (by positivity) hmono_pow
    have hDout_gt : η / 2 - 1 / (2 ^ (4 * t₀ + 11) : ℝ) < dyadicMeasure k D_out := by
      rw [hF_sum] at hmeas
      linarith
    -- Evaluate S_{(B, k, D)}(f, P) exactly
    have hD_meas : 1 - dyadicMeasure k D = dyadicMeasure k D_out := by
      unfold dyadicMeasure
      have hcard : D.card + D_out.card = 2 ^ (k + 1) := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D_out)
        simpa [D] using h
      have hcard_r : (D.card : ℝ) + (D_out.card : ℝ) = (2 ^ (k + 1) : ℝ) := by exact_mod_cast hcard
      have hpos : (2 ^ (k + 1) : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    set tailB : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => ∃ s, r0 ≤ s ∧ P.xi j ∈ setB s),
      (P.t j.succ - P.t j.castSucc)
    have hS_eval : riemannSum fCoord P (.aux true k D) = tailB * dyadicMeasure k D_out := by
      rw [riemannSum, c0_eval_sum]
      have hterm : ∀ j : Fin P.M,
          ((P.t j.succ - P.t j.castSucc) • fCoord (P.xi j)) (.aux true k D) =
            if ∃ s, r0 ≤ s ∧ P.xi j ∈ setB s then
              (P.t j.succ - P.t j.castSucc) * dyadicMeasure k D_out
            else 0 := by
        intro j
        rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases htail : ∃ s, r0 ≤ s ∧ P.xi j ∈ setB s
        · rw [if_pos htail]
          rcases htail with ⟨s, hs_ge, hs_mem⟩
          by_cases hdeg : P.t j.castSucc < P.t j.succ
          · have hkm : k + 1 < mExp s := by
              have hle : mExp r0 ≤ mExp s := mExp_strictMono.monotone hs_ge
              have := mExp_ge_49 r0
              omega
            have hnotF : P.xi j ∉ F := by
              intro hF
              rcases Finset.mem_biUnion.mp hF with ⟨r, _, hr⟩
              exact Set.disjoint_left.mp (disjoint_setA_setB r s) hr hs_mem
            have hbnd := mem_levelFinset_bounds (by have := mExp_ge_49 s; omega) hs_mem
            have hinD : inDyadicSet k D (P.xi j) :=
              hsep j hdeg hnotF (le_of_lt hbnd.1) hbnd.2
            rw [fCoord_apply_aux_B_of_mem_setB hs_mem k D, if_pos hkm, if_pos hinD, hD_meas]
          · have hle := P.t_mono (Fin.castSucc_le_succ j)
            have hge := le_of_not_gt hdeg
            have h0 : P.t j.succ - P.t j.castSucc = 0 := by linarith
            simp [h0]
        · rw [if_neg htail]
          by_cases hB : P.xi j ∈ unionB
          · rcases Set.mem_iUnion.mp hB with ⟨s, hs⟩
            have hslt : s < r0 := by
              by_contra hge
              exact htail ⟨s, by omega, hs⟩
            have hkm : ¬ (k + 1 < mExp s) := by
              have hms : mExp s < mExp r0 := mExp_strictMono hslt
              omega
            rw [fCoord_apply_aux_B_of_mem_setB hs k D, if_neg hkm, mul_zero]
          · rw [fCoord_apply_aux_B_of_not_unionB hB k D, mul_zero]
      simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_mul]
      rfl
    have htailB_gt : η / 2 < tailB := by
      have hsplit : ∑ s ∈ Finset.range R, weightB P s =
          (∑ s ∈ (Finset.range R).filter (· < r0), weightB P s) +
          (∑ s ∈ (Finset.range R).filter (fun s => ¬ s < r0), weightB P s) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.range R) (· < r0) (weightB P)).symm
      have hhead : ∑ s ∈ (Finset.range R).filter (· < r0), weightB P s ≤
          ∑ s ∈ Finset.range r0, weightB P s := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => weightB_nonneg P i)
        intro s hs
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      have hhead_lt : ∑ s ∈ Finset.range r0, weightB P s < η / 2 := by
        have hle : ∑ s ∈ Finset.range r0, weightB P s ≤ ∑ s ∈ Finset.range s0, weightB P s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrs)
            (fun i _ _ => weightB_nonneg P i)
        linarith
      have htail_eq : ∑ s ∈ (Finset.range R).filter (fun s => ¬ s < r0), weightB P s = tailB := by
        have hfilt : Finset.univ.filter (fun j : Fin P.M => ∃ s, r0 ≤ s ∧ P.xi j ∈ setB s) =
            ((Finset.range R).filter (fun s => ¬ s < r0)).biUnion (fun s =>
              Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ setB s)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range, not_lt]
          constructor
          · rintro ⟨s, hs_ge, hs_mem⟩
            exact ⟨s, ⟨hRB j s hs_mem, hs_ge⟩, hs_mem⟩
          · rintro ⟨s, ⟨_, hs_ge⟩, hs_mem⟩
            exact ⟨s, hs_ge, hs_mem⟩
        symm
        dsimp only [tailB]
        rw [hfilt, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl (fun s _ => ?_)
          unfold weightB; congr 1
        · intro s₁ _ s₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          exact Set.disjoint_left.mp (disjoint_setB hne) (Finset.mem_filter.mp hj₁).2
            (Finset.mem_filter.mp hj₂).2
      linarith
    refine ⟨true, k, D, hk_ge, ?_⟩
    rw [hS_eval]
    by_cases hpos_rhs : 0 ≤ η / 2 - 1 / (2 ^ (4 * t₀ + 11) : ℝ)
    · have hDout_pos : 0 < dyadicMeasure k D_out := lt_of_le_of_lt hpos_rhs hDout_gt
      have h1' : (η / 2) * (η / 2 - 1 / (2 ^ (4 * t₀ + 11) : ℝ)) <
          (η / 2) * dyadicMeasure k D_out :=
        mul_lt_mul_of_pos_left hDout_gt (by linarith)
      have h2' : (η / 2) * dyadicMeasure k D_out < tailB * dyadicMeasure k D_out :=
        mul_lt_mul_of_pos_right htailB_gt hDout_pos
      linarith
    · push Not at hpos_rhs
      have hneg : (η / 2) * (η / 2 - 1 / (2 ^ (4 * t₀ + 11) : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hpos_rhs
      have hnn : 0 ≤ tailB * dyadicMeasure k D_out :=
        mul_nonneg (by linarith) (dyadicMeasure_nonneg k D_out)
      linarith
  · -- Case 2: s0 < r0, active kind = A, level k* = nExp (s0 + 1) - 1
    push Not at hrs
    set k : ℕ := nExp (s0 + 1) - 2
    have hk1 : k + 1 = nExp (s0 + 1) - 1 := by have := nExp_ge_36 (s0 + 1); omega
    have hk_ge : 4 * t₀ + 16 ≤ k + 1 := by
      rw [hk1]; unfold nExp
      have : (2 * (s0 + 1) + 6) ^ 2 = 4 * s0 ^ 2 + 32 * s0 + 64 := by ring
      omega
    set F : Finset ℝ := (Finset.range (s0 + 1)).biUnion (fun s => levelFinset (mExp s))
    have hF_card : F.card < 2 ^ (mExp s0) := by
      calc F.card ≤ ∑ s ∈ Finset.range (s0 + 1), (levelFinset (mExp s)).card :=
            Finset.card_biUnion_le
        _ = ∑ s ∈ Finset.range (s0 + 1), 2 ^ (mExp s - 1) := by
            simp_rw [card_levelFinset]
        _ < 2 ^ (mExp s0) := sum_two_pow_lt_two_pow_strictMono mExp mExp_strictMono
            (fun s => by have := mExp_ge_49 s; omega) s0
    obtain ⟨D_out, hmeas, hsep⟩ := inner_dyadic_approx P F k
    set D := Finset.univ \ D_out
    have hF_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ F),
        (P.t j.succ - P.t j.castSucc) = ∑ s ∈ Finset.range (s0 + 1), weightB P s := by
      have hfilt : Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ F) =
          (Finset.range (s0 + 1)).biUnion (fun s =>
            Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ setB s)) := by
        ext j
        simp [F, setB]
      rw [hfilt, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun s _ => ?_)
        unfold weightB; congr 1
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        exact Set.disjoint_left.mp (disjoint_setB hne) (Finset.mem_filter.mp hj₁).2
          (Finset.mem_filter.mp hj₂).2
    have herr_lt : 2 * (F.card : ℝ) / (2 ^ (k + 1) : ℝ) < 1 / (2 ^ (4 * t₀ + 11) : ℝ) := by
      have hFc : (F.card : ℝ) < (2 ^ (mExp s0) : ℝ) := by exact_mod_cast hF_card
      have hgap : nExp (s0 + 1) - mExp s0 = 4 * s0 + 15 := nExp_succ_sub_mExp s0
      have hpow_eq : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ (mExp s0) * 2 ^ (4 * s0 + 13) := by
        rw [hk1]
        have hsum_e : mExp s0 + (4 * s0 + 13) + 1 = nExp (s0 + 1) - 1 := by
          have := nExp_ge_36 (s0 + 1); omega
        calc 2 ^ (nExp (s0 + 1) - 1) = 2 ^ (mExp s0 + (4 * s0 + 13) + 1) := by rw [hsum_e]
          _ = 2 * 2 ^ (mExp s0) * 2 ^ (4 * s0 + 13) := by rw [pow_succ, pow_add]; ring
      have hpow_r : (2 ^ (k + 1) : ℝ) = 2 * (2 ^ (mExp s0) : ℝ) * (2 ^ (4 * s0 + 13) : ℝ) := by
        exact_mod_cast hpow_eq
      have hmono_pow : (2 ^ (4 * t₀ + 11) : ℝ) ≤ (2 ^ (4 * s0 + 13) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 * (F.card : ℝ) / (2 ^ (k + 1) : ℝ)
          < 2 * (2 ^ (mExp s0) : ℝ) / (2 ^ (k + 1) : ℝ) := by
            apply div_lt_div_of_pos_right _ (by positivity); linarith
        _ = 1 / (2 ^ (4 * s0 + 13) : ℝ) := by rw [hpow_r]; field_simp
        _ ≤ 1 / (2 ^ (4 * t₀ + 11) : ℝ) := one_div_le_one_div_of_le (by positivity) hmono_pow
    have hDout_gt : η / 2 - 1 / (2 ^ (4 * t₀ + 11) : ℝ) < dyadicMeasure k D_out := by
      rw [hF_sum] at hmeas
      linarith
    have hD_meas : 1 - dyadicMeasure k D = dyadicMeasure k D_out := by
      unfold dyadicMeasure
      have hcard : D.card + D_out.card = 2 ^ (k + 1) := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D_out)
        simpa [D] using h
      have hcard_r : (D.card : ℝ) + (D_out.card : ℝ) = (2 ^ (k + 1) : ℝ) := by exact_mod_cast hcard
      have hpos : (2 ^ (k + 1) : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    set tailA : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin P.M => ∃ r, s0 + 1 ≤ r ∧ P.xi j ∈ setA r),
      (P.t j.succ - P.t j.castSucc)
    have hS_eval : riemannSum fCoord P (.aux false k D) = tailA * dyadicMeasure k D_out := by
      rw [riemannSum, c0_eval_sum]
      have hterm : ∀ j : Fin P.M,
          ((P.t j.succ - P.t j.castSucc) • fCoord (P.xi j)) (.aux false k D) =
            if ∃ r, s0 + 1 ≤ r ∧ P.xi j ∈ setA r then
              (P.t j.succ - P.t j.castSucc) * dyadicMeasure k D_out
            else 0 := by
        intro j
        rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases htail : ∃ r, s0 + 1 ≤ r ∧ P.xi j ∈ setA r
        · rw [if_pos htail]
          rcases htail with ⟨r, hr_ge, hr_mem⟩
          by_cases hdeg : P.t j.castSucc < P.t j.succ
          · have hkn : k + 1 < nExp r := by
              have hle : nExp (s0 + 1) ≤ nExp r := nExp_strictMono.monotone hr_ge
              have := nExp_ge_36 (s0 + 1)
              omega
            have hnotF : P.xi j ∉ F := by
              intro hF
              rcases Finset.mem_biUnion.mp hF with ⟨s, _, hs⟩
              exact Set.disjoint_left.mp (disjoint_setA_setB r s) hr_mem hs
            have hbnd := mem_levelFinset_bounds (by have := nExp_ge_36 r; omega) hr_mem
            have hinD : inDyadicSet k D (P.xi j) :=
              hsep j hdeg hnotF (le_of_lt hbnd.1) hbnd.2
            rw [fCoord_apply_aux_A_of_mem_setA hr_mem k D, if_pos hkn, if_pos hinD, hD_meas]
          · have hle := P.t_mono (Fin.castSucc_le_succ j)
            have hge := le_of_not_gt hdeg
            have h0 : P.t j.succ - P.t j.castSucc = 0 := by linarith
            simp [h0]
        · rw [if_neg htail]
          by_cases hA : P.xi j ∈ unionA
          · rcases Set.mem_iUnion.mp hA with ⟨r, hr⟩
            have hrlt : r < s0 + 1 := by
              by_contra hge
              exact htail ⟨r, by omega, hr⟩
            have hkn : ¬ (k + 1 < nExp r) := by
              have hnr : nExp r < nExp (s0 + 1) := nExp_strictMono hrlt
              omega
            rw [fCoord_apply_aux_A_of_mem_setA hr k D, if_neg hkn, mul_zero]
          · rw [fCoord_apply_aux_A_of_not_unionA hA k D, mul_zero]
      simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_mul]
      rfl
    have htailA_gt : η / 2 < tailA := by
      have hsplit : ∑ r ∈ Finset.range R, weightA P r =
          (∑ r ∈ (Finset.range R).filter (· < s0 + 1), weightA P r) +
          (∑ r ∈ (Finset.range R).filter (fun r => ¬ r < s0 + 1), weightA P r) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.range R) (· < s0 + 1) (weightA P)).symm
      have hhead : ∑ r ∈ (Finset.range R).filter (· < s0 + 1), weightA P r ≤
          ∑ r ∈ Finset.range (s0 + 1), weightA P r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => weightA_nonneg P i)
        intro r hr
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      have hhead_lt : ∑ r ∈ Finset.range (s0 + 1), weightA P r < η / 2 := by
        have hle : ∑ r ∈ Finset.range (s0 + 1), weightA P r ≤ ∑ r ∈ Finset.range r0, weightA P r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun i _ _ => weightA_nonneg P i)
        linarith
      have htail_eq : ∑ r ∈ (Finset.range R).filter (fun r => ¬ r < s0 + 1), weightA P r = tailA := by
        have hfilt : Finset.univ.filter (fun j : Fin P.M => ∃ r, s0 + 1 ≤ r ∧ P.xi j ∈ setA r) =
            ((Finset.range R).filter (fun r => ¬ r < s0 + 1)).biUnion (fun r =>
              Finset.univ.filter (fun j : Fin P.M => P.xi j ∈ setA r)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range, not_lt]
          constructor
          · rintro ⟨r, hr_ge, hr_mem⟩
            exact ⟨r, ⟨hRA j r hr_mem, hr_ge⟩, hr_mem⟩
          · rintro ⟨r, ⟨_, hr_ge⟩, hr_mem⟩
            exact ⟨r, hr_ge, hr_mem⟩
        symm
        dsimp only [tailA]
        rw [hfilt, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl (fun r _ => ?_)
          unfold weightA; congr 1
        · intro r₁ _ r₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          exact Set.disjoint_left.mp (disjoint_setA hne) (Finset.mem_filter.mp hj₁).2
            (Finset.mem_filter.mp hj₂).2
      linarith
    refine ⟨false, k, D, hk_ge, ?_⟩
    rw [hS_eval]
    by_cases hpos_rhs : 0 ≤ η / 2 - 1 / (2 ^ (4 * t₀ + 11) : ℝ)
    · have hDout_pos : 0 < dyadicMeasure k D_out := lt_of_le_of_lt hpos_rhs hDout_gt
      have h1' : (η / 2) * (η / 2 - 1 / (2 ^ (4 * t₀ + 11) : ℝ)) <
          (η / 2) * dyadicMeasure k D_out :=
        mul_lt_mul_of_pos_left hDout_gt (by linarith)
      have h2' : (η / 2) * dyadicMeasure k D_out < tailA * dyadicMeasure k D_out :=
        mul_lt_mul_of_pos_right htailA_gt hDout_pos
      linarith
    · push Not at hpos_rhs
      have hneg : (η / 2) * (η / 2 - 1 / (2 ^ (4 * t₀ + 11) : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hpos_rhs
      have hnn : 0 ≤ tailA * dyadicMeasure k D_out :=
        mul_nonneg (by linarith) (dyadicMeasure_nonneg k D_out)
      linarith

/-! ## Section 8: Quantitative Midpoint Exclusion and Exact Characterization `I(f) = [0, e_1] ∪ [0, e_2]` -/

/-- Quantitative exclusion gap: for every tagged partition `P` whose first two coordinates are
within `1/100` of `1/2`, the Riemann sum is at distance strictly greater than `1/17` from
`(1/2) • (e_1 + e_2)`. -/
theorem riemannSum_fCoord_dist_midpoint_gt (P : TaggedPartition)
    (h1 : |riemannSum fCoord P .e1 - 1 / 2| ≤ 1 / 100)
    (h2 : |riemannSum fCoord P .e2 - 1 / 2| ≤ 1 / 100) :
    (1 / 17 : ℝ) < ‖riemannSum fCoord P - (1 / 2 : ℝ) • (e1Coord + e2Coord)‖ := by
  have h1' : (49 / 100 : ℝ) ≤ riemannSum fCoord P .e1 := by linarith [(abs_le.mp h1).1]
  have h2' : (49 / 100 : ℝ) ≤ riemannSum fCoord P .e2 := by linarith [(abs_le.mp h2).1]
  obtain ⟨isB, k, S, _, hval⟩ := interleaving_separation P (η := 49 / 100) (by norm_num) h1' h2' 0
    (by simp) (by simp)
  have hzero : ((1 / 2 : ℝ) • (e1Coord + e2Coord)) (.aux isB k S) = 0 := by
    simp [e1Coord, e2Coord, mkC0OfFiniteSupport, mkC0]
  have hnorm : |riemannSum fCoord P (.aux isB k S)| ≤
      ‖riemannSum fCoord P - (1 / 2 : ℝ) • (e1Coord + e2Coord)‖ := by
    have h := c0_abs_eval_le_norm (riemannSum fCoord P - (1 / 2 : ℝ) • (e1Coord + e2Coord))
      (.aux isB k S)
    have hsub : (riemannSum fCoord P - (1 / 2 : ℝ) • (e1Coord + e2Coord)) (.aux isB k S) =
        riemannSum fCoord P (.aux isB k S) - ((1 / 2 : ℝ) • (e1Coord + e2Coord)) (.aux isB k S) := rfl
    rw [hsub, hzero, sub_zero] at h
    exact h
  have hnum : (1 / 17 : ℝ) < (49 / 100 / 2) * (49 / 100 / 2 - 1 / (2 ^ (4 * 0 + 11) : ℝ)) := by
    norm_num
  have hpos : (1 / 17 : ℝ) < riemannSum fCoord P (.aux isB k S) := lt_trans hnum hval
  have habs : riemannSum fCoord P (.aux isB k S) ≤ |riemannSum fCoord P (.aux isB k S)| :=
    le_abs_self _
  linarith

/-- Lift a level-`(k0 + 1)` dyadic subset `S0` to the same geometric subset at level `k + 1` (`k0 ≤ k`). -/
def liftDyadicSet (k0 k : ℕ) (hk : k0 ≤ k) (S0 : Finset (Fin (2 ^ (k0 + 1)))) :
    Finset (Fin (2 ^ (k + 1))) :=
  Finset.univ.filter (fun i : Fin (2 ^ (k + 1)) =>
    (⟨i.val / 2 ^ (k - k0), by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have : k0 + 1 + (k - k0) = k + 1 := by omega
      rw [this]
      exact i.isLt⟩ : Fin (2 ^ (k0 + 1))) ∈ S0)

lemma dyadicMeasure_liftDyadicSet (k0 k : ℕ) (hk : k0 ≤ k) (S0 : Finset (Fin (2 ^ (k0 + 1)))) :
    dyadicMeasure k (liftDyadicSet k0 k hk S0) = dyadicMeasure k0 S0 := by
  unfold dyadicMeasure liftDyadicSet
  set d := 2 ^ (k - k0)
  have hd_pos : 0 < d := by positivity
  have hpow : 2 ^ (k + 1) = 2 ^ (k0 + 1) * d := by
    rw [← pow_add]; congr 1; omega
  have hcard : (Finset.univ.filter (fun i : Fin (2 ^ (k + 1)) =>
      (⟨i.val / d, by
        rw [Nat.div_lt_iff_lt_mul hd_pos, ← hpow]
        exact i.isLt⟩ : Fin (2 ^ (k0 + 1))) ∈ S0)).card = S0.card * d := by
    let φ : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ (k0 + 1)) × Fin d :=
      (finCongr hpow).trans finProdFinEquiv.symm
    have hφ_fst : ∀ i : Fin (2 ^ (k + 1)), (φ i).1.val = i.val / d := by
      intro i; simp [φ, finProdFinEquiv]
    have hprod : (S0 ×ˢ (Finset.univ : Finset (Fin d))).card = S0.card * d := by
      simp [Finset.card_product]
    rw [← hprod]
    refine Finset.card_bij (fun i _ => φ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_product, Finset.mem_univ, and_true]
      convert hi using 1
      ext; exact hφ_fst i
    · intro i₁ _ i₂ _ h; exact φ.injective h
    · intro p hp
      refine ⟨φ.symm p, ?_, by simp⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (φ (φ.symm p)).1.val = (φ.symm p).val / d := hφ_fst (φ.symm p)
      simp only [Equiv.apply_symm_apply] at h1
      convert hp using 1
      ext; exact h1.symm
  have hcard_r : ((Finset.univ.filter (fun i : Fin (2 ^ (k + 1)) =>
      (⟨i.val / d, by
        rw [Nat.div_lt_iff_lt_mul hd_pos, ← hpow]
        exact i.isLt⟩ : Fin (2 ^ (k0 + 1))) ∈ S0)).card : ℝ) = (S0.card : ℝ) * (d : ℝ) := by
    exact_mod_cast hcard
  have hpow_r : (2 ^ (k + 1) : ℝ) = (2 ^ (k0 + 1) : ℝ) * (d : ℝ) := by exact_mod_cast hpow
  rw [hcard_r, hpow_r]
  field_simp

lemma inDyadicSet_liftDyadicSet (k0 k : ℕ) (hk : k0 ≤ k) (S0 : Finset (Fin (2 ^ (k0 + 1))))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    inDyadicSet k (liftDyadicSet k0 k hk S0) t ↔ inDyadicSet k0 S0 t := by
  set d := 2 ^ (k - k0)
  have hd_pos : 0 < d := by positivity
  have hpow : 2 ^ (k + 1) = 2 ^ (k0 + 1) * d := by
    rw [← pow_add]; congr 1; omega
  have hpow_r : (2 ^ (k + 1) : ℝ) = (2 ^ (k0 + 1) : ℝ) * (d : ℝ) := by exact_mod_cast hpow
  constructor
  · rintro ⟨i, hi, hle, hlt⟩
    have hi0 : (⟨i.val / d, by
      rw [Nat.div_lt_iff_lt_mul hd_pos, ← hpow]; exact i.isLt⟩ : Fin (2 ^ (k0 + 1))) ∈ S0 :=
      (Finset.mem_filter.mp hi).2
    refine ⟨⟨i.val / d, _⟩, hi0, ?_, ?_⟩
    · have h1 : ((i.val / d : ℕ) : ℝ) * (d : ℝ) ≤ (i.val : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self i.val d
      have h2 : ((i.val / d : ℕ) : ℝ) / (2 ^ (k0 + 1) : ℝ) ≤ (i.val : ℝ) / (2 ^ (k + 1) : ℝ) := by
        rw [hpow_r, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < (2 ^ (k0 + 1) : ℝ) by positivity]
      exact le_trans h2 hle
    · have h1 : i.val + 1 ≤ (i.val / d + 1) * d := by
        have := Nat.lt_div_mul_add (a := i.val) hd_pos
        have hm : (i.val / d + 1) * d = i.val / d * d + d := by ring
        omega
      have h1r : (i.val : ℝ) + 1 ≤ (((i.val / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1
      have h2 : ((i.val : ℝ) + 1) / (2 ^ (k + 1) : ℝ) ≤
          (((i.val / d : ℕ) : ℝ) + 1) / (2 ^ (k0 + 1) : ℝ) := by
        rw [hpow_r, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < (2 ^ (k0 + 1) : ℝ) by positivity]
      exact lt_of_lt_of_le hlt h2
  · rintro ⟨i0, hi0, hle, hlt⟩
    set m : ℕ := Int.toNat (Int.floor ((2 ^ (k + 1) : ℝ) * t))
    have hfl0 : 0 ≤ Int.floor ((2 ^ (k + 1) : ℝ) * t) := Int.floor_nonneg.mpr (by positivity)
    have hm_int : (m : ℤ) = Int.floor ((2 ^ (k + 1) : ℝ) * t) := by
      dsimp [m]; exact Int.toNat_of_nonneg hfl0
    have hm_lt : m < 2 ^ (k + 1) := by
      have h1 : (2 ^ (k + 1) : ℝ) * t < (2 ^ (k + 1) : ℝ) := by
        nlinarith [show (0 : ℝ) < (2 ^ (k + 1) : ℝ) by positivity]
      have h2 : Int.floor ((2 ^ (k + 1) : ℝ) * t) < ((2 ^ (k + 1) : ℕ) : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast h1)
      have h3 : (m : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by rw [hm_int]; exact h2
      exact_mod_cast h3
    have hm_cast : (m : ℝ) = (Int.floor ((2 ^ (k + 1) : ℝ) * t) : ℝ) := by
      exact_mod_cast hm_int
    have hm_le : (m : ℝ) / (2 ^ (k + 1) : ℝ) ≤ t := by
      rw [div_le_iff₀ (by positivity), hm_cast, mul_comm]; exact Int.floor_le _
    have hm_lt' : t < ((m : ℝ) + 1) / (2 ^ (k + 1) : ℝ) := by
      rw [lt_div_iff₀ (by positivity), hm_cast, mul_comm]; exact Int.lt_floor_add_one _
    have hdiv_eq : m / d = i0.val := by
      have h1 : i0.val * d ≤ m := by
        have : (i0.val : ℝ) * (d : ℝ) ≤ (2 ^ (k + 1) : ℝ) * t := by
          rw [hpow_r]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ (k0 + 1) : ℝ))).mp hle
          nlinarith [show (0 : ℝ) < (d : ℝ) by positivity]
        have h2 : ((i0.val * d : ℕ) : ℤ) ≤ Int.floor ((2 ^ (k + 1) : ℝ) * t) :=
          Int.le_floor.mpr (by exact_mod_cast this)
        have h3 : ((i0.val * d : ℕ) : ℤ) ≤ (m : ℤ) := by rw [hm_int]; exact h2
        exact_mod_cast h3
      have h2 : m < (i0.val + 1) * d := by
        have : (2 ^ (k + 1) : ℝ) * t < ((i0.val : ℝ) + 1) * (d : ℝ) := by
          rw [hpow_r]
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ (k0 + 1) : ℝ))).mp hlt
          nlinarith [show (0 : ℝ) < (d : ℝ) by positivity]
        have h3 : Int.floor ((2 ^ (k + 1) : ℝ) * t) < (((i0.val + 1) * d : ℕ) : ℤ) :=
          Int.floor_lt.mpr (by exact_mod_cast this)
        have h4 : (m : ℤ) < (((i0.val + 1) * d : ℕ) : ℤ) := by rw [hm_int]; exact h3
        exact_mod_cast h4
      exact Nat.div_eq_of_lt_le h1 h2
    refine ⟨⟨m, hm_lt⟩, ?_, hm_le, hm_lt'⟩
    simp only [liftDyadicSet, Finset.mem_filter, Finset.mem_univ, true_and]
    convert hi0 using 1
    ext
    exact hdiv_eq

/-- Every limit point `z ∈ LimitSet fCoord` has all auxiliary coordinates equal to `0`. -/
lemma limitSet_fCoord_aux_eq_zero {z : ZeroAtInftyContinuousMap Coord ℝ} (hz : z ∈ LimitSet fCoord)
    (isB : Bool) (k0 : ℕ) (S0 : Finset (Fin (2 ^ (k0 + 1)))) :
    z (.aux isB k0 S0) = 0 := by
  classical
  rcases hz with ⟨P, hmesh, hlim⟩
  have hconst : ∀ (k : ℕ) (hk : k0 ≤ k),
      z (.aux isB k (liftDyadicSet k0 k hk S0)) = z (.aux isB k0 S0) := by
    intro k hk
    -- Build finite exception set F_k of points where the two coordinates can differ
    let Fk : Finset ℝ :=
      if isB then (Finset.range (k + 2)).biUnion (fun s => levelFinset (mExp s))
      else (Finset.range (k + 2)).biUnion (fun r => levelFinset (nExp r))
    have hdiff : ∀ q : ℕ,
        |riemannSum fCoord (P q) (.aux isB k (liftDyadicSet k0 k hk S0)) -
          riemannSum fCoord (P q) (.aux isB k0 S0)| ≤ 2 * (Fk.card : ℝ) * (P q).mesh := by
      intro q
      rw [riemannSum, c0_eval_sum, c0_eval_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin (P q).M,
          |(((P q).t j.succ - (P q).t j.castSucc) • fCoord ((P q).xi j)) (.aux isB k (liftDyadicSet k0 k hk S0)) -
            (((P q).t j.succ - (P q).t j.castSucc) • fCoord ((P q).xi j)) (.aux isB k0 S0)| ≤
            if (P q).xi j ∈ Fk then (P q).t j.succ - (P q).t j.castSucc else 0 := by
        intro j
        set len := (P q).t j.succ - (P q).t j.castSucc
        have hlen : 0 ≤ len := (P q).sub_nonneg j
        rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hlen]
        by_cases hjFk : (P q).xi j ∈ Fk
        · rw [if_pos hjFk]
          have hsub_le : |fCoord ((P q).xi j) (.aux isB k (liftDyadicSet k0 k hk S0)) -
              fCoord ((P q).xi j) (.aux isB k0 S0)| ≤ 1 := by
            cases isB with
            | false =>
                by_cases hA : (P q).xi j ∈ unionA
                · rcases Set.mem_iUnion.mp hA with ⟨r, hr⟩
                  rw [fCoord_apply_aux_A_of_mem_setA hr, fCoord_apply_aux_A_of_mem_setA hr]
                  have hbnd := mem_levelFinset_bounds (by have := nExp_ge_36 r; omega) hr
                  by_cases hk1 : k + 1 < nExp r
                  · have hk01 : k0 + 1 < nExp r := by omega
                    rw [if_pos hk1, if_pos hk01,
                      inDyadicSet_liftDyadicSet k0 k hk S0 (le_of_lt hbnd.1) hbnd.2,
                      dyadicMeasure_liftDyadicSet k0 k hk S0]
                    norm_num
                  · rw [if_neg hk1, zero_sub, abs_neg]
                    by_cases hk01 : k0 + 1 < nExp r
                    · rw [if_pos hk01]
                      have h0 := dyadicMeasure_nonneg k0 S0
                      have h1 := dyadicMeasure_le_one k0 S0
                      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
                    · rw [if_neg hk01]; norm_num
                · rw [fCoord_apply_aux_A_of_not_unionA hA, fCoord_apply_aux_A_of_not_unionA hA]
                  norm_num
            | true =>
                by_cases hB : (P q).xi j ∈ unionB
                · rcases Set.mem_iUnion.mp hB with ⟨s, hs⟩
                  rw [fCoord_apply_aux_B_of_mem_setB hs, fCoord_apply_aux_B_of_mem_setB hs]
                  have hbnd := mem_levelFinset_bounds (by have := mExp_ge_49 s; omega) hs
                  by_cases hk1 : k + 1 < mExp s
                  · have hk01 : k0 + 1 < mExp s := by omega
                    rw [if_pos hk1, if_pos hk01,
                      inDyadicSet_liftDyadicSet k0 k hk S0 (le_of_lt hbnd.1) hbnd.2,
                      dyadicMeasure_liftDyadicSet k0 k hk S0]
                    norm_num
                  · rw [if_neg hk1, zero_sub, abs_neg]
                    by_cases hk01 : k0 + 1 < mExp s
                    · rw [if_pos hk01]
                      have h0 := dyadicMeasure_nonneg k0 S0
                      have h1 := dyadicMeasure_le_one k0 S0
                      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
                    · rw [if_neg hk01]; norm_num
                · rw [fCoord_apply_aux_B_of_not_unionB hB, fCoord_apply_aux_B_of_not_unionB hB]
                  norm_num
          nlinarith
        · rw [if_neg hjFk]
          have heq0 : fCoord ((P q).xi j) (.aux isB k (liftDyadicSet k0 k hk S0)) =
              fCoord ((P q).xi j) (.aux isB k0 S0) := by
            cases isB with
            | false =>
                by_cases hA : (P q).xi j ∈ unionA
                · rcases Set.mem_iUnion.mp hA with ⟨r, hr⟩
                  have hr_ge : k + 2 ≤ r := by
                    by_contra hlt
                    exact hjFk (by
                      simp only [Fk, Bool.false_eq_true, ite_false, Finset.mem_biUnion,
                        Finset.mem_range]
                      exact ⟨r, by omega, hr⟩)
                  have hk1 : k + 1 < nExp r := by
                    unfold nExp
                    have : (2 * r + 6) ^ 2 = 4 * r ^ 2 + 24 * r + 36 := by ring
                    omega
                  have hk01 : k0 + 1 < nExp r := by omega
                  have hbnd := mem_levelFinset_bounds (by have := nExp_ge_36 r; omega) hr
                  rw [fCoord_apply_aux_A_of_mem_setA hr, fCoord_apply_aux_A_of_mem_setA hr,
                    if_pos hk1, if_pos hk01,
                    inDyadicSet_liftDyadicSet k0 k hk S0 (le_of_lt hbnd.1) hbnd.2,
                    dyadicMeasure_liftDyadicSet k0 k hk S0]
                · rw [fCoord_apply_aux_A_of_not_unionA hA, fCoord_apply_aux_A_of_not_unionA hA]
            | true =>
                by_cases hB : (P q).xi j ∈ unionB
                · rcases Set.mem_iUnion.mp hB with ⟨s, hs⟩
                  have hs_ge : k + 2 ≤ s := by
                    by_contra hlt
                    exact hjFk (by
                      simp only [Fk, ite_true, Finset.mem_biUnion, Finset.mem_range]
                      exact ⟨s, by omega, hs⟩)
                  have hk1 : k + 1 < mExp s := by
                    unfold mExp
                    have : (2 * s + 7) ^ 2 = 4 * s ^ 2 + 28 * s + 49 := by ring
                    omega
                  have hk01 : k0 + 1 < mExp s := by omega
                  have hbnd := mem_levelFinset_bounds (by have := mExp_ge_49 s; omega) hs
                  rw [fCoord_apply_aux_B_of_mem_setB hs, fCoord_apply_aux_B_of_mem_setB hs,
                    if_pos hk1, if_pos hk01,
                    inDyadicSet_liftDyadicSet k0 k hk S0 (le_of_lt hbnd.1) hbnd.2,
                    dyadicMeasure_liftDyadicSet k0 k hk S0]
                · rw [fCoord_apply_aux_B_of_not_unionB hB, fCoord_apply_aux_B_of_not_unionB hB]
          rw [heq0, sub_self, abs_zero, mul_zero]
      calc |∑ j : Fin (P q).M, ((((P q).t j.succ - (P q).t j.castSucc) •
              fCoord ((P q).xi j)) (.aux isB k (liftDyadicSet k0 k hk S0)) -
              (((P q).t j.succ - (P q).t j.castSucc) • fCoord ((P q).xi j)) (.aux isB k0 S0))|
          ≤ ∑ j : Fin (P q).M, |(((P q).t j.succ - (P q).t j.castSucc) •
              fCoord ((P q).xi j)) (.aux isB k (liftDyadicSet k0 k hk S0)) -
              (((P q).t j.succ - (P q).t j.castSucc) • fCoord ((P q).xi j)) (.aux isB k0 S0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (P q).M, if (P q).xi j ∈ Fk then (P q).t j.succ - (P q).t j.castSucc else 0 :=
            Finset.sum_le_sum (fun j _ => hterm j)
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ Fk),
              ((P q).t j.succ - (P q).t j.castSucc) := (Finset.sum_filter _ _).symm
        _ ≤ 2 * (Fk.card : ℝ) * (P q).mesh := sum_lengths_mem_finset_le (P q) Fk
    have heval : ∀ c : Coord, Tendsto (fun q => riemannSum fCoord (P q) c) atTop (nhds (z c)) := by
      intro c
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hlim ε hε
      refine ⟨N, fun q hq => ?_⟩
      have hd := hN q hq
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hd
      have hle := c0_abs_eval_le_norm (riemannSum fCoord (P q) - z) c
      exact lt_of_le_of_lt hle hd
    have hsub_lim : Tendsto (fun q =>
        riemannSum fCoord (P q) (.aux isB k (liftDyadicSet k0 k hk S0)) -
        riemannSum fCoord (P q) (.aux isB k0 S0)) atTop
        (nhds (z (.aux isB k (liftDyadicSet k0 k hk S0)) - z (.aux isB k0 S0))) :=
      (heval _).sub (heval _)
    have hsub_zero : Tendsto (fun q =>
        riemannSum fCoord (P q) (.aux isB k (liftDyadicSet k0 k hk S0)) -
        riemannSum fCoord (P q) (.aux isB k0 S0)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun q => norm_nonneg _) (fun q => ?_)
        (by simpa using hmesh.const_mul (2 * (Fk.card : ℝ)))
      simpa [Real.norm_eq_abs] using hdiff q
    have h0 := tendsto_nhds_unique hsub_lim hsub_zero
    linarith
  -- Now use z ∈ c_0(Coord) along the injective sequence k ↦ .aux isB (k0 + k) (lift ...)
  let seq : ℕ → Coord := fun n => .aux isB (k0 + n) (liftDyadicSet k0 (k0 + n) (Nat.le_add_right k0 n) S0)
  have hseq_inj : Function.Injective seq := by
    intro n₁ n₂ h
    have h1 : k0 + n₁ = k0 + n₂ := by
      injection h
    omega
  have hz_cof : Tendsto z cofinite (nhds 0) := by
    have := z.zero_at_infty'
    rwa [cocompact_eq_cofinite_of_discrete] at this
  have hlim0 : Tendsto (fun n => z (seq n)) atTop (nhds 0) := by
    have hc : Tendsto seq atTop cofinite :=
      hseq_inj.tendsto_cofinite.comp (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id)
    exact hz_cof.comp hc
  have hlim_const : Tendsto (fun n => z (seq n)) atTop (nhds (z (.aux isB k0 S0))) := by
    have heq : (fun n => z (seq n)) = fun _ => z (.aux isB k0 S0) := by
      ext n
      exact hconst (k0 + n) (Nat.le_add_right k0 n)
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_const hlim0

/-- Exact characterization of the Riemann-sum limit set in `ZeroAtInftyContinuousMap Coord ℝ`:
`LimitSet fCoord = [0, e_1] ∪ [0, e_2]`. -/
theorem limitSet_fCoord_eq :
    LimitSet fCoord =
      (Set.Icc (0 : ℝ) 1).image (· • e1Coord) ∪ (Set.Icc (0 : ℝ) 1).image (· • e2Coord) := by
  ext z
  constructor
  · intro hz
    have haux := limitSet_fCoord_aux_eq_zero hz
    rcases hz with ⟨P, hmesh, hlim⟩
    have heval : ∀ c : Coord, Tendsto (fun q => riemannSum fCoord (P q) c) atTop (nhds (z c)) := by
      intro c
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hlim ε hε
      refine ⟨N, fun q hq => ?_⟩
      have hd := hN q hq
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hd
      exact lt_of_le_of_lt (c0_abs_eval_le_norm (riemannSum fCoord (P q) - z) c) hd
    -- Bounds 0 ≤ z e1, 0 ≤ z e2, z e1 + z e2 ≤ 1
    have hS1_nn : ∀ q, 0 ≤ riemannSum fCoord (P q) .e1 := by
      intro q
      rw [riemannSum, c0_eval_sum]
      refine Finset.sum_nonneg (fun j _ => ?_)
      rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fCoord_apply_e1]
      split_ifs
      · linarith [(P q).sub_nonneg j]
      · simp
    have hS2_nn : ∀ q, 0 ≤ riemannSum fCoord (P q) .e2 := by
      intro q
      rw [riemannSum, c0_eval_sum]
      refine Finset.sum_nonneg (fun j _ => ?_)
      rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fCoord_apply_e2]
      split_ifs
      · linarith [(P q).sub_nonneg j]
      · simp
    have hS12_le : ∀ q, riemannSum fCoord (P q) .e1 + riemannSum fCoord (P q) .e2 ≤ 1 := by
      intro q
      rw [riemannSum, c0_eval_sum, c0_eval_sum, ← Finset.sum_add_distrib, ← (P q).sum_lengths]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, fCoord_apply_e1, fCoord_apply_e2]
      have hnn := (P q).sub_nonneg j
      by_cases hA : (P q).xi j ∈ unionA
      · have hnotB : (P q).xi j ∉ unionB := Set.disjoint_left.mp disjoint_unionA_unionB hA
        simp [hA, hnotB]
      · by_cases hB : (P q).xi j ∈ unionB
        · simp [hA, hB]
        · simp [hA, hB, hnn]
    have hz1_nn : 0 ≤ z .e1 := ge_of_tendsto' (heval .e1) hS1_nn
    have hz2_nn : 0 ≤ z .e2 := ge_of_tendsto' (heval .e2) hS2_nn
    have hz12_le : z .e1 + z .e2 ≤ 1 := le_of_tendsto' ((heval .e1).add (heval .e2)) hS12_le
    -- Prove z e1 = 0 ∨ z e2 = 0
    have hor : z .e1 = 0 ∨ z .e2 = 0 := by
      by_contra hboth
      push Not at hboth
      have hz1_pos : 0 < z .e1 := lt_of_le_of_ne hz1_nn (Ne.symm hboth.1)
      have hz2_pos : 0 < z .e2 := lt_of_le_of_ne hz2_nn (Ne.symm hboth.2)
      set η0 : ℝ := min (z .e1) (z .e2)
      have hη0_pos : 0 < η0 := lt_min hz1_pos hz2_pos
      -- Since z ∈ c_0(Coord), only finitely many coordinates have |z c| ≥ (1/32) * η0^2
      have hbad_fin : {c : Coord | (1 / 32 : ℝ) * η0 ^ 2 ≤ |z c|}.Finite := by
        have hz_cof : Tendsto z cofinite (nhds 0) := by
          have := z.zero_at_infty'
          rwa [cocompact_eq_cofinite_of_discrete] at this
        rw [Metric.tendsto_nhds] at hz_cof
        have hmem := hz_cof ((1 / 32 : ℝ) * η0 ^ 2) (by positivity)
        rw [Filter.eventually_cofinite] at hmem
        refine hmem.subset ?_
        intro c hc
        simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hc ⊢
        exact hc
      let K_bad : ℕ := hbad_fin.toFinset.sup (fun c =>
        match c with
        | .e1 => 0
        | .e2 => 0
        | .aux _ k _ => k + 1)
      -- Choose R large enough that 4*R + 16 ≥ K_bad + 1 and 1 / 2^(4*R + 11) ≤ η0 / 8
      have hex_R : ∃ R : ℕ, K_bad + 1 ≤ 4 * R + 16 ∧ 1 / (2 ^ (4 * R + 11) : ℝ) ≤ η0 / 8 := by
        have hlim_pow : Tendsto (fun R : ℕ => (1 : ℝ) / (2 ^ (4 * R + 11) : ℝ)) atTop (nhds 0) := by
          have h1 := tendsto_inv_two_pow_sub_one (fun R => 4 * R + 12) (fun a b hab => by dsimp; omega)
          convert h1 using 1
          ext R
          congr 1
        rw [Metric.tendsto_atTop] at hlim_pow
        obtain ⟨R1, hR1⟩ := hlim_pow (η0 / 8) (by positivity)
        refine ⟨max R1 K_bad, by omega, ?_⟩
        have h := hR1 (max R1 K_bad) (le_max_left _ _)
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
        exact le_of_lt h
      rcases hex_R with ⟨R, hRK, hRpow⟩
      let ER : Finset ℝ :=
        (Finset.range R).biUnion (fun r => levelFinset (nExp r) ∪ levelFinset (mExp r))
      have hε_pos : 0 < min (η0 / 4) ((1 / 16 : ℝ) * η0 ^ 2) := lt_min (by positivity) (by positivity)
      rw [Metric.tendsto_atTop] at hlim hmesh
      obtain ⟨Q1, hQ1⟩ := hlim (min (η0 / 4) ((1 / 16 : ℝ) * η0 ^ 2)) hε_pos
      have hmesh_eps : 0 < (3 / 8 : ℝ) * η0 / (2 * (ER.card : ℝ) + 1) := by positivity
      obtain ⟨Q2, hQ2⟩ := hmesh ((3 / 8 : ℝ) * η0 / (2 * (ER.card : ℝ) + 1)) hmesh_eps
      set q := max Q1 Q2
      have hdist_q : ‖riemannSum fCoord (P q) - z‖ < min (η0 / 4) ((1 / 16 : ℝ) * η0 ^ 2) := by
        simpa [dist_eq_norm] using hQ1 q (le_max_left _ _)
      have hmesh_q : (P q).mesh < (3 / 8 : ℝ) * η0 / (2 * (ER.card : ℝ) + 1) := by
        have h := hQ2 q (le_max_right _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (P q).mesh_nonneg] at h
      have hS1_ge : (3 / 4 : ℝ) * η0 ≤ riemannSum fCoord (P q) .e1 := by
        have h := c0_abs_eval_le_norm (riemannSum fCoord (P q) - z) .e1
        have hlt : |riemannSum fCoord (P q) .e1 - z .e1| < η0 / 4 :=
          lt_of_le_of_lt h (lt_of_lt_of_le hdist_q (min_le_left _ _))
        have hze1 : η0 ≤ z .e1 := min_le_left _ _
        linarith [(abs_lt.mp hlt).1]
      have hS2_ge : (3 / 4 : ℝ) * η0 ≤ riemannSum fCoord (P q) .e2 := by
        have h := c0_abs_eval_le_norm (riemannSum fCoord (P q) - z) .e2
        have hlt : |riemannSum fCoord (P q) .e2 - z .e2| < η0 / 4 :=
          lt_of_le_of_lt h (lt_of_lt_of_le hdist_q (min_le_left _ _))
        have hze2 : η0 ≤ z .e2 := min_le_right _ _
        linarith [(abs_lt.mp hlt).1]
      have hER_bound : 2 * (ER.card : ℝ) * (P q).mesh < (3 / 4 : ℝ) * η0 / 2 := by
        have h1 : 2 * (ER.card : ℝ) * (P q).mesh ≤ (2 * (ER.card : ℝ) + 1) * (P q).mesh := by
          nlinarith [(P q).mesh_nonneg]
        have h2 : (2 * (ER.card : ℝ) + 1) * (P q).mesh < (3 / 8 : ℝ) * η0 :=
          (lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * (ER.card : ℝ) + 1)).mp hmesh_q
        linarith
      have hprefA : ∑ r ∈ Finset.range R, weightA (P q) r < (3 / 4 : ℝ) * η0 / 2 := by
        classical
        have hle : ∑ r ∈ Finset.range R, weightA (P q) r ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ ER),
              ((P q).t j.succ - (P q).t j.castSucc) := by
          have hdisj_f : ((Finset.range R).biUnion (fun r =>
              Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ setA r))) ⊆
              Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ ER) := by
            intro j hj
            rcases Finset.mem_biUnion.mp hj with ⟨r, hrR, hjr⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
            refine Finset.mem_biUnion.mpr ⟨r, hrR, Finset.mem_union_left _ (Finset.mem_filter.mp hjr).2⟩
          calc ∑ r ∈ Finset.range R, weightA (P q) r
              = ∑ j ∈ (Finset.range R).biUnion (fun r =>
                  Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ setA r)),
                  ((P q).t j.succ - (P q).t j.castSucc) := by
                symm
                rw [Finset.sum_biUnion]
                · refine Finset.sum_congr rfl (fun r _ => ?_)
                  unfold weightA; congr 1
                · intro r₁ _ r₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]
                  intro j hj₁ hj₂
                  exact Set.disjoint_left.mp (disjoint_setA hne) (Finset.mem_filter.mp hj₁).2
                    (Finset.mem_filter.mp hj₂).2
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ ER),
                  ((P q).t j.succ - (P q).t j.castSucc) :=
                Finset.sum_le_sum_of_subset_of_nonneg hdisj_f (fun j _ _ => (P q).sub_nonneg j)
        linarith [sum_lengths_mem_finset_le (P q) ER]
      have hprefB : ∑ s ∈ Finset.range R, weightB (P q) s < (3 / 4 : ℝ) * η0 / 2 := by
        classical
        have hle : ∑ s ∈ Finset.range R, weightB (P q) s ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ ER),
              ((P q).t j.succ - (P q).t j.castSucc) := by
          have hdisj_f : ((Finset.range R).biUnion (fun s =>
              Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ setB s))) ⊆
              Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ ER) := by
            intro j hj
            rcases Finset.mem_biUnion.mp hj with ⟨s, hsR, hjs⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
            refine Finset.mem_biUnion.mpr ⟨s, hsR, Finset.mem_union_right _ (Finset.mem_filter.mp hjs).2⟩
          calc ∑ s ∈ Finset.range R, weightB (P q) s
              = ∑ j ∈ (Finset.range R).biUnion (fun s =>
                  Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ setB s)),
                  ((P q).t j.succ - (P q).t j.castSucc) := by
                symm
                rw [Finset.sum_biUnion]
                · refine Finset.sum_congr rfl (fun s _ => ?_)
                  unfold weightB; congr 1
                · intro s₁ _ s₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]
                  intro j hj₁ hj₂
                  exact Set.disjoint_left.mp (disjoint_setB hne) (Finset.mem_filter.mp hj₁).2
                    (Finset.mem_filter.mp hj₂).2
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (P q).M => (P q).xi j ∈ ER),
                  ((P q).t j.succ - (P q).t j.castSucc) :=
                Finset.sum_le_sum_of_subset_of_nonneg hdisj_f (fun j _ _ => (P q).sub_nonneg j)
        linarith [sum_lengths_mem_finset_le (P q) ER]
      obtain ⟨isB, k, S, hk_ge, hS_gt⟩ := interleaving_separation (P q)
        (η := (3 / 4 : ℝ) * η0) (by positivity) hS1_ge hS2_ge R hprefA hprefB
      have hz_small : |z (.aux isB k S)| < (1 / 32 : ℝ) * η0 ^ 2 := by
        by_contra hbig
        push Not at hbig
        have hmem : Coord.aux isB k S ∈ hbad_fin.toFinset := hbad_fin.mem_toFinset.mpr hbig
        have hle_K : k + 1 ≤ K_bad :=
          Finset.le_sup (f := fun c => match c with | .e1 => 0 | .e2 => 0 | .aux _ k _ => k + 1) hmem
        omega
      have hS_lb : (3 / 32 : ℝ) * η0 ^ 2 < riemannSum fCoord (P q) (.aux isB k S) := by
        have h1 : (3 / 4 : ℝ) * η0 / 2 - 1 / (2 ^ (4 * R + 11) : ℝ) ≥ (1 / 4 : ℝ) * η0 := by linarith
        have h2 : (3 / 32 : ℝ) * η0 ^ 2 ≤
            ((3 / 4 : ℝ) * η0 / 2) * ((3 / 4 : ℝ) * η0 / 2 - 1 / (2 ^ (4 * R + 11) : ℝ)) := by
          nlinarith
        linarith
      have hnorm_lb : (1 / 16 : ℝ) * η0 ^ 2 < ‖riemannSum fCoord (P q) - z‖ := by
        have h1 := c0_abs_eval_le_norm (riemannSum fCoord (P q) - z) (.aux isB k S)
        have h2 : riemannSum fCoord (P q) (.aux isB k S) - |z (.aux isB k S)| ≤
            |riemannSum fCoord (P q) (.aux isB k S) - z (.aux isB k S)| := by
          have := abs_sub_abs_le_abs_sub (riemannSum fCoord (P q) (.aux isB k S)) (z (.aux isB k S))
          linarith [le_abs_self (riemannSum fCoord (P q) (.aux isB k S))]
        have h3 : (riemannSum fCoord (P q) - z) (.aux isB k S) =
            riemannSum fCoord (P q) (.aux isB k S) - z (.aux isB k S) := rfl
        rw [h3] at h1
        linarith
      have hdist_lt : ‖riemannSum fCoord (P q) - z‖ < (1 / 16 : ℝ) * η0 ^ 2 :=
        lt_of_lt_of_le hdist_q (min_le_right _ _)
      linarith
    -- Reconstruct z from its coordinates
    rcases hor with hz1 | hz2
    · refine Or.inr ⟨z .e2, ⟨hz2_nn, by linarith⟩, ?_⟩
      ext c
      cases c with
      | e1 => simp [e2Coord, mkC0OfFiniteSupport, mkC0, hz1]
      | e2 => simp [e2Coord, mkC0OfFiniteSupport, mkC0]
      | aux isB k S => simp [e2Coord, mkC0OfFiniteSupport, mkC0, haux isB k S]
    · refine Or.inl ⟨z .e1, ⟨hz1_nn, by linarith⟩, ?_⟩
      ext c
      cases c with
      | e1 => simp [e1Coord, mkC0OfFiniteSupport, mkC0]
      | e2 => simp [e1Coord, mkC0OfFiniteSupport, mkC0, hz2]
      | aux isB k S => simp [e1Coord, mkC0OfFiniteSupport, mkC0, haux isB k S]
  · rintro (⟨α, ⟨h0, h1⟩, rfl⟩ | ⟨β, ⟨h0, h1⟩, rfl⟩)
    · exact smul_e1Coord_mem_limitSet h0 h1
    · exact smul_e2Coord_mem_limitSet h0 h1

/-! ## Section 9: Main Theorems in `c_0 = ZeroAtInftyContinuousMap ℕ ℝ` and Banach Spaces Containing `c_0` -/

lemma limitSet_fSeq_eq_image : LimitSet fSeq = c0CoordEquiv '' LimitSet fCoord := by
  exact limitSet_comp_of_bounded_below c0CoordEquiv.toLinearIsometry.toContinuousLinearMap 1
    zero_lt_one (fun x => by simp) fCoord

/-- **Theorem 1 (Exact Limit Set in `c_0`):**
`LimitSet fSeq = [0, e_1] ∪ [0, e_2]` in the standard Banach space `ZeroAtInftyContinuousMap ℕ ℝ`. -/
theorem limitSet_fSeq_eq :
    LimitSet fSeq =
      (Set.Icc (0 : ℝ) 1).image (· • e1Seq) ∪ (Set.Icc (0 : ℝ) 1).image (· • e2Seq) := by
  rw [limitSet_fSeq_eq_image, limitSet_fCoord_eq, Set.image_union, Set.image_image, Set.image_image]
  simp [e1Seq, e2Seq, map_smul]

/-- **Quantitative Midpoint Exclusion in `c_0 = ZeroAtInftyContinuousMap ℕ ℝ`:**
Every tagged partition `P` whose coordinates `0` and `1` lie within `1/100` of `1/2` satisfies
`‖S(fSeq, P) - (1/2) • (e_1 + e_2)‖ > 1/17`. -/
theorem riemannSum_fSeq_dist_midpoint_gt (P : TaggedPartition)
    (h1 : |riemannSum fSeq P 0 - 1 / 2| ≤ 1 / 100)
    (h2 : |riemannSum fSeq P 1 - 1 / 2| ≤ 1 / 100) :
    (1 / 17 : ℝ) < ‖riemannSum fSeq P - (1 / 2 : ℝ) • (e1Seq + e2Seq)‖ := by
  have hS : riemannSum fSeq P = c0CoordEquiv (riemannSum fCoord P) :=
    riemannSum_comp_linearMap c0CoordEquiv.toLinearMap fCoord P
  have h1' : |riemannSum fCoord P .e1 - 1 / 2| ≤ 1 / 100 := by
    simpa [hS, c0CoordEquiv, mkC0, coordEquivNat] using h1
  have h2' : |riemannSum fCoord P .e2 - 1 / 2| ≤ 1 / 100 := by
    simpa [hS, c0CoordEquiv, mkC0, coordEquivNat] using h2
  have hdist : ‖riemannSum fSeq P - (1 / 2 : ℝ) • (e1Seq + e2Seq)‖ =
      ‖riemannSum fCoord P - (1 / 2 : ℝ) • (e1Coord + e2Coord)‖ := by
    rw [hS, e1Seq, e2Seq, ← map_add, ← map_smul, ← map_sub, c0CoordEquiv.norm_map]
  rw [hdist]
  exact riemannSum_fCoord_dist_midpoint_gt P h1' h2'

/-- **Disproof of Kadets-Kadets Problem 3.3 (ARXM-30107):**
The Riemann-sum limit set `I(fSeq)` is not convex in `c_0 = ZeroAtInftyContinuousMap ℕ ℝ`. -/
theorem not_convex_limitSet_fSeq : ¬ Convex ℝ (LimitSet fSeq) := by
  intro hconv
  have he1 : e1Seq ∈ LimitSet fSeq := by
    rw [limitSet_fSeq_eq]
    exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩
  have he2 : e2Seq ∈ LimitSet fSeq := by
    rw [limitSet_fSeq_eq]
    exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩
  have hmid : (1 / 2 : ℝ) • e1Seq + (1 / 2 : ℝ) • e2Seq ∈ LimitSet fSeq :=
    hconv he1 he2 (by norm_num) (by norm_num) (by norm_num)
  rw [limitSet_fSeq_eq] at hmid
  rcases hmid with ⟨α, _, hEq⟩ | ⟨β, _, hEq⟩
  · have h1 := congrArg (fun x : ZeroAtInftyContinuousMap ℕ ℝ => x 1) hEq
    simp [e1Seq_apply, e2Seq_apply] at h1
  · have h0 := congrArg (fun x : ZeroAtInftyContinuousMap ℕ ℝ => x 0) hEq
    simp [e1Seq_apply, e2Seq_apply] at h0

/-- **Corollary 2 (Extension to All Banach Spaces Containing an Isomorphic Copy of `c_0`):**
For any Banach space `X` with a continuous linear isomorphic embedding `T : ZeroAtInftyContinuousMap ℕ ℝ →L[ℝ] X`
(bounded below by `c > 0`), the function `g := T ∘ fSeq` is bounded, Borel measurable, Bochner
integrable on `[0, 1]` with integral `0`, and its Riemann-sum limit set `I(g)` is not convex. -/
theorem exists_nonconvex_limitSet_of_c0_embedding {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X]
    (T : ZeroAtInftyContinuousMap ℕ ℝ →L[ℝ] X) (c : ℝ) (hc : 0 < c) (hT : ∀ x : ZeroAtInftyContinuousMap ℕ ℝ, c * ‖x‖ ≤ ‖T x‖) :
    ∃ g : ℝ → X,
      (∀ t : ℝ, ‖g t‖ ≤ ‖T‖) ∧
      Measurable g ∧
      IntegrableOn g (Set.Icc (0 : ℝ) 1) volume ∧
      (∫ t in Set.Icc (0 : ℝ) 1, g t) = 0 ∧
      LimitSet g = (Set.Icc (0 : ℝ) 1).image (· • T e1Seq) ∪
                   (Set.Icc (0 : ℝ) 1).image (· • T e2Seq) ∧
      ¬ Convex ℝ (LimitSet g) := by
  let g : ℝ → X := fun t => T (fSeq t)
  have hLim : LimitSet g = T '' LimitSet fSeq :=
    limitSet_comp_of_bounded_below T c hc hT fSeq
  have hT_inj : Function.Injective T := by
    intro x y hxy
    have h0 : c * ‖x - y‖ ≤ 0 := by
      have := hT (x - y)
      rw [map_sub, hxy, sub_self, norm_zero] at this
      exact this
    have hn : ‖x - y‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    calc ‖T (fSeq t)‖ ≤ ‖T‖ * ‖fSeq t‖ := T.le_opNorm (fSeq t)
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (fSeq_norm_le_one t) (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  · refine measurable_of_vanishes_outside_countable countable_unionA_union_unionB ?_
    intro t ht
    simp [g, fSeq, fCoord_eq_zero_of_not_mem ht]
  · have h_ae : g =ᵐ[volume] (0 : ℝ → X) := by
      filter_upwards [fSeq_ae_eq_zero] with t ht
      simp [g, ht]
    exact ((integrable_zero ℝ X volume).congr h_ae.symm).integrableOn
  · have h_ae : g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (0 : ℝ → X) := by
      filter_upwards [ae_restrict_of_ae fSeq_ae_eq_zero] with t ht
      simp [g, ht]
    rw [integral_congr_ae h_ae]
    simp
  · rw [hLim, limitSet_fSeq_eq, Set.image_union, Set.image_image, Set.image_image]
    simp [map_smul]
  · intro hconv
    apply not_convex_limitSet_fSeq
    intro x hx y hy a b ha hb hab
    have hTx : T x ∈ LimitSet g := hLim.symm ▸ ⟨x, hx, rfl⟩
    have hTy : T y ∈ LimitSet g := hLim.symm ▸ ⟨y, hy, rfl⟩
    have hmem : a • T x + b • T y ∈ LimitSet g := hconv hTx hTy ha hb hab
    rw [← map_smul, ← map_smul, ← map_add, hLim] at hmem
    rcases hmem with ⟨w, hw, hTw⟩
    exact (hT_inj hTw) ▸ hw

end KadetsRiemannSumNonConvex
