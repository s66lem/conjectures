import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Resolutions of Open Problems 36, 20, and 19 of Głąb and Prus-Wiśniowski (arXiv:2512.17285v1)

This module formalizes complete resolutions of three open problems from
S. Głąb and F. Prus-Wiśniowski, *Achievement sets -- current results and open problems*,
arXiv:2512.17285v1 (December 2025):

1. **Problem 36 (Kula, 2023; refutation of Głąb and Prus-Wiśniowski's closing conjecture):**
   The fast convergent 2-periodic sequence `(126, 12; 1/14)` (normalized to `[0, 1]`, with
   periodic dissection ratios `a_{2j+1} = 16/23`, `a_{2j+2} = 3/49`) has adjoint Cantorval
   strictly equal to the 5-term multigeometric achievement set `E(42, 35, 28, 21, 12; 1/14)`.
   The equality is proved in `j ≥ 0` scaling, `GPW5.tex` `j ≥ 1` scaling, and unit-interval
   `[0, 1]` normalization.

2. **Problem 20 (Affirmative):**
   The two 5-term multigeometric Cantorvals `E₁ = E(8, 5, 4, 3, 3; 1/9)` and
   `E₂ = E(7, 6, 5, 4, 1; 1/9)` satisfy `E₁ ∪ E₂ = [0, 23/8]` (`[0, 207/8]` in `j ≥ 0` scaling).

3. **Problem 19 (Negative):**
   The 4-term multigeometric Cantorval `E = E(6, 5, 4, 3; 1/8)` has topological boundary
   `frontier E` that is not the achievement set of any real sequence `z : ℕ → ℝ`.

Every Cantorval conclusion is proved directly from the verbatim topological definition of an
M-Cantorval in `GPW5.tex` §1 (compact nonempty set with nonempty interior and bounded gaps
whose endpoints are accumulation points of both other bounded gaps and nontrivial closed
intervals contained in the set).
-/

namespace GlabPrusWisniowskiAdjointCantorvals

open Set Topology Filter

/-! ## Section 1: Core Definitions -/

/-- The achievement set (set of all subsums) of a real sequence `x : ℕ → ℝ`. -/
def achievementSet (x : ℕ → ℝ) : Set ℝ :=
  {y | ∃ ε : ℕ → Bool, HasSum (fun n => if ε n then x n else 0) y}

/-- Tail sum `r_n = ∑_{i ≥ n} x_i` (0-indexed: `tailSum x 0` is the total sum `r_0`, and
`tailSum x (n + 1)` is the remainder `r_{n+1}` after the `n`-th term `x n`). -/
noncomputable def tailSum (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' i, x (n + i)

/-- A real sequence is fast convergent if it is positive, strictly decreasing, summable,
and every term strictly exceeds the sum of all subsequent terms (`x_n > r_n`). -/
def IsFastConvergent (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 < x n) ∧ StrictAnti x ∧ Summable x ∧ ∀ n, tailSum x (n + 1) < x n

/-- Dissection ratio `a_{n+1} = (x_n - r_{n+1}) / r_n` of a fast convergent sequence. -/
noncomputable def dissectionRatio (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (x n - tailSum x (n + 1)) / tailSum x n

/-- Union `G_{n+1}` of the `2^n` open gaps removed at step `n + 1` (1-indexed) in the central
Cantor construction of `achievementSet x`. -/
def centralCantorGap (x : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  ⋃ (ε : Fin n → Bool),
    Ioo ((∑ i : Fin n, if ε i then x i.1 else 0) + tailSum x (n + 1))
        ((∑ i : Fin n, if ε i then x i.1 else 0) + x n)

/-- The adjoint Cantorval `Ĉ := C ∪ ⋃_{k ≥ 0} G_{2k+1}` of a central Cantor set
`C = achievementSet x` (`GPW5.tex`, Section 7). -/
def adjointCantorval (x : ℕ → ℝ) : Set ℝ :=
  achievementSet x ∪ ⋃ k : ℕ, centralCantorGap x (2 * k)

/-- Multigeometric sequence in `j ≥ 0` indexing: `a_{jm+i} = k_i * q^j`. -/
def multigeometricSeq0 (k : List ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  k.getD (n % k.length) 0 * q ^ (n / k.length)

/-- Multigeometric sequence in `GPW5.tex` `j ≥ 1` indexing: `a_{jm+i} = k_i * q^{j+1}`. -/
def multigeometricSeq (k : List ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  k.getD (n % k.length) 0 * q ^ (n / k.length + 1)

/-- Finite set of all subsums of a finite list of real numbers. -/
noncomputable def listSubsums : List ℝ → Finset ℝ
  | [] => {0}
  | a :: l => listSubsums l ∪ (listSubsums l).image (a + ·)

/-- Computable natural-number subsum list for fast kernel verification of integer blocks. -/
def listSubsumsNat : List ℕ → List ℕ
  | [] => [0]
  | a :: l => let s := listSubsumsNat l; s ++ s.map (a + ·)

/-- One step of the multigeometric iterated function system `Φ(X) = ⋃_{s ∈ Σ} (s + q • X)`. -/
def ifsStep (S : Finset ℝ) (q : ℝ) (X : Set ℝ) : Set ℝ :=
  ⋃ s ∈ S, (fun t => s + q * t) '' X

/-- An open interval `(a, b)` is a bounded `A`-gap (a bounded connected component of `Aᶜ`). -/
def IsBoundedGap (A : Set ℝ) (a b : ℝ) : Prop :=
  a < b ∧ a ∈ A ∧ b ∈ A ∧ Ioo a b ⊆ Aᶜ

/-- Left accumulation of both bounded `A`-gaps and nontrivial closed intervals in `A` at `a`. -/
def LeftAccum (A : Set ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, (∃ u v, IsBoundedGap A u v ∧ v < a ∧ a - ε < u) ∧
           (∃ u v, u < v ∧ Icc u v ⊆ A ∧ v < a ∧ a - ε < u)

/-- Right accumulation of both bounded `A`-gaps and nontrivial closed intervals in `A` at `b`. -/
def RightAccum (A : Set ℝ) (b : ℝ) : Prop :=
  ∀ ε > 0, (∃ u v, IsBoundedGap A u v ∧ b < u ∧ v < b + ε) ∧
           (∃ u v, u < v ∧ Icc u v ⊆ A ∧ b < u ∧ v < b + ε)

/-- A nonempty compact set `A ⊆ ℝ` is a Cantorval (M-Cantorval, `GPW5.tex` Section 1) if it has
nonempty interior, at least one bounded gap, and every endpoint of every bounded gap is an
accumulation point of both other bounded `A`-gaps and nontrivial closed intervals in `A`
(from the side of `A`), together with the same accumulation at `sInf A` (right) and
`sSup A` (left). -/
def IsCantorval (A : Set ℝ) : Prop :=
  IsCompact A ∧ A.Nonempty ∧ (interior A).Nonempty ∧
  (∃ a b, IsBoundedGap A a b) ∧
  RightAccum A (sInf A) ∧
  LeftAccum A (sSup A) ∧
  (∀ a b, IsBoundedGap A a b → LeftAccum A a ∧ RightAccum A b)

/-! ## Section 2: General Properties of Achievement Sets, Cantorvals, and IFS Attractors -/

lemma isCantorval_not_multiInterval {A : Set ℝ} (hA : IsCantorval A) :
    ¬ ∃ S : Finset (ℝ × ℝ), A = ⋃ p ∈ S, Icc p.1 p.2 := by
  rintro ⟨S, hS⟩
  rcases hA with ⟨_, _, _, ⟨a, b, hab⟩, _, _, hgap⟩
  have hmem_fst : ∀ u v, IsBoundedGap A u v → v ∈ S.image Prod.fst := by
    intro u v ⟨huv, _, hvA, hdisj⟩
    rw [hS] at hvA
    rcases mem_iUnion₂.mp hvA with ⟨p, hpS, hp1, hp2⟩
    refine Finset.mem_image.mpr ⟨p, hpS, ?_⟩
    by_contra hne
    have hlt : p.1 < v := lt_of_le_of_ne hp1 hne
    let m := (max u p.1 + v) / 2
    have hm1 : max u p.1 < m := by dsimp [m]; linarith [max_lt huv hlt]
    have hm2 : m < v := by dsimp [m]; linarith [max_lt huv hlt]
    have hm_not : m ∉ A := hdisj ⟨lt_of_le_of_lt (le_max_left u p.1) hm1, hm2⟩
    have hm_in : m ∈ A := by
      rw [hS]
      exact mem_iUnion₂.mpr ⟨p, hpS, le_of_lt (lt_of_le_of_lt (le_max_right u p.1) hm1),
        le_trans (le_of_lt hm2) hp2⟩
    exact hm_not hm_in
  set T := (S.image Prod.fst).filter (fun t => b < t)
  by_cases hT : T.Nonempty
  · set m := T.min' hT
    have hm_mem : m ∈ T := Finset.min'_mem T hT
    have hbm : b < m := (Finset.mem_filter.mp hm_mem).2
    rcases ((hgap a b hab).2 (m - b) (sub_pos.mpr hbm)).1 with ⟨u, v, huv, hbu, hvm⟩
    have hv_gt : b < v := lt_trans hbu huv.1
    have hv_T : v ∈ T := Finset.mem_filter.mpr ⟨hmem_fst u v huv, hv_gt⟩
    have hle : m ≤ v := Finset.min'_le T v hv_T
    linarith
  · rcases ((hgap a b hab).2 1 one_pos).1 with ⟨u, v, huv, hbu, _⟩
    have hv_T : v ∈ T := Finset.mem_filter.mpr ⟨hmem_fst u v huv, lt_trans hbu huv.1⟩
    exact hT ⟨v, hv_T⟩

lemma isCantorval_infinite {A : Set ℝ} (hA : IsCantorval A) : A.Infinite := by
  intro hfin
  rcases hA.2.2.1 with ⟨x, hx⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  rcases hx with ⟨ε, hε, hball⟩
  have hsub : Ioo (x - ε) (x + ε) ⊆ A := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  exact (Set.Ioo_infinite (by linarith : x - ε < x + ε)) (hfin.subset hsub)

lemma isBoundedGap_image_mul {A : Set ℝ} {c a b : ℝ} (hc : 0 < c) :
    IsBoundedGap ((c * ·) '' A) a b ↔ IsBoundedGap A (a / c) (b / c) := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  constructor
  · rintro ⟨hab, ha, hb, hdisj⟩
    refine ⟨div_lt_div_of_pos_right hab hc, ?_, ?_, ?_⟩
    · rcases ha with ⟨x, hx, rfl⟩
      simpa [mul_div_cancel_left₀ _ hc0] using hx
    · rcases hb with ⟨x, hx, rfl⟩
      simpa [mul_div_cancel_left₀ _ hc0] using hx
    · intro x hx hxA
      have hcx : c * x ∈ Ioo a b :=
        ⟨by have := (div_lt_iff₀ hc).mp hx.1; linarith,
         by have := (lt_div_iff₀ hc).mp hx.2; linarith⟩
      exact hdisj hcx ⟨x, hxA, rfl⟩
  · rintro ⟨hab, ha, hb, hdisj⟩
    refine ⟨by rwa [div_lt_div_iff_of_pos_right hc] at hab,
            ⟨a / c, ha, mul_div_cancel₀ a hc0⟩,
            ⟨b / c, hb, mul_div_cancel₀ b hc0⟩, ?_⟩
    rintro x hx ⟨y, hyA, rfl⟩
    have hy : y ∈ Ioo (a / c) (b / c) :=
      ⟨by rw [div_lt_iff₀ hc]; linarith [hx.1], by rw [lt_div_iff₀ hc]; linarith [hx.2]⟩
    exact hdisj hy hyA

lemma isCantorval_image_mul {A : Set ℝ} {c : ℝ} (hc : 0 < c) (hA : IsCantorval A) :
    IsCantorval ((c * ·) '' A) := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  rcases hA with ⟨hcomp, hne, hint, ⟨a₀, b₀, hgap₀⟩, hinf, hsup, hgap⟩
  have hcomp' : IsCompact ((c * ·) '' A) := hcomp.image (continuous_const.mul continuous_id)
  have hne' : ((c * ·) '' A).Nonempty := hne.image _
  have hbdd_below : BddBelow A := hcomp.bddBelow
  have hbdd_above : BddAbove A := hcomp.bddAbove
  have hsInf : sInf ((c * ·) '' A) = c * sInf A := by
    have hbdd_below' : BddBelow ((c * ·) '' A) := by
      rcases hbdd_below with ⟨m, hm⟩
      exact ⟨c * m, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hx) hc.le⟩
    have h1 : c * sInf A ≤ sInf ((c * ·) '' A) := by
      refine le_csInf hne' ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd_below hx) hc.le
    have h2 : sInf ((c * ·) '' A) ≤ c * sInf A := by
      rw [← div_le_iff₀' hc]
      refine le_csInf hne ?_
      intro x hx
      rw [div_le_iff₀' hc]
      exact csInf_le hbdd_below' ⟨x, hx, rfl⟩
    exact le_antisymm h2 h1
  have hsSup : sSup ((c * ·) '' A) = c * sSup A := by
    have hbdd_above' : BddAbove ((c * ·) '' A) := by
      rcases hbdd_above with ⟨M, hM⟩
      exact ⟨c * M, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hx) hc.le⟩
    have h1 : sSup ((c * ·) '' A) ≤ c * sSup A := by
      refine csSup_le hne' ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd_above hx) hc.le
    have h2 : c * sSup A ≤ sSup ((c * ·) '' A) := by
      rw [← le_div_iff₀' hc]
      refine csSup_le hne ?_
      intro x hx
      rw [le_div_iff₀' hc]
      exact le_csSup hbdd_above' ⟨x, hx, rfl⟩
    exact le_antisymm h1 h2
  have hIcc_mul : ∀ {u v : ℝ}, Icc u v ⊆ A → Icc (c * u) (c * v) ⊆ (c * ·) '' A := by
    intro u v huv y hy
    refine ⟨y / c, huv ⟨?_, ?_⟩, mul_div_cancel₀ y hc0⟩
    · rw [le_div_iff₀ hc]; linarith [hy.1]
    · rw [div_le_iff₀ hc]; linarith [hy.2]
  refine ⟨hcomp', hne', ?_, ⟨c * a₀, c * b₀, ?_⟩, ?_, ?_, ?_⟩
  · rcases hint with ⟨x, hx⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨ε, hε, hball⟩
    refine ⟨c * x, ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨c * ε, mul_pos hc hε, ?_⟩
    intro y hy
    refine ⟨y / c, hball ?_, mul_div_cancel₀ y hc0⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
    have h1 : |y / c - x| = |y - c * x| / c := by
      rw [show y / c - x = (y - c * x) / c by field_simp, abs_div, abs_of_pos hc]
    rw [h1, div_lt_iff₀ hc]
    linarith
  · rw [isBoundedGap_image_mul hc]
    simpa [mul_div_cancel_left₀ _ hc0] using hgap₀
  · intro ε hε
    rw [hsInf]
    rcases hinf (ε / c) (div_pos hε hc) with ⟨⟨u, v, huv, h1, h2⟩, ⟨u', v', hlt, hsub, h1', h2'⟩⟩
    refine ⟨⟨c * u, c * v, ?_, mul_lt_mul_of_pos_left h1 hc, ?_⟩,
            ⟨c * u', c * v', mul_lt_mul_of_pos_left hlt hc, hIcc_mul hsub,
             mul_lt_mul_of_pos_left h1' hc, ?_⟩⟩
    · rw [isBoundedGap_image_mul hc]; simpa [mul_div_cancel_left₀ _ hc0] using huv
    · have : c * v < c * (sInf A + ε / c) := mul_lt_mul_of_pos_left h2 hc
      rw [mul_add, mul_div_cancel₀ _ hc0] at this; exact this
    · have : c * v' < c * (sInf A + ε / c) := mul_lt_mul_of_pos_left h2' hc
      rw [mul_add, mul_div_cancel₀ _ hc0] at this; exact this
  · intro ε hε
    rw [hsSup]
    rcases hsup (ε / c) (div_pos hε hc) with ⟨⟨u, v, huv, h1, h2⟩, ⟨u', v', hlt, hsub, h1', h2'⟩⟩
    refine ⟨⟨c * u, c * v, ?_, mul_lt_mul_of_pos_left h1 hc, ?_⟩,
            ⟨c * u', c * v', mul_lt_mul_of_pos_left hlt hc, hIcc_mul hsub,
             mul_lt_mul_of_pos_left h1' hc, ?_⟩⟩
    · rw [isBoundedGap_image_mul hc]; simpa [mul_div_cancel_left₀ _ hc0] using huv
    · have : c * (sSup A - ε / c) < c * u := mul_lt_mul_of_pos_left h2 hc
      rw [mul_sub, mul_div_cancel₀ _ hc0] at this; exact this
    · have : c * (sSup A - ε / c) < c * u' := mul_lt_mul_of_pos_left h2' hc
      rw [mul_sub, mul_div_cancel₀ _ hc0] at this; exact this
  · intro a b hab
    have hab' : IsBoundedGap A (a / c) (b / c) := (isBoundedGap_image_mul hc).mp hab
    constructor
    · intro ε hε
      rcases (hgap (a / c) (b / c) hab').1 (ε / c) (div_pos hε hc) with
        ⟨⟨u, v, huv, h1, h2⟩, ⟨u', v', hlt, hsub, h1', h2'⟩⟩
      refine ⟨⟨c * u, c * v, ?_, ?_, ?_⟩,
              ⟨c * u', c * v', mul_lt_mul_of_pos_left hlt hc, hIcc_mul hsub, ?_, ?_⟩⟩
      · rw [isBoundedGap_image_mul hc]; simpa [mul_div_cancel_left₀ _ hc0] using huv
      · have := mul_lt_mul_of_pos_left h1 hc; rwa [mul_div_cancel₀ _ hc0] at this
      · have := mul_lt_mul_of_pos_left h2 hc
        rw [mul_sub, mul_div_cancel₀ _ hc0, mul_div_cancel₀ _ hc0] at this; exact this
      · have := mul_lt_mul_of_pos_left h1' hc; rwa [mul_div_cancel₀ _ hc0] at this
      · have := mul_lt_mul_of_pos_left h2' hc
        rw [mul_sub, mul_div_cancel₀ _ hc0, mul_div_cancel₀ _ hc0] at this; exact this
    · intro ε hε
      rcases (hgap (a / c) (b / c) hab').2 (ε / c) (div_pos hε hc) with
        ⟨⟨u, v, huv, h1, h2⟩, ⟨u', v', hlt, hsub, h1', h2'⟩⟩
      refine ⟨⟨c * u, c * v, ?_, ?_, ?_⟩,
              ⟨c * u', c * v', mul_lt_mul_of_pos_left hlt hc, hIcc_mul hsub, ?_, ?_⟩⟩
      · rw [isBoundedGap_image_mul hc]; simpa [mul_div_cancel_left₀ _ hc0] using huv
      · have := mul_lt_mul_of_pos_left h1 hc; rwa [mul_div_cancel₀ _ hc0] at this
      · have := mul_lt_mul_of_pos_left h2 hc
        rw [mul_add, mul_div_cancel₀ _ hc0, mul_div_cancel₀ _ hc0] at this; exact this
      · have := mul_lt_mul_of_pos_left h1' hc; rwa [mul_div_cancel₀ _ hc0] at this
      · have := mul_lt_mul_of_pos_left h2' hc
        rw [mul_add, mul_div_cancel₀ _ hc0, mul_div_cancel₀ _ hc0] at this; exact this

lemma achievementSet_zero_mem (x : ℕ → ℝ) : (0 : ℝ) ∈ achievementSet x :=
  ⟨fun _ => false, by simp [hasSum_zero]⟩

lemma achievementSet_tsum_mem {x : ℕ → ℝ} (hx : Summable x) :
    (∑' n, x n) ∈ achievementSet x :=
  ⟨fun _ => true, by simpa using hx.hasSum⟩

lemma achievementSet_subset_Icc {x : ℕ → ℝ} (hpos : ∀ n, 0 ≤ x n) (hx : Summable x) :
    achievementSet x ⊆ Icc 0 (∑' n, x n) := by
  rintro y ⟨ε, hy⟩
  constructor
  · exact hy.nonneg (fun n => by split_ifs <;> [exact hpos n; exact le_rfl])
  · exact hasSum_le (fun n => by split_ifs <;> [exact le_rfl; exact hpos n]) hy hx.hasSum

lemma achievementSet_symm {x : ℕ → ℝ} (hx : Summable x) {y : ℝ} :
    y ∈ achievementSet x ↔ (∑' n, x n) - y ∈ achievementSet x := by
  have hdir : ∀ z ∈ achievementSet x, (∑' n, x n) - z ∈ achievementSet x := by
    rintro z ⟨ε, hz⟩
    refine ⟨fun n => !(ε n), ?_⟩
    have hsub := hx.hasSum.sub hz
    refine hsub.congr_fun fun n => ?_
    cases h : ε n <;> simp [h]
  constructor
  · exact hdir y
  · intro h
    have := hdir _ h
    simpa [sub_sub_cancel] using this

lemma achievementSet_mul_left {x : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    achievementSet (fun n => c * x n) = (c * ·) '' achievementSet x := by
  ext y
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨y / c, ⟨ε, ?_⟩, mul_div_cancel₀ y hc⟩
    have h1 := hε.mul_left c⁻¹
    have h2 : c⁻¹ * y = y / c := by ring
    rw [h2] at h1
    refine h1.congr_fun fun n => ?_
    cases ε n <;> simp [inv_mul_cancel_left₀ hc]
  · rintro ⟨z, ⟨ε, hε⟩, rfl⟩
    refine ⟨ε, ?_⟩
    refine (hε.mul_left c).congr_fun fun n => ?_
    cases ε n <;> simp

lemma achievementSet_isCompact {x : ℕ → ℝ} (hx : Summable x) :
    IsCompact (achievementSet x) := by
  have hx_abs : Summable (fun n => |x n|) := hx.abs
  let φ : (ℕ → Bool) → ℝ := fun ε => ∑' n, if ε n then x n else 0
  have hcont : Continuous φ := by
    refine continuous_tsum (fun n => ?_) hx_abs (fun n ε => ?_)
    · exact (continuous_of_discreteTopology (f := fun b : Bool => if b then x n else 0)).comp
        (continuous_apply n)
    · rw [Real.norm_eq_abs]
      split_ifs <;> simp
  have himg : achievementSet x = φ '' (univ : Set (ℕ → Bool)) := by
    ext y
    constructor
    · rintro ⟨ε, hε⟩
      exact ⟨ε, mem_univ ε, hε.tsum_eq⟩
    · rintro ⟨ε, _, rfl⟩
      have hs : Summable (fun n => if ε n then x n else 0) :=
        Summable.of_norm_bounded hx_abs (fun n => by rw [Real.norm_eq_abs]; split_ifs <;> simp)
      exact ⟨ε, hs.hasSum⟩
  rw [himg]
  exact isCompact_univ.image hcont

lemma list_sum_eq_sum_fin (k : List ℝ) : k.sum = ∑ i : Fin k.length, k.get i := by
  induction k with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, ih]
    change a + ∑ i : Fin l.length, l.get i = ∑ i : Fin (l.length + 1), (a :: l).get i
    rw [Fin.sum_univ_succ]
    rfl

lemma listSubsums_map_natCast (l : List ℕ) :
    listSubsums (l.map (Nat.cast : ℕ → ℝ)) = (listSubsumsNat l).toFinset.image (Nat.cast : ℕ → ℝ) := by
  induction l with
  | nil => simp [listSubsums, listSubsumsNat]
  | cons a l ih =>
    simp only [List.map_cons, listSubsums, listSubsumsNat, ih]
    ext x
    simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨m, hm, rfl⟩ | ⟨y, ⟨m, hm, rfl⟩, rfl⟩)
      · exact ⟨m, Or.inl hm, rfl⟩
      · exact ⟨a + m, Or.inr ⟨m, hm, rfl⟩, by push_cast; ring⟩
    · rintro ⟨m, hm | ⟨n, hn, rfl⟩, rfl⟩
      · exact Or.inl ⟨m, hm, rfl⟩
      · exact Or.inr ⟨(n : ℝ), ⟨n, hn, rfl⟩, by push_cast; ring⟩

lemma listSubsums_append_singleton (l : List ℝ) (a : ℝ) :
    listSubsums (l ++ [a]) = listSubsums l ∪ (listSubsums l).image (a + ·) := by
  induction l with
  | nil =>
    ext x
    simp [listSubsums]
  | cons b l ih =>
    ext x
    simp only [List.cons_append, listSubsums, ih, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((hx | ⟨y, hy, rfl⟩) | ⟨z, (hz | ⟨y, hy, rfl⟩), rfl⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr ⟨y, Or.inl hy, rfl⟩
      · exact Or.inl (Or.inr ⟨z, hz, rfl⟩)
      · exact Or.inr ⟨b + y, Or.inr ⟨y, hy, rfl⟩, by ring⟩
    · rintro ((hx | ⟨y, hy, rfl⟩) | ⟨z, (hz | ⟨y, hy, rfl⟩), rfl⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr ⟨y, Or.inl hy, rfl⟩
      · exact Or.inl (Or.inr ⟨z, hz, rfl⟩)
      · exact Or.inr ⟨a + y, Or.inr ⟨y, hy, rfl⟩, by ring⟩

lemma mem_listSubsums_iff (k : List ℝ) (s : ℝ) :
    s ∈ listSubsums k ↔
      ∃ ε : Fin k.length → Bool, s = ∑ i : Fin k.length, if ε i then k.get i else 0 := by
  induction k generalizing s with
  | nil =>
    simp [listSubsums]
  | cons a l ih =>
    simp only [listSubsums, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨ε, rfl⟩ | ⟨t, ⟨ε, rfl⟩, rfl⟩)
      · let ε' : Fin (l.length + 1) → Bool := Fin.cons false ε
        refine ⟨ε', ?_⟩
        change (∑ i : Fin l.length, if ε i then l.get i else 0) =
          ∑ i : Fin (l.length + 1), if ε' i then (a :: l).get i else 0
        rw [Fin.sum_univ_succ]
        simp [ε']
      · let ε' : Fin (l.length + 1) → Bool := Fin.cons true ε
        refine ⟨ε', ?_⟩
        change a + (∑ i : Fin l.length, if ε i then l.get i else 0) =
          ∑ i : Fin (l.length + 1), if ε' i then (a :: l).get i else 0
        rw [Fin.sum_univ_succ]
        simp [ε']
    · rintro ⟨ε, rfl⟩
      have hsplit : (∑ i : Fin (a :: l).length, if ε i then (a :: l).get i else 0) =
          (if ε ⟨0, by simp⟩ then a else 0) +
            ∑ i : Fin l.length, if ε i.succ then l.get i else 0 := by
        change (∑ i : Fin (l.length + 1), if ε i then (a :: l).get i else 0) = _
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsplit]
      cases h0 : ε ⟨0, by simp⟩
      · left
        exact ⟨fun i => ε i.succ, by simp⟩
      · right
        exact ⟨∑ i : Fin l.length, if ε i.succ then l.get i else 0,
               ⟨fun i => ε i.succ, rfl⟩, by simp⟩

lemma listSubsums_bounds {k : List ℝ} (hk : ∀ a ∈ k, 0 ≤ a) {s : ℝ} (hs : s ∈ listSubsums k) :
    0 ≤ s ∧ s ≤ k.sum := by
  rw [mem_listSubsums_iff] at hs
  rcases hs with ⟨ε, rfl⟩
  constructor
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hk _ (List.get_mem k i); exact le_rfl]
  · rw [list_sum_eq_sum_fin]
    exact Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact hk _ (List.get_mem k i)]

lemma multigeometricSeq0_shift {k : List ℝ} (hk : k ≠ []) (q : ℝ) (n : ℕ) :
    multigeometricSeq0 k q (n + k.length) = q * multigeometricSeq0 k q n := by
  have hm : 0 < k.length := List.length_pos_of_ne_nil hk
  simp only [multigeometricSeq0, Nat.add_mod_right, Nat.add_div_right _ hm, pow_succ']
  ring

lemma multigeometricSeq_eq_mul {k : List ℝ} (q : ℝ) (n : ℕ) :
    multigeometricSeq k q n = q * multigeometricSeq0 k q n := by
  simp only [multigeometricSeq, multigeometricSeq0, pow_succ']
  ring

private lemma list_getD_eq (k : List ℝ) (i : ℕ) (h : i < k.length) :
    k.getD i 0 = k.get ⟨i, h⟩ := by
  simp [List.getD, h]

private lemma list_getD_default (k : List ℝ) (i : ℕ) (h : k.length ≤ i) :
    k.getD i 0 = 0 := by
  simp [List.getD, not_lt.mpr h]

lemma multigeometricSeq0_hasSum {k : List ℝ} (hk : k ≠ []) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (multigeometricSeq0 k q) (k.sum / (1 - q)) := by
  have hm : 0 < k.length := List.length_pos_of_ne_nil hk
  have hcol : ∀ i : Fin k.length,
      HasSum (fun n : ℕ => if n % k.length = i.1 then k.get i * q ^ (n / k.length) else 0)
        (k.get i * (1 - q)⁻¹) := by
    intro i
    let f : ℕ → ℕ := fun j => j * k.length + i.1
    have hfinj : Function.Injective f := by
      intro a b hab
      dsimp [f] at hab
      exact mul_right_cancel₀ (ne_of_gt hm) (add_right_cancel hab)
    have hgeom : HasSum (fun j : ℕ => k.get i * q ^ j) (k.get i * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (k.get i)
    rw [← hfinj.hasSum_iff (f := fun n : ℕ => if n % k.length = i.1 then k.get i * q ^ (n / k.length) else 0)]
    · refine hgeom.congr_fun fun j => ?_
      dsimp [f]
      rw [mul_comm j k.length, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2, if_pos rfl,
          Nat.mul_add_div hm, Nat.div_eq_of_lt i.2, add_zero]
    · intro n hn
      by_cases hmod : n % k.length = i.1
      · exfalso
        apply hn
        refine ⟨n / k.length, ?_⟩
        dsimp [f]
        rw [mul_comm, ← hmod, Nat.div_add_mod]
      · simp [hmod]
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin k.length))) (fun i _ => hcol i)
  have hval : (∑ i : Fin k.length, k.get i * (1 - q)⁻¹) = k.sum / (1 - q) := by
    rw [← Finset.sum_mul, ← list_sum_eq_sum_fin, div_eq_mul_inv]
  rw [hval] at hsum
  refine hsum.congr_fun fun n => ?_
  have hmod_lt : n % k.length < k.length := Nat.mod_lt n hm
  rw [Finset.sum_eq_single (⟨n % k.length, hmod_lt⟩ : Fin k.length)]
  · simp only [↓reduceIte, multigeometricSeq0, list_getD_eq k (n % k.length) hmod_lt]
  · intro i _ hne
    have hne' : n % k.length ≠ i.1 := fun h => hne (Fin.ext h.symm)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma multigeometricSeq0_summable {k : List ℝ} (hk : k ≠ []) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (multigeometricSeq0 k q) :=
  (multigeometricSeq0_hasSum hk hq0 hq1).summable

lemma multigeometricSeq_summable {k : List ℝ} (hk : k ≠ []) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (multigeometricSeq k q) := by
  have heq : multigeometricSeq k q = fun n => q * multigeometricSeq0 k q n :=
    funext (multigeometricSeq_eq_mul q)
  rw [heq]
  exact (multigeometricSeq0_summable hk hq0 hq1).mul_left q

lemma multigeometricSeq0_tsum {k : List ℝ} (hk : k ≠ []) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n, multigeometricSeq0 k q n) = k.sum / (1 - q) :=
  (multigeometricSeq0_hasSum hk hq0 hq1).tsum_eq

lemma multigeometricSeq0_nonneg {k : List ℝ} (hk : ∀ a ∈ k, 0 ≤ a) {q : ℝ} (hq0 : 0 ≤ q) (n : ℕ) :
    0 ≤ multigeometricSeq0 k q n := by
  unfold multigeometricSeq0
  refine mul_nonneg ?_ (pow_nonneg hq0 _)
  by_cases h : n % k.length < k.length
  · rw [list_getD_eq k (n % k.length) h]
    exact hk _ (List.get_mem k ⟨n % k.length, h⟩)
  · rw [list_getD_default k (n % k.length) (not_lt.mp h)]

lemma ifsStep_mono {S : Finset ℝ} {q : ℝ} {X Y : Set ℝ} (h : X ⊆ Y) :
    ifsStep S q X ⊆ ifsStep S q Y := by
  intro y hy
  rcases mem_iUnion₂.mp hy with ⟨s, hs, t, ht, rfl⟩
  exact mem_iUnion₂.mpr ⟨s, hs, t, h ht, rfl⟩

lemma ifsStep_Icc_subset {k : List ℝ} (hk_nn : ∀ a ∈ k, 0 ≤ a) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ifsStep (listSubsums k) q (Icc 0 (k.sum / (1 - q))) ⊆ Icc 0 (k.sum / (1 - q)) := by
  intro y hy
  rcases mem_iUnion₂.mp hy with ⟨s, hs, t, ht, rfl⟩
  have hsb := listSubsums_bounds hk_nn hs
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  constructor
  · nlinarith [ht.1]
  · have hmul : q * t ≤ q * (k.sum / (1 - q)) := mul_le_mul_of_nonneg_left ht.2 hq0
    have hsum_eq : k.sum + q * (k.sum / (1 - q)) = k.sum / (1 - q) := by
      field_simp [ne_of_gt h1q]; ring
    linarith

lemma ifsStep_iterate_anti {k : List ℝ} (hk_nn : ∀ a ∈ k, 0 ≤ a) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Antitone (fun n => (ifsStep (listSubsums k) q)^[n] (Icc 0 (k.sum / (1 - q)))) := by
  refine antitone_nat_of_succ_le fun n => ?_
  induction n with
  | zero => exact ifsStep_Icc_subset hk_nn hq0 hq1
  | succ n ih =>
    rw [Function.iterate_succ_apply' (ifsStep (listSubsums k) q) (n + 1)]
    conv_rhs => rw [Function.iterate_succ_apply' (ifsStep (listSubsums k) q) n]
    exact ifsStep_mono ih

lemma multigeometric_fixed_point {k : List ℝ} (hk : k ≠ []) {q : ℝ} (hq0 : 0 < q) :
    achievementSet (multigeometricSeq0 k q) =
      ifsStep (listSubsums k) q (achievementSet (multigeometricSeq0 k q)) := by
  have hq0' : q ≠ 0 := ne_of_gt hq0
  let x := multigeometricSeq0 k q
  ext y
  constructor
  · rintro ⟨ε, hε⟩
    set s := ∑ i : Fin k.length, if ε i.1 then k.get i else 0
    have hs_mem : s ∈ listSubsums k := (mem_listSubsums_iff k s).mpr ⟨fun i => ε i.1, rfl⟩
    have hinit : (∑ i ∈ Finset.range k.length, if ε i then x i else 0) = s := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [x, multigeometricSeq0, Nat.mod_eq_of_lt i.2, Nat.div_eq_of_lt i.2, pow_zero,
        mul_one, list_getD_eq k i.1 i.2]
    have htail : HasSum (fun n => if ε (n + k.length) then x (n + k.length) else 0) (y - s) := by
      rw [← hinit]
      exact (hasSum_nat_add_iff' k.length).mpr hε
    have htail' : HasSum (fun n => if ε (n + k.length) then x n else 0) ((y - s) / q) := by
      have h1 := htail.mul_left q⁻¹
      have h2 : q⁻¹ * (y - s) = (y - s) / q := by ring
      rw [h2] at h1
      refine h1.congr_fun fun n => ?_
      cases ε (n + k.length)
      · simp
      · simp only [↓reduceIte, x, multigeometricSeq0_shift hk q n, inv_mul_cancel_left₀ hq0']
    exact mem_iUnion₂.mpr ⟨s, hs_mem, (y - s) / q, ⟨fun n => ε (n + k.length), htail'⟩,
      by field_simp; ring⟩
  · intro hy
    rcases mem_iUnion₂.mp hy with ⟨s, hs, t, ⟨ε₁, hε₁⟩, rfl⟩
    rcases (mem_listSubsums_iff k s).mp hs with ⟨ε₀, rfl⟩
    let ε : ℕ → Bool := fun n => if h : n < k.length then ε₀ ⟨n, h⟩ else ε₁ (n - k.length)
    refine ⟨ε, ?_⟩
    rw [← hasSum_nat_add_iff' k.length]
    have hinit : (∑ i ∈ Finset.range k.length, if ε i then x i else 0) =
        ∑ i : Fin k.length, if ε₀ i then k.get i else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ε, i.2, ↓reduceDIte, x, multigeometricSeq0, Nat.mod_eq_of_lt i.2,
        Nat.div_eq_of_lt i.2, pow_zero, mul_one, list_getD_eq k i.1 i.2]
    rw [hinit, add_sub_cancel_left]
    refine (hε₁.mul_left q).congr_fun fun n => ?_
    have hge : ¬ (n + k.length < k.length) := by omega
    simp only [ε, hge, ↓reduceDIte, Nat.add_sub_cancel]
    cases ε₁ n
    · simp
    · simp only [↓reduceIte, multigeometricSeq0_shift hk q n]

/-- Exact characterization `K = ⋂ n, Φ^[n] (Icc 0 r0)` without Hausdorff metric. -/
lemma multigeometric_eq_iInter {k : List ℝ} (hk : k ≠ []) (hk_nn : ∀ a ∈ k, 0 ≤ a)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    achievementSet (multigeometricSeq0 k q) =
      ⋂ n : ℕ, (ifsStep (listSubsums k) q)^[n] (Icc 0 (k.sum / (1 - q))) := by
  set K := achievementSet (multigeometricSeq0 k q)
  set S := listSubsums k
  set r0 := k.sum / (1 - q)
  have hsum : Summable (multigeometricSeq0 k q) := multigeometricSeq0_summable hk hq0.le hq1
  have htsum : (∑' n, multigeometricSeq0 k q n) = r0 := multigeometricSeq0_tsum hk hq0.le hq1
  have hK_sub : K ⊆ Icc 0 r0 := by
    rw [← htsum]
    exact achievementSet_subset_Icc (multigeometricSeq0_nonneg hk_nn hq0.le) hsum
  have hK_fp : K = ifsStep S q K := multigeometric_fixed_point hk hq0
  have hK_closed : IsClosed K := (achievementSet_isCompact hsum).isClosed
  have hr0_nn : 0 ≤ r0 := div_nonneg (List.sum_nonneg hk_nn) (sub_nonneg.mpr hq1.le)
  ext y
  constructor
  · intro hy
    refine mem_iInter.mpr fun n => ?_
    induction n generalizing y with
    | zero => exact hK_sub hy
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [hK_fp] at hy
      exact ifsStep_mono (fun z hz => ih z hz) hy
  · intro hy
    have happrox : ∀ n : ℕ, ∀ z ∈ (ifsStep S q)^[n] (Icc 0 r0), ∃ p ∈ K, |z - p| ≤ q ^ n * r0 := by
      intro n
      induction n with
      | zero =>
        intro z hz
        refine ⟨0, achievementSet_zero_mem _, ?_⟩
        rw [sub_zero, pow_zero, one_mul, abs_of_nonneg hz.1]
        exact hz.2
      | succ n ih =>
        intro z hz
        rw [Function.iterate_succ_apply'] at hz
        rcases mem_iUnion₂.mp hz with ⟨s, hs, w, hw, rfl⟩
        rcases ih w hw with ⟨p, hpK, hdist⟩
        refine ⟨s + q * p, ?_, ?_⟩
        · rw [hK_fp]
          exact mem_iUnion₂.mpr ⟨s, hs, p, hpK, rfl⟩
        · have h1 : (s + q * w) - (s + q * p) = q * (w - p) := by ring
          rw [h1, abs_mul, abs_of_pos hq0, pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left hdist hq0.le
    rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ => q ^ n * r0) atTop (nhds (0 * r0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const r0
    rw [zero_mul] at htend
    rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N, hN⟩
    have hN' : q ^ N * r0 < ε := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le N) hr0_nn)] at this
      exact this
    rcases happrox N y (mem_iInter.mp hy N) with ⟨p, hpK, hdist⟩
    refine ⟨p, hpK, ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hdist hN'

/-- Invariant-interval criterion: if `[u, v] ⊆ [0, r0]` satisfies `[u, v] ⊆ Φ([u, v])`, then
`[u, v] ⊆ K`. -/
lemma invariant_interval_subset {k : List ℝ} (hk : k ≠ []) (hk_nn : ∀ a ∈ k, 0 ≤ a)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {u v : ℝ}
    (hsub : Icc u v ⊆ Icc 0 (k.sum / (1 - q)))
    (hinv : Icc u v ⊆ ifsStep (listSubsums k) q (Icc u v)) :
    Icc u v ⊆ achievementSet (multigeometricSeq0 k q) := by
  rw [multigeometric_eq_iInter hk hk_nn hq0 hq1]
  refine subset_iInter fun n => ?_
  induction n with
  | zero => exact hsub
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hinv.trans (ifsStep_mono ih)

lemma ifsStep_Icc_mem {S : Finset ℝ} {q u v x s : ℝ} (hq : 0 < q)
    (hs : s ∈ S) (h1 : s + q * u ≤ x) (h2 : x ≤ s + q * v) :
    x ∈ ifsStep S q (Icc u v) := by
  refine mem_iUnion₂.mpr ⟨s, hs, (x - s) / q, ⟨?_, ?_⟩, by field_simp; ring⟩
  · rw [le_div_iff₀ hq]; linarith
  · rw [div_le_iff₀ hq]; linarith

/-! ### Local-Affine Cantorval Transfer Lemmas -/

lemma isBoundedGap_symm {K : Set ℝ} {r0 a b : ℝ} (hsymm : ∀ x, x ∈ K ↔ r0 - x ∈ K)
    (hab : IsBoundedGap K a b) : IsBoundedGap K (r0 - b) (r0 - a) := by
  rcases hab with ⟨hlt, ha, hb, hdisj⟩
  refine ⟨by linarith, (hsymm b).mp hb, (hsymm a).mp ha, ?_⟩
  intro x hx hxK
  exact hdisj ⟨by linarith [hx.2], by linarith [hx.1]⟩ ((hsymm x).mp hxK)

lemma leftAccum_of_rightAccum_symm {K : Set ℝ} {r0 a : ℝ} (hsymm : ∀ x, x ∈ K ↔ r0 - x ∈ K)
    (hR : RightAccum K (r0 - a)) : LeftAccum K a := by
  intro ε hε
  rcases hR ε hε with ⟨⟨u, v, huv, h1, h2⟩, ⟨u', v', hlt, hsub, h1', h2'⟩⟩
  refine ⟨⟨r0 - v, r0 - u, isBoundedGap_symm hsymm huv, by linarith, by linarith⟩,
          ⟨r0 - v', r0 - u', by linarith, ?_, by linarith, by linarith⟩⟩
  intro x hx
  exact (hsymm x).mpr (hsub ⟨by linarith [hx.2], by linarith [hx.1]⟩)

lemma rightAccum_of_leftAccum_symm {K : Set ℝ} {r0 b : ℝ} (hsymm : ∀ x, x ∈ K ↔ r0 - x ∈ K)
    (hL : LeftAccum K (r0 - b)) : RightAccum K b := by
  intro ε hε
  rcases hL ε hε with ⟨⟨u, v, huv, h1, h2⟩, ⟨u', v', hlt, hsub, h1', h2'⟩⟩
  refine ⟨⟨r0 - v, r0 - u, isBoundedGap_symm hsymm huv, by linarith, by linarith⟩,
          ⟨r0 - v', r0 - u', by linarith, ?_, by linarith, by linarith⟩⟩
  intro x hx
  exact (hsymm x).mpr (hsub ⟨by linarith [hx.2], by linarith [hx.1]⟩)

lemma rightAccum_zero_of_local_scale {K : Set ℝ} {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 < δ)
    (hscale : ∀ x ∈ Icc 0 δ, x ∈ K ↔ x / q ∈ K)
    (hgap : ∃ g1 g2, IsBoundedGap K g1 g2 ∧ 0 < g1 ∧ g2 < δ)
    (hint : ∃ i1 i2, i1 < i2 ∧ Icc i1 i2 ⊆ K ∧ 0 < i1 ∧ i2 < δ) :
    RightAccum K 0 := by
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hstep_gap : ∀ {u v : ℝ}, IsBoundedGap K u v → 0 < u → v < δ →
      IsBoundedGap K (q * u) (q * v) ∧ 0 < q * u ∧ q * v < q * δ := by
    intro u v ⟨huv, hu, hv, hdisj⟩ hu0 hvδ
    have hqu_mem : q * u ∈ Icc 0 δ := ⟨mul_nonneg hq0.le hu0.le, by nlinarith⟩
    have hqv_mem : q * v ∈ Icc 0 δ := ⟨mul_nonneg hq0.le (lt_trans hu0 huv).le, by nlinarith⟩
    refine ⟨⟨mul_lt_mul_of_pos_left huv hq0,
             (hscale (q * u) hqu_mem).mpr (by simpa [mul_div_cancel_left₀ _ hq_ne] using hu),
             (hscale (q * v) hqv_mem).mpr (by simpa [mul_div_cancel_left₀ _ hq_ne] using hv), ?_⟩,
            mul_pos hq0 hu0, mul_lt_mul_of_pos_left hvδ hq0⟩
    intro x hx hxK
    have hx_mem : x ∈ Icc 0 δ := ⟨by linarith [hx.1, mul_pos hq0 hu0], by nlinarith [hx.2]⟩
    have hx' : x / q ∈ K := (hscale x hx_mem).mp hxK
    have hxIoo : x / q ∈ Ioo u v :=
      ⟨by rw [lt_div_iff₀ hq0]; linarith [hx.1], by rw [div_lt_iff₀ hq0]; linarith [hx.2]⟩
    exact hdisj hxIoo hx'
  have hstep_int : ∀ {u v : ℝ}, u < v → Icc u v ⊆ K → 0 < u → v < δ →
      q * u < q * v ∧ Icc (q * u) (q * v) ⊆ K ∧ 0 < q * u ∧ q * v < q * δ := by
    intro u v huv hsub hu0 hvδ
    refine ⟨mul_lt_mul_of_pos_left huv hq0, ?_, mul_pos hq0 hu0, mul_lt_mul_of_pos_left hvδ hq0⟩
    intro x hx
    have hx_mem : x ∈ Icc 0 δ := ⟨by linarith [hx.1, mul_pos hq0 hu0], by nlinarith [hx.2]⟩
    rw [hscale x hx_mem]
    refine hsub ⟨?_, ?_⟩
    · rw [le_div_iff₀ hq0]; linarith [hx.1]
    · rw [div_le_iff₀ hq0]; linarith [hx.2]
  have hpow_gap : ∀ n : ℕ, ∃ u v, IsBoundedGap K u v ∧ 0 < u ∧ v < q ^ n * δ := by
    intro n
    induction n with
    | zero => simpa using hgap
    | succ n ih =>
      rcases ih with ⟨u, v, huv, hu0, hv⟩
      have hvδ : v < δ := lt_of_lt_of_le hv
        (by nlinarith [pow_le_one₀ hq0.le hq1.le (n := n)])
      rcases hstep_gap huv hu0 hvδ with ⟨huv', hu0', _⟩
      exact ⟨q * u, q * v, huv', hu0', by rw [pow_succ', mul_assoc]; exact mul_lt_mul_of_pos_left hv hq0⟩
  have hpow_int : ∀ n : ℕ, ∃ u v, u < v ∧ Icc u v ⊆ K ∧ 0 < u ∧ v < q ^ n * δ := by
    intro n
    induction n with
    | zero => simpa using hint
    | succ n ih =>
      rcases ih with ⟨u, v, huv, hsub, hu0, hv⟩
      have hvδ : v < δ := lt_of_lt_of_le hv
        (by nlinarith [pow_le_one₀ hq0.le hq1.le (n := n)])
      rcases hstep_int huv hsub hu0 hvδ with ⟨huv', hsub', hu0', _⟩
      exact ⟨q * u, q * v, huv', hsub', hu0',
        by rw [pow_succ', mul_assoc]; exact mul_lt_mul_of_pos_left hv hq0⟩
  intro ε hε
  have htend : Tendsto (fun n : ℕ => q ^ n * δ) atTop (nhds (0 * δ)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const δ
  rw [zero_mul] at htend
  rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨N, hN⟩
  have hN' : q ^ N * δ < ε := by
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq0.le N) hδ.le)] at this
    exact this
  rcases hpow_gap N with ⟨u, v, huv, hu0, hv⟩
  rcases hpow_int N with ⟨u', v', huv', hsub', hu0', hv'⟩
  exact ⟨⟨u, v, huv, hu0, by linarith⟩, ⟨u', v', huv', hsub', hu0', by linarith⟩⟩

lemma local_affine_gap_pullback {K : Set ℝ} {s q u₀ v₀ a b : ℝ} (hq : 0 < q)
    (hloc : ∀ x ∈ Icc u₀ v₀, x ∈ K ↔ (x - s) / q ∈ K)
    (hab : IsBoundedGap K a b) (hu : u₀ ≤ a) (hv : b ≤ v₀) :
    IsBoundedGap K ((a - s) / q) ((b - s) / q) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  rcases hab with ⟨hlt, ha, hb, hdisj⟩
  refine ⟨div_lt_div_of_pos_right (sub_lt_sub_right hlt s) hq,
          (hloc a ⟨hu, le_trans hlt.le hv⟩).mp ha,
          (hloc b ⟨le_trans hu hlt.le, hv⟩).mp hb, ?_⟩
  intro t ht htK
  have hx_mem : s + q * t ∈ Icc u₀ v₀ :=
    ⟨by have := (div_lt_iff₀ hq).mp ht.1; linarith,
     by have := (lt_div_iff₀ hq).mp ht.2; linarith⟩
  have hxK : s + q * t ∈ K := by
    rw [hloc (s + q * t) hx_mem]
    simpa [add_sub_cancel_left, mul_div_cancel_left₀ _ hq0] using htK
  have hxIoo : s + q * t ∈ Ioo a b :=
    ⟨by have := (div_lt_iff₀ hq).mp ht.1; linarith,
     by have := (lt_div_iff₀ hq).mp ht.2; linarith⟩
  exact hdisj hxIoo hxK

lemma local_affine_leftAccum {K : Set ℝ} {s q u₀ v₀ a : ℝ} (hq : 0 < q)
    (hloc : ∀ x ∈ Icc u₀ v₀, x ∈ K ↔ (x - s) / q ∈ K)
    (hua : u₀ < a) (hav : a ≤ v₀) (hL : LeftAccum K ((a - s) / q)) :
    LeftAccum K a := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  intro ε hε
  set δ := min ε (a - u₀)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hua)
  rcases hL (δ / q) (div_pos hδ hq) with
    ⟨⟨u, v, huv, h1, h2⟩, ⟨u', v', hlt, hsub, h1', h2'⟩⟩
  have hpush_gap : ∀ {x y : ℝ}, IsBoundedGap K x y →
      (a - s) / q - δ / q < x → y < (a - s) / q →
      IsBoundedGap K (s + q * x) (s + q * y) ∧ s + q * y < a ∧ a - ε < s + q * x := by
    intro x y ⟨hxy, hxK, hyK, hdisj⟩ hlo hhi
    have hlo' : a - δ < s + q * x := by
      have := mul_lt_mul_of_pos_left hlo hq
      rw [mul_sub, mul_div_cancel₀ _ hq0, mul_div_cancel₀ _ hq0] at this; linarith
    have hhi' : s + q * y < a := by
      have := mul_lt_mul_of_pos_left hhi hq
      rw [mul_div_cancel₀ _ hq0] at this; linarith
    have hδ_le1 : δ ≤ ε := min_le_left _ _
    have hδ_le2 : δ ≤ a - u₀ := min_le_right _ _
    have hxm : s + q * x ∈ Icc u₀ v₀ := ⟨by linarith, by linarith [mul_lt_mul_of_pos_left hxy hq]⟩
    have hym : s + q * y ∈ Icc u₀ v₀ := ⟨by linarith [mul_lt_mul_of_pos_left hxy hq], by linarith⟩
    refine ⟨⟨by linarith [mul_lt_mul_of_pos_left hxy hq],
             (hloc _ hxm).mpr (by simpa [add_sub_cancel_left, mul_div_cancel_left₀ _ hq0] using hxK),
             (hloc _ hym).mpr (by simpa [add_sub_cancel_left, mul_div_cancel_left₀ _ hq0] using hyK),
             ?_⟩, hhi', by linarith⟩
    intro z hz hzK
    have hzm : z ∈ Icc u₀ v₀ := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hzK' : (z - s) / q ∈ K := (hloc z hzm).mp hzK
    have hzIoo : (z - s) / q ∈ Ioo x y :=
      ⟨by rw [lt_div_iff₀ hq]; linarith [hz.1], by rw [div_lt_iff₀ hq]; linarith [hz.2]⟩
    exact hdisj hzIoo hzK'
  have hpush_int : ∀ {x y : ℝ}, x < y → Icc x y ⊆ K →
      (a - s) / q - δ / q < x → y < (a - s) / q →
      s + q * x < s + q * y ∧ Icc (s + q * x) (s + q * y) ⊆ K ∧ s + q * y < a ∧ a - ε < s + q * x := by
    intro x y hxy hsub hlo hhi
    have hlo' : a - δ < s + q * x := by
      have := mul_lt_mul_of_pos_left hlo hq
      rw [mul_sub, mul_div_cancel₀ _ hq0, mul_div_cancel₀ _ hq0] at this; linarith
    have hhi' : s + q * y < a := by
      have := mul_lt_mul_of_pos_left hhi hq
      rw [mul_div_cancel₀ _ hq0] at this; linarith
    have hδ_le1 : δ ≤ ε := min_le_left _ _
    have hδ_le2 : δ ≤ a - u₀ := min_le_right _ _
    refine ⟨by linarith [mul_lt_mul_of_pos_left hxy hq], ?_, hhi', by linarith⟩
    intro z hz
    have hzm : z ∈ Icc u₀ v₀ := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [hloc z hzm]
    exact hsub ⟨by rw [le_div_iff₀ hq]; linarith [hz.1], by rw [div_le_iff₀ hq]; linarith [hz.2]⟩
  rcases hpush_gap huv h2 h1 with ⟨hg1, hg2, hg3⟩
  rcases hpush_int hlt hsub h2' h1' with ⟨hi1, hi2, hi3, hi4⟩
  exact ⟨⟨s + q * u, s + q * v, hg1, hg2, hg3⟩, ⟨s + q * u', s + q * v', hi1, hi2, hi3, hi4⟩⟩

lemma local_affine_rightAccum {K : Set ℝ} {s q u₀ v₀ b : ℝ} (hq : 0 < q)
    (hloc : ∀ x ∈ Icc u₀ v₀, x ∈ K ↔ (x - s) / q ∈ K)
    (hub : u₀ ≤ b) (hbv : b < v₀) (hR : RightAccum K ((b - s) / q)) :
    RightAccum K b := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  intro ε hε
  set δ := min ε (v₀ - b)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hbv)
  rcases hR (δ / q) (div_pos hδ hq) with
    ⟨⟨u, v, huv, h1, h2⟩, ⟨u', v', hlt, hsub, h1', h2'⟩⟩
  have hpush_gap : ∀ {x y : ℝ}, IsBoundedGap K x y →
      (b - s) / q < x → y < (b - s) / q + δ / q →
      IsBoundedGap K (s + q * x) (s + q * y) ∧ b < s + q * x ∧ s + q * y < b + ε := by
    intro x y ⟨hxy, hxK, hyK, hdisj⟩ hlo hhi
    have hlo' : b < s + q * x := by
      have := mul_lt_mul_of_pos_left hlo hq
      rw [mul_div_cancel₀ _ hq0] at this; linarith
    have hhi' : s + q * y < b + δ := by
      have := mul_lt_mul_of_pos_left hhi hq
      rw [mul_add, mul_div_cancel₀ _ hq0, mul_div_cancel₀ _ hq0] at this; linarith
    have hδ_le1 : δ ≤ ε := min_le_left _ _
    have hδ_le2 : δ ≤ v₀ - b := min_le_right _ _
    have hxm : s + q * x ∈ Icc u₀ v₀ := ⟨by linarith, by linarith [mul_lt_mul_of_pos_left hxy hq]⟩
    have hym : s + q * y ∈ Icc u₀ v₀ := ⟨by linarith [mul_lt_mul_of_pos_left hxy hq], by linarith⟩
    refine ⟨⟨by linarith [mul_lt_mul_of_pos_left hxy hq],
             (hloc _ hxm).mpr (by simpa [add_sub_cancel_left, mul_div_cancel_left₀ _ hq0] using hxK),
             (hloc _ hym).mpr (by simpa [add_sub_cancel_left, mul_div_cancel_left₀ _ hq0] using hyK),
             ?_⟩, hlo', by linarith⟩
    intro z hz hzK
    have hzm : z ∈ Icc u₀ v₀ := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hzK' : (z - s) / q ∈ K := (hloc z hzm).mp hzK
    have hzIoo : (z - s) / q ∈ Ioo x y :=
      ⟨by rw [lt_div_iff₀ hq]; linarith [hz.1], by rw [div_lt_iff₀ hq]; linarith [hz.2]⟩
    exact hdisj hzIoo hzK'
  have hpush_int : ∀ {x y : ℝ}, x < y → Icc x y ⊆ K →
      (b - s) / q < x → y < (b - s) / q + δ / q →
      s + q * x < s + q * y ∧ Icc (s + q * x) (s + q * y) ⊆ K ∧ b < s + q * x ∧ s + q * y < b + ε := by
    intro x y hxy hsub hlo hhi
    have hlo' : b < s + q * x := by
      have := mul_lt_mul_of_pos_left hlo hq
      rw [mul_div_cancel₀ _ hq0] at this; linarith
    have hhi' : s + q * y < b + δ := by
      have := mul_lt_mul_of_pos_left hhi hq
      rw [mul_add, mul_div_cancel₀ _ hq0, mul_div_cancel₀ _ hq0] at this; linarith
    have hδ_le1 : δ ≤ ε := min_le_left _ _
    have hδ_le2 : δ ≤ v₀ - b := min_le_right _ _
    refine ⟨by linarith [mul_lt_mul_of_pos_left hxy hq], ?_, hlo', by linarith⟩
    intro z hz
    have hzm : z ∈ Icc u₀ v₀ := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [hloc z hzm]
    exact hsub ⟨by rw [le_div_iff₀ hq]; linarith [hz.1], by rw [div_le_iff₀ hq]; linarith [hz.2]⟩
  rcases hpush_gap huv h1 h2 with ⟨hg1, hg2, hg3⟩
  rcases hpush_int hlt hsub h1' h2' with ⟨hi1, hi2, hi3, hi4⟩
  exact ⟨⟨s + q * u, s + q * v, hg1, hg2, hg3⟩, ⟨s + q * u', s + q * v', hi1, hi2, hi3, hi4⟩⟩

lemma gap_left_ne_of_rightAccum {K : Set ℝ} {a b : ℝ} (hab : IsBoundedGap K a b)
    (hR : RightAccum K a) : False := by
  rcases (hR (b - a) (sub_pos.mpr hab.1)).1 with ⟨u, v, huv, hau, hvb⟩
  exact hab.2.2.2 ⟨hau, lt_trans huv.1 (by linarith)⟩ huv.2.1

lemma gap_right_ne_of_leftAccum {K : Set ℝ} {a b : ℝ} (hab : IsBoundedGap K a b)
    (hL : LeftAccum K b) : False := by
  rcases (hL (b - a) (sub_pos.mpr hab.1)).1 with ⟨u, v, huv, hvb, hau⟩
  exact hab.2.2.2 ⟨by linarith [huv.1], hvb⟩ huv.2.2.1

lemma gap_disjoint_Icc {K : Set ℝ} {a b u v : ℝ} (hab : IsBoundedGap K a b)
    (huv : u ≤ v) (hsub : Icc u v ⊆ K) : b ≤ u ∨ v ≤ a := by
  by_contra h
  push Not at h
  by_cases huv_eq : u = v
  · subst huv_eq
    exact hab.2.2.2 ⟨h.2, h.1⟩ (hsub ⟨le_rfl, le_rfl⟩)
  · have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
    let m := (max a u + min b v) / 2
    have hlt : max a u < min b v := lt_min (max_lt hab.1 h.1) (max_lt h.2 huv_lt)
    have hm1 : max a u < m := by dsimp [m]; linarith
    have hm2 : m < min b v := by dsimp [m]; linarith
    exact hab.2.2.2 ⟨lt_of_le_of_lt (le_max_left _ _) hm1, lt_of_lt_of_le hm2 (min_le_left _ _)⟩
      (hsub ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) hm1),
             le_of_lt (lt_of_lt_of_le hm2 (min_le_right _ _))⟩)

lemma sInf_eq_zero_of_subset_Icc {K : Set ℝ} {r0 : ℝ} (h0 : (0 : ℝ) ∈ K) (hsub : K ⊆ Icc 0 r0) :
    sInf K = 0 := by
  refine le_antisymm (csInf_le ⟨0, fun x hx => (hsub hx).1⟩ h0) ?_
  exact le_csInf ⟨0, h0⟩ (fun x hx => (hsub hx).1)

lemma sSup_eq_r0_of_subset_Icc {K : Set ℝ} {r0 : ℝ} (hr : r0 ∈ K) (hsub : K ⊆ Icc 0 r0) :
    sSup K = r0 := by
  refine le_antisymm (csSup_le ⟨r0, hr⟩ (fun x hx => (hsub hx).2)) ?_
  exact le_csSup ⟨r0, fun x hx => (hsub hx).2⟩ hr

/-! ## Section 3: Central Cantor Partition & Adjoint Cantorval Representation -/

/-- Level-`n` union of `2^n` closed intervals in the central Cantor construction of `E(x)`. -/
def centralCantorLevel (x : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  ⋃ (ε : Fin n → Bool),
    Icc (∑ i : Fin n, if ε i then x i.1 else 0)
        ((∑ i : Fin n, if ε i then x i.1 else 0) + tailSum x n)

lemma tailSum_succ {x : ℕ → ℝ} (hx : Summable x) (n : ℕ) :
    tailSum x n = x n + tailSum x (n + 1) := by
  unfold tailSum
  have h1 : Summable (fun i => x (n + i)) := hx.comp_injective (add_right_injective n)
  rw [h1.tsum_eq_zero_add, add_zero]
  congr 1
  refine tsum_congr fun i => ?_
  congr 1
  omega

lemma tailSum_nonneg {x : ℕ → ℝ} (hpos : ∀ n, 0 < x n) (n : ℕ) :
    0 ≤ tailSum x n :=
  tsum_nonneg fun _ => (hpos _).le

lemma tailSum_tendsto_zero {x : ℕ → ℝ} (hx : Summable x) :
    Tendsto (tailSum x) atTop (nhds 0) := by
  have h1 := hx.hasSum.tendsto_sum_nat
  have h2 : ∀ n, tailSum x n = (∑' i, x i) - ∑ i ∈ Finset.range n, x i := by
    intro n
    have hshift : HasSum (fun i => x (n + i)) ((∑' i, x i) - ∑ i ∈ Finset.range n, x i) := by
      have := (hasSum_nat_add_iff' n).mpr hx.hasSum
      exact this.congr_fun (fun i => by congr 1; omega)
    exact hshift.tsum_eq
  have h2' : tailSum x = fun n => (∑' i, x i) - ∑ i ∈ Finset.range n, x i := funext h2
  rw [h2']
  simpa using (tendsto_const_nhds (x := ∑' i, x i)).sub h1

lemma fastConvergent_subintervals_disjoint {x : ℕ → ℝ} (hx : IsFastConvergent x) {n : ℕ}
    {ε₁ ε₂ : Fin n → Bool} (hne : ε₁ ≠ ε₂) :
    Disjoint
      (Icc (∑ i : Fin n, if ε₁ i then x i.1 else 0)
           ((∑ i : Fin n, if ε₁ i then x i.1 else 0) + tailSum x n))
      (Icc (∑ i : Fin n, if ε₂ i then x i.1 else 0)
           ((∑ i : Fin n, if ε₂ i then x i.1 else 0) + tailSum x n)) := by
  rcases hx with ⟨hpos, _, hsum, hfast⟩
  have hex : ∃ j : ℕ, ∃ hj : j < n, ε₁ ⟨j, hj⟩ ≠ ε₂ ⟨j, hj⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    ext ⟨j, hj⟩
    exact hall j hj
  let j := Nat.find hex
  have hj_spec := Nat.find_spec hex
  rcases hj_spec with ⟨hj_lt, hj_ne⟩
  have hmin : ∀ i : ℕ, i < j → ∀ hi : i < n, ε₁ ⟨i, hi⟩ = ε₂ ⟨i, hi⟩ := by
    intro i hij hi
    by_contra h
    exact Nat.find_min hex hij ⟨hi, h⟩
  have hstep : ∀ (α β : Fin n → Bool),
      (∀ i : ℕ, i < j → ∀ hi : i < n, α ⟨i, hi⟩ = β ⟨i, hi⟩) →
      α ⟨j, hj_lt⟩ = false → β ⟨j, hj_lt⟩ = true →
      (∑ i : Fin n, if α i then x i.1 else 0) + tailSum x n <
        ∑ i : Fin n, if β i then x i.1 else 0 := by
    intro α β hagree hα hβ
    have hsplit : ∀ (γ : Fin n → Bool),
        (∑ i : Fin n, if γ i then x i.1 else 0) =
          (∑ i ∈ Finset.range j, if h : i < n then (if γ ⟨i, h⟩ then x i else 0) else 0) +
          (if γ ⟨j, hj_lt⟩ then x j else 0) +
          (∑ i ∈ Finset.Ico (j + 1) n, if h : i < n then (if γ ⟨i, h⟩ then x i else 0) else 0) := by
      intro γ
      have h1 : (∑ i : Fin n, if γ i then x i.1 else 0) =
          ∑ i ∈ Finset.range n, if h : i < n then (if γ ⟨i, h⟩ then x i else 0) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [i.2]
      rw [h1]
      have hdecomp : Finset.range n = Finset.range (j + 1) ∪ Finset.Ico (j + 1) n := by
        ext i; simp; omega
      have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) n) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
      rw [hdecomp, Finset.sum_union hdisj, Finset.sum_range_succ, dif_pos hj_lt]
    rw [hsplit α, hsplit β, hα, hβ]
    have hpref : (∑ i ∈ Finset.range j, if h : i < n then (if α ⟨i, h⟩ then x i else 0) else 0) =
        ∑ i ∈ Finset.range j, if h : i < n then (if β ⟨i, h⟩ then x i else 0) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases h : i < n
      · simp [h, hagree i hi h]
      · simp [h]
    have htail_le :
        (∑ i ∈ Finset.Ico (j + 1) n, if h : i < n then (if α ⟨i, h⟩ then x i else 0) else 0) +
          tailSum x n ≤ tailSum x (j + 1) := by
      have hsum_Ico : (∑ i ∈ Finset.Ico (j + 1) n, x i) + tailSum x n = tailSum x (j + 1) := by
        have hk : ∀ m : ℕ, (∑ i ∈ Finset.Ico (j + 1) (j + 1 + m), x i) + tailSum x (j + 1 + m) =
            tailSum x (j + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            have hI : Finset.Ico (j + 1) (j + 1 + (m + 1)) =
                insert (j + 1 + m) (Finset.Ico (j + 1) (j + 1 + m)) := by
              ext i; simp; omega
            have hni : j + 1 + m ∉ Finset.Ico (j + 1) (j + 1 + m) := by simp
            rw [hI, Finset.sum_insert hni]
            have hs := tailSum_succ hsum (j + 1 + m)
            have hidx : j + 1 + m + 1 = j + 1 + (m + 1) := by omega
            rw [hidx] at hs
            linarith
        have hle : j + 1 ≤ n := hj_lt
        have := hk (n - (j + 1))
        rwa [Nat.add_sub_cancel' hle] at this
      have hle_Ico :
          (∑ i ∈ Finset.Ico (j + 1) n, if h : i < n then (if α ⟨i, h⟩ then x i else 0) else 0) ≤
            ∑ i ∈ Finset.Ico (j + 1) n, x i := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact le_rfl
        · exact (hpos i).le
        · exact (hpos i).le
      linarith
    have hβ_tail_nn :
        0 ≤ ∑ i ∈ Finset.Ico (j + 1) n, if h : i < n then (if β ⟨i, h⟩ then x i else 0) else 0 := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact (hpos i).le
      · exact le_rfl
      · exact le_rfl
    have hxj := hfast j
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [hpref]
    linarith
  cases h1 : ε₁ ⟨j, hj_lt⟩ <;> cases h2 : ε₂ ⟨j, hj_lt⟩
  · exact absurd (h1.trans h2.symm) hj_ne
  · rw [Set.disjoint_left]
    intro y hy1 hy2
    have hlt := hstep ε₁ ε₂ hmin h1 h2
    linarith [hy1.2, hy2.1]
  · rw [Set.disjoint_left]
    intro y hy1 hy2
    have hlt := hstep ε₂ ε₁ (fun i hij hi => (hmin i hij hi).symm) h2 h1
    linarith [hy1.1, hy2.2]
  · exact absurd (h1.trans h2.symm) hj_ne

lemma centralCantorLevel_zero (x : ℕ → ℝ) :
    centralCantorLevel x 0 = Icc 0 (tailSum x 0) := by
  ext y
  simp [centralCantorLevel]

lemma centralCantorLevel_succ_eq_sdiff {x : ℕ → ℝ} (hx : IsFastConvergent x) (n : ℕ) :
    centralCantorLevel x (n + 1) = centralCantorLevel x n \ centralCantorGap x n := by
  rcases hx with ⟨hpos, hanti, hsum, hfast⟩
  have hx' : IsFastConvergent x := ⟨hpos, hanti, hsum, hfast⟩
  ext y
  constructor
  · intro hy
    rcases mem_iUnion.mp hy with ⟨ε, hyε⟩
    let ε₀ : Fin n → Bool := fun i => ε i.castSucc
    have hsum_eq : (∑ i : Fin (n + 1), if ε i then x i.1 else 0) =
        (∑ i : Fin n, if ε₀ i then x i.1 else 0) + (if ε (Fin.last n) then x n else 0) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum_eq] at hyε
    set s₀ := ∑ i : Fin n, if ε₀ i then x i.1 else 0
    have hts := tailSum_succ hsum n
    have hy_in : y ∈ Icc s₀ (s₀ + tailSum x n) := by
      cases hlast : ε (Fin.last n) <;> rw [hlast] at hyε
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hyε
        exact ⟨hyε.1, le_trans hyε.2 (by linarith [hpos n])⟩
      · simp only [↓reduceIte] at hyε
        exact ⟨le_trans (by linarith [hpos n]) hyε.1, by linarith [hyε.2]⟩
    refine ⟨mem_iUnion.mpr ⟨ε₀, hy_in⟩, ?_⟩
    intro hgap
    rcases mem_iUnion.mp hgap with ⟨ε', hy'⟩
    by_cases heq : ε' = ε₀
    · subst heq
      cases hlast : ε (Fin.last n) <;> rw [hlast] at hyε
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hyε
        linarith [hyε.2, hy'.1]
      · simp only [↓reduceIte] at hyε
        linarith [hyε.1, hy'.2]
    · have hdisj := fastConvergent_subintervals_disjoint hx' heq
      have hy'_in : y ∈ Icc (∑ i : Fin n, if ε' i then x i.1 else 0)
          ((∑ i : Fin n, if ε' i then x i.1 else 0) + tailSum x n) :=
        ⟨le_of_lt (lt_of_le_of_lt (by linarith [tailSum_nonneg hpos (n + 1)]) hy'.1),
         le_of_lt (lt_of_lt_of_le hy'.2 (by linarith [tailSum_nonneg hpos (n + 1)]))⟩
      exact Set.disjoint_left.mp hdisj hy'_in hy_in
  · rintro ⟨hyL, hyG⟩
    rcases mem_iUnion.mp hyL with ⟨ε₀, hy₀⟩
    set s₀ := ∑ i : Fin n, if ε₀ i then x i.1 else 0
    have hnot : y ∉ Ioo (s₀ + tailSum x (n + 1)) (s₀ + x n) :=
      fun h => hyG (mem_iUnion.mpr ⟨ε₀, h⟩)
    have hts := tailSum_succ hsum n
    by_cases hle : y ≤ s₀ + tailSum x (n + 1)
    · refine mem_iUnion.mpr ⟨Fin.snoc ε₀ false, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
        Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨hy₀.1, hle⟩
    · have hge : s₀ + x n ≤ y := by
        by_contra hlt
        exact hnot ⟨not_le.mp hle, not_le.mp hlt⟩
      refine mem_iUnion.mpr ⟨Fin.snoc ε₀ true, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, ↓reduceIte]
      exact ⟨hge, by linarith [hy₀.2]⟩

lemma centralCantorGap_subset_level {x : ℕ → ℝ} (hx : IsFastConvergent x) (n : ℕ) :
    centralCantorGap x n ⊆ centralCantorLevel x n := by
  rcases hx with ⟨hpos, _, hsum, _⟩
  intro y hy
  rcases mem_iUnion.mp hy with ⟨ε, hyε⟩
  refine mem_iUnion.mpr ⟨ε, ?_, ?_⟩
  · linarith [hyε.1, tailSum_nonneg hpos (n + 1)]
  · have hts := tailSum_succ hsum n
    linarith [hyε.2, tailSum_nonneg hpos (n + 1)]

lemma centralCantorLevel_anti {x : ℕ → ℝ} (hx : IsFastConvergent x) :
    Antitone (centralCantorLevel x) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [centralCantorLevel_succ_eq_sdiff hx n]
  exact sdiff_subset

lemma centralCantorGap_disjoint {x : ℕ → ℝ} (hx : IsFastConvergent x) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (centralCantorGap x m) (centralCantorGap x n) := by
  have hlt : ∀ {a b : ℕ}, a < b → Disjoint (centralCantorGap x a) (centralCantorGap x b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro y hya hyb
    have hybL : y ∈ centralCantorLevel x (a + 1) :=
      centralCantorLevel_anti hx hab (centralCantorGap_subset_level hx b hyb)
    rw [centralCantorLevel_succ_eq_sdiff hx a] at hybL
    exact hybL.2 hya
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Greedy bit decomposition for `y ∈ ⋂ n, centralCantorLevel x n`. -/
noncomputable def greedyState (x : ℕ → ℝ) (y : ℝ) : ℕ → ℝ × Bool
  | 0 => (0, false)
  | n + 1 =>
    let s := (greedyState x y n).1
    let b := decide (s + x n ≤ y)
    (s + if b then x n else 0, b)

lemma achievementSet_eq_iInter_level {x : ℕ → ℝ} (hx : IsFastConvergent x) :
    achievementSet x = ⋂ n : ℕ, centralCantorLevel x n := by
  rcases hx with ⟨hpos, hanti, hsum, hfast⟩
  have hx' : IsFastConvergent x := ⟨hpos, hanti, hsum, hfast⟩
  ext y
  constructor
  · rintro ⟨ε, hε⟩
    refine mem_iInter.mpr fun n => mem_iUnion.mpr ⟨fun i => ε i.1, ?_⟩
    set s := ∑ i : Fin n, if ε i.1 then x i.1 else 0
    have hinit : (∑ i ∈ Finset.range n, if ε i then x i else 0) = s := by
      rw [← Fin.sum_univ_eq_sum_range]
    have htail : HasSum (fun i => if ε (n + i) then x (n + i) else 0) (y - s) := by
      have := (hasSum_nat_add_iff' n).mpr hε
      rw [hinit] at this
      exact this.congr_fun fun i => by simp only [Nat.add_comm i n]
    have hts : Summable (fun i => x (n + i)) := hsum.comp_injective (add_right_injective n)
    have h1 : 0 ≤ y - s := htail.nonneg fun i => by split_ifs <;> [exact (hpos _).le; exact le_rfl]
    have h2 : y - s ≤ tailSum x n :=
      hasSum_le (fun i => by split_ifs <;> [exact le_rfl; exact (hpos _).le]) htail hts.hasSum
    exact ⟨by linarith, by linarith⟩
  · intro hy
    have hinv : ∀ n : ℕ,
        (greedyState x y n).1 = (∑ i ∈ Finset.range n, if (greedyState x y (i + 1)).2 then x i else 0) ∧
        y ∈ Icc (greedyState x y n).1 ((greedyState x y n).1 + tailSum x n) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by simp [greedyState], ?_⟩
        have h0 := mem_iInter.mp hy 0
        rw [centralCantorLevel_zero] at h0
        simpa [greedyState] using h0
      | succ n ih =>
        rcases ih with ⟨hsum_n, hy_n⟩
        have hsum_succ : (greedyState x y (n + 1)).1 =
            ∑ i ∈ Finset.range (n + 1), if (greedyState x y (i + 1)).2 then x i else 0 := by
          rw [Finset.sum_range_succ, ← hsum_n]
          rfl
        refine ⟨hsum_succ, ?_⟩
        set s := (greedyState x y n).1
        have hs_eq : s = ∑ i : Fin n, if (greedyState x y (i.1 + 1)).2 then x i.1 else 0 := by
          rw [hsum_n, ← Fin.sum_univ_eq_sum_range]
        have hnot_gap : y ∉ Ioo (s + tailSum x (n + 1)) (s + x n) := by
          intro hgap
          have hmem : y ∈ centralCantorLevel x (n + 1) := mem_iInter.mp hy (n + 1)
          rw [centralCantorLevel_succ_eq_sdiff hx' n] at hmem
          apply hmem.2
          refine mem_iUnion.mpr ⟨fun i => (greedyState x y (i.1 + 1)).2, ?_⟩
          rwa [← hs_eq]
        have hts := tailSum_succ hsum n
        by_cases hge : s + x n ≤ y
        · have hval : (greedyState x y (n + 1)).1 = s + x n := by
            dsimp [greedyState]
            rw [show (greedyState x y n).1 = s from rfl, decide_eq_true hge]
            simp
          rw [hval]
          exact ⟨hge, by linarith [hy_n.2]⟩
        · have hle : y ≤ s + tailSum x (n + 1) := by
            by_contra hgt
            exact hnot_gap ⟨not_le.mp hgt, not_le.mp hge⟩
          have hval : (greedyState x y (n + 1)).1 = s := by
            dsimp [greedyState]
            rw [show (greedyState x y n).1 = s from rfl, decide_eq_false hge]
            simp
          rw [hval]
          exact ⟨hy_n.1, hle⟩
    let ε : ℕ → Bool := fun n => (greedyState x y (n + 1)).2
    refine ⟨ε, ?_⟩
    have hsum_ε : Summable (fun n => if ε n then x n else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact (hpos n).le; exact le_rfl])
        (fun n => by split_ifs <;> [exact le_rfl; exact (hpos n).le]) hsum
    have htend : Tendsto (fun n => ∑ i ∈ Finset.range n, if ε i then x i else 0) atTop (nhds y) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := y)).sub (tailSum_tendsto_zero hsum))
        tendsto_const_nhds
        (fun n => ?_) (fun n => ?_)
      · rcases hinv n with ⟨heq, _, hhi⟩
        rw [← heq]; linarith
      · rcases hinv n with ⟨heq, hlo, _⟩
        rw [← heq]; exact hlo
    have htsum_eq : (∑' n, if ε n then x n else 0) = y :=
      tendsto_nhds_unique hsum_ε.hasSum.tendsto_sum_nat htend
    rw [← htsum_eq]
    exact hsum_ε.hasSum

lemma centralCantorLevel_eq_sdiff_range {x : ℕ → ℝ} (hx : IsFastConvergent x) (n : ℕ) :
    centralCantorLevel x n = Icc 0 (tailSum x 0) \ ⋃ i ∈ Finset.range n, centralCantorGap x i := by
  induction n with
  | zero =>
    simp [centralCantorLevel_zero]
  | succ n ih =>
    rw [centralCantorLevel_succ_eq_sdiff hx n, ih]
    ext y
    simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_range, not_exists]
    constructor
    · rintro ⟨⟨hy0, hno⟩, hnotn⟩
      refine ⟨hy0, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hno i hlt
      · exact hnotn
    · rintro ⟨hy0, hall⟩
      exact ⟨⟨hy0, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩, hall n (Nat.lt_succ_self n)⟩

theorem centralCantor_partition {x : ℕ → ℝ} (hx : IsFastConvergent x) :
    Icc 0 (tailSum x 0) = achievementSet x ∪ ⋃ n : ℕ, centralCantorGap x n := by
  rw [achievementSet_eq_iInter_level hx]
  ext y
  simp only [mem_union, mem_iInter, mem_iUnion]
  constructor
  · intro hy
    by_cases hgap : ∃ n : ℕ, y ∈ centralCantorGap x n
    · exact Or.inr hgap
    · left
      intro n
      rw [centralCantorLevel_eq_sdiff_range hx n]
      refine ⟨hy, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro i _ hmem
      exact hgap ⟨i, hmem⟩
  · rintro (hC | ⟨n, hn⟩)
    · have h0 := hC 0
      rwa [centralCantorLevel_zero] at h0
    · have h0 := centralCantorLevel_anti hx (Nat.zero_le n) (centralCantorGap_subset_level hx n hn)
      rwa [centralCantorLevel_zero] at h0

theorem adjointCantorval_eq_sdiff {x : ℕ → ℝ} (hx : IsFastConvergent x) :
    adjointCantorval x = Icc 0 (tailSum x 0) \ ⋃ k : ℕ, centralCantorGap x (2 * k + 1) := by
  unfold adjointCantorval
  ext y
  constructor
  · rintro (hyC | hyOdd)
    · have hyI : y ∈ Icc 0 (tailSum x 0) := by
        rw [centralCantor_partition hx]; exact Or.inl hyC
      refine ⟨hyI, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro k hk
      rw [achievementSet_eq_iInter_level hx] at hyC
      have hmem := mem_iInter.mp hyC (2 * k + 2)
      rw [centralCantorLevel_succ_eq_sdiff hx (2 * k + 1)] at hmem
      exact hmem.2 hk
    · rcases mem_iUnion.mp hyOdd with ⟨k, hk⟩
      have hyI : y ∈ Icc 0 (tailSum x 0) := by
        rw [centralCantor_partition hx]; exact Or.inr (mem_iUnion.mpr ⟨2 * k, hk⟩)
      refine ⟨hyI, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro m hm
      exact Set.disjoint_left.mp (centralCantorGap_disjoint hx (by omega : 2 * k ≠ 2 * m + 1)) hk hm
  · rintro ⟨hyI, hnotEven⟩
    rw [centralCantor_partition hx] at hyI
    rcases hyI with hyC | hyG
    · exact Or.inl hyC
    · rcases mem_iUnion.mp hyG with ⟨n, hn⟩
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨k, by simpa [two_mul] using hn⟩)
      · exact absurd (mem_iUnion.mpr ⟨k, hn⟩) hnotEven

lemma tailSum_mul_left {x : ℕ → ℝ} (c : ℝ) (n : ℕ) :
    tailSum (fun i => c * x i) n = c * tailSum x n := by
  unfold tailSum
  rw [tsum_mul_left]

lemma isFastConvergent_mul_left {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hx : IsFastConvergent x) :
    IsFastConvergent (fun n => c * x n) := by
  rcases hx with ⟨hpos, hanti, hsum, hfast⟩
  refine ⟨fun n => mul_pos hc (hpos n), fun a b hab => mul_lt_mul_of_pos_left (hanti hab) hc,
    hsum.mul_left c, fun n => ?_⟩
  rw [tailSum_mul_left]
  exact mul_lt_mul_of_pos_left (hfast n) hc

lemma centralCantorGap_mul_left {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (n : ℕ) :
    centralCantorGap (fun i => c * x i) n = (c * ·) '' centralCantorGap x n := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  ext y
  simp only [centralCantorGap, mem_iUnion, mem_image, mem_Ioo, tailSum_mul_left]
  constructor
  · rintro ⟨ε, h1, h2⟩
    have hsum_c : (∑ i : Fin n, if ε i then c * x i.1 else 0) =
        c * ∑ i : Fin n, if ε i then x i.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsum_c] at h1 h2
    refine ⟨y / c, ⟨ε, ?_, ?_⟩, mul_div_cancel₀ y hc0⟩
    · rw [lt_div_iff₀ hc]; linarith
    · rw [div_lt_iff₀ hc]; linarith
  · rintro ⟨z, ⟨ε, h1, h2⟩, rfl⟩
    have hsum_c : (∑ i : Fin n, if ε i then c * x i.1 else 0) =
        c * ∑ i : Fin n, if ε i then x i.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    refine ⟨ε, ?_, ?_⟩
    · rw [hsum_c, ← mul_add]; exact mul_lt_mul_of_pos_left h1 hc
    · rw [hsum_c, ← mul_add]; exact mul_lt_mul_of_pos_left h2 hc

lemma adjointCantorval_mul_left {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c) :
    adjointCantorval (fun n => c * x n) = (c * ·) '' adjointCantorval x := by
  unfold adjointCantorval
  rw [achievementSet_mul_left (ne_of_gt hc), image_union, image_iUnion]
  congr 1
  refine iUnion_congr fun k => centralCantorGap_mul_left hc (2 * k)

lemma dissectionRatio_mul_left {x : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    dissectionRatio (fun i => c * x i) n = dissectionRatio x n := by
  unfold dissectionRatio
  rw [tailSum_mul_left, tailSum_mul_left, ← mul_sub, mul_div_mul_left _ _ hc]

/-! ## Section 4: Problem 36 — Achievable Adjoint Cantorval (Refutation of Kula's Conjecture) -/

/-- The 2-periodic fast convergent sequence `(126, 12; 1/14)` in `j ≥ 0` scaling. -/
noncomputable def x36_0 : ℕ → ℝ := multigeometricSeq0 [126, 12] (1 / 14)

/-- The 2-periodic fast convergent sequence `(126, 12; 1/14)` in `GPW5.tex` `j ≥ 1` scaling. -/
noncomputable def x36 : ℕ → ℝ := multigeometricSeq [126, 12] (1 / 14)

/-- Unit-interval normalization of `x36_0` with total sum `1` and dissection ratios `16/23, 3/49`. -/
noncomputable def x36_unit : ℕ → ℝ := fun n => (13 / 1932 : ℝ) * x36_0 n

/-- The 5-term multigeometric sequence `(42, 35, 28, 21, 12; 1/14)` in `j ≥ 0` scaling. -/
noncomputable def y36_0 : ℕ → ℝ := multigeometricSeq0 [42, 35, 28, 21, 12] (1 / 14)

/-- The 5-term multigeometric sequence `(42, 35, 28, 21, 12; 1/14)` in `GPW5.tex` `j ≥ 1` scaling. -/
noncomputable def y36 : ℕ → ℝ := multigeometricSeq [42, 35, 28, 21, 12] (1 / 14)

lemma x36_0_even (j : ℕ) : x36_0 (2 * j) = 126 * (1 / 14 : ℝ) ^ j := by
  unfold x36_0 multigeometricSeq0
  have h1 : 2 * j % 2 = 0 := Nat.mul_mod_right 2 j
  have h2 : 2 * j / 2 = j := Nat.mul_div_right j (by norm_num)
  simp [h1, h2]

lemma x36_0_odd (j : ℕ) : x36_0 (2 * j + 1) = 12 * (1 / 14 : ℝ) ^ j := by
  unfold x36_0 multigeometricSeq0
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [h1, h2]

lemma x36_0_shift (n : ℕ) : x36_0 (n + 2) = (1 / 14 : ℝ) * x36_0 n :=
  multigeometricSeq0_shift (List.cons_ne_nil _ _) (1 / 14) n

lemma x36_0_summable : Summable x36_0 :=
  multigeometricSeq0_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num)

lemma tailSum_x36_0_zero : tailSum x36_0 0 = 1932 / 13 := by
  have h := multigeometricSeq0_tsum (k := ([126, 12] : List ℝ)) (q := 1 / 14)
    (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
  unfold tailSum x36_0
  simp only [zero_add]
  rw [h]
  norm_num

lemma tailSum_x36_0_shift (n : ℕ) : tailSum x36_0 (n + 2) = (1 / 14 : ℝ) * tailSum x36_0 n := by
  unfold tailSum
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have : n + 2 + i = (n + i) + 2 := by omega
  rw [this, x36_0_shift]

lemma tailSum_x36_0_even (j : ℕ) : tailSum x36_0 (2 * j) = (1932 / 13 : ℝ) * (1 / 14 : ℝ) ^ j := by
  induction j with
  | zero => simpa using tailSum_x36_0_zero
  | succ j ih =>
    have hidx : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [hidx, tailSum_x36_0_shift, ih, pow_succ']
    ring

lemma tailSum_x36_0_one : tailSum x36_0 1 = 294 / 13 := by
  have h0 := tailSum_succ x36_0_summable 0
  rw [tailSum_x36_0_zero, show x36_0 0 = 126 by simpa using x36_0_even 0] at h0
  linarith

lemma tailSum_x36_0_odd (j : ℕ) : tailSum x36_0 (2 * j + 1) = (294 / 13 : ℝ) * (1 / 14 : ℝ) ^ j := by
  induction j with
  | zero => simpa using tailSum_x36_0_one
  | succ j ih =>
    have hidx : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    rw [hidx, tailSum_x36_0_shift, ih, pow_succ']
    ring

lemma tailSum_x36_0_two : tailSum x36_0 2 = 138 / 13 := by
  have := tailSum_x36_0_even 1
  norm_num at this
  exact this

theorem problem36_fastConvergent : IsFastConvergent x36_0 := by
  refine ⟨fun n => ?_, ?_, x36_0_summable, fun n => ?_⟩
  · rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul, x36_0_even]; positivity
    · rw [x36_0_odd]; positivity
  · refine strictAnti_nat_of_succ_lt fun n => ?_
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul, x36_0_even, x36_0_odd]
      have hp : (0 : ℝ) < (1 / 14 : ℝ) ^ j := by positivity
      nlinarith
    · have hidx : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      rw [hidx, x36_0_even, x36_0_odd, pow_succ']
      have hp : (0 : ℝ) < (1 / 14 : ℝ) ^ j := by positivity
      nlinarith
  · rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← two_mul, x36_0_even, tailSum_x36_0_odd]
      have hp : (0 : ℝ) < (1 / 14 : ℝ) ^ j := by positivity
      nlinarith
    · have hidx : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      rw [hidx, x36_0_odd, tailSum_x36_0_even, pow_succ']
      have hp : (0 : ℝ) < (1 / 14 : ℝ) ^ j := by positivity
      nlinarith

theorem problem36_gpw_fastConvergent : IsFastConvergent x36 := by
  have heq : x36 = fun n => (1 / 14 : ℝ) * x36_0 n :=
    funext (multigeometricSeq_eq_mul (1 / 14))
  rw [heq]
  exact isFastConvergent_mul_left (by norm_num) problem36_fastConvergent

theorem problem36_unit_fastConvergent :
    IsFastConvergent x36_unit ∧ tailSum x36_unit 0 = 1 := by
  refine ⟨isFastConvergent_mul_left (by norm_num) problem36_fastConvergent, ?_⟩
  unfold x36_unit
  rw [tailSum_mul_left, tailSum_x36_0_zero]
  norm_num

theorem problem36_dissectionRatios (j : ℕ) :
    dissectionRatio x36_unit (2 * j) = 16 / 23 ∧
    dissectionRatio x36_unit (2 * j + 1) = 3 / 49 := by
  unfold x36_unit
  rw [dissectionRatio_mul_left (by norm_num), dissectionRatio_mul_left (by norm_num)]
  have hp : (1 / 14 : ℝ) ^ j ≠ 0 := by positivity
  constructor
  · unfold dissectionRatio
    rw [x36_0_even, tailSum_x36_0_odd, tailSum_x36_0_even]
    field_simp [hp]
    norm_num
  · unfold dissectionRatio
    have hidx : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [hidx, x36_0_odd, tailSum_x36_0_even, tailSum_x36_0_odd, pow_succ']
    field_simp [hp]
    norm_num

private lemma listSubsumsNat_F36_cases :
    ∀ n ∈ listSubsumsNat [42, 35, 28, 21],
      n = 0 ∨ n = 21 ∨ (28 ≤ n ∧ n ≤ 98) ∨ n = 105 ∨ n = 126 := by
  decide

private lemma listSubsumsNat_F36_mult7 :
    ∀ k : Fin 13, 7 * (k.1 + 3) ∈ listSubsumsNat [42, 35, 28, 21] := by
  decide

private lemma listSubsumsNat_Sigma36_mem :
    0 ∈ listSubsumsNat [42, 35, 28, 21, 12] ∧
    12 ∈ listSubsumsNat [42, 35, 28, 21, 12] ∧
    110 ∈ listSubsumsNat [42, 35, 28, 21, 12] ∧
    117 ∈ listSubsumsNat [42, 35, 28, 21, 12] ∧
    126 ∈ listSubsumsNat [42, 35, 28, 21, 12] ∧
    138 ∈ listSubsumsNat [42, 35, 28, 21, 12] := by
  decide

private lemma listSubsums_Sigma36_eq :
    listSubsums [42, 35, 28, 21, 12] =
      (listSubsumsNat [42, 35, 28, 21, 12]).toFinset.image (Nat.cast : ℕ → ℝ) := by
  have heq : ([42, 35, 28, 21, 12] : List ℝ) = ([42, 35, 28, 21, 12] : List ℕ).map Nat.cast := by
    simp
  rw [heq, listSubsums_map_natCast]

private lemma listSubsums_Sigma36_split :
    listSubsums [42, 35, 28, 21, 12] =
      (listSubsumsNat [42, 35, 28, 21]).toFinset.image (Nat.cast : ℕ → ℝ) ∪
      ((listSubsumsNat [42, 35, 28, 21]).toFinset.image (Nat.cast : ℕ → ℝ)).image (12 + ·) := by
  have heq : ([42, 35, 28, 21, 12] : List ℝ) = ([42, 35, 28, 21] : List ℕ).map Nat.cast ++ [12] := by
    simp
  rw [heq, listSubsums_append_singleton, listSubsums_map_natCast]

/-- Finite-depth approximation `K36_adj n = [0, 1932/13] \ ⋃_{k < n} G_{2k+2}`. -/
private def K36_adj (n : ℕ) : Set ℝ :=
  Icc 0 (1932 / 13) \ ⋃ k ∈ Finset.range n, centralCantorGap x36_0 (2 * k + 1)

private lemma centralCantorGap_x36_0_odd_step (k : ℕ) :
    centralCantorGap x36_0 (2 * k + 1) =
      (centralCantorGap x36_0 (2 * k + 1) ∩ Icc 0 (294 / 13)) ∪
      (126 + ·) '' (centralCantorGap x36_0 (2 * k + 1) ∩ Icc 0 (294 / 13)) := by
  have hsub_zero : ∀ ε : Fin (2 * k + 1) → Bool, ε 0 = false →
      Ioo ((∑ i : Fin (2 * k + 1), if ε i then x36_0 i.1 else 0) + tailSum x36_0 (2 * k + 2))
          ((∑ i : Fin (2 * k + 1), if ε i then x36_0 i.1 else 0) + x36_0 (2 * k + 1)) ⊆
        Icc 0 (294 / 13) := by
    intro ε h0 y hy
    have hsum_nn : 0 ≤ ∑ i : Fin (2 * k + 1), if ε i then x36_0 i.1 else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> [exact (problem36_fastConvergent.1 _).le; exact le_rfl]
    have hts_nn : 0 ≤ tailSum x36_0 (2 * k + 2) :=
      tailSum_nonneg problem36_fastConvergent.1 _
    have hsum_ub : (∑ i : Fin (2 * k + 1), if ε i then x36_0 i.1 else 0) + x36_0 (2 * k + 1) ≤
        294 / 13 := by
      rw [Fin.sum_univ_succ, h0]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hle : (∑ i : Fin (2 * k), if ε i.succ then x36_0 i.succ.1 else 0) + x36_0 (2 * k + 1) ≤
          ∑ i ∈ Finset.range (2 * k + 1), x36_0 (1 + i) := by
        rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
        have h1 : (∑ i : Fin (2 * k), if ε i.succ then x36_0 i.succ.1 else 0) ≤
            ∑ i : Fin (2 * k), x36_0 (1 + i.1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hidx : i.succ.1 = 1 + i.1 := by simp [Nat.add_comm]
          rw [hidx]
          split_ifs <;> [exact le_rfl; exact (problem36_fastConvergent.1 _).le]
        have hidx2 : 1 + 2 * k = 2 * k + 1 := by omega
        rw [hidx2]; linarith
      have hle2 : (∑ i ∈ Finset.range (2 * k + 1), x36_0 (1 + i)) ≤ tailSum x36_0 1 :=
        (x36_0_summable.comp_injective (add_right_injective 1)).sum_le_tsum
          (Finset.range (2 * k + 1)) (fun i _ => (problem36_fastConvergent.1 _).le)
      rw [tailSum_x36_0_one] at hle2
      linarith
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hflip : ∀ (ε : Fin (2 * k + 1) → Bool),
      (∑ i : Fin (2 * k + 1), if ε i then x36_0 i.1 else 0) =
      (if ε 0 then 126 else 0) +
        ∑ i : Fin (2 * k + 1), if (Function.update ε 0 false) i then x36_0 i.1 else 0 := by
    intro ε
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hx0 : x36_0 0 = 126 := by simpa using x36_0_even 0
    simp only [Fin.val_zero, hx0, Function.update_self, Bool.false_eq_true, ↓reduceIte, zero_add]
    congr 1
  ext y
  constructor
  · intro hy
    rcases mem_iUnion.mp hy with ⟨ε, hyε⟩
    cases h0 : ε 0
    · exact Or.inl ⟨hy, hsub_zero ε h0 hyε⟩
    · right
      let ε' := Function.update ε 0 false
      have h0' : ε' 0 = false := by simp [ε']
      have hsum_eq := hflip ε
      rw [h0] at hsum_eq
      simp only [↓reduceIte] at hsum_eq
      refine ⟨y - 126, ⟨mem_iUnion.mpr ⟨ε', ?_⟩, hsub_zero ε' h0' ?_⟩, by ring⟩
      · exact ⟨by linarith [hyε.1], by linarith [hyε.2]⟩
      · exact ⟨by linarith [hyε.1], by linarith [hyε.2]⟩
  · rintro (⟨hy, _⟩ | ⟨z, ⟨hz, hzIcc⟩, rfl⟩)
    · exact hy
    · rcases mem_iUnion.mp hz with ⟨ε, hzε⟩
      have h0 : ε 0 = false := by
        by_contra h
        have htrue : ε 0 = true := Bool.eq_true_of_not_eq_false h
        have hsum_ge : 126 ≤ ∑ i : Fin (2 * k + 1), if ε i then x36_0 i.1 else 0 := by
          rw [hflip ε, htrue]
          simp only [↓reduceIte]
          have hnn : 0 ≤ ∑ i : Fin (2 * k + 1),
              if Function.update ε 0 false i then x36_0 i.1 else 0 :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> [exact (problem36_fastConvergent.1 _).le; exact le_rfl]
          linarith
        have hts_nn : 0 ≤ tailSum x36_0 (2 * k + 2) :=
          tailSum_nonneg problem36_fastConvergent.1 _
        linarith [hzε.1, hzIcc.2]
      let ε' := Function.update ε 0 true
      have hsum_eq : (∑ i : Fin (2 * k + 1), if ε' i then x36_0 i.1 else 0) =
          126 + ∑ i : Fin (2 * k + 1), if ε i then x36_0 i.1 else 0 := by
        rw [hflip ε', hflip ε, h0]
        simp only [ε', Function.update_self, Function.update_idem, ↓reduceIte,
          Bool.false_eq_true, zero_add]
      refine mem_iUnion.mpr ⟨ε', ?_⟩
      rw [hsum_eq]
      exact ⟨by linarith [hzε.1], by linarith [hzε.2]⟩

private lemma centralCantorGap_x36_0_one :
    centralCantorGap x36_0 1 = Ioo (138 / 13) 12 ∪ Ioo (1776 / 13) 138 := by
  have hx0 : x36_0 0 = 126 := by simpa using x36_0_even 0
  have hx1 : x36_0 1 = 12 := by simpa using x36_0_odd 0
  have ht2 : tailSum x36_0 (1 + 1) = 138 / 13 := tailSum_x36_0_two
  ext y
  simp only [centralCantorGap, mem_iUnion, mem_union, mem_Ioo, Fin.sum_univ_one, Fin.val_zero,
    hx0, hx1, ht2]
  constructor
  · rintro ⟨ε, h1, h2⟩
    cases h0 : ε 0 <;> rw [h0] at h1 h2
    · left; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h1 h2; exact ⟨h1, h2⟩
    · right; simp only [↓reduceIte] at h1 h2; constructor <;> linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun _ => false, by simp; linarith, by simp; linarith⟩
    · exact ⟨fun _ => true, by simp; linarith, by simp; linarith⟩

private lemma centralCantorGap_x36_0_succ_odd (k : ℕ) :
    centralCantorGap x36_0 (2 * (k + 1) + 1) =
      ⋃ s ∈ ({0, 12, 126, 138} : Finset ℝ),
        (fun t => s + (1 / 14 : ℝ) * t) '' centralCantorGap x36_0 (2 * k + 1) := by
  have hx0 : x36_0 0 = 126 := by simpa using x36_0_even 0
  have hx1 : x36_0 1 = 12 := by simpa using x36_0_odd 0
  have hsum_split : ∀ (ε : Fin (2 * (k + 1) + 1) → Bool),
      (∑ i : Fin (2 * (k + 1) + 1), if ε i then x36_0 i.1 else 0) =
        (if ε ⟨0, by omega⟩ then 126 else 0) + (if ε ⟨1, by omega⟩ then 12 else 0) +
        (1 / 14 : ℝ) * ∑ j : Fin (2 * k + 1),
          if ε ⟨j.1 + 2, by omega⟩ then x36_0 j.1 else 0 := by
    intro ε
    have h1 : (∑ i : Fin (2 * (k + 1) + 1), if ε i then x36_0 i.1 else 0) =
        (if ε ⟨0, by omega⟩ then 126 else 0) +
          ∑ i : Fin (2 * (k + 1)), if ε i.succ then x36_0 (i.1 + 1) else 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, hx0]
      rfl
    have h2 : (∑ i : Fin (2 * (k + 1)), if ε i.succ then x36_0 (i.1 + 1) else 0) =
        ∑ i : Fin ((2 * k + 1) + 1), if ε ⟨i.1 + 1, by omega⟩ then x36_0 (i.1 + 1) else 0 := by
      refine Finset.sum_equiv (finCongr (by omega)) (fun _ => by simp) fun i _ => ?_
      simp [finCongr]
      rfl
    rw [h1, h2, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, hx1]
    rw [Finset.mul_sum, ← add_assoc]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfin : (⟨j.1 + 1 + 1, by omega⟩ : Fin (2 * (k + 1) + 1)) = ⟨j.1 + 2, by omega⟩ := by
      ext; simp
    have hx : x36_0 (j.1 + 1 + 1) = (1 / 14 : ℝ) * x36_0 j.1 := x36_0_shift j.1
    rw [hfin, hx]
    split_ifs <;> ring
  have hts : tailSum x36_0 (2 * (k + 1) + 1 + 1) = (1 / 14 : ℝ) * tailSum x36_0 (2 * k + 1 + 1) := by
    have : 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 2 := by omega
    rw [this, tailSum_x36_0_shift]
  have hxstep : x36_0 (2 * (k + 1) + 1) = (1 / 14 : ℝ) * x36_0 (2 * k + 1) := by
    have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [this, x36_0_shift]
  ext y
  constructor
  · intro hy
    rcases mem_iUnion.mp hy with ⟨ε, hyε⟩
    rw [hsum_split ε, hts, hxstep] at hyε
    set s := (if ε ⟨0, by omega⟩ then (126 : ℝ) else 0) + (if ε ⟨1, by omega⟩ then 12 else 0)
    have hs : s ∈ ({0, 12, 126, 138} : Finset ℝ) := by
      dsimp only [s]
      rcases Bool.eq_false_or_eq_true (ε ⟨0, by omega⟩) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (ε ⟨1, by omega⟩) with h1 | h1 <;>
        rw [h0, h1]
      · simp; norm_num
      · simp
      · simp
      · simp
    refine mem_iUnion₂.mpr ⟨s, hs, 14 * (y - s), mem_iUnion.mpr ⟨fun j => ε ⟨j.1 + 2, by omega⟩, ?_⟩,
      by ring⟩
    exact ⟨by linarith [hyε.1], by linarith [hyε.2]⟩
  · intro hy
    rcases mem_iUnion₂.mp hy with ⟨s, hs, t, ht, rfl⟩
    rcases mem_iUnion.mp ht with ⟨ε', htε⟩
    have hpair : ∃ b0 b1 : Bool, s = (if b0 then (126 : ℝ) else 0) + (if b1 then 12 else 0) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨false, false, by norm_num⟩
      · exact ⟨false, true, by norm_num⟩
      · exact ⟨true, false, by norm_num⟩
      · exact ⟨true, true, by norm_num⟩
    rcases hpair with ⟨b0, b1, rfl⟩
    let ε : Fin (2 * (k + 1) + 1) → Bool := fun i =>
      if i.1 = 0 then b0 else if i.1 = 1 then b1 else ε' ⟨i.1 - 2, by omega⟩
    refine mem_iUnion.mpr ⟨ε, ?_⟩
    rw [hsum_split ε, hts, hxstep]
    have hε0 : ε ⟨0, by omega⟩ = b0 := by simp [ε]
    have hε1 : ε ⟨1, by omega⟩ = b1 := by simp [ε]
    have hεj : ∀ j : Fin (2 * k + 1), ε ⟨j.1 + 2, by omega⟩ = ε' j := by
      intro j
      have h2 : j.1 + 2 ≠ 1 := by omega
      simp [ε, h2]
    rw [hε0, hε1]
    simp_rw [hεj]
    exact ⟨by linarith [htε.1], by linarith [htε.2]⟩

private lemma K36_adj_zero : K36_adj 0 = Icc 0 (1932 / 13) := by
  simp [K36_adj]

private lemma K36_adj_iInter : (⋂ n : ℕ, K36_adj n) = adjointCantorval x36_0 := by
  rw [adjointCantorval_eq_sdiff problem36_fastConvergent, tailSum_x36_0_zero]
  ext y
  simp only [K36_adj, mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range, not_exists]
  constructor
  · intro h
    exact ⟨(h 0).1, fun k hk => (h (k + 1)).2 k (Nat.lt_succ_self k) hk⟩
  · rintro ⟨hyI, hno⟩ n
    exact ⟨hyI, fun k _ hk => hno k hk⟩

private lemma K36_adj_Icc_sub (n : ℕ) : Icc (294 / 13) 126 ⊆ K36_adj n := by
  have hr1_mem : (294 / 13 : ℝ) ∈ achievementSet x36_0 := by
    refine ⟨fun i => decide (0 < i), ?_⟩
    have hts : HasSum (fun i => x36_0 (1 + i)) (294 / 13) := by
      rw [← tailSum_x36_0_one]
      exact (x36_0_summable.comp_injective (add_right_injective 1)).hasSum
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, lt_self_iff_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, sub_zero]
    refine hts.congr_fun fun i => ?_
    have hpos : 0 < i + 1 := by omega
    simp only [hpos, decide_true, ↓reduceIte]
    congr 1; omega
  have hx1_mem : (126 : ℝ) ∈ achievementSet x36_0 := by
    refine ⟨fun i => decide (i = 0), ?_⟩
    have h0 : x36_0 0 = 126 := by simpa using x36_0_even 0
    rw [← h0]
    refine (hasSum_ite_eq 0 (x36_0 0)).congr_fun fun i => ?_
    by_cases h : i = 0 <;> simp [h]
  have hgap0 : centralCantorGap x36_0 0 = Ioo (294 / 13) 126 := by
    have hx0 : x36_0 0 = 126 := by simpa using x36_0_even 0
    ext y
    simp [centralCantorGap, tailSum_x36_0_one, hx0]
  intro y hy
  have hy_adj : y ∈ adjointCantorval x36_0 := by
    rcases eq_or_lt_of_le hy.1 with rfl | h1
    · exact Or.inl hr1_mem
    · rcases eq_or_lt_of_le hy.2 with rfl | h2
      · exact Or.inl hx1_mem
      · refine Or.inr (mem_iUnion.mpr ⟨0, ?_⟩)
        rw [mul_zero, hgap0]
        exact ⟨h1, h2⟩
  rw [← K36_adj_iInter] at hy_adj
  exact mem_iInter.mp hy_adj n

private lemma K36_adj_shift_symm (n : ℕ) :
    K36_adj n ∩ Icc 126 (1932 / 13) = (126 + ·) '' (K36_adj n ∩ Icc 0 (294 / 13)) := by
  ext y
  simp only [K36_adj, mem_inter_iff, Set.mem_sdiff, mem_iUnion, Finset.mem_range, mem_image,
    not_exists]
  constructor
  · rintro ⟨⟨_, hno⟩, hy1, hy2⟩
    refine ⟨y - 126, ⟨⟨⟨by linarith, by linarith⟩, fun k hk hgap => ?_⟩, by linarith, by linarith⟩,
      by ring⟩
    apply hno k hk
    rw [centralCantorGap_x36_0_odd_step k]
    exact Or.inr ⟨y - 126, ⟨hgap, by linarith, by linarith⟩, by ring⟩
  · rintro ⟨z, ⟨⟨_, hno⟩, hz1, hz2⟩, rfl⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, fun k hk hgap => ?_⟩, by linarith, by linarith⟩
    rw [centralCantorGap_x36_0_odd_step k] at hgap
    rcases hgap with ⟨_, hle⟩ | ⟨w, ⟨hw, _⟩, heq⟩
    · linarith [hle.2]
    · have : w = z := by linarith
      subst this
      exact hno k hk hw

private lemma K36_adj_succ_decomp (n : ℕ) :
    K36_adj (n + 1) =
      ((1 / 14 : ℝ) * ·) '' K36_adj n ∪
      (fun t => 12 + (1 / 14 : ℝ) * t) '' K36_adj n ∪
      Icc (294 / 13) 126 ∪
      (fun t => 126 + (1 / 14 : ℝ) * t) '' K36_adj n ∪
      (fun t => 138 + (1 / 14 : ℝ) * t) '' K36_adj n := by
  have hsub_gap : ∀ k : ℕ, centralCantorGap x36_0 (2 * k + 1) ⊆ Icc 0 (1932 / 13) := by
    intro k y hy
    have h0 := centralCantorLevel_anti problem36_fastConvergent (Nat.zero_le (2 * k + 1))
      (centralCantorGap_subset_level problem36_fastConvergent (2 * k + 1) hy)
    rwa [centralCantorLevel_zero, tailSum_x36_0_zero] at h0
  have hpiece : ∀ s ∈ ({0, 12, 126, 138} : Finset ℝ), ∀ y ∈ Icc s (s + 138 / 13),
      y ∈ K36_adj (n + 1) ↔ ∃ t ∈ K36_adj n, s + (1 / 14 : ℝ) * t = y := by
    intro s hs y hy
    have hs_cases : s = 0 ∨ s = 12 ∨ s = 126 ∨ s = 138 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hs
    have hy_notG1 : y ∉ centralCantorGap x36_0 1 := by
      rw [centralCantorGap_x36_0_one]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases hs_cases with rfl | rfl | rfl | rfl <;>
        linarith [hy.1, hy.2]
    have hy_in_big : y ∈ Icc 0 (1932 / 13) := by
      rcases hs_cases with rfl | rfl | rfl | rfl <;> exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have ht_in : 14 * (y - s) ∈ Icc 0 (1932 / 13) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    constructor
    · intro hyK
      refine ⟨14 * (y - s), ⟨ht_in, ?_⟩, by ring⟩
      simp only [mem_iUnion, Finset.mem_range, not_exists]
      intro k hk hgap
      apply hyK.2
      refine mem_iUnion₂.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [centralCantorGap_x36_0_succ_odd k]
      exact mem_iUnion₂.mpr ⟨s, hs, 14 * (y - s), hgap, by ring⟩
    · rintro ⟨t, htK, rfl⟩
      refine ⟨hy_in_big, ?_⟩
      simp only [mem_iUnion, Finset.mem_range, not_exists]
      intro m hm hgap
      cases m with
      | zero => exact hy_notG1 hgap
      | succ k =>
        rw [centralCantorGap_x36_0_succ_odd k] at hgap
        rcases mem_iUnion₂.mp hgap with ⟨s', hs', t', ht', heq⟩
        have ht'_Icc := hsub_gap k ht'
        have hs'_cases : s' = 0 ∨ s' = 12 ∨ s' = 126 ∨ s' = 138 := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hs'
        have hss' : s' = s := by
          have hdist : |s' - s| ≤ 138 / 13 := by
            rw [abs_le]; constructor <;> linarith [htK.1.1, htK.1.2, ht'_Icc.1, ht'_Icc.2]
          rcases hs_cases with rfl | rfl | rfl | rfl <;>
            rcases hs'_cases with rfl | rfl | rfl | rfl <;>
            first | rfl | (exfalso; norm_num at hdist)
        subst hss'
        have htt' : t' = t := by linarith
        subst htt'
        exact htK.2 (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), ht'⟩)
  ext y
  constructor
  · intro hy
    have hnot1 : y ∉ Ioo (138 / 13) 12 ∪ Ioo (1776 / 13) 138 := by
      rw [← centralCantorGap_x36_0_one]
      intro h
      exact hy.2 (mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), h⟩)
    have hcases : y ∈ Icc 0 (138 / 13) ∨ y ∈ Icc 12 (294 / 13) ∨ y ∈ Icc (294 / 13) 126 ∨
        y ∈ Icc 126 (1776 / 13) ∨ y ∈ Icc 138 (1932 / 13) := by
      by_cases h1 : y ≤ 138 / 13
      · exact Or.inl ⟨hy.1.1, h1⟩
      · by_cases h2 : y ≤ 294 / 13
        · have h12 : 12 ≤ y := by
            by_contra hlt; exact hnot1 (Or.inl ⟨not_le.mp h1, not_le.mp hlt⟩)
          exact Or.inr (Or.inl ⟨h12, h2⟩)
        · by_cases h3 : y ≤ 126
          · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_ge h2, h3⟩))
          · by_cases h4 : y ≤ 1776 / 13
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_of_not_ge h3, h4⟩)))
            · have h138 : 138 ≤ y := by
                by_contra hlt; exact hnot1 (Or.inr ⟨not_le.mp h4, not_le.mp hlt⟩)
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h138, hy.1.2⟩)))
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · left; left; left; left
      rcases (hpiece 0 (by simp) y (by simpa using h1)).mp hy with ⟨t, ht, rfl⟩
      exact ⟨t, ht, by ring⟩
    · left; left; left; right
      exact (hpiece 12 (by simp) y (by constructor <;> linarith [h2.1, h2.2])).mp hy
    · left; left; right; exact h3
    · left; right
      exact (hpiece 126 (by simp) y (by constructor <;> linarith [h4.1, h4.2])).mp hy
    · right
      exact (hpiece 138 (by simp) y (by constructor <;> linarith [h5.1, h5.2])).mp hy
  · rintro ((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hmid) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact (hpiece 0 (by simp) ((1 / 14 : ℝ) * t)
        ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩).mpr ⟨t, ht, by ring⟩
    · exact (hpiece 12 (by simp) (12 + (1 / 14 : ℝ) * t)
        ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩).mpr ⟨t, ht, rfl⟩
    · exact K36_adj_Icc_sub (n + 1) hmid
    · exact (hpiece 126 (by simp) (126 + (1 / 14 : ℝ) * t)
        ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩).mpr ⟨t, ht, rfl⟩
    · exact (hpiece 138 (by simp) (138 + (1 / 14 : ℝ) * t)
        ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩).mpr ⟨t, ht, rfl⟩

private lemma K36_adj_ifsStep (n : ℕ) :
    ifsStep (listSubsums [42, 35, 28, 21, 12]) (1 / 14) (K36_adj n) = K36_adj (n + 1) := by
  rw [K36_adj_succ_decomp n]
  have hmid : Icc (294 / 13) 126 ⊆ K36_adj n := K36_adj_Icc_sub n
  have hsym : K36_adj n ∩ Icc 126 (1932 / 13) = (126 + ·) '' (K36_adj n ∩ Icc 0 (294 / 13)) :=
    K36_adj_shift_symm n
  have hsub : ∀ t ∈ K36_adj n, 0 ≤ t ∧ t ≤ 1932 / 13 := fun _ ht => ht.1
  have hmem_nat : ∀ m : ℕ, m ∈ listSubsumsNat [42, 35, 28, 21, 12] →
      (m : ℝ) ∈ listSubsums [42, 35, 28, 21, 12] := by
    intro m hm; rw [listSubsums_Sigma36_eq]; exact Finset.mem_image.mpr ⟨m, List.mem_toFinset.mpr hm, rfl⟩
  ext y
  constructor
  · intro hy
    rw [listSubsums_Sigma36_split] at hy
    rcases mem_iUnion₂.mp hy with ⟨s, hs, t, ht, rfl⟩
    rcases hsub t ht with ⟨ht0, ht1⟩
    rw [Finset.mem_union] at hs
    rcases hs with hsF | hs12
    · rcases Finset.mem_image.mp hsF with ⟨f, hfF, rfl⟩
      rcases listSubsumsNat_F36_cases f (List.mem_toFinset.mp hfF) with rfl | rfl | ⟨hlo, hhi⟩ | rfl | rfl
      · left; left; left; left; exact ⟨t, ht, by simp⟩
      · by_cases hle : t ≤ 294 / 13
        · left; left; left; right
          have ht' : 126 + t ∈ K36_adj n := by
            have hmem : 126 + t ∈ (126 + ·) '' (K36_adj n ∩ Icc 0 (294 / 13)) :=
              ⟨t, ⟨ht, ht0, hle⟩, rfl⟩
            rw [← hsym] at hmem
            exact hmem.1
          exact ⟨126 + t, ht', by norm_num; ring⟩
        · left; left; right; constructor <;> (push_cast; linarith)
      · have hlo' : (28 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hlo
        have hhi' : (f : ℝ) ≤ 98 := by exact_mod_cast hhi
        left; left; right; constructor <;> linarith
      · left; left; right; constructor <;> (push_cast; linarith)
      · left; right; exact ⟨t, ht, by norm_num⟩
    · rcases Finset.mem_image.mp hs12 with ⟨x, hxF, rfl⟩
      rcases Finset.mem_image.mp hxF with ⟨f, hfF, rfl⟩
      rcases listSubsumsNat_F36_cases f (List.mem_toFinset.mp hfF) with rfl | rfl | ⟨hlo, hhi⟩ | rfl | rfl
      · left; left; left; right; exact ⟨t, ht, by simp⟩
      · left; left; right; constructor <;> (push_cast; linarith)
      · have hlo' : (28 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hlo
        have hhi' : (f : ℝ) ≤ 98 := by exact_mod_cast hhi
        left; left; right; constructor <;> linarith
      · by_cases hle : t ≤ 126
        · left; left; right; constructor <;> (push_cast; linarith)
        · left; right
          have hmem : t ∈ K36_adj n ∩ Icc 126 (1932 / 13) := ⟨ht, le_of_not_ge hle, ht1⟩
          rw [hsym] at hmem
          rcases hmem with ⟨w, ⟨hw, _⟩, rfl⟩
          exact ⟨w, hw, by norm_num; ring⟩
      · right; exact ⟨t, ht, by norm_num⟩
  · rintro ((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hy_mid) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact mem_iUnion₂.mpr ⟨0, by simpa using hmem_nat 0 listSubsumsNat_Sigma36_mem.1, t, ht, by ring⟩
    · exact mem_iUnion₂.mpr ⟨12, by simpa using hmem_nat 12 listSubsumsNat_Sigma36_mem.2.1, t, ht, rfl⟩
    · have hcov : ∀ s : ℝ, s ∈ listSubsums [42, 35, 28, 21, 12] →
          s + 21 / 13 ≤ y → y ≤ s + 9 →
          y ∈ ifsStep (listSubsums [42, 35, 28, 21, 12]) (1 / 14) (K36_adj n) := by
        intro s hs h1 h2
        exact mem_iUnion₂.mpr ⟨s, hs, 14 * (y - s), hmid ⟨by linarith, by linarith⟩, by ring⟩
      by_cases h114 : y ≤ 114
      · set k := min ⌊(y - 21 / 13) / 7⌋₊ 15
        have hge3 : 3 ≤ ⌊(y - 21 / 13) / 7⌋₊ := by
          rw [Nat.le_floor_iff (by linarith [hy_mid.1])]; linarith [hy_mid.1]
        have hk3 : 3 ≤ k := le_min hge3 (by omega)
        have hk15 : k ≤ 15 := min_le_right _ _
        have h7k_mem : (7 * (k : ℝ)) ∈ listSubsums [42, 35, 28, 21, 12] := by
          rw [listSubsums_Sigma36_split]
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨7 * k, List.mem_toFinset.mpr ?_, by push_cast; ring⟩)
          have hidx := listSubsumsNat_F36_mult7 ⟨k - 3, by omega⟩
          have heq : k - 3 + 3 = k := by omega
          simpa [heq] using hidx
        refine hcov (7 * (k : ℝ)) h7k_mem ?_ ?_
        · have hk_le : (k : ℝ) ≤ (y - 21 / 13) / 7 := by
            have h1 : (k : ℝ) ≤ (⌊(y - 21 / 13) / 7⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
            exact le_trans h1 (Nat.floor_le (by linarith [hy_mid.1]))
          linarith
        · by_cases hfl : ⌊(y - 21 / 13) / 7⌋₊ ≤ 15
          · have hk_eq : k = ⌊(y - 21 / 13) / 7⌋₊ := min_eq_left hfl
            have hlt : (y - 21 / 13) / 7 < (k : ℝ) + 1 := by
              rw [hk_eq]; exact Nat.lt_floor_add_one _
            linarith
          · have hk_eq : k = 15 := min_eq_right (le_of_not_ge hfl)
            rw [hk_eq]; norm_num; linarith
      · by_cases h119 : y ≤ 119
        · exact hcov 110 (by simpa using hmem_nat 110 listSubsumsNat_Sigma36_mem.2.2.1)
            (by linarith) (by linarith)
        · exact hcov 117 (by simpa using hmem_nat 117 listSubsumsNat_Sigma36_mem.2.2.2.1)
            (by linarith) (by linarith [hy_mid.2])
    · exact mem_iUnion₂.mpr ⟨126, by simpa using hmem_nat 126 listSubsumsNat_Sigma36_mem.2.2.2.2.1, t, ht, rfl⟩
    · exact mem_iUnion₂.mpr ⟨138, by simpa using hmem_nat 138 listSubsumsNat_Sigma36_mem.2.2.2.2.2, t, ht, rfl⟩

/-- **Theorem (Problem 36, `j ≥ 0` scaling):**
The adjoint Cantorval of the fast convergent sequence `(126, 12; 1/14)` equals
`E(42, 35, 28, 21, 12; 1/14)` as subsets of `ℝ`. -/
theorem problem36_adjoint_eq_multigeometric0 :
    adjointCantorval x36_0 = achievementSet y36_0 := by
  have hk_ne : ([42, 35, 28, 21, 12] : List ℝ) ≠ [] := List.cons_ne_nil _ _
  have hk_nn : ∀ a ∈ ([42, 35, 28, 21, 12] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hsum : ([42, 35, 28, 21, 12] : List ℝ).sum / (1 - (1 / 14 : ℝ)) = 1932 / 13 := by norm_num
  rw [y36_0, multigeometric_eq_iInter hk_ne hk_nn (by norm_num) (by norm_num), hsum, ← K36_adj_iInter]
  refine iInter_congr fun n => ?_
  induction n with
  | zero => simp [K36_adj_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, K36_adj_ifsStep n]

/-- **Theorem (Problem 36, `GPW5.tex` `j ≥ 1` scaling):**
`\widehat{E(126, 12; 1/14)} = E(42, 35, 28, 21, 12; 1/14)`. -/
theorem problem36_adjoint_eq_multigeometric :
    adjointCantorval x36 = achievementSet y36 := by
  have hx : x36 = fun n => (1 / 14 : ℝ) * x36_0 n := funext (multigeometricSeq_eq_mul (1 / 14))
  have hy : y36 = fun n => (1 / 14 : ℝ) * y36_0 n := funext (multigeometricSeq_eq_mul (1 / 14))
  rw [hx, hy, adjointCantorval_mul_left (by norm_num), achievementSet_mul_left (by norm_num),
      problem36_adjoint_eq_multigeometric0]

/-- **Theorem (Problem 36, unit-interval `[0, 1]` normalization):**
The normalized central Cantor set with periodic dissection ratios `a_{2j+1} = 16/23` and
`a_{2j+2} = 3/49` has achievable adjoint Cantorval on `[0, 1]`. -/
theorem problem36_unit_adjoint_eq :
    adjointCantorval x36_unit =
      achievementSet (multigeometricSeq0 [13 / 46, 65 / 276, 13 / 69, 13 / 92, 13 / 161] (1 / 14)) := by
  have hy_eq : multigeometricSeq0 [13 / 46, 65 / 276, 13 / 69, 13 / 92, 13 / 161] (1 / 14) =
      fun n => (13 / 1932 : ℝ) * y36_0 n := by
    funext n
    unfold y36_0 multigeometricSeq0
    have hmod : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    interval_cases (n % 5) <;> norm_num <;> ring
  unfold x36_unit
  rw [hy_eq, adjointCantorval_mul_left (by norm_num),
      achievementSet_mul_left (by norm_num), problem36_adjoint_eq_multigeometric0]

/-- **Problem 36 existence statement (refuting Głąb & Prus-Wiśniowski's closing conjecture).** -/
theorem problem36_exists_achievable_adjointCantorval :
    ∃ (x y : ℕ → ℝ), IsFastConvergent x ∧ tailSum x 0 = 1 ∧ Summable y ∧
      adjointCantorval x = achievementSet y := by
  refine ⟨x36_unit, fun n => (13 / 1932 : ℝ) * y36_0 n,
    problem36_unit_fastConvergent.1, problem36_unit_fastConvergent.2, ?_, ?_⟩
  · exact (multigeometricSeq0_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num)).mul_left _
  · unfold x36_unit
    rw [adjointCantorval_mul_left (by norm_num), achievementSet_mul_left (by norm_num),
        problem36_adjoint_eq_multigeometric0]

theorem problem36_adjoint_isCantorval : IsCantorval (adjointCantorval x36_0) := by
  set K := adjointCantorval x36_0
  have hK_eq : K = achievementSet y36_0 := problem36_adjoint_eq_multigeometric0
  have hy_sum : Summable y36_0 :=
    multigeometricSeq0_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
  have hy_tsum : (∑' n, y36_0 n) = 1932 / 13 := by
    have := multigeometricSeq0_tsum (k := ([42, 35, 28, 21, 12] : List ℝ)) (q := 1 / 14)
      (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have hK_comp : IsCompact K := hK_eq ▸ achievementSet_isCompact hy_sum
  have hK_sub : K ⊆ Icc 0 (1932 / 13) := by
    rw [hK_eq, ← hy_tsum]
    refine achievementSet_subset_Icc (multigeometricSeq0_nonneg ?_ (by norm_num)) hy_sum
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h0K : (0 : ℝ) ∈ K := hK_eq ▸ achievementSet_zero_mem y36_0
  have hr0K : (1932 / 13 : ℝ) ∈ K := by
    rw [hK_eq, ← hy_tsum]; exact achievementSet_tsum_mem hy_sum
  have hsymm : ∀ x, x ∈ K ↔ 1932 / 13 - x ∈ K := by
    intro x; rw [hK_eq, ← hy_tsum]; exact achievementSet_symm hy_sum
  have hdecomp : K = ((1 / 14 : ℝ) * ·) '' K ∪
      (fun t => 12 + (1 / 14 : ℝ) * t) '' K ∪
      Icc (294 / 13) 126 ∪
      (fun t => 126 + (1 / 14 : ℝ) * t) '' K ∪
      (fun t => 138 + (1 / 14 : ℝ) * t) '' K := by
    ext y
    constructor
    · intro hy
      have hy1 : y ∈ K36_adj 1 := by
        have : y ∈ ⋂ n, K36_adj n := by rwa [K36_adj_iInter]
        exact mem_iInter.mp this 1
      have hnotG1 : y ∉ Ioo (138 / 13) 12 ∪ Ioo (1776 / 13) 138 := by
        rw [← centralCantorGap_x36_0_one]
        exact fun h => hy1.2 (mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by norm_num), h⟩)
      have hstep : ∀ s ∈ ({0, 12, 126, 138} : Finset ℝ), y ∈ Icc s (s + 138 / 13) →
          14 * (y - s) ∈ K := by
        intro s hs hyI
        change 14 * (y - s) ∈ adjointCantorval x36_0
        rw [← K36_adj_iInter]
        refine mem_iInter.mpr fun n => ?_
        have hyn1 : y ∈ K36_adj (n + 1) := by
          have : y ∈ ⋂ m, K36_adj m := by rwa [K36_adj_iInter]
          exact mem_iInter.mp this (n + 1)
        rw [K36_adj_succ_decomp n] at hyn1
        have hs_cases : s = 0 ∨ s = 12 ∨ s = 126 ∨ s = 138 := by simpa using hs
        rcases hyn1 with (((⟨t, ht, heq⟩ | ⟨t, ht, heq⟩) | hmid) | ⟨t, ht, heq⟩) | ⟨t, ht, heq⟩
        · rcases hs_cases with rfl | rfl | rfl | rfl
          · have : t = 14 * (y - 0) := by linarith
            rwa [← this]
          all_goals linarith [ht.1.1, ht.1.2, hyI.1, hyI.2]
        · rcases hs_cases with rfl | rfl | rfl | rfl
          · linarith [ht.1.1, ht.1.2, hyI.1, hyI.2]
          · have : t = 14 * (y - 12) := by linarith
            rwa [← this]
          all_goals linarith [ht.1.1, ht.1.2, hyI.1, hyI.2]
        · rcases hs_cases with rfl | rfl | rfl | rfl
          · linarith [hmid.1, hyI.2]
          · have : 14 * (y - 12) = 1932 / 13 := by linarith [hmid.1, hyI.2]
            rw [this]; exact mem_iInter.mp (K36_adj_iInter.symm ▸ hr0K) n
          · have : 14 * (y - 126) = 0 := by linarith [hmid.2, hyI.1]
            rw [this]; exact mem_iInter.mp (K36_adj_iInter.symm ▸ h0K) n
          · linarith [hmid.2, hyI.1]
        · rcases hs_cases with rfl | rfl | rfl | rfl
          · linarith [ht.1.1, ht.1.2, hyI.1, hyI.2]
          · linarith [ht.1.1, ht.1.2, hyI.1, hyI.2]
          · have : t = 14 * (y - 126) := by linarith
            rwa [← this]
          · linarith [ht.1.1, ht.1.2, hyI.1, hyI.2]
        · rcases hs_cases with rfl | rfl | rfl | rfl
          · linarith [ht.1.1, ht.1.2, hyI.1, hyI.2]
          · linarith [ht.1.1, ht.1.2, hyI.1, hyI.2]
          · linarith [ht.1.1, ht.1.2, hyI.1, hyI.2]
          · have : t = 14 * (y - 138) := by linarith
            rwa [← this]
      by_cases h1 : y ≤ 138 / 13
      · left; left; left; left
        exact ⟨14 * (y - 0), hstep 0 (by simp) ⟨(hK_sub hy).1, by linarith⟩, by ring⟩
      · by_cases h2 : y ≤ 294 / 13
        · have h12 : 12 ≤ y := by by_contra h; exact hnotG1 (Or.inl ⟨not_le.mp h1, not_le.mp h⟩)
          left; left; left; right
          exact ⟨14 * (y - 12), hstep 12 (by simp) ⟨h12, by linarith⟩, by ring⟩
        · by_cases h3 : y ≤ 126
          · left; left; right; exact ⟨le_of_not_ge h2, h3⟩
          · by_cases h4 : y ≤ 1776 / 13
            · left; right
              exact ⟨14 * (y - 126), hstep 126 (by simp) ⟨le_of_not_ge h3, by linarith⟩, by ring⟩
            · have h138 : 138 ≤ y := by by_contra h; exact hnotG1 (Or.inr ⟨not_le.mp h4, not_le.mp h⟩)
              right
              exact ⟨14 * (y - 138), hstep 138 (by simp) ⟨h138, by linarith [(hK_sub hy).2]⟩, by ring⟩
    · intro hy
      change y ∈ adjointCantorval x36_0
      rw [← K36_adj_iInter]
      refine mem_iInter.mpr fun n => ?_
      cases n with
      | zero =>
        rw [K36_adj_zero]
        rcases hy with (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hmid) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · exact ⟨by linarith [(hK_sub ht).1], by linarith [(hK_sub ht).2]⟩
        · exact ⟨by linarith [(hK_sub ht).1], by linarith [(hK_sub ht).2]⟩
        · exact ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
        · exact ⟨by linarith [(hK_sub ht).1], by linarith [(hK_sub ht).2]⟩
        · exact ⟨by linarith [(hK_sub ht).1], by linarith [(hK_sub ht).2]⟩
      | succ n =>
        rw [K36_adj_succ_decomp n]
        have hmem : ∀ t ∈ K, t ∈ K36_adj n := fun t ht => mem_iInter.mp (K36_adj_iInter.symm ▸ ht) n
        rcases hy with (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hmid) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
        · left; left; left; left; exact ⟨t, hmem t ht, rfl⟩
        · left; left; left; right; exact ⟨t, hmem t ht, rfl⟩
        · left; left; right; exact hmid
        · left; right; exact ⟨t, hmem t ht, rfl⟩
        · right; exact ⟨t, hmem t ht, rfl⟩
  have hloc_s : ∀ s ∈ ({0, 12, 126, 138} : Finset ℝ),
      ∀ x ∈ Icc s (s + 138 / 13), x ∈ K ↔ (x - s) / (1 / 14 : ℝ) ∈ K := by
    intro s hs x hx
    have hs_cases : s = 0 ∨ s = 12 ∨ s = 126 ∨ s = 138 := by simpa using hs
    have hdiv : (x - s) / (1 / 14 : ℝ) = 14 * (x - s) := by ring
    rw [hdiv]
    constructor
    · intro hxK
      rw [hdecomp] at hxK
      rcases hxK with (((⟨t, ht, heq⟩ | ⟨t, ht, heq⟩) | hmid) | ⟨t, ht, heq⟩) | ⟨t, ht, heq⟩
      · rcases hs_cases with rfl | rfl | rfl | rfl
        · have : t = 14 * (x - 0) := by linarith
          rwa [← this]
        all_goals linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
      · rcases hs_cases with rfl | rfl | rfl | rfl
        · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
        · have : t = 14 * (x - 12) := by linarith
          rwa [← this]
        all_goals linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
      · rcases hs_cases with rfl | rfl | rfl | rfl
        · linarith [hmid.1, hx.2]
        · have : 14 * (x - 12) = 1932 / 13 := by linarith [hmid.1, hx.2]
          rwa [this]
        · have : 14 * (x - 126) = 0 := by linarith [hmid.2, hx.1]
          rwa [this]
        · linarith [hmid.2, hx.1]
      · rcases hs_cases with rfl | rfl | rfl | rfl
        · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
        · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
        · have : t = 14 * (x - 126) := by linarith
          rwa [← this]
        · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
      · rcases hs_cases with rfl | rfl | rfl | rfl
        · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
        · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
        · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
        · have : t = 14 * (x - 138) := by linarith
          rwa [← this]
    · intro htK
      rw [hdecomp]
      rcases hs_cases with rfl | rfl | rfl | rfl
      · left; left; left; left; exact ⟨14 * (x - 0), htK, by ring⟩
      · left; left; left; right; exact ⟨14 * (x - 12), htK, by ring⟩
      · left; right; exact ⟨14 * (x - 126), htK, by ring⟩
      · right; exact ⟨14 * (x - 138), htK, by ring⟩
  have hIcc_K : Icc (294 / 13) 126 ⊆ K := by
    intro x hx; rw [hdecomp]; left; left; right; exact hx
  have hgap0 : IsBoundedGap K (138 / 13) 12 := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rw [hdecomp]; left; left; left; left; exact ⟨1932 / 13, hr0K, by norm_num⟩
    · rw [hdecomp]; left; left; left; right; exact ⟨0, h0K, by norm_num⟩
    · intro x hx hxK
      rw [hdecomp] at hxK
      rcases hxK with (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hmid) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
      · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
      · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
      · linarith [hmid.1, hmid.2, hx.1, hx.2]
      · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
      · linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
  have hR0 : RightAccum K 0 := by
    refine rightAccum_zero_of_local_scale (q := 1 / 14) (δ := 138 / 13)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · intro x hx; simpa using hloc_s 0 (by simp) x (by simpa using hx)
    · refine ⟨138 / 182, 12 / 14, ?_, by norm_num, by norm_num⟩
      have hloc0 : ∀ x ∈ Icc 0 (138 / 13), x ∈ K ↔ x / (1 / 14 : ℝ) ∈ K := fun x hx => by
        simpa using hloc_s 0 (by simp) x (by simpa using hx)
      refine ⟨by norm_num, (hloc0 _ (by constructor <;> norm_num)).mpr (by norm_num; exact hgap0.2.1),
              (hloc0 _ (by constructor <;> norm_num)).mpr (by norm_num; exact hgap0.2.2.1), ?_⟩
      intro x hx hxK
      have hx' := (hloc0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).mp hxK
      exact hgap0.2.2.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx'
    · refine ⟨21 / 13, 9, by norm_num, ?_, by norm_num, by norm_num⟩
      intro x hx
      rw [hdecomp]; left; left; left; left
      exact ⟨14 * x, hIcc_K ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
  have hLr0 : LeftAccum K (1932 / 13) := by
    have := leftAccum_of_rightAccum_symm hsymm (a := 1932 / 13)
    exact this (by norm_num; exact hR0)
  have hgap_all : ∀ n : ℕ, ∀ a b, IsBoundedGap K a b →
      (1932 / 13 : ℝ) * (1 / 14 : ℝ) ^ n < b - a → LeftAccum K a ∧ RightAccum K b := by
    intro n
    induction n with
    | zero =>
      intro a b hab hlen
      have ha := hK_sub hab.2.1
      have hb := hK_sub hab.2.2.1
      norm_num at hlen; linarith [ha.1, ha.2, hb.1, hb.2]
    | succ n ih =>
      intro a b hab hlen
      have hleft_case : ∀ a b, IsBoundedGap K a b →
          (1932 / 13 : ℝ) * (1 / 14 : ℝ) ^ (n + 1) < b - a → b ≤ 294 / 13 →
          LeftAccum K a ∧ RightAccum K b := by
        intro a b hab hlen hb_le
        have hloc0 : ∀ x ∈ Icc 0 (138 / 13), x ∈ K ↔ (x - 0) / (1 / 14 : ℝ) ∈ K :=
          fun x hx => hloc_s 0 (by simp) x (by simpa using hx)
        have hloc12 : ∀ x ∈ Icc 12 (294 / 13), x ∈ K ↔ (x - 12) / (1 / 14 : ℝ) ∈ K := by
          intro x hx; exact hloc_s 12 (by simp) x ⟨hx.1, by linarith [hx.2]⟩
        have hL_138 : LeftAccum K (138 / 13) :=
          local_affine_leftAccum (by norm_num) hloc0 (by norm_num) le_rfl (by norm_num; exact hLr0)
        have hR_12 : RightAccum K 12 :=
          local_affine_rightAccum (by norm_num) hloc12 le_rfl (by norm_num) (by norm_num; exact hR0)
        have hL_294 : LeftAccum K (294 / 13) :=
          local_affine_leftAccum (by norm_num) hloc12 (by norm_num) le_rfl (by norm_num; exact hLr0)
        by_cases h1 : b ≤ 138 / 13
        · have ha0 : 0 < a := by
            by_contra h; have ha_eq : a = 0 := le_antisymm (not_lt.mp h) (hK_sub hab.2.1).1
            subst ha_eq; exact gap_left_ne_of_rightAccum hab hR0
          have hb1 : b < 138 / 13 := by
            by_contra h; have hb_eq : b = 138 / 13 := le_antisymm h1 (not_lt.mp h)
            subst hb_eq; exact gap_right_ne_of_leftAccum hab hL_138
          have hab' := local_affine_gap_pullback (by norm_num) hloc0 hab (hK_sub hab.2.1).1 h1
          have hlen' : (1932 / 13 : ℝ) * (1 / 14 : ℝ) ^ n <
              (b - 0) / (1 / 14 : ℝ) - (a - 0) / (1 / 14 : ℝ) := by
            rw [pow_succ'] at hlen; linarith
          rcases ih _ _ hab' hlen' with ⟨hLa, hRb⟩
          exact ⟨local_affine_leftAccum (by norm_num) hloc0 ha0 (le_trans hab.1.le h1) hLa,
                 local_affine_rightAccum (by norm_num) hloc0 (le_trans (hK_sub hab.2.1).1 hab.1.le) hb1 hRb⟩
        · by_cases h2 : 12 ≤ a
          · have ha1 : 12 < a := by
              by_contra h; have ha_eq : a = 12 := le_antisymm (not_lt.mp h) h2
              subst ha_eq; exact gap_left_ne_of_rightAccum hab hR_12
            have hb1 : b < 294 / 13 := by
              by_contra h; have hb_eq : b = 294 / 13 := le_antisymm hb_le (not_lt.mp h)
              subst hb_eq; exact gap_right_ne_of_leftAccum hab hL_294
            have hab' := local_affine_gap_pullback (by norm_num) hloc12 hab h2 hb_le
            have hlen' : (1932 / 13 : ℝ) * (1 / 14 : ℝ) ^ n <
                (b - 12) / (1 / 14 : ℝ) - (a - 12) / (1 / 14 : ℝ) := by
              rw [pow_succ'] at hlen; linarith
            rcases ih _ _ hab' hlen' with ⟨hLa, hRb⟩
            exact ⟨local_affine_leftAccum (by norm_num) hloc12 ha1 (le_trans hab.1.le hb_le) hLa,
                   local_affine_rightAccum (by norm_num) hloc12 (le_trans h2 hab.1.le) hb1 hRb⟩
          · have ha_le : a ≤ 138 / 13 := by
              by_contra hgt; exact hgap0.2.2.2 ⟨not_le.mp hgt, not_le.mp h2⟩ hab.2.1
            have hb_ge : 12 ≤ b := by
              by_contra hlt; exact hgap0.2.2.2 ⟨not_le.mp h1, not_le.mp hlt⟩ hab.2.2.1
            have ha_eq : a = 138 / 13 := by
              by_contra hne
              exact hab.2.2.2 ⟨lt_of_le_of_ne ha_le hne, not_le.mp h1⟩ hgap0.2.1
            have hb_eq : b = 12 := by
              by_contra hne
              exact hab.2.2.2 ⟨not_le.mp h2, lt_of_le_of_ne hb_ge (Ne.symm hne)⟩ hgap0.2.2.1
            subst ha_eq; subst hb_eq
            exact ⟨hL_138, hR_12⟩
      rcases gap_disjoint_Icc hab (by norm_num) hIcc_K with hb_le | ha_ge
      · exact hleft_case a b hab hlen hb_le
      · have hab_s := isBoundedGap_symm hsymm hab
        have hlen_s : (1932 / 13 : ℝ) * (1 / 14 : ℝ) ^ (n + 1) <
            (1932 / 13 - a) - (1932 / 13 - b) := by linarith
        rcases hleft_case _ _ hab_s hlen_s (by linarith) with ⟨hL, hR⟩
        exact ⟨leftAccum_of_rightAccum_symm hsymm hR, rightAccum_of_leftAccum_symm hsymm hL⟩
  refine ⟨hK_comp, ⟨0, h0K⟩, ⟨50, ?_⟩, ⟨138 / 13, 12, hgap0⟩, ?_, ?_, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (294 / 13 : ℝ) < 50) (by norm_num : (50 : ℝ) < 126))
      (Ioo_subset_Icc_self.trans hIcc_K)
  · rwa [sInf_eq_zero_of_subset_Icc h0K hK_sub]
  · rwa [sSup_eq_r0_of_subset_Icc hr0K hK_sub]
  · intro a b hab
    have htend : Tendsto (fun n : ℕ => (1932 / 13 : ℝ) * (1 / 14 : ℝ) ^ n) atTop (nhds ((1932 / 13 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases (Metric.tendsto_atTop.mp htend) (b - a) (sub_pos.mpr hab.1) with ⟨N, hN⟩
    have hlt : (1932 / 13 : ℝ) * (1 / 14 : ℝ) ^ N < b - a := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    exact hgap_all N a b hab hlt

/-! ## Section 5: Problem 20 — Union of Two Achievable Cantorvals is a Closed Interval -/

/-- First 5-term multigeometric sequence `(8, 5, 4, 3, 3; 1/9)` (`j ≥ 0` scaling). -/
noncomputable def a20_0 : ℕ → ℝ := multigeometricSeq0 [8, 5, 4, 3, 3] (1 / 9)

/-- Second 5-term multigeometric sequence `(7, 6, 5, 4, 1; 1/9)` (`j ≥ 0` scaling). -/
noncomputable def b20_0 : ℕ → ℝ := multigeometricSeq0 [7, 6, 5, 4, 1] (1 / 9)

/-- First 5-term multigeometric sequence `(8, 5, 4, 3, 3; 1/9)` (`GPW5.tex` `j ≥ 1` scaling). -/
noncomputable def a20 : ℕ → ℝ := multigeometricSeq [8, 5, 4, 3, 3] (1 / 9)

/-- Second 5-term multigeometric sequence `(7, 6, 5, 4, 1; 1/9)` (`GPW5.tex` `j ≥ 1` scaling). -/
noncomputable def b20 : ℕ → ℝ := multigeometricSeq [7, 6, 5, 4, 1] (1 / 9)

private lemma listSubsums_a20_eq :
    listSubsums [8, 5, 4, 3, 3] = (listSubsumsNat [8, 5, 4, 3, 3]).toFinset.image (Nat.cast : ℕ → ℝ) := by
  have heq : ([8, 5, 4, 3, 3] : List ℝ) = ([8, 5, 4, 3, 3] : List ℕ).map Nat.cast := by simp
  rw [heq, listSubsums_map_natCast]

private lemma listSubsums_b20_eq :
    listSubsums [7, 6, 5, 4, 1] = (listSubsumsNat [7, 6, 5, 4, 1]).toFinset.image (Nat.cast : ℕ → ℝ) := by
  have heq : ([7, 6, 5, 4, 1] : List ℝ) = ([7, 6, 5, 4, 1] : List ℕ).map Nat.cast := by simp
  rw [heq, listSubsums_map_natCast]

private lemma listSubsumsNat_a20_cases :
    ∀ n ∈ listSubsumsNat [8, 5, 4, 3, 3], n = 0 ∨ n = 3 ∨ 4 ≤ n := by decide

private lemma listSubsumsNat_a20_range :
    ∀ k : Fin 18, k.1 + 3 ∈ listSubsumsNat [8, 5, 4, 3, 3] := by decide

private lemma listSubsumsNat_a20_ends :
    0 ∈ listSubsumsNat [8, 5, 4, 3, 3] ∧ 3 ∈ listSubsumsNat [8, 5, 4, 3, 3] ∧
    23 ∈ listSubsumsNat [8, 5, 4, 3, 3] := by decide

private lemma listSubsumsNat_b20_cases :
    ∀ n ∈ listSubsumsNat [7, 6, 5, 4, 1], n = 0 ∨ n = 1 ∨ n = 4 ∨ 5 ≤ n := by decide

private lemma listSubsumsNat_b20_range :
    ∀ k : Fin 16, k.1 + 4 ∈ listSubsumsNat [7, 6, 5, 4, 1] := by decide

private lemma listSubsumsNat_b20_ends :
    0 ∈ listSubsumsNat [7, 6, 5, 4, 1] ∧ 1 ∈ listSubsumsNat [7, 6, 5, 4, 1] ∧
    4 ∈ listSubsumsNat [7, 6, 5, 4, 1] ∧ 22 ∈ listSubsumsNat [7, 6, 5, 4, 1] ∧
    23 ∈ listSubsumsNat [7, 6, 5, 4, 1] := by decide

private lemma I1_subset_K20_1 : Icc (27 / 8 : ℝ) (45 / 2) ⊆ achievementSet a20_0 := by
  have hk_nn : ∀ a ∈ ([8, 5, 4, 3, 3] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine invariant_interval_subset (List.cons_ne_nil _ _) hk_nn (by norm_num) (by norm_num) ?_ ?_
  · intro x hx; exact ⟨by linarith [hx.1], by simp only [List.sum_cons, List.sum_nil]; linarith [hx.2]⟩
  · intro x hx
    set s := min ⌊x - 3 / 8⌋₊ 20
    have hge3 : 3 ≤ ⌊x - 3 / 8⌋₊ := by
      rw [Nat.le_floor_iff (by linarith [hx.1])]; linarith [hx.1]
    have hs3 : 3 ≤ s := le_min hge3 (by omega)
    have hs20 : s ≤ 20 := min_le_right _ _
    have hs_mem : (s : ℝ) ∈ listSubsums [8, 5, 4, 3, 3] := by
      rw [listSubsums_a20_eq]
      refine Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr ?_, rfl⟩
      have := listSubsumsNat_a20_range ⟨s - 3, by omega⟩
      have heq : s - 3 + 3 = s := by omega
      simpa [heq] using this
    refine ifsStep_Icc_mem (by norm_num) hs_mem ?_ ?_
    · have hs_le : (s : ℝ) ≤ x - 3 / 8 :=
        le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by linarith [hx.1]))
      linarith
    · by_cases hfl : ⌊x - 3 / 8⌋₊ ≤ 20
      · have hs_eq : s = ⌊x - 3 / 8⌋₊ := min_eq_left hfl
        have hlt : x - 3 / 8 < (s : ℝ) + 1 := by rw [hs_eq]; exact Nat.lt_floor_add_one _
        linarith
      · have hs_eq : s = 20 := min_eq_right (le_of_not_ge hfl)
        rw [hs_eq]; norm_num; linarith [hx.2]

private lemma I2_subset_K20_2 : Icc (9 / 2 : ℝ) (171 / 8) ⊆ achievementSet b20_0 := by
  have hk_nn : ∀ a ∈ ([7, 6, 5, 4, 1] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine invariant_interval_subset (List.cons_ne_nil _ _) hk_nn (by norm_num) (by norm_num) ?_ ?_
  · intro x hx; exact ⟨by linarith [hx.1], by simp only [List.sum_cons, List.sum_nil]; linarith [hx.2]⟩
  · intro x hx
    set s := min ⌊x - 1 / 2⌋₊ 19
    have hge4 : 4 ≤ ⌊x - 1 / 2⌋₊ := by
      rw [Nat.le_floor_iff (by linarith [hx.1])]; linarith [hx.1]
    have hs4 : 4 ≤ s := le_min hge4 (by omega)
    have hs19 : s ≤ 19 := min_le_right _ _
    have hs_mem : (s : ℝ) ∈ listSubsums [7, 6, 5, 4, 1] := by
      rw [listSubsums_b20_eq]
      refine Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr ?_, rfl⟩
      have := listSubsumsNat_b20_range ⟨s - 4, by omega⟩
      have heq : s - 4 + 4 = s := by omega
      simpa [heq] using this
    refine ifsStep_Icc_mem (by norm_num) hs_mem ?_ ?_
    · have hs_le : (s : ℝ) ≤ x - 1 / 2 :=
        le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by linarith [hx.1]))
      linarith
    · by_cases hfl : ⌊x - 1 / 2⌋₊ ≤ 19
      · have hs_eq : s = ⌊x - 1 / 2⌋₊ := min_eq_left hfl
        have hlt : x - 1 / 2 < (s : ℝ) + 1 := by rw [hs_eq]; exact Nat.lt_floor_add_one _
        linarith
      · have hs_eq : s = 19 := min_eq_right (le_of_not_ge hfl)
        rw [hs_eq]; norm_num; linarith [hx.2]

/-- **Theorem (Problem 20, `j ≥ 0` scaling):**
`E(8, 5, 4, 3, 3; 1/9)_{j ≥ 0} ∪ E(7, 6, 5, 4, 1; 1/9)_{j ≥ 0} = [0, 207/8]`. -/
theorem problem20_union_eq_Icc0 :
    achievementSet a20_0 ∪ achievementSet b20_0 = Icc 0 (207 / 8) := by
  have ha_nn : ∀ a ∈ ([8, 5, 4, 3, 3] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hb_nn : ∀ a ∈ ([7, 6, 5, 4, 1] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hr_a : ([8, 5, 4, 3, 3] : List ℝ).sum / (1 - (1 / 9 : ℝ)) = 207 / 8 := by norm_num
  have hr_b : ([7, 6, 5, 4, 1] : List ℝ).sum / (1 - (1 / 9 : ℝ)) = 207 / 8 := by norm_num
  set A := fun n => (ifsStep (listSubsums [8, 5, 4, 3, 3]) (1 / 9))^[n] (Icc 0 (207 / 8))
  set B := fun n => (ifsStep (listSubsums [7, 6, 5, 4, 1]) (1 / 9))^[n] (Icc 0 (207 / 8))
  have hK1 : achievementSet a20_0 = ⋂ n, A n := by
    rw [a20_0, multigeometric_eq_iInter (List.cons_ne_nil _ _) ha_nn (by norm_num) (by norm_num), hr_a]
  have hK2 : achievementSet b20_0 = ⋂ n, B n := by
    rw [b20_0, multigeometric_eq_iInter (List.cons_ne_nil _ _) hb_nn (by norm_num) (by norm_num), hr_b]
  have hA_anti : Antitone A := by
    have := ifsStep_iterate_anti ha_nn (q := 1 / 9) (by norm_num) (by norm_num)
    rwa [hr_a] at this
  have hB_anti : Antitone B := by
    have := ifsStep_iterate_anti hb_nn (q := 1 / 9) (by norm_num) (by norm_num)
    rwa [hr_b] at this
  have hI1_A : ∀ n, Icc (27 / 8 : ℝ) (45 / 2) ⊆ A n := by
    intro n x hx
    have hmem := I1_subset_K20_1 hx
    rw [hK1] at hmem
    exact mem_iInter.mp hmem n
  have hI2_B : ∀ n, Icc (9 / 2 : ℝ) (171 / 8) ⊆ B n := by
    intro n x hx
    have hmem := I2_subset_K20_2 hx
    rw [hK2] at hmem
    exact mem_iInter.mp hmem n
  have h0a : (0 : ℝ) ∈ listSubsums [8, 5, 4, 3, 3] := by
    rw [listSubsums_a20_eq]; exact Finset.mem_image.mpr ⟨0, List.mem_toFinset.mpr listSubsumsNat_a20_ends.1, by simp⟩
  have h23a : (23 : ℝ) ∈ listSubsums [8, 5, 4, 3, 3] := by
    rw [listSubsums_a20_eq]; exact Finset.mem_image.mpr ⟨23, List.mem_toFinset.mpr listSubsumsNat_a20_ends.2.2, by norm_num⟩
  have h0b : (0 : ℝ) ∈ listSubsums [7, 6, 5, 4, 1] := by
    rw [listSubsums_b20_eq]; exact Finset.mem_image.mpr ⟨0, List.mem_toFinset.mpr listSubsumsNat_b20_ends.1, by simp⟩
  have h1b : (1 : ℝ) ∈ listSubsums [7, 6, 5, 4, 1] := by
    rw [listSubsums_b20_eq]; exact Finset.mem_image.mpr ⟨1, List.mem_toFinset.mpr listSubsumsNat_b20_ends.2.1, by norm_num⟩
  have h22b : (22 : ℝ) ∈ listSubsums [7, 6, 5, 4, 1] := by
    rw [listSubsums_b20_eq]; exact Finset.mem_image.mpr ⟨22, List.mem_toFinset.mpr listSubsumsNat_b20_ends.2.2.2.1, by norm_num⟩
  have h23b : (23 : ℝ) ∈ listSubsums [7, 6, 5, 4, 1] := by
    rw [listSubsums_b20_eq]; exact Finset.mem_image.mpr ⟨23, List.mem_toFinset.mpr listSubsumsNat_b20_ends.2.2.2.2, by norm_num⟩
  have hcover : ∀ n : ℕ, Icc (0 : ℝ) (207 / 8) ⊆ A n ∪ B n := by
    intro n
    induction n with
    | zero =>
      intro x hx; exact Or.inl hx
    | succ n ih =>
      intro x hx
      by_cases h1 : x ≤ 23 / 8
      · rcases ih (show 9 * x ∈ Icc (0 : ℝ) (207 / 8) from ⟨by linarith [hx.1], by linarith⟩) with hA | hB
        · left
          rw [show A (n + 1) = ifsStep (listSubsums [8, 5, 4, 3, 3]) (1 / 9) (A n) from
            Function.iterate_succ_apply' _ _ _]
          exact mem_iUnion₂.mpr ⟨0, h0a, 9 * x, hA, by ring⟩
        · right
          rw [show B (n + 1) = ifsStep (listSubsums [7, 6, 5, 4, 1]) (1 / 9) (B n) from
            Function.iterate_succ_apply' _ _ _]
          exact mem_iUnion₂.mpr ⟨0, h0b, 9 * x, hB, by ring⟩
      · by_cases h2 : x ≤ 27 / 8
        · right
          rw [show B (n + 1) = ifsStep (listSubsums [7, 6, 5, 4, 1]) (1 / 9) (B n) from
            Function.iterate_succ_apply' _ _ _]
          exact mem_iUnion₂.mpr ⟨1, h1b, 9 * (x - 1), hI2_B n ⟨by linarith, by linarith⟩, by ring⟩
        · by_cases h3 : x ≤ 45 / 2
          · exact Or.inl (hI1_A (n + 1) ⟨le_of_not_ge h2, h3⟩)
          · by_cases h4 : x ≤ 195 / 8
            · right
              rw [show B (n + 1) = ifsStep (listSubsums [7, 6, 5, 4, 1]) (1 / 9) (B n) from
                Function.iterate_succ_apply' _ _ _]
              exact mem_iUnion₂.mpr ⟨22, h22b, 9 * (x - 22), hI2_B n ⟨by linarith, by linarith⟩, by ring⟩
            · rcases ih (show 9 * (x - 23) ∈ Icc (0 : ℝ) (207 / 8) from ⟨by linarith, by linarith [hx.2]⟩) with hA | hB
              · left
                rw [show A (n + 1) = ifsStep (listSubsums [8, 5, 4, 3, 3]) (1 / 9) (A n) from
                  Function.iterate_succ_apply' _ _ _]
                exact mem_iUnion₂.mpr ⟨23, h23a, 9 * (x - 23), hA, by ring⟩
              · right
                rw [show B (n + 1) = ifsStep (listSubsums [7, 6, 5, 4, 1]) (1 / 9) (B n) from
                  Function.iterate_succ_apply' _ _ _]
                exact mem_iUnion₂.mpr ⟨23, h23b, 9 * (x - 23), hB, by ring⟩
  ext x
  constructor
  · rintro (hx | hx)
    · rw [hK1] at hx; exact mem_iInter.mp hx 0
    · rw [hK2] at hx; exact mem_iInter.mp hx 0
  · intro hx
    by_contra hnot
    rw [mem_union, not_or] at hnot
    rcases hnot with ⟨h1, h2⟩
    rw [hK1, mem_iInter] at h1
    rw [hK2, mem_iInter] at h2
    push Not at h1 h2
    rcases h1 with ⟨n1, hn1⟩
    rcases h2 with ⟨n2, hn2⟩
    rcases hcover (max n1 n2) hx with hA | hB
    · exact hn1 (hA_anti (le_max_left n1 n2) hA)
    · exact hn2 (hB_anti (le_max_right n1 n2) hB)

/-- **Theorem (Problem 20, `GPW5.tex` `j ≥ 1` scaling):**
`E(8, 5, 4, 3, 3; 1/9) ∪ E(7, 6, 5, 4, 1; 1/9) = [0, 23/8]`. -/
theorem problem20_union_eq_Icc :
    achievementSet a20 ∪ achievementSet b20 = Icc 0 (23 / 8) := by
  have ha : a20 = fun n => (1 / 9 : ℝ) * a20_0 n := funext (multigeometricSeq_eq_mul (1 / 9))
  have hb : b20 = fun n => (1 / 9 : ℝ) * b20_0 n := funext (multigeometricSeq_eq_mul (1 / 9))
  rw [ha, hb, achievementSet_mul_left (by norm_num), achievementSet_mul_left (by norm_num),
      ← image_union, problem20_union_eq_Icc0]
  ext x
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; exact ⟨9 * x, ⟨by linarith, by linarith⟩, by ring⟩

private lemma K20_1_isCantorval : IsCantorval (achievementSet a20_0) := by
  set K := achievementSet a20_0
  have ha_nn : ∀ a ∈ ([8, 5, 4, 3, 3] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hsum : Summable a20_0 := multigeometricSeq0_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
  have htsum : (∑' n, a20_0 n) = 207 / 8 := by
    have := multigeometricSeq0_tsum (k := ([8, 5, 4, 3, 3] : List ℝ)) (q := 1 / 9)
      (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have hK_sub : K ⊆ Icc 0 (207 / 8) := by
    rw [← htsum]; exact achievementSet_subset_Icc (multigeometricSeq0_nonneg ha_nn (by norm_num)) hsum
  have h0K : (0 : ℝ) ∈ K := achievementSet_zero_mem a20_0
  have hr0K : (207 / 8 : ℝ) ∈ K := htsum ▸ achievementSet_tsum_mem hsum
  have hsymm : ∀ x, x ∈ K ↔ 207 / 8 - x ∈ K := fun x => htsum ▸ achievementSet_symm hsum
  have hfp : K = ifsStep (listSubsums [8, 5, 4, 3, 3]) (1 / 9) K :=
    multigeometric_fixed_point (List.cons_ne_nil _ _) (by norm_num)
  have h0_mem : (0 : ℝ) ∈ listSubsums [8, 5, 4, 3, 3] := by
    rw [listSubsums_a20_eq]; exact Finset.mem_image.mpr ⟨0, List.mem_toFinset.mpr listSubsumsNat_a20_ends.1, by simp⟩
  have h3_mem : (3 : ℝ) ∈ listSubsums [8, 5, 4, 3, 3] := by
    rw [listSubsums_a20_eq]; exact Finset.mem_image.mpr ⟨3, List.mem_toFinset.mpr listSubsumsNat_a20_ends.2.1, by norm_num⟩
  have hs_cases : ∀ s ∈ listSubsums [8, 5, 4, 3, 3], s = 0 ∨ s = 3 ∨ 4 ≤ s := by
    intro s hs
    rw [listSubsums_a20_eq] at hs
    rcases Finset.mem_image.mp hs with ⟨m, hm, rfl⟩
    rcases listSubsumsNat_a20_cases m (List.mem_toFinset.mp hm) with rfl | rfl | h4
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (by exact_mod_cast h4))
  have hloc0 : ∀ x ∈ Icc 0 (23 / 8), x ∈ K ↔ (x - 0) / (1 / 9 : ℝ) ∈ K := by
    intro x hx
    constructor
    · intro hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | h4
      · have heq : (0 + (1 / 9 : ℝ) * t - 0) / (1 / 9 : ℝ) = t := by ring
        rwa [heq]
      · linarith [(hK_sub ht).1, hx.2]
      · linarith [(hK_sub ht).1, hx.2]
    · intro htK
      rw [hfp]; exact mem_iUnion₂.mpr ⟨0, h0_mem, (x - 0) / (1 / 9 : ℝ), htK, by ring⟩
  have hloc3 : ∀ x ∈ Icc 3 (27 / 8), x ∈ K ↔ (x - 3) / (1 / 9 : ℝ) ∈ K := by
    intro x hx
    constructor
    · intro hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | h4
      · linarith [(hK_sub ht).2, hx.1]
      · have heq : (3 + (1 / 9 : ℝ) * t - 3) / (1 / 9 : ℝ) = t := by ring
        rwa [heq]
      · linarith [(hK_sub ht).1, hx.2]
    · intro htK
      rw [hfp]; exact mem_iUnion₂.mpr ⟨3, h3_mem, (x - 3) / (1 / 9 : ℝ), htK, by ring⟩
  have hgap0 : IsBoundedGap K (23 / 8) 3 := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rw [hfp]; exact mem_iUnion₂.mpr ⟨0, h0_mem, 207 / 8, hr0K, by norm_num⟩
    · rw [hfp]; exact mem_iUnion₂.mpr ⟨3, h3_mem, 0, h0K, by norm_num⟩
    · intro x hx hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | h4 <;> linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
  have hR0 : RightAccum K 0 := by
    refine rightAccum_zero_of_local_scale (q := 1 / 9) (δ := 23 / 8)
      (by norm_num) (by norm_num) (by norm_num) (fun x hx => by simpa using hloc0 x hx) ?_ ?_
    · refine ⟨23 / 72, 1 / 3, ?_, by norm_num, by norm_num⟩
      refine ⟨by norm_num, (hloc0 _ (by constructor <;> norm_num)).mpr (by norm_num; exact hgap0.2.1),
              (hloc0 _ (by constructor <;> norm_num)).mpr (by norm_num; exact hgap0.2.2.1), ?_⟩
      intro x hx hxK
      have hx' := (hloc0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).mp hxK
      exact hgap0.2.2.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx'
    · refine ⟨3 / 8, 5 / 2, by norm_num, ?_, by norm_num, by norm_num⟩
      intro x hx
      rw [hfp]
      exact mem_iUnion₂.mpr ⟨0, h0_mem, 9 * x, I1_subset_K20_1 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
  have hLr0 : LeftAccum K (207 / 8) :=
    leftAccum_of_rightAccum_symm hsymm (a := 207 / 8) (by norm_num; exact hR0)
  have hL_23 : LeftAccum K (23 / 8) :=
    local_affine_leftAccum (by norm_num) hloc0 (by norm_num) le_rfl (by norm_num; exact hLr0)
  have hR_3 : RightAccum K 3 :=
    local_affine_rightAccum (by norm_num) hloc3 le_rfl (by norm_num) (by norm_num; exact hR0)
  have hnot_27 : ∀ a, ¬ IsBoundedGap K a (27 / 8) := by
    have hpts : ∀ m : ℕ, (27 / 8 : ℝ) - (3 / 8 : ℝ) * (1 / 9 : ℝ) ^ m ∈ K := by
      intro m
      induction m with
      | zero => norm_num; exact hgap0.2.2.1
      | succ m ih =>
        rw [hfp]
        refine mem_iUnion₂.mpr ⟨3, h3_mem, (27 / 8 : ℝ) - (3 / 8 : ℝ) * (1 / 9 : ℝ) ^ m, ih, ?_⟩
        rw [pow_succ']; ring
    intro a hab
    have htend : Tendsto (fun m : ℕ => (3 / 8 : ℝ) * (1 / 9 : ℝ) ^ m) atTop (nhds ((3 / 8 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases (Metric.tendsto_atTop.mp htend) (27 / 8 - a) (sub_pos.mpr hab.1) with ⟨M, hM⟩
    have hlt : (3 / 8 : ℝ) * (1 / 9 : ℝ) ^ M < 27 / 8 - a := by
      have := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hp : (27 / 8 : ℝ) - (3 / 8 : ℝ) * (1 / 9 : ℝ) ^ M ∈ Ioo a (27 / 8) :=
      ⟨by linarith, by linarith [show (0 : ℝ) < (3 / 8 : ℝ) * (1 / 9 : ℝ) ^ M by positivity]⟩
    exact hab.2.2.2 hp (hpts M)
  have hgap_all : ∀ n : ℕ, ∀ a b, IsBoundedGap K a b →
      (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ n < b - a → LeftAccum K a ∧ RightAccum K b := by
    intro n
    induction n with
    | zero =>
      intro a b hab hlen
      norm_num at hlen; linarith [(hK_sub hab.2.1).1, (hK_sub hab.2.2.1).2]
    | succ n ih =>
      intro a b hab hlen
      have hleft_case : ∀ a b, IsBoundedGap K a b →
          (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ (n + 1) < b - a → b ≤ 27 / 8 →
          LeftAccum K a ∧ RightAccum K b := by
        intro a b hab hlen hb_le
        by_cases h1 : b ≤ 23 / 8
        · have ha0 : 0 < a := by
            by_contra h; have ha_eq : a = 0 := le_antisymm (not_lt.mp h) (hK_sub hab.2.1).1
            subst ha_eq; exact gap_left_ne_of_rightAccum hab hR0
          have hb1 : b < 23 / 8 := by
            by_contra h; have hb_eq : b = 23 / 8 := le_antisymm h1 (not_lt.mp h)
            subst hb_eq; exact gap_right_ne_of_leftAccum hab hL_23
          have hab' := local_affine_gap_pullback (by norm_num) hloc0 hab (hK_sub hab.2.1).1 h1
          have hlen' : (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ n <
              (b - 0) / (1 / 9 : ℝ) - (a - 0) / (1 / 9 : ℝ) := by rw [pow_succ'] at hlen; linarith
          rcases ih _ _ hab' hlen' with ⟨hLa, hRb⟩
          exact ⟨local_affine_leftAccum (by norm_num) hloc0 ha0 (le_trans hab.1.le h1) hLa,
                 local_affine_rightAccum (by norm_num) hloc0 (le_trans (hK_sub hab.2.1).1 hab.1.le) hb1 hRb⟩
        · by_cases h2 : 3 ≤ a
          · have ha1 : 3 < a := by
              by_contra h; have ha_eq : a = 3 := le_antisymm (not_lt.mp h) h2
              subst ha_eq; exact gap_left_ne_of_rightAccum hab hR_3
            have hb1 : b < 27 / 8 := by
              by_contra h; have hb_eq : b = 27 / 8 := le_antisymm hb_le (not_lt.mp h)
              subst hb_eq; exact hnot_27 a hab
            have hab' := local_affine_gap_pullback (by norm_num) hloc3 hab h2 hb_le
            have hlen' : (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ n <
                (b - 3) / (1 / 9 : ℝ) - (a - 3) / (1 / 9 : ℝ) := by rw [pow_succ'] at hlen; linarith
            rcases ih _ _ hab' hlen' with ⟨hLa, hRb⟩
            exact ⟨local_affine_leftAccum (by norm_num) hloc3 ha1 (le_trans hab.1.le hb_le) hLa,
                   local_affine_rightAccum (by norm_num) hloc3 (le_trans h2 hab.1.le) hb1 hRb⟩
          · have ha_le : a ≤ 23 / 8 := by
              by_contra hgt; exact hgap0.2.2.2 ⟨not_le.mp hgt, not_le.mp h2⟩ hab.2.1
            have hb_ge : 3 ≤ b := by
              by_contra hlt; exact hgap0.2.2.2 ⟨not_le.mp h1, not_le.mp hlt⟩ hab.2.2.1
            have ha_eq : a = 23 / 8 := by
              by_contra hne; exact hab.2.2.2 ⟨lt_of_le_of_ne ha_le hne, not_le.mp h1⟩ hgap0.2.1
            have hb_eq : b = 3 := by
              by_contra hne; exact hab.2.2.2 ⟨not_le.mp h2, lt_of_le_of_ne hb_ge (Ne.symm hne)⟩ hgap0.2.2.1
            subst ha_eq; subst hb_eq
            exact ⟨hL_23, hR_3⟩
      rcases gap_disjoint_Icc hab (by norm_num) I1_subset_K20_1 with hb_le | ha_ge
      · exact hleft_case a b hab hlen hb_le
      · have hab_s := isBoundedGap_symm hsymm hab
        have hlen_s : (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ (n + 1) <
            (207 / 8 - a) - (207 / 8 - b) := by linarith
        rcases hleft_case _ _ hab_s hlen_s (by linarith) with ⟨hL, hR⟩
        exact ⟨leftAccum_of_rightAccum_symm hsymm hR, rightAccum_of_leftAccum_symm hsymm hL⟩
  refine ⟨achievementSet_isCompact hsum, ⟨0, h0K⟩, ⟨10, ?_⟩, ⟨23 / 8, 3, hgap0⟩, ?_, ?_, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (27 / 8 : ℝ) < 10) (by norm_num : (10 : ℝ) < 45 / 2))
      (Ioo_subset_Icc_self.trans I1_subset_K20_1)
  · rwa [sInf_eq_zero_of_subset_Icc h0K hK_sub]
  · rwa [sSup_eq_r0_of_subset_Icc hr0K hK_sub]
  · intro a b hab
    have htend : Tendsto (fun n : ℕ => (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ n) atTop (nhds ((207 / 8 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases (Metric.tendsto_atTop.mp htend) (b - a) (sub_pos.mpr hab.1) with ⟨N, hN⟩
    have hlt : (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ N < b - a := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    exact hgap_all N a b hab hlt

private lemma K20_2_isCantorval : IsCantorval (achievementSet b20_0) := by
  set K := achievementSet b20_0
  have hb_nn : ∀ a ∈ ([7, 6, 5, 4, 1] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hsum : Summable b20_0 := multigeometricSeq0_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
  have htsum : (∑' n, b20_0 n) = 207 / 8 := by
    have := multigeometricSeq0_tsum (k := ([7, 6, 5, 4, 1] : List ℝ)) (q := 1 / 9)
      (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have hK_sub : K ⊆ Icc 0 (207 / 8) := by
    rw [← htsum]; exact achievementSet_subset_Icc (multigeometricSeq0_nonneg hb_nn (by norm_num)) hsum
  have h0K : (0 : ℝ) ∈ K := achievementSet_zero_mem b20_0
  have hr0K : (207 / 8 : ℝ) ∈ K := htsum ▸ achievementSet_tsum_mem hsum
  have hsymm : ∀ x, x ∈ K ↔ 207 / 8 - x ∈ K := fun x => htsum ▸ achievementSet_symm hsum
  have hfp : K = ifsStep (listSubsums [7, 6, 5, 4, 1]) (1 / 9) K :=
    multigeometric_fixed_point (List.cons_ne_nil _ _) (by norm_num)
  have h0_mem : (0 : ℝ) ∈ listSubsums [7, 6, 5, 4, 1] := by
    rw [listSubsums_b20_eq]; exact Finset.mem_image.mpr ⟨0, List.mem_toFinset.mpr listSubsumsNat_b20_ends.1, by simp⟩
  have h1_mem : (1 : ℝ) ∈ listSubsums [7, 6, 5, 4, 1] := by
    rw [listSubsums_b20_eq]; exact Finset.mem_image.mpr ⟨1, List.mem_toFinset.mpr listSubsumsNat_b20_ends.2.1, by norm_num⟩
  have h4_mem : (4 : ℝ) ∈ listSubsums [7, 6, 5, 4, 1] := by
    rw [listSubsums_b20_eq]; exact Finset.mem_image.mpr ⟨4, List.mem_toFinset.mpr listSubsumsNat_b20_ends.2.2.1, by norm_num⟩
  have hs_cases : ∀ s ∈ listSubsums [7, 6, 5, 4, 1], s = 0 ∨ s = 1 ∨ s = 4 ∨ 5 ≤ s := by
    intro s hs
    rw [listSubsums_b20_eq] at hs
    rcases Finset.mem_image.mp hs with ⟨m, hm, rfl⟩
    rcases listSubsumsNat_b20_cases m (List.mem_toFinset.mp hm) with rfl | rfl | rfl | h5
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (Or.inl (by norm_num)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h5)))
  have hI_mid : Icc (1 / 2 : ℝ) (27 / 8) ⊆ K := by
    intro x hx
    rw [hfp]
    by_cases hle : x ≤ 19 / 8
    · exact mem_iUnion₂.mpr ⟨0, h0_mem, 9 * x, I2_subset_K20_2 ⟨by linarith [hx.1], by linarith⟩, by ring⟩
    · exact mem_iUnion₂.mpr ⟨1, h1_mem, 9 * (x - 1), I2_subset_K20_2 ⟨by linarith, by linarith [hx.2]⟩, by ring⟩
  have hloc0 : ∀ x ∈ Icc 0 (1 / 2), x ∈ K ↔ (x - 0) / (1 / 9 : ℝ) ∈ K := by
    intro x hx
    constructor
    · intro hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | rfl | h5
      · have heq : (0 + (1 / 9 : ℝ) * t - 0) / (1 / 9 : ℝ) = t := by ring
        rwa [heq]
      · linarith [(hK_sub ht).1, hx.2]
      · linarith [(hK_sub ht).1, hx.2]
      · linarith [(hK_sub ht).1, hx.2]
    · intro htK
      rw [hfp]; exact mem_iUnion₂.mpr ⟨0, h0_mem, (x - 0) / (1 / 9 : ℝ), htK, by ring⟩
  have hloc1 : ∀ x ∈ Icc (27 / 8) (31 / 8), x ∈ K ↔ (x - 1) / (1 / 9 : ℝ) ∈ K := by
    intro x hx
    constructor
    · intro hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | rfl | h5
      · linarith [(hK_sub ht).2, hx.1]
      · have heq : (1 + (1 / 9 : ℝ) * t - 1) / (1 / 9 : ℝ) = t := by ring
        rwa [heq]
      · linarith [(hK_sub ht).1, hx.2]
      · linarith [(hK_sub ht).1, hx.2]
    · intro htK
      rw [hfp]; exact mem_iUnion₂.mpr ⟨1, h1_mem, (x - 1) / (1 / 9 : ℝ), htK, by ring⟩
  have hloc4 : ∀ x ∈ Icc 4 (9 / 2), x ∈ K ↔ (x - 4) / (1 / 9 : ℝ) ∈ K := by
    intro x hx
    constructor
    · intro hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | rfl | h5
      · linarith [(hK_sub ht).2, hx.1]
      · linarith [(hK_sub ht).2, hx.1]
      · have heq : (4 + (1 / 9 : ℝ) * t - 4) / (1 / 9 : ℝ) = t := by ring
        rwa [heq]
      · linarith [(hK_sub ht).1, hx.2]
    · intro htK
      rw [hfp]; exact mem_iUnion₂.mpr ⟨4, h4_mem, (x - 4) / (1 / 9 : ℝ), htK, by ring⟩
  have hgap0 : IsBoundedGap K (31 / 8) 4 := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rw [hfp]; exact mem_iUnion₂.mpr ⟨1, h1_mem, 207 / 8, hr0K, by norm_num⟩
    · rw [hfp]; exact mem_iUnion₂.mpr ⟨4, h4_mem, 0, h0K, by norm_num⟩
    · intro x hx hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | rfl | h5 <;> linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
  have hR0 : RightAccum K 0 := by
    refine rightAccum_zero_of_local_scale (q := 1 / 9) (δ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (fun x hx => by simpa using hloc0 x hx) ?_ ?_
    · refine ⟨31 / 72, 4 / 9, ?_, by norm_num, by norm_num⟩
      refine ⟨by norm_num, (hloc0 _ (by constructor <;> norm_num)).mpr (by norm_num; exact hgap0.2.1),
              (hloc0 _ (by constructor <;> norm_num)).mpr (by norm_num; exact hgap0.2.2.1), ?_⟩
      intro x hx hxK
      have hx' := (hloc0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).mp hxK
      exact hgap0.2.2.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx'
    · refine ⟨1 / 18, 19 / 72, by norm_num, ?_, by norm_num, by norm_num⟩
      intro x hx
      rw [hloc0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      exact hI_mid ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hLr0 : LeftAccum K (207 / 8) :=
    leftAccum_of_rightAccum_symm hsymm (a := 207 / 8) (by norm_num; exact hR0)
  have hL_31 : LeftAccum K (31 / 8) :=
    local_affine_leftAccum (by norm_num) hloc1 (by norm_num) le_rfl (by norm_num; exact hLr0)
  have hR_4 : RightAccum K 4 :=
    local_affine_rightAccum (by norm_num) hloc4 le_rfl (by norm_num) (by norm_num; exact hR0)
  have hnot_92 : ∀ a, ¬ IsBoundedGap K a (9 / 2) := by
    have hpts : ∀ m : ℕ, (9 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ m ∈ K := by
      intro m
      induction m with
      | zero => norm_num; exact hgap0.2.2.1
      | succ m ih =>
        rw [hfp]
        refine mem_iUnion₂.mpr ⟨4, h4_mem, (9 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ m, ih, ?_⟩
        rw [pow_succ']; ring
    intro a hab
    have htend : Tendsto (fun m : ℕ => (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ m) atTop (nhds ((1 / 2 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases (Metric.tendsto_atTop.mp htend) (9 / 2 - a) (sub_pos.mpr hab.1) with ⟨M, hM⟩
    have hlt : (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ M < 9 / 2 - a := by
      have := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hp : (9 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ M ∈ Ioo a (9 / 2) :=
      ⟨by linarith, by linarith [show (0 : ℝ) < (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ M by positivity]⟩
    exact hab.2.2.2 hp (hpts M)
  have hnot_12 : ∀ a, ¬ IsBoundedGap K a (1 / 2) := by
    intro a hab
    have ha0 : 0 ≤ a := (hK_sub hab.2.1).1
    have hab' := local_affine_gap_pullback (by norm_num) hloc0 hab ha0 le_rfl
    have heq1 : (a - 0) / (1 / 9 : ℝ) = 9 * a := by ring
    have heq2 : ((1 / 2 : ℝ) - 0) / (1 / 9 : ℝ) = 9 / 2 := by norm_num
    rw [heq1, heq2] at hab'
    exact hnot_92 (9 * a) hab'
  have hnot_278 : ∀ b, ¬ IsBoundedGap K (27 / 8) b := by
    intro b hab
    have hb_le : b ≤ 31 / 8 := by
      by_contra hgt
      exact hab.2.2.2 ⟨by norm_num, not_le.mp hgt⟩ hgap0.2.1
    have hab' := local_affine_gap_pullback (by norm_num) hloc1 hab le_rfl hb_le
    have hab_s := isBoundedGap_symm hsymm hab'
    have heq : (207 / 8 : ℝ) - (27 / 8 - 1) / (1 / 9 : ℝ) = 9 / 2 := by norm_num
    rw [heq] at hab_s
    exact hnot_92 _ hab_s
  have hgap_all : ∀ n : ℕ, ∀ a b, IsBoundedGap K a b →
      (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ n < b - a → LeftAccum K a ∧ RightAccum K b := by
    intro n
    induction n with
    | zero =>
      intro a b hab hlen
      norm_num at hlen; linarith [(hK_sub hab.2.1).1, (hK_sub hab.2.2.1).2]
    | succ n ih =>
      intro a b hab hlen
      have hleft_case : ∀ a b, IsBoundedGap K a b →
          (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ (n + 1) < b - a → b ≤ 9 / 2 →
          LeftAccum K a ∧ RightAccum K b := by
        intro a b hab hlen hb_le
        rcases gap_disjoint_Icc hab (by norm_num) hI_mid with h_small | h_mid
        · have ha0 : 0 < a := by
            by_contra h; have ha_eq : a = 0 := le_antisymm (not_lt.mp h) (hK_sub hab.2.1).1
            subst ha_eq; exact gap_left_ne_of_rightAccum hab hR0
          have hb1 : b < 1 / 2 := by
            by_contra h; have hb_eq : b = 1 / 2 := le_antisymm h_small (not_lt.mp h)
            subst hb_eq; exact hnot_12 a hab
          have hab' := local_affine_gap_pullback (by norm_num) hloc0 hab (hK_sub hab.2.1).1 h_small
          have hlen' : (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ n <
              (b - 0) / (1 / 9 : ℝ) - (a - 0) / (1 / 9 : ℝ) := by rw [pow_succ'] at hlen; linarith
          rcases ih _ _ hab' hlen' with ⟨hLa, hRb⟩
          exact ⟨local_affine_leftAccum (by norm_num) hloc0 ha0 (le_trans hab.1.le h_small) hLa,
                 local_affine_rightAccum (by norm_num) hloc0 (le_trans (hK_sub hab.2.1).1 hab.1.le) hb1 hRb⟩
        · by_cases h1 : b ≤ 31 / 8
          · have ha1 : 27 / 8 < a := by
              by_contra h; have ha_eq : a = 27 / 8 := le_antisymm (not_lt.mp h) h_mid
              subst ha_eq; exact hnot_278 b hab
            have hb1 : b < 31 / 8 := by
              by_contra h; have hb_eq : b = 31 / 8 := le_antisymm h1 (not_lt.mp h)
              subst hb_eq; exact gap_right_ne_of_leftAccum hab hL_31
            have hab' := local_affine_gap_pullback (by norm_num) hloc1 hab h_mid h1
            have hlen' : (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ n <
                (b - 1) / (1 / 9 : ℝ) - (a - 1) / (1 / 9 : ℝ) := by rw [pow_succ'] at hlen; linarith
            rcases ih _ _ hab' hlen' with ⟨hLa, hRb⟩
            exact ⟨local_affine_leftAccum (by norm_num) hloc1 ha1 (le_trans hab.1.le h1) hLa,
                   local_affine_rightAccum (by norm_num) hloc1 (le_trans h_mid hab.1.le) hb1 hRb⟩
          · by_cases h2 : 4 ≤ a
            · have ha1 : 4 < a := by
                by_contra h; have ha_eq : a = 4 := le_antisymm (not_lt.mp h) h2
                subst ha_eq; exact gap_left_ne_of_rightAccum hab hR_4
              have hb1 : b < 9 / 2 := by
                by_contra h; have hb_eq : b = 9 / 2 := le_antisymm hb_le (not_lt.mp h)
                subst hb_eq; exact hnot_92 a hab
              have hab' := local_affine_gap_pullback (by norm_num) hloc4 hab h2 hb_le
              have hlen' : (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ n <
                  (b - 4) / (1 / 9 : ℝ) - (a - 4) / (1 / 9 : ℝ) := by rw [pow_succ'] at hlen; linarith
              rcases ih _ _ hab' hlen' with ⟨hLa, hRb⟩
              exact ⟨local_affine_leftAccum (by norm_num) hloc4 ha1 (le_trans hab.1.le hb_le) hLa,
                     local_affine_rightAccum (by norm_num) hloc4 (le_trans h2 hab.1.le) hb1 hRb⟩
            · have ha_le : a ≤ 31 / 8 := by
                by_contra hgt; exact hgap0.2.2.2 ⟨not_le.mp hgt, not_le.mp h2⟩ hab.2.1
              have hb_ge : 4 ≤ b := by
                by_contra hlt; exact hgap0.2.2.2 ⟨not_le.mp h1, not_le.mp hlt⟩ hab.2.2.1
              have ha_eq : a = 31 / 8 := by
                by_contra hne; exact hab.2.2.2 ⟨lt_of_le_of_ne ha_le hne, not_le.mp h1⟩ hgap0.2.1
              have hb_eq : b = 4 := by
                by_contra hne; exact hab.2.2.2 ⟨not_le.mp h2, lt_of_le_of_ne hb_ge (Ne.symm hne)⟩ hgap0.2.2.1
              subst ha_eq; subst hb_eq
              exact ⟨hL_31, hR_4⟩
      rcases gap_disjoint_Icc hab (by norm_num) I2_subset_K20_2 with hb_le | ha_ge
      · exact hleft_case a b hab hlen hb_le
      · have hab_s := isBoundedGap_symm hsymm hab
        have hlen_s : (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ (n + 1) <
            (207 / 8 - a) - (207 / 8 - b) := by linarith
        rcases hleft_case _ _ hab_s hlen_s (by linarith) with ⟨hL, hR⟩
        exact ⟨leftAccum_of_rightAccum_symm hsymm hR, rightAccum_of_leftAccum_symm hsymm hL⟩
  refine ⟨achievementSet_isCompact hsum, ⟨0, h0K⟩, ⟨10, ?_⟩, ⟨31 / 8, 4, hgap0⟩, ?_, ?_, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (9 / 2 : ℝ) < 10) (by norm_num : (10 : ℝ) < 171 / 8))
      (Ioo_subset_Icc_self.trans I2_subset_K20_2)
  · rwa [sInf_eq_zero_of_subset_Icc h0K hK_sub]
  · rwa [sSup_eq_r0_of_subset_Icc hr0K hK_sub]
  · intro a b hab
    have htend : Tendsto (fun n : ℕ => (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ n) atTop (nhds ((207 / 8 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases (Metric.tendsto_atTop.mp htend) (b - a) (sub_pos.mpr hab.1) with ⟨N, hN⟩
    have hlt : (207 / 8 : ℝ) * (1 / 9 : ℝ) ^ N < b - a := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    exact hgap_all N a b hab hlt

theorem problem20_E1_isCantorval : IsCantorval (achievementSet a20) := by
  have ha : a20 = fun n => (1 / 9 : ℝ) * a20_0 n := funext (multigeometricSeq_eq_mul (1 / 9))
  rw [ha, achievementSet_mul_left (by norm_num)]
  exact isCantorval_image_mul (by norm_num) K20_1_isCantorval

theorem problem20_E2_isCantorval : IsCantorval (achievementSet b20) := by
  have hb : b20 = fun n => (1 / 9 : ℝ) * b20_0 n := funext (multigeometricSeq_eq_mul (1 / 9))
  rw [hb, achievementSet_mul_left (by norm_num)]
  exact isCantorval_image_mul (by norm_num) K20_2_isCantorval

/-- **Problem 20 existence statement (affirmative resolution of `GPW5.tex` Problem 20).** -/
theorem problem20_exists_cantorvals_union_interval :
    ∃ (x y : ℕ → ℝ) (a b : ℝ), Summable x ∧ Summable y ∧ a < b ∧
      IsCantorval (achievementSet x) ∧ IsCantorval (achievementSet y) ∧
      achievementSet x ∪ achievementSet y = Icc a b :=
  ⟨a20, b20, 0, 23 / 8,
   multigeometricSeq_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num),
   multigeometricSeq_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num),
   by norm_num, problem20_E1_isCantorval, problem20_E2_isCantorval, problem20_union_eq_Icc⟩

/-! ## Section 6: Problem 19 — Non-Achievable Boundary of a Multigeometric Cantorval -/

/-- The 4-term multigeometric sequence `(6, 5, 4, 3; 1/8)` in `j ≥ 0` scaling. -/
noncomputable def a19_0 : ℕ → ℝ := multigeometricSeq0 [6, 5, 4, 3] (1 / 8)

/-- The 4-term multigeometric sequence `(6, 5, 4, 3; 1/8)` in `GPW5.tex` `j ≥ 1` scaling. -/
noncomputable def a19 : ℕ → ℝ := multigeometricSeq [6, 5, 4, 3] (1 / 8)

private lemma listSubsums_a19_eq :
    listSubsums [6, 5, 4, 3] = (listSubsumsNat [6, 5, 4, 3]).toFinset.image (Nat.cast : ℕ → ℝ) := by
  have heq : ([6, 5, 4, 3] : List ℝ) = ([6, 5, 4, 3] : List ℕ).map Nat.cast := by simp
  rw [heq, listSubsums_map_natCast]

private lemma listSubsumsNat_a19_cases :
    ∀ n ∈ listSubsumsNat [6, 5, 4, 3], n = 0 ∨ n = 3 ∨ 4 ≤ n := by decide

private lemma listSubsumsNat_a19_range :
    ∀ k : Fin 13, k.1 + 3 ∈ listSubsumsNat [6, 5, 4, 3] := by decide

private lemma listSubsumsNat_a19_ends :
    0 ∈ listSubsumsNat [6, 5, 4, 3] ∧ 3 ∈ listSubsumsNat [6, 5, 4, 3] := by decide

private lemma I19_subset_K19 : Icc (24 / 7 : ℝ) (120 / 7) ⊆ achievementSet a19_0 := by
  have hk_nn : ∀ a ∈ ([6, 5, 4, 3] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> norm_num
  refine invariant_interval_subset (List.cons_ne_nil _ _) hk_nn (by norm_num) (by norm_num) ?_ ?_
  · intro x hx; exact ⟨by linarith [hx.1], by simp only [List.sum_cons, List.sum_nil]; linarith [hx.2]⟩
  · intro x hx
    set s := min ⌊x - 3 / 7⌋₊ 15
    have hge3 : 3 ≤ ⌊x - 3 / 7⌋₊ := by
      rw [Nat.le_floor_iff (by linarith [hx.1])]; linarith [hx.1]
    have hs3 : 3 ≤ s := le_min hge3 (by omega)
    have hs15 : s ≤ 15 := min_le_right _ _
    have hs_mem : (s : ℝ) ∈ listSubsums [6, 5, 4, 3] := by
      rw [listSubsums_a19_eq]
      refine Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr ?_, rfl⟩
      have := listSubsumsNat_a19_range ⟨s - 3, by omega⟩
      have heq : s - 3 + 3 = s := by omega
      simpa [heq] using this
    refine ifsStep_Icc_mem (by norm_num) hs_mem ?_ ?_
    · have hs_le : (s : ℝ) ≤ x - 3 / 7 :=
        le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by linarith [hx.1]))
      linarith
    · by_cases hfl : ⌊x - 3 / 7⌋₊ ≤ 15
      · have hs_eq : s = ⌊x - 3 / 7⌋₊ := min_eq_left hfl
        have hlt : x - 3 / 7 < (s : ℝ) + 1 := by rw [hs_eq]; exact Nat.lt_floor_add_one _
        linarith
      · have hs_eq : s = 15 := min_eq_right (le_of_not_ge hfl)
        rw [hs_eq]; norm_num; linarith [hx.2]

private lemma K19_0_isCantorval : IsCantorval (achievementSet a19_0) := by
  set K := achievementSet a19_0
  have ha_nn : ∀ a ∈ ([6, 5, 4, 3] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> norm_num
  have hsum : Summable a19_0 := multigeometricSeq0_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
  have htsum : (∑' n, a19_0 n) = 144 / 7 := by
    have := multigeometricSeq0_tsum (k := ([6, 5, 4, 3] : List ℝ)) (q := 1 / 8)
      (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have hK_sub : K ⊆ Icc 0 (144 / 7) := by
    rw [← htsum]; exact achievementSet_subset_Icc (multigeometricSeq0_nonneg ha_nn (by norm_num)) hsum
  have h0K : (0 : ℝ) ∈ K := achievementSet_zero_mem a19_0
  have hr0K : (144 / 7 : ℝ) ∈ K := htsum ▸ achievementSet_tsum_mem hsum
  have hsymm : ∀ x, x ∈ K ↔ 144 / 7 - x ∈ K := fun x => htsum ▸ achievementSet_symm hsum
  have hfp : K = ifsStep (listSubsums [6, 5, 4, 3]) (1 / 8) K :=
    multigeometric_fixed_point (List.cons_ne_nil _ _) (by norm_num)
  have h0_mem : (0 : ℝ) ∈ listSubsums [6, 5, 4, 3] := by
    rw [listSubsums_a19_eq]; exact Finset.mem_image.mpr ⟨0, List.mem_toFinset.mpr listSubsumsNat_a19_ends.1, by simp⟩
  have h3_mem : (3 : ℝ) ∈ listSubsums [6, 5, 4, 3] := by
    rw [listSubsums_a19_eq]; exact Finset.mem_image.mpr ⟨3, List.mem_toFinset.mpr listSubsumsNat_a19_ends.2, by norm_num⟩
  have hs_cases : ∀ s ∈ listSubsums [6, 5, 4, 3], s = 0 ∨ s = 3 ∨ 4 ≤ s := by
    intro s hs
    rw [listSubsums_a19_eq] at hs
    rcases Finset.mem_image.mp hs with ⟨m, hm, rfl⟩
    rcases listSubsumsNat_a19_cases m (List.mem_toFinset.mp hm) with rfl | rfl | h4
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (by exact_mod_cast h4))
  have hloc0 : ∀ x ∈ Icc 0 (18 / 7), x ∈ K ↔ (x - 0) / (1 / 8 : ℝ) ∈ K := by
    intro x hx
    constructor
    · intro hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | h4
      · have heq : (0 + (1 / 8 : ℝ) * t - 0) / (1 / 8 : ℝ) = t := by ring
        rwa [heq]
      · linarith [(hK_sub ht).1, hx.2]
      · linarith [(hK_sub ht).1, hx.2]
    · intro htK
      rw [hfp]; exact mem_iUnion₂.mpr ⟨0, h0_mem, (x - 0) / (1 / 8 : ℝ), htK, by ring⟩
  have hloc3 : ∀ x ∈ Icc 3 (24 / 7), x ∈ K ↔ (x - 3) / (1 / 8 : ℝ) ∈ K := by
    intro x hx
    constructor
    · intro hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | h4
      · linarith [(hK_sub ht).2, hx.1]
      · have heq : (3 + (1 / 8 : ℝ) * t - 3) / (1 / 8 : ℝ) = t := by ring
        rwa [heq]
      · linarith [(hK_sub ht).1, hx.2]
    · intro htK
      rw [hfp]; exact mem_iUnion₂.mpr ⟨3, h3_mem, (x - 3) / (1 / 8 : ℝ), htK, by ring⟩
  have hgap0 : IsBoundedGap K (18 / 7) 3 := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rw [hfp]; exact mem_iUnion₂.mpr ⟨0, h0_mem, 144 / 7, hr0K, by norm_num⟩
    · rw [hfp]; exact mem_iUnion₂.mpr ⟨3, h3_mem, 0, h0K, by norm_num⟩
    · intro x hx hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | h4 <;> linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
  have hR0 : RightAccum K 0 := by
    refine rightAccum_zero_of_local_scale (q := 1 / 8) (δ := 18 / 7)
      (by norm_num) (by norm_num) (by norm_num) (fun x hx => by simpa using hloc0 x hx) ?_ ?_
    · refine ⟨9 / 28, 3 / 8, ?_, by norm_num, by norm_num⟩
      refine ⟨by norm_num, (hloc0 _ (by constructor <;> norm_num)).mpr (by norm_num; exact hgap0.2.1),
              (hloc0 _ (by constructor <;> norm_num)).mpr (by norm_num; exact hgap0.2.2.1), ?_⟩
      intro x hx hxK
      have hx' := (hloc0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).mp hxK
      exact hgap0.2.2.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx'
    · refine ⟨3 / 7, 15 / 7, by norm_num, ?_, by norm_num, by norm_num⟩
      intro x hx
      rw [hfp]
      exact mem_iUnion₂.mpr ⟨0, h0_mem, 8 * x, I19_subset_K19 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
  have hLr0 : LeftAccum K (144 / 7) :=
    leftAccum_of_rightAccum_symm hsymm (a := 144 / 7) (by norm_num; exact hR0)
  have hL_18 : LeftAccum K (18 / 7) :=
    local_affine_leftAccum (by norm_num) hloc0 (by norm_num) le_rfl (by norm_num; exact hLr0)
  have hR_3 : RightAccum K 3 :=
    local_affine_rightAccum (by norm_num) hloc3 le_rfl (by norm_num) (by norm_num; exact hR0)
  have hnot_24 : ∀ a, ¬ IsBoundedGap K a (24 / 7) := by
    have hpts : ∀ m : ℕ, (24 / 7 : ℝ) - (3 / 7 : ℝ) * (1 / 8 : ℝ) ^ m ∈ K := by
      intro m
      induction m with
      | zero => norm_num; exact hgap0.2.2.1
      | succ m ih =>
        rw [hfp]
        refine mem_iUnion₂.mpr ⟨3, h3_mem, (24 / 7 : ℝ) - (3 / 7 : ℝ) * (1 / 8 : ℝ) ^ m, ih, ?_⟩
        rw [pow_succ']; ring
    intro a hab
    have htend : Tendsto (fun m : ℕ => (3 / 7 : ℝ) * (1 / 8 : ℝ) ^ m) atTop (nhds ((3 / 7 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases (Metric.tendsto_atTop.mp htend) (24 / 7 - a) (sub_pos.mpr hab.1) with ⟨M, hM⟩
    have hlt : (3 / 7 : ℝ) * (1 / 8 : ℝ) ^ M < 24 / 7 - a := by
      have := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hp : (24 / 7 : ℝ) - (3 / 7 : ℝ) * (1 / 8 : ℝ) ^ M ∈ Ioo a (24 / 7) :=
      ⟨by linarith, by linarith [show (0 : ℝ) < (3 / 7 : ℝ) * (1 / 8 : ℝ) ^ M by positivity]⟩
    exact hab.2.2.2 hp (hpts M)
  have hgap_all : ∀ n : ℕ, ∀ a b, IsBoundedGap K a b →
      (144 / 7 : ℝ) * (1 / 8 : ℝ) ^ n < b - a → LeftAccum K a ∧ RightAccum K b := by
    intro n
    induction n with
    | zero =>
      intro a b hab hlen
      norm_num at hlen; linarith [(hK_sub hab.2.1).1, (hK_sub hab.2.2.1).2]
    | succ n ih =>
      intro a b hab hlen
      have hleft_case : ∀ a b, IsBoundedGap K a b →
          (144 / 7 : ℝ) * (1 / 8 : ℝ) ^ (n + 1) < b - a → b ≤ 24 / 7 →
          LeftAccum K a ∧ RightAccum K b := by
        intro a b hab hlen hb_le
        by_cases h1 : b ≤ 18 / 7
        · have ha0 : 0 < a := by
            by_contra h; have ha_eq : a = 0 := le_antisymm (not_lt.mp h) (hK_sub hab.2.1).1
            subst ha_eq; exact gap_left_ne_of_rightAccum hab hR0
          have hb1 : b < 18 / 7 := by
            by_contra h; have hb_eq : b = 18 / 7 := le_antisymm h1 (not_lt.mp h)
            subst hb_eq; exact gap_right_ne_of_leftAccum hab hL_18
          have hab' := local_affine_gap_pullback (by norm_num) hloc0 hab (hK_sub hab.2.1).1 h1
          have hlen' : (144 / 7 : ℝ) * (1 / 8 : ℝ) ^ n <
              (b - 0) / (1 / 8 : ℝ) - (a - 0) / (1 / 8 : ℝ) := by rw [pow_succ'] at hlen; linarith
          rcases ih _ _ hab' hlen' with ⟨hLa, hRb⟩
          exact ⟨local_affine_leftAccum (by norm_num) hloc0 ha0 (le_trans hab.1.le h1) hLa,
                 local_affine_rightAccum (by norm_num) hloc0 (le_trans (hK_sub hab.2.1).1 hab.1.le) hb1 hRb⟩
        · by_cases h2 : 3 ≤ a
          · have ha1 : 3 < a := by
              by_contra h; have ha_eq : a = 3 := le_antisymm (not_lt.mp h) h2
              subst ha_eq; exact gap_left_ne_of_rightAccum hab hR_3
            have hb1 : b < 24 / 7 := by
              by_contra h; have hb_eq : b = 24 / 7 := le_antisymm hb_le (not_lt.mp h)
              subst hb_eq; exact hnot_24 a hab
            have hab' := local_affine_gap_pullback (by norm_num) hloc3 hab h2 hb_le
            have hlen' : (144 / 7 : ℝ) * (1 / 8 : ℝ) ^ n <
                (b - 3) / (1 / 8 : ℝ) - (a - 3) / (1 / 8 : ℝ) := by rw [pow_succ'] at hlen; linarith
            rcases ih _ _ hab' hlen' with ⟨hLa, hRb⟩
            exact ⟨local_affine_leftAccum (by norm_num) hloc3 ha1 (le_trans hab.1.le hb_le) hLa,
                   local_affine_rightAccum (by norm_num) hloc3 (le_trans h2 hab.1.le) hb1 hRb⟩
          · have ha_le : a ≤ 18 / 7 := by
              by_contra hgt; exact hgap0.2.2.2 ⟨not_le.mp hgt, not_le.mp h2⟩ hab.2.1
            have hb_ge : 3 ≤ b := by
              by_contra hlt; exact hgap0.2.2.2 ⟨not_le.mp h1, not_le.mp hlt⟩ hab.2.2.1
            have ha_eq : a = 18 / 7 := by
              by_contra hne; exact hab.2.2.2 ⟨lt_of_le_of_ne ha_le hne, not_le.mp h1⟩ hgap0.2.1
            have hb_eq : b = 3 := by
              by_contra hne; exact hab.2.2.2 ⟨not_le.mp h2, lt_of_le_of_ne hb_ge (Ne.symm hne)⟩ hgap0.2.2.1
            subst ha_eq; subst hb_eq
            exact ⟨hL_18, hR_3⟩
      rcases gap_disjoint_Icc hab (by norm_num) I19_subset_K19 with hb_le | ha_ge
      · exact hleft_case a b hab hlen hb_le
      · have hab_s := isBoundedGap_symm hsymm hab
        have hlen_s : (144 / 7 : ℝ) * (1 / 8 : ℝ) ^ (n + 1) <
            (144 / 7 - a) - (144 / 7 - b) := by linarith
        rcases hleft_case _ _ hab_s hlen_s (by linarith) with ⟨hL, hR⟩
        exact ⟨leftAccum_of_rightAccum_symm hsymm hR, rightAccum_of_leftAccum_symm hsymm hL⟩
  refine ⟨achievementSet_isCompact hsum, ⟨0, h0K⟩, ⟨10, ?_⟩, ⟨18 / 7, 3, hgap0⟩, ?_, ?_, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (24 / 7 : ℝ) < 10) (by norm_num : (10 : ℝ) < 120 / 7))
      (Ioo_subset_Icc_self.trans I19_subset_K19)
  · rwa [sInf_eq_zero_of_subset_Icc h0K hK_sub]
  · rwa [sSup_eq_r0_of_subset_Icc hr0K hK_sub]
  · intro a b hab
    have htend : Tendsto (fun n : ℕ => (144 / 7 : ℝ) * (1 / 8 : ℝ) ^ n) atTop (nhds ((144 / 7 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases (Metric.tendsto_atTop.mp htend) (b - a) (sub_pos.mpr hab.1) with ⟨N, hN⟩
    have hlt : (144 / 7 : ℝ) * (1 / 8 : ℝ) ^ N < b - a := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    exact hgap_all N a b hab hlt

theorem problem19_E_isCantorval : IsCantorval (achievementSet a19) := by
  have ha : a19 = fun n => (1 / 8 : ℝ) * a19_0 n := funext (multigeometricSeq_eq_mul (1 / 8))
  rw [ha, achievementSet_mul_left (by norm_num)]
  exact isCantorval_image_mul (by norm_num) K19_0_isCantorval

/-- **Theorem (Problem 19, `j ≥ 0` scaling):**
The boundary `frontier (E(6, 5, 4, 3; 1/8)_{j ≥ 0})` is not the achievement set of any
real sequence `z : ℕ → ℝ`. -/
theorem problem19_frontier_not_achievable0 :
    ∀ z : ℕ → ℝ, frontier (achievementSet a19_0) ≠ achievementSet z := by
  set K := achievementSet a19_0
  have ha_nn : ∀ a ∈ ([6, 5, 4, 3] : List ℝ), 0 ≤ a := by
    intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> norm_num
  have hsum : Summable a19_0 := multigeometricSeq0_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
  have htsum : (∑' n, a19_0 n) = 144 / 7 := by
    have := multigeometricSeq0_tsum (k := ([6, 5, 4, 3] : List ℝ)) (q := 1 / 8)
      (List.cons_ne_nil _ _) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have hK_closed : IsClosed K := (achievementSet_isCompact hsum).isClosed
  have hK_sub : K ⊆ Icc 0 (144 / 7) := by
    rw [← htsum]; exact achievementSet_subset_Icc (multigeometricSeq0_nonneg ha_nn (by norm_num)) hsum
  have hr0K : (144 / 7 : ℝ) ∈ K := htsum ▸ achievementSet_tsum_mem hsum
  have hsymm : ∀ x, x ∈ K ↔ 144 / 7 - x ∈ K := fun x => htsum ▸ achievementSet_symm hsum
  have hfp : K = ifsStep (listSubsums [6, 5, 4, 3]) (1 / 8) K :=
    multigeometric_fixed_point (List.cons_ne_nil _ _) (by norm_num)
  have h0_mem : (0 : ℝ) ∈ listSubsums [6, 5, 4, 3] := by
    rw [listSubsums_a19_eq]; exact Finset.mem_image.mpr ⟨0, List.mem_toFinset.mpr listSubsumsNat_a19_ends.1, by simp⟩
  have hs_cases : ∀ s ∈ listSubsums [6, 5, 4, 3], s = 0 ∨ s = 3 ∨ 4 ≤ s := by
    intro s hs
    rw [listSubsums_a19_eq] at hs
    rcases Finset.mem_image.mp hs with ⟨m, hm, rfl⟩
    rcases listSubsumsNat_a19_cases m (List.mem_toFinset.mp hm) with rfl | rfl | h4
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (by exact_mod_cast h4))
  -- Gaps U_m = (24/7 - (6/7)*8^{-m}, 24/7 - (3/7)*8^{-m}) disjoint from K
  have hU_disj : ∀ m : ℕ, ∀ x ∈ Ioo ((24 / 7 : ℝ) - (6 / 7 : ℝ) * (1 / 8 : ℝ) ^ m)
      ((24 / 7 : ℝ) - (3 / 7 : ℝ) * (1 / 8 : ℝ) ^ m), x ∉ K := by
    intro m
    induction m with
    | zero =>
      intro x hx hxK
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | h4 <;> linarith [(hK_sub ht).1, (hK_sub ht).2, hx.1, hx.2]
    | succ m ih =>
      intro x hx hxK
      have hp : (0 : ℝ) < (1 / 8 : ℝ) ^ m := by positivity
      have hp1 : (1 / 8 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hx_lo : (3 : ℝ) < x := by
        rw [pow_succ'] at hx
        have hmul : (6 / 7 : ℝ) * (1 / 8 * (1 / 8 : ℝ) ^ m) ≤ 3 / 28 := by
          have : (1 / 8 : ℝ) ^ m ≤ 1 := hp1; linarith
        linarith [hx.1]
      have hx_hi : x < 4 := by
        rw [pow_succ'] at hx
        have hmul : (0 : ℝ) < (3 / 7 : ℝ) * (1 / 8 * (1 / 8 : ℝ) ^ m) := by positivity
        linarith [hx.2]
      rw [hfp] at hxK
      rcases mem_iUnion₂.mp hxK with ⟨s, hs, t, ht, rfl⟩
      rcases hs_cases s hs with rfl | rfl | h4
      · linarith [(hK_sub ht).1, (hK_sub ht).2, hx_lo]
      · refine ih t ⟨?_, ?_⟩ ht
        · rw [pow_succ'] at hx; linarith [hx.1]
        · rw [pow_succ'] at hx; linarith [hx.2]
      · linarith [(hK_sub ht).1, (hK_sub ht).2, hx_hi]
  have hfront_sub : frontier K ⊆ Icc 0 (144 / 7) := fun _ hx => hK_sub (hK_closed.frontier_subset hx)
  have h144_fr : (144 / 7 : ℝ) ∈ frontier K := by
    rw [hK_closed.frontier_eq]
    refine ⟨hr0K, ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨ε, hε, hball⟩
    have hmem : (144 / 7 : ℝ) + ε / 2 ∈ K := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, show (144 / 7 : ℝ) + ε / 2 - 144 / 7 = ε / 2 by ring,
          abs_of_pos (half_pos hε)]
      linarith
    linarith [(hK_sub hmem).2]
  have h18_fr : (18 / 7 : ℝ) ∈ frontier K := by
    rw [hK_closed.frontier_eq]
    refine ⟨?_, ?_⟩
    · rw [hfp]; exact mem_iUnion₂.mpr ⟨0, h0_mem, 144 / 7, hr0K, by norm_num⟩
    · intro hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      rcases hint with ⟨ε, hε, hball⟩
      set δ := min (ε / 2) (1 / 7)
      have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hmem : (18 / 7 : ℝ) + δ ∈ K := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, show (18 / 7 : ℝ) + δ - 18 / 7 = δ by ring, abs_of_pos hδ]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      exact hU_disj 0 ((18 / 7 : ℝ) + δ)
        ⟨by norm_num; linarith, by norm_num; linarith [min_le_right (ε / 2) (1 / 7)]⟩ hmem
  have h24_fr : (24 / 7 : ℝ) ∈ frontier K := by
    rw [hK_closed.frontier_eq]
    refine ⟨I19_subset_K19 ⟨le_rfl, by norm_num⟩, ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨ε, hε, hball⟩
    have htend : Tendsto (fun m : ℕ => (9 / 14 : ℝ) * (1 / 8 : ℝ) ^ m) atTop (nhds ((9 / 14 : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at htend
    rcases (Metric.tendsto_atTop.mp htend) ε hε with ⟨M, hM⟩
    have hlt : (9 / 14 : ℝ) * (1 / 8 : ℝ) ^ M < ε := by
      have := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hp : (0 : ℝ) < (1 / 8 : ℝ) ^ M := by positivity
    let y := (24 / 7 : ℝ) - (9 / 14 : ℝ) * (1 / 8 : ℝ) ^ M
    have hyK : y ∈ K := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq,
          show y - 24 / 7 = -((9 / 14 : ℝ) * (1 / 8 : ℝ) ^ M) by dsimp [y]; ring,
          abs_neg, abs_of_pos (by positivity)]
      exact hlt
    exact hU_disj M y ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩ hyK
  have h120_fr : (120 / 7 : ℝ) ∈ frontier K := by
    rw [hK_closed.frontier_eq]
    refine ⟨(hsymm (120 / 7)).mpr (by norm_num; exact I19_subset_K19 ⟨le_rfl, by norm_num⟩), ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨ε, hε, hball⟩
    have h24_int : (24 / 7 : ℝ) ∈ interior K := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨ε, hε, fun y hy => ?_⟩
      rw [hsymm y]
      apply hball
      rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
      have heq : (144 / 7 - y) - 120 / 7 = -(y - 24 / 7) := by ring
      rw [heq, abs_neg]
      exact hy
    exact h24_fr.2 h24_int
  have hgap_fr : ∀ y ∈ Ioo (24 / 7 : ℝ) (120 / 7), y ∉ frontier K := by
    intro y hy hyfr
    have hint : y ∈ interior K := by
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) (Ioo_subset_Icc_self.trans I19_subset_K19)
    exact hyfr.2 hint
  have h6_not_fr : (6 / 7 : ℝ) ∉ frontier K := by
    intro hfr
    have hsub : Icc (3 / 7 : ℝ) (15 / 7) ⊆ K := by
      intro x hx
      rw [hfp]
      exact mem_iUnion₂.mpr ⟨0, h0_mem, 8 * x, I19_subset_K19 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
    have hint : (6 / 7 : ℝ) ∈ interior K := by
      rw [mem_interior_iff_mem_nhds]
      exact Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (3 / 7 : ℝ) < 6 / 7) (by norm_num : (6 / 7 : ℝ) < 15 / 7))
        (Ioo_subset_Icc_self.trans hsub)
    exact hfr.2 hint
  intro z hEq
  have hz_mem : ∀ n : ℕ, z n ∈ frontier K := by
    intro n
    rw [hEq]
    refine ⟨fun i => decide (i = n), ?_⟩
    refine (hasSum_ite_eq n (z n)).congr_fun fun i => ?_
    by_cases h : i = n <;> simp [h]
  have hz_nn : ∀ n : ℕ, 0 ≤ z n := fun n => (hfront_sub (hz_mem n)).1
  have hz_fin : ∀ F : Finset ℕ, ∑ i ∈ F, z i ≤ 144 / 7 := by
    intro F
    have hF_mem : (∑ i ∈ F, z i) ∈ frontier K := by
      rw [hEq]
      refine ⟨fun i => decide (i ∈ F), ?_⟩
      have hsum_eq : (∑ i ∈ F, if decide (i ∈ F) then z i else 0) = ∑ i ∈ F, z i :=
        Finset.sum_congr rfl fun i hi => by simp [hi]
      rw [← hsum_eq]
      exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [hi]
    exact (hfront_sub hF_mem).2
  have hz_sum : Summable z := summable_of_sum_le hz_nn hz_fin
  have hz_tsum_le : (∑' n, z n) ≤ 144 / 7 :=
    le_of_tendsto hz_sum.hasSum.tendsto_sum_nat (Eventually.of_forall fun n => hz_fin (Finset.range n))
  have hz_tsum_ge : (144 / 7 : ℝ) ≤ ∑' n, z n := by
    rw [hEq] at h144_fr
    rcases h144_fr with ⟨ε, hε⟩
    exact hasSum_le (fun n => by split_ifs <;> [exact le_rfl; exact hz_nn n]) hε hz_sum.hasSum
  have hz_tsum : (∑' n, z n) = 144 / 7 := le_antisymm hz_tsum_le hz_tsum_ge
  rw [hEq] at h120_fr
  rcases h120_fr with ⟨ε, hε⟩
  have hbig : ∀ n : ℕ, ε n = true → 0 < z n → 96 / 7 ≤ z n := by
    intro n hεn hzn_pos
    by_contra hlt
    push Not at hlt
    have hrem_mem : (120 / 7 : ℝ) - z n ∈ frontier K := by
      rw [hEq]
      refine ⟨Function.update ε n false, ?_⟩
      have hsub := hε.sub (hasSum_ite_eq n (z n))
      refine hsub.congr_fun fun i => ?_
      by_cases hi : i = n
      · subst hi; simp [hεn]
      · simp [hi]
    exact hgap_fr ((120 / 7 : ℝ) - z n) ⟨by linarith, by linarith⟩ hrem_mem
  have hex_k : ∃ k : ℕ, ε k = true ∧ 0 < z k := by
    by_contra hall
    push Not at hall
    have hzero : HasSum (fun n => if ε n then z n else 0) 0 := by
      refine hasSum_zero.congr_fun fun n => ?_
      cases h : ε n
      · simp
      · simp only [↓reduceIte]; exact le_antisymm (hall n h) (hz_nn n)
    have : (120 / 7 : ℝ) = 0 := hε.unique hzero
    norm_num at this
  rcases hex_k with ⟨k, hεk, hzk_pos⟩
  have huniq : ∀ i : ℕ, i ≠ k → (if ε i then z i else 0) = 0 := by
    intro i hik
    cases hi : ε i
    · simp
    · simp only [↓reduceIte]
      by_contra hne
      have hzi_pos : 0 < z i := lt_of_le_of_ne (hz_nn i) (Ne.symm hne)
      have h1 : 96 / 7 ≤ z k := hbig k hεk hzk_pos
      have h2 : 96 / 7 ≤ z i := hbig i hi hzi_pos
      have hpair : z k + z i ≤ 120 / 7 := by
        have hle := sum_le_hasSum ({k, i} : Finset ℕ)
          (fun n _ => by split_ifs <;> [exact hz_nn n; exact le_rfl]) hε
        rw [Finset.sum_pair hik.symm] at hle
        simp only [hεk, hi, ↓reduceIte] at hle
        exact hle
      linarith
  have hzk : z k = 120 / 7 := by
    have hsingle : HasSum (fun i => if ε i then z i else 0) (z k) := by
      refine (hasSum_ite_eq k (z k)).congr_fun fun i => ?_
      by_cases hi : i = k
      · subst hi; simp [hεk]
      · simp [hi, huniq i hi]
    exact hsingle.unique hε
  rw [hEq] at h18_fr
  rcases h18_fr with ⟨δ, hδ⟩
  have hδk : δ k = false := by
    by_contra h
    have htrue : δ k = true := Bool.eq_true_of_not_eq_false h
    have hle : z k ≤ 18 / 7 := by
      have := sum_le_hasSum ({k} : Finset ℕ)
        (fun n _ => by split_ifs <;> [exact hz_nn n; exact le_rfl]) hδ
      simpa [htrue] using this
    linarith
  have h6_mem : (6 / 7 : ℝ) ∈ frontier K := by
    rw [hEq]
    let δ' : ℕ → Bool := fun n => if n = k then false else !(δ n)
    refine ⟨δ', ?_⟩
    have hz'_sum : HasSum (fun n => if n = k then 0 else z n) (24 / 7) := by
      have hsub := hz_sum.hasSum.sub (hasSum_ite_eq k (z k))
      rw [hz_tsum, hzk] at hsub
      have hval : (144 / 7 : ℝ) - 120 / 7 = 24 / 7 := by norm_num
      rw [hval] at hsub
      refine hsub.congr_fun fun n => ?_
      by_cases hn : n = k <;> simp [hn, hzk]
    have hdiff := hz'_sum.sub hδ
    have hval : (24 / 7 : ℝ) - 18 / 7 = 6 / 7 := by norm_num
    rw [hval] at hdiff
    refine hdiff.congr_fun fun n => ?_
    by_cases hn : n = k
    · subst hn; simp [δ', hδk]
    · cases hdn : δ n <;> simp [δ', hn, hdn]
  exact h6_not_fr h6_mem

/-- **Theorem (Problem 19, `GPW5.tex` `j ≥ 1` scaling):**
The boundary of the multigeometric Cantorval `E(6, 5, 4, 3; 1/8)` is not achievable. -/
theorem problem19_frontier_not_achievable :
    ∀ z : ℕ → ℝ, frontier (achievementSet a19) ≠ achievementSet z := by
  intro z hEq
  have ha : a19 = fun n => (1 / 8 : ℝ) * a19_0 n := funext (multigeometricSeq_eq_mul (1 / 8))
  rw [ha, achievementSet_mul_left (by norm_num)] at hEq
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (1 / 8 : ℝ) (by norm_num)
  have hfr_img : frontier (((1 / 8 : ℝ) * ·) '' achievementSet a19_0) =
      ((1 / 8 : ℝ) * ·) '' frontier (achievementSet a19_0) := by
    simpa [e] using (e.image_frontier (achievementSet a19_0)).symm
  rw [hfr_img] at hEq
  have hEq0 : frontier (achievementSet a19_0) = achievementSet (fun n => 8 * z n) := by
    rw [achievementSet_mul_left (by norm_num), ← hEq]
    ext x
    simp only [mem_image]
    constructor
    · intro hx; exact ⟨(1 / 8 : ℝ) * x, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
  exact problem19_frontier_not_achievable0 (fun n => 8 * z n) hEq0

/-- **Problem 19 existence statement (negative resolution of `GPW5.tex` Problem 19).** -/
theorem problem19_exists_cantorval_nonachievable_frontier :
    ∃ x : ℕ → ℝ, Summable x ∧ IsCantorval (achievementSet x) ∧
      ∀ z : ℕ → ℝ, frontier (achievementSet x) ≠ achievementSet z :=
  ⟨a19, multigeometricSeq_summable (List.cons_ne_nil _ _) (by norm_num) (by norm_num),
   problem19_E_isCantorval, problem19_frontier_not_achievable⟩

end GlabPrusWisniowskiAdjointCantorvals
