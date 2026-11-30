import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open Metric (ediam)
open scoped NNReal ENNReal

namespace GlabPrusWisniowskiAchievementSets

/-!
# Resolutions of Problems 23(i), 23(ii), and 34 of Głąb–Prus-Wiśniowski

This file formalizes complete unconditional proofs of:
- **Part A (Problem 34):** Structural rigidity of compact subsets of `ℝ` whose center of
  distances contains an initial interval `[0, r]` (`r > 0`), the resulting disproof of
  Problem 34, and the sharp positive contrast when the interval is separated from `0`.
- **Part B (Problems 23(i) and 23(ii)):** Explicit achievable Cantorvals with
  Hausdorff boundary dimension `1` and `0`, respectively.
-/

/-! ## Part A: Problem 34 — Center of Distances Rigidity, Disproof, and Positive Contrast -/

/-- The center of distances of a subset `K ⊆ ℝ`. -/
def centerOfDistances (K : Set ℝ) : Set ℝ :=
  {α | 0 ≤ α ∧ ∀ x ∈ K, ∃ y ∈ K, |x - y| = α}

/-- Step 1: If `[0, r] ⊆ centerOfDistances K`, then `Kᶜ` is midpoint-convex at scale `2 * r`. -/
lemma compl_midpoint_mem_of_Icc_subset {K : Set ℝ} {r y₁ y₂ : ℝ}
    (hIcc : Icc 0 r ⊆ centerOfDistances K)
    (hy₁ : y₁ ∉ K) (hy₂ : y₂ ∉ K) (hd : |y₁ - y₂| ≤ 2 * r) :
    (y₁ + y₂) / 2 ∉ K := by
  intro hx
  have hα_mem : |y₁ - y₂| / 2 ∈ centerOfDistances K :=
    hIcc ⟨by positivity, by linarith⟩
  obtain ⟨y, hyK, hy_dist⟩ := hα_mem.2 _ hx
  have hsq : ((y₁ + y₂) / 2 - y) ^ 2 = ((y₁ - y₂) / 2) ^ 2 := by
    have h1 : |(y₁ + y₂) / 2 - y| ^ 2 = (|y₁ - y₂| / 2) ^ 2 := by rw [hy_dist]
    have h2 : |y₁ - y₂| ^ 2 = (y₁ - y₂) ^ 2 := sq_abs _
    have h3 : |(y₁ + y₂) / 2 - y| ^ 2 = ((y₁ + y₂) / 2 - y) ^ 2 := sq_abs _
    linarith [h1, h2, h3]
  have hfac : (y - y₁) * (y - y₂) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h | h
  · have : y = y₁ := by linarith
    exact hy₁ (this ▸ hyK)
  · have : y = y₂ := by linarith
    exact hy₂ (this ▸ hyK)

/-- Dyadic fixed-offset induction used for local convexity of `Kᶜ`. -/
private lemma dyadic_offset_not_mem {K : Set ℝ} {r y₁ y₂ ε : ℝ}
    (hIcc : Icc 0 r ⊆ centerOfDistances K)
    (hε1 : ∀ η, |η| < ε → y₁ + η ∉ K)
    (hε2 : ∀ η, |η| < ε → y₂ + η ∉ K)
    (hy : y₁ < y₂) (hd : y₂ - y₁ ≤ 2 * r) :
    ∀ m : ℕ, ∀ j : ℕ, j ≤ 2 ^ m → ∀ η, |η| < ε →
      y₁ + (j : ℝ) / (2 ^ m : ℝ) * (y₂ - y₁) + η ∉ K := by
  intro m
  induction m with
  | zero =>
    intro j hj η hη
    interval_cases j
    · simpa using hε1 η hη
    · have hEq : y₁ + ((1 : ℕ) : ℝ) / (2 ^ 0 : ℝ) * (y₂ - y₁) + η = y₂ + η := by norm_num
      rw [hEq]
      exact hε2 η hη
  | succ m ih =>
    intro j hj η hη
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k ≤ 2 ^ m := by omega
      have hEq : y₁ + ((k + k : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) * (y₂ - y₁) + η =
          y₁ + (k : ℝ) / (2 ^ m : ℝ) * (y₂ - y₁) + η := by
        push_cast
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpos]
        ring
      rw [hEq]
      exact ih k hk η hη
    · have hk : k ≤ 2 ^ m := by omega
      have hk1 : k + 1 ≤ 2 ^ m := by omega
      set z₁ := y₁ + (k : ℝ) / (2 ^ m : ℝ) * (y₂ - y₁) + η
      set z₂ := y₁ + ((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) * (y₂ - y₁) + η
      have hz₁ : z₁ ∉ K := ih k hk η hη
      have hz₂ : z₂ ∉ K := ih (k + 1) hk1 η hη
      have hmid : (z₁ + z₂) / 2 =
          y₁ + ((2 * k + 1 : ℕ) : ℝ) / (2 ^ (m + 1) : ℝ) * (y₂ - y₁) + η := by
        dsimp [z₁, z₂]
        push_cast
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpos]
        ring
      have hdiff : |z₁ - z₂| ≤ 2 * r := by
        have hsub : z₁ - z₂ = -((y₂ - y₁) / (2 ^ m : ℝ)) := by
          dsimp [z₁, z₂]
          push_cast
          have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hpos]
          ring
        rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hdiv : (y₂ - y₁) / (2 ^ m : ℝ) ≤ y₂ - y₁ :=
          div_le_self (by linarith) hpow
        linarith
      rw [← hmid]
      exact compl_midpoint_mem_of_Icc_subset hIcc hz₁ hz₂ hdiff

/-- Step 2: If `K` is closed and `[0, r] ⊆ centerOfDistances K`, then `Kᶜ` is convex at scale `2 * r`. -/
lemma compl_Icc_subset_of_le_two_r {K : Set ℝ} {r y₁ y₂ : ℝ}
    (hclosed : IsClosed K) (hIcc : Icc 0 r ⊆ centerOfDistances K)
    (hy₁ : y₁ ∉ K) (hy₂ : y₂ ∉ K) (hy : y₁ < y₂) (hd : y₂ - y₁ ≤ 2 * r) :
    Icc y₁ y₂ ⊆ Kᶜ := by
  have hopen : IsOpen Kᶜ := hclosed.isOpen_compl
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.isOpen_iff.mp hopen y₁ hy₁
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.isOpen_iff.mp hopen y₂ hy₂
  set ε := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  have h1 : ∀ η, |η| < ε → y₁ + η ∉ K := fun η hη => by
    apply hε₁
    rw [Metric.mem_ball, Real.dist_eq]
    simpa using hη.trans_le (min_le_left _ _)
  have h2 : ∀ η, |η| < ε → y₂ + η ∉ K := fun η hη => by
    apply hε₂
    rw [Metric.mem_ball, Real.dist_eq]
    simpa using hη.trans_le (min_le_right _ _)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (y₂ - y₁) / ε < (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((y₂ - y₁) / ε)
    refine ⟨m, hm.trans_le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hstep : (y₂ - y₁) / (2 ^ m : ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1' : (y₂ - y₁) < (2 : ℝ) ^ m * ε := by
      rwa [div_lt_iff₀ hε_pos] at hm
    linarith
  intro x hx
  set t := (x - y₁) / (y₂ - y₁) * (2 : ℝ) ^ m
  have ht_nonneg : 0 ≤ t := by
    have : 0 ≤ x - y₁ := sub_nonneg.mpr hx.1
    have : 0 < y₂ - y₁ := sub_pos.mpr hy
    positivity
  have ht_le : t ≤ (2 : ℝ) ^ m := by
    have hfrac : (x - y₁) / (y₂ - y₁) ≤ 1 := (div_le_one (sub_pos.mpr hy)).mpr (by linarith [hx.2])
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
  set j := ⌊t⌋₊
  have hj_le : j ≤ 2 ^ m := by
    have : (j : ℝ) ≤ (2 : ℝ) ^ m := (Nat.floor_le ht_nonneg).trans ht_le
    exact_mod_cast this
  set η := x - (y₁ + (j : ℝ) / (2 ^ m : ℝ) * (y₂ - y₁))
  have hη_nonneg : 0 ≤ η := by
    have hfl : (j : ℝ) ≤ t := Nat.floor_le ht_nonneg
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1' : (j : ℝ) / (2 ^ m : ℝ) ≤ (x - y₁) / (y₂ - y₁) := by
      rw [div_le_iff₀ hpos]
      dsimp [t] at hfl
      linarith
    have h2' : (j : ℝ) / (2 ^ m : ℝ) * (y₂ - y₁) ≤ x - y₁ := by
      have := mul_le_mul_of_nonneg_right h1' (sub_nonneg.mpr hy.le)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hy.ne')] at this
    dsimp [η]
    linarith
  have hη_lt : η < ε := by
    have hfl : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1' : (x - y₁) / (y₂ - y₁) < ((j : ℝ) + 1) / (2 ^ m : ℝ) := by
      rw [lt_div_iff₀ hpos]
      dsimp [t] at hfl
      linarith
    have h2' : x - y₁ < ((j : ℝ) + 1) / (2 ^ m : ℝ) * (y₂ - y₁) := by
      have := mul_lt_mul_of_pos_right h1' (sub_pos.mpr hy)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hy.ne')] at this
    have h3' : η < (y₂ - y₁) / (2 ^ m : ℝ) := by
      dsimp [η]
      have : ((j : ℝ) + 1) / (2 ^ m : ℝ) * (y₂ - y₁) =
          (j : ℝ) / (2 ^ m : ℝ) * (y₂ - y₁) + (y₂ - y₁) / (2 ^ m : ℝ) := by ring
      linarith
    exact h3'.trans hstep
  have hEq : x = y₁ + (j : ℝ) / (2 ^ m : ℝ) * (y₂ - y₁) + η := by dsimp [η]; ring
  rw [mem_compl_iff, hEq]
  exact dyadic_offset_not_mem hIcc h1 h2 hy hd m j hj_le η (by rw [abs_of_nonneg hη_nonneg]; exact hη_lt)

/-- Auxiliary induction decomposing `K ∩ Ici a` into finitely many separated closed intervals
of length at least `2 * r`. -/
private lemma compact_inter_Ici_eq_biUnion_Icc {K : Set ℝ} {r M : ℝ}
    (hcomp : IsCompact K) (hr : 0 < r) (hM : ∀ x ∈ K, x ≤ M)
    (hconv : ∀ y₁ y₂, y₁ ∉ K → y₂ ∉ K → y₁ < y₂ → y₂ - y₁ ≤ 2 * r → Icc y₁ y₂ ⊆ Kᶜ) :
    ∀ n : ℕ, ∀ a : ℝ, M - a < (n : ℝ) * (2 * r) →
      (∃ δ > 0, Ioo (a - δ) a ⊆ Kᶜ) →
      ∃ (N : ℕ) (u v : Fin N → ℝ),
        (∀ i, 2 * r ≤ v i - u i) ∧
        (∀ i j, i < j → v i < u j) ∧
        (∀ i, a ≤ u i) ∧
        K ∩ Ici a = ⋃ i, Icc (u i) (v i) := by
  intro n
  induction n with
  | zero =>
    intro a ha _
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp only [iUnion_of_empty, eq_empty_iff_forall_notMem]
    intro x ⟨hxK, hxa⟩
    have hxM := hM x hxK
    simp only [Nat.cast_zero, zero_mul] at ha
    linarith [mem_Ici.mp hxa]
  | succ n ih =>
    intro a ha ⟨δ, hδ_pos, hδ⟩
    by_cases hne : (K ∩ Ici a).Nonempty
    · have hKa_comp : IsCompact (K ∩ Ici a) := hcomp.inter_right isClosed_Ici
      have hKa_bdd : BddBelow (K ∩ Ici a) := ⟨a, fun _ hx => hx.2⟩
      set m := sInf (K ∩ Ici a)
      have hm_mem : m ∈ K ∩ Ici a := hKa_comp.isClosed.csInf_mem hne hKa_bdd
      have hmK : m ∈ K := hm_mem.1
      have hma : a ≤ m := hm_mem.2
      have hmM : m ≤ M := hM m hmK
      have hm_left : ∃ δ' > 0, Ioo (m - δ') m ⊆ Kᶜ := by
        rcases eq_or_lt_of_le hma with hEq | hlt
        · exact ⟨δ, hδ_pos, hEq ▸ hδ⟩
        · refine ⟨m - a, sub_pos.mpr hlt, fun z hz => ?_⟩
          intro hzK
          have hza : a ≤ z := by linarith [hz.1]
          have hzm : m ≤ z := csInf_le hKa_bdd ⟨hzK, hza⟩
          linarith [hz.2]
      obtain ⟨δ', hδ'_pos, hδ'⟩ := hm_left
      set S := {x ∈ Icc m M | Icc m x ⊆ K}
      have hS_ne : S.Nonempty := ⟨m, ⟨le_rfl, hmM⟩, by simpa using hmK⟩
      have hS_bdd : BddAbove S := ⟨M, fun _ hx => hx.1.2⟩
      set v₀ := sSup S
      have hmv₀ : m ≤ v₀ := le_csSup hS_bdd ⟨⟨le_rfl, hmM⟩, by simpa using hmK⟩
      have hv₀M : v₀ ≤ M := csSup_le hS_ne fun _ hx => hx.1.2
      have hIcc_v₀ : Icc m v₀ ⊆ K := by
        intro z hz
        rcases eq_or_lt_of_le hz.2 with rfl | hlt
        · have hv₀_cl : v₀ ∈ closure S := csSup_mem_closure hS_ne hS_bdd
          have hSK : S ⊆ K := fun x hx => hx.2 ⟨hx.1.1, le_rfl⟩
          exact hcomp.isClosed.closure_eq ▸ closure_mono hSK hv₀_cl
        · obtain ⟨x, hxS, hzx⟩ := exists_lt_of_lt_csSup hS_ne hlt
          exact hxS.2 ⟨hz.1, hzx.le⟩
      have hv₀_not_sub : ∀ w, v₀ < w → ∃ y ∈ Ioo v₀ w, y ∉ K := by
        intro w hvw
        by_contra h
        push Not at h
        set w' := min ((v₀ + w) / 2) M
        have hIcc_w : Icc m w' ⊆ K := by
          intro z hz
          rcases le_or_gt z v₀ with hzv | hzv
          · exact hIcc_v₀ ⟨hz.1, hzv⟩
          · have hzw : z < w := by
              have h1 : z ≤ (v₀ + w) / 2 := hz.2.trans (min_le_left _ _)
              linarith
            exact h z ⟨hzv, hzw⟩
        rcases lt_or_ge v₀ M with hvM | hvM
        · have hmin_gt : v₀ < w' := lt_min (by linarith) hvM
          have hmemS : w' ∈ S := ⟨⟨hmv₀.trans hmin_gt.le, min_le_right _ _⟩, hIcc_w⟩
          exact hmin_gt.not_ge (le_csSup hS_bdd hmemS)
        · have hmid_mem : (v₀ + w) / 2 ∈ K := h _ ⟨by linarith, by linarith⟩
          linarith [hM _ hmid_mem]
      have hlen_v₀ : 2 * r ≤ v₀ - m := by
        by_contra hlt
        push Not at hlt
        set ε := min (δ' / 2) ((2 * r - (v₀ - m)) / 4)
        have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
        have hy₁_mem : m - ε ∈ Ioo (m - δ') m :=
          ⟨by linarith [min_le_left (δ' / 2) ((2 * r - (v₀ - m)) / 4)], by linarith⟩
        have hy₁ : m - ε ∉ K := hδ' hy₁_mem
        obtain ⟨y₂, ⟨hy₂_gt, hy₂_lt⟩, hy₂⟩ := hv₀_not_sub (v₀ + ε) (by linarith)
        have hspan : y₂ - (m - ε) ≤ 2 * r := by
          have hε_le : ε ≤ (2 * r - (v₀ - m)) / 4 := min_le_right _ _
          linarith
        have hsub := hconv (m - ε) y₂ hy₁ hy₂ (by linarith) hspan
        exact hsub ⟨by linarith, by linarith⟩ hmK
      by_cases hgt : (K ∩ Ioi v₀).Nonempty
      · have hgt_bdd : BddBelow (K ∩ Ioi v₀) := ⟨v₀, fun _ hx => hx.2.le⟩
        set u₁ := sInf (K ∩ Ioi v₀)
        have hv₀_le_u₁ : v₀ ≤ u₁ := le_csInf hgt fun _ hx => hx.2.le
        have hv₀_lt_u₁ : v₀ < u₁ := by
          by_contra hle
          have hu₁_eq : u₁ = v₀ := le_antisymm (not_lt.mp hle) hv₀_le_u₁
          obtain ⟨y₁, ⟨hy₁_gt, hy₁_lt⟩, hy₁⟩ := hv₀_not_sub (v₀ + r) (by linarith)
          obtain ⟨w, ⟨hwK, hw_gt⟩, hw_lt⟩ := exists_lt_of_csInf_lt hgt (hu₁_eq.symm ▸ hy₁_gt)
          obtain ⟨y₀, ⟨hy₀_gt, hy₀_lt⟩, hy₀⟩ := hv₀_not_sub w hw_gt
          have hsub := hconv y₀ y₁ hy₀ hy₁ (hy₀_lt.trans hw_lt) (by linarith)
          exact hsub ⟨hy₀_lt.le, hw_lt.le⟩ hwK
        have hgap : Ioo v₀ u₁ ⊆ Kᶜ := by
          intro z hz hzK
          have hzu : u₁ ≤ z := csInf_le hgt_bdd ⟨hzK, hz.1⟩
          linarith [hz.2]
        have hu₁_step : M - u₁ < (n : ℝ) * (2 * r) := by
          push_cast at ha
          linarith
        have hu₁_left : ∃ δ₁ > 0, Ioo (u₁ - δ₁) u₁ ⊆ Kᶜ :=
          ⟨u₁ - v₀, sub_pos.mpr hv₀_lt_u₁, by simpa [sub_sub_cancel] using hgap⟩
        obtain ⟨N', u', v', hlen', hsep', hge', hEq'⟩ := ih u₁ hu₁_step hu₁_left
        refine ⟨N' + 1, Fin.cons m u', Fin.cons v₀ v', ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa using hlen_v₀
          · intro j; simpa using hlen' j
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
            simpa using hv₀_lt_u₁.trans_le (hge' j')
          · refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun j' h' => ?_) j
            simpa using hsep' i' j' (Fin.succ_lt_succ_iff.mp h')
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa using hma
          · intro j; simpa using hma.trans (hmv₀.trans (hv₀_lt_u₁.le.trans (hge' j)))
        · ext x
          simp only [mem_inter_iff, mem_Ici, mem_iUnion]
          constructor
          · rintro ⟨hxK, hxa⟩
            have hxm : m ≤ x := csInf_le hKa_bdd ⟨hxK, hxa⟩
            rcases le_or_gt x v₀ with hxv | hxv
            · exact ⟨0, by simpa using And.intro hxm hxv⟩
            · have hxu : u₁ ≤ x := csInf_le hgt_bdd ⟨hxK, hxv⟩
              have hx' : x ∈ K ∩ Ici u₁ := ⟨hxK, hxu⟩
              rw [hEq', mem_iUnion] at hx'
              obtain ⟨j, hj⟩ := hx'
              exact ⟨j.succ, by simpa using hj⟩
          · rintro ⟨i, hi⟩
            refine Fin.cases (fun h0 => ?_) (fun j hj => ?_) i hi
            · simp only [Fin.cons_zero] at h0
              exact ⟨hIcc_v₀ h0, hma.trans h0.1⟩
            · simp only [Fin.cons_succ] at hj
              have hx' : x ∈ K ∩ Ici u₁ := hEq'.symm ▸ mem_iUnion.mpr ⟨j, hj⟩
              exact ⟨hx'.1, hma.trans (hmv₀.trans (hv₀_lt_u₁.le.trans hx'.2))⟩
      · rw [not_nonempty_iff_eq_empty] at hgt
        refine ⟨1, fun _ => m, fun _ => v₀, fun _ => hlen_v₀,
          fun i j hij => absurd hij (by omega), fun _ => hma, ?_⟩
        ext x
        simp only [mem_inter_iff, mem_Ici, mem_iUnion]
        constructor
        · rintro ⟨hxK, hxa⟩
          refine ⟨0, csInf_le hKa_bdd ⟨hxK, hxa⟩, ?_⟩
          by_contra hxv
          push Not at hxv
          have : x ∈ (∅ : Set ℝ) := hgt ▸ ⟨hxK, hxv⟩
          exact this
        · rintro ⟨_, hx⟩
          exact ⟨hIcc_v₀ hx, hma.trans hx.1⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by
        simpa using hne⟩

/-- Step 3: Any nonempty compact `K ⊆ ℝ` with `[0, r] ⊆ centerOfDistances K` (`r > 0`) is a
finite union of pairwise separated closed intervals of length at least `2 * r`. -/
lemma compact_eq_biUnion_Icc_of_Icc_subset {K : Set ℝ} {r : ℝ}
    (hcomp : IsCompact K) (_hne : K.Nonempty) (hr : 0 < r)
    (hIcc : Icc 0 r ⊆ centerOfDistances K) :
    ∃ (N : ℕ) (u v : Fin N → ℝ),
      (∀ i, 2 * r ≤ v i - u i) ∧
      (∀ i j, i < j → v i < u j) ∧
      K = ⋃ i, Icc (u i) (v i) := by
  have hbdd_below : BddBelow K := hcomp.bddBelow
  have hbdd_above : BddAbove K := hcomp.bddAbove
  set m := sInf K
  set M := sSup K
  have hM : ∀ x ∈ K, x ≤ M := fun x hx => le_csSup hbdd_above hx
  have hm : ∀ x ∈ K, m ≤ x := fun x hx => csInf_le hbdd_below hx
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - m) / (2 * r))
  have hMn : M - m < (n : ℝ) * (2 * r) := by
    rwa [div_lt_iff₀ (by linarith)] at hn
  have hm_left : ∃ δ > 0, Ioo (m - δ) m ⊆ Kᶜ :=
    ⟨1, zero_lt_one, fun z hz hzK => (hm z hzK).not_gt hz.2⟩
  have hconv : ∀ y₁ y₂, y₁ ∉ K → y₂ ∉ K → y₁ < y₂ → y₂ - y₁ ≤ 2 * r → Icc y₁ y₂ ⊆ Kᶜ :=
    fun y₁ y₂ => compl_Icc_subset_of_le_two_r hcomp.isClosed hIcc
  obtain ⟨N, u, v, hlen, hsep, _, hEq⟩ :=
    compact_inter_Ici_eq_biUnion_Icc hcomp hr hM hconv n m hMn hm_left
  refine ⟨N, u, v, hlen, hsep, ?_⟩
  have hKIci : K ∩ Ici m = K := inter_eq_left.mpr fun x hx => hm x hx
  rw [← hKIci, hEq]

/-- Elementary characterization of when a nondegenerate closed interval `[a, b]` is covered by a
finite union of closed intervals. -/
private lemma Icc_subset_biUnion_Icc_iff {M : ℕ} {a b : ℝ} {L R : Fin M → ℝ} (hab : a < b) :
    Icc a b ⊆ ⋃ k, Icc (L k) (R k) ↔
      (∃ k, L k ≤ a ∧ a < R k) ∧
      (∀ k₁, a < R k₁ → R k₁ < b → ∃ k₂, L k₂ ≤ R k₁ ∧ R k₁ < R k₂) := by
  set U := ⋃ k, Icc (L k) (R k)
  have hU_closed : IsClosed U := isClosed_iUnion_of_finite fun _ => isClosed_Icc
  constructor
  · intro hsub
    have hstep : ∀ c, a ≤ c → c < b → ∃ k, L k ≤ c ∧ c < R k := by
      intro c hac hcb
      set S_pos := Finset.univ.filter (fun k : Fin M => c < L k)
      set ε := if h : S_pos.Nonempty then
          min (b - c) (S_pos.inf' h (fun k => L k - c))
        else b - c
      have hε_pos : 0 < ε := by
        dsimp [ε]
        split_ifs with h
        · refine lt_min (sub_pos.mpr hcb) ?_
          rw [Finset.lt_inf'_iff]
          intro k hk
          exact sub_pos.mpr (Finset.mem_filter.mp hk).2
        · exact sub_pos.mpr hcb
      have hx_mem : c + ε / 2 ∈ Icc a b := by
        have hε_le : ε ≤ b - c := by
          dsimp [ε]
          split_ifs
          · exact min_le_left _ _
          · exact le_rfl
        exact ⟨by linarith, by linarith⟩
      obtain ⟨k, hkL, hkR⟩ := mem_iUnion.mp (hsub hx_mem)
      refine ⟨k, ?_, by linarith⟩
      by_contra hcL
      push Not at hcL
      have hk_in : k ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hcL⟩
      have hne : S_pos.Nonempty := ⟨k, hk_in⟩
      have hε_le : ε ≤ L k - c := by
        dsimp [ε]
        rw [dif_pos hne]
        exact (min_le_right _ _).trans (Finset.inf'_le (fun j => L j - c) hk_in)
      linarith
    exact ⟨hstep a le_rfl hab, fun k₁ h1 h2 => hstep (R k₁) h1.le h2⟩
  · rintro ⟨⟨k₀, hk₀L, hk₀R⟩, hchain⟩
    by_contra hnot
    rw [not_subset] at hnot
    obtain ⟨x₀, hx₀_Icc, hx₀_notU⟩ := hnot
    set D := Icc a b \ U
    have hD_ne : D.Nonempty := ⟨x₀, hx₀_Icc, hx₀_notU⟩
    have hD_bdd : BddBelow D := ⟨a, fun _ hx => hx.1.1⟩
    set t := sInf D
    have hat : a ≤ t := le_csInf hD_ne fun _ hx => hx.1.1
    have htb : t ≤ b := (csInf_le hD_bdd ⟨hx₀_Icc, hx₀_notU⟩).trans hx₀_Icc.2
    have hIco_sub : Ico a t ⊆ U := by
      intro y hy
      by_contra hyU
      have hty : t ≤ y := csInf_le hD_bdd ⟨⟨hy.1, hy.2.le.trans htb⟩, hyU⟩
      linarith [hy.2]
    have ht_gt_a : a < t := by
      have hmin_gt : a < min b (R k₀) := lt_min hab hk₀R
      have hle : min b (R k₀) ≤ t := by
        refine le_csInf hD_ne fun y hy => ?_
        by_contra hlt
        push Not at hlt
        have hyU : y ∈ U := mem_iUnion.mpr ⟨k₀, hk₀L.trans hy.1.1,
          hlt.le.trans (min_le_right _ _)⟩
        exact hy.2 hyU
      exact hmin_gt.trans_le hle
    have ht_lt_b : t < b := by
      rcases eq_or_lt_of_le htb with hEq | hlt
      · exfalso
        have hIco_b : Ico a b ⊆ U := hEq ▸ hIco_sub
        have hb_cl : b ∈ closure (Ico a b) := by
          rw [closure_Ico hab.ne]
          exact right_mem_Icc.mpr hab.le
        have hbU : b ∈ U := hU_closed.closure_eq ▸ closure_mono hIco_b hb_cl
        have hx₀_eq : x₀ = b := by
          rcases eq_or_lt_of_le hx₀_Icc.2 with h2 | hlt'
          · exact h2
          · exact absurd (hIco_b ⟨hx₀_Icc.1, hlt'⟩) hx₀_notU
        exact hx₀_notU (hx₀_eq ▸ hbU)
      · exact hlt
    have hno_cross : ∀ k, L k ≤ t → R k ≤ t := by
      intro k hkL
      by_contra htR
      push Not at htR
      have hmin_gt : t < min b (R k) := lt_min ht_lt_b htR
      have hle : min b (R k) ≤ t := by
        refine le_csInf hD_ne fun y hy => ?_
        by_contra hlt
        push Not at hlt
        rcases lt_or_ge y t with hyt | hyt
        · exact hy.2 (hIco_sub ⟨hy.1.1, hyt⟩)
        · exact hy.2 (mem_iUnion.mpr ⟨k, hkL.trans hyt, hlt.le.trans (min_le_right _ _)⟩)
      exact hmin_gt.not_ge hle
    set S_lt := Finset.univ.filter (fun k : Fin M => R k < t)
    set ε := if h : S_lt.Nonempty then
        min (t - a) (S_lt.inf' h (fun k => t - R k))
      else t - a
    have hε_pos : 0 < ε := by
      dsimp [ε]
      split_ifs with h
      · refine lt_min (sub_pos.mpr ht_gt_a) ?_
        rw [Finset.lt_inf'_iff]
        intro k hk
        exact sub_pos.mpr (Finset.mem_filter.mp hk).2
      · exact sub_pos.mpr ht_gt_a
    have hε_le_ta : ε ≤ t - a := by
      dsimp [ε]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hy_in : t - ε / 2 ∈ Ico a t := ⟨by linarith, by linarith⟩
    obtain ⟨k₁, hk₁L, hk₁R⟩ := mem_iUnion.mp (hIco_sub hy_in)
    have hk₁R_le : R k₁ ≤ t := hno_cross k₁ (by linarith)
    have hk₁R_eq : R k₁ = t := by
      rcases eq_or_lt_of_le hk₁R_le with hEq | hlt
      · exact hEq
      · exfalso
        have hk₁_in : k₁ ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hlt⟩
        have hne : S_lt.Nonempty := ⟨k₁, hk₁_in⟩
        have hε_le : ε ≤ t - R k₁ := by
          dsimp [ε]
          rw [dif_pos hne]
          exact (min_le_right _ _).trans (Finset.inf'_le (fun j => t - R j) hk₁_in)
        linarith
    obtain ⟨k₂, hk₂L, hk₂R⟩ := hchain k₁ (hk₁R_eq ▸ ht_gt_a) (hk₁R_eq ▸ ht_lt_b)
    exact (hno_cross k₂ (hk₁R_eq ▸ hk₂L)).not_gt (hk₁R_eq ▸ hk₂R)

/-- The finite critical set of distances determined by endpoints `P`. -/
private noncomputable def criticalGrid (P : Finset ℝ) : Finset ℝ :=
  insert 0 ((P ×ˢ P).image (fun pq => |pq.1 - pq.2|) ∪
    (P ×ˢ P).image (fun pq => |pq.1 - pq.2| / 2))

/-- Two positive parameters in the same open cell of `criticalGrid P` preserve all comparisons
between affine endpoint functions `p + s * α` (`p ∈ P`, `s ∈ {-1, 0, 1}`). -/
private lemma affine_lt_iff_of_same_cell {P : Finset ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hcell : ∀ e ∈ criticalGrid P, e ≠ α ∧ e ≠ β ∧ (e < α ↔ e < β))
    {p q : ℝ} (hp : p ∈ P) (hq : q ∈ P) {s₁ s₂ : ℤ}
    (hs₁ : s₁ = -1 ∨ s₁ = 0 ∨ s₁ = 1) (hs₂ : s₂ = -1 ∨ s₂ = 0 ∨ s₂ = 1) :
    p + (s₁ : ℝ) * α < q + (s₂ : ℝ) * α ↔ p + (s₁ : ℝ) * β < q + (s₂ : ℝ) * β := by
  have hcmp : ∀ a b : ℝ, a ∈ P → b ∈ P → ∀ c : ℝ, c = 1 ∨ c = 2 →
      (a - b < c * α ↔ a - b < c * β) ∧ (c * α < a - b ↔ c * β < a - b) := by
    intro a b ha hb c hc
    have hc_pos : 0 < c := by rcases hc with rfl | rfl <;> norm_num
    have hdiv_mem : |a - b| / c ∈ criticalGrid P := by
      rcases hc with rfl | rfl
      · simp only [div_one]
        refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    have hdiv := hcell _ hdiv_mem
    constructor
    · rcases le_or_gt (a - b) 0 with hle | hgt
      · constructor <;> intro _ <;> nlinarith
      · have habs : |a - b| = a - b := abs_of_pos hgt
        rw [← habs, ← div_lt_iff₀' hc_pos, ← div_lt_iff₀' hc_pos]
        exact hdiv.2.2
    · rcases le_or_gt (a - b) 0 with hle | hgt
      · constructor <;> intro _ <;> nlinarith
      · have habs : |a - b| = a - b := abs_of_pos hgt
        rw [← habs, ← lt_div_iff₀' hc_pos, ← lt_div_iff₀' hc_pos]
        constructor
        · intro hlt
          by_contra hge
          push Not at hge
          exact hlt.not_ge (hdiv.2.2.mpr (lt_of_le_of_ne hge hdiv.2.1)).le
        · intro hlt
          by_contra hge
          push Not at hge
          exact hlt.not_ge (hdiv.2.2.mp (lt_of_le_of_ne hge hdiv.1)).le
  have h1 := hcmp p q hp hq 1 (Or.inl rfl)
  have h2 := hcmp p q hp hq 2 (Or.inr rfl)
  have hq1 := hcmp q p hq hp 1 (Or.inl rfl)
  have hq2 := hcmp q p hq hp 2 (Or.inr rfl)
  rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl <;> push_cast
  · constructor <;> intro h <;> linarith
  · rw [show p + (-1 : ℝ) * α < q + 0 * α ↔ p - q < 1 * α by constructor <;> intro h <;> linarith,
      show p + (-1 : ℝ) * β < q + 0 * β ↔ p - q < 1 * β by constructor <;> intro h <;> linarith]
    exact h1.1
  · rw [show p + (-1 : ℝ) * α < q + 1 * α ↔ p - q < 2 * α by constructor <;> intro h <;> linarith,
      show p + (-1 : ℝ) * β < q + 1 * β ↔ p - q < 2 * β by constructor <;> intro h <;> linarith]
    exact h2.1
  · rw [show p + (0 : ℝ) * α < q + (-1 : ℝ) * α ↔ 1 * α < q - p by constructor <;> intro h <;> linarith,
      show p + (0 : ℝ) * β < q + (-1 : ℝ) * β ↔ 1 * β < q - p by constructor <;> intro h <;> linarith]
    exact hq1.2
  · constructor <;> intro h <;> linarith
  · rw [show p + (0 : ℝ) * α < q + 1 * α ↔ p - q < 1 * α by constructor <;> intro h <;> linarith,
      show p + (0 : ℝ) * β < q + 1 * β ↔ p - q < 1 * β by constructor <;> intro h <;> linarith]
    exact h1.1
  · rw [show p + (1 : ℝ) * α < q + (-1 : ℝ) * α ↔ 2 * α < q - p by constructor <;> intro h <;> linarith,
      show p + (1 : ℝ) * β < q + (-1 : ℝ) * β ↔ 2 * β < q - p by constructor <;> intro h <;> linarith]
    exact hq2.2
  · rw [show p + (1 : ℝ) * α < q + 0 * α ↔ 1 * α < q - p by constructor <;> intro h <;> linarith,
      show p + (1 : ℝ) * β < q + 0 * β ↔ 1 * β < q - p by constructor <;> intro h <;> linarith]
    exact hq1.2
  · constructor <;> intro h <;> linarith

/-- Membership in `centerOfDistances K` is constant on each open cell of `criticalGrid P`. -/
private lemma mem_centerOfDistances_iff_of_same_cell {N : ℕ} {u v : Fin N → ℝ}
    (huv : ∀ i, u i < v i)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcell : ∀ e ∈ criticalGrid (Finset.univ.image u ∪ Finset.univ.image v),
      e ≠ α ∧ e ≠ β ∧ (e < α ↔ e < β)) :
    α ∈ centerOfDistances (⋃ i, Icc (u i) (v i)) ↔
      β ∈ centerOfDistances (⋃ i, Icc (u i) (v i)) := by
  set K := ⋃ i, Icc (u i) (v i)
  set P := Finset.univ.image u ∪ Finset.univ.image v
  have huP : ∀ i, u i ∈ P := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
  have hvP : ∀ i, v i ∈ P := fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
  let L : ℝ → Fin (N + N) → ℝ := fun t k =>
    if h : k.1 < N then u ⟨k.1, h⟩ - t else u ⟨k.1 - N, by omega⟩ + t
  let R : ℝ → Fin (N + N) → ℝ := fun t k =>
    if h : k.1 < N then v ⟨k.1, h⟩ - t else v ⟨k.1 - N, by omega⟩ + t
  have hchar : ∀ t, 0 ≤ t → (t ∈ centerOfDistances K ↔
      ∀ i : Fin N, Icc (u i) (v i) ⊆ ⋃ k : Fin (N + N), Icc (L t k) (R t k)) := by
    intro t ht
    constructor
    · intro htC i x hx
      obtain ⟨y, hyK, hxy⟩ := htC.2 x (mem_iUnion.mpr ⟨i, hx⟩)
      obtain ⟨j, hj⟩ := mem_iUnion.mp hyK
      have hor : y = x + t ∨ y = x - t := by
        rcases (abs_eq ht).mp hxy with h | h
        · right; linarith
        · left; linarith
      rcases hor with rfl | rfl
      · refine mem_iUnion.mpr ⟨⟨j.1, by omega⟩, ?_⟩
        simp only [L, R, j.2, ↓reduceDIte, Fin.eta, mem_Icc]
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      · refine mem_iUnion.mpr ⟨⟨j.1 + N, by omega⟩, ?_⟩
        have hnot : ¬ (j.1 + N < N) := by omega
        have hsub : j.1 + N - N = j.1 := by omega
        simp only [L, R, hnot, ↓reduceDIte, hsub, Fin.eta, mem_Icc]
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · intro hsub
      refine ⟨ht, fun x hxK => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxK
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hsub i hi)
      by_cases hlt : k.1 < N
      · simp only [L, R, hlt, ↓reduceDIte, mem_Icc] at hk
        refine ⟨x + t, mem_iUnion.mpr ⟨⟨k.1, hlt⟩, by linarith [hk.1], by linarith [hk.2]⟩, ?_⟩
        rw [show x - (x + t) = -t by ring, abs_neg, abs_of_nonneg ht]
      · simp only [L, R, hlt, ↓reduceDIte, mem_Icc] at hk
        refine ⟨x - t, mem_iUnion.mpr ⟨⟨k.1 - N, by omega⟩, by linarith [hk.1], by linarith [hk.2]⟩, ?_⟩
        rw [show x - (x - t) = t by ring, abs_of_nonneg ht]
  have hL_form : ∀ k : Fin (N + N), ∃ p ∈ P, ∃ s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧
      ∀ t, L t k = p + (s : ℝ) * t := by
    intro k
    by_cases hlt : k.1 < N
    · exact ⟨u ⟨k.1, hlt⟩, huP _, -1, Or.inl rfl, fun t => by simp [L, hlt]; ring⟩
    · exact ⟨u ⟨k.1 - N, by omega⟩, huP _, 1, Or.inr (Or.inr rfl), fun t => by simp [L, hlt]⟩
  have hR_form : ∀ k : Fin (N + N), ∃ p ∈ P, ∃ s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧
      ∀ t, R t k = p + (s : ℝ) * t := by
    intro k
    by_cases hlt : k.1 < N
    · exact ⟨v ⟨k.1, hlt⟩, hvP _, -1, Or.inl rfl, fun t => by simp [R, hlt]; ring⟩
    · exact ⟨v ⟨k.1 - N, by omega⟩, hvP _, 1, Or.inr (Or.inr rfl), fun t => by simp [R, hlt]⟩
  have hle_iff : ∀ {p q : ℝ}, p ∈ P → q ∈ P → ∀ {s₁ s₂ : ℤ},
      (s₁ = -1 ∨ s₁ = 0 ∨ s₁ = 1) → (s₂ = -1 ∨ s₂ = 0 ∨ s₂ = 1) →
      (p + (s₁ : ℝ) * α ≤ q + (s₂ : ℝ) * α ↔ p + (s₁ : ℝ) * β ≤ q + (s₂ : ℝ) * β) := by
    intro p q hp hq s₁ s₂ hs₁ hs₂
    rw [← not_lt, ← not_lt]
    exact not_congr (affine_lt_iff_of_same_cell hα hβ hcell hq hp hs₂ hs₁)
  rw [hchar α hα.le, hchar β hβ.le]
  refine forall_congr' fun i => ?_
  rw [Icc_subset_biUnion_Icc_iff (huv i), Icc_subset_biUnion_Icc_iff (huv i)]
  refine and_congr ?_ ?_
  · refine exists_congr fun k => ?_
    obtain ⟨pL, hpL, sL, hsL, hLk⟩ := hL_form k
    obtain ⟨pR, hpR, sR, hsR, hRk⟩ := hR_form k
    rw [hLk α, hLk β, hRk α, hRk β]
    have h1 := hle_iff hpL (huP i) hsL (Or.inr (Or.inl rfl))
    have h2 := affine_lt_iff_of_same_cell hα hβ hcell (huP i) hpR (Or.inr (Or.inl rfl)) hsR
    simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
    exact and_congr h1 h2
  · refine forall_congr' fun k₁ => ?_
    obtain ⟨pR₁, hpR₁, sR₁, hsR₁, hRk₁⟩ := hR_form k₁
    rw [hRk₁ α, hRk₁ β]
    have h1 := affine_lt_iff_of_same_cell hα hβ hcell (huP i) hpR₁ (Or.inr (Or.inl rfl)) hsR₁
    have h2 := affine_lt_iff_of_same_cell hα hβ hcell hpR₁ (hvP i) hsR₁ (Or.inr (Or.inl rfl))
    simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
    refine imp_congr h1 (imp_congr h2 (exists_congr fun k₂ => ?_))
    obtain ⟨pL₂, hpL₂, sL₂, hsL₂, hLk₂⟩ := hL_form k₂
    obtain ⟨pR₂, hpR₂, sR₂, hsR₂, hRk₂⟩ := hR_form k₂
    rw [hLk₂ α, hLk₂ β, hRk₂ α, hRk₂ β]
    exact and_congr (hle_iff hpL₂ hpR₁ hsL₂ hsR₁)
      (affine_lt_iff_of_same_cell hα hβ hcell hpR₁ hpR₂ hsR₁ hsR₂)

/-- Step 4: For a finite union of nondegenerate closed intervals `K`, `centerOfDistances K` has
finitely many connected components. -/
lemma centerOfDistances_finite_components {N : ℕ} {u v : Fin N → ℝ}
    (huv : ∀ i, u i < v i) :
    Finite (ConnectedComponents (centerOfDistances (⋃ i, Icc (u i) (v i)))) := by
  set K := ⋃ i, Icc (u i) (v i)
  set P := Finset.univ.image u ∪ Finset.univ.image v
  set E := criticalGrid P
  have h0E : (0 : ℝ) ∈ E := Finset.mem_insert_self 0 _
  let tag : centerOfDistances K → ℕ × Bool := fun x =>
    ((E.filter (fun e => e < x.1)).card, decide (x.1 ∈ E))
  have htag_same : ∀ x y : centerOfDistances K, tag x = tag y →
      ConnectedComponents.mk x = ConnectedComponents.mk y := by
    intro x y hxy
    have hcard : (E.filter (fun e => e < x.1)).card = (E.filter (fun e => e < y.1)).card :=
      congrArg Prod.fst hxy
    have hdec : decide (x.1 ∈ E) = decide (y.1 ∈ E) := congrArg Prod.snd hxy
    have hiff : ∀ e ∈ E, e < x.1 ↔ e < y.1 := by
      rcases le_or_gt x.1 y.1 with hle | hlt
      · have hsub : E.filter (fun e => e < x.1) ⊆ E.filter (fun e => e < y.1) :=
          fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
            (Finset.mem_filter.mp he).2.trans_le hle⟩
        have hEq := Finset.eq_of_subset_of_card_le hsub hcard.ge
        intro e he
        simpa [he] using Finset.ext_iff.mp hEq e
      · have hsub : E.filter (fun e => e < y.1) ⊆ E.filter (fun e => e < x.1) :=
          fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
            (Finset.mem_filter.mp he).2.trans hlt⟩
        have hEq := Finset.eq_of_subset_of_card_le hsub hcard.le
        intro e he
        simpa [he] using (Finset.ext_iff.mp hEq e).symm
    by_cases hxE : x.1 ∈ E
    · have hyE : y.1 ∈ E := of_decide_eq_true (hdec.symm.trans (decide_eq_true hxE))
      have hEq : x.1 = y.1 := by
        rcases lt_trichotomy x.1 y.1 with hlt | hEq | hgt
        · exact absurd ((hiff x.1 hxE).mpr hlt) (lt_irrefl _)
        · exact hEq
        · exact absurd ((hiff y.1 hyE).mp hgt) (lt_irrefl _)
      exact congrArg ConnectedComponents.mk (Subtype.ext hEq)
    · have hyE : y.1 ∉ E := fun h => hxE (of_decide_eq_true (hdec.trans (decide_eq_true h)))
      have hx_pos : 0 < x.1 := lt_of_le_of_ne x.2.1 (fun h => hxE (h ▸ h0E))
      have hy_pos : 0 < y.1 := lt_of_le_of_ne y.2.1 (fun h => hyE (h ▸ h0E))
      have hIcc_sub : Icc (min x.1 y.1) (max x.1 y.1) ⊆ centerOfDistances K := by
        intro z hz
        have hz_pos : 0 < z := (lt_min hx_pos hy_pos).trans_le hz.1
        have hcell : ∀ e ∈ E, e ≠ x.1 ∧ e ≠ z ∧ (e < x.1 ↔ e < z) := by
          intro e he
          have hex : e ≠ x.1 := fun h => hxE (h ▸ he)
          have hey : e ≠ y.1 := fun h => hyE (h ▸ he)
          have hez_iff : e < x.1 ↔ e < z := by
            constructor
            · intro hlt
              have hlt' : e < y.1 := (hiff e he).mp hlt
              exact (lt_min hlt hlt').trans_le hz.1
            · intro hlt
              by_contra hge
              push Not at hge
              have hge_y : y.1 ≤ e := by
                by_contra hlt'
                push Not at hlt'
                exact hge.not_gt ((hiff e he).mpr hlt')
              have hmax_le : max x.1 y.1 ≤ e := max_le hge hge_y
              linarith [hz.2]
          have hez : e ≠ z := by
            intro h
            subst h
            rcases lt_or_gt_of_ne hex with hlt | hgt
            · exact (lt_irrefl e) (hez_iff.mp hlt)
            · have hlt_y : y.1 < e := by
                rcases lt_or_gt_of_ne hey with h1 | h2
                · exact absurd ((hiff e he).mpr h1) hgt.not_gt
                · exact h2
              have hmax_lt : max x.1 y.1 < e := max_lt hgt hlt_y
              linarith [hz.2]
          exact ⟨hex, hez, hez_iff⟩
        exact (mem_centerOfDistances_iff_of_same_cell huv hx_pos hz_pos hcell).mp x.2
      have hconn_sub : IsPreconnected ((Subtype.val : centerOfDistances K → ℝ) ⁻¹'
          Icc (min x.1 y.1) (max x.1 y.1)) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image]
        have hImg : (Subtype.val : centerOfDistances K → ℝ) ''
            ((Subtype.val : centerOfDistances K → ℝ) ⁻¹' Icc (min x.1 y.1) (max x.1 y.1)) =
            Icc (min x.1 y.1) (max x.1 y.1) := by
          rw [image_preimage_eq_inter_range, Subtype.range_coe]
          exact inter_eq_left.mpr hIcc_sub
        rw [hImg]
        exact isPreconnected_Icc
      have hx_in : x ∈ (Subtype.val : centerOfDistances K → ℝ) ⁻¹'
          Icc (min x.1 y.1) (max x.1 y.1) := ⟨min_le_left _ _, le_max_left _ _⟩
      have hy_in : y ∈ (Subtype.val : centerOfDistances K → ℝ) ⁻¹'
          Icc (min x.1 y.1) (max x.1 y.1) := ⟨min_le_right _ _, le_max_right _ _⟩
      rw [ConnectedComponents.coe_eq_coe']
      exact hconn_sub.subset_connectedComponent hy_in hx_in
  set S : Finset (ℕ × Bool) := Finset.range (E.card + 1) ×ˢ {false, true}
  have huniv_sub : (univ : Set (ConnectedComponents (centerOfDistances K))) ⊆
      ⋃ p ∈ (S : Set (ℕ × Bool)), {c | ∃ x, tag x = p ∧ ConnectedComponents.mk x = c} := by
    intro c _
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine mem_iUnion₂.mpr ⟨tag x, ?_, x, rfl, rfl⟩
    simp only [Finset.mem_coe, S, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, by cases decide (x.1 ∈ E) <;> simp⟩
    exact Nat.lt_succ_of_le (Finset.card_filter_le E _)
  have hfin : (univ : Set (ConnectedComponents (centerOfDistances K))).Finite := by
    refine (S.finite_toSet.biUnion fun p _ => ?_).subset huniv_sub
    refine Set.Subsingleton.finite ?_
    rintro c₁ ⟨x₁, hx₁, rfl⟩ c₂ ⟨x₂, hx₂, rfl⟩
    exact htag_same x₁ x₂ (hx₁.trans hx₂.symm)
  exact Set.finite_univ_iff.mp hfin

/-- **Theorem A1 (Center of Distances Rigidity).**
For any nonempty compact `K ⊆ ℝ` and `r > 0`, if `[0, r] ⊆ centerOfDistances K`, then `K` is a
finite union of pairwise disjoint closed intervals of length at least `2 * r`, and
`centerOfDistances K` has finitely many connected components. -/
theorem centerOfDistances_rigidity {K : Set ℝ} {r : ℝ}
    (hcomp : IsCompact K) (hne : K.Nonempty) (hr : 0 < r)
    (hIcc : Icc 0 r ⊆ centerOfDistances K) :
    (∃ (N : ℕ) (u v : Fin N → ℝ),
      (∀ i, 2 * r ≤ v i - u i) ∧
      (∀ i j, i < j → v i < u j) ∧
      K = ⋃ i, Icc (u i) (v i)) ∧
    Finite (ConnectedComponents (centerOfDistances K)) := by
  obtain ⟨N, u, v, hlen, hsep, hEq⟩ := compact_eq_biUnion_Icc_of_Icc_subset hcomp hne hr hIcc
  refine ⟨⟨N, u, v, hlen, hsep, hEq⟩, ?_⟩
  rw [hEq]
  exact centerOfDistances_finite_components fun i => by linarith [hlen i]

/-- Explicit compact counterexample to Problem 34 of Głąb–Prus-Wiśniowski. -/
def problem34Counterexample : Set ℝ :=
  Icc (0 : ℝ) 1 ∪ {2} ∪ range (fun n : ℕ => 2 + 1 / ((n : ℝ) + 1))

/-- **Theorem A2 (Disproof of Problem 34).**
The compact set `C = [0, 1] ∪ {2} ∪ {2 + 1/(n+1) : n ∈ ℕ}` satisfies `0 ∈ C ⊆ [0, ∞)`,
yet no compact set `K ⊆ ℝ` has `centerOfDistances K = C`. -/
theorem problem34_disproof :
    IsCompact problem34Counterexample ∧
    (0 : ℝ) ∈ problem34Counterexample ∧
    problem34Counterexample ⊆ Ici 0 ∧
    ∀ K : Set ℝ, IsCompact K → centerOfDistances K ≠ problem34Counterexample := by
  have htend : Tendsto (fun n : ℕ => 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have hcomp_tail : IsCompact ({2} ∪ range (fun n : ℕ => 2 + 1 / ((n : ℝ) + 1))) := by
    rw [← insert_eq]
    exact htend.isCompact_insert_range
  have hcomp : IsCompact problem34Counterexample := by
    rw [problem34Counterexample, union_assoc]
    exact isCompact_Icc.union hcomp_tail
  have h0_mem : (0 : ℝ) ∈ problem34Counterexample :=
    Or.inl (Or.inl ⟨le_rfl, zero_le_one⟩)
  have hsub : problem34Counterexample ⊆ Ici 0 := by
    intro x hx
    rw [mem_Ici]
    rcases hx with (hx | hx) | ⟨n, rfl⟩
    · exact hx.1
    · rw [mem_singleton_iff] at hx
      linarith
    · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine ⟨hcomp, h0_mem, hsub, fun K hK hEq => ?_⟩
  have hKne : K.Nonempty := by
    by_contra hEmpty
    rw [not_nonempty_iff_eq_empty] at hEmpty
    subst hEmpty
    have h4 : (4 : ℝ) ∈ centerOfDistances ∅ := ⟨by norm_num, fun _ hx => hx.elim⟩
    rw [hEq] at h4
    rcases h4 with (h | h) | ⟨n, hn⟩
    · linarith [h.2]
    · simp only [mem_singleton_iff] at h
      linarith
    · have : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      linarith
  have hIcc : Icc (0 : ℝ) 1 ⊆ centerOfDistances K := by
    rw [hEq]
    intro x hx
    exact Or.inl (Or.inl hx)
  have hfin : Finite (ConnectedComponents (centerOfDistances K)) :=
    (centerOfDistances_rigidity hK hKne zero_lt_one hIcc).2
  rw [hEq] at hfin
  let pt : ℕ → problem34Counterexample := fun n =>
    ⟨2 + 1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩
  have hne_of_lt : ∀ m n : ℕ, m < n →
      ConnectedComponents.mk (pt m) ≠ ConnectedComponents.mk (pt n) := by
    intro m n hlt hmn
    set mid : ℝ := 2 + 1 / ((m : ℝ) + 3 / 2)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmid_pos : (0 : ℝ) < (m : ℝ) + 3 / 2 := by positivity
    have hlt_right : mid < (pt m).1 := by
      dsimp [mid, pt]
      have h1 : 1 / ((m : ℝ) + 3 / 2) < 1 / ((m : ℝ) + 1) :=
        one_div_lt_one_div_of_lt hm_pos (by linarith)
      linarith
    have hlt_left : (pt n).1 < mid := by
      dsimp [mid, pt]
      have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      have h1 : 1 / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 3 / 2) :=
        one_div_lt_one_div_of_lt hmid_pos (by linarith)
      linarith
    have hmid_not : mid ∉ problem34Counterexample := by
      rintro ((h | h) | ⟨k, hk⟩)
      · have : (0 : ℝ) < 1 / ((m : ℝ) + 3 / 2) := by positivity
        linarith [h.2]
      · simp only [mem_singleton_iff] at h
        have : (0 : ℝ) < 1 / ((m : ℝ) + 3 / 2) := by positivity
        dsimp [mid] at h
        linarith
      · have hk_eq : (k : ℝ) + 1 = (m : ℝ) + 3 / 2 := by
          dsimp [mid] at hk
          have h1 : ((k : ℝ) + 1)⁻¹ = ((m : ℝ) + 3 / 2)⁻¹ := by
            simp only [← one_div]; linarith
          exact inv_inj.mp h1
        have h2k : (2 * k + 2 : ℕ) = 2 * m + 3 := by
          have : ((2 * k + 2 : ℕ) : ℝ) = ((2 * m + 3 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    have hconn : IsConnected (Subtype.val '' connectedComponent (pt n)) :=
      isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hm_in : (pt m).1 ∈ Subtype.val '' connectedComponent (pt n) :=
      ⟨pt m, ConnectedComponents.coe_eq_coe'.mp hmn, rfl⟩
    have hn_in : (pt n).1 ∈ Subtype.val '' connectedComponent (pt n) :=
      ⟨pt n, mem_connectedComponent, rfl⟩
    have hmid_in : mid ∈ Subtype.val '' connectedComponent (pt n) :=
      hconn.Icc_subset hn_in hm_in ⟨hlt_left.le, hlt_right.le⟩
    obtain ⟨z, _, hz⟩ := hmid_in
    exact hmid_not (hz ▸ z.2)
  have hinj : Function.Injective (fun n : ℕ => ConnectedComponents.mk (pt n)) := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hne_of_lt m n hlt hmn
    · exact hne_of_lt n m hgt hmn.symm
  have : Finite ℕ := Finite.of_injective _ hinj
  exact _root_.not_finite ℕ

/-- **Theorem A3 (Sharp Positive Contrast for Problem 34).**
When the interval in `C` is separated from `0`, specifically for any compact
`C ⊆ {0} ∪ [M/2, M]` with `0, M ∈ C` (`M > 0`), the explicit compact set
`K = (C ∪ [M, 3M] ∪ (4M - C)) ∪ [100M, 102M] ∪ [250M, 252M]` satisfies `centerOfDistances K = C`. -/
theorem problem34_positive_contrast {M : ℝ} (hM : 0 < M) {C : Set ℝ}
    (hC_comp : IsCompact C) (h0C : (0 : ℝ) ∈ C) (hMC : M ∈ C)
    (hC_sub : C ⊆ ({0} : Set ℝ) ∪ Icc (M / 2) M) :
    let K : Set ℝ :=
      C ∪ Icc M (3 * M) ∪ ((fun c => 4 * M - c) '' C) ∪
        Icc (100 * M) (102 * M) ∪ Icc (250 * M) (252 * M)
    IsCompact K ∧ centerOfDistances K = C := by
  intro K
  have hC_bounds : ∀ c ∈ C, 0 ≤ c ∧ c ≤ M := by
    intro c hc
    rcases hC_sub hc with rfl | ⟨h1, h2⟩
    · exact ⟨le_rfl, hM.le⟩
    · exact ⟨by linarith, h2⟩
  have hK_comp : IsCompact K := by
    have h1 : IsCompact ((fun c => 4 * M - c) '' C) :=
      hC_comp.image (continuous_const.sub continuous_id)
    exact (((hC_comp.union isCompact_Icc).union h1).union isCompact_Icc).union isCompact_Icc
  refine ⟨hK_comp, ?_⟩
  ext α
  constructor
  · intro hα
    have hK_blocks : ∀ y ∈ K,
        (0 ≤ y ∧ y ≤ 4 * M) ∨ (100 * M ≤ y ∧ y ≤ 102 * M) ∨ (250 * M ≤ y ∧ y ≤ 252 * M) := by
      intro y hy
      rcases hy with (((hy | hy) | ⟨c, hc, rfl⟩) | hy) | hy
      · left; obtain ⟨h1, h2⟩ := hC_bounds y hy; exact ⟨h1, by linarith⟩
      · left; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · left; obtain ⟨h1, h2⟩ := hC_bounds c hc; exact ⟨by linarith, by linarith⟩
      · right; left; exact hy
      · right; right; exact hy
    have h2M_mem : 2 * M ∈ K :=
      Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith⟩)))
    have h101_mem : 101 * M ∈ K :=
      Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    have h251_mem : 251 * M ∈ K :=
      Or.inr ⟨by linarith, by linarith⟩
    obtain ⟨y₁, hy₁K, hy₁⟩ := hα.2 (2 * M) h2M_mem
    obtain ⟨y₂, hy₂K, hy₂⟩ := hα.2 (101 * M) h101_mem
    obtain ⟨y₃, hy₃K, hy₃⟩ := hα.2 (251 * M) h251_mem
    have hα1 : α ≤ 2 * M ∨ (98 * M ≤ α ∧ α ≤ 100 * M) ∨ (248 * M ≤ α ∧ α ≤ 250 * M) := by
      rcases hK_blocks y₁ hy₁K with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rcases abs_cases (2 * M - y₁) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
      · right; left; rcases abs_cases (2 * M - y₁) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> constructor <;> linarith
      · right; right; rcases abs_cases (2 * M - y₁) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> constructor <;> linarith
    have hα2 : α ≤ M ∨ (97 * M ≤ α ∧ α ≤ 101 * M) ∨ (149 * M ≤ α ∧ α ≤ 151 * M) := by
      rcases hK_blocks y₂ hy₂K with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; rcases abs_cases (101 * M - y₂) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> constructor <;> linarith
      · left; rcases abs_cases (101 * M - y₂) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
      · right; right; rcases abs_cases (101 * M - y₂) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> constructor <;> linarith
    have hα3 : α ≤ M ∨ (149 * M ≤ α ∧ α ≤ 151 * M) ∨ (247 * M ≤ α ∧ α ≤ 251 * M) := by
      rcases hK_blocks y₃ hy₃K with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; rcases abs_cases (251 * M - y₃) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> constructor <;> linarith
      · right; left; rcases abs_cases (251 * M - y₃) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> constructor <;> linarith
      · left; rcases abs_cases (251 * M - y₃) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
    have hα_le_M : α ≤ M := by
      rcases hα2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact h2
      · rcases hα3 with h3 | ⟨h3a, _⟩ | ⟨h3a, _⟩ <;> linarith
      · rcases hα1 with h1 | ⟨_, h1b⟩ | ⟨h1a, _⟩ <;> linarith
    have h0_mem : (0 : ℝ) ∈ K := Or.inl (Or.inl (Or.inl (Or.inl h0C)))
    obtain ⟨y, hyK, hy⟩ := hα.2 0 h0_mem
    have hy0 : 0 ≤ y := by
      rcases hK_blocks y hyK with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hy_eq : y = α := by
      rw [zero_sub, abs_neg, abs_of_nonneg hy0] at hy
      exact hy
    rw [← hy_eq]
    rcases hyK with (((hyC | hyI) | ⟨c, hc, hce⟩) | hyI) | hyI
    · exact hyC
    · have : y = M := by linarith [hyI.1, hy_eq, hα_le_M]
      exact this ▸ hMC
    · obtain ⟨_, h2⟩ := hC_bounds c hc
      linarith [hy_eq, hα_le_M]
    · linarith [hyI.1, hy_eq, hα_le_M]
    · linarith [hyI.1, hy_eq, hα_le_M]
  · intro hαC
    rcases hC_sub hαC with rfl | ⟨hα_lo, hα_hi⟩
    · exact ⟨le_rfl, fun x hx => ⟨x, hx, by simp⟩⟩
    · refine ⟨by linarith, fun x hx => ?_⟩
      rcases hx with (((hxC | hxI) | ⟨c, hc, rfl⟩) | hxI) | hxI
      · rcases hC_sub hxC with rfl | ⟨hx_lo, hx_hi⟩
        · exact ⟨α, Or.inl (Or.inl (Or.inl (Or.inl hαC))), by
            rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]⟩
        · exact ⟨x + α, Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith⟩))), by
            rw [show x - (x + α) = -α by ring, abs_neg, abs_of_nonneg (by linarith)]⟩
      · rcases le_or_gt x (2 * M) with hle | hgt
        · exact ⟨x + α, Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith [hxI.1], by linarith⟩))), by
            rw [show x - (x + α) = -α by ring, abs_neg, abs_of_nonneg (by linarith)]⟩
        · exact ⟨x - α, Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith [hxI.2]⟩))), by
            rw [show x - (x - α) = α by ring, abs_of_nonneg (by linarith)]⟩
      · rcases hC_sub hc with rfl | ⟨hc_lo, hc_hi⟩
        · exact ⟨4 * M - α, Or.inl (Or.inl (Or.inr ⟨α, hαC, rfl⟩)), by
            rw [show (4 * M - 0) - (4 * M - α) = α by ring, abs_of_nonneg (by linarith)]⟩
        · exact ⟨4 * M - c - α, Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith⟩))), by
            rw [show (4 * M - c) - (4 * M - c - α) = α by ring, abs_of_nonneg (by linarith)]⟩
      · rcases le_or_gt x (101 * M) with hle | hgt
        · exact ⟨x + α, Or.inl (Or.inr ⟨by linarith [hxI.1], by linarith⟩), by
            rw [show x - (x + α) = -α by ring, abs_neg, abs_of_nonneg (by linarith)]⟩
        · exact ⟨x - α, Or.inl (Or.inr ⟨by linarith, by linarith [hxI.2]⟩), by
            rw [show x - (x - α) = α by ring, abs_of_nonneg (by linarith)]⟩
      · rcases le_or_gt x (251 * M) with hle | hgt
        · exact ⟨x + α, Or.inr ⟨by linarith [hxI.1], by linarith⟩, by
            rw [show x - (x + α) = -α by ring, abs_neg, abs_of_nonneg (by linarith)]⟩
        · exact ⟨x - α, Or.inr ⟨by linarith, by linarith [hxI.2]⟩, by
            rw [show x - (x - α) = α by ring, abs_of_nonneg (by linarith)]⟩

/-! ## Part B: Shared Telescoping Block Framework for Problem 23 -/

/-- The achievement set (set of all subsums) of a real series `x : ℕ → ℝ`. -/
def achievementSet (x : ℕ → ℝ) : Set ℝ :=
  {s | ∃ ε : ℕ → Bool, HasSum (fun n => if ε n then x n else 0) s}

/-- For any nonnegative summable series, the achievement set is compact. -/
lemma isCompact_achievementSet {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n) (hx_sum : Summable x) :
    IsCompact (achievementSet x) := by
  let φ : (ℕ → Bool) → ℝ := fun ε => ∑' n, if ε n then x n else 0
  have hφ_cont : Continuous φ := by
    refine continuous_tsum (u := x) ?_ hx_sum ?_
    · intro n
      have h1 : Continuous (fun b : Bool => if b then x n else 0) := continuous_of_discreteTopology
      exact h1.comp (continuous_apply n)
    · intro n ε
      cases ε n <;> simp [Real.norm_eq_abs, abs_of_nonneg (hx_nonneg n), hx_nonneg n]
  have hrange : achievementSet x = range φ := by
    ext s
    constructor
    · rintro ⟨ε, hε⟩
      exact ⟨ε, hε.tsum_eq⟩
    · rintro ⟨ε, rfl⟩
      refine ⟨ε, (hx_sum.of_nonneg_of_le (fun n => by cases ε n <;> simp [hx_nonneg n])
        (fun n => by cases ε n <;> simp [hx_nonneg n])).hasSum⟩
  rw [hrange]
  exact isCompact_range hφ_cont

/-- Cumulative block offsets `0, len 0, len 0 + len 1, ...`. -/
private def blockOffset (len : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockOffset len k + len k

private lemma blockOffset_strictMono {len : ℕ → ℕ} (hlen : ∀ k, 0 < len k) :
    StrictMono (blockOffset len) :=
  strictMono_nat_of_lt_succ fun k => Nat.lt_add_of_pos_right (hlen k)

/-- Flatten `(k, j)` with `j : Fin (len k)` into `ℕ`. -/
private def blockEncode (len : ℕ → ℕ) (p : Σ k : ℕ, Fin (len k)) : ℕ :=
  blockOffset len p.1 + p.2.1

/-- Decode `n : ℕ` into `(k, j)` with `j : Fin (len k)`. -/
private def blockDecode (len : ℕ → ℕ) (hlen : ∀ k, 0 < len k) : ℕ → Σ k : ℕ, Fin (len k)
  | 0 => ⟨0, ⟨0, hlen 0⟩⟩
  | n + 1 =>
    let p := blockDecode len hlen n
    if h : p.2.1 + 1 < len p.1 then ⟨p.1, ⟨p.2.1 + 1, h⟩⟩
    else ⟨p.1 + 1, ⟨0, hlen (p.1 + 1)⟩⟩

private lemma blockEncode_decode (len : ℕ → ℕ) (hlen : ∀ k, 0 < len k) (n : ℕ) :
    blockEncode len (blockDecode len hlen n) = n := by
  induction n with
  | zero => simp [blockEncode, blockDecode, blockOffset]
  | succ n ih =>
    dsimp [blockDecode]
    split_ifs with h
    · simp only [blockEncode] at ih ⊢
      omega
    · simp only [blockEncode, blockOffset] at ih ⊢
      have hlt := (blockDecode len hlen n).2.2
      omega

private lemma blockEncode_injective {len : ℕ → ℕ} (hlen : ∀ k, 0 < len k) :
    Function.Injective (blockEncode len) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hEq
  dsimp only [blockEncode] at hEq
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have h1 : blockOffset len (k₁ + 1) ≤ blockOffset len k₂ :=
        (blockOffset_strictMono hlen).monotone hlt
      simp only [blockOffset] at h1
      omega
    · rfl
    · have h1 : blockOffset len (k₂ + 1) ≤ blockOffset len k₁ :=
        (blockOffset_strictMono hlen).monotone hgt
      simp only [blockOffset] at h1
      omega
  subst hk
  have hj : j₁.1 = j₂.1 := by omega
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))

/-- Equivalence between blocked indices `Σ k, Fin (len k)` and `ℕ`. -/
private def blockEquiv (len : ℕ → ℕ) (hlen : ∀ k, 0 < len k) : (Σ k : ℕ, Fin (len k)) ≃ ℕ where
  toFun := blockEncode len
  invFun := blockDecode len hlen
  left_inv _ := blockEncode_injective hlen (blockEncode_decode len hlen _)
  right_inv n := blockEncode_decode len hlen n

/-- Concatenated positive block series `b_{k,j} * scale (k + 1)`. -/
def blockSeries (len : ℕ → ℕ) (hlen : ∀ k, 0 < len k)
    (blockInt : ∀ k, Fin (len k) → ℕ) (scale : ℕ → ℝ) (n : ℕ) : ℝ :=
  let p := (blockEquiv len hlen).symm n
  (blockInt p.1 p.2 : ℝ) * scale (p.1 + 1)

/-- Finite set of integer subset sums of block `k`. -/
def blockSums (len : ℕ → ℕ) (blockInt : ∀ k, Fin (len k) → ℕ) (k : ℕ) : Set ℕ :=
  {m | ∃ b : Fin (len k) → Bool, m = ∑ j : Fin (len k), if b j then blockInt k j else 0}

/-- Tail achievement set starting from block `k`. -/
def blockTailSet (len : ℕ → ℕ) (blockInt : ∀ k, Fin (len k) → ℕ) (scale : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  {s | ∃ c : ℕ → ℕ, (∀ j, c j ∈ blockSums len blockInt (k + j)) ∧
    HasSum (fun j => (c j : ℝ) * scale (k + j + 1)) s}

/-- Telescoping tail sum identity: if `S_k * scale (k+1) = (3/2) * (scale k - scale (k+1))`
and `scale → 0`, then `∑' j, S_{k+j} * scale (k+j+1) = (3/2) * scale k`. -/
private lemma hasSum_telescoping_blocks {S : ℕ → ℕ} {scale : ℕ → ℝ}
    (hscale_nonneg : ∀ k, 0 ≤ scale k)
    (hscale_zero : Tendsto scale atTop (𝓝 0))
    (htele : ∀ k, (S k : ℝ) * scale (k + 1) = (3 / 2 : ℝ) * (scale k - scale (k + 1))) (k : ℕ) :
    HasSum (fun j => (S (k + j) : ℝ) * scale (k + j + 1)) ((3 / 2 : ℝ) * scale k) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg (Nat.cast_nonneg _) (hscale_nonneg _))]
  have hsum_eq : ∀ N : ℕ, ∑ j ∈ Finset.range N, (S (k + j) : ℝ) * scale (k + j + 1) =
      (3 / 2 : ℝ) * scale k - (3 / 2 : ℝ) * scale (k + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, htele (k + N)]
      have hidx : k + N + 1 = k + (N + 1) := by omega
      rw [hidx]
      ring
  simp_rw [hsum_eq]
  have hshift : Tendsto (fun N : ℕ => scale (k + N)) atTop (𝓝 0) := by
    have h1 := hscale_zero.comp (tendsto_add_atTop_nat k)
    have hfun : (scale ∘ fun a => a + k) = fun N => scale (k + N) :=
      funext fun N => by simp [add_comm]
    rwa [hfun] at h1
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hshift)

private lemma summable_telescoping_blocks_zero {S : ℕ → ℕ} {scale : ℕ → ℝ}
    (hscale_nonneg : ∀ k, 0 ≤ scale k)
    (hscale_zero : Tendsto scale atTop (𝓝 0))
    (htele : ∀ k, (S k : ℝ) * scale (k + 1) = (3 / 2 : ℝ) * (scale k - scale (k + 1))) :
    Summable (fun k => (S k : ℝ) * scale (k + 1)) := by
  have h := (hasSum_telescoping_blocks hscale_nonneg hscale_zero htele 0).summable
  have hfun : (fun j => (S (0 + j) : ℝ) * scale (0 + j + 1)) = fun k => (S k : ℝ) * scale (k + 1) :=
    funext fun j => by simp
  rwa [hfun] at h

private lemma blockSeries_apply_equiv {len : ℕ → ℕ} {hlen : ∀ k, 0 < len k}
    {blockInt : ∀ k, Fin (len k) → ℕ} {scale : ℕ → ℝ} (p : Σ k : ℕ, Fin (len k)) :
    blockSeries len hlen blockInt scale (blockEquiv len hlen p) =
      (blockInt p.1 p.2 : ℝ) * scale (p.1 + 1) := by
  dsimp only [blockSeries]
  rw [Equiv.symm_apply_apply]

private lemma blockSeries_summable {len : ℕ → ℕ} {hlen : ∀ k, 0 < len k}
    {blockInt : ∀ k, Fin (len k) → ℕ} {scale : ℕ → ℝ}
    (hscale_nonneg : ∀ k, 0 ≤ scale k)
    (hsum : Summable (fun k => ((∑ j : Fin (len k), blockInt k j : ℕ) : ℝ) * scale (k + 1))) :
    Summable (blockSeries len hlen blockInt scale) := by
  rw [← (blockEquiv len hlen).summable_iff]
  change Summable (fun p : Σ k : ℕ, Fin (len k) =>
    blockSeries len hlen blockInt scale (blockEquiv len hlen p))
  have hnonneg : ∀ p : Σ k : ℕ, Fin (len k),
      0 ≤ blockSeries len hlen blockInt scale (blockEquiv len hlen p) := fun p => by
    rw [blockSeries_apply_equiv]
    exact mul_nonneg (Nat.cast_nonneg _) (hscale_nonneg _)
  rw [summable_sigma_of_nonneg hnonneg]
  refine ⟨fun k => (hasSum_fintype _).summable, ?_⟩
  have hfun : (fun k => ∑' j : Fin (len k),
      blockSeries len hlen blockInt scale (blockEquiv len hlen ⟨k, j⟩)) =
      fun k => ((∑ j : Fin (len k), blockInt k j : ℕ) : ℝ) * scale (k + 1) := by
    funext k
    simp_rw [blockSeries_apply_equiv, tsum_fintype, ← Finset.sum_mul, Nat.cast_sum]
  rw [hfun]
  exact hsum

private lemma achievementSet_blockSeries_eq_tailSet_zero {len : ℕ → ℕ} {hlen : ∀ k, 0 < len k}
    {blockInt : ∀ k, Fin (len k) → ℕ} {scale : ℕ → ℝ}
    (hscale_nonneg : ∀ k, 0 ≤ scale k)
    (hsum : Summable (fun k => ((∑ j : Fin (len k), blockInt k j : ℕ) : ℝ) * scale (k + 1))) :
    achievementSet (blockSeries len hlen blockInt scale) = blockTailSet len blockInt scale 0 := by
  have hfull := blockSeries_summable (hlen := hlen) hscale_nonneg hsum
  ext s
  constructor
  · rintro ⟨ε, hε⟩
    have hε' : HasSum (fun p : Σ k : ℕ, Fin (len k) =>
        if ε (blockEquiv len hlen p) then (blockInt p.1 p.2 : ℝ) * scale (p.1 + 1) else 0) s := by
      have h1 := (blockEquiv len hlen).hasSum_iff.mpr hε
      have hfun : ((fun n => if ε n then blockSeries len hlen blockInt scale n else 0) ∘
          ⇑(blockEquiv len hlen)) =
          fun p : Σ k : ℕ, Fin (len k) =>
            if ε (blockEquiv len hlen p) then (blockInt p.1 p.2 : ℝ) * scale (p.1 + 1) else 0 := by
        funext p
        dsimp only [Function.comp_apply]
        rw [blockSeries_apply_equiv]
      rwa [hfun] at h1
    let c : ℕ → ℕ := fun k =>
      ∑ j : Fin (len k), if ε (blockEquiv len hlen ⟨k, j⟩) then blockInt k j else 0
    refine ⟨c, fun k => ?_, ?_⟩
    · rw [zero_add]
      exact ⟨fun j => ε (blockEquiv len hlen ⟨k, j⟩), rfl⟩
    · have hinner : ∀ k : ℕ, HasSum (fun j : Fin (len k) =>
          if ε (blockEquiv len hlen ⟨k, j⟩) then (blockInt k j : ℝ) * scale (k + 1) else 0)
          ((c k : ℝ) * scale (k + 1)) := by
        intro k
        have hEq : ∑ j : Fin (len k),
            (if ε (blockEquiv len hlen ⟨k, j⟩) then (blockInt k j : ℝ) * scale (k + 1) else 0) =
            (c k : ℝ) * scale (k + 1) := by
          dsimp [c]
          rw [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases ε (blockEquiv len hlen ⟨k, j⟩) <;> simp
        rw [← hEq]
        exact hasSum_fintype _
      have hsig := hε'.sigma hinner
      have hfun : (fun k => (c k : ℝ) * scale (k + 1)) =
          fun j => (c j : ℝ) * scale (0 + j + 1) := funext fun j => by simp
      rwa [← hfun]
  · rintro ⟨c, hc, hcs⟩
    have hchoice : ∀ k, ∃ b : Fin (len k) → Bool,
        c k = ∑ j : Fin (len k), if b j then blockInt k j else 0 := fun k => by
      have hk := hc k
      rw [zero_add] at hk
      exact hk
    choose b hb using hchoice
    let ε : ℕ → Bool := fun n =>
      let p := (blockEquiv len hlen).symm n
      b p.1 p.2
    refine ⟨ε, ?_⟩
    rw [← (blockEquiv len hlen).hasSum_iff]
    have hinner : ∀ k : ℕ, HasSum (fun j : Fin (len k) =>
        if b k j then (blockInt k j : ℝ) * scale (k + 1) else 0)
        ((c k : ℝ) * scale (k + 1)) := by
      intro k
      have hEq : ∑ j : Fin (len k),
          (if b k j then (blockInt k j : ℝ) * scale (k + 1) else 0) =
          (c k : ℝ) * scale (k + 1) := by
        rw [hb k, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases b k j <;> simp
      rw [← hEq]
      exact hasSum_fintype _
    have hdom_full : Summable (fun p : Σ k : ℕ, Fin (len k) =>
        (blockInt p.1 p.2 : ℝ) * scale (p.1 + 1)) := by
      have h1 := (blockEquiv len hlen).summable_iff.mpr hfull
      have hfun : (blockSeries len hlen blockInt scale ∘ ⇑(blockEquiv len hlen)) =
          fun p : Σ k : ℕ, Fin (len k) => (blockInt p.1 p.2 : ℝ) * scale (p.1 + 1) := by
        funext p
        dsimp only [Function.comp_apply]
        exact blockSeries_apply_equiv p
      rwa [hfun] at h1
    have hdom : Summable (fun p : Σ k : ℕ, Fin (len k) =>
        if b p.1 p.2 then (blockInt p.1 p.2 : ℝ) * scale (p.1 + 1) else 0) :=
      hdom_full.of_nonneg_of_le
        (fun p => by cases b p.1 p.2 <;> [simp; exact mul_nonneg (Nat.cast_nonneg _) (hscale_nonneg _)])
        (fun p => by cases b p.1 p.2 <;> [exact mul_nonneg (Nat.cast_nonneg _) (hscale_nonneg _); exact le_rfl])
    have hcs' : HasSum (fun k => (c k : ℝ) * scale (k + 1)) s := by
      have hfun : (fun j => (c j : ℝ) * scale (0 + j + 1)) =
          fun k => (c k : ℝ) * scale (k + 1) := funext fun j => by simp
      rwa [hfun] at hcs
    have hs' : HasSum (fun p : Σ k : ℕ, Fin (len k) =>
        if b p.1 p.2 then (blockInt p.1 p.2 : ℝ) * scale (p.1 + 1) else 0) s :=
      HasSum.sigma_of_hasSum hcs' hinner hdom
    have hfun : (fun p : Σ k : ℕ, Fin (len k) =>
        if b p.1 p.2 then (blockInt p.1 p.2 : ℝ) * scale (p.1 + 1) else 0) =
        ((fun n => if ε n then blockSeries len hlen blockInt scale n else 0) ∘
          ⇑(blockEquiv len hlen)) := by
      funext p
      have hb_eq : ε (blockEquiv len hlen p) = b p.1 p.2 := by
        dsimp only [ε]
        have hq := Equiv.symm_apply_apply (blockEquiv len hlen) p
        generalize (blockEquiv len hlen).symm (blockEquiv len hlen p) = q at hq ⊢
        subst hq; rfl
      simp only [Function.comp_apply, blockSeries_apply_equiv, hb_eq]
    rwa [← hfun]

private lemma blockTailSet_isCompact {len : ℕ → ℕ} {hlen : ∀ k, 0 < len k}
    {blockInt : ∀ k, Fin (len k) → ℕ} {scale : ℕ → ℝ}
    (hscale_nonneg : ∀ k, 0 ≤ scale k)
    (hsum : Summable (fun k => ((∑ j : Fin (len k), blockInt k j : ℕ) : ℝ) * scale (k + 1)))
    (k : ℕ) :
    IsCompact (blockTailSet len blockInt scale k) := by
  have hsum_shift : Summable (fun j => ((∑ i : Fin (len (k + j)), blockInt (k + j) i : ℕ) : ℝ) *
      scale (k + j + 1)) := by
    have h1 := (summable_nat_add_iff k).mpr hsum
    have hEq_term : ∀ a b : ℕ, a = b →
        ((∑ j : Fin (len a), blockInt a j : ℕ) : ℝ) * scale (a + 1) =
        ((∑ j : Fin (len b), blockInt b j : ℕ) : ℝ) * scale (b + 1) := by
      rintro a _ rfl; rfl
    have hfun : (fun n => ((∑ j : Fin (len (n + k)), blockInt (n + k) j : ℕ) : ℝ) *
        scale (n + k + 1)) =
        fun j => ((∑ i : Fin (len (k + j)), blockInt (k + j) i : ℕ) : ℝ) * scale (k + j + 1) :=
      funext fun j => hEq_term (j + k) (k + j) (add_comm j k)
    rwa [hfun] at h1
  have hEq : blockTailSet len blockInt scale k =
      achievementSet (blockSeries (fun j => len (k + j)) (fun j => hlen (k + j))
        (fun j => blockInt (k + j)) (fun j => scale (k + j))) := by
    rw [achievementSet_blockSeries_eq_tailSet_zero (fun j => hscale_nonneg (k + j))
      (by simpa only [add_assoc] using hsum_shift)]
    ext s
    simp only [blockTailSet, mem_ofPred_eq, zero_add, add_assoc]
    rfl
  rw [hEq]
  refine isCompact_achievementSet (fun n => ?_)
    (blockSeries_summable (fun j => hscale_nonneg (k + j)) (by simpa only [add_assoc] using hsum_shift))
  simp only [blockSeries]
  exact mul_nonneg (Nat.cast_nonneg _) (hscale_nonneg _)

private lemma blockTailSet_step {len : ℕ → ℕ} {blockInt : ∀ k, Fin (len k) → ℕ} {scale : ℕ → ℝ}
    (k : ℕ) (s : ℝ) :
    s ∈ blockTailSet len blockInt scale k ↔
      ∃ d ∈ blockSums len blockInt k, ∃ y ∈ blockTailSet len blockInt scale (k + 1),
        s = (d : ℝ) * scale (k + 1) + y := by
  constructor
  · rintro ⟨c, hc, hcs⟩
    have hc0 : c 0 ∈ blockSums len blockInt k := by simpa using hc 0
    have hshift : HasSum (fun j => (c (j + 1) : ℝ) * scale (k + 1 + j + 1))
        (s - (c 0 : ℝ) * scale (k + 1)) := by
      have h1 := (hasSum_nat_add_iff' (f := fun j => (c j : ℝ) * scale (k + j + 1)) 1).mpr hcs
      simp only [Finset.sum_range_one, add_zero] at h1
      have hfun : (fun n => (c (n + 1) : ℝ) * scale (k + (n + 1) + 1)) =
          fun j => (c (j + 1) : ℝ) * scale (k + 1 + j + 1) := by
        funext j; congr 2; omega
      rwa [hfun] at h1
    refine ⟨c 0, hc0, s - (c 0 : ℝ) * scale (k + 1), ⟨fun j => c (j + 1), ?_, hshift⟩, by ring⟩
    intro j
    have := hc (j + 1)
    rwa [show k + (j + 1) = k + 1 + j by omega] at this
  · rintro ⟨d, hd, y, ⟨c', hc', hcy⟩, rfl⟩
    let c : ℕ → ℕ := fun j => match j with
      | 0 => d
      | j + 1 => c' j
    refine ⟨c, ?_, ?_⟩
    · intro j
      cases j with
      | zero => simpa [c] using hd
      | succ j =>
        have h1 := hc' j
        rwa [show k + 1 + j = k + (j + 1) by omega] at h1
    · rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, add_zero, c, add_sub_cancel_left]
      have hfun : (fun n => (c' n : ℝ) * scale (k + (n + 1) + 1)) =
          fun j => (c' j : ℝ) * scale (k + 1 + j + 1) := by
        funext j; congr 2; omega
      rw [hfun]
      exact hcy

private lemma blockSums_le_total {len : ℕ → ℕ} {blockInt : ∀ k, Fin (len k) → ℕ} {k m : ℕ}
    (hm : m ∈ blockSums len blockInt k) :
    m ≤ ∑ j : Fin (len k), blockInt k j := by
  obtain ⟨b, rfl⟩ := hm
  exact Finset.sum_le_sum fun j _ => by cases b j <;> simp

private lemma blockTailSet_bounds {len : ℕ → ℕ} {blockInt : ∀ k, Fin (len k) → ℕ} {scale : ℕ → ℝ}
    (hscale_nonneg : ∀ k, 0 ≤ scale k)
    (hscale_zero : Tendsto scale atTop (𝓝 0))
    (htele : ∀ k, ((∑ j : Fin (len k), blockInt k j : ℕ) : ℝ) * scale (k + 1) =
      (3 / 2 : ℝ) * (scale k - scale (k + 1)))
    {k : ℕ} {y : ℝ} (hy : y ∈ blockTailSet len blockInt scale k) :
    0 ≤ y ∧ y ≤ (3 / 2 : ℝ) * scale k := by
  obtain ⟨c, hc, hcs⟩ := hy
  have htot := hasSum_telescoping_blocks hscale_nonneg hscale_zero htele k
  constructor
  · exact hcs.nonneg fun j => mul_nonneg (Nat.cast_nonneg _) (hscale_nonneg _)
  · exact hasSum_le (fun j => mul_le_mul_of_nonneg_right
      (by exact_mod_cast blockSums_le_total (hc j)) (hscale_nonneg _)) hcs htot

/-- Shared constructive interval inclusion `Icc (α k) ((3/2) * scale k - α k) ⊆ blockTailSet k`. -/
private lemma blockTailSet_Icc_subset {len : ℕ → ℕ} {blockInt : ∀ k, Fin (len k) → ℕ}
    {scale : ℕ → ℝ} {lo hi : ℕ → ℕ}
    (hscale_pos : ∀ k, 0 < scale k)
    (hscale_zero : Tendsto scale atTop (𝓝 0))
    (htele : ∀ k, ((∑ j : Fin (len k), blockInt k j : ℕ) : ℝ) * scale (k + 1) =
      (3 / 2 : ℝ) * (scale k - scale (k + 1)))
    (hlo_hi_sum : ∀ k, lo k + hi k = ∑ j : Fin (len k), blockInt k j)
    (hlo_le_hi : ∀ k, lo k ≤ hi k)
    (hrun : ∀ k m, lo k ≤ m → m ≤ hi k → m ∈ blockSums len blockInt k)
    {α : ℕ → ℝ}
    (hα_step : ∀ k, α k = (lo k : ℝ) * scale (k + 1) + α (k + 1))
    (hα_nonneg : ∀ k, 0 ≤ α k)
    (hα_lt : ∀ k, α k < (1 / 4 : ℝ) * scale k)
    (k : ℕ) :
    Icc (α k) ((3 / 2 : ℝ) * scale k - α k) ⊆ blockTailSet len blockInt scale k := by
  intro y hy
  have hhi_eq : ∀ j, (hi j : ℝ) * scale (j + 1) + ((3 / 2 : ℝ) * scale (j + 1) - α (j + 1)) =
      (3 / 2 : ℝ) * scale j - α j := by
    intro j
    have h1 : (lo j : ℝ) + (hi j : ℝ) = ((∑ i : Fin (len j), blockInt j i : ℕ) : ℝ) := by
      exact_mod_cast hlo_hi_sum j
    have h2 := htele j
    rw [← h1] at h2
    have h3 := hα_step j
    linarith
  let nextC : ℕ → ℝ → ℕ := fun j z =>
    min (hi j) ⌊(z - α (j + 1)) / scale (j + 1)⌋₊
  let state : ℕ → ℝ := fun j => Nat.recOn j y fun m z => z - (nextC (k + m) z : ℝ) * scale (k + m + 1)
  have hinv : ∀ j, α (k + j) ≤ state j ∧ state j ≤ (3 / 2 : ℝ) * scale (k + j) - α (k + j) := by
    intro j
    induction j with
    | zero => simpa [state] using hy
    | succ m ih =>
      set j' := k + m
      set s := scale (j' + 1)
      have hs : 0 < s := hscale_pos (j' + 1)
      set q := (state m - α (j' + 1)) / s
      have hq_ge : (lo j' : ℝ) ≤ q := by
        rw [le_div_iff₀ hs]
        linarith [ih.1, hα_step j']
      have hq_nonneg : 0 ≤ q := (Nat.cast_nonneg (lo j')).trans hq_ge
      have hstate_succ : state (m + 1) = state m - (nextC j' (state m) : ℝ) * s := rfl
      rw [show k + (m + 1) = j' + 1 by omega, hstate_succ]
      constructor
      · have hn_le : (nextC j' (state m) : ℝ) ≤ q := by
          have h1 : (nextC j' (state m) : ℝ) ≤ (⌊q⌋₊ : ℝ) := by
            exact_mod_cast min_le_right (hi j') ⌊q⌋₊
          exact h1.trans (Nat.floor_le hq_nonneg)
        have h2 : (nextC j' (state m) : ℝ) * s ≤ state m - α (j' + 1) := (le_div_iff₀ hs).mp hn_le
        linarith
      · rcases le_or_gt (hi j') ⌊q⌋₊ with hle | hgt
        · have hn_eq : nextC j' (state m) = hi j' := min_eq_left hle
          rw [hn_eq]
          linarith [ih.2, hhi_eq j']
        · have hn_eq : nextC j' (state m) = ⌊q⌋₊ := min_eq_right hgt.le
          have hq_lt : q < (nextC j' (state m) : ℝ) + 1 := by
            rw [hn_eq]
            exact Nat.lt_floor_add_one q
          have h2 : state m - α (j' + 1) < ((nextC j' (state m) : ℝ) + 1) * s :=
            (div_lt_iff₀ hs).mp hq_lt
          linarith [hα_lt (j' + 1)]
  let c : ℕ → ℕ := fun j => nextC (k + j) (state j)
  refine ⟨c, ?_, ?_⟩
  · intro j
    have ih := hinv j
    have hs : 0 < scale (k + j + 1) := hscale_pos (k + j + 1)
    have hq_ge : (lo (k + j) : ℝ) ≤ (state j - α (k + j + 1)) / scale (k + j + 1) := by
      rw [le_div_iff₀ hs]
      linarith [ih.1, hα_step (k + j)]
    exact hrun (k + j) (c j) (le_min (hlo_le_hi (k + j)) (Nat.le_floor hq_ge)) (min_le_left _ _)
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg (Nat.cast_nonneg _) (hscale_pos _).le)]
    have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, (c j : ℝ) * scale (k + j + 1) = y - state N := by
      intro N
      induction N with
      | zero => simp [state]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have : state (N + 1) = state N - (c N : ℝ) * scale (k + N + 1) := rfl
        linarith
    simp_rw [hpart]
    have hstate_zero : Tendsto state atTop (𝓝 0) := by
      refine squeeze_zero (g := fun j => (3 / 2 : ℝ) * scale (k + j))
        (fun j => (hα_nonneg (k + j)).trans (hinv j).1)
        (fun j => (hinv j).2.trans (by linarith [hα_nonneg (k + j)])) ?_
      have hshift : Tendsto (fun j : ℕ => scale (k + j)) atTop (𝓝 0) := by
        have h1 := hscale_zero.comp (tendsto_add_atTop_nat k)
        have hfun : (scale ∘ fun a => a + k) = fun j => scale (k + j) :=
          funext fun j => by simp [add_comm]
        rwa [hfun] at h1
      simpa using tendsto_const_nhds.mul hshift
    simpa using tendsto_const_nhds.sub hstate_zero

/-- Shared regular-closedness proof: `closure (interior (blockTailSet 0)) = blockTailSet 0`. -/
private lemma blockTailSet_closure_interior {len : ℕ → ℕ} {hlen : ∀ k, 0 < len k}
    {blockInt : ∀ k, Fin (len k) → ℕ} {scale : ℕ → ℝ} {α : ℕ → ℝ}
    (hscale_pos : ∀ k, 0 < scale k)
    (hscale_zero : Tendsto scale atTop (𝓝 0))
    (htele : ∀ k, ((∑ j : Fin (len k), blockInt k j : ℕ) : ℝ) * scale (k + 1) =
      (3 / 2 : ℝ) * (scale k - scale (k + 1)))
    (hα_lt : ∀ k, α k < (1 / 4 : ℝ) * scale k)
    (hIcc : ∀ k, Icc (α k) ((3 / 2 : ℝ) * scale k - α k) ⊆ blockTailSet len blockInt scale k) :
    closure (interior (blockTailSet len blockInt scale 0)) = blockTailSet len blockInt scale 0 := by
  have hsum : Summable (fun k => ((∑ j : Fin (len k), blockInt k j : ℕ) : ℝ) * scale (k + 1)) :=
    summable_telescoping_blocks_zero (fun k => (hscale_pos k).le) hscale_zero htele
  have hclosed : IsClosed (blockTailSet len blockInt scale 0) :=
    (blockTailSet_isCompact (hlen := hlen) (fun k => (hscale_pos k).le) hsum 0).isClosed
  refine Subset.antisymm
    ((closure_mono interior_subset).trans hclosed.closure_eq.subset) ?_
  intro y hy
  obtain ⟨c, hc, hcs⟩ := hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := (hscale_zero.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε))).exists
  set p := ∑ j ∈ Finset.range K, (c j : ℝ) * scale (j + 1)
  have hshift_sub : (fun z => p + z) '' blockTailSet len blockInt scale K ⊆
      blockTailSet len blockInt scale 0 := by
    rintro _ ⟨z, ⟨c', hc', hcz⟩, rfl⟩
    let d : ℕ → ℕ := fun j => if j < K then c j else c' (j - K)
    refine ⟨d, ?_, ?_⟩
    · intro j
      dsimp [d]
      split_ifs with hlt
      · exact hc j
      · have hEq : 0 + j = K + (j - K) := by omega
        rw [hEq]
        exact hc' (j - K)
    · rw [← hasSum_nat_add_iff' K]
      have hpref : ∑ j ∈ Finset.range K, (d j : ℝ) * scale (0 + j + 1) = p := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [d, Finset.mem_range.mp hj]
      rw [hpref, add_sub_cancel_left]
      have hfun : (fun n => (d (n + K) : ℝ) * scale (0 + (n + K) + 1)) =
          fun j => (c' j : ℝ) * scale (K + j + 1) := by
        funext j
        have hnot : ¬ (j + K < K) := by omega
        have hsub : j + K - K = j := by omega
        simp only [d, hnot, ↓reduceIte, hsub]
        congr 2
        omega
      rw [hfun]
      exact hcz
  have hopen_sub : Ioo (p + α K) (p + ((3 / 2 : ℝ) * scale K - α K)) ⊆
      blockTailSet len blockInt scale 0 := by
    intro w hw
    refine hshift_sub ⟨w - p, hIcc K ⟨by linarith [hw.1], by linarith [hw.2]⟩, by ring⟩
  have hmid_in_int : p + (3 / 4 : ℝ) * scale K ∈ interior (blockTailSet len blockInt scale 0) := by
    refine mem_interior.mpr ⟨Ioo (p + α K) (p + ((3 / 2 : ℝ) * scale K - α K)), hopen_sub,
      isOpen_Ioo, ?_⟩
    have hαK := hα_lt K
    have hsK := hscale_pos K
    exact ⟨by linarith, by linarith⟩
  have hy_tail : y - p ∈ blockTailSet len blockInt scale K := by
    refine ⟨fun j => c (K + j), fun j => by simpa [add_assoc] using hc (K + j), ?_⟩
    have h1 := (hasSum_nat_add_iff' (f := fun j => (c j : ℝ) * scale (0 + j + 1)) K).mpr hcs
    have hfun : (fun n => (c (n + K) : ℝ) * scale (0 + (n + K) + 1)) =
        fun j => (c (K + j) : ℝ) * scale (K + j + 1) := by
      funext j
      have h1' : j + K = K + j := add_comm j K
      rw [h1', zero_add]
    have hp_eq : ∑ i ∈ Finset.range K, (c i : ℝ) * scale (0 + i + 1) = p := by
      simp [p]
    rwa [hfun, hp_eq] at h1
  have hy_bounds := blockTailSet_bounds (fun k => (hscale_pos k).le) hscale_zero htele hy_tail
  refine ⟨p + (3 / 4 : ℝ) * scale K, hmid_in_int, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hsK := hscale_pos K
  constructor <;> linarith [hy_bounds.1, hy_bounds.2, hK]

/-- Shared proof of infinitely many pairwise disjoint open gaps `(3/2 s_{k+1}, 2 s_{k+1})`. -/
private lemma blockTailSet_gaps {len : ℕ → ℕ} {blockInt : ∀ k, Fin (len k) → ℕ} {scale : ℕ → ℝ}
    (hscale_pos : ∀ k, 0 < scale k)
    (hscale_step : ∀ k, scale (k + 1) ≤ (1 / 12 : ℝ) * scale k)
    (hscale_zero : Tendsto scale atTop (𝓝 0))
    (htele : ∀ k, ((∑ j : Fin (len k), blockInt k j : ℕ) : ℝ) * scale (k + 1) =
      (3 / 2 : ℝ) * (scale k - scale (k + 1)))
    (h0_mem : ∀ k, 0 ∈ blockSums len blockInt k)
    (h2_mem : ∀ k, 2 ∈ blockSums len blockInt k)
    (h1_not : ∀ k, 1 ∉ blockSums len blockInt k) (k : ℕ) :
    Ioo ((3 / 2 : ℝ) * scale (k + 1)) (2 * scale (k + 1)) ⊆ (blockTailSet len blockInt scale 0)ᶜ ∧
    (0 : ℝ) ∈ blockTailSet len blockInt scale 0 ∧
    2 * scale (k + 1) ∈ blockTailSet len blockInt scale 0 ∧
    2 * scale (k + 2) < (3 / 2 : ℝ) * scale (k + 1) := by
  have hanti : Antitone scale := antitone_nat_of_succ_le fun j => by
    linarith [hscale_step j, hscale_pos j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy hyE
    obtain ⟨c, hc, hcs⟩ := hyE
    by_cases hall : ∀ j ≤ k, c j = 0
    · have htail : y ∈ blockTailSet len blockInt scale (k + 1) := by
        refine ⟨fun j => c (k + 1 + j), fun j => by simpa [add_assoc] using hc (k + 1 + j), ?_⟩
        have h1 := (hasSum_nat_add_iff' (f := fun j => (c j : ℝ) * scale (0 + j + 1)) (k + 1)).mpr hcs
        have hzero : ∑ j ∈ Finset.range (k + 1), (c j : ℝ) * scale (0 + j + 1) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [hall j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        rw [hzero, sub_zero] at h1
        have hfun : (fun n => (c (n + (k + 1)) : ℝ) * scale (0 + (n + (k + 1)) + 1)) =
            fun j => (c (k + 1 + j) : ℝ) * scale (k + 1 + j + 1) := by
          funext j
          have h1' : j + (k + 1) = k + 1 + j := add_comm j (k + 1)
          rw [h1', zero_add]
        rwa [hfun] at h1
      have hle := (blockTailSet_bounds (fun j => (hscale_pos j).le) hscale_zero htele htail).2
      linarith [hy.1]
    · push Not at hall
      obtain ⟨j, hjk, hcj⟩ := hall
      have hcj2 : 2 ≤ c j := by
        have hne1 : c j ≠ 1 := fun h => h1_not j (h ▸ by simpa using hc j)
        omega
      have hle : (c j : ℝ) * scale (0 + j + 1) ≤ y :=
        le_hasSum hcs j (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hscale_pos _).le)
      have hsc : scale (k + 1) ≤ scale (j + 1) := hanti (Nat.add_le_add_right hjk 1)
      have h2le : 2 * scale (k + 1) ≤ y := by
        have hcj2' : (2 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast hcj2
        have h1 : (2 : ℝ) * scale (j + 1) ≤ (c j : ℝ) * scale (0 + j + 1) := by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_right hcj2' (hscale_pos (j + 1)).le
        linarith [h1, hle, hsc]
      linarith [hy.2]
  · refine ⟨fun _ => 0, fun j => h0_mem (0 + j), ?_⟩
    simp [hasSum_zero]
  · refine ⟨fun j => if j = k then 2 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact h2_mem (0 + j)
      · exact h0_mem (0 + j)
    · have hsingle : HasSum (fun j => if j = k then (2 : ℝ) * scale (0 + k + 1) else 0)
          ((2 : ℝ) * scale (0 + k + 1)) := hasSum_ite_eq k _
      convert hsingle using 1
      · funext j
        split_ifs with h
        · subst h; simp
        · simp [h]
      · simp
  · linarith [hscale_step (k + 1), hscale_pos (k + 1)]

/-! ## Part B(ii): Problem 23(ii) — Achievable Cantorval with `dimH (frontier E) = 0` -/

/-- Block parameter `m_k = 2^(k + 2)` for Problem 23(ii). -/
def m0 (k : ℕ) : ℕ := 2 ^ (k + 2)

private lemma four_le_m0 (k : ℕ) : 4 ≤ m0 k := by
  dsimp [m0]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Block length `2 * m_k` for Problem 23(ii). -/
def len0 (k : ℕ) : ℕ := 2 * m0 k

private lemma len0_pos (k : ℕ) : 0 < len0 k := by
  dsimp [len0, m0]; positivity

/-- Integer block entries `(3^{m_k}, 2^{m_k})` for Problem 23(ii). -/
def blockInt0 (k : ℕ) (j : Fin (len0 k)) : ℕ :=
  if j.1 < m0 k then 3 else 2

/-- Telescoping scale sequence for Problem 23(ii). -/
noncomputable def scale0 : ℕ → ℝ
  | 0 => 1
  | k + 1 => (3 : ℝ) / (10 * (m0 k : ℝ) + 3) * scale0 k

/-- Explicit positive summable series for Problem 23(ii). -/
noncomputable def x0 : ℕ → ℝ :=
  blockSeries len0 len0_pos blockInt0 scale0

private lemma scale0_pos (k : ℕ) : 0 < scale0 k := by
  induction k with
  | zero => simp [scale0]
  | succ k ih =>
    dsimp [scale0]
    have hm : (0 : ℝ) ≤ (m0 k : ℝ) := Nat.cast_nonneg _
    positivity

private lemma scale0_step_fourteen (k : ℕ) : scale0 (k + 1) ≤ (1 / 14 : ℝ) * scale0 k := by
  dsimp [scale0]
  have hm : (4 : ℝ) ≤ (m0 k : ℝ) := by exact_mod_cast four_le_m0 k
  have hden : (42 : ℝ) ≤ 10 * (m0 k : ℝ) + 3 := by linarith
  have hfrac : (3 : ℝ) / (10 * (m0 k : ℝ) + 3) ≤ 1 / 14 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact mul_le_mul_of_nonneg_right hfrac (scale0_pos k).le

private lemma scale0_step_pow (k : ℕ) :
    scale0 (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 3) * scale0 k := by
  dsimp [scale0]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
  have hm_eq : (m0 k : ℝ) = (2 : ℝ) ^ (k + 2) := by simp [m0]
  have hden : 3 * (2 : ℝ) ^ (k + 3) ≤ 10 * (m0 k : ℝ) + 3 := by
    rw [hm_eq, pow_succ]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 2)]
  have hfrac : (3 : ℝ) / (10 * (m0 k : ℝ) + 3) ≤ (1 / 2 : ℝ) ^ (k + 3) := by
    rw [one_div, inv_pow, div_le_iff₀ (by positivity)]
    have hmul : (10 * (m0 k : ℝ) + 3) * ((2 : ℝ) ^ (k + 3))⁻¹ * (2 : ℝ) ^ (k + 3) =
        10 * (m0 k : ℝ) + 3 := by
      rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one]
    have h3 : (3 : ℝ) * (2 : ℝ) ^ (k + 3) ≤
        ((2 : ℝ) ^ (k + 3))⁻¹ * (10 * (m0 k : ℝ) + 3) * (2 : ℝ) ^ (k + 3) := by
      rw [mul_comm (((2 : ℝ) ^ (k + 3))⁻¹), hmul]
      exact hden
    exact le_of_mul_le_mul_right h3 hpow_pos
  exact mul_le_mul_of_nonneg_right hfrac (scale0_pos k).le

private lemma scale0_superexp (k : ℕ) :
    scale0 k ≤ (1 / 2 : ℝ) ^ (k * (k + 5) / 2) := by
  induction k with
  | zero => simp [scale0]
  | succ k ih =>
    have h1 := (scale0_step_pow k).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [← pow_add] at h1
    have hev1 : 2 ∣ k * (k + 5) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r + 5), by ring⟩
      · exact ⟨(2 * r + 1) * (r + 3), by ring⟩
    have hev2 : 2 ∣ (k + 1) * (k + 1 + 5) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * (r + 3), by ring⟩
      · exact ⟨(r + 1) * (2 * r + 7), by ring⟩
    have hexp : k + 3 + k * (k + 5) / 2 = (k + 1) * (k + 1 + 5) / 2 := by
      have hd1 : 2 * (k * (k + 5) / 2) = k * (k + 5) := Nat.mul_div_cancel' hev1
      have hd2 : 2 * ((k + 1) * (k + 1 + 5) / 2) = (k + 1) * (k + 1 + 5) := Nat.mul_div_cancel' hev2
      nlinarith
    rwa [hexp] at h1

private lemma scale0_le_geom (k j : ℕ) :
    scale0 (k + j) ≤ (1 / 14 : ℝ) ^ j * scale0 k := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc scale0 (k + (j + 1)) = scale0 (k + j + 1) := by rw [add_assoc]
      _ ≤ (1 / 14 : ℝ) * scale0 (k + j) := scale0_step_fourteen (k + j)
      _ ≤ (1 / 14 : ℝ) * ((1 / 14 : ℝ) ^ j * scale0 k) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 14 : ℝ) ^ (j + 1) * scale0 k := by rw [pow_succ']; ring

private lemma scale0_tendsto_zero : Tendsto scale0 atTop (𝓝 0) := by
  refine squeeze_zero (fun k => (scale0_pos k).le)
    (fun k => by simpa [scale0] using scale0_le_geom 0 k) ?_
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 14) (by norm_num)

private lemma card_fin_lt_sub {N a : ℕ} (ha : a ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.1 < a)).card = a := by
  let emb : Fin a ↪ Fin N :=
    ⟨fun i => ⟨i.1, by omega⟩, fun x y h => Fin.ext (congrArg (Fin.val (n := N)) h)⟩
  have hbij : Finset.univ.filter (fun j : Fin N => j.1 < a) = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨j.1, h⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.2
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_Ico_sub {N m b : ℕ} (hmb : m + b ≤ N) :
    (Finset.univ.filter (fun j : Fin N => m ≤ j.1 ∧ j.1 < m + b)).card = b := by
  let emb : Fin b ↪ Fin N :=
    ⟨fun i => ⟨m + i.1, by omega⟩, fun x y h => by
      have hv : m + x.1 = m + y.1 := congrArg (Fin.val (n := N)) h
      exact Fin.ext (by omega)⟩
  have hbij : Finset.univ.filter (fun j : Fin N => m ≤ j.1 ∧ j.1 < m + b) = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro h
      refine ⟨⟨j.1 - m, by omega⟩, Fin.ext ?_⟩
      change m + (j.1 - m) = j.1
      omega
    · rintro ⟨i, rfl⟩
      change m ≤ m + i.1 ∧ m + i.1 < m + b
      omega
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_blockInt0 (k : ℕ) : ∑ j : Fin (len0 k), blockInt0 k j = 5 * m0 k := by
  have hcard1 : (Finset.univ.filter (fun j : Fin (len0 k) => j.1 < m0 k)).card = m0 k :=
    card_fin_lt_sub (by dsimp [len0]; omega)
  have hcard2 : (Finset.univ.filter (fun j : Fin (len0 k) => ¬ j.1 < m0 k)).card = m0 k := by
    have hEq : Finset.univ.filter (fun j : Fin (len0 k) => ¬ j.1 < m0 k) =
        Finset.univ.filter (fun j : Fin (len0 k) => m0 k ≤ j.1 ∧ j.1 < m0 k + m0 k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj := j.2
      dsimp [len0] at hj
      omega
    rw [hEq]
    exact card_fin_Ico_sub (by dsimp [len0]; omega)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (len0 k) => j.1 < m0 k)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (len0 k) => j.1 < m0 k), blockInt0 k j = 3 * m0 k := by
    have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin (len0 k) => j.1 < m0 k), blockInt0 k j =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin (len0 k) => j.1 < m0 k), 3 :=
      Finset.sum_congr rfl fun j hj => by simp [blockInt0, (Finset.mem_filter.mp hj).2]
    rw [hcongr, Finset.sum_const, hcard1, smul_eq_mul]; ring
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (len0 k) => ¬ j.1 < m0 k), blockInt0 k j = 2 * m0 k := by
    have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin (len0 k) => ¬ j.1 < m0 k), blockInt0 k j =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin (len0 k) => ¬ j.1 < m0 k), 2 :=
      Finset.sum_congr rfl fun j hj => by simp [blockInt0, (Finset.mem_filter.mp hj).2]
    rw [hcongr, Finset.sum_const, hcard2, smul_eq_mul]; ring
  rw [h1, h2]
  ring

private lemma scale0_tele (k : ℕ) :
    ((∑ j : Fin (len0 k), blockInt0 k j : ℕ) : ℝ) * scale0 (k + 1) =
      (3 / 2 : ℝ) * (scale0 k - scale0 (k + 1)) := by
  rw [sum_blockInt0 k]
  dsimp [scale0]
  have hden : (10 * (m0 k : ℝ) + 3) ≠ 0 := by positivity
  push_cast
  field_simp [hden]
  ring

private lemma blockSums0_of_ab (k a b : ℕ) (ha : a ≤ m0 k) (hb : b ≤ m0 k) :
    3 * a + 2 * b ∈ blockSums len0 blockInt0 k := by
  let f : Fin (len0 k) → Bool := fun j => decide (j.1 < a ∨ (m0 k ≤ j.1 ∧ j.1 < m0 k + b))
  refine ⟨f, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (len0 k) => j.1 < m0 k)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (len0 k) => j.1 < m0 k),
      (if f j then blockInt0 k j else 0) = 3 * a := by
    have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin (len0 k) => j.1 < m0 k),
        (if f j then blockInt0 k j else 0) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin (len0 k) => j.1 < a), 3 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun j hj => ?_
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_true_eq]
        omega
      · have hj' : j.1 < m0 k := by have := (Finset.mem_filter.mp hj).2; omega
        simp [blockInt0, hj']
    rw [hsplit, Finset.sum_const, smul_eq_mul, card_fin_lt_sub (by dsimp [len0]; omega)]; ring
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (len0 k) => ¬ j.1 < m0 k),
      (if f j then blockInt0 k j else 0) = 2 * b := by
    have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin (len0 k) => ¬ j.1 < m0 k),
        (if f j then blockInt0 k j else 0) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin (len0 k) => m0 k ≤ j.1 ∧ j.1 < m0 k + b), 2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun j hj => ?_
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, decide_eq_true_eq]
        omega
      · have hj' : ¬ j.1 < m0 k := by have := (Finset.mem_filter.mp hj).2; omega
        simp [blockInt0, hj']
    rw [hsplit, Finset.sum_const, smul_eq_mul, card_fin_Ico_sub (by dsimp [len0]; omega)]; ring
  rw [h1, h2]

private lemma blockSums0_mem_range (k n : ℕ) (hn1 : 2 ≤ n) (hn2 : n ≤ 5 * m0 k - 2) :
    n ∈ blockSums len0 blockInt0 k := by
  have hm4 : 4 ≤ m0 k := four_le_m0 k
  have hmid : ∀ u, 2 ≤ u → u ≤ 3 * m0 k → u ∈ blockSums len0 blockInt0 k := by
    intro u hu1 hu2
    by_cases hle : u ≤ 2 * m0 k
    · rcases Nat.even_or_odd u with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hEq : 3 * 0 + 2 * r = r + r := by omega
        rw [← hEq]
        exact blockSums0_of_ab k 0 r (by omega) (by omega)
      · have hEq : 3 * 1 + 2 * (r - 1) = 2 * r + 1 := by omega
        rw [← hEq]
        exact blockSums0_of_ab k 1 (r - 1) (by omega) (by omega)
    · have hEq : 3 * (u - 2 * m0 k) + 2 * (3 * m0 k - u) = u := by omega
      rw [← hEq]
      exact blockSums0_of_ab k (u - 2 * m0 k) (3 * m0 k - u) (by omega) (by omega)
  by_cases hle : n ≤ 3 * m0 k
  · exact hmid n hn1 hle
  · obtain ⟨b, hb⟩ := hmid (5 * m0 k - n) (by omega) (by omega)
    refine ⟨fun j => !(b j), ?_⟩
    have hcomp : (∑ j : Fin (len0 k), if b j then blockInt0 k j else 0) +
        (∑ j : Fin (len0 k), if !(b j) then blockInt0 k j else 0) =
        ∑ j : Fin (len0 k), blockInt0 k j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by cases b j <;> simp
    rw [sum_blockInt0 k, ← hb] at hcomp
    dsimp only
    omega

private lemma blockSums0_not_one (k : ℕ) : 1 ∉ blockSums len0 blockInt0 k := by
  rintro ⟨b, hb⟩
  by_cases hall : ∀ j, b j = false
  · simp [hall] at hb
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hbj : b j = true := by cases h : b j <;> simp_all
    have hge : 2 ≤ ∑ i : Fin (len0 k), if b i then blockInt0 k i else 0 := by
      have hterm : 2 ≤ (if b j then blockInt0 k j else 0) := by
        simp only [hbj, ↓reduceIte, blockInt0]
        split_ifs <;> norm_num
      exact hterm.trans (Finset.single_le_sum (f := fun i => if b i then blockInt0 k i else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    omega

private lemma blockSums0_not_top_sub_one (k : ℕ) :
    5 * m0 k - 1 ∉ blockSums len0 blockInt0 k := by
  rintro ⟨b, hb⟩
  have hcomp : (∑ j : Fin (len0 k), if b j then blockInt0 k j else 0) +
      (∑ j : Fin (len0 k), if !(b j) then blockInt0 k j else 0) = 5 * m0 k := by
    rw [← sum_blockInt0 k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by cases b j <;> simp
  have hm4 : 4 ≤ m0 k := four_le_m0 k
  have h1 : 1 ∈ blockSums len0 blockInt0 k := ⟨fun j => !(b j), by dsimp only; omega⟩
  exact blockSums0_not_one k h1

/-- Left endpoint sequence `α0 k = ∑' j, 2 * scale0 (k + j + 1)` for Problem 23(ii). -/
private noncomputable def alpha0 (k : ℕ) : ℝ :=
  ∑' j : ℕ, (2 : ℝ) * scale0 (k + j + 1)

private lemma alpha0_summable (k : ℕ) : Summable (fun j : ℕ => (2 : ℝ) * scale0 (k + j + 1)) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by norm_num) (scale0_pos _).le)
    (fun j => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 14) (by norm_num)).mul_left
      ((2 : ℝ) * (1 / 14 : ℝ) * scale0 k))
  have h1 := scale0_le_geom k (j + 1)
  rw [pow_succ', ← add_assoc] at h1
  nlinarith

private lemma alpha0_step (k : ℕ) : alpha0 k = (2 : ℝ) * scale0 (k + 1) + alpha0 (k + 1) := by
  dsimp [alpha0]
  rw [(alpha0_summable k).tsum_eq_zero_add]
  simp only [add_zero]
  congr 1
  refine tsum_congr fun j => ?_
  congr 2
  omega

private lemma alpha0_lt (k : ℕ) : alpha0 k < (1 / 4 : ℝ) * scale0 k := by
  dsimp [alpha0]
  have hgeom : HasSum (fun j : ℕ => ((2 : ℝ) * (1 / 14 : ℝ) * scale0 k) * (1 / 14 : ℝ) ^ j)
      (((2 : ℝ) * (1 / 14 : ℝ) * scale0 k) * (1 - 1 / 14 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 14) (by norm_num)).mul_left _
  have hle : ∑' j : ℕ, (2 : ℝ) * scale0 (k + j + 1) ≤
      ((2 : ℝ) * (1 / 14 : ℝ) * scale0 k) * (1 - 1 / 14 : ℝ)⁻¹ := by
    rw [← hgeom.tsum_eq]
    refine (alpha0_summable k).tsum_le_tsum (fun j => ?_) hgeom.summable
    have h1 := scale0_le_geom k (j + 1)
    rw [pow_succ', ← add_assoc] at h1
    nlinarith
  have hs := scale0_pos k
  linarith

private lemma tailSet0_Icc (k : ℕ) :
    Icc (alpha0 k) ((3 / 2 : ℝ) * scale0 k - alpha0 k) ⊆
      blockTailSet len0 blockInt0 scale0 k := by
  refine blockTailSet_Icc_subset scale0_pos scale0_tendsto_zero scale0_tele
    (lo := fun _ => 2) (hi := fun j => 5 * m0 j - 2) (α := alpha0)
    (fun j => by rw [sum_blockInt0]; have := four_le_m0 j; omega)
    (fun j => by have := four_le_m0 j; omega)
    (fun j m h1 h2 => blockSums0_mem_range j m h1 h2)
    (fun j => by simpa only [Nat.cast_ofNat] using alpha0_step j)
    (fun j => tsum_nonneg fun i => mul_nonneg (by norm_num) (scale0_pos _).le)
    alpha0_lt k

/-- The 4 boundary-branch shifts for block `k` in Problem 23(ii). -/
private def branch0 (k : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 5 * m0 k - 2
  | ⟨3, _⟩ => 5 * m0 k

/-- Exact 4-branch recursion for the boundary `frontier (blockTailSet ... k)` in Problem 23(ii). -/
private lemma frontier_tailSet0_step (k : ℕ) :
    frontier (blockTailSet len0 blockInt0 scale0 k) ⊆
      ⋃ b : Fin 4, (fun y => (branch0 k b : ℝ) * scale0 (k + 1) + y) ''
        frontier (blockTailSet len0 blockInt0 scale0 (k + 1)) := by
  have hsum : Summable (fun j => ((∑ i : Fin (len0 j), blockInt0 j i : ℕ) : ℝ) * scale0 (j + 1)) :=
    summable_telescoping_blocks_zero (fun j => (scale0_pos j).le) scale0_tendsto_zero scale0_tele
  have hclosed_k : IsClosed (blockTailSet len0 blockInt0 scale0 k) :=
    (blockTailSet_isCompact (hlen := len0_pos) (fun j => (scale0_pos j).le) hsum k).isClosed
  have hclosed_k1 : IsClosed (blockTailSet len0 blockInt0 scale0 (k + 1)) :=
    (blockTailSet_isCompact (hlen := len0_pos) (fun j => (scale0_pos j).le) hsum (k + 1)).isClosed
  intro x hx
  have hxE : x ∈ blockTailSet len0 blockInt0 scale0 k := by
    rw [frontier, hclosed_k.closure_eq] at hx
    exact hx.1
  have hx_not_int : x ∉ interior (blockTailSet len0 blockInt0 scale0 k) := hx.2
  obtain ⟨d, hd, y, hy, rfl⟩ := (blockTailSet_step k x).mp hxE
  have hy_front : y ∈ frontier (blockTailSet len0 blockInt0 scale0 (k + 1)) := by
    rw [frontier, hclosed_k1.closure_eq]
    refine ⟨hy, fun hy_int => hx_not_int ?_⟩
    have hshift_sub : (fun z => (d : ℝ) * scale0 (k + 1) + z) ''
        interior (blockTailSet len0 blockInt0 scale0 (k + 1)) ⊆
        blockTailSet len0 blockInt0 scale0 k := by
      rintro _ ⟨z, hz, rfl⟩
      exact (blockTailSet_step k _).mpr ⟨d, hd, z, interior_subset hz, rfl⟩
    have hopen : IsOpen ((fun z => (d : ℝ) * scale0 (k + 1) + z) ''
        interior (blockTailSet len0 blockInt0 scale0 (k + 1))) :=
      (Homeomorph.addLeft ((d : ℝ) * scale0 (k + 1))).isOpenMap _ isOpen_interior
    exact mem_interior.mpr ⟨_, hshift_sub, hopen, ⟨y, hy_int, rfl⟩⟩
  have hd_le : d ≤ 5 * m0 k := by
    simpa [sum_blockInt0 k] using blockSums_le_total hd
  have hd_cases : d = 0 ∨ d = 2 ∨ d = 5 * m0 k - 2 ∨ d = 5 * m0 k := by
    by_contra hnot
    push Not at hnot
    have hne1 : d ≠ 1 := fun h => blockSums0_not_one k (h ▸ hd)
    have hne_top1 : d ≠ 5 * m0 k - 1 := fun h => blockSums0_not_top_sub_one k (h ▸ hd)
    have hm4 : 4 ≤ m0 k := four_le_m0 k
    have hd_lo : 3 ≤ d := by omega
    have hd_hi : d ≤ 5 * m0 k - 3 := by omega
    have hy_bnd := blockTailSet_bounds (fun j => (scale0_pos j).le) scale0_tendsto_zero scale0_tele hy
    have hs1 := scale0_pos (k + 1)
    have hα1 := alpha0_lt (k + 1)
    have htele_k := scale0_tele k
    rw [sum_blockInt0 k] at htele_k
    have hlo_lt : alpha0 k < (d : ℝ) * scale0 (k + 1) + y := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
      nlinarith [alpha0_step k, hy_bnd.1]
    have hhi_lt : (d : ℝ) * scale0 (k + 1) + y < (3 / 2 : ℝ) * scale0 k - alpha0 k := by
      have hd_cast : (d : ℝ) ≤ 5 * (m0 k : ℝ) - 3 := by
        have h1 : d + 3 ≤ 5 * m0 k := by omega
        have h2 : (d : ℝ) + 3 ≤ 5 * (m0 k : ℝ) := by exact_mod_cast h1
        linarith
      push_cast at htele_k
      nlinarith [alpha0_step k, hy_bnd.2]
    exact hx_not_int (mem_interior.mpr ⟨Ioo (alpha0 k) ((3 / 2 : ℝ) * scale0 k - alpha0 k),
      Ioo_subset_Icc_self.trans (tailSet0_Icc k), isOpen_Ioo, hlo_lt, hhi_lt⟩)
  rcases hd_cases with rfl | rfl | rfl | rfl
  · exact mem_iUnion.mpr ⟨⟨0, by omega⟩, y, hy_front, rfl⟩
  · exact mem_iUnion.mpr ⟨⟨1, by omega⟩, y, hy_front, rfl⟩
  · exact mem_iUnion.mpr ⟨⟨2, by omega⟩, y, hy_front, rfl⟩
  · exact mem_iUnion.mpr ⟨⟨3, by omega⟩, y, hy_front, rfl⟩

/-- Explicit shift of the `4^k` cover of `frontier (achievementSet x0)` at level `k`. -/
private noncomputable def coverShift0 (k : ℕ) (w : Fin k → Fin 4) : ℝ :=
  ∑ j : Fin k, (branch0 j.1 (w j) : ℝ) * scale0 (j.1 + 1)

private lemma frontier_x0_cover (k : ℕ) :
    frontier (blockTailSet len0 blockInt0 scale0 0) ⊆
      ⋃ w : Fin k → Fin 4,
        Icc (coverShift0 k w) (coverShift0 k w + (3 / 2 : ℝ) * scale0 k) := by
  have hsum : Summable (fun j => ((∑ i : Fin (len0 j), blockInt0 j i : ℕ) : ℝ) * scale0 (j + 1)) :=
    summable_telescoping_blocks_zero (fun j => (scale0_pos j).le) scale0_tendsto_zero scale0_tele
  suffices h : frontier (blockTailSet len0 blockInt0 scale0 0) ⊆
      ⋃ w : Fin k → Fin 4, (fun y => coverShift0 k w + y) ''
        frontier (blockTailSet len0 blockInt0 scale0 k) by
    intro x hx
    obtain ⟨w, y, hy, rfl⟩ := mem_iUnion.mp (h hx)
    have hcl : IsClosed (blockTailSet len0 blockInt0 scale0 k) :=
      (blockTailSet_isCompact (hlen := len0_pos) (fun j => (scale0_pos j).le) hsum k).isClosed
    have hyE : y ∈ blockTailSet len0 blockInt0 scale0 k := by
      rw [frontier, hcl.closure_eq] at hy
      exact hy.1
    have hb := blockTailSet_bounds (fun j => (scale0_pos j).le) scale0_tendsto_zero scale0_tele hyE
    exact mem_iUnion.mpr ⟨w, by linarith [hb.1], by linarith [hb.2]⟩
  induction k with
  | zero =>
    intro x hx
    refine mem_iUnion.mpr ⟨Fin.elim0, x, hx, by simp [coverShift0]⟩
  | succ k ih =>
    intro x hx
    obtain ⟨w, y, hy, rfl⟩ := mem_iUnion.mp (ih hx)
    obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.mp (frontier_tailSet0_step k hy)
    refine mem_iUnion.mpr ⟨Fin.snoc w b, z, hz, ?_⟩
    have hshift : coverShift0 (k + 1) (Fin.snoc w b) =
        coverShift0 k w + (branch0 k b : ℝ) * scale0 (k + 1) := by
      dsimp [coverShift0]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hshift]
    ring

/-- **Theorem B2 (Resolution of Problem 23(ii)).**
The explicit positive summable series `x0` defines an achievable Cantorval whose boundary has
Hausdorff dimension `0`. -/
theorem problem23_dim_zero :
    Summable x0 ∧
    (∀ n, 0 < x0 n) ∧
    IsCompact (achievementSet x0) ∧
    (∃ a b, a < b ∧ Icc a b ⊆ achievementSet x0) ∧
    closure (interior (achievementSet x0)) = achievementSet x0 ∧
    (∀ k : ℕ,
      Ioo ((3 / 2 : ℝ) * scale0 (k + 1)) (2 * scale0 (k + 1)) ⊆ (achievementSet x0)ᶜ ∧
      (0 : ℝ) ∈ achievementSet x0 ∧
      2 * scale0 (k + 1) ∈ achievementSet x0 ∧
      2 * scale0 (k + 2) < (3 / 2 : ℝ) * scale0 (k + 1)) ∧
    dimH (frontier (achievementSet x0)) = 0 := by
  have hsum_blk : Summable (fun k => ((∑ j : Fin (len0 k), blockInt0 k j : ℕ) : ℝ) * scale0 (k + 1)) :=
    summable_telescoping_blocks_zero (fun k => (scale0_pos k).le) scale0_tendsto_zero scale0_tele
  have hx0_pos : ∀ n, 0 < x0 n := by
    intro n
    dsimp [x0, blockSeries]
    have hbi : 0 < blockInt0 ((blockEquiv len0 len0_pos).symm n).1 ((blockEquiv len0 len0_pos).symm n).2 := by
      dsimp [blockInt0]; split_ifs <;> norm_num
    exact mul_pos (Nat.cast_pos.mpr hbi) (scale0_pos _)
  have hx0_sum : Summable x0 :=
    blockSeries_summable (hlen := len0_pos) (fun k => (scale0_pos k).le) hsum_blk
  have hx0_comp : IsCompact (achievementSet x0) :=
    isCompact_achievementSet (fun n => (hx0_pos n).le) hx0_sum
  have hx0_eq : achievementSet x0 = blockTailSet len0 blockInt0 scale0 0 :=
    achievementSet_blockSeries_eq_tailSet_zero (fun k => (scale0_pos k).le) hsum_blk
  have hcl_int : closure (interior (achievementSet x0)) = achievementSet x0 := by
    rw [hx0_eq]
    exact blockTailSet_closure_interior (hlen := len0_pos) scale0_pos scale0_tendsto_zero
      scale0_tele alpha0_lt tailSet0_Icc
  have hgaps : ∀ k : ℕ,
      Ioo ((3 / 2 : ℝ) * scale0 (k + 1)) (2 * scale0 (k + 1)) ⊆ (achievementSet x0)ᶜ ∧
      (0 : ℝ) ∈ achievementSet x0 ∧
      2 * scale0 (k + 1) ∈ achievementSet x0 ∧
      2 * scale0 (k + 2) < (3 / 2 : ℝ) * scale0 (k + 1) := by
    intro k
    rw [hx0_eq]
    exact blockTailSet_gaps scale0_pos
      (fun j => (scale0_step_fourteen j).trans (by linarith [scale0_pos j]))
      scale0_tendsto_zero scale0_tele
      (fun j => by simpa using blockSums0_of_ab j 0 0 (Nat.zero_le _) (Nat.zero_le _))
      (fun j => blockSums0_mem_range j 2 le_rfl (by have := four_le_m0 j; omega))
      blockSums0_not_one k
  have hdim0 : dimH (frontier (achievementSet x0)) = 0 := by
    rw [hx0_eq, ← nonpos_iff_eq_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact le_top
    lift ε to ℝ≥0 using hε_top
    have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    refine dimH_le_of_hausdorffMeasure_ne_top ?_
    have hzero : μH[(ε : ℝ)] (frontier (blockTailSet len0 blockInt0 scale0 0)) = 0 := by
      rw [← nonpos_iff_eq_zero]
      let r : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((3 / 2 : ℝ) * scale0 k)
      have hr : Tendsto r atTop (𝓝 0) := by
        have h0 : Tendsto (fun k => (3 / 2 : ℝ) * scale0 k) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul scale0_tendsto_zero
        have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using h1
      let t : ∀ k : ℕ, (Fin k → Fin 4) → Set ℝ := fun k w =>
        Icc (coverShift0 k w) (coverShift0 k w + (3 / 2 : ℝ) * scale0 k)
      have ht : ∀ᶠ k in atTop, ∀ w : Fin k → Fin 4, ediam (t k w) ≤ r k :=
        Eventually.of_forall fun k w => by
          dsimp [t, r]
          rw [Real.ediam_Icc]
          simp only [add_sub_cancel_left, le_rfl]
      have hcov : ∀ᶠ k in atTop, frontier (blockTailSet len0 blockInt0 scale0 0) ⊆ ⋃ w, t k w :=
        Eventually.of_forall frontier_x0_cover
      have hle := hausdorffMeasure_le_liminf_sum (ε : ℝ)
        (frontier (blockTailSet len0 blockInt0 scale0 0)) r hr t ht hcov
      refine hle.trans ?_
      have hsum_tend : Tendsto (fun k : ℕ => ∑ w : Fin k → Fin 4, ediam (t k w) ^ (ε : ℝ))
          atTop (𝓝 0) := by
        have hdom_real : Tendsto (fun k : ℕ => ((4 : ℝ) ^ k) * ((3 / 2 : ℝ) * scale0 k) ^ (ε : ℝ))
            atTop (𝓝 0) := by
          obtain ⟨K, hK⟩ := exists_nat_gt (6 / (ε : ℝ))
          have hK_ineq : (6 : ℝ) < (ε : ℝ) * (K : ℝ) := by
            rwa [div_lt_iff₀ hε_pos, mul_comm] at hK
          set q : ℝ := 4 * (1 / 2 : ℝ) ^ ((ε : ℝ) * (K : ℝ) / 2)
          have hq_nonneg : 0 ≤ q := by positivity
          have hq_lt_one : q < 1 := by
            have hpow : (1 / 2 : ℝ) ^ ((ε : ℝ) * (K : ℝ) / 2) < (1 / 2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
            have h12 : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by norm_num
            dsimp [q]
            linarith
          have hq_tend : Tendsto (fun k : ℕ => q ^ k * (3 / 2 : ℝ) ^ (ε : ℝ)) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const ((3 / 2 : ℝ) ^ (ε : ℝ))
          refine squeeze_zero' (Eventually.of_forall fun k => by
              have := scale0_pos k; positivity) ?_ hq_tend
          filter_upwards [eventually_ge_atTop K] with k hk
          have hscale_le : scale0 k ≤ (1 / 2 : ℝ) ^ (k * (k + 5) / 2) := scale0_superexp k
          have hexp_ge : (k : ℝ) * (K : ℝ) / 2 ≤ ((k * (k + 5) / 2 : ℕ) : ℝ) := by
            have hnat : k * K ≤ 2 * (k * (k + 5) / 2) := by
              have hev : 2 ∣ k * (k + 5) := by
                rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
                · exact ⟨r * (r + r + 5), by ring⟩
                · exact ⟨(2 * r + 1) * (r + 3), by ring⟩
              have hdiv : 2 * (k * (k + 5) / 2) = k * (k + 5) := Nat.mul_div_cancel' hev
              rw [hdiv]
              exact Nat.mul_le_mul_left k (by omega)
            have hreal : (k : ℝ) * (K : ℝ) ≤ 2 * ((k * (k + 5) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have h1 : (scale0 k) ^ (ε : ℝ) ≤ ((1 / 2 : ℝ) ^ ((ε : ℝ) * (K : ℝ) / 2)) ^ k := by
            calc (scale0 k) ^ (ε : ℝ)
                ≤ ((1 / 2 : ℝ) ^ (k * (k + 5) / 2)) ^ (ε : ℝ) :=
                  Real.rpow_le_rpow (scale0_pos k).le hscale_le hε_pos.le
              _ = (1 / 2 : ℝ) ^ (((k * (k + 5) / 2 : ℕ) : ℝ) * (ε : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              _ ≤ (1 / 2 : ℝ) ^ (((k : ℝ) * (K : ℝ) / 2) * (ε : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
                    (mul_le_mul_of_nonneg_right hexp_ge hε_pos.le)
              _ = ((1 / 2 : ℝ) ^ ((ε : ℝ) * (K : ℝ) / 2)) ^ (k : ℝ) := by
                  rw [← Real.rpow_mul (by norm_num)]
                  congr 1; ring
              _ = ((1 / 2 : ℝ) ^ ((ε : ℝ) * (K : ℝ) / 2)) ^ k := Real.rpow_natCast _ _
          calc (4 : ℝ) ^ k * ((3 / 2 : ℝ) * scale0 k) ^ (ε : ℝ)
              = (4 : ℝ) ^ k * ((3 / 2 : ℝ) ^ (ε : ℝ) * (scale0 k) ^ (ε : ℝ)) := by
                  rw [Real.mul_rpow (by norm_num) (scale0_pos k).le]
            _ ≤ (4 : ℝ) ^ k * ((3 / 2 : ℝ) ^ (ε : ℝ) * ((1 / 2 : ℝ) ^ ((ε : ℝ) * (K : ℝ) / 2)) ^ k) := by
                  gcongr
            _ = q ^ k * (3 / 2 : ℝ) ^ (ε : ℝ) := by
                  dsimp [q]; rw [mul_pow]; ring
        have hdom_enn : Tendsto (fun k : ℕ =>
            ENNReal.ofReal (((4 : ℝ) ^ k) * ((3 / 2 : ℝ) * scale0 k) ^ (ε : ℝ))) atTop (𝓝 0) := by
          have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hdom_real
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_enn
          (fun _ => zero_le) (fun k => ?_)
        have hterm : ∀ w : Fin k → Fin 4,
            ediam (t k w) ^ (ε : ℝ) = ENNReal.ofReal (((3 / 2 : ℝ) * scale0 k) ^ (ε : ℝ)) := by
          intro w
          dsimp [t]
          rw [Real.ediam_Icc, add_sub_cancel_left,
            ENNReal.ofReal_rpow_of_pos (mul_pos (by norm_num) (scale0_pos k))]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity)]
        have h4 : ENNReal.ofReal ((4 : ℝ) ^ k) = ((4 ^ k : ℕ) : ℝ≥0∞) := by
          rw [show (4 : ℝ) ^ k = ((4 ^ k : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
        rw [h4]
      rw [hsum_tend.liminf_eq]
    rw [hzero]
    exact ENNReal.zero_ne_top
  refine ⟨hx0_sum, hx0_pos, hx0_comp,
    ⟨alpha0 0, (3 / 2 : ℝ) * scale0 0 - alpha0 0, by linarith [alpha0_lt 0, scale0_pos 0],
      hx0_eq.symm ▸ tailSet0_Icc 0⟩,
    hcl_int, hgaps, hdim0⟩

/-! ## Part B(i): Problem 23(i) — Achievable Cantorval with `dimH (frontier E) = 1` -/

/-- Triangular-number recursion helper `k*(k+1)/2 + (k+1) = (k+1)*(k+2)/2`. -/
private lemma tri_succ (k : ℕ) : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  have hd1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hd2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
  nlinarith

/-- Block length `k + 4` for Problem 23(i) (block `k` corresponds to `(q, p) = (k+1, k+3)`). -/
abbrev len1 (k : ℕ) : ℕ := k + 4

private lemma len1_pos (k : ℕ) : 0 < len1 k := by dsimp [len1]; omega

/-- Integer block entries `(2, 4, ..., 2^(k+3), 2^(k+1) + 1)` for Problem 23(i). -/
def blockInt1 (k : ℕ) (j : Fin (len1 k)) : ℕ :=
  if j.1 < k + 3 then 2 ^ (j.1 + 1) else 2 ^ (k + 1) + 1

/-- Telescoping scale sequence for Problem 23(i). -/
noncomputable def scale1 : ℕ → ℝ
  | 0 => 1
  | k + 1 => (3 : ℝ) / (18 * (2 : ℝ) ^ (k + 1) + 1) * scale1 k

/-- Explicit positive summable series for Problem 23(i). -/
noncomputable def x1 : ℕ → ℝ :=
  blockSeries len1 len1_pos blockInt1 scale1

private lemma scale1_pos (k : ℕ) : 0 < scale1 k := by
  induction k with
  | zero => simp [scale1]
  | succ k ih =>
    dsimp [scale1]
    positivity

private lemma scale1_step_twelve (k : ℕ) : scale1 (k + 1) ≤ (1 / 12 : ℝ) * scale1 k := by
  dsimp [scale1]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hfrac : (3 : ℝ) / (18 * (2 : ℝ) ^ (k + 1) + 1) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact mul_le_mul_of_nonneg_right hfrac (scale1_pos k).le

private lemma scale1_le_geom (k j : ℕ) :
    scale1 (k + j) ≤ (1 / 12 : ℝ) ^ j * scale1 k := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc scale1 (k + (j + 1)) = scale1 (k + j + 1) := by rw [add_assoc]
      _ ≤ (1 / 12 : ℝ) * scale1 (k + j) := scale1_step_twelve (k + j)
      _ ≤ (1 / 12 : ℝ) * ((1 / 12 : ℝ) ^ j * scale1 k) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 12 : ℝ) ^ (j + 1) * scale1 k := by rw [pow_succ']; ring

private lemma scale1_tendsto_zero : Tendsto scale1 atTop (𝓝 0) := by
  refine squeeze_zero (fun k => (scale1_pos k).le)
    (fun k => by simpa [scale1] using scale1_le_geom 0 k) ?_
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num)

private lemma scale1_lower_step (k : ℕ) :
    (3 / 19 : ℝ) * scale1 k / (2 : ℝ) ^ (k + 1) ≤ scale1 (k + 1) := by
  dsimp [scale1]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hden : 18 * (2 : ℝ) ^ (k + 1) + 1 ≤ 19 * (2 : ℝ) ^ (k + 1) := by linarith
  have hfrac : (3 : ℝ) / (19 * (2 : ℝ) ^ (k + 1)) ≤ 3 / (18 * (2 : ℝ) ^ (k + 1) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have hEq : (3 / 19 : ℝ) * scale1 k / (2 : ℝ) ^ (k + 1) =
      3 / (19 * (2 : ℝ) ^ (k + 1)) * scale1 k := by ring
  rw [hEq]
  exact mul_le_mul_of_nonneg_right hfrac (scale1_pos k).le

private lemma scale1_lower_bound (k : ℕ) :
    (3 / 19 : ℝ) ^ k / (2 : ℝ) ^ (k * (k + 1) / 2) ≤ scale1 k := by
  induction k with
  | zero => simp [scale1]
  | succ k ih =>
    have h1 := scale1_lower_step k
    have h2 : (3 / 19 : ℝ) * ((3 / 19 : ℝ) ^ k / (2 : ℝ) ^ (k * (k + 1) / 2)) / (2 : ℝ) ^ (k + 1) ≤
        scale1 (k + 1) := by
      refine le_trans ?_ h1
      gcongr
    have hrew : (3 / 19 : ℝ) * ((3 / 19 : ℝ) ^ k / (2 : ℝ) ^ (k * (k + 1) / 2)) / (2 : ℝ) ^ (k + 1) =
        (3 / 19 : ℝ) ^ (k + 1) / (2 : ℝ) ^ ((k + 1) * (k + 2) / 2) := by
      rw [← tri_succ k, pow_add, pow_succ']
      ring
    rwa [hrew] at h2

private lemma sum_two_pow_succ (p : ℕ) :
    ∑ j ∈ Finset.range p, 2 ^ (j + 1) = 2 ^ (p + 1) - 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    have hge : 2 ≤ 2 ^ (p + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ (2 : ℕ) (p + 1)]
    omega

private lemma sum_blockInt1 (k : ℕ) :
    ∑ j : Fin (len1 k), blockInt1 k j = 9 * 2 ^ (k + 1) - 1 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : blockInt1 k (Fin.last (k + 3)) = 2 ^ (k + 1) + 1 := by
    simp [blockInt1]
  rw [hlast]
  have hfirst : ∑ j : Fin (k + 3), blockInt1 k j.castSucc = ∑ j ∈ Finset.range (k + 3), 2 ^ (j + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [blockInt1, j.2]
  rw [hfirst, sum_two_pow_succ (k + 3)]
  have hpow : 2 ^ (k + 4) = 8 * 2 ^ (k + 1) := by
    rw [show k + 4 = (k + 1) + 3 by omega, pow_add]; ring
  have hge : 2 ≤ 8 * 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  rw [show k + 3 + 1 = k + 4 by omega, hpow]
  omega

private lemma scale1_tele (k : ℕ) :
    ((∑ j : Fin (len1 k), blockInt1 k j : ℕ) : ℝ) * scale1 (k + 1) =
      (3 / 2 : ℝ) * (scale1 k - scale1 (k + 1)) := by
  rw [sum_blockInt1 k]
  have hge : 1 ≤ 9 * 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  rw [Nat.cast_sub hge]
  dsimp [scale1]
  have hden : (18 * (2 : ℝ) ^ (k + 1) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hden]
  ring

/-- Binary representation lemma: every `r < 2 ^ p` is a subset sum of `(1, 2, ..., 2^(p-1))`,
hence `2 * r` is a subset sum of `(2, 4, ..., 2^p)`. -/
private lemma binary_subsum (p r : ℕ) (hr : r < 2 ^ p) :
    ∃ b : Fin p → Bool, ∑ j : Fin p, (if b j then 2 ^ (j.1 + 1) else 0) = 2 * r := by
  induction p generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    exact ⟨Fin.elim0, by simp⟩
  | succ p ih =>
    obtain ⟨b, hb⟩ := ih (r / 2) (by rw [pow_succ] at hr; omega)
    let b' : Fin (p + 1) → Bool := Fin.cons (decide (r % 2 = 1)) b
    refine ⟨b', ?_⟩
    rw [Fin.sum_univ_succ]
    have htail : ∑ j : Fin p, (if b' j.succ then 2 ^ (j.succ.1 + 1) else 0) =
        2 * ∑ j : Fin p, (if b j then 2 ^ (j.1 + 1) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [b', Fin.cons_succ, Fin.val_succ]
      cases b j <;> simp [pow_succ']
    rw [htail, hb]
    simp only [b', Fin.cons_zero, Fin.val_zero, zero_add, pow_one]
    by_cases hmod : r % 2 = 1
    · simp only [hmod, decide_true, ↓reduceIte]; omega
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Exact characterization of `blockSums len1 blockInt1 k`. -/
private lemma mem_blockSums1_iff (k m : ℕ) :
    m ∈ blockSums len1 blockInt1 k ↔
      (Even m ∧ m < 2 ^ (k + 4)) ∨
      (2 ^ (k + 1) + 1 ≤ m ∧ Odd m ∧ m < 2 ^ (k + 4) + 2 ^ (k + 1) + 1) := by
  have hfirst_sum : ∀ b : Fin (k + 3) → Bool,
      Even (∑ j : Fin (k + 3), if b j then 2 ^ (j.1 + 1) else 0) ∧
      (∑ j : Fin (k + 3), if b j then 2 ^ (j.1 + 1) else 0) < 2 ^ (k + 4) := by
    intro b
    constructor
    · refine Finset.even_sum _ fun j _ => ?_
      cases b j
      · exact Even.zero
      · rw [pow_succ']; exact even_two_mul _
    · have hle : ∑ j : Fin (k + 3), (if b j then 2 ^ (j.1 + 1) else 0) ≤
          ∑ j ∈ Finset.range (k + 3), 2 ^ (j + 1) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_le_sum fun j _ => by cases b j <;> simp
      rw [sum_two_pow_succ (k + 3), show k + 3 + 1 = k + 4 by omega] at hle
      have hge : 2 ≤ 2 ^ (k + 4) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  constructor
  · rintro ⟨b, rfl⟩
    rw [Fin.sum_univ_castSucc]
    have hsplit : ∑ j : Fin (k + 3), (if b j.castSucc then blockInt1 k j.castSucc else 0) =
        ∑ j : Fin (k + 3), (if b j.castSucc then 2 ^ (j.1 + 1) else 0) :=
      Finset.sum_congr rfl fun j _ => by simp [blockInt1, j.2]
    rw [hsplit]
    obtain ⟨hev, hlt⟩ := hfirst_sum (fun j => b j.castSucc)
    cases hlast : b (Fin.last (k + 3))
    · left
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨hev, hlt⟩
    · right
      simp only [↓reduceIte, blockInt1, Fin.val_last, lt_self_iff_false]
      refine ⟨by omega, ?_, by omega⟩
      obtain ⟨r, hr⟩ := hev
      refine ⟨r + 2 ^ k, ?_⟩
      rw [hr, pow_succ']
      ring
  · rintro (⟨⟨r, rfl⟩, hlt⟩ | ⟨hlo, ⟨r, rfl⟩, hhi⟩)
    · obtain ⟨b, hb⟩ := binary_subsum (k + 3) r (by rw [pow_succ'] at hlt; omega)
      refine ⟨Fin.snoc (α := fun _ => Bool) b false, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
      have h1 : ∑ j : Fin (k + 3),
          (if Fin.snoc (α := fun _ => Bool) b false j.castSucc then blockInt1 k j.castSucc else 0) =
          ∑ j : Fin (k + 3), (if b j then 2 ^ (j.1 + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => by simp [Fin.snoc_castSucc, blockInt1, j.2]
      rw [h1, hb]; ring
    · have hlt_r : r - 2 ^ k < 2 ^ (k + 3) := by
        have h1 : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := pow_succ' 2 (k + 3)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        omega
      obtain ⟨b, hb⟩ := binary_subsum (k + 3) (r - 2 ^ k) hlt_r
      refine ⟨Fin.snoc (α := fun _ => Bool) b true, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ j : Fin (k + 3),
          (if Fin.snoc (α := fun _ => Bool) b true j.castSucc then blockInt1 k j.castSucc else 0) =
          ∑ j : Fin (k + 3), (if b j then 2 ^ (j.1 + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => by simp [Fin.snoc_castSucc, blockInt1, j.2]
      rw [h1, hb]
      simp only [Fin.snoc_last, ↓reduceIte, blockInt1, Fin.val_last, lt_self_iff_false]
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      omega

private lemma blockSums1_mid_run (k m : ℕ) (h1 : 2 ^ (k + 1) ≤ m) (h2 : m ≤ 2 ^ (k + 4) - 1) :
    m ∈ blockSums len1 blockInt1 k := by
  rw [mem_blockSums1_iff]
  rcases Nat.even_or_odd m with hev | hodd
  · left
    have hpos : 1 ≤ 2 ^ (k + 4) := Nat.one_le_pow _ _ (by norm_num)
    exact ⟨hev, by omega⟩
  · right
    have hne : m ≠ 2 ^ (k + 1) := by
      intro h
      rw [h, pow_succ'] at hodd
      obtain ⟨r, hr⟩ := hodd
      omega
    have hpos : 1 ≤ 2 ^ (k + 4) := Nat.one_le_pow _ _ (by norm_num)
    have hpos1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    exact ⟨by omega, hodd, by omega⟩

/-- The `2^(k+1)` wing elements `W_k = W_k^- ∪ W_k^+` of block `k` in Problem 23(i). -/
def wingVal (k : ℕ) (i : Fin (2 ^ (k + 1))) : ℕ :=
  if i.1 < 2 ^ k then 2 * i.1 else 2 ^ (k + 4) + 1 + 2 * (i.1 - 2 ^ k)

private lemma wingVal_mem_blockSums1 (k : ℕ) (i : Fin (2 ^ (k + 1))) :
    wingVal k i ∈ blockSums len1 blockInt1 k := by
  rw [mem_blockSums1_iff]
  dsimp [wingVal]
  split_ifs with hlt
  · left
    refine ⟨even_two_mul _, ?_⟩
    have hpow : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
    omega
  · right
    have hi := i.2
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hpow4 : 2 ^ (k + 4) = 8 * 2 ^ (k + 1) := by
      rw [show k + 4 = (k + 1) + 3 by omega, pow_add]; ring
    refine ⟨by omega, ⟨2 ^ (k + 3) + (i.1 - 2 ^ k), ?_⟩, by omega⟩
    rw [show k + 4 = (k + 3) + 1 by omega, pow_succ']
    ring

private lemma wingVal_sep (k : ℕ) (i : Fin (2 ^ (k + 1))) {a : ℕ}
    (ha : a ∈ blockSums len1 blockInt1 k) (hne : a ≠ wingVal k i) :
    a + 2 ≤ wingVal k i ∨ wingVal k i + 2 ≤ a := by
  rw [mem_blockSums1_iff] at ha
  unfold wingVal at hne ⊢
  split_ifs at hne ⊢ with hlt
  · rcases ha with ⟨⟨r, rfl⟩, _⟩ | ⟨hlo, _, _⟩
    · omega
    · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      omega
  · rcases ha with ⟨_, hlt_a⟩ | ⟨_, ⟨r, rfl⟩, _⟩
    · omega
    · have hpow : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := pow_succ' 2 (k + 3)
      omega

private lemma wingVal_injective (k : ℕ) : Function.Injective (wingVal k) := by
  intro i j hEq
  dsimp [wingVal] at hEq
  have hpow4 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  split_ifs at hEq with hi hj
  · exact Fin.ext (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

/-- Left endpoint sequence `α1 k = ∑' j, 2^(k+j+1) * scale1 (k + j + 1)` for Problem 23(i). -/
private noncomputable def alpha1 (k : ℕ) : ℝ :=
  ∑' j : ℕ, (2 : ℝ) ^ (k + j + 1) * scale1 (k + j + 1)

private lemma two_pow_mul_scale1_lt (j : ℕ) :
    (2 : ℝ) ^ (j + 1) * scale1 (j + 1) ≤ (1 / 6 : ℝ) * scale1 j := by
  dsimp [scale1]
  have hden : (0 : ℝ) < 18 * (2 : ℝ) ^ (j + 1) + 1 := by positivity
  have h1 : (2 : ℝ) ^ (j + 1) * (3 / (18 * (2 : ℝ) ^ (j + 1) + 1)) ≤ 1 / 6 := by
    rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
    linarith
  have hEq : (2 : ℝ) ^ (j + 1) * (3 / (18 * (2 : ℝ) ^ (j + 1) + 1) * scale1 j) =
      (2 : ℝ) ^ (j + 1) * (3 / (18 * (2 : ℝ) ^ (j + 1) + 1)) * scale1 j := by ring
  rw [hEq]
  exact mul_le_mul_of_nonneg_right h1 (scale1_pos j).le

private lemma alpha1_summable (k : ℕ) :
    Summable (fun j : ℕ => (2 : ℝ) ^ (k + j + 1) * scale1 (k + j + 1)) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (scale1_pos _).le) (fun j => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num)).mul_left
      ((1 / 6 : ℝ) * scale1 k))
  have h1 := two_pow_mul_scale1_lt (k + j)
  have h2 := scale1_le_geom k j
  nlinarith

private lemma alpha1_step (k : ℕ) :
    alpha1 k = (2 : ℝ) ^ (k + 1) * scale1 (k + 1) + alpha1 (k + 1) := by
  dsimp [alpha1]
  rw [(alpha1_summable k).tsum_eq_zero_add]
  simp only [add_zero]
  congr 1
  refine tsum_congr fun j => ?_
  have hidx : k + (j + 1) + 1 = k + 1 + j + 1 := by omega
  rw [hidx]

private lemma alpha1_lt (k : ℕ) : alpha1 k < (1 / 4 : ℝ) * scale1 k := by
  dsimp [alpha1]
  have hgeom : HasSum (fun j : ℕ => ((1 / 6 : ℝ) * scale1 k) * (1 / 12 : ℝ) ^ j)
      (((1 / 6 : ℝ) * scale1 k) * (1 - 1 / 12 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num)).mul_left _
  have hle : ∑' j : ℕ, (2 : ℝ) ^ (k + j + 1) * scale1 (k + j + 1) ≤
      ((1 / 6 : ℝ) * scale1 k) * (1 - 1 / 12 : ℝ)⁻¹ := by
    rw [← hgeom.tsum_eq]
    refine (alpha1_summable k).tsum_le_tsum (fun j => ?_) hgeom.summable
    have h1 := two_pow_mul_scale1_lt (k + j)
    have h2 := scale1_le_geom k j
    nlinarith
  have hs := scale1_pos k
  linarith

/-- The embedded Moran Cantor set `Λ ⊆ frontier (achievementSet x1)`. -/
def moranSet : Set ℝ :=
  {s | ∃ ω : ∀ k : ℕ, Fin (2 ^ (k + 1)),
    HasSum (fun k => (wingVal k (ω k) : ℝ) * scale1 (k + 1)) s}

private lemma moranSet_isCompact : IsCompact moranSet := by
  have hsum_blk : Summable (fun k => ((∑ j : Fin (len1 k), blockInt1 k j : ℕ) : ℝ) * scale1 (k + 1)) :=
    summable_telescoping_blocks_zero (fun k => (scale1_pos k).le) scale1_tendsto_zero scale1_tele
  let φ : (∀ k : ℕ, Fin (2 ^ (k + 1))) → ℝ := fun ω =>
    ∑' k, (wingVal k (ω k) : ℝ) * scale1 (k + 1)
  have hφ_cont : Continuous φ := by
    refine continuous_tsum
      (u := fun k => ((∑ j : Fin (len1 k), blockInt1 k j : ℕ) : ℝ) * scale1 (k + 1)) ?_ hsum_blk ?_
    · intro k
      have h1 : Continuous (fun i : Fin (2 ^ (k + 1)) => (wingVal k i : ℝ) * scale1 (k + 1)) :=
        continuous_of_discreteTopology
      exact h1.comp (continuous_apply k)
    · intro k ω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale1_pos _).le)]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast blockSums_le_total (wingVal_mem_blockSums1 k (ω k))) (scale1_pos _).le
  have hrange : moranSet = range φ := by
    ext s
    constructor
    · rintro ⟨ω, hω⟩
      exact ⟨ω, hω.tsum_eq⟩
    · rintro ⟨ω, rfl⟩
      refine ⟨ω, (hsum_blk.of_nonneg_of_le
        (fun k => mul_nonneg (Nat.cast_nonneg _) (scale1_pos _).le)
        (fun k => mul_le_mul_of_nonneg_right
          (by exact_mod_cast blockSums_le_total (wingVal_mem_blockSums1 k (ω k)))
          (scale1_pos _).le)).hasSum⟩
  rw [hrange]
  exact isCompact_range hφ_cont

private lemma moranSet_subset_frontier :
    moranSet ⊆ frontier (blockTailSet len1 blockInt1 scale1 0) := by
  have hsum_blk : Summable (fun k => ((∑ j : Fin (len1 k), blockInt1 k j : ℕ) : ℝ) * scale1 (k + 1)) :=
    summable_telescoping_blocks_zero (fun k => (scale1_pos k).le) scale1_tendsto_zero scale1_tele
  have hclosed : IsClosed (blockTailSet len1 blockInt1 scale1 0) :=
    (blockTailSet_isCompact (hlen := len1_pos) (fun k => (scale1_pos k).le) hsum_blk 0).isClosed
  intro x hx
  obtain ⟨ω, hω⟩ := hx
  have hxE : x ∈ blockTailSet len1 blockInt1 scale1 0 :=
    ⟨fun k => wingVal k (ω k), fun k => by simpa using wingVal_mem_blockSums1 k (ω k),
      by simpa only [zero_add] using hω⟩
  rw [frontier, hclosed.closure_eq]
  refine ⟨hxE, ?_⟩
  intro hx_int
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  obtain ⟨k, hk⟩ := (scale1_tendsto_zero.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).exists
  set xk := ∑ j ∈ Finset.range (k + 1), (wingVal j (ω j) : ℝ) * scale1 (j + 1)
  set z := xk + (7 / 4 : ℝ) * scale1 (k + 1)
  have hx_tail : x - xk ∈ blockTailSet len1 blockInt1 scale1 (k + 1) := by
    refine ⟨fun j => wingVal (k + 1 + j) (ω (k + 1 + j)),
      fun j => wingVal_mem_blockSums1 (k + 1 + j) (ω (k + 1 + j)), ?_⟩
    have h1 := (hasSum_nat_add_iff' (f := fun j => (wingVal j (ω j) : ℝ) * scale1 (j + 1)) (k + 1)).mpr hω
    have hEq_term : ∀ a b : ℕ, a = b →
        (wingVal a (ω a) : ℝ) * scale1 (a + 1) = (wingVal b (ω b) : ℝ) * scale1 (b + 1) := by
      rintro a _ rfl; rfl
    have hfun : (fun n => (wingVal (n + (k + 1)) (ω (n + (k + 1))) : ℝ) * scale1 (n + (k + 1) + 1)) =
        fun j => (wingVal (k + 1 + j) (ω (k + 1 + j)) : ℝ) * scale1 (k + 1 + j + 1) :=
      funext fun j => hEq_term (j + (k + 1)) (k + 1 + j) (add_comm j (k + 1))
    rwa [hfun] at h1
  have hxbnd := blockTailSet_bounds (fun j => (scale1_pos j).le) scale1_tendsto_zero scale1_tele hx_tail
  have hz_ball : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hs1 := scale1_pos (k + 1)
    have hs_le : scale1 (k + 1) ≤ scale1 k := by
      linarith [scale1_step_twelve k, scale1_pos k]
    dsimp [z]
    constructor <;> linarith [hxbnd.1, hxbnd.2, hk, hs_le]
  have hzE : z ∈ blockTailSet len1 blockInt1 scale1 0 := interior_subset (hε hz_ball)
  obtain ⟨c, hc, hcs⟩ := hzE
  by_cases hall : ∀ j ≤ k, c j = wingVal j (ω j)
  · have hz_tail : z - xk ∈ blockTailSet len1 blockInt1 scale1 (k + 1) := by
      refine ⟨fun j => c (k + 1 + j), fun j => by simpa [add_assoc] using hc (k + 1 + j), ?_⟩
      have h1 := (hasSum_nat_add_iff' (f := fun j => (c j : ℝ) * scale1 (0 + j + 1)) (k + 1)).mpr hcs
      have hpref : ∑ j ∈ Finset.range (k + 1), (c j : ℝ) * scale1 (0 + j + 1) = xk := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [hall j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [hpref] at h1
      have hfun : (fun n => (c (n + (k + 1)) : ℝ) * scale1 (0 + (n + (k + 1)) + 1)) =
          fun j => (c (k + 1 + j) : ℝ) * scale1 (k + 1 + j + 1) := by
        funext j
        have hcomm : j + (k + 1) = k + 1 + j := add_comm j (k + 1)
        rw [hcomm, zero_add]
      rwa [hfun] at h1
    have hzbnd := blockTailSet_bounds (fun j => (scale1_pos j).le) scale1_tendsto_zero scale1_tele hz_tail
    dsimp [z] at hzbnd
    linarith [scale1_pos (k + 1), hzbnd.2]
  · push Not at hall
    let P : ℕ → Prop := fun j => c j ≠ wingVal j (ω j)
    have hex : ∃ j, P j := by obtain ⟨j, _, hj⟩ := hall; exact ⟨j, hj⟩
    set m := Nat.find hex
    have hm_ne : c m ≠ wingVal m (ω m) := Nat.find_spec hex
    have hm_le : m ≤ k := by
      obtain ⟨j, hjk, hj⟩ := hall
      exact (Nat.find_min' hex hj).trans hjk
    have hm_prev : ∀ j < m, c j = wingVal j (ω j) := fun j hj => by
      by_contra h
      exact Nat.find_min hex hj h
    set xm_prev := ∑ j ∈ Finset.range m, (wingVal j (ω j) : ℝ) * scale1 (j + 1)
    set xm := ∑ j ∈ Finset.range (m + 1), (wingVal j (ω j) : ℝ) * scale1 (j + 1)
    have hxm_eq : xm = xm_prev + (wingVal m (ω m) : ℝ) * scale1 (m + 1) :=
      Finset.sum_range_succ _ m
    have hc_m_mem : c m ∈ blockSums len1 blockInt1 m := by simpa using hc m
    rcases wingVal_sep m (ω m) hc_m_mem hm_ne with hlo | hhi
    · have hz_tail : z - (xm_prev + (c m : ℝ) * scale1 (m + 1)) ∈
          blockTailSet len1 blockInt1 scale1 (m + 1) := by
        refine ⟨fun j => c (m + 1 + j), fun j => by simpa [add_assoc] using hc (m + 1 + j), ?_⟩
        have h1 := (hasSum_nat_add_iff' (f := fun j => (c j : ℝ) * scale1 (0 + j + 1)) (m + 1)).mpr hcs
        have hpref : ∑ j ∈ Finset.range (m + 1), (c j : ℝ) * scale1 (0 + j + 1) =
            xm_prev + (c m : ℝ) * scale1 (m + 1) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            simp [hm_prev j (Finset.mem_range.mp hj)]
          · simp
        rw [hpref] at h1
        have hfun : (fun n => (c (n + (m + 1)) : ℝ) * scale1 (0 + (n + (m + 1)) + 1)) =
            fun j => (c (m + 1 + j) : ℝ) * scale1 (m + 1 + j + 1) := by
          funext j
          have hcomm : j + (m + 1) = m + 1 + j := add_comm j (m + 1)
          rw [hcomm, zero_add]
        rwa [hfun] at h1
      have hzbnd := blockTailSet_bounds (fun j => (scale1_pos j).le) scale1_tendsto_zero scale1_tele hz_tail
      have hlo_r : (c m : ℝ) + 2 ≤ (wingVal m (ω m) : ℝ) := by exact_mod_cast hlo
      have hxm_le_xk : xm ≤ xk := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (scale1_pos _).le)
      have hs1 := scale1_pos (m + 1)
      have hsk1 := scale1_pos (k + 1)
      dsimp [z] at hzbnd
      nlinarith [hxm_eq, hlo_r, hxm_le_xk, hzbnd.2]
    · have hz_ge : xm_prev + (c m : ℝ) * scale1 (m + 1) ≤ z := by
        have h1 := sum_le_hasSum (Finset.range (m + 1))
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (scale1_pos _).le) hcs
        have hpref : ∑ j ∈ Finset.range (m + 1), (c j : ℝ) * scale1 (0 + j + 1) =
            xm_prev + (c m : ℝ) * scale1 (m + 1) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            simp [hm_prev j (Finset.mem_range.mp hj)]
          · simp
        rwa [hpref] at h1
      have hhi_r : (wingVal m (ω m) : ℝ) + 2 ≤ (c m : ℝ) := by exact_mod_cast hhi
      have hdiff_le : xk - xm ≤ (3 / 2 : ℝ) * scale1 (m + 1) - (3 / 2 : ℝ) * scale1 (k + 1) := by
        have hsum_diff : xk - xm = ∑ j ∈ Finset.Ico (m + 1) (k + 1),
            (wingVal j (ω j) : ℝ) * scale1 (j + 1) := by
          have := Finset.sum_range_add_sum_Ico (fun j => (wingVal j (ω j) : ℝ) * scale1 (j + 1))
            (by omega : m + 1 ≤ k + 1)
          linarith
        rw [hsum_diff]
        have htele_sum : ∑ j ∈ Finset.Ico (m + 1) (k + 1),
            ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1) =
            (3 / 2 : ℝ) * scale1 (m + 1) - (3 / 2 : ℝ) * scale1 (k + 1) := by
          have h1 : ∀ N, ∑ j ∈ Finset.range N,
              ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1) =
              (3 / 2 : ℝ) * scale1 0 - (3 / 2 : ℝ) * scale1 N := by
            intro N
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, ih, scale1_tele N]; ring
          have h2 := Finset.sum_range_add_sum_Ico
            (fun j => ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1))
            (by omega : m + 1 ≤ k + 1)
          rw [h1 (m + 1), h1 (k + 1)] at h2
          linarith
        rw [← htele_sum]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast blockSums_le_total (wingVal_mem_blockSums1 j (ω j)))
          (scale1_pos _).le
      have hsk_le : scale1 (k + 1) ≤ scale1 (m + 1) := by
        have hanti : Antitone scale1 := antitone_nat_of_succ_le fun j => by
          linarith [scale1_step_twelve j, scale1_pos j]
        exact hanti (by omega)
      have hs1 := scale1_pos (m + 1)
      have hsk1 := scale1_pos (k + 1)
      dsimp [z] at hz_ge
      nlinarith [hxm_eq, hhi_r, hdiff_le, hsk_le]

/-- Level-`K` finite code type `∏_{j < K} Fin (2^(j+1))` for the Moran Cantor set. -/
private abbrev MoranCode (K : ℕ) : Type := ∀ j : Fin K, Fin (2 ^ (j.1 + 1))

/-- Left endpoint of a level-`K` Moran cylinder. -/
private noncomputable def xCode (K : ℕ) (d : MoranCode K) : ℝ :=
  ∑ j : Fin K, (wingVal j.1 (d j) : ℝ) * scale1 (j.1 + 1)

private lemma xCode_mem_moranSet (K : ℕ) (d : MoranCode K) : xCode K d ∈ moranSet := by
  let ω : ∀ k : ℕ, Fin (2 ^ (k + 1)) := fun k =>
    if h : k < K then d ⟨k, h⟩ else ⟨0, by positivity⟩
  refine ⟨ω, ?_⟩
  have hzero : ∀ k ∉ Finset.range K, (wingVal k (ω k) : ℝ) * scale1 (k + 1) = 0 := by
    intro k hk
    have hnot : ¬ k < K := by simpa [Finset.mem_range] using hk
    simp [ω, hnot, wingVal]
  have hfin : HasSum (fun k => (wingVal k (ω k) : ℝ) * scale1 (k + 1))
      (∑ k ∈ Finset.range K, (wingVal k (ω k) : ℝ) * scale1 (k + 1)) :=
    hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hzero
  have hsum_eq : ∑ k ∈ Finset.range K, (wingVal k (ω k) : ℝ) * scale1 (k + 1) = xCode K d := by
    dsimp [xCode]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ω, j.2]
  rwa [hsum_eq] at hfin

/-- Prefix restriction of a level-`K` code to level `k ≤ K`. -/
private def restrictCode {k K : ℕ} (hk : k ≤ K) (d : MoranCode K) : MoranCode k :=
  fun j => d ⟨j.1, by omega⟩

private lemma xCode_mem_prefix_cylinder {k K : ℕ} (hk : k ≤ K) (d : MoranCode K) :
    xCode K d ∈ Icc (xCode k (restrictCode hk d))
      (xCode k (restrictCode hk d) + (3 / 2 : ℝ) * scale1 k) := by
  have hsplit : xCode K d - xCode k (restrictCode hk d) =
      ∑ j ∈ Finset.Ico k K, (if h : j < K then (wingVal j (d ⟨j, h⟩) : ℝ) * scale1 (j + 1) else 0) := by
    have h1 : xCode K d = ∑ j ∈ Finset.range K,
        (if h : j < K then (wingVal j (d ⟨j, h⟩) : ℝ) * scale1 (j + 1) else 0) := by
      dsimp [xCode]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    have h2 : xCode k (restrictCode hk d) = ∑ j ∈ Finset.range k,
        (if h : j < K then (wingVal j (d ⟨j, h⟩) : ℝ) * scale1 (j + 1) else 0) := by
      dsimp [xCode, restrictCode]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by
        have hlt : j.1 < K := by omega
        simp [hlt]
    rw [h1, h2]
    have := Finset.sum_range_add_sum_Ico
      (fun j => if h : j < K then (wingVal j (d ⟨j, h⟩) : ℝ) * scale1 (j + 1) else 0) hk
    linarith
  constructor
  · have hnn : 0 ≤ xCode K d - xCode k (restrictCode hk d) := by
      rw [hsplit]
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (scale1_pos _).le
      · exact le_rfl
    linarith
  · have hle : xCode K d - xCode k (restrictCode hk d) ≤ (3 / 2 : ℝ) * scale1 k := by
      rw [hsplit]
      have htele_sum : ∑ j ∈ Finset.Ico k K,
          ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1) =
          (3 / 2 : ℝ) * scale1 k - (3 / 2 : ℝ) * scale1 K := by
        have h1 : ∀ N, ∑ j ∈ Finset.range N,
            ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1) =
            (3 / 2 : ℝ) * scale1 0 - (3 / 2 : ℝ) * scale1 N := by
          intro N
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih, scale1_tele N]; ring
        have h2 := Finset.sum_range_add_sum_Ico
          (fun j => ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1)) hk
        rw [h1 k, h1 K] at h2
        linarith
      have hbound : ∑ j ∈ Finset.Ico k K,
          (if h : j < K then (wingVal j (d ⟨j, h⟩) : ℝ) * scale1 (j + 1) else 0) ≤
          ∑ j ∈ Finset.Ico k K,
          ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with hlt
        · exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast blockSums_le_total (wingVal_mem_blockSums1 j (d ⟨j, hlt⟩)))
            (scale1_pos _).le
        · exact mul_nonneg (Nat.cast_nonneg _) (scale1_pos _).le
      linarith [hbound, htele_sum, scale1_pos K]
    linarith

/-- Separation of distinct level-`k` Moran cylinders by at least `(1/2) * scale1 k`. -/
private lemma xCode_cylinder_sep (k : ℕ) {d₁ d₂ : MoranCode k} (hne : d₁ ≠ d₂) :
    xCode k d₁ + (3 / 2 : ℝ) * scale1 k + (1 / 2 : ℝ) * scale1 k ≤ xCode k d₂ ∨
    xCode k d₂ + (3 / 2 : ℝ) * scale1 k + (1 / 2 : ℝ) * scale1 k ≤ xCode k d₁ := by
  have hex : ∃ j : ℕ, ∃ h : j < k, d₁ ⟨j, h⟩ ≠ d₂ ⟨j, h⟩ := by
    by_contra h
    push Not at h
    exact hne (funext fun j => h j.1 j.2)
  set m := Nat.find hex
  obtain ⟨hm_lt, hm_ne⟩ := Nat.find_spec hex
  have hm_prev : ∀ j : ℕ, ∀ h : j < m, d₁ ⟨j, by omega⟩ = d₂ ⟨j, by omega⟩ := fun j hj => by
    by_contra h
    exact Nat.find_min hex hj ⟨by omega, h⟩
  have hbound_tail : ∀ d : MoranCode k,
      xCode k d - xCode (m + 1) (restrictCode (by omega) d) ≤
        (3 / 2 : ℝ) * scale1 (m + 1) - (3 / 2 : ℝ) * scale1 k := by
    intro d
    have hsplit : xCode k d - xCode (m + 1) (restrictCode (by omega) d) =
        ∑ j ∈ Finset.Ico (m + 1) k,
          (if h : j < k then (wingVal j (d ⟨j, h⟩) : ℝ) * scale1 (j + 1) else 0) := by
      have h1 : xCode k d = ∑ j ∈ Finset.range k,
          (if h : j < k then (wingVal j (d ⟨j, h⟩) : ℝ) * scale1 (j + 1) else 0) := by
        dsimp [xCode]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => by simp [j.2]
      have h2 : xCode (m + 1) (restrictCode (by omega) d) = ∑ j ∈ Finset.range (m + 1),
          (if h : j < k then (wingVal j (d ⟨j, h⟩) : ℝ) * scale1 (j + 1) else 0) := by
        dsimp [xCode, restrictCode]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => by
          have hlt : j.1 < k := by omega
          simp [hlt]
      rw [h1, h2]
      have := Finset.sum_range_add_sum_Ico
        (fun j => if h : j < k then (wingVal j (d ⟨j, h⟩) : ℝ) * scale1 (j + 1) else 0)
        (by omega : m + 1 ≤ k)
      linarith
    rw [hsplit]
    have htele_sum : ∑ j ∈ Finset.Ico (m + 1) k,
        ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1) =
        (3 / 2 : ℝ) * scale1 (m + 1) - (3 / 2 : ℝ) * scale1 k := by
      have h1 : ∀ N, ∑ j ∈ Finset.range N,
          ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1) =
          (3 / 2 : ℝ) * scale1 0 - (3 / 2 : ℝ) * scale1 N := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih, scale1_tele N]; ring
      have h2 := Finset.sum_range_add_sum_Ico
        (fun j => ((∑ i : Fin (len1 j), blockInt1 j i : ℕ) : ℝ) * scale1 (j + 1))
        (by omega : m + 1 ≤ k)
      rw [h1 (m + 1), h1 k] at h2
      linarith
    rw [← htele_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hlt
    · exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast blockSums_le_total (wingVal_mem_blockSums1 j (d ⟨j, hlt⟩)))
        (scale1_pos _).le
    · exact mul_nonneg (Nat.cast_nonneg _) (scale1_pos _).le
  have hge_prefix : ∀ d : MoranCode k, xCode (m + 1) (restrictCode (by omega) d) ≤ xCode k d :=
    fun d => (xCode_mem_prefix_cylinder (by omega) d).1
  have hpref_diff : xCode (m + 1) (restrictCode (by omega) d₂) -
      xCode (m + 1) (restrictCode (by omega) d₁) =
      ((wingVal m (d₂ ⟨m, hm_lt⟩) : ℝ) - (wingVal m (d₁ ⟨m, hm_lt⟩) : ℝ)) * scale1 (m + 1) := by
    have hstep : ∀ d : MoranCode k, xCode (m + 1) (restrictCode (by omega) d) =
        xCode m (restrictCode (by omega) d) + (wingVal m (d ⟨m, hm_lt⟩) : ℝ) * scale1 (m + 1) := by
      intro d
      dsimp [xCode, restrictCode]
      rw [Fin.sum_univ_castSucc]
      rfl
    have heq_m : xCode m (restrictCode (by omega) d₁) = xCode m (restrictCode (by omega) d₂) := by
      dsimp [xCode, restrictCode]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hm_prev j.1 j.2]
    rw [hstep d₂, hstep d₁, heq_m]
    ring
  have hval_ne : wingVal m (d₂ ⟨m, hm_lt⟩) ≠ wingVal m (d₁ ⟨m, hm_lt⟩) :=
    fun h => hm_ne (wingVal_injective m h).symm
  have hsk_le : scale1 k ≤ scale1 (m + 1) := by
    have hanti : Antitone scale1 := antitone_nat_of_succ_le fun j => by
      linarith [scale1_step_twelve j, scale1_pos j]
    exact hanti (by omega)
  have hsm := scale1_pos (m + 1)
  have hsk := scale1_pos k
  rcases wingVal_sep m (d₁ ⟨m, hm_lt⟩) (wingVal_mem_blockSums1 m (d₂ ⟨m, hm_lt⟩)) hval_ne with
    hlo | hhi
  · right
    have hlo_r : (wingVal m (d₂ ⟨m, hm_lt⟩) : ℝ) + 2 ≤ (wingVal m (d₁ ⟨m, hm_lt⟩) : ℝ) := by
      exact_mod_cast hlo
    nlinarith [hbound_tail d₂, hge_prefix d₁, hpref_diff, hsk_le]
  · left
    have hhi_r : (wingVal m (d₁ ⟨m, hm_lt⟩) : ℝ) + 2 ≤ (wingVal m (d₂ ⟨m, hm_lt⟩) : ℝ) := by
      exact_mod_cast hhi
    nlinarith [hbound_tail d₁, hge_prefix d₂, hpref_diff, hsk_le]

private lemma card_moranCode (K : ℕ) : Fintype.card (MoranCode K) = 2 ^ (K * (K + 1) / 2) := by
  induction K with
  | zero => simp [MoranCode]
  | succ K ih =>
    have heq : Fintype.card (MoranCode (K + 1)) =
        Fintype.card (MoranCode K) * 2 ^ (K + 1) := by
      simp only [MoranCode, Fintype.card_pi, Fintype.card_fin]
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [heq, ih, ← pow_add, tri_succ K]

/-- Counting lemma for prefix restriction of Moran codes. -/
private lemma card_filter_restrictCode {k K : ℕ} (hk : k ≤ K) (S : Finset (MoranCode k)) :
    ((Finset.univ.filter (fun d : MoranCode K => restrictCode hk d ∈ S)).card : ℝ) /
      (Fintype.card (MoranCode K) : ℝ) =
    (S.card : ℝ) / (Fintype.card (MoranCode k) : ℝ) := by
  let Tail := ∀ j : Fin (K - k), Fin (2 ^ (k + j.1 + 1))
  let toFun : MoranCode K → MoranCode k × Tail := fun d =>
    (restrictCode hk d, fun j => d ⟨k + j.1, by omega⟩)
  let invFun : MoranCode k × Tail → MoranCode K := fun p j =>
    if h : j.1 < k then p.1 ⟨j.1, h⟩
    else
      have hEq : k + (j.1 - k) + 1 = j.1 + 1 := by omega
      ⟨(p.2 ⟨j.1 - k, by omega⟩).1, by rw [← hEq]; exact (p.2 ⟨j.1 - k, by omega⟩).2⟩
  let e : MoranCode K ≃ MoranCode k × Tail :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun d => by
        funext j
        dsimp [toFun, invFun]
        by_cases h : j.1 < k
        · simp [restrictCode, h]
        · simp only [h, ↓reduceDIte]
          apply Fin.ext
          dsimp only
          have hval : ∀ {a b : Fin K}, a = b → (d a).1 = (d b).1 := by
            rintro a _ rfl; rfl
          exact hval (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · dsimp [toFun, invFun, restrictCode]
          simp [j.2]
        · dsimp [toFun, invFun]
          have hnot : ¬ (k + j.1 < k) := by omega
          simp only [hnot, ↓reduceDIte]
          apply Fin.ext
          dsimp only
          have hval : ∀ {x y : Fin (K - k)}, x = y → (b x).1 = (b y).1 := by
            rintro x _ rfl; rfl
          exact hval (Fin.ext (by dsimp only; omega)) }
  have hcard_K : Fintype.card (MoranCode K) = Fintype.card (MoranCode k) * Fintype.card Tail := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcard_filt : (Finset.univ.filter (fun d : MoranCode K => restrictCode hk d ∈ S)).card =
      S.card * Fintype.card Tail := by
    have hbij : (Finset.univ.filter (fun d : MoranCode K => restrictCode hk d ∈ S)).card =
        (S ×ˢ (Finset.univ : Finset Tail)).card := by
      refine Finset.card_bij (fun d _ => e d) ?_ ?_ ?_
      · intro d hd
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hd).2, Finset.mem_univ _⟩
      · intro d₁ _ d₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        have hp1 : p.1 ∈ S := (Finset.mem_product.mp hp).1
        have hEq : restrictCode hk (e.symm p) = p.1 := by
          have := e.apply_symm_apply p
          exact congrArg Prod.fst this
        rwa [hEq]
    rw [hbij, Finset.card_product, Finset.card_univ]
  have htail_pos : (0 : ℝ) < (Fintype.card Tail : ℝ) := by
    refine Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun j => ⟨0, by positivity⟩⟩)
  rw [hcard_filt, hcard_K]
  push_cast
  field_simp [htail_pos.ne']

/-- Separated-intervals counting bound: if `m ≥ 2` intervals `[f i, f i + R]` separated by `δ`
each intersect a bounded set `V`, then `(m - 1) * (R + δ) - R ≤ diam V`. -/
private lemma separated_Icc_diam_bound {ι : Type*} [DecidableEq ι] {F : Finset ι}
    {f : ι → ℝ} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {V : Set ℝ} (hV_bdd : Bornology.IsBounded V)
    (hinter : ∀ i ∈ F, ∃ y ∈ V, y ∈ Icc (f i) (f i + R))
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → f i + R + δ ≤ f j ∨ f j + R + δ ≤ f i)
    (hcard : 2 ≤ F.card) :
    ((F.card : ℝ) - 1) * (R + δ) - R ≤ Metric.diam V := by
  have hinj : Set.InjOn f F := by
    intro i hi j hj hEq
    by_contra hne
    rcases hsep i hi j hj hne with h | h <;> linarith
  set img := F.image f
  have himg_card : img.card = F.card := Finset.card_image_of_injOn hinj
  set L := img.sort (· ≤ ·)
  have hL_len : L.length = F.card := by rw [Finset.length_sort, himg_card]
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort img (· ≤ ·)
  have hL_nodup : L.Nodup := img.sort_nodup (· ≤ ·)
  have hL_mem : ∀ p (hp : p < L.length), L[p] ∈ img := fun p hp =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hp)
  have hL_step : ∀ p (hp : p + 1 < L.length), L[p] + (R + δ) ≤ L[p + 1] := by
    intro p hp
    have hlt_p : p < L.length := by omega
    obtain ⟨i, hiF, hi⟩ := Finset.mem_image.mp (hL_mem p hlt_p)
    obtain ⟨j, hjF, hj⟩ := Finset.mem_image.mp (hL_mem (p + 1) hp)
    have hle : L[p] ≤ L[p + 1] := List.pairwise_iff_getElem.mp hL_sorted p (p + 1) hlt_p hp (by omega)
    have hne : L[p] ≠ L[p + 1] := fun hEq => by
      have hfin : (⟨p, hlt_p⟩ : Fin L.length) = ⟨p + 1, hp⟩ :=
        List.nodup_iff_injective_getElem.mp hL_nodup hEq
      simp at hfin
    have hij : i ≠ j := fun h => hne (by rw [← hi, ← hj, h])
    rcases hsep i hiF j hjF hij with h | h
    · linarith
    · linarith
  have hL_ind : ∀ p (hp : p < L.length), L[0]'(by omega) + (p : ℝ) * (R + δ) ≤ L[p] := by
    intro p
    induction p with
    | zero => intro _; simp
    | succ p ih =>
      intro hp
      have h1 := ih (by omega)
      have h2 := hL_step p hp
      push_cast
      linarith
  have hlast_lt : F.card - 1 < L.length := by omega
  have hspan := hL_ind (F.card - 1) hlast_lt
  obtain ⟨i₀, hi₀F, hi₀⟩ := Finset.mem_image.mp (hL_mem 0 (by omega))
  obtain ⟨i₁, hi₁F, hi₁⟩ := Finset.mem_image.mp (hL_mem (F.card - 1) hlast_lt)
  obtain ⟨y₀, hy₀V, hy₀I⟩ := hinter i₀ hi₀F
  obtain ⟨y₁, hy₁V, hy₁I⟩ := hinter i₁ hi₁F
  have hdist : y₁ - y₀ ≤ Metric.diam V := by
    have h1 := Metric.dist_le_diam_of_mem hV_bdd hy₁V hy₀V
    rw [Real.dist_eq] at h1
    exact (le_abs_self _).trans h1
  have hcast : ((F.card - 1 : ℕ) : ℝ) = (F.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ F.card), Nat.cast_one]
  rw [hcast, ← hi₀, ← hi₁] at hspan
  linarith [hy₀I.2, hy₁I.1, hdist, hspan]

open Classical in
/-- Discrete Frostman bound on `MoranCode K` uniform in `K`. -/
private lemma discrete_frostman_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (V : Set ℝ), V.Nonempty → Bornology.IsBounded V →
      (3 / 2 : ℝ) * scale1 K ≤ Metric.diam V → Metric.diam V < 3 / 2 →
      ((Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V)).card : ℝ) /
        (Fintype.card (MoranCode K) : ℝ) ≤ C * (Metric.diam V) ^ t := by
  let f : ℕ → ℝ := fun k =>
    2 * (19 / 3 : ℝ) ^ ((k : ℝ) * t) * (2 : ℝ) ^ (-((1 - t) * ((k * (k - 1) / 2 : ℕ) : ℝ)))
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    have hlog_pos : 0 < (1 - t) * Real.log 2 := mul_pos (by linarith) (Real.log_pos (by norm_num))
    obtain ⟨K0, hK0⟩ := exists_nat_gt (2 * (t * Real.log (19 / 3) + 1) / ((1 - t) * Real.log 2) + 2)
    set q : ℝ := (19 / 3 : ℝ) ^ t * (2 : ℝ) ^ (-((1 - t) * ((K0 : ℝ) - 1) / 2))
    have hq_pos : 0 < q := by positivity
    have hq_lt_one : q < 1 := by
      have hlog_q : Real.log q < 0 := by
        dsimp [q]
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
        have h1 : 2 * (t * Real.log (19 / 3) + 1) / ((1 - t) * Real.log 2) < (K0 : ℝ) - 1 := by linarith
        have h2 : 2 * (t * Real.log (19 / 3) + 1) < ((K0 : ℝ) - 1) * ((1 - t) * Real.log 2) :=
          (div_lt_iff₀ hlog_pos).mp h1
        linarith
      simpa using (Real.log_lt_iff_lt_exp hq_pos).mp hlog_q
    refine squeeze_zero' (Eventually.of_forall fun k => by dsimp [f]; positivity) ?_
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one).const_mul 2)
    filter_upwards [eventually_ge_atTop (max K0 1)] with k hk
    have hkK0 : K0 ≤ k := (le_max_left _ _).trans hk
    have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
    dsimp [f]
    have hexp_ge : (k : ℝ) * ((K0 : ℝ) - 1) / 2 ≤ ((k * (k - 1) / 2 : ℕ) : ℝ) := by
      have hev : 2 ∣ k * (k - 1) := by
        have h1 : k = (k - 1) + 1 := by omega
        rw [h1, mul_comm]
        exact (Nat.even_mul_succ_self (k - 1)).two_dvd
      have hdiv : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hev
      have hreal : 2 * ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        have h1 : ((2 * (k * (k - 1) / 2) : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by rw [hdiv]
        push_cast [Nat.cast_sub hk1] at h1
        exact h1
      have hK0_le : (K0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK0
      nlinarith
    have hpow2 : (2 : ℝ) ^ (-((1 - t) * ((k * (k - 1) / 2 : ℕ) : ℝ))) ≤
        (2 : ℝ) ^ (-((1 - t) * ((K0 : ℝ) - 1) / 2) * (k : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1t : 0 ≤ 1 - t := by linarith
      nlinarith
    have hq_pow : (19 / 3 : ℝ) ^ ((k : ℝ) * t) *
        (2 : ℝ) ^ (-((1 - t) * ((K0 : ℝ) - 1) / 2) * (k : ℝ)) = q ^ k := by
      dsimp [q]
      rw [← Real.rpow_natCast, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      congr 1
      rw [mul_comm t (k : ℝ)]
    calc 2 * (19 / 3 : ℝ) ^ ((k : ℝ) * t) * (2 : ℝ) ^ (-((1 - t) * ((k * (k - 1) / 2 : ℕ) : ℝ)))
        ≤ 2 * (19 / 3 : ℝ) ^ ((k : ℝ) * t) *
          (2 : ℝ) ^ (-((1 - t) * ((K0 : ℝ) - 1) / 2) * (k : ℝ)) := by gcongr
      _ = 2 * ((19 / 3 : ℝ) ^ ((k : ℝ) * t) *
          (2 : ℝ) ^ (-((1 - t) * ((K0 : ℝ) - 1) / 2) * (k : ℝ))) := by ring
      _ = 2 * q ^ k := by rw [hq_pow]
  have hf_bdd : BddAbove (range f) := hf_tend.bddAbove_range
  obtain ⟨C₀, hC₀⟩ := hf_bdd
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun K V _hV_ne hV_bdd hr_ge hr_lt => ?_⟩
  set r := Metric.diam V
  have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos (by norm_num) (scale1_pos K)) hr_ge
  have hex_k : ∃ j : ℕ, (3 / 2 : ℝ) * scale1 j ≤ r := ⟨K, hr_ge⟩
  set k := Nat.find hex_k
  have hk_le_r : (3 / 2 : ℝ) * scale1 k ≤ r := Nat.find_spec hex_k
  have hk_le_K : k ≤ K := Nat.find_min' hex_k hr_ge
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, scale1] at hk_le_r
    linarith
  have hk_prev : r < (3 / 2 : ℝ) * scale1 (k - 1) := by
    by_contra hle
    push Not at hle
    exact Nat.find_min hex_k (by omega : k - 1 < k) hle
  set μ := ((Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V)).card : ℝ) /
    (Fintype.card (MoranCode K) : ℝ)
  have hμ_nonneg : 0 ≤ μ := by positivity
  have hbound1 : μ ≤ 2 / (Fintype.card (MoranCode (k - 1)) : ℝ) := by
    set S₁ := Finset.univ.filter (fun d' : MoranCode (k - 1) =>
      ∃ y ∈ V, y ∈ Icc (xCode (k - 1) d') (xCode (k - 1) d' + (3 / 2 : ℝ) * scale1 (k - 1)))
    have hsub1 : Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V) ⊆
        Finset.univ.filter (fun d : MoranCode K => restrictCode (by omega : k - 1 ≤ K) d ∈ S₁) := by
      intro d hd
      have hdV : xCode K d ∈ V := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ⟨xCode K d, hdV, xCode_mem_prefix_cylinder (by omega) d⟩
    have hμ_le_S₁ : μ ≤ (S₁.card : ℝ) / (Fintype.card (MoranCode (k - 1)) : ℝ) := by
      rw [← card_filter_restrictCode (by omega : k - 1 ≤ K) S₁]
      dsimp only [μ]
      gcongr
    have hS₁_card : S₁.card ≤ 2 := by
      by_contra hge
      push Not at hge
      have hdiam := separated_Icc_diam_bound (F := S₁) (R := (3 / 2 : ℝ) * scale1 (k - 1))
        (δ := (1 / 2 : ℝ) * scale1 (k - 1))
        (by linarith [scale1_pos (k - 1)]) (by linarith [scale1_pos (k - 1)]) hV_bdd
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i _ j _ hij => xCode_cylinder_sep (k - 1) hij) (by omega)
      have h3 : (3 : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hge
      have hs := scale1_pos (k - 1)
      nlinarith [hdiam, hk_prev]
    refine hμ_le_S₁.trans ?_
    gcongr
    exact_mod_cast hS₁_card
  have hbound2 : μ ≤ (2 * r / scale1 k) / (Fintype.card (MoranCode k) : ℝ) := by
    set S₂ := Finset.univ.filter (fun d' : MoranCode k =>
      ∃ y ∈ V, y ∈ Icc (xCode k d') (xCode k d' + (3 / 2 : ℝ) * scale1 k))
    have hsub2 : Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V) ⊆
        Finset.univ.filter (fun d : MoranCode K => restrictCode hk_le_K d ∈ S₂) := by
      intro d hd
      have hdV : xCode K d ∈ V := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ⟨xCode K d, hdV, xCode_mem_prefix_cylinder hk_le_K d⟩
    have hμ_le_S₂ : μ ≤ (S₂.card : ℝ) / (Fintype.card (MoranCode k) : ℝ) := by
      rw [← card_filter_restrictCode hk_le_K S₂]
      dsimp only [μ]
      gcongr
    have hS₂_card : (S₂.card : ℝ) ≤ 2 * r / scale1 k := by
      have hsk := scale1_pos k
      by_cases h2 : 2 ≤ S₂.card
      · have hdiam := separated_Icc_diam_bound (F := S₂) (R := (3 / 2 : ℝ) * scale1 k)
          (δ := (1 / 2 : ℝ) * scale1 k)
          (by linarith) (by linarith) hV_bdd
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun i _ j _ hij => xCode_cylinder_sep k hij) h2
        rw [le_div_iff₀ hsk]
        nlinarith [hdiam, hk_le_r]
      · have hle1 : (S₂.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : S₂.card ≤ 1)
        rw [le_div_iff₀ hsk]
        nlinarith [hle1, hsk, hk_le_r]
    refine hμ_le_S₂.trans ?_
    gcongr
  have hN_prev : (Fintype.card (MoranCode (k - 1)) : ℝ) = (2 : ℝ) ^ (k * (k - 1) / 2) := by
    rw [card_moranCode (k - 1), show k - 1 + 1 = k by omega, mul_comm (k - 1) k]
    norm_cast
  have hN_k : (Fintype.card (MoranCode k) : ℝ) = (2 : ℝ) ^ (k * (k + 1) / 2) := by
    rw [card_moranCode k]
    norm_cast
  have hN_rel : (Fintype.card (MoranCode k) : ℝ) =
      (Fintype.card (MoranCode (k - 1)) : ℝ) * (2 : ℝ) ^ k := by
    rw [hN_k, hN_prev, ← pow_add]
    congr 1
    have h1 : k = (k - 1) + 1 := by omega
    have htri := tri_succ (k - 1)
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega, mul_comm (k - 1) k] at htri
    exact htri.symm
  have hprod_bound : (3 / 19 : ℝ) ^ k / (Fintype.card (MoranCode (k - 1)) : ℝ) ≤
      scale1 k * (2 : ℝ) ^ k := by
    have hlb := scale1_lower_bound k
    rw [← hN_k] at hlb
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hNpos : (0 : ℝ) < (Fintype.card (MoranCode (k - 1)) : ℝ) := by
      rw [hN_prev]; positivity
    have h1 := mul_le_mul_of_nonneg_right hlb h2pos.le
    rw [hN_rel] at h1
    have hEq : (3 / 19 : ℝ) ^ k / ((Fintype.card (MoranCode (k - 1)) : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ k =
        (3 / 19 : ℝ) ^ k / (Fintype.card (MoranCode (k - 1)) : ℝ) := by
      field_simp [h2pos.ne', hNpos.ne']
    rwa [hEq] at h1
  have hinv_s : (scale1 k * (2 : ℝ) ^ k)⁻¹ ≤
      (19 / 3 : ℝ) ^ k * (Fintype.card (MoranCode (k - 1)) : ℝ) := by
    have hNpos : (0 : ℝ) < (Fintype.card (MoranCode (k - 1)) : ℝ) := by
      rw [hN_prev]; positivity
    have hpos1 : 0 < (3 / 19 : ℝ) ^ k / (Fintype.card (MoranCode (k - 1)) : ℝ) := by positivity
    have h1 := inv_anti₀ hpos1 hprod_bound
    have hEq : ((3 / 19 : ℝ) ^ k / (Fintype.card (MoranCode (k - 1)) : ℝ))⁻¹ =
        (19 / 3 : ℝ) ^ k * (Fintype.card (MoranCode (k - 1)) : ℝ) := by
      rw [inv_div, div_eq_mul_inv, ← inv_pow]
      norm_num
      ring
    rwa [hEq] at h1
  have hcomb : μ ≤ f k * r ^ t := by
    by_cases hμ0 : μ = 0
    · rw [hμ0]; dsimp [f]; positivity
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ0)
    have hsplit : μ = μ ^ (1 - t) * μ ^ t := by
      rw [← Real.rpow_add hμ_pos, sub_add_cancel, Real.rpow_one]
    have hNpos : (0 : ℝ) < (Fintype.card (MoranCode (k - 1)) : ℝ) := by
      rw [hN_prev]; positivity
    have h1 : μ ^ (1 - t) ≤ (2 / (Fintype.card (MoranCode (k - 1)) : ℝ)) ^ (1 - t) :=
      Real.rpow_le_rpow hμ_nonneg hbound1 (by linarith)
    have h2 : μ ^ t ≤ ((2 * r / scale1 k) / (Fintype.card (MoranCode k) : ℝ)) ^ t :=
      Real.rpow_le_rpow hμ_nonneg hbound2 ht0.le
    have h3 : (2 * r / scale1 k) / (Fintype.card (MoranCode k) : ℝ) =
        2 * r / (Fintype.card (MoranCode (k - 1)) : ℝ) * (scale1 k * (2 : ℝ) ^ k)⁻¹ := by
      rw [hN_rel]
      have hs := (scale1_pos k).ne'
      have h2ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      field_simp [hs, h2ne, hNpos.ne']
    have h4 : (2 * r / scale1 k) / (Fintype.card (MoranCode k) : ℝ) ≤
        2 * r * (19 / 3 : ℝ) ^ k := by
      rw [h3]
      calc 2 * r / (Fintype.card (MoranCode (k - 1)) : ℝ) * (scale1 k * (2 : ℝ) ^ k)⁻¹
          ≤ 2 * r / (Fintype.card (MoranCode (k - 1)) : ℝ) *
            ((19 / 3 : ℝ) ^ k * (Fintype.card (MoranCode (k - 1)) : ℝ)) := by
              gcongr
        _ = 2 * r * (19 / 3 : ℝ) ^ k := by field_simp [hNpos.ne']
    have h5 : μ ^ t ≤ (2 * r * (19 / 3 : ℝ) ^ k) ^ t :=
      h2.trans (Real.rpow_le_rpow
        (div_nonneg (div_nonneg (by positivity) (scale1_pos k).le) (Nat.cast_nonneg _)) h4 ht0.le)
    calc μ = μ ^ (1 - t) * μ ^ t := hsplit
      _ ≤ (2 / (Fintype.card (MoranCode (k - 1)) : ℝ)) ^ (1 - t) *
          (2 * r * (19 / 3 : ℝ) ^ k) ^ t :=
          mul_le_mul h1 h5 (Real.rpow_nonneg hμ_nonneg _) (Real.rpow_nonneg (by positivity) _)
      _ = (2 : ℝ) ^ (1 - t) * (Fintype.card (MoranCode (k - 1)) : ℝ) ^ (-(1 - t)) *
          ((2 : ℝ) ^ t * r ^ t * ((19 / 3 : ℝ) ^ k) ^ t) := by
          rw [Real.div_rpow (by norm_num) hNpos.le, div_eq_mul_inv,
            ← Real.rpow_neg hNpos.le,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) hr_pos.le]
      _ = 2 * (19 / 3 : ℝ) ^ ((k : ℝ) * t) *
          (2 : ℝ) ^ (-((1 - t) * ((k * (k - 1) / 2 : ℕ) : ℝ))) * r ^ t := by
          have h2split : (2 : ℝ) ^ (1 - t) * (2 : ℝ) ^ t = 2 := by
            rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
          have h19 : ((19 / 3 : ℝ) ^ k) ^ t = (19 / 3 : ℝ) ^ ((k : ℝ) * t) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have hN2 : (Fintype.card (MoranCode (k - 1)) : ℝ) ^ (-(1 - t)) =
              (2 : ℝ) ^ (-((1 - t) * ((k * (k - 1) / 2 : ℕ) : ℝ))) := by
            rw [hN_prev, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [h19, hN2]
          linear_combination ((19 / 3 : ℝ) ^ ((k : ℝ) * t) *
            (2 : ℝ) ^ (-((1 - t) * ((k * (k - 1) / 2 : ℕ) : ℝ))) * r ^ t) * h2split
      _ = f k * r ^ t := rfl
  have hfk_le : f k ≤ max C₀ 1 := (hC₀ ⟨k, rfl⟩).trans (le_max_left _ _)
  exact hcomb.trans (mul_le_mul_of_nonneg_right hfk_le (by positivity))

open Classical in
/-- Mass Distribution Principle via discrete Frostman bounds on compact `moranSet`. -/
private lemma moranSet_hausdorffMeasure_ne_zero {t : ℝ≥0} (ht0 : 0 < t) (ht1 : t < 1) :
    μH[(t : ℝ)] moranSet ≠ 0 := by
  have ht0' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
  have ht1' : (t : ℝ) < 1 := by exact_mod_cast ht1
  obtain ⟨C, hC_pos, hFrost⟩ := discrete_frostman_bound ht0' ht1'
  have hpos_lb : ENNReal.ofReal (1 / C) ≤ μH[(t : ℝ)] moranSet := by
    rw [hausdorffMeasure_apply]
    refine le_iSup₂_of_le (ENNReal.ofReal 1) (by simp) ?_
    refine le_iInf₂ fun U hcov => le_iInf fun hdiam => ?_
    by_cases htop : (∑' n, ⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)) = ⊤
    · rw [htop]; exact le_top
    have hle_real : ∀ ε : ℝ, 0 < ε →
        1 ≤ C * ((∑' n, ⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal + ε) := by
      intro ε hε
      have hU_bdd : ∀ n, Bornology.IsBounded (U n) := fun n =>
        Metric.isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n))
      have hU_diam_le : ∀ n, Metric.diam (U n) ≤ 1 := fun n => by
        rw [Metric.diam]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (hdiam n)
      have hdelta_ex : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 5 ∧
          (Metric.diam (U n) + 2 * δ) ^ (t : ℝ) ≤ (Metric.diam (U n)) ^ (t : ℝ) + ε / 2 ^ (n + 1) := by
        intro n
        have hcont : Continuous (fun d : ℝ => (Metric.diam (U n) + 2 * d) ^ (t : ℝ)) :=
          (Real.continuous_rpow_const ht0'.le).comp (continuous_const.add (continuous_const.mul continuous_id))
        have hlt : (Metric.diam (U n) + 2 * (0 : ℝ)) ^ (t : ℝ) <
            (Metric.diam (U n)) ^ (t : ℝ) + ε / 2 ^ (n + 1) := by
          simp only [mul_zero, add_zero]
          have : 0 < ε / (2 : ℝ) ^ (n + 1) := by positivity
          linarith
        have hnhds := (hcont.tendsto 0).eventually (gt_mem_nhds hlt)
        obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hnhds
        set δ := min (η / 2) (1 / 6)
        refine ⟨δ, lt_min (by linarith) (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num), ?_⟩
        have hδ_ball : dist δ 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) (by norm_num))]
          exact (min_le_left _ _).trans_lt (by linarith)
        exact (hη hδ_ball).le
      choose δ hδ_pos hδ_lt hδ_pow using hdelta_ex
      let V : ℕ → Set ℝ := fun n => ⋃ u ∈ U n, Metric.ball u (δ n)
      have hV_open : ∀ n, IsOpen (V n) := fun n =>
        isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hU_sub_V : ∀ n, U n ⊆ V n := fun n u hu =>
        mem_iUnion₂.mpr ⟨u, hu, Metric.mem_ball_self (hδ_pos n)⟩
      have hV_diam_le : ∀ n, Metric.diam (V n) ≤ Metric.diam (U n) + 2 * δ n := by
        intro n
        refine Metric.diam_le_of_forall_dist_le
          (add_nonneg Metric.diam_nonneg (mul_nonneg (by norm_num) (hδ_pos n).le)) fun x hx y hy => ?_
        obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
        obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
        have h1 : dist x u < δ n := Metric.mem_ball.mp hxu
        have h2 : dist y v < δ n := Metric.mem_ball.mp hyv
        have h3 : dist u v ≤ Metric.diam (U n) := Metric.dist_le_diam_of_mem (hU_bdd n) hu hv
        calc dist x y ≤ dist x u + dist u y := dist_triangle _ _ _
          _ ≤ dist x u + (dist u v + dist v y) := by linarith [dist_triangle u v y]
          _ = dist x u + dist u v + dist y v := by rw [dist_comm v y]; ring
          _ ≤ Metric.diam (U n) + 2 * δ n := by linarith
      have hV_diam_pos : ∀ n, (U n).Nonempty → δ n / 2 ≤ Metric.diam (V n) := by
        intro n ⟨u, hu⟩
        have hV_bdd : Bornology.IsBounded (V n) := by
          rw [Metric.isBounded_iff_subset_closedBall u]
          refine ⟨Metric.diam (U n) + δ n, fun x hx => ?_⟩
          obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
          rw [Metric.mem_closedBall]
          calc dist x u ≤ dist x v + dist v u := dist_triangle _ _ _
            _ ≤ δ n + Metric.diam (U n) := by
              linarith [Metric.mem_ball.mp hxv, Metric.dist_le_diam_of_mem (hU_bdd n) hv hu]
            _ = Metric.diam (U n) + δ n := by ring
        have huV : u ∈ V n := hU_sub_V n hu
        have hu'V : u + δ n / 2 ∈ V n := by
          refine mem_iUnion₂.mpr ⟨u, hu, ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, show u + δ n / 2 - u = δ n / 2 by ring,
            abs_of_pos (by linarith [hδ_pos n])]
          linarith [hδ_pos n]
        have hle := Metric.dist_le_diam_of_mem hV_bdd hu'V huV
        rw [Real.dist_eq, show u + δ n / 2 - u = δ n / 2 by ring,
          abs_of_pos (by linarith [hδ_pos n])] at hle
        exact hle
      have hcov_V : moranSet ⊆ ⋃ n, V n :=
        hcov.trans (iUnion_mono hU_sub_V)
      obtain ⟨F, hF_cov⟩ := moranSet_isCompact.elim_finite_subcover V hV_open hcov_V
      have hK_ex : ∃ K : ℕ, ∀ n ∈ F, (3 / 2 : ℝ) * scale1 K ≤ δ n / 2 := by
        by_cases hF_ne : F.Nonempty
        · set η := F.inf' hF_ne (fun n => δ n / 2)
          have hη_pos : 0 < η := by
            rw [Finset.lt_inf'_iff]
            intro n _
            linarith [hδ_pos n]
          have hsc : Tendsto (fun k => (3 / 2 : ℝ) * scale1 k) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul scale1_tendsto_zero
          obtain ⟨K, hK⟩ := (hsc.eventually (gt_mem_nhds hη_pos)).exists
          exact ⟨K, fun n hn => hK.le.trans (Finset.inf'_le (fun m => δ m / 2) hn)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hF_ne
          exact ⟨0, fun n hn => by simp [hF_ne] at hn⟩
      obtain ⟨K, hK⟩ := hK_ex
      have hcard_pos : (0 : ℝ) < (Fintype.card (MoranCode K) : ℝ) := by
        rw [card_moranCode K]; positivity
      have hsum_card : (Fintype.card (MoranCode K) : ℝ) ≤
          ∑ n ∈ F, ((Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V n)).card : ℝ) := by
        have hnat : (Finset.univ : Finset (MoranCode K)).card ≤
            ∑ n ∈ F, (Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V n)).card := by
          calc (Finset.univ : Finset (MoranCode K)).card
              ≤ (F.biUnion (fun n => Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V n))).card := by
                refine Finset.card_le_card fun d _ => ?_
                have hd_mem : xCode K d ∈ ⋃ n ∈ F, V n := hF_cov (xCode_mem_moranSet K d)
                obtain ⟨n, hnF, hdn⟩ := mem_iUnion₂.mp hd_mem
                exact Finset.mem_biUnion.mpr ⟨n, hnF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdn⟩⟩
            _ ≤ ∑ n ∈ F, (Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V n)).card :=
                Finset.card_biUnion_le
        simpa using (Nat.cast_le (α := ℝ)).mpr hnat
      have h1_le : 1 ≤ ∑ n ∈ F,
          ((Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V n)).card : ℝ) /
            (Fintype.card (MoranCode K) : ℝ) := by
        rw [← Finset.sum_div, one_le_div hcard_pos]
        exact hsum_card
      have hterm_le : ∀ n ∈ F,
          ((Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V n)).card : ℝ) /
            (Fintype.card (MoranCode K) : ℝ) ≤
          C * ((⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal + ε / 2 ^ (n + 1)) := by
        intro n hnF
        by_cases hUne : (U n).Nonempty
        · have hVne : (V n).Nonempty := hUne.mono (hU_sub_V n)
          have hV_bdd : Bornology.IsBounded (V n) := by
            obtain ⟨u, hu⟩ := hUne
            rw [Metric.isBounded_iff_subset_closedBall u]
            refine ⟨Metric.diam (U n) + δ n, fun x hx => ?_⟩
            obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
            rw [Metric.mem_closedBall]
            calc dist x u ≤ dist x v + dist v u := dist_triangle _ _ _
              _ ≤ δ n + Metric.diam (U n) := by
                linarith [Metric.mem_ball.mp hxv, Metric.dist_le_diam_of_mem (hU_bdd n) hv hu]
              _ = Metric.diam (U n) + δ n := by ring
          have hr_ge : (3 / 2 : ℝ) * scale1 K ≤ Metric.diam (V n) :=
            (hK n hnF).trans (hV_diam_pos n hUne)
          have hr_lt : Metric.diam (V n) < 3 / 2 := by
            have h1 := hV_diam_le n
            have h2 := hU_diam_le n
            have h3 := hδ_lt n
            linarith
          have hf := hFrost K (V n) hVne hV_bdd hr_ge hr_lt
          have hpow_le : (Metric.diam (V n)) ^ (t : ℝ) ≤
              (Metric.diam (U n)) ^ (t : ℝ) + ε / 2 ^ (n + 1) := by
            exact (Real.rpow_le_rpow Metric.diam_nonneg (hV_diam_le n) ht0'.le).trans (hδ_pow n)
          have heq_toReal : (Metric.diam (U n)) ^ (t : ℝ) =
              (⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal := by
            simp only [hUne, ciSup_pos]
            rw [Metric.diam, ENNReal.toReal_rpow]
          rw [← heq_toReal]
          exact hf.trans (mul_le_mul_of_nonneg_left hpow_le hC_pos.le)
        · have hUempty : U n = ∅ := not_nonempty_iff_eq_empty.mp hUne
          have hVempty : V n = ∅ := by simp [V, hUempty]
          simp only [hVempty, mem_empty_iff_false, Finset.filter_false, Finset.card_empty,
            Nat.cast_zero, zero_div]
          exact mul_nonneg hC_pos.le (add_nonneg ENNReal.toReal_nonneg (by positivity))
      have hsum_F_le : ∑ n ∈ F, (⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal ≤
          (∑' n, ⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal := by
        have hfin_eq : ∑ n ∈ F, (⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal =
            (∑ n ∈ F, ⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal := by
          rw [ENNReal.toReal_sum]
          intro n _
          exact ne_top_of_le_ne_top htop (ENNReal.le_tsum n)
        rw [hfin_eq]
        exact ENNReal.toReal_mono htop (ENNReal.sum_le_tsum F)
      have hsum_eps_le : ∑ n ∈ F, ε / (2 : ℝ) ^ (n + 1) ≤ ε := by
        have hgeom : HasSum (fun n : ℕ => (ε / 2) * (1 / 2 : ℝ) ^ n) ((ε / 2) * (1 - 1 / 2 : ℝ)⁻¹) :=
          (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (ε / 2)
        have hEq : ∀ n : ℕ, ε / (2 : ℝ) ^ (n + 1) = (ε / 2) * (1 / 2 : ℝ) ^ n := by
          intro n; rw [pow_succ', one_div, inv_pow]; ring
        simp_rw [hEq]
        have hle := sum_le_hasSum F (fun n _ => by positivity) hgeom
        have hval : (ε / 2) * (1 - 1 / 2 : ℝ)⁻¹ = ε := by
          rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num]; ring
        rwa [hval] at hle
      calc (1 : ℝ)
          ≤ ∑ n ∈ F, ((Finset.univ.filter (fun d : MoranCode K => xCode K d ∈ V n)).card : ℝ) /
              (Fintype.card (MoranCode K) : ℝ) := h1_le
        _ ≤ ∑ n ∈ F, C * ((⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal + ε / 2 ^ (n + 1)) :=
            Finset.sum_le_sum hterm_le
        _ = C * ((∑ n ∈ F, (⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal) +
              (∑ n ∈ F, ε / (2 : ℝ) ^ (n + 1))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ C * ((∑' n, ⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal + ε) := by
            gcongr
    have h1_le_final : 1 / C ≤ (∑' n, ⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal := by
      rw [div_le_iff₀' hC_pos]
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have h := hle_real (δ / C) (div_pos hδ hC_pos)
      have hEq : C * ((∑' n, ⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal + δ / C) =
          C * (∑' n, ⨆ (_ : (U n).Nonempty), ediam (U n) ^ (t : ℝ)).toReal + δ := by
        rw [mul_add, mul_div_cancel₀ _ hC_pos.ne']
      linarith
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mpr h1_le_final
  intro hzero
  rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hpos_lb
  have : 0 < 1 / C := div_pos zero_lt_one hC_pos
  linarith

/-- **Theorem B1 (Resolution of Problem 23(i)).**
The explicit positive summable series `x1` defines an achievable Cantorval whose boundary has
Hausdorff dimension `1`. -/
theorem problem23_dim_one :
    Summable x1 ∧
    (∀ n, 0 < x1 n) ∧
    IsCompact (achievementSet x1) ∧
    (∃ a b, a < b ∧ Icc a b ⊆ achievementSet x1) ∧
    closure (interior (achievementSet x1)) = achievementSet x1 ∧
    (∀ k : ℕ,
      Ioo ((3 / 2 : ℝ) * scale1 (k + 1)) (2 * scale1 (k + 1)) ⊆ (achievementSet x1)ᶜ ∧
      (0 : ℝ) ∈ achievementSet x1 ∧
      2 * scale1 (k + 1) ∈ achievementSet x1 ∧
      2 * scale1 (k + 2) < (3 / 2 : ℝ) * scale1 (k + 1)) ∧
    dimH (frontier (achievementSet x1)) = 1 := by
  have hsum_blk : Summable (fun k => ((∑ j : Fin (len1 k), blockInt1 k j : ℕ) : ℝ) * scale1 (k + 1)) :=
    summable_telescoping_blocks_zero (fun k => (scale1_pos k).le) scale1_tendsto_zero scale1_tele
  have hx1_pos : ∀ n, 0 < x1 n := by
    intro n
    dsimp [x1, blockSeries]
    have hbi : 0 < blockInt1 ((blockEquiv len1 len1_pos).symm n).1 ((blockEquiv len1 len1_pos).symm n).2 := by
      dsimp [blockInt1]; split_ifs <;> positivity
    exact mul_pos (Nat.cast_pos.mpr hbi) (scale1_pos _)
  have hx1_sum : Summable x1 :=
    blockSeries_summable (hlen := len1_pos) (fun k => (scale1_pos k).le) hsum_blk
  have hx1_comp : IsCompact (achievementSet x1) :=
    isCompact_achievementSet (fun n => (hx1_pos n).le) hx1_sum
  have hx1_eq : achievementSet x1 = blockTailSet len1 blockInt1 scale1 0 :=
    achievementSet_blockSeries_eq_tailSet_zero (fun k => (scale1_pos k).le) hsum_blk
  have hIcc_all : ∀ k, Icc (alpha1 k) ((3 / 2 : ℝ) * scale1 k - alpha1 k) ⊆
      blockTailSet len1 blockInt1 scale1 k := by
    intro k
    refine blockTailSet_Icc_subset scale1_pos scale1_tendsto_zero scale1_tele
      (lo := fun j => 2 ^ (j + 1)) (hi := fun j => 2 ^ (j + 4) - 1)
      (fun j => by
        rw [sum_blockInt1 j]
        have hpow : 2 ^ (j + 4) = 8 * 2 ^ (j + 1) := by
          rw [show j + 4 = (j + 1) + 3 by omega, pow_add]; ring
        have hge : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega)
      (fun j => by
        have hpow : 2 ^ (j + 4) = 8 * 2 ^ (j + 1) := by
          rw [show j + 4 = (j + 1) + 3 by omega, pow_add]; ring
        have hge : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega)
      (fun j m h1 h2 => blockSums1_mid_run j m h1 h2)
      (fun j => by push_cast; exact alpha1_step j)
      (fun j => tsum_nonneg fun i => mul_nonneg (by positivity) (scale1_pos _).le)
      alpha1_lt k
  have hcl_int : closure (interior (achievementSet x1)) = achievementSet x1 := by
    rw [hx1_eq]
    exact blockTailSet_closure_interior (hlen := len1_pos) scale1_pos scale1_tendsto_zero
      scale1_tele alpha1_lt hIcc_all
  have hgaps : ∀ k : ℕ,
      Ioo ((3 / 2 : ℝ) * scale1 (k + 1)) (2 * scale1 (k + 1)) ⊆ (achievementSet x1)ᶜ ∧
      (0 : ℝ) ∈ achievementSet x1 ∧
      2 * scale1 (k + 1) ∈ achievementSet x1 ∧
      2 * scale1 (k + 2) < (3 / 2 : ℝ) * scale1 (k + 1) := by
    intro k
    rw [hx1_eq]
    exact blockTailSet_gaps scale1_pos scale1_step_twelve scale1_tendsto_zero scale1_tele
      (fun j => by
        rw [mem_blockSums1_iff]
        left
        exact ⟨Even.zero, by positivity⟩)
      (fun j => by
        rw [mem_blockSums1_iff]
        left
        refine ⟨⟨1, rfl⟩, ?_⟩
        calc 2 = 2 ^ 1 := by norm_num
          _ < 2 ^ (j + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega))
      (fun j h1 => by
        rw [mem_blockSums1_iff] at h1
        rcases h1 with ⟨hev, _⟩ | ⟨hlo, _, _⟩
        · exact Nat.not_even_one hev
        · have : 2 ≤ 2 ^ (j + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega) k
  have hdim1 : dimH (frontier (achievementSet x1)) = 1 := by
    rw [hx1_eq]
    refine le_antisymm ?_ ?_
    · exact (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
    · refine le_trans ?_ (dimH_mono moranSet_subset_frontier)
      refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
      rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hr with ⟨t, hrt, ht1⟩
      have ht1' : t < 1 := by exact_mod_cast ht1
      by_cases ht0 : t = 0
      · subst ht0
        simp at hrt
      · have ht0' : 0 < t := pos_iff_ne_zero.mpr ht0
        exact hrt.le.trans (le_dimH_of_hausdorffMeasure_ne_zero (moranSet_hausdorffMeasure_ne_zero ht0' ht1'))
  refine ⟨hx1_sum, hx1_pos, hx1_comp,
    ⟨alpha1 0, (3 / 2 : ℝ) * scale1 0 - alpha1 0, by linarith [alpha1_lt 0, scale1_pos 0],
      hx1_eq.symm ▸ hIcc_all 0⟩,
    hcl_int, hgaps, hdim1⟩

end GlabPrusWisniowskiAchievementSets
