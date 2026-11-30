import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
# Separation Number of Complete Graphs (Godin–Grisot–Togni, EJGTA 13(1), 2025)

Formalizes the resolution of Conjectures 1–3 of J.-C. Godin, R. Grisot, and O. Togni,
*On list coloring with separation of the complete graph and set system intersections*,
*Electron. J. Graph Theory Appl.* 13(1) (2025), 57–74 (`arXiv:2209.03436`):

- **Conjecture 3** (`2b ≤ a < 3b`, the sole open case): proved exact formula
  `sep(K_4, a, b) = ⌈(4a - 6b - 1) / 3⌉ = (4a - 6b + 1) / 3`.
- **Conjecture 2 (lower half)**: proved for all `n ≥ 2`, `p ≥ 1`, `p * b ≤ a`,
  `sep(K_n, a, b) ≥ ⌊(2pa - p(p + 1)b) / (n - 1)⌋`.
- **Conjecture 1**: disproved for every `n ≥ 4`: `|L(n, a)|` grows at least as fast as
  `((a / (2^(n-1) - 1)) + 1)^(2^n - n - 1)`, so it cannot equal any polynomial of degree `≤ n + 1`.
-/

namespace GodinGrisotTogniSep

open Finset

/-! ## Definitions -/

/-- Every vertex receives a list of exactly `a` colors. -/
def IsAListAssignment {n : ℕ} (a : ℕ) (L : Fin n → Finset ℕ) : Prop :=
  ∀ i : Fin n, (L i).card = a

/-- Every pair of distinct vertices shares at most `c` colors. -/
def IsCSeparating {n : ℕ} (c : ℕ) (L : Fin n → Finset ℕ) : Prop :=
  ∀ i j : Fin n, i ≠ j → (L i ∩ L j).card ≤ c

/-- An `(L, b)`-coloring of the complete graph `K_n`: pairwise disjoint `b`-subsets `φ i ⊆ L i`. -/
def HasBColoring {n : ℕ} (b : ℕ) (L : Fin n → Finset ℕ) : Prop :=
  ∃ φ : Fin n → Finset ℕ,
    (∀ i, φ i ⊆ L i) ∧
    (∀ i, (φ i).card = b) ∧
    Pairwise (fun i j => Disjoint (φ i) (φ j))

/-- `K_n` is `(a, b, c)`-choosable if every `c`-separating `a`-list assignment has an `(L, b)`-coloring. -/
def IsChoosable (n a b c : ℕ) : Prop :=
  ∀ L : Fin n → Finset ℕ, IsAListAssignment a L → IsCSeparating c L → HasBColoring b L

/-- Hall's condition for `K_n` with demand `b` per vertex. -/
def SatisfiesHall {n : ℕ} (b : ℕ) (L : Fin n → Finset ℕ) : Prop :=
  ∀ T : Finset (Fin n), b * T.card ≤ (T.biUnion L).card

/-! ## Hall's Theorem Reduction for `K_n` -/

theorem hasBColoring_iff_hall {n b : ℕ} (L : Fin n → Finset ℕ) :
    HasBColoring b L ↔ SatisfiesHall b L := by
  constructor
  · rintro ⟨φ, hsub, hcard, hdisj⟩ T
    have hsubU : T.biUnion φ ⊆ T.biUnion L := by
      intro x hx
      rcases mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      exact mem_biUnion.mpr ⟨i, hi, hsub i hxi⟩
    have h1 : (T.biUnion φ).card = ∑ i ∈ T, (φ i).card :=
      card_biUnion (fun i _ j _ hij => hdisj hij)
    have h2 : ∑ i ∈ T, (φ i).card = b * T.card := by
      simp [hcard, mul_comm]
    calc
      b * T.card = (T.biUnion φ).card := by rw [h1, h2]
      _ ≤ (T.biUnion L).card := card_le_card hsubU
  · intro hhall
    let f : Fin n × Fin b → Finset ℕ := fun p => L p.1
    have hhall' : ∀ s : Finset (Fin n × Fin b), s.card ≤ (s.biUnion f).card := by
      intro s
      let T : Finset (Fin n) := s.image Prod.fst
      have hs_sub : s ⊆ T ×ˢ (univ : Finset (Fin b)) := by
        intro p hp
        exact mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_univ p.2⟩
      have hcard_le : s.card ≤ b * T.card := by
        calc
          s.card ≤ (T ×ˢ (univ : Finset (Fin b))).card := card_le_card hs_sub
          _ = T.card * b := by simp [card_product]
          _ = b * T.card := mul_comm _ _
      have hbi : s.biUnion f = T.biUnion L := by
        ext x
        simp only [mem_biUnion, mem_image, f, T]
        constructor
        · rintro ⟨p, hp, hx⟩
          exact ⟨p.1, ⟨p, hp, rfl⟩, hx⟩
        · rintro ⟨i, ⟨p, hp, rfl⟩, hx⟩
          exact ⟨p, hp, hx⟩
      rw [hbi]
      exact hcard_le.trans (hhall T)
    obtain ⟨g, hg_inj, hg_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' f).mp hhall'
    refine ⟨fun i => (univ : Finset (Fin b)).image (fun j => g (i, j)), ?_, ?_, ?_⟩
    · intro i x hx
      rcases mem_image.mp hx with ⟨j, _, rfl⟩
      exact hg_mem (i, j)
    · intro i
      rw [card_image_of_injective]
      · simp
      · intro j₁ j₂ hEq
        exact congrArg Prod.snd (hg_inj hEq)
    · intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
      rcases mem_image.mp hx₂ with ⟨j₂, _, hEq⟩
      exact hne (congrArg Prod.fst (hg_inj hEq)).symm

/-! ## Double-Counting Lemma -/

private lemma quadratic_nat_bound (d m : ℕ) :
    2 * m * d ≤ d * (d - 1) + m * (m + 1) := by
  have h : (d : ℤ) * (d - 1) + m * (m + 1) - 2 * m * d = (d - m : ℤ) * (d - m - 1) := by ring
  have hnn : (0 : ℤ) ≤ (d - m : ℤ) * (d - m - 1) := by
    by_cases hdm : (m : ℤ) ≤ d
    · by_cases heq : (d : ℤ) = m
      · simp [heq]
      · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  cases d with
  | zero => simp
  | succ k =>
    have hcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hcast] at h
    have hz : (2 * (m : ℤ) * (k + 1 : ℕ)) ≤ (k + 1 : ℕ) * k + (m : ℤ) * ((m : ℤ) + 1) := by
      linarith
    exact_mod_cast hz

theorem counting_lemma {n a c : ℕ} (L : Fin n → Finset ℕ)
    (ha : IsAListAssignment a L) (hc : IsCSeparating c L)
    (T : Finset (Fin n)) (m : ℕ) :
    2 * m * T.card * a ≤ T.card * (T.card - 1) * c + m * (m + 1) * (T.biUnion L).card := by
  let U : Finset ℕ := T.biUnion L
  let deg : ℕ → ℕ := fun x => (T.filter (fun i => x ∈ L i)).card
  have hsum_deg : ∑ x ∈ U, deg x = T.card * a := by
    have h1 : ∑ x ∈ U, deg x = ∑ x ∈ U, ∑ i ∈ T, if x ∈ L i then 1 else 0 := by
      refine sum_congr rfl (fun x _ => ?_)
      dsimp only [deg]
      rw [card_filter]
    rw [h1, sum_comm]
    have h2 : ∀ i ∈ T, (∑ x ∈ U, if x ∈ L i then 1 else 0) = a := by
      intro i hi
      rw [← card_filter]
      have hsub : L i ⊆ U := subset_biUnion_of_mem L hi
      have hfilt : U.filter (fun x => x ∈ L i) = L i := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun hx => ⟨hsub hx, hx⟩⟩
      rw [hfilt, ha i]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  have hsum_pairs : ∑ x ∈ U, deg x * (deg x - 1) ≤ T.card * (T.card - 1) * c := by
    have h1 : ∀ x ∈ U, deg x * (deg x - 1) =
        ∑ p ∈ T.offDiag, if x ∈ L p.1 ∩ L p.2 then 1 else 0 := by
      intro x _
      have hoff : ((T.filter (fun i => x ∈ L i)).offDiag).card = deg x * (deg x - 1) := by
        rw [Finset.offDiag_card]
        dsimp only [deg]
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [← hoff, ← card_filter]
      congr 1
      ext p
      simp [mem_offDiag, mem_filter, mem_inter]
      tauto
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ p ∈ T.offDiag, (∑ x ∈ U, if x ∈ L p.1 ∩ L p.2 then 1 else 0) ≤ c := by
      intro p hp
      rw [← card_filter]
      have hne : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
      have hsub : U.filter (fun x => x ∈ L p.1 ∩ L p.2) ⊆ L p.1 ∩ L p.2 := by
        intro x hx
        exact (mem_filter.mp hx).2
      exact (card_le_card hsub).trans (hc p.1 p.2 hne)
    calc
      ∑ p ∈ T.offDiag, ∑ x ∈ U, (if x ∈ L p.1 ∩ L p.2 then 1 else 0)
          ≤ ∑ _p ∈ T.offDiag, c := sum_le_sum h2
      _ = T.offDiag.card * c := by simp
      _ = T.card * (T.card - 1) * c := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hsum_ineq :
      ∑ x ∈ U, 2 * m * deg x ≤ ∑ x ∈ U, (deg x * (deg x - 1) + m * (m + 1)) :=
    sum_le_sum (fun x _ => quadratic_nat_bound (deg x) m)
  rw [← mul_sum, hsum_deg, sum_add_distrib, sum_const, smul_eq_mul] at hsum_ineq
  calc
    2 * m * T.card * a = 2 * m * (T.card * a) := by ring
    _ ≤ (∑ x ∈ U, deg x * (deg x - 1)) + U.card * (m * (m + 1)) := hsum_ineq
    _ = (∑ x ∈ U, deg x * (deg x - 1)) + m * (m + 1) * U.card := by rw [mul_comm U.card]
    _ ≤ T.card * (T.card - 1) * c + m * (m + 1) * (T.biUnion L).card :=
      Nat.add_le_add_right hsum_pairs _

/-! ## Conjecture 2: Lower Half for All `n` -/

theorem conjecture_2_lower_bound {n a b p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) (hpa : p * b ≤ a) :
    IsChoosable n a b ((2 * p * a - p * (p + 1) * b) / (n - 1)) := by
  intro L ha hc
  rw [hasBColoring_iff_hall]
  intro T
  by_contra hlt
  push Not at hlt
  have hT_ge2 : 2 ≤ T.card := by
    by_contra hlt2
    interval_cases hTc : T.card
    · simp at hlt
    · rcases card_eq_one.mp hTc with ⟨i, rfl⟩
      simp [ha i] at hlt
      have hb_le_a : b ≤ a := by nlinarith
      omega
  have hT_le_n : T.card ≤ n := by
    calc T.card ≤ (univ : Finset (Fin n)).card := card_le_univ T
      _ = n := by simp
  have hcnt := counting_lemma L ha hc T p
  set c := (2 * p * a - p * (p + 1) * b) / (n - 1)
  have hnum_ge : p * (p + 1) * b ≤ 2 * p * a := by nlinarith
  have hc_mul : (n - 1) * c ≤ 2 * p * a - p * (p + 1) * b :=
    Nat.mul_div_le (2 * p * a - p * (p + 1) * b) (n - 1)
  have hU_le : (T.biUnion L).card ≤ b * T.card - 1 := by omega
  have h1 : 2 * p * T.card * a ≤ T.card * (T.card - 1) * c + p * (p + 1) * (b * T.card - 1) :=
    hcnt.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU_le) _)
  have h2 : T.card * (2 * p * a - p * (p + 1) * b) + p * (p + 1) ≤
      T.card * ((T.card - 1) * c) := by
    have hmul : p * (p + 1) * (b * T.card - 1) + p * (p + 1) = p * (p + 1) * b * T.card := by
      have hpos : 1 ≤ b * T.card := by omega
      zify [hpos]
      ring
    have hsub : T.card * (2 * p * a - p * (p + 1) * b) + p * (p + 1) * b * T.card =
        2 * p * T.card * a := by
      zify [hnum_ge]
      ring
    nlinarith
  have h3 : (T.card - 1) * c ≤ (n - 1) * c := Nat.mul_le_mul_right c (by omega)
  have h4 : T.card * ((T.card - 1) * c) ≤ T.card * (2 * p * a - p * (p + 1) * b) :=
    Nat.mul_le_mul_left T.card (h3.trans hc_mul)
  have hpp : 0 < p * (p + 1) := by nlinarith
  omega

/-! ## Conjecture 3 (`K_4`, `2b ≤ a < 3b`): Exact Formula -/

/-- Exact value `(4a - 6b + 1) / 3 = ⌈(4a - 6b - 1) / 3⌉` in the regime `2b ≤ a < 3b`. -/
def sep4Formula (a b : ℕ) : ℕ := (4 * a - 6 * b + 1) / 3

theorem conjecture_3_lower_bound {a b : ℕ} (hb : 1 ≤ b) (hlo : 2 * b ≤ a) (hhi : a < 3 * b) :
    IsChoosable 4 a b (sep4Formula a b) := by
  intro L ha hc
  rw [hasBColoring_iff_hall]
  intro T
  by_contra hlt
  push Not at hlt
  have hT_le4 : T.card ≤ 4 := by
    calc T.card ≤ (univ : Finset (Fin 4)).card := card_le_univ T
      _ = 4 := by simp
  set c := sep4Formula a b
  have hc_def : c = (4 * a - 6 * b + 1) / 3 := rfl
  have hU_le : (T.biUnion L).card ≤ b * T.card - 1 := by omega
  interval_cases hTc : T.card
  · simp at hlt
  · rcases card_eq_one.mp hTc with ⟨i, rfl⟩
    simp [ha i] at hlt
    omega
  · have hcnt := counting_lemma L ha hc T 1
    rw [hTc] at hcnt
    omega
  · have hcnt := counting_lemma L ha hc T 2
    rw [hTc] at hcnt
    omega
  · have hcnt := counting_lemma L ha hc T 2
    rw [hTc] at hcnt
    omega

/-- Explicit disjoint interval-block construction of a `(sep4Formula a b + 1)`-separating
    `a`-list assignment on `K_4` whose union has size `4b - 1`. -/
private def buildTenBlocks (w : Fin 10 → ℕ) (k : Fin 10) : Finset ℕ :=
  let start := ∑ j ∈ univ.filter (fun j : Fin 10 => j.val < k.val), w j
  Finset.Ico start (start + w k)

private lemma buildTenBlocks_card (w : Fin 10 → ℕ) (k : Fin 10) :
    (buildTenBlocks w k).card = w k := by
  simp [buildTenBlocks, Nat.card_Ico]

private lemma buildTenBlocks_disjoint (w : Fin 10 → ℕ) :
    Pairwise (fun k₁ k₂ : Fin 10 => Disjoint (buildTenBlocks w k₁) (buildTenBlocks w k₂)) := by
  have hlt_disj : ∀ k₁ k₂ : Fin 10, k₁.val < k₂.val →
      Disjoint (buildTenBlocks w k₁) (buildTenBlocks w k₂) := by
    intro k₁ k₂ hlt
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [buildTenBlocks, mem_Ico] at hx₁ hx₂
    have hle : (∑ j ∈ univ.filter (fun j : Fin 10 => j.val < k₁.val), w j) + w k₁ ≤
        ∑ j ∈ univ.filter (fun j : Fin 10 => j.val < k₂.val), w j := by
      have hsub : insert k₁ (univ.filter (fun j : Fin 10 => j.val < k₁.val)) ⊆
          univ.filter (fun j : Fin 10 => j.val < k₂.val) := by
        intro j hj
        simp only [mem_insert, mem_filter, mem_univ, true_and] at hj ⊢
        rcases hj with rfl | hj
        · exact hlt
        · exact hj.trans hlt
      have hnotmem : k₁ ∉ univ.filter (fun j : Fin 10 => j.val < k₁.val) := by simp
      calc
        (∑ j ∈ univ.filter (fun j : Fin 10 => j.val < k₁.val), w j) + w k₁
            = ∑ j ∈ insert k₁ (univ.filter (fun j : Fin 10 => j.val < k₁.val)), w j := by
              rw [sum_insert hnotmem, add_comm]
        _ ≤ ∑ j ∈ univ.filter (fun j : Fin 10 => j.val < k₂.val), w j :=
              sum_le_sum_of_subset hsub
    omega
  intro k₁ k₂ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hlt_disj k₁ k₂ hlt
  · exact (hlt_disj k₂ k₁ hgt).symm

/-- Incidence of vertex `i : Fin 4` in the 10 blocks:
    0: {1,2,3}, 1: {0,2,3}, 2: {0,1,3}, 3: {0,1,2},
    4: {0,1},   5: {0,2},   6: {0,3},   7: {1,2}, 8: {1,3}, 9: {2,3}. -/
private def vertexBlocks : Fin 4 → Finset (Fin 10)
  | 0 => {1, 2, 3, 4, 5, 6}
  | 1 => {0, 2, 3, 4, 7, 8}
  | 2 => {0, 1, 3, 5, 7, 9}
  | 3 => {0, 1, 2, 6, 8, 9}

private def blockWeights (a b : ℕ) : Fin 10 → ℕ
  | 0 => a - 2 * b + 1
  | 1 => a - 2 * b + 1
  | 2 => a - 2 * b
  | 3 => a - 2 * b
  | 4 => (sep4Formula a b + 1) - 2 * (a - 2 * b) - 1
  | 5 => (sep4Formula a b + 1) - (2 * (a - 2 * b) + 1) -
      if 3 * (sep4Formula a b + 1) - 2 * b - 4 * (a - 2 * b) - 1 = 1 then 0 else 1
  | 6 => (sep4Formula a b + 1) - (2 * (a - 2 * b) + 1) -
      if 3 * (sep4Formula a b + 1) - 2 * b - 4 * (a - 2 * b) - 1 = 3 then 1 else 0
  | 7 => (sep4Formula a b + 1) - (2 * (a - 2 * b) + 1) -
      if 3 * (sep4Formula a b + 1) - 2 * b - 4 * (a - 2 * b) - 1 = 3 then 1 else 0
  | 8 => (sep4Formula a b + 1) - (2 * (a - 2 * b) + 1) -
      if 3 * (sep4Formula a b + 1) - 2 * b - 4 * (a - 2 * b) - 1 = 1 then 0 else 1
  | 9 => (sep4Formula a b + 1) - (2 * (a - 2 * b) + 2)

private def counterAssignment (a b : ℕ) (i : Fin 4) : Finset ℕ :=
  (vertexBlocks i).biUnion (buildTenBlocks (blockWeights a b))

private lemma biUnion_blocks_card (w : Fin 10 → ℕ) (S : Finset (Fin 10)) :
    (S.biUnion (buildTenBlocks w)).card = ∑ k ∈ S, w k := by
  rw [card_biUnion (fun k₁ _ k₂ _ hne => buildTenBlocks_disjoint w hne)]
  exact sum_congr rfl (fun k _ => buildTenBlocks_card w k)

private lemma biUnion_blocks_inter (w : Fin 10 → ℕ) (S₁ S₂ : Finset (Fin 10)) :
    S₁.biUnion (buildTenBlocks w) ∩ S₂.biUnion (buildTenBlocks w) =
      (S₁ ∩ S₂).biUnion (buildTenBlocks w) := by
  ext x
  simp only [mem_inter, mem_biUnion]
  constructor
  · rintro ⟨⟨k₁, hk₁, hx₁⟩, ⟨k₂, hk₂, hx₂⟩⟩
    by_cases hEq : k₁ = k₂
    · subst hEq
      exact ⟨k₁, ⟨hk₁, hk₂⟩, hx₁⟩
    · exact absurd hx₂ (Finset.disjoint_left.mp (buildTenBlocks_disjoint w hEq) hx₁)
  · rintro ⟨k, ⟨hk₁, hk₂⟩, hx⟩
    exact ⟨⟨k, hk₁, hx⟩, ⟨k, hk₂, hx⟩⟩

theorem conjecture_3_upper_bound {a b : ℕ} (hb : 1 ≤ b) (hlo : 2 * b ≤ a) (hhi : a < 3 * b) :
    ¬ IsChoosable 4 a b (sep4Formula a b + 1) := by
  intro hch
  let w := blockWeights a b
  let L := counterAssignment a b
  have hrem_eq : 3 * (sep4Formula a b + 1) - 2 * b - 4 * (a - 2 * b) - 1 =
      3 - (4 * a - 6 * b + 1) % 3 := by
    unfold sep4Formula
    omega
  have hmod : (4 * a - 6 * b + 1) % 3 = 0 ∨
      (4 * a - 6 * b + 1) % 3 = 1 ∨
      (4 * a - 6 * b + 1) % 3 = 2 := by omega
  have haL : IsAListAssignment a L := by
    intro i
    dsimp only [L, counterAssignment]
    rw [biUnion_blocks_card]
    rcases hmod with hr | hr | hr <;>
      fin_cases i <;>
        · simp only [vertexBlocks, Finset.sum_insert, Finset.sum_singleton,
            Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
            blockWeights, hrem_eq, hr]
          simp only [sep4Formula]
          norm_num
          omega
  have hcL : IsCSeparating (sep4Formula a b + 1) L := by
    have htriple : ∀ (S : Finset (Fin 10)) (k₁ k₂ k₃ : Fin 10),
        S = {k₁, k₂, k₃} → k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ →
        blockWeights a b k₁ + blockWeights a b k₂ + blockWeights a b k₃ ≤ sep4Formula a b + 1 →
        ∑ k ∈ S, blockWeights a b k ≤ sep4Formula a b + 1 := by
      intro S k₁ k₂ k₃ hEq h12 h13 h23 hle
      rw [hEq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      omega
    have hlt_bound : ∀ i j : Fin 4, i < j →
        ∑ k ∈ vertexBlocks i ∩ vertexBlocks j, blockWeights a b k ≤ sep4Formula a b + 1 := by
      intro i j hlt
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hlt (by decide)
        | (apply htriple _ 2 3 4 (by decide) (by decide) (by decide) (by decide);
           simp only [blockWeights]; omega)
        | (apply htriple _ 1 3 5 (by decide) (by decide) (by decide) (by decide);
           simp only [blockWeights]; omega)
        | (apply htriple _ 1 2 6 (by decide) (by decide) (by decide) (by decide);
           simp only [blockWeights]; omega)
        | (apply htriple _ 0 3 7 (by decide) (by decide) (by decide) (by decide);
           simp only [blockWeights]; omega)
        | (apply htriple _ 0 2 8 (by decide) (by decide) (by decide) (by decide);
           simp only [blockWeights]; omega)
        | (apply htriple _ 0 1 9 (by decide) (by decide) (by decide) (by decide);
           simp only [blockWeights]; omega)
    intro i j hne
    dsimp only [L, counterAssignment]
    rw [biUnion_blocks_inter, biUnion_blocks_card]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_bound i j hlt
    · rw [Finset.inter_comm]; exact hlt_bound j i hgt
  have hcol : HasBColoring b L := hch L haL hcL
  have hhall := (hasBColoring_iff_hall L).mp hcol univ
  have hunion_eq : (univ : Finset (Fin 4)).biUnion L =
      (univ : Finset (Fin 10)).biUnion (buildTenBlocks w) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, L, counterAssignment]
    constructor
    · rintro ⟨i, k, _, hx⟩
      exact ⟨k, hx⟩
    · rintro ⟨k, hx⟩
      fin_cases k
      · exact ⟨1, 0, by decide, hx⟩
      · exact ⟨0, 1, by decide, hx⟩
      · exact ⟨0, 2, by decide, hx⟩
      · exact ⟨0, 3, by decide, hx⟩
      · exact ⟨0, 4, by decide, hx⟩
      · exact ⟨0, 5, by decide, hx⟩
      · exact ⟨0, 6, by decide, hx⟩
      · exact ⟨1, 7, by decide, hx⟩
      · exact ⟨1, 8, by decide, hx⟩
      · exact ⟨2, 9, by decide, hx⟩
  rw [hunion_eq, biUnion_blocks_card] at hhall
  have huniv10 : (univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  have hsum_all : ∑ k : Fin 10, w k = 4 * b - 1 := by
    rw [huniv10]
    rcases hmod with hr | hr | hr <;>
      · simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, w, blockWeights, hrem_eq, hr]
        simp only [sep4Formula]
        norm_num
        omega
  simp only [card_univ, Fintype.card_fin] at hhall
  omega

theorem conjecture_3_exact {a b : ℕ} (hb : 1 ≤ b) (hlo : 2 * b ≤ a) (hhi : a < 3 * b) :
    ∀ c : ℕ, IsChoosable 4 a b c ↔ c ≤ sep4Formula a b := by
  intro c
  constructor
  · intro hc
    by_contra hgt
    push Not at hgt
    apply conjecture_3_upper_bound hb hlo hhi
    intro L ha hsep
    exact hc L ha (fun i j hne => (hsep i j hne).trans hgt)
  · intro hle L ha hsep
    exact conjecture_3_lower_bound hb hlo hhi L ha (fun i j hne => (hsep i j hne).trans hle)

/-! ## Conjecture 1: Disproof for Every `n ≥ 4` -/

/-- The set `L(n, a)` of proper-intersection vectors of `a`-list assignments on `n` vertices. -/
def ProperVec (n a : ℕ) : Type :=
  { x : Finset (Fin n) → ℕ //
      x ∅ = 0 ∧ ∀ i : Fin n, ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), x S = a }

private def nonSingletonSubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)

private lemma card_nonSingletonSubsets (n : ℕ) :
    (nonSingletonSubsets n).card = 2 ^ n - n - 1 := by
  let S0 : Finset (Finset (Fin n)) := {∅}
  let S1 : Finset (Finset (Fin n)) := univ.image (fun i : Fin n => ({i} : Finset (Fin n)))
  have hpart : nonSingletonSubsets n ∪ (S0 ∪ S1) = univ := by
    ext A
    simp only [mem_union, mem_univ, iff_true, nonSingletonSubsets, mem_filter, true_and,
      S0, S1, mem_singleton, mem_image]
    by_cases h2 : 2 ≤ A.card
    · exact Or.inl h2
    · right
      interval_cases hc : A.card
      · exact Or.inl (card_eq_zero.mp hc)
      · rcases card_eq_one.mp hc with ⟨i, rfl⟩
        exact Or.inr ⟨i, rfl⟩
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro A hA0 hA1
    simp only [S0, S1, mem_singleton, mem_image] at hA0 hA1
    rcases hA1 with ⟨i, _, hi⟩
    subst hA0
    exact singleton_ne_empty i hi
  have hd_main : Disjoint (nonSingletonSubsets n) (S0 ∪ S1) := by
    rw [Finset.disjoint_left]
    intro A hA hB
    simp only [nonSingletonSubsets, mem_filter, mem_univ, true_and] at hA
    simp only [mem_union, S0, S1, mem_singleton, mem_image] at hB
    rcases hB with rfl | ⟨i, _, hEq⟩
    · simp at hA
    · rw [← hEq] at hA
      simp at hA
  have hc1 : S1.card = n := by
    rw [card_image_of_injective _ (fun i j h => singleton_injective h)]
    simp
  have htot : (nonSingletonSubsets n).card + (1 + n) = 2 ^ n := by
    have := congrArg Finset.card hpart
    rw [card_union_of_disjoint hd_main, card_union_of_disjoint hd01, hc1] at this
    simp [S0, Fintype.card_fin] at this
    omega
  omega

private lemma card_nonSingleton_containing (n : ℕ) (i : Fin n) :
    ((nonSingletonSubsets n).filter (fun S : Finset (Fin n) => i ∈ S)).card = 2 ^ (n - 1) - 1 := by
  let allWithI := (univ : Finset (Finset (Fin n))).filter (fun S => i ∈ S)
  have hall : allWithI.card = 2 ^ (n - 1) := by
    let e : { S : Finset (Fin n) // i ∈ S } ≃ Finset { j : Fin n // j ≠ i } :=
      { toFun := fun S => S.1.subtype (fun j => j ≠ i)
        invFun := fun T => ⟨insert i (T.map (Function.Embedding.subtype _)), mem_insert_self i _⟩
        left_inv := fun ⟨S, hS⟩ => by
          ext j
          simp only [mem_insert, mem_map, mem_subtype, Function.Embedding.coe_subtype]
          by_cases hj : j = i
          · subst hj; simp [hS]
          · simp [hj]
        right_inv := fun T => by
          ext ⟨j, hj⟩
          simp [hj] }
    have hcard : allWithI.card = Fintype.card { S : Finset (Fin n) // i ∈ S } := by
      rw [Fintype.card_subtype]
    rw [hcard, Fintype.card_congr e, Fintype.card_finset, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have hdiff : allWithI =
      insert ({i} : Finset (Fin n)) ((nonSingletonSubsets n).filter (fun S => i ∈ S)) := by
    ext S
    simp only [allWithI, nonSingletonSubsets, mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · intro hi
      by_cases h1 : S.card = 1
      · rcases card_eq_one.mp h1 with ⟨j, rfl⟩
        have : i = j := mem_singleton.mp hi
        subst this
        exact Or.inl rfl
      · right
        have hpos : 0 < S.card := card_pos.mpr ⟨i, hi⟩
        exact ⟨by omega, hi⟩
    · rintro (rfl | ⟨_, hi⟩)
      · exact mem_singleton_self i
      · exact hi
  have hnotmem : ({i} : Finset (Fin n)) ∉ (nonSingletonSubsets n).filter (fun S => i ∈ S) := by
    simp [nonSingletonSubsets]
  rw [hdiff, card_insert_of_notMem hnotmem] at hall
  omega

private lemma properVec_finite (n a : ℕ) : Finite (ProperVec n a) := by
  let emb : ProperVec n a → (Finset (Fin n) → Fin (a + 1)) := fun v S =>
    ⟨v.1 S, by
      by_cases hS : S = ∅
      · subst hS; rw [v.2.1]; omega
      · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hS
        have hle : v.1 S ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin n) => i ∈ T), v.1 T :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _, hi⟩)
        rw [v.2.2 i] at hle
        omega⟩
  have hinj : Function.Injective emb := by
    intro v₁ v₂ hEq
    apply Subtype.ext
    funext S
    exact congrArg Fin.val (congrFun hEq S)
  exact Finite.of_injective emb hinj

theorem properVec_card_lower_bound {n : ℕ} (a : ℕ) :
    (a / (2 ^ (n - 1) - 1) + 1) ^ (2 ^ n - n - 1) ≤ Nat.card (ProperVec n a) := by
  have : Finite (ProperVec n a) := properVec_finite n a
  set M := a / (2 ^ (n - 1) - 1)
  let valOf (f : (nonSingletonSubsets n) → Fin (M + 1)) (T : Finset (Fin n)) : ℕ :=
    if h2 : 2 ≤ T.card then (f ⟨T, mem_filter.mpr ⟨mem_univ _, h2⟩⟩).val else 0
  let toVec (f : (nonSingletonSubsets n) → Fin (M + 1)) : ProperVec n a :=
    ⟨fun S =>
      if 2 ≤ S.card then valOf f S
      else if S.card = 1 then
        ∑ j ∈ S, (a - ∑ T ∈ (nonSingletonSubsets n).filter (fun T => j ∈ T), valOf f T)
      else 0, by
      constructor
      · simp
      · intro i
        have hsum_le :
            ∑ T ∈ (nonSingletonSubsets n).filter (fun T => i ∈ T), valOf f T ≤ a := by
          calc
            ∑ T ∈ (nonSingletonSubsets n).filter (fun T => i ∈ T), valOf f T
                ≤ ∑ _T ∈ (nonSingletonSubsets n).filter (fun T => i ∈ T), M := by
                  refine sum_le_sum (fun T hT => ?_)
                  have h2 : 2 ≤ T.card := (mem_filter.mp (mem_filter.mp hT).1).2
                  simp only [valOf, dif_pos h2]
                  have := (f ⟨T, mem_filter.mpr ⟨mem_univ _, h2⟩⟩).isLt
                  omega
            _ = (2 ^ (n - 1) - 1) * M := by
              rw [sum_const, card_nonSingleton_containing, smul_eq_mul]
            _ ≤ a := Nat.mul_div_le a (2 ^ (n - 1) - 1)
        have hsplit : univ.filter (fun S : Finset (Fin n) => i ∈ S) =
            insert ({i} : Finset (Fin n)) ((nonSingletonSubsets n).filter (fun S => i ∈ S)) := by
          ext S
          simp only [nonSingletonSubsets, mem_insert, mem_filter, mem_univ, true_and]
          constructor
          · intro hi
            by_cases h1 : S.card = 1
            · rcases card_eq_one.mp h1 with ⟨j, rfl⟩
              have : i = j := mem_singleton.mp hi
              subst this; exact Or.inl rfl
            · right; have hpos : 0 < S.card := card_pos.mpr ⟨i, hi⟩; exact ⟨by omega, hi⟩
          · rintro (rfl | ⟨_, hi⟩)
            · exact mem_singleton_self i
            · exact hi
        have hnotmem : ({i} : Finset (Fin n)) ∉ (nonSingletonSubsets n).filter (fun S => i ∈ S) := by
          simp [nonSingletonSubsets]
        rw [hsplit, sum_insert hnotmem]
        have hrest :
            ∑ S ∈ (nonSingletonSubsets n).filter (fun S => i ∈ S),
              (if 2 ≤ S.card then valOf f S
               else if S.card = 1 then
                 ∑ j ∈ S, (a - ∑ T ∈ (nonSingletonSubsets n).filter (fun T => j ∈ T), valOf f T)
               else 0) =
            ∑ S ∈ (nonSingletonSubsets n).filter (fun S => i ∈ S), valOf f S := by
          refine sum_congr rfl (fun S hS => ?_)
          have h2 : 2 ≤ S.card := (mem_filter.mp (mem_filter.mp hS).1).2
          rw [if_pos h2]
        rw [hrest]
        simp only [card_singleton, show ¬ (2 ≤ 1) by omega, ↓reduceIte, sum_singleton]
        omega⟩
  have hinj : Function.Injective toVec := by
    intro f₁ f₂ hEq
    funext ⟨S, hS⟩
    have h2 : 2 ≤ S.card := (mem_filter.mp hS).2
    have hv := congrFun (congrArg Subtype.val hEq) S
    simp only [toVec, if_pos h2, valOf, dif_pos h2] at hv
    exact Fin.ext hv
  have hle := Nat.card_le_card_of_injective toVec hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    card_nonSingletonSubsets] at hle
  exact hle

private lemma two_pow_sub_gt_succ {n : ℕ} (hn : 4 ≤ n) : n + 2 ≤ 2 ^ n - n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

theorem conjecture_1_disproved {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ P : Polynomial ℝ, P.natDegree ≤ n + 1 ∧
        ∀ a : ℕ, (Nat.card (ProperVec n a) : ℝ) = P.eval (a : ℝ) := by
  rintro ⟨P, hdeg, heval⟩
  let B : ℝ := ∑ i ∈ range (P.natDegree + 1), |P.coeff i|
  have hB_nn : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  have hP_le : ∀ a : ℕ, 1 ≤ a → P.eval (a : ℝ) ≤ (B + 1) * (a : ℝ) ^ (n + 1) := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    rw [Polynomial.eval_eq_sum_range]
    calc
      ∑ i ∈ range (P.natDegree + 1), P.coeff i * (a : ℝ) ^ i
          ≤ ∑ i ∈ range (P.natDegree + 1), |P.coeff i| * (a : ℝ) ^ (n + 1) := by
            refine sum_le_sum (fun i hi => ?_)
            have hi_le : i ≤ n + 1 := by
              have := mem_range.mp hi
              omega
            have hpow_le : (a : ℝ) ^ i ≤ (a : ℝ) ^ (n + 1) :=
              pow_le_pow_right₀ ha1 hi_le
            have h1 : P.coeff i * (a : ℝ) ^ i ≤ |P.coeff i| * (a : ℝ) ^ i :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
            have h2 : |P.coeff i| * (a : ℝ) ^ i ≤ |P.coeff i| * (a : ℝ) ^ (n + 1) :=
              mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
            exact h1.trans h2
      _ = B * (a : ℝ) ^ (n + 1) := by rw [← sum_mul]
      _ ≤ (B + 1) * (a : ℝ) ^ (n + 1) := by
            have : (0 : ℝ) ≤ (a : ℝ) ^ (n + 1) := pow_nonneg (by linarith) _
            nlinarith
  set D : ℕ := 2 ^ (n - 1) - 1
  have hD_pos : 1 ≤ D := by
    have : 2 ≤ 2 ^ (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) h1
    omega
  obtain ⟨K, hK⟩ := exists_nat_gt ((B + 1) * (D : ℝ) ^ (n + 1))
  let t : ℕ := max K 1
  let a : ℕ := t * D
  have ha_pos : 1 ≤ a := by
    have ht : 1 ≤ t := le_max_right K 1
    exact Nat.mul_le_mul ht hD_pos
  have ha_div : a / D = t := Nat.mul_div_cancel t (by omega)
  have hlb_nat : (t + 1) ^ (n + 2) ≤ Nat.card (ProperVec n a) := by
    have h1 := properVec_card_lower_bound (n := n) a
    rw [ha_div] at h1
    have hexp : n + 2 ≤ 2 ^ n - n - 1 := two_pow_sub_gt_succ hn
    have hbase : 1 ≤ t + 1 := by omega
    exact (Nat.pow_le_pow_right hbase hexp).trans h1
  have hlb : ((t + 1 : ℕ) : ℝ) ^ (n + 2) ≤ P.eval (a : ℝ) := by
    rw [← heval a]
    exact_mod_cast hlb_nat
  have hub : P.eval (a : ℝ) ≤ (B + 1) * ((t : ℝ) * (D : ℝ)) ^ (n + 1) := by
    have h := hP_le a ha_pos
    simpa [a, Nat.cast_mul] using h
  have hstrict : (B + 1) * ((t : ℝ) * (D : ℝ)) ^ (n + 1) < ((t + 1 : ℕ) : ℝ) ^ (n + 2) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : 1 ≤ t := le_max_right K 1
      exact_mod_cast (by omega : 0 < t)
    have ht_gt : (B + 1) * (D : ℝ) ^ (n + 1) < (t : ℝ) := by
      have hKt : (K : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_left K 1
      linarith
    have h1 : (B + 1) * ((t : ℝ) * (D : ℝ)) ^ (n + 1) =
        ((B + 1) * (D : ℝ) ^ (n + 1)) * (t : ℝ) ^ (n + 1) := by
      rw [mul_pow]; ring
    have h2 : ((B + 1) * (D : ℝ) ^ (n + 1)) * (t : ℝ) ^ (n + 1) <
        (t : ℝ) * (t : ℝ) ^ (n + 1) :=
      mul_lt_mul_of_pos_right ht_gt (pow_pos ht_pos _)
    have h3 : (t : ℝ) * (t : ℝ) ^ (n + 1) = (t : ℝ) ^ (n + 2) := by ring
    have h4 : (t : ℝ) ^ (n + 2) ≤ ((t + 1 : ℕ) : ℝ) ^ (n + 2) := by
      refine pow_le_pow_left₀ (le_of_lt ht_pos) ?_ _
      push_cast
      linarith
    linarith
  linarith

end GodinGrisotTogniSep
