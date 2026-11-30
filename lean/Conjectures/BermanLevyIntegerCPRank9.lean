import Mathlib

/-!
# Berman–Levy Conjectures 5.1, 5.2, 5.3: the integer cp-rank of a 2 × 2 matrix is at most 9

A. Berman and E. Levy, *11 can be reduced to 10*, Electron. J. Linear Algebra **41** (2025)
588–594 (arXiv:2506.19868), Section 5:

* **Conjecture 5.1.** Every 2 × 2 integer doubly nonnegative matrix `A` is `B * Bᵀ` for a
  nonnegative integer matrix `B` with 9 columns.
* **Conjecture 5.2.** For natural numbers `a > b` there are `u, v ∈ ℕ⁵` with `u·u = a`,
  `u·v = b` and `v·v ≤ b`.
* **Conjecture 5.3.** For natural numbers `a > b` there are `u, v ∈ ℕ⁵` with `v ≤ u`
  (entrywise), `u·u = a` and `u·v = b`.

This answers the question of Laffey and Šmigoc (Spec. Matrices 7 (2019)) whether their bound 11
on the integer cp-rank of 2 × 2 matrices can be lowered: the exact maximum is 9, attained by
`!![8, 1; 1, 8]` (`sharpness_eight_one_eight`).

## Use of Legendre's three-square theorem

Mathlib (v4.33.1 toolchain) has Lagrange's four-square theorem (`Nat.sum_four_squares`) but not
Legendre's three-square theorem (Legendre 1798, Gauss 1801). Its "if" direction is stated below as
the explicit proposition `LegendreThreeSquares` and passed as a hypothesis `hLeg` to the theorems
that use it. Everything else is proved here: the reduction `5.3 ⇒ 5.2 ⇒ 5.1` (Euclid-type descent
plus Lagrange), the sharpness example, and the full covering proof of Conjecture 5.3 from
`LegendreThreeSquares`.

## Proof of Conjecture 5.3 (outline)

By complementation `v ↦ u - v` it suffices to treat `1 ≤ b` and `2 b ≤ a`. For a pair `(t, s)`
with `b = v₁ t + v₂ s`, `v₁ ≤ t`, `v₂ ≤ s` and `t² + s² ≤ a`, the vector `u = (t, s, x, y, z)` works
whenever `a - t² - s² = x² + y² + z²`; by `LegendreThreeSquares` this holds when
`a - t² - s²` lies in a residue class tested by `good` (mod 32).

* `cover_triple`: for the three pairs `(t + 4, t + 5)`, `(t + 2, t + 3)`, `(t, t + 1)` the three
  numbers `a - t² - s²` differ by `8 t + 28` and `16 t + 40`, and one of them is always `good`.
* Write `b = (n + 1) n + k` with `k ≤ 2 n + 1`. For `n ≥ 40` explicit linear witnesses
  (`memR_of`) put `b` in all three pairs of one of two triples, split into ten ranges of `k`
  (`generic`). The case `k = 0` uses `t = n + 1` and Lagrange (`conj53_of_div`).
* For `b ≤ 1639` a certificate table is checked by `decide +kernel` (`table*_ok`).
-/

namespace BermanLevyIntegerCPRank9

open Finset

/-! ## Definitions -/

/-- `!![a, b; b, c]` with `a b c : ℕ` is doubly nonnegative: nonnegative entries (automatic for
`ℕ`) and positive semidefinite, which for a 2 × 2 symmetric matrix with nonnegative diagonal is
`b * b ≤ a * c`. -/
def IsDNN2 (a b c : ℕ) : Prop := b * b ≤ a * c

/-- `!![a, b; b, c] = B * Bᵀ` for a nonnegative integer matrix `B` with `r` columns. -/
def HasIntCPFactor2 (a b c r : ℕ) : Prop :=
  ∃ B : Matrix (Fin 2) (Fin r) ℕ, B * B.transpose = !![a, b; b, c]

/-- The statement of Conjecture 5.3 for the pair `(a, b)`. -/
def Conj53 (a b : ℕ) : Prop :=
  ∃ u v : Fin 5 → ℕ, (∑ i, (u i) ^ 2 = a) ∧ (∑ i, u i * v i = b) ∧ (∀ i, v i ≤ u i)

/-- The statement of Conjecture 5.2 for the pair `(a, b)`. -/
def Conj52 (a b : ℕ) : Prop :=
  ∃ u v : Fin 5 → ℕ, (∑ i, (u i) ^ 2 = a) ∧ (∑ i, u i * v i = b) ∧ (∑ i, (v i) ^ 2 ≤ b)

/-- The "if" direction of Legendre's three-square theorem (Legendre 1798, Gauss 1801): a natural
number not of the form `4 ^ e * (8 * k + 7)` is a sum of three squares. This classical theorem is
not in Mathlib; theorems that need it take it as the hypothesis `hLeg`. -/
def LegendreThreeSquares : Prop :=
  ∀ n : ℕ, (∀ e k : ℕ, n ≠ 4 ^ e * (8 * k + 7)) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n

/-! ## Matrix form versus row-vector form -/

/-- The matrix factorisation is equivalent to a pair of row vectors with prescribed Gram
matrix. -/
theorem hasIntCPFactor2_iff (a b c r : ℕ) :
    HasIntCPFactor2 a b c r ↔ ∃ u v : Fin r → ℕ,
      (∑ i, (u i) ^ 2 = a) ∧ (∑ i, u i * v i = b) ∧ (∑ i, (v i) ^ 2 = c) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B 0, B 1, ?_, ?_, ?_⟩
    · have h := congrFun (congrFun hB 0) 0
      simp [Matrix.mul_apply, sq] at h ⊢
      exact h
    · have h := congrFun (congrFun hB 0) 1
      simp [Matrix.mul_apply] at h
      exact h
    · have h := congrFun (congrFun hB 1) 1
      simp [Matrix.mul_apply, sq] at h ⊢
      exact h
  · rintro ⟨u, v, rfl, rfl, rfl⟩
    refine ⟨Matrix.of ![u, v], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, sq, mul_comm]

/-! ## Conjecture 5.3 implies Conjecture 5.2 -/

theorem conj53_implies_conj52 (a b : ℕ) : Conj53 a b → Conj52 a b := by
  rintro ⟨u, v, hu, huv, hle⟩
  refine ⟨u, v, hu, huv, ?_⟩
  rw [← huv]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact Nat.mul_le_mul_right _ (hle i)

/-! ## Conjecture 5.2 implies Conjecture 5.1 -/

/-- Row-vector form of `HasIntCPFactor2 a b c 9`. -/
def Vec9 (a b c : ℕ) : Prop :=
  ∃ u v : Fin 9 → ℕ, (∑ i, (u i) ^ 2 = a) ∧ (∑ i, u i * v i = b) ∧ (∑ i, (v i) ^ 2 = c)

theorem vec9_swap {a b c : ℕ} : Vec9 a b c → Vec9 c b a := by
  rintro ⟨u, v, hu, huv, hv⟩
  exact ⟨v, u, hv, by rw [← huv]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _, hu⟩

/-- Column operation `u ↦ u + v`: `A ↦ L A Lᵀ` with `L = !![1, 1; 0, 1]`. -/
theorem vec9_upper {a b c : ℕ} : Vec9 a b c → Vec9 (a + 2 * b + c) (b + c) c := by
  rintro ⟨u, v, hu, huv, hv⟩
  refine ⟨u + v, v, ?_, ?_, hv⟩
  · have h : ∑ i, ((u + v) i) ^ 2 = ∑ i, (u i) ^ 2 + 2 * ∑ i, u i * v i + ∑ i, (v i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    rw [h, hu, huv, hv]
  · have h : ∑ i, (u + v) i * v i = ∑ i, u i * v i + ∑ i, (v i) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    rw [h, huv, hv]

theorem vec9_zero (a c : ℕ) : Vec9 a 0 c := by
  obtain ⟨x1, x2, x3, x4, hx⟩ := Nat.sum_four_squares a
  obtain ⟨y1, y2, y3, y4, hy⟩ := Nat.sum_four_squares c
  refine ⟨![x1, x2, x3, x4, 0, 0, 0, 0, 0], ![0, 0, 0, 0, y1, y2, y3, y4, 0], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]; omega

theorem vec9_diag (a : ℕ) : Vec9 a a a := by
  obtain ⟨x1, x2, x3, x4, hx⟩ := Nat.sum_four_squares a
  refine ⟨![x1, x2, x3, x4, 0, 0, 0, 0, 0], ![x1, x2, x3, x4, 0, 0, 0, 0, 0], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.sum_univ_succ]; rw [← hx]; ring
  · simp [Fin.sum_univ_succ]; omega

/-- A Conjecture 5.2 pair for `(a, b)` and Lagrange for the rest of `c` give 9 columns. -/
theorem vec9_of_conj52 {a b c : ℕ} (h : Conj52 a b) (hbc : b ≤ c) : Vec9 a b c := by
  obtain ⟨u, v, hu, huv, hv⟩ := h
  simp only [Fin.sum_univ_five] at hu huv hv
  obtain ⟨w1, w2, w3, w4, hw⟩ :=
    Nat.sum_four_squares (c - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2))
  refine ⟨![u 0, u 1, u 2, u 3, u 4, 0, 0, 0, 0], ![v 0, v 1, v 2, v 3, v 4, w1, w2, w3, w4],
    ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.sum_univ_succ]; omega

/-- Euclid-type descent: Conjecture 5.2 gives a 9-column factor of every 2 × 2 DNN matrix. -/
theorem vec9_of_dnn (h52 : ∀ a b : ℕ, b < a → Conj52 a b) :
    ∀ b a c : ℕ, b * b ≤ a * c → Vec9 a b c := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a c hdnn
  by_cases hba : b ≤ a
  · by_cases hbc : b ≤ c
    · rcases Nat.eq_zero_or_pos b with rfl | hb0
      · exact vec9_zero a c
      rcases lt_or_eq_of_le hba with hlt | heq
      · exact vec9_of_conj52 (h52 a b hlt) hbc
      rcases lt_or_eq_of_le hbc with hlt' | heq'
      · exact vec9_swap (vec9_of_conj52 (h52 c b hlt') hba)
      · subst heq; subst heq'; exact vec9_diag b
    · -- `c < b`: reduce to `!![a + c - 2 b, b - c; b - c, c]`.
      replace hbc := Nat.not_le.1 hbc
      have hc : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0; simp at hdnn; omega
        · exact h0
      have key : 2 * b ≤ a + c := by
        by_contra hk
        replace hk := Nat.not_le.1 hk
        have hk' : (a : ℤ) + c + 1 ≤ 2 * b := by exact_mod_cast hk
        have hd : (b : ℤ) * b ≤ a * c := by exact_mod_cast hdnn
        nlinarith [mul_le_mul_of_nonneg_right hk' (show (0 : ℤ) ≤ c by positivity),
          sq_nonneg ((b : ℤ) - c), (show (0 : ℤ) < c by exact_mod_cast hc)]
      have hd' : (b - c) * (b - c) ≤ (a + c - 2 * b) * c := by
        have hd : (b : ℤ) * b ≤ a * c := by exact_mod_cast hdnn
        zify [hbc.le, key]
        nlinarith
      have h' := vec9_upper (ih (b - c) (by omega) (a + c - 2 * b) c hd')
      have e1 : a + c - 2 * b + 2 * (b - c) + c = a := by omega
      have e2 : b - c + c = b := by omega
      rwa [e1, e2] at h'
  · -- `a < b`: reduce to `!![a, b - a; b - a, a + c - 2 b]`.
    replace hba := Nat.not_le.1 hba
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; simp at hdnn; omega
      · exact h0
    have key : 2 * b ≤ a + c := by
      by_contra hk
      replace hk := Nat.not_le.1 hk
      have hk' : (a : ℤ) + c + 1 ≤ 2 * b := by exact_mod_cast hk
      have hd : (b : ℤ) * b ≤ a * c := by exact_mod_cast hdnn
      nlinarith [mul_le_mul_of_nonneg_left hk' (show (0 : ℤ) ≤ a by positivity),
        sq_nonneg ((b : ℤ) - a), (show (0 : ℤ) < a by exact_mod_cast ha)]
    have hd' : (b - a) * (b - a) ≤ a * (a + c - 2 * b) := by
      have hd : (b : ℤ) * b ≤ a * c := by exact_mod_cast hdnn
      zify [hba.le, key]
      nlinarith
    have h' := vec9_swap (vec9_upper (vec9_swap (ih (b - a) (by omega) a (a + c - 2 * b) hd')))
    have e1 : a + c - 2 * b + 2 * (b - a) + a = c := by omega
    have e2 : b - a + a = b := by omega
    rwa [e1, e2] at h'

theorem conj52_implies_conj51 (h52 : ∀ a b : ℕ, b < a → Conj52 a b) :
    ∀ a b c : ℕ, b * b ≤ a * c → HasIntCPFactor2 a b c 9 := by
  intro a b c h
  rw [hasIntCPFactor2_iff]
  exact vec9_of_dnn h52 b a c h

/-! ## Sharpness: `!![8, 1; 1, 8]` needs 9 columns -/

/-- A sum of squares equal to 7 has at least four nonzero terms. -/
theorem four_le_card_of_sum_sq_eq_seven {ι : Type*} (S : Finset ι) (w : ι → ℕ)
    (h : ∑ i ∈ S, (w i) ^ 2 = 7) : 4 ≤ (S.filter fun i => w i ≠ 0).card := by
  have hb : ∀ i ∈ S, (w i) ^ 2 ≤ 7 := fun i hi =>
    (Finset.single_le_sum (f := fun j => (w j) ^ 2) (fun j _ => Nat.zero_le _) hi).trans h.le
  have key : ∀ i ∈ S, (w i) ^ 2 =
      (if w i ≠ 0 then 1 else 0) + 3 * (if w i = 2 then 1 else 0) := by
    intro i hi
    have h7 := hb i hi
    have h3 : w i < 3 := by
      by_contra hc
      replace hc := Nat.not_lt.1 hc
      have := Nat.pow_le_pow_left hc 2
      norm_num at this
      omega
    rcases (show w i = 0 ∨ w i = 1 ∨ w i = 2 by omega) with h0 | h0 | h0 <;> simp [h0]
  have hsum : 7 = (S.filter fun i => w i ≠ 0).card + 3 * (S.filter fun i => w i = 2).card := by
    rw [Finset.card_filter, Finset.card_filter, ← h, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl key
  have h2 : 4 * (S.filter fun i => w i = 2).card ≤ 7 := by
    calc 4 * (S.filter fun i => w i = 2).card
        = ∑ _i ∈ S.filter (fun i => w i = 2), 4 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ i ∈ S.filter (fun i => w i = 2), (w i) ^ 2 :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]; norm_num
      _ ≤ ∑ i ∈ S, (w i) ^ 2 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 7 := h
  omega

/-- If `u i * v i = 0` on `S`, the supports of `u` and `v` in `S` are disjoint. -/
theorem card_filter_add_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (u v : ι → ℕ)
    (h : ∀ i ∈ S, u i * v i = 0) :
    (S.filter fun i => u i ≠ 0).card + (S.filter fun i => v i ≠ 0).card ≤ S.card := by
  have hd : Disjoint (S.filter fun i => u i ≠ 0) (S.filter fun i => v i ≠ 0) :=
    Finset.disjoint_filter.2 fun i hi hu hv => mul_ne_zero hu hv (h i hi)
  have h1 := Finset.card_union_add_card_inter (S.filter fun i => u i ≠ 0)
    (S.filter fun i => v i ≠ 0)
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.card_empty, add_zero] at h1
  rw [← h1]
  exact Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))

theorem not_hasIntCPFactor2_eight_one_eight_eight : ¬ HasIntCPFactor2 8 1 8 8 := by
  rw [hasIntCPFactor2_iff]
  rintro ⟨u, v, hu, huv, hv⟩
  obtain ⟨i0, -, hi0⟩ : ∃ i0 ∈ (univ : Finset (Fin 8)), u i0 * v i0 ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ i ∈ (univ : Finset (Fin 8)), u i * v i = 0 := fun i hi => by
      by_contra h0
      exact hcon ⟨i, hi, h0⟩
    rw [Finset.sum_eq_zero hcon'] at huv
    exact absurd huv (by norm_num)
  have hsplit := Finset.add_sum_erase univ (fun i => u i * v i) (mem_univ i0)
  beta_reduce at hsplit
  rw [huv] at hsplit
  have hone : u i0 * v i0 = 1 := by omega
  have hrest : ∑ i ∈ univ.erase i0, u i * v i = 0 := by omega
  have hzero : ∀ i ∈ univ.erase i0, u i * v i = 0 := Finset.sum_eq_zero_iff.1 hrest
  obtain ⟨hu1, hv1⟩ := mul_eq_one.1 hone
  have hu7 : ∑ i ∈ univ.erase i0, (u i) ^ 2 = 7 := by
    have := Finset.add_sum_erase univ (fun i => (u i) ^ 2) (mem_univ i0)
    simp only [hu1, one_pow] at this
    omega
  have hv7 : ∑ i ∈ univ.erase i0, (v i) ^ 2 = 7 := by
    have := Finset.add_sum_erase univ (fun i => (v i) ^ 2) (mem_univ i0)
    simp only [hv1, one_pow] at this
    omega
  have hA := four_le_card_of_sum_sq_eq_seven (univ.erase i0) u hu7
  have hB := four_le_card_of_sum_sq_eq_seven (univ.erase i0) v hv7
  have hC := card_filter_add_le (univ.erase i0) u v hzero
  have hS : (univ.erase i0).card = 7 := by simp
  omega

theorem hasIntCPFactor2_eight_one_eight_nine : HasIntCPFactor2 8 1 8 9 := by
  rw [hasIntCPFactor2_iff]
  refine ⟨![1, 2, 1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 2, 1, 1, 1], ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_succ]

/-- The integer cp-rank of `!![8, 1; 1, 8]` is exactly 9. -/
theorem sharpness_eight_one_eight : ¬ HasIntCPFactor2 8 1 8 8 ∧ HasIntCPFactor2 8 1 8 9 :=
  ⟨not_hasIntCPFactor2_eight_one_eight_eight, hasIntCPFactor2_eight_one_eight_nine⟩

/-! ## Residues mod 32 that are sums of three squares -/

/-- `x mod 32` is a class whose members are never of the form `4 ^ e * (8 k + 7)`. -/
def good (x : ℕ) : Bool :=
  x % 8 == 1 || x % 8 == 2 || x % 8 == 3 || x % 8 == 5 || x % 8 == 6 ||
    x % 32 == 4 || x % 32 == 8 || x % 32 == 12 || x % 32 == 20 || x % 32 == 24

theorem good_mod (x : ℕ) : good x = good (x % 32) := by
  unfold good
  rw [Nat.mod_mod_of_dvd x (by norm_num : 8 ∣ 32), Nat.mod_mod]

theorem good_congr {x y : ℕ} (h : x % 32 = y % 32) : good x = good y := by
  rw [good_mod x, good_mod y, h]

theorem not_form_of_good {x : ℕ} (h : good x = true) : ∀ e k : ℕ, x ≠ 4 ^ e * (8 * k + 7) := by
  simp only [good, Bool.or_eq_true, beq_iff_eq] at h
  intro e k hx
  rcases e with _ | _ | e
  · simp at hx; omega
  · simp at hx; omega
  · have h16 : x = 16 * (4 ^ e * (8 * k + 7)) := by rw [hx]; ring
    generalize 4 ^ e * (8 * k + 7) = m at h16
    omega

theorem three_sq_of_good (hLeg : LegendreThreeSquares) {x : ℕ} (h : good x = true) :
    ∃ p q r : ℕ, p ^ 2 + q ^ 2 + r ^ 2 = x :=
  hLeg x (not_form_of_good h)

/-- For any `N` and `t`, one of `N`, `N + (8 t + 28)`, `N + (16 t + 40)` is `good`. -/
theorem cover_triple (N t : ℕ) :
    good N = true ∨ good (N + (8 * t + 28)) = true ∨ good (N + (16 * t + 40)) = true := by
  have key : ∀ x < 32, ∀ y < 4, good x = true ∨ good (x + (8 * y + 28)) = true ∨
      good (x + (16 * y + 40)) = true := by decide +kernel
  rcases key (N % 32) (Nat.mod_lt _ (by norm_num)) (t % 4) (Nat.mod_lt _ (by norm_num))
    with h | h | h
  · exact Or.inl ((good_congr (by omega)).trans h)
  · exact Or.inr (Or.inl ((good_congr (by omega)).trans h))
  · exact Or.inr (Or.inr ((good_congr (by omega)).trans h))

/-! ## Building blocks for Conjecture 5.3 -/

/-- `b = v₁ t + v₂ s` with `0 ≤ v₁ ≤ t`, `0 ≤ v₂ ≤ s`. -/
def MemR (t s b : ℕ) : Prop := ∃ v1 v2 : ℕ, v1 ≤ t ∧ v2 ≤ s ∧ v1 * t + v2 * s = b

theorem conj53_of_pair (hLeg : LegendreThreeSquares) {a b t s v1 v2 : ℕ} (h1 : v1 ≤ t)
    (h2 : v2 ≤ s) (hb : v1 * t + v2 * s = b) (hT : t * t + s * s ≤ a)
    (hg : good (a - (t * t + s * s)) = true) : Conj53 a b := by
  obtain ⟨x, y, z, hxyz⟩ := three_sq_of_good hLeg hg
  refine ⟨![t, s, x, y, z], ![v1, v2, 0, 0, 0], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_five]
    have e : t ^ 2 + s ^ 2 = t * t + s * s := by ring
    omega
  · simp [Fin.sum_univ_five]
    linarith
  · intro i; fin_cases i <;> simp [h1, h2]

/-- Divisor option: `b = c t` with `c ≤ t` and `t² ≤ a`, using Lagrange for `a - t²`. -/
theorem conj53_of_div {a b t c : ℕ} (hc : c ≤ t) (hb : c * t = b) (hT : t * t ≤ a) :
    Conj53 a b := by
  obtain ⟨p, q, r, w, h⟩ := Nat.sum_four_squares (a - t * t)
  refine ⟨![t, p, q, r, w], ![c, 0, 0, 0, 0], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_five]
    have e : t ^ 2 = t * t := by ring
    omega
  · simp [Fin.sum_univ_five]
    linarith
  · intro i; fin_cases i <;> simp [hc]

theorem conj53_zero (a : ℕ) : Conj53 a 0 :=
  conj53_of_div (t := 0) (c := 0) le_rfl rfl (by simp)

theorem conj53_of_five {a b u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : ℕ}
    (hu : u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 = a)
    (huv : u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 = b)
    (h0 : v0 ≤ u0) (h1 : v1 ≤ u1) (h2 : v2 ≤ u2) (h3 : v3 ≤ u3) (h4 : v4 ≤ u4) :
    Conj53 a b := by
  refine ⟨![u0, u1, u2, u3, u4], ![v0, v1, v2, v3, v4], ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_five]
    linarith
  · simp [Fin.sum_univ_five]
    linarith
  · intro i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

/-- Complementation `v ↦ u - v`. -/
theorem conj53_compl {a b : ℕ} (h : Conj53 a b) : Conj53 a (a - b) := by
  obtain ⟨u, v, hu, huv, hle⟩ := h
  refine ⟨u, fun i => u i - v i, hu, ?_, fun i => Nat.sub_le _ _⟩
  have hs : ∑ i, u i * (u i - v i) + ∑ i, u i * v i = ∑ i, (u i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.mul_add, Nat.sub_add_cancel (hle i), sq]
  show ∑ i, u i * (u i - v i) = a - b
  omega

/-! ## The generic case `b = (n + 1) n + k`, `n ≥ 40` -/

/-- Explicit witness: with `n = t + j` and `b = (n + 1) n + k`, take `v₂ = j (j + 1) + k - e t`
and `v₁ = t + 2 j + 1 + e - v₂`. -/
theorem memR_of (t j e k n b : ℕ) (hn : n = t + j) (hb : b = (n + 1) * n + k)
    (h1 : e * t ≤ j * (j + 1) + k) (h2 : j * (j + 1) + k ≤ e * t + t + 1)
    (h3 : 2 * j + 1 + e + e * t ≤ j * (j + 1) + k) : MemR t (t + 1) b := by
  obtain ⟨w, hw⟩ : ∃ w, w + e * t = j * (j + 1) + k := ⟨_, Nat.sub_add_cancel h1⟩
  obtain ⟨v, hv⟩ : ∃ v, v + w = t + 2 * j + 1 + e :=
    ⟨t + 2 * j + 1 + e - w, Nat.sub_add_cancel (by omega)⟩
  refine ⟨v, w, by omega, by omega, ?_⟩
  subst hn hb
  have hv' : (v : ℤ) + w = t + 2 * j + 1 + e := by exact_mod_cast hv
  have hw' : (w : ℤ) + e * t = j * (j + 1) + k := by exact_mod_cast hw
  have hz : ((v * t + w * (t + 1) : ℕ) : ℤ) = (((t + j + 1) * (t + j) + k : ℕ) : ℤ) := by
    push_cast
    linear_combination (t : ℤ) * hv' + hw'
  exact_mod_cast hz

theorem T_le (t j k n b : ℕ) (hn : n = t + j) (hb : b = (n + 1) * n + k) (h : 1 ≤ j + k) :
    t * t + (t + 1) * (t + 1) ≤ 2 * b := by
  subst hn hb
  nlinarith [Nat.zero_le (t * j), Nat.zero_le (j * j)]

theorem conj53_of_triple (hLeg : LegendreThreeSquares) {a b t : ℕ}
    (hA : MemR (t + 4) (t + 4 + 1) b) (hB : MemR (t + 2) (t + 2 + 1) b) (hC : MemR t (t + 1) b)
    (hT : (t + 4) * (t + 4) + (t + 4 + 1) * (t + 4 + 1) ≤ a) : Conj53 a b := by
  obtain ⟨x1, y1, hx1, hy1, e1⟩ := hA
  obtain ⟨x2, y2, hx2, hy2, e2⟩ := hB
  obtain ⟨x3, y3, hx3, hy3, e3⟩ := hC
  have d1 : (t + 2) * (t + 2) + (t + 2 + 1) * (t + 2 + 1) + (8 * t + 28) =
      (t + 4) * (t + 4) + (t + 4 + 1) * (t + 4 + 1) := by ring
  have d2 : t * t + (t + 1) * (t + 1) + (16 * t + 40) =
      (t + 4) * (t + 4) + (t + 4 + 1) * (t + 4 + 1) := by ring
  rcases cover_triple (a - ((t + 4) * (t + 4) + (t + 4 + 1) * (t + 4 + 1))) t with h | h | h
  · exact conj53_of_pair hLeg hx1 hy1 e1 hT h
  · refine conj53_of_pair hLeg hx2 hy2 e2 (by omega) ?_
    rwa [show a - ((t + 2) * (t + 2) + (t + 2 + 1) * (t + 2 + 1)) =
      a - ((t + 4) * (t + 4) + (t + 4 + 1) * (t + 4 + 1)) + (8 * t + 28) by omega]
  · refine conj53_of_pair hLeg hx3 hy3 e3 (by omega) ?_
    rwa [show a - (t * t + (t + 1) * (t + 1)) =
      a - ((t + 4) * (t + 4) + (t + 4 + 1) * (t + 4 + 1)) + (16 * t + 40) by omega]

/-- Pairs `(t + 4, t + 5)`, `(t + 2, t + 3)`, `(t, t + 1)` with indices `j`, `j + 2`, `j + 4`
(`n = t + 4 + j`) and witness shifts `e0`, `e1`, `e2`. -/
theorem triple_J (hLeg : LegendreThreeSquares) {a b t j e0 e1 e2 k n : ℕ}
    (hn : n = t + 4 + j) (hb : b = (n + 1) * n + k) (ha : 2 * b ≤ a) (hjk : 1 ≤ j + k)
    (h01 : e0 * (t + 4) ≤ j * (j + 1) + k)
    (h02 : j * (j + 1) + k ≤ e0 * (t + 4) + (t + 4) + 1)
    (h03 : 2 * j + 1 + e0 + e0 * (t + 4) ≤ j * (j + 1) + k)
    (h11 : e1 * (t + 2) ≤ (j + 2) * (j + 2 + 1) + k)
    (h12 : (j + 2) * (j + 2 + 1) + k ≤ e1 * (t + 2) + (t + 2) + 1)
    (h13 : 2 * (j + 2) + 1 + e1 + e1 * (t + 2) ≤ (j + 2) * (j + 2 + 1) + k)
    (h21 : e2 * t ≤ (j + 4) * (j + 4 + 1) + k)
    (h22 : (j + 4) * (j + 4 + 1) + k ≤ e2 * t + t + 1)
    (h23 : 2 * (j + 4) + 1 + e2 + e2 * t ≤ (j + 4) * (j + 4 + 1) + k) : Conj53 a b :=
  conj53_of_triple hLeg (memR_of (t + 4) j e0 k n b hn hb h01 h02 h03)
    (memR_of (t + 2) (j + 2) e1 k n b (by omega) hb h11 h12 h13)
    (memR_of t (j + 4) e2 k n b (by omega) hb h21 h22 h23)
    (le_trans (T_le (t + 4) j k n b hn hb hjk) ha)

/-- Conjecture 5.3 for `b = (q + 6) (q + 5) + k`, `1 ≤ k ≤ 2 q + 11`, `q ≥ 35`, `2 b ≤ a`. -/
theorem generic (hLeg : LegendreThreeSquares) {q k a b : ℕ} (hq : 35 ≤ q) (hk1 : 1 ≤ k)
    (hk2 : k ≤ 2 * q + 11) (hb : b = (q + 5 + 1) * (q + 5) + k) (ha : 2 * b ≤ a) :
    Conj53 a b := by
  by_cases z1 : k + 18 ≤ q
  · refine triple_J hLeg (t := q + 1) (j := 0) (e0 := 0) (e1 := 0) (e2 := 0) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  by_cases z2 : k + 10 ≤ q
  · refine triple_J hLeg (t := q) (j := 1) (e0 := 0) (e1 := 0) (e2 := 1) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  by_cases z3 : k + 2 ≤ q
  · refine triple_J hLeg (t := q + 1) (j := 0) (e0 := 0) (e1 := 0) (e2 := 1) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  by_cases z4 : k ≤ q + 2
  · refine triple_J hLeg (t := q) (j := 1) (e0 := 0) (e1 := 1) (e2 := 1) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  by_cases z5 : k ≤ q + 6
  · refine triple_J hLeg (t := q + 1) (j := 0) (e0 := 0) (e1 := 1) (e2 := 1) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  by_cases z6 : k + 17 ≤ 2 * q
  · refine triple_J hLeg (t := q + 1) (j := 0) (e0 := 1) (e1 := 1) (e2 := 1) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  by_cases z7 : k + 8 ≤ 2 * q
  · refine triple_J hLeg (t := q) (j := 1) (e0 := 1) (e1 := 1) (e2 := 2) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  by_cases z8 : k ≤ 2 * q + 1
  · refine triple_J hLeg (t := q + 1) (j := 0) (e0 := 1) (e1 := 1) (e2 := 2) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  by_cases z9 : k ≤ 2 * q + 6
  · refine triple_J hLeg (t := q) (j := 1) (e0 := 1) (e1 := 2) (e2 := 2) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  · refine triple_J hLeg (t := q + 1) (j := 0) (e0 := 1) (e1 := 2) (e2 := 2) (by omega) hb ha
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega

/-! ## Certificates for `1 ≤ b ≤ 1639` -/

/-- A pair `(t, s)` with `b = v1 * t + v2 * s`. -/
structure PW where
  t : ℕ
  s : ℕ
  v1 : ℕ
  v2 : ℕ

/-- An explicit Conjecture 5.3 witness `(u, v)` for the pair `(a, b)`. -/
structure DW where
  a : ℕ
  u0 : ℕ
  u1 : ℕ
  u2 : ℕ
  u3 : ℕ
  u4 : ℕ
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ

/-- `div t`: `t ∣ b`, `b ≤ t²≤ 2 b`. `pairs X ps ds`: the pairs in `ps` (all with
`t² + s² ≤ X`) cover every residue of `a` mod 32, and `ds` handles `2 b ≤ a < X`. -/
inductive Cert where
  | div (t : ℕ)
  | pairs (X : ℕ) (ps : List PW) (ds : List DW)

def pwOK (b X : ℕ) (p : PW) : Bool :=
  decide (p.v1 ≤ p.t) && decide (p.v2 ≤ p.s) && p.v1 * p.t + p.v2 * p.s == b &&
    decide (p.t * p.t + p.s * p.s ≤ X)

def coverOK (ps : List PW) : Bool :=
  (List.range 32).all fun r => ps.any fun p => good (r + 32 - (p.t * p.t + p.s * p.s) % 32)

def dwOK (a b : ℕ) (d : DW) : Bool :=
  d.a == a && d.u0 * d.u0 + d.u1 * d.u1 + d.u2 * d.u2 + d.u3 * d.u3 + d.u4 * d.u4 == a &&
    d.u0 * d.v0 + d.u1 * d.v1 + d.u2 * d.v2 + d.u3 * d.v3 + d.u4 * d.v4 == b &&
    decide (d.v0 ≤ d.u0) && decide (d.v1 ≤ d.u1) && decide (d.v2 ≤ d.u2) &&
    decide (d.v3 ≤ d.u3) && decide (d.v4 ≤ d.u4)

def certOK (b : ℕ) : Cert → Bool
  | .div t => decide (b ≤ t * t) && decide (t * t ≤ 2 * b) && b % t == 0
  | .pairs X ps ds => ps.all (pwOK b X) && coverOK ps &&
      (List.range' (2 * b) (X - 2 * b)).all fun a => ds.any (dwOK a b)

/-- Entry `i` of the list certifies `b = lo + i`. -/
def chunkOK : ℕ → List Cert → Bool
  | _, [] => true
  | b, c :: cs => certOK b c && chunkOK (b + 1) cs

theorem certOK_sound (hLeg : LegendreThreeSquares) {b : ℕ} {c : Cert} (h : certOK b c = true)
    (a : ℕ) (ha : 2 * b ≤ a) : Conj53 a b := by
  cases c with
  | div t =>
    simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact conj53_of_div (t := t) (c := b / t) (Nat.div_le_of_le_mul h1)
      (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h3)) (by omega)
  | pairs X ps ds =>
    simp only [certOK, Bool.and_eq_true] at h
    obtain ⟨⟨hps, hcov⟩, hds⟩ := h
    by_cases hX : X ≤ a
    · have hr := List.all_eq_true.1 hcov (a % 32) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
      obtain ⟨p, hp, hg⟩ := List.any_eq_true.1 hr
      have hpok := List.all_eq_true.1 hps p hp
      simp only [pwOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpok
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpok
      exact conj53_of_pair hLeg h1 h2 h3 (by omega) ((good_congr (by omega)).trans hg)
    · have hmem : a ∈ List.range' (2 * b) (X - 2 * b) := List.mem_range'_1.2 ⟨ha, by omega⟩
      obtain ⟨d, -, hd⟩ := List.any_eq_true.1 (List.all_eq_true.1 hds a hmem)
      simp only [dwOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
      obtain ⟨⟨⟨⟨⟨⟨⟨-, hu⟩, huv⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hd
      exact conj53_of_five hu huv h0 h1 h2 h3 h4

theorem chunkOK_sound (hLeg : LegendreThreeSquares) :
    ∀ (cs : List Cert) (lo : ℕ), chunkOK lo cs = true →
      ∀ b, lo ≤ b → b < lo + cs.length → ∀ a, 2 * b ≤ a → Conj53 a b
  | [], lo, _, b, h1, h2, _, _ => by simp at h2; omega
  | c :: cs, lo, h, b, h1, h2, a, ha => by
    simp only [chunkOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact certOK_sound hLeg h.1 a ha
    · exact chunkOK_sound hLeg cs (lo + 1) h.2 b h1' (by simp at h2; omega) a ha


/-- Certificates for `b = 1, ..., 120`. -/
def table1 : List Cert := [
  .div 1,
  .div 2,
  .pairs 10 [⟨1, 2, 1, 1⟩, ⟨0, 3, 0, 1⟩, ⟨1, 3, 0, 1⟩] [⟨6, 2, 1, 1, 0, 0, 1, 0, 1, 0, 0⟩, ⟨7, 2, 1, 1, 1, 0, 0, 1, 1, 1, 0⟩, ⟨8, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1⟩, ⟨9, 3, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩],
  .div 2,
  .pairs 17 [⟨1, 2, 1, 2⟩, ⟨1, 4, 1, 1⟩, ⟨2, 3, 1, 1⟩] [⟨10, 2, 2, 1, 1, 0, 0, 2, 0, 1, 0⟩, ⟨11, 3, 1, 1, 0, 0, 1, 1, 1, 0, 0⟩, ⟨12, 3, 1, 1, 1, 0, 1, 0, 1, 1, 0⟩, ⟨13, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨14, 3, 2, 1, 0, 0, 0, 2, 1, 0, 0⟩, ⟨15, 3, 2, 1, 1, 0, 0, 2, 0, 1, 0⟩, ⟨16, 3, 2, 1, 1, 1, 0, 1, 1, 1, 1⟩],
  .div 3,
  .pairs 29 [⟨1, 3, 1, 2⟩, ⟨2, 3, 2, 1⟩, ⟨2, 5, 1, 1⟩] [⟨14, 3, 2, 1, 0, 0, 1, 2, 0, 0, 0⟩, ⟨15, 3, 2, 1, 1, 0, 1, 1, 1, 1, 0⟩, ⟨16, 3, 2, 1, 1, 1, 0, 2, 1, 1, 1⟩, ⟨17, 3, 2, 2, 0, 0, 1, 0, 2, 0, 0⟩, ⟨18, 3, 2, 2, 1, 0, 0, 1, 2, 1, 0⟩, ⟨19, 4, 1, 1, 1, 0, 1, 1, 1, 1, 0⟩, ⟨20, 4, 1, 1, 1, 1, 1, 0, 1, 1, 1⟩, ⟨21, 4, 2, 1, 0, 0, 1, 1, 1, 0, 0⟩, ⟨22, 4, 2, 1, 1, 0, 1, 1, 0, 1, 0⟩, ⟨23, 4, 2, 1, 1, 1, 0, 2, 1, 1, 1⟩, ⟨24, 3, 3, 2, 1, 1, 0, 1, 1, 1, 1⟩, ⟨25, 4, 3, 0, 0, 0, 1, 1, 0, 0, 0⟩, ⟨26, 4, 3, 1, 0, 0, 0, 2, 1, 0, 0⟩, ⟨27, 5, 1, 1, 0, 0, 1, 1, 1, 0, 0⟩, ⟨28, 5, 1, 1, 1, 0, 1, 0, 1, 1, 0⟩],
  .div 4,
  .div 3,
  .pairs 20 [⟨1, 3, 1, 3⟩, ⟨2, 4, 1, 2⟩] [],
  .pairs 53 [⟨2, 3, 1, 3⟩, ⟨3, 4, 1, 2⟩, ⟨2, 7, 2, 1⟩] [⟨22, 4, 2, 1, 1, 0, 2, 1, 0, 1, 0⟩, ⟨23, 4, 2, 1, 1, 1, 1, 2, 1, 1, 1⟩, ⟨24, 3, 3, 2, 1, 1, 0, 2, 2, 0, 1⟩, ⟨25, 4, 3, 0, 0, 0, 2, 1, 0, 0, 0⟩, ⟨26, 5, 1, 0, 0, 0, 2, 1, 0, 0, 0⟩, ⟨27, 5, 1, 1, 0, 0, 2, 0, 1, 0, 0⟩, ⟨28, 5, 1, 1, 1, 0, 2, 0, 0, 1, 0⟩, ⟨29, 5, 1, 1, 1, 1, 2, 0, 0, 0, 1⟩, ⟨30, 5, 2, 1, 0, 0, 2, 0, 1, 0, 0⟩, ⟨31, 5, 2, 1, 1, 0, 1, 2, 1, 1, 0⟩, ⟨32, 5, 2, 1, 1, 1, 1, 2, 0, 1, 1⟩, ⟨33, 5, 2, 2, 0, 0, 1, 1, 2, 0, 0⟩, ⟨34, 5, 3, 0, 0, 0, 1, 2, 0, 0, 0⟩, ⟨35, 5, 3, 1, 0, 0, 1, 2, 0, 0, 0⟩, ⟨36, 5, 3, 1, 1, 0, 0, 3, 1, 1, 0⟩, ⟨37, 5, 3, 1, 1, 1, 0, 3, 0, 1, 1⟩, ⟨38, 5, 3, 2, 0, 0, 0, 3, 1, 0, 0⟩, ⟨39, 5, 3, 2, 1, 0, 0, 2, 2, 1, 0⟩, ⟨40, 5, 3, 2, 1, 1, 0, 2, 2, 0, 1⟩, ⟨41, 6, 2, 1, 0, 0, 1, 2, 1, 0, 0⟩, ⟨42, 6, 2, 1, 1, 0, 1, 2, 0, 1, 0⟩, ⟨43, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1⟩, ⟨44, 5, 4, 1, 1, 1, 0, 2, 1, 1, 1⟩, ⟨45, 6, 2, 2, 1, 0, 1, 0, 2, 1, 0⟩, ⟨46, 6, 2, 2, 1, 1, 1, 0, 2, 0, 1⟩, ⟨47, 6, 3, 1, 1, 0, 0, 3, 1, 1, 0⟩, ⟨48, 6, 3, 1, 1, 1, 0, 3, 0, 1, 1⟩, ⟨49, 6, 3, 2, 0, 0, 0, 3, 1, 0, 0⟩, ⟨50, 6, 3, 2, 1, 0, 0, 2, 2, 1, 0⟩, ⟨51, 6, 3, 2, 1, 1, 0, 2, 2, 0, 1⟩, ⟨52, 5, 5, 1, 1, 0, 0, 2, 0, 1, 0⟩],
  .div 4,
  .pairs 26 [⟨2, 3, 2, 3⟩, ⟨1, 4, 1, 3⟩, ⟨3, 4, 3, 1⟩] [],
  .pairs 29 [⟨2, 4, 1, 3⟩, ⟨3, 4, 2, 2⟩, ⟨2, 5, 2, 2⟩] [⟨28, 4, 3, 1, 1, 1, 1, 3, 0, 0, 1⟩],
  .div 5,
  .div 4,
  .pairs 34 [⟨1, 4, 1, 4⟩, ⟨2, 5, 1, 3⟩, ⟨3, 4, 3, 2⟩] [],
  .div 6,
  .pairs 38 [⟨3, 4, 1, 4⟩, ⟨2, 5, 2, 3⟩, ⟨1, 6, 1, 3⟩] [],
  .div 5,
  .pairs 49 [⟨3, 4, 3, 3⟩, ⟨3, 6, 3, 2⟩, ⟨0, 7, 0, 3⟩] [⟨42, 6, 2, 1, 1, 0, 3, 1, 0, 1, 0⟩, ⟨43, 6, 2, 1, 1, 1, 3, 0, 1, 1, 1⟩, ⟨44, 5, 4, 1, 1, 1, 1, 4, 0, 0, 0⟩, ⟨45, 6, 3, 0, 0, 0, 2, 3, 0, 0, 0⟩, ⟨46, 6, 3, 1, 0, 0, 2, 3, 0, 0, 0⟩, ⟨47, 6, 3, 1, 1, 0, 2, 3, 0, 0, 0⟩, ⟨48, 6, 3, 1, 1, 1, 2, 2, 1, 1, 1⟩],
  .pairs 44 [⟨3, 4, 2, 4⟩, ⟨2, 5, 1, 4⟩, ⟨2, 6, 2, 3⟩] [],
  .pairs 53 [⟨3, 5, 1, 4⟩, ⟨2, 7, 1, 3⟩, ⟨4, 5, 2, 3⟩] [⟨46, 6, 2, 2, 1, 1, 3, 0, 2, 0, 1⟩, ⟨47, 6, 3, 1, 1, 0, 2, 3, 1, 1, 0⟩, ⟨48, 6, 3, 1, 1, 1, 2, 3, 0, 1, 1⟩, ⟨49, 6, 3, 2, 0, 0, 2, 3, 1, 0, 0⟩, ⟨50, 6, 3, 2, 1, 0, 2, 2, 2, 1, 0⟩, ⟨51, 7, 1, 1, 0, 0, 3, 1, 1, 0, 0⟩, ⟨52, 7, 1, 1, 1, 0, 3, 0, 1, 1, 0⟩],
  .div 6,
  .div 5,
  .pairs 52 [⟨1, 5, 1, 5⟩, ⟨2, 6, 1, 4⟩] [],
  .pairs 54 [⟨2, 5, 1, 5⟩, ⟨4, 5, 3, 3⟩, ⟨3, 6, 3, 3⟩] [],
  .div 7,
  .pairs 65 [⟨2, 5, 2, 5⟩, ⟨3, 5, 3, 4⟩, ⟨4, 7, 2, 3⟩] [⟨58, 7, 2, 2, 1, 0, 3, 2, 2, 0, 0⟩, ⟨59, 7, 3, 1, 0, 0, 4, 0, 1, 0, 0⟩, ⟨60, 7, 3, 1, 1, 0, 3, 2, 1, 1, 0⟩, ⟨61, 7, 3, 1, 1, 1, 3, 2, 0, 1, 1⟩, ⟨62, 7, 3, 2, 0, 0, 3, 2, 1, 0, 0⟩, ⟨63, 7, 3, 2, 1, 0, 3, 1, 2, 1, 0⟩, ⟨64, 7, 3, 2, 1, 1, 2, 3, 2, 1, 1⟩],
  .div 6,
  .pairs 62 [⟨3, 5, 2, 5⟩, ⟨1, 6, 1, 5⟩, ⟨4, 5, 4, 3⟩] [],
  .div 8,
  .pairs 66 [⟨4, 5, 2, 5⟩, ⟨3, 6, 3, 4⟩, ⟨5, 6, 3, 3⟩] [],
  .pairs 68 [⟨3, 5, 3, 5⟩, ⟨2, 6, 2, 5⟩] [],
  .div 7,
  .div 6,
  .pairs 74 [⟨4, 5, 3, 5⟩, ⟨1, 6, 1, 6⟩, ⟨5, 6, 5, 2⟩] [],
  .pairs 76 [⟨2, 6, 1, 6⟩, ⟨3, 7, 1, 5⟩] [],
  .pairs 78 [⟨3, 6, 3, 5⟩, ⟨4, 7, 1, 5⟩, ⟨2, 7, 2, 5⟩] [],
  .div 8,
  .pairs 82 [⟨4, 5, 4, 5⟩, ⟨5, 6, 1, 6⟩, ⟨1, 8, 1, 5⟩] [],
  .div 7,
  .pairs 86 [⟨5, 6, 5, 3⟩, ⟨1, 7, 1, 6⟩, ⟨4, 7, 2, 5⟩] [],
  .pairs 88 [⟨4, 6, 2, 6⟩, ⟨3, 7, 3, 5⟩] [],
  .div 9,
  .pairs 92 [⟨4, 6, 4, 5⟩, ⟨5, 7, 5, 3⟩] [],
  .pairs 94 [⟨4, 7, 3, 5⟩, ⟨6, 7, 2, 5⟩, ⟨5, 8, 3, 4⟩] [],
  .div 8,
  .div 7,
  .div 10,
  .pairs 102 [⟨5, 6, 3, 6⟩, ⟨3, 7, 3, 6⟩, ⟨2, 7, 1, 7⟩] [],
  .pairs 104 [⟨4, 6, 4, 6⟩, ⟨3, 7, 1, 7⟩] [],
  .pairs 106 [⟨2, 7, 2, 7⟩, ⟨4, 7, 1, 7⟩, ⟨5, 8, 1, 6⟩] [],
  .div 9,
  .pairs 110 [⟨5, 6, 5, 5⟩, ⟨3, 7, 2, 7⟩, ⟨6, 7, 1, 7⟩] [],
  .div 8,
  .pairs 114 [⟨4, 7, 2, 7⟩, ⟨6, 7, 6, 3⟩, ⟨3, 8, 3, 6⟩] [],
  .pairs 116 [⟨3, 7, 3, 7⟩, ⟨2, 8, 1, 7⟩] [],
  .pairs 118 [⟨5, 7, 2, 7⟩, ⟨6, 7, 4, 5⟩, ⟨3, 8, 1, 7⟩] [],
  .div 10,
  .pairs 122 [⟨5, 6, 5, 6⟩, ⟨4, 7, 3, 7⟩, ⟨6, 7, 2, 7⟩] [],
  .pairs 124 [⟨5, 7, 4, 6⟩, ⟨6, 8, 5, 4⟩] [],
  .div 9,
  .div 8,
  .pairs 130 [⟨4, 7, 4, 7⟩, ⟨6, 7, 5, 5⟩, ⟨3, 8, 3, 7⟩] [],
  .div 11,
  .pairs 134 [⟨5, 7, 5, 6⟩, ⟨6, 7, 3, 7⟩, ⟨3, 8, 1, 8⟩] [],
  .pairs 136 [⟨2, 8, 2, 8⟩, ⟨5, 9, 1, 7⟩] [],
  .pairs 138 [⟨5, 7, 4, 7⟩, ⟨6, 9, 4, 5⟩, ⟨5, 8, 1, 8⟩] [],
  .div 10,
  .pairs 142 [⟨6, 7, 6, 5⟩, ⟨5, 8, 3, 7⟩, ⟨7, 8, 1, 8⟩] [],
  .div 9,
  .pairs 146 [⟨6, 7, 4, 7⟩, ⟨3, 8, 3, 8⟩, ⟨5, 8, 5, 6⟩] [],
  .pairs 148 [⟨5, 7, 5, 7⟩, ⟨6, 8, 3, 7⟩] [],
  .pairs 150 [⟨7, 8, 5, 5⟩, ⟨6, 9, 5, 5⟩, ⟨5, 10, 5, 5⟩] [],
  .pairs 152 [⟨4, 8, 3, 8⟩, ⟨7, 9, 7, 3⟩] [],
  .div 11,
  .pairs 156 [⟨6, 7, 6, 6⟩, ⟨7, 8, 2, 8⟩, ⟨6, 8, 5, 6⟩] [],
  .pairs 158 [⟨6, 7, 5, 7⟩, ⟨5, 8, 3, 8⟩, ⟨4, 9, 4, 7⟩] [],
  .div 10,
  .div 9,
  .pairs 164 [⟨6, 8, 3, 8⟩, ⟨1, 9, 1, 9⟩] [],
  .pairs 166 [⟨7, 8, 5, 6⟩, ⟨2, 9, 1, 9⟩, ⟨3, 10, 1, 8⟩] [],
  .div 12,
  .pairs 170 [⟨6, 7, 6, 7⟩, ⟨7, 8, 3, 8⟩, ⟨5, 10, 5, 6⟩] [],
  .pairs 172 [⟨6, 8, 5, 7⟩, ⟨5, 9, 1, 9⟩] [],
  .pairs 174 [⟨3, 9, 2, 9⟩, ⟨6, 9, 4, 7⟩, ⟨3, 12, 1, 7⟩] [],
  .div 11,
  .pairs 178 [⟨5, 8, 5, 8⟩, ⟨3, 10, 3, 8⟩, ⟨7, 8, 7, 5⟩] [],
  .div 10,
  .div 13,
  .pairs 184 [⟨6, 8, 6, 7⟩, ⟨5, 9, 4, 8⟩] [],
  .pairs 186 [⟨4, 9, 3, 9⟩, ⟨6, 9, 5, 7⟩, ⟨3, 10, 1, 9⟩] [],
  .pairs 188 [⟨6, 8, 5, 8⟩, ⟨7, 9, 7, 5⟩] [],
  .pairs 190 [⟨7, 9, 2, 9⟩, ⟨5, 10, 5, 7⟩, ⟨8, 9, 4, 7⟩] [],
  .div 12,
  .pairs 194 [⟨7, 8, 7, 6⟩, ⟨7, 10, 1, 9⟩, ⟨8, 11, 8, 3⟩] [],
  .div 14,
  .div 11,
  .div 10,
  .pairs 202 [⟨5, 9, 4, 9⟩, ⟨1, 10, 1, 10⟩, ⟨7, 10, 3, 8⟩] [],
  .pairs 204 [⟨6, 9, 5, 8⟩, ⟨7, 9, 3, 9⟩, ⟨2, 10, 1, 10⟩] [],
  .pairs 206 [⟨7, 9, 7, 6⟩, ⟨3, 10, 1, 10⟩, ⟨8, 9, 5, 7⟩] [],
  .div 13,
  .pairs 210 [⟨7, 8, 7, 7⟩, ⟨6, 9, 4, 9⟩, ⟨5, 10, 5, 8⟩] [],
  .pairs 212 [⟨7, 8, 6, 8⟩, ⟨3, 10, 2, 10⟩, ⟨5, 9, 5, 9⟩] [],
  .pairs 214 [⟨7, 9, 5, 8⟩, ⟨7, 10, 1, 10⟩, ⟨4, 11, 2, 9⟩] [],
  .div 12,
  .pairs 218 [⟨7, 9, 4, 9⟩, ⟨3, 10, 3, 10⟩, ⟨8, 9, 8, 5⟩] [],
  .div 11,
  .pairs 222 [⟨6, 9, 5, 9⟩, ⟨8, 9, 6, 7⟩, ⟨4, 11, 3, 9⟩] [],
  .div 14,
  .pairs 226 [⟨7, 8, 7, 8⟩, ⟨9, 10, 7, 5⟩, ⟨6, 11, 6, 7⟩] [],
  .pairs 228 [⟨7, 9, 6, 8⟩, ⟨6, 10, 4, 9⟩] [],
  .pairs 230 [⟨5, 10, 5, 9⟩, ⟨4, 11, 4, 9⟩, ⟨7, 10, 5, 8⟩] [],
  .pairs 232 [⟨7, 9, 5, 9⟩, ⟨4, 10, 4, 10⟩] [],
  .div 13,
  .pairs 236 [⟨8, 9, 8, 6⟩, ⟨7, 10, 4, 9⟩, ⟨6, 10, 3, 10⟩] [],
  .pairs 238 [⟨8, 9, 7, 7⟩, ⟨7, 10, 7, 7⟩, ⟨8, 11, 8, 5⟩] [],
  .div 12]

theorem table1_ok : chunkOK 1 table1 = true := by decide +kernel

/-- Certificates for `b = 121, ..., 240`. -/
def table2 : List Cert := [
  .div 11,
  .pairs 244 [⟨7, 10, 6, 8⟩, ⟨1, 11, 1, 11⟩, ⟨8, 10, 4, 9⟩] [],
  .pairs 246 [⟨7, 9, 6, 9⟩, ⟨9, 10, 7, 6⟩, ⟨2, 11, 1, 11⟩] [],
  .pairs 248 [⟨6, 10, 4, 10⟩, ⟨3, 11, 1, 11⟩] [],
  .pairs 250 [⟨5, 10, 5, 10⟩, ⟨4, 11, 1, 11⟩, ⟨7, 10, 5, 9⟩] [],
  .div 14,
  .pairs 254 [⟨8, 9, 8, 7⟩, ⟨9, 10, 3, 10⟩, ⟨6, 11, 1, 11⟩] [],
  .div 16,
  .pairs 258 [⟨8, 9, 6, 9⟩, ⟨7, 10, 7, 8⟩, ⟨4, 11, 2, 11⟩] [],
  .div 13,
  .pairs 262 [⟨9, 10, 9, 5⟩, ⟨5, 11, 2, 11⟩, ⟨8, 11, 4, 9⟩] [],
  .div 12,
  .pairs 266 [⟨9, 10, 7, 7⟩, ⟨4, 11, 3, 11⟩, ⟨6, 11, 2, 11⟩] [],
  .pairs 268 [⟨8, 10, 8, 7⟩, ⟨7, 11, 5, 9⟩] [],
  .div 15,
  .pairs 272 [⟨8, 9, 8, 8⟩, ⟨8, 10, 7, 8⟩, ⟨6, 10, 6, 10⟩] [],
  .pairs 274 [⟨8, 9, 7, 9⟩, ⟨10, 11, 6, 7⟩, ⟨4, 11, 4, 11⟩] [],
  .pairs 276 [⟨8, 10, 6, 9⟩, ⟨7, 11, 4, 10⟩] [],
  .pairs 278 [⟨7, 10, 7, 9⟩, ⟨8, 11, 5, 9⟩, ⟨6, 11, 3, 11⟩] [],
  .div 14,
  .pairs 282 [⟨9, 10, 9, 6⟩, ⟨5, 11, 4, 11⟩, ⟨8, 11, 8, 7⟩] [],
  .pairs 284 [⟨7, 10, 6, 10⟩, ⟨7, 11, 3, 11⟩, ⟨8, 11, 4, 10⟩] [],
  .div 13,
  .div 12,
  .pairs 290 [⟨8, 9, 8, 9⟩, ⟨9, 10, 5, 10⟩, ⟨6, 11, 4, 11⟩] [],
  .pairs 292 [⟨8, 10, 7, 9⟩, ⟨5, 11, 5, 11⟩] [],
  .pairs 294 [⟨8, 11, 6, 9⟩, ⟨10, 11, 7, 7⟩, ⟨9, 12, 7, 7⟩] [],
  .pairs 296 [⟨8, 10, 6, 10⟩, ⟨7, 11, 7, 9⟩] [],
  .pairs 298 [⟨7, 10, 7, 10⟩, ⟨7, 11, 4, 11⟩, ⟨10, 11, 5, 9⟩] [],
  .div 15,
  .pairs 302 [⟨9, 10, 9, 7⟩, ⟨9, 11, 7, 8⟩, ⟨6, 11, 5, 11⟩] [],
  .pairs 304 [⟨9, 10, 8, 8⟩, ⟨7, 11, 6, 10⟩, ⟨8, 11, 8, 8⟩] [],
  .div 17,
  .div 14,
  .pairs 310 [⟨8, 11, 7, 9⟩, ⟨10, 11, 10, 5⟩, ⟨7, 12, 5, 10⟩] [],
  .div 13,
  .pairs 314 [⟨6, 11, 6, 11⟩, ⟨9, 11, 4, 11⟩, ⟨7, 12, 7, 9⟩] [],
  .pairs 316 [⟨8, 11, 6, 10⟩, ⟨10, 11, 7, 8⟩, ⟨7, 12, 2, 12⟩] [],
  .pairs 318 [⟨7, 11, 7, 10⟩, ⟨10, 11, 6, 9⟩, ⟨9, 12, 7, 8⟩] [],
  .div 16,
  .pairs 322 [⟨9, 10, 9, 8⟩, ⟨8, 11, 5, 11⟩, ⟨10, 11, 4, 11⟩] [],
  .div 18,
  .pairs 326 [⟨9, 10, 7, 10⟩, ⟨7, 11, 6, 11⟩, ⟨8, 11, 8, 9⟩] [],
  .pairs 328 [⟨8, 10, 8, 10⟩, ⟨9, 11, 6, 10⟩] [],
  .div 15,
  .pairs 332 [⟨8, 11, 7, 10⟩, ⟨10, 11, 10, 6⟩, ⟨10, 12, 7, 8⟩] [],
  .pairs 334 [⟨10, 11, 9, 7⟩, ⟨7, 12, 5, 11⟩, ⟨8, 13, 3, 11⟩] [],
  .div 14,
  .div 13,
  .div 17,
  .pairs 342 [⟨9, 10, 9, 9⟩, ⟨9, 11, 8, 9⟩, ⟨10, 11, 5, 11⟩] [],
  .pairs 344 [⟨9, 10, 8, 10⟩, ⟨7, 12, 4, 12⟩, ⟨8, 12, 8, 9⟩] [],
  .pairs 346 [⟨9, 11, 7, 10⟩, ⟨2, 13, 2, 13⟩, ⟨5, 14, 1, 12⟩] [],
  .pairs 348 [⟨8, 11, 8, 10⟩, ⟨6, 12, 5, 12⟩, ⟨5, 13, 1, 13⟩] [],
  .pairs 350 [⟨9, 11, 6, 11⟩, ⟨6, 13, 1, 13⟩, ⟨7, 14, 7, 9⟩] [],
  .div 16,
  .pairs 354 [⟨8, 11, 7, 11⟩, ⟨10, 11, 10, 7⟩, ⟨9, 12, 9, 8⟩] [],
  .pairs 356 [⟨10, 11, 9, 8⟩, ⟨3, 13, 3, 13⟩, ⟨10, 12, 7, 9⟩] [],
  .pairs 358 [⟨10, 11, 8, 9⟩, ⟨7, 12, 5, 12⟩, ⟨5, 13, 2, 13⟩] [],
  .div 15,
  .pairs 362 [⟨9, 10, 9, 10⟩, ⟨7, 12, 7, 11⟩, ⟨10, 11, 6, 11⟩] [],
  .div 14,
  .pairs 366 [⟨9, 12, 7, 10⟩, ⟨10, 13, 4, 11⟩, ⟨11, 12, 9, 7⟩] [],
  .pairs 368 [⟨9, 11, 7, 11⟩, ⟨8, 12, 8, 10⟩] [],
  .pairs 370 [⟨8, 11, 8, 11⟩, ⟨3, 14, 1, 13⟩, ⟨9, 14, 5, 10⟩] [],
  .pairs 372 [⟨7, 12, 6, 12⟩, ⟨10, 12, 9, 8⟩, ⟨6, 13, 5, 12⟩] [],
  .div 17,
  .pairs 376 [⟨10, 11, 10, 8⟩, ⟨8, 12, 7, 11⟩, ⟨10, 12, 8, 9⟩] [],
  .pairs 378 [⟨10, 11, 9, 9⟩, ⟨9, 12, 9, 9⟩, ⟨5, 13, 4, 13⟩] [],
  .div 19,
  .pairs 382 [⟨9, 11, 9, 10⟩, ⟨10, 11, 7, 11⟩, ⟨10, 13, 10, 7⟩] [],
  .div 16,
  .pairs 386 [⟨9, 11, 8, 11⟩, ⟨6, 13, 4, 13⟩, ⟨7, 12, 7, 12⟩] [],
  .pairs 388 [⟨10, 12, 5, 12⟩, ⟨5, 13, 5, 13⟩] [],
  .div 15,
  .div 14,
  .pairs 394 [⟨11, 12, 7, 10⟩, ⟨10, 13, 8, 9⟩, ⟨1, 14, 1, 14⟩] [],
  .div 18,
  .pairs 398 [⟨10, 11, 10, 9⟩, ⟨11, 12, 5, 12⟩, ⟨6, 13, 5, 13⟩] [],
  .div 20,
  .pairs 402 [⟨10, 11, 8, 11⟩, ⟨9, 12, 9, 10⟩, ⟨8, 13, 4, 13⟩] [],
  .pairs 404 [⟨9, 11, 9, 11⟩, ⟨10, 12, 7, 11⟩] [],
  .pairs 406 [⟨10, 13, 6, 11⟩, ⟨11, 13, 9, 8⟩, ⟨7, 14, 7, 11⟩] [],
  .div 17,
  .pairs 410 [⟨11, 12, 11, 7⟩, ⟨6, 13, 6, 13⟩, ⟨9, 14, 1, 14⟩] [],
  .pairs 412 [⟨11, 12, 10, 8⟩, ⟨10, 13, 5, 12⟩, ⟨5, 14, 2, 14⟩] [],
  .pairs 414 [⟨9, 12, 7, 12⟩, ⟨10, 13, 9, 9⟩, ⟨11, 12, 9, 9⟩] [],
  .div 16,
  .div 19,
  .div 15,
  .pairs 422 [⟨10, 11, 9, 11⟩, ⟨7, 13, 6, 13⟩, ⟨13, 14, 13, 3⟩] [],
  .pairs 424 [⟨10, 12, 8, 11⟩, ⟨11, 13, 11, 7⟩] [],
  .pairs 426 [⟨9, 12, 9, 11⟩, ⟨10, 13, 7, 11⟩, ⟨11, 13, 4, 13⟩] [],
  .pairs 428 [⟨10, 12, 7, 12⟩, ⟨9, 13, 5, 13⟩] [],
  .pairs 430 [⟨9, 13, 8, 11⟩, ⟨11, 14, 3, 13⟩, ⟨13, 14, 9, 7⟩] [],
  .div 18,
  .pairs 434 [⟨11, 12, 11, 8⟩, ⟨10, 13, 10, 9⟩, ⟨7, 14, 7, 12⟩] [],
  .pairs 436 [⟨11, 12, 10, 9⟩, ⟨8, 14, 8, 11⟩, ⟨7, 13, 7, 13⟩] [],
  .pairs 438 [⟨11, 12, 9, 10⟩, ⟨10, 13, 5, 13⟩, ⟨11, 14, 11, 7⟩] [],
  .div 20,
  .div 17,
  .pairs 444 [⟨10, 12, 9, 11⟩, ⟨11, 13, 6, 12⟩] [],
  .pairs 446 [⟨9, 13, 6, 13⟩, ⟨10, 13, 8, 11⟩, ⟨9, 14, 3, 14⟩] [],
  .div 16,
  .div 15,
  .pairs 452 [⟨10, 13, 7, 12⟩, ⟨12, 13, 8, 10⟩, ⟨6, 14, 5, 14⟩] [],
  .pairs 454 [⟨11, 13, 10, 9⟩, ⟨9, 14, 5, 13⟩, ⟨12, 13, 7, 11⟩] [],
  .div 19,
  .pairs 458 [⟨11, 12, 11, 9⟩, ⟨10, 13, 6, 13⟩, ⟨11, 14, 3, 14⟩] [],
  .pairs 460 [⟨11, 12, 10, 10⟩, ⟨10, 13, 10, 10⟩, ⟨8, 14, 6, 13⟩] [],
  .div 21,
  .pairs 464 [⟨10, 12, 10, 11⟩, ⟨9, 13, 7, 13⟩] [],
  .pairs 466 [⟨8, 13, 8, 13⟩, ⟨10, 13, 9, 11⟩, ⟨11, 14, 11, 8⟩] [],
  .div 18,
  .pairs 470 [⟨11, 13, 6, 13⟩, ⟨9, 14, 9, 11⟩, ⟨12, 13, 12, 7⟩] [],
  .pairs 472 [⟨10, 13, 8, 12⟩, ⟨12, 13, 11, 8⟩, ⟨8, 14, 5, 14⟩] [],
  .pairs 474 [⟨9, 13, 9, 12⟩, ⟨11, 14, 5, 13⟩, ⟨4, 15, 3, 15⟩] [],
  .div 17,
  .pairs 478 [⟨10, 13, 7, 13⟩, ⟨12, 13, 8, 11⟩, ⟨11, 14, 9, 10⟩] [],
  .div 16]

theorem table2_ok : chunkOK 121 table2 = true := by decide +kernel

/-- Certificates for `b = 241, ..., 360`. -/
def table3 : List Cert := [
  .pairs 482 [⟨11, 12, 11, 10⟩, ⟨9, 14, 5, 14⟩, ⟨9, 13, 8, 13⟩] [],
  .div 22,
  .pairs 486 [⟨11, 12, 9, 12⟩, ⟨10, 13, 10, 11⟩, ⟨6, 15, 3, 15⟩] [],
  .pairs 488 [⟨10, 12, 10, 12⟩, ⟨11, 13, 8, 12⟩] [],
  .pairs 490 [⟨7, 14, 7, 14⟩, ⟨5, 15, 4, 15⟩, ⟨11, 14, 7, 12⟩] [],
  .pairs 492 [⟨10, 13, 9, 12⟩, ⟨11, 13, 7, 13⟩, ⟨8, 14, 8, 13⟩] [],
  .div 19,
  .pairs 496 [⟨12, 13, 12, 8⟩, ⟨11, 14, 6, 13⟩, ⟨10, 14, 8, 12⟩] [],
  .pairs 498 [⟨10, 13, 8, 13⟩, ⟨12, 13, 11, 9⟩, ⟨9, 14, 9, 12⟩] [],
  .pairs 500 [⟨9, 13, 9, 13⟩, ⟨12, 14, 8, 11⟩] [],
  .pairs 502 [⟨11, 13, 11, 10⟩, ⟨11, 14, 5, 14⟩, ⟨8, 15, 7, 13⟩] [],
  .div 18,
  .pairs 506 [⟨11, 12, 11, 11⟩, ⟨11, 14, 9, 11⟩, ⟨13, 14, 13, 6⟩] [],
  .pairs 508 [⟨11, 12, 10, 12⟩, ⟨9, 14, 8, 13⟩, ⟨10, 14, 10, 11⟩] [],
  .div 17,
  .div 16,
  .pairs 514 [⟨11, 13, 8, 13⟩, ⟨13, 14, 9, 10⟩, ⟨8, 15, 4, 15⟩] [],
  .pairs 516 [⟨10, 14, 9, 12⟩, ⟨9, 15, 7, 13⟩] [],
  .pairs 518 [⟨10, 13, 9, 13⟩, ⟨7, 15, 7, 14⟩, ⟨9, 14, 7, 14⟩] [],
  .div 20,
  .pairs 522 [⟨12, 13, 12, 9⟩, ⟨11, 14, 11, 10⟩, ⟨13, 14, 5, 14⟩] [],
  .pairs 524 [⟨12, 13, 11, 10⟩, ⟨11, 14, 6, 14⟩, ⟨10, 14, 8, 13⟩] [],
  .pairs 526 [⟨12, 13, 10, 11⟩, ⟨9, 14, 9, 13⟩, ⟨13, 15, 11, 8⟩] [],
  .div 22,
  .pairs 530 [⟨11, 12, 11, 12⟩, ⟨10, 15, 10, 11⟩, ⟨12, 13, 8, 13⟩] [],
  .div 19,
  .pairs 534 [⟨11, 14, 9, 12⟩, ⟨7, 15, 6, 15⟩, ⟨13, 14, 13, 7⟩] [],
  .pairs 536 [⟨11, 13, 9, 13⟩, ⟨10, 14, 10, 12⟩] [],
  .pairs 538 [⟨10, 13, 10, 13⟩, ⟨11, 15, 4, 15⟩, ⟨9, 16, 5, 14⟩] [],
  .div 18,
  .pairs 542 [⟨13, 14, 9, 11⟩, ⟨11, 15, 11, 10⟩, ⟨14, 15, 14, 5⟩] [],
  .div 17,
  .div 21,
  .pairs 548 [⟨12, 13, 12, 10⟩, ⟨12, 14, 10, 11⟩, ⟨13, 14, 6, 14⟩] [],
  .pairs 550 [⟨12, 13, 11, 11⟩, ⟨11, 14, 11, 11⟩, ⟨10, 15, 8, 13⟩] [],
  .div 23,
  .pairs 554 [⟨11, 13, 11, 12⟩, ⟨9, 14, 9, 14⟩, ⟨12, 13, 9, 13⟩] [],
  .pairs 556 [⟨11, 14, 10, 12⟩, ⟨13, 15, 11, 9⟩, ⟨12, 14, 8, 13⟩] [],
  .pairs 558 [⟨11, 13, 10, 13⟩, ⟨14, 15, 6, 13⟩, ⟨11, 16, 5, 14⟩] [],
  .div 20,
  .pairs 562 [⟨11, 14, 9, 13⟩, ⟨8, 15, 7, 15⟩, ⟨14, 15, 4, 15⟩] [],
  .pairs 564 [⟨10, 14, 10, 13⟩, ⟨9, 15, 8, 14⟩] [],
  .pairs 566 [⟨13, 14, 11, 10⟩, ⟨11, 15, 8, 13⟩, ⟨9, 16, 3, 16⟩] [],
  .pairs 568 [⟨11, 14, 8, 14⟩, ⟨13, 15, 8, 12⟩, ⟨12, 14, 12, 10⟩] [],
  .div 19,
  .div 22,
  .pairs 574 [⟨12, 13, 12, 11⟩, ⟨13, 14, 7, 14⟩, ⟨14, 15, 13, 7⟩] [],
  .div 18,
  .div 17,
  .pairs 580 [⟨11, 13, 11, 13⟩, ⟨12, 14, 9, 13⟩] [],
  .pairs 582 [⟨9, 15, 9, 14⟩, ⟨14, 15, 9, 11⟩, ⟨11, 16, 9, 12⟩] [],
  .pairs 584 [⟨11, 14, 10, 13⟩, ⟨9, 16, 4, 16⟩, ⟨12, 14, 8, 14⟩] [],
  .pairs 586 [⟨13, 15, 11, 10⟩, ⟨14, 15, 7, 13⟩, ⟨13, 16, 9, 11⟩] [],
  .div 21,
  .pairs 590 [⟨11, 14, 9, 14⟩, ⟨13, 15, 10, 11⟩, ⟨13, 14, 13, 9⟩] [],
  .pairs 592 [⟨10, 14, 10, 14⟩, ⟨7, 17, 1, 17⟩] [],
  .pairs 594 [⟨13, 14, 11, 11⟩, ⟨9, 15, 8, 15⟩, ⟨12, 15, 11, 11⟩] [],
  .pairs 596 [⟨12, 14, 12, 11⟩, ⟨11, 15, 8, 14⟩] [],
  .div 23,
  .div 20,
  .pairs 602 [⟨12, 13, 11, 13⟩, ⟨14, 15, 14, 7⟩, ⟨11, 15, 11, 12⟩] [],
  .pairs 604 [⟨12, 14, 10, 13⟩, ⟨11, 15, 7, 15⟩] [],
  .pairs 606 [⟨11, 14, 11, 13⟩, ⟨12, 15, 9, 13⟩, ⟨13, 15, 6, 15⟩] [],
  .div 19,
  .pairs 610 [⟨10, 15, 8, 15⟩, ⟨11, 15, 10, 13⟩, ⟨13, 16, 5, 15⟩] [],
  .div 18,
  .pairs 614 [⟨14, 15, 8, 13⟩, ⟨11, 16, 9, 13⟩, ⟨15, 16, 13, 7⟩] [],
  .div 22,
  .pairs 618 [⟨13, 14, 13, 10⟩, ⟨11, 15, 9, 14⟩, ⟨12, 15, 12, 11⟩] [],
  .pairs 620 [⟨13, 14, 12, 11⟩, ⟨13, 15, 10, 12⟩, ⟨10, 15, 10, 14⟩] [],
  .pairs 622 [⟨13, 14, 11, 12⟩, ⟨11, 16, 5, 16⟩, ⟨15, 16, 9, 11⟩] [],
  .div 24,
  .pairs 626 [⟨12, 13, 12, 13⟩, ⟨13, 14, 9, 14⟩, ⟨15, 16, 7, 13⟩] [],
  .pairs 628 [⟨12, 14, 11, 13⟩, ⟨13, 15, 8, 14⟩] [],
  .div 21,
  .pairs 632 [⟨12, 14, 10, 14⟩, ⟨11, 15, 11, 13⟩] [],
  .pairs 634 [⟨11, 14, 11, 14⟩, ⟨11, 16, 7, 15⟩, ⟨14, 15, 13, 9⟩] [],
  .pairs 636 [⟨12, 15, 9, 14⟩, ⟨14, 15, 12, 10⟩, ⟨11, 16, 10, 13⟩] [],
  .pairs 638 [⟨13, 15, 13, 10⟩, ⟨14, 15, 11, 11⟩, ⟨13, 16, 11, 11⟩] [],
  .div 20,
  .pairs 642 [⟨12, 15, 8, 15⟩, ⟨14, 15, 9, 13⟩, ⟨13, 16, 5, 16⟩] [],
  .div 23,
  .div 19,
  .div 18,
  .div 25,
  .pairs 652 [⟨12, 14, 12, 13⟩, ⟨9, 17, 6, 16⟩] [],
  .pairs 654 [⟨12, 15, 11, 13⟩, ⟨14, 17, 10, 11⟩, ⟨3, 18, 1, 18⟩] [],
  .pairs 656 [⟨12, 14, 11, 14⟩, ⟨13, 17, 3, 17⟩] [],
  .pairs 658 [⟨13, 15, 8, 15⟩, ⟨10, 17, 4, 17⟩, ⟨11, 16, 11, 13⟩] [],
  .div 22,
  .pairs 662 [⟨11, 15, 11, 14⟩, ⟨14, 15, 14, 9⟩, ⟨13, 16, 7, 15⟩] [],
  .pairs 664 [⟨14, 15, 13, 10⟩, ⟨12, 16, 9, 14⟩, ⟨13, 16, 12, 11⟩] [],
  .pairs 666 [⟨12, 15, 9, 15⟩, ⟨14, 15, 12, 11⟩, ⟨11, 16, 7, 16⟩] [],
  .pairs 668 [⟨13, 15, 13, 11⟩, ⟨14, 16, 9, 13⟩] [],
  .pairs 670 [⟨11, 15, 10, 15⟩, ⟨14, 15, 10, 13⟩, ⟨13, 16, 11, 12⟩] [],
  .div 21,
  .pairs 674 [⟨13, 14, 13, 12⟩, ⟨9, 16, 9, 16⟩, ⟨14, 15, 8, 15⟩] [],
  .div 26,
  .pairs 678 [⟨13, 14, 11, 14⟩, ⟨12, 15, 12, 13⟩, ⟨11, 16, 9, 15⟩] [],
  .div 20,
  .pairs 682 [⟨13, 16, 9, 14⟩, ⟨14, 17, 11, 11⟩, ⟨15, 16, 11, 11⟩] [],
  .div 19,
  .pairs 686 [⟨15, 16, 9, 13⟩, ⟨11, 18, 5, 16⟩, ⟨9, 17, 6, 17⟩] [],
  .pairs 688 [⟨11, 16, 8, 16⟩, ⟨14, 16, 12, 11⟩, ⟨9, 17, 8, 16⟩] [],
  .div 23,
  .pairs 692 [⟨11, 15, 11, 15⟩, ⟨10, 16, 9, 16⟩] [],
  .pairs 694 [⟨14, 15, 13, 11⟩, ⟨13, 16, 7, 16⟩, ⟨13, 17, 11, 12⟩] [],
  .pairs 696 [⟨14, 15, 12, 12⟩, ⟨12, 16, 9, 15⟩, ⟨13, 16, 12, 12⟩] [],
  .pairs 698 [⟨13, 15, 13, 12⟩, ⟨14, 15, 11, 13⟩, ⟨5, 18, 5, 18⟩] [],
  .div 25,
  .pairs 702 [⟨13, 14, 13, 13⟩, ⟨13, 15, 12, 13⟩, ⟨14, 15, 9, 15⟩] [],
  .div 22,
  .pairs 706 [⟨13, 15, 11, 14⟩, ⟨14, 17, 7, 15⟩, ⟨13, 18, 5, 16⟩] [],
  .pairs 708 [⟨12, 15, 12, 14⟩, ⟨14, 16, 7, 16⟩, ⟨11, 17, 9, 15⟩] [],
  .pairs 710 [⟨13, 15, 10, 15⟩, ⟨10, 17, 10, 15⟩, ⟨11, 16, 9, 16⟩] [],
  .pairs 712 [⟨10, 16, 10, 16⟩, ⟨13, 17, 13, 11⟩] [],
  .div 21,
  .pairs 716 [⟨14, 16, 13, 11⟩, ⟨15, 17, 8, 14⟩] [],
  .pairs 718 [⟨15, 16, 9, 14⟩, ⟨10, 17, 7, 17⟩, ⟨7, 18, 5, 18⟩] [],
  .div 20]

theorem table3_ok : chunkOK 241 table3 = true := by decide +kernel

/-- Certificates for `b = 361, ..., 480`. -/
def table4 : List Cert := [
  .div 19,
  .pairs 724 [⟨14, 15, 13, 12⟩, ⟨15, 17, 6, 16⟩, ⟨14, 16, 11, 13⟩] [],
  .pairs 726 [⟨14, 15, 12, 13⟩, ⟨12, 17, 9, 15⟩, ⟨13, 18, 3, 18⟩] [],
  .div 26,
  .pairs 730 [⟨13, 14, 13, 14⟩, ⟨11, 17, 10, 15⟩, ⟨14, 15, 10, 15⟩] [],
  .pairs 732 [⟨13, 15, 12, 14⟩, ⟨14, 16, 9, 15⟩] [],
  .pairs 734 [⟨13, 16, 11, 14⟩, ⟨14, 17, 8, 15⟩, ⟨13, 17, 6, 17⟩] [],
  .div 23,
  .pairs 738 [⟨12, 15, 12, 15⟩, ⟨10, 17, 8, 17⟩, ⟨9, 18, 9, 16⟩] [],
  .pairs 740 [⟨13, 16, 10, 15⟩, ⟨14, 17, 7, 16⟩, ⟨15, 16, 14, 10⟩] [],
  .pairs 742 [⟨15, 16, 13, 11⟩, ⟨13, 18, 5, 17⟩, ⟨11, 17, 9, 16⟩] [],
  .pairs 744 [⟨12, 16, 11, 15⟩, ⟨13, 17, 9, 15⟩] [],
  .pairs 746 [⟨13, 16, 9, 16⟩, ⟨14, 17, 6, 17⟩, ⟨15, 16, 11, 13⟩] [],
  .div 22,
  .div 25,
  .pairs 752 [⟨14, 15, 14, 12⟩, ⟨12, 16, 10, 16⟩, ⟨14, 16, 12, 13⟩] [],
  .pairs 754 [⟨14, 15, 13, 13⟩, ⟨11, 16, 11, 16⟩, ⟨13, 16, 13, 13⟩] [],
  .div 21,
  .pairs 758 [⟨13, 15, 13, 14⟩, ⟨14, 15, 11, 15⟩, ⟨11, 18, 5, 18⟩] [],
  .div 20,
  .pairs 762 [⟨13, 15, 12, 15⟩, ⟨14, 17, 9, 15⟩, ⟨10, 19, 2, 19⟩] [],
  .pairs 764 [⟨14, 16, 9, 16⟩, ⟨11, 17, 10, 16⟩] [],
  .pairs 766 [⟨13, 16, 11, 15⟩, ⟨14, 17, 14, 11⟩, ⟨16, 17, 8, 15⟩] [],
  .div 24,
  .pairs 770 [⟨15, 16, 15, 10⟩, ⟨13, 18, 13, 12⟩, ⟨12, 17, 8, 17⟩] [],
  .pairs 772 [⟨13, 16, 10, 16⟩, ⟨14, 17, 13, 12⟩, ⟨15, 16, 14, 11⟩] [],
  .pairs 774 [⟨15, 16, 13, 12⟩, ⟨14, 17, 7, 17⟩, ⟨9, 18, 9, 17⟩] [],
  .pairs 776 [⟨12, 16, 11, 16⟩, ⟨11, 17, 9, 17⟩] [],
  .pairs 778 [⟨15, 16, 11, 14⟩, ⟨10, 17, 10, 17⟩, ⟨13, 18, 5, 18⟩] [],
  .div 26,
  .div 23,
  .div 28,
  .pairs 786 [⟨14, 15, 12, 15⟩, ⟨13, 16, 13, 14⟩, ⟨11, 17, 11, 16⟩] [],
  .pairs 788 [⟨13, 15, 13, 15⟩, ⟨14, 16, 11, 15⟩] [],
  .pairs 790 [⟨14, 17, 10, 15⟩, ⟨15, 17, 15, 10⟩, ⟨13, 18, 11, 14⟩] [],
  .div 22,
  .pairs 794 [⟨12, 17, 9, 17⟩, ⟨13, 18, 7, 17⟩, ⟨15, 17, 14, 11⟩] [],
  .pairs 796 [⟨13, 17, 11, 15⟩, ⟨14, 18, 13, 12⟩] [],
  .div 21,
  .div 20,
  .pairs 802 [⟨15, 16, 15, 11⟩, ⟨14, 17, 8, 17⟩, ⟨11, 18, 7, 18⟩] [],
  .pairs 804 [⟨15, 16, 14, 12⟩, ⟨12, 18, 11, 15⟩, ⟨13, 17, 10, 16⟩] [],
  .pairs 806 [⟨15, 16, 13, 13⟩, ⟨14, 17, 13, 13⟩, ⟨13, 18, 13, 13⟩] [],
  .pairs 808 [⟨14, 16, 14, 13⟩, ⟨9, 19, 9, 17⟩] [],
  .div 27,
  .pairs 812 [⟨14, 15, 14, 14⟩, ⟨15, 16, 10, 16⟩, ⟨14, 16, 13, 14⟩] [],
  .pairs 814 [⟨14, 15, 13, 15⟩, ⟨13, 17, 13, 14⟩, ⟨12, 19, 7, 17⟩] [],
  .div 24,
  .pairs 818 [⟨13, 16, 13, 15⟩, ⟨14, 17, 11, 15⟩, ⟨12, 17, 10, 17⟩] [],
  .pairs 820 [⟨14, 16, 11, 16⟩, ⟨11, 17, 11, 17⟩] [],
  .pairs 822 [⟨13, 17, 12, 15⟩, ⟨15, 18, 13, 12⟩, ⟨10, 19, 5, 19⟩] [],
  .pairs 824 [⟨13, 16, 12, 16⟩, ⟨14, 17, 10, 16⟩, ⟨15, 17, 15, 11⟩] [],
  .pairs 826 [⟨16, 17, 12, 13⟩, ⟨13, 18, 11, 15⟩, ⟨13, 19, 4, 19⟩] [],
  .div 23,
  .pairs 830 [⟨13, 17, 11, 16⟩, ⟨14, 17, 9, 17⟩, ⟨13, 18, 7, 18⟩] [],
  .div 26,
  .pairs 834 [⟨15, 16, 15, 12⟩, ⟨14, 17, 14, 13⟩, ⟨8, 19, 7, 19⟩] [],
  .div 22,
  .pairs 838 [⟨15, 16, 13, 14⟩, ⟨17, 18, 13, 11⟩, ⟨12, 19, 8, 17⟩] [],
  .div 21,
  .pairs 842 [⟨14, 15, 14, 15⟩, ⟨15, 16, 11, 16⟩, ⟨13, 18, 13, 14⟩] [],
  .pairs 844 [⟨14, 16, 13, 15⟩, ⟨15, 17, 10, 16⟩] [],
  .pairs 846 [⟨14, 17, 12, 15⟩, ⟨9, 19, 9, 18⟩, ⟨11, 18, 9, 18⟩] [],
  .pairs 848 [⟨14, 16, 12, 16⟩, ⟨13, 17, 13, 15⟩] [],
  .div 25,
  .pairs 852 [⟨14, 17, 11, 16⟩, ⟨16, 17, 16, 10⟩, ⟨12, 18, 10, 17⟩] [],
  .pairs 854 [⟨16, 17, 15, 11⟩, ⟨11, 18, 11, 17⟩, ⟨11, 19, 6, 19⟩] [],
  .pairs 856 [⟨13, 17, 12, 16⟩, ⟨14, 18, 10, 16⟩] [],
  .pairs 858 [⟨14, 17, 10, 17⟩, ⟨15, 17, 15, 12⟩, ⟨12, 19, 12, 15⟩] [],
  .pairs 860 [⟨16, 17, 12, 14⟩, ⟨16, 18, 10, 15⟩, ⟨14, 18, 14, 13⟩] [],
  .pairs 862 [⟨15, 17, 14, 13⟩, ⟨13, 18, 11, 16⟩, ⟨16, 17, 11, 15⟩] [],
  .div 24,
  .pairs 866 [⟨15, 16, 15, 13⟩, ⟨17, 18, 17, 8⟩, ⟨12, 19, 6, 19⟩] [],
  .pairs 868 [⟨15, 16, 14, 14⟩, ⟨14, 17, 14, 14⟩, ⟨11, 18, 10, 18⟩] [],
  .div 29,
  .pairs 872 [⟨14, 16, 14, 15⟩, ⟨15, 19, 5, 19⟩] [],
  .div 23,
  .pairs 876 [⟨14, 16, 13, 16⟩, ⟨11, 19, 7, 19⟩] [],
  .pairs 878 [⟨15, 17, 10, 17⟩, ⟨13, 18, 13, 15⟩, ⟨17, 18, 11, 14⟩] [],
  .div 22,
  .div 21,
  .div 26,
  .pairs 886 [⟨14, 17, 11, 17⟩, ⟨16, 17, 16, 11⟩, ⟨12, 19, 10, 17⟩] [],
  .pairs 888 [⟨16, 17, 15, 12⟩, ⟨12, 18, 10, 18⟩, ⟨13, 18, 12, 16⟩] [],
  .pairs 890 [⟨13, 17, 12, 17⟩, ⟨11, 18, 11, 18⟩, ⟨16, 17, 14, 13⟩] [],
  .pairs 892 [⟨15, 17, 15, 13⟩, ⟨14, 18, 10, 17⟩] [],
  .pairs 894 [⟨16, 17, 12, 15⟩, ⟨15, 18, 13, 14⟩, ⟨18, 19, 9, 15⟩] [],
  .div 28,
  .pairs 898 [⟨15, 16, 15, 14⟩, ⟨13, 18, 11, 17⟩, ⟨11, 19, 8, 19⟩] [],
  .div 25,
  .pairs 902 [⟨15, 16, 13, 16⟩, ⟨14, 17, 14, 15⟩, ⟨10, 19, 9, 19⟩] [],
  .pairs 904 [⟨14, 16, 14, 16⟩, ⟨15, 17, 12, 16⟩] [],
  .pairs 906 [⟨15, 18, 11, 16⟩, ⟨13, 19, 10, 17⟩, ⟨14, 19, 12, 15⟩] [],
  .pairs 908 [⟨14, 17, 13, 16⟩, ⟨15, 17, 11, 17⟩, ⟨13, 18, 10, 18⟩] [],
  .pairs 910 [⟨17, 18, 13, 13⟩, ⟨12, 19, 11, 17⟩, ⟨16, 19, 13, 13⟩] [],
  .div 24,
  .pairs 914 [⟨14, 17, 12, 17⟩, ⟨12, 19, 8, 19⟩, ⟨13, 18, 13, 16⟩] [],
  .pairs 916 [⟨13, 17, 13, 17⟩, ⟨16, 18, 14, 13⟩] [],
  .div 27,
  .div 23,
  .pairs 922 [⟨16, 17, 15, 13⟩, ⟨10, 19, 10, 19⟩, ⟨15, 19, 13, 14⟩] [],
  .div 22,
  .pairs 926 [⟨15, 17, 15, 14⟩, ⟨14, 19, 10, 17⟩, ⟨16, 17, 13, 15⟩] [],
  .div 29,
  .pairs 930 [⟨15, 16, 15, 15⟩, ⟨15, 18, 13, 15⟩, ⟨16, 19, 16, 11⟩] [],
  .pairs 932 [⟨15, 16, 14, 16⟩, ⟨16, 18, 10, 17⟩, ⟨14, 18, 14, 15⟩] [],
  .pairs 934 [⟨15, 17, 13, 16⟩, ⟨13, 18, 11, 18⟩, ⟨17, 20, 11, 14⟩] [],
  .div 26,
  .pairs 938 [⟨15, 17, 12, 17⟩, ⟨17, 18, 17, 10⟩, ⟨12, 19, 9, 19⟩] [],
  .pairs 940 [⟨14, 18, 13, 16⟩, ⟨17, 19, 12, 14⟩] [],
  .pairs 942 [⟨14, 17, 13, 17⟩, ⟨11, 19, 10, 19⟩, ⟨16, 19, 14, 13⟩] [],
  .pairs 944 [⟨16, 18, 16, 12⟩, ⟨13, 19, 10, 18⟩] [],
  .pairs 946 [⟨17, 18, 13, 14⟩, ⟨13, 19, 13, 16⟩, ⟨14, 19, 8, 19⟩] [],
  .pairs 948 [⟨14, 18, 12, 17⟩, ⟨17, 19, 10, 16⟩] [],
  .div 25,
  .div 28,
  .pairs 954 [⟨16, 17, 16, 13⟩, ⟨15, 18, 15, 14⟩, ⟨14, 19, 11, 17⟩] [],
  .pairs 956 [⟨16, 17, 15, 14⟩, ⟨16, 18, 13, 15⟩, ⟨14, 18, 11, 18⟩] [],
  .pairs 958 [⟨16, 17, 14, 15⟩, ⟨18, 19, 15, 11⟩, ⟨13, 19, 12, 17⟩] [],
  .div 24]

theorem table4_ok : chunkOK 361 table4 = true := by decide +kernel

/-- Certificates for `b = 481, ..., 600`. -/
def table5 : List Cert := [
  .pairs 962 [⟨15, 16, 15, 16⟩, ⟨14, 19, 14, 15⟩, ⟨12, 19, 10, 19⟩] [],
  .pairs 964 [⟨15, 17, 14, 16⟩, ⟨16, 18, 11, 17⟩] [],
  .div 23,
  .div 22,
  .pairs 970 [⟨14, 17, 14, 17⟩, ⟨13, 19, 11, 18⟩, ⟨18, 19, 9, 17⟩] [],
  .div 27,
  .pairs 974 [⟨17, 18, 17, 11⟩, ⟨16, 19, 15, 13⟩, ⟨14, 19, 9, 19⟩] [],
  .pairs 976 [⟨14, 18, 13, 17⟩, ⟨15, 19, 11, 17⟩] [],
  .pairs 978 [⟨15, 18, 11, 18⟩, ⟨16, 19, 8, 19⟩, ⟨17, 19, 12, 15⟩] [],
  .pairs 980 [⟨16, 18, 16, 13⟩, ⟨7, 21, 7, 21⟩] [],
  .pairs 982 [⟨17, 18, 13, 15⟩, ⟨13, 19, 10, 19⟩, ⟨14, 19, 12, 17⟩] [],
  .pairs 984 [⟨14, 18, 12, 18⟩, ⟨13, 19, 13, 17⟩] [],
  .div 29,
  .div 26,
  .pairs 990 [⟨16, 17, 15, 15⟩, ⟨15, 18, 15, 15⟩, ⟨18, 19, 18, 9⟩] [],
  .div 31,
  .pairs 994 [⟨15, 17, 15, 16⟩, ⟨18, 19, 16, 11⟩, ⟨16, 17, 13, 17⟩] [],
  .pairs 996 [⟨15, 18, 14, 16⟩, ⟨13, 19, 12, 18⟩, ⟨16, 18, 12, 17⟩] [],
  .pairs 998 [⟨15, 17, 14, 17⟩, ⟨18, 19, 14, 13⟩, ⟨17, 20, 7, 19⟩] [],
  .div 25,
  .pairs 1002 [⟨15, 18, 13, 17⟩, ⟨11, 20, 11, 19⟩, ⟨14, 19, 10, 19⟩] [],
  .pairs 1004 [⟨14, 18, 14, 17⟩, ⟨17, 19, 15, 13⟩] [],
  .pairs 1006 [⟨15, 19, 12, 17⟩, ⟨18, 19, 10, 17⟩, ⟨9, 22, 7, 20⟩] [],
  .div 24,
  .pairs 1010 [⟨17, 18, 17, 12⟩, ⟨12, 19, 12, 19⟩, ⟨14, 19, 13, 17⟩] [],
  .div 23,
  .pairs 1014 [⟨17, 18, 15, 14⟩, ⟨15, 19, 11, 18⟩, ⟨19, 20, 13, 13⟩] [],
  .pairs 1016 [⟨16, 18, 16, 14⟩, ⟨17, 19, 12, 16⟩] [],
  .pairs 1018 [⟨17, 18, 13, 16⟩, ⟨16, 19, 14, 15⟩, ⟨13, 20, 13, 17⟩] [],
  .div 30,
  .pairs 1022 [⟨16, 17, 16, 15⟩, ⟨17, 18, 11, 18⟩, ⟨19, 20, 9, 17⟩] [],
  .div 32,
  .div 27,
  .pairs 1028 [⟨15, 17, 15, 17⟩, ⟨16, 18, 13, 17⟩] [],
  .pairs 1030 [⟨14, 19, 11, 19⟩, ⟨16, 19, 12, 17⟩, ⟨15, 20, 13, 16⟩] [],
  .pairs 1032 [⟨15, 18, 14, 17⟩, ⟨13, 20, 12, 18⟩, ⟨16, 18, 12, 18⟩] [],
  .pairs 1034 [⟨13, 19, 12, 19⟩, ⟨18, 19, 15, 13⟩, ⟨11, 22, 11, 18⟩] [],
  .pairs 1036 [⟨15, 19, 13, 17⟩, ⟨18, 20, 11, 16⟩] [],
  .pairs 1038 [⟨15, 18, 13, 18⟩, ⟨17, 19, 16, 13⟩, ⟨14, 19, 14, 17⟩] [],
  .div 26,
  .pairs 1042 [⟨16, 19, 10, 19⟩, ⟨18, 19, 11, 17⟩, ⟨17, 20, 13, 15⟩] [],
  .div 29,
  .pairs 1046 [⟨17, 18, 17, 13⟩, ⟨17, 19, 14, 15⟩, ⟨18, 19, 9, 19⟩] [],
  .pairs 1048 [⟨17, 18, 16, 14⟩, ⟨12, 20, 12, 19⟩, ⟨16, 20, 14, 15⟩] [],
  .div 25,
  .pairs 1052 [⟨16, 18, 16, 15⟩, ⟨15, 19, 11, 19⟩] [],
  .div 31,
  .div 24,
  .div 23,
  .pairs 1060 [⟨16, 18, 14, 17⟩, ⟨13, 19, 13, 19⟩] [],
  .pairs 1062 [⟨15, 18, 15, 17⟩, ⟨16, 19, 13, 17⟩, ⟨17, 19, 10, 19⟩] [],
  .div 28,
  .pairs 1066 [⟨15, 19, 14, 17⟩, ⟨18, 19, 18, 11⟩, ⟨17, 20, 9, 19⟩] [],
  .pairs 1068 [⟨15, 18, 14, 18⟩, ⟨16, 19, 12, 18⟩, ⟨18, 19, 17, 12⟩] [],
  .pairs 1070 [⟨18, 19, 16, 13⟩, ⟨15, 20, 13, 17⟩, ⟨17, 21, 8, 19⟩] [],
  .pairs 1072 [⟨17, 19, 17, 13⟩, ⟨14, 20, 14, 17⟩] [],
  .pairs 1074 [⟨15, 19, 13, 18⟩, ⟨18, 19, 14, 15⟩, ⟨18, 21, 17, 11⟩] [],
  .pairs 1076 [⟨14, 19, 14, 18⟩, ⟨17, 19, 16, 14⟩, ⟨17, 20, 14, 15⟩] [],
  .pairs 1078 [⟨18, 19, 12, 17⟩, ⟨16, 21, 14, 15⟩, ⟨14, 21, 13, 17⟩] [],
  .div 27,
  .pairs 1082 [⟨17, 18, 17, 14⟩, ⟨15, 19, 12, 19⟩, ⟨16, 19, 16, 15⟩] [],
  .pairs 1084 [⟨17, 18, 16, 15⟩, ⟨17, 19, 14, 16⟩, ⟨14, 20, 13, 18⟩] [],
  .pairs 1086 [⟨17, 18, 15, 16⟩, ⟨13, 20, 11, 20⟩, ⟨14, 19, 13, 19⟩] [],
  .div 32,
  .pairs 1090 [⟨16, 17, 16, 17⟩, ⟨17, 18, 13, 18⟩, ⟨19, 20, 15, 13⟩] [],
  .div 26,
  .pairs 1094 [⟨16, 19, 14, 17⟩, ⟨9, 22, 7, 22⟩, ⟨17, 20, 11, 18⟩] [],
  .pairs 1096 [⟨16, 18, 14, 18⟩, ⟨15, 19, 15, 17⟩] [],
  .pairs 1098 [⟨15, 18, 15, 18⟩, ⟨13, 20, 13, 19⟩, ⟨17, 20, 17, 13⟩] [],
  .div 25,
  .div 29,
  .div 24,
  .pairs 1106 [⟨16, 19, 12, 19⟩, ⟨18, 19, 17, 13⟩, ⟨17, 20, 9, 20⟩] [],
  .pairs 1108 [⟨18, 19, 16, 14⟩, ⟨16, 21, 11, 18⟩, ⟨14, 20, 11, 20⟩] [],
  .pairs 1110 [⟨17, 19, 17, 14⟩, ⟨18, 19, 15, 15⟩, ⟨15, 20, 13, 18⟩] [],
  .pairs 1112 [⟨15, 19, 13, 19⟩, ⟨14, 20, 14, 18⟩] [],
  .pairs 1114 [⟨14, 19, 14, 19⟩, ⟨17, 19, 16, 15⟩, ⟨21, 22, 15, 11⟩] [],
  .div 31,
  .pairs 1118 [⟨17, 18, 17, 15⟩, ⟨17, 19, 15, 16⟩, ⟨18, 19, 11, 19⟩] [],
  .div 28,
  .div 33,
  .pairs 1124 [⟨16, 18, 16, 17⟩, ⟨11, 21, 11, 21⟩] [],
  .pairs 1126 [⟨16, 19, 15, 17⟩, ⟨17, 22, 15, 14⟩, ⟨17, 19, 13, 18⟩] [],
  .pairs 1128 [⟨16, 18, 15, 18⟩, ⟨15, 21, 11, 19⟩] [],
  .pairs 1130 [⟨17, 19, 12, 19⟩, ⟨9, 22, 9, 22⟩, ⟨19, 20, 15, 14⟩] [],
  .pairs 1132 [⟨16, 19, 14, 18⟩, ⟨18, 20, 17, 13⟩, ⟨17, 21, 16, 14⟩] [],
  .div 27,
  .pairs 1136 [⟨14, 20, 12, 20⟩, ⟨13, 21, 13, 19⟩] [],
  .pairs 1138 [⟨16, 19, 13, 19⟩, ⟨15, 22, 13, 17⟩, ⟨13, 20, 13, 20⟩] [],
  .div 30,
  .pairs 1142 [⟨15, 19, 14, 19⟩, ⟨18, 19, 18, 13⟩, ⟨17, 22, 9, 19⟩] [],
  .div 26,
  .pairs 1146 [⟨18, 19, 16, 15⟩, ⟨12, 21, 11, 21⟩, ⟨18, 21, 12, 17⟩] [],
  .pairs 1148 [⟨17, 19, 17, 15⟩, ⟨18, 20, 13, 17⟩] [],
  .div 25,
  .div 24,
  .pairs 1154 [⟨17, 18, 17, 16⟩, ⟨17, 21, 8, 21⟩, ⟨18, 19, 12, 19⟩] [],
  .div 34,
  .pairs 1158 [⟨17, 18, 15, 18⟩, ⟨16, 19, 16, 17⟩, ⟨15, 21, 12, 19⟩] [],
  .div 29,
  .pairs 1162 [⟨17, 20, 13, 18⟩, ⟨14, 21, 13, 19⟩, ⟨19, 20, 19, 11⟩] [],
  .pairs 1164 [⟨16, 19, 15, 18⟩, ⟨14, 20, 13, 20⟩, ⟨17, 19, 13, 19⟩] [],
  .pairs 1166 [⟨19, 20, 17, 13⟩, ⟨11, 22, 11, 21⟩, ⟨13, 22, 11, 20⟩] [],
  .pairs 1168 [⟨16, 20, 14, 18⟩, ⟨13, 21, 11, 21⟩] [],
  .pairs 1170 [⟨16, 19, 14, 19⟩, ⟨18, 21, 15, 15⟩, ⟨15, 20, 15, 18⟩] [],
  .pairs 1172 [⟨15, 19, 15, 19⟩, ⟨18, 20, 17, 14⟩] [],
  .pairs 1174 [⟨17, 20, 11, 20⟩, ⟨13, 22, 13, 19⟩, ⟨19, 20, 13, 17⟩] [],
  .div 28,
  .div 31,
  .pairs 1180 [⟨18, 19, 18, 14⟩, ⟨15, 20, 14, 19⟩, ⟨18, 20, 15, 16⟩] [],
  .pairs 1182 [⟨18, 19, 17, 15⟩, ⟨15, 21, 10, 21⟩, ⟨18, 21, 13, 17⟩] [],
  .pairs 1184 [⟨18, 19, 16, 16⟩, ⟨16, 20, 12, 20⟩, ⟨17, 20, 16, 16⟩] [],
  .pairs 1186 [⟨17, 19, 17, 16⟩, ⟨18, 19, 15, 17⟩, ⟨17, 22, 9, 20⟩] [],
  .div 27,
  .pairs 1190 [⟨17, 18, 17, 17⟩, ⟨17, 19, 16, 17⟩, ⟨18, 19, 13, 19⟩] [],
  .pairs 1192 [⟨17, 18, 16, 18⟩, ⟨16, 20, 16, 17⟩, ⟨14, 20, 14, 20⟩] [],
  .pairs 1194 [⟨17, 19, 15, 18⟩, ⟨18, 21, 18, 13⟩, ⟨15, 22, 9, 21⟩] [],
  .div 26,
  .pairs 1198 [⟨17, 19, 14, 19⟩, ⟨15, 22, 15, 17⟩, ⟨20, 21, 10, 19⟩] [],
  .div 25]

theorem table5_ok : chunkOK 481 table5 = true := by decide +kernel

/-- Certificates for `b = 601, ..., 720`. -/
def table6 : List Cert := [
  .pairs 1202 [⟨16, 19, 15, 19⟩, ⟨13, 22, 9, 22⟩, ⟨17, 20, 13, 19⟩] [],
  .pairs 1204 [⟨19, 20, 18, 13⟩, ⟨14, 21, 13, 20⟩, ⟨14, 22, 10, 21⟩] [],
  .pairs 1206 [⟨19, 20, 17, 14⟩, ⟨18, 21, 16, 15⟩, ⟨17, 22, 7, 22⟩] [],
  .pairs 1208 [⟨16, 20, 14, 19⟩, ⟨17, 21, 17, 15⟩] [],
  .pairs 1210 [⟨15, 20, 15, 19⟩, ⟨11, 22, 11, 22⟩, ⟨19, 20, 15, 16⟩] [],
  .pairs 1212 [⟨18, 20, 17, 15⟩, ⟨15, 21, 11, 21⟩] [],
  .pairs 1214 [⟨19, 20, 13, 18⟩, ⟨17, 22, 15, 16⟩, ⟨17, 21, 11, 20⟩] [],
  .div 32,
  .div 29,
  .pairs 1220 [⟨18, 19, 17, 16⟩, ⟨15, 20, 14, 20⟩, ⟨18, 20, 15, 17⟩] [],
  .pairs 1222 [⟨18, 19, 16, 17⟩, ⟨17, 21, 10, 21⟩, ⟨16, 23, 8, 21⟩] [],
  .div 34,
  .pairs 1226 [⟨17, 18, 17, 18⟩, ⟨16, 21, 16, 17⟩, ⟨18, 19, 14, 19⟩] [],
  .pairs 1228 [⟨17, 19, 16, 18⟩, ⟨18, 20, 13, 19⟩] [],
  .pairs 1230 [⟨17, 20, 15, 18⟩, ⟨18, 21, 12, 19⟩, ⟨15, 21, 13, 20⟩] [],
  .div 28,
  .pairs 1234 [⟨16, 19, 16, 19⟩, ⟨17, 22, 13, 18⟩, ⟨16, 21, 11, 21⟩] [],
  .pairs 1236 [⟨17, 20, 14, 19⟩, ⟨18, 21, 18, 14⟩, ⟨16, 21, 15, 18⟩] [],
  .pairs 1238 [⟨19, 21, 16, 15⟩, ⟨15, 22, 9, 22⟩, ⟨20, 21, 11, 19⟩] [],
  .div 31,
  .div 27,
  .pairs 1244 [⟨19, 20, 18, 14⟩, ⟨16, 22, 10, 21⟩, ⟨14, 22, 13, 20⟩] [],
  .pairs 1246 [⟨19, 20, 17, 15⟩, ⟨14, 21, 13, 21⟩, ⟨14, 23, 10, 21⟩] [],
  .div 26,
  .div 25,
  .pairs 1252 [⟨18, 20, 17, 16⟩, ⟨13, 23, 11, 21⟩] [],
  .div 33,
  .pairs 1256 [⟨18, 19, 18, 16⟩, ⟨19, 20, 12, 20⟩, ⟨18, 20, 16, 17⟩] [],
  .pairs 1258 [⟨18, 19, 17, 17⟩, ⟨17, 20, 17, 17⟩, ⟨17, 21, 16, 17⟩] [],
  .div 30,
  .pairs 1262 [⟨17, 19, 17, 18⟩, ⟨18, 19, 15, 19⟩, ⟨21, 22, 7, 22⟩] [],
  .pairs 1264 [⟨17, 20, 16, 18⟩, ⟨18, 20, 14, 19⟩, ⟨16, 22, 12, 20⟩] [],
  .pairs 1266 [⟨17, 19, 16, 19⟩, ⟨18, 21, 13, 19⟩, ⟨19, 22, 9, 21⟩] [],
  .pairs 1268 [⟨18, 20, 13, 20⟩, ⟨19, 21, 19, 13⟩] [],
  .pairs 1270 [⟨17, 20, 15, 19⟩, ⟨15, 22, 13, 20⟩, ⟨20, 21, 16, 15⟩] [],
  .pairs 1272 [⟨16, 20, 16, 19⟩, ⟨15, 21, 13, 21⟩] [],
  .pairs 1274 [⟨14, 21, 14, 21⟩, ⟨17, 21, 14, 19⟩, ⟨17, 22, 9, 22⟩] [],
  .div 29,
  .pairs 1278 [⟨16, 21, 15, 19⟩, ⟨18, 21, 18, 15⟩, ⟨17, 22, 13, 19⟩] [],
  .div 32,
  .pairs 1282 [⟨19, 20, 19, 14⟩, ⟨17, 22, 17, 16⟩, ⟨17, 21, 13, 20⟩] [],
  .pairs 1284 [⟨19, 20, 18, 15⟩, ⟨18, 21, 17, 16⟩, ⟨15, 22, 12, 21⟩] [],
  .pairs 1286 [⟨19, 20, 17, 16⟩, ⟨15, 22, 15, 19⟩, ⟨19, 22, 13, 18⟩] [],
  .div 28,
  .pairs 1290 [⟨19, 20, 15, 18⟩, ⟨18, 21, 16, 17⟩, ⟨16, 23, 13, 19⟩] [],
  .div 34,
  .pairs 1294 [⟨18, 19, 18, 17⟩, ⟨19, 20, 13, 20⟩, ⟨21, 22, 13, 17⟩] [],
  .div 27,
  .pairs 1298 [⟨18, 19, 16, 19⟩, ⟨17, 20, 17, 18⟩, ⟨16, 21, 13, 21⟩] [],
  .div 26,
  .div 31,
  .pairs 1304 [⟨17, 20, 16, 19⟩, ⟨18, 20, 14, 20⟩, ⟨14, 22, 12, 22⟩] [],
  .pairs 1306 [⟨20, 21, 19, 13⟩, ⟨13, 22, 13, 22⟩, ⟨18, 23, 12, 19⟩] [],
  .pairs 1308 [⟨17, 21, 15, 19⟩, ⟨16, 22, 12, 21⟩] [],
  .pairs 1310 [⟨17, 20, 15, 20⟩, ⟨19, 22, 9, 22⟩, ⟨16, 21, 16, 19⟩] [],
  .pairs 1312 [⟨16, 20, 16, 20⟩, ⟨15, 23, 10, 22⟩] [],
  .pairs 1314 [⟨18, 21, 12, 21⟩, ⟨19, 21, 18, 15⟩, ⟨15, 22, 13, 21⟩] [],
  .pairs 1316 [⟨17, 21, 14, 20⟩, ⟨14, 22, 14, 21⟩] [],
  .pairs 1318 [⟨19, 21, 17, 16⟩, ⟨19, 22, 15, 17⟩, ⟨16, 23, 11, 21⟩] [],
  .div 30,
  .pairs 1322 [⟨19, 20, 19, 15⟩, ⟨17, 22, 13, 20⟩, ⟨19, 21, 16, 17⟩] [],
  .pairs 1324 [⟨19, 20, 18, 16⟩, ⟨19, 22, 14, 18⟩, ⟨18, 22, 16, 17⟩] [],
  .pairs 1326 [⟨19, 20, 17, 17⟩, ⟨18, 21, 17, 17⟩, ⟨17, 22, 17, 17⟩] [],
  .pairs 1328 [⟨18, 20, 18, 17⟩, ⟨15, 23, 9, 23⟩] [],
  .div 35,
  .pairs 1332 [⟨18, 19, 18, 18⟩, ⟨19, 20, 14, 20⟩, ⟨18, 20, 17, 18⟩] [],
  .div 29,
  .pairs 1336 [⟨18, 20, 16, 19⟩, ⟨19, 23, 17, 15⟩] [],
  .pairs 1338 [⟨17, 20, 17, 19⟩, ⟨18, 21, 15, 19⟩, ⟨19, 21, 12, 21⟩] [],
  .pairs 1340 [⟨18, 20, 15, 20⟩, ⟨15, 23, 14, 20⟩] [],
  .pairs 1342 [⟨17, 21, 16, 19⟩, ⟨17, 22, 11, 22⟩, ⟨19, 22, 11, 21⟩] [],
  .div 28,
  .pairs 1346 [⟨20, 21, 20, 13⟩, ⟨17, 22, 15, 19⟩, ⟨21, 22, 9, 22⟩] [],
  .pairs 1348 [⟨20, 21, 19, 14⟩, ⟨16, 22, 16, 19⟩, ⟨18, 22, 13, 20⟩] [],
  .div 27,
  .div 26,
  .pairs 1354 [⟨20, 21, 16, 17⟩, ⟨22, 23, 13, 17⟩, ⟨16, 23, 15, 19⟩] [],
  .pairs 1356 [⟨19, 21, 18, 16⟩, ⟨18, 22, 12, 21⟩] [],
  .pairs 1358 [⟨17, 21, 14, 21⟩, ⟨15, 22, 13, 22⟩, ⟨20, 21, 14, 19⟩] [],
  .div 34,
  .pairs 1362 [⟨19, 20, 19, 16⟩, ⟨18, 21, 18, 17⟩, ⟨19, 22, 15, 18⟩] [],
  .div 31,
  .pairs 1366 [⟨19, 20, 17, 18⟩, ⟨17, 22, 13, 21⟩, ⟨21, 22, 21, 11⟩] [],
  .div 36,
  .pairs 1370 [⟨18, 19, 18, 19⟩, ⟨19, 20, 15, 20⟩, ⟨17, 22, 17, 18⟩] [],
  .pairs 1372 [⟨18, 20, 17, 19⟩, ⟨19, 21, 14, 20⟩] [],
  .pairs 1374 [⟨18, 21, 16, 19⟩, ⟨17, 23, 12, 21⟩, ⟨15, 22, 15, 21⟩] [],
  .pairs 1376 [⟨18, 20, 16, 20⟩, ⟨17, 21, 17, 19⟩] [],
  .pairs 1378 [⟨17, 20, 17, 20⟩, ⟨21, 22, 15, 17⟩, ⟨18, 23, 14, 19⟩] [],
  .div 30,
  .pairs 1382 [⟨19, 22, 19, 15⟩, ⟨16, 23, 13, 21⟩, ⟨18, 23, 9, 23⟩] [],
  .pairs 1384 [⟨17, 21, 16, 20⟩, ⟨16, 22, 13, 22⟩] [],
  .div 33,
  .pairs 1388 [⟨20, 21, 20, 14⟩, ⟨15, 22, 14, 22⟩, ⟨19, 22, 18, 16⟩] [],
  .pairs 1390 [⟨20, 21, 19, 15⟩, ⟨17, 22, 15, 20⟩, ⟨19, 23, 16, 17⟩] [],
  .div 29,
  .pairs 1394 [⟨16, 21, 16, 21⟩, ⟨19, 22, 17, 17⟩, ⟨14, 23, 12, 23⟩] [],
  .pairs 1396 [⟨20, 21, 16, 18⟩, ⟨20, 22, 14, 19⟩, ⟨18, 22, 18, 17⟩] [],
  .pairs 1398 [⟨19, 21, 18, 17⟩, ⟨18, 23, 12, 21⟩, ⟨20, 21, 15, 19⟩] [],
  .div 28,
  .pairs 1402 [⟨19, 20, 19, 17⟩, ⟨22, 23, 12, 19⟩, ⟨19, 21, 17, 18⟩] [],
  .div 27,
  .div 37,
  .div 32,
  .pairs 1410 [⟨18, 21, 17, 19⟩, ⟨19, 21, 15, 20⟩, ⟨17, 22, 13, 22⟩] [],
  .pairs 1412 [⟨18, 20, 17, 20⟩, ⟨19, 23, 19, 15⟩] [],
  .pairs 1414 [⟨19, 21, 14, 21⟩, ⟨17, 22, 17, 19⟩, ⟨21, 22, 19, 14⟩] [],
  .pairs 1416 [⟨18, 21, 16, 20⟩, ⟨15, 23, 15, 21⟩, ⟨16, 22, 14, 22⟩] [],
  .pairs 1418 [⟨17, 21, 17, 20⟩, ⟨15, 22, 15, 22⟩, ⟨19, 22, 13, 21⟩] [],
  .pairs 1420 [⟨18, 22, 15, 20⟩, ⟨17, 23, 12, 22⟩] [],
  .pairs 1422 [⟨18, 21, 15, 21⟩, ⟨19, 23, 12, 21⟩, ⟨14, 23, 13, 23⟩] [],
  .pairs 1424 [⟨17, 22, 16, 20⟩, ⟨21, 23, 12, 20⟩, ⟨19, 22, 12, 22⟩] [],
  .div 31,
  .div 34,
  .pairs 1430 [⟨20, 21, 20, 15⟩, ⟨21, 22, 11, 22⟩, ⟨18, 23, 18, 17⟩] [],
  .pairs 1432 [⟨20, 21, 19, 16⟩, ⟨19, 22, 18, 17⟩, ⟨20, 22, 16, 18⟩] [],
  .pairs 1434 [⟨20, 21, 18, 17⟩, ⟨17, 22, 15, 21⟩, ⟨20, 23, 14, 19⟩] [],
  .pairs 1436 [⟨19, 21, 19, 17⟩, ⟨16, 22, 16, 21⟩] [],
  .pairs 1438 [⟨20, 21, 16, 19⟩, ⟨19, 22, 17, 18⟩, ⟨22, 23, 17, 15⟩] [],
  .div 30]

theorem table6_ok : chunkOK 601 table6 = true := by decide +kernel

/-- Certificates for `b = 721, ..., 840`. -/
def table7 : List Cert := [
  .pairs 1442 [⟨19, 20, 19, 18⟩, ⟨22, 23, 15, 17⟩, ⟨20, 21, 14, 21⟩] [],
  .div 38,
  .pairs 1446 [⟨19, 20, 17, 20⟩, ⟨18, 21, 18, 19⟩, ⟨16, 23, 15, 21⟩] [],
  .pairs 1448 [⟨18, 20, 18, 20⟩, ⟨19, 21, 16, 20⟩] [],
  .div 29,
  .div 33,
  .pairs 1454 [⟨21, 22, 21, 13⟩, ⟨17, 23, 13, 22⟩, ⟨18, 23, 11, 23⟩] [],
  .div 28,
  .div 27,
  .pairs 1460 [⟨17, 21, 17, 21⟩, ⟨20, 22, 20, 15⟩] [],
  .pairs 1462 [⟨19, 22, 13, 22⟩, ⟨15, 23, 15, 22⟩, ⟨21, 22, 17, 17⟩] [],
  .pairs 1464 [⟨18, 22, 15, 21⟩, ⟨17, 23, 16, 20⟩] [],
  .pairs 1466 [⟨21, 22, 15, 19⟩, ⟨17, 23, 12, 23⟩, ⟨23, 24, 11, 20⟩] [],
  .pairs 1468 [⟨17, 22, 16, 21⟩, ⟨19, 23, 12, 22⟩, ⟨20, 22, 18, 17⟩] [],
  .div 35,
  .div 32,
  .pairs 1474 [⟨20, 21, 19, 17⟩, ⟨22, 23, 22, 11⟩, ⟨16, 23, 13, 23⟩] [],
  .pairs 1476 [⟨20, 21, 18, 18⟩, ⟨19, 22, 18, 18⟩, ⟨20, 22, 16, 19⟩] [],
  .pairs 1478 [⟨19, 21, 19, 18⟩, ⟨17, 22, 15, 22⟩, ⟨20, 21, 17, 19⟩] [],
  .div 37,
  .pairs 1482 [⟨19, 20, 19, 19⟩, ⟨19, 22, 17, 19⟩, ⟨22, 23, 18, 15⟩] [],
  .pairs 1484 [⟨19, 20, 18, 20⟩, ⟨20, 22, 14, 21⟩, ⟨18, 22, 18, 19⟩] [],
  .pairs 1486 [⟨19, 21, 17, 20⟩, ⟨18, 23, 17, 19⟩, ⟨17, 26, 7, 24⟩] [],
  .div 31,
  .pairs 1490 [⟨19, 21, 16, 21⟩, ⟨18, 23, 12, 23⟩, ⟨13, 24, 13, 24⟩] [],
  .pairs 1492 [⟨18, 22, 17, 20⟩, ⟨21, 23, 18, 16⟩] [],
  .pairs 1494 [⟨18, 21, 17, 21⟩, ⟨15, 24, 13, 23⟩, ⟨22, 23, 12, 21⟩] [],
  .div 34,
  .pairs 1498 [⟨21, 22, 21, 14⟩, ⟨17, 23, 17, 20⟩, ⟨20, 23, 11, 23⟩] [],
  .div 30,
  .pairs 1502 [⟨17, 22, 17, 21⟩, ⟨20, 23, 18, 17⟩, ⟨21, 22, 19, 16⟩] [],
  .pairs 1504 [⟨20, 22, 20, 16⟩, ⟨19, 23, 19, 17⟩] [],
  .pairs 1506 [⟨21, 22, 17, 18⟩, ⟨16, 23, 14, 23⟩, ⟨18, 23, 15, 21⟩] [],
  .div 29,
  .pairs 1510 [⟨21, 22, 15, 20⟩, ⟨17, 23, 16, 21⟩, ⟨23, 24, 13, 19⟩] [],
  .div 28,
  .pairs 1514 [⟨20, 21, 20, 17⟩, ⟨19, 22, 19, 18⟩, ⟨21, 22, 13, 22⟩] [],
  .pairs 1516 [⟨20, 21, 19, 18⟩, ⟨20, 22, 17, 19⟩, ⟨18, 23, 14, 22⟩] [],
  .div 33,
  .div 38,
  .pairs 1522 [⟨19, 20, 19, 20⟩, ⟨18, 23, 18, 19⟩, ⟨20, 21, 16, 21⟩] [],
  .pairs 1524 [⟨19, 21, 18, 20⟩, ⟨20, 22, 15, 21⟩] [],
  .pairs 1526 [⟨19, 22, 17, 20⟩, ⟨20, 23, 14, 21⟩, ⟨18, 23, 13, 23⟩] [],
  .pairs 1528 [⟨19, 21, 17, 21⟩, ⟨18, 22, 18, 20⟩] [],
  .pairs 1530 [⟨18, 21, 18, 21⟩, ⟨21, 23, 20, 15⟩, ⟨22, 23, 17, 17⟩] [],
  .pairs 1532 [⟨19, 22, 16, 21⟩, ⟨20, 23, 13, 22⟩, ⟨18, 23, 17, 20⟩] [],
  .pairs 1534 [⟨17, 23, 14, 23⟩, ⟨22, 23, 15, 19⟩, ⟨13, 26, 13, 23⟩] [],
  .div 32,
  .pairs 1538 [⟨19, 22, 15, 22⟩, ⟨16, 23, 15, 23⟩, ⟨20, 23, 12, 23⟩] [],
  .div 35,
  .pairs 1542 [⟨21, 22, 21, 15⟩, ⟨20, 23, 19, 17⟩, ⟨18, 23, 16, 21⟩] [],
  .pairs 1544 [⟨18, 22, 16, 22⟩, ⟨17, 23, 17, 21⟩] [],
  .pairs 1546 [⟨17, 22, 17, 22⟩, ⟨21, 23, 16, 19⟩, ⟨21, 22, 19, 17⟩] [],
  .pairs 1548 [⟨20, 22, 20, 17⟩, ⟨21, 25, 19, 15⟩] [],
  .div 31,
  .pairs 1552 [⟨20, 22, 19, 18⟩, ⟨19, 23, 13, 23⟩] [],
  .div 37,
  .pairs 1556 [⟨20, 21, 20, 18⟩, ⟨20, 22, 18, 19⟩, ⟨21, 22, 14, 22⟩] [],
  .pairs 1558 [⟨20, 21, 19, 19⟩, ⟨19, 22, 19, 19⟩, ⟨23, 24, 13, 20⟩] [],
  .div 30,
  .pairs 1562 [⟨19, 21, 19, 20⟩, ⟨18, 23, 14, 23⟩, ⟨20, 21, 17, 21⟩] [],
  .div 34,
  .div 29,
  .div 28,
  .pairs 1570 [⟨19, 22, 17, 21⟩, ⟨16, 23, 16, 23⟩, ⟨22, 23, 20, 15⟩] [],
  .pairs 1572 [⟨18, 22, 18, 21⟩, ⟨21, 23, 21, 15⟩] [],
  .pairs 1574 [⟨19, 23, 16, 21⟩, ⟨22, 23, 18, 17⟩, ⟨21, 26, 9, 23⟩] [],
  .pairs 1576 [⟨19, 22, 16, 22⟩, ⟨21, 23, 20, 16⟩, ⟨22, 23, 17, 18⟩] [],
  .pairs 1578 [⟨18, 23, 17, 21⟩, ⟨20, 23, 13, 23⟩, ⟨19, 24, 15, 21⟩] [],
  .pairs 1580 [⟨18, 22, 17, 22⟩, ⟨21, 23, 19, 17⟩] [],
  .pairs 1582 [⟨19, 23, 15, 22⟩, ⟨22, 23, 14, 21⟩, ⟨19, 26, 17, 18⟩] [],
  .div 33,
  .pairs 1586 [⟨21, 22, 21, 16⟩, ⟨17, 24, 17, 21⟩, ⟨22, 23, 12, 23⟩] [],
  .pairs 1588 [⟨21, 22, 20, 17⟩, ⟨20, 23, 19, 18⟩, ⟨18, 23, 16, 22⟩] [],
  .pairs 1590 [⟨21, 22, 19, 18⟩, ⟨17, 23, 17, 22⟩, ⟨23, 24, 21, 13⟩] [],
  .pairs 1592 [⟨20, 22, 20, 18⟩, ⟨21, 23, 16, 20⟩] [],
  .pairs 1594 [⟨21, 22, 17, 20⟩, ⟨20, 23, 18, 19⟩, ⟨23, 24, 19, 15⟩] [],
  .div 38,
  .pairs 1598 [⟨20, 21, 20, 19⟩, ⟨21, 22, 15, 22⟩, ⟨18, 23, 15, 23⟩] [],
  .div 32,
  .pairs 1602 [⟨20, 21, 18, 21⟩, ⟨19, 22, 19, 20⟩, ⟨15, 24, 15, 24⟩] [],
  .pairs 1604 [⟨19, 21, 19, 21⟩, ⟨20, 22, 17, 21⟩] [],
  .pairs 1606 [⟨20, 23, 16, 21⟩, ⟨17, 26, 9, 25⟩, ⟨19, 24, 17, 20⟩] [],
  .pairs 1608 [⟨19, 22, 18, 21⟩, ⟨19, 24, 12, 24⟩, ⟨20, 22, 16, 22⟩] [],
  .div 35,
  .div 31,
  .pairs 1614 [⟨19, 22, 17, 22⟩, ⟨17, 24, 15, 23⟩, ⟨18, 23, 18, 21⟩] [],
  .pairs 1616 [⟨18, 22, 18, 22⟩, ⟨23, 25, 21, 13⟩] [],
  .pairs 1618 [⟨20, 23, 14, 23⟩, ⟨22, 23, 19, 17⟩, ⟨17, 26, 17, 20⟩] [],
  .div 30,
  .pairs 1622 [⟨21, 23, 20, 17⟩, ⟨22, 23, 17, 19⟩, ⟨15, 26, 9, 26⟩] [],
  .div 29,
  .pairs 1626 [⟨21, 23, 19, 18⟩, ⟨22, 23, 15, 21⟩, ⟨19, 24, 15, 22⟩] [],
  .div 37,
  .pairs 1630 [⟨21, 22, 21, 17⟩, ⟨21, 23, 18, 19⟩, ⟨22, 23, 13, 23⟩] [],
  .div 34,
  .pairs 1634 [⟨21, 22, 19, 19⟩, ⟨20, 23, 19, 19⟩, ⟨18, 23, 16, 23⟩] [],
  .pairs 1636 [⟨20, 22, 20, 19⟩, ⟨17, 23, 17, 23⟩] [],
  .div 39,
  .pairs 1640 [⟨20, 21, 20, 20⟩, ⟨20, 22, 19, 20⟩, ⟨21, 22, 16, 22⟩] [],
  .pairs 1642 [⟨20, 21, 19, 21⟩, ⟨14, 25, 14, 25⟩, ⟨19, 23, 19, 20⟩] [],
  .pairs 1644 [⟨20, 22, 18, 21⟩, ⟨17, 25, 16, 22⟩] [],
  .pairs 1646 [⟨19, 22, 19, 21⟩, ⟨20, 23, 17, 21⟩, ⟨21, 23, 14, 23⟩] [],
  .pairs 1648 [⟨20, 22, 17, 22⟩, ⟨21, 25, 19, 17⟩] [],
  .div 33,
  .pairs 1652 [⟨19, 22, 18, 22⟩, ⟨20, 23, 16, 22⟩, ⟨22, 24, 19, 17⟩] [],
  .pairs 1654 [⟨19, 24, 17, 21⟩, ⟨18, 25, 14, 23⟩, ⟨23, 24, 13, 22⟩] [],
  .div 36,
  .pairs 1658 [⟨19, 23, 17, 22⟩, ⟨22, 23, 22, 15⟩, ⟨17, 26, 9, 26⟩] [],
  .pairs 1660 [⟨18, 23, 18, 22⟩, ⟨17, 25, 15, 23⟩, ⟨22, 24, 17, 19⟩] [],
  .pairs 1662 [⟨22, 23, 20, 17⟩, ⟨17, 24, 15, 24⟩, ⟨21, 24, 19, 18⟩] [],
  .div 32,
  .pairs 1666 [⟨19, 23, 16, 23⟩, ⟨22, 23, 18, 19⟩, ⟨19, 26, 11, 24⟩] [],
  .pairs 1668 [⟨21, 23, 20, 18⟩, ⟨18, 24, 17, 22⟩] [],
  .pairs 1670 [⟨18, 23, 17, 23⟩, ⟨15, 25, 14, 25⟩, ⟨17, 26, 17, 21⟩] [],
  .div 38,
  .div 31,
  .pairs 1676 [⟨21, 22, 20, 19⟩, ⟨21, 23, 18, 20⟩, ⟨22, 24, 13, 23⟩] [],
  .pairs 1678 [⟨21, 22, 19, 20⟩, ⟨17, 25, 17, 22⟩, ⟨22, 25, 12, 23⟩] [],
  .div 30]

theorem table7_ok : chunkOK 721 table7 = true := by decide +kernel

/-- Certificates for `b = 841, ..., 960`. -/
def table8 : List Cert := [
  .div 29,
  .pairs 1684 [⟨20, 22, 19, 21⟩, ⟨21, 23, 16, 22⟩] [],
  .pairs 1686 [⟨20, 23, 18, 21⟩, ⟨22, 25, 19, 17⟩, ⟨21, 24, 15, 22⟩] [],
  .pairs 1688 [⟨20, 22, 18, 22⟩, ⟨19, 23, 19, 21⟩] [],
  .pairs 1690 [⟨19, 22, 19, 22⟩, ⟨23, 24, 19, 17⟩, ⟨18, 25, 15, 23⟩] [],
  .pairs 1692 [⟨20, 23, 17, 22⟩, ⟨18, 24, 15, 24⟩, ⟨17, 25, 13, 25⟩] [],
  .pairs 1694 [⟨23, 24, 17, 19⟩, ⟨19, 26, 9, 26⟩, ⟨17, 25, 16, 23⟩] [],
  .pairs 1696 [⟨19, 23, 18, 22⟩, ⟨20, 24, 16, 22⟩] [],
  .pairs 1698 [⟨20, 23, 16, 23⟩, ⟨18, 25, 18, 21⟩, ⟨21, 24, 21, 17⟩] [],
  .div 34,
  .div 37,
  .pairs 1704 [⟨19, 23, 17, 23⟩, ⟨18, 24, 18, 22⟩] [],
  .pairs 1706 [⟨18, 23, 18, 23⟩, ⟨19, 25, 12, 25⟩, ⟨17, 26, 15, 23⟩] [],
  .pairs 1708 [⟨22, 23, 20, 18⟩, ⟨19, 25, 16, 22⟩, ⟨22, 24, 17, 20⟩] [],
  .pairs 1710 [⟨21, 23, 21, 18⟩, ⟨22, 23, 19, 19⟩, ⟨21, 24, 19, 19⟩] [],
  .pairs 1712 [⟨22, 23, 18, 20⟩, ⟨19, 24, 16, 23⟩, ⟨20, 24, 20, 19⟩] [],
  .pairs 1714 [⟨21, 23, 20, 19⟩, ⟨22, 23, 17, 21⟩, ⟨19, 26, 15, 22⟩] [],
  .div 33,
  .pairs 1718 [⟨21, 22, 21, 19⟩, ⟨21, 23, 19, 20⟩, ⟨22, 23, 15, 23⟩] [],
  .pairs 1720 [⟨21, 22, 20, 20⟩, ⟨20, 23, 20, 20⟩, ⟨20, 24, 19, 20⟩] [],
  .div 41,
  .pairs 1724 [⟨20, 22, 20, 21⟩, ⟨23, 25, 19, 17⟩] [],
  .pairs 1726 [⟨20, 23, 19, 21⟩, ⟨18, 25, 16, 23⟩, ⟨17, 26, 11, 26⟩] [],
  .div 32,
  .pairs 1730 [⟨21, 23, 16, 23⟩, ⟨22, 25, 20, 17⟩, ⟨19, 24, 19, 21⟩] [],
  .pairs 1732 [⟨20, 23, 18, 22⟩, ⟨19, 26, 10, 26⟩, ⟨23, 24, 22, 15⟩] [],
  .pairs 1734 [⟨19, 23, 19, 22⟩, ⟨22, 25, 11, 25⟩, ⟨21, 24, 15, 23⟩] [],
  .div 31,
  .pairs 1738 [⟨20, 23, 17, 23⟩, ⟨19, 26, 17, 21⟩, ⟨23, 24, 19, 18⟩] [],
  .div 30,
  .pairs 1742 [⟨19, 23, 18, 23⟩, ⟨22, 25, 18, 19⟩, ⟨15, 26, 13, 26⟩] [],
  .pairs 1744 [⟨20, 24, 16, 23⟩, ⟨17, 25, 16, 24⟩] [],
  .pairs 1746 [⟨21, 24, 21, 18⟩, ⟨23, 26, 21, 15⟩, ⟨23, 24, 15, 22⟩] [],
  .div 38,
  .div 35,
  .pairs 1752 [⟨22, 23, 21, 18⟩, ⟨20, 24, 15, 24⟩, ⟨18, 24, 18, 23⟩] [],
  .pairs 1754 [⟨22, 23, 20, 19⟩, ⟨21, 25, 12, 25⟩, ⟨21, 26, 17, 20⟩] [],
  .pairs 1756 [⟨21, 23, 21, 19⟩, ⟨22, 24, 17, 21⟩] [],
  .pairs 1758 [⟨22, 23, 18, 21⟩, ⟨21, 24, 19, 20⟩, ⟨19, 25, 16, 23⟩] [],
  .div 40,
  .pairs 1762 [⟨21, 22, 21, 20⟩, ⟨16, 25, 16, 25⟩, ⟨22, 23, 16, 23⟩] [],
  .div 42,
  .pairs 1766 [⟨21, 22, 19, 22⟩, ⟨20, 23, 20, 21⟩, ⟨22, 25, 14, 23⟩] [],
  .div 34,
  .pairs 1770 [⟨21, 24, 17, 22⟩, ⟨19, 26, 11, 26⟩, ⟨20, 25, 18, 21⟩] [],
  .pairs 1772 [⟨20, 23, 19, 22⟩, ⟨22, 25, 13, 24⟩, ⟨15, 26, 14, 26⟩] [],
  .pairs 1774 [⟨22, 25, 21, 17⟩, ⟨23, 25, 19, 18⟩, ⟨17, 26, 17, 23⟩] [],
  .div 37,
  .pairs 1778 [⟨20, 23, 18, 23⟩, ⟨22, 25, 12, 25⟩, ⟨19, 24, 19, 22⟩] [],
  .pairs 1780 [⟨19, 23, 19, 23⟩, ⟨16, 26, 15, 25⟩] [],
  .div 33,
  .pairs 1784 [⟨20, 24, 17, 23⟩, ⟨19, 25, 18, 22⟩] [],
  .pairs 1786 [⟨23, 24, 19, 19⟩, ⟨22, 25, 19, 19⟩, ⟨21, 26, 19, 19⟩] [],
  .pairs 1788 [⟨19, 24, 18, 23⟩, ⟨22, 24, 21, 18⟩, ⟨21, 25, 14, 24⟩] [],
  .pairs 1790 [⟨23, 24, 17, 21⟩, ⟨18, 25, 15, 25⟩, ⟨19, 26, 17, 22⟩] [],
  .div 32,
  .div 39,
  .pairs 1796 [⟨22, 23, 22, 18⟩, ⟨23, 24, 14, 24⟩, ⟨22, 24, 19, 20⟩] [],
  .div 31,
  .div 30,
  .pairs 1802 [⟨21, 23, 21, 20⟩, ⟨22, 23, 19, 21⟩, ⟨15, 26, 15, 26⟩] [],
  .div 41,
  .pairs 1806 [⟨21, 22, 21, 21⟩, ⟨21, 23, 20, 21⟩, ⟨22, 23, 17, 23⟩] [],
  .pairs 1808 [⟨21, 22, 20, 22⟩, ⟨20, 24, 20, 21⟩, ⟨22, 24, 16, 23⟩] [],
  .pairs 1810 [⟨21, 23, 19, 22⟩, ⟨22, 25, 15, 23⟩, ⟨17, 26, 15, 25⟩] [],
  .pairs 1812 [⟨20, 23, 20, 22⟩, ⟨22, 24, 15, 24⟩, ⟨18, 25, 17, 24⟩] [],
  .pairs 1814 [⟨21, 23, 18, 23⟩, ⟨19, 26, 19, 21⟩, ⟨24, 25, 18, 19⟩] [],
  .pairs 1816 [⟨20, 24, 19, 22⟩, ⟨23, 25, 21, 17⟩] [],
  .pairs 1818 [⟨20, 23, 19, 23⟩, ⟨22, 25, 22, 17⟩, ⟨21, 24, 17, 23⟩] [],
  .div 35,
  .pairs 1822 [⟨19, 25, 19, 22⟩, ⟨22, 25, 13, 25⟩, ⟨14, 27, 13, 27⟩] [],
  .div 38,
  .pairs 1826 [⟨19, 24, 19, 23⟩, ⟨18, 25, 16, 25⟩, ⟨23, 24, 23, 16⟩] [],
  .pairs 1828 [⟨23, 24, 22, 17⟩, ⟨17, 26, 14, 26⟩, ⟨19, 26, 18, 22⟩] [],
  .pairs 1830 [⟨23, 24, 21, 18⟩, ⟨22, 25, 20, 19⟩, ⟨16, 27, 15, 25⟩] [],
  .pairs 1832 [⟨20, 24, 17, 24⟩, ⟨21, 25, 21, 19⟩] [],
  .pairs 1834 [⟨23, 24, 19, 20⟩, ⟨23, 26, 15, 22⟩, ⟨22, 27, 11, 25⟩] [],
  .div 34,
  .pairs 1838 [⟨23, 24, 17, 22⟩, ⟨21, 26, 19, 20⟩, ⟨21, 25, 14, 25⟩] [],
  .div 40,
  .pairs 1842 [⟨22, 23, 22, 19⟩, ⟨21, 24, 21, 20⟩, ⟨23, 24, 15, 24⟩] [],
  .pairs 1844 [⟨22, 23, 21, 20⟩, ⟨23, 25, 14, 24⟩, ⟨22, 24, 19, 21⟩] [],
  .pairs 1846 [⟨22, 23, 20, 21⟩, ⟨19, 25, 17, 24⟩, ⟨19, 26, 13, 26⟩] [],
  .div 33,
  .div 37,
  .pairs 1852 [⟨21, 23, 20, 22⟩, ⟨22, 24, 17, 23⟩] [],
  .pairs 1854 [⟨21, 24, 19, 22⟩, ⟨22, 25, 16, 23⟩, ⟨24, 25, 23, 15⟩] [],
  .div 32,
  .pairs 1858 [⟨20, 23, 20, 23⟩, ⟨21, 26, 17, 22⟩, ⟨19, 25, 16, 25⟩] [],
  .div 31,
  .pairs 1862 [⟨18, 25, 17, 25⟩, ⟨23, 25, 22, 17⟩, ⟨17, 26, 15, 26⟩] [],
  .pairs 1864 [⟨20, 24, 19, 23⟩, ⟨21, 25, 17, 23⟩] [],
  .pairs 1866 [⟨21, 24, 17, 24⟩, ⟨22, 25, 14, 25⟩, ⟨23, 25, 21, 18⟩] [],
  .pairs 1868 [⟨22, 25, 22, 18⟩, ⟨24, 25, 16, 22⟩, ⟨21, 26, 16, 23⟩] [],
  .pairs 1870 [⟨20, 25, 18, 23⟩, ⟨19, 26, 15, 25⟩, ⟨23, 25, 20, 19⟩] [],
  .div 36,
  .pairs 1874 [⟨19, 24, 19, 24⟩, ⟨22, 25, 21, 19⟩, ⟨23, 24, 23, 17⟩] [],
  .pairs 1876 [⟨23, 24, 22, 18⟩, ⟨20, 26, 17, 23⟩, ⟨18, 26, 16, 25⟩] [],
  .pairs 1878 [⟨23, 24, 21, 19⟩, ⟨17, 26, 17, 25⟩, ⟨21, 26, 15, 24⟩] [],
  .pairs 1880 [⟨22, 24, 22, 19⟩, ⟨21, 25, 15, 25⟩] [],
  .pairs 1882 [⟨23, 24, 19, 21⟩, ⟨25, 26, 21, 16⟩, ⟨20, 27, 16, 23⟩] [],
  .pairs 1884 [⟨22, 24, 21, 20⟩, ⟨19, 25, 18, 24⟩] [],
  .div 41,
  .pairs 1888 [⟨22, 23, 22, 20⟩, ⟨23, 24, 16, 24⟩, ⟨22, 24, 20, 21⟩] [],
  .div 35,
  .div 43,
  .pairs 1894 [⟨21, 23, 21, 22⟩, ⟨22, 23, 19, 23⟩, ⟨19, 26, 17, 24⟩] [],
  .pairs 1896 [⟨21, 24, 20, 22⟩, ⟨22, 24, 18, 23⟩, ⟨19, 25, 17, 25⟩] [],
  .pairs 1898 [⟨21, 23, 20, 23⟩, ⟨18, 25, 18, 25⟩, ⟨21, 26, 13, 26⟩] [],
  .div 38,
  .pairs 1902 [⟨21, 24, 19, 23⟩, ⟨23, 26, 21, 18⟩, ⟨24, 25, 24, 15⟩] [],
  .div 34,
  .pairs 1906 [⟨21, 25, 18, 23⟩, ⟨22, 27, 20, 19⟩, ⟨24, 25, 22, 17⟩] [],
  .pairs 1908 [⟨21, 24, 18, 24⟩, ⟨19, 26, 16, 25⟩, ⟨24, 25, 21, 18⟩] [],
  .pairs 1910 [⟨20, 25, 19, 23⟩, ⟨22, 25, 15, 25⟩, ⟨21, 26, 17, 23⟩] [],
  .pairs 1912 [⟨20, 24, 19, 24⟩, ⟨23, 25, 22, 18⟩] [],
  .div 33,
  .pairs 1916 [⟨23, 25, 21, 19⟩, ⟨20, 26, 18, 23⟩] [],
  .pairs 1918 [⟨22, 25, 22, 19⟩, ⟨24, 25, 16, 23⟩, ⟨19, 26, 19, 23⟩] [],
  .div 32]

theorem table8_ok : chunkOK 841 table8 = true := by decide +kernel

/-- Certificates for `b = 961, ..., 1080`. -/
def table9 : List Cert := [
  .div 31,
  .div 37,
  .pairs 1926 [⟨23, 24, 21, 20⟩, ⟨23, 26, 17, 22⟩, ⟨18, 27, 16, 25⟩] [],
  .pairs 1928 [⟨22, 24, 22, 20⟩, ⟨23, 25, 18, 22⟩] [],
  .pairs 1930 [⟨23, 24, 19, 22⟩, ⟨22, 25, 20, 21⟩, ⟨17, 26, 17, 26⟩] [],
  .div 42,
  .pairs 1934 [⟨22, 23, 22, 21⟩, ⟨23, 24, 17, 24⟩, ⟨20, 27, 20, 21⟩] [],
  .div 44,
  .pairs 1938 [⟨22, 23, 20, 23⟩, ⟨21, 24, 21, 22⟩, ⟨20, 27, 12, 27⟩] [],
  .pairs 1940 [⟨21, 23, 21, 23⟩, ⟨22, 24, 19, 23⟩] [],
  .pairs 1942 [⟨22, 25, 18, 23⟩, ⟨19, 27, 17, 24⟩, ⟨21, 26, 19, 22⟩] [],
  .div 36,
  .pairs 1946 [⟨19, 26, 17, 25⟩, ⟨23, 27, 20, 19⟩, ⟨25, 26, 15, 23⟩] [],
  .pairs 1948 [⟨21, 25, 19, 23⟩, ⟨18, 26, 18, 25⟩] [],
  .div 39,
  .pairs 1952 [⟨20, 24, 20, 24⟩, ⟨19, 27, 13, 27⟩] [],
  .pairs 1954 [⟨22, 25, 16, 25⟩, ⟨24, 25, 23, 17⟩, ⟨26, 27, 22, 15⟩] [],
  .pairs 1956 [⟨21, 25, 18, 24⟩, ⟨20, 26, 19, 23⟩] [],
  .pairs 1958 [⟨23, 25, 23, 18⟩, ⟨26, 27, 20, 17⟩, ⟨24, 25, 21, 19⟩] [],
  .div 35,
  .pairs 1962 [⟨23, 25, 22, 19⟩, ⟨21, 26, 17, 24⟩, ⟨24, 25, 19, 21⟩] [],
  .pairs 1964 [⟨21, 25, 17, 25⟩, ⟨18, 26, 17, 26⟩] [],
  .pairs 1966 [⟨23, 25, 21, 20⟩, ⟨23, 26, 19, 21⟩, ⟨22, 27, 14, 25⟩] [],
  .div 41,
  .pairs 1970 [⟨23, 24, 23, 19⟩, ⟨19, 26, 19, 24⟩, ⟨20, 25, 18, 25⟩] [],
  .div 34,
  .pairs 1974 [⟨23, 24, 21, 21⟩, ⟨22, 25, 21, 21⟩, ⟨21, 26, 21, 21⟩] [],
  .div 38,
  .div 43,
  .div 33,
  .pairs 1982 [⟨22, 23, 21, 23⟩, ⟨21, 25, 21, 22⟩, ⟨21, 26, 15, 26⟩] [],
  .div 32,
  .pairs 1986 [⟨21, 24, 21, 23⟩, ⟨22, 25, 19, 23⟩, ⟨23, 25, 16, 25⟩] [],
  .pairs 1988 [⟨22, 24, 19, 24⟩, ⟨25, 27, 16, 22⟩] [],
  .pairs 1990 [⟨21, 25, 20, 23⟩, ⟨23, 26, 15, 25⟩, ⟨20, 27, 16, 25⟩] [],
  .pairs 1992 [⟨21, 24, 20, 24⟩, ⟨22, 25, 18, 24⟩, ⟨20, 26, 16, 26⟩] [],
  .pairs 1994 [⟨21, 26, 19, 23⟩, ⟨23, 27, 14, 25⟩, ⟨23, 26, 23, 18⟩] [],
  .pairs 1996 [⟨20, 26, 20, 23⟩, ⟨19, 27, 17, 25⟩] [],
  .div 37,
  .div 40,
  .pairs 2002 [⟨24, 25, 24, 17⟩, ⟨25, 26, 13, 26⟩, ⟨20, 27, 19, 23⟩] [],
  .pairs 2004 [⟨24, 25, 23, 18⟩, ⟨21, 26, 18, 24⟩, ⟨22, 26, 16, 25⟩] [],
  .pairs 2006 [⟨21, 25, 18, 25⟩, ⟨23, 26, 21, 20⟩, ⟨26, 27, 23, 15⟩] [],
  .pairs 2008 [⟨23, 25, 23, 19⟩, ⟨20, 26, 19, 24⟩] [],
  .pairs 2010 [⟨20, 25, 19, 25⟩, ⟨22, 27, 15, 25⟩, ⟨24, 25, 20, 21⟩] [],
  .pairs 2012 [⟨23, 25, 22, 20⟩, ⟨22, 26, 15, 26⟩] [],
  .pairs 2014 [⟨24, 25, 18, 23⟩, ⟨21, 26, 17, 25⟩, ⟨25, 27, 23, 16⟩] [],
  .div 36,
  .pairs 2018 [⟨23, 24, 23, 20⟩, ⟨22, 25, 22, 21⟩, ⟨20, 27, 14, 27⟩] [],
  .pairs 2020 [⟨23, 24, 22, 21⟩, ⟨20, 26, 18, 25⟩, ⟨23, 25, 20, 22⟩] [],
  .pairs 2022 [⟨23, 24, 21, 22⟩, ⟨19, 26, 19, 25⟩, ⟨21, 27, 16, 25⟩] [],
  .div 44,
  .pairs 2026 [⟨22, 23, 22, 23⟩, ⟨23, 24, 19, 24⟩, ⟨21, 26, 21, 22⟩] [],
  .div 39,
  .div 35,
  .pairs 2032 [⟨22, 24, 20, 24⟩, ⟨21, 25, 21, 23⟩] [],
  .pairs 2034 [⟨21, 24, 21, 24⟩, ⟨25, 26, 23, 17⟩, ⟨18, 27, 16, 27⟩] [],
  .pairs 2036 [⟨22, 25, 19, 24⟩, ⟨17, 27, 17, 27⟩, ⟨19, 26, 18, 26⟩] [],
  .pairs 2038 [⟨25, 26, 21, 19⟩, ⟨23, 27, 22, 19⟩, ⟨27, 28, 17, 20⟩] [],
  .div 34,
  .pairs 2042 [⟨22, 25, 18, 25⟩, ⟨20, 27, 20, 23⟩, ⟨25, 27, 16, 23⟩] [],
  .pairs 2044 [⟨24, 26, 22, 19⟩, ⟨15, 29, 14, 28⟩] [],
  .div 33,
  .div 32,
  .div 41,
  .div 38,
  .pairs 2054 [⟨24, 25, 23, 19⟩, ⟨22, 27, 16, 25⟩, ⟨23, 27, 20, 21⟩] [],
  .pairs 2056 [⟨24, 25, 22, 20⟩, ⟨21, 26, 18, 25⟩, ⟨22, 26, 16, 26⟩] [],
  .pairs 2058 [⟨23, 25, 23, 20⟩, ⟨23, 26, 21, 21⟩, ⟨20, 27, 15, 27⟩] [],
  .pairs 2060 [⟨24, 25, 20, 22⟩, ⟨20, 26, 19, 25⟩, ⟨22, 26, 22, 21⟩] [],
  .pairs 2062 [⟨23, 25, 22, 21⟩, ⟨26, 27, 22, 17⟩, ⟨24, 25, 19, 23⟩] [],
  .div 43,
  .pairs 2066 [⟨23, 24, 23, 21⟩, ⟨21, 26, 17, 26⟩, ⟨23, 25, 21, 22⟩] [],
  .pairs 2068 [⟨23, 24, 22, 22⟩, ⟨22, 25, 22, 22⟩, ⟨22, 26, 21, 22⟩] [],
  .div 45,
  .div 37,
  .pairs 2074 [⟨22, 25, 21, 23⟩, ⟨23, 25, 19, 24⟩, ⟨19, 26, 19, 26⟩] [],
  .pairs 2076 [⟨22, 24, 21, 24⟩, ⟨21, 27, 16, 26⟩] [],
  .pairs 2078 [⟨23, 25, 18, 25⟩, ⟨21, 26, 21, 23⟩, ⟨17, 28, 15, 28⟩] [],
  .div 40,
  .pairs 2082 [⟨21, 25, 21, 24⟩, ⟨23, 26, 17, 25⟩, ⟨24, 27, 22, 19⟩] [],
  .pairs 2084 [⟨22, 26, 19, 24⟩, ⟨23, 27, 23, 19⟩] [],
  .pairs 2086 [⟨22, 25, 19, 25⟩, ⟨23, 27, 16, 25⟩, ⟨21, 28, 19, 23⟩] [],
  .div 36,
  .pairs 2090 [⟨21, 25, 20, 25⟩, ⟨25, 26, 21, 20⟩, ⟨27, 28, 19, 19⟩] [],
  .pairs 2092 [⟨22, 26, 18, 25⟩, ⟨23, 27, 22, 20⟩] [],
  .pairs 2094 [⟨25, 26, 19, 22⟩, ⟨21, 27, 19, 24⟩, ⟨24, 27, 20, 21⟩] [],
  .pairs 2096 [⟨24, 26, 22, 20⟩, ⟨25, 27, 16, 24⟩] [],
  .pairs 2098 [⟨21, 26, 19, 25⟩, ⟨20, 27, 16, 27⟩, ⟨23, 26, 23, 20⟩] [],
  .div 35,
  .pairs 2102 [⟨24, 25, 24, 19⟩, ⟨25, 26, 15, 26⟩, ⟨22, 27, 22, 21⟩] [],
  .pairs 2104 [⟨24, 25, 23, 20⟩, ⟨23, 26, 22, 21⟩, ⟨24, 26, 20, 22⟩] [],
  .div 39,
  .div 34,
  .pairs 2110 [⟨24, 25, 20, 23⟩, ⟨23, 26, 21, 22⟩, ⟨20, 27, 19, 25⟩] [],
  .div 33,
  .pairs 2114 [⟨23, 24, 23, 22⟩, ⟨26, 27, 23, 17⟩, ⟨25, 27, 25, 16⟩] [],
  .div 46,
  .pairs 2118 [⟨23, 24, 21, 24⟩, ⟨22, 25, 22, 23⟩, ⟨22, 27, 15, 27⟩] [],
  .pairs 2120 [⟨22, 24, 22, 24⟩, ⟨23, 25, 20, 24⟩] [],
  .pairs 2122 [⟨23, 26, 19, 24⟩, ⟨25, 27, 23, 18⟩, ⟨22, 27, 20, 23⟩] [],
  .pairs 2124 [⟨22, 25, 21, 24⟩, ⟨23, 25, 19, 25⟩, ⟨20, 27, 18, 26⟩] [],
  .pairs 2126 [⟨19, 27, 19, 26⟩, ⟨26, 27, 17, 23⟩, ⟨23, 28, 17, 24⟩] [],
  .div 38,
  .pairs 2130 [⟨22, 25, 20, 25⟩, ⟨21, 27, 16, 27⟩, ⟨21, 26, 21, 24⟩] [],
  .div 41,
  .pairs 2134 [⟨23, 26, 17, 26⟩, ⟨25, 27, 20, 21⟩, ⟨26, 27, 13, 27⟩] [],
  .pairs 2136 [⟨22, 26, 19, 25⟩, ⟨21, 27, 20, 24⟩] [],
  .pairs 2138 [⟨25, 26, 23, 19⟩, ⟨20, 27, 17, 27⟩, ⟨23, 27, 23, 20⟩] [],
  .pairs 2140 [⟨21, 26, 20, 25⟩, ⟨23, 27, 16, 26⟩, ⟨24, 26, 24, 19⟩] [],
  .pairs 2142 [⟨25, 26, 21, 21⟩, ⟨19, 27, 18, 27⟩, ⟨22, 27, 18, 25⟩] [],
  .pairs 2144 [⟨22, 26, 18, 26⟩, ⟨17, 29, 17, 27⟩] [],
  .div 37,
  .pairs 2148 [⟨24, 26, 22, 21⟩, ⟨21, 27, 19, 25⟩] [],
  .div 43,
  .pairs 2152 [⟨24, 25, 24, 20⟩, ⟨20, 26, 20, 26⟩, ⟨24, 26, 21, 22⟩] [],
  .pairs 2154 [⟨24, 25, 23, 21⟩, ⟨22, 29, 16, 25⟩, ⟨23, 27, 21, 22⟩] [],
  .pairs 2156 [⟨24, 25, 22, 22⟩, ⟨23, 26, 22, 22⟩, ⟨24, 26, 20, 23⟩] [],
  .pairs 2158 [⟨23, 25, 23, 22⟩, ⟨19, 30, 11, 29⟩, ⟨24, 25, 21, 23⟩] [],
  .div 36]

theorem table9_ok : chunkOK 961 table9 = true := by decide +kernel

/-- Certificates for `b = 1081, ..., 1200`. -/
def table10 : List Cert := [
  .pairs 2162 [⟨23, 24, 23, 23⟩, ⟨23, 26, 21, 23⟩, ⟨22, 27, 16, 27⟩] [],
  .pairs 2164 [⟨23, 24, 22, 24⟩, ⟨24, 26, 18, 25⟩, ⟨22, 26, 22, 23⟩] [],
  .pairs 2166 [⟨23, 25, 21, 24⟩, ⟨22, 27, 21, 23⟩, ⟨23, 28, 13, 28⟩] [],
  .pairs 2168 [⟨22, 25, 22, 24⟩, ⟨25, 27, 25, 17⟩, ⟨24, 26, 17, 26⟩] [],
  .div 35,
  .pairs 2172 [⟨22, 26, 21, 24⟩, ⟨21, 27, 17, 27⟩] [],
  .pairs 2174 [⟨22, 25, 21, 25⟩, ⟨19, 29, 16, 27⟩, ⟨26, 27, 20, 21⟩] [],
  .div 34,
  .div 33,
  .pairs 2180 [⟨22, 26, 20, 25⟩, ⟨19, 27, 19, 27⟩] [],
  .pairs 2182 [⟨21, 26, 21, 25⟩, ⟨23, 28, 17, 25⟩, ⟨25, 29, 10, 29⟩] [],
  .div 39,
  .pairs 2186 [⟨25, 26, 25, 18⟩, ⟨23, 27, 17, 26⟩, ⟨22, 27, 19, 25⟩] [],
  .pairs 2188 [⟨22, 26, 19, 26⟩, ⟨25, 27, 20, 22⟩] [],
  .pairs 2190 [⟨25, 26, 23, 20⟩, ⟨21, 27, 20, 25⟩, ⟨24, 27, 22, 21⟩] [],
  .pairs 2192 [⟨21, 26, 20, 26⟩, ⟨23, 27, 23, 21⟩, ⟨24, 26, 24, 20⟩] [],
  .pairs 2194 [⟨25, 26, 21, 22⟩, ⟨23, 27, 16, 27⟩, ⟨27, 28, 23, 17⟩] [],
  .pairs 2196 [⟨24, 26, 23, 21⟩, ⟨25, 27, 18, 24⟩] [],
  .pairs 2198 [⟨25, 26, 19, 24⟩, ⟨21, 28, 19, 25⟩, ⟨23, 28, 21, 22⟩] [],
  .div 44,
  .pairs 2202 [⟨24, 25, 24, 21⟩, ⟨23, 26, 23, 22⟩, ⟨24, 27, 20, 23⟩] [],
  .div 38,
  .pairs 2206 [⟨24, 25, 22, 23⟩, ⟨22, 27, 17, 27⟩, ⟨25, 28, 15, 26⟩] [],
  .div 46,
  .pairs 2210 [⟨23, 24, 23, 24⟩, ⟨22, 27, 22, 23⟩, ⟨27, 28, 15, 25⟩] [],
  .pairs 2212 [⟨23, 25, 22, 24⟩, ⟨24, 26, 19, 25⟩] [],
  .div 41,
  .pairs 2216 [⟨23, 25, 21, 25⟩, ⟨22, 26, 22, 24⟩] [],
  .pairs 2218 [⟨22, 25, 22, 25⟩, ⟨20, 27, 19, 27⟩, ⟨26, 27, 25, 17⟩] [],
  .div 37,
  .pairs 2222 [⟨25, 27, 25, 18⟩, ⟨26, 27, 23, 19⟩, ⟨18, 29, 15, 29⟩] [],
  .pairs 2224 [⟨22, 26, 21, 25⟩, ⟨23, 27, 19, 25⟩] [],
  .pairs 2226 [⟨23, 26, 19, 26⟩, ⟨24, 27, 16, 27⟩, ⟨25, 27, 24, 19⟩] [],
  .pairs 2228 [⟨26, 27, 20, 22⟩, ⟨23, 28, 18, 25⟩, ⟨22, 28, 15, 28⟩] [],
  .pairs 2230 [⟨22, 27, 20, 25⟩, ⟨25, 27, 23, 20⟩, ⟨26, 29, 15, 25⟩] [],
  .div 36,
  .pairs 2234 [⟨21, 26, 21, 26⟩, ⟨25, 27, 22, 21⟩, ⟨23, 28, 23, 21⟩] [],
  .div 43,
  .pairs 2238 [⟨25, 26, 25, 19⟩, ⟨24, 27, 23, 21⟩, ⟨25, 27, 21, 22⟩] [],
  .div 35,
  .pairs 2242 [⟨25, 26, 23, 21⟩, ⟨25, 27, 20, 23⟩, ⟨27, 28, 27, 14⟩] [],
  .div 34,
  .pairs 2246 [⟨25, 26, 21, 23⟩, ⟨23, 27, 23, 22⟩, ⟨27, 28, 25, 16⟩] [],
  .pairs 2248 [⟨24, 26, 23, 22⟩, ⟨21, 29, 19, 25⟩] [],
  .div 45,
  .pairs 2252 [⟨24, 25, 24, 22⟩, ⟨24, 26, 22, 23⟩, ⟨25, 26, 18, 26⟩] [],
  .pairs 2254 [⟨24, 25, 23, 23⟩, ⟨23, 26, 23, 23⟩, ⟨21, 28, 19, 26⟩] [],
  .div 47,
  .pairs 2258 [⟨23, 25, 23, 24⟩, ⟨18, 29, 16, 29⟩, ⟨24, 25, 21, 25⟩] [],
  .pairs 2260 [⟨23, 26, 22, 24⟩, ⟨27, 28, 18, 23⟩, ⟨24, 26, 20, 25⟩] [],
  .div 39,
  .pairs 2264 [⟨24, 26, 19, 26⟩, ⟨21, 29, 18, 26⟩] [],
  .pairs 2266 [⟨23, 26, 21, 25⟩, ⟨27, 28, 15, 26⟩, ⟨23, 29, 19, 24⟩] [],
  .div 42,
  .pairs 2270 [⟨23, 27, 20, 25⟩, ⟨26, 27, 26, 17⟩, ⟨25, 28, 23, 20⟩] [],
  .pairs 2272 [⟨23, 26, 20, 26⟩, ⟨20, 28, 19, 27⟩, ⟨22, 28, 16, 28⟩] [],
  .pairs 2274 [⟨22, 27, 21, 25⟩, ⟨24, 27, 17, 27⟩, ⟨23, 28, 19, 25⟩] [],
  .pairs 2276 [⟨22, 26, 21, 26⟩, ⟨25, 27, 25, 19⟩] [],
  .pairs 2278 [⟨23, 27, 19, 26⟩, ⟨26, 27, 22, 21⟩, ⟨23, 30, 13, 28⟩] [],
  .div 38,
  .pairs 2282 [⟨26, 27, 20, 23⟩, ⟨21, 28, 21, 25⟩, ⟨25, 28, 21, 22⟩] [],
  .pairs 2284 [⟨22, 27, 20, 26⟩, ⟨25, 27, 23, 21⟩, ⟨23, 28, 18, 26⟩] [],
  .pairs 2286 [⟨21, 27, 21, 26⟩, ⟨26, 27, 18, 25⟩, ⟨22, 29, 19, 25⟩] [],
  .div 44,
  .pairs 2290 [⟨25, 26, 25, 20⟩, ⟨19, 28, 19, 28⟩, ⟨26, 27, 16, 27⟩] [],
  .pairs 2292 [⟨25, 26, 24, 21⟩, ⟨24, 27, 23, 22⟩, ⟨25, 27, 21, 23⟩] [],
  .div 37,
  .div 41,
  .pairs 2298 [⟨25, 26, 21, 24⟩, ⟨21, 27, 20, 27⟩, ⟨24, 27, 22, 23⟩] [],
  .div 46,
  .pairs 2302 [⟨24, 25, 24, 23⟩, ⟨25, 26, 19, 26⟩, ⟨27, 28, 25, 17⟩] [],
  .div 36,
  .pairs 2306 [⟨24, 25, 22, 25⟩, ⟨23, 26, 23, 24⟩, ⟨27, 28, 23, 19⟩] [],
  .pairs 2308 [⟨23, 25, 23, 25⟩, ⟨24, 26, 21, 25⟩] [],
  .div 35,
  .div 34,
  .pairs 2314 [⟨25, 28, 25, 19⟩, ⟨22, 29, 17, 27⟩, ⟨27, 28, 19, 23⟩] [],
  .pairs 2316 [⟨23, 27, 21, 25⟩, ⟨22, 28, 17, 28⟩] [],
  .pairs 2318 [⟨23, 26, 21, 26⟩, ⟨25, 28, 15, 28⟩, ⟨22, 27, 22, 25⟩] [],
  .div 40,
  .div 43,
  .pairs 2324 [⟨23, 27, 20, 26⟩, ⟨22, 28, 21, 25⟩] [],
  .pairs 2326 [⟨26, 27, 25, 19⟩, ⟨25, 28, 23, 21⟩, ⟨20, 29, 19, 27⟩] [],
  .pairs 2328 [⟨22, 27, 21, 26⟩, ⟨20, 28, 19, 28⟩, ⟨24, 28, 24, 21⟩] [],
  .pairs 2330 [⟨25, 27, 25, 20⟩, ⟨26, 27, 23, 21⟩, ⟨23, 28, 19, 26⟩] [],
  .pairs 2332 [⟨23, 27, 19, 27⟩, ⟨26, 28, 19, 24⟩] [],
  .pairs 2334 [⟨25, 27, 24, 21⟩, ⟨26, 27, 21, 23⟩, ⟨26, 29, 17, 25⟩] [],
  .pairs 2336 [⟨26, 27, 20, 24⟩, ⟨24, 28, 23, 22⟩, ⟨22, 28, 20, 26⟩] [],
  .pairs 2338 [⟨22, 27, 20, 27⟩, ⟨25, 27, 23, 22⟩, ⟨25, 28, 21, 23⟩] [],
  .div 39,
  .pairs 2342 [⟨25, 26, 25, 21⟩, ⟨25, 27, 22, 23⟩, ⟨26, 27, 17, 27⟩] [],
  .pairs 2344 [⟨25, 26, 24, 22⟩, ⟨24, 28, 22, 23⟩, ⟨25, 28, 20, 24⟩] [],
  .pairs 2346 [⟨25, 26, 23, 23⟩, ⟨24, 27, 23, 23⟩, ⟨25, 27, 21, 24⟩] [],
  .pairs 2348 [⟨24, 26, 24, 23⟩, ⟨21, 29, 20, 26⟩] [],
  .div 47,
  .div 42,
  .pairs 2354 [⟨24, 25, 23, 25⟩, ⟨29, 30, 23, 17⟩, ⟨23, 27, 23, 24⟩] [],
  .div 38,
  .pairs 2358 [⟨23, 26, 23, 25⟩, ⟨24, 27, 21, 25⟩, ⟨25, 27, 18, 27⟩] [],
  .pairs 2360 [⟨24, 26, 21, 26⟩, ⟨23, 29, 16, 28⟩] [],
  .pairs 2362 [⟨23, 27, 22, 25⟩, ⟨26, 29, 22, 21⟩, ⟨25, 28, 17, 27⟩] [],
  .pairs 2364 [⟨23, 26, 22, 26⟩, ⟨24, 27, 20, 26⟩, ⟨26, 28, 25, 19⟩] [],
  .pairs 2366 [⟨21, 28, 19, 28⟩, ⟨29, 30, 17, 23⟩, ⟨23, 28, 21, 25⟩] [],
  .div 37,
  .pairs 2370 [⟨23, 27, 21, 26⟩, ⟨19, 30, 15, 30⟩, ⟨25, 28, 25, 20⟩] [],
  .pairs 2372 [⟨22, 27, 22, 26⟩, ⟨27, 28, 18, 25⟩, ⟨26, 28, 23, 21⟩] [],
  .pairs 2374 [⟨27, 28, 17, 26⟩, ⟨22, 29, 21, 25⟩, ⟨23, 30, 19, 25⟩] [],
  .div 36,
  .div 41,
  .div 35,
  .pairs 2382 [⟨22, 27, 21, 27⟩, ⟨25, 28, 23, 22⟩, ⟨23, 29, 19, 26⟩] [],
  .pairs 2384 [⟨25, 27, 25, 21⟩, ⟨24, 28, 24, 22⟩] [],
  .pairs 2386 [⟨26, 27, 22, 23⟩, ⟨23, 28, 19, 27⟩, ⟨27, 29, 27, 16⟩] [],
  .pairs 2388 [⟨25, 27, 24, 22⟩, ⟨26, 28, 19, 25⟩] [],
  .pairs 2390 [⟨26, 27, 20, 25⟩, ⟨21, 29, 21, 26⟩, ⟨25, 30, 25, 19⟩] [],
  .div 46,
  .pairs 2394 [⟨25, 26, 25, 22⟩, ⟨24, 27, 24, 23⟩, ⟨26, 27, 18, 27⟩] [],
  .pairs 2396 [⟨25, 26, 24, 23⟩, ⟨25, 27, 22, 24⟩, ⟨26, 28, 17, 27⟩] [],
  .pairs 2398 [⟨25, 26, 23, 24⟩, ⟨27, 29, 24, 19⟩, ⟨26, 29, 16, 27⟩] [],
  .div 40]

theorem table10_ok : chunkOK 1081 table10 = true := by decide +kernel

/-- Certificates for `b = 1201, ..., 1320`. -/
def table11 : List Cert := [
  .pairs 2402 [⟨24, 25, 24, 25⟩, ⟨25, 26, 21, 26⟩, ⟨20, 29, 18, 29⟩] [],
  .pairs 2404 [⟨24, 26, 23, 25⟩, ⟨25, 27, 20, 26⟩] [],
  .pairs 2406 [⟨24, 27, 22, 25⟩, ⟨23, 30, 21, 24⟩, ⟨25, 28, 19, 26⟩] [],
  .div 43,
  .pairs 2410 [⟨23, 26, 23, 26⟩, ⟨27, 28, 27, 17⟩, ⟨25, 29, 25, 20⟩] [],
  .pairs 2412 [⟨24, 27, 21, 26⟩, ⟨21, 30, 16, 29⟩, ⟨23, 28, 22, 25⟩] [],
  .pairs 2414 [⟨27, 28, 25, 19⟩, ⟨26, 29, 23, 21⟩, ⟨22, 31, 14, 29⟩] [],
  .pairs 2416 [⟨23, 27, 22, 26⟩, ⟨24, 28, 20, 26⟩] [],
  .div 39,
  .pairs 2420 [⟨26, 28, 25, 20⟩, ⟨19, 31, 18, 28⟩] [],
  .pairs 2422 [⟨23, 28, 21, 26⟩, ⟨29, 30, 19, 22⟩, ⟨27, 28, 21, 23⟩] [],
  .pairs 2424 [⟨23, 27, 21, 27⟩, ⟨22, 28, 22, 26⟩] [],
  .pairs 2426 [⟨22, 27, 22, 27⟩, ⟨25, 28, 25, 21⟩, ⟨27, 28, 19, 25⟩] [],
  .pairs 2428 [⟨26, 28, 23, 22⟩, ⟨23, 29, 20, 26⟩] [],
  .div 45,
  .div 38,
  .pairs 2434 [⟨26, 27, 25, 21⟩, ⟨25, 29, 22, 23⟩, ⟨23, 30, 19, 26⟩] [],
  .div 42,
  .pairs 2438 [⟨25, 27, 25, 22⟩, ⟨26, 27, 23, 23⟩, ⟨25, 28, 23, 23⟩] [],
  .pairs 2440 [⟨26, 27, 22, 24⟩, ⟨24, 28, 24, 23⟩, ⟨26, 28, 20, 25⟩] [],
  .div 37,
  .div 47,
  .pairs 2446 [⟨25, 26, 25, 23⟩, ⟨25, 27, 23, 24⟩, ⟨26, 27, 19, 27⟩] [],
  .div 36,
  .div 35,
  .pairs 2452 [⟨24, 26, 24, 25⟩, ⟨23, 29, 18, 28⟩] [],
  .pairs 2454 [⟨24, 27, 23, 25⟩, ⟨26, 29, 26, 19⟩, ⟨21, 30, 17, 29⟩] [],
  .pairs 2456 [⟨24, 26, 23, 26⟩, ⟨27, 29, 24, 20⟩] [],
  .pairs 2458 [⟨25, 27, 20, 27⟩, ⟨22, 31, 15, 29⟩, ⟨24, 29, 21, 25⟩] [],
  .div 41,
  .pairs 2462 [⟨23, 27, 23, 26⟩, ⟨26, 29, 15, 29⟩, ⟨25, 28, 19, 27⟩] [],
  .div 44,
  .pairs 2466 [⟨24, 27, 21, 27⟩, ⟨26, 29, 24, 21⟩, ⟨23, 30, 21, 25⟩] [],
  .pairs 2468 [⟨23, 28, 22, 26⟩, ⟨28, 30, 28, 15⟩, ⟨25, 29, 25, 21⟩] [],
  .pairs 2470 [⟨23, 27, 22, 27⟩, ⟨25, 30, 23, 22⟩, ⟨27, 28, 25, 20⟩] [],
  .pairs 2472 [⟨24, 28, 20, 27⟩, ⟨27, 29, 20, 24⟩] [],
  .pairs 2474 [⟨27, 28, 23, 22⟩, ⟨22, 29, 18, 29⟩, ⟨20, 31, 20, 27⟩] [],
  .pairs 2476 [⟨26, 28, 25, 21⟩, ⟨25, 29, 24, 22⟩] [],
  .pairs 2478 [⟨23, 28, 21, 27⟩, ⟨26, 29, 22, 23⟩, ⟨27, 28, 21, 24⟩] [],
  .div 40,
  .pairs 2482 [⟨25, 28, 25, 22⟩, ⟨29, 30, 19, 23⟩, ⟨27, 28, 19, 26⟩] [],
  .div 46,
  .pairs 2486 [⟨26, 27, 26, 21⟩, ⟨27, 28, 17, 28⟩, ⟨29, 30, 17, 25⟩] [],
  .pairs 2488 [⟨26, 27, 25, 22⟩, ⟨23, 28, 20, 28⟩, ⟨26, 28, 22, 24⟩] [],
  .pairs 2490 [⟨26, 27, 24, 23⟩, ⟨21, 31, 15, 30⟩, ⟨22, 29, 21, 27⟩] [],
  .pairs 2492 [⟨25, 27, 25, 23⟩, ⟨22, 28, 21, 28⟩] [],
  .div 43,
  .div 39,
  .pairs 2498 [⟨25, 26, 25, 24⟩, ⟨23, 29, 19, 28⟩, ⟨26, 27, 20, 27⟩] [],
  .div 50,
  .pairs 2502 [⟨25, 26, 23, 26⟩, ⟨24, 27, 24, 25⟩, ⟨26, 29, 18, 27⟩] [],
  .pairs 2504 [⟨24, 26, 24, 26⟩, ⟨25, 27, 22, 26⟩] [],
  .pairs 2506 [⟨25, 28, 21, 26⟩, ⟨26, 31, 16, 27⟩, ⟨24, 29, 22, 25⟩] [],
  .div 38,
  .pairs 2510 [⟨23, 29, 18, 29⟩, ⟨25, 30, 25, 21⟩, ⟨28, 29, 21, 23⟩] [],
  .pairs 2512 [⟨24, 28, 22, 26⟩, ⟨21, 31, 17, 29⟩] [],
  .pairs 2514 [⟨24, 27, 22, 27⟩, ⟨26, 29, 16, 29⟩, ⟨23, 28, 23, 26⟩] [],
  .div 37,
  .pairs 2518 [⟨25, 28, 19, 28⟩, ⟨22, 29, 19, 29⟩, ⟨27, 29, 23, 22⟩] [],
  .div 36,
  .pairs 2522 [⟨27, 28, 27, 19⟩, ⟨19, 30, 19, 30⟩, ⟨23, 30, 17, 29⟩] [],
  .pairs 2524 [⟨23, 28, 22, 27⟩, ⟨26, 29, 24, 22⟩, ⟨27, 28, 26, 20⟩] [],
  .pairs 2526 [⟨27, 28, 25, 21⟩, ⟨23, 30, 21, 26⟩, ⟨25, 29, 25, 22⟩] [],
  .pairs 2528 [⟨24, 28, 20, 28⟩, ⟨27, 31, 25, 19⟩] [],
  .pairs 2530 [⟨27, 28, 23, 23⟩, ⟨26, 29, 23, 23⟩, ⟨25, 30, 23, 23⟩] [],
  .pairs 2532 [⟨26, 28, 25, 22⟩, ⟨23, 29, 21, 27⟩] [],
  .pairs 2534 [⟨23, 28, 21, 28⟩, ⟨22, 29, 22, 27⟩, ⟨27, 28, 21, 25⟩] [],
  .pairs 2536 [⟨22, 28, 22, 28⟩, ⟨25, 31, 16, 28⟩] [],
  .div 47,
  .pairs 2540 [⟨26, 27, 26, 22⟩, ⟨27, 28, 18, 28⟩, ⟨26, 28, 23, 24⟩] [],
  .div 41,
  .pairs 2544 [⟨26, 27, 24, 24⟩, ⟨25, 28, 24, 24⟩, ⟨26, 28, 22, 25⟩] [],
  .pairs 2546 [⟨25, 27, 25, 24⟩, ⟨26, 27, 23, 25⟩, ⟨29, 30, 17, 26⟩] [],
  .div 49,
  .pairs 2550 [⟨25, 26, 25, 25⟩, ⟨25, 27, 24, 25⟩, ⟨26, 27, 21, 27⟩] [],
  .div 44,
  .pairs 2554 [⟨25, 27, 23, 26⟩, ⟨26, 29, 19, 27⟩, ⟨23, 30, 19, 28⟩] [],
  .pairs 2556 [⟨24, 27, 24, 26⟩, ⟨26, 28, 19, 28⟩, ⟨23, 29, 19, 29⟩] [],
  .pairs 2558 [⟨25, 27, 22, 27⟩, ⟨23, 30, 23, 25⟩, ⟨28, 29, 26, 19⟩] [],
  .div 40,
  .pairs 2562 [⟨24, 27, 23, 27⟩, ⟨22, 29, 20, 29⟩, ⟨25, 28, 21, 27⟩] [],
  .pairs 2564 [⟨21, 29, 21, 29⟩, ⟨26, 30, 17, 28⟩] [],
  .pairs 2566 [⟨23, 29, 23, 26⟩, ⟨26, 29, 17, 29⟩, ⟨24, 31, 16, 29⟩] [],
  .pairs 2568 [⟨24, 28, 22, 27⟩, ⟨27, 29, 25, 21⟩] [],
  .pairs 2570 [⟨23, 28, 23, 27⟩, ⟨26, 29, 26, 21⟩, ⟨28, 29, 20, 25⟩] [],
  .pairs 2572 [⟨27, 29, 24, 22⟩, ⟨26, 30, 16, 29⟩] [],
  .div 39,
  .div 46,
  .pairs 2578 [⟨27, 28, 27, 20⟩, ⟨26, 31, 15, 29⟩, ⟨23, 29, 22, 27⟩] [],
  .div 43,
  .pairs 2582 [⟨27, 28, 25, 22⟩, ⟨26, 29, 24, 23⟩, ⟨23, 30, 17, 30⟩] [],
  .div 38,
  .pairs 2586 [⟨27, 28, 23, 24⟩, ⟨23, 30, 21, 27⟩, ⟨27, 30, 19, 26⟩] [],
  .pairs 2588 [⟨26, 28, 25, 23⟩, ⟨27, 29, 20, 26⟩] [],
  .div 37,
  .div 36,
  .pairs 2594 [⟨26, 27, 26, 23⟩, ⟨25, 28, 25, 24⟩, ⟨27, 28, 19, 28⟩] [],
  .pairs 2596 [⟨26, 27, 25, 24⟩, ⟨27, 29, 18, 28⟩, ⟨26, 28, 23, 25⟩] [],
  .pairs 2598 [⟨26, 27, 24, 25⟩, ⟨20, 31, 20, 29⟩, ⟨22, 31, 21, 27⟩] [],
  .div 50,
  .pairs 2602 [⟨25, 26, 25, 26⟩, ⟨23, 29, 20, 29⟩, ⟨26, 27, 22, 27⟩] [],
  .div 42,
  .pairs 2606 [⟨25, 28, 23, 26⟩, ⟨22, 29, 21, 29⟩, ⟨19, 31, 18, 31⟩] [],
  .pairs 2608 [⟨25, 27, 23, 27⟩, ⟨24, 28, 24, 26⟩] [],
  .div 45,
  .pairs 2612 [⟨25, 28, 22, 27⟩, ⟨26, 29, 19, 28⟩, ⟨24, 29, 23, 26⟩] [],
  .pairs 2614 [⟨28, 29, 27, 19⟩, ⟨23, 30, 19, 29⟩, ⟨24, 31, 17, 29⟩] [],
  .pairs 2616 [⟨24, 28, 23, 27⟩, ⟨25, 29, 21, 27⟩] [],
  .pairs 2618 [⟨25, 28, 21, 28⟩, ⟨26, 29, 18, 29⟩, ⟨27, 29, 27, 20⟩] [],
  .pairs 2620 [⟨28, 29, 24, 22⟩, ⟨25, 30, 20, 27⟩, ⟨22, 30, 20, 29⟩] [],
  .pairs 2622 [⟨24, 29, 22, 27⟩, ⟨21, 30, 21, 29⟩, ⟨26, 31, 23, 23⟩] [],
  .div 41,
  .pairs 2626 [⟨23, 28, 23, 28⟩, ⟨22, 31, 16, 31⟩, ⟨28, 29, 21, 25⟩] [],
  .pairs 2628 [⟨26, 29, 26, 22⟩, ⟨28, 29, 20, 26⟩, ⟨23, 30, 18, 30⟩] [],
  .pairs 2630 [⟨27, 29, 24, 23⟩, ⟨25, 30, 25, 23⟩, ⟨28, 29, 19, 27⟩] [],
  .div 47,
  .pairs 2634 [⟨27, 28, 27, 21⟩, ⟨26, 29, 25, 23⟩, ⟨27, 30, 21, 25⟩] [],
  .pairs 2636 [⟨27, 28, 26, 22⟩, ⟨28, 30, 16, 29⟩, ⟨23, 29, 22, 28⟩] [],
  .pairs 2638 [⟨27, 28, 25, 23⟩, ⟨30, 31, 14, 29⟩, ⟨27, 29, 22, 25⟩] [],
  .div 40]

theorem table11_ok : chunkOK 1201 table11 = true := by decide +kernel

/-- Certificates for `b = 1321, ..., 1440`. -/
def table12 : List Cert := [
  .pairs 2642 [⟨27, 28, 23, 25⟩, ⟨29, 30, 29, 16⟩, ⟨20, 31, 18, 31⟩] [],
  .pairs 2644 [⟨26, 28, 25, 24⟩, ⟨19, 31, 19, 31⟩] [],
  .div 49,
  .pairs 2648 [⟨26, 27, 26, 24⟩, ⟨27, 28, 20, 28⟩, ⟨26, 28, 24, 25⟩] [],
  .pairs 2650 [⟨26, 27, 25, 25⟩, ⟨25, 28, 25, 25⟩, ⟨25, 29, 24, 25⟩] [],
  .div 39,
  .pairs 2654 [⟨25, 27, 25, 26⟩, ⟨26, 27, 23, 27⟩, ⟨29, 30, 23, 22⟩] [],
  .pairs 2656 [⟨25, 28, 24, 26⟩, ⟨26, 28, 22, 27⟩, ⟨29, 30, 22, 23⟩] [],
  .pairs 2658 [⟨25, 27, 24, 27⟩, ⟨26, 29, 21, 27⟩, ⟨27, 30, 27, 20⟩] [],
  .div 38,
  .pairs 2662 [⟨25, 28, 23, 27⟩, ⟨29, 30, 19, 26⟩, ⟨25, 31, 21, 26⟩] [],
  .div 37,
  .div 43,
  .div 46,
  .pairs 2670 [⟨24, 29, 23, 27⟩, ⟨26, 29, 19, 29⟩, ⟨25, 30, 21, 27⟩] [],
  .pairs 2672 [⟨24, 28, 23, 28⟩, ⟨23, 31, 19, 29⟩] [],
  .pairs 2674 [⟨25, 29, 21, 28⟩, ⟨23, 30, 19, 30⟩, ⟨28, 29, 26, 21⟩] [],
  .pairs 2676 [⟨27, 29, 27, 21⟩, ⟨24, 30, 22, 27⟩] [],
  .pairs 2678 [⟨28, 29, 24, 23⟩, ⟨23, 30, 23, 27⟩, ⟨21, 31, 18, 31⟩] [],
  .pairs 2680 [⟨24, 29, 22, 28⟩, ⟨25, 30, 20, 28⟩, ⟨27, 29, 26, 22⟩] [],
  .pairs 2682 [⟨23, 29, 23, 28⟩, ⟨21, 30, 21, 30⟩, ⟨20, 31, 19, 31⟩] [],
  .pairs 2684 [⟨27, 29, 25, 23⟩, ⟨26, 30, 17, 30⟩] [],
  .pairs 2686 [⟨26, 29, 26, 23⟩, ⟨28, 29, 20, 27⟩, ⟨30, 31, 21, 23⟩] [],
  .div 42,
  .pairs 2690 [⟨27, 28, 27, 22⟩, ⟨25, 30, 25, 24⟩, ⟨28, 29, 18, 29⟩] [],
  .pairs 2692 [⟨27, 28, 26, 23⟩, ⟨26, 29, 25, 24⟩, ⟨23, 30, 22, 28⟩] [],
  .pairs 2694 [⟨27, 28, 25, 24⟩, ⟨27, 30, 21, 26⟩, ⟨26, 31, 22, 25⟩] [],
  .pairs 2696 [⟨26, 28, 26, 24⟩, ⟨27, 29, 22, 26⟩] [],
  .pairs 2698 [⟨27, 28, 23, 26⟩, ⟨26, 29, 24, 25⟩, ⟨30, 31, 15, 29⟩] [],
  .div 45,
  .pairs 2702 [⟨26, 27, 26, 25⟩, ⟨27, 28, 21, 28⟩, ⟨29, 30, 29, 17⟩] [],
  .div 52,
  .div 41,
  .pairs 2708 [⟨25, 27, 25, 27⟩, ⟨26, 28, 23, 27⟩] [],
  .pairs 2710 [⟨26, 29, 22, 27⟩, ⟨24, 31, 19, 29⟩, ⟨25, 30, 23, 26⟩] [],
  .pairs 2712 [⟨25, 28, 24, 27⟩, ⟨26, 28, 22, 28⟩, ⟨24, 30, 24, 26⟩] [],
  .pairs 2714 [⟨29, 30, 23, 23⟩, ⟨27, 31, 25, 22⟩, ⟨22, 31, 18, 31⟩] [],
  .pairs 2716 [⟨25, 29, 23, 27⟩, ⟨28, 30, 26, 21⟩] [],
  .pairs 2718 [⟨25, 28, 23, 28⟩, ⟨27, 30, 27, 21⟩, ⟨24, 29, 24, 27⟩] [],
  .div 40,
  .pairs 2722 [⟨26, 29, 20, 29⟩, ⟨20, 31, 20, 31⟩, ⟨22, 31, 21, 29⟩] [],
  .pairs 2724 [⟨25, 29, 22, 28⟩, ⟨22, 30, 21, 30⟩] [],
  .div 47,
  .div 44,
  .div 39,
  .pairs 2732 [⟨25, 29, 21, 29⟩, ⟨26, 30, 26, 23⟩] [],
  .pairs 2734 [⟨27, 29, 27, 22⟩, ⟨26, 31, 18, 29⟩, ⟨28, 29, 25, 23⟩] [],
  .div 38,
  .div 37,
  .pairs 2740 [⟨23, 29, 23, 29⟩, ⟨26, 30, 25, 24⟩] [],
  .pairs 2742 [⟨27, 29, 25, 24⟩, ⟨27, 30, 23, 25⟩, ⟨30, 31, 24, 21⟩] [],
  .div 49,
  .pairs 2746 [⟨27, 28, 27, 23⟩, ⟨26, 31, 23, 25⟩, ⟨27, 29, 24, 25⟩] [],
  .pairs 2748 [⟨27, 28, 26, 24⟩, ⟨24, 30, 21, 29⟩, ⟨26, 30, 24, 25⟩] [],
  .pairs 2750 [⟨27, 28, 25, 25⟩, ⟨26, 29, 25, 25⟩, ⟨25, 30, 25, 25⟩] [],
  .div 43,
  .div 51,
  .pairs 2756 [⟨26, 27, 26, 26⟩, ⟨27, 28, 22, 28⟩, ⟨26, 28, 25, 26⟩] [],
  .pairs 2758 [⟨26, 27, 25, 27⟩, ⟨25, 29, 25, 26⟩, ⟨22, 31, 19, 31⟩] [],
  .div 46,
  .pairs 2762 [⟨25, 28, 25, 27⟩, ⟨26, 29, 23, 27⟩, ⟨27, 29, 20, 29⟩] [],
  .pairs 2764 [⟨26, 28, 23, 28⟩, ⟨23, 31, 21, 29⟩] [],
  .pairs 2766 [⟨25, 29, 24, 27⟩, ⟨23, 30, 21, 30⟩, ⟨27, 30, 19, 29⟩] [],
  .pairs 2768 [⟨25, 28, 24, 28⟩, ⟨26, 29, 22, 28⟩, ⟨22, 30, 22, 30⟩] [],
  .pairs 2770 [⟨25, 30, 23, 27⟩, ⟨27, 31, 18, 29⟩, ⟨29, 30, 25, 22⟩] [],
  .div 42,
  .pairs 2774 [⟨25, 29, 23, 28⟩, ⟨26, 29, 21, 29⟩, ⟨31, 32, 21, 23⟩] [],
  .pairs 2776 [⟨24, 29, 24, 28⟩, ⟨28, 30, 26, 22⟩, ⟨29, 30, 22, 25⟩] [],
  .pairs 2778 [⟨27, 30, 27, 22⟩, ⟨24, 31, 23, 27⟩, ⟨26, 31, 26, 23⟩] [],
  .pairs 2780 [⟨25, 30, 22, 28⟩, ⟨26, 30, 20, 29⟩, ⟨23, 31, 20, 30⟩] [],
  .pairs 2782 [⟨25, 29, 22, 29⟩, ⟨29, 30, 19, 28⟩, ⟨28, 31, 22, 25⟩] [],
  .div 48,
  .pairs 2786 [⟨24, 29, 23, 29⟩, ⟨29, 30, 17, 30⟩, ⟨24, 31, 18, 31⟩] [],
  .div 41,
  .div 45,
  .pairs 2792 [⟨27, 29, 27, 23⟩, ⟨26, 30, 26, 24⟩] [],
  .pairs 2794 [⟨28, 29, 24, 25⟩, ⟨30, 31, 29, 17⟩, ⟨23, 31, 23, 28⟩] [],
  .pairs 2796 [⟨27, 29, 26, 24⟩, ⟨24, 30, 22, 29⟩] [],
  .pairs 2798 [⟨28, 29, 22, 27⟩, ⟨23, 30, 23, 29⟩, ⟨25, 31, 20, 29⟩] [],
  .div 40,
  .pairs 2802 [⟨27, 28, 27, 24⟩, ⟨26, 29, 26, 25⟩, ⟨27, 30, 23, 26⟩] [],
  .pairs 2804 [⟨27, 28, 26, 25⟩, ⟨28, 30, 19, 29⟩, ⟨27, 29, 24, 26⟩] [],
  .pairs 2806 [⟨27, 28, 25, 26⟩, ⟨26, 31, 17, 31⟩, ⟨24, 31, 21, 29⟩] [],
  .div 39,
  .pairs 2810 [⟨26, 27, 26, 27⟩, ⟨27, 28, 23, 28⟩, ⟨25, 30, 25, 26⟩] [],
  .div 38,
  .pairs 2814 [⟨26, 29, 24, 27⟩, ⟨28, 31, 27, 21⟩, ⟨29, 31, 25, 22⟩] [],
  .div 44,
  .pairs 2818 [⟨25, 28, 25, 28⟩, ⟨26, 31, 22, 27⟩, ⟨27, 32, 19, 28⟩] [],
  .div 47,
  .pairs 2822 [⟨29, 30, 29, 19⟩, ⟨25, 31, 18, 31⟩, ⟨30, 31, 15, 31⟩] [],
  .pairs 2824 [⟨25, 29, 24, 28⟩, ⟨26, 30, 22, 28⟩] [],
  .pairs 2826 [⟨26, 29, 22, 29⟩, ⟨23, 31, 21, 30⟩, ⟨27, 30, 19, 30⟩] [],
  .pairs 2828 [⟨28, 30, 28, 21⟩, ⟨23, 33, 17, 31⟩] [],
  .pairs 2830 [⟨25, 30, 23, 28⟩, ⟨27, 31, 26, 23⟩, ⟨29, 30, 25, 23⟩] [],
  .pairs 2832 [⟨25, 29, 23, 29⟩, ⟨24, 30, 24, 28⟩] [],
  .pairs 2834 [⟨24, 29, 24, 29⟩, ⟨29, 30, 23, 25⟩, ⟨24, 31, 19, 31⟩] [],
  .pairs 2836 [⟨28, 30, 26, 23⟩, ⟨25, 31, 22, 28⟩] [],
  .div 43,
  .pairs 2840 [⟨25, 30, 22, 29⟩, ⟨26, 30, 20, 30⟩, ⟨24, 31, 23, 28⟩] [],
  .div 49,
  .pairs 2844 [⟨28, 29, 28, 22⟩, ⟨24, 30, 23, 29⟩, ⟨27, 30, 26, 24⟩] [],
  .pairs 2846 [⟨28, 29, 27, 23⟩, ⟨22, 31, 21, 31⟩, ⟨27, 31, 24, 25⟩] [],
  .pairs 2848 [⟨28, 29, 26, 24⟩, ⟨28, 30, 23, 26⟩, ⟨25, 31, 21, 29⟩] [],
  .pairs 2850 [⟨27, 29, 27, 24⟩, ⟨25, 30, 21, 30⟩, ⟨28, 29, 25, 25⟩] [],
  .div 46,
  .pairs 2854 [⟨27, 29, 26, 25⟩, ⟨30, 31, 30, 17⟩, ⟨28, 29, 23, 27⟩] [],
  .div 42,
  .pairs 2858 [⟨27, 28, 27, 25⟩, ⟨23, 30, 23, 30⟩, ⟨27, 29, 25, 26⟩] [],
  .pairs 2860 [⟨27, 28, 26, 26⟩, ⟨26, 29, 26, 26⟩, ⟨26, 30, 25, 26⟩] [],
  .div 53,
  .pairs 2864 [⟨26, 28, 26, 27⟩, ⟨29, 31, 28, 20⟩] [],
  .pairs 2866 [⟨26, 29, 25, 27⟩, ⟨27, 29, 23, 28⟩, ⟨30, 31, 24, 23⟩] [],
  .pairs 2868 [⟨26, 28, 25, 28⟩, ⟨29, 31, 27, 21⟩] [],
  .div 41,
  .pairs 2872 [⟨26, 29, 24, 28⟩, ⟨23, 31, 22, 30⟩, ⟨30, 31, 21, 26⟩] [],
  .pairs 2874 [⟨25, 29, 25, 28⟩, ⟨27, 30, 21, 29⟩, ⟨28, 31, 17, 31⟩] [],
  .pairs 2876 [⟨26, 30, 23, 28⟩, ⟨29, 31, 25, 23⟩] [],
  .pairs 2878 [⟨26, 29, 23, 29⟩, ⟨27, 31, 20, 29⟩, ⟨30, 31, 18, 29⟩] [],
  .div 40]

theorem table12_ok : chunkOK 1321 table12 = true := by decide +kernel

/-- Certificates for `b = 1441, ..., 1560`. -/
def table13 : List Cert := [
  .pairs 2882 [⟨25, 29, 24, 29⟩, ⟨29, 30, 29, 20⟩, ⟨24, 31, 20, 31⟩] [],
  .pairs 2884 [⟨26, 30, 22, 29⟩, ⟨27, 31, 27, 23⟩] [],
  .div 39,
  .div 38,
  .pairs 2890 [⟨25, 30, 23, 29⟩, ⟨31, 32, 27, 19⟩, ⟨29, 30, 25, 24⟩] [],
  .pairs 2892 [⟨24, 30, 24, 29⟩, ⟨27, 31, 26, 24⟩] [],
  .pairs 2894 [⟨29, 30, 23, 26⟩, ⟨27, 31, 18, 31⟩, ⟨28, 31, 24, 25⟩] [],
  .pairs 2896 [⟨28, 30, 26, 24⟩, ⟨29, 31, 20, 28⟩] [],
  .pairs 2898 [⟨27, 30, 27, 24⟩, ⟨25, 31, 22, 29⟩, ⟨29, 30, 21, 28⟩] [],
  .div 50,
  .pairs 2902 [⟨28, 29, 28, 23⟩, ⟨29, 30, 19, 30⟩, ⟨24, 31, 23, 29⟩] [],
  .div 44,
  .pairs 2906 [⟨28, 29, 26, 25⟩, ⟨26, 33, 14, 33⟩, ⟨28, 31, 22, 27⟩] [],
  .pairs 2908 [⟨27, 29, 27, 25⟩, ⟨28, 30, 23, 27⟩] [],
  .pairs 2910 [⟨28, 29, 24, 27⟩, ⟨27, 30, 25, 26⟩, ⟨26, 31, 19, 31⟩] [],
  .div 52,
  .div 47,
  .div 54,
  .pairs 2918 [⟨27, 28, 25, 28⟩, ⟨26, 29, 26, 27⟩, ⟨28, 31, 20, 29⟩] [],
  .pairs 2920 [⟨26, 28, 26, 28⟩, ⟨27, 29, 24, 28⟩] [],
  .pairs 2922 [⟨27, 30, 23, 28⟩, ⟨25, 31, 20, 31⟩, ⟨26, 31, 24, 27⟩] [],
  .div 43,
  .pairs 2926 [⟨29, 31, 28, 21⟩, ⟨30, 31, 25, 23⟩, ⟨27, 32, 21, 28⟩] [],
  .pairs 2928 [⟨26, 30, 24, 28⟩, ⟨21, 33, 21, 31⟩] [],
  .pairs 2930 [⟨26, 29, 24, 29⟩, ⟨24, 31, 21, 31⟩, ⟨25, 30, 25, 28⟩] [],
  .pairs 2932 [⟨25, 29, 25, 29⟩, ⟨26, 32, 17, 32⟩] [],
  .pairs 2934 [⟨27, 30, 21, 30⟩, ⟨23, 31, 22, 31⟩, ⟨30, 31, 21, 27⟩] [],
  .pairs 2936 [⟨26, 30, 23, 29⟩, ⟨25, 31, 24, 28⟩] [],
  .pairs 2938 [⟨28, 31, 27, 23⟩, ⟨30, 31, 19, 29⟩, ⟨23, 34, 21, 29⟩] [],
  .div 42,
  .pairs 2942 [⟨29, 30, 29, 21⟩, ⟨29, 31, 24, 25⟩, ⟨26, 31, 22, 29⟩] [],
  .div 46,
  .pairs 2946 [⟨29, 30, 27, 23⟩, ⟨27, 31, 27, 24⟩, ⟨31, 32, 31, 16⟩] [],
  .pairs 2948 [⟨28, 30, 28, 23⟩, ⟨25, 31, 23, 29⟩] [],
  .pairs 2950 [⟨25, 30, 23, 30⟩, ⟨24, 31, 24, 29⟩, ⟨29, 30, 25, 25⟩] [],
  .div 41,
  .pairs 2954 [⟨29, 30, 23, 27⟩, ⟨27, 31, 26, 25⟩, ⟨31, 32, 27, 20⟩] [],
  .pairs 2956 [⟨28, 30, 26, 25⟩, ⟨31, 33, 20, 26⟩] [],
  .div 51,
  .div 40,
  .pairs 2962 [⟨28, 29, 27, 25⟩, ⟨26, 31, 20, 31⟩, ⟨27, 31, 25, 26⟩] [],
  .div 39,
  .pairs 2966 [⟨27, 29, 27, 26⟩, ⟨19, 34, 19, 33⟩, ⟨31, 32, 21, 26⟩] [],
  .div 53,
  .div 45,
  .pairs 2972 [⟨27, 28, 26, 28⟩, ⟨28, 30, 22, 29⟩, ⟨26, 30, 26, 27⟩] [],
  .pairs 2974 [⟨27, 29, 25, 28⟩, ⟨26, 31, 25, 27⟩, ⟨29, 32, 27, 22⟩] [],
  .div 48,
  .pairs 2978 [⟨27, 29, 24, 29⟩, ⟨30, 31, 30, 19⟩, ⟨29, 34, 15, 31⟩] [],
  .pairs 2980 [⟨26, 30, 25, 28⟩, ⟨23, 31, 23, 31⟩] [],
  .pairs 2982 [⟨26, 29, 25, 29⟩, ⟨25, 33, 24, 27⟩, ⟨27, 30, 23, 29⟩] [],
  .pairs 2984 [⟨26, 31, 24, 28⟩, ⟨29, 31, 29, 21⟩, ⟨26, 32, 18, 32⟩] [],
  .pairs 2986 [⟨25, 31, 25, 28⟩, ⟨30, 31, 26, 23⟩, ⟨29, 32, 25, 24⟩] [],
  .pairs 2988 [⟨26, 30, 24, 29⟩, ⟨29, 31, 28, 22⟩] [],
  .pairs 2990 [⟨25, 30, 25, 29⟩, ⟨27, 32, 21, 29⟩, ⟨29, 33, 14, 33⟩] [],
  .div 44,
  .pairs 2994 [⟨26, 31, 23, 29⟩, ⟨27, 31, 21, 30⟩, ⟨27, 32, 27, 24⟩] [],
  .pairs 2996 [⟨26, 30, 23, 30⟩, ⟨29, 31, 26, 24⟩] [],
  .pairs 2998 [⟨25, 31, 24, 29⟩, ⟨30, 31, 20, 29⟩, ⟨29, 32, 23, 26⟩] [],
  .div 50,
  .pairs 3002 [⟨29, 30, 29, 22⟩, ⟨27, 31, 20, 31⟩, ⟨30, 31, 18, 31⟩] [],
  .pairs 3004 [⟨29, 30, 28, 23⟩, ⟨29, 31, 24, 26⟩, ⟨26, 31, 22, 30⟩] [],
  .pairs 3006 [⟨29, 30, 27, 24⟩, ⟨28, 31, 26, 25⟩, ⟨23, 33, 18, 33⟩] [],
  .div 47,
  .div 43,
  .pairs 3012 [⟨28, 30, 27, 25⟩, ⟨29, 31, 22, 28⟩] [],
  .pairs 3014 [⟨29, 30, 23, 28⟩, ⟨23, 32, 21, 32⟩, ⟨26, 31, 21, 31⟩] [],
  .div 52,
  .pairs 3018 [⟨28, 29, 28, 25⟩, ⟨27, 30, 27, 26⟩, ⟨29, 30, 21, 30⟩] [],
  .pairs 3020 [⟨28, 29, 27, 26⟩, ⟨28, 30, 25, 27⟩, ⟨29, 31, 20, 30⟩] [],
  .pairs 3022 [⟨28, 29, 26, 27⟩, ⟨25, 34, 21, 29⟩, ⟨25, 31, 22, 31⟩] [],
  .div 42,
  .pairs 3026 [⟨27, 28, 27, 28⟩, ⟨26, 31, 26, 27⟩, ⟨28, 29, 24, 29⟩] [],
  .pairs 3028 [⟨27, 29, 26, 28⟩, ⟨28, 30, 23, 29⟩] [],
  .pairs 3030 [⟨27, 30, 25, 28⟩, ⟨28, 31, 22, 29⟩, ⟨31, 32, 21, 27⟩] [],
  .pairs 3032 [⟨27, 29, 25, 29⟩, ⟨26, 30, 26, 28⟩] [],
  .div 41,
  .div 46,
  .div 49,
  .div 40,
  .div 39,
  .pairs 3044 [⟨30, 31, 28, 22⟩, ⟨27, 32, 22, 29⟩, ⟨29, 32, 26, 24⟩] [],
  .pairs 3046 [⟨26, 31, 24, 29⟩, ⟨29, 31, 29, 22⟩, ⟨29, 34, 15, 32⟩] [],
  .pairs 3048 [⟨26, 30, 24, 30⟩, ⟨25, 31, 25, 29⟩] [],
  .pairs 3050 [⟨25, 30, 25, 30⟩, ⟨29, 31, 28, 23⟩, ⟨30, 31, 25, 25⟩] [],
  .pairs 3052 [⟨30, 31, 24, 26⟩, ⟨23, 33, 19, 33⟩, ⟨26, 32, 23, 29⟩] [],
  .pairs 3054 [⟨29, 31, 27, 24⟩, ⟨30, 31, 23, 27⟩, ⟨27, 32, 21, 30⟩] [],
  .pairs 3056 [⟨26, 31, 23, 30⟩, ⟨27, 31, 21, 31⟩, ⟨24, 32, 21, 32⟩] [],
  .pairs 3058 [⟨29, 31, 26, 25⟩, ⟨30, 31, 21, 29⟩, ⟨27, 32, 27, 25⟩] [],
  .div 45,
  .pairs 3062 [⟨29, 30, 29, 23⟩, ⟨28, 31, 27, 25⟩, ⟨29, 31, 25, 26⟩] [],
  .pairs 3064 [⟨29, 30, 28, 24⟩, ⟨27, 32, 20, 31⟩, ⟨26, 32, 22, 30⟩] [],
  .pairs 3066 [⟨29, 30, 27, 25⟩, ⟨29, 31, 24, 27⟩, ⟨26, 31, 22, 31⟩] [],
  .pairs 3068 [⟨28, 30, 28, 25⟩, ⟨29, 33, 29, 21⟩] [],
  .pairs 3070 [⟨29, 30, 25, 27⟩, ⟨27, 31, 27, 26⟩, ⟨25, 32, 23, 30⟩] [],
  .div 48,
  .div 53,
  .pairs 3076 [⟨28, 29, 28, 26⟩, ⟨28, 30, 26, 27⟩, ⟨29, 30, 22, 30⟩] [],
  .pairs 3078 [⟨28, 29, 27, 27⟩, ⟨27, 30, 27, 27⟩, ⟨31, 32, 29, 20⟩] [],
  .div 44,
  .pairs 3082 [⟨27, 29, 27, 28⟩, ⟨26, 33, 25, 27⟩, ⟨28, 29, 25, 29⟩] [],
  .pairs 3084 [⟨27, 30, 26, 28⟩, ⟨25, 32, 22, 31⟩, ⟨28, 30, 24, 29⟩] [],
  .pairs 3086 [⟨27, 29, 26, 29⟩, ⟨26, 33, 20, 31⟩, ⟨29, 32, 19, 31⟩] [],
  .pairs 3088 [⟨28, 30, 23, 30⟩, ⟨31, 33, 20, 28⟩] [],
  .pairs 3090 [⟨27, 30, 25, 29⟩, ⟨29, 32, 29, 22⟩, ⟨31, 32, 23, 26⟩] [],
  .pairs 3092 [⟨26, 30, 26, 29⟩, ⟨29, 33, 26, 24⟩] [],
  .pairs 3094 [⟨27, 31, 24, 29⟩, ⟨23, 34, 17, 34⟩, ⟨27, 34, 17, 32⟩] [],
  .div 43,
  .pairs 3098 [⟨26, 31, 25, 29⟩, ⟨28, 31, 21, 31⟩, ⟨27, 32, 23, 29⟩] [],
  .div 50,
  .div 47,
  .pairs 3104 [⟨30, 31, 29, 22⟩, ⟨24, 32, 22, 32⟩, ⟨26, 32, 24, 29⟩] [],
  .pairs 3106 [⟨30, 31, 28, 23⟩, ⟨23, 32, 23, 32⟩, ⟨27, 34, 21, 29⟩] [],
  .div 42,
  .pairs 3110 [⟨25, 31, 25, 30⟩, ⟨30, 31, 26, 25⟩, ⟨21, 34, 19, 34⟩] [],
  .pairs 3112 [⟨29, 31, 28, 24⟩, ⟨28, 32, 27, 25⟩] [],
  .pairs 3114 [⟨30, 31, 24, 27⟩, ⟨29, 32, 25, 26⟩, ⟨25, 33, 24, 29⟩] [],
  .div 41,
  .pairs 3118 [⟨26, 31, 23, 31⟩, ⟨28, 31, 28, 25⟩, ⟨27, 32, 21, 31⟩] [],
  .div 40]

theorem table13_ok : chunkOK 1441 table13 = true := by decide +kernel

/-- Certificates for `b = 1561, ..., 1639`. -/
def table14 : List Cert := [
  .pairs 3122 [⟨29, 30, 29, 24⟩, ⟨25, 31, 24, 31⟩, ⟨30, 31, 20, 31⟩] [],
  .pairs 3124 [⟨29, 30, 28, 25⟩, ⟨28, 31, 27, 26⟩, ⟨29, 31, 25, 27⟩] [],
  .pairs 3126 [⟨29, 30, 27, 26⟩, ⟨29, 32, 23, 28⟩, ⟨28, 33, 24, 27⟩] [],
  .div 46,
  .pairs 3130 [⟨29, 30, 25, 28⟩, ⟨28, 31, 26, 27⟩, ⟨25, 33, 23, 30⟩] [],
  .div 54,
  .pairs 3134 [⟨28, 29, 28, 27⟩, ⟨29, 30, 23, 30⟩, ⟨25, 32, 23, 31⟩] [],
  .div 49,
  .pairs 3138 [⟨28, 29, 26, 29⟩, ⟨27, 30, 27, 28⟩, ⟨31, 32, 31, 19⟩] [],
  .pairs 3140 [⟨27, 29, 27, 29⟩, ⟨28, 30, 25, 29⟩] [],
  .pairs 3142 [⟨28, 31, 24, 29⟩, ⟨23, 34, 21, 32⟩, ⟨27, 32, 25, 28⟩] [],
  .pairs 3144 [⟨27, 30, 26, 29⟩, ⟨28, 32, 23, 29⟩, ⟨28, 30, 24, 30⟩] [],
  .pairs 3146 [⟨31, 32, 27, 23⟩, ⟨22, 33, 22, 33⟩, ⟨27, 34, 23, 28⟩] [],
  .pairs 3148 [⟨27, 31, 25, 29⟩, ⟨30, 32, 29, 22⟩] [],
  .div 45,
  .pairs 3152 [⟨26, 30, 26, 30⟩, ⟨27, 35, 13, 35⟩] [],
  .pairs 3154 [⟨28, 31, 22, 31⟩, ⟨25, 34, 25, 28⟩, ⟨29, 32, 29, 23⟩] [],
  .pairs 3156 [⟨27, 31, 24, 30⟩, ⟨26, 32, 25, 29⟩] [],
  .pairs 3158 [⟨31, 32, 21, 29⟩, ⟨25, 34, 21, 31⟩, ⟨27, 34, 27, 25⟩] [],
  .pairs 3160 [⟨26, 31, 25, 30⟩, ⟨28, 32, 21, 31⟩, ⟨29, 32, 28, 24⟩] [],
  .div 51,
  .pairs 3164 [⟨27, 31, 23, 31⟩, ⟨30, 32, 25, 26⟩] [],
  .pairs 3166 [⟨30, 31, 29, 23⟩, ⟨29, 32, 27, 25⟩, ⟨28, 33, 20, 31⟩] [],
  .div 44,
  .pairs 3170 [⟨26, 31, 24, 31⟩, ⟨29, 31, 29, 24⟩, ⟨29, 34, 23, 27⟩] [],
  .pairs 3172 [⟨25, 31, 25, 31⟩, ⟨30, 32, 23, 28⟩] [],
  .pairs 3174 [⟨29, 31, 28, 25⟩, ⟨30, 31, 25, 27⟩, ⟨27, 34, 21, 30⟩] [],
  .pairs 3176 [⟨30, 31, 24, 28⟩, ⟨28, 32, 27, 26⟩, ⟨30, 32, 22, 29⟩] [],
  .pairs 3178 [⟨29, 31, 27, 26⟩, ⟨30, 31, 23, 29⟩, ⟨29, 32, 25, 27⟩] [],
  .div 53,
  .div 43,
  .pairs 3184 [⟨29, 30, 28, 26⟩, ⟨25, 32, 24, 31⟩, ⟨28, 32, 26, 27⟩] [],
  .pairs 3186 [⟨29, 30, 27, 27⟩, ⟨28, 31, 27, 27⟩, ⟨29, 31, 25, 28⟩] [],
  .pairs 3188 [⟨28, 30, 28, 27⟩, ⟨31, 33, 28, 22⟩] [],
  .div 55,
  .div 42,
  .pairs 3194 [⟨28, 29, 27, 29⟩, ⟨21, 34, 21, 34⟩, ⟨32, 33, 20, 29⟩] [],
  .div 47,
  .div 41,
  .div 40,
  .pairs 3202 [⟨27, 31, 26, 29⟩, ⟨27, 34, 19, 32⟩, ⟨31, 32, 31, 20⟩] [],
  .pairs 3204 [⟨27, 30, 26, 30⟩, ⟨28, 31, 24, 30⟩, ⟨31, 32, 30, 21⟩] [],
  .pairs 3206 [⟨27, 32, 25, 29⟩, ⟨31, 34, 21, 28⟩, ⟨31, 32, 29, 22⟩] [],
  .pairs 3208 [⟨26, 32, 26, 29⟩, ⟨29, 33, 28, 24⟩] [],
  .pairs 3210 [⟨27, 31, 25, 30⟩, ⟨30, 33, 26, 25⟩, ⟨23, 34, 21, 33⟩] [],
  .pairs 3212 [⟨26, 31, 26, 30⟩, ⟨31, 32, 26, 25⟩, ⟨30, 32, 29, 23⟩] [],
  .pairs 3214 [⟨31, 32, 25, 26⟩, ⟨26, 33, 25, 29⟩, ⟨27, 34, 23, 29⟩] [],
  .pairs 3216 [⟨27, 32, 24, 30⟩, ⟨30, 32, 28, 24⟩, ⟨29, 33, 27, 25⟩] [],
  .pairs 3218 [⟨27, 31, 24, 31⟩, ⟨26, 33, 20, 33⟩, ⟨29, 32, 29, 24⟩] [],
  .div 46,
  .pairs 3222 [⟨26, 31, 25, 31⟩, ⟨31, 32, 21, 30⟩, ⟨25, 34, 25, 29⟩] [],
  .div 52,
  .pairs 3226 [⟨30, 31, 30, 23⟩, ⟨27, 32, 23, 31⟩, ⟨31, 32, 19, 32⟩] [],
  .pairs 3228 [⟨30, 31, 29, 24⟩, ⟨25, 33, 21, 33⟩, ⟨30, 32, 25, 27⟩] [],
  .pairs 3230 [⟨30, 31, 28, 25⟩, ⟨29, 32, 27, 26⟩, ⟨25, 33, 25, 30⟩] [],
  .pairs 3232 [⟨29, 31, 29, 25⟩, ⟨26, 32, 24, 31⟩] [],
  .div 49,
  .pairs 3236 [⟨29, 31, 28, 26⟩, ⟨30, 32, 23, 29⟩] [],
  .pairs 3238 [⟨30, 31, 24, 29⟩, ⟨28, 33, 26, 27⟩, ⟨29, 34, 23, 28⟩] [],
  .div 45,
  .pairs 3242 [⟨29, 30, 29, 26⟩, ⟨28, 31, 28, 27⟩, ⟨30, 31, 22, 31⟩] [],
  .pairs 3244 [⟨29, 30, 28, 27⟩, ⟨29, 31, 26, 28⟩, ⟨26, 32, 23, 32⟩] [],
  .pairs 3246 [⟨29, 30, 27, 28⟩, ⟨25, 33, 24, 31⟩, ⟨30, 33, 20, 31⟩] [],
  .div 56,
  .pairs 3250 [⟨28, 29, 28, 29⟩, ⟨29, 30, 25, 30⟩, ⟨32, 33, 25, 25⟩] [],
  .pairs 3252 [⟨28, 30, 27, 29⟩, ⟨29, 31, 24, 30⟩] [],
  .pairs 3254 [⟨28, 31, 26, 29⟩, ⟨27, 34, 25, 28⟩, ⟨29, 32, 23, 30⟩] [],
  .div 44,
  .pairs 3258 [⟨27, 30, 27, 30⟩, ⟨27, 33, 20, 33⟩, ⟨28, 33, 24, 29⟩] [],
  .pairs 3260 [⟨28, 31, 25, 30⟩, ⟨24, 34, 24, 31⟩, ⟨28, 34, 23, 29⟩] [],
  .pairs 3262 [⟨25, 33, 23, 32⟩, ⟨25, 34, 19, 34⟩, ⟨31, 34, 23, 27⟩] [],
  .div 48,
  .pairs 3266 [⟨28, 31, 24, 31⟩, ⟨26, 33, 26, 29⟩, ⟨29, 32, 21, 32⟩] [],
  .div 43,
  .pairs 3270 [⟨27, 32, 25, 30⟩, ⟨26, 33, 21, 33⟩, ⟨31, 32, 29, 23⟩] [],
  .pairs 3272 [⟨27, 31, 25, 31⟩, ⟨26, 32, 26, 30⟩] [],
  .pairs 3274 [⟨26, 31, 26, 31⟩, ⟨31, 32, 27, 25⟩, ⟨24, 35, 23, 31⟩] [],
  .div 42,
  .pairs 3278 [⟨31, 32, 25, 27⟩, ⟨23, 34, 21, 34⟩, ⟨29, 34, 19, 32⟩] []]

theorem table14_ok : chunkOK 1561 table14 = true := by decide +kernel

theorem table1_length : table1.length = 120 := by decide +kernel
theorem table2_length : table2.length = 120 := by decide +kernel
theorem table3_length : table3.length = 120 := by decide +kernel
theorem table4_length : table4.length = 120 := by decide +kernel
theorem table5_length : table5.length = 120 := by decide +kernel
theorem table6_length : table6.length = 120 := by decide +kernel
theorem table7_length : table7.length = 120 := by decide +kernel
theorem table8_length : table8.length = 120 := by decide +kernel
theorem table9_length : table9.length = 120 := by decide +kernel
theorem table10_length : table10.length = 120 := by decide +kernel
theorem table11_length : table11.length = 120 := by decide +kernel
theorem table12_length : table12.length = 120 := by decide +kernel
theorem table13_length : table13.length = 120 := by decide +kernel
theorem table14_length : table14.length = 79 := by decide +kernel

/-- Conjecture 5.3 for `1 ≤ b ≤ 1639` and `2 b ≤ a`, from the certificate tables. -/
theorem small_ok (hLeg : LegendreThreeSquares) {a b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 1639)
    (ha : 2 * b ≤ a) : Conj53 a b := by
  by_cases c1 : b < 121
  · exact chunkOK_sound hLeg table1 1 table1_ok b (by omega) (by rw [table1_length]; omega) a ha
  by_cases c2 : b < 241
  · exact chunkOK_sound hLeg table2 121 table2_ok b (by omega) (by rw [table2_length]; omega) a ha
  by_cases c3 : b < 361
  · exact chunkOK_sound hLeg table3 241 table3_ok b (by omega) (by rw [table3_length]; omega) a ha
  by_cases c4 : b < 481
  · exact chunkOK_sound hLeg table4 361 table4_ok b (by omega) (by rw [table4_length]; omega) a ha
  by_cases c5 : b < 601
  · exact chunkOK_sound hLeg table5 481 table5_ok b (by omega) (by rw [table5_length]; omega) a ha
  by_cases c6 : b < 721
  · exact chunkOK_sound hLeg table6 601 table6_ok b (by omega) (by rw [table6_length]; omega) a ha
  by_cases c7 : b < 841
  · exact chunkOK_sound hLeg table7 721 table7_ok b (by omega) (by rw [table7_length]; omega) a ha
  by_cases c8 : b < 961
  · exact chunkOK_sound hLeg table8 841 table8_ok b (by omega) (by rw [table8_length]; omega) a ha
  by_cases c9 : b < 1081
  · exact chunkOK_sound hLeg table9 961 table9_ok b (by omega) (by rw [table9_length]; omega) a ha
  by_cases c10 : b < 1201
  · exact chunkOK_sound hLeg table10 1081 table10_ok b (by omega) (by rw [table10_length]; omega) a ha
  by_cases c11 : b < 1321
  · exact chunkOK_sound hLeg table11 1201 table11_ok b (by omega) (by rw [table11_length]; omega) a ha
  by_cases c12 : b < 1441
  · exact chunkOK_sound hLeg table12 1321 table12_ok b (by omega) (by rw [table12_length]; omega) a ha
  by_cases c13 : b < 1561
  · exact chunkOK_sound hLeg table13 1441 table13_ok b (by omega) (by rw [table13_length]; omega) a ha
  exact chunkOK_sound hLeg table14 1561 table14_ok b (by omega) (by rw [table14_length]; omega) a ha

/-! ## Main theorems -/

/-- Every `b` is `(n + 1) n + k` with `k ≤ 2 n + 1`. -/
theorem exists_nk (b : ℕ) : ∃ n k, b = (n + 1) * n + k ∧ k ≤ 2 * n + 1 := by
  induction b with
  | zero => exact ⟨0, 0, rfl, by omega⟩
  | succ b ih =>
    obtain ⟨n, k, hb, hk⟩ := ih
    by_cases hk' : k < 2 * n + 1
    · exact ⟨n, k + 1, by omega, by omega⟩
    · refine ⟨n + 1, 0, ?_, by omega⟩
      have hk2 : k = 2 * n + 1 := by omega
      subst hb hk2
      ring

/-- Conjecture 5.3 when `1 ≤ b` and `2 b ≤ a`. -/
theorem conj53_half (hLeg : LegendreThreeSquares) {a b : ℕ} (hb1 : 1 ≤ b) (hab : 2 * b ≤ a) :
    Conj53 a b := by
  obtain ⟨n, k, hb, hk⟩ := exists_nk b
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hb; omega
      · exact h0
    have hsq : (n + 1) * (n + 1) ≤ 2 * b := by subst hb; nlinarith
    exact conj53_of_div (t := n + 1) (c := n) (by omega) (by rw [hb]; ring) (by omega)
  by_cases hn : 40 ≤ n
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 5 := ⟨n - 5, by omega⟩
    exact generic hLeg (by omega) hk1 (by omega) hb hab
  · have hm : (n + 1) * n ≤ 40 * 39 := Nat.mul_le_mul (by omega) (by omega)
    exact small_ok hLeg hb1 (by omega) hab

/-- **Conjecture 5.3** (Berman–Levy), assuming Legendre's three-square theorem. -/
theorem berman_levy_conjecture_5_3 (hLeg : LegendreThreeSquares) :
    ∀ a b : ℕ, b < a → Conj53 a b := by
  intro a b hab
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact conj53_zero a
  by_cases h2 : 2 * b ≤ a
  · exact conj53_half hLeg hb h2
  · have h := conj53_compl (conj53_half hLeg (a := a) (b := a - b) (by omega) (by omega))
    rwa [show a - (a - b) = b by omega] at h

/-- **Conjecture 5.2** (Berman–Levy), assuming Legendre's three-square theorem. -/
theorem berman_levy_conjecture_5_2 (hLeg : LegendreThreeSquares) :
    ∀ a b : ℕ, b < a → Conj52 a b :=
  fun a b h => conj53_implies_conj52 a b (berman_levy_conjecture_5_3 hLeg a b h)

/-- **Conjecture 5.1** (Berman–Levy): every 2 × 2 integer doubly nonnegative matrix has integer
cp-rank at most 9, assuming Legendre's three-square theorem. -/
theorem berman_levy_conjecture_5_1 (hLeg : LegendreThreeSquares) :
    ∀ a b c : ℕ, b * b ≤ a * c → HasIntCPFactor2 a b c 9 :=
  conj52_implies_conj51 (berman_levy_conjecture_5_2 hLeg)

/-- Conjecture 5.1 phrased with `IsDNN2`. -/
theorem berman_levy_icpr_le_nine (hLeg : LegendreThreeSquares) (a b c : ℕ) (h : IsDNN2 a b c) :
    HasIntCPFactor2 a b c 9 :=
  berman_levy_conjecture_5_1 hLeg a b c h

end BermanLevyIntegerCPRank9
