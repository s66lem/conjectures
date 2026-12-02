import Mathlib

/-!
# Trade robustness of complete simple games (Freixas, Freixas and Kurz, Section 8)

J. Freixas, M. Freixas and S. Kurz, *On the characterization of weighted simple games*,
Theory and Decision 83 (2017) 469–498 (arXiv:1603.00329), Section 8, ask (Question 8.5) for which
numbers `t` of voter types there are complete simple games that are `k`-trade robust but not
`(k+1)`-trade robust for every `k ≥ 2`, and state Lemma 8.3 without proof.

A complete simple game with `t` types is given by a cardinality vector `n : Fin t → ℕ` and a set
`W` of winning type-count vectors in the box `Λ(n) = ∏ {0, …, n c}` that is an upper set for the
shift-dominance order `x ⪰ y ↔ ∀ c, S_c x ≥ S_c y`, where `S_c x = ∑_{i ≤ c} x i`.

This file proves:

* weighted games are `k`-trade robust for every `k` (`tradeRobust_of_weighted`);
* the five-type family `gameA m` (`m ≥ 2`, `4m + 4` voters) is `(m+1)`-trade robust and not
  `(m+2)`-trade robust (`gameA_exactGap`);
* adding one voter type preserves the exact trade-robustness level (`exists_exactGap_succ`), so
  Question 8.5 has a positive answer for every `t ≥ 5` (`question_8_5_answer`), and the level
  `k = 2` is attained for every `t ≥ 3` (`exactGap_two_of_three_le`);
* the four-type games `gameB34` (`r = 3`, 3-trade robust, not 4-trade robust) and `gameB44`
  (`r = 4`, 4-trade robust, not 5-trade robust), with their shift-minimal winning vectors;
* Lemma 8.3: both parametric families are complete simple games with three types and two
  shift-minimal winning vectors that are 2-trade robust and not 3-trade robust
  (`lemma_8_3_first`, `lemma_8_3_second`).
-/

open Finset

namespace FreixasKurzTradeRobustness

variable {t : ℕ}

/-- Partial sums `S_c(x) = ∑_{i ≤ c} x i`. -/
def psum (x : Fin t → ℕ) (c : Fin t) : ℕ := ∑ i, if i ≤ c then x i else 0

/-- Shift dominance `x ⪰ y`: `S_c(x) ≥ S_c(y)` for every `c`. -/
def Dominates (x y : Fin t → ℕ) : Prop := ∀ c, psum y c ≤ psum x c

/-- `x ∈ Λ(n)`. -/
def InBox (n x : Fin t → ℕ) : Prop := ∀ c, x c ≤ n c

/-- A simple game on `t` voter types: cardinalities `n` and the winning predicate `W`
(only its values on `Λ(n)` matter). -/
structure SimpleGame (t : ℕ) where
  /-- Number of voters of each type. -/
  n : Fin t → ℕ
  /-- Winning type-count vectors. -/
  W : (Fin t → ℕ) → Prop

/-- Complete simple game: positive cardinalities, a winning and a losing vector in `Λ(n)`, and
`W` is an upper set of `Λ(n)` for shift dominance. -/
def IsComplete (G : SimpleGame t) : Prop :=
  (∀ c, 0 < G.n c) ∧ (∃ x, InBox G.n x ∧ G.W x) ∧ (∃ x, InBox G.n x ∧ ¬ G.W x) ∧
    ∀ x y, InBox G.n x → InBox G.n y → G.W x → Dominates y x → G.W y

/-- Consecutive types are strictly distinct: moving one voter from type `c` to type `c'`
(`c' = c + 1`) turns some winning vector into a losing one. -/
def TypesDistinct (G : SimpleGame t) : Prop :=
  ∀ c c' : Fin t, c'.val = c.val + 1 → ∃ x y : Fin t → ℕ, InBox G.n x ∧ InBox G.n y ∧
    G.W x ∧ ¬ G.W y ∧ y c + 1 = x c ∧ y c' = x c' + 1 ∧ ∀ i, i ≠ c → i ≠ c' → y i = x i

/-- A trade of length `j`: `j` winning and `j` losing vectors with equal sums. -/
def HasTrade (G : SimpleGame t) (j : ℕ) : Prop :=
  ∃ xs ys : Fin j → Fin t → ℕ, (∀ i, InBox G.n (xs i) ∧ G.W (xs i)) ∧
    (∀ i, InBox G.n (ys i) ∧ ¬ G.W (ys i)) ∧ ∑ i, xs i = ∑ i, ys i

/-- `k`-trade robustness: no trade of length `1 ≤ j ≤ k`. -/
def TradeRobust (G : SimpleGame t) (k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → ¬ HasTrade G j

/-- Linear form `∑_c w_c x_c`. -/
def dot {R : Type*} [CommSemiring R] (w : Fin t → R) (x : Fin t → ℕ) : R :=
  ∑ c, w c * (x c : R)

/-- Weighted game: a real weight vector and quota represent `W` on `Λ(n)`. -/
def IsWeighted (G : SimpleGame t) : Prop :=
  ∃ (w : Fin t → ℝ) (q : ℝ), ∀ x, InBox G.n x → (G.W x ↔ q ≤ dot w x)

/-- A complete simple game with exactly `t` distinct types that is `k`-trade robust and not
`(k+1)`-trade robust. -/
def ExactGap (G : SimpleGame t) (k : ℕ) : Prop :=
  IsComplete G ∧ TypesDistinct G ∧ TradeRobust G k ∧ ¬ TradeRobust G (k + 1)

/-- The game whose winning vectors are those dominating one of the rows `R i`. -/
def ofRows {r : ℕ} (n : Fin t → ℕ) (R : Fin r → Fin t → ℕ) : SimpleGame t :=
  ⟨n, fun x => ∃ i, Dominates x (R i)⟩

/-! ## General facts -/

theorem dot_sum {R : Type*} [CommSemiring R] {j : ℕ} (w : Fin t → R)
    (xs : Fin j → Fin t → ℕ) : dot w (∑ i, xs i) = ∑ i, dot w (xs i) := by
  simp only [dot, Finset.sum_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem tradeRobust_of_weighted {G : SimpleGame t} (hG : IsWeighted G) (k : ℕ) :
    TradeRobust G k := by
  rintro j hj - ⟨xs, ys, hx, hy, hsum⟩
  obtain ⟨w, q, hw⟩ := hG
  have h1 : ∑ _i : Fin j, q ≤ ∑ i, dot w (xs i) :=
    Finset.sum_le_sum fun i _ => (hw _ (hx i).1).1 (hx i).2
  have hne : (Finset.univ : Finset (Fin j)).Nonempty := ⟨⟨0, hj⟩, Finset.mem_univ _⟩
  have h2 : ∑ i, dot w (ys i) < ∑ _i : Fin j, q :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ =>
      lt_of_not_ge fun h => (hy i).2 ((hw _ (hy i).1).2 h)
  rw [← dot_sum, hsum, dot_sum] at h1
  linarith

theorem not_weighted_of_not_tradeRobust {G : SimpleGame t} {k : ℕ}
    (h : ¬ TradeRobust G k) : ¬ IsWeighted G :=
  fun hw => h (tradeRobust_of_weighted hw k)

theorem not_weighted_of_exactGap {G : SimpleGame t} {k : ℕ} (h : ExactGap G k) :
    ¬ IsWeighted G :=
  not_weighted_of_not_tradeRobust h.2.2.2

theorem tradeRobust_mono {G : SimpleGame t} {k k' : ℕ} (hk : k ≤ k')
    (h : TradeRobust G k') : TradeRobust G k :=
  fun j hj hjk => h j hj (hjk.trans hk)

theorem not_hasTrade_one (G : SimpleGame t) : ¬ HasTrade G 1 := by
  rintro ⟨xs, ys, hx, hy, hsum⟩
  have : xs 0 = ys 0 := by simpa using hsum
  exact (hy 0).2 (this ▸ (hx 0).2)

/-- If every trade has length at least `k + 1`, the game is `k`-trade robust. -/
theorem tradeRobust_of_forall {G : SimpleGame t} {k : ℕ}
    (h : ∀ j, 1 ≤ j → HasTrade G j → k + 1 ≤ j) : TradeRobust G k :=
  fun j hj hjk ht => by have := h j hj ht; omega

/-- Trades between `{dot w ≥ S}` and `{dot w ≤ S}` lie on the hyperplane `dot w = S`. -/
theorem trade_on_slice {G : SimpleGame t} (w : Fin t → ℤ) (S : ℤ)
    (hW : ∀ x, InBox G.n x → G.W x → S ≤ dot w x)
    (hL : ∀ y, InBox G.n y → ¬ G.W y → dot w y ≤ S)
    {j : ℕ} {xs ys : Fin j → Fin t → ℕ} (hx : ∀ i, InBox G.n (xs i) ∧ G.W (xs i))
    (hy : ∀ i, InBox G.n (ys i) ∧ ¬ G.W (ys i)) (hsum : ∑ i, xs i = ∑ i, ys i) :
    (∀ i, dot w (xs i) = S) ∧ ∀ i, dot w (ys i) = S := by
  have h1 : ∀ i ∈ (univ : Finset (Fin j)), S ≤ dot w (xs i) :=
    fun i _ => hW _ (hx i).1 (hx i).2
  have h2 : ∀ i ∈ (univ : Finset (Fin j)), dot w (ys i) ≤ S :=
    fun i _ => hL _ (hy i).1 (hy i).2
  have e : ∑ i, dot w (xs i) = ∑ i, dot w (ys i) := by rw [← dot_sum, hsum, dot_sum]
  have a : ∑ _i : Fin j, S ≤ ∑ i, dot w (xs i) := Finset.sum_le_sum h1
  have b : ∑ i, dot w (ys i) ≤ ∑ _i : Fin j, S := Finset.sum_le_sum h2
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact ((Finset.sum_eq_sum_iff_of_le h1).1
      (le_antisymm a (by rw [e]; exact b)) i (mem_univ _)).symm
  · exact (Finset.sum_eq_sum_iff_of_le h2).1 (le_antisymm b (by rw [← e]; exact a)) i
      (mem_univ _)

theorem psum_eq_add (x : Fin t → ℕ) (c : Fin t) :
    psum x c = x c + ∑ i, if i < c then x i else 0 := by
  have h : ∀ i, (if i ≤ c then x i else 0) =
      (if i = c then x i else 0) + (if i < c then x i else 0) := by
    intro i
    rcases lt_trichotomy i c with hlt | heq | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp [heq]
    · simp [hgt.ne', not_le.2 hgt, not_lt.2 hgt.le]
  rw [psum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp

theorem eq_of_psum_eq {x y : Fin t → ℕ} (h : ∀ c, psum x c = psum y c) : x = y := by
  have main : ∀ v, ∀ c : Fin t, c.val = v → x c = y c := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro c hc
      have hs : (∑ i, if i < c then x i else 0) = ∑ i, if i < c then y i else 0 :=
        Finset.sum_congr rfl fun i _ => by
          split_ifs with hi
          · exact ih i.val (lt_of_lt_of_eq (Fin.lt_def.1 hi) hc) i rfl
          · rfl
      have := h c
      rw [psum_eq_add x c, psum_eq_add y c, hs] at this
      omega
  funext c
  exact main _ c rfl

/-- `∑_d δ_d S_d(x)`; equals `dot w x` when `δ` is the difference sequence of `w`. -/
def dotP (δ : Fin t → ℤ) (x : Fin t → ℕ) : ℤ := ∑ d, δ d * (psum x d : ℤ)

theorem dotP_le_of_dominates {δ : Fin t → ℤ} (hδ : ∀ d, 0 ≤ δ d) {x y : Fin t → ℕ}
    (h : Dominates y x) : dotP δ x ≤ dotP δ y :=
  Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (by exact_mod_cast h d) (hδ d)

theorem eq_of_dominates_of_dotP_eq {δ : Fin t → ℤ} (hδ : ∀ d, 0 < δ d) {x y : Fin t → ℕ}
    (h : Dominates y x) (he : dotP δ x = dotP δ y) : y = x := by
  have hle : ∀ d ∈ (univ : Finset (Fin t)), δ d * (psum x d : ℤ) ≤ δ d * (psum y d : ℤ) :=
    fun d _ => mul_le_mul_of_nonneg_left (by exact_mod_cast h d) (hδ d).le
  have hall := (Finset.sum_eq_sum_iff_of_le hle).1 he
  refine eq_of_psum_eq fun c => ?_
  have h2 : (psum y c : ℤ) = psum x c := (mul_left_cancel₀ (hδ c).ne' (hall c (mem_univ c))).symm
  exact_mod_cast h2

/-- A threshold game `{dot w > S} ∪ A` with `w` given by positive differences `δ` and `A` inside
the hyperplane is an upper set. -/
theorem upper_of_threshold {w δ : Fin t → ℤ} (hwδ : ∀ x, dot w x = dotP δ x)
    (hδ : ∀ d, 0 < δ d) {S : ℤ} {P : (Fin t → ℕ) → Prop} (hP : ∀ x, P x → dot w x = S)
    (x y : Fin t → ℕ) (hx : S < dot w x ∨ P x) (h : Dominates y x) :
    S < dot w y ∨ P y := by
  have hle : dot w x ≤ dot w y := by
    rw [hwδ, hwδ]; exact dotP_le_of_dominates (fun d => (hδ d).le) h
  rcases hx with hx | hx
  · exact Or.inl (lt_of_lt_of_le hx hle)
  · rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (by rw [← hP x hx]; exact hlt)
    · rw [hwδ, hwδ] at heq
      exact Or.inr (eq_of_dominates_of_dotP_eq hδ h heq ▸ hx)

theorem dominates_trans {x y z : Fin t → ℕ} (h1 : Dominates x y) (h2 : Dominates y z) :
    Dominates x z :=
  fun c => (h2 c).trans (h1 c)

theorem ofRows_isComplete {r : ℕ} (n : Fin t → ℕ) (R : Fin r → Fin t → ℕ)
    (hn : ∀ c, 0 < n c) (hR : ∀ i, InBox n (R i)) (i0 : Fin r) {z : Fin t → ℕ}
    (hz : InBox n z) (hzL : ∀ i, ¬ Dominates z (R i)) : IsComplete (ofRows n R) :=
  ⟨hn, ⟨R i0, hR i0, i0, fun _ => le_rfl⟩, ⟨z, hz, fun ⟨i, hi⟩ => hzL i hi⟩,
    fun _ _ _ _ ⟨i, hi⟩ h => ⟨i, dominates_trans h hi⟩⟩

/-! ## Theorem A: a five-type family with every gap `k ≥ 3` -/

theorem dot_five (w : Fin 5 → ℤ) (x : Fin 5 → ℕ) :
    dot w x = w 0 * x 0 + w 1 * x 1 + w 2 * x 2 + w 3 * x 3 + w 4 * x 4 := by
  rw [dot, Fin.sum_univ_five]

theorem psum_five (x : Fin 5 → ℕ) :
    psum x 0 = x 0 ∧ psum x 1 = x 0 + x 1 ∧ psum x 2 = x 0 + x 1 + x 2 ∧
      psum x 3 = x 0 + x 1 + x 2 + x 3 ∧ psum x 4 = x 0 + x 1 + x 2 + x 3 + x 4 := by
  simp (config := { decide := true }) [psum, Fin.sum_univ_five]

/-- Cardinalities `(m, m+1, m+1, m+1, 1)`, `4m + 4` voters. -/
def nA (m : ℕ) : Fin 5 → ℕ := ![m, m + 1, m + 1, m + 1, 1]

/-- Weights `(M(m+1), Mm+1, Mm, M(m-1)+1, m+1)` with `M = 2m+3`. -/
def wA (m : ℕ) : Fin 5 → ℤ :=
  ![(2 * m + 3) * (m + 1), (2 * m + 3) * m + 1, (2 * m + 3) * m, (2 * m + 3) * (m - 1) + 1, m + 1]

/-- Quota `S = Mm(m+1) + (m+1)`. -/
def SA (m : ℕ) : ℤ := (2 * m + 3) * m * (m + 1) + (m + 1)

/-- Differences of `wA`. -/
def dA (m : ℕ) : Fin 5 → ℤ := ![2 * m + 2, 1, 2 * m + 2, 2 * m ^ 2 - 3, m + 1]

/-- Winning points of the hyperplane `dot (wA m) x = SA m`. -/
def aOne (m : ℕ) : Fin 5 → ℕ := ![0, 0, m + 1, 0, 1]
/-- Winning point `(0, m+1, 0, 0, 0)`. -/
def aTwo (m : ℕ) : Fin 5 → ℕ := ![0, m + 1, 0, 0, 0]
/-- Winning point `(1, 0, 0, m+1, 0)`. -/
def aThree (m : ℕ) : Fin 5 → ℕ := ![1, 0, 0, m + 1, 0]
/-- Losing point `(0, 1, 1, m, 0)`. -/
def bOne (m : ℕ) : Fin 5 → ℕ := ![0, 1, 1, m, 0]
/-- Losing point `(m, 0, 0, 0, 1)`. -/
def bTwo (m : ℕ) : Fin 5 → ℕ := ![m, 0, 0, 0, 1]

/-- The game `G_{5,m}`: `W = {dot w > S} ∪ {a₁, a₂, a₃}`. -/
def gameA (m : ℕ) : SimpleGame 5 :=
  ⟨nA m, fun x => SA m < dot (wA m) x ∨ x = aOne m ∨ x = aTwo m ∨ x = aThree m⟩

theorem wA_eq_dotP (m : ℕ) (x : Fin 5 → ℕ) : dot (wA m) x = dotP (dA m) x := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := psum_five x
  rw [dot_five, dotP, Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp [wA, dA]
  ring

theorem dA_pos (m : ℕ) (hm : 2 ≤ m) (d : Fin 5) : 0 < dA m d := by
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  fin_cases d <;> simp [dA] <;> nlinarith

theorem dot_aOne (m : ℕ) : dot (wA m) (aOne m) = SA m := by
  rw [dot_five]; simp [wA, aOne, SA]

theorem dot_aTwo (m : ℕ) : dot (wA m) (aTwo m) = SA m := by
  rw [dot_five]; simp [wA, aTwo, SA]; ring

theorem dot_aThree (m : ℕ) : dot (wA m) (aThree m) = SA m := by
  rw [dot_five]; simp [wA, aThree, SA]; ring

theorem dot_bOne (m : ℕ) : dot (wA m) (bOne m) = SA m := by
  rw [dot_five]; simp [wA, bOne, SA]; ring

theorem dot_bTwo (m : ℕ) : dot (wA m) (bTwo m) = SA m := by
  rw [dot_five]; simp [wA, bTwo, SA]; ring

/-- Integer core of the hyperplane classification: `w·x = S` has exactly five solutions. -/
theorem sliceA_int (m a b c d e : ℤ) (hm : 2 ≤ m) (ha : 0 ≤ a) (ha' : a ≤ m) (hb : 0 ≤ b)
    (hb' : b ≤ m + 1) (hc : 0 ≤ c) (hc' : c ≤ m + 1) (hd : 0 ≤ d) (hd' : d ≤ m + 1)
    (he : 0 ≤ e) (he' : e ≤ 1)
    (h : (2 * m + 3) * (m + 1) * a + ((2 * m + 3) * m + 1) * b + (2 * m + 3) * m * c +
      ((2 * m + 3) * (m - 1) + 1) * d + (m + 1) * e = (2 * m + 3) * m * (m + 1) + (m + 1)) :
    (a = 0 ∧ b = 0 ∧ c = m + 1 ∧ d = 0 ∧ e = 1) ∨ (a = 0 ∧ b = m + 1 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = m + 1 ∧ e = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = m ∧ e = 0) ∨
      (a = m ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1) := by
  have key : (2 * m + 3) * ((m + 1) * a + m * b + m * c + (m - 1) * d - m * (m + 1)) =
      -(b + d + (m + 1) * e - (m + 1)) := by linear_combination h
  have hE1lo : -(m + 1) ≤ b + d + (m + 1) * e - (m + 1) := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ m + 1 by omega) he]
  have hE1hi : b + d + (m + 1) * e - (m + 1) ≤ 2 * m + 2 := by
    nlinarith [mul_le_mul_of_nonneg_left he' (show (0 : ℤ) ≤ m + 1 by omega)]
  have hE0 : (m + 1) * a + m * b + m * c + (m - 1) * d - m * (m + 1) = 0 := by
    generalize hE : (m + 1) * a + m * b + m * c + (m - 1) * d - m * (m + 1) = E at key
    rcases lt_trichotomy E 0 with hlt | heq | hgt
    · linarith [mul_le_mul_of_nonneg_left (show E ≤ -1 by omega)
        (show (0 : ℤ) ≤ 2 * m + 3 by omega)]
    · exact heq
    · linarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ E by omega)
        (show (0 : ℤ) ≤ 2 * m + 3 by omega)]
  have hE1 : b + d + (m + 1) * e - (m + 1) = 0 := by rw [hE0, mul_zero] at key; linarith
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · have hd : d = m + 1 - b := by linarith
    subst hd
    have h2 : (m + 1) * a + b + m * c = m + 1 := by linear_combination hE0
    have ha1 : a ≤ 1 := by
      by_contra hcon
      linarith [mul_nonneg (show (0 : ℤ) ≤ m by omega) hc,
        mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ a by omega) (show (0 : ℤ) ≤ m + 1 by omega)]
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · have hc1 : c ≤ 1 := by
        by_contra hcon
        linarith [mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ c by omega)
          (show (0 : ℤ) ≤ m by omega)]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · right; left; exact ⟨rfl, by linarith, rfl, by linarith, rfl⟩
      · right; right; right; left; exact ⟨rfl, by linarith, rfl, by linarith, rfl⟩
    · have hb0 : b = 0 := by linarith [mul_nonneg (show (0 : ℤ) ≤ m by omega) hc]
      subst hb0
      have hc0 : c = 0 := by
        by_contra hne
        linarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ c by omega)
          (show (0 : ℤ) ≤ m by omega)]
      subst hc0
      right; right; left; exact ⟨rfl, rfl, rfl, by ring, rfl⟩
  · have hb0 : b = 0 := by linarith
    have hd0 : d = 0 := by linarith
    subst hb0
    subst hd0
    have hK : a = m * (m + 1 - c - a) := by linear_combination hE0
    have hK0 : 0 ≤ m + 1 - c - a := by
      by_contra hcon
      linarith [mul_le_mul_of_nonneg_left (show m + 1 - c - a ≤ -1 by omega)
        (show (0 : ℤ) ≤ m by omega)]
    have hK1 : m + 1 - c - a ≤ 1 := by
      by_contra hcon
      linarith [mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ m + 1 - c - a by omega)
        (show (0 : ℤ) ≤ m by omega)]
    rcases (show m + 1 - c - a = 0 ∨ m + 1 - c - a = 1 by omega) with h0 | h1
    · left; rw [h0, mul_zero] at hK; exact ⟨hK, rfl, by linarith, rfl, rfl⟩
    · right; right; right; right; rw [h1, mul_one] at hK; exact ⟨hK, rfl, by linarith, rfl, rfl⟩

theorem eq_five {x y : Fin 5 → ℕ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) (h4 : x 4 = y 4) : x = y := by
  funext i; fin_cases i <;> assumption

/-- The hyperplane `dot (wA m) x = SA m` meets `Λ(nA m)` in exactly five points. -/
theorem sliceA (m : ℕ) (hm : 2 ≤ m) (x : Fin 5 → ℕ) (hx : InBox (nA m) x)
    (h : dot (wA m) x = SA m) :
    x = aOne m ∨ x = aTwo m ∨ x = aThree m ∨ x = bOne m ∨ x = bTwo m := by
  have h0 : x 0 ≤ m := hx 0
  have h1 : x 1 ≤ m + 1 := hx 1
  have h2 : x 2 ≤ m + 1 := hx 2
  have h3 : x 3 ≤ m + 1 := hx 3
  have h4 : x 4 ≤ 1 := hx 4
  have e : dot (wA m) x = (2 * m + 3) * (m + 1) * x 0 + ((2 * m + 3) * m + 1) * x 1 +
      (2 * m + 3) * m * x 2 + ((2 * m + 3) * (m - 1) + 1) * x 3 + (m + 1) * x 4 := by
    rw [dot_five]; rfl
  rcases sliceA_int m (x 0) (x 1) (x 2) (x 3) (x 4) (by exact_mod_cast hm) (by positivity)
      (by exact_mod_cast h0) (by positivity) (by exact_mod_cast h1) (by positivity)
      (by exact_mod_cast h2) (by positivity) (by exact_mod_cast h3) (by positivity)
      (by exact_mod_cast h4) (by rw [← e]; exact h) with
    ⟨a, b, c, d, f⟩ | ⟨a, b, c, d, f⟩ | ⟨a, b, c, d, f⟩ | ⟨a, b, c, d, f⟩ | ⟨a, b, c, d, f⟩
  · left; exact eq_five (by simp [aOne]; omega) (by simp [aOne]; omega) (by simp [aOne]; omega)
      (by simp [aOne]; omega) (by simp [aOne]; omega)
  · right; left; exact eq_five (by simp [aTwo]; omega) (by simp [aTwo]; omega)
      (by simp [aTwo]; omega) (by simp [aTwo]; omega) (by simp [aTwo]; omega)
  · right; right; left; exact eq_five (by simp [aThree]; omega) (by simp [aThree]; omega)
      (by simp [aThree]; omega) (by simp [aThree]; omega) (by simp [aThree]; omega)
  · right; right; right; left; exact eq_five (by simp [bOne]; omega) (by simp [bOne]; omega)
      (by simp [bOne]; omega) (by simp [bOne]; omega) (by simp [bOne]; omega)
  · right; right; right; right; exact eq_five (by simp [bTwo]; omega) (by simp [bTwo]; omega)
      (by simp [bTwo]; omega) (by simp [bTwo]; omega) (by simp [bTwo]; omega)

theorem gameA_W_ge (m : ℕ) (x : Fin 5 → ℕ) (_hx : InBox (nA m) x) (h : (gameA m).W x) :
    SA m ≤ dot (wA m) x := by
  rcases h with h | rfl | rfl | rfl
  · exact h.le
  · exact (dot_aOne m).ge
  · exact (dot_aTwo m).ge
  · exact (dot_aThree m).ge

theorem gameA_L_le (m : ℕ) (y : Fin 5 → ℕ) (_hy : InBox (nA m) y) (h : ¬ (gameA m).W y) :
    dot (wA m) y ≤ SA m :=
  not_lt.1 fun h' => h (Or.inl h')

theorem gameA_lose_of_lt (m : ℕ) {y : Fin 5 → ℕ} (h : dot (wA m) y < SA m) :
    ¬ (gameA m).W y := by
  rintro (h' | rfl | rfl | rfl)
  · exact lt_asymm h h'
  · rw [dot_aOne] at h; exact lt_irrefl _ h
  · rw [dot_aTwo] at h; exact lt_irrefl _ h
  · rw [dot_aThree] at h; exact lt_irrefl _ h

theorem gameA_bOne_lose (m : ℕ) (hm : 2 ≤ m) : ¬ (gameA m).W (bOne m) := by
  rintro (h | h | h | h)
  · rw [dot_bOne] at h; exact lt_irrefl _ h
  · have := congrFun h 1; simp [bOne, aOne] at this
  · have := congrFun h 1; simp [bOne, aTwo] at this; omega
  · have := congrFun h 1; simp [bOne, aThree] at this

theorem gameA_bTwo_lose (m : ℕ) (hm : 2 ≤ m) : ¬ (gameA m).W (bTwo m) := by
  rintro (h | h | h | h)
  · rw [dot_bTwo] at h; exact lt_irrefl _ h
  · have := congrFun h 0; simp [bTwo, aOne] at this; omega
  · have := congrFun h 0; simp [bTwo, aTwo] at this; omega
  · have := congrFun h 0; simp [bTwo, aThree] at this; omega

theorem gameA_isComplete (m : ℕ) (hm : 2 ≤ m) : IsComplete (gameA m) := by
  refine ⟨?_, ⟨aOne m, ?_, Or.inr (Or.inl rfl)⟩, ⟨0, fun c => Nat.zero_le _, ?_⟩, ?_⟩
  · intro c; fin_cases c <;> simp [gameA, nA]; omega
  · intro c; fin_cases c <;> simp [gameA, nA, aOne]
  · refine gameA_lose_of_lt m ?_
    have h0 : dot (wA m) 0 = 0 := by simp [dot]
    have : 0 < SA m := by unfold SA; positivity
    rw [h0]; exact this
  · intro x y _ _ hx hxy
    exact upper_of_threshold (wA_eq_dotP m) (dA_pos m hm)
      (P := fun x => x = aOne m ∨ x = aTwo m ∨ x = aThree m)
      (fun x hx => by
        rcases hx with rfl | rfl | rfl
        · exact dot_aOne m
        · exact dot_aTwo m
        · exact dot_aThree m) x y hx hxy

theorem gameA_typesDistinct (m : ℕ) (hm : 2 ≤ m) : TypesDistinct (gameA m) := by
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  intro c c' hc
  fin_cases c <;> fin_cases c' <;> simp at hc
  · refine ⟨aThree m, ![0, 1, 0, m + 1, 0], ?_, ?_, Or.inr (Or.inr (Or.inr rfl)), ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [gameA, nA, aThree]; omega
    · intro i; fin_cases i <;> simp [gameA, nA]
    · refine gameA_lose_of_lt m ?_
      rw [dot_five]; simp [wA, SA]; nlinarith
    · simp [aThree]
    · simp [aThree]
    · intro i h1 h2; fin_cases i <;> simp_all [aThree]
  · refine ⟨aTwo m, ![0, m, 1, 0, 0], ?_, ?_, Or.inr (Or.inr (Or.inl rfl)), ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [gameA, nA, aTwo]
    · intro i; fin_cases i <;> simp [gameA, nA]
    · refine gameA_lose_of_lt m ?_
      rw [dot_five]; simp [wA, SA]; nlinarith
    · simp [aTwo]
    · simp [aTwo]
    · intro i h1 h2; fin_cases i <;> simp_all [aTwo]
  · refine ⟨aOne m, ![0, 0, m, 1, 1], ?_, ?_, Or.inr (Or.inl rfl), ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [gameA, nA, aOne]
    · intro i; fin_cases i <;> simp [gameA, nA]
    · refine gameA_lose_of_lt m ?_
      rw [dot_five]; simp [wA, SA]; nlinarith
    · simp [aOne]
    · simp [aOne]
    · intro i h1 h2; fin_cases i <;> simp_all [aOne]
  · refine ⟨aThree m, ![1, 0, 0, m, 1], ?_, ?_, Or.inr (Or.inr (Or.inr rfl)), ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [gameA, nA, aThree]; omega
    · intro i; fin_cases i <;> simp [gameA, nA]; omega
    · refine gameA_lose_of_lt m ?_
      rw [dot_five]; simp [wA, SA]; nlinarith
    · simp [aThree]
    · simp [aThree]
    · intro i h1 h2; fin_cases i <;> simp_all [aThree]

theorem gameA_tradeRobust (m : ℕ) (hm : 2 ≤ m) : TradeRobust (gameA m) (m + 1) := by
  refine tradeRobust_of_forall fun j hj ⟨xs, ys, hx, hy, hsum⟩ => ?_
  obtain ⟨hxS, hyS⟩ := trade_on_slice (G := gameA m) (wA m) (SA m) (gameA_W_ge m)
    (gameA_L_le m) hx hy hsum
  have hX : ∀ i, xs i 2 + xs i 4 = (m + 2) * xs i 4 := fun i => by
    rcases (hx i).2 with h | h | h | h
    · exact (h.ne' (hxS i)).elim
    · rw [h]; simp [aOne]
    · rw [h]; simp [aTwo]
    · rw [h]; simp [aThree]
  have hY : ∀ i, ys i 2 + ys i 4 = 1 := fun i => by
    rcases sliceA m hm (ys i) (hy i).1 (hyS i) with h | h | h | h | h
    · exact absurd (Or.inr (Or.inl h)) (hy i).2
    · exact absurd (Or.inr (Or.inr (Or.inl h))) (hy i).2
    · exact absurd (Or.inr (Or.inr (Or.inr h))) (hy i).2
    · rw [h]; simp [bOne]
    · rw [h]; simp [bTwo]
  have e1 : (∑ i, ys i) 2 + (∑ i, ys i) 4 = j := by
    simp only [Finset.sum_apply, ← Finset.sum_add_distrib, hY]; simp
  have e2 : (∑ i, xs i) 2 + (∑ i, xs i) 4 = (m + 2) * (∑ i, xs i) 4 := by
    simp only [Finset.sum_apply, ← Finset.sum_add_distrib, hX, ← Finset.mul_sum]
  rw [hsum] at e2
  rcases Nat.eq_zero_or_pos ((∑ i, ys i) 4) with h0 | hpos
  · rw [h0] at e2; omega
  · nlinarith

theorem gameA_hasTrade (m : ℕ) (hm : 2 ≤ m) : HasTrade (gameA m) (m + 2) := by
  refine ⟨Matrix.vecCons (aOne m) (Matrix.vecCons (aTwo m) fun _ : Fin m => aThree m),
    Matrix.vecCons (bTwo m) fun _ : Fin (m + 1) => bOne m, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun _ => ?_) i) i
    · refine ⟨?_, Or.inr (Or.inl rfl)⟩
      intro c; fin_cases c <;> simp [gameA, nA, aOne]
    · refine ⟨?_, Or.inr (Or.inr (Or.inl rfl))⟩
      intro c; fin_cases c <;> simp [gameA, nA, aTwo]
    · refine ⟨?_, Or.inr (Or.inr (Or.inr rfl))⟩
      intro c; fin_cases c <;> simp [gameA, nA, aThree]; omega
  · intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · refine ⟨?_, gameA_bTwo_lose m hm⟩
      intro c; fin_cases c <;> simp [gameA, nA, bTwo]
    · refine ⟨?_, gameA_bOne_lose m hm⟩
      intro c; fin_cases c <;> simp [gameA, nA, bOne]
  · funext c
    simp [Finset.sum_apply, Fin.sum_univ_succ]
    fin_cases c <;> simp [aOne, aTwo, aThree, bOne, bTwo]; ring

/-- Theorem A, `t = 5`: `G_{5,m}` is `(m+1)`-trade robust and not `(m+2)`-trade robust. -/
theorem gameA_exactGap (m : ℕ) (hm : 2 ≤ m) : ExactGap (gameA m) (m + 1) :=
  ⟨gameA_isComplete m hm, gameA_typesDistinct m hm, gameA_tradeRobust m hm,
    fun h => h (m + 2) (by omega) le_rfl (gameA_hasTrade m hm)⟩

/-! ## Adding one voter type

A single new strongest type with one voter is added either as a vetoer (`vetoLift`: winning
needs the new voter and a winning vector of `G`) or as a passer (`passLift`: the new voter wins
alone, otherwise `G` decides). Every trade of the lifted game is a lifted trade of `G`, so the
trade-robustness level is unchanged. These are the steps `d = 1` of the binary-prefix lifting
lemma, with prefix bit `1` (veto) or `0` (passer). -/

theorem psum_head {s : ℕ} (z : Fin (s + 1) → ℕ) : psum z 0 = z 0 := by
  rw [psum_eq_add]; simp

theorem psum_succ_tail {s : ℕ} (z : Fin (s + 1) → ℕ) (c : Fin s) :
    psum z c.succ = z 0 + psum (Fin.tail z) c := by
  simp [psum, Fin.sum_univ_succ, Fin.tail]

theorem inBox_tail {s : ℕ} {n : Fin s → ℕ} {z : Fin (s + 1) → ℕ}
    (h : InBox (Fin.cons 1 n : Fin (s + 1) → ℕ) z) : InBox n (Fin.tail z) :=
  fun c => by simpa [Fin.tail] using h c.succ

theorem inBox_cons {s : ℕ} {n x : Fin s → ℕ} {a : ℕ} (ha : a ≤ 1) (hx : InBox n x) :
    InBox (Fin.cons 1 n : Fin (s + 1) → ℕ) (Fin.cons a x : Fin (s + 1) → ℕ) := by
  intro c
  cases c using Fin.cases with
  | zero => simpa using ha
  | succ c => simpa using hx c

theorem dominates_head {s : ℕ} {z z' : Fin (s + 1) → ℕ} (h : Dominates z' z) : z 0 ≤ z' 0 := by
  have := h 0; rwa [psum_head, psum_head] at this

theorem dominates_tail {s : ℕ} {z z' : Fin (s + 1) → ℕ} (h : Dominates z' z)
    (h0 : z' 0 = z 0) : Dominates (Fin.tail z') (Fin.tail z) := fun c => by
  have := h c.succ; rw [psum_succ_tail, psum_succ_tail, h0] at this; omega

/-- New vetoer: `(y, x)` wins iff `y = 1` and `x` wins in `G`. -/
def vetoLift {s : ℕ} (G : SimpleGame (s + 1)) : SimpleGame (s + 2) :=
  ⟨Fin.cons 1 G.n, fun z => z 0 = 1 ∧ G.W (Fin.tail z)⟩

/-- New passer: `(y, x)` wins iff `y = 1` or `x` wins in `G`. -/
def passLift {s : ℕ} (G : SimpleGame (s + 1)) : SimpleGame (s + 2) :=
  ⟨Fin.cons 1 G.n, fun z => z 0 = 1 ∨ G.W (Fin.tail z)⟩

theorem vetoLift_W {s : ℕ} (G : SimpleGame (s + 1)) (z : Fin (s + 2) → ℕ) :
    (vetoLift G).W z ↔ z 0 = 1 ∧ G.W (Fin.tail z) := Iff.rfl

theorem passLift_W {s : ℕ} (G : SimpleGame (s + 1)) (z : Fin (s + 2) → ℕ) :
    (passLift G).W z ↔ z 0 = 1 ∨ G.W (Fin.tail z) := Iff.rfl

theorem vetoLift_isComplete {s : ℕ} {G : SimpleGame (s + 1)} (hG : IsComplete G) :
    IsComplete (vetoLift G) := by
  obtain ⟨hn, ⟨a, ha, haW⟩, ⟨b, hb, -⟩, hup⟩ := hG
  refine ⟨fun c => ?_, ⟨Fin.cons 1 a, inBox_cons le_rfl ha, by simpa [vetoLift_W] using haW⟩,
    ⟨Fin.cons 0 b, inBox_cons (Nat.zero_le 1) hb, by simp [vetoLift_W]⟩, ?_⟩
  · cases c using Fin.cases with
    | zero => simp [vetoLift]
    | succ c => simpa [vetoLift] using hn c
  · intro z z' hz hz' hW hd
    rw [vetoLift_W] at hW ⊢
    have h1 : z' 0 ≤ 1 := by simpa [vetoLift] using hz' 0
    have h2 := dominates_head hd
    have e0 : z' 0 = 1 := by omega
    exact ⟨e0, hup _ _ (inBox_tail hz) (inBox_tail hz') hW.2
      (dominates_tail hd (by omega))⟩

theorem passLift_isComplete {s : ℕ} {G : SimpleGame (s + 1)} (hG : IsComplete G) :
    IsComplete (passLift G) := by
  obtain ⟨hn, ⟨a, ha, -⟩, ⟨b, hb, hbL⟩, hup⟩ := hG
  refine ⟨fun c => ?_, ⟨Fin.cons 1 a, inBox_cons le_rfl ha, by simp [passLift_W]⟩,
    ⟨Fin.cons 0 b, inBox_cons (Nat.zero_le 1) hb, by simpa [passLift_W] using hbL⟩, ?_⟩
  · cases c using Fin.cases with
    | zero => simp [passLift]
    | succ c => simpa [passLift] using hn c
  · intro z z' hz hz' hW hd
    rw [passLift_W] at hW ⊢
    have h1 : z' 0 ≤ 1 := by simpa [passLift] using hz' 0
    have h2 := dominates_head hd
    by_cases e : z' 0 = 1
    · exact Or.inl e
    · rcases hW with hW | hW
      · omega
      · exact Or.inr (hup _ _ (inBox_tail hz) (inBox_tail hz') hW
          (dominates_tail hd (by omega)))

/-- Distinctness of all consecutive types of a one-type extension, from distinctness in `G`
(lifted with a fixed head value `h`) and a witness for the new pair `(0, 1)`. -/
theorem typesDistinct_of_cons {s : ℕ} {G : SimpleGame (s + 1)} {G' : SimpleGame (s + 2)}
    (hn : G'.n = Fin.cons 1 G.n) (h : ℕ) (hh : h ≤ 1)
    (hW : ∀ x, G.W x → G'.W (Fin.cons h x)) (hL : ∀ y, ¬ G.W y → ¬ G'.W (Fin.cons h y))
    (hD : TypesDistinct G)
    (h01 : ∃ x y : Fin (s + 2) → ℕ, InBox G'.n x ∧ InBox G'.n y ∧ G'.W x ∧ ¬ G'.W y ∧
      y 0 + 1 = x 0 ∧ y (Fin.succ 0) = x (Fin.succ 0) + 1 ∧
      ∀ i, i ≠ 0 → i ≠ Fin.succ 0 → y i = x i) :
    TypesDistinct G' := by
  intro c c' hc
  cases c using Fin.cases with
  | zero =>
    cases c' using Fin.cases with
    | zero => simp at hc
    | succ c'0 =>
      have : c'0 = 0 := Fin.ext (by simpa using hc)
      subst this
      exact h01
  | succ c0 =>
    cases c' using Fin.cases with
    | zero => simp at hc
    | succ c0' =>
      have hc' : c0'.val = c0.val + 1 := by simpa using hc
      obtain ⟨x, y, hx, hy, hxW, hyL, e1, e2, e3⟩ := hD c0 c0' hc'
      refine ⟨Fin.cons h x, Fin.cons h y, ?_, ?_, hW x hxW, hL y hyL, by simpa using e1,
        by simpa using e2, ?_⟩
      · rw [hn]; exact inBox_cons hh hx
      · rw [hn]; exact inBox_cons hh hy
      · intro i hi1 hi2
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          simpa using e3 i (fun h' => hi1 (by rw [h'])) (fun h' => hi2 (by rw [h']))

theorem vetoLift_typesDistinct {s : ℕ} {G : SimpleGame (s + 1)} (hD : TypesDistinct G)
    {a : Fin (s + 1) → ℕ} (ha : InBox G.n a) (haW : G.W a) (ha0 : a 0 < G.n 0) :
    TypesDistinct (vetoLift G) := by
  refine typesDistinct_of_cons rfl 1 le_rfl (fun x hx => by simpa [vetoLift_W] using hx)
    (fun y hy h => hy (by simpa [vetoLift_W] using h)) hD ?_
  have hub : InBox G.n (Function.update a 0 (a 0 + 1)) := by
    intro i
    by_cases hi : i = 0
    · subst hi; simpa using ha0
    · simpa [hi] using ha i
  refine ⟨Fin.cons 1 a, Fin.cons 0 (Function.update a 0 (a 0 + 1)), inBox_cons le_rfl ha,
    inBox_cons (Nat.zero_le 1) hub, by simpa [vetoLift_W] using haW,
    by simp [vetoLift_W], by simp, by simp, ?_⟩
  intro i hi1 hi2
  cases i using Fin.cases with
  | zero => exact absurd rfl hi1
  | succ i =>
    have : i ≠ 0 := fun h' => hi2 (by rw [h'])
    simp [this]

theorem passLift_typesDistinct {s : ℕ} {G : SimpleGame (s + 1)} (hD : TypesDistinct G)
    {b : Fin (s + 1) → ℕ} (hb : InBox G.n b) (hbL : ¬ G.W b) (hb0 : 0 < b 0) :
    TypesDistinct (passLift G) := by
  refine typesDistinct_of_cons rfl 0 (Nat.zero_le 1)
    (fun x hx => by simpa [passLift_W] using hx)
    (fun y hy h => hy (by simpa [passLift_W] using h)) hD ?_
  have hub : InBox G.n (Function.update b 0 (b 0 - 1)) := by
    intro i
    by_cases hi : i = 0
    · subst hi; have := hb 0; simp; omega
    · simpa [hi] using hb i
  refine ⟨Fin.cons 1 (Function.update b 0 (b 0 - 1)), Fin.cons 0 b, inBox_cons le_rfl hub,
    inBox_cons (Nat.zero_le 1) hb, by simp [passLift_W], by simpa [passLift_W] using hbL,
    by simp, by simp; omega, ?_⟩
  intro i hi1 hi2
  cases i using Fin.cases with
  | zero => exact absurd rfl hi1
  | succ i =>
    have : i ≠ 0 := fun h' => hi2 (by rw [h'])
    simp [this]

theorem hasTrade_vetoLift_iff {s : ℕ} (G : SimpleGame (s + 1)) (j : ℕ) :
    HasTrade (vetoLift G) j ↔ HasTrade G j := by
  constructor
  · rintro ⟨xs, ys, hx, hy, hsum⟩
    have hsum0 : ∑ i, xs i 0 = ∑ i, ys i 0 := by
      simpa [Finset.sum_apply] using congrFun hsum 0
    have hx0 : ∀ i, xs i 0 = 1 := fun i => ((vetoLift_W G _).1 (hx i).2).1
    have hy1 : ∀ i ∈ (univ : Finset (Fin j)), ys i 0 ≤ 1 := fun i _ => by
      simpa [vetoLift] using (hy i).1 0
    have hy0 : ∀ i, ys i 0 = 1 := by
      have h' : ∑ i, ys i 0 = ∑ _i : Fin j, 1 := by rw [← hsum0]; simp [hx0]
      intro i; exact (Finset.sum_eq_sum_iff_of_le hy1).1 h' i (mem_univ i)
    refine ⟨fun i => Fin.tail (xs i), fun i => Fin.tail (ys i),
      fun i => ⟨inBox_tail (hx i).1, ((vetoLift_W G _).1 (hx i).2).2⟩,
      fun i => ⟨inBox_tail (hy i).1, fun h => (hy i).2 ((vetoLift_W G _).2 ⟨hy0 i, h⟩)⟩, ?_⟩
    funext c
    simpa [Finset.sum_apply, Fin.tail] using congrFun hsum c.succ
  · rintro ⟨xs, ys, hx, hy, hsum⟩
    refine ⟨fun i => Fin.cons 1 (xs i), fun i => Fin.cons 1 (ys i),
      fun i => ⟨inBox_cons le_rfl (hx i).1, by simpa [vetoLift_W] using (hx i).2⟩,
      fun i => ⟨inBox_cons le_rfl (hy i).1, by simpa [vetoLift_W] using (hy i).2⟩, ?_⟩
    funext c
    cases c using Fin.cases with
    | zero => simp [Finset.sum_apply]
    | succ c => simpa [Finset.sum_apply] using congrFun hsum c

theorem hasTrade_passLift_iff {s : ℕ} (G : SimpleGame (s + 1)) (j : ℕ) :
    HasTrade (passLift G) j ↔ HasTrade G j := by
  constructor
  · rintro ⟨xs, ys, hx, hy, hsum⟩
    have hsum0 : ∑ i, xs i 0 = ∑ i, ys i 0 := by
      simpa [Finset.sum_apply] using congrFun hsum 0
    have hy0 : ∀ i, ys i 0 = 0 := fun i => by
      have h1 : ys i 0 ≤ 1 := by simpa [passLift] using (hy i).1 0
      have h2 : ys i 0 ≠ 1 := fun h => (hy i).2 ((passLift_W G _).2 (Or.inl h))
      omega
    have hx0 : ∀ i, xs i 0 = 0 := by
      have h' : ∑ i, xs i 0 = 0 := by rw [hsum0]; simp [hy0]
      intro i; exact (Finset.sum_eq_zero_iff.1 h') i (mem_univ i)
    refine ⟨fun i => Fin.tail (xs i), fun i => Fin.tail (ys i), fun i => ⟨inBox_tail (hx i).1,
      ((passLift_W G _).1 (hx i).2).resolve_left (by rw [hx0 i]; omega)⟩,
      fun i => ⟨inBox_tail (hy i).1, fun h => (hy i).2 ((passLift_W G _).2 (Or.inr h))⟩, ?_⟩
    funext c
    simpa [Finset.sum_apply, Fin.tail] using congrFun hsum c.succ
  · rintro ⟨xs, ys, hx, hy, hsum⟩
    refine ⟨fun i => Fin.cons 0 (xs i), fun i => Fin.cons 0 (ys i),
      fun i => ⟨inBox_cons (Nat.zero_le 1) (hx i).1, by simpa [passLift_W] using (hx i).2⟩,
      fun i => ⟨inBox_cons (Nat.zero_le 1) (hy i).1, by simpa [passLift_W] using (hy i).2⟩, ?_⟩
    funext c
    cases c using Fin.cases with
    | zero => simp [Finset.sum_apply]
    | succ c => simpa [Finset.sum_apply] using congrFun hsum c

theorem tradeRobust_vetoLift_iff {s : ℕ} (G : SimpleGame (s + 1)) (k : ℕ) :
    TradeRobust (vetoLift G) k ↔ TradeRobust G k :=
  ⟨fun h j h1 h2 ht => h j h1 h2 ((hasTrade_vetoLift_iff G j).2 ht),
    fun h j h1 h2 ht => h j h1 h2 ((hasTrade_vetoLift_iff G j).1 ht)⟩

theorem tradeRobust_passLift_iff {s : ℕ} (G : SimpleGame (s + 1)) (k : ℕ) :
    TradeRobust (passLift G) k ↔ TradeRobust G k :=
  ⟨fun h j h1 h2 ht => h j h1 h2 ((hasTrade_passLift_iff G j).2 ht),
    fun h j h1 h2 ht => h j h1 h2 ((hasTrade_passLift_iff G j).1 ht)⟩

/-- A complete game with a trade has a winning vector with `x₀ < n₀` or a losing vector with
`x₀ > 0`, so one of the two lifts keeps the new pair of types distinct. -/
theorem liftable_of_hasTrade {s : ℕ} {G : SimpleGame (s + 1)} (hG : IsComplete G) {j : ℕ}
    (hj : 1 ≤ j) (ht : HasTrade G j) :
    (∃ a, InBox G.n a ∧ G.W a ∧ a 0 < G.n 0) ∨ (∃ b, InBox G.n b ∧ ¬ G.W b ∧ 0 < b 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨xs, ys, hx, hy, hsum⟩ := ht
  have hy0 : ∀ i, ys i 0 = 0 := fun i => Nat.le_zero.1 (h2 _ (hy i).1 (hy i).2)
  have e : ∑ i, xs i 0 = 0 := by
    have := congrFun hsum 0
    simp only [Finset.sum_apply, hy0, Finset.sum_const_zero] at this
    exact this
  have h3 : xs ⟨0, hj⟩ 0 = 0 := (Finset.sum_eq_zero_iff.1 e) _ (mem_univ _)
  have h4 := h1 _ (hx ⟨0, hj⟩).1 (hx ⟨0, hj⟩).2
  have h5 := hG.1 0
  omega

/-- Binary-prefix lifting, one step: an exact gap on `s + 1` types gives one on `s + 2`. -/
theorem exists_exactGap_succ {s k : ℕ} {G : SimpleGame (s + 1)} (hG : ExactGap G k) :
    ∃ G' : SimpleGame (s + 2), ExactGap G' k := by
  obtain ⟨hC, hD, hR, hNR⟩ := hG
  have ht : ∃ j, 1 ≤ j ∧ HasTrade G j := by
    by_contra h
    push Not at h
    exact hNR fun j hj _ => h j hj
  obtain ⟨j, hj, htj⟩ := ht
  rcases liftable_of_hasTrade hC hj htj with ⟨a, ha, haW, ha0⟩ | ⟨b, hb, hbL, hb0⟩
  · exact ⟨vetoLift G, vetoLift_isComplete hC, vetoLift_typesDistinct hD ha haW ha0,
      (tradeRobust_vetoLift_iff G k).2 hR, fun h => hNR ((tradeRobust_vetoLift_iff G _).1 h)⟩
  · exact ⟨passLift G, passLift_isComplete hC, passLift_typesDistinct hD hb hbL hb0,
      (tradeRobust_passLift_iff G k).2 hR, fun h => hNR ((tradeRobust_passLift_iff G _).1 h)⟩

/-- Binary-prefix lifting lemma: an exact gap on `t₀ ≥ 1` types gives one on every `t ≥ t₀`. -/
theorem exists_exactGap_of_le {t0 k : ℕ} (ht0 : 1 ≤ t0)
    (h : ∃ G : SimpleGame t0, ExactGap G k) (t : ℕ) (ht : t0 ≤ t) :
    ∃ G : SimpleGame t, ExactGap G k := by
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t ht ih =>
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨G, hG⟩ := ih
    exact exists_exactGap_succ hG

/-! ## Theorem B: four-type games at `(r, t) = (3, 4)` and `(4, 4)` -/

theorem dot_four (w : Fin 4 → ℤ) (x : Fin 4 → ℕ) :
    dot w x = w 0 * x 0 + w 1 * x 1 + w 2 * x 2 + w 3 * x 3 := by
  rw [dot, Fin.sum_univ_four]

theorem psum_four (x : Fin 4 → ℕ) :
    psum x 0 = x 0 ∧ psum x 1 = x 0 + x 1 ∧ psum x 2 = x 0 + x 1 + x 2 ∧
      psum x 3 = x 0 + x 1 + x 2 + x 3 := by
  simp (config := { decide := true }) [psum, Fin.sum_univ_four]

theorem dominates_four (x y : Fin 4 → ℕ) : Dominates x y ↔ y 0 ≤ x 0 ∧ y 0 + y 1 ≤ x 0 + x 1 ∧
    y 0 + y 1 + y 2 ≤ x 0 + x 1 + x 2 ∧ y 0 + y 1 + y 2 + y 3 ≤ x 0 + x 1 + x 2 + x 3 := by
  obtain ⟨a0, a1, a2, a3⟩ := psum_four x
  obtain ⟨b0, b1, b2, b3⟩ := psum_four y
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [a0, b0] at h0
    rw [a1, b1] at h1
    rw [a2, b2] at h2
    rw [a3, b3] at h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ c
    fin_cases c
    · show psum y 0 ≤ psum x 0; rw [a0, b0]; exact h0
    · show psum y 1 ≤ psum x 1; rw [a1, b1]; exact h1
    · show psum y 2 ≤ psum x 2; rw [a2, b2]; exact h2
    · show psum y 3 ≤ psum x 3; rw [a3, b3]; exact h3

theorem fun_eq_iff_four (x y : Fin 4 → ℕ) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem exists_fin_three_iff {p : Fin 3 → Prop} : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 := by
  constructor
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h) <;> exact ⟨_, h⟩

theorem exists_fin_four_iff {p : Fin 4 → Prop} : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 := by
  constructor
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h) <;> exact ⟨_, h⟩

/-! ### `(r, t) = (3, 4)`: 14 voters, 3-trade robust, not 4-trade robust -/

/-- Cardinalities `(3, 4, 3, 4)`. -/
def nB34 : Fin 4 → ℕ := ![3, 4, 3, 4]
/-- Weights `(12, 9, 8, 7)`; the quota is `88`. -/
def wB34 : Fin 4 → ℤ := ![12, 9, 8, 7]
/-- Differences of `wB34`. -/
def dB34 : Fin 4 → ℤ := ![3, 1, 1, 7]
/-- The interior point `p* = (2, 3, 2, 3)`. -/
def pB34 : Fin 4 → ℕ := ![2, 3, 2, 3]
/-- The vertices `v₁, …, v₄` of the lattice simplex. -/
def vB34 : Fin 4 → Fin 4 → ℕ := ![![0, 4, 3, 4], ![3, 0, 3, 4], ![2, 4, 0, 4], ![3, 4, 2, 0]]
/-- Shift-minimal winning vectors `M_{(3,4)}`. -/
def rowsB34 : Fin 3 → Fin 4 → ℕ := ![![3, 1, 2, 4], ![2, 3, 2, 3], ![1, 3, 3, 4]]
/-- `W = {w·x > 88} ∪ {p*}`. -/
def gameB34 : SimpleGame 4 := ⟨nB34, fun x => 88 < dot wB34 x ∨ x = pB34⟩

theorem dot_wB34 (x : Fin 4 → ℕ) : dot wB34 x = 12 * (x 0 : ℤ) + 9 * x 1 + 8 * x 2 + 7 * x 3 := by
  rw [dot_four]; rfl

theorem wB34_eq_dotP (x : Fin 4 → ℕ) : dot wB34 x = dotP dB34 x := by
  obtain ⟨h0, h1, h2, h3⟩ := psum_four x
  rw [dot_wB34, dotP, Fin.sum_univ_four, h0, h1, h2, h3]
  simp [dB34]
  ring

theorem gameB34_W_iff (x : Fin 4 → ℕ) : gameB34.W x ↔
    88 < 12 * x 0 + 9 * x 1 + 8 * x 2 + 7 * x 3 ∨ (x 0 = 2 ∧ x 1 = 3 ∧ x 2 = 2 ∧ x 3 = 3) := by
  have e2 : x = pB34 ↔ x 0 = 2 ∧ x 1 = 3 ∧ x 2 = 2 ∧ x 3 = 3 := fun_eq_iff_four x pB34
  show 88 < dot wB34 x ∨ x = pB34 ↔ _
  rw [dot_wB34, e2]
  constructor
  · rintro (h | h)
    · exact Or.inl (by omega)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by omega)
    · exact Or.inr h

theorem rowsB34_iff (x : Fin 4 → ℕ) : (∃ i, Dominates x (rowsB34 i)) ↔
    (3 ≤ x 0 ∧ 3 + 1 ≤ x 0 + x 1 ∧ 3 + 1 + 2 ≤ x 0 + x 1 + x 2 ∧
      3 + 1 + 2 + 4 ≤ x 0 + x 1 + x 2 + x 3) ∨
    (2 ≤ x 0 ∧ 2 + 3 ≤ x 0 + x 1 ∧ 2 + 3 + 2 ≤ x 0 + x 1 + x 2 ∧
      2 + 3 + 2 + 3 ≤ x 0 + x 1 + x 2 + x 3) ∨
    (1 ≤ x 0 ∧ 1 + 3 ≤ x 0 + x 1 ∧ 1 + 3 + 3 ≤ x 0 + x 1 + x 2 ∧
      1 + 3 + 3 + 4 ≤ x 0 + x 1 + x 2 + x 3) := by
  rw [exists_fin_three_iff, dominates_four, dominates_four, dominates_four]
  exact Iff.rfl

theorem rowsB34_nat : ∀ a < 4, ∀ b < 5, ∀ c < 4, ∀ d < 5,
    ((88 < 12 * a + 9 * b + 8 * c + 7 * d ∨ (a = 2 ∧ b = 3 ∧ c = 2 ∧ d = 3)) ↔
    ((3 ≤ a ∧ 3 + 1 ≤ a + b ∧ 3 + 1 + 2 ≤ a + b + c ∧ 3 + 1 + 2 + 4 ≤ a + b + c + d) ∨
    (2 ≤ a ∧ 2 + 3 ≤ a + b ∧ 2 + 3 + 2 ≤ a + b + c ∧ 2 + 3 + 2 + 3 ≤ a + b + c + d) ∨
    (1 ≤ a ∧ 1 + 3 ≤ a + b ∧ 1 + 3 + 3 ≤ a + b + c ∧ 1 + 3 + 3 + 4 ≤ a + b + c + d))) := by
  intro a ha b hb c hc d hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

theorem sliceB34_nat : ∀ a < 4, ∀ b < 5, ∀ c < 4, ∀ d < 5,
    12 * a + 9 * b + 8 * c + 7 * d = 88 → (a = 2 ∧ b = 3 ∧ c = 2 ∧ d = 3) ∨ d = 4 ∨ d = 0 := by
  intro a ha b hb c hc d hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

/-- `M_{(3,4)}` lists the shift-minimal winning vectors of `gameB34`, so `r = 3`. -/
theorem gameB34_shiftMinimal :
    (∀ x, InBox nB34 x → (gameB34.W x ↔ ∃ i, Dominates x (rowsB34 i))) ∧
      (∀ i, InBox nB34 (rowsB34 i)) ∧ ∀ i j, i ≠ j → ¬ Dominates (rowsB34 i) (rowsB34 j) := by
  refine ⟨fun x hx => ?_, fun i c => ?_, fun i j hij => ?_⟩
  · have b0 : x 0 ≤ 3 := hx 0
    have b1 : x 1 ≤ 4 := hx 1
    have b2 : x 2 ≤ 3 := hx 2
    have b3 : x 3 ≤ 4 := hx 3
    rw [gameB34_W_iff, rowsB34_iff]
    exact rowsB34_nat (x 0) (by omega) (x 1) (by omega) (x 2) (by omega) (x 3) (by omega)
  · fin_cases i <;> fin_cases c <;> decide
  · rw [dominates_four]
    fin_cases i <;> fin_cases j <;> simp at hij <;> decide

theorem gameB34_W_ge (x : Fin 4 → ℕ) (_hx : InBox gameB34.n x) (h : gameB34.W x) :
    88 ≤ dot wB34 x := by
  rcases h with h | rfl
  · exact h.le
  · rw [dot_wB34]; decide

theorem gameB34_L_le (y : Fin 4 → ℕ) (_hy : InBox gameB34.n y) (h : ¬ gameB34.W y) :
    dot wB34 y ≤ 88 :=
  not_lt.1 fun h' => h (Or.inl h')

theorem gameB34_isComplete : IsComplete gameB34 := by
  refine ⟨fun c => ?_, ⟨pB34, fun c => ?_, Or.inr rfl⟩, ⟨0, fun c => Nat.zero_le _, ?_⟩, ?_⟩
  · fin_cases c <;> decide
  · fin_cases c <;> decide
  · rw [gameB34_W_iff]; decide
  · intro x y _ _ hx hxy
    exact upper_of_threshold wB34_eq_dotP (fun d => by fin_cases d <;> decide)
      (P := fun x => x = pB34) (fun x hx => by rw [hx, dot_wB34]; decide) x y hx hxy

theorem gameB34_typesDistinct : TypesDistinct gameB34 := by
  intro c c' hc
  fin_cases c <;> fin_cases c' <;> simp at hc
  · refine ⟨![1, 3, 3, 4], ![0, 4, 3, 4], fun i => ?_, fun i => ?_, ?_, ?_, rfl, rfl, ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · rw [gameB34_W_iff]; decide
    · rw [gameB34_W_iff]; decide
    · intro i h1 h2; fin_cases i <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  · refine ⟨![2, 3, 2, 3], ![2, 2, 3, 3], fun i => ?_, fun i => ?_, ?_, ?_, rfl, rfl, ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · rw [gameB34_W_iff]; decide
    · rw [gameB34_W_iff]; decide
    · intro i h1 h2; fin_cases i <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  · refine ⟨![2, 3, 2, 3], ![2, 3, 1, 4], fun i => ?_, fun i => ?_, ?_, ?_, rfl, rfl, ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · rw [gameB34_W_iff]; decide
    · rw [gameB34_W_iff]; decide
    · intro i h1 h2; fin_cases i <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem gameB34_tradeRobust : TradeRobust gameB34 3 := by
  refine tradeRobust_of_forall fun j hj ⟨xs, ys, hx, hy, hsum⟩ => ?_
  obtain ⟨hxS, hyS⟩ := trade_on_slice (G := gameB34) wB34 88 gameB34_W_ge gameB34_L_le hx hy hsum
  have hX : ∀ i, xs i 3 = 3 := fun i => by
    rcases (hx i).2 with h | h
    · exact (h.ne' (hxS i)).elim
    · rw [h]; rfl
  have hY : ∀ i, 4 ∣ ys i 3 := fun i => by
    have hb := (hy i).1
    have hs := hyS i
    rw [dot_wB34] at hs
    have b0 : ys i 0 ≤ 3 := hb 0
    have b1 : ys i 1 ≤ 4 := hb 1
    have b2 : ys i 2 ≤ 3 := hb 2
    have b3 : ys i 3 ≤ 4 := hb 3
    rcases sliceB34_nat (ys i 0) (by omega) (ys i 1) (by omega) (ys i 2) (by omega) (ys i 3)
      (by omega) (by omega) with h | h | h
    · exact absurd ((gameB34_W_iff _).2 (Or.inr h)) (hy i).2
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  have e := congrFun hsum 3
  simp only [Finset.sum_apply, hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at e
  have hd : 4 ∣ ∑ i, ys i 3 := Finset.dvd_sum fun i _ => hY i
  omega

theorem pB34_box : InBox gameB34.n pB34 := fun c => by fin_cases c <;> decide

theorem gameB34_hasTrade : HasTrade gameB34 4 := by
  refine ⟨fun _ => pB34, vB34, fun _ => ⟨pB34_box, Or.inr rfl⟩, fun i => ⟨fun c => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases c <;> decide
  · rw [gameB34_W_iff]; fin_cases i <;> decide
  · funext c
    fin_cases c <;> simp [Finset.sum_apply, Fin.sum_univ_four, pB34, vB34]

/-- Theorem B, `(r, t) = (3, 4)`: 3-trade robust and not 4-trade robust. -/
theorem gameB34_exactGap : ExactGap gameB34 3 :=
  ⟨gameB34_isComplete, gameB34_typesDistinct, gameB34_tradeRobust,
    fun h => h 4 (by omega) le_rfl gameB34_hasTrade⟩

/-! ### `(r, t) = (4, 4)`: 18 voters, 4-trade robust, not 5-trade robust -/

/-- Cardinalities `(4, 5, 4, 5)`. -/
def nB44 : Fin 4 → ℕ := ![4, 5, 4, 5]
/-- Weights `(20, 16, 15, 13)`; the quota is `205`. -/
def wB44 : Fin 4 → ℤ := ![20, 16, 15, 13]
/-- Differences of `wB44`. -/
def dB44 : Fin 4 → ℤ := ![4, 1, 2, 13]
/-- The interior point `p* = (3, 3, 3, 4)`. -/
def pB44 : Fin 4 → ℕ := ![3, 3, 3, 4]
/-- The trade `5 p* = v₁ + 2 v₂ + v₃ + v₄` as five losing vectors. -/
def vB44 : Fin 5 → Fin 4 → ℕ :=
  ![![0, 5, 4, 5], ![4, 0, 4, 5], ![4, 0, 4, 5], ![3, 5, 0, 5], ![4, 5, 3, 0]]
/-- Shift-minimal winning vectors `M_{(4,4)}`. -/
def rowsB44 : Fin 4 → Fin 4 → ℕ :=
  ![![4, 1, 3, 5], ![3, 3, 3, 4], ![2, 5, 4, 2], ![1, 4, 4, 5]]
/-- `W = {w·x > 205} ∪ {p*}`. -/
def gameB44 : SimpleGame 4 := ⟨nB44, fun x => 205 < dot wB44 x ∨ x = pB44⟩

theorem dot_wB44 (x : Fin 4 → ℕ) :
    dot wB44 x = 20 * (x 0 : ℤ) + 16 * x 1 + 15 * x 2 + 13 * x 3 := by
  rw [dot_four]; rfl

theorem wB44_eq_dotP (x : Fin 4 → ℕ) : dot wB44 x = dotP dB44 x := by
  obtain ⟨h0, h1, h2, h3⟩ := psum_four x
  rw [dot_wB44, dotP, Fin.sum_univ_four, h0, h1, h2, h3]
  simp [dB44]
  ring

theorem gameB44_W_iff (x : Fin 4 → ℕ) : gameB44.W x ↔
    205 < 20 * x 0 + 16 * x 1 + 15 * x 2 + 13 * x 3 ∨
      (x 0 = 3 ∧ x 1 = 3 ∧ x 2 = 3 ∧ x 3 = 4) := by
  have e2 : x = pB44 ↔ x 0 = 3 ∧ x 1 = 3 ∧ x 2 = 3 ∧ x 3 = 4 := fun_eq_iff_four x pB44
  show 205 < dot wB44 x ∨ x = pB44 ↔ _
  rw [dot_wB44, e2]
  constructor
  · rintro (h | h)
    · exact Or.inl (by omega)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by omega)
    · exact Or.inr h

theorem rowsB44_iff (x : Fin 4 → ℕ) : (∃ i, Dominates x (rowsB44 i)) ↔
    (4 ≤ x 0 ∧ 4 + 1 ≤ x 0 + x 1 ∧ 4 + 1 + 3 ≤ x 0 + x 1 + x 2 ∧
      4 + 1 + 3 + 5 ≤ x 0 + x 1 + x 2 + x 3) ∨
    (3 ≤ x 0 ∧ 3 + 3 ≤ x 0 + x 1 ∧ 3 + 3 + 3 ≤ x 0 + x 1 + x 2 ∧
      3 + 3 + 3 + 4 ≤ x 0 + x 1 + x 2 + x 3) ∨
    (2 ≤ x 0 ∧ 2 + 5 ≤ x 0 + x 1 ∧ 2 + 5 + 4 ≤ x 0 + x 1 + x 2 ∧
      2 + 5 + 4 + 2 ≤ x 0 + x 1 + x 2 + x 3) ∨
    (1 ≤ x 0 ∧ 1 + 4 ≤ x 0 + x 1 ∧ 1 + 4 + 4 ≤ x 0 + x 1 + x 2 ∧
      1 + 4 + 4 + 5 ≤ x 0 + x 1 + x 2 + x 3) := by
  rw [exists_fin_four_iff, dominates_four, dominates_four, dominates_four, dominates_four]
  exact Iff.rfl

/-- Box-wise equivalence of the threshold description and the rows of `gameB44`. -/
def rowsB44Prop (a b c d : ℕ) : Prop :=
  ((205 < 20 * a + 16 * b + 15 * c + 13 * d ∨ (a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 4)) ↔
    ((4 ≤ a ∧ 4 + 1 ≤ a + b ∧ 4 + 1 + 3 ≤ a + b + c ∧ 4 + 1 + 3 + 5 ≤ a + b + c + d) ∨
    (3 ≤ a ∧ 3 + 3 ≤ a + b ∧ 3 + 3 + 3 ≤ a + b + c ∧ 3 + 3 + 3 + 4 ≤ a + b + c + d) ∨
    (2 ≤ a ∧ 2 + 5 ≤ a + b ∧ 2 + 5 + 4 ≤ a + b + c ∧ 2 + 5 + 4 + 2 ≤ a + b + c + d) ∨
    (1 ≤ a ∧ 1 + 4 ≤ a + b ∧ 1 + 4 + 4 ≤ a + b + c ∧ 1 + 4 + 4 + 5 ≤ a + b + c + d)))

theorem rowsB44_nat0 : ∀ b < 6, ∀ c < 5, ∀ d < 6, rowsB44Prop 0 b c d := by
  intro b hb c hc d hd
  unfold rowsB44Prop
  interval_cases b <;> interval_cases c <;> omega

theorem rowsB44_nat1 : ∀ b < 6, ∀ c < 5, ∀ d < 6, rowsB44Prop 1 b c d := by
  intro b hb c hc d hd
  unfold rowsB44Prop
  interval_cases b <;> interval_cases c <;> omega

theorem rowsB44_nat2 : ∀ b < 6, ∀ c < 5, ∀ d < 6, rowsB44Prop 2 b c d := by
  intro b hb c hc d hd
  unfold rowsB44Prop
  interval_cases b <;> interval_cases c <;> omega

theorem rowsB44_nat3 : ∀ b < 6, ∀ c < 5, ∀ d < 6, rowsB44Prop 3 b c d := by
  intro b hb c hc d hd
  unfold rowsB44Prop
  interval_cases b <;> interval_cases c <;> omega

theorem rowsB44_nat4 : ∀ b < 6, ∀ c < 5, ∀ d < 6, rowsB44Prop 4 b c d := by
  intro b hb c hc d hd
  unfold rowsB44Prop
  interval_cases b <;> interval_cases c <;> omega

theorem rowsB44_nat : ∀ a < 5, ∀ b < 6, ∀ c < 5, ∀ d < 6, rowsB44Prop a b c d := by
  intro a ha
  interval_cases a
  exacts [rowsB44_nat0, rowsB44_nat1, rowsB44_nat2, rowsB44_nat3, rowsB44_nat4]

theorem sliceB44_nat : ∀ a < 5, ∀ b < 6, ∀ c < 5, ∀ d < 6,
    20 * a + 16 * b + 15 * c + 13 * d = 205 →
      (a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 4) ∨ d = 5 ∨ d = 0 := by
  intro a ha b hb c hc d hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

/-- `M_{(4,4)}` lists the shift-minimal winning vectors of `gameB44`, so `r = 4`. -/
theorem gameB44_shiftMinimal :
    (∀ x, InBox nB44 x → (gameB44.W x ↔ ∃ i, Dominates x (rowsB44 i))) ∧
      (∀ i, InBox nB44 (rowsB44 i)) ∧ ∀ i j, i ≠ j → ¬ Dominates (rowsB44 i) (rowsB44 j) := by
  refine ⟨fun x hx => ?_, fun i c => ?_, fun i j hij => ?_⟩
  · have b0 : x 0 ≤ 4 := hx 0
    have b1 : x 1 ≤ 5 := hx 1
    have b2 : x 2 ≤ 4 := hx 2
    have b3 : x 3 ≤ 5 := hx 3
    rw [gameB44_W_iff, rowsB44_iff]
    exact rowsB44_nat (x 0) (by omega) (x 1) (by omega) (x 2) (by omega) (x 3) (by omega)
  · fin_cases i <;> fin_cases c <;> decide
  · rw [dominates_four]
    fin_cases i <;> fin_cases j <;> simp at hij <;> decide

theorem gameB44_W_ge (x : Fin 4 → ℕ) (_hx : InBox gameB44.n x) (h : gameB44.W x) :
    205 ≤ dot wB44 x := by
  rcases h with h | rfl
  · exact h.le
  · rw [dot_wB44]; decide

theorem gameB44_L_le (y : Fin 4 → ℕ) (_hy : InBox gameB44.n y) (h : ¬ gameB44.W y) :
    dot wB44 y ≤ 205 :=
  not_lt.1 fun h' => h (Or.inl h')

theorem gameB44_isComplete : IsComplete gameB44 := by
  refine ⟨fun c => ?_, ⟨pB44, fun c => ?_, Or.inr rfl⟩, ⟨0, fun c => Nat.zero_le _, ?_⟩, ?_⟩
  · fin_cases c <;> decide
  · fin_cases c <;> decide
  · rw [gameB44_W_iff]; decide
  · intro x y _ _ hx hxy
    exact upper_of_threshold wB44_eq_dotP (fun d => by fin_cases d <;> decide)
      (P := fun x => x = pB44) (fun x hx => by rw [hx, dot_wB44]; decide) x y hx hxy

theorem gameB44_typesDistinct : TypesDistinct gameB44 := by
  intro c c' hc
  fin_cases c <;> fin_cases c' <;> simp at hc
  · refine ⟨![1, 4, 4, 5], ![0, 5, 4, 5], fun i => ?_, fun i => ?_, ?_, ?_, rfl, rfl, ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · rw [gameB44_W_iff]; decide
    · rw [gameB44_W_iff]; decide
    · intro i h1 h2; fin_cases i <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  · refine ⟨![3, 3, 3, 4], ![3, 2, 4, 4], fun i => ?_, fun i => ?_, ?_, ?_, rfl, rfl, ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · rw [gameB44_W_iff]; decide
    · rw [gameB44_W_iff]; decide
    · intro i h1 h2; fin_cases i <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  · refine ⟨![2, 5, 4, 2], ![2, 5, 3, 3], fun i => ?_, fun i => ?_, ?_, ?_, rfl, rfl, ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> decide
    · rw [gameB44_W_iff]; decide
    · rw [gameB44_W_iff]; decide
    · intro i h1 h2; fin_cases i <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

theorem gameB44_tradeRobust : TradeRobust gameB44 4 := by
  refine tradeRobust_of_forall fun j hj ⟨xs, ys, hx, hy, hsum⟩ => ?_
  obtain ⟨hxS, hyS⟩ :=
    trade_on_slice (G := gameB44) wB44 205 gameB44_W_ge gameB44_L_le hx hy hsum
  have hX : ∀ i, xs i 3 = 4 := fun i => by
    rcases (hx i).2 with h | h
    · exact (h.ne' (hxS i)).elim
    · rw [h]; rfl
  have hY : ∀ i, 5 ∣ ys i 3 := fun i => by
    have hb := (hy i).1
    have hs := hyS i
    rw [dot_wB44] at hs
    have b0 : ys i 0 ≤ 4 := hb 0
    have b1 : ys i 1 ≤ 5 := hb 1
    have b2 : ys i 2 ≤ 4 := hb 2
    have b3 : ys i 3 ≤ 5 := hb 3
    rcases sliceB44_nat (ys i 0) (by omega) (ys i 1) (by omega) (ys i 2) (by omega) (ys i 3)
      (by omega) (by omega) with h | h | h
    · exact absurd ((gameB44_W_iff _).2 (Or.inr h)) (hy i).2
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  have e := congrFun hsum 3
  simp only [Finset.sum_apply, hX, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at e
  have hd : 5 ∣ ∑ i, ys i 3 := Finset.dvd_sum fun i _ => hY i
  omega

theorem pB44_box : InBox gameB44.n pB44 := fun c => by fin_cases c <;> decide

theorem gameB44_hasTrade : HasTrade gameB44 5 := by
  refine ⟨fun _ => pB44, vB44, fun _ => ⟨pB44_box, Or.inr rfl⟩, fun i => ⟨fun c => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases c <;> decide
  · rw [gameB44_W_iff]; fin_cases i <;> decide
  · funext c
    fin_cases c <;> simp [Finset.sum_apply, Fin.sum_univ_five, pB44, vB44]

/-- Theorem B, `(r, t) = (4, 4)`: 4-trade robust and not 5-trade robust. -/
theorem gameB44_exactGap : ExactGap gameB44 4 :=
  ⟨gameB44_isComplete, gameB44_typesDistinct, gameB44_tradeRobust,
    fun h => h 5 (by omega) le_rfl gameB44_hasTrade⟩

/-! ## Lemma 8.3: two three-type families with `r = 2` -/

theorem psum_three (x : Fin 3 → ℕ) :
    psum x 0 = x 0 ∧ psum x 1 = x 0 + x 1 ∧ psum x 2 = x 0 + x 1 + x 2 := by
  simp (config := { decide := true }) [psum, Fin.sum_univ_three]

theorem dominates_three (x y : Fin 3 → ℕ) : Dominates x y ↔
    y 0 ≤ x 0 ∧ y 0 + y 1 ≤ x 0 + x 1 ∧ y 0 + y 1 + y 2 ≤ x 0 + x 1 + x 2 := by
  obtain ⟨a0, a1, a2⟩ := psum_three x
  obtain ⟨b0, b1, b2⟩ := psum_three y
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [a0, b0] at h0
    rw [a1, b1] at h1
    rw [a2, b2] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ c
    fin_cases c
    · show psum y 0 ≤ psum x 0; rw [a0, b0]; exact h0
    · show psum y 1 ≤ psum x 1; rw [a1, b1]; exact h1
    · show psum y 2 ≤ psum x 2; rw [a2, b2]; exact h2

theorem vec3_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ i, 0 < (![a, b, c] : Fin 3 → ℕ) i := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem typesDistinct_three {G : SimpleGame 3}
    (h01 : ∃ a b c d e f : ℕ, InBox G.n ![a, b, c] ∧ InBox G.n ![d, e, f] ∧ G.W ![a, b, c] ∧
      ¬ G.W ![d, e, f] ∧ d + 1 = a ∧ e = b + 1 ∧ f = c)
    (h12 : ∃ a b c d e f : ℕ, InBox G.n ![a, b, c] ∧ InBox G.n ![d, e, f] ∧ G.W ![a, b, c] ∧
      ¬ G.W ![d, e, f] ∧ d = a ∧ e + 1 = b ∧ f = c + 1) : TypesDistinct G := by
  intro i i' hi
  fin_cases i <;> fin_cases i' <;> simp at hi
  · obtain ⟨a, b, c, d, e, f, hx, hy, hW, hL, h0, h1, h2⟩ := h01
    refine ⟨![a, b, c], ![d, e, f], hx, hy, hW, hL, h0, h1, ?_⟩
    intro j hj1 hj2
    fin_cases j
    · exact absurd rfl hj1
    · exact absurd rfl hj2
    · exact h2
  · obtain ⟨a, b, c, d, e, f, hx, hy, hW, hL, h0, h1, h2⟩ := h12
    refine ⟨![a, b, c], ![d, e, f], hx, hy, hW, hL, h1, h2, ?_⟩
    intro j hj1 hj2
    fin_cases j
    · exact h0
    · exact absurd rfl hj1
    · exact absurd rfl hj2

/-! ### First family `M₁` -/

/-- `n̄₁ = (3 + k₁ + 2l, 3 + k₂, 5 + k₃ + 2l)`. -/
def nM1 (k1 k2 k3 l : ℕ) : Fin 3 → ℕ := ![3 + k1 + 2 * l, 3 + k2, 5 + k3 + 2 * l]

/-- `M₁ = ((n₁-(l+1), n₂-1, n₃-(l+2)), (n₁-2(l+1), n₂-1, n₃))`. -/
def rowsM1 (k1 k2 k3 l : ℕ) : Fin 2 → Fin 3 → ℕ :=
  ![![3 + k1 + 2 * l - (l + 1), 3 + k2 - 1, 5 + k3 + 2 * l - (l + 2)],
    ![3 + k1 + 2 * l - 2 * (l + 1), 3 + k2 - 1, 5 + k3 + 2 * l]]

/-- The complete simple game with cardinalities `n̄₁` and shift-minimal winning vectors `M₁`. -/
def gameM1 (k1 k2 k3 l : ℕ) : SimpleGame 3 := ofRows (nM1 k1 k2 k3 l) (rowsM1 k1 k2 k3 l)

theorem gameM1_W_iff (k1 k2 k3 l : ℕ) (x : Fin 3 → ℕ) : (gameM1 k1 k2 k3 l).W x ↔
    (3 + k1 + 2 * l - (l + 1) ≤ x 0 ∧ 3 + k1 + 2 * l - (l + 1) + (3 + k2 - 1) ≤ x 0 + x 1 ∧
      3 + k1 + 2 * l - (l + 1) + (3 + k2 - 1) + (5 + k3 + 2 * l - (l + 2)) ≤
        x 0 + x 1 + x 2) ∨
    (3 + k1 + 2 * l - 2 * (l + 1) ≤ x 0 ∧
      3 + k1 + 2 * l - 2 * (l + 1) + (3 + k2 - 1) ≤ x 0 + x 1 ∧
      3 + k1 + 2 * l - 2 * (l + 1) + (3 + k2 - 1) + (5 + k3 + 2 * l) ≤ x 0 + x 1 + x 2) := by
  show (∃ i, Dominates x (rowsM1 k1 k2 k3 l i)) ↔ _
  rw [Fin.exists_fin_two, dominates_three, dominates_three]
  exact Iff.rfl

theorem gameM1_box_iff (k1 k2 k3 l : ℕ) (x : Fin 3 → ℕ) : InBox (gameM1 k1 k2 k3 l).n x ↔
    x 0 ≤ 3 + k1 + 2 * l ∧ x 1 ≤ 3 + k2 ∧ x 2 ≤ 5 + k3 + 2 * l :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ c => by fin_cases c; exacts [h0, h1, h2]⟩

theorem gameM1_W_vec (k1 k2 k3 l a b c : ℕ) : (gameM1 k1 k2 k3 l).W ![a, b, c] ↔
    (3 + k1 + 2 * l - (l + 1) ≤ a ∧ 3 + k1 + 2 * l - (l + 1) + (3 + k2 - 1) ≤ a + b ∧
      3 + k1 + 2 * l - (l + 1) + (3 + k2 - 1) + (5 + k3 + 2 * l - (l + 2)) ≤ a + b + c) ∨
    (3 + k1 + 2 * l - 2 * (l + 1) ≤ a ∧ 3 + k1 + 2 * l - 2 * (l + 1) + (3 + k2 - 1) ≤ a + b ∧
      3 + k1 + 2 * l - 2 * (l + 1) + (3 + k2 - 1) + (5 + k3 + 2 * l) ≤ a + b + c) :=
  gameM1_W_iff k1 k2 k3 l ![a, b, c]

theorem gameM1_box_vec (k1 k2 k3 l a b c : ℕ) : InBox (gameM1 k1 k2 k3 l).n ![a, b, c] ↔
    a ≤ 3 + k1 + 2 * l ∧ b ≤ 3 + k2 ∧ c ≤ 5 + k3 + 2 * l :=
  gameM1_box_iff k1 k2 k3 l ![a, b, c]

theorem gameM1_isComplete (k1 k2 k3 l : ℕ) : IsComplete (gameM1 k1 k2 k3 l) :=
  ofRows_isComplete _ _ (vec3_pos (by omega) (by omega) (by omega))
    (fun i => by
      fin_cases i
      · exact (gameM1_box_vec k1 k2 k3 l _ _ _).2 (by omega)
      · exact (gameM1_box_vec k1 k2 k3 l _ _ _).2 (by omega)) 0
    ((gameM1_box_vec k1 k2 k3 l 0 0 0).2 (by omega))
    (fun i h => absurd ((gameM1_W_vec k1 k2 k3 l 0 0 0).1 ⟨i, h⟩) (by omega))

theorem gameM1_typesDistinct (k1 k2 k3 l : ℕ) : TypesDistinct (gameM1 k1 k2 k3 l) :=
  typesDistinct_three
    ⟨2 + k1 + l, 2 + k2, 3 + k3 + l, 1 + k1 + l, 3 + k2, 3 + k3 + l,
      (gameM1_box_vec k1 k2 k3 l _ _ _).2 (by omega),
      (gameM1_box_vec k1 k2 k3 l _ _ _).2 (by omega),
      (gameM1_W_vec k1 k2 k3 l _ _ _).2 (by omega),
      fun h => absurd ((gameM1_W_vec k1 k2 k3 l _ _ _).1 h) (by omega),
      by omega, by omega, by omega⟩
    ⟨2 + k1 + l, 2 + k2, 3 + k3 + l, 2 + k1 + l, 1 + k2, 4 + k3 + l,
      (gameM1_box_vec k1 k2 k3 l _ _ _).2 (by omega),
      (gameM1_box_vec k1 k2 k3 l _ _ _).2 (by omega),
      (gameM1_W_vec k1 k2 k3 l _ _ _).2 (by omega),
      fun h => absurd ((gameM1_W_vec k1 k2 k3 l _ _ _).1 h) (by omega),
      by omega, by omega, by omega⟩

theorem gameM1_rows_incomparable (k1 k2 k3 l : ℕ) :
    ¬ Dominates (rowsM1 k1 k2 k3 l 0) (rowsM1 k1 k2 k3 l 1) ∧
      ¬ Dominates (rowsM1 k1 k2 k3 l 1) (rowsM1 k1 k2 k3 l 0) := by
  rw [dominates_three, dominates_three]
  exact ⟨fun h => by
    have := h.2.2
    change 3 + k1 + 2 * l - 2 * (l + 1) + (3 + k2 - 1) + (5 + k3 + 2 * l) ≤
      3 + k1 + 2 * l - (l + 1) + (3 + k2 - 1) + (5 + k3 + 2 * l - (l + 2)) at this
    omega, fun h => by
    have := h.1
    change 3 + k1 + 2 * l - (l + 1) ≤ 3 + k1 + 2 * l - 2 * (l + 1) at this
    omega⟩

theorem gameM1_tradeRobust (k1 k2 k3 l : ℕ) : TradeRobust (gameM1 k1 k2 k3 l) 2 := by
  rintro j hj hj2 ⟨xs, ys, hx, hy, hsum⟩
  interval_cases j
  · exact not_hasTrade_one _ ⟨xs, ys, hx, hy, hsum⟩
  · have s0 := congrFun hsum 0
    have s1 := congrFun hsum 1
    have s2 := congrFun hsum 2
    simp only [Finset.sum_apply, Fin.sum_univ_two] at s0 s1 s2
    have bx0 := (gameM1_box_iff k1 k2 k3 l _).1 (hx 0).1
    have bx1 := (gameM1_box_iff k1 k2 k3 l _).1 (hx 1).1
    have by0 := (gameM1_box_iff k1 k2 k3 l _).1 (hy 0).1
    have by1 := (gameM1_box_iff k1 k2 k3 l _).1 (hy 1).1
    have w0 := (gameM1_W_iff k1 k2 k3 l _).1 (hx 0).2
    have w1 := (gameM1_W_iff k1 k2 k3 l _).1 (hx 1).2
    have l0 := mt (gameM1_W_iff k1 k2 k3 l _).2 (hy 0).2
    have l1 := mt (gameM1_W_iff k1 k2 k3 l _).2 (hy 1).2
    omega

theorem gameM1_hasTrade (k1 k2 k3 l : ℕ) : HasTrade (gameM1 k1 k2 k3 l) 3 := by
  refine ⟨fun _ => ![3 + k1 + 2 * l - (l + 1), 3 + k2 - 1, 5 + k3 + 2 * l - (l + 2)],
    ![![k1, 3 + k2, 5 + k3 + 2 * l], ![3 + k1 + l, k2, 4 + k3 + l], ![3 + k1 + 2 * l, 3 + k2, k3]],
    fun _ => ⟨(gameM1_box_vec k1 k2 k3 l _ _ _).2 (by omega), 0, fun _ => le_rfl⟩,
    fun i => ?_, ?_⟩
  · fin_cases i
    · exact ⟨(gameM1_box_vec k1 k2 k3 l k1 (3 + k2) (5 + k3 + 2 * l)).2 (by omega),
        fun h => absurd ((gameM1_W_vec k1 k2 k3 l k1 (3 + k2) (5 + k3 + 2 * l)).1 h)
          (by omega)⟩
    · exact ⟨(gameM1_box_vec k1 k2 k3 l (3 + k1 + l) k2 (4 + k3 + l)).2 (by omega),
        fun h => absurd ((gameM1_W_vec k1 k2 k3 l (3 + k1 + l) k2 (4 + k3 + l)).1 h)
          (by omega)⟩
    · exact ⟨(gameM1_box_vec k1 k2 k3 l (3 + k1 + 2 * l) (3 + k2) k3).2 (by omega),
        fun h => absurd ((gameM1_W_vec k1 k2 k3 l (3 + k1 + 2 * l) (3 + k2) k3).1 h)
          (by omega)⟩
  · funext c
    fin_cases c <;> simp [Finset.sum_apply, Fin.sum_univ_three] <;> omega

/-- Lemma 8.3, first family: complete simple games with `t = 3` types and the two incomparable
shift-minimal winning vectors `M₁`, `2`-trade robust and not `3`-trade robust. -/
theorem lemma_8_3_first (k1 k2 k3 l : ℕ) :
    ExactGap (gameM1 k1 k2 k3 l) 2 ∧
      ¬ Dominates (rowsM1 k1 k2 k3 l 0) (rowsM1 k1 k2 k3 l 1) ∧
      ¬ Dominates (rowsM1 k1 k2 k3 l 1) (rowsM1 k1 k2 k3 l 0) :=
  ⟨⟨gameM1_isComplete k1 k2 k3 l, gameM1_typesDistinct k1 k2 k3 l,
    gameM1_tradeRobust k1 k2 k3 l, fun h => h 3 (by omega) le_rfl (gameM1_hasTrade k1 k2 k3 l)⟩,
    gameM1_rows_incomparable k1 k2 k3 l⟩

/-! ### Second family `M₂` -/

/-- `n̄₂ = (3 + k₁ + 2l, 3 + k₂, 5 + 2l)`. -/
def nM2 (k1 k2 l : ℕ) : Fin 3 → ℕ := ![3 + k1 + 2 * l, 3 + k2, 5 + 2 * l]

/-- `M₂ = ((l+1, 1, l+2), (0, 1, 2(l+2)))`. -/
def rowsM2 (l : ℕ) : Fin 2 → Fin 3 → ℕ := ![![l + 1, 1, l + 2], ![0, 1, 2 * (l + 2)]]

/-- The complete simple game with cardinalities `n̄₂` and shift-minimal winning vectors `M₂`. -/
def gameM2 (k1 k2 l : ℕ) : SimpleGame 3 := ofRows (nM2 k1 k2 l) (rowsM2 l)

theorem gameM2_W_iff (k1 k2 l : ℕ) (x : Fin 3 → ℕ) : (gameM2 k1 k2 l).W x ↔
    (l + 1 ≤ x 0 ∧ l + 1 + 1 ≤ x 0 + x 1 ∧ l + 1 + 1 + (l + 2) ≤ x 0 + x 1 + x 2) ∨
    (0 ≤ x 0 ∧ 0 + 1 ≤ x 0 + x 1 ∧ 0 + 1 + 2 * (l + 2) ≤ x 0 + x 1 + x 2) := by
  show (∃ i, Dominates x (rowsM2 l i)) ↔ _
  rw [Fin.exists_fin_two, dominates_three, dominates_three]
  exact Iff.rfl

theorem gameM2_box_iff (k1 k2 l : ℕ) (x : Fin 3 → ℕ) : InBox (gameM2 k1 k2 l).n x ↔
    x 0 ≤ 3 + k1 + 2 * l ∧ x 1 ≤ 3 + k2 ∧ x 2 ≤ 5 + 2 * l :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ c => by fin_cases c; exacts [h0, h1, h2]⟩

theorem gameM2_W_vec (k1 k2 l a b c : ℕ) : (gameM2 k1 k2 l).W ![a, b, c] ↔
    (l + 1 ≤ a ∧ l + 1 + 1 ≤ a + b ∧ l + 1 + 1 + (l + 2) ≤ a + b + c) ∨
    (0 ≤ a ∧ 0 + 1 ≤ a + b ∧ 0 + 1 + 2 * (l + 2) ≤ a + b + c) :=
  gameM2_W_iff k1 k2 l ![a, b, c]

theorem gameM2_box_vec (k1 k2 l a b c : ℕ) : InBox (gameM2 k1 k2 l).n ![a, b, c] ↔
    a ≤ 3 + k1 + 2 * l ∧ b ≤ 3 + k2 ∧ c ≤ 5 + 2 * l :=
  gameM2_box_iff k1 k2 l ![a, b, c]

theorem gameM2_isComplete (k1 k2 l : ℕ) : IsComplete (gameM2 k1 k2 l) :=
  ofRows_isComplete _ _ (vec3_pos (by omega) (by omega) (by omega))
    (fun i => by
      fin_cases i
      · exact (gameM2_box_vec k1 k2 l _ _ _).2 (by omega)
      · exact (gameM2_box_vec k1 k2 l _ _ _).2 (by omega)) 0
    ((gameM2_box_vec k1 k2 l 0 0 0).2 (by omega))
    (fun i h => absurd ((gameM2_W_vec k1 k2 l 0 0 0).1 ⟨i, h⟩) (by omega))

theorem gameM2_typesDistinct (k1 k2 l : ℕ) : TypesDistinct (gameM2 k1 k2 l) :=
  typesDistinct_three
    ⟨l + 1, 1, l + 2, l, 2, l + 2,
      (gameM2_box_vec k1 k2 l _ _ _).2 (by omega),
      (gameM2_box_vec k1 k2 l _ _ _).2 (by omega),
      (gameM2_W_vec k1 k2 l _ _ _).2 (by omega),
      fun h => absurd ((gameM2_W_vec k1 k2 l _ _ _).1 h) (by omega),
      by omega, by omega, by omega⟩
    ⟨l + 1, 1, l + 2, l + 1, 0, l + 3,
      (gameM2_box_vec k1 k2 l _ _ _).2 (by omega),
      (gameM2_box_vec k1 k2 l _ _ _).2 (by omega),
      (gameM2_W_vec k1 k2 l _ _ _).2 (by omega),
      fun h => absurd ((gameM2_W_vec k1 k2 l _ _ _).1 h) (by omega),
      by omega, by omega, by omega⟩

theorem gameM2_rows_incomparable (l : ℕ) :
    ¬ Dominates (rowsM2 l 0) (rowsM2 l 1) ∧ ¬ Dominates (rowsM2 l 1) (rowsM2 l 0) := by
  rw [dominates_three, dominates_three]
  exact ⟨fun h => by
    have := h.2.2
    change 0 + 1 + 2 * (l + 2) ≤ l + 1 + 1 + (l + 2) at this
    omega, fun h => by
    have := h.1
    change l + 1 ≤ 0 at this
    omega⟩

theorem gameM2_tradeRobust (k1 k2 l : ℕ) : TradeRobust (gameM2 k1 k2 l) 2 := by
  rintro j hj hj2 ⟨xs, ys, hx, hy, hsum⟩
  interval_cases j
  · exact not_hasTrade_one _ ⟨xs, ys, hx, hy, hsum⟩
  · have s0 := congrFun hsum 0
    have s1 := congrFun hsum 1
    have s2 := congrFun hsum 2
    simp only [Finset.sum_apply, Fin.sum_univ_two] at s0 s1 s2
    have bx0 := (gameM2_box_iff k1 k2 l _).1 (hx 0).1
    have bx1 := (gameM2_box_iff k1 k2 l _).1 (hx 1).1
    have by0 := (gameM2_box_iff k1 k2 l _).1 (hy 0).1
    have by1 := (gameM2_box_iff k1 k2 l _).1 (hy 1).1
    have w0 := (gameM2_W_iff k1 k2 l _).1 (hx 0).2
    have w1 := (gameM2_W_iff k1 k2 l _).1 (hx 1).2
    have l0 := mt (gameM2_W_iff k1 k2 l _).2 (hy 0).2
    have l1 := mt (gameM2_W_iff k1 k2 l _).2 (hy 1).2
    omega

theorem gameM2_hasTrade (k1 k2 l : ℕ) : HasTrade (gameM2 k1 k2 l) 3 := by
  refine ⟨fun _ => ![l + 1, 1, l + 2], ![![0, 0, 2 * l + 5], ![2 * l + 3, 0, 0], ![l, 3, l + 1]],
    fun _ => ⟨(gameM2_box_vec k1 k2 l _ _ _).2 (by omega), 0, fun _ => le_rfl⟩,
    fun i => ?_, ?_⟩
  · fin_cases i
    · exact ⟨(gameM2_box_vec k1 k2 l 0 0 (2 * l + 5)).2 (by omega),
        fun h => absurd ((gameM2_W_vec k1 k2 l 0 0 (2 * l + 5)).1 h) (by omega)⟩
    · exact ⟨(gameM2_box_vec k1 k2 l (2 * l + 3) 0 0).2 (by omega),
        fun h => absurd ((gameM2_W_vec k1 k2 l (2 * l + 3) 0 0).1 h) (by omega)⟩
    · exact ⟨(gameM2_box_vec k1 k2 l l 3 (l + 1)).2 (by omega),
        fun h => absurd ((gameM2_W_vec k1 k2 l l 3 (l + 1)).1 h) (by omega)⟩
  · funext c
    fin_cases c <;> simp [Finset.sum_apply, Fin.sum_univ_three] <;> omega

/-- Lemma 8.3, second family: complete simple games with `t = 3` types and the two incomparable
shift-minimal winning vectors `M₂`, `2`-trade robust and not `3`-trade robust. -/
theorem lemma_8_3_second (k1 k2 l : ℕ) :
    ExactGap (gameM2 k1 k2 l) 2 ∧ ¬ Dominates (rowsM2 l 0) (rowsM2 l 1) ∧
      ¬ Dominates (rowsM2 l 1) (rowsM2 l 0) :=
  ⟨⟨gameM2_isComplete k1 k2 l, gameM2_typesDistinct k1 k2 l, gameM2_tradeRobust k1 k2 l,
    fun h => h 3 (by omega) le_rfl (gameM2_hasTrade k1 k2 l)⟩, gameM2_rows_incomparable l⟩

/-! ## Question 8.5 -/

/-- Lifting `M₁` (`l = k₁ = k₂ = k₃ = 0`): exact gap `2` for every `t ≥ 3`. -/
theorem exactGap_two_of_three_le (t : ℕ) (ht : 3 ≤ t) : ∃ G : SimpleGame t, ExactGap G 2 :=
  exists_exactGap_of_le (by omega) ⟨gameM1 0 0 0 0, (lemma_8_3_first 0 0 0 0).1⟩ t ht

/-- Theorem A (Question 8.5 for `t ≥ 5`): for every `t ≥ 5` and `k ≥ 2` there is a complete
simple game with exactly `t` distinct types that is `k`-trade robust and not `(k+1)`-trade robust;
such a game is not weighted. -/
theorem question_8_5_answer (t k : ℕ) (ht : 5 ≤ t) (hk : 2 ≤ k) :
    ∃ G : SimpleGame t, ExactGap G k ∧ ¬ IsWeighted G := by
  have h : ∃ G : SimpleGame t, ExactGap G k := by
    rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
    · exact exactGap_two_of_three_le t (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact exists_exactGap_of_le (by omega) ⟨gameA m, gameA_exactGap m (by omega)⟩ t ht
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG, not_weighted_of_exactGap hG⟩

/-- Lifting `gameB34` and `gameB44`: exact gaps `3` and `4` for every `t ≥ 4`. -/
theorem exactGap_three_four_of_four_le (t : ℕ) (ht : 4 ≤ t) :
    (∃ G : SimpleGame t, ExactGap G 3) ∧ ∃ G : SimpleGame t, ExactGap G 4 :=
  ⟨exists_exactGap_of_le (by omega) ⟨gameB34, gameB34_exactGap⟩ t ht,
    exists_exactGap_of_le (by omega) ⟨gameB44, gameB44_exactGap⟩ t ht⟩

end FreixasKurzTradeRobustness
