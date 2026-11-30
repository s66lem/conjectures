import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Atanassov's three cyclic inequalities (NNTDM 31 (2025), pp. 639–645) -/

namespace AtanassovCyclicInequality

open Finset
open scoped BigOperators
noncomputable section

def cyclicNext {n : ℕ} [NeZero n] (i : Fin n) : Fin n := i + 1

def cyclicProd {n : ℕ} (a : Fin n → ℝ) : ℝ := ∏ i, a i

def cyclicSum {n : ℕ} [NeZero n] (a : Fin n → ℝ) : ℝ :=
  ∑ i, 1 / (a i * (1 + a (cyclicNext i)))

private lemma sum_next {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∑ i, f (cyclicNext i) = ∑ i, f i :=
  Fintype.sum_equiv (finRotate n) _ _ fun i => by simp [cyclicNext]

theorem case1_ge_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha : ∀ i, 1 ≤ a i) : (1 + cyclicProd a) * cyclicSum a ≥ n := by
  let d (i : Fin n) := a i * (1 + a (cyclicNext i))
  have apos (i : Fin n) : 0 < a i := lt_of_lt_of_le zero_lt_one (ha i)
  have dp (i : Fin n) : 0 < d i := mul_pos (apos i) (by linarith [apos (cyclicNext i)])
  have step (i : Fin n) :
      a i * a (cyclicNext i) + a (cyclicNext (cyclicNext i)) ≤ 1 + cyclicProd a := by
    let j := cyclicNext i
    let k := cyclicNext j
    have h1 : (1 : Fin n) ≠ 0 := by
      intro h
      have he := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at he
    have h2 : (1 : Fin n) + 1 ≠ 0 := by
      intro h
      have he := congrArg Fin.val h
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : 2 < n)] at he
    have hij : i ≠ j := fun h => h1 (add_left_cancel (show i + 1 = i + 0 by simpa [j, cyclicNext] using h.symm))
    have hjk : j ≠ k := fun h => h1 (add_left_cancel (show j + 1 = j + 0 by simpa [k, cyclicNext] using h.symm))
    have hik : i ≠ k := fun h => h2 (add_left_cancel (show i + (1 + 1) = i + 0 by
      simpa [k, j, cyclicNext, add_assoc] using h.symm))
    have hp := prod_le_prod_of_subset_of_one_le (f := a) (subset_univ ({i,j,k} : Finset _))
      (fun t _ => (apos t).le) (fun t _ _ => ha t)
    simp [hij, hjk, hik] at hp
    change a i * a j + a k ≤ 1 + cyclicProd a
    unfold cyclicProd
    have hab := one_le_mul_of_one_le_of_one_le (ha i) (ha j)
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (ha k))]
  have hs := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_add_distrib, sum_next (fun i => a (cyclicNext i)), sum_next a] at hs
  have hd : ∑ i, d i ≤ n * (1 + cyclicProd a) := by
    simpa [d, mul_add, sum_add_distrib, add_comm, nsmul_eq_mul] using hs
  have hD := sum_pos (fun i _ => dp i) univ_nonempty
  have hc := sq_sum_div_le_sum_sq_div univ (fun _ : Fin n => (1 : ℝ)) (g := d) (fun i _ => dp i)
  have hc' : (n : ℝ)^2 ≤ cyclicSum a * ∑ i, d i := by
    apply (div_le_iff₀ hD).mp
    simpa [cyclicSum, d] using hc
  have hS : 0 ≤ cyclicSum a := sum_nonneg fun i _ => (one_div_pos.mpr (dp i)).le
  have H := hc'.trans (mul_le_mul_of_nonneg_left hd hS)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_right (a := (n : ℝ)) <;> first | exact hn' | nlinarith only [H]

private lemma sum_suffices {n : ℕ} [NeZero n] (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : (n : ℝ) ≤ cyclicSum a) : (n : ℝ) ≤ (1 + cyclicProd a) * cyclicSum a := by
  have hp : 0 < cyclicProd a := prod_pos fun i _ => ha i
  have hs : 0 ≤ cyclicSum a := le_trans (Nat.cast_nonneg n) h
  nlinarith [mul_nonneg hp.le hs]

theorem case2_small_ge_three {n : ℕ} [NeZero n] (_hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (h : 2 * (n : ℝ) ≤ ∑ i, 1 / a i) :
    (1 + cyclicProd a) * cyclicSum a ≥ n := by
  apply sum_suffices a (fun i => (ha i).1)
  have step (i : Fin n) : (1 / a i) / 2 ≤ 1 / (a i * (1 + a (cyclicNext i))) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (mul_pos (ha i).1 (by linarith [(ha (cyclicNext i)).1]))
    exact mul_le_mul_of_nonneg_left (by linarith [(ha (cyclicNext i)).2]) (ha i).1.le
  have hs := sum_le_sum (s := univ) fun i _ => step i
  simp_rw [div_eq_mul_inv _ (2 : ℝ), ← sum_mul] at hs
  unfold cyclicSum
  linarith

theorem case2_dim_two_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (1 + a*b) * (1/(a*(1+b)) + 1/(b*(1+a))) ≥ 2 ↔ a*b ≤ 1 := by
  have factor : (1 + a*b) * (1/(a*(1+b)) + 1/(b*(1+a))) - 2 =
      (1-a*b) * (a+b) / (a*b*(1+a)*(1+b)) := by
    field_simp
    ring
  change 2 ≤ _ ↔ _
  rw [← sub_nonneg (b := 2), factor, le_div_iff₀ (by positivity), zero_mul,
    mul_nonneg_iff_of_pos_right (add_pos ha hb), sub_nonneg]

private lemma index_sum (n : ℕ) :
    2 * (∑ i : Fin n, ((i.val : ℝ) + 1)) = n * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    linarith

theorem case2_reciprocal_of_caps {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (cap : ∀ i : Fin n, a i ≤ 1 / ((i.val : ℝ) + 1)) :
    2 * (n : ℝ) ≤ ∑ i, 1 / a i := by
  have step (i : Fin n) : (i.val : ℝ) + 1 ≤ 1 / a i := by
    apply (le_div_iff₀ (ha i)).mpr
    simpa [mul_comm] using (le_div_iff₀ (by positivity)).mp (cap i)
  have H := sum_le_sum (s := univ) fun i _ => step i
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [index_sum n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn')]

private def term (x : ℕ → ℝ) (i : ℕ) := 1 / (x i * (1 + x (i+1)))

private def bound (i : ℕ) : ℝ := ((i : ℝ)+1) * (i+2) / (i+3)

private lemma prefix_term {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) {k : ℕ}
    (hc : ∀ i < k, x i ≤ 1 / ((i : ℝ)+1)) {i : ℕ} (hi : i+1 < k) :
    bound i ≤ term x i := by
  have hnext := hc (i+1) hi
  push_cast at hnext
  have hd := mul_le_mul (hc i (by omega)) (add_le_add_right hnext 1)
    (by linarith [hx (i+1)]) (by positivity)
  unfold term bound
  calc
    _ = 1 / ((1 / ((i : ℝ)+1)) * (1 + 1 / ((i : ℝ)+1+1))) := by
      field_simp
      ring
    _ ≤ _ := one_div_le_one_div_of_le (mul_pos (hx i) (by linarith [hx (i+1)])) (by
      simpa [add_comm] using hd)

private lemma long_prefix (m : ℕ) (hm : 5 ≤ m) :
    2 * (m : ℝ) ≤ ∑ i ∈ range m, bound i := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [sum_range_succ, bound]
  | succ m hm ih =>
    have hm' : 5 ≤ (m : ℝ) := by exact_mod_cast hm
    have hb : 2 ≤ bound m := by
      unfold bound
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
    rw [sum_range_succ, Nat.cast_succ]
    linarith

private lemma short_prefix {n : ℕ} (hn : 6 ≤ n) {x : ℕ → ℝ} (hx : ∀ i, 0 < x i)
    (hc : ∀ i < 5, x i ≤ 1 / ((i : ℝ)+1)) (ht : ∀ i < n, 5 ≤ i → 1 ≤ x i)
    (S P : ℝ) (hs : S = ∑ i ∈ range n, term x i) (hp : P = ∏ i ∈ range n, x i)
    (hsmall : S < 8) : 8 ≤ (1+P)*S := by
  have H := fun (i : ℕ) (hi : i < 4) => prefix_term hx hc (show i+1 < 5 by omega)
  have h0 := H 0 (by decide)
  have h1 := H 1 (by decide)
  have h2 := H 2 (by decide)
  have h3 := H 3 (by decide)
  norm_num [bound] at h0 h1 h2 h3
  have st (i : ℕ) : 0 < term x i := one_div_pos.mpr (mul_pos (hx i) (by linarith [hx (i+1)]))
  have h5 : ∑ i ∈ range 5, term x i ≤ S := by
    rw [hs]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => (st i).le)
  norm_num [sum_range_succ] at h5
  have fifth : term x 4 < 1/10 := by linarith
  have hp45 : 9 ≤ x 4 * x 5 := by
    have hd := (div_lt_iff₀ (mul_pos (hx 4) (by linarith [hx 5] : 0 < 1 + x 5))).mp fifth
    have h4 := hc 4 (by decide)
    norm_num at h4
    linarith
  have lower (i : ℕ) (hi : i < 4) (hi' : term x i ≤ (i : ℝ)+1) :
      1 / (2*((i : ℝ)+1)) ≤ x i := by
    have cap := hc (i+1) (by omega)
    have cap' : x (i+1) ≤ 1 :=
      cap.trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (i+1)]))
    have hd := (div_le_iff₀ (mul_pos (hx i) (by linarith [hx (i+1)]))).mp hi'
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      1 ≤ ((i : ℝ)+1) * (x i * (1 + x (i+1))) := hd
      _ ≤ ((i : ℝ)+1) * (x i * 2) := by gcongr <;> linarith [hx i]
      _ = _ := by ring
  have a0 := lower 0 (by decide) (by norm_num; linarith [st 4])
  have a1 := lower 1 (by decide) (by norm_num; linarith [st 4])
  have a2 := lower 2 (by decide) (by norm_num; linarith [st 4])
  have a3 := lower 3 (by decide) (by norm_num; linarith [st 4])
  norm_num at a0 a1 a2 a3
  have h6 : ∏ i ∈ range 6, x i ≤ P := by
    rw [hp]
    apply prod_le_prod_of_subset_of_one_le (range_mono hn) (fun i _ => (hx i).le)
    intro i hi hj
    exact ht i (mem_range.mp hi) (by simp only [mem_range] at hj; omega)
  have hprod : (1/2:ℝ)*(1/4)*(1/6)*(1/8)*9 ≤ x 0*x 1*x 2*x 3*(x 4*x 5) := by
    gcongr
  simp only [prod_range_succ, prod_range_zero, one_mul] at h6
  have hP : 9/384 ≤ P := by linarith
  have hS : 79/10 ≤ S := by linarith [st 4]
  have hm := mul_le_mul (add_le_add_left hP 1) hS (by norm_num) (by linarith)
  linarith

open Fin.NatCast in
theorem case3_mixed {n k : ℕ} [NeZero n] (hk : 5 ≤ k) (hkn : k < n) (hn : n ≤ 2*k-2)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (cap : ∀ i : Fin n, i.val < k → a i ≤ 1 / ((i.val : ℝ)+1))
    (tail : ∀ i : Fin n, k ≤ i.val → 1 ≤ a i) :
    (1 + cyclicProd a) * cyclicSum a ≥ n := by
  let x (i : ℕ) := a (i : Fin n)
  have hx (i : ℕ) : 0 < x i := ha _
  have hc (i : ℕ) (hi : i < k) : x i ≤ 1 / ((i : ℝ)+1) := by
    have hv : (i : Fin n).val = i := Nat.mod_eq_of_lt (by omega)
    simpa [x, hv] using cap (i : Fin n) (by rwa [hv])
  have ht (i : ℕ) (hi : i < n) (hk' : k ≤ i) : 1 ≤ x i :=
    tail _ (by simpa [Fin.val_natCast, Nat.mod_eq_of_lt hi] using hk')
  have hs : cyclicSum a = ∑ i ∈ range n, term x i := by
    rw [Finset.sum_range]
    apply sum_congr rfl
    intro i _
    simp [term, x, cyclicNext, Nat.cast_add, Nat.cast_one]
  have hp : cyclicProd a = ∏ i ∈ range n, x i := by
    rw [Finset.prod_range]
    simp [cyclicProd, x]
  by_cases hk5 : k = 5
  · subst k
    have hn8 : (n : ℝ) ≤ 8 := by exact_mod_cast (show n ≤ 8 by omega)
    by_cases hS : 8 ≤ cyclicSum a
    · exact sum_suffices a ha (hn8.trans hS)
    exact hn8.trans (short_prefix (by omega) hx hc ht _ _ hs hp (lt_of_not_ge hS))
  · apply sum_suffices a ha
    let m := k-1
    have hm : 5 ≤ m := by dsimp [m]; omega
    have hnm : n ≤ 2*m := by dsimp [m]; omega
    calc
      (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hnm
      _ ≤ _ := long_prefix m hm
      _ ≤ ∑ i ∈ range m, term x i := sum_le_sum fun i hi =>
        prefix_term hx hc (by have := mem_range.mp hi; dsimp [m] at this; omega)
      _ ≤ cyclicSum a := by
        rw [hs]
        apply sum_le_sum_of_subset_of_nonneg (range_mono (by dsimp [m]; omega))
        intro i _ _
        exact (one_div_pos.mpr (mul_pos (hx i) (by linarith [hx (i+1)]))).le

/-- The two factors omitted by Atanassov have one-based indices k and n. -/
def excludedProd {n : ℕ} (k : ℕ) (a : Fin n → ℝ) : ℝ :=
  ∏ i ∈ univ.filter (fun i : Fin n => i.val + 1 ≠ k ∧ i.val + 1 ≠ n), a i

theorem case3_original_implies {n k : ℕ} (hn : 8 ≤ n) (hlo : n+2 ≤ 2*k)
    (hhi : k ≤ n-3) (a : Fin n → ℝ)
    (first : 0 < a ⟨k-1, by omega⟩) (last : 1 ≤ a ⟨n-1, by omega⟩)
    (_top : a ⟨0, by omega⟩ ≤ 1)
    (leftOrder : ∀ i j : Fin n, i ≤ j → j.val < k → a j ≤ a i)
    (rightOrder : ∀ i j : Fin n, i ≤ j → k ≤ i.val → a j ≤ a i)
    (caps : ∀ i : Fin n, i.val < k → a i ≤ 1 / ((i.val : ℝ)+1))
    (_prod : 1 ≤ excludedProd k a) :
    5 ≤ k ∧ k < n ∧ n ≤ 2*k-2 ∧ (∀ i, 0 < a i) ∧
    (∀ i : Fin n, i.val < k → a i ≤ 1 / ((i.val : ℝ)+1)) ∧
    (∀ i : Fin n, k ≤ i.val → 1 ≤ a i) := by
  have tail (i : Fin n) (hi : k ≤ i.val) : 1 ≤ a i :=
    last.trans (rightOrder i _ (by change i.val ≤ n-1; omega) hi)
  refine ⟨by omega, by omega, by omega, ?_, caps, tail⟩
  intro i
  by_cases h : i.val < k
  · exact first.trans_le (leftOrder i _ (by change i.val ≤ k-1; omega) (by change k-1 < k; omega))
  · exact zero_lt_one.trans_le (tail i (by omega))

theorem case1_witness :
    let a : Fin 4 → ℝ := ![1,3,2,4]
    (∀ i, 1 ≤ a i) ∧ ¬ Antitone a ∧ (1+cyclicProd a)*cyclicSum a ≥ 4 := by
  dsimp only
  have h (i : Fin 4) : (1 : ℝ) ≤ ![1,3,2,4] i := by fin_cases i <;> norm_num
  refine ⟨h, ?_, case1_ge_one (by decide) _ h⟩
  intro order
  have := order (show (0 : Fin 4) ≤ 1 by decide)
  norm_num at this

theorem case2_witness :
    let a : Fin 4 → ℝ := fun _ => 1/2
    (∀ i, 0 < a i ∧ a i ≤ 1) ∧ 2*(4:ℝ) ≤ ∑ i, 1 / a i ∧
    (¬ ∀ i : Fin 4, a i ≤ 1 / ((i.val : ℝ)+1)) ∧ (1+cyclicProd a)*cyclicSum a ≥ 4 := by
  dsimp only
  have h (i : Fin 4) : 0 < (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1 := by norm_num
  have s : 2*(4:ℝ) ≤ ∑ _ : Fin 4, 1 / (1/2:ℝ) := by norm_num
  refine ⟨h, s, ?_, case2_small_ge_three (by decide) _ h s⟩
  intro caps
  have := caps (2 : Fin 4)
  norm_num at this

theorem case3_witness :
    let a : Fin 8 → ℝ := ![1,1/2,1/3,1/4,1/5,1,1,1]
    (∀ i, 0 < a i) ∧ (∀ i : Fin 8, i.val < 5 → a i ≤ 1 / ((i.val : ℝ)+1)) ∧
    (∀ i : Fin 8, 5 ≤ i.val → 1 ≤ a i) ∧ excludedProd 5 a = 1/24 ∧
    excludedProd 5 a < 1 ∧ (1+cyclicProd a)*cyclicSum a ≥ 8 := by
  let a : Fin 8 → ℝ := ![1,1/2,1/3,1/4,1/5,1,1,1]
  have h (i : Fin 8) : 0 < a i := by fin_cases i <;> norm_num [a]
  have c (i : Fin 8) : i.val < 5 → a i ≤ 1 / ((i.val : ℝ)+1) := by fin_cases i <;> norm_num [a]
  have t (i : Fin 8) : 5 ≤ i.val → 1 ≤ a i := by fin_cases i <;> norm_num [a]
  have e : excludedProd 5 a = 1/24 := by
    norm_num [excludedProd, prod_filter, Fin.prod_univ_succ, a]
  exact ⟨h, c, t, e, by rw [e]; norm_num, case3_mixed (by decide) (by decide) (by decide) a h c t⟩

end
end AtanassovCyclicInequality
