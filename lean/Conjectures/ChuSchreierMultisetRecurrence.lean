import Mathlib

/-!
# A linear recurrence for Schreier-type multisets

H. V. Chu, Y. Geng, J. King, S. J. Miller, G. Tresch, Z. L. Vasseur,
*Linear recurrences from counting Schreier-type multisets*, INTEGERS 26 (2026), #A53, Section 5:

  `A^{(s)}_{p,q,n} = {F ⊂ {1^s, 2^s, …, (n-1)^s, n} : n ∈ F, q · min F ≥ p · |F|}`

(sub-multisets, each `i < n` available `s` times and `n` once).
**Problem 2** asks for the recurrence of `|A^{(s)}_{p,q,n}|` for all `(s, p, q)`.

Let `C` be the `q × q` companion matrix of `x^q - y^p` over `ℤ[y]` and
`D(y) = det (I - y (I + C + ⋯ + C^s))`. We prove, for all `s, p, q ≥ 1`:

* `D` has degree `q + p s`, constant coefficient `1` and leading coefficient `±1`;
* `∑_{k=0}^{q+ps} [y^k] D · a(n-k) = 0` for every `n ≥ q + p s` (with `a 0 = 0`),
  in particular for every `n ≥ q + p s + ⌈p/q⌉`.

Proof outline. `G n j` counts the sub-multisets with `n ∈ F` and `q · x ≥ p (|F| + j)` for all
`x ∈ F`, so `a n = G n 0`. Removing the copies of `n - 1` gives
`G (n+1) j = ∑_{i ≤ s} G n (j+i) + [n + 1 = ⌈p(1+j)/q⌉]`, and shifting every element down by `p`
gives `G n (j + q) = G (n - p) j`. Hence the power series `g_j = ∑ G n j yⁿ`, `j < q`, satisfy
`(I - y S(C))ᵀ g = (y^{⌈p(1+j)/q⌉})_j`, and Cramer's rule gives `D · ∑ aₙ yⁿ = Q` for a
polynomial `Q`. Substituting `y = t^q` and conjugating by `diag(t^{p r})` turns `C` into
`t^p` times a cyclic permutation matrix; weighted degree bounds then give `deg Q < q + p s`
and the degree and leading coefficient of `D`.
-/

open Polynomial Finset

namespace ChuSchreierMultiset

/-! ## Definitions -/

/-- The ground multiset `{1^s, 2^s, …, (n-1)^s, n}`. -/
def ground (s n : ℕ) : Multiset ℕ := s • (Finset.Ico 1 n).val + {n}

/-- The minimum of a multiset of naturals (`0` for the empty multiset). -/
noncomputable def minF (F : Multiset ℕ) : ℕ := sInf {x | x ∈ F}

/-- `A^{(s)}_{p,q,n}`: sub-multisets `F` of `{1^s, …, (n-1)^s, n}` with `n ∈ F` and
`q · min F ≥ p · |F|`. -/
noncomputable def A (s p q n : ℕ) : Finset (Multiset ℕ) :=
  (ground s n).powerset.toFinset.filter fun F => n ∈ F ∧ p * Multiset.card F ≤ q * minF F

/-- `a n = |A^{(s)}_{p,q,n}|`. -/
noncomputable def a (s p q n : ℕ) : ℕ := (A s p q n).card

/-- Cyclic matrix: `M e_j = z^{⌊(j+1)/q⌋} e_{(j+1) mod q}`. -/
def cyc {R : Type*} [CommRing R] (q : ℕ) (z : R) : Matrix (Fin q) (Fin q) R :=
  Matrix.of fun i j => if (i : ℕ) = ((j : ℕ) + 1) % q then z ^ (((j : ℕ) + 1) / q) else 0

/-- The companion matrix of `x^q - y^p` over `ℤ[y]`: `C e_j = e_{j+1}` for `j + 1 < q` and
`C e_{q-1} = y^p e_0`. -/
noncomputable def compC (p q : ℕ) : Matrix (Fin q) (Fin q) ℤ[X] :=
  Matrix.of fun i j =>
    if (i : ℕ) = (j : ℕ) + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q then X ^ p else 0

/-- `I - y S(C)` with `S(C) = I + C + ⋯ + C^s`. -/
noncomputable def Kmat (s p q : ℕ) : Matrix (Fin q) (Fin q) ℤ[X] :=
  1 - (X : ℤ[X]) • ∑ i ∈ range (s + 1), compC p q ^ i

/-- `D(y) = det (I - y S(C))`. -/
noncomputable def D (s p q : ℕ) : ℤ[X] := (Kmat s p q).det

/-! ## Basic matrix facts -/

section Matrices

variable {p q s : ℕ}

theorem compC_eq_cyc (hq : 0 < q) : compC p q = cyc q (X ^ p) := by
  ext i j
  simp only [compC, cyc, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) q with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, pow_zero]
    split_ifs <;> first | rfl | omega
  · have hjq : (j : ℕ) + 1 = q := by omega
    rw [hjq, Nat.mod_self, Nat.div_self hq, pow_one]
    split_ifs <;> first | rfl | omega

theorem cyc_pow_apply {R : Type*} [CommRing R] (hq : 0 < q) (z : R) (k : ℕ) (i j : Fin q) :
    (cyc q z ^ k) i j = if (i : ℕ) = ((j : ℕ) + k) % q then z ^ (((j : ℕ) + k) / q) else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt j.isLt,
      Nat.div_eq_of_lt j.isLt, Fin.val_inj]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply,
      Finset.sum_eq_single (⟨((j : ℕ) + 1) % q, Nat.mod_lt _ hq⟩ : Fin q)]
    · rw [ih]
      simp only [cyc, Matrix.of_apply]
      have hd := Nat.mod_add_div ((j : ℕ) + 1) q
      have e : (j : ℕ) + (k + 1) = (((j : ℕ) + 1) % q + k) + q * (((j : ℕ) + 1) / q) := by
        omega
      rw [e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hq]
      split_ifs <;> simp [pow_add]
    · intro l _ hl
      simp only [cyc, Matrix.of_apply]
      rw [if_neg, mul_zero]
      intro h
      exact hl (Fin.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- `C` is a root of `x^q - y^p`. -/
theorem compC_pow_self (hq : 0 < q) : compC p q ^ q = (X ^ p : ℤ[X]) • (1 : Matrix _ _ _) := by
  refine Matrix.ext fun i j => ?_
  rw [compC_eq_cyc hq, cyc_pow_apply hq, Matrix.smul_apply, Matrix.one_apply,
    Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt, Nat.add_div_right _ hq, Nat.div_eq_of_lt j.isLt]
  simp only [Fin.val_inj]
  split_ifs <;> simp

theorem Kmat_apply (hq : 0 < q) (r c : Fin q) :
    Kmat s p q r c = (if r = c then 1 else 0) -
      ∑ k ∈ range (s + 1),
        if (r : ℕ) = ((c : ℕ) + k) % q then X ^ (1 + p * (((c : ℕ) + k) / q)) else 0 := by
  simp only [Kmat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [compC_eq_cyc hq, cyc_pow_apply hq]
  split_ifs
  · ring
  · simp

end Matrices

/-! ## Combinatorics: the slack family `G` -/

section Combinatorics

variable {s p q : ℕ}

/-- Sub-multisets `F` of `{1^s, …, (n-1)^s, n}` with `n ∈ F` and `p (|F| + j) ≤ q x` for
every `x ∈ F`. -/
noncomputable def Aj (s p q n j : ℕ) : Finset (Multiset ℕ) :=
  (ground s n).powerset.toFinset.filter fun F =>
    n ∈ F ∧ ∀ x ∈ F, p * (Multiset.card F + j) ≤ q * x

/-- `G n j = |Aj n j|`. -/
noncomputable def G (s p q n j : ℕ) : ℕ := (Aj s p q n j).card

theorem mem_Aj {n j : ℕ} {F : Multiset ℕ} :
    F ∈ Aj s p q n j ↔ F ≤ ground s n ∧ n ∈ F ∧ ∀ x ∈ F, p * (Multiset.card F + j) ≤ q * x := by
  simp [Aj, Multiset.mem_powerset, Multiset.mem_toFinset]

theorem minF_mem {F : Multiset ℕ} {x : ℕ} (hx : x ∈ F) : minF F ∈ F := by
  unfold minF
  exact Nat.sInf_mem (s := {x | x ∈ F}) ⟨x, hx⟩

theorem minF_le {F : Multiset ℕ} {x : ℕ} (hx : x ∈ F) : minF F ≤ x := Nat.sInf_le hx

theorem a_eq_G (n : ℕ) : a s p q n = G s p q n 0 := by
  unfold a G A Aj
  congr 1
  refine Finset.filter_congr fun F _ => ⟨fun ⟨hn, h⟩ => ⟨hn, fun x hx => ?_⟩, fun ⟨hn, h⟩ => ⟨hn, ?_⟩⟩
  · rw [add_zero]
    exact h.trans (Nat.mul_le_mul_left q (minF_le hx))
  · simpa using h _ (minF_mem hn)

theorem count_ground (s n x : ℕ) :
    (ground s n).count x = (if 1 ≤ x ∧ x < n then s else 0) + (if x = n then 1 else 0) := by
  unfold ground
  rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton,
    Multiset.count_eq_of_nodup (Finset.nodup _)]
  by_cases h : 1 ≤ x ∧ x < n
  · rw [if_pos (Finset.mem_val.mpr (Finset.mem_Ico.mpr h)), if_pos h, mul_one]
  · rw [if_neg (fun h' => h (Finset.mem_Ico.mp (Finset.mem_val.mp h'))), if_neg h, mul_zero]

theorem le_ground_iff {s n : ℕ} {F : Multiset ℕ} :
    F ≤ ground s n ↔
      ∀ x, F.count x ≤ (if 1 ≤ x ∧ x < n then s else 0) + (if x = n then 1 else 0) := by
  rw [Multiset.le_iff_count]
  simp only [count_ground]

theorem decomp_succ {n : ℕ} {F : Multiset ℕ} (hF : F ≤ ground s (n + 1)) (hn : n + 1 ∈ F) :
    F = F.filter (· < n) + Multiset.replicate (F.count n) n + {n + 1} := by
  rw [le_ground_iff] at hF
  have h1 : 0 < F.count (n + 1) := Multiset.count_pos.mpr hn
  ext x
  have hx := hF x
  simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate,
    Multiset.count_singleton]
  split_ifs at hx ⊢ <;> subst_vars <;> omega

theorem decomp_self {n : ℕ} {F : Multiset ℕ} (hF : F ≤ ground s n) (hn : n ∈ F) :
    F = F.filter (· < n) + {n} := by
  rw [le_ground_iff] at hF
  have h1 : 0 < F.count n := Multiset.count_pos.mpr hn
  ext x
  have hx := hF x
  simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_singleton]
  split_ifs at hx ⊢ <;> subst_vars <;> omega

theorem G_zero (hp : 0 < p) (j : ℕ) : G s p q 0 j = 0 := by
  unfold G Aj
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro F - ⟨h0, hc⟩
  have h := hc 0 h0
  have hpos : 0 < Multiset.card F := Multiset.card_pos_iff_exists_mem.mpr ⟨0, h0⟩
  rw [mul_zero] at h
  have := Nat.mul_pos hp (show 0 < Multiset.card F + j by omega)
  omega

/-- Removing the copies of `n` from a multiset with maximum `n + 1`. -/
theorem G_succ (hp : 0 < p) (n j : ℕ) :
    G s p q (n + 1) j + (if p * (1 + j) ≤ q * n then 1 else 0) =
      ∑ i ∈ range (s + 1), G s p q n (j + i) + (if p * (1 + j) ≤ q * (n + 1) then 1 else 0) := by
  have hT : ((Aj s p q (n + 1) j).erase {n + 1}).card +
      (if p * (1 + j) ≤ q * (n + 1) then 1 else 0) = G s p q (n + 1) j := by
    have hmem : ({n + 1} : Multiset ℕ) ∈ Aj s p q (n + 1) j ↔ p * (1 + j) ≤ q * (n + 1) := by
      simp [mem_Aj, ground]
    unfold G
    split_ifs with h
    · exact Finset.card_erase_add_one (hmem.mpr h)
    · rw [Finset.erase_eq_self.mpr (fun h' => h (hmem.mp h')), add_zero]
  have hU : (((range (s + 1)).sigma fun i => Aj s p q n (j + i)).erase ⟨0, {n}⟩).card +
      (if p * (1 + j) ≤ q * n then 1 else 0) = ∑ i ∈ range (s + 1), G s p q n (j + i) := by
    have hmem : (⟨0, {n}⟩ : Σ _ : ℕ, Multiset ℕ) ∈
        (range (s + 1)).sigma (fun i => Aj s p q n (j + i)) ↔ p * (1 + j) ≤ q * n := by
      simp [Finset.mem_sigma, mem_Aj, ground]
    unfold G
    rw [← Finset.card_sigma]
    split_ifs with h
    · exact Finset.card_erase_add_one (hmem.mpr h)
    · rw [Finset.erase_eq_self.mpr (fun h' => h (hmem.mp h')), add_zero]
  have hTU : ((Aj s p q (n + 1) j).erase {n + 1}).card =
      (((range (s + 1)).sigma fun i => Aj s p q n (j + i)).erase ⟨0, {n}⟩).card := by
    refine Finset.card_bij'
      (fun F _ => (⟨F.count n, F.filter (· < n) + {n}⟩ : Σ _ : ℕ, Multiset ℕ))
      (fun x _ => x.2.filter (· < n) + Multiset.replicate x.1 n + {n + 1}) ?_ ?_ ?_ ?_
    · intro F hF
      rw [Finset.mem_erase, mem_Aj] at hF
      obtain ⟨hne, hle, hn1, hcond⟩ := hF
      have hdec := decomp_succ hle hn1
      have hcard : Multiset.card F =
          Multiset.card (F.filter (· < n)) + F.count n + 1 := by
        have := congrArg Multiset.card hdec
        simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton] at this
        exact this
      rw [Finset.mem_erase, Finset.mem_sigma, Finset.mem_range, mem_Aj]
      dsimp only
      refine ⟨?_, ?_, ?_, by simp, ?_⟩
      · intro h
        rw [Sigma.mk.inj_iff, heq_iff_eq] at h
        obtain ⟨h1, h2⟩ := h
        have hL : F.filter (· < n) = 0 := by
          have := congrArg Multiset.card h2
          simp only [Multiset.card_add, Multiset.card_singleton] at this
          exact Multiset.card_eq_zero.mp (by omega)
        apply hne
        rw [hdec, hL, h1]
        simp
      · have hx := (le_ground_iff.mp hle) n
        split_ifs at hx <;> omega
      · rw [le_ground_iff]
        intro x
        have hx := (le_ground_iff.mp hle) x
        simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_singleton]
        split_ifs at hx ⊢ <;> subst_vars <;> omega
      · intro x hx
        have hc : Multiset.card (F.filter (· < n) + {n}) + (j + F.count n) =
            Multiset.card F + j := by
          rw [hcard, Multiset.card_add, Multiset.card_singleton]
          omega
        rw [hc]
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact hcond x (Multiset.mem_of_mem_filter hx)
        · rw [Multiset.mem_singleton.mp hx]
          by_cases hc0 : F.count n = 0
          · have hL : F.filter (· < n) ≠ 0 := by
              intro hL
              apply hne
              rw [hdec, hL, hc0]
              simp
            obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hL
            have hy' := Multiset.mem_filter.mp hy
            exact (hcond y hy'.1).trans (Nat.mul_le_mul_left q hy'.2.le)
          · exact hcond n (Multiset.count_pos.mp (Nat.pos_of_ne_zero hc0))
    · rintro ⟨i, F'⟩ hx
      rw [Finset.mem_erase, Finset.mem_sigma, Finset.mem_range, mem_Aj] at hx
      dsimp only at hx ⊢
      obtain ⟨hne, hi, hle, hn, hcond⟩ := hx
      have hdec := decomp_self hle hn
      have hcard : Multiset.card F' = Multiset.card (F'.filter (· < n)) + 1 := by
        have := congrArg Multiset.card hdec
        simp only [Multiset.card_add, Multiset.card_singleton] at this
        exact this
      have hn1 : 1 ≤ n := by
        have h := hcond n hn
        have hpos : 0 < p * (Multiset.card F' + (j + i)) := Nat.mul_pos hp (by omega)
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · rw [h0, mul_zero] at h
          omega
        · exact h0
      rw [Finset.mem_erase, mem_Aj]
      refine ⟨?_, ?_, by simp, ?_⟩
      · intro h
        apply hne
        have h1 := congrArg Multiset.card h
        simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton] at h1
        have hL : F'.filter (· < n) = 0 := Multiset.card_eq_zero.mp (by omega)
        have hi0 : i = 0 := by omega
        subst hi0
        rw [hdec, hL, zero_add]
      · rw [le_ground_iff]
        intro x
        have hx := (le_ground_iff.mp hle) x
        simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate,
          Multiset.count_singleton]
        split_ifs at hx ⊢ <;> subst_vars <;> omega
      · intro y hy
        have hc : Multiset.card (F'.filter (· < n) + Multiset.replicate i n + {n + 1}) + j =
            Multiset.card F' + (j + i) := by
          simp only [Multiset.card_add, Multiset.card_replicate, Multiset.card_singleton]
          omega
        rw [hc]
        rcases Multiset.mem_add.mp hy with hy | hy
        · rcases Multiset.mem_add.mp hy with hy | hy
          · exact hcond y (Multiset.mem_of_mem_filter hy)
          · rw [Multiset.eq_of_mem_replicate hy]
            exact hcond n hn
        · rw [Multiset.mem_singleton.mp hy]
          exact (hcond n hn).trans (Nat.mul_le_mul_left q (Nat.le_succ n))
    · intro F hF
      rw [Finset.mem_erase, mem_Aj] at hF
      obtain ⟨-, hle, hn1, -⟩ := hF
      dsimp only
      have h : (F.filter (· < n) + {n}).filter (· < n) = F.filter (· < n) := by
        ext x
        simp only [Multiset.count_filter, Multiset.count_add, Multiset.count_singleton]
        split_ifs <;> subst_vars <;> omega
      rw [h]
      exact (decomp_succ hle hn1).symm
    · rintro ⟨i, F'⟩ hx
      rw [Finset.mem_erase, Finset.mem_sigma, Finset.mem_range, mem_Aj] at hx
      dsimp only at hx ⊢
      obtain ⟨-, -, hle, hn, -⟩ := hx
      have h1 : (F'.filter (· < n) + Multiset.replicate i n + {n + 1}).count n = i := by
        simp
      have h2 : (F'.filter (· < n) + Multiset.replicate i n + {n + 1}).filter (· < n) =
          F'.filter (· < n) := by
        ext x
        simp only [Multiset.count_filter, Multiset.count_add, Multiset.count_replicate,
          Multiset.count_singleton]
        split_ifs <;> subst_vars <;> omega
      rw [h1, h2, ← decomp_self hle hn]
  omega

/-- `⌈p (1 + j) / q⌉`, the least `n` with `p (1 + j) ≤ q n`. -/
def nc (p q j : ℕ) : ℕ := (p * (1 + j) + q - 1) / q

theorem nc_le_iff (hq : 0 < q) (j m : ℕ) : nc p q j ≤ m ↔ p * (1 + j) ≤ q * m := by
  unfold nc
  rw [Nat.div_le_iff_le_mul_add_pred hq]
  omega

theorem G_rec (hp : 0 < p) (hq : 0 < q) (n j : ℕ) :
    G s p q (n + 1) j = ∑ i ∈ range (s + 1), G s p q n (j + i) + (if n + 1 = nc p q j then 1 else 0) := by
  have h := G_succ (s := s) (q := q) hp n j
  have e1 := nc_le_iff (p := p) hq j n
  have e2 := nc_le_iff (p := p) hq j (n + 1)
  generalize nc p q j = c at *
  split_ifs at h ⊢ <;> omega

/-- Shifting every element down by `p`. -/
theorem G_shift (hp : 0 < p) (n j : ℕ) :
    G s p q n (j + q) = if p ≤ n then G s p q (n - p) j else 0 := by
  induction n generalizing j with
  | zero =>
    rw [G_zero hp, if_neg (by omega)]
  | succ n ih =>
    have hrec := G_succ (s := s) (q := q) hp n (j + q)
    have hsum : ∑ i ∈ range (s + 1), G s p q n (j + q + i) =
        if p ≤ n then ∑ i ∈ range (s + 1), G s p q (n - p) (j + i) else 0 := by
      rw [show (if p ≤ n then ∑ i ∈ range (s + 1), G s p q (n - p) (j + i) else 0) =
          ∑ i ∈ range (s + 1), (if p ≤ n then G s p q (n - p) (j + i) else 0) by
        split_ifs <;> simp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + q + i = (j + i) + q by ring]
      exact ih (j + i)
    have e : p * (1 + (j + q)) = p * (1 + j) + p * q := by ring
    rw [hsum, e] at hrec
    by_cases hpn : p ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + p := ⟨n - p, by omega⟩
      have hrec' := G_succ (s := s) (q := q) hp m j
      rw [if_pos hpn, show m + p - p = m by omega] at hrec
      rw [if_pos (by omega), show m + p + 1 - p = m + 1 by omega]
      have e1 : q * (m + p) = q * m + p * q := by ring
      have e2 : q * (m + p + 1) = q * (m + 1) + p * q := by ring
      rw [e1, e2] at hrec
      have i1 : (p * (1 + j) + p * q ≤ q * m + p * q) ↔ p * (1 + j) ≤ q * m := by omega
      have i2 : (p * (1 + j) + p * q ≤ q * (m + 1) + p * q) ↔ p * (1 + j) ≤ q * (m + 1) := by
        omega
      simp only [i1, i2] at hrec
      omega
    · have hqn : q * (n + 1) ≤ p * q := by
        rw [mul_comm p q]
        exact Nat.mul_le_mul_left q (by omega)
      have hqn' : q * n ≤ q * (n + 1) := Nat.mul_le_mul_left q (by omega)
      have hp1 : 0 < p * (1 + j) := Nat.mul_pos hp (by omega)
      rw [if_neg hpn, if_neg (by omega), if_neg (by omega)] at hrec
      by_cases h : p ≤ n + 1
      · rw [if_pos h, show n + 1 - p = 0 by omega, G_zero hp]
        omega
      · rw [if_neg h]
        omega

theorem G_shift_mul (hp : 0 < p) (r t n : ℕ) :
    G s p q n (r + q * t) = if p * t ≤ n then G s p q (n - p * t) r else 0 := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [show r + q * (t + 1) = (r + q * t) + q by ring, G_shift hp, mul_add_one]
    by_cases h1 : p ≤ n
    · rw [if_pos h1, ih]
      by_cases h2 : p * t ≤ n - p
      · rw [if_pos h2, if_pos (by omega), show n - p - p * t = n - (p * t + p) by omega]
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem G_rec_int (hp : 0 < p) (hq : 0 < q) (m c : ℕ) :
    (G s p q (m + 1) c : ℤ) =
      ∑ k ∈ range (s + 1),
        (if p * ((c + k) / q) ≤ m then (G s p q (m - p * ((c + k) / q)) ((c + k) % q) : ℤ)
          else 0) + (if m + 1 = nc p q c then 1 else 0) := by
  rw [G_rec hp hq]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := G_shift_mul (s := s) (q := q) hp ((c + k) % q) ((c + k) / q) m
  rw [Nat.mod_add_div] at h
  rw [h]
  split_ifs <;> simp

end Combinatorics

/-! ## Generating functions and Cramer's rule -/

section GeneratingFunction

variable {s p q : ℕ}

/-- `g_r = ∑ₙ G n r yⁿ`. -/
noncomputable def gps (s p q : ℕ) (r : Fin q) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (G s p q n r : ℤ)

/-- The right-hand side `y^{⌈p(1+r)/q⌉}`. -/
noncomputable def vpoly (p q : ℕ) (r : Fin q) : ℤ[X] := X ^ nc p q r

theorem sum_fin_val_ite {M : Type*} [AddCommMonoid M] (m : ℕ) (hm : m < q) (f : Fin q → M) :
    ∑ r : Fin q, (if (r : ℕ) = m then f r else 0) = f ⟨m, hm⟩ := by
  rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin q)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem gps_identity (hp : 0 < p) (hq : 0 < q) (c : Fin q) :
    gps s p q c - ∑ k ∈ range (s + 1),
        PowerSeries.X ^ (1 + p * (((c : ℕ) + k) / q)) *
          gps s p q ⟨((c : ℕ) + k) % q, Nat.mod_lt _ hq⟩ =
      PowerSeries.X ^ nc p q c := by
  ext n
  rw [map_sub, map_sum, PowerSeries.coeff_X_pow]
  simp only [PowerSeries.coeff_X_pow_mul', gps, PowerSeries.coeff_mk]
  rcases n with _ | m
  · have h0 : nc p q c ≠ 0 := by
      intro h
      have := (nc_le_iff (p := p) hq c 0).mp (by omega)
      rw [mul_zero] at this
      have := Nat.mul_pos hp (show 0 < 1 + (c : ℕ) by omega)
      omega
    rw [G_zero hp, if_neg (Ne.symm h0)]
    simp
  · rw [G_rec_int hp hq m c]
    have : ∀ k ∈ range (s + 1),
        (if 1 + p * (((c : ℕ) + k) / q) ≤ m + 1 then
          (G s p q (m + 1 - (1 + p * (((c : ℕ) + k) / q))) (((c : ℕ) + k) % q) : ℤ) else 0) =
        (if p * (((c : ℕ) + k) / q) ≤ m then
          (G s p q (m - p * (((c : ℕ) + k) / q)) (((c : ℕ) + k) % q) : ℤ) else 0) := by
      intro k _
      by_cases h : p * (((c : ℕ) + k) / q) ≤ m
      · rw [if_pos (by omega), if_pos h, show m + 1 - (1 + p * (((c : ℕ) + k) / q)) =
          m - p * (((c : ℕ) + k) / q) by omega]
      · rw [if_neg (by omega), if_neg h]
    rw [Finset.sum_congr rfl this]
    ring

/-- The linear system `(I - y S(C))ᵀ g = v` over `ℤ⟦y⟧`. -/
theorem mulVec_gps (hp : 0 < p) (hq : 0 < q) :
    Matrix.mulVec ((Kmat s p q).map Polynomial.coeToPowerSeries.ringHom).transpose (gps s p q) =
      fun c => Polynomial.coeToPowerSeries.ringHom (vpoly p q c) := by
  funext c
  have hv : Polynomial.coeToPowerSeries.ringHom (vpoly p q c) = PowerSeries.X ^ nc p q c := by
    rw [vpoly, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [hv, ← gps_identity (s := s) hp hq c]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Kmat_apply hq, map_sub, map_sum, apply_ite Polynomial.coeToPowerSeries.ringHom, map_one,
    map_zero, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact sum_fin_val_ite _ (Nat.mod_lt _ hq) _

/-- The numerator polynomial given by Cramer's rule. -/
noncomputable def Q (s p q : ℕ) (hq : 0 < q) : ℤ[X] :=
  ((Kmat s p q).transpose.updateCol ⟨0, hq⟩ (vpoly p q)).det

theorem D_mul_gps (hp : 0 < p) (hq : 0 < q) :
    Polynomial.coeToPowerSeries.ringHom (D s p q) * gps s p q ⟨0, hq⟩ =
      Polynomial.coeToPowerSeries.ringHom (Q s p q hq) := by
  set φ := (Polynomial.coeToPowerSeries.ringHom : ℤ[X] →+* PowerSeries ℤ)
  set M := ((Kmat s p q).map φ).transpose
  have h1 : M.cramer (Matrix.mulVec M (gps s p q)) = M.det • gps s p q := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 := congrFun h1 ⟨0, hq⟩
  rw [mulVec_gps hp hq, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at h2
  have hdet : M.det = φ (D s p q) := by
    rw [Matrix.det_transpose, D, RingHom.map_det]
    rfl
  have hupd : M.updateCol ⟨0, hq⟩ (fun c => φ (vpoly p q c)) =
      ((Kmat s p q).transpose.updateCol ⟨0, hq⟩ (vpoly p q)).map φ := by
    refine Matrix.ext fun i j => ?_
    simp only [M, Matrix.updateCol_apply, Matrix.transpose_apply, Matrix.map_apply]
    split_ifs <;> rfl
  rw [hdet, hupd] at h2
  rw [← h2, Q, RingHom.map_det]
  rfl

theorem sum_antidiagonal_eq_coeff_Q (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (D s p q).coeff x.1 * (a s p q x.2 : ℤ) =
      (Q s p q hq).coeff n := by
  have h := congrArg (PowerSeries.coeff n) (D_mul_gps (s := s) hp hq)
  rw [PowerSeries.coeff_mul] at h
  simpa [gps, a_eq_G, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] using h

end GeneratingFunction

/-! ## Degrees via `y = t^q` -/

section Degrees

variable {s p q : ℕ}

theorem natDegree_det_le_weighted (B : Matrix (Fin q) (Fin q) ℤ[X]) (w b : Fin q → ℕ)
    (h : ∀ i j, B i j ≠ 0 → (B i j).natDegree + w j ≤ b j + w i) :
    B.det.natDegree ≤ ∑ j, b j := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  by_cases h0 : ∏ j, B (σ j) j = 0
  · rw [h0, natDegree_zero]
    exact Nat.zero_le _
  have hne : ∀ j, B (σ j) j ≠ 0 := fun j hj => h0 (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  refine (natDegree_prod_le (s := Finset.univ) (fun j => B (σ j) j)).trans ?_
  have h2 : ∑ j, ((B (σ j) j).natDegree + w j) ≤ ∑ j, (b j + w (σ j)) :=
    Finset.sum_le_sum fun j _ => h _ _ (hne j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ w] at h2
  omega

theorem coeff_det_of_natDegree_le (B : Matrix (Fin q) (Fin q) ℤ[X]) (m : ℕ)
    (h : ∀ i j, (B i j).natDegree ≤ m) :
    B.det.coeff (q * m) = (B.map fun f => f.coeff m).det := by
  rw [Matrix.det_apply', Matrix.det_apply', finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  have hc := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ)
    (fun i => B (σ i) i) m (fun i _ => h _ _)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  rw [hc]
  simp [Matrix.map_apply]

/-- The entries of `I - y S(C)` after `y ↦ t^q`, conjugated by `diag(t^{p r})`. -/
noncomputable def K2 (s p q : ℕ) (r c : Fin q) : ℤ[X] :=
  (if r = c then 1 else 0) -
    ∑ k ∈ range (s + 1), if (r : ℕ) = ((c : ℕ) + k) % q then X ^ (q + p * k) else 0

noncomputable def K2mat (s p q : ℕ) : Matrix (Fin q) (Fin q) ℤ[X] := Matrix.of (K2 s p q)

theorem entry_identity (hq : 0 < q) (r c : Fin q) :
    X ^ (p * (r : ℕ)) * expand ℤ q (Kmat s p q r c) = K2 s p q r c * X ^ (p * (c : ℕ)) := by
  rw [Kmat_apply hq, K2, map_sub, map_sum, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · split_ifs with h
    · subst h
      simp
    · simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [map_pow, expand_X, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have hd := Nat.mod_add_div ((c : ℕ) + k) q
      rw [← h] at hd
      calc p * (r : ℕ) + q * (1 + p * (((c : ℕ) + k) / q))
          = q + p * ((r : ℕ) + q * (((c : ℕ) + k) / q)) := by ring
        _ = q + p * ((c : ℕ) + k) := by rw [hd]
        _ = q + p * k + p * (c : ℕ) := by ring
    · simp

theorem natDegree_K2_le (r c : Fin q) : (K2 s p q r c).natDegree ≤ q + p * s := by
  unfold K2
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · split_ifs <;> simp
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    split_ifs
    · rw [natDegree_X_pow]
      have := Finset.mem_range.mp hk
      have : p * k ≤ p * s := Nat.mul_le_mul_left p (by omega)
      omega
    · simp

theorem natDegree_expand_Kmat_le (hq : 0 < q) (r c : Fin q)
    (h : expand ℤ q (Kmat s p q r c) ≠ 0) :
    (expand ℤ q (Kmat s p q r c)).natDegree + p * (r : ℕ) ≤ q + p * s + p * (c : ℕ) := by
  have e := entry_identity (s := s) (p := p) hq r c
  have hX : ∀ m : ℕ, (X : ℤ[X]) ^ m ≠ 0 := fun m => pow_ne_zero _ X_ne_zero
  have hK2 : K2 s p q r c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e
    exact mul_ne_zero (hX _) h e
  have hd := congrArg natDegree e
  rw [natDegree_mul (hX _) h, natDegree_mul hK2 (hX _), natDegree_X_pow, natDegree_X_pow] at hd
  have := natDegree_K2_le (s := s) (p := p) r c
  omega

theorem expand_D (hq : 0 < q) : expand ℤ q (D s p q) = (K2mat s p q).det := by
  have h1 : expand ℤ q (D s p q) = ((Kmat s p q).map (expand ℤ q)).det := by
    rw [D, AlgHom.map_det]
    rfl
  have hL : Matrix.diagonal (fun r : Fin q => (X : ℤ[X]) ^ (p * (r : ℕ))) *
      (Kmat s p q).map (expand ℤ q) =
      K2mat s p q * Matrix.diagonal (fun r : Fin q => (X : ℤ[X]) ^ (p * (r : ℕ))) := by
    refine Matrix.ext fun r c => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
    exact entry_identity hq r c
  have h2 := congrArg Matrix.det hL
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h2
  have hne : (∏ r : Fin q, (X : ℤ[X]) ^ (p * (r : ℕ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ X_ne_zero
  rw [h1]
  exact mul_left_cancel₀ hne (h2.trans (mul_comm _ _))

theorem K2mat_map_coeff (hp : 0 < p) (hq : 0 < q) :
    (K2mat s p q).map (fun f => f.coeff (q + p * s)) = -(cyc q (1 : ℤ)) ^ s := by
  ext r c
  rw [Matrix.map_apply, Matrix.neg_apply, cyc_pow_apply hq, one_pow]
  simp only [K2mat, Matrix.of_apply, K2, coeff_sub, finsetSum_coeff]
  have h1 : (if r = c then (1 : ℤ[X]) else 0).coeff (q + p * s) = 0 := by
    split_ifs
    · rw [coeff_one, if_neg (by omega)]
    · simp
  rw [h1, zero_sub, Finset.sum_eq_single s]
  · split_ifs <;> simp
  · intro k hk hks
    split_ifs
    · rw [coeff_X_pow, if_neg]
      intro h
      apply hks
      have : p * s = p * k := by omega
      exact (Nat.eq_of_mul_eq_mul_left hp this).symm
    · simp
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h

theorem natAbs_det_cyc_one (hq : 0 < q) : (cyc q (1 : ℤ)).det.natAbs = 1 := by
  have hpow : cyc q (1 : ℤ) ^ q = 1 := by
    ext i j
    rw [cyc_pow_apply hq, Matrix.one_apply, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt,
      one_pow]
    simp only [Fin.val_inj]
  have h := congrArg Matrix.det hpow
  rw [Matrix.det_pow, Matrix.det_one] at h
  have h2 := congrArg Int.natAbs h
  rw [Int.natAbs_pow, Int.natAbs_one] at h2
  exact (Nat.pow_eq_one.mp h2).resolve_right hq.ne'

theorem coeff_D_top (hp : 0 < p) (hq : 0 < q) :
    (D s p q).coeff (q + p * s) = (-1) ^ q * (cyc q (1 : ℤ)).det ^ s := by
  rw [← coeff_expand_mul hq, expand_D hq, show (q + p * s) * q = q * (q + p * s) by ring,
    coeff_det_of_natDegree_le (K2mat s p q) _ (fun i j => natDegree_K2_le i j),
    K2mat_map_coeff hp hq,
    Matrix.det_neg, Matrix.det_pow, Fintype.card_fin]

theorem natAbs_coeff_D_top (hp : 0 < p) (hq : 0 < q) :
    ((D s p q).coeff (q + p * s)).natAbs = 1 := by
  rw [coeff_D_top hp hq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, natAbs_det_cyc_one hq]
  simp

theorem natDegree_Q_lt (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) :
    (Q s p q hq).natDegree < q + p * s := by
  set c0 : Fin q := ⟨0, hq⟩
  have h1 : expand ℤ q (Q s p q hq) =
      (((Kmat s p q).transpose.updateCol c0 (vpoly p q)).map (expand ℤ q)).det := by
    rw [Q, AlgHom.map_det]
    rfl
  have hw := natDegree_det_le_weighted
    (((Kmat s p q).transpose.updateCol c0 (vpoly p q)).map (expand ℤ q)) (fun r => p * (r : ℕ))
    (fun c => if c = c0 then p + q - 1 else q + p * s) ?_
  · rw [← h1, natDegree_expand] at hw
    have hsum : ∑ c : Fin q, (if c = c0 then p + q - 1 else q + p * s) =
        (p + q - 1) + (q - 1) * (q + p * s) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0), if_pos rfl,
        Finset.sum_congr rfl (fun c hc => if_neg (Finset.ne_of_mem_erase hc)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hsum] at hw
    by_contra hcon
    replace hcon := not_lt.mp hcon
    have h3 : (q + p * s) * q ≤ (Q s p q hq).natDegree * q := Nat.mul_le_mul_right q hcon
    have hps : p ≤ p * s := Nat.le_mul_of_pos_right p hs
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [show p + (q' + 1) - 1 = p + q' by omega, show q' + 1 - 1 = q' by omega] at hw
    nlinarith
  · intro ρ c hne
    simp only [Matrix.map_apply, Matrix.updateCol_apply, Matrix.transpose_apply] at hne ⊢
    split_ifs with hc
    · rw [vpoly, map_pow, expand_X, ← pow_mul, natDegree_X_pow, hc]
      have hnc : q * nc p q ρ ≤ p * (1 + (ρ : ℕ)) + q - 1 := by
        unfold nc
        exact Nat.mul_div_le _ _
      have : p * (1 + (ρ : ℕ)) = p + p * (ρ : ℕ) := by ring
      simp only [c0, mul_zero, add_zero]
      omega
    · rw [if_neg hc] at hne
      exact natDegree_expand_Kmat_le hq c ρ hne

end Degrees

/-! ## Main results -/

section Main

variable {s p q : ℕ}

/-- `D(0) = 1`. -/
theorem D_coeff_zero (hq : 0 < q) : (D s p q).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, D, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have : (Polynomial.evalRingHom (0 : ℤ)).mapMatrix (Kmat s p q) = 1 := by
    ext r c
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Kmat_apply hq, Matrix.one_apply]
    simp [Polynomial.eval_finsetSum, apply_ite]
  rw [this, Matrix.det_one]

/-- `deg D = q + p s`. -/
theorem D_natDegree (hp : 0 < p) (hq : 0 < q) : (D s p q).natDegree = q + p * s := by
  have hne : (D s p q).coeff (q + p * s) ≠ 0 := by
    intro h
    have := natAbs_coeff_D_top (s := s) hp hq
    rw [h] at this
    simp at this
  refine le_antisymm ?_ (le_natDegree_of_ne_zero hne)
  have h1 : (expand ℤ q (D s p q)).natDegree ≤ q * (q + p * s) := by
    rw [expand_D hq]
    have := natDegree_det_le_weighted (K2mat s p q) (fun _ => 0) (fun _ => q + p * s)
      (fun i j _ => by simpa [K2mat] using natDegree_K2_le (s := s) (p := p) i j)
    simpa using this
  rw [natDegree_expand, mul_comm] at h1
  exact Nat.le_of_mul_le_mul_left h1 hq

/-- `D` has degree `q + p s`. -/
theorem D_degree (hp : 0 < p) (hq : 0 < q) : (D s p q).degree = (q + p * s : ℕ) := by
  rw [degree_eq_natDegree, D_natDegree hp hq]
  intro h
  have := D_coeff_zero (s := s) (p := p) hq
  rw [h, coeff_zero] at this
  exact zero_ne_one this

/-- The leading coefficient of `D` is `±1`. -/
theorem D_leadingCoeff_abs_one (hp : 0 < p) (hq : 0 < q) : |(D s p q).leadingCoeff| = 1 := by
  rw [leadingCoeff, D_natDegree hp hq, Int.abs_eq_natAbs, natAbs_coeff_D_top hp hq]
  rfl

/-- The recurrence from `n = q + p s` on (here `a 0 = 0`). -/
theorem schreier_multiset_recurrence_of_le (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (hn : q + p * s ≤ n) :
    ∑ k ∈ Finset.range (q + p * s + 1), (D s p q).coeff k * (a s p q (n - k) : ℤ) = 0 := by
  have h := sum_antidiagonal_eq_coeff_Q (s := s) hp hq n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_eq_zero_of_natDegree_lt ((natDegree_Q_lt hs hp hq).trans_le hn)] at h
  rw [← h]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk => ?_
  rw [coeff_eq_zero_of_natDegree_lt, zero_mul]
  rw [D_natDegree hp hq]
  simpa using hk

/-- **Answer to Problem 2.** For all `s, p, q ≥ 1` and `n ≥ q + p s + ⌈p/q⌉`,
`∑_{k=0}^{q+ps} [y^k] D(y) · |A^{(s)}_{p,q,n-k}| = 0`. -/
theorem schreier_multiset_recurrence (hs : 1 ≤ s) (hp : 1 ≤ p) (hq : 1 ≤ q) (n : ℕ)
    (hn : q + p * s + (p + q - 1) / q ≤ n) :
    ∑ k ∈ Finset.range (q + p * s + 1), (D s p q).coeff k * (a s p q (n - k) : ℤ) = 0 :=
  schreier_multiset_recurrence_of_le hs hp hq n (le_trans (Nat.le_add_right _ _) hn)

end Main

/-! ## Special cases -/

section Special

variable {s p q : ℕ}

/-- `q = 1`: `D = 1 - ∑_{i ≤ s} y^{1 + p i}`, i.e. `a n = ∑_{i ≤ s} a (n - 1 - p i)`
(Theorem 1 of the paper). -/
theorem D_q_eq_one : D s p 1 = 1 - ∑ i ∈ range (s + 1), (X : ℤ[X]) ^ (1 + p * i) := by
  rw [D, Matrix.det_unique, Kmat_apply Nat.one_pos, if_pos rfl]
  have h0 : ((default : Fin 1) : ℕ) = 0 := by
    have := (default : Fin 1).isLt
    omega
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (by rw [h0, zero_add, Nat.mod_one]), h0, zero_add, Nat.div_one]

theorem sum_range_coeff_X_pow_mul (N e : ℕ) (he : e < N) (f : ℕ → ℤ) :
    ∑ k ∈ range N, ((X : ℤ[X]) ^ e).coeff k * f k = f e := by
  simp [coeff_X_pow, Finset.mem_range, he]

/-- The `q = 1` recurrence `a n = ∑_{i ≤ s} a (n - 1 - p i)` for `n ≥ 1 + p s`. -/
theorem recurrence_q_eq_one (hs : 0 < s) (hp : 0 < p) (n : ℕ) (hn : 1 + p * s ≤ n) :
    (a s p 1 n : ℤ) = ∑ i ∈ range (s + 1), (a s p 1 (n - (1 + p * i)) : ℤ) := by
  have h := schreier_multiset_recurrence_of_le hs hp Nat.one_pos n hn
  rw [D_q_eq_one] at h
  simp only [coeff_sub, finsetSum_coeff, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  rw [Finset.sum_congr rfl (fun i hi => sum_range_coeff_X_pow_mul (1 + p * s + 1) (1 + p * i)
    (by have := Finset.mem_range.mp hi; nlinarith) (fun k => (a s p 1 (n - k) : ℤ)))] at h
  have h1 := sum_range_coeff_X_pow_mul (1 + p * s + 1) 0 (by omega)
    (fun k => (a s p 1 (n - k) : ℤ))
  simp only [pow_zero, Nat.sub_zero] at h1
  rw [h1] at h
  linarith

theorem Kmat_one_apply {m : ℕ} (r c : Fin (m + 2)) :
    Kmat 1 p (m + 2) r c = (if r = c then 1 - X else 0) -
      (if (r : ℕ) = ((c : ℕ) + 1) % (m + 2) then X ^ (1 + p * (((c : ℕ) + 1) / (m + 2)))
        else 0) := by
  rw [Kmat_apply (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
    Nat.mod_eq_of_lt c.isLt, Nat.div_eq_of_lt c.isLt, mul_zero, pow_one, Fin.val_inj]
  split_ifs <;> ring

/-- `s = 1`: `D = (1 - y)^q - y^{p+q}` (the recurrence of Beanland et al.). -/
theorem D_s_eq_one (hq : 0 < q) : D 1 p q = (1 - X) ^ q - X ^ (p + q) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rcases m with _ | m
  · rw [D_q_eq_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one]
    ring
  have hK := fun r c => Kmat_one_apply (p := p) (m := m) r c
  rw [D, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last]
  have hrow : ∀ j : Fin m, Kmat 1 p (m + 2) 0 j.castSucc.succ = 0 := by
    intro j
    have hj := j.isLt
    rw [hK, if_neg (Fin.succ_ne_zero _).symm, if_neg, sub_zero]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [hrow, mul_zero, zero_mul, Finset.sum_const_zero]
  have h00 : Kmat 1 p (m + 2) 0 0 = 1 - X := by
    rw [hK, if_pos rfl, if_neg, sub_zero]
    simp only [Fin.val_zero, zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h0l : Kmat 1 p (m + 2) 0 (Fin.last (m + 1)) = -X ^ (1 + p) := by
    rw [hK, if_neg (by intro h; have := congrArg Fin.val h; simp at this), if_pos]
    · simp only [Fin.val_last]
      rw [Nat.div_self (by omega), mul_one]
      ring
    · simp only [Fin.val_zero, Fin.val_last]
      rw [Nat.mod_self]
  have hlow : (Matrix.submatrix (Kmat 1 p (m + 2)) Fin.succ (Fin.succAbove 0)).det =
      (1 - X) ^ (m + 1) := by
    have hne : ∀ i j : Fin (m + 1), (i : ℕ) ≤ j →
        (i : ℕ) + 1 ≠ ((j : ℕ) + 1 + 1) % (m + 2) := by
      intro i j hij
      rcases Nat.lt_or_ge ((j : ℕ) + 1 + 1) (m + 2) with h | h
      · rw [Nat.mod_eq_of_lt h]
        omega
      · rw [show (j : ℕ) + 1 + 1 = m + 2 by omega, Nat.mod_self]
        omega
    rw [Matrix.det_of_isLowerTriangular]
    · rw [Finset.prod_congr rfl (g := fun _ => (1 - X : ℤ[X])), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      intro i _
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      rw [hK, if_pos rfl, if_neg, sub_zero]
      simp only [Fin.val_succ]
      exact hne i i le_rfl
    · intro i j hij
      have hij' : (i : ℕ) < j := hij
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      rw [hK, if_neg, if_neg, sub_zero]
      · simp only [Fin.val_succ]
        exact hne i j hij'.le
      · intro h
        rw [Fin.succ_inj] at h
        subst h
        omega
  have hup : (Matrix.submatrix (Kmat 1 p (m + 2)) Fin.succ
      (Fin.succAbove (Fin.last (m + 1)))).det = (-X) ^ (m + 1) := by
    rw [Fin.succAbove_last, Matrix.det_of_isUpperTriangular]
    · rw [Finset.prod_congr rfl (g := fun _ => (-X : ℤ[X])), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      intro i _
      have hi := i.isLt
      rw [Matrix.submatrix_apply, hK, if_neg, if_pos]
      · simp only [Fin.val_castSucc]
        rw [Nat.div_eq_of_lt (by omega), mul_zero, add_zero, pow_one]
        ring
      · simp only [Fin.val_succ, Fin.val_castSucc]
        rw [Nat.mod_eq_of_lt (by omega)]
      · intro h
        have := congrArg Fin.val h
        simp at this
    · intro i j hij
      have hij' : (j : ℕ) < i := hij
      have hj := j.isLt
      rw [Matrix.submatrix_apply, hK, if_neg, if_neg, sub_zero]
      · simp only [Fin.val_succ, Fin.val_castSucc]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · intro h
        have := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        omega
  rw [h00, h0l, hlow, hup]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last, Nat.succ_eq_add_one]
  rw [neg_pow (X : ℤ[X])]
  have hsq : (-1 : ℤ[X]) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  generalize (-1 : ℤ[X]) ^ (m + 1) = u at hsq ⊢
  linear_combination (-(X ^ (1 + p) * X ^ (m + 1) : ℤ[X])) * hsq

/-! ### The five data sets of Section 5 -/

/-- `(s, p, q) = (2, 1, 3)`: `D` is the conjectured characteristic polynomial. -/
theorem D_2_1_3 : D 2 1 3 = 1 - 3 * X + 3 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 - X ^ 5 := by
  have hK : Kmat 2 1 3 = !![1 - X, -X ^ 2, -X ^ 2; -X, 1 - X, -X ^ 2; -X, -X, 1 - X] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Kmat_apply (q := 3) (by norm_num), Finset.sum_range_succ]
  rw [D, hK, Matrix.det_fin_three]
  simp
  ring

/-- `(s, p, q) = (2, 1, 5)`: `D` is the conjectured characteristic polynomial. -/
theorem D_2_1_5 :
    D 2 1 5 = 1 - 5 * X + 10 * X ^ 2 - 10 * X ^ 3 + 4 * X ^ 5 - X ^ 6 - X ^ 7 := by
  have hK : Kmat 2 1 5 = !![1 - X, 0, 0, -X ^ 2, -X ^ 2; -X, 1 - X, 0, 0, -X ^ 2;
      -X, -X, 1 - X, 0, 0; 0, -X, -X, 1 - X, 0; 0, 0, -X, -X, 1 - X] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Kmat_apply (q := 5) (by norm_num), Finset.sum_range_succ]
  rw [D, hK]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.zero_succAbove, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.sum_empty,
    Fin.val_zero, Fin.val_succ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- `(s, p, q) = (2, 1, 2)`: `D = (1 - y)(1 - y - 2y^2 - y^3)`. -/
theorem D_2_1_2 : D 2 1 2 = (1 - X) * (1 - X - 2 * X ^ 2 - X ^ 3) := by
  have hK : Kmat 2 1 2 = !![1 - X - X ^ 2, -X ^ 2; -X, 1 - X - X ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Kmat_apply (q := 2) (by norm_num), Finset.sum_range_succ] <;> ring
  rw [D, hK, Matrix.det_fin_two]
  simp
  ring

/-- `(s, p, q) = (2, 1, 4)`: `D = (1 - y)(1 - 3y + 3y^2 - 3y^3 - 2y^4 - y^5)`. -/
theorem D_2_1_4 :
    D 2 1 4 = (1 - X) * (1 - 3 * X + 3 * X ^ 2 - 3 * X ^ 3 - 2 * X ^ 4 - X ^ 5) := by
  have hK : Kmat 2 1 4 = !![1 - X, 0, -X ^ 2, -X ^ 2; -X, 1 - X, 0, -X ^ 2;
      -X, -X, 1 - X, 0; 0, -X, -X, 1 - X] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Kmat_apply (q := 4) (by norm_num), Finset.sum_range_succ]
  rw [D, hK]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.submatrix_submatrix, Function.comp_apply, Fin.zero_succAbove, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.sum_empty,
    Fin.val_zero, Fin.val_succ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- `(s, p, q) = (2, 3, 2)`: `D = (1 - y)(1 - y - 2y^4 - y^5 - y^6 - y^7)`. -/
theorem D_2_3_2 : D 2 3 2 = (1 - X) * (1 - X - 2 * X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7) := by
  have hK : Kmat 2 3 2 = !![1 - X - X ^ 4, -X ^ 4; -X, 1 - X - X ^ 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Kmat_apply (q := 2) (by norm_num), Finset.sum_range_succ] <;> ring
  rw [D, hK, Matrix.det_fin_two]
  simp
  ring

/-- The conjectured recurrence for `(2, 1, 3)`, valid for `n ≥ 5`. -/
theorem recurrence_2_1_3 (n : ℕ) (hn : 5 ≤ n) :
    (a 2 1 3 n : ℤ) = 3 * a 2 1 3 (n - 1) - 3 * a 2 1 3 (n - 2) + 4 * a 2 1 3 (n - 3) -
      2 * a 2 1 3 (n - 4) + a 2 1 3 (n - 5) := by
  have h := schreier_multiset_recurrence_of_le (s := 2) (p := 1) (q := 3) (by norm_num)
    (by norm_num) (by norm_num) n hn
  rw [D_2_1_3] at h
  simp [Finset.sum_range_succ, coeff_X_pow, coeff_one, coeff_X] at h
  linarith

/-- The conjectured recurrence for `(2, 1, 5)`, valid for `n ≥ 7`. -/
theorem recurrence_2_1_5 (n : ℕ) (hn : 7 ≤ n) :
    (a 2 1 5 n : ℤ) = 5 * a 2 1 5 (n - 1) - 10 * a 2 1 5 (n - 2) + 10 * a 2 1 5 (n - 3) -
      4 * a 2 1 5 (n - 5) + a 2 1 5 (n - 6) + a 2 1 5 (n - 7) := by
  have h := schreier_multiset_recurrence_of_le (s := 2) (p := 1) (q := 5) (by norm_num)
    (by norm_num) (by norm_num) n hn
  rw [D_2_1_5] at h
  simp [Finset.sum_range_succ, coeff_X_pow, coeff_one, coeff_X] at h
  linarith

end Special

end ChuSchreierMultiset
