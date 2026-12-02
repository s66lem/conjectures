import Mathlib

/-!
# Volume sampling and optimal column subset selection (Fornace, Problem 4.7)

Problem 4.7 of Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a
Simons Workshop* (arXiv:2602.05394), compares, for a spectrum `λ ∈ ℝ_{>0}^n`, the worst-case
optimal column-subset trace error `x_k(λ)` with the volume-sampling value `y_k(λ)`.

This file formalizes:

* the Nyström trace error `E_K(I)`, the `k`-DPP expectation, `y_k`, `x_k`, the elementary
  symmetric polynomials `e_k`, the Stiefel set and the Stiefel minimax constant `F(n, k)`;
* the diagonal volume-sampling identity `y_k = (k + 1) e_{k+1} / e_k`;
* Lemma 2, the symmetric-polynomial inequality behind Theorem 1;
* the inequality `(A⁻¹)_{aa} ≥ (A_{aa})⁻¹` for positive definite `A`, which gives Lemma 1(2)
  once Lemma 1(1) identifies `E_K(I)` with `Tr((L_{J,J})⁻¹)`;
* the `k = 1` identities, `x_1 ≤ y_1`, and `x_1 = y_1` given a Schur–Horn witness;
* the core inequality of Theorem 3(a): for a rank-two frame in the normal form produced by the
  `GL₂` normalization, the Rayleigh quotient of the squared Plücker vector on the Johnson graph
  `J(m, 2)` is at most `4m/3 - 2` (stated in ordered-pair coordinates);
* the ratio arithmetic of Theorem 4(2);
* `F(4, 2) = 3 + √5` (Theorem 4(4)), both bounds.

The Schur–Horn theorem, the Cauchy–Binet step giving `x_k ≤ y_k` for general `k`, the `GL₂`
normalization and Johnson-graph averaging of Theorem 3, and the spiked-limit analysis of
Theorem 4 are proved in the accompanying paper.
-/

open Finset Matrix

namespace VolumeSamplingRayleigh

noncomputable section

/-! ### Elementary symmetric polynomials and double counting -/

/-- The elementary symmetric polynomial `e_k` of the values `lam i`, `i ∈ s`. -/
def elemSym {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, lam i

/-- Double counting of pairs `(T, i)` with `i ∈ T`, `#T = j + 1` against pairs `(I, i)` with
`i ∉ I`, `#I = j`, via `T = insert i I`. -/
theorem sum_erase_eq_sum_sdiff {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ℕ)
    (h : Finset ι → ι → ℝ) :
    ∑ T ∈ s.powersetCard (j + 1), ∑ i ∈ T, h (T.erase i) i =
      ∑ I ∈ s.powersetCard j, ∑ i ∈ s \ I, h I i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun y _ => ⟨insert y.2 y.1, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx
    obtain ⟨⟨hTs, hTc⟩, hiT⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
    refine ⟨⟨(Finset.erase_subset i T).trans hTs, ?_⟩, hTs hiT, Finset.notMem_erase i T⟩
    rw [Finset.card_erase_of_mem hiT, hTc, Nat.add_sub_cancel]
  · rintro ⟨I, i⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hy
    obtain ⟨⟨hIs, hIc⟩, his, hiI⟩ := hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset_iff.2 ⟨his, hIs⟩, ?_⟩, Finset.mem_insert_self i I⟩
    rw [Finset.card_insert_of_notMem hiI, hIc]
  · rintro ⟨T, i⟩ hx
    simp only [Finset.mem_sigma] at hx
    simp only [Finset.insert_erase hx.2]
  · rintro ⟨I, i⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at hy
    simp only [Finset.erase_insert hy.2.2]
  · intro x _
    rfl

/-- Pascal's rule `e_{k+1}(s ∪ {x}) = e_{k+1}(s) + λ_x e_k(s)`. -/
theorem elemSym_insert {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) {x : ι} {s : Finset ι}
    (hx : x ∉ s) (k : ℕ) :
    elemSym (insert x s) lam (k + 1) = elemSym s lam (k + 1) + lam x * elemSym s lam k := by
  have hpc := Finset.powersetCard_succ_insert hx k
  simp only [Nat.succ_eq_add_one] at hpc
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ht2
    exact hx ((Finset.mem_powersetCard.1 ht1).1 (Finset.mem_insert_self x u))
  have hinj : Set.InjOn (insert x) (s.powersetCard k : Set (Finset ι)) := by
    intro u hu v hv huv
    have hu' : x ∉ u := fun h => hx ((Finset.mem_powersetCard.1 (Finset.mem_coe.1 hu)).1 h)
    have hv' : x ∉ v := fun h => hx ((Finset.mem_powersetCard.1 (Finset.mem_coe.1 hv)).1 h)
    calc u = (insert x u).erase x := (Finset.erase_insert hu').symm
      _ = (insert x v).erase x := by rw [huv]
      _ = v := Finset.erase_insert hv'
  unfold elemSym
  rw [hpc, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_insert fun hxt => hx ((Finset.mem_powersetCard.1 ht).1 hxt)]

theorem elemSym_pos {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (hlam : ∀ i ∈ s, 0 < lam i)
    {k : ℕ} (hk : k ≤ s.card) : 0 < elemSym s lam k :=
  Finset.sum_pos
    (fun _ ht => Finset.prod_pos fun i hi => hlam i ((Finset.mem_powersetCard.1 ht).1 hi))
    (Finset.powersetCard_nonempty.2 hk)

theorem elemSym_nonneg {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (hlam : ∀ i ∈ s, 0 ≤ lam i)
    (k : ℕ) : 0 ≤ elemSym s lam k :=
  Finset.sum_nonneg fun _ ht =>
    Finset.prod_nonneg fun i hi => hlam i ((Finset.mem_powersetCard.1 ht).1 hi)

/-- `∑_{|I|=k} (∏_{i∈I} λ_i)(∑_{i∉I} λ_i) = (k + 1) e_{k+1}`. -/
theorem sum_prod_mul_sum_sdiff {ι : Type*} [DecidableEq ι] (s : Finset ι) (lam : ι → ℝ)
    (k : ℕ) :
    ∑ I ∈ s.powersetCard k, (∏ i ∈ I, lam i) * ∑ i ∈ s \ I, lam i =
      (k + 1) * elemSym s lam (k + 1) := by
  have h2 := sum_erase_eq_sum_sdiff s k (fun I i => lam i * ∏ l ∈ I, lam l)
  have h3 : ∀ I ∈ s.powersetCard k, (∏ i ∈ I, lam i) * ∑ i ∈ s \ I, lam i =
      ∑ i ∈ s \ I, lam i * ∏ l ∈ I, lam l := by
    intro I _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Finset.sum_congr rfl h3, ← h2, elemSym, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.sum_congr rfl fun i hi => Finset.mul_prod_erase T lam hi, Finset.sum_const,
    nsmul_eq_mul, (Finset.mem_powersetCard.1 hT).2]
  push_cast
  ring

/-- `∑_{|T|=j+1} (∑_{i∈T} λ_i⁻¹)(∏_{i∈T} λ_i) = (#s - j) e_j`. -/
theorem sum_inv_mul_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (lam : ι → ℝ)
    (hlam : ∀ i ∈ s, lam i ≠ 0) (j : ℕ) :
    ∑ T ∈ s.powersetCard (j + 1), (∑ i ∈ T, (lam i)⁻¹) * ∏ i ∈ T, lam i =
      ((s.card - j : ℕ) : ℝ) * elemSym s lam j := by
  have h1 : ∀ T ∈ s.powersetCard (j + 1),
      (∑ i ∈ T, (lam i)⁻¹) * ∏ i ∈ T, lam i = ∑ i ∈ T, ∏ l ∈ T.erase i, lam l := by
    intro T hT
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : lam i ≠ 0 := hlam i ((Finset.mem_powersetCard.1 hT).1 hi)
    rw [← Finset.mul_prod_erase T lam hi, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have h2 := sum_erase_eq_sum_sdiff s j (fun I _ => ∏ l ∈ I, lam l)
  rw [Finset.sum_congr rfl h1, h2, elemSym, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset (Finset.mem_powersetCard.1 hI).1,
    (Finset.mem_powersetCard.1 hI).2]

/-- For monotone `f`, the sum of `f` over any `S ⊆ ℕ` dominates its sum over `{0, …, #S-1}`. -/
theorem sum_range_card_le_sum {f : ℕ → ℝ} (hf : Monotone f) (S : Finset ℕ) :
    ∑ i ∈ Finset.range S.card, f i ≤ ∑ i ∈ S, f i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have hcard : S.card ≤ a := by
      calc S.card ≤ (Finset.range a).card :=
            Finset.card_le_card fun x hx => Finset.mem_range.2 (hlt x hx)
        _ = a := Finset.card_range a
    rw [Finset.card_insert_of_notMem haS, Finset.sum_range_succ, Finset.sum_insert haS]
    linarith [hf hcard]

/-! ### Lemma 2 -/

/-- The harmonic mean `H_{k+1}` of `lam 0, …, lam k`. -/
def harmonicTop (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k + 1) / ∑ i ∈ Finset.range (k + 1), (lam i)⁻¹

/-- The algebraic inductive step of Lemma 2, with `S = Σ_{i<k} λ_i⁻¹` and `u = λ_k⁻¹`. -/
theorem lemma2_step {m k H R t A B C S u : ℝ} (hk : 0 ≤ k) (hkm : k + 1 ≤ m) (ht : 0 < t)
    (htH : t ≤ H) (hR : (m - k - 1) * t ≤ R) (hB : 0 < B) (hC : 0 ≤ C)
    (ih : m * A ≤ (m - k) * (H + R) * B) (hrec : S * B ≤ (m + 1 - k) * C)
    (hS : H * S = k + 1 - H * u) (htu : t * u ≤ 1) :
    (m + 1) * (A + t * B) ≤ (m + 1 - k) * (H + (R + t)) * (B + t * C) := by
  have hm : 0 < m := by linarith
  have hH : 0 < H := by linarith
  have hmk : 0 ≤ m - k - 1 := by linarith
  have hR0 : 0 ≤ R := le_trans (mul_nonneg hmk ht.le) hR
  rw [← sub_nonneg]
  rcases le_or_gt ((k + 1) * t) H with h1 | h1
  · have e1 : 0 ≤ (m + 1) * ((m - k) * (H + R) * B - m * A) :=
      mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ k * B * (H + R - m * t) :=
      mul_nonneg (mul_nonneg hk hB.le) (by nlinarith)
    have e3 : 0 ≤ m * (m + 1 - k) * (H + R + t) * t * C :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm.le (by linarith)) (by linarith)) ht.le) hC
    have key : m * ((m + 1 - k) * (H + (R + t)) * (B + t * C) - (m + 1) * (A + t * B)) =
        (m + 1) * ((m - k) * (H + R) * B - m * A) + k * B * (H + R - m * t) +
          m * (m + 1 - k) * (H + R + t) * t * C := by ring
    have hkey : 0 ≤ m * ((m + 1 - k) * (H + (R + t)) * (B + t * C) - (m + 1) * (A + t * B)) := by
      rw [key]; linarith
    exact (mul_nonneg_iff_of_pos_left hm).1 hkey
  · have hu0 : H * (t * u) ≤ H := mul_le_of_le_one_right hH.le htu
    have hD : B * ((m - k) * H + (k + 1) * t) ≤ H * (m + 1 - k) * (B + t * C) := by
      have h2 : t * H * (S * B) ≤ t * H * ((m + 1 - k) * C) :=
        mul_le_mul_of_nonneg_left hrec (mul_nonneg ht.le hH.le)
      have h3 : t * H * (S * B) = ((k + 1) * t - H * (t * u)) * B := by
        have e : t * H * (S * B) = t * (H * S) * B := by ring
        rw [e, hS]
        ring
      have h4 : ((k + 1) * t - H) * B ≤ ((k + 1) * t - H * (t * u)) * B :=
        mul_le_mul_of_nonneg_right (by linarith) hB.le
      nlinarith [h2, h3, h4]
    have e1 : 0 ≤ m * (H + R + t) *
        (H * (m + 1 - k) * (B + t * C) - B * ((m - k) * H + (k + 1) * t)) :=
      mul_nonneg (mul_nonneg hm.le (by linarith)) (by linarith)
    have e2 : 0 ≤ (m + 1) * H * ((m - k) * (H + R) * B - m * A) :=
      mul_nonneg (mul_nonneg (by linarith) hH.le) (by linarith)
    have e3 : 0 ≤ B * (m * (k + 1) * t * (R + t) - (m - k) * (H + R) * H) := by
      refine mul_nonneg hB.le ?_
      have f1 : 0 ≤ (m - k) * ((k + 1) * t - H) * (m * t + H) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (add_nonneg (mul_nonneg hm.le ht.le) hH.le)
      have f2 : 0 ≤ (R - (m - k - 1) * t) * (m * (k + 1) * t - (m - k) * H) := by
        refine mul_nonneg (by linarith) ?_
        nlinarith [mul_le_mul_of_nonneg_left h1.le hm.le, mul_nonneg hk hH.le]
      have e : m * (k + 1) * t * (R + t) - (m - k) * (H + R) * H =
          (m - k) * ((k + 1) * t - H) * (m * t + H) +
            (R - (m - k - 1) * t) * (m * (k + 1) * t - (m - k) * H) := by ring
      rw [e]
      linarith
    have key : m * H * ((m + 1 - k) * (H + (R + t)) * (B + t * C) - (m + 1) * (A + t * B)) =
        m * (H + R + t) * (H * (m + 1 - k) * (B + t * C) - B * ((m - k) * H + (k + 1) * t)) +
          (m + 1) * H * ((m - k) * (H + R) * B - m * A) +
          B * (m * (k + 1) * t * (R + t) - (m - k) * (H + R) * H) := by ring
    have hkey : 0 ≤ m * H *
        ((m + 1 - k) * (H + (R + t)) * (B + t * C) - (m + 1) * (A + t * B)) := by
      rw [key]; linarith
    exact (mul_nonneg_iff_of_pos_left (mul_pos hm hH)).1 hkey

/-- Lemma 2 in multiplied form, for a positive antitone sequence. -/
theorem lemma2_mul_of_antitone (lam : ℕ → ℝ) (hpos : ∀ i, 0 < lam i) (hanti : Antitone lam)
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hkn : k + 1 ≤ n) :
    (n : ℝ) * elemSym (Finset.range n) lam (k + 1) ≤
      ((n : ℝ) - k) * (harmonicTop lam k + ∑ j ∈ Finset.Ico (k + 1) n, lam j) *
        elemSym (Finset.range n) lam k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hinv : ∀ i, 0 < (lam i)⁻¹ := fun i => inv_pos.2 (hpos i)
  have hsig : 0 < ∑ i ∈ Finset.range (j + 1 + 1), (lam i)⁻¹ :=
    Finset.sum_pos (fun i _ => hinv i) ⟨0, by simp⟩
  have hHsig : harmonicTop lam (j + 1) * ∑ i ∈ Finset.range (j + 1 + 1), (lam i)⁻¹ =
      ((j + 1 : ℕ) : ℝ) + 1 := by
    rw [harmonicTop, div_mul_cancel₀ _ hsig.ne']
  have hsplit : ∑ i ∈ Finset.range (j + 1 + 1), (lam i)⁻¹ =
      ∑ i ∈ Finset.range (j + 1), (lam i)⁻¹ + (lam (j + 1))⁻¹ := Finset.sum_range_succ _ _
  have hHge : lam (j + 1) ≤ harmonicTop lam (j + 1) := by
    have hle : ∑ i ∈ Finset.range (j + 1 + 1), (lam i)⁻¹ ≤
        ∑ _i ∈ Finset.range (j + 1 + 1), (lam (j + 1))⁻¹ :=
      Finset.sum_le_sum fun i hi =>
        inv_anti₀ (hpos _) (hanti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    refine le_of_mul_le_mul_right ?_ hsig
    rw [hHsig]
    have hmul : lam (j + 1) * (((j + 1 + 1 : ℕ) : ℝ) * (lam (j + 1))⁻¹) =
        ((j + 1 + 1 : ℕ) : ℝ) := by
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ (hpos _).ne', mul_one]
    have h2 := mul_le_mul_of_nonneg_left hle (hpos (j + 1)).le
    rw [hmul] at h2
    push_cast at h2 ⊢
    linarith
  induction n, hkn using Nat.le_induction with
  | base =>
    have hself : (Finset.range (j + 1 + 1)).powersetCard (j + 1 + 1) =
        {Finset.range (j + 1 + 1)} := by
      have h := Finset.powersetCard_self (Finset.range (j + 1 + 1))
      rwa [Finset.card_range] at h
    have hrec := sum_inv_mul_prod (Finset.range (j + 1 + 1)) lam (fun i _ => (hpos i).ne') (j + 1)
    rw [hself, Finset.sum_singleton, Finset.card_range, Nat.add_sub_cancel_left,
      Nat.cast_one, one_mul] at hrec
    have htop : elemSym (Finset.range (j + 1 + 1)) lam (j + 1 + 1) =
        ∏ i ∈ Finset.range (j + 1 + 1), lam i := by
      rw [elemSym, hself, Finset.sum_singleton]
    rw [Finset.Ico_self, Finset.sum_empty, add_zero, htop, ← hrec]
    have hP : harmonicTop lam (j + 1) * (∑ i ∈ Finset.range (j + 1 + 1), (lam i)⁻¹) *
        ∏ i ∈ Finset.range (j + 1 + 1), lam i =
        (((j + 1 : ℕ) : ℝ) + 1) * ∏ i ∈ Finset.range (j + 1 + 1), lam i := by
      rw [hHsig]
    push_cast at hP ⊢
    nlinarith [hP]
  | succ m hm ih =>
    have hm' : j + 1 + 1 ≤ m := hm
    rw [Finset.range_add_one, elemSym_insert lam Finset.notMem_range_self,
      elemSym_insert lam Finset.notMem_range_self, Finset.sum_Ico_succ_top hm']
    have hB : 0 < elemSym (Finset.range m) lam (j + 1) :=
      elemSym_pos _ _ (fun i _ => hpos i) (by rw [Finset.card_range]; omega)
    have hC : 0 ≤ elemSym (Finset.range m) lam j :=
      elemSym_nonneg _ _ (fun i _ => (hpos i).le) j
    have hlamm : lam m ≤ lam (j + 1) := hanti (by omega)
    have hR : ((m : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) * lam m ≤
        ∑ l ∈ Finset.Ico (j + 1 + 1) m, lam l := by
      have h := Finset.card_nsmul_le_sum (Finset.Ico (j + 1 + 1) m) lam (lam m)
        (fun l hl => hanti (Finset.mem_Ico.1 hl).2.le)
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm'] at h
      push_cast at h ⊢
      linarith
    have hrec : (∑ i ∈ Finset.range (j + 1), (lam i)⁻¹) * elemSym (Finset.range m) lam (j + 1) ≤
        ((m : ℝ) + 1 - ((j + 1 : ℕ) : ℝ)) * elemSym (Finset.range m) lam j := by
      have hid := sum_inv_mul_prod (Finset.range m) lam (fun i _ => (hpos i).ne') j
      rw [Finset.card_range, Nat.cast_sub (by omega)] at hid
      have hmono : Monotone fun i => (lam i)⁻¹ := fun a b hab => inv_anti₀ (hpos _) (hanti hab)
      calc (∑ i ∈ Finset.range (j + 1), (lam i)⁻¹) * elemSym (Finset.range m) lam (j + 1)
          = ∑ T ∈ (Finset.range m).powersetCard (j + 1),
              (∑ i ∈ Finset.range (j + 1), (lam i)⁻¹) * ∏ i ∈ T, lam i := by
            rw [elemSym, Finset.mul_sum]
        _ ≤ ∑ T ∈ (Finset.range m).powersetCard (j + 1),
              (∑ i ∈ T, (lam i)⁻¹) * ∏ i ∈ T, lam i := by
            refine Finset.sum_le_sum fun T hT => ?_
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => (hpos i).le)
            have h := sum_range_card_le_sum hmono T
            rwa [(Finset.mem_powersetCard.1 hT).2] at h
        _ = ((m : ℝ) + 1 - ((j + 1 : ℕ) : ℝ)) * elemSym (Finset.range m) lam j := by
            rw [hid]
            push_cast
            ring
    have hS : harmonicTop lam (j + 1) * ∑ i ∈ Finset.range (j + 1), (lam i)⁻¹ =
        ((j + 1 : ℕ) : ℝ) + 1 - harmonicTop lam (j + 1) * (lam (j + 1))⁻¹ := by
      have h := hHsig
      rw [hsplit] at h
      linarith [h]
    have htu : lam m * (lam (j + 1))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (hpos _)).2 hlamm
    have hkm : ((j + 1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm'
    have step := lemma2_step (m := (m : ℝ)) (k := ((j + 1 : ℕ) : ℝ)) (by positivity) hkm
      (hpos m) (hlamm.trans hHge) hR hB hC ih hrec hS htu
    push_cast at step ⊢
    linarith [step]

/-- **Lemma 2.** For `n > k ≥ 1` and `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{n-1} > 0`,
`n/(n-k) · e_{k+1}(λ)/e_k(λ) ≤ H_{k+1}(λ_0, …, λ_k) + Σ_{j=k+1}^{n-1} λ_j`. -/
theorem lemma2 (lam : ℕ → ℝ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hpos : ∀ i < n, 0 < lam i) (hanti : ∀ i j, i ≤ j → j < n → lam j ≤ lam i) :
    (n : ℝ) / (n - k) *
        (elemSym (Finset.range n) lam (k + 1) / elemSym (Finset.range n) lam k) ≤
      harmonicTop lam k + ∑ j ∈ Finset.Ico (k + 1) n, lam j := by
  set lam' : ℕ → ℝ := fun i => lam (min i (n - 1)) with hlam'
  have hpos' : ∀ i, 0 < lam' i := fun i => hpos _ (by omega)
  have hanti' : Antitone lam' := fun a b hab =>
    hanti _ _ (min_le_min_right _ hab) (by omega)
  have hagree : ∀ i < n, lam' i = lam i := fun i hi => by
    simp only [hlam']
    rw [min_eq_left (by omega)]
  have he : ∀ r, elemSym (Finset.range n) lam' r = elemSym (Finset.range n) lam r := fun r =>
    Finset.sum_congr rfl fun t ht => Finset.prod_congr rfl fun i hi =>
      hagree i (Finset.mem_range.1 ((Finset.mem_powersetCard.1 ht).1 hi))
  have hH : harmonicTop lam' k = harmonicTop lam k := by
    unfold harmonicTop
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [hagree i (by have := Finset.mem_range.1 hi; omega)]
  have htail : ∑ j ∈ Finset.Ico (k + 1) n, lam' j = ∑ j ∈ Finset.Ico (k + 1) n, lam j :=
    Finset.sum_congr rfl fun i hi => hagree i (Finset.mem_Ico.1 hi).2
  have hmain := lemma2_mul_of_antitone lam' hpos' hanti' hk (by omega : k + 1 ≤ n)
  rw [he, he, hH, htail] at hmain
  have hB : 0 < elemSym (Finset.range n) lam k := by
    rw [← he]
    exact elemSym_pos _ _ (fun i _ => hpos' i) (by rw [Finset.card_range]; omega)
  have hnk : (0 : ℝ) < n - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hnk hB)]
  nlinarith [hmain]

/-! ### Lemma 1(2): diagonal entries of the inverse of a positive definite matrix -/

/-- `(A⁻¹)_{aa} ≥ (A_{aa})⁻¹` for positive definite `A`. -/
theorem inv_apply_self_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (a : ι) : (A a a)⁻¹ ≤ A⁻¹ a a := by
  have hdiag : 0 < A a a := hA.diag_pos
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have hsymm : Aᵀ = A := by
    have h := hA.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hAx : A *ᵥ (A⁻¹ *ᵥ Pi.single a 1) = Pi.single a 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hxa : (A⁻¹ *ᵥ Pi.single a 1) a = A⁻¹ a a := by
    simp [Matrix.mulVec_single]
  have hAa : (A *ᵥ Pi.single a 1) a = A a a := by
    simp [Matrix.mulVec_single]
  have hcross : (A⁻¹ *ᵥ Pi.single a 1) ⬝ᵥ (A *ᵥ Pi.single a 1) = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hAx, single_dotProduct]
    simp
  have hq := hA.posSemidef.dotProduct_mulVec_nonneg
    (A⁻¹ *ᵥ Pi.single a 1 - (A a a)⁻¹ • Pi.single a 1)
  rw [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, hAx] at hq
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    at hq
  rw [hcross] at hq
  simp only [dotProduct_single, single_dotProduct, Pi.single_eq_same, mul_one, one_mul,
    hxa, hAa] at hq
  have hc : (A a a)⁻¹ * ((A a a)⁻¹ * A a a) = (A a a)⁻¹ := by
    rw [inv_mul_cancel₀ hdiag.ne', mul_one]
  nlinarith [hq, hc]

/-- Summed form: `Σ_a (A_{aa})⁻¹ ≤ Tr(A⁻¹)` for positive definite `A`. -/
theorem sum_inv_diag_le_trace_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : ∑ a, (A a a)⁻¹ ≤ trace A⁻¹ :=
  Finset.sum_le_sum fun a _ => inv_apply_self_ge hA a

/-! ### Nyström error, `k`-DPP expectation, `y_k` and `x_k` -/

/-- The Nyström trace error `E_K(I) = Tr(K - K_{:,I} K_{I,I}⁻¹ K_{I,:})`. -/
def nystromError {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) : ℝ :=
  trace (K - K.submatrix id (Subtype.val : I → Fin n) *
    (K.submatrix (Subtype.val : I → Fin n) (Subtype.val : I → Fin n))⁻¹ * K.submatrix (Subtype.val : I → Fin n) id)

/-- The `k`-DPP (volume-sampling) expectation of `E_K(I)`, with weights `det K_{I,I}`. -/
def dppExpect {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (K.submatrix (Subtype.val : I → Fin n) (Subtype.val : I → Fin n)).det * nystromError K I) /
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (K.submatrix (Subtype.val : I → Fin n) (Subtype.val : I → Fin n)).det

/-- `y_k(λ)`: the volume-sampling value at `K = diag(λ)`. -/
def yk {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) : ℝ :=
  dppExpect (diagonal lam) k

/-- `min_{|I| = k} E_K(I)`. -/
def minError {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  sInf (nystromError K '' {I | I.card = k})

/-- `x_k(λ) = max_{V ∈ O(n)} min_{|I| = k} E_{Vᵀ diag(λ) V}(I)`. -/
def xk {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) : ℝ :=
  ⨆ V : orthogonalGroup (Fin n) ℝ,
    minError ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * diagonal lam * (V : Matrix (Fin n) (Fin n) ℝ)) k

theorem inv_diagonal_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (hd : ∀ i, d i ≠ 0) : (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) := funext fun i => mul_inv_cancel₀ (hd i)
  rw [h, Matrix.diagonal_one]

/-- `Tr(K_{:,I} K_{I,I}⁻¹ K_{I,:}) = Tr((K²)_{I,I} K_{I,I}⁻¹)`. -/
theorem trace_proj {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) :
    trace (K.submatrix id (Subtype.val : I → Fin n) *
        (K.submatrix (Subtype.val : I → Fin n) (Subtype.val : I → Fin n))⁻¹ * K.submatrix (Subtype.val : I → Fin n) id) =
      trace ((K * K).submatrix (Subtype.val : I → Fin n) (Subtype.val : I → Fin n) *
        (K.submatrix (Subtype.val : I → Fin n) (Subtype.val : I → Fin n))⁻¹) := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.submatrix_mul K K Subtype.val id Subtype.val Function.bijective_id]

theorem nystromError_diagonal {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, lam i ≠ 0)
    (I : Finset (Fin n)) : nystromError (diagonal lam) I = ∑ i ∈ Finset.univ \ I, lam i := by
  rw [nystromError, Matrix.trace_sub, trace_proj, Matrix.diagonal_mul_diagonal,
    Matrix.submatrix_diagonal _ _ Subtype.val_injective,
    Matrix.submatrix_diagonal _ _ Subtype.val_injective,
    inv_diagonal_of_ne (lam ∘ (Subtype.val : I → Fin n)) (fun i : I => hlam i),
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal]
  have h2 : ∀ i : I, lam i * lam i * (lam i)⁻¹ = lam i := fun i =>
    mul_inv_cancel_right₀ (hlam i) (lam i)
  simp only [Function.comp_apply, h2]
  rw [Finset.sum_coe_sort I lam, ← Finset.sum_sdiff (Finset.subset_univ I)]
  ring

theorem det_submatrix_diagonal {n : ℕ} (lam : Fin n → ℝ) (I : Finset (Fin n)) :
    ((diagonal lam).submatrix (Subtype.val : I → Fin n) (Subtype.val : I → Fin n)).det = ∏ i ∈ I, lam i := by
  rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
  exact Finset.prod_coe_sort I lam

/-- **Volume-sampling identity.** `y_k(λ) = (k + 1) e_{k+1}(λ) / e_k(λ)`. -/
theorem yk_eq {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, lam i ≠ 0) (k : ℕ) :
    yk lam k = (k + 1) * elemSym Finset.univ lam (k + 1) / elemSym Finset.univ lam k := by
  rw [yk, dppExpect]
  simp only [det_submatrix_diagonal, nystromError_diagonal lam hlam]
  rw [sum_prod_mul_sum_sdiff]
  rfl

/-! ### The case `k = 1` -/

theorem elemSym_one {n : ℕ} (lam : Fin n → ℝ) : elemSym Finset.univ lam 1 = ∑ i, lam i := by
  rw [elemSym, Finset.powersetCard_one, Finset.sum_map]
  simp

theorem two_mul_elemSym_two {n : ℕ} (lam : Fin n → ℝ) :
    2 * elemSym Finset.univ lam 2 = (∑ i, lam i) ^ 2 - ∑ i, lam i ^ 2 := by
  have h := sum_prod_mul_sum_sdiff (Finset.univ : Finset (Fin n)) lam 1
  rw [Finset.powersetCard_one, Finset.sum_map] at h
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton] at h
  have h2 : ∀ x : Fin n, lam x * ∑ i ∈ Finset.univ \ {x}, lam i =
      lam x * ∑ i, lam i - lam x ^ 2 := fun x => by
    have hs := Finset.sum_sdiff (f := lam) (Finset.subset_univ ({x} : Finset (Fin n)))
    rw [Finset.sum_singleton] at hs
    rw [← hs]
    ring
  simp only [h2] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  norm_num at h
  linarith [h]

theorem yk_one_eq {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    yk lam 1 = ((∑ i, lam i) ^ 2 - ∑ i, lam i ^ 2) / ∑ i, lam i := by
  rw [yk_eq lam hlam 1, elemSym_one, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num,
    show (1 + 1 : ℕ) = 2 from rfl, two_mul_elemSym_two]

/-- `E_K({j}) = Tr K - (K²)_{jj} / K_{jj}`. -/
theorem nystromError_singleton {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (j : Fin n)
    (hj : K j j ≠ 0) : nystromError K {j} = trace K - (K * K) j j / K j j := by
  have : Unique ({j} : Finset (Fin n)) :=
    ⟨⟨⟨j, Finset.mem_singleton_self j⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
  have hdef : ((default : ({j} : Finset (Fin n))) : Fin n) = j :=
    Finset.mem_singleton.1 (default : ({j} : Finset (Fin n))).2
  have hinv : (K.submatrix (Subtype.val : ({j} : Finset (Fin n)) → Fin n)
      (Subtype.val : ({j} : Finset (Fin n)) → Fin n))⁻¹ =
      Matrix.of fun _ _ => (K j j)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext x y
    rw [Subsingleton.elim x default, Subsingleton.elim y default]
    simp [Matrix.mul_apply, hdef, hj]
  rw [nystromError, Matrix.trace_sub, trace_proj, hinv]
  congr 1
  simp [Matrix.trace, Matrix.mul_apply, hdef, div_eq_mul_inv]

theorem conj_trace {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) : trace (Vᵀ * diagonal lam * V) = ∑ i, lam i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hV,
    Matrix.one_mul, Matrix.trace_diagonal]

theorem conj_mul_self {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) :
    Vᵀ * diagonal lam * V * (Vᵀ * diagonal lam * V) =
      Vᵀ * diagonal (fun i => lam i * lam i) * V := by
  have h : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hV
  calc Vᵀ * diagonal lam * V * (Vᵀ * diagonal lam * V)
      = Vᵀ * diagonal lam * (V * Vᵀ) * diagonal lam * V := by simp only [Matrix.mul_assoc]
    _ = Vᵀ * diagonal (fun i => lam i * lam i) * V := by
      rw [h, Matrix.mul_one, Matrix.mul_assoc Vᵀ (diagonal lam), Matrix.diagonal_mul_diagonal]

theorem conj_apply_self {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (j : Fin n) :
    (Vᵀ * diagonal lam * V) j j = ∑ i, lam i * V i j ^ 2 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

theorem conj_apply_self_pos {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (j : Fin n) :
    0 < (Vᵀ * diagonal lam * V) j j := by
  rw [conj_apply_self]
  have hcol : ∑ i, V i j ^ 2 = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hV) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    calc ∑ i, V i j ^ 2 = ∑ i, Vᵀ j i * V i j :=
          Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, sq]
      _ = 1 := h
  obtain ⟨i, hi⟩ : ∃ i, V i j ≠ 0 := by
    by_contra hcon
    have h0 : ∀ i, V i j = 0 := fun i => by_contra fun hi => hcon ⟨i, hi⟩
    simp [h0] at hcol
  exact Finset.sum_pos' (fun l _ => mul_nonneg (hlam l).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _,
      mul_pos (hlam i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩

/-- `Σ_j K_{jj} E_K({j}) = e_1(λ)² - Σ_i λ_i² = 2 e_2(λ)` for `K = Vᵀ diag(λ) V`. -/
theorem sum_diag_mul_nystromError_singleton {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∑ j, (Vᵀ * diagonal lam * V) j j * nystromError (Vᵀ * diagonal lam * V) {j} =
      (∑ i, lam i) ^ 2 - ∑ i, lam i ^ 2 := by
  obtain ⟨K, hK⟩ : ∃ K, K = Vᵀ * diagonal lam * V := ⟨_, rfl⟩
  rw [← hK]
  have h1 : ∀ j, K j j * nystromError K {j} = K j j * trace K - (K * K) j j := fun j => by
    have hne : K j j ≠ 0 := by rw [hK]; exact (conj_apply_self_pos hV hlam j).ne'
    rw [nystromError_singleton K j hne, mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hne]
  have htr : trace K = ∑ i, lam i := by rw [hK]; exact conj_trace hV lam
  have htr2 : ∑ j, (K * K) j j = ∑ i, lam i ^ 2 := by
    have h := conj_trace hV (fun i => lam i * lam i)
    rw [← conj_mul_self hV lam, ← hK] at h
    calc ∑ j, (K * K) j j = trace (K * K) := rfl
      _ = ∑ i, lam i ^ 2 := by rw [h]; exact Finset.sum_congr rfl fun i _ => (sq (lam i)).symm
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, ← Finset.sum_mul, htr2]
  have htr' : ∑ j, K j j = ∑ i, lam i := htr
  rw [htr', htr]
  ring

theorem minError_le {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} {I : Finset (Fin n)}
    (hI : I.card = k) : minError K k ≤ nystromError K I :=
  csInf_le (Set.Finite.bddBelow (Set.Finite.image _ (Set.toFinite _))) ⟨I, hI, rfl⟩

/-- For every `V ∈ O(n)`, `min_j E_{Vᵀ diag(λ) V}({j}) ≤ y_1(λ)`. -/
theorem minError_conj_one_le {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    minError (Vᵀ * diagonal lam * V) 1 ≤ yk lam 1 := by
  have hw := sum_diag_mul_nystromError_singleton hV hlam
  obtain ⟨K, hK⟩ : ∃ K, K = Vᵀ * diagonal lam * V := ⟨_, rfl⟩
  rw [← hK] at hw ⊢
  have hdpos : ∀ j, 0 < K j j := fun j => by rw [hK]; exact conj_apply_self_pos hV hlam j
  have hmin : ∀ j, minError K 1 ≤ nystromError K {j} := fun j =>
    minError_le K (Finset.card_singleton j)
  have htr : ∑ j, K j j = ∑ i, lam i := by
    have h : trace K = ∑ i, lam i := by rw [hK]; exact conj_trace hV lam
    exact h
  have hS : 0 < ∑ i, lam i := Finset.sum_pos (fun i _ => hlam i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hle : (∑ i, lam i) * minError K 1 ≤ (∑ i, lam i) ^ 2 - ∑ i, lam i ^ 2 := by
    rw [← hw, ← htr, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmin j) (hdpos j).le
  rw [yk_one_eq (fun i => (hlam i).ne'), le_div_iff₀ hS]
  linarith

/-- `x_1(λ) ≤ y_1(λ)`. -/
theorem xk_one_le_yk_one {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    xk lam 1 ≤ yk lam 1 := by
  have : Nonempty (orthogonalGroup (Fin n) ℝ) := ⟨1⟩
  exact ciSup_le fun V => minError_conj_one_le hn V.2 hlam

/-- `x_1(λ) = y_1(λ)`, given a Schur–Horn witness: an orthogonal `V` for which
`Vᵀ diag(μ) V` has zero diagonal, `μ_i = λ_i² - (Σ λ_l²/Σ λ_l) λ_i`. -/
theorem xk_one_eq_yk_one_of_witness {n : ℕ} (hn : 0 < n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i)
    (hSH : ∃ V ∈ orthogonalGroup (Fin n) ℝ, ∀ j,
      (Vᵀ * diagonal (fun i => lam i ^ 2 - (∑ l, lam l ^ 2) / (∑ l, lam l) * lam i) * V) j j
        = 0) :
    xk lam 1 = yk lam 1 := by
  obtain ⟨V, hV, hdiag⟩ := hSH
  refine le_antisymm (xk_one_le_yk_one hn hlam) ?_
  have hS : 0 < ∑ i, lam i := Finset.sum_pos (fun i _ => hlam i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hjj : ∀ j, (Vᵀ * diagonal lam * V * (Vᵀ * diagonal lam * V)) j j =
      (∑ l, lam l ^ 2) / (∑ l, lam l) * (Vᵀ * diagonal lam * V) j j := by
    intro j
    have h := hdiag j
    rw [conj_apply_self] at h
    rw [conj_mul_self hV, conj_apply_self, conj_apply_self, Finset.mul_sum, ← sub_eq_zero,
      ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    ring
  have hS0 : (∑ i, lam i) ≠ 0 := hS.ne'
  have hE : ∀ j, nystromError (Vᵀ * diagonal lam * V) {j} = yk lam 1 := by
    intro j
    have hne := (conj_apply_self_pos hV hlam j).ne'
    rw [nystromError_singleton _ j hne, hjj j, mul_div_cancel_right₀ _ hne, conj_trace hV lam,
      yk_one_eq (fun i => (hlam i).ne'), eq_div_iff hS0, sub_mul, div_mul_cancel₀ _ hS0]
    ring
  have hmin : yk lam 1 ≤ minError (Vᵀ * diagonal lam * V) 1 := by
    refine le_csInf ⟨_, {⟨0, hn⟩}, Finset.card_singleton _, rfl⟩ ?_
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hI
    rw [hE j]
  have hbdd : BddAbove (Set.range fun W : orthogonalGroup (Fin n) ℝ =>
      minError ((W : Matrix (Fin n) (Fin n) ℝ)ᵀ * diagonal lam * (W : Matrix (Fin n) (Fin n) ℝ)) 1) := by
    refine ⟨yk lam 1, ?_⟩
    rintro _ ⟨W, rfl⟩
    exact minError_conj_one_le hn W.2 hlam
  exact hmin.trans (le_ciSup hbdd ⟨V, hV⟩)

/-! ### Theorem 3(a): the Johnson-graph Rayleigh quotient for `k = 2` -/

/-- Squared `2 × 2` minors `w_{ij} = det(u_i, u_j)²` of the rows `u_i = (x_i, y_i)`. -/
def pairWeight {ι : Type*} (x y : ι → ℝ) (i j : ι) : ℝ := (x i * y j - y i * x j) ^ 2

theorem sum_pairWeight {ι : Type*} [Fintype ι] (x y : ι → ℝ) (i : ι) :
    ∑ j, pairWeight x y i j = x i ^ 2 * ∑ j, y j ^ 2 - 2 * (x i * y i) * ∑ j, x j * y j +
      y i ^ 2 * ∑ j, x j ^ 2 := by
  have h : ∀ j, pairWeight x y i j =
      x i ^ 2 * y j ^ 2 - 2 * (x i * y i) * (x j * y j) + y i ^ 2 * x j ^ 2 :=
    fun j => by unfold pairWeight; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem sum_sum_pairWeight_sq {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ∑ i, ∑ j, pairWeight x y i j ^ 2 =
      2 * (∑ i, x i ^ 4) * (∑ i, y i ^ 4) + 6 * (∑ i, x i ^ 2 * y i ^ 2) ^ 2 -
        8 * (∑ i, x i ^ 3 * y i) * (∑ i, x i * y i ^ 3) := by
  have h : ∀ i j, pairWeight x y i j ^ 2 =
      x i ^ 4 * y j ^ 4 + y i ^ 4 * x j ^ 4 + 6 * (x i ^ 2 * y i ^ 2) * (x j ^ 2 * y j ^ 2) -
        4 * (x i ^ 3 * y i) * (x j * y j ^ 3) - 4 * (x i * y i ^ 3) * (x j ^ 3 * y j) :=
    fun i j => by unfold pairWeight; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- Bessel's inequality for `𝟙` against two orthogonal vectors `p, q`, in multiplied form. -/
theorem bessel_two {ι : Type*} [Fintype ι] (p q : ι → ℝ) (horth : ∑ i, p i * q i = 0) :
    (∑ i, q i ^ 2) * (∑ i, p i) ^ 2 + (∑ i, p i ^ 2) * (∑ i, q i) ^ 2 ≤
      (Fintype.card ι : ℝ) * (∑ i, p i ^ 2) * (∑ i, q i ^ 2) := by
  have hexp : ∀ r s : ℝ, ∑ i, (1 - r * p i - s * q i) ^ 2 =
      (Fintype.card ι : ℝ) - 2 * r * ∑ i, p i - 2 * s * ∑ i, q i + r ^ 2 * ∑ i, p i ^ 2 +
        s ^ 2 * ∑ i, q i ^ 2 + 2 * r * s * ∑ i, p i * q i := by
    intro r s
    have h : ∀ i, (1 - r * p i - s * q i) ^ 2 = 1 - 2 * r * p i - 2 * s * q i +
        r ^ 2 * p i ^ 2 + s ^ 2 * q i ^ 2 + 2 * r * s * (p i * q i) := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hP0 : 0 ≤ ∑ i, p i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ0 : 0 ≤ ∑ i, q i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : ∀ v : ι → ℝ, (∑ i, v i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, v i ^ 2 := fun v => by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) v
  rcases hP0.eq_or_lt with hP | hP
  · have ha : (∑ i, p i) ^ 2 ≤ 0 := by have := hcs p; rw [← hP, mul_zero] at this; exact this
    rw [← hP]
    nlinarith [mul_le_mul_of_nonneg_left ha hQ0]
  rcases hQ0.eq_or_lt with hQ | hQ
  · have hb : (∑ i, q i) ^ 2 ≤ 0 := by have := hcs q; rw [← hQ, mul_zero] at this; exact this
    rw [← hQ]
    nlinarith [mul_le_mul_of_nonneg_left hb hP0]
  have h := hexp ((∑ i, p i) / ∑ i, p i ^ 2) ((∑ i, q i) / ∑ i, q i ^ 2)
  rw [horth, mul_zero, add_zero] at h
  have hz : 0 ≤ ∑ i, (1 - (∑ i, p i) / (∑ i, p i ^ 2) * p i -
      (∑ i, q i) / (∑ i, q i ^ 2) * q i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [h] at hz
  have hval : (Fintype.card ι : ℝ) - 2 * ((∑ i, p i) / ∑ i, p i ^ 2) * ∑ i, p i -
      2 * ((∑ i, q i) / ∑ i, q i ^ 2) * ∑ i, q i +
      ((∑ i, p i) / ∑ i, p i ^ 2) ^ 2 * ∑ i, p i ^ 2 +
      ((∑ i, q i) / ∑ i, q i ^ 2) ^ 2 * ∑ i, q i ^ 2 =
      ((Fintype.card ι : ℝ) * (∑ i, p i ^ 2) * (∑ i, q i ^ 2) -
        (∑ i, q i ^ 2) * (∑ i, p i) ^ 2 - (∑ i, p i ^ 2) * (∑ i, q i) ^ 2) /
        ((∑ i, p i ^ 2) * ∑ i, q i ^ 2) := by
    field_simp
    ring
  rw [hval] at hz
  have hnum := mul_nonneg hz (mul_pos hP hQ).le
  rw [div_mul_cancel₀ _ (mul_pos hP hQ).ne'] at hnum
  linarith

/-- The scalar inequality behind Theorem 3(a): with `P = 2α + 2β`, `Q = 2α - 2β`,
Bessel's and Cauchy–Schwarz' inequalities give `Σ D_i² ≤ m(α + β)² ≤ (2/3) m W`. -/
theorem rayleigh_two_real {α β μ₁ μ₂ m : ℝ} (hβ0 : 0 ≤ β) (hm0 : 0 ≤ m)
    (hQ0 : 0 ≤ 2 * α - 2 * β)
    (hB : (2 * α - 2 * β) * (μ₁ + μ₂) ^ 2 + (2 * α + 2 * β) * (μ₁ - μ₂) ^ 2 ≤
      m * (2 * α + 2 * β) * (2 * α - 2 * β))
    (hcs : (μ₁ + μ₂) ^ 2 ≤ m * (2 * α + 2 * β)) (c : ℝ) :
    μ₂ ^ 2 * α + 2 * μ₁ * μ₂ * β + μ₁ ^ 2 * α - (2 * α * α + 6 * β ^ 2 - 8 * c * -c) ≤
      (4 / 3 * m - 2) * ((2 * α * α + 6 * β ^ 2 - 8 * c * -c) / 2) := by
  have hP0 : 0 ≤ 2 * α + 2 * β := by linarith
  have hkey : (2 * α + 2 * β) * (μ₁ + μ₂) ^ 2 + (2 * α - 2 * β) * (μ₁ - μ₂) ^ 2 ≤
      m * (2 * α + 2 * β) ^ 2 := by
    rcases hQ0.eq_or_lt with hQ | hQ
    · rw [← hQ, zero_mul, add_zero, sq (2 * α + 2 * β), ← mul_assoc]
      have h := mul_le_mul_of_nonneg_left hcs hP0
      linarith
    · have hPQ : (2 * α - 2 * β) ^ 2 ≤ (2 * α + 2 * β) ^ 2 := by
        have e : (2 * α + 2 * β) ^ 2 - (2 * α - 2 * β) ^ 2 = 16 * (α * β) := by ring
        have : 0 ≤ α * β := mul_nonneg (by linarith) hβ0
        linarith
      have h2 := mul_le_mul_of_nonneg_left hB hP0
      have h3 := mul_le_mul_of_nonneg_right hPQ (sq_nonneg (μ₁ - μ₂))
      have h1 : (2 * α - 2 * β) * ((2 * α + 2 * β) * (μ₁ + μ₂) ^ 2 +
          (2 * α - 2 * β) * (μ₁ - μ₂) ^ 2) ≤
          (2 * α - 2 * β) * (m * (2 * α + 2 * β) ^ 2) := by
        calc (2 * α - 2 * β) * ((2 * α + 2 * β) * (μ₁ + μ₂) ^ 2 +
              (2 * α - 2 * β) * (μ₁ - μ₂) ^ 2)
            = (2 * α + 2 * β) * ((2 * α - 2 * β) * (μ₁ + μ₂) ^ 2 +
                (2 * α + 2 * β) * (μ₁ - μ₂) ^ 2) -
              ((2 * α + 2 * β) ^ 2 * (μ₁ - μ₂) ^ 2 - (2 * α - 2 * β) ^ 2 * (μ₁ - μ₂) ^ 2) := by
              ring
          _ ≤ (2 * α + 2 * β) * (m * (2 * α + 2 * β) * (2 * α - 2 * β)) - 0 :=
              sub_le_sub h2 (sub_nonneg.2 h3)
          _ = (2 * α - 2 * β) * (m * (2 * α + 2 * β) ^ 2) := by ring
      exact le_of_mul_le_mul_left h1 hQ
  have hαβ : (α + β) ^ 2 ≤ 4 / 3 * (α ^ 2 + 3 * β ^ 2) := by
    have e : 4 / 3 * (α ^ 2 + 3 * β ^ 2) - (α + β) ^ 2 = (α - 3 * β) ^ 2 / 3 := by ring
    have : 0 ≤ (α - 3 * β) ^ 2 / 3 := by positivity
    linarith
  have f1 : m * (α + β) ^ 2 ≤ m * (4 / 3 * (α ^ 2 + 3 * β ^ 2)) :=
    mul_le_mul_of_nonneg_left hαβ hm0
  have f2 : m * (4 / 3 * (α ^ 2 + 3 * β ^ 2)) ≤
      m * (2 / 3 * (2 * α * α + 6 * β ^ 2 - 8 * c * -c)) := by
    refine mul_le_mul_of_nonneg_left ?_ hm0
    have e : 2 / 3 * (2 * α * α + 6 * β ^ 2 - 8 * c * -c) - 4 / 3 * (α ^ 2 + 3 * β ^ 2) =
        16 / 3 * c ^ 2 := by ring
    have : 0 ≤ 16 / 3 * c ^ 2 := by positivity
    linarith
  have e1 : (2 * α + 2 * β) * (μ₁ + μ₂) ^ 2 + (2 * α - 2 * β) * (μ₁ - μ₂) ^ 2 =
      4 * (μ₂ ^ 2 * α + 2 * μ₁ * μ₂ * β + μ₁ ^ 2 * α) := by ring
  have e2 : m * (2 * α + 2 * β) ^ 2 = 4 * (m * (α + β) ^ 2) := by ring
  have e3 : (4 / 3 * m - 2) * ((2 * α * α + 6 * β ^ 2 - 8 * c * -c) / 2) =
      m * (2 / 3 * (2 * α * α + 6 * β ^ 2 - 8 * c * -c)) -
        (2 * α * α + 6 * β ^ 2 - 8 * c * -c) := by ring
  rw [e3]
  linarith

/-- **Core of Theorem 3(a).** Let `u_i = (x_i, y_i)` satisfy `Σ x_i y_i = 0` and the quartic
isotropy `Σ ‖u_i‖² u_i u_iᵀ = c I₂` (the normal form reached by the `GL₂` normalization). With
`w_{ij} = det(u_i, u_j)²`, the Johnson-graph quadratic form
`w^T A_{J(m,2)} w = Σ_i (Σ_j w_{ij})² - Σ_{i,j} w_{ij}²` is at most `(4m/3 - 2) ‖w‖²`, where
`‖w‖² = Σ_{i,j} w_{ij}² / 2` (sums over ordered pairs). -/
theorem johnson_two_rayleigh {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hxy : ∑ i, x i * y i = 0)
    (hdiag : ∑ i, (x i ^ 2 + y i ^ 2) * x i ^ 2 = ∑ i, (x i ^ 2 + y i ^ 2) * y i ^ 2)
    (hoff : ∑ i, (x i ^ 2 + y i ^ 2) * (x i * y i) = 0) :
    ∑ i, (∑ j, pairWeight x y i j) ^ 2 - ∑ i, ∑ j, pairWeight x y i j ^ 2 ≤
      (4 / 3 * Fintype.card ι - 2) * ((∑ i, ∑ j, pairWeight x y i j ^ 2) / 2) := by
  have e1 : ∑ i, (x i ^ 2 + y i ^ 2) * x i ^ 2 = ∑ i, x i ^ 4 + ∑ i, x i ^ 2 * y i ^ 2 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (x i ^ 2 + y i ^ 2) * y i ^ 2 = ∑ i, x i ^ 2 * y i ^ 2 + ∑ i, y i ^ 4 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, (x i ^ 2 + y i ^ 2) * (x i * y i) = ∑ i, x i ^ 3 * y i + ∑ i, x i * y i ^ 3 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hα : ∑ i, y i ^ 4 = ∑ i, x i ^ 4 := by linarith
  have hc : ∑ i, x i * y i ^ 3 = -∑ i, x i ^ 3 * y i := by linarith
  have hW := sum_sum_pairWeight_sq x y
  rw [hα, hc] at hW
  have hrow : ∀ i, ∑ j, pairWeight x y i j = x i ^ 2 * ∑ j, y j ^ 2 + y i ^ 2 * ∑ j, x j ^ 2 :=
    fun i => by rw [sum_pairWeight, hxy]; ring
  simp only [hrow]
  have hD : ∑ i, (x i ^ 2 * ∑ j, y j ^ 2 + y i ^ 2 * ∑ j, x j ^ 2) ^ 2 =
      (∑ j, y j ^ 2) ^ 2 * ∑ i, x i ^ 4 +
        2 * (∑ j, x j ^ 2) * (∑ j, y j ^ 2) * ∑ i, x i ^ 2 * y i ^ 2 +
        (∑ j, x j ^ 2) ^ 2 * ∑ i, y i ^ 4 := by
    have h : ∀ i, (x i ^ 2 * ∑ j, y j ^ 2 + y i ^ 2 * ∑ j, x j ^ 2) ^ 2 =
        (∑ j, y j ^ 2) ^ 2 * x i ^ 4 +
          2 * (∑ j, x j ^ 2) * (∑ j, y j ^ 2) * (x i ^ 2 * y i ^ 2) +
          (∑ j, x j ^ 2) ^ 2 * y i ^ 4 := fun i => by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hD, hα, hW]
  have horth : ∑ i, (x i ^ 2 + y i ^ 2) * (x i ^ 2 - y i ^ 2) = 0 := by
    have : ∑ i, (x i ^ 2 + y i ^ 2) * (x i ^ 2 - y i ^ 2) = ∑ i, x i ^ 4 - ∑ i, y i ^ 4 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hα, sub_self]
  have hB : (∑ i, (x i ^ 2 - y i ^ 2) ^ 2) * (∑ i, (x i ^ 2 + y i ^ 2)) ^ 2 +
      (∑ i, (x i ^ 2 + y i ^ 2) ^ 2) * (∑ i, (x i ^ 2 - y i ^ 2)) ^ 2 ≤
      (Fintype.card ι : ℝ) * (∑ i, (x i ^ 2 + y i ^ 2) ^ 2) * (∑ i, (x i ^ 2 - y i ^ 2) ^ 2) :=
    bessel_two (fun i => x i ^ 2 + y i ^ 2) (fun i => x i ^ 2 - y i ^ 2) horth
  have hcs : (∑ i, (x i ^ 2 + y i ^ 2)) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, (x i ^ 2 + y i ^ 2) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
      (fun i => x i ^ 2 + y i ^ 2)
  have sp : ∑ i, (x i ^ 2 + y i ^ 2) = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 := by
    rw [Finset.sum_add_distrib]
  have sq' : ∑ i, (x i ^ 2 - y i ^ 2) = ∑ i, x i ^ 2 - ∑ i, y i ^ 2 := by
    rw [Finset.sum_sub_distrib]
  have sp2 : ∑ i, (x i ^ 2 + y i ^ 2) ^ 2 = 2 * ∑ i, x i ^ 4 + 2 * ∑ i, x i ^ 2 * y i ^ 2 := by
    have : ∑ i, (x i ^ 2 + y i ^ 2) ^ 2 =
        ∑ i, x i ^ 4 + 2 * ∑ i, x i ^ 2 * y i ^ 2 + ∑ i, y i ^ 4 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hα]; ring
  have sq2 : ∑ i, (x i ^ 2 - y i ^ 2) ^ 2 = 2 * ∑ i, x i ^ 4 - 2 * ∑ i, x i ^ 2 * y i ^ 2 := by
    have : ∑ i, (x i ^ 2 - y i ^ 2) ^ 2 =
        ∑ i, x i ^ 4 - 2 * ∑ i, x i ^ 2 * y i ^ 2 + ∑ i, y i ^ 4 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hα]; ring
  rw [sp, sq', sp2, sq2] at hB
  rw [sp, sp2] at hcs
  have hβ0 : 0 ≤ ∑ i, x i ^ 2 * y i ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hQ0 : 0 ≤ 2 * ∑ i, x i ^ 4 - 2 * ∑ i, x i ^ 2 * y i ^ 2 := by
    rw [← sq2]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hfin := rayleigh_two_real hβ0 hm0 hQ0 hB hcs (∑ i, x i ^ 3 * y i)
  linarith [hfin]

/-! ### Theorem 4(2): ratio arithmetic -/

/-- **Theorem 4(2), arithmetic part.** If `G ≤ (2/3) k (n-k) + (1/3) min(k, n-k)` (the bound of
Theorem 3(b)), then `((n-k) + G)/((k+1)(n-k))` is at most
`2/3 + 1/(3(k+1)) + min(k,n-k)/(3(k+1)(n-k)) ≤ 2/3 + 2/(3(k+1)) ≤ 8/9`. -/
theorem spiked_ratio_bound {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) {G : ℝ}
    (hG : G ≤ 2 / 3 * k * (n - k) + 1 / 3 * min (k : ℝ) (n - k)) :
    ((n - k : ℝ) + G) / ((k + 1) * (n - k)) ≤
        2 / 3 + 1 / (3 * (k + 1)) + min (k : ℝ) (n - k) / (3 * (k + 1) * (n - k)) ∧
      2 / 3 + 1 / (3 * (k + 1)) + min (k : ℝ) (n - k) / (3 * (k + 1) * (n - k)) ≤
        2 / 3 + 2 / (3 * (k + 1)) ∧
      2 / 3 + 2 / (3 * ((k : ℝ) + 1)) ≤ 8 / 9 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : (2 : ℝ) ≤ n - k := by
    have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
    push_cast at this
    linarith
  have hmin : min (k : ℝ) (n - k) ≤ n - k := min_le_right _ _
  have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith
  have hb0 : (n : ℝ) - k ≠ 0 := by linarith
  have hden : 0 < 3 * ((k : ℝ) + 1) * (n - k) := by
    have : 0 < (k : ℝ) + 1 := by linarith
    have : 0 < (n : ℝ) - k := by linarith
    positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : 2 / 3 + 1 / (3 * ((k : ℝ) + 1)) + min (k : ℝ) (n - k) / (3 * (k + 1) * (n - k)) -
        ((n - k : ℝ) + G) / ((k + 1) * (n - k)) =
        (2 * k * (n - k) + min (k : ℝ) (n - k) - 3 * G) / (3 * (k + 1) * (n - k)) := by
      field_simp
      ring
    have : 0 ≤ (2 * k * (n - k) + min (k : ℝ) (n - k) - 3 * G) / (3 * (k + 1) * (n - k)) :=
      div_nonneg (by linarith) hden.le
    linarith
  · have e : 2 / 3 + 2 / (3 * ((k : ℝ) + 1)) -
        (2 / 3 + 1 / (3 * (k + 1)) + min (k : ℝ) (n - k) / (3 * (k + 1) * (n - k))) =
        ((n - k) - min (k : ℝ) (n - k)) / (3 * (k + 1) * (n - k)) := by
      field_simp
      ring
    have : 0 ≤ ((n - k) - min (k : ℝ) (n - k)) / (3 * (k + 1) * (n - k)) :=
      div_nonneg (by linarith) hden.le
    linarith
  · have : 2 / (3 * ((k : ℝ) + 1)) ≤ 2 / 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith

/-! ### The Stiefel minimax constant and `F(4, 2) = 3 + √5` -/

/-- The real Stiefel set `V_{n,k} = {U ∈ ℝ^{n×k} : Uᵀ U = I_k}`. -/
def stiefel (n k : ℕ) : Set (Matrix (Fin n) (Fin k) ℝ) := {U | Uᵀ * U = 1}

/-- `‖A⁻¹‖_F²`. -/
def invFrobSq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : ℝ := ∑ a, ∑ b, A⁻¹ a b ^ 2

/-- `min_{|I| = k} ‖U_I⁻¹‖_F²`: `I` is the image of a strictly increasing `f : Fin k → Fin n`,
`U_I` the corresponding row submatrix, and singular `U_I` (value `+∞`) are excluded. -/
def minInvFrob {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  sInf {r | ∃ f : Fin k → Fin n, StrictMono f ∧ (U.submatrix f id).det ≠ 0 ∧
    r = invFrobSq (U.submatrix f id)}

/-- The Stiefel minimax constant `F(n, k) = max_{U ∈ V_{n,k}} min_{|I| = k} ‖U_I⁻¹‖_F²`. -/
def stiefelConst (n k : ℕ) : ℝ := sSup (minInvFrob '' stiefel n k)

theorem invFrobSq_nonneg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ invFrobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem invFrobSq_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    invFrobSq A = (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) / A.det ^ 2 := by
  rw [invFrobSq, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  simp [Fin.sum_univ_two, Matrix.smul_apply]
  ring

theorem strictMono_pair {n : ℕ} {i j : Fin n} (hij : i < j) : StrictMono ![i, j] :=
  Fin.strictMono_iff_lt_succ.2 fun t => by fin_cases t; simpa using hij

theorem det_submatrix_pair {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n) :
    (U.submatrix ![i, j] id).det = U i 0 * U j 1 - U i 1 * U j 0 := by
  rw [Matrix.det_fin_two]
  simp

theorem invFrobSq_pair {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℝ) (i j : Fin n) :
    invFrobSq (U.submatrix ![i, j] id) =
      (U i 0 ^ 2 + U i 1 ^ 2 + U j 0 ^ 2 + U j 1 ^ 2) / (U i 0 * U j 1 - U i 1 * U j 0) ^ 2 := by
  rw [invFrobSq_fin_two, det_submatrix_pair]
  simp

theorem minInvFrob_le {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℝ) {f : Fin k → Fin n}
    (hf : StrictMono f) (hdet : (U.submatrix f id).det ≠ 0) :
    minInvFrob U ≤ invFrobSq (U.submatrix f id) :=
  csInf_le ⟨0, by rintro r ⟨g, -, -, rfl⟩; exact invFrobSq_nonneg _⟩ ⟨f, hf, hdet, rfl⟩

theorem pair_lt_of_lt_minInvFrob {n : ℕ} (U : Matrix (Fin n) (Fin 2) ℝ) {i j : Fin n}
    (hij : i < j) {c : ℝ} (hc : c < minInvFrob U) (hd : U i 0 * U j 1 - U i 1 * U j 0 ≠ 0) :
    c * (U i 0 * U j 1 - U i 1 * U j 0) ^ 2 < U i 0 ^ 2 + U i 1 ^ 2 + U j 0 ^ 2 + U j 1 ^ 2 := by
  have hdet : (U.submatrix ![i, j] id).det ≠ 0 := by rwa [det_submatrix_pair]
  have hle := minInvFrob_le U (strictMono_pair hij) hdet
  rw [invFrobSq_pair] at hle
  have hpos : 0 < (U i 0 * U j 1 - U i 1 * U j 0) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
  exact (lt_div_iff₀ hpos).1 (hc.trans_le hle)

/-- `q(x) = (1 - x)((2 + t)x - 1)`, with `t = √5` in use. -/
def octQ (t x : ℝ) : ℝ := (1 - x) * ((2 + t) * x - 1)

/-- The octahedron estimate: on `J(4, 2)` with antipodal pairs `{a, b}, {c, d}, {e, f}` and total
weight `1`, if every positive vertex `v` in a pair of weight `x` has neighbour sum
`1 - x > (1 + √5) v`, then `ef < ab + cd`. -/
theorem octahedron_core {a b c d e f : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hd0 : 0 ≤ d) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (hsum : a + b + c + d + e + f = 1)
    (ha : 0 < a → (1 + Real.sqrt 5) * a < 1 - (a + b))
    (hb : 0 < b → (1 + Real.sqrt 5) * b < 1 - (a + b))
    (hc : 0 < c → (1 + Real.sqrt 5) * c < 1 - (c + d))
    (hd : 0 < d → (1 + Real.sqrt 5) * d < 1 - (c + d))
    (he : 0 < e → (1 + Real.sqrt 5) * e < 1 - (e + f))
    (hf : 0 < f → (1 + Real.sqrt 5) * f < 1 - (e + f)) :
    e * f < a * b + c * d := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt 5 := ⟨_, rfl⟩
  rw [← ht] at ha hb hc hd he hf
  have ht2 : t ^ 2 = 5 := by rw [ht]; exact Real.sq_sqrt (by norm_num)
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg 5
  have htlo : 2 < t := by nlinarith
  have hthi : t < 3 := by nlinarith
  have weak : ∀ v x : ℝ, 0 ≤ v → x ≤ 1 → (0 < v → (1 + t) * v < 1 - x) →
      (1 + t) * v ≤ 1 - x := by
    intro v x hv hx h
    rcases hv.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · exact (h h0).le
  have ha' := weak a (a + b) ha0 (by linarith) ha
  have hb' := weak b (a + b) hb0 (by linarith) hb
  have hc' := weak c (c + d) hc0 (by linarith) hc
  have hd' := weak d (c + d) hd0 (by linarith) hd
  have he' := weak e (e + f) he0 (by linarith) he
  have hf' := weak f (e + f) hf0 (by linarith) hf
  have hpair : ∀ x : ℝ, (3 + t) * x ≤ 2 → x ≤ (3 - t) / 2 := by
    intro x hx
    by_contra hcon
    replace hcon := lt_of_not_ge hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (by linarith : (0 : ℝ) < 3 + t)]
  have hx1 : a + b ≤ (3 - t) / 2 := hpair _ (by linarith)
  have hx2 : c + d ≤ (3 - t) / 2 := hpair _ (by linarith)
  have hx3 : e + f ≤ (3 - t) / 2 := hpair _ (by linarith)
  have hhi : 0 < (3 - t) / 2 := by linarith
  have hef : e * f < ((3 - t) / 2) ^ 2 / 4 := by
    rcases he0.eq_or_lt with h0 | h0
    · rw [← h0]; nlinarith [mul_pos hhi hhi]
    rcases hf0.eq_or_lt with h1 | h1
    · rw [← h1]; nlinarith [mul_pos hhi hhi]
    have hx3' : e + f < (3 - t) / 2 := by
      have h1' := he h0
      have h2' := hf h1
      by_contra hcon
      replace hcon := le_of_not_gt hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℝ) ≤ 3 + t)]
    nlinarith [sq_nonneg (e - f), mul_lt_mul'' hx3' hx3' (by linarith) (by linarith)]
  have q1 : (1 + t) ^ 2 * (a * b) - octQ t (a + b) =
      (1 - (a + b) - (1 + t) * a) * (1 - (a + b) - (1 + t) * b) := by unfold octQ; ring
  have q2 : (1 + t) ^ 2 * (c * d) - octQ t (c + d) =
      (1 - (c + d) - (1 + t) * c) * (1 - (c + d) - (1 + t) * d) := by unfold octQ; ring
  have q3 : octQ t (a + b) + octQ t (c + d) - octQ t ((3 - t) / 2) -
      octQ t (a + b + (c + d) - (3 - t) / 2) =
      2 * (2 + t) * ((3 - t) / 2 - (a + b)) * ((3 - t) / 2 - (c + d)) := by unfold octQ; ring
  have q4 : 0 ≤ octQ t (a + b + (c + d) - (3 - t) / 2) := by
    unfold octQ
    apply mul_nonneg
    · linarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 + t)
        (by linarith : (0 : ℝ) ≤ (3 - t) / 2 - (e + f))]
  have q5 : octQ t ((3 - t) / 2) = (1 - (3 - t) / 2) ^ 2 := by
    unfold octQ; linear_combination (-(1 - (3 - t) / 2) / 2) * ht2
  have q6 : (1 + t) ^ 2 * (((3 - t) / 2) ^ 2 / 4) = (1 - (3 - t) / 2) ^ 2 := by
    linear_combination (-(1 + 4 * t - t ^ 2) / 16) * ht2
  have hq1 : 0 ≤ (1 - (a + b) - (1 + t) * a) * (1 - (a + b) - (1 + t) * b) :=
    mul_nonneg (by linarith) (by linarith)
  have hq2 : 0 ≤ (1 - (c + d) - (1 + t) * c) * (1 - (c + d) - (1 + t) * d) :=
    mul_nonneg (by linarith) (by linarith)
  have hq3 : 0 ≤ 2 * (2 + t) * ((3 - t) / 2 - (a + b)) * ((3 - t) / 2 - (c + d)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have key : (1 + t) ^ 2 * (a * b + c * d - ((3 - t) / 2) ^ 2 / 4) =
      ((1 + t) ^ 2 * (a * b) - octQ t (a + b)) + ((1 + t) ^ 2 * (c * d) - octQ t (c + d)) +
        (octQ t (a + b) + octQ t (c + d) - octQ t ((3 - t) / 2) -
          octQ t (a + b + (c + d) - (3 - t) / 2)) +
        octQ t (a + b + (c + d) - (3 - t) / 2) + (octQ t ((3 - t) / 2) - (1 - (3 - t) / 2) ^ 2) +
        ((1 - (3 - t) / 2) ^ 2 - (1 + t) ^ 2 * (((3 - t) / 2) ^ 2 / 4)) := by ring
  have hkey : 0 ≤ (1 + t) ^ 2 * (a * b + c * d - ((3 - t) / 2) ^ 2 / 4) := by
    rw [key, q1, q2, q3, q5, q6]
    linarith
  have hlow := (mul_nonneg_iff_of_pos_left (pow_pos (by linarith : (0 : ℝ) < 1 + t) 2)).1 hkey
  linarith

/-- The upper bound for `F(4, 2)` in coordinates: if `U ∈ V_{4,2}` has rows `(x_i, y_i)` and every
nonsingular pair `{i, j}` has `‖U_{ij}⁻¹‖_F² > 3 + √5`, a contradiction follows. -/
theorem octahedron_upper (x0 x1 x2 x3 y0 y1 y2 y3 : ℝ)
    (hX : x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 = 1)
    (hY : y0 * y0 + y1 * y1 + y2 * y2 + y3 * y3 = 1)
    (hZ : x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 = 0)
    (h01 : x0 * y1 - y0 * x1 ≠ 0 →
      (3 + Real.sqrt 5) * (x0 * y1 - y0 * x1) ^ 2 < x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2)
    (h02 : x0 * y2 - y0 * x2 ≠ 0 →
      (3 + Real.sqrt 5) * (x0 * y2 - y0 * x2) ^ 2 < x0 ^ 2 + y0 ^ 2 + x2 ^ 2 + y2 ^ 2)
    (h03 : x0 * y3 - y0 * x3 ≠ 0 →
      (3 + Real.sqrt 5) * (x0 * y3 - y0 * x3) ^ 2 < x0 ^ 2 + y0 ^ 2 + x3 ^ 2 + y3 ^ 2)
    (h12 : x1 * y2 - y1 * x2 ≠ 0 →
      (3 + Real.sqrt 5) * (x1 * y2 - y1 * x2) ^ 2 < x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2)
    (h13 : x1 * y3 - y1 * x3 ≠ 0 →
      (3 + Real.sqrt 5) * (x1 * y3 - y1 * x3) ^ 2 < x1 ^ 2 + y1 ^ 2 + x3 ^ 2 + y3 ^ 2)
    (h23 : x2 * y3 - y2 * x3 ≠ 0 →
      (3 + Real.sqrt 5) * (x2 * y3 - y2 * x3) ^ 2 < x2 ^ 2 + y2 ^ 2 + x3 ^ 2 + y3 ^ 2) :
    False := by
  have r0 : x0 ^ 2 + y0 ^ 2 =
      (x0 * y1 - y0 * x1) ^ 2 + (x0 * y2 - y0 * x2) ^ 2 + (x0 * y3 - y0 * x3) ^ 2 := by
    linear_combination (-y0 ^ 2) * hX + (-x0 ^ 2) * hY + (2 * x0 * y0) * hZ
  have r1 : x1 ^ 2 + y1 ^ 2 =
      (x0 * y1 - y0 * x1) ^ 2 + (x1 * y2 - y1 * x2) ^ 2 + (x1 * y3 - y1 * x3) ^ 2 := by
    linear_combination (-y1 ^ 2) * hX + (-x1 ^ 2) * hY + (2 * x1 * y1) * hZ
  have r2 : x2 ^ 2 + y2 ^ 2 =
      (x0 * y2 - y0 * x2) ^ 2 + (x1 * y2 - y1 * x2) ^ 2 + (x2 * y3 - y2 * x3) ^ 2 := by
    linear_combination (-y2 ^ 2) * hX + (-x2 ^ 2) * hY + (2 * x2 * y2) * hZ
  have r3 : x3 ^ 2 + y3 ^ 2 =
      (x0 * y3 - y0 * x3) ^ 2 + (x1 * y3 - y1 * x3) ^ 2 + (x2 * y3 - y2 * x3) ^ 2 := by
    linear_combination (-y3 ^ 2) * hX + (-x3 ^ 2) * hY + (2 * x3 * y3) * hZ
  have tot : (x0 * y1 - y0 * x1) ^ 2 + (x0 * y2 - y0 * x2) ^ 2 + (x0 * y3 - y0 * x3) ^ 2 +
      (x1 * y2 - y1 * x2) ^ 2 + (x1 * y3 - y1 * x3) ^ 2 + (x2 * y3 - y2 * x3) ^ 2 = 1 := by
    linear_combination (y0 * y0 + y1 * y1 + y2 * y2 + y3 * y3) * hX + hY -
      (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) * hZ
  have pl : (x0 * y1 - y0 * x1) * (x2 * y3 - y2 * x3) - (x0 * y2 - y0 * x2) * (x1 * y3 - y1 * x3) +
      (x0 * y3 - y0 * x3) * (x1 * y2 - y1 * x2) = 0 := by ring
  generalize x0 * y1 - y0 * x1 = d01 at h01 r0 r1 tot pl
  generalize x0 * y2 - y0 * x2 = d02 at h02 r0 r2 tot pl
  generalize x0 * y3 - y0 * x3 = d03 at h03 r0 r3 tot pl
  generalize x1 * y2 - y1 * x2 = d12 at h12 r1 r2 tot pl
  generalize x1 * y3 - y1 * x3 = d13 at h13 r1 r3 tot pl
  generalize x2 * y3 - y2 * x3 = d23 at h23 r2 r3 tot pl
  have nz : ∀ d : ℝ, 0 < d ^ 2 → d ≠ 0 := fun d hp h0 => by rw [h0] at hp; simp at hp
  have V01 : 0 < d01 ^ 2 → (1 + Real.sqrt 5) * d01 ^ 2 < 1 - (d01 ^ 2 + d23 ^ 2) :=
    fun hp => by have := h01 (nz _ hp); linarith
  have V23 : 0 < d23 ^ 2 → (1 + Real.sqrt 5) * d23 ^ 2 < 1 - (d01 ^ 2 + d23 ^ 2) :=
    fun hp => by have := h23 (nz _ hp); linarith
  have V02 : 0 < d02 ^ 2 → (1 + Real.sqrt 5) * d02 ^ 2 < 1 - (d02 ^ 2 + d13 ^ 2) :=
    fun hp => by have := h02 (nz _ hp); linarith
  have V13 : 0 < d13 ^ 2 → (1 + Real.sqrt 5) * d13 ^ 2 < 1 - (d02 ^ 2 + d13 ^ 2) :=
    fun hp => by have := h13 (nz _ hp); linarith
  have V03 : 0 < d03 ^ 2 → (1 + Real.sqrt 5) * d03 ^ 2 < 1 - (d03 ^ 2 + d12 ^ 2) :=
    fun hp => by have := h03 (nz _ hp); linarith
  have V12 : 0 < d12 ^ 2 → (1 + Real.sqrt 5) * d12 ^ 2 < 1 - (d03 ^ 2 + d12 ^ 2) :=
    fun hp => by have := h12 (nz _ hp); linarith
  have L1 := octahedron_core (sq_nonneg d02) (sq_nonneg d13) (sq_nonneg d03) (sq_nonneg d12)
    (sq_nonneg d01) (sq_nonneg d23) (by linarith) V02 V13 V03 V12 V01 V23
  have L2 := octahedron_core (sq_nonneg d01) (sq_nonneg d23) (sq_nonneg d03) (sq_nonneg d12)
    (sq_nonneg d02) (sq_nonneg d13) (by linarith) V01 V23 V03 V12 V02 V13
  have L3 := octahedron_core (sq_nonneg d01) (sq_nonneg d23) (sq_nonneg d02) (sq_nonneg d13)
    (sq_nonneg d03) (sq_nonneg d12) (by linarith) V01 V23 V02 V13 V03 V12
  have hP2 : d02 * d13 = d01 * d23 + d03 * d12 := by linarith [pl]
  have e2 : d02 ^ 2 * d13 ^ 2 = (d01 * d23) ^ 2 + 2 * ((d01 * d23) * (d03 * d12)) +
      (d03 * d12) ^ 2 := by
    rw [show d02 ^ 2 * d13 ^ 2 = (d02 * d13) ^ 2 by ring, hP2]
    ring
  have hA : (d01 * d23) * (d03 * d12) < 0 := by nlinarith [L2, e2]
  have hB : 0 < (d03 * d12) ^ 2 + (d01 * d23) * (d03 * d12) := by nlinarith [L1, e2]
  have hC : 0 < (d01 * d23) ^ 2 + (d01 * d23) * (d03 * d12) := by nlinarith [L3, e2]
  generalize d01 * d23 = P1 at hA hB hC
  generalize d03 * d12 = P3 at hA hB hC
  nlinarith [mul_pos hB hC, mul_nonneg (sq_nonneg (P1 + P3)) (neg_nonneg.2 hA.le)]

/-- **Upper bound for `F(4, 2)`.** Every `U ∈ V_{4,2}` has a nonsingular pair `{i, j}` with
`‖U_{ij}⁻¹‖_F² ≤ 3 + √5`. -/
theorem minInvFrob_le_of_mem_stiefel_four_two {U : Matrix (Fin 4) (Fin 2) ℝ}
    (hU : U ∈ stiefel 4 2) : minInvFrob U ≤ 3 + Real.sqrt 5 := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have hU' : Uᵀ * U = 1 := hU
  have hO : ∀ a b : Fin 2, ∑ l, U l a * U l b = if a = b then 1 else 0 := fun a b => by
    have h := congrFun (congrFun hU' a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [Matrix.transpose_apply] using h
  exact octahedron_upper (U 0 0) (U 1 0) (U 2 0) (U 3 0) (U 0 1) (U 1 1) (U 2 1) (U 3 1)
    (by have h := hO 0 0; simp [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := hO 1 1; simp [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := hO 0 1; simp [Fin.sum_univ_four] at h; linear_combination h)
    (pair_lt_of_lt_minInvFrob U (i := 0) (j := 1) (by decide) hlt)
    (pair_lt_of_lt_minInvFrob U (i := 0) (j := 2) (by decide) hlt)
    (pair_lt_of_lt_minInvFrob U (i := 0) (j := 3) (by decide) hlt)
    (pair_lt_of_lt_minInvFrob U (i := 1) (j := 2) (by decide) hlt)
    (pair_lt_of_lt_minInvFrob U (i := 1) (j := 3) (by decide) hlt)
    (pair_lt_of_lt_minInvFrob U (i := 2) (j := 3) (by decide) hlt)

/-- The frame with rows `(s, 0), (-s, 0), (r, h), (r, -h)`. -/
def frame (s r h : ℝ) : Matrix (Fin 4) (Fin 2) ℝ := !![s, 0; -s, 0; r, h; r, -h]

theorem frame_mem {s r h t : ℝ} (hs : s ^ 2 = (3 - t) / 2) (hr : r ^ 2 = (t - 2) / 2)
    (hh : h ^ 2 = 1 / 2) : frame s r h ∈ stiefel 4 2 := by
  show (frame s r h)ᵀ * frame s r h = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first
    | linear_combination 2 * hs + 2 * hr
    | linear_combination 2 * hh

theorem le_invFrobSq_frame {s r h t : ℝ} (ht2 : t ^ 2 = 5) (hs : s ^ 2 = (3 - t) / 2)
    (hr : r ^ 2 = (t - 2) / 2) (hh : h ^ 2 = 1 / 2) {f : Fin 2 → Fin 4} (hf : StrictMono f)
    (hdet : ((frame s r h).submatrix f id).det ≠ 0) :
    3 + t ≤ invFrobSq ((frame s r h).submatrix f id) := by
  have hA : (3 + t) * (s ^ 2 * h ^ 2) = 1 := by
    linear_combination ((3 + t) * h ^ 2) * hs + ((3 + t) * (3 - t) / 2) * hh - (1 / 4) * ht2
  have hN : s ^ 2 + r ^ 2 + h ^ 2 = 1 := by linear_combination hs + hr + hh
  have hB : (3 + t) * (r ^ 2 * h ^ 2) * 4 = 2 * r ^ 2 + 2 * h ^ 2 := by
    linear_combination (4 * (3 + t) * h ^ 2 - 2) * hr + (2 * (3 + t) * (t - 2) - 2) * hh + ht2
  have h01 : f 0 < f 1 := hf (show (0 : Fin 2) < 1 by decide)
  rw [Matrix.det_fin_two] at hdet
  rw [invFrobSq_fin_two, Matrix.det_fin_two,
    le_div_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hdet)))]
  simp only [Matrix.submatrix_apply, id_eq] at hdet ⊢
  generalize f 0 = i at *
  generalize f 1 = j at *
  fin_cases i <;> fin_cases j <;> simp [frame] at h01 hdet ⊢ <;> nlinarith [hA, hN, hB]

/-- **Theorem 4(4).** `F(4, 2) = 3 + √5`. -/
theorem stiefelConst_four_two : stiefelConst 4 2 = 3 + Real.sqrt 5 := by
  have ht2 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have htlo : 2 < Real.sqrt 5 := by nlinarith
  have hs : ((Real.sqrt 5 - 1) / 2) ^ 2 = (3 - Real.sqrt 5) / 2 := by
    linear_combination (1 / 4) * ht2
  have hr : Real.sqrt ((Real.sqrt 5 - 2) / 2) ^ 2 = (Real.sqrt 5 - 2) / 2 :=
    Real.sq_sqrt (by linarith)
  have hh : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hmem := frame_mem hs hr hh
  have hUB : ∀ U ∈ stiefel 4 2, minInvFrob U ≤ 3 + Real.sqrt 5 := fun U hU =>
    minInvFrob_le_of_mem_stiefel_four_two hU
  have hdet02 : ((frame ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((Real.sqrt 5 - 2) / 2))
      (Real.sqrt 2 / 2)).submatrix ![0, 2] id).det ≠ 0 := by
    rw [det_submatrix_pair]
    have e : frame ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((Real.sqrt 5 - 2) / 2)) (Real.sqrt 2 / 2)
        0 0 * frame ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((Real.sqrt 5 - 2) / 2))
          (Real.sqrt 2 / 2) 2 1 -
        frame ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((Real.sqrt 5 - 2) / 2)) (Real.sqrt 2 / 2)
          0 1 * frame ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((Real.sqrt 5 - 2) / 2))
          (Real.sqrt 2 / 2) 2 0 =
        (Real.sqrt 5 - 1) / 2 * (Real.sqrt 2 / 2) := by
      simp [frame]
    rw [e]
    have h1 : 0 < (Real.sqrt 5 - 1) / 2 := by linarith
    have h2 : 0 < Real.sqrt 2 / 2 := by positivity
    exact mul_ne_zero h1.ne' h2.ne'
  have hLB : 3 + Real.sqrt 5 ≤ minInvFrob (frame ((Real.sqrt 5 - 1) / 2)
      (Real.sqrt ((Real.sqrt 5 - 2) / 2)) (Real.sqrt 2 / 2)) := by
    refine le_csInf ⟨_, ![0, 2], strictMono_pair (by decide), hdet02, rfl⟩ ?_
    rintro _ ⟨f, hf, hd, rfl⟩
    exact le_invFrobSq_frame ht2 hs hr hh hf hd
  apply le_antisymm
  · exact csSup_le ⟨_, _, hmem, rfl⟩ (by rintro _ ⟨U, hU, rfl⟩; exact hUB U hU)
  · refine hLB.trans (le_csSup ⟨3 + Real.sqrt 5, ?_⟩ ⟨_, hmem, rfl⟩)
    rintro _ ⟨U, hU, rfl⟩
    exact hUB U hU

/-- **Theorem 4(4), spiked ratio.** `((n - k) + G(4, 2)) / ((k + 1)(n - k)) = (3 + √5)/6` at
`(n, k) = (4, 2)`, where `G(4, 2) = F(4, 2) - 2`. -/
theorem spiked_ratio_four_two :
    ((4 - 2 : ℝ) + (stiefelConst 4 2 - 2)) / ((2 + 1) * (4 - 2)) = (3 + Real.sqrt 5) / 6 := by
  rw [stiefelConst_four_two]
  ring

end

end VolumeSamplingRayleigh
