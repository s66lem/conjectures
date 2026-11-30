import Mathlib

/-!
# Pain's odd-power conjecture on maxima over the symmetric group

J.-C. Pain, *Maxima of Partial Sums over the Symmetric Group*, INTEGERS 26 (2026), #A125,
considers `F_{q,n}(σ) = ∑_{k=1}^n (k - σ(k))^q` and conjectures (Section 3) that for odd `q`
the maximum over `S_n` is attained in the shift-and-reverse family
`σ_{n,s} = (1+s, …, n, s, s-1, …, 1)`, `1 ≤ s ≤ ⌊n/2⌋`.

We prove this for every odd `q ≥ 1` and every `n ≥ 2`.

Indices are shifted to `0, …, n-1`; the differences `k - σ(k)` do not change.

## Main results
* `F_perm_shiftRevPerm`: the value of `σ_{n,s}` is `F_fam q n s`.
* `partial_sum_bound` (Lemma 1), `delta_identity` (Lemma 2), `lemma_3`.
* `tomic_weyl_weak_majorization` and the unsorted form `weak_majorization_finset`.
* `pain_odd_power_bound`, `pain_odd_power_conjecture`, `pain_odd_power_characterization`.

## Proof idea
For a local maximiser `s` of `F_fam q n` choose a rational `c` with
`A(s) ≤ c ≤ A(s+1)` (`A(s) = s^q - (s-1)^q`) and put `h(x) = x^q - c x`, `M = c s - s^q`.
Since `∑ (k - σ k) = 0`, `F(σ) = ∑ h(d_k)`. Nonpositive displacements give `h ≤ M`; the
positive ones are controlled by weak majorization against `p_i = max(n - 2i - 1, 0)`
applied to the convex nondecreasing function `max(h - M, 0)`.
-/

namespace PainOddPowerMax

open Finset

/-! ## Definitions -/

/-- `F_{q,n}(σ) = ∑_k (k - σ(k))^q`, with positions indexed by `Fin n`. -/
def F_perm (q n : ℕ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ k : Fin n, ((k.val : ℤ) - ((σ k).val : ℤ)) ^ q

/-- `∑_{i=1}^s (n - 2i + 1)^q - (n - s) s^q`, the value of `σ_{n,s}`. -/
def F_fam (q n s : ℕ) : ℤ :=
  (∑ i ∈ Finset.range s, ((n : ℤ) - 2 * i - 1) ^ q) - ((n : ℤ) - s) * (s : ℤ) ^ q

/-- The shift-and-reverse map on `0, …, n-1`. -/
def srFun (n s k : ℕ) : ℕ := if k < n - s then k + s else n - 1 - k

/-- Inverse of `srFun`. -/
def srInv (n s j : ℕ) : ℕ := if s ≤ j then j - s else n - 1 - j

/-- `σ_{n,s} = (1+s, …, n, s, s-1, …, 1)` as a permutation of `Fin n`. -/
def shiftRevPerm (n s : ℕ) (hs : s ≤ n) : Equiv.Perm (Fin n) where
  toFun k := ⟨srFun n s k.val, by have := k.isLt; have := hs; unfold srFun; split_ifs <;> omega⟩
  invFun j := ⟨srInv n s j.val, by have := j.isLt; unfold srInv; split_ifs <;> omega⟩
  left_inv k := by
    apply Fin.ext
    have := k.isLt
    show srInv n s (srFun n s k.val) = k.val
    unfold srInv srFun
    split_ifs <;> omega
  right_inv j := by
    apply Fin.ext
    have := j.isLt
    show srFun n s (srInv n s j.val) = j.val
    unfold srInv srFun
    split_ifs <;> omega

theorem shiftRevPerm_val (n s : ℕ) (hs : s ≤ n) (k : Fin n) :
    (shiftRevPerm n s hs k).val = srFun n s k.val := rfl

theorem icc_nonempty {n : ℕ} (hn : 2 ≤ n) : (Finset.Icc 1 (n / 2)).Nonempty :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

/-! ## Elementary identities -/

theorem sum_range_odd_desc {R : Type*} [CommRing R] (n j : ℕ) :
    ∑ i ∈ range j, ((n : R) - 2 * i - 1) = j * (n - j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The shift-and-reverse permutation has value `F_fam q n s`. -/
theorem F_perm_shiftRevPerm {q : ℕ} (hq : Odd q) (n s : ℕ) (hs : s ≤ n) :
    F_perm q n (shiftRevPerm n s hs) = F_fam q n s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + s := ⟨n - s, by omega⟩
  have hconv : F_perm q (m + s) (shiftRevPerm (m + s) s hs) =
      ∑ k ∈ range (m + s), ((k : ℤ) - (srFun (m + s) s k : ℤ)) ^ q :=
    Fin.sum_univ_eq_sum_range (fun k => ((k : ℤ) - (srFun (m + s) s k : ℤ)) ^ q) (m + s)
  have h1 : ∑ x ∈ range m, ((x : ℤ) - (srFun (m + s) s x : ℤ)) ^ q =
      ∑ x ∈ range m, (-(s : ℤ) ^ q) := by
    apply sum_congr rfl
    intro x hx
    rw [mem_range] at hx
    have e : srFun (m + s) s x = x + s := by unfold srFun; split_ifs <;> omega
    rw [e, ← hq.neg_pow]; push_cast; ring
  have h2 : ∑ x ∈ range s, (((m + x : ℕ) : ℤ) - (srFun (m + s) s (m + x) : ℤ)) ^ q =
      ∑ x ∈ range s, (((m + s : ℕ) : ℤ) - 2 * ((s - 1 - x : ℕ) : ℤ) - 1) ^ q := by
    apply sum_congr rfl
    intro x hx
    rw [mem_range] at hx
    have e1 : srFun (m + s) s (m + x) = s - 1 - x := by unfold srFun; split_ifs <;> omega
    have e2 : ((s - 1 - x : ℕ) : ℤ) = (s : ℤ) - 1 - x := by omega
    rw [e1, e2]; push_cast; ring
  have h3 : ∑ x ∈ range s, (((m + s : ℕ) : ℤ) - 2 * ((s - 1 - x : ℕ) : ℤ) - 1) ^ q =
      ∑ i ∈ range s, (((m + s : ℕ) : ℤ) - 2 * (i : ℤ) - 1) ^ q :=
    sum_range_reflect (fun i => (((m + s : ℕ) : ℤ) - 2 * (i : ℤ) - 1) ^ q) s
  rw [hconv, sum_range_add, h1, h2, h3]
  simp only [sum_const, card_range, nsmul_eq_mul, F_fam]
  push_cast; ring

/-! ## Lemma 1: prefix bounds -/

theorem sum_range_le_sum_finset (T : Finset ℕ) :
    ∑ i ∈ range T.card, (i : ℤ) ≤ ∑ x ∈ T, (x : ℤ) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have ha : a ∉ T := fun h => lt_irrefl a (hlt a h)
    have hc : T.card ≤ a :=
      calc T.card ≤ (range a).card := card_le_card (fun x hx => mem_range.mpr (hlt x hx))
        _ = a := card_range a
    rw [card_insert_of_notMem ha, sum_insert ha, sum_range_succ]
    have : (T.card : ℤ) ≤ a := by exact_mod_cast hc
    linarith

theorem sum_finset_le_sum_range (n : ℕ) (T : Finset ℕ) (hT : ∀ x ∈ T, x < n) :
    ∑ x ∈ T, (x : ℤ) ≤ ∑ i ∈ range T.card, ((n : ℤ) - 1 - i) := by
  induction T using Finset.induction_on_min with
  | empty => simp
  | insert a T hlt ih =>
    have ha : a ∉ T := fun h => lt_irrefl a (hlt a h)
    have han : a < n := hT a (mem_insert_self a T)
    have hc : T.card ≤ n - a - 1 :=
      calc T.card ≤ (Ioo a n).card := card_le_card (fun x hx =>
            mem_Ioo.mpr ⟨hlt x hx, hT x (mem_insert_of_mem hx)⟩)
        _ = n - a - 1 := Nat.card_Ioo a n
    have ih' := ih (fun x hx => hT x (mem_insert_of_mem hx))
    rw [card_insert_of_notMem ha, sum_insert ha, sum_range_succ]
    have : (a : ℤ) ≤ (n : ℤ) - 1 - T.card := by omega
    linarith

/-- **Lemma 1.** For a set `S` of `j` positions, `∑_{k ∈ S} (k - σ k) ≤ j (n - j)`, and
`j (n - j) ≤ ∑_{i < j} max(n - 2i - 1, 0)`. -/
theorem partial_sum_bound {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (j : ℕ)
    (hj : S.card = j) :
    ∑ k ∈ S, ((k.val : ℤ) - ((σ k).val : ℤ)) ≤ (j : ℤ) * ((n : ℤ) - j) ∧
      (j : ℤ) * ((n : ℤ) - j) ≤ ∑ i ∈ range j, max ((n : ℤ) - 2 * i - 1) 0 := by
  constructor
  · have h1 : ∑ k ∈ S, (k.val : ℤ) ≤ ∑ i ∈ range j, ((n : ℤ) - 1 - i) := by
      have := sum_finset_le_sum_range n (S.image Fin.val) (by
        intro x hx
        obtain ⟨k, -, rfl⟩ := mem_image.mp hx
        exact k.isLt)
      rwa [sum_image (fun x _ y _ h => Fin.val_injective h),
        card_image_of_injective _ Fin.val_injective, hj] at this
    have h2 : ∑ i ∈ range j, (i : ℤ) ≤ ∑ k ∈ S, ((σ k).val : ℤ) := by
      have hinj : Function.Injective (fun k : Fin n => (σ k).val) :=
        Fin.val_injective.comp σ.injective
      have := sum_range_le_sum_finset (S.image (fun k => (σ k).val))
      rwa [sum_image (fun x _ y _ h => hinj h), card_image_of_injective _ hinj, hj] at this
    have h3 : ∑ i ∈ range j, ((n : ℤ) - 1 - i) - ∑ i ∈ range j, (i : ℤ) =
        (j : ℤ) * ((n : ℤ) - j) := by
      rw [← sum_sub_distrib, ← sum_range_odd_desc (R := ℤ) n j]
      apply sum_congr rfl
      intro i _
      ring
    rw [sum_sub_distrib]
    linarith
  · rw [← sum_range_odd_desc (R := ℤ) n j]
    exact sum_le_sum (fun i _ => le_max_left _ _)

/-! ## Lemma 2: the increment identity -/

theorem delta_identity_succ (q n s : ℕ) :
    F_fam q n (s + 1) - F_fam q n s =
      ((n : ℤ) - 2 * s - 1) ^ q + ((s : ℤ) + 1) ^ q -
        ((n : ℤ) - s) * (((s : ℤ) + 1) ^ q - (s : ℤ) ^ q) := by
  simp only [F_fam, sum_range_succ]
  push_cast
  ring

/-- **Lemma 2.** With `u = n - 2s + 1`, `Δ(s) = F(n,s) - F(n,s-1) = u^q + s^q - (u+s) A(s)`,
where `A(s) = s^q - (s-1)^q` and `u + s = n - s + 1`. -/
theorem delta_identity (q n s : ℕ) (hs : 1 ≤ s) :
    F_fam q n s - F_fam q n (s - 1) =
      ((n : ℤ) - 2 * s + 1) ^ q + (s : ℤ) ^ q -
        ((n : ℤ) - s + 1) * ((s : ℤ) ^ q - ((s : ℤ) - 1) ^ q) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel, delta_identity_succ]
  push_cast
  ring

/-! ## Power inequalities -/

theorem pow_succ_sub_ge (r : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * a ^ r ≤ b ^ (r + 1) - a ^ (r + 1) := by
  have h : a ^ r ≤ b ^ r := pow_le_pow_left₀ ha hab r
  have h' := mul_le_mul_of_nonneg_right h (ha.trans hab)
  rw [pow_succ, pow_succ]
  linarith

theorem A_ge (r : ℕ) {S : ℚ} (hS : 1 ≤ S) : S ^ r ≤ S ^ (r + 1) - (S - 1) ^ (r + 1) := by
  have h : (S - 1) ^ r ≤ S ^ r := pow_le_pow_left₀ (by linarith) (by linarith) r
  have h' := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℚ) ≤ S - 1)
  rw [pow_succ, pow_succ]
  linarith

/-- **Lemma 3.** If `0 ≤ t ≤ s`, `1 ≤ s` and `c ≥ s^q - (s-1)^q`, then
`t^q + s^q ≤ c (t + s)`. -/
theorem lemma_3 {q : ℕ} (hq : 1 ≤ q) {s t c : ℚ} (hs : 1 ≤ s) (ht : 0 ≤ t) (hts : t ≤ s)
    (hc : s ^ q - (s - 1) ^ q ≤ c) : t ^ q + s ^ q ≤ c * (t + s) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hA := A_ge r hs
  have h1 : t ^ r ≤ s ^ r := pow_le_pow_left₀ ht hts r
  have h2 : s ^ r * (t + s) ≤ c * (t + s) :=
    mul_le_mul_of_nonneg_right (hA.trans hc) (by linarith)
  have h3 : t ^ r * t ≤ s ^ r * t := mul_le_mul_of_nonneg_right h1 ht
  rw [pow_succ t, pow_succ s]
  linarith

/-- `ψ(t) = (t^q + s^q) / (t + s)` is nondecreasing on `[s, ∞)`, in multiplied-out form. -/
theorem psi_mono (r : ℕ) {S t1 t2 : ℚ} (hS : 0 ≤ S) (h1 : S ≤ t1) (h2 : t1 ≤ t2) :
    (t1 ^ (r + 1) + S ^ (r + 1)) * (t2 + S) ≤ (t2 ^ (r + 1) + S ^ (r + 1)) * (t1 + S) := by
  have ht1 : 0 ≤ t1 := hS.trans h1
  have ht2 : 0 ≤ t2 := ht1.trans h2
  have a1 : t1 ^ r ≤ t2 ^ r := pow_le_pow_left₀ ht1 h2 r
  have a2 : S ^ r ≤ t1 ^ r := pow_le_pow_left₀ hS h1 r
  have p1 := mul_nonneg (mul_nonneg ht1 ht2) (sub_nonneg.mpr a1)
  have p2 := mul_nonneg (mul_nonneg hS ht2) (sub_nonneg.mpr a1)
  have p3 := mul_nonneg (mul_nonneg hS (sub_nonneg.mpr h2)) (sub_nonneg.mpr a2)
  rw [pow_succ, pow_succ, pow_succ]
  linarith

theorem h_mono (r : ℕ) {x y c : ℚ} (hx : 0 < x) (hxy : x ≤ y) (hc : c * x ≤ x ^ (r + 1)) :
    x ^ (r + 1) - c * x ≤ y ^ (r + 1) - c * y := by
  have hc' : c ≤ x ^ r := by
    rw [pow_succ] at hc
    exact le_of_mul_le_mul_right hc hx
  have h1 := pow_succ_sub_ge r hx.le hxy
  have h2 := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hxy)
  linarith

/-! ## Weak majorization -/

section Majorization

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem slope_symm (φ : K → K) (x y : K) :
    (φ y - φ x) / (y - x) = (φ x - φ y) / (x - y) := by
  rw [← neg_sub (φ x) (φ y), ← neg_sub x y, neg_div_neg_eq]

theorem slope_nonneg {φ : K → K} (hφm : MonotoneOn φ (Set.Ici 0)) {x y : K} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : 0 ≤ (φ y - φ x) / (y - x) := by
  rcases le_total x y with h | h
  · exact div_nonneg (sub_nonneg.mpr (hφm hx hy h)) (sub_nonneg.mpr h)
  · rw [slope_symm]
    exact div_nonneg (sub_nonneg.mpr (hφm hy hx h)) (sub_nonneg.mpr h)

/-- Chord slopes of a convex function increase in both endpoints. -/
theorem slope_mono2 {φ : K → K} (hφ : ConvexOn K (Set.Ici 0) φ) {x y x' y' : K}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxx : x ≤ x') (hyy : y ≤ y') (hxy : x ≠ y) (hxy' : x' ≠ y') :
    (φ y - φ x) / (y - x) ≤ (φ y' - φ x') / (y' - x') := by
  have hx' : (0 : K) ≤ x' := hx.trans hxx
  have hy' : (0 : K) ≤ y' := hy.trans hyy
  by_cases h : x' = y
  · have hxy'' : x ≠ y' := by
      intro e
      apply hxy
      exact le_antisymm (hxx.trans h.le) (hyy.trans e.symm.le)
    calc (φ y - φ x) / (y - x) ≤ (φ y' - φ x) / (y' - x) :=
          hφ.secant_mono hx hy hy' (Ne.symm hxy) (Ne.symm hxy'') hyy
      _ = (φ x - φ y') / (x - y') := slope_symm φ x y'
      _ ≤ (φ x' - φ y') / (x' - y') := hφ.secant_mono hy' hx hx' hxy'' hxy' hxx
      _ = (φ y' - φ x') / (y' - x') := slope_symm φ y' x'
  · calc (φ y - φ x) / (y - x) = (φ x - φ y) / (x - y) := slope_symm φ x y
      _ ≤ (φ x' - φ y) / (x' - y) := hφ.secant_mono hy hx hx' hxy h hxx
      _ = (φ y - φ x') / (y - x') := slope_symm φ y x'
      _ ≤ (φ y' - φ x') / (y' - x') :=
          hφ.secant_mono hx' hy hy' (Ne.symm h) (Ne.symm hxy') hyy

/-- Weak majorization with slack `T` and a slope bound `L`, by induction on `|S|`. -/
theorem weak_majorization_aux {ι : Type*} [DecidableEq ι] {φ : K → K}
    (hφc : ConvexOn K (Set.Ici 0) φ) (hφm : MonotoneOn φ (Set.Ici 0)) (a : ι → K) :
    ∀ (m : ℕ) (S : Finset ι) (p : ℕ → K) (T L : K), S.card = m →
      (∀ k ∈ S, 0 ≤ a k) → (∀ i j, i ≤ j → j < m → p j ≤ p i) → (∀ i < m, 0 ≤ p i) →
      0 ≤ T → 0 ≤ L →
      (∀ k ∈ S, ∀ i < m, a k ≠ p i → (φ (p i) - φ (a k)) / (p i - a k) ≤ L) →
      (∀ S' ⊆ S, ∑ k ∈ S', a k ≤ ∑ i ∈ range S'.card, p i + T) →
      ∑ k ∈ S, φ (a k) ≤ ∑ i ∈ range m, φ (p i) + L * T := by
  intro m
  induction m with
  | zero =>
    intro S p T L hS _ _ _ hT hL _ _
    rw [card_eq_zero.mp hS, sum_empty, sum_range_zero, zero_add]
    exact mul_nonneg hL hT
  | succ m ih =>
    intro S p T L hS ha hp hp0 hT hL hslope hsub
    have hne : S.Nonempty := by rw [← card_pos, hS]; omega
    obtain ⟨k0, hk0, hmax⟩ := exists_max_image S a hne
    have hS0card : (S.erase k0).card = m := by rw [card_erase_of_mem hk0, hS]; omega
    have hsplit : ∑ k ∈ S, φ (a k) = φ (a k0) + ∑ k ∈ S.erase k0, φ (a k) :=
      (add_sum_erase S _ hk0).symm
    have hpsplit : ∑ i ∈ range (m + 1), φ (p i) = ∑ i ∈ range m, φ (p (i + 1)) + φ (p 0) :=
      sum_range_succ' _ _
    have hsub' : ∀ S' ⊆ S.erase k0,
        ∑ k ∈ S', a k + a k0 ≤ ∑ i ∈ range S'.card, p (i + 1) + p 0 + T := by
      intro S' hS'
      have hk0S' : k0 ∉ S' := fun h => (notMem_erase k0 S) (hS' h)
      have hins : insert k0 S' ⊆ S := insert_subset hk0 (hS'.trans (erase_subset k0 S))
      have := hsub _ hins
      rw [sum_insert hk0S', card_insert_of_notMem hk0S', sum_range_succ'] at this
      linarith
    have hp_tail : ∀ i j, i ≤ j → j < m → p (j + 1) ≤ p (i + 1) :=
      fun i j hij hj => hp _ _ (by omega) (by omega)
    have hp0_tail : ∀ i < m, 0 ≤ p (i + 1) := fun i hi => hp0 _ (by omega)
    have ha_tail : ∀ k ∈ S.erase k0, 0 ≤ a k := fun k hk => ha k (mem_of_mem_erase hk)
    have hT1 : a k0 ≤ p 0 + T := by
      have := hsub {k0} (singleton_subset_iff.mpr hk0)
      simpa using this
    by_cases htie : a k0 = p 0
    · have := ih (S.erase k0) (fun i => p (i + 1)) T L hS0card ha_tail hp_tail hp0_tail hT hL
        (fun k hk i hi hne => hslope k (mem_of_mem_erase hk) (i + 1) (by omega) hne)
        (fun S' hS' => by have := hsub' S' hS'; linarith)
      rw [hsplit, hpsplit, htie]
      linarith
    · obtain ⟨c, hc⟩ : ∃ c, c = (φ (p 0) - φ (a k0)) / (p 0 - a k0) := ⟨_, rfl⟩
      have hcL : c ≤ L := hc ▸ hslope k0 hk0 0 (by omega) htie
      have hc0 : 0 ≤ c := hc ▸ slope_nonneg hφm (ha k0 hk0) (hp0 0 (by omega))
      have hceq : φ (a k0) = φ (p 0) - c * (p 0 - a k0) := by
        rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm htie))]
        ring
      have := ih (S.erase k0) (fun i => p (i + 1)) (T + p 0 - a k0) c hS0card ha_tail hp_tail
        hp0_tail (by linarith) hc0
        (fun k hk i hi hne => hc ▸ slope_mono2 hφc (ha k (mem_of_mem_erase hk)) (hp0_tail i hi)
            (hmax k (mem_of_mem_erase hk)) (hp 0 (i + 1) (by omega) (by omega)) hne htie)
        (fun S' hS' => by have := hsub' S' hS'; linarith)
      rw [hsplit, hpsplit, hceq]
      have hLT := mul_le_mul_of_nonneg_right hcL hT
      linarith

/-- Weak majorization without sorting the left-hand family: if every subfamily of `a` of size
`j` has sum at most `p_0 + ⋯ + p_{j-1}` with `p` nonincreasing and nonnegative, then
`∑ φ(a_k) ≤ ∑_{i < |S|} φ(p_i)` for every convex nondecreasing `φ` on `[0, ∞)`. -/
theorem weak_majorization_finset {ι : Type*} [DecidableEq ι] {φ : K → K}
    (hφc : ConvexOn K (Set.Ici 0) φ) (hφm : MonotoneOn φ (Set.Ici 0))
    (S : Finset ι) (a : ι → K) (p : ℕ → K) (ha : ∀ k ∈ S, 0 ≤ a k)
    (hp : ∀ i j, i ≤ j → j < S.card → p j ≤ p i) (hp0 : ∀ i < S.card, 0 ≤ p i)
    (hsub : ∀ S' ⊆ S, ∑ k ∈ S', a k ≤ ∑ i ∈ range S'.card, p i) :
    ∑ k ∈ S, φ (a k) ≤ ∑ i ∈ range S.card, φ (p i) := by
  have hL : 0 ≤ ∑ k ∈ S, ∑ i ∈ range S.card, |(φ (p i) - φ (a k)) / (p i - a k)| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have := weak_majorization_aux hφc hφm a S.card S p 0 _ rfl ha hp hp0 le_rfl hL
    (fun k hk i hi _ => (le_abs_self _).trans
      ((single_le_sum (f := fun i => |(φ (p i) - φ (a k)) / (p i - a k)|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr hi)).trans
        (single_le_sum (f := fun k => ∑ i ∈ range S.card, |(φ (p i) - φ (a k)) / (p i - a k)|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hk)))
    (fun S' hS' => by rw [add_zero]; exact hsub S' hS')
  rwa [mul_zero, add_zero] at this

theorem sum_subset_le_prefix (a : ℕ → K) (m : ℕ) (ha : ∀ i j, i ≤ j → j < m → a j ≤ a i) :
    ∀ S' ⊆ range m, ∑ k ∈ S', a k ≤ ∑ i ∈ range S'.card, a i := by
  induction m with
  | zero =>
    intro S' hS'
    have : S' = ∅ := by simpa using hS'
    subst this
    simp
  | succ m ih =>
    intro S' hS'
    by_cases hm : m ∈ S'
    · have hsub : S'.erase m ⊆ range m := by
        intro x hx
        have hx' := hS' (mem_of_mem_erase hx)
        have hne := ne_of_mem_erase hx
        rw [mem_range] at hx' ⊢
        omega
      have h1 := ih (fun i j hij hj => ha i j hij (by omega)) _ hsub
      have hc : (S'.erase m).card ≤ m := by simpa using card_le_card hsub
      have h2 : a m ≤ a (S'.erase m).card := ha _ _ hc (by omega)
      rw [← add_sum_erase S' a hm, ← card_erase_add_one hm, sum_range_succ]
      linarith
    · have hsub : S' ⊆ range m := by
        intro x hx
        have hx' := hS' hx
        have hne : x ≠ m := fun h => hm (h ▸ hx)
        rw [mem_range] at hx' ⊢
        omega
      exact ih (fun i j hij hj => ha i j hij (by omega)) _ hsub

/-- **Tomić–Weyl.** If `a_0 ≥ ⋯ ≥ a_{m-1} ≥ 0` and `p_0 ≥ ⋯ ≥ p_{m-1} ≥ 0` satisfy
`∑_{i<j} a_i ≤ ∑_{i<j} p_i` for all `j ≤ m`, then `∑ φ(a_i) ≤ ∑ φ(p_i)` for every convex
nondecreasing `φ` on `[0, ∞)`. -/
theorem tomic_weyl_weak_majorization {φ : K → K}
    (hφc : ConvexOn K (Set.Ici 0) φ) (hφm : MonotoneOn φ (Set.Ici 0)) (m : ℕ) (a p : ℕ → K)
    (ha : ∀ i j, i ≤ j → j < m → a j ≤ a i) (ha0 : ∀ i < m, 0 ≤ a i)
    (hp : ∀ i j, i ≤ j → j < m → p j ≤ p i) (hp0 : ∀ i < m, 0 ≤ p i)
    (hsum : ∀ j ≤ m, ∑ i ∈ range j, a i ≤ ∑ i ∈ range j, p i) :
    ∑ i ∈ range m, φ (a i) ≤ ∑ i ∈ range m, φ (p i) := by
  have := weak_majorization_finset hφc hφm (range m) a p
    (fun k hk => ha0 k (mem_range.mp hk)) (by rw [card_range]; exact hp)
    (by rw [card_range]; exact hp0)
    (fun S' hS' => (sum_subset_le_prefix a m ha S' hS').trans
      (hsum _ ((card_le_card hS').trans (card_range m).le)))
  rwa [card_range] at this

end Majorization

/-! ## The main bound -/

theorem pow_slope (r : ℕ) {a b c d : ℚ} (ha : 0 ≤ a) (hab : a < b) (hcd : c < d) (hac : a ≤ c)
    (hbd : b ≤ d) : (b ^ (r + 1) - a ^ (r + 1)) * (d - c) ≤ (d ^ (r + 1) - c ^ (r + 1)) * (b - a) := by
  have h := slope_mono2 (convexOn_pow (𝕜 := ℚ) (r + 1)) ha (by linarith) hac hbd hab.ne hcd.ne
  rwa [div_le_div_iff₀ (by linarith) (by linarith)] at h

/-- Existence of the multiplier `c` at a local maximiser `s` of `F_fam q n`. -/
theorem exists_c {q : ℕ} (hq : Odd q) {n s : ℕ} (hs1 : 1 ≤ s) (hs2 : 2 * s ≤ n)
    (hΔ : F_fam q n (s - 1) ≤ F_fam q n s)
    (hΔ1 : s + 1 ≤ n / 2 → F_fam q n (s + 1) ≤ F_fam q n s) :
    ∃ c : ℚ, (s : ℚ) ^ q - ((s : ℚ) - 1) ^ q ≤ c ∧ c ≤ ((s : ℚ) + 1) ^ q - (s : ℚ) ^ q ∧
      (max ((n : ℚ) - 2 * s - 1) 0) ^ q + (s : ℚ) ^ q ≤
        c * (max ((n : ℚ) - 2 * s - 1) 0 + s) ∧
      c * (((n : ℚ) - 2 * s + 1) + s) ≤ ((n : ℚ) - 2 * s + 1) ^ q + (s : ℚ) ^ q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have hD : ((s : ℚ) ^ (r + 1) - ((s : ℚ) - 1) ^ (r + 1)) * (((n : ℚ) - 2 * s + 1) + s) ≤
      ((n : ℚ) - 2 * s + 1) ^ (r + 1) + (s : ℚ) ^ (r + 1) := by
    have e := delta_identity (r + 1) n s hs1
    have h0 : (0 : ℤ) ≤ F_fam (r + 1) n s - F_fam (r + 1) n (s - 1) := by linarith
    rw [e] at h0
    have h0' : (0 : ℚ) ≤ ((n : ℚ) - 2 * s + 1) ^ (r + 1) + (s : ℚ) ^ (r + 1) -
        ((n : ℚ) - s + 1) * ((s : ℚ) ^ (r + 1) - ((s : ℚ) - 1) ^ (r + 1)) := by
      exact_mod_cast h0
    linarith
  have hS : (1 : ℚ) ≤ s := by exact_mod_cast hs1
  have hns : (2 * s : ℚ) ≤ n := by exact_mod_cast hs2
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = max ((n : ℚ) - 2 * s - 1) 0 := ⟨_, rfl⟩
  rw [← ht]
  have ht0 : 0 ≤ t := ht ▸ le_max_right _ _
  have htU : t ≤ (n : ℚ) - 2 * s + 1 := ht ▸ max_le (by linarith) (by linarith)
  have hpos : 0 < t + s := by linarith
  have hAA1 : (s : ℚ) ^ (r + 1) - ((s : ℚ) - 1) ^ (r + 1) ≤
      ((s : ℚ) + 1) ^ (r + 1) - (s : ℚ) ^ (r + 1) := by
    have h := pow_slope r (a := (s : ℚ) - 1) (b := s) (c := s) (d := (s : ℚ) + 1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have e1 : (s : ℚ) + 1 - s = 1 := by ring
    have e2 : (s : ℚ) - ((s : ℚ) - 1) = 1 := by ring
    rw [e1, e2, mul_one, mul_one] at h
    exact h
  have hL3 : t ≤ s → t ^ (r + 1) + (s : ℚ) ^ (r + 1) ≤
      ((s : ℚ) ^ (r + 1) - ((s : ℚ) - 1) ^ (r + 1)) * (t + s) :=
    fun hts => lemma_3 (by omega) hS ht0 hts le_rfl
  refine ⟨max ((s : ℚ) ^ (r + 1) - ((s : ℚ) - 1) ^ (r + 1))
    ((t ^ (r + 1) + (s : ℚ) ^ (r + 1)) / (t + s)), le_max_left _ _, ?_, ?_, ?_⟩
  · refine max_le hAA1 ?_
    rw [div_le_iff₀ hpos]
    by_cases hts : t ≤ s
    · exact (hL3 hts).trans (mul_le_mul_of_nonneg_right hAA1 hpos.le)
    · rw [not_le] at hts
      have htn : t = (n : ℚ) - 2 * s - 1 := by
        rw [ht]
        apply max_eq_left
        by_contra h
        rw [not_le] at h
        rw [ht, max_eq_right h.le] at hts
        linarith
      have hn3 : s + 1 ≤ n / 2 := by
        have : (2 * s + 2 : ℚ) < n := by linarith
        have : 2 * s + 2 < n := by exact_mod_cast this
        omega
      have h1 := hΔ1 hn3
      have e := delta_identity_succ (r + 1) n s
      have h0 : F_fam (r + 1) n (s + 1) - F_fam (r + 1) n s ≤ 0 := by linarith
      rw [e] at h0
      have h0' : ((n : ℚ) - 2 * s - 1) ^ (r + 1) + ((s : ℚ) + 1) ^ (r + 1) -
          ((n : ℚ) - s) * (((s : ℚ) + 1) ^ (r + 1) - (s : ℚ) ^ (r + 1)) ≤ 0 := by
        exact_mod_cast h0
      rw [htn]
      linarith
  · exact (div_le_iff₀ hpos).mp (le_max_right _ _)
  · rw [max_mul_of_nonneg _ _ (by linarith)]
    refine max_le hD ?_
    by_cases hts : t ≤ s
    · have hψ : (t ^ (r + 1) + (s : ℚ) ^ (r + 1)) / (t + s) ≤
          (s : ℚ) ^ (r + 1) - ((s : ℚ) - 1) ^ (r + 1) := (div_le_iff₀ hpos).mpr (hL3 hts)
      exact (mul_le_mul_of_nonneg_right hψ (by linarith)).trans hD
    · rw [not_le] at hts
      have hm := psi_mono r (by linarith : (0 : ℚ) ≤ s) hts.le htU
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      exact hm

/-- The bound `F(σ) ≤ F(n,s)` from a multiplier `c` with the four properties of `exists_c`. -/
theorem core_bound {q : ℕ} (hq : Odd q) {n s : ℕ} (hs1 : 1 ≤ s) (hs2 : 2 * s ≤ n) (c : ℚ)
    (hcA : (s : ℚ) ^ q - ((s : ℚ) - 1) ^ q ≤ c) (hcA1 : c ≤ ((s : ℚ) + 1) ^ q - (s : ℚ) ^ q)
    (hct : (max ((n : ℚ) - 2 * s - 1) 0) ^ q + (s : ℚ) ^ q ≤
      c * (max ((n : ℚ) - 2 * s - 1) 0 + s))
    (hcU : c * (((n : ℚ) - 2 * s + 1) + s) ≤ ((n : ℚ) - 2 * s + 1) ^ q + (s : ℚ) ^ q)
    (σ : Equiv.Perm (Fin n)) : (F_perm q n σ : ℚ) ≤ F_fam q n s := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  have hS : (1 : ℚ) ≤ s := by exact_mod_cast hs1
  have hns : (2 * s : ℚ) ≤ n := by exact_mod_cast hs2
  obtain ⟨M, hM⟩ : ∃ M : ℚ, M = c * s - (s : ℚ) ^ (r + 1) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    have h := mul_le_mul_of_nonneg_right ((A_ge r hS).trans hcA) (by linarith : (0 : ℚ) ≤ s)
    rw [pow_succ] at hM
    rw [hM]
    linarith
  -- nonpositive displacements
  have hneg : ∀ j : ℕ, (-(j : ℚ)) ^ (r + 1) - c * (-(j : ℚ)) ≤ M := by
    intro j
    rw [hq.neg_pow, hM]
    rcases lt_trichotomy j s with hj | hj | hj
    · have hj' : (j : ℚ) + 1 ≤ s := by exact_mod_cast hj
      have h := pow_slope r (a := (j : ℚ)) (b := s) (c := (s : ℚ) - 1) (d := s) (by positivity)
        (by linarith) (by linarith) (by linarith) le_rfl
      have e : (s : ℚ) - ((s : ℚ) - 1) = 1 := by ring
      rw [e, mul_one] at h
      have h2 := mul_le_mul_of_nonneg_right hcA (by linarith : (0 : ℚ) ≤ s - j)
      linarith
    · subst hj
      linarith
    · have hj' : (s : ℚ) + 1 ≤ j := by exact_mod_cast hj
      have h := pow_slope r (a := (s : ℚ)) (b := (s : ℚ) + 1) (c := s) (d := j) (by positivity)
        (by linarith) (by linarith) le_rfl hj'
      have e : (s : ℚ) + 1 - s = 1 := by ring
      rw [e, mul_one] at h
      have h2 := mul_le_mul_of_nonneg_right hcA1 (by linarith : (0 : ℚ) ≤ j - s)
      linarith
  -- U = n - 2s + 1
  have hhU : M ≤ ((n : ℚ) - 2 * s + 1) ^ (r + 1) - c * ((n : ℚ) - 2 * s + 1) := by
    rw [hM]; linarith
  have hcU' : c * ((n : ℚ) - 2 * s + 1) ≤ ((n : ℚ) - 2 * s + 1) ^ (r + 1) := by linarith
  have hht : (max ((n : ℚ) - 2 * s - 1) 0) ^ (r + 1) - c * max ((n : ℚ) - 2 * s - 1) 0 ≤ M := by
    rw [hM]; linarith
  -- the function `max (h - M) 0`
  obtain ⟨φ, hφ⟩ : ∃ φ : ℚ → ℚ, φ = fun x => max (x ^ (r + 1) - c * x - M) 0 := ⟨_, rfl⟩
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by rw [hφ]; exact le_max_right _ _
  have hconv : ConvexOn ℚ (Set.Ici 0) φ := by
    have hlin : ConvexOn ℚ (Set.Ici 0) (fun x : ℚ => -(c * x) - M) := by
      refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul]
      apply le_of_eq
      linear_combination M * hab
    have e : (fun x : ℚ => x ^ (r + 1) - c * x - M) =
        (fun x : ℚ => x ^ (r + 1)) + (fun x : ℚ => -(c * x) - M) := by
      funext x
      simp only [Pi.add_apply]
      ring
    have h1 : ConvexOn ℚ (Set.Ici 0) (fun x : ℚ => x ^ (r + 1) - c * x - M) := by
      rw [e]; exact (convexOn_pow (r + 1)).add hlin
    rw [hφ]
    exact h1.sup (convexOn_const 0 (convex_Ici 0))
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    intro x hx y hy hxy
    rw [hφ]
    simp only
    by_cases hx1 : x ^ (r + 1) - c * x - M ≤ 0
    · rw [max_eq_right hx1]
      exact le_max_right _ _
    · rw [not_le] at hx1
      have hxpos : 0 < x := by
        rcases (show (0 : ℚ) ≤ x from hx).eq_or_lt with h | h
        · subst h; simp at hx1; linarith
        · exact h
      have := h_mono (c := c) r hxpos hxy (by linarith)
      exact max_le_max (by linarith) le_rfl
  -- the comparison sequence
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℚ, p = fun i : ℕ => max ((n : ℚ) - 2 * (i : ℚ) - 1) 0 := ⟨_, rfl⟩
  have hp0 : ∀ i, 0 ≤ p i := fun i => by rw [hp]; exact le_max_right _ _
  have hpanti : ∀ i j, i ≤ j → p j ≤ p i := by
    intro i j hij
    rw [hp]
    have : (i : ℚ) ≤ j := by exact_mod_cast hij
    exact max_le_max (by linarith) le_rfl
  -- displacements
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℚ, d = fun k => (k.val : ℚ) - ((σ k).val : ℚ) := ⟨_, rfl⟩
  have hF : (F_perm (r + 1) n σ : ℚ) = ∑ k, d k ^ (r + 1) := by
    rw [hd]; simp only [F_perm]; push_cast; rfl
  have hsum0 : ∑ k, d k = 0 := by
    rw [hd]
    simp only
    rw [sum_sub_distrib, Equiv.sum_comp σ (fun k => (k.val : ℚ)), sub_self]
  have hterm : ∀ k, d k ^ (r + 1) - c * d k ≤ M + φ (max (d k) 0) := by
    intro k
    by_cases hdk : 0 < d k
    · rw [max_eq_left hdk.le, hφ]
      simp only
      linarith [le_max_left (d k ^ (r + 1) - c * d k - M) 0]
    · rw [not_lt] at hdk
      have hle : (k.val : ℕ) ≤ (σ k).val := by
        have : (k.val : ℚ) ≤ (σ k).val := by rw [hd] at hdk; simp only at hdk; linarith
        exact_mod_cast this
      have e : d k = -(((σ k).val - k.val : ℕ) : ℚ) := by
        rw [hd, Nat.cast_sub hle]; ring
      rw [e]
      linarith [hneg ((σ k).val - k.val), hφ0 (max (-(((σ k).val - k.val : ℕ) : ℚ)) 0)]
  -- subfamily bound for the positive parts
  have hsubfam : ∀ S' ⊆ (univ : Finset (Fin n)),
      ∑ k ∈ S', max (d k) 0 ≤ ∑ i ∈ range S'.card, p i := by
    intro S' _
    have e : ∑ k ∈ S', max (d k) 0 = ∑ k ∈ S'.filter (fun k => 0 < d k), d k := by
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      split_ifs with h
      · exact max_eq_left h.le
      · exact max_eq_right (not_lt.mp h)
    rw [e]
    obtain ⟨F, hF⟩ : ∃ F, F = S'.filter (fun k => 0 < d k) := ⟨_, rfl⟩
    have hFc : F.card ≤ S'.card := by rw [hF]; exact card_filter_le _ _
    rw [← hF]
    obtain ⟨hb1, -⟩ := partial_sum_bound σ F _ rfl
    have hcast : ∑ k ∈ F, d k = ((∑ k ∈ F, ((k.val : ℤ) - ((σ k).val : ℤ)) : ℤ) : ℚ) := by
      rw [hd]; push_cast; rfl
    have hb1' : ∑ k ∈ F, d k ≤ (F.card : ℚ) * ((n : ℚ) - F.card) := by
      rw [hcast]; exact_mod_cast hb1
    rw [← sum_range_odd_desc (R := ℚ)] at hb1'
    refine hb1'.trans ((sum_le_sum fun i _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hFc)
        (fun i _ _ => hp0 i)))
    rw [hp]
    exact le_max_left _ _
  have hmaj := weak_majorization_finset hconv hmono univ (fun k => max (d k) 0) p
    (fun k _ => le_max_right _ _) (fun i j hij _ => hpanti i j hij) (fun i _ => hp0 i) hsubfam
  rw [card_univ, Fintype.card_fin] at hmaj
  -- evaluation of `∑ φ(p_i)`
  have hsn : s ≤ n := by omega
  have hsplit : ∑ i ∈ range n, φ (p i) =
      ∑ i ∈ range s, φ (p i) + ∑ i ∈ range (n - s), φ (p (s + i)) := by
    rw [← sum_range_add, Nat.add_sub_cancel' hsn]
  have htail : ∑ i ∈ range (n - s), φ (p (s + i)) = 0 := by
    apply sum_eq_zero
    intro i _
    apply le_antisymm _ (hφ0 _)
    have hle : p (s + i) ≤ max ((n : ℚ) - 2 * s - 1) 0 := by
      rw [hp]; push_cast
      exact max_le_max (by linarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)]) le_rfl
    have h1 := hmono (hp0 (s + i)) (le_max_right _ _ : (0 : ℚ) ≤ max ((n : ℚ) - 2 * s - 1) 0) hle
    have h2 : φ (max ((n : ℚ) - 2 * s - 1) 0) = 0 := by
      rw [hφ]; exact max_eq_right (by linarith)
    linarith
  have hhead : ∀ i ∈ range s, φ (p i) =
      ((n : ℚ) - 2 * i - 1) ^ (r + 1) - c * ((n : ℚ) - 2 * i - 1) - M := by
    intro i hi
    rw [mem_range] at hi
    have hi' : (i : ℚ) + 1 ≤ s := by exact_mod_cast hi
    have hpi : p i = (n : ℚ) - 2 * i - 1 := by rw [hp]; exact max_eq_left (by linarith)
    rw [hφ, hpi]
    have hU1 : (0 : ℚ) < (n : ℚ) - 2 * s + 1 := by linarith
    have := h_mono r hU1 (by linarith : (n : ℚ) - 2 * s + 1 ≤ (n : ℚ) - 2 * i - 1) hcU'
    exact max_eq_left (by linarith)
  rw [hsplit, htail, add_zero, sum_congr rfl hhead] at hmaj
  have hP : ∑ i ∈ range s, ((n : ℚ) - 2 * i - 1) = s * (n - s) := sum_range_odd_desc n s
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hP, sum_const, card_range, nsmul_eq_mul]
    at hmaj
  have hmain : ∑ k, d k ^ (r + 1) ≤ n * M + ∑ k, φ (max (d k) 0) := by
    calc ∑ k, d k ^ (r + 1) = ∑ k, (d k ^ (r + 1) - c * d k) := by
          rw [sum_sub_distrib, ← mul_sum, hsum0, mul_zero, sub_zero]
      _ ≤ ∑ k, (M + φ (max (d k) 0)) := sum_le_sum fun k _ => hterm k
      _ = n * M + ∑ k, φ (max (d k) 0) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hF]
  simp only [F_fam]
  push_cast
  rw [hM] at hmaj hmain
  nlinarith [hmain, hmaj]

/-- A local maximiser `s` of `F_fam q n` on `[1, n/2]` bounds every permutation. -/
theorem bound_of_delta {q : ℕ} (hq : Odd q) {n s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ n / 2)
    (hΔ : F_fam q n (s - 1) ≤ F_fam q n s)
    (hΔ1 : s + 1 ≤ n / 2 → F_fam q n (s + 1) ≤ F_fam q n s) (σ : Equiv.Perm (Fin n)) :
    F_perm q n σ ≤ F_fam q n s := by
  have hs2' : 2 * s ≤ n := by omega
  obtain ⟨c, h1, h2, h3, h4⟩ := exists_c hq hs1 hs2' hΔ hΔ1
  exact_mod_cast core_bound hq hs1 hs2' c h1 h2 h3 h4 σ

theorem F_fam_zero {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : F_fam q n 0 = 0 := by
  simp [F_fam, zero_pow (by omega : q ≠ 0)]

theorem F_fam_one_nonneg {q : ℕ} (hq : 1 ≤ q) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ F_fam q n 1 := by
  simp only [F_fam, sum_range_one]
  push_cast
  have h1 : (1 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have := le_self_pow₀ h1 (by omega : q ≠ 0)
  simp only [sub_zero, one_pow, mul_one]
  linarith

/-! ## Main theorems -/

/-- For odd `q` and `n ≥ 2` there is `s ∈ [1, n/2]` whose shift-and-reverse permutation
dominates every permutation. -/
theorem pain_odd_power_bound {q : ℕ} (hq : Odd q) {n : ℕ} (hn : 2 ≤ n) :
    ∃ s, ∃ (_ : 1 ≤ s) (h2 : s ≤ n / 2), ∀ σ : Equiv.Perm (Fin n),
      F_perm q n σ ≤ F_fam q n s ∧
        F_perm q n σ ≤ F_perm q n (shiftRevPerm n s (h2.trans (Nat.div_le_self n 2))) := by
  obtain ⟨s, hs, hmax⟩ := exists_max_image (Icc 1 (n / 2)) (F_fam q n) (icc_nonempty hn)
  rw [mem_Icc] at hs
  have hq1 : 1 ≤ q := hq.pos
  have hΔ : F_fam q n (s - 1) ≤ F_fam q n s := by
    rcases Nat.lt_or_ge 1 s with h | h
    · exact hmax _ (mem_Icc.mpr ⟨by omega, by omega⟩)
    · have : s = 1 := by omega
      subst this
      rw [show 1 - 1 = 0 from rfl, F_fam_zero hq1]
      exact F_fam_one_nonneg hq1 hn
  have hΔ1 : s + 1 ≤ n / 2 → F_fam q n (s + 1) ≤ F_fam q n s :=
    fun h => hmax _ (mem_Icc.mpr ⟨by omega, h⟩)
  refine ⟨s, hs.1, hs.2, fun σ => ?_⟩
  have hb := bound_of_delta hq hs.1 hs.2 hΔ hΔ1 σ
  exact ⟨hb, by rw [F_perm_shiftRevPerm hq]; exact hb⟩

/-- **Pain's conjecture for odd powers.** The maximum of `F_{q,n}` over `S_n` equals the
maximum over the shift-and-reverse family `σ_{n,s}`, `1 ≤ s ≤ ⌊n/2⌋`. -/
theorem pain_odd_power_conjecture {q : ℕ} (hq : Odd q) {n : ℕ} (hn : 2 ≤ n) :
    Finset.univ.sup' Finset.univ_nonempty (F_perm q n) =
      (Finset.Icc 1 (n / 2)).sup' (icc_nonempty hn) (F_fam q n) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro σ _
    obtain ⟨s, h1, h2, hb⟩ := pain_odd_power_bound hq hn
    exact (hb σ).1.trans (le_sup' (F_fam q n) (mem_Icc.mpr ⟨h1, h2⟩))
  · apply Finset.sup'_le
    intro s hs
    rw [mem_Icc] at hs
    rw [← F_perm_shiftRevPerm hq n s (hs.2.trans (Nat.div_le_self n 2))]
    exact le_sup' (F_perm q n) (mem_univ _)

/-- **Corollary.** Any `s ∈ [1, n/2]` with `Δ(s) ≥ 0` and (`s + 1 ≤ n/2 → Δ(s+1) ≤ 0`) is a
global maximiser, where `Δ(s) = u^q + s^q - (u+s)(s^q - (s-1)^q)` and `u = n - 2s + 1`. -/
theorem pain_odd_power_characterization {q : ℕ} (hq : Odd q) {n : ℕ} (hn : 2 ≤ n) {s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ n / 2)
    (hΔ : 0 ≤ ((n : ℤ) - 2 * s + 1) ^ q + (s : ℤ) ^ q -
      ((n : ℤ) - s + 1) * ((s : ℤ) ^ q - ((s : ℤ) - 1) ^ q))
    (hΔ1 : s + 1 ≤ n / 2 → ((n : ℤ) - 2 * s - 1) ^ q + ((s : ℤ) + 1) ^ q -
      ((n : ℤ) - s) * (((s : ℤ) + 1) ^ q - (s : ℤ) ^ q) ≤ 0) :
    (∀ σ : Equiv.Perm (Fin n), F_perm q n σ ≤ F_fam q n s) ∧
      Finset.univ.sup' Finset.univ_nonempty (F_perm q n) = F_fam q n s ∧
      (Finset.Icc 1 (n / 2)).sup' (icc_nonempty hn) (F_fam q n) = F_fam q n s := by
  have hD : F_fam q n (s - 1) ≤ F_fam q n s := by
    have := delta_identity q n s hs1; linarith
  have hD1 : s + 1 ≤ n / 2 → F_fam q n (s + 1) ≤ F_fam q n s := by
    intro h
    have := delta_identity_succ q n s
    linarith [hΔ1 h]
  have hb := bound_of_delta hq hs1 hs2 hD hD1
  have hsup : Finset.univ.sup' Finset.univ_nonempty (F_perm q n) = F_fam q n s := by
    apply le_antisymm (Finset.sup'_le _ _ fun σ _ => hb σ)
    rw [← F_perm_shiftRevPerm hq n s (hs2.trans (Nat.div_le_self n 2))]
    exact le_sup' (F_perm q n) (mem_univ _)
  exact ⟨hb, hsup, by rw [← pain_odd_power_conjecture hq hn]; exact hsup⟩

end PainOddPowerMax
