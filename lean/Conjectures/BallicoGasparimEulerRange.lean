import Mathlib

/-!
# Width and height of rank-2 bundles on `Z_k` (Ballico–Gasparim–Rubilar, Question 19)

Let `Z_k = Tot(𝒪_{ℙ¹}(-k))`. A rank-2 bundle `E` on `Z_k` with `c₁(E) = 0` and splitting type
`(j, -j)` has local width `w_k(E)` and height `h_k(E)`. Theorem 1 of the accompanying paper
reduces `(w_k(E), h_k(E))` to `k`-admissible balancing sequences (Definition 5.1) and shows that
every such sequence is realized by a bundle. This file takes that combinatorial description as the
model and proves, for every `k ≥ 1`:

* the line-bundle identities, convexity and step inequalities of Lemma 4.2;
* the exact positive-tail width intervals (Lemma 6.1);
* the exact realizable set `𝓡(k, j)` (Theorem 2), in existential and envelope form;
* Question 19 has a negative answer for every `j ≥ k + 2`, with both opposite corners of the
  Ballico–Gasparim–Köppe rectangle missing (Theorem 3(1));
* the `k = 1` statements contradicting Ballico–Gasparim (2003), Theorem 0.2 and
  Proposition 0.4 (iii) ⇒ (i), and the exact sets `𝓡(1,3)`, `𝓡(2,4)`, `𝓡(3,6)`;
* the exact set `𝓡_all(k)` over all splitting types (Theorem 3(3));
* every value of the local Euler characteristic between the sharp bounds is attained, and the
  exact instanton charge spectrum for `k ≥ 2` (Theorem 4).

The geometric inputs (the cohomological expressions of Lemma 4.1, the bundle/sequence
correspondence of Theorem 1, and the Čech block-matrix formula of Theorem 5) are proved in the
paper only.
-/

namespace BallicoGasparimEulerRange

open Finset

/-! ### Line-bundle invariants -/

/-- `w_k(𝒪(d)) = ∑_{u=1}^{d} ⌊u/k⌋` (Lemma 4.2(1)); zero for `d ≤ 0`. -/
def fw (k d : ℤ) : ℤ := ∑ u ∈ range d.toNat, ((u : ℤ) + 1) / k

/-- `h_k(𝒪(t)) = ∑_{r ≥ 0} max(-t-1-rk, 0)` (Lemma 4.2(4)); terms with `r ≥ -t` vanish. -/
def hl (k t : ℤ) : ℤ := ∑ r ∈ range (-t).toNat, max (-t - 1 - (r : ℤ) * k) 0

/-- `g_k(S) = w_k(𝒪(⌈S/2⌉)) + w_k(𝒪(⌊S/2⌋))`. -/
def g (k S : ℤ) : ℤ := fw k (S - S / 2) + fw k (S / 2)

/-- `Hs k c m = ∑_{i<m} (c - i k)`; `Hs k (j - 1) m` is `H_max(k, j; m)` of Theorem 2. -/
def Hs (k c : ℤ) (m : ℕ) : ℤ := ∑ i ∈ range m, (c - (i : ℤ) * k)

/-- The sharp lower bound `w_min(k)` of Ballico–Gasparim–Köppe: `1` for `k = 1`, else `0`. -/
def wMin (k : ℤ) : ℤ := if k = 1 then 1 else 0

variable {k : ℤ}

/-! ### Lemma 4.2: identities for `w_k(𝒪(d))` -/

theorem fw_of_nonpos {d : ℤ} (hd : d ≤ 0) : fw k d = 0 := by
  simp [fw, Int.toNat_of_nonpos hd]

theorem fw_nonneg (hk : 0 < k) (d : ℤ) : 0 ≤ fw k d :=
  Finset.sum_nonneg (fun u _ => Int.ediv_nonneg (by positivity) hk.le)

theorem fw_succ (k : ℤ) {d : ℤ} (hd : 0 ≤ d) : fw k (d + 1) = fw k d + (d + 1) / k := by
  have h1 : (d + 1).toNat = d.toNat + 1 := by
    have := Int.toNat_of_nonneg hd
    have := Int.toNat_of_nonneg (show 0 ≤ d + 1 by omega)
    omega
  unfold fw
  rw [h1, Finset.sum_range_succ, Int.toNat_of_nonneg hd]

/-- Step-`1` difference: `f_k(d) - f_k(d-1) = ⌊max(d,0)/k⌋`. -/
theorem fw_sub_one (k d : ℤ) : fw k d = fw k (d - 1) + max d 0 / k := by
  rcases le_or_gt d 0 with hd | hd
  · rw [fw_of_nonpos hd, fw_of_nonpos (show d - 1 ≤ 0 by omega), max_eq_right hd]; simp
  · have := fw_succ k (d := d - 1) (by omega)
    rw [sub_add_cancel] at this
    rw [max_eq_left hd.le]; exact this

theorem fw_of_lt {d : ℤ} (hd : d < k) : fw k d = 0 := by
  unfold fw
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.mem_range] at hu
  have h1 : (u : ℤ) < d := Int.lt_toNat.mp hu
  exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)

/-- Step-`k` identity: `f_k(d + k) = f_k(d) + max(d + 1, 0)` (Lemma 4.2(2)). -/
theorem fw_add_k (hk : 0 < k) (d : ℤ) : fw k (d + k) = fw k d + max (d + 1) 0 := by
  rcases lt_or_ge d 0 with hd | hd
  · rw [fw_of_lt (show d + k < k by omega), fw_of_nonpos hd.le,
      max_eq_right (show d + 1 ≤ 0 by omega)]
    ring
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    clear hd
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add]
      rw [fw_sub_one k k, fw_of_lt (show k - 1 < k by omega), fw_of_nonpos (le_refl (0:ℤ)),
        max_eq_left hk.le, Int.ediv_self hk.ne']
      norm_num
    | succ n ih =>
      push_cast
      rw [show (n : ℤ) + 1 + k = ((n : ℤ) + k) + 1 by ring, fw_succ k (show (0:ℤ) ≤ n + k by omega),
        ih, fw_succ k (show (0:ℤ) ≤ n by positivity),
        show (n : ℤ) + k + 1 = ((n : ℤ) + 1) + 1 * k by ring, Int.add_mul_ediv_right _ _ hk.ne',
        max_eq_left (show (0:ℤ) ≤ n + 1 by positivity),
        max_eq_left (show (0:ℤ) ≤ n + 1 + 1 by positivity)]
      ring

theorem fw_self (hk : 0 < k) : fw k k = 1 := by
  have := fw_add_k hk 0
  simp only [zero_add] at this
  rw [fw_of_nonpos (le_refl (0:ℤ)), max_eq_left (zero_le_one' ℤ)] at this
  linarith

theorem fw_mono (hk : 0 < k) {x y : ℤ} (hxy : x ≤ y) : fw k x ≤ fw k y := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
  have hy : y = x + n := by omega
  subst hy
  clear hn hxy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fw_sub_one k (x + ((n + 1 : ℕ) : ℤ)), show x + ((n + 1 : ℕ) : ℤ) - 1 = x + n by push_cast; ring]
    have := Int.ediv_nonneg (le_max_right (x + ((n + 1 : ℕ) : ℤ)) 0) hk.le
    linarith

private theorem fw_diff_mono (hk : 0 < k) {x y : ℤ} (hxy : x ≤ y) :
    fw k (x + 1) - fw k x ≤ fw k (y + 1) - fw k y := by
  have h1 := fw_sub_one k (x + 1)
  have h2 := fw_sub_one k (y + 1)
  simp only [add_sub_cancel_right] at h1 h2
  have := Int.ediv_le_ediv hk (max_le_max (show x + 1 ≤ y + 1 by omega) (le_refl (0:ℤ)))
  linarith

private theorem fw_convex_aux (hk : 0 < k) {y1 y2 : ℤ} (hy : y1 ≤ y2) :
    ∀ n : ℕ, ∀ a b : ℤ, y1 - a = n → y2 ≤ b → a + b = y1 + y2 →
      fw k y1 + fw k y2 ≤ fw k a + fw k b := by
  intro n
  induction n with
  | zero =>
    intro a b hn _ hab
    have e1 : a = y1 := by push_cast at hn; linarith
    have e2 : b = y2 := by linarith
    rw [e1, e2]
  | succ n ih =>
    intro a b hn hb hab
    push_cast at hn
    have h' := ih (a + 1) (b - 1) (by linarith) (by linarith) (by linarith)
    have hd := fw_diff_mono hk (x := a) (y := b - 1) (by linarith)
    rw [sub_add_cancel] at hd
    linarith

/-- Discrete convexity (Lemma 4.2(3)). -/
theorem fw_convex (hk : 0 < k) {x1 x2 y1 y2 : ℤ} (h1 : x1 ≤ y1) (h2 : y1 ≤ x2) (h3 : x1 ≤ y2)
    (h4 : y2 ≤ x2) (hs : y1 + y2 = x1 + x2) : fw k y1 + fw k y2 ≤ fw k x1 + fw k x2 := by
  rcases le_total y1 y2 with hy | hy
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h1)
    exact fw_convex_aux hk hy n x1 x2 (by omega) h4 (by omega)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h3)
    have := fw_convex_aux hk hy n x1 x2 (by omega) h2 (by omega)
    linarith

/-! ### The balanced function `g_k` -/

theorem g_le (hk : 0 < k) (x y : ℤ) : g k (x + y) ≤ fw k x + fw k y := by
  unfold g
  rcases le_total x y with h | h
  · have := fw_convex hk (x1 := x) (x2 := y) (y1 := (x + y) / 2) (y2 := x + y - (x + y) / 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    linarith
  · have := fw_convex hk (x1 := y) (x2 := x) (y1 := (x + y) / 2) (y2 := x + y - (x + y) / 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    linarith

theorem g_mono (hk : 0 < k) {S T : ℤ} (h : S ≤ T) : g k S ≤ g k T := by
  unfold g
  exact add_le_add (fw_mono hk (by omega)) (fw_mono hk (by omega))

theorem g_nonneg (hk : 0 < k) (S : ℤ) : 0 ≤ g k S :=
  add_nonneg (fw_nonneg hk _) (fw_nonneg hk _)

theorem g_of_le {X : ℤ} (hX : X ≤ 2 * k - 2) : g k X = 0 := by
  simp [g, fw_of_lt (show X - X / 2 < k by omega), fw_of_lt (show X / 2 < k by omega)]

theorem g_self (hk : 1 ≤ k) : g k k = wMin k := by
  unfold wMin
  split_ifs with h
  · subst h
    have e : g 1 1 = fw 1 1 + fw 1 0 := by simp [g]
    rw [e, fw_self one_pos, fw_of_nonpos (le_refl (0:ℤ))]
    norm_num
  · exact g_of_le (by omega)

theorem g_two_mul (hk : 0 < k) : g k (2 * k) = 2 := by
  unfold g
  rw [show 2 * k - 2 * k / 2 = k by omega, show 2 * k / 2 = k by omega, fw_self hk]
  norm_num

/-- Lemma 4.2(5): `g_k(S + k) - g_k(S) ≥ ⌊(S - k)/2⌋ + 1` for `S ≥ k`. -/
theorem g_step (hk : 1 ≤ k) {S : ℤ} (hS : k ≤ S) : (S - k) / 2 + 1 ≤ g k (S + k) - g k S := by
  have hk0 : (0:ℤ) < k := by omega
  have hc := fw_convex hk0 (x1 := (S - k) / 2) (x2 := (S - k) - (S - k) / 2 + k) (y1 := S / 2)
    (y2 := S - S / 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e1 := fw_add_k hk0 ((S - k) / 2)
  have e2 := fw_add_k hk0 ((S - k) - (S - k) / 2)
  rw [max_eq_left (show (0:ℤ) ≤ (S - k) / 2 + 1 by omega)] at e1
  rw [max_eq_left (show (0:ℤ) ≤ (S - k) - (S - k) / 2 + 1 by omega)] at e2
  have eg : g k (S + k) = fw k ((S - k) - (S - k) / 2 + k) + fw k ((S - k) / 2 + k) := by
    unfold g
    rw [show S + k - (S + k) / 2 = (S - k) - (S - k) / 2 + k by omega,
      show (S + k) / 2 = (S - k) / 2 + k by omega]
  have eS : g k S = fw k (S - S / 2) + fw k (S / 2) := rfl
  rw [eg, eS]
  linarith

/-- Lemma 4.2(6): `g_k(x + k) ≤ f_k(x) + 1`; with `x = mk` this is the bridging inequality. -/
theorem g_bridge (hk : 0 < k) (x : ℤ) : g k (x + k) ≤ fw k x + 1 := by
  have := g_le hk x k
  rw [fw_self hk] at this
  exact this

theorem wMin_le_fw (hk : 1 ≤ k) {d : ℤ} (hd : 1 ≤ d) : wMin k ≤ fw k d := by
  have hk0 : (0:ℤ) < k := by omega
  unfold wMin
  split_ifs with h
  · subst h
    have := fw_mono one_pos hd
    rw [fw_self one_pos] at this
    exact this
  · exact fw_nonneg hk0 d

theorem wMin_bounds : 0 ≤ wMin k ∧ wMin k ≤ 1 := by
  unfold wMin; split_ifs <;> norm_num

/-! ### Lemma 4.2(4): identities for `h_k(𝒪(t))` -/

theorem hl_nonneg (k t : ℤ) : 0 ≤ hl k t :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem hl_of_nonneg {t : ℤ} (ht : 0 ≤ t) : hl k t = 0 := by
  simp [hl, Int.toNat_of_nonpos (show -t ≤ 0 by omega)]

private theorem hl_sum_eq (hk : 0 < k) (t : ℤ) : ∀ N : ℕ, (-t).toNat ≤ N →
    ∑ r ∈ Finset.range N, max (-t - 1 - (r : ℤ) * k) 0 = hl k t := by
  intro N
  induction N with
  | zero => intro hN; rw [hl, Nat.le_zero.mp hN]
  | succ N ih =>
    intro hN
    rcases Nat.lt_or_ge N (-t).toNat with hlt | hge
    · have : (-t).toNat = N + 1 := by omega
      rw [hl, this]
    · rw [Finset.sum_range_succ, ih hge]
      have h1 : -t ≤ (N : ℤ) := Int.toNat_le.mp hge
      have h2 : (N : ℤ) ≤ (N : ℤ) * k := by nlinarith
      rw [max_eq_right (show -t - 1 - (N : ℤ) * k ≤ 0 by linarith)]
      ring

/-- `h_k(𝒪(t)) = max(-t-1, 0) + h_k(𝒪(t + k))`. -/
theorem hl_rec (hk : 0 < k) (t : ℤ) : hl k t = max (-t - 1) 0 + hl k (t + k) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [hl_of_nonneg ht, hl_of_nonneg (show 0 ≤ t + k by omega),
      max_eq_right (show -t - 1 ≤ 0 by omega)]
    ring
  · have hpos : 0 < (-t).toNat := Int.lt_toNat.mpr (by push_cast; omega)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (-t).toNat = n + 1 := ⟨(-t).toNat - 1, by omega⟩
    have hle : (-(t + k)).toNat ≤ n := by
      rw [Int.toNat_le]
      have := Int.toNat_of_nonneg (show 0 ≤ -t by omega)
      omega
    rw [hl, hn, Finset.sum_range_succ', ← hl_sum_eq hk (t + k) n hle]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    push_cast
    ring

theorem hl_eq_zero (hk : 0 < k) {t : ℤ} (ht : -1 ≤ t) : hl k t = 0 := by
  rcases le_or_gt 0 t with h | h
  · exact hl_of_nonneg h
  · rw [hl_rec hk, max_eq_right (show -t - 1 ≤ 0 by omega), hl_of_nonneg (show 0 ≤ t + k by omega)]
    ring

theorem hl_pos (hk : 0 < k) {t : ℤ} (ht : t ≤ -2) : 1 ≤ hl k t := by
  rw [hl_rec hk, max_eq_left (show (0:ℤ) ≤ -t - 1 by omega)]
  have := hl_nonneg k (t + k)
  linarith

/-- `h_k(𝒪(t)) = w_k(𝒪(k - 2 - t))`. -/
theorem hl_eq_fw (hk : 0 < k) (t : ℤ) : hl k t = fw k (k - 2 - t) := by
  have key : ∀ n : ℕ, ∀ t : ℤ, -t ≤ n → hl k t = fw k (k - 2 - t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [hl_eq_zero hk (show -1 ≤ t by omega), fw_of_lt (show k - 2 - t < k by omega)]
    | succ n ih =>
      intro t ht
      rcases le_or_gt (-1) t with h | h
      · rw [hl_eq_zero hk h, fw_of_lt (show k - 2 - t < k by omega)]
      · rw [hl_rec hk, ih (t + k) (by push_cast at ht; omega),
          max_eq_left (show (0:ℤ) ≤ -t - 1 by omega),
          show k - 2 - (t + k) = -2 - t by ring, show k - 2 - t = (-2 - t) + k by ring,
          fw_add_k hk, max_eq_left (show (0:ℤ) ≤ -2 - t + 1 by omega)]
        ring
  exact key (-t).toNat t (Int.self_le_toNat _)

theorem hl_anti (hk : 0 < k) {x y : ℤ} (hxy : x ≤ y) : hl k y ≤ hl k x := by
  rw [hl_eq_fw hk, hl_eq_fw hk]
  exact fw_mono hk (by omega)

/-- `h_k(𝒪(-d)) = (d - 1) + h_k(𝒪(k - d))` for `d ≥ 1` (Lemma 4.2(4)). -/
theorem hl_neg (hk : 0 < k) {d : ℤ} (hd : 1 ≤ d) : hl k (-d) = (d - 1) + hl k (k - d) := by
  rw [hl_rec hk, show -d + k = k - d by ring, max_eq_left (show (0:ℤ) ≤ -(-d) - 1 by omega)]
  ring

/-- Closed form of `w_k(𝒪(d))` (Lemma 4.2(1)). -/
theorem fw_closed (hk : 0 < k) {d : ℤ} (hd : 0 ≤ d) :
    fw k d = (d + 1) * (d / k) - k * (d / k * (d / k + 1) / 2) := by
  have key : ∀ n : ℕ, ∀ d : ℤ, 0 ≤ d → d ≤ n →
      fw k d = (d + 1) * (d / k) - k * (d / k * (d / k + 1) / 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd hdn
      rcases lt_or_ge d k with h | h
      · rw [fw_of_lt h, Int.ediv_eq_zero_of_lt hd h]
        simp
      · have hq : (d - k) / k = d / k - 1 := by
          rw [show d - k = d + (-1) * k by ring, Int.add_mul_ediv_right _ _ hk.ne']
          ring
        have hX : d / k * (d / k + 1) / 2 = (d / k - 1) * (d / k) / 2 + d / k := by
          rw [show d / k * (d / k + 1) = (d / k - 1) * (d / k) + d / k * 2 by ring,
            Int.add_mul_ediv_right _ _ two_ne_zero]
        have hrec := fw_add_k hk (d - k)
        rw [sub_add_cancel, max_eq_left (show (0:ℤ) ≤ d - k + 1 by omega)] at hrec
        rw [hrec, ih (n - 1) (by omega) (d - k) (by omega) (by omega), hq, sub_add_cancel, hX]
        ring
  exact key d.toNat d hd (Int.self_le_toNat d)

/-- Closed form of `h_k(𝒪(-d))` with `n₁ = ⌊(d - 2)/k⌋` (Ballico–Gasparim–Köppe). -/
theorem hl_closed (hk : 0 < k) {d : ℤ} (hd : 2 ≤ d) :
    hl k (-d) = (d - 1) * ((d - 2) / k + 1) - k * ((d - 2) / k * ((d - 2) / k + 1) / 2) := by
  rw [hl_eq_fw hk, show k - 2 - -d = (d - 2) + 1 * k by ring, fw_closed hk (by omega),
    Int.add_mul_ediv_right _ _ hk.ne']
  have hX : ((d - 2) / k + 1) * ((d - 2) / k + 1 + 1) / 2 =
      (d - 2) / k * ((d - 2) / k + 1) / 2 + ((d - 2) / k + 1) := by
    rw [show ((d - 2) / k + 1) * ((d - 2) / k + 1 + 1) =
        (d - 2) / k * ((d - 2) / k + 1) + ((d - 2) / k + 1) * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero]
  rw [hX]
  ring

/-! ### The height sums `H_max` -/

theorem Hs_zero (k c : ℤ) : Hs k c 0 = 0 := by simp [Hs]

theorem Hs_one (k c : ℤ) : Hs k c 1 = c := by simp [Hs]

theorem Hs_succ (k c : ℤ) (m : ℕ) : Hs k c (m + 1) = c + Hs k (c - k) m := by
  unfold Hs
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)

theorem Hs_succ_right (k c : ℤ) (m : ℕ) : Hs k c (m + 1) = Hs k c m + (c - (m : ℤ) * k) := by
  unfold Hs
  rw [Finset.sum_range_succ]

/-- `H_max(k, j; m) = m(j - 1) - k m(m - 1)/2`, in doubled form. -/
theorem Hs_closed (k c : ℤ) (m : ℕ) : 2 * Hs k c m = 2 * m * c - k * m * (m - 1) := by
  induction m with
  | zero => simp [Hs_zero]
  | succ m ih =>
    rw [Hs_succ_right, mul_add, ih]
    push_cast
    ring

theorem Hs_mono {c c' : ℤ} (m : ℕ) (hcc : c ≤ c') : Hs k c m ≤ Hs k c' m :=
  Finset.sum_le_sum (fun i _ => by linarith)

theorem Hs_nonpos (hk : 0 ≤ k) {c : ℤ} (m : ℕ) (hc : c ≤ 0) : Hs k c m ≤ 0 :=
  Finset.sum_nonpos (fun i _ => by
    have : (0:ℤ) ≤ (i : ℤ) * k := mul_nonneg (by positivity) hk
    linarith)

theorem Hs_le_hl (hk : 0 < k) : ∀ (m : ℕ) (c : ℤ), Hs k c m ≤ hl k (-c - 1) := by
  intro m
  induction m with
  | zero => intro c; rw [Hs_zero]; exact hl_nonneg k _
  | succ m ih =>
    intro c
    rcases le_or_gt c 0 with hc | hc
    · exact le_trans (Hs_nonpos hk.le _ hc) (hl_nonneg k _)
    · rw [Hs_succ, hl_rec hk, max_eq_left (show (0:ℤ) ≤ -(-c - 1) - 1 by omega),
        show -c - 1 + k = -(c - k) - 1 by ring]
      have := ih (c - k)
      linarith

/-- `h_k(𝒪(-y-1))` is the sum `Hs k y p` of its positive terms. -/
theorem exists_Hs_eq_hl (hk : 0 < k) (y : ℤ) : ∃ p : ℕ, Hs k y p = hl k (-y - 1) ∧
    (p = 0 ∨ (1 ≤ y ∧ (p : ℤ) * k ≤ y + k - 1)) := by
  have key : ∀ n : ℕ, ∀ y : ℤ, y ≤ n → ∃ p : ℕ, Hs k y p = hl k (-y - 1) ∧
      (p = 0 ∨ (1 ≤ y ∧ (p : ℤ) * k ≤ y + k - 1)) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      exact ⟨0, by rw [Hs_zero, hl_eq_zero hk (show -1 ≤ -y - 1 by push_cast at hy; omega)],
        Or.inl rfl⟩
    | succ n ih =>
      intro y hy
      rcases le_or_gt y 0 with h | h
      · exact ⟨0, by rw [Hs_zero, hl_eq_zero hk (show -1 ≤ -y - 1 by omega)], Or.inl rfl⟩
      · obtain ⟨p, hp1, hp2⟩ := ih (y - k) (by push_cast at hy; omega)
        refine ⟨p + 1, ?_, Or.inr ⟨by omega, ?_⟩⟩
        · rw [Hs_succ, hp1, hl_rec hk (-y - 1), max_eq_left (show (0:ℤ) ≤ -(-y - 1) - 1 by omega),
            show -(y - k) - 1 = -y - 1 + k by ring]
          ring
        · rcases hp2 with h0 | ⟨_, h2⟩
          · subst h0; push_cast; linarith
          · push_cast; linarith
  exact key y.toNat y (Int.self_le_toNat y)

/-- `h_k(𝒪(-nk-1)) = Hs k (nk) n`. -/
theorem hl_mul (hk : 0 < k) (n : ℕ) : hl k (-((n : ℤ) * k) - 1) = Hs k ((n : ℤ) * k) n := by
  induction n with
  | zero => rw [Hs_zero]; exact hl_eq_zero hk (by norm_num)
  | succ n ih =>
    have hnk : (0:ℤ) ≤ (n : ℤ) * k := mul_nonneg (by positivity) hk.le
    rw [hl_rec hk, Hs_succ,
      show -(((n + 1 : ℕ) : ℤ) * k) - 1 + k = -((n : ℤ) * k) - 1 by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) * k - k = (n : ℤ) * k by push_cast; ring, ih,
      max_eq_left (show (0:ℤ) ≤ -(-(((n + 1 : ℕ) : ℤ) * k) - 1) - 1 by push_cast; linarith)]
    ring

/-- A least argument `e ≤ d` with `w ≤ f_k(e)`. -/
theorem exists_min_arg {w d : ℤ} (hd : 0 ≤ d) (hw : w ≤ fw k d) :
    ∃ e, 0 ≤ e ∧ e ≤ d ∧ w ≤ fw k e ∧ (e = 0 ∨ fw k (e - 1) < w) := by
  have key : ∀ n : ℕ, ∀ d : ℤ, d = n → w ≤ fw k d →
      ∃ e, 0 ≤ e ∧ e ≤ d ∧ w ≤ fw k e ∧ (e = 0 ∨ fw k (e - 1) < w) := by
    intro n
    induction n with
    | zero =>
      intro d hd hw
      simp only [Nat.cast_zero] at hd
      subst hd
      exact ⟨0, le_rfl, le_rfl, hw, Or.inl rfl⟩
    | succ n ih =>
      intro d hd hw
      by_cases h : fw k (d - 1) < w
      · exact ⟨d, by omega, le_rfl, hw, Or.inr h⟩
      · push Not at h
        obtain ⟨e, he1, he2, he3, he4⟩ := ih (d - 1) (by push_cast at hd; omega) h
        exact ⟨e, he1, by omega, he3, he4⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hd
  exact key n d hn hw

/-! ### Covering an integer interval by a chain of overlapping intervals -/

theorem chain_down (L U : ℤ → ℤ) (lo hi : ℤ) (hle : lo ≤ hi)
    (hov : ∀ t, lo ≤ t → t < hi → L t ≤ U (t + 1) + 1) (v : ℤ) (h1 : L hi ≤ v) (h2 : v ≤ U lo) :
    ∃ t, lo ≤ t ∧ t ≤ hi ∧ L t ≤ v ∧ v ≤ U t := by
  have key : ∀ n : ℕ, ∀ lo : ℤ, hi - lo = n → lo ≤ hi →
      (∀ t, lo ≤ t → t < hi → L t ≤ U (t + 1) + 1) → v ≤ U lo →
      ∃ t, lo ≤ t ∧ t ≤ hi ∧ L t ≤ v ∧ v ≤ U t := by
    intro n
    induction n with
    | zero =>
      intro lo hn hle _ h2
      exact ⟨lo, le_rfl, hle, by rw [show lo = hi by push_cast at hn; omega]; exact h1, h2⟩
    | succ n ih =>
      intro lo hn hle hov h2
      by_cases hL : L lo ≤ v
      · exact ⟨lo, le_rfl, hle, hL, h2⟩
      · push Not at hL
        push_cast at hn
        have h3 := hov lo le_rfl (by omega)
        obtain ⟨t, ht1, ht2, ht3, ht4⟩ := ih (lo + 1) (by omega) (by omega)
          (fun t h h' => hov t (by omega) h') (by omega)
        exact ⟨t, by omega, ht2, ht3, ht4⟩
  exact key (hi - lo).toNat lo (Int.toNat_of_nonneg (by omega)).symm hle hov h2

/-! ### Balancing sequences (Definition 5.1 and Theorem 1) -/

/-- Definition 5.1: `(a₁,b₁),…,(a_t,b_t)` is `k`-admissible. -/
def IsAdmissible (k : ℤ) : List (ℤ × ℤ) → Prop
  | [] => False
  | [p] => 0 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ k - 1
  | p :: q :: s => k ≤ p.1 - p.2 ∧ q.1 + q.2 = p.1 + p.2 + k ∧ p.2 + k ≤ q.2 ∧ q.2 ≤ q.1 ∧
      q.1 ≤ p.1 ∧ IsAdmissible k (q :: s)

/-- Width formula of Theorem 1:
`w = w_k(𝒪(a_t)) + w_k(𝒪(b_t)) - ∑_{i<t} max(b_i + 1, 0)`. -/
def seqWidth (k : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | [p] => fw k p.1 + fw k p.2
  | p :: q :: s => seqWidth k (q :: s) - max (p.2 + 1) 0

/-- Height formula of Theorem 1:
`h = h_k(𝒪(a_t)) + h_k(𝒪(b_t)) + ∑_{i<t} max(-b_i - 1, 0)`. -/
def seqHeight (k : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | [p] => hl k p.1 + hl k p.2
  | p :: q :: s => seqHeight k (q :: s) + max (-p.2 - 1) 0

/-- `Bal k a b w h`: some `k`-admissible sequence starting at `(a, b)` has width `w` and
height `h` under the formulas of Theorem 1 (recursive form). -/
inductive Bal (k : ℤ) : ℤ → ℤ → ℤ → ℤ → Prop
  | stop {a b : ℤ} : 0 ≤ a - b → a - b ≤ k - 1 → Bal k a b (fw k a + fw k b) (hl k a + hl k b)
  | step {a b a' b' w h : ℤ} : k ≤ a - b → a' + b' = a + b + k → b + k ≤ b' → b' ≤ a' →
      a' ≤ a → Bal k a' b' w h → Bal k a b (w - max (b + 1) 0) (h + max (-b - 1) 0)

private theorem bal_congr {a b w h w' h' : ℤ} (hB : Bal k a b w h) (hw : w = w') (hh : h = h') :
    Bal k a b w' h' := by
  subst hw; subst hh; exact hB

theorem bal_iff_seq (k a b w h : ℤ) : Bal k a b w h ↔
    ∃ s, IsAdmissible k ((a, b) :: s) ∧ seqWidth k ((a, b) :: s) = w ∧
      seqHeight k ((a, b) :: s) = h := by
  constructor
  · intro hB
    induction hB with
    | @stop a b h1 h2 => exact ⟨[], ⟨h1, h2⟩, rfl, rfl⟩
    | @step a b a' b' w h h1 h2 h3 h4 h5 _ ih =>
      obtain ⟨s, hs1, hs2, hs3⟩ := ih
      refine ⟨(a', b') :: s, ⟨h1, h2, h3, h4, h5, hs1⟩, ?_, ?_⟩
      · simp only [seqWidth]; rw [hs2]
      · simp only [seqHeight]; rw [hs3]
  · rintro ⟨s, hs1, hs2, hs3⟩
    induction s generalizing a b w h with
    | nil =>
      subst hs2; subst hs3
      exact Bal.stop hs1.1 hs1.2
    | cons q s ih =>
      obtain ⟨a', b'⟩ := q
      obtain ⟨h1, h2, h3, h4, h5, hs⟩ := hs1
      have hB := ih a' b' _ _ hs rfl rfl
      simp only [seqWidth] at hs2
      simp only [seqHeight] at hs3
      subst hs2; subst hs3
      exact Bal.step h1 h2 h3 h4 h5 hB

/-- `𝓡(k, j)`: the pairs `(w, h)` given by `k`-admissible sequences from `(j, -j)`. -/
def R (k j : ℤ) : Set (ℤ × ℤ) :=
  {p | ∃ s, IsAdmissible k ((j, -j) :: s) ∧ seqWidth k ((j, -j) :: s) = p.1 ∧
    seqHeight k ((j, -j) :: s) = p.2}

/-- `𝓡_all(k) = ⋃_{j ≥ 0} 𝓡(k, j)`. -/
def Rall (k : ℤ) : Set (ℤ × ℤ) := {p | ∃ j : ℤ, 0 ≤ j ∧ p ∈ R k j}

theorem mem_R_iff_bal {j w h : ℤ} : (w, h) ∈ R k j ↔ Bal k j (-j) w h := by
  exact (bal_iff_seq k j (-j) w h).symm

/-! ### Lemma 6.1: positive tails -/

/-- Lower end of the tail width interval of Lemma 6.1. -/
def tailLow (k a b : ℤ) : ℤ :=
  if a - b < k then fw k a + fw k b else g k (a + b + k) - max (b + 1) 0

theorem tailLow_near (hk : 1 ≤ k) {a b : ℤ} (h0 : b ≤ a) (h1 : a ≤ b + 1) (hb : 0 ≤ b) :
    tailLow k a b = fw k a + fw k b := by
  unfold tailLow
  split_ifs with h
  · rfl
  · obtain rfl : k = 1 := by omega
    obtain rfl : a = b + 1 := by omega
    rw [show b + 1 + b + 1 = 2 * (b + 1) by ring, max_eq_left (show (0:ℤ) ≤ b + 1 by omega)]
    have e : g 1 (2 * (b + 1)) = fw 1 (b + 1) + fw 1 (b + 1) := by
      unfold g
      rw [show 2 * (b + 1) - 2 * (b + 1) / 2 = b + 1 by omega, show 2 * (b + 1) / 2 = b + 1 by omega]
    have e2 := fw_add_k (k := 1) one_pos b
    rw [max_eq_left (show (0:ℤ) ≤ b + 1 by omega)] at e2
    rw [e]
    linarith

theorem tailLow_ge_g (hk : 1 ≤ k) {a b : ℤ} (hb : -1 ≤ b) (_hab : b ≤ a) (_hs : 0 ≤ a + b) :
    g k (a + b) ≤ tailLow k a b := by
  have hk0 : (0:ℤ) < k := by omega
  unfold tailLow
  split_ifs with h
  · exact g_le hk0 a b
  · push Not at h
    rcases le_or_gt b (-1) with hb1 | hb1
    · rw [max_eq_right (show b + 1 ≤ 0 by omega), sub_zero]
      exact g_mono hk0 (by omega)
    · have hst := g_step hk (S := a + b) (by omega)
      rw [max_eq_left (show (0:ℤ) ≤ b + 1 by omega)]
      have : b ≤ (a + b - k) / 2 := by omega
      linarith

private theorem tailLow_overlap (hk : 1 ≤ k) {S t : ℤ} (ht : -1 ≤ t) (ht2 : t < (S + k) / 2) :
    tailLow k (S + k - t) t ≤ fw k (S + k - (t + 1)) + fw k (t + 1) + 1 := by
  have hk0 : (0:ℤ) < k := by omega
  unfold tailLow
  split_ifs with h
  · have e1 := fw_sub_one k (S + k - t)
    have e2 := fw_sub_one k (t + 1)
    rw [add_sub_cancel_right] at e2
    rw [show S + k - t - 1 = S + k - (t + 1) by ring] at e1
    have hq : max (S + k - t) 0 / k ≤ max (t + 1) 0 / k + 1 := by
      rw [max_eq_left (show (0:ℤ) ≤ S + k - t by omega), max_eq_left (show (0:ℤ) ≤ t + 1 by omega)]
      calc (S + k - t) / k ≤ (t + 1 + 1 * k) / k := Int.ediv_le_ediv hk0 (by omega)
        _ = (t + 1) / k + 1 := Int.add_mul_ediv_right _ _ hk0.ne'
    linarith
  · have hg := g_le hk0 (S + k - (t + 1)) (t + 1 + k)
    rw [show S + k - (t + 1) + (t + 1 + k) = S + k - t + t + k by ring] at hg
    have e3 := fw_add_k hk0 (t + 1)
    rw [max_eq_left (show (0:ℤ) ≤ t + 1 + 1 by omega)] at e3
    rw [max_eq_left (show (0:ℤ) ≤ t + 1 by omega)]
    linarith

theorem cover_children (hk : 1 ≤ k) {S B0 : ℤ} (hS : 0 ≤ S) (hB0 : -1 ≤ B0)
    (hB01 : B0 ≤ (S + k) / 2)
    (H : ∀ b', B0 ≤ b' → b' ≤ (S + k) / 2 → ∀ v, tailLow k (S + k - b') b' ≤ v →
      v ≤ fw k (S + k - b') + fw k b' → Bal k (S + k - b') b' v 0)
    {v : ℤ} (hv1 : g k (S + k) ≤ v) (hv2 : v ≤ fw k (S + k - B0) + fw k B0) :
    ∃ b', B0 ≤ b' ∧ b' ≤ (S + k) / 2 ∧ Bal k (S + k - b') b' v 0 := by
  have hbal : tailLow k (S + k - (S + k) / 2) ((S + k) / 2) = g k (S + k) :=
    tailLow_near hk (by omega) (by omega) (by omega)
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := chain_down (fun b' => tailLow k (S + k - b') b')
    (fun b' => fw k (S + k - b') + fw k b') B0 ((S + k) / 2) hB01
    (fun t h1 h2 => tailLow_overlap hk (by omega) h2) v
    (show tailLow k (S + k - (S + k) / 2) ((S + k) / 2) ≤ v by rw [hbal]; exact hv1) hv2
  exact ⟨t, ht1, ht2, H t ht1 ht2 v ht3 ht4⟩

/-- Lemma 6.1, necessity: tails from `b ≥ -1` have height `0` and width in
`[tailLow, w_k(𝒪(a)) + w_k(𝒪(b))]`. -/
theorem tail_nec (hk : 1 ≤ k) {a b w h : ℤ} (hB : Bal k a b w h) :
    -1 ≤ b → b ≤ a → 0 ≤ a + b → h = 0 ∧ tailLow k a b ≤ w ∧ w ≤ fw k a + fw k b := by
  have hk0 : (0:ℤ) < k := by omega
  induction hB with
  | @stop a b h1 h2 =>
    intro hb _ _
    refine ⟨?_, ?_, le_rfl⟩
    · rw [hl_eq_zero hk0 (show -1 ≤ a by omega), hl_eq_zero hk0 hb]; ring
    · simp [tailLow, show a - b < k by omega]
  | @step a b a' b' w h h1 h2 h3 h4 h5 _ ih =>
    intro hb _ hs
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega) h4 (by omega)
    rw [max_eq_left (show (0:ℤ) ≤ b + 1 by omega), max_eq_right (show -b - 1 ≤ 0 by omega)]
    refine ⟨by omega, ?_, ?_⟩
    · have hlow : tailLow k a b = g k (a + b + k) - (b + 1) := by
        simp [tailLow, show ¬ a - b < k by omega, max_eq_left (show (0:ℤ) ≤ b + 1 by omega)]
      rw [hlow]
      have := tailLow_ge_g hk (a := a') (b := b') (by omega) h4 (by omega)
      rw [h2] at this
      linarith
    · have hc := fw_convex hk0 (x1 := b + k) (x2 := a) (y1 := b') (y2 := a') h3 (by omega)
        (by omega) h5 (by omega)
      have hst := fw_add_k hk0 b
      rw [max_eq_left (show (0:ℤ) ≤ b + 1 by omega)] at hst
      linarith

/-- Lemma 6.1, sufficiency: every width in `[tailLow, w_k(𝒪(a)) + w_k(𝒪(b))]` is realized. -/
theorem tail_suff (hk : 1 ≤ k) : ∀ a b : ℤ, -1 ≤ b → b ≤ a → 0 ≤ a + b →
    ∀ v, tailLow k a b ≤ v → v ≤ fw k a + fw k b → Bal k a b v 0 := by
  have hk0 : (0:ℤ) < k := by omega
  have key : ∀ n : ℕ, ∀ a b : ℤ, a - b ≤ n → -1 ≤ b → b ≤ a → 0 ≤ a + b →
      ∀ v, tailLow k a b ≤ v → v ≤ fw k a + fw k b → Bal k a b v 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro a b hn hb hab hs v hv1 hv2
    by_cases hlt : a - b < k
    · have hlow : tailLow k a b = fw k a + fw k b := by simp [tailLow, hlt]
      have hv : fw k a + fw k b = v := by rw [hlow] at hv1; omega
      refine bal_congr (Bal.stop (k := k) (a := a) (b := b) (by omega) (by omega)) hv ?_
      rw [hl_eq_zero hk0 (show -1 ≤ a by omega), hl_eq_zero hk0 hb]; ring
    · push Not at hlt
      have hlow : tailLow k a b = g k (a + b + k) - (b + 1) := by
        simp [tailLow, show ¬ a - b < k by omega, max_eq_left (show (0:ℤ) ≤ b + 1 by omega)]
      rw [hlow] at hv1
      have htop : v + (b + 1) ≤ fw k (a + b + k - (b + k)) + fw k (b + k) := by
        rw [show a + b + k - (b + k) = a by ring, fw_add_k hk0,
          max_eq_left (show (0:ℤ) ≤ b + 1 by omega)]
        linarith
      obtain ⟨b', hb1, hb2, hbal⟩ := cover_children hk (S := a + b) (B0 := b + k) hs (by omega)
        (by omega)
        (fun b' h1 h2 v' hv1' hv2' => ih (n - 1) (by omega) (a + b + k - b') b' (by omega)
          (by omega) (by omega) (by omega) v' hv1' hv2')
        (show g k (a + b + k) ≤ v + (b + 1) by linarith) htop
      have := Bal.step (k := k) (a := a) (b := b) hlt (show a + b + k - b' + b' = a + b + k by ring)
        hb1 (by omega) (by omega) hbal
      refine bal_congr this ?_ ?_
      · rw [max_eq_left (show (0:ℤ) ≤ b + 1 by omega)]; ring
      · rw [max_eq_right (show -b - 1 ≤ (0:ℤ) by omega)]; ring
  intro a b hb hab hs v hv1 hv2
  exact key (a - b).toNat a b (Int.self_le_toNat _) hb hab hs v hv1 hv2

/-! ### Theorem 2 for a general negative state -/

/-- Lower envelope, necessity: from a state `(a, b)` with `b ≤ -1`. -/
theorem nec_low (hk : 1 ≤ k) {a b w h : ℤ} (hB : Bal k a b w h) :
    b ≤ -1 → b ≤ a → 0 ≤ a + b →
      ∃ m : ℕ, 1 ≤ m ∧ h ≤ Hs k (-b - 1) m ∧ g k (a + b + m * k) ≤ w := by
  have hk0 : (0:ℤ) < k := by omega
  induction hB with
  | @stop a b h1 h2 =>
    intro hb _ hs
    refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [Hs_one, hl_eq_zero hk0 (show -1 ≤ a by omega), hl_rec hk0 b,
        max_eq_left (show (0:ℤ) ≤ -b - 1 by omega), hl_eq_zero hk0 (show -1 ≤ b + k by omega)]
      omega
    · simp only [Nat.cast_one, one_mul]
      rw [g_of_le (show a + b + k ≤ 2 * k - 2 by omega), fw_of_lt (show a < k by omega),
        fw_of_nonpos (show b ≤ 0 by omega)]
      norm_num
  | @step a b a' b' w h h1 h2 h3 h4 h5 hB ih =>
    intro hb _ hs
    rw [max_eq_right (show b + 1 ≤ 0 by omega), max_eq_left (show (0:ℤ) ≤ -b - 1 by omega),
      sub_zero]
    by_cases hb' : b' ≤ -1
    · obtain ⟨m, hm1, hmh, hmg⟩ := ih hb' h4 (by omega)
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · rw [Hs_succ]
        have := Hs_mono (k := k) m (show -b' - 1 ≤ -b - 1 - k by omega)
        linarith
      · rw [show a + b + ((m + 1 : ℕ) : ℤ) * k = a' + b' + (m : ℤ) * k by push_cast; linarith]
        exact hmg
    · push Not at hb'
      obtain ⟨hh0, hlow, -⟩ := tail_nec hk hB (by omega) h4 (by omega)
      have := tailLow_ge_g hk (a := a') (b := b') (by omega) h4 (by omega)
      refine ⟨1, le_rfl, ?_, ?_⟩
      · rw [Hs_one, hh0]; omega
      · rw [show a + b + ((1 : ℕ) : ℤ) * k = a' + b' by push_cast; linarith]
        linarith

/-- Upper envelope, necessity: from a state `(a, b)` with `b ≤ -1`. -/
theorem nec_up (hk : 1 ≤ k) {a b w h : ℤ} (hB : Bal k a b w h) :
    b ≤ -1 → b ≤ a → 0 ≤ a + b →
      ∃ d, 0 ≤ d ∧ d ≤ a ∧ (-b - 1) + hl k (a + b + k - d) ≤ h ∧ w ≤ fw k d := by
  have hk0 : (0:ℤ) < k := by omega
  induction hB with
  | @stop a b h1 h2 =>
    intro hb _ hs
    refine ⟨a, by omega, le_rfl, ?_, ?_⟩
    · rw [show a + b + k - a = b + k by ring, hl_eq_zero hk0 (show -1 ≤ b + k by omega),
        hl_eq_zero hk0 (show -1 ≤ a by omega), hl_rec hk0 b,
        max_eq_left (show (0:ℤ) ≤ -b - 1 by omega), hl_eq_zero hk0 (show -1 ≤ b + k by omega)]
      omega
    · rw [fw_of_nonpos (show b ≤ 0 by omega)]; omega
  | @step a b a' b' w h h1 h2 h3 h4 h5 hB ih =>
    intro hb _ hs
    rw [max_eq_right (show b + 1 ≤ 0 by omega), max_eq_left (show (0:ℤ) ≤ -b - 1 by omega),
      sub_zero]
    by_cases hb' : b' ≤ -1
    · obtain ⟨d, hd0, hd1, hd2, hd3⟩ := ih hb' h4 (by omega)
      refine ⟨d, hd0, by omega, ?_, hd3⟩
      have hr := hl_rec hk0 (a + b + k - d)
      rw [show a + b + k - d + k = a' + b' + k - d by omega] at hr
      have : max (-(a + b + k - d) - 1) 0 ≤ -b' - 1 := max_le (by omega) (by omega)
      linarith
    · push Not at hb'
      obtain ⟨hh0, -, hup⟩ := tail_nec hk hB (by omega) h4 (by omega)
      rw [hh0]
      by_cases hbk : b' ≤ k - 1
      · refine ⟨a', by omega, h5, ?_, ?_⟩
        · rw [show a + b + k - a' = b' by omega, hl_eq_zero hk0 (show -1 ≤ b' by omega)]; omega
        · rw [fw_of_lt (show b' < k by omega)] at hup; linarith
      · push Not at hbk
        refine ⟨a + b + 1, by omega, by omega, ?_, ?_⟩
        · rw [show a + b + k - (a + b + 1) = k - 1 by ring,
            hl_eq_zero hk0 (show -1 ≤ k - 1 by omega)]
          omega
        · have hc := fw_convex hk0 (x1 := k - 1) (x2 := a + b + 1) (y1 := b') (y2 := a')
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [fw_of_lt (show k - 1 < k by omega)] at hc
          linarith

/-- Sufficiency of the envelopes from a general negative state. -/
theorem suff_aux (hk : 1 ≤ k) : ∀ n : ℕ, ∀ c : ℤ, 0 ≤ c → c ≤ n → ∀ S w h : ℤ, 0 ≤ S →
    (∃ m : ℕ, 1 ≤ m ∧ h ≤ Hs k c m ∧ g k (S + m * k) ≤ w) →
    (∃ d, 0 ≤ d ∧ d ≤ S + c + 1 ∧ c + hl k (S + k - d) ≤ h ∧ w ≤ fw k d) →
    Bal k (S + c + 1) (-c - 1) w h := by
  have hk0 : (0:ℤ) < k := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc hcn S w h hS hmex hdex
  obtain ⟨m, hm1, hmh, hmg⟩ := hmex
  obtain ⟨d, hd0, hd1, hdh, hdw⟩ := hdex
  have hm1' : (1:ℤ) ≤ m := by exact_mod_cast hm1
  have hgk : g k (S + k) ≤ w := le_trans (g_mono hk0 (by nlinarith)) hmg
  rcases le_or_gt h c with hhc | hhc
  · -- the height is produced by the first step alone
    have hhl := hl_nonneg k (S + k - d)
    have hhc' : h = c := by linarith
    subst hhc'
    have hdk : d ≤ S + k + 1 := by
      by_contra hcon
      push Not at hcon
      have := hl_pos hk0 (show S + k - d ≤ -2 by omega)
      omega
    by_cases hlt : S + h + 1 - (-h - 1) < k
    · have hw0 : w = 0 := by
        have h1 := fw_mono hk0 (show d ≤ k - 1 by omega)
        rw [fw_of_lt (show k - 1 < k by omega)] at h1
        have h2 := g_nonneg hk0 (S + k)
        omega
      refine bal_congr (Bal.stop (k := k) (a := S + h + 1) (b := -h - 1) (by omega) (by omega))
        ?_ ?_
      · rw [fw_of_lt (show S + h + 1 < k by omega), fw_of_nonpos (show -h - 1 ≤ 0 by omega)]
        omega
      · rw [hl_eq_zero hk0 (show -1 ≤ S + h + 1 by omega), hl_rec hk0 (-h - 1),
          max_eq_left (show (0:ℤ) ≤ -(-h - 1) - 1 by omega),
          hl_eq_zero hk0 (show -1 ≤ -h - 1 + k by omega)]
        ring
    · push Not at hlt
      obtain ⟨B0, hB0a, hB0b, hB0c, hB0d⟩ : ∃ B0, -1 ≤ B0 ∧ k - h - 1 ≤ B0 ∧
          B0 ≤ (S + k) / 2 ∧ w ≤ fw k (S + k - B0) + fw k B0 := by
        rcases le_or_gt k h with hck | hck
        · refine ⟨-1, le_rfl, by omega, by omega, ?_⟩
          rw [fw_of_nonpos (show (-1:ℤ) ≤ 0 by norm_num), add_zero]
          exact le_trans hdw (fw_mono hk0 (by omega))
        · refine ⟨k - h - 1, by omega, le_rfl, by omega, ?_⟩
          have := fw_nonneg hk0 (k - h - 1)
          have := fw_mono hk0 (show d ≤ S + k - (k - h - 1) by omega)
          linarith
      obtain ⟨b', hb1, hb2, hbal⟩ := cover_children hk hS hB0a hB0c
        (fun b' h1 h2 v hv1 hv2 => tail_suff hk (S + k - b') b' (by omega) (by omega) (by omega)
          v hv1 hv2) hgk hB0d
      have := Bal.step (k := k) (a := S + h + 1) (b := -h - 1) (by omega)
        (show S + k - b' + b' = S + h + 1 + (-h - 1) + k by ring) (by omega) (by omega) (by omega)
        hbal
      refine bal_congr this ?_ ?_
      · rw [max_eq_right (show -h - 1 + 1 ≤ (0:ℤ) by omega)]; ring
      · rw [max_eq_left (show (0:ℤ) ≤ -(-h - 1) - 1 by omega)]; ring
  · -- at least two negative steps
    have hm2 : 2 ≤ m := by
      by_contra hcon
      push Not at hcon
      have hm : m = 1 := by omega
      subst hm
      rw [Hs_one] at hmh
      omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hm' : 1 ≤ m' := by omega
    rw [Hs_succ] at hmh
    rw [show S + ((m' + 1 : ℕ) : ℤ) * k = S + k + (m' : ℤ) * k by push_cast; ring] at hmg
    have hck : 1 ≤ c - k := by
      by_contra hcon
      push Not at hcon
      have := Hs_nonpos hk0.le (c := c - k) m' (by omega)
      omega
    obtain ⟨e, he0, hed, hew, hemin⟩ := exists_min_arg hd0 hdw
    have hlrec := hl_rec hk0 (S + k - e)
    rw [show S + k - e + k = S + 2 * k - e by ring] at hlrec
    have hanti := hl_anti hk0 (show S + k - d ≤ S + k - e by omega)
    have hFa : e - S - k - 1 + hl k (S + 2 * k - e) ≤ h - c := by
      have := le_max_left (-(S + k - e) - 1) 0
      linarith
    have hFb : hl k (S + 2 * k - e) ≤ h - c := by
      have := le_max_right (-(S + k - e) - 1) 0
      linarith
    have child : ∀ cs : ℤ, 0 ≤ cs → cs ≤ c - k → cs + hl k (S + 2 * k - e) ≤ h - c →
        e ≤ S + k + cs + 1 →
        (∃ mm : ℕ, 1 ≤ mm ∧ h - c ≤ Hs k cs mm ∧ g k (S + k + mm * k) ≤ w) →
        Bal k (S + c + 1) (-c - 1) w h := by
      intro cs hcs0 hcs1 hcs2 hcs3 hmm
      have hB := ih (n - 1) (by omega) cs hcs0 (by omega) (S + k) w (h - c) (by omega) hmm
        ⟨e, he0, hcs3, by rw [show S + k + k - e = S + 2 * k - e by ring]; exact hcs2, hew⟩
      have := Bal.step (k := k) (a := S + c + 1) (b := -c - 1) (by omega)
        (show S + k + cs + 1 + (-cs - 1) = S + c + 1 + (-c - 1) + k by ring) (by omega)
        (by omega) (by omega) hB
      refine bal_congr this ?_ ?_
      · rw [max_eq_right (show -c - 1 + 1 ≤ (0:ℤ) by omega)]; ring
      · rw [max_eq_left (show (0:ℤ) ≤ -(-c - 1) - 1 by omega)]; ring
    rcases le_total (c - k) (h - c - hl k (S + 2 * k - e)) with hle | hle
    · exact child (c - k) (by omega) le_rfl (by linarith) (by omega)
        ⟨m', hm', by linarith, hmg⟩
    · obtain ⟨p, hp1, hp2⟩ := exists_Hs_eq_hl hk0 (e - S - 2 * k - 1)
      rw [show -(e - S - 2 * k - 1) - 1 = S + 2 * k - e by ring] at hp1
      refine child (h - c - hl k (S + 2 * k - e)) (by linarith) hle (by linarith) (by linarith)
        ⟨p + 1, by omega, ?_, ?_⟩
      · rw [Hs_succ]
        have := Hs_mono (k := k) p
          (show e - S - 2 * k - 1 ≤ h - c - hl k (S + 2 * k - e) - k by linarith)
        linarith
      · rcases Nat.lt_or_ge m' (p + 1) with hp | hp
        · have hp0 : p ≠ 0 := by omega
          rcases hp2 with hp2 | ⟨hy, hpk⟩
          · exact absurd hp2 hp0
          · rcases hemin with he | he
            · omega
            · have hg := g_le hk0 k (S + ((p + 1 : ℕ) : ℤ) * k)
              rw [fw_self hk0] at hg
              have hmono := fw_mono hk0 (show S + ((p + 1 : ℕ) : ℤ) * k ≤ e - 1 by
                push_cast; linarith)
              rw [show S + k + ((p + 1 : ℕ) : ℤ) * k = k + (S + ((p + 1 : ℕ) : ℤ) * k) by ring]
              linarith
        · have hp' : ((p : ℤ) + 1) ≤ m' := by exact_mod_cast hp
          exact le_trans (g_mono hk0 (by push_cast; nlinarith)) hmg

/-- Exact realizable set from a negative state `(S + c + 1, -c - 1)`. -/
theorem bal_iff (hk : 1 ≤ k) {S c w h : ℤ} (hS : 0 ≤ S) (hc : 0 ≤ c) :
    Bal k (S + c + 1) (-c - 1) w h ↔
      (∃ m : ℕ, 1 ≤ m ∧ h ≤ Hs k c m ∧ g k (S + m * k) ≤ w) ∧
      (∃ d, 0 ≤ d ∧ d ≤ S + c + 1 ∧ c + hl k (S + k - d) ≤ h ∧ w ≤ fw k d) := by
  constructor
  · intro hB
    obtain ⟨m, hm1, hm2, hm3⟩ := nec_low hk hB (by omega) (by omega) (by omega)
    obtain ⟨d, hd1, hd2, hd3, hd4⟩ := nec_up hk hB (by omega) (by omega) (by omega)
    rw [show -(-c - 1) - 1 = c by ring] at hm2 hd3
    rw [show S + c + 1 + (-c - 1) = S by ring] at hm3 hd3
    exact ⟨⟨m, hm1, hm2, hm3⟩, ⟨d, hd1, hd2, hd3, hd4⟩⟩
  · rintro ⟨hm, hd⟩
    exact suff_aux hk c.toNat c hc (Int.self_le_toNat c) S w h hS hm hd

/-! ### Theorem 2: the exact set `𝓡(k, j)` -/

/-- Theorem 2 without the derived height bounds. -/
theorem mem_R_iff_core (hk : 1 ≤ k) {j w h : ℤ} (hj : 1 ≤ j) :
    (w, h) ∈ R k j ↔
      (∃ m : ℕ, 1 ≤ m ∧ h ≤ Hs k (j - 1) m ∧ g k (m * k) ≤ w) ∧
      (∃ d, 0 ≤ d ∧ d ≤ j ∧ hl k (k - d) ≤ h - (j - 1) ∧ w ≤ fw k d) := by
  have e := bal_iff hk (S := 0) (c := j - 1) (w := w) (h := h) le_rfl (by omega)
  rw [show (0:ℤ) + (j - 1) + 1 = j by ring, show -(j - 1) - 1 = -j by ring] at e
  rw [mem_R_iff_bal, e]
  simp only [zero_add]
  constructor
  · rintro ⟨hm, ⟨d, hd1, hd2, hd3, hd4⟩⟩
    exact ⟨hm, ⟨d, hd1, hd2, by linarith, hd4⟩⟩
  · rintro ⟨hm, ⟨d, hd1, hd2, hd3, hd4⟩⟩
    exact ⟨hm, ⟨d, hd1, hd2, by linarith, hd4⟩⟩

/-- **Theorem 2.** For `k, j ≥ 1`, `(w, h) ∈ 𝓡(k, j)` iff `j - 1 ≤ h ≤ h_k(𝒪(-j))`,
`w ≥ g_k(mk)` for some `m ≥ 1` with `h ≤ H_max(k, j; m)`, and `w ≤ w_k(𝒪(d))` for some
`0 ≤ d ≤ j` with `h_k(𝒪(k - d)) ≤ h - (j - 1)`. -/
theorem mem_R_iff (hk : 1 ≤ k) {j w h : ℤ} (hj : 1 ≤ j) :
    (w, h) ∈ R k j ↔ (j - 1 ≤ h ∧ h ≤ hl k (-j)) ∧
      (∃ m : ℕ, 1 ≤ m ∧ h ≤ Hs k (j - 1) m ∧ g k (m * k) ≤ w) ∧
      (∃ d, 0 ≤ d ∧ d ≤ j ∧ hl k (k - d) ≤ h - (j - 1) ∧ w ≤ fw k d) := by
  have hk0 : (0:ℤ) < k := by omega
  rw [mem_R_iff_core hk hj]
  constructor
  · rintro ⟨⟨m, hm1, hm2, hm3⟩, ⟨d, hd1, hd2, hd3, hd4⟩⟩
    have h1 := hl_nonneg k (k - d)
    have h2 := Hs_le_hl hk0 m (j - 1)
    rw [show -(j - 1) - 1 = -j by ring] at h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨m, hm1, hm2, hm3⟩, ⟨d, hd1, hd2, hd3, hd4⟩⟩
  · rintro ⟨_, hm, hd⟩
    exact ⟨hm, hd⟩

/-- **Theorem 2, envelope form.** With `m₀` the least `m ≥ 1` such that `h ≤ H_max(k, j; m)` and
`d₀` the largest `d ≤ j` with `h_k(𝒪(k - d)) ≤ h - (j - 1)`, the `h`-slice of `𝓡(k, j)` is the
integer interval `[g_k(m₀ k), w_k(𝒪(d₀))]`. -/
theorem mem_R_iff_envelope (hk : 1 ≤ k) {j h w : ℤ} (hj : 1 ≤ j) {m0 : ℕ} {d0 lo hi : ℤ}
    (hm0 : 1 ≤ m0) (hm0h : h ≤ Hs k (j - 1) m0)
    (hm0min : ∀ m : ℕ, 1 ≤ m → m < m0 → Hs k (j - 1) m < h)
    (hd0 : 0 ≤ d0) (hd0j : d0 ≤ j) (hd0h : hl k (k - d0) ≤ h - (j - 1))
    (hd0max : ∀ d, d0 < d → d ≤ j → h - (j - 1) < hl k (k - d))
    (hlo : g k (m0 * k) = lo) (hhi : fw k d0 = hi) :
    (w, h) ∈ R k j ↔ lo ≤ w ∧ w ≤ hi := by
  have hk0 : (0:ℤ) < k := by omega
  rw [mem_R_iff_core hk hj, ← hlo, ← hhi]
  constructor
  · rintro ⟨⟨m, hm1, hm2, hm3⟩, ⟨d, hd1, hd2, hd3, hd4⟩⟩
    have hmm : m0 ≤ m := by
      by_contra hcon
      push Not at hcon
      have := hm0min m hm1 hcon
      omega
    have hdd : d ≤ d0 := by
      by_contra hcon
      push Not at hcon
      have := hd0max d hcon hd2
      omega
    have hmm' : (m0 : ℤ) ≤ m := by exact_mod_cast hmm
    exact ⟨le_trans (g_mono hk0 (by nlinarith)) hm3, le_trans hd4 (fw_mono hk0 hdd)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨m0, hm0, hm0h, h1⟩, ⟨d0, hd0, hd0j, hd0h, h2⟩⟩

/-- The sharp individual bounds of Ballico–Gasparim–Köppe hold on `𝓡(k, j)`. -/
theorem bgk_bounds (hk : 1 ≤ k) {j w h : ℤ} (hj : 1 ≤ j) (hR : (w, h) ∈ R k j) :
    wMin k ≤ w ∧ w ≤ fw k j ∧ j - 1 ≤ h ∧ h ≤ hl k (-j) := by
  have hk0 : (0:ℤ) < k := by omega
  obtain ⟨⟨hh1, hh2⟩, ⟨m, hm1, -, hm3⟩, ⟨d, -, hd2, -, hd4⟩⟩ := (mem_R_iff hk hj).1 hR
  have hm1' : (1:ℤ) ≤ m := by exact_mod_cast hm1
  have hg : g k k ≤ g k (m * k) := g_mono hk0 (by nlinarith)
  rw [g_self hk] at hg
  exact ⟨le_trans hg hm3, le_trans hd4 (fw_mono hk0 hd2), hh1, hh2⟩

/-- Each `h`-slice of `𝓡(k, j)` is an integer interval. -/
theorem mem_R_between (hk : 1 ≤ k) {j w1 w2 w h : ℤ} (hj : 1 ≤ j) (h1 : (w1, h) ∈ R k j)
    (h2 : (w2, h) ∈ R k j) (hw1 : w1 ≤ w) (hw2 : w ≤ w2) : (w, h) ∈ R k j := by
  rw [mem_R_iff_core hk hj] at h1 h2 ⊢
  obtain ⟨⟨m, hm1, hm2, hm3⟩, -⟩ := h1
  obtain ⟨-, ⟨d, hd1, hd2, hd3, hd4⟩⟩ := h2
  exact ⟨⟨m, hm1, hm2, by linarith⟩, ⟨d, hd1, hd2, hd3, by linarith⟩⟩

theorem R_zero (hk : 1 ≤ k) : R k 0 = {(0, 0)} := by
  ext ⟨w, h⟩
  rw [mem_R_iff_bal, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hB
    cases hB with
    | stop h1 h2 =>
      simp only [neg_zero]
      exact ⟨by rw [fw_of_nonpos (le_refl (0:ℤ))]; ring, by rw [hl_of_nonneg (le_refl (0:ℤ))]; ring⟩
    | step h1 => omega
  · rintro ⟨rfl, rfl⟩
    refine bal_congr (Bal.stop (k := k) (a := 0) (b := -0) (by omega) (by omega)) ?_ ?_
    · simp only [neg_zero]; rw [fw_of_nonpos (le_refl (0:ℤ))]; ring
    · simp only [neg_zero]; rw [hl_of_nonneg (le_refl (0:ℤ))]; ring

/-- The lower-left corner `(w_min(k), j - 1)` is realized. -/
theorem bottom_mem (hk : 1 ≤ k) {j : ℤ} (hj : 1 ≤ j) : (wMin k, j - 1) ∈ R k j := by
  have hk0 : (0:ℤ) < k := by omega
  rw [mem_R_iff_core hk hj]
  refine ⟨⟨1, le_rfl, by rw [Hs_one], by simp [g_self hk]⟩, ?_⟩
  rcases le_total j (k + 1) with hjk | hjk
  · exact ⟨j, by omega, le_rfl, by rw [hl_eq_zero hk0 (show -1 ≤ k - j by omega)]; omega,
      wMin_le_fw hk hj⟩
  · exact ⟨k + 1, by omega, hjk, by rw [hl_eq_zero hk0 (show -1 ≤ k - (k + 1) by omega)]; omega,
      wMin_le_fw hk (by omega)⟩

/-- `g_k(pk) < w_k(𝒪(j))` whenever `pk ≤ j + k - 2` and `j ≥ k + 1`. -/
theorem g_mul_lt_fw (hk : 1 ≤ k) {j : ℤ} {p : ℕ} (hp : 1 ≤ p) (hpk : (p : ℤ) * k ≤ j + k - 2)
    (hj : k + 1 ≤ j) : g k (p * k) < fw k j := by
  have hk0 : (0:ℤ) < k := by omega
  have e1 := fw_sub_one k j
  have e2 := fw_sub_one k (j - 1)
  rw [max_eq_left (show (0:ℤ) ≤ j by omega)] at e1
  rw [max_eq_left (show (0:ℤ) ≤ j - 1 by omega), show j - 1 - 1 = j - 2 by ring] at e2
  have q1 : 1 ≤ j / k := (Int.le_ediv_iff_mul_le hk0).mpr (by linarith)
  have q2 : 1 ≤ (j - 1) / k := (Int.le_ediv_iff_mul_le hk0).mpr (by linarith)
  rcases Nat.lt_or_ge p 2 with hp2 | hp2
  · obtain rfl : p = 1 := by omega
    simp only [Nat.cast_one, one_mul]
    rw [g_self hk]
    have := (wMin_bounds (k := k)).2
    have := fw_nonneg hk0 (j - 2)
    linarith
  · have hg := g_bridge hk0 (((p : ℤ) - 1) * k)
    rw [show ((p : ℤ) - 1) * k + k = (p : ℤ) * k by ring] at hg
    have hp2' : (2:ℤ) ≤ p := by exact_mod_cast hp2
    have hm := fw_mono hk0 (show ((p : ℤ) - 1) * k ≤ j - 2 by nlinarith)
    linarith

/-- For `j ≥ k + 1`, the maximal height `h_k(𝒪(-j))` is attained by every width in
`[g_k(pk), w_k(𝒪(j))]` for some `p ≥ 1` with `g_k(pk) < w_k(𝒪(j))`. -/
theorem max_height_widths (hk : 1 ≤ k) {j : ℤ} (hj : k + 1 ≤ j) :
    ∃ p : ℕ, 1 ≤ p ∧ g k (p * k) < fw k j ∧
      ∀ w, g k (p * k) ≤ w → w ≤ fw k j → (w, hl k (-j)) ∈ R k j := by
  have hk0 : (0:ℤ) < k := by omega
  obtain ⟨p, hp1, hp2⟩ := exists_Hs_eq_hl hk0 (j - 1)
  rw [show -(j - 1) - 1 = -j by ring] at hp1
  rcases hp2 with hp0 | ⟨_, hpk⟩
  · subst hp0
    rw [Hs_zero] at hp1
    have := hl_pos hk0 (show -j ≤ -2 by omega)
    omega
  · have hp : 1 ≤ p := by
      by_contra hcon
      push Not at hcon
      have hp0 : p = 0 := by omega
      subst hp0
      rw [Hs_zero] at hp1
      have := hl_pos hk0 (show -j ≤ -2 by omega)
      omega
    have hlt := g_mul_lt_fw hk hp (by linarith) hj
    refine ⟨p, hp, hlt, fun w hw1 hw2 => ?_⟩
    rw [mem_R_iff_core hk (by omega)]
    refine ⟨⟨p, hp, by rw [hp1], hw1⟩, ⟨j, by omega, le_rfl, ?_, hw2⟩⟩
    rw [hl_neg hk0 (show 1 ≤ j by omega)]
    omega

/-- A non-split bundle of maximal height: for `j ≥ k + 1` some realized width at height
`h_k(𝒪(-j))` is below `w_k(𝒪(j))`. -/
theorem exists_nonsplit_max_height (hk : 1 ≤ k) {j : ℤ} (hj : k + 1 ≤ j) :
    ∃ w, w < fw k j ∧ (w, hl k (-j)) ∈ R k j := by
  obtain ⟨p, -, hlt, hall⟩ := max_height_widths hk hj
  exact ⟨g k (p * k), hlt, hall _ le_rfl hlt.le⟩

/-- The upper-right corner `(w_k(𝒪(j)), h_k(𝒪(-j)))` is realized. -/
theorem split_mem (hk : 1 ≤ k) {j : ℤ} (hj : 1 ≤ j) : (fw k j, hl k (-j)) ∈ R k j := by
  have hk0 : (0:ℤ) < k := by omega
  rcases le_or_gt j k with hjk | hjk
  · have e : hl k (-j) = j - 1 := by
      rw [hl_neg hk0 hj, hl_eq_zero hk0 (show -1 ≤ k - j by omega)]; ring
    rw [e, mem_R_iff_core hk hj]
    refine ⟨⟨1, le_rfl, by rw [Hs_one], ?_⟩, ⟨j, by omega, le_rfl, ?_, le_rfl⟩⟩
    · simp only [Nat.cast_one, one_mul]; rw [g_self hk]; exact wMin_le_fw hk hj
    · rw [hl_eq_zero hk0 (show -1 ≤ k - j by omega)]; omega
  · obtain ⟨p, -, hlt, hall⟩ := max_height_widths hk (show k + 1 ≤ j by omega)
    exact hall _ hlt.le le_rfl

/-! ### Theorem 3(1): Question 19 has a negative answer for `j ≥ k + 2` -/

theorem fw_succ_succ_lt (hk : 1 ≤ k) : fw k (k + 1) < fw k (k + 2) := by
  have hk0 : (0:ℤ) < k := by omega
  have e := fw_sub_one k (k + 2)
  rw [show k + 2 - 1 = k + 1 by ring, max_eq_left (show (0:ℤ) ≤ k + 2 by omega)] at e
  have : 1 ≤ (k + 2) / k := (Int.le_ediv_iff_mul_le hk0).mpr (by linarith)
  linarith

/-- For `j ≥ k + 2` the corner `(w_k(𝒪(j)), j - 1)` is not realized. -/
theorem corner_top_not_mem (hk : 1 ≤ k) {j : ℤ} (hj : k + 2 ≤ j) : (fw k j, j - 1) ∉ R k j := by
  have hk0 : (0:ℤ) < k := by omega
  intro hR
  obtain ⟨-, -, ⟨d, -, -, hd3, hd4⟩⟩ := (mem_R_iff hk (by omega)).1 hR
  have hdk : d ≤ k + 1 := by
    by_contra hcon
    push Not at hcon
    have := hl_pos hk0 (show k - d ≤ -2 by omega)
    omega
  have h1 := fw_mono hk0 hdk
  have h2 := fw_mono hk0 hj
  have h3 := fw_succ_succ_lt hk
  linarith

/-- For every `h ≥ j` the pair `(w_min(k), h)` is not realized. -/
theorem corner_left_not_mem (hk : 1 ≤ k) {j h : ℤ} (hj : 1 ≤ j) (hh : j ≤ h) :
    (wMin k, h) ∉ R k j := by
  have hk0 : (0:ℤ) < k := by omega
  intro hR
  obtain ⟨-, ⟨m, hm1, hm2, hm3⟩, -⟩ := (mem_R_iff hk hj).1 hR
  have hm : 2 ≤ m := by
    by_contra hcon
    push Not at hcon
    obtain rfl : m = 1 := by omega
    rw [Hs_one] at hm2
    omega
  have hm' : (2:ℤ) ≤ m := by exact_mod_cast hm
  have hg := g_mono hk0 (show 2 * k ≤ (m : ℤ) * k by nlinarith)
  rw [g_two_mul hk0] at hg
  have := (wMin_bounds (k := k)).2
  linarith

theorem hl_gt_of_ge (hk : 1 ≤ k) {j : ℤ} (hj : k + 2 ≤ j) : j - 1 < hl k (-j) := by
  have hk0 : (0:ℤ) < k := by omega
  rw [hl_neg hk0 (show 1 ≤ j by omega)]
  have := hl_pos hk0 (show k - j ≤ -2 by omega)
  linarith

/-- **Theorem 3(1).** The whole rectangle `[w_min(k), w_k(𝒪(j))] × [j - 1, h_k(𝒪(-j))]` lies in
`𝓡(k, j)` iff `j ≤ k + 1`. -/
theorem rectangle_subset_iff (hk : 1 ≤ k) {j : ℤ} (hj : 1 ≤ j) :
    (∀ w h, wMin k ≤ w → w ≤ fw k j → j - 1 ≤ h → h ≤ hl k (-j) → (w, h) ∈ R k j) ↔
      j ≤ k + 1 := by
  have hk0 : (0:ℤ) < k := by omega
  constructor
  · intro hall
    by_contra hcon
    push Not at hcon
    have hl1 : j - 1 ≤ hl k (-j) := (hl_gt_of_ge hk (by omega)).le
    exact corner_top_not_mem hk (by omega)
      (hall _ _ (wMin_le_fw hk hj) le_rfl le_rfl hl1)
  · intro hjk w h hw1 hw2 hh1 hh2
    have e : hl k (-j) = j - 1 := by
      rw [hl_neg hk0 hj, hl_eq_zero hk0 (show -1 ≤ k - j by omega)]; ring
    have hh : h = j - 1 := by omega
    subst hh
    rw [mem_R_iff_core hk hj]
    refine ⟨⟨1, le_rfl, by rw [Hs_one],
      (by simp only [Nat.cast_one, one_mul]; rw [g_self hk]; exact hw1)⟩,
      ⟨j, by omega, le_rfl, ?_, hw2⟩⟩
    rw [hl_eq_zero hk0 (show -1 ≤ k - j by omega)]
    omega

/-- **Answer to Question 19: no.** For every `k ≥ 1` and `j ≥ k + 2` some pair inside the
Ballico–Gasparim–Köppe rectangle is not realized; both `(w_k(𝒪(j)), j - 1)` and
`(w_min(k), h_k(𝒪(-j)))` are such pairs. -/
theorem question19_negative (hk : 1 ≤ k) {j : ℤ} (hj : k + 2 ≤ j) :
    (fw k j, j - 1) ∉ R k j ∧ (wMin k, hl k (-j)) ∉ R k j ∧
      wMin k ≤ fw k j ∧ j - 1 < hl k (-j) := by
  have hlt := hl_gt_of_ge hk hj
  exact ⟨corner_top_not_mem hk hj, corner_left_not_mem hk (by omega) (by omega),
    wMin_le_fw hk (by omega), hlt⟩

/-! ### Theorem 3(2): `Z₁` and Ballico–Gasparim (2003) -/

theorem fw_one {j : ℤ} (hj : 0 ≤ j) : fw 1 j = j * (j + 1) / 2 := by
  rw [fw_closed one_pos hj, Int.ediv_one]
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self j
  rw [hr, show (r + r) / 2 = r by omega]
  linear_combination hr

theorem hl_one {j : ℤ} (hj : 1 ≤ j) : hl 1 (-j) = j * (j - 1) / 2 := by
  rw [hl_eq_fw one_pos, show (1:ℤ) - 2 - -j = j - 1 by ring, fw_one (by omega),
    show (j - 1) * (j - 1 + 1) = j * (j - 1) by ring]

/-- Ballico–Gasparim (2003), Theorem 0.2, fails on `Z₁` for every `j ≥ 3`: some pair with
`1 ≤ w ≤ j(j+1)/2` and `j - 1 ≤ h ≤ j(j-1)/2` is not realized. -/
theorem bg2003_thm02_false {j : ℤ} (hj : 3 ≤ j) :
    ∃ w h, 1 ≤ w ∧ w ≤ j * (j + 1) / 2 ∧ j - 1 ≤ h ∧ h ≤ j * (j - 1) / 2 ∧ (w, h) ∉ R 1 j := by
  obtain ⟨h1, -, h3, h4⟩ := question19_negative (k := 1) le_rfl (show 1 + 2 ≤ j by omega)
  have hw : wMin 1 = 1 := by simp [wMin]
  rw [fw_one (by omega)] at h1 h3
  rw [hl_one (by omega)] at h4
  exact ⟨j * (j + 1) / 2, j - 1, by rw [← hw]; exact h3, le_rfl, le_rfl, h4.le, h1⟩

/-- Ballico–Gasparim (2003), Proposition 0.4 (iii) ⇒ (i), fails on `Z₁` for every `j ≥ 2`:
height `j(j-1)/2` is attained with a width below `j(j+1)/2`, the width of `𝒪(j) ⊕ 𝒪(-j)`. -/
theorem bg2003_prop04_false {j : ℤ} (hj : 2 ≤ j) :
    ∃ w, w < j * (j + 1) / 2 ∧ (w, j * (j - 1) / 2) ∈ R 1 j := by
  obtain ⟨w, hw1, hw2⟩ := exists_nonsplit_max_height (k := 1) le_rfl (show 1 + 1 ≤ j by omega)
  rw [fw_one (by omega)] at hw1
  rw [hl_one (by omega)] at hw2
  exact ⟨w, hw1, hw2⟩

/-- The balancing sequence `(3,-3) → (3,-2) → (1,1)` on `Z₁` (the bundle `E(3, z u²)`) has width
`2` and height `3 = j(j-1)/2`. -/
theorem bg2003_prop04_witness :
    IsAdmissible 1 [(3, -3), (3, -2), (1, 1)] ∧ seqWidth 1 [(3, -3), (3, -2), (1, 1)] = 2 ∧
      seqHeight 1 [(3, -3), (3, -2), (1, 1)] = 3 := by
  refine ⟨by norm_num [IsAdmissible], ?_, ?_⟩
  · simp only [seqWidth]
    rw [fw_self one_pos]
    norm_num
  · simp only [seqHeight]
    rw [hl_of_nonneg (show (0:ℤ) ≤ 1 by norm_num)]
    norm_num

/-- **`𝓡(1, 3)`**: eight pairs; `(1,3), (4,2), (5,2), (6,2)` of the rectangle `[1,6] × [2,3]`
are missing. -/
theorem R_one_three :
    R 1 3 = {(1, 2), (2, 2), (3, 2), (2, 3), (3, 3), (4, 3), (5, 3), (6, 3)} := by
  ext ⟨w, h⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  have env2 := mem_R_iff_envelope (k := 1) (j := 3) (h := 2) (w := w) le_rfl (by norm_num)
    (m0 := 1) (d0 := 2) (lo := 1) (hi := 3) le_rfl (by decide) (fun m h1 h2 => by omega)
    (by norm_num) (by norm_num) (by decide)
    (fun d h1 h2 => by obtain rfl : d = 3 := by omega
                       decide) (by decide) (by decide)
  have env3 := mem_R_iff_envelope (k := 1) (j := 3) (h := 3) (w := w) le_rfl (by norm_num)
    (m0 := 2) (d0 := 3) (lo := 2) (hi := 6) (by norm_num) (by decide)
    (fun m h1 h2 => by obtain rfl : m = 1 := by omega
                       decide) (by norm_num) le_rfl (by decide) (fun d h1 h2 => by omega)
    (by decide) (by decide)
  constructor
  · intro hR
    obtain ⟨-, -, hh1, hh2⟩ := bgk_bounds le_rfl (by norm_num) hR
    have e : hl 1 (-3) = 3 := by decide
    rw [e] at hh2
    have hh1' : 2 ≤ h := by linarith
    interval_cases h
    · have := env2.1 hR; omega
    · have := env3.1 hR; omega
  · intro hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact env2.2 ⟨by norm_num, by norm_num⟩
      | exact env3.2 ⟨by norm_num, by norm_num⟩

/-- **`𝓡(2, 4)`**: six of the ten pairs of `[0,4] × [3,4]`. -/
theorem R_two_four : R 2 4 = {(0, 3), (1, 3), (2, 3), (2, 4), (3, 4), (4, 4)} := by
  ext ⟨w, h⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  have env3 := mem_R_iff_envelope (k := 2) (j := 4) (h := 3) (w := w) (by norm_num) (by norm_num)
    (m0 := 1) (d0 := 3) (lo := 0) (hi := 2) le_rfl (by decide) (fun m h1 h2 => by omega)
    (by norm_num) (by norm_num) (by decide)
    (fun d h1 h2 => by obtain rfl : d = 4 := by omega
                       decide) (by decide) (by decide)
  have env4 := mem_R_iff_envelope (k := 2) (j := 4) (h := 4) (w := w) (by norm_num) (by norm_num)
    (m0 := 2) (d0 := 4) (lo := 2) (hi := 4) (by norm_num) (by decide)
    (fun m h1 h2 => by obtain rfl : m = 1 := by omega
                       decide) (by norm_num) le_rfl (by decide) (fun d h1 h2 => by omega)
    (by decide) (by decide)
  constructor
  · intro hR
    obtain ⟨-, -, hh1, hh2⟩ := bgk_bounds (by norm_num) (by norm_num) hR
    have e : hl 2 (-4) = 4 := by decide
    rw [e] at hh2
    have hh1' : 3 ≤ h := by linarith
    interval_cases h
    · have := env3.1 hR; omega
    · have := env4.1 hR; omega
  · intro hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact env3.2 ⟨by norm_num, by norm_num⟩
      | exact env4.2 ⟨by norm_num, by norm_num⟩

/-- **`𝓡(3, 6)`**: nine of the eighteen pairs of `[0,5] × [5,7]`. -/
theorem R_three_six : R 3 6 = {(0, 5), (1, 5), (2, 5), (2, 6), (3, 6), (2, 7), (3, 7), (4, 7),
    (5, 7)} := by
  ext ⟨w, h⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  have env5 := mem_R_iff_envelope (k := 3) (j := 6) (h := 5) (w := w) (by norm_num) (by norm_num)
    (m0 := 1) (d0 := 4) (lo := 0) (hi := 2) le_rfl (by decide) (fun m h1 h2 => by omega)
    (by norm_num) (by norm_num) (by decide)
    (fun d h1 h2 => by
      rcases (show d = 5 ∨ d = 6 by omega) with rfl | rfl <;> decide) (by decide) (by decide)
  have env6 := mem_R_iff_envelope (k := 3) (j := 6) (h := 6) (w := w) (by norm_num) (by norm_num)
    (m0 := 2) (d0 := 5) (lo := 2) (hi := 3) (by norm_num) (by decide)
    (fun m h1 h2 => by obtain rfl : m = 1 := by omega
                       decide) (by norm_num) (by norm_num) (by decide)
    (fun d h1 h2 => by obtain rfl : d = 6 := by omega
                       decide) (by decide) (by decide)
  have env7 := mem_R_iff_envelope (k := 3) (j := 6) (h := 7) (w := w) (by norm_num) (by norm_num)
    (m0 := 2) (d0 := 6) (lo := 2) (hi := 5) (by norm_num) (by decide)
    (fun m h1 h2 => by obtain rfl : m = 1 := by omega
                       decide) (by norm_num) le_rfl (by decide) (fun d h1 h2 => by omega)
    (by decide) (by decide)
  constructor
  · intro hR
    obtain ⟨-, -, hh1, hh2⟩ := bgk_bounds (by norm_num) (by norm_num) hR
    have e : hl 3 (-6) = 7 := by decide
    rw [e] at hh2
    have hh1' : 5 ≤ h := by linarith
    interval_cases h
    · have := env5.1 hR; omega
    · have := env6.1 hR; omega
    · have := env7.1 hR; omega
  · intro hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | exact env5.2 ⟨by norm_num, by norm_num⟩
      | exact env6.2 ⟨by norm_num, by norm_num⟩
      | exact env7.2 ⟨by norm_num, by norm_num⟩

/-! ### Theorem 3(3): all splitting types -/

theorem mem_Rall_zero (hk : 1 ≤ k) {w : ℤ} : (w, 0) ∈ Rall k ↔ 0 ≤ w ∧ w ≤ fw k 1 := by
  have hk0 : (0:ℤ) < k := by omega
  constructor
  · rintro ⟨j, hj0, hR⟩
    rcases eq_or_lt_of_le hj0 with hj | hj
    · subst hj
      rw [R_zero hk, Set.mem_singleton_iff, Prod.mk.injEq] at hR
      rw [hR.1]
      exact ⟨le_rfl, fw_nonneg hk0 1⟩
    · obtain ⟨w1, w2, h1, -⟩ := bgk_bounds hk (show 1 ≤ j by omega) hR
      have hj1 : j = 1 := by omega
      subst hj1
      exact ⟨le_trans (wMin_bounds (k := k)).1 w1, w2⟩
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with hw | hw
    · subst hw
      exact ⟨0, le_rfl, by rw [R_zero hk]; rfl⟩
    · have hk1 : k = 1 := by
        by_contra hcon
        rw [fw_of_lt (show (1:ℤ) < k by omega)] at h2
        omega
      subst hk1
      rw [fw_self one_pos] at h2
      have hw1 : w = 1 := by omega
      subst hw1
      refine ⟨1, by norm_num, ?_⟩
      rw [mem_R_iff_core le_rfl le_rfl]
      refine ⟨⟨1, le_rfl, by rw [Hs_one]; norm_num, ?_⟩, ⟨1, by norm_num, le_rfl, ?_, ?_⟩⟩
      · simp only [Nat.cast_one, one_mul]; rw [g_self le_rfl]; simp [wMin]
      · rw [hl_of_nonneg (show (0:ℤ) ≤ 1 - 1 by norm_num)]; norm_num
      · rw [fw_self one_pos]

/-- **Theorem 3(3).** For `h ≥ 1`, `(w, h)` is realized by some splitting type iff
`w_min(k) ≤ w ≤ w_k(𝒪(d))` for some `d ≥ 0` with `h_k(𝒪(-d)) ≤ h`. -/
theorem mem_Rall_pos (hk : 1 ≤ k) {w h : ℤ} (hh : 1 ≤ h) :
    (w, h) ∈ Rall k ↔ wMin k ≤ w ∧ ∃ d, 0 ≤ d ∧ hl k (-d) ≤ h ∧ w ≤ fw k d := by
  have hk0 : (0:ℤ) < k := by omega
  constructor
  · rintro ⟨j, hj0, hR⟩
    rcases eq_or_lt_of_le hj0 with hj | hj
    · subst hj
      rw [R_zero hk, Set.mem_singleton_iff, Prod.mk.injEq] at hR
      omega
    · obtain ⟨hw1, -, -, -⟩ := bgk_bounds hk (show 1 ≤ j by omega) hR
      obtain ⟨-, -, ⟨d, hd1, hd2, hd3, hd4⟩⟩ := (mem_R_iff hk (show 1 ≤ j by omega)).1 hR
      refine ⟨hw1, d, hd1, ?_, hd4⟩
      rcases eq_or_lt_of_le hd1 with hd | hd
      · subst hd
        rw [neg_zero, hl_of_nonneg (le_refl (0:ℤ))]
        omega
      · rw [hl_neg hk0 (show 1 ≤ d by omega)]
        linarith
  · rintro ⟨hw, d, hd0, hdh, hdw⟩
    obtain ⟨e, he0, hed, hew, hemin⟩ := exists_min_arg hd0 hdw
    have hle : hl k (-e) ≤ h := le_trans (hl_anti hk0 (show -d ≤ -e by omega)) hdh
    have hje : e ≤ h + 1 - hl k (k - e) := by
      rcases eq_or_lt_of_le he0 with he | he
      · subst he
        rw [sub_zero, hl_of_nonneg hk0.le]
        omega
      · rw [hl_neg hk0 (show 1 ≤ e by omega)] at hle
        linarith
    have hj1 : 1 ≤ h + 1 - hl k (k - e) := by
      rcases eq_or_lt_of_le he0 with he | he
      · subst he
        rw [sub_zero, hl_of_nonneg hk0.le]
        omega
      · omega
    refine ⟨h + 1 - hl k (k - e), by omega, ?_⟩
    rw [mem_R_iff_core hk hj1]
    obtain ⟨p, hp1, hp2⟩ := exists_Hs_eq_hl hk0 (e - k - 1)
    rw [show -(e - k - 1) - 1 = k - e by ring] at hp1
    refine ⟨⟨p + 1, by omega, ?_, ?_⟩, ⟨e, he0, hje, by omega, hew⟩⟩
    · rw [Hs_succ]
      have := Hs_mono (k := k) p (show e - k - 1 ≤ h + 1 - hl k (k - e) - 1 - k by linarith)
      linarith
    · rcases hp2 with hp0 | ⟨hy, hpk⟩
      · subst hp0
        simp only [zero_add, Nat.cast_one, one_mul]
        rw [g_self hk]
        exact hw
      · rcases hemin with he | he
        · omega
        · have he' : fw k (e - 1) + 1 ≤ w := he
          have hg := g_bridge hk0 ((p : ℤ) * k)
          rw [show (p : ℤ) * k + k = ((p + 1 : ℕ) : ℤ) * k by push_cast; ring] at hg
          have hm := fw_mono hk0 (show (p : ℤ) * k ≤ e - 1 by linarith)
          linarith

/-- Question 19 is negative also when the splitting type is not fixed: the corner
`(w_k(𝒪(k+2)), k+1)`, admissible for `j = k + 2`, is not realized by any `j ≥ 0`. -/
theorem unfixed_corner_not_mem (hk : 1 ≤ k) : (fw k (k + 2), k + 1) ∉ Rall k := by
  have hk0 : (0:ℤ) < k := by omega
  rw [mem_Rall_pos hk (by omega)]
  rintro ⟨-, d, -, hdh, hdw⟩
  have hdk : d ≤ k + 1 := by
    by_contra hcon
    push Not at hcon
    have h1 := hl_anti hk0 (show -d ≤ -(k + 2) by omega)
    have h2 := hl_neg hk0 (show 1 ≤ k + 2 by omega)
    rw [show k - (k + 2) = -2 by ring, hl_rec hk0 (-2),
      max_eq_left (show (0:ℤ) ≤ -(-2) - 1 by norm_num),
      hl_eq_zero hk0 (show -1 ≤ -2 + k by omega)] at h2
    linarith
  have h1 := fw_mono hk0 hdk
  have h2 := fw_succ_succ_lt hk
  linarith

theorem unfixed_corner_admissible (hk : 1 ≤ k) :
    wMin k ≤ fw k (k + 2) ∧ (k + 2) - 1 ≤ k + 1 ∧ k + 1 ≤ hl k (-(k + 2)) := by
  have := hl_gt_of_ge hk (le_refl (k + 2))
  exact ⟨wMin_le_fw hk (by omega), by omega, by linarith⟩

/-! ### Theorem 4: the local Euler characteristic -/

/-- Adjacent heights share a realized width. -/
theorem common_width (hk : 1 ≤ k) {j h : ℤ} (hj : 1 ≤ j) (hh1 : j - 1 ≤ h)
    (hh2 : h + 1 ≤ hl k (-j)) : ∃ w, (w, h) ∈ R k j ∧ (w, h + 1) ∈ R k j := by
  have hk0 : (0:ℤ) < k := by omega
  obtain ⟨p, hp, -⟩ := exists_Hs_eq_hl hk0 (j - 1)
  rw [show -(j - 1) - 1 = -j by ring] at hp
  have hex : ∃ m : ℕ, h + 1 ≤ Hs k (j - 1) m := ⟨p, by rw [hp]; exact hh2⟩
  have hm : h + 1 ≤ Hs k (j - 1) (Nat.find hex) := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, Hs_zero] at hm
    omega
  have hm1 : Nat.find hex ≠ 1 := by
    intro h0
    rw [h0, Hs_one] at hm
    omega
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 2 := ⟨Nat.find hex - 2, by omega⟩
  have hprev : ¬ h + 1 ≤ Hs k (j - 1) (n + 1) := Nat.find_min hex (by omega)
  push Not at hprev
  rw [hn] at hm
  have hlast := Hs_succ_right k (j - 1) (n + 1)
  rw [show n + 1 + 1 = n + 2 by ring] at hlast
  have hterm : 1 ≤ j - 1 - ((n + 1 : ℕ) : ℤ) * k := by linarith
  have hsucc := Hs_succ k (j - 1) n
  have hmono := Hs_mono (k := k) n (show (n : ℤ) * k ≤ j - 1 - k by push_cast at hterm; nlinarith)
  have hlm := hl_mul hk0 n
  have hd : hl k (k - (((n + 1 : ℕ) : ℤ) * k + 1)) = Hs k ((n : ℤ) * k) n := by
    rw [show k - (((n + 1 : ℕ) : ℤ) * k + 1) = -((n : ℤ) * k) - 1 by push_cast; ring, hlm]
  have hlow : j - 1 + hl k (k - (((n + 1 : ℕ) : ℤ) * k + 1)) ≤ h := by
    rw [hd]; linarith
  have hgw : g k ((n + 2 : ℕ) * k) ≤ fw k (((n + 1 : ℕ) : ℤ) * k + 1) := by
    have hg := g_bridge hk0 (((n + 1 : ℕ) : ℤ) * k)
    rw [show ((n + 1 : ℕ) : ℤ) * k + k = ((n + 2 : ℕ) : ℤ) * k by push_cast; ring] at hg
    have hs := fw_succ k (show (0:ℤ) ≤ ((n + 1 : ℕ) : ℤ) * k by positivity)
    have hq : 1 ≤ (((n + 1 : ℕ) : ℤ) * k + 1) / k := by
      rw [show ((n + 1 : ℕ) : ℤ) * k + 1 = 1 + ((n + 1 : ℕ) : ℤ) * k by ring,
        Int.add_mul_ediv_right _ _ hk0.ne']
      have : 0 ≤ (1:ℤ) / k := Int.ediv_nonneg (by norm_num) hk0.le
      push_cast; linarith
    linarith
  have hdj : ((n + 1 : ℕ) : ℤ) * k + 1 ≤ j := by linarith
  have hdpos : (0:ℤ) ≤ ((n + 1 : ℕ) : ℤ) * k + 1 := by positivity
  refine ⟨g k ((n + 2 : ℕ) * k), ?_, ?_⟩
  · rw [mem_R_iff_core hk hj]
    exact ⟨⟨n + 2, by omega, by linarith, le_rfl⟩,
      ⟨((n + 1 : ℕ) : ℤ) * k + 1, hdpos, hdj, by linarith, hgw⟩⟩
  · rw [mem_R_iff_core hk hj]
    exact ⟨⟨n + 2, by omega, hm, le_rfl⟩,
      ⟨((n + 1 : ℕ) : ℤ) * k + 1, hdpos, hdj, by linarith, hgw⟩⟩

/-- **Theorem 4(1).** Every integer between the sharp bounds of Ballico–Gasparim–Köppe is the
local Euler characteristic `w + h` of a realized pair. -/
theorem chi_complete (hk : 1 ≤ k) {j : ℤ} (hj : 1 ≤ j) (χ : ℤ) :
    (∃ w h, (w, h) ∈ R k j ∧ w + h = χ) ↔
      wMin k + (j - 1) ≤ χ ∧ χ ≤ fw k j + hl k (-j) := by
  have hk0 : (0:ℤ) < k := by omega
  constructor
  · rintro ⟨w, h, hR, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := bgk_bounds hk hj hR
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have key : ∀ n : ℕ, ∀ h : ℤ, hl k (-j) - h = n → j - 1 ≤ h →
        (∃ w0, (w0, h) ∈ R k j ∧ w0 + h ≤ χ) → ∃ w h', (w, h') ∈ R k j ∧ w + h' = χ := by
      intro n
      induction n with
      | zero =>
        rintro h hn hh ⟨w0, hw0, hw0χ⟩
        have hh' : h = hl k (-j) := by push_cast at hn; linarith
        subst hh'
        exact ⟨χ - hl k (-j), hl k (-j),
          mem_R_between hk hj hw0 (split_mem hk hj) (by linarith) (by linarith), by ring⟩
      | succ n ih =>
        rintro h hn hh ⟨w0, hw0, hw0χ⟩
        push_cast at hn
        by_cases hnext : ∃ w1, (w1, h + 1) ∈ R k j ∧ w1 + (h + 1) ≤ χ
        · exact ih (h + 1) (by linarith) (by linarith) hnext
        · push Not at hnext
          obtain ⟨w, hwh, hwh1⟩ := common_width hk hj hh (by linarith)
          have := hnext w hwh1
          exact ⟨χ - h, h, mem_R_between hk hj hw0 hwh (by linarith) (by linarith), by ring⟩
    have hnn : 0 ≤ hl k (-j) - (j - 1) := by
      rw [hl_neg hk0 hj]
      have := hl_nonneg k (k - j)
      linarith
    exact key (hl k (-j) - (j - 1)).toNat (j - 1) (Int.toNat_of_nonneg hnn).symm le_rfl
      ⟨wMin k, bottom_mem hk hj, by linarith⟩

/-- `w_k(𝒪(nk)) + h_k(𝒪(-nk)) = n²k` (Ballico–Gasparim–Köppe, Cor. 2.18 for `b = 0`). -/
theorem chi_max_mul (hk : 1 ≤ k) (n : ℕ) : fw k (n * k) + hl k (-(n * k)) = (n : ℤ) ^ 2 * k := by
  have hk0 : (0:ℤ) < k := by omega
  induction n with
  | zero => simp [fw_of_nonpos, hl_of_nonneg]
  | succ n ih =>
    have hnk : (0:ℤ) ≤ (n : ℤ) * k := mul_nonneg (by positivity) hk0.le
    rw [show ((n + 1 : ℕ) : ℤ) * k = (n : ℤ) * k + k by push_cast; ring, fw_add_k hk0, hl_rec hk0,
      show -((n : ℤ) * k + k) + k = -((n : ℤ) * k) by ring,
      max_eq_left (show (0:ℤ) ≤ (n : ℤ) * k + 1 by linarith),
      max_eq_left (show (0:ℤ) ≤ -(-((n : ℤ) * k + k)) - 1 by linarith)]
    push_cast
    linear_combination ih

/-- **Theorem 4(2).** For `k ≥ 2`, the local Euler characteristics of rank-2 bundles with
`c₁ = 0` and splitting type `j = nk` (instantons) are exactly `{0, k - 1, k} ∪ [2k - 1, ∞)`. -/
theorem instanton_spectrum (hk : 2 ≤ k) (χ : ℤ) :
    (∃ n : ℕ, ∃ w h, (w, h) ∈ R k (n * k) ∧ w + h = χ) ↔
      χ = 0 ∨ χ = k - 1 ∨ χ = k ∨ 2 * k - 1 ≤ χ := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0:ℤ) < k := by omega
  have hw0 : wMin k = 0 := by simp [wMin]; omega
  constructor
  · rintro ⟨n, w, h, hR, rfl⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [Nat.cast_zero, zero_mul, R_zero hk1, Set.mem_singleton_iff, Prod.mk.injEq] at hR
      left; omega
    · have hn' : (1:ℤ) ≤ n := by exact_mod_cast hn
      have hj : 1 ≤ (n : ℤ) * k := by nlinarith
      obtain ⟨c1, c2⟩ := (chi_complete hk1 hj (w + h)).1 ⟨w, h, hR, rfl⟩
      rw [chi_max_mul hk1] at c2
      rw [hw0] at c1
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · obtain rfl : n = 1 := by omega
        push_cast at c1 c2
        omega
      · have : (2:ℤ) ≤ n := by exact_mod_cast h2
        right; right; right; nlinarith
  · rintro (h0 | h1 | h2 | h3)
    · exact ⟨0, 0, 0, by rw [Nat.cast_zero, zero_mul, R_zero hk1]; rfl, by omega⟩
    · obtain ⟨w, h, hR, hs⟩ := (chi_complete hk1 (show 1 ≤ ((1 : ℕ) : ℤ) * k by push_cast; omega)
        χ).2 ⟨by rw [hw0]; push_cast; omega, by rw [chi_max_mul hk1]; push_cast; omega⟩
      exact ⟨1, w, h, hR, hs⟩
    · obtain ⟨w, h, hR, hs⟩ := (chi_complete hk1 (show 1 ≤ ((1 : ℕ) : ℤ) * k by push_cast; omega)
        χ).2 ⟨by rw [hw0]; push_cast; omega, by rw [chi_max_mul hk1]; push_cast; omega⟩
      exact ⟨1, w, h, hR, hs⟩
    · set q := (χ + 1) / k with hq
      have hq1 : q * k ≤ χ + 1 := Int.ediv_mul_le _ hk0.ne'
      have hq2 : χ + 1 < (q + 1) * k := by
        have := Int.lt_ediv_add_one_mul_self (χ + 1) hk0
        linarith
      have hq3 : 2 ≤ q := (Int.le_ediv_iff_mul_le hk0).mpr (by linarith)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
      rw [hn] at hq1 hq2 hq3
      have hj : 1 ≤ (n : ℤ) * k := by nlinarith
      obtain ⟨w, h, hR, hs⟩ := (chi_complete hk1 hj χ).2
        ⟨by rw [hw0]; linarith, by rw [chi_max_mul hk1]; nlinarith⟩
      exact ⟨n, w, h, hR, hs⟩

/-- The only instanton charge gaps on `Z_k`, `k ≥ 2`, are `[1, k - 2]` and `[k + 1, 2k - 2]`. -/
theorem instanton_gaps (hk : 2 ≤ k) {χ : ℤ} (hχ : 0 ≤ χ) :
    (¬ ∃ n : ℕ, ∃ w h, (w, h) ∈ R k (n * k) ∧ w + h = χ) ↔
      (1 ≤ χ ∧ χ ≤ k - 2) ∨ (k + 1 ≤ χ ∧ χ ≤ 2 * k - 2) := by
  rw [instanton_spectrum hk]
  omega

end BallicoGasparimEulerRange
