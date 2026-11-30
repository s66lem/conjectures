import Mathlib

/-!
# Real-rootedness of the `(ℓ, r)`-Lah polynomials (Tankosič, Conjecture 10)

A. Žigon Tankosič, *The (ℓ, r)-Lah Numbers*, J. Integer Seq. **26** (2023), Article 23.2.6.

The `(ℓ, r)`-Lah numbers `⟨n, k⟩_r^{(ℓ)}` satisfy (Theorem 4 of the paper)
`⟨n, k⟩ = (n + k - 1)^ℓ ⟨n - 1, k⟩ + ⟨n - 1, k - 1⟩` for `n > r`, with `⟨r, r⟩ = 1` and
`⟨n, k⟩ = 0` unless `r ≤ k ≤ n`. Conjecture 10 states that every root of
`P_n^{ℓ, r}(x) = ∑_k ⟨n, k⟩_r^{(ℓ)} x^k` is real and non-positive.

Proof outline (all steps are proved below):

1. `R_n = X^n P_n` satisfies `R_{n+1} = X (X R_n + θ^ℓ R_n)` with `θ = X · d/dX`
   (`xpow_mul_lahPoly_succ`).
2. With `E : X^m ↦ X^m / (m!)^(ℓ-1)`, the sequence `H` defined by
   `H_{j+1} = (θ^(ℓ-1) X)^2 (1 + D) H_j` satisfies `E H_j = R_{r+j}` (`Eop_conjStep`, `Eop_hSeq`).
3. `p ↦ β p + p'` preserves real-rootedness for every real `β` (Rolle applied to
   `exp (β x) p(x)` plus multiplicity counting, `splits_shift`). Hence `θ`, `X ·` and `1 + D`
   preserve it, and so does `X^m ↦ X^m / m!`, because
   `N! · E₁ p = (reverse p)(D) X^N` with `N = deg p` (`opD_reverse_X_pow`, `E1_splits`).
4. A nonzero real polynomial with nonnegative coefficients has no positive root
   (`roots_nonpos_of_coeff_nonneg`).
5. Main theorem: `tankosic_conjecture_10`.
-/

open Polynomial

namespace TankosicLrLahRealRoots

/-! ## The `(ℓ, r)`-Lah numbers and polynomials -/

/-- `lrLah l r n k = ⟨n, k⟩_r^{(l)}`: `⟨r, r⟩ = 1`, rows below `r` vanish, and for `n + 1 > r`
the recurrence `⟨n+1, k⟩ = (n + k)^l ⟨n, k⟩ + ⟨n, k - 1⟩` of Tankosič's Theorem 4 holds. -/
def lrLah (l r : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if r = 0 ∧ k = 0 then 1 else 0
  | n + 1, k =>
      if r = n + 1 then (if k = r then 1 else 0)
      else (n + k) ^ l * lrLah l r n k + (if k = 0 then 0 else lrLah l r n (k - 1))

/-- Example 3 of the paper: `⟨4, 3⟩_2^{(2)} = 52`. -/
theorem lrLah_example3 : lrLah 2 2 4 3 = 52 := by decide

/-- For `l = 1, r = 1` the numbers are the classical Lah numbers, e.g. `L(6, 3) = 1200`. -/
theorem lrLah_classical : lrLah 1 1 6 3 = 1200 := by decide

/-- The `(ℓ, r)`-Lah polynomial `P_n^{ℓ, r}(x) = ∑_{k=0}^n ⟨n, k⟩_r^{(ℓ)} x^k` (equation (28)). -/
noncomputable def lahPoly (l r n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (lrLah l r n k : ℝ) * X ^ k

theorem lrLah_eq_zero_of_lt {l r n k : ℕ} (h : n < k) : lrLah l r n k = 0 := by
  induction n generalizing k with
  | zero =>
    simp only [lrLah]
    rw [if_neg (by omega)]
  | succ n ih =>
    simp only [lrLah]
    rw [ih (by omega), ih (by omega)]
    split_ifs <;> omega

theorem lrLah_self (l r k : ℕ) : lrLah l r r k = if k = r then 1 else 0 := by
  cases r with
  | zero => simp [lrLah]
  | succ n => simp [lrLah]

theorem lrLah_succ {l r n : ℕ} (h : r ≤ n) (k : ℕ) :
    lrLah l r (n + 1) k =
      (n + k) ^ l * lrLah l r n k + (if k = 0 then 0 else lrLah l r n (k - 1)) := by
  simp only [lrLah]
  rw [if_neg (by omega)]

theorem lrLah_diag {l r n : ℕ} (h : r ≤ n) : lrLah l r n n = 1 := by
  induction n, h using Nat.le_induction with
  | base => simp [lrLah_self]
  | succ n hn ih =>
    rw [lrLah_succ hn, lrLah_eq_zero_of_lt (by omega : n < n + 1), if_neg (by omega)]
    simpa using ih

theorem coeff_lahPoly (l r n k : ℕ) : (lahPoly l r n).coeff k = lrLah l r n k := by
  simp only [lahPoly, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [lrLah_eq_zero_of_lt (by omega)]
    simp

theorem lahPoly_ne_zero (l : ℕ) {r n : ℕ} (h : r ≤ n) : lahPoly l r n ≠ 0 := by
  intro h0
  have := congrArg (fun q => q.coeff n) h0
  simp [coeff_lahPoly, lrLah_diag h] at this

theorem lahPoly_self (l r : ℕ) : lahPoly l r r = X ^ r := by
  ext k
  rw [coeff_lahPoly, lrLah_self, coeff_X_pow]
  split_ifs <;> simp

/-! ## Step 1: operator form of the recurrence -/

/-- The Euler operator `θ = X · d/dX`. -/
noncomputable def theta (p : ℝ[X]) : ℝ[X] := X * derivative p

theorem coeff_theta (p : ℝ[X]) (m : ℕ) : (theta p).coeff m = (m : ℝ) * p.coeff m := by
  cases m with
  | zero => rw [theta, coeff_X_mul_zero]; simp
  | succ m => rw [theta, coeff_X_mul, coeff_derivative]; push_cast; ring

theorem coeff_theta_iterate (j : ℕ) (p : ℝ[X]) (m : ℕ) :
    (theta^[j] p).coeff m = (m : ℝ) ^ j * p.coeff m := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', coeff_theta, ih]; ring

theorem coeff_xpow_mul_lahPoly (l r n j : ℕ) :
    (X ^ n * lahPoly l r n).coeff j = if n ≤ j then (lrLah l r n (j - n) : ℝ) else 0 := by
  rw [coeff_X_pow_mul', coeff_lahPoly]

/-- **Step 1.** `R_{n+1} = X (X + θ^ℓ) R_n` for `R_n = X^n P_n^{ℓ, r}` and `n ≥ r`. -/
theorem xpow_mul_lahPoly_succ (l : ℕ) {r n : ℕ} (h : r ≤ n) :
    X ^ (n + 1) * lahPoly l r (n + 1) =
      X * (X * (X ^ n * lahPoly l r n) + theta^[l] (X ^ n * lahPoly l r n)) := by
  ext m
  rcases m with _ | _ | m
  · rw [coeff_X_mul_zero, coeff_xpow_mul_lahPoly, if_neg (by omega)]
  · rw [coeff_X_mul, coeff_add, coeff_X_mul_zero, coeff_theta_iterate,
      coeff_xpow_mul_lahPoly, coeff_xpow_mul_lahPoly]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos (by omega), if_pos (by omega), lrLah_succ h]
      simp
    · rw [if_neg (by omega), if_neg (by omega)]
      simp
  · rw [coeff_X_mul, coeff_add, coeff_X_mul, coeff_theta_iterate,
      coeff_xpow_mul_lahPoly, coeff_xpow_mul_lahPoly, coeff_xpow_mul_lahPoly]
    by_cases h1 : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show n + k + 1 + 1 - (n + 1) = k + 1 by omega, show n + k - n = k by omega,
        show n + k + 1 - n = k + 1 by omega, lrLah_succ h, if_neg (by omega),
        show k + 1 - 1 = k by omega]
      push_cast
      ring
    · by_cases h2 : m + 1 = n
      · subst h2
        rw [if_pos (by omega), if_neg (by omega), if_pos (by omega),
          show m + 1 + 1 - (m + 1 + 1) = 0 by omega, show m + 1 - (m + 1) = 0 by omega,
          lrLah_succ h, if_pos rfl]
        push_cast
        ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp

theorem xpow_mul_lahPoly_self (l r : ℕ) : X ^ r * lahPoly l r r = X ^ (2 * r) := by
  rw [lahPoly_self, ← pow_add, two_mul]

/-! ## Step 2: conjugation by `E : X^m ↦ X^m / (m!)^(ℓ-1)` -/

/-- Coefficientwise scaling `X^k ↦ w k · X^k`. -/
noncomputable def scale (w : ℕ → ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C (w k * p.coeff k) * X ^ k

theorem coeff_scale (w : ℕ → ℝ) (p : ℝ[X]) (m : ℕ) : (scale w p).coeff m = w m * p.coeff m := by
  simp only [scale, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

theorem scale_add (w : ℕ → ℝ) (p q : ℝ[X]) : scale w (p + q) = scale w p + scale w q := by
  ext m
  simp only [coeff_scale, coeff_add]
  ring

theorem scale_C_mul_X_pow (w : ℕ → ℝ) (a : ℝ) (j : ℕ) :
    scale w (C a * X ^ j) = C (w j * a) * X ^ j := by
  ext m
  rw [coeff_scale, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; rfl
  · simp

/-- `E₁ : X^m ↦ X^m / m!`. -/
noncomputable def E1 : ℝ[X] → ℝ[X] := scale fun k => ((k.factorial : ℝ))⁻¹

/-- `E : X^m ↦ X^m / (m!)^e`; the paper's case is `e = ℓ - 1`. -/
noncomputable def Eop (e : ℕ) : ℝ[X] → ℝ[X] := scale fun k => ((k.factorial : ℝ) ^ e)⁻¹

theorem Eop_zero (p : ℝ[X]) : Eop 0 p = p := by
  ext m
  simp [Eop, coeff_scale]

theorem Eop_succ (e : ℕ) (p : ℝ[X]) : Eop (e + 1) p = E1 (Eop e p) := by
  ext m
  simp only [Eop, E1, coeff_scale]
  rw [pow_succ, mul_inv]
  ring

/-- One step of the conjugated recurrence: `h ↦ (θ^(ℓ-1) X)^2 (1 + D) h`. -/
noncomputable def conjStep (l : ℕ) (h : ℝ[X]) : ℝ[X] :=
  theta^[l - 1] (X * theta^[l - 1] (X * (h + derivative h)))

/-- **Step 2.** `E (θ^e X)^2 (1 + D) = X (X + θ^(e+1)) E` with `E = Eop e`, checked on
coefficients. -/
theorem Eop_conjStep (e : ℕ) (h : ℝ[X]) :
    Eop e (conjStep (e + 1) h) = X * (X * Eop e h + theta^[e + 1] (Eop e h)) := by
  ext m
  simp only [Eop]
  rcases m with _ | _ | m
  · rw [coeff_scale, conjStep, coeff_theta_iterate, coeff_X_mul_zero, coeff_X_mul_zero]
    simp
  · rw [coeff_scale, conjStep, coeff_theta_iterate, coeff_X_mul, coeff_theta_iterate,
      coeff_X_mul_zero, coeff_X_mul, coeff_add, coeff_X_mul_zero, coeff_theta_iterate]
    simp
  · rw [coeff_scale, conjStep, coeff_theta_iterate, coeff_X_mul, coeff_theta_iterate,
      coeff_X_mul, coeff_add, coeff_derivative, coeff_X_mul, coeff_add, coeff_X_mul,
      coeff_theta_iterate, coeff_scale, coeff_scale]
    rw [Nat.add_sub_cancel]
    have hf1 : ((m + 1).factorial : ℝ) ^ e = ((m + 1 : ℕ) : ℝ) ^ e * (m.factorial : ℝ) ^ e := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
    have hf2 : ((m + 1 + 1).factorial : ℝ) ^ e =
        ((m + 1 + 1 : ℕ) : ℝ) ^ e * ((m + 1).factorial : ℝ) ^ e := by
      rw [Nat.factorial_succ (m + 1), Nat.cast_mul, mul_pow]
    rw [hf2, hf1, pow_succ]
    -- `ring` expands products of sums before inverting, so the powers become opaque atoms.
    obtain ⟨P, hPd⟩ : ∃ P : ℝ, ((m + 1 + 1 : ℕ) : ℝ) ^ e = P := ⟨_, rfl⟩
    obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, ((m + 1 : ℕ) : ℝ) ^ e = Q := ⟨_, rfl⟩
    obtain ⟨F, hFd⟩ : ∃ F : ℝ, (m.factorial : ℝ) ^ e = F := ⟨_, rfl⟩
    have iP : P * P⁻¹ = 1 := mul_inv_cancel₀ (by rw [← hPd]; positivity)
    have iQ : Q * Q⁻¹ = 1 := mul_inv_cancel₀ (by rw [← hQd]; positivity)
    rw [hPd, hQd, hFd]
    push_cast
    linear_combination (F⁻¹ * Q * Q⁻¹ * (h.coeff m + h.coeff (m + 1) * ((m : ℝ) + 1))) * iP +
      (F⁻¹ * h.coeff m) * iQ

/-- The conjugated sequence `H_j` (it corresponds to `n = r + j`). -/
noncomputable def hSeq (l r : ℕ) : ℕ → ℝ[X]
  | 0 => C (((2 * r).factorial : ℝ) ^ (l - 1)) * X ^ (2 * r)
  | j + 1 => conjStep l (hSeq l r j)

theorem Eop_hSeq (e r j : ℕ) :
    Eop e (hSeq (e + 1) r j) = X ^ (r + j) * lahPoly (e + 1) r (r + j) := by
  induction j with
  | zero =>
    show Eop e (hSeq (e + 1) r 0) = X ^ r * lahPoly (e + 1) r r
    rw [xpow_mul_lahPoly_self, hSeq, Nat.add_sub_cancel, Eop,
      scale_C_mul_X_pow]
    have h0 : ((2 * r).factorial : ℝ) ^ e ≠ 0 := by positivity
    rw [inv_mul_cancel₀ h0, C_1, one_mul]
  | succ j ih =>
    rw [hSeq, Eop_conjStep, ih, ← xpow_mul_lahPoly_succ (e + 1) (Nat.le_add_right r j)]
    rfl

/-! ## Step 3: real-rootedness is preserved -/

/-- If `g` has at least as many roots between the roots of `p` as interleaving requires, and
`g` keeps each root of `p` with multiplicity at least one less, then `p` has at most one more
root than `g` (counted with multiplicity). -/
theorem card_roots_le_of_interleave {p g : ℝ[X]}
    (hmult : ∀ t, p.rootMultiplicity t - 1 ≤ g.rootMultiplicity t)
    (hint : p.roots.toFinset.card ≤ (g.roots.toFinset \ p.roots.toFinset).card + 1) :
    Multiset.card p.roots ≤ Multiset.card g.roots + 1 :=
  calc
    Multiset.card p.roots = ∑ x ∈ p.roots.toFinset, p.roots.count x :=
      (Multiset.toFinset_sum_count_eq _).symm
    _ = ∑ x ∈ p.roots.toFinset, (p.roots.count x - 1 + 1) :=
      (Eq.symm <| Finset.sum_congr rfl fun _ hx => tsub_add_cancel_of_le <|
        Nat.succ_le_iff.2 <| Multiset.count_pos.2 <| Multiset.mem_toFinset.1 hx)
    _ = (∑ x ∈ p.roots.toFinset, (p.rootMultiplicity x - 1)) + p.roots.toFinset.card := by
      simp only [Finset.sum_add_distrib, Finset.card_eq_sum_ones, count_roots]
    _ ≤ (∑ x ∈ p.roots.toFinset, g.rootMultiplicity x) +
          ((g.roots.toFinset \ p.roots.toFinset).card + 1) :=
      add_le_add (Finset.sum_le_sum fun _ _ => hmult _) hint
    _ ≤ (∑ x ∈ p.roots.toFinset, g.roots.count x) +
          ((∑ x ∈ g.roots.toFinset \ p.roots.toFinset, g.roots.count x) + 1) := by
      simp only [← count_roots, Finset.card_eq_sum_ones]
      gcongr with x hx
      rw [Nat.succ_le_iff, Multiset.count_pos, ← Multiset.mem_toFinset]
      exact (Finset.mem_sdiff.1 hx).1
    _ = Multiset.card g.roots + 1 := by
      rw [← add_assoc, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union,
        ← Multiset.toFinset_sum_count_eq, ← Finset.sum_subset Finset.subset_union_right]
      intro x _ hx₂
      simpa only [Multiset.mem_toFinset, Multiset.count_eq_zero] using hx₂

/-- Rolle's theorem for `t ↦ exp (β t) p(t)`: strictly between two roots of `p` there is a
root of `β p + p'`. -/
theorem card_roots_toFinset_le_shift (β : ℝ) (p : ℝ[X]) (hg : C β * p + derivative p ≠ 0) :
    p.roots.toFinset.card ≤
      ((C β * p + derivative p).roots.toFinset \ p.roots.toFinset).card + 1 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy _ => ?_
  rw [Multiset.mem_toFinset, mem_roots hp] at hx hy
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (β * s) * p.eval s)
      (Real.exp (β * t) * β * p.eval t + Real.exp (β * t) * (derivative p).eval t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => β * s) β t := by
      simpa using (hasDerivAt_id t).const_mul β
    exact h1.exp.mul (p.hasDerivAt t)
  obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero (f := fun s => Real.exp (β * s) * p.eval s) hxy
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (by simp only [hx.eq_zero, hy.eq_zero, mul_zero])
  rw [(hderiv z).deriv] at hz0
  have hgz : (C β * p + derivative p).eval z = 0 := by
    have hz1 : Real.exp (β * z) * (β * p.eval z + (derivative p).eval z) = 0 := by
      linear_combination hz0
    rw [eval_add, eval_C_mul]
    rcases mul_eq_zero.1 hz1 with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact h
  refine ⟨z, ?_, hz.1, hz.2⟩
  rw [Multiset.mem_toFinset, mem_roots hg]
  exact hgz

theorem rootMultiplicity_sub_one_le_shift (β : ℝ) (p : ℝ[X]) (hg : C β * p + derivative p ≠ 0)
    (t : ℝ) : p.rootMultiplicity t - 1 ≤ (C β * p + derivative p).rootMultiplicity t := by
  rw [le_rootMultiplicity_iff hg]
  refine dvd_add (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd p t)) _) ?_
  exact (pow_dvd_pow _ (rootMultiplicity_sub_one_le_derivative_rootMultiplicity p t)).trans
    (pow_rootMultiplicity_dvd _ t)

/-- A nonzero real polynomial with at least `natDegree - 1` real roots splits: the cofactor of
the product of its real linear factors has degree at most one. -/
theorem splits_of_natDegree_le_card_roots_add_one {g : ℝ[X]}
    (hg : g.natDegree ≤ Multiset.card g.roots + 1) : g.Splits := by
  rcases eq_or_ne g 0 with rfl | hg0
  · exact Splits.zero
  obtain ⟨k, hk⟩ := prod_multiset_X_sub_C_dvd g
  have hprod0 : (g.roots.map fun a => X - C a).prod ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact hg0 hk
  have hdeg : g.natDegree = Multiset.card g.roots + k.natDegree := by
    conv_lhs => rw [hk]
    rw [natDegree_mul hprod0 hk0, natDegree_multiset_prod_X_sub_C_eq_card]
  rw [hk]
  refine Splits.mul (Splits.multisetProd fun f hf => ?_) (Splits.of_natDegree_le_one (by omega))
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hf
  exact Splits.X_sub_C a

/-- **Step 3 (core lemma).** For every real `β`, `p ↦ β p + p'` preserves real-rootedness. -/
theorem splits_shift (β : ℝ) {p : ℝ[X]} (hp : p.Splits) : (C β * p + derivative p).Splits := by
  rcases eq_or_ne (C β * p + derivative p) 0 with hg | hg
  · rw [hg]; exact Splits.zero
  apply splits_of_natDegree_le_card_roots_add_one
  have h1 := card_roots_le_of_interleave (rootMultiplicity_sub_one_le_shift β p hg)
    (card_roots_toFinset_le_shift β p hg)
  rw [splits_iff_card_roots.1 hp] at h1
  have h2 : (C β * p + derivative p).natDegree ≤ p.natDegree :=
    natDegree_add_le_of_degree_le (natDegree_C_mul_le _ _)
      ((natDegree_derivative_le p).trans (Nat.sub_le _ _))
  omega

theorem splits_derivative {p : ℝ[X]} (hp : p.Splits) : (derivative p).Splits := by
  simpa using splits_shift 0 hp

theorem splits_one_add_D {p : ℝ[X]} (hp : p.Splits) : (p + derivative p).Splits := by
  simpa using splits_shift 1 hp

theorem splits_theta {p : ℝ[X]} (hp : p.Splits) : (theta p).Splits :=
  Splits.X.mul (splits_derivative hp)

theorem splits_theta_iterate (j : ℕ) {p : ℝ[X]} (hp : p.Splits) : (theta^[j] p).Splits := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [Function.iterate_succ_apply']; exact splits_theta ih

theorem splits_conjStep (l : ℕ) {h : ℝ[X]} (hh : h.Splits) : (conjStep l h).Splits :=
  splits_theta_iterate _ (Splits.X.mul (splits_theta_iterate _ (Splits.X.mul (splits_one_add_D hh))))

theorem hSeq_splits (l r j : ℕ) : (hSeq l r j).Splits := by
  induction j with
  | zero => exact Splits.C_mul_X_pow _ _
  | succ j ih => exact splits_conjStep l ih

/-- A polynomial `s` evaluated at `D = d/dX`, as a linear endomorphism of `ℝ[X]`. -/
noncomputable def opD (s : ℝ[X]) : Module.End ℝ ℝ[X] :=
  aeval (derivative : Module.End ℝ ℝ[X]) s

theorem opD_add (s t : ℝ[X]) : opD (s + t) = opD s + opD t := by
  simp only [opD, map_add]

theorem opD_zero : opD 0 = 0 := by
  simp only [opD, map_zero]

theorem opD_X_sub_C_apply (a : ℝ) (q : ℝ[X]) :
    opD (X - C a) q = C (-a) * q + derivative q := by
  simp only [opD, map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
    smul_eq_C_mul, C_neg]
  ring

theorem opD_prod_splits (m : Multiset ℝ) {q : ℝ[X]} (hq : q.Splits) :
    (opD (m.map fun a => X - C a).prod q).Splits := by
  induction m using Multiset.induction_on with
  | empty => simpa [opD] using hq
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, opD, map_mul, Module.End.mul_apply, ← opD, ← opD,
      opD_X_sub_C_apply]
    exact splits_shift (-a) ih

/-- If `s` is real-rooted then so is `s(D) q` for every real-rooted `q`. -/
theorem opD_splits {s : ℝ[X]} (hs : s.Splits) {q : ℝ[X]} (hq : q.Splits) : (opD s q).Splits := by
  rw [hs.eq_prod_roots, opD, map_mul, Module.End.mul_apply, aeval_C, Module.algebraMap_end_apply,
    smul_eq_C_mul, ← opD]
  exact (opD_prod_splits _ hq).C_mul _

theorem splits_reverse {p : ℝ[X]} (hp : p.Splits) : p.reverse.Splits := by
  rw [hp.eq_prod_roots, reverse_mul_of_domain, reverse_C]
  refine Splits.C_mul ?_ _
  generalize p.roots = m
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]
    exact Splits.C 1
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain]
    exact Splits.mul (Splits.of_natDegree_le_one
      ((reverse_natDegree_le _).trans (natDegree_X_sub_C a).le)) ih

theorem opD_C_mul_X_pow_apply (a : ℝ) (k N : ℕ) :
    opD (C a * X ^ k) (X ^ N) = C (a * (N.descFactorial k : ℝ)) * X ^ (N - k) := by
  rw [opD, C_mul_X_pow_eq_monomial, aeval_monomial, Module.End.mul_apply,
    Module.algebraMap_end_apply, Module.End.pow_apply, iterate_derivative_X_pow_eq_C_mul,
    smul_eq_C_mul, ← mul_assoc, ← C_mul]

theorem opD_reflect_X_pow (N : ℕ) (c : ℕ → ℝ) : ∀ j ≤ N + 1,
    opD (reflect N (∑ i ∈ Finset.range j, C (c i) * X ^ i)) (X ^ N) =
      C (N.factorial : ℝ) * E1 (∑ i ∈ Finset.range j, C (c i) * X ^ i) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Finset.range_zero, Finset.sum_empty, reflect_zero, opD_zero, LinearMap.zero_apply]
    have : E1 0 = 0 := by ext m; simp [E1, coeff_scale]
    rw [this, mul_zero]
  | succ j ih =>
    intro hj
    rw [Finset.sum_range_succ, reflect_add, opD_add, LinearMap.add_apply, ih (by omega), E1,
      scale_add, mul_add, ← E1]
    congr 1
    rw [reflect_C_mul_X_pow, revAt_le (by omega), opD_C_mul_X_pow_apply, E1, scale_C_mul_X_pow,
      Nat.sub_sub_self (by omega), ← mul_assoc, ← C_mul]
    congr 2
    have hf := Nat.factorial_mul_descFactorial (show N - j ≤ N by omega)
    rw [Nat.sub_sub_self (by omega)] at hf
    have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
    have hfR : (j.factorial : ℝ) * (N.descFactorial (N - j) : ℝ) = (N.factorial : ℝ) := by
      exact_mod_cast hf
    have hinv : (j.factorial : ℝ) * (j.factorial : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hj0
    rw [← hfR]
    linear_combination (-(c j * (N.descFactorial (N - j) : ℝ))) * hinv

/-- `N! · E₁ p = (reverse p)(D) X^N` with `N = deg p`. -/
theorem opD_reverse_X_pow (p : ℝ[X]) :
    opD p.reverse (X ^ p.natDegree) = C (p.natDegree.factorial : ℝ) * E1 p := by
  have h := opD_reflect_X_pow p.natDegree p.coeff (p.natDegree + 1) le_rfl
  rw [← as_sum_range_C_mul_X_pow p] at h
  exact h

/-- `X^m ↦ X^m / m!` preserves real-rootedness. -/
theorem E1_splits {p : ℝ[X]} (hp : p.Splits) : (E1 p).Splits := by
  have hs : (opD p.reverse (X ^ p.natDegree)).Splits :=
    opD_splits (splits_reverse hp) (Splits.X_pow _)
  rw [opD_reverse_X_pow] at hs
  have hN : (p.natDegree.factorial : ℝ) ≠ 0 := by positivity
  have := hs.C_mul (p.natDegree.factorial : ℝ)⁻¹
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hN, C_1, one_mul] at this

theorem Eop_splits (e : ℕ) {p : ℝ[X]} (hp : p.Splits) : (Eop e p).Splits := by
  induction e with
  | zero => rwa [Eop_zero]
  | succ e ih => rw [Eop_succ]; exact E1_splits ih

/-! ## Step 4: nonnegative coefficients force non-positive roots -/

theorem eval_pos_of_coeff_nonneg {p : ℝ[X]} (hp : p ≠ 0) (hc : ∀ k, 0 ≤ p.coeff k) {x : ℝ}
    (hx : 0 < x) : 0 < p.eval x := by
  rw [eval_eq_sum_range]
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (hc i) (pow_nonneg hx.le i)
  · refine ⟨p.natDegree, Finset.self_mem_range_succ _, mul_pos ?_ (pow_pos hx _)⟩
    exact lt_of_le_of_ne (hc _) (Ne.symm (leadingCoeff_ne_zero.2 hp))

/-- **Step 4.** -/
theorem roots_nonpos_of_coeff_nonneg {p : ℝ[X]} (hp : p ≠ 0) (hc : ∀ k, 0 ≤ p.coeff k) :
    ∀ a ∈ p.roots, a ≤ 0 := by
  intro a ha
  by_contra h
  have := eval_pos_of_coeff_nonneg hp hc (not_le.1 h)
  rw [(mem_roots hp).1 ha] at this
  exact lt_irrefl _ this

/-- A real-rooted nonzero polynomial whose real roots are `≤ 0` has every complex root real
and `≤ 0`. -/
theorem complex_roots_of_splits {p : ℝ[X]} (hs : p.Splits) (hp : p ≠ 0)
    (hneg : ∀ a ∈ p.roots, a ≤ 0) (z : ℂ) (hz : aeval z p = 0) : z.im = 0 ∧ z.re ≤ 0 := by
  rw [hs.eq_prod_roots, map_mul, aeval_C, map_multiset_prod, Multiset.map_map] at hz
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd h (by simpa using leadingCoeff_ne_zero.2 hp)
  · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    obtain ⟨a, ha, hza⟩ := h
    have hza' : z = (a : ℂ) := by
      have : z - (a : ℂ) = 0 := by simpa using hza
      exact sub_eq_zero.1 this
    subst hza'
    exact ⟨Complex.ofReal_im a, by rw [Complex.ofReal_re]; exact hneg a ha⟩

/-! ## Step 5: Conjecture 10 -/

theorem lahPoly_splits {l : ℕ} (hl : 1 ≤ l) (r : ℕ) {n : ℕ} (hn : r ≤ n) :
    (lahPoly l r n).Splits := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨e, rfl⟩ : ∃ e, l = e + 1 := ⟨l - 1, by omega⟩
  have hR : (X ^ (r + j) * lahPoly (e + 1) r (r + j)).Splits := by
    rw [← Eop_hSeq]
    exact Eop_splits _ (hSeq_splits _ _ _)
  exact (splits_mul_iff_right (pow_ne_zero _ X_ne_zero) (Splits.X_pow _)).1 hR

/-- **Tankosič, Conjecture 10.** For `ℓ ≥ 1` and `n ≥ r ≥ 0`, the `(ℓ, r)`-Lah polynomial
`P_n^{ℓ, r}` is nonzero, splits over `ℝ` (it has `deg P` real roots counted with multiplicity),
all its real roots are `≤ 0`, and every complex root `z` satisfies `z.im = 0` and `z.re ≤ 0`. -/
theorem tankosic_conjecture_10 (l r n : ℕ) (hl : 1 ≤ l) (hn : r ≤ n) :
    lahPoly l r n ≠ 0 ∧ (lahPoly l r n).Splits ∧
      Multiset.card (lahPoly l r n).roots = (lahPoly l r n).natDegree ∧
      (∀ a ∈ (lahPoly l r n).roots, a ≤ 0) ∧
      ∀ z : ℂ, aeval z (lahPoly l r n) = 0 → z.im = 0 ∧ z.re ≤ 0 := by
  have h0 := lahPoly_ne_zero l hn
  have hs := lahPoly_splits hl r hn
  have hneg : ∀ a ∈ (lahPoly l r n).roots, a ≤ 0 :=
    roots_nonpos_of_coeff_nonneg h0 fun k => by rw [coeff_lahPoly]; positivity
  exact ⟨h0, hs, splits_iff_card_roots.1 hs, hneg, complex_roots_of_splits hs h0 hneg⟩

end TankosicLrLahRealRoots
