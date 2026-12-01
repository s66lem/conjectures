import Mathlib

/-!
# Hausdorff dimensions of computable subgroups of finitely generated profinite groups

Nies (Problem 16 in *Open problems in computability theory and descriptive set theory*,
arXiv:2507.03972) asks which reals occur as the Hausdorff dimension of a computable closed
subgroup `U` of a topologically finitely generated computable profinite group `G`. The answer
proved in the accompanying paper is: exactly the left-`Σ₂⁰` reals in `[0, 1]`.

This file formalizes the combinatorial and algebraic core of that proof.

* Lemma 3 (true-stage construction): from a `Σ₂` description of the lower cut of `r`, an explicit
  stagewise sequence `qStage` has `liminf = r`, stated as its two defining properties
  (`trueStage_liminf`, `leftSigma2_trueStage`).
* Lemma 2 (upper bound): the comparison `a / b ≤ log u / log L ↔ L ^ a ≤ u ^ b` and the resulting
  arithmetic form of `q < liminf` (`div_le_log_ratio_iff`, `exists_lt_eventually_iff`).
* Lemma 4 (density tracking): the exact one-step identities and the hold invariant.
* Lemma 5 (the group `𝔽_p[[T]] ⋊ ℤ_p`): for a commutative ring `A` and an additive group `Γ`
  acting on `A` through a multiplicative character `act`, the group laws on `A × Γ`, the exact
  commutator and power formulas, the characteristic-`p` identity
  `1 + X + ⋯ + X ^ (p - 1) = (X - 1) ^ (p - 1)`, the `T`-adic divisibility estimates behind
  `D_m = T ^ (m - 1) 𝔽_p[[T]] ⋊ p ^ ⌈log_p m⌉ ℤ_p`, and the identity `⌈log_p ⌈m/p⌉⌉ + 1 = ⌈log_p m⌉`.
* Lemma 6(4) and Theorem A: exact integer forms of the weight and order ratios.

The Barnea–Shalev formula (Lemma 1), the computability of the constructed objects, the
steer-and-hold recursion as a whole, and the alternating-group statements of Lemma 6(1)–(3) are
proved in the paper only.
-/

open Finset Filter

namespace NiesProfiniteHausdorffDimension

/-! ## Lemma 3: the true-stage construction -/

/-- Indices `e < n` that have failed some test `t < n`. -/
def deadSet (kill : ℕ → ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (range n).filter fun e => ∃ t ∈ range n, kill e t = true

/-- Indices that fail for the first time at stage `n`. -/
def newSet (kill : ℕ → ℕ → Bool) (n : ℕ) : Finset ℕ :=
  deadSet kill (n + 1) \ deadSet kill n

/-- `m(n) = min ({n} ∪ newSet n)`. -/
def mStage (kill : ℕ → ℕ → Bool) (n : ℕ) : ℕ :=
  (newSet kill n).fold min n id

/-- `q(n) = max ({0} ∪ {v e : e < m(n), e not yet failed})`. -/
noncomputable def qStage (kill : ℕ → ℕ → Bool) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((range (mStage kill n)).filter fun e => e ∉ deadSet kill (n + 1)).fold max 0 v

theorem mem_deadSet {kill : ℕ → ℕ → Bool} {n e : ℕ} :
    e ∈ deadSet kill n ↔ e < n ∧ ∃ t < n, kill e t = true := by
  simp [deadSet]

theorem deadSet_mono {kill : ℕ → ℕ → Bool} {n n' : ℕ} (h : n ≤ n') :
    deadSet kill n ⊆ deadSet kill n' := by
  intro e he
  obtain ⟨he, t, ht, hk⟩ := mem_deadSet.1 he
  exact mem_deadSet.2 ⟨lt_of_lt_of_le he h, t, lt_of_lt_of_le ht h, hk⟩

theorem mem_deadSet_of_kill {kill : ℕ → ℕ → Bool} {e t : ℕ} (h : kill e t = true) :
    e ∈ deadSet kill (e + t + 1) :=
  mem_deadSet.2 ⟨by omega, t, by omega, h⟩

/-- All failing indices below `E` have failed by some stage `N ≥ E`. -/
theorem exists_stage_all (kill : ℕ → ℕ → Bool) (E : ℕ) :
    ∃ N, E ≤ N ∧ ∀ e < E, (∃ t, kill e t = true) → e ∈ deadSet kill N := by
  induction E with
  | zero => exact ⟨0, le_refl _, fun e he => absurd he (Nat.not_lt_zero e)⟩
  | succ E ih =>
    obtain ⟨N, hN, hall⟩ := ih
    by_cases hd : ∃ t, kill E t = true
    · obtain ⟨t, ht⟩ := hd
      refine ⟨N + E + t + 1, by omega, fun e he hde => ?_⟩
      by_cases heE : e < E
      · exact deadSet_mono (by omega) (hall e heE hde)
      · obtain rfl : e = E := by omega
        exact deadSet_mono (by omega) (mem_deadSet_of_kill ht)
    · refine ⟨N + 1, by omega, fun e he hde => ?_⟩
      by_cases heE : e < E
      · exact deadSet_mono (by omega) (hall e heE hde)
      · obtain rfl : e = E := by omega
        exact absurd hde hd

/-- An index that never fails eventually contributes to every `q(n)`. -/
theorem qStage_eventually_ge (kill : ℕ → ℕ → Bool) (v : ℕ → ℝ) {e : ℕ}
    (halive : ∀ t, kill e t = false) : ∀ᶠ n in atTop, v e ≤ qStage kill v n := by
  obtain ⟨N, hN, hall⟩ := exists_stage_all kill (e + 1)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hm : e < mStage kill n := by
    unfold mStage
    rw [Finset.lt_fold_min]
    refine ⟨by omega, fun x hx => ?_⟩
    show e < x
    rw [newSet, Finset.mem_sdiff] at hx
    by_contra hxe
    obtain ⟨_, t, _, ht⟩ := mem_deadSet.1 hx.1
    exact hx.2 (deadSet_mono hn (hall x (by omega) ⟨t, ht⟩))
  unfold qStage
  rw [Finset.le_fold_max]
  refine Or.inr ⟨e, ?_, le_refl _⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨hm, fun he => ?_⟩
  obtain ⟨_, t, _, ht⟩ := mem_deadSet.1 he
  simp [halive t] at ht

/-- At the stage where the least index outside `deadSet N` fails, `q(n) ≤ r`. -/
theorem qStage_frequently_le (kill : ℕ → ℕ → Bool) (v : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hup : ∀ e, (∀ t, kill e t = false) → v e ≤ r)
    (hinf : ∀ N, ∃ e, N ≤ e ∧ ∃ t, kill e t = true) (N : ℕ) :
    ∃ n, N ≤ n ∧ qStage kill v n ≤ r := by
  classical
  have hex : ∃ e, (∃ t, kill e t = true) ∧ e ∉ deadSet kill N := by
    obtain ⟨e, he, hd⟩ := hinf N
    exact ⟨e, hd, fun hm => by have := (mem_deadSet.1 hm).1; omega⟩
  obtain ⟨e0, he0, hmin⟩ : ∃ e0, ((∃ t, kill e0 t = true) ∧ e0 ∉ deadSet kill N) ∧
      ∀ e < e0, ¬((∃ t, kill e t = true) ∧ e ∉ deadSet kill N) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun e he => Nat.find_min hex he⟩
  have hent : ∃ n, e0 ∈ deadSet kill (n + 1) := by
    obtain ⟨t, ht⟩ := he0.1
    exact ⟨e0 + t, mem_deadSet_of_kill ht⟩
  obtain ⟨n0, hn0, hmin'⟩ : ∃ n0, e0 ∈ deadSet kill (n0 + 1) ∧
      ∀ n < n0, e0 ∉ deadSet kill (n + 1) :=
    ⟨Nat.find hent, Nat.find_spec hent, fun n hn => Nat.find_min hent hn⟩
  have hn0' : e0 ∉ deadSet kill n0 := by
    rcases Nat.eq_zero_or_pos n0 with h0 | h0
    · subst h0
      simp [deadSet]
    · have := hmin' (n0 - 1) (by omega)
      rwa [Nat.sub_add_cancel (show 1 ≤ n0 by omega)] at this
  have hNn : N ≤ n0 := by
    by_contra hlt
    exact he0.2 (deadSet_mono (by omega) hn0)
  refine ⟨n0, hNn, ?_⟩
  have hm : mStage kill n0 ≤ e0 := by
    unfold mStage
    rw [Finset.fold_min_le]
    exact Or.inr ⟨e0, Finset.mem_sdiff.2 ⟨hn0, hn0'⟩, le_refl _⟩
  unfold qStage
  rw [Finset.fold_max_le]
  refine ⟨hr, fun e he => hup e fun t => ?_⟩
  rw [Finset.mem_filter, Finset.mem_range] at he
  by_contra hk
  have hk' : kill e t = true := by simpa using hk
  have hlt : e < e0 := lt_of_lt_of_le he.1 hm
  have hD : e ∈ deadSet kill N := by
    by_contra hnot
    exact hmin e hlt ⟨⟨t, hk'⟩, hnot⟩
  exact he.2 (deadSet_mono (by omega) hD)

/-- **Lemma 3, abstract form.** If the never-failing indices have values `≤ r` that approach `r`
from below, and infinitely many indices fail, then `qStage` is eventually `≥ x` for every
`x < r` and is `≤ r` infinitely often; that is, `liminf qStage = r`. -/
theorem trueStage_liminf (kill : ℕ → ℕ → Bool) (v : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hup : ∀ e, (∀ t, kill e t = false) → v e ≤ r)
    (hlow : ∀ x < r, ∃ e, (∀ t, kill e t = false) ∧ x ≤ v e)
    (hinf : ∀ N, ∃ e, N ≤ e ∧ ∃ t, kill e t = true) :
    (∀ x < r, ∀ᶠ n in atTop, x ≤ qStage kill v n) ∧
      (∀ N, ∃ n, N ≤ n ∧ qStage kill v n ≤ r) := by
  refine ⟨fun x hx => ?_, qStage_frequently_le kill v hr hup hinf⟩
  obtain ⟨e, he, hxe⟩ := hlow x hx
  exact (qStage_eventually_ge kill v he).mono fun n hn => hxe.trans hn

/-- Failure tests from a `Σ₂` description `w i < r ↔ ∃ s, ∀ t, R i s t`: index `e = ⟨i, s⟩` fails
at `t` when `R i s t` is false, and indices `⟨0, s⟩` (where `r ≤ w 0`) fail at stage `s`. -/
def sigma2Kill (R : ℕ → ℕ → ℕ → Bool) (e t : ℕ) : Bool :=
  if (Nat.unpair e).1 = 0 then decide ((Nat.unpair e).2 ≤ t)
  else !R (Nat.unpair e).1 (Nat.unpair e).2 t

/-- **Lemma 3.** If `w` enumerates reals with `r ≤ w 0`, values below `r` approach `r`, and the
lower cut `{i : w i < r}` is `Σ₂` via `R`, then `q(n) = qStage (sigma2Kill R) (w ∘ unpair₁) n`
satisfies `liminf q = r`. -/
theorem leftSigma2_trueStage (w : ℕ → ℝ) (R : ℕ → ℕ → ℕ → Bool) (r : ℝ) (hr : 0 ≤ r)
    (hw0 : r ≤ w 0) (hR : ∀ i, w i < r ↔ ∃ s, ∀ t, R i s t = true)
    (hdense : ∀ x < r, ∃ i, x ≤ w i ∧ w i < r) :
    (∀ x < r, ∀ᶠ n in atTop, x ≤ qStage (sigma2Kill R) (fun e => w (Nat.unpair e).1) n) ∧
      (∀ N, ∃ n, N ≤ n ∧ qStage (sigma2Kill R) (fun e => w (Nat.unpair e).1) n ≤ r) := by
  refine trueStage_liminf _ _ r hr ?_ ?_ ?_
  · intro e he
    by_cases h0 : (Nat.unpair e).1 = 0
    · have := he (Nat.unpair e).2
      simp [sigma2Kill, h0] at this
    · refine ((hR (Nat.unpair e).1).2 ⟨(Nat.unpair e).2, fun t => ?_⟩).le
      have := he t
      simpa [sigma2Kill, h0] using this
  · intro x hx
    obtain ⟨i, hxi, hir⟩ := hdense x hx
    obtain ⟨s, hs⟩ := (hR i).1 hir
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact absurd hir (not_lt.2 hw0)
    refine ⟨Nat.pair i s, fun t => ?_, by simpa [Nat.unpair_pair] using hxi⟩
    simp [sigma2Kill, Nat.unpair_pair, hi0, hs t]
  · intro N
    refine ⟨Nat.pair 0 N, Nat.right_le_pair 0 N, N, ?_⟩
    simp [sigma2Kill, Nat.unpair_pair]

/-! ## Lemma 2: the left-`Σ₂` upper bound -/

theorem div_le_log_ratio_iff {u L a b : ℕ} (hb : 0 < b) (hu : 1 ≤ u) (hL : 1 < L) :
    (a : ℝ) / b ≤ Real.log u / Real.log L ↔ L ^ a ≤ u ^ b := by
  have hLpos : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [div_le_div_iff₀ (by exact_mod_cast hb) hLpos, mul_comm (Real.log _) (b : ℝ),
    ← Real.log_pow, ← Real.log_pow, Real.log_le_log_iff (pow_pos hL0 a) (pow_pos hu0 b)]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

theorem log_ratio_lt_div_iff {u L a b : ℕ} (hb : 0 < b) (hu : 1 ≤ u) (hL : 1 < L) :
    Real.log u / Real.log L < (a : ℝ) / b ↔ u ^ b < L ^ a := by
  rw [← not_le, div_le_log_ratio_iff hb hu hL, not_le]

/-- **Lemma 2, arithmetic core.** `q` lies strictly below `liminf log u_n / log L_n` iff some
`a / b > q` has `L_n ^ a ≤ u_n ^ b` for all large `n`. For computable `L_n` and right-c.e. `u_n`
the right side is `Σ₂`. -/
theorem exists_lt_eventually_iff (u L : ℕ → ℕ) (hu : ∀ n, 1 ≤ u n) (hL : ∀ n, 1 < L n) (q : ℝ) :
    (∃ y, q < y ∧ ∀ᶠ n in atTop, y ≤ Real.log (u n) / Real.log (L n)) ↔
      ∃ a b : ℕ, 0 < b ∧ q < (a : ℝ) / b ∧ ∀ᶠ n in atTop, L n ^ a ≤ u n ^ b := by
  constructor
  · rintro ⟨y, hqy, hev⟩
    by_cases hq : q < 0
    · exact ⟨0, 1, one_pos, by simpa using hq, Eventually.of_forall fun n => by simpa using hu n⟩
    · rw [not_lt] at hq
      obtain ⟨b, hb⟩ := exists_nat_one_div_lt (sub_pos.2 hqy)
      have hbpos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      have h1 : 1 < (y - q) * ((b : ℝ) + 1) := (div_lt_iff₀ hbpos).1 hb
      have h2 : (⌊q * ((b : ℝ) + 1)⌋₊ : ℝ) ≤ q * ((b : ℝ) + 1) :=
        Nat.floor_le (mul_nonneg hq hbpos.le)
      have key : (((⌊q * ((b : ℝ) + 1)⌋₊ + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) ≤ y := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        have e : y * ((b : ℝ) + 1) = q * ((b : ℝ) + 1) + (y - q) * ((b : ℝ) + 1) := by ring
        rw [e]
        linarith
      refine ⟨⌊q * ((b : ℝ) + 1)⌋₊ + 1, b + 1, by omega, ?_, hev.mono fun n hn => ?_⟩
      · rw [lt_div_iff₀ (by positivity)]
        push_cast
        exact Nat.lt_floor_add_one _
      · exact (div_le_log_ratio_iff (by omega) (hu n) (hL n)).1 (key.trans hn)
  · rintro ⟨a, b, hb, hq, hev⟩
    exact ⟨a / b, hq, hev.mono fun n hn => (div_le_log_ratio_iff hb (hu n) (hL n)).2 hn⟩

/-! ## Lemma 4: steer-and-hold density tracking -/

/-- Including an index of weight `w`, with `ρ W = S` and `ρ' (W + w) = S + w`:
`(ρ' - ρ) (W + w) = (1 - ρ) w` and `(1 - ρ') (W + w) = (1 - ρ) W`. -/
theorem rho_step_include {S W w ρ ρ' : ℝ} (hρ : ρ * W = S) (hρ' : ρ' * (W + w) = S + w) :
    (ρ' - ρ) * (W + w) = (1 - ρ) * w ∧ (1 - ρ') * (W + w) = (1 - ρ) * W :=
  ⟨by linear_combination hρ' - hρ, by linear_combination hρ - hρ'⟩

/-- Excluding an index of weight `w`, with `ρ W = S` and `ρ' (W + w) = S`:
`(ρ - ρ') (W + w) = ρ w` and `ρ' (W + w) = ρ W`. -/
theorem rho_step_exclude {S W w ρ ρ' : ℝ} (hρ : ρ * W = S) (hρ' : ρ' * (W + w) = S) :
    (ρ - ρ') * (W + w) = ρ * w ∧ ρ' * (W + w) = ρ * W :=
  ⟨by linear_combination hρ - hρ', by linear_combination hρ' - hρ⟩

/-- The hold invariant: a step of size `≤ ε ≤ δ` towards `q` keeps `|ρ - q| ≤ δ`. -/
theorem hold_step {ρ ρ' q δ ε : ℝ} (hρ : |ρ - q| ≤ δ) (hε : ε ≤ δ)
    (hstep : (ρ < q → ρ ≤ ρ' ∧ ρ' ≤ ρ + ε) ∧ (q ≤ ρ → ρ - ε ≤ ρ' ∧ ρ' ≤ ρ)) :
    |ρ' - q| ≤ δ := by
  rw [abs_le] at hρ ⊢
  by_cases h : ρ < q
  · obtain ⟨h1, h2⟩ := hstep.1 h
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hstep.2 (not_lt.1 h)
    constructor <;> linarith

/-! ## Lemma 5: the semidirect product `A ⋊ Γ` -/

section Wreath

variable {A Γ : Type*} [CommRing A] [AddCommGroup Γ]

/-- Multiplication `(f, α) (g, β) = (f + act α * g, α + β)` on `A × Γ`. -/
def wmul (act : Γ → A) (x y : A × Γ) : A × Γ := (x.1 + act x.2 * y.1, x.2 + y.2)

/-- Inverse `(f, α)⁻¹ = (-(act (-α) * f), -α)`. -/
def winv (act : Γ → A) (x : A × Γ) : A × Γ := (-(act (-x.2) * x.1), -x.2)

/-- Powers `x ^ r` for `wmul`. -/
def wpow (act : Γ → A) (x : A × Γ) : ℕ → A × Γ
  | 0 => (0, 0)
  | r + 1 => wmul act (wpow act x r) x

theorem wmul_assoc {act : Γ → A} (hadd : ∀ a b, act (a + b) = act a * act b)
    (x y z : A × Γ) : wmul act (wmul act x y) z = wmul act x (wmul act y z) := by
  refine Prod.ext ?_ (add_assoc _ _ _)
  show x.1 + act x.2 * y.1 + act (x.2 + y.2) * z.1 = x.1 + act x.2 * (y.1 + act y.2 * z.1)
  rw [hadd]
  ring

theorem one_wmul {act : Γ → A} (h0 : act 0 = 1) (x : A × Γ) : wmul act (0, 0) x = x := by
  refine Prod.ext ?_ (zero_add _)
  show 0 + act 0 * x.1 = x.1
  rw [h0, one_mul, zero_add]

theorem wmul_one (act : Γ → A) (x : A × Γ) : wmul act x (0, 0) = x :=
  Prod.ext (show x.1 + act x.2 * 0 = x.1 by rw [mul_zero, add_zero]) (add_zero _)

theorem winv_wmul (act : Γ → A) (x : A × Γ) : wmul act (winv act x) x = (0, 0) :=
  Prod.ext (neg_add_cancel _) (neg_add_cancel _)

theorem act_neg_mul {act : Γ → A} (h0 : act 0 = 1) (hadd : ∀ a b, act (a + b) = act a * act b)
    (α : Γ) : act (-α) * act α = 1 := by
  rw [← hadd, neg_add_cancel, h0]

theorem wmul_winv {act : Γ → A} (h0 : act 0 = 1) (hadd : ∀ a b, act (a + b) = act a * act b)
    (x : A × Γ) : wmul act x (winv act x) = (0, 0) := by
  refine Prod.ext ?_ (add_neg_cancel _)
  show x.1 + act x.2 * -(act (-x.2) * x.1) = 0
  linear_combination (-x.1) * act_neg_mul h0 hadd x.2

/-- **Commutator formula.** `[x, y] = x⁻¹ y⁻¹ x y = (act(-α-β) ((act α - 1) g - (act β - 1) f), 0)`
for `x = (f, α)`, `y = (g, β)`. -/
theorem commutator_formula {act : Γ → A} (h0 : act 0 = 1)
    (hadd : ∀ a b, act (a + b) = act a * act b) (x y : A × Γ) :
    wmul act (wmul act (wmul act (winv act x) (winv act y)) x) y =
      (act (-x.2) * act (-y.2) * ((act x.2 - 1) * y.1 - (act y.2 - 1) * x.1), 0) := by
  have h1 := act_neg_mul h0 hadd x.2
  have h2 := act_neg_mul h0 hadd y.2
  have e1 : -x.2 + -y.2 + x.2 = -y.2 := by abel
  refine Prod.ext ?_ ?_
  · show -(act (-x.2) * x.1) + act (-x.2) * -(act (-y.2) * y.1) + act (-x.2 + -y.2) * x.1 +
        act (-x.2 + -y.2 + x.2) * y.1 = _
    rw [e1, hadd (-x.2) (-y.2)]
    linear_combination (-(act (-y.2) * y.1)) * h1 + (act (-x.2) * x.1) * h2
  · show -x.2 + -y.2 + x.2 + y.2 = 0
    abel

theorem act_nsmul {act : Γ → A} (h0 : act 0 = 1) (hadd : ∀ a b, act (a + b) = act a * act b)
    (α : Γ) (i : ℕ) : act (i • α) = act α ^ i := by
  induction i with
  | zero => simp [h0]
  | succ i ih => rw [succ_nsmul, hadd, ih, pow_succ]

/-- **Power formula.** `(f, α) ^ r = ((1 + X + ⋯ + X ^ (r - 1)) f, r α)` with `X = act α`. -/
theorem wpow_formula {act : Γ → A} (h0 : act 0 = 1) (hadd : ∀ a b, act (a + b) = act a * act b)
    (x : A × Γ) (r : ℕ) :
    wpow act x r = ((∑ i ∈ range r, act x.2 ^ i) * x.1, r • x.2) := by
  induction r with
  | zero => simp [wpow]
  | succ r ih =>
    show wmul act (wpow act x r) x = _
    rw [ih]
    refine Prod.ext ?_ ?_
    · show (∑ i ∈ range r, act x.2 ^ i) * x.1 + act (r • x.2) * x.1 =
        (∑ i ∈ range (r + 1), act x.2 ^ i) * x.1
      rw [act_nsmul h0 hadd, Finset.sum_range_succ]
      ring
    · show r • x.2 + x.2 = (r + 1) • x.2
      rw [succ_nsmul]

/-- In characteristic `p`, `1 + X + ⋯ + X ^ (p - 1) = (X - 1) ^ (p - 1)`. -/
theorem geom_sum_charP (p : ℕ) [hp : Fact p.Prime] [CharP A p] (X : A) :
    ∑ i ∈ range p, X ^ i = (X - 1) ^ (p - 1) := by
  have hpoly : ∑ i ∈ range p, (Polynomial.X : Polynomial (ZMod p)) ^ i =
      (Polynomial.X - 1) ^ (p - 1) := by
    have hne : (Polynomial.X - 1 : Polynomial (ZMod p)) ≠ 0 := by
      simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p)
    apply mul_left_cancel₀ hne
    rw [mul_geom_sum, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le, sub_pow_char, one_pow]
  have := congrArg (Polynomial.eval₂ (ZMod.castHom (dvd_refl p) A) X) hpoly
  simpa only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_sub, Polynomial.eval₂_one] using this

/-- **`p`-th power formula.** In characteristic `p`, `(f, α) ^ p = ((act α - 1) ^ (p - 1) f, p α)`. -/
theorem wpow_char {act : Γ → A} (h0 : act 0 = 1) (hadd : ∀ a b, act (a + b) = act a * act b)
    (p : ℕ) [Fact p.Prime] [CharP A p] (x : A × Γ) :
    wpow act x p = ((act x.2 - 1) ^ (p - 1) * x.1, p • x.2) := by
  rw [wpow_formula h0 hadd, geom_sum_charP]

/-- In characteristic `p`, `X ^ (p ^ e) - 1 = (X - 1) ^ (p ^ e)`. -/
theorem frobenius_sub_one (p : ℕ) [Fact p.Prime] [CharP A p] (X : A) (e : ℕ) :
    X ^ p ^ e - 1 = (X - 1) ^ p ^ e := by
  rw [sub_pow_char_pow, one_pow]

/-- Conjugation by `t ^ j = (0, j)` sends `(f, 0)` to `(act j * f, 0)`. -/
theorem conj_formula (act : Γ → A) (f : A) (j : Γ) : wmul act (wmul act (0, j) (f, 0)) (winv act (0, j)) = (act j * f, 0) := by
  refine Prod.ext ?_ ?_
  · show 0 + act j * f + act (j + 0) * -(act (-j) * 0) = act j * f
    ring
  · show j + 0 + -j = 0
    abel

/-- `T ^ r = ∑ (1 + T) ^ j (-1) ^ (r - j) (r choose j)`: the conjugates `act j = (1 + T) ^ j`
span all monomials `T ^ r`. -/
theorem pow_eq_binomial_sum (T : A) (r : ℕ) :
    T ^ r = ∑ j ∈ range (r + 1), (1 + T) ^ j * (-1) ^ (r - j) * (r.choose j : A) := by
  have h := add_pow (1 + T) (-1 : A) r
  rwa [show 1 + T + -1 = T by ring] at h

/-- **Commutator estimate.** If `T ^ (i-1) ∣ f`, `T ^ (j-1) ∣ g`, `T ^ c ∣ act α - 1`,
`T ^ d ∣ act β - 1`, with `m - 1 ≤ c + (j - 1)` and `m - 1 ≤ d + (i - 1)`, then `T ^ (m - 1)`
divides the first coordinate of `[(f, α), (g, β)]`. -/
theorem commutator_dvd (T u f g X Y : A) {i j c d m : ℕ} (hf : T ^ (i - 1) ∣ f)
    (hg : T ^ (j - 1) ∣ g) (hX : T ^ c ∣ X - 1) (hY : T ^ d ∣ Y - 1)
    (h1 : m - 1 ≤ c + (j - 1)) (h2 : m - 1 ≤ d + (i - 1)) :
    T ^ (m - 1) ∣ u * ((X - 1) * g - (Y - 1) * f) := by
  refine Dvd.dvd.mul_left (dvd_sub ?_ ?_) u
  · exact (pow_dvd_pow T h1).trans (by rw [pow_add]; exact mul_dvd_mul hX hg)
  · exact (pow_dvd_pow T h2).trans (by rw [pow_add]; exact mul_dvd_mul hY hf)

/-- **`p`-th power estimate.** If `T ^ (k-1) ∣ f`, `T ^ (p ^ e) ∣ X - 1`, `k ≤ p ^ e` and
`m ≤ p k`, then `T ^ (m - 1) ∣ (X - 1) ^ (p - 1) f`. -/
theorem pth_power_dvd (T f X : A) {p e k m : ℕ} (hp : 1 ≤ p)
    (hf : T ^ (k - 1) ∣ f) (hX : T ^ p ^ e ∣ X - 1) (hke : k ≤ p ^ e) (hm : m ≤ p * k) :
    T ^ (m - 1) ∣ (X - 1) ^ (p - 1) * f := by
  have hpow : T ^ ((p - 1) * p ^ e) ∣ (X - 1) ^ (p - 1) := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hX _
  have hle : m - 1 ≤ (p - 1) * p ^ e + (k - 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hpow ⊢
    have h3 : q * k ≤ q * (q + 1) ^ e := Nat.mul_le_mul_left _ hke
    have h4 : (q + 1) * k = q * k + k := Nat.succ_mul q k
    omega
  exact (pow_dvd_pow T hle).trans (by rw [pow_add]; exact mul_dvd_mul hpow hf)

end Wreath

/-- **Ceiling-logarithm step.** For `m ≥ 2`, `⌈log_p ⌈m / p⌉⌉ + 1 = ⌈log_p m⌉`, so
`D_⌈m/p⌉ ^ p` has `ℤ_p`-part `p ^ ⌈log_p m⌉ ℤ_p`. -/
theorem clog_ceil_div {p m : ℕ} (hp : 1 < p) (hm : 2 ≤ m) :
    Nat.clog p ((m + p - 1) / p) + 1 = Nat.clog p m :=
  (Nat.clog_of_two_le hp hm).symm

/-- `m ≤ p ^ ⌈log_p m⌉`: the `𝔽_p[[T]]`-part `T ^ (m-1)` of `D_m` is normal. -/
theorem le_pow_clog_self {p : ℕ} (hp : 1 < p) (m : ℕ) : m ≤ p ^ Nat.clog p m :=
  Nat.le_pow_clog hp m

/-! ## Lemma 6(4) and Theorem A: exact ratios -/

/-- **Lemma 6(4), exact comparison.** For positive integers `c k`, the weight ratio
`∑_F log c_k / ∑_S log c_k < a / b` is the integer comparison `(∏_F c_k) ^ b < (∏_S c_k) ^ a`. -/
theorem weight_ratio_lt_iff (c : ℕ → ℕ) (hc : ∀ k, 1 ≤ c k) (F S : Finset ℕ)
    (hS : 1 < ∏ k ∈ S, c k) {a b : ℕ} (hb : 0 < b) :
    (∑ k ∈ F, Real.log (c k)) / (∑ k ∈ S, Real.log (c k)) < (a : ℝ) / b ↔
      (∏ k ∈ F, c k) ^ b < (∏ k ∈ S, c k) ^ a := by
  have hlog : ∀ s : Finset ℕ, Real.log ((∏ k ∈ s, c k : ℕ) : ℝ) = ∑ k ∈ s, Real.log (c k) := by
    intro s
    rw [Nat.cast_prod]
    exact Real.log_prod fun k _ => by exact_mod_cast (show c k ≠ 0 by have := hc k; omega)
  rw [← hlog F, ← hlog S]
  have hF : 1 ≤ ∏ k ∈ F, c k := by
    have h : 0 < ∏ k ∈ F, c k := Finset.prod_pos fun k _ => by have := hc k; omega
    omega
  exact log_ratio_lt_div_iff hb hF hS

/-- **Theorem A, order ratio.** `log (p ^ a) / log (p ^ b) = a / b`; with
`|(U_R)_n| = p ^ |R ∩ [0, n)|` and `|L_n| = p ^ (n + ⌈log_p (n+1)⌉)` this is the density ratio. -/
theorem log_ratio_prime_pow {p : ℕ} (hp : 1 < p) (a b : ℕ) :
    Real.log ((p : ℝ) ^ a) / Real.log ((p : ℝ) ^ b) = (a : ℝ) / b := by
  rw [Real.log_pow, Real.log_pow,
    mul_div_mul_right _ _ (Real.log_pos (by exact_mod_cast hp : (1 : ℝ) < p)).ne']

end NiesProfiniteHausdorffDimension
