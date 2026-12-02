import Mathlib

/-!
# The longest shortest string not in the language of a binary regular expression

Ellul, Krawetz, Shallit and Wang (J. Autom. Lang. Comb. 10, 2005, Open Problem 6) ask for the
growth of `h(n)`, the largest length of a shortest string outside `L(E)` over binary regular
expressions `E` of alphabetic width `n` (they show `2 ^ (n / 75) < h(n) ≤ 2 ^ n`). The
accompanying paper proves `log₂ h(n) / n → 1 / 2`, and the same for `h₁(n)`, the variant in which
the complement of `L(E)` is a single word.

This file formalizes the definitions and the exact finite statements behind that proof.

* Regular expressions are Mathlib's `RegularExpression Bool`; `alphaWidth`, `exprSize`, `lssns`,
  `h` and `h1` are defined here, with the exact languages and widths of the building blocks
  (`lit`, `anyC`, `rep`, `opt`, `allC`, `sumL`, `sumW`, `factorR`, `gapR`).
* `gapR_add`: the transition checker shares one copy of `Σ ^ g` among all its branches.
* The lower-bound expression `Elower b s ms` and the counter word `Wd b s` are defined exactly;
  `alphaWidth_Elower` bounds the width by `2 s b + Omega b ms` and `length_Wd` gives
  `|W| = M ^ s (s b + b + 3) + b + 1` with `M = choose b (b / 2)` (`Mb_eq_choose`).
* Lemma 5 (`eq_of_zeros_of_count`), the carry rule of the least-significant-first counter
  (`digit_succ`), one counter step at the block level (`block_step`), and the CRT length bound
  (`le_of_modEq_lcmList`).
* `lower_rate`: assuming the singleton-complement theorem for `Elower` (the predicate
  `SingletonComplementStatement`, Theorem 2 of the paper), for every `N ≥ 1` and all large `n`
  there is an expression of width exactly `n` whose complement is a single word of length at least
  `2 ^ e` with `(N - 2) n ≤ 2 N e`; `lower_rate_real` restates this with `Real.logb`.
* Upper bound, for an abstract NFA whose `a`-transitions land in a class `Q_a` (the Glushkov
  automaton has this form): shortest rejected words are shorter than any family containing all
  reachable subsets (`exists_short_reject`); the two reachable-subset counts
  (`exists_reach_family_trivial`, `exists_reach_family_unary`); the count of distinct sets along a
  unary trajectory that is eventually monotone with period `P` (`exists_traj_family`); and the
  balancing inequality (`balance_sq`, `short_reject_sq`).

The singleton-complement theorem for `Elower`, the Glushkov construction, the periodicity of
unary trajectories with period at most Landau's function, and Landau's asymptotics are proved in
the paper only (the first is checked exhaustively for small parameters in `verify.py`).
-/

open RegularExpression

namespace EllulShallitLssnsExponent

/-! ## Regular expressions, width and `lssns` -/

/-- Binary regular expressions; `false` is the letter `0` and `true` the letter `1`. -/
abbrev RE := RegularExpression Bool

/-- Alphabetic width: the number of occurrences of alphabet symbols. -/
def alphaWidth : RE → ℕ
  | .zero => 0
  | .epsilon => 0
  | .char _ => 1
  | .plus P Q => alphaWidth P + alphaWidth Q
  | .comp P Q => alphaWidth P + alphaWidth Q
  | .star P => alphaWidth P

/-- Total size: symbols, `ε`, `∅` and operators. -/
def exprSize : RE → ℕ
  | .zero => 1
  | .epsilon => 1
  | .char _ => 1
  | .plus P Q => exprSize P + exprSize Q + 1
  | .comp P Q => exprSize P + exprSize Q + 1
  | .star P => exprSize P + 1

theorem alphaWidth_le_exprSize (E : RE) : alphaWidth E ≤ exprSize E := by
  induction E with
  | zero => simp [alphaWidth, exprSize]
  | epsilon => simp [alphaWidth, exprSize]
  | char a => simp [alphaWidth, exprSize]
  | plus P Q hP hQ => simp only [alphaWidth, exprSize]; omega
  | comp P Q hP hQ => simp only [alphaWidth, exprSize]; omega
  | star P hP => simp only [alphaWidth, exprSize]; omega

@[simp]
theorem alphaWidth_zero : alphaWidth 0 = 0 := rfl
@[simp]
theorem alphaWidth_one : alphaWidth 1 = 0 := rfl
@[simp]
theorem alphaWidth_char (a : Bool) : alphaWidth (char a) = 1 := rfl
@[simp]
theorem alphaWidth_add (P Q : RE) : alphaWidth (P + Q) = alphaWidth P + alphaWidth Q :=
  rfl
@[simp]
theorem alphaWidth_mul (P Q : RE) : alphaWidth (P * Q) = alphaWidth P + alphaWidth Q :=
  rfl
@[simp]
theorem alphaWidth_star (P : RE) : alphaWidth P.star = alphaWidth P := rfl

theorem mem_char {a : Bool} {x : List Bool} : x ∈ (char a).matches' ↔ x = [a] := by
  rw [matches'_char]; rfl

theorem mem_add {P Q : RE} {x : List Bool} :
    x ∈ (P + Q).matches' ↔ x ∈ P.matches' ∨ x ∈ Q.matches' := by
  rw [matches'_add, Language.mem_add]

theorem mem_mul {P Q : RE} {x : List Bool} :
    x ∈ (P * Q).matches' ↔ ∃ u ∈ P.matches', ∃ v ∈ Q.matches', u ++ v = x := by
  rw [matches'_mul, Language.mem_mul]

theorem mem_one {x : List Bool} : x ∈ (1 : RE).matches' ↔ x = [] := by
  rw [matches'_epsilon, Language.mem_one]

theorem not_mem_zero (x : List Bool) : x ∉ (0 : RE).matches' := by
  rw [matches'_zero]; exact Language.notMem_zero x

theorem mem_star {P : RE} {x : List Bool} :
    x ∈ P.star.matches' ↔ ∃ L : List (List Bool), x = L.flatten ∧ ∀ y ∈ L, y ∈ P.matches' := by
  rw [matches'_star, Language.mem_kstar]

/-- The literal expression of a word. -/
def lit : List Bool → RE
  | [] => 1
  | a :: w => char a * lit w

theorem mem_lit {w x : List Bool} : x ∈ (lit w).matches' ↔ x = w := by
  induction w generalizing x with
  | nil => exact mem_one
  | cons a w ih =>
    simp only [lit, mem_mul, mem_char, ih]
    constructor
    · rintro ⟨u, rfl, v, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨[a], rfl, w, rfl, rfl⟩

@[simp]
theorem alphaWidth_lit (w : List Bool) : alphaWidth (lit w) = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [lit, alphaWidth_mul, alphaWidth_char, ih, List.length_cons]; omega

/-- `Σ = 0 + 1`. -/
def anyC : RE := char false + char true

theorem mem_anyC {x : List Bool} : x ∈ anyC.matches' ↔ x.length = 1 := by
  simp only [anyC, mem_add, mem_char]
  rcases x with _ | ⟨a, _ | ⟨c, x⟩⟩
  · simp
  · cases a <;> simp
  · simp

@[simp]
theorem alphaWidth_anyC : alphaWidth anyC = 2 := rfl

/-- `r ^ n` as an iterated concatenation. -/
def rep (r : RE) : ℕ → RE
  | 0 => 1
  | n + 1 => r * rep r n

@[simp]
theorem alphaWidth_rep (r : RE) (n : ℕ) : alphaWidth (rep r n) = n * alphaWidth r := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep, alphaWidth_mul, ih]; ring

theorem mem_rep_anyC {n : ℕ} {x : List Bool} : x ∈ (rep anyC n).matches' ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep, mem_mul, mem_anyC, ih]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [List.length_append]; omega
    · intro h
      rcases x with _ | ⟨a, x⟩
      · simp at h
      · exact ⟨[a], rfl, x, by simpa using h, rfl⟩

/-- `r? = r + ε`. -/
def opt (r : RE) : RE := r + 1

@[simp]
theorem alphaWidth_opt (r : RE) : alphaWidth (opt r) = alphaWidth r := by
  simp [opt]

theorem mem_opt {r : RE} {x : List Bool} : x ∈ (opt r).matches' ↔ x ∈ r.matches' ∨ x = [] := by
  rw [opt, mem_add, mem_one]

theorem mem_rep_opt_anyC {n : ℕ} {x : List Bool} :
    x ∈ (rep (opt anyC) n).matches' ↔ x.length ≤ n := by
  induction n generalizing x with
  | zero => simp [rep]
  | succ n ih =>
    simp only [rep, mem_mul, mem_opt, mem_anyC, ih]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [List.length_append]
      rcases hu with hu | rfl
      · omega
      · simp only [List.length_nil]; omega
    · intro h
      rcases x with _ | ⟨a, x⟩
      · exact ⟨[], Or.inr rfl, [], by simp, rfl⟩
      · exact ⟨[a], Or.inl rfl, x, by simp at h; omega, rfl⟩

/-- `Σ*`. -/
def allC : RE := anyC.star

@[simp]
theorem alphaWidth_allC : alphaWidth allC = 2 := rfl

theorem mem_allC (x : List Bool) : x ∈ allC.matches' := by
  rw [allC, mem_star]
  induction x with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons a x ih =>
    obtain ⟨L, hL, hy⟩ := ih
    refine ⟨[a] :: L, by simp [hL], ?_⟩
    intro y hy'
    rcases List.mem_cons.1 hy' with rfl | hy'
    · exact mem_anyC.2 rfl
    · exact hy y hy'

/-- Finite union of expressions. -/
def sumL : List RE → RE
  | [] => 0
  | r :: rs => r + sumL rs

theorem mem_sumL {rs : List RE} {x : List Bool} :
    x ∈ (sumL rs).matches' ↔ ∃ r ∈ rs, x ∈ r.matches' := by
  induction rs with
  | nil => simp [sumL]
  | cons r rs ih =>
    rw [show sumL (r :: rs) = r + sumL rs from rfl, mem_add, ih]
    simp

theorem alphaWidth_sumL (rs : List RE) : alphaWidth (sumL rs) = (rs.map alphaWidth).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [sumL, ih]

theorem alphaWidth_sumL_le (rs : List RE) (B : ℕ) (h : ∀ r ∈ rs, alphaWidth r ≤ B) :
    alphaWidth (sumL rs) ≤ rs.length * B := by
  induction rs with
  | nil => simp [sumL]
  | cons r rs ih =>
    simp only [sumL, alphaWidth_add, List.length_cons]
    have h1 := h r (by simp)
    have h2 := ih (fun r' hr' => h r' (by simp [hr']))
    nlinarith

/-- Finite union of literal words. -/
def sumW (ws : List (List Bool)) : RE := sumL (ws.map lit)

theorem mem_sumW {ws : List (List Bool)} {x : List Bool} : x ∈ (sumW ws).matches' ↔ x ∈ ws := by
  simp [sumW, mem_sumL, mem_lit]

theorem alphaWidth_sumW_le (ws : List (List Bool)) (B : ℕ) (h : ∀ w ∈ ws, w.length ≤ B) :
    alphaWidth (sumW ws) ≤ ws.length * B := by
  have := alphaWidth_sumL_le (ws.map lit) B (by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    simpa using h w hw)
  simpa [sumW] using this

/-- `Σ* X Σ*`. -/
def factorR (X : RE) : RE := allC * X * allC

theorem mem_factorR {X : RE} {x : List Bool} :
    x ∈ (factorR X).matches' ↔ ∃ u a v, a ∈ X.matches' ∧ x = u ++ a ++ v := by
  simp only [factorR, mem_mul]
  constructor
  · rintro ⟨_, ⟨u, -, a, ha, rfl⟩, v, -, rfl⟩
    exact ⟨u, a, v, ha, rfl⟩
  · rintro ⟨u, a, v, ha, rfl⟩
    exact ⟨u ++ a, ⟨u, mem_allC u, a, ha, rfl⟩, v, mem_allC v, rfl⟩

@[simp]
theorem alphaWidth_factorR (X : RE) : alphaWidth (factorR X) = alphaWidth X + 4 := by
  simp [factorR]; omega

/-- The long-distance checker `Σ* A Σ ^ g 1 Σ*`. -/
def gapR (A : RE) (g : ℕ) : RE := allC * A * rep anyC g * char true * allC

theorem mem_gapR {A : RE} {g : ℕ} {x : List Bool} :
    x ∈ (gapR A g).matches' ↔
      ∃ u a w v, a ∈ A.matches' ∧ w.length = g ∧ x = u ++ a ++ w ++ true :: v := by
  simp only [gapR, mem_mul, mem_char, mem_rep_anyC]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨u, -, a, ha, rfl⟩, w, hw, rfl⟩, c, rfl, rfl⟩, v, -, rfl⟩
    exact ⟨u, a, w, v, ha, hw, by simp⟩
  · rintro ⟨u, a, w, v, ha, hw, rfl⟩
    exact ⟨u ++ a ++ w ++ [true],
      ⟨u ++ a ++ w, ⟨u ++ a, ⟨u, mem_allC u, a, ha, rfl⟩, w, hw, rfl⟩, [true], rfl, rfl⟩,
      v, mem_allC v, by simp⟩

/-- All branches of the transition checker share one copy of `Σ ^ g`. -/
theorem gapR_add (A B : RE) (g : ℕ) :
    (gapR (A + B) g).matches' = (gapR A g).matches' + (gapR B g).matches' := by
  ext x
  rw [Language.mem_add, mem_gapR, mem_gapR, mem_gapR]
  constructor
  · rintro ⟨u, a, w, v, ha, hw, rfl⟩
    rcases mem_add.1 ha with ha | ha
    · exact Or.inl ⟨u, a, w, v, ha, hw, rfl⟩
    · exact Or.inr ⟨u, a, w, v, ha, hw, rfl⟩
  · rintro (⟨u, a, w, v, ha, hw, rfl⟩ | ⟨u, a, w, v, ha, hw, rfl⟩)
    · exact ⟨u, a, w, v, mem_add.2 (Or.inl ha), hw, rfl⟩
    · exact ⟨u, a, w, v, mem_add.2 (Or.inr ha), hw, rfl⟩

@[simp]
theorem alphaWidth_gapR (A : RE) (g : ℕ) :
    alphaWidth (gapR A g) = alphaWidth A + 2 * g + 5 := by
  simp [gapR]; omega

/-- Length of a shortest string outside `L(E)`, and `0` when `L(E)` is everything. -/
noncomputable def lssns (E : RE) : ℕ := by
  classical
  exact if h : ∃ x : List Bool, x ∉ E.matches' then
    Nat.find (p := fun ℓ => ∃ x : List Bool, x ∉ E.matches' ∧ x.length = ℓ)
      (by obtain ⟨x, hx⟩ := h; exact ⟨x.length, x, hx, rfl⟩)
  else 0

theorem lssns_eq_zero {E : RE} (h : ∀ x, x ∈ E.matches') : lssns E = 0 := by
  have : ¬ ∃ x : List Bool, x ∉ E.matches' := fun ⟨x, hx⟩ => hx (h x)
  simp only [lssns, dif_neg this]

theorem lssns_spec {E : RE} {x : List Bool} (hx : x ∉ E.matches') :
    (∃ y, y ∉ E.matches' ∧ y.length = lssns E) ∧ lssns E ≤ x.length := by
  classical
  have h : ∃ x : List Bool, x ∉ E.matches' := ⟨x, hx⟩
  have e : lssns E = Nat.find (p := fun ℓ => ∃ x : List Bool, x ∉ E.matches' ∧ x.length = ℓ)
      (by obtain ⟨x, hx⟩ := h; exact ⟨x.length, x, hx, rfl⟩) := by
    simp only [lssns, dif_pos h]
  rw [e]
  exact ⟨Nat.find_spec (p := fun ℓ => ∃ x : List Bool, x ∉ E.matches' ∧ x.length = ℓ) _,
    Nat.find_min' (p := fun ℓ => ∃ x : List Bool, x ∉ E.matches' ∧ x.length = ℓ) _ ⟨x, hx, rfl⟩⟩

/-- If the complement of `L(E)` is `{W}` then `lssns E = |W|`. -/
theorem lssns_of_singleton {E : RE} {W : List Bool} (hW : ∀ x, x ∉ E.matches' ↔ x = W) :
    lssns E = W.length := by
  obtain ⟨⟨y, hy, hlen⟩, hle⟩ := lssns_spec ((hW W).2 rfl)
  rw [(hW y).1 hy] at hlen
  omega

/-- `h(n) = max {lssns E : alphaWidth E = n}`. -/
noncomputable def h (n : ℕ) : ℕ := sSup (lssns '' {E | alphaWidth E = n})

/-- `h₁(n)`: the largest `|W|` with `{0,1}* \ L(E) = {W}` and `alphaWidth E = n`. -/
noncomputable def h1 (n : ℕ) : ℕ :=
  sSup {ℓ | ∃ E : RE, ∃ W : List Bool,
    alphaWidth E = n ∧ (∀ x, x ∉ E.matches' ↔ x = W) ∧ W.length = ℓ}

theorem h1_le_h (n : ℕ) (hb : BddAbove (lssns '' {E | alphaWidth E = n})) : h1 n ≤ h n := by
  apply csSup_le_csSup' hb
  rintro ℓ ⟨E, W, hE, hW, rfl⟩
  exact ⟨E, hE, lssns_of_singleton hW⟩

theorem h_le_of_forall {n B : ℕ} (hB : ∀ E, alphaWidth E = n → lssns E ≤ B) : h n ≤ B :=
  csSup_le' (by rintro _ ⟨E, hE, rfl⟩; exact hB E hE)

theorem le_h1_of_witness {n : ℕ} {E : RE} {W : List Bool}
    (hb : BddAbove {ℓ | ∃ E : RE, ∃ W : List Bool,
      alphaWidth E = n ∧ (∀ x, x ∉ E.matches' ↔ x = W) ∧ W.length = ℓ})
    (hE : alphaWidth E = n) (hW : ∀ x, x ∉ E.matches' ↔ x = W) : W.length ≤ h1 n :=
  le_csSup hb ⟨E, W, hE, hW, rfl⟩

/-- Padding with `+ 0` (Lemma 6(2)). -/
def pad (E : RE) : ℕ → RE
  | 0 => E
  | j + 1 => pad E j + char false

theorem alphaWidth_pad (E : RE) (j : ℕ) : alphaWidth (pad E j) = alphaWidth E + j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [pad, alphaWidth_add, ih, alphaWidth_char]; omega

theorem matches_pad {E : RE} (h0 : [false] ∈ E.matches') (j : ℕ) :
    (pad E j).matches' = E.matches' := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext x
    simp only [pad]
    rw [mem_add, ih, mem_char]
    constructor
    · rintro (hx | rfl)
      · exact hx
      · exact h0
    · exact Or.inl

/-! ## Lemma 5: one-sided zero constraints and equal weight force equality -/

theorem count_le_of_zeros : ∀ {v w : List Bool}, v.length = w.length →
    (∀ i : ℕ, w[i]? = some false → v[i]? = some false) → v.count true ≤ w.count true
  | [], [], _, _ => le_rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | c :: v, a :: w, hl, hz => by
    have ih := count_le_of_zeros (v := v) (w := w) (by simpa using hl)
      (fun i hi => by simpa using hz (i + 1) (by simpa using hi))
    have h0 := hz 0
    cases a <;> cases c
    · simpa using ih
    · simp at h0
    · simp; omega
    · simpa using ih

theorem eq_of_zeros_of_count : ∀ {v w : List Bool}, v.length = w.length →
    v.count true = w.count true → (∀ i : ℕ, w[i]? = some false → v[i]? = some false) → v = w
  | [], [], _, _, _ => rfl
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | c :: v, a :: w, hl, hc, hz => by
    have hl' : v.length = w.length := by simpa using hl
    have hz' : ∀ i : ℕ, w[i]? = some false → v[i]? = some false :=
      fun i hi => by simpa using hz (i + 1) (by simpa using hi)
    have hle := count_le_of_zeros hl' hz'
    have h0 := hz 0
    cases a <;> cases c
    · simp at hc
      rw [eq_of_zeros_of_count hl' hc hz']
    · simp at h0
    · simp at hc; omega
    · simp at hc
      rw [eq_of_zeros_of_count hl' hc hz']

/-! ## The least-significant-first base-`M` counter -/

/-- Digit `j` of `t` in base `M`, least significant first. -/
def digit (M t j : ℕ) : ℕ := t / M ^ j % M

theorem succ_div_eq (M t : ℕ) (hM : 0 < M) :
    (t + 1) / M = t / M + if t % M = M - 1 then 1 else 0 := by
  have h1 := Nat.div_add_mod t M
  have h2 := Nat.mod_lt t hM
  have key : t + 1 = (t % M + 1) + M * (t / M) := by omega
  rw [key, Nat.add_mul_div_left _ _ hM]
  split_ifs with h
  · rw [show t % M + 1 = M by omega, Nat.div_self hM]; omega
  · rw [Nat.div_eq_of_lt (by omega)]; omega

theorem digit_succ_idx (M t i : ℕ) : digit M t (i + 1) = digit M (t / M) i := by
  simp only [digit, pow_succ', Nat.div_div_eq_div_mul]

/-- Carry rule: digit `j` advances (cyclically) iff all lower digits are `M - 1`. -/
theorem digit_succ (M : ℕ) (hM : 0 < M) : ∀ (j t : ℕ),
    digit M (t + 1) j =
      if (∀ i < j, digit M t i = M - 1) then (digit M t j + 1) % M else digit M t j
  | 0, t => by
    simp only [digit, pow_zero, Nat.div_one, Nat.not_lt_zero, IsEmpty.forall_iff,
      implies_true, if_true]
    exact (Nat.mod_add_mod t M 1).symm
  | j + 1, t => by
    have hcond : (∀ i < j + 1, digit M t i = M - 1) ↔
        t % M = M - 1 ∧ ∀ i < j, digit M (t / M) i = M - 1 := by
      constructor
      · intro h
        refine ⟨by simpa [digit] using h 0 (by omega), fun i hi => ?_⟩
        rw [← digit_succ_idx]; exact h (i + 1) (by omega)
      · rintro ⟨h0, h⟩ i hi
        rcases i with _ | i
        · simpa [digit] using h0
        · rw [digit_succ_idx]; exact h i (by omega)
    by_cases ht : t % M = M - 1
    · have e : (t + 1) / M = t / M + 1 := by rw [succ_div_eq M t hM, if_pos ht]
      rw [digit_succ_idx M (t + 1) j, e, digit_succ M hM j (t / M), digit_succ_idx M t j]
      by_cases hc : ∀ i < j, digit M (t / M) i = M - 1
      · rw [if_pos hc, if_pos (hcond.2 ⟨ht, hc⟩)]
      · rw [if_neg hc, if_neg (fun h => hc (hcond.1 h).2)]
    · have e : (t + 1) / M = t / M := by rw [succ_div_eq M t hM, if_neg ht, add_zero]
      rw [digit_succ_idx M (t + 1) j, e, digit_succ_idx M t j,
        if_neg (fun h => ht (hcond.1 h).1)]

theorem digit_lt (M t j : ℕ) (hM : 0 < M) : digit M t j < M := Nat.mod_lt _ hM

/-- One counter step at the block level (Step 5 of Theorem 2).  `g d` is the sub-block word of
digit `d`; `v j` is sub-block `j` of the next block.  Branch C forces the zeros of the cyclic
successor when all lower digits are `M - 1`; otherwise Branch B forces the zeros of the current
word.  Then `v j` is sub-block `j` of the successor block. -/
theorem block_step (M b : ℕ) (hM : 0 < M) (g : ℕ → List Bool)
    (hg : ∀ d < M, (g d).length = b ∧ (g d).count true = b / 2) (t : ℕ) (v : ℕ → List Bool)
    (hv : ∀ j, (v j).length = b ∧ (v j).count true = b / 2)
    (hC : ∀ j, (∀ i < j, digit M t i = M - 1) →
      ∀ r : ℕ, (g ((digit M t j + 1) % M))[r]? = some false → (v j)[r]? = some false)
    (hB : ∀ j, ¬ (∀ i < j, digit M t i = M - 1) →
      ∀ r : ℕ, (g (digit M t j))[r]? = some false → (v j)[r]? = some false) :
    ∀ j, v j = g (digit M (t + 1) j) := by
  intro j
  rw [digit_succ M hM j t]
  split_ifs with hc
  · have hd := hg ((digit M t j + 1) % M) (Nat.mod_lt _ hM)
    exact eq_of_zeros_of_count ((hv j).1.trans hd.1.symm) ((hv j).2.trans hd.2.symm) (hC j hc)
  · have hd := hg _ (digit_lt M t j hM)
    exact eq_of_zeros_of_count ((hv j).1.trans hd.1.symm) ((hv j).2.trans hd.2.symm) (hB j hc)

/-! ## The CRT length check -/

/-- `lcm` of a list of moduli. -/
def lcmList (ms : List ℕ) : ℕ := ms.foldr Nat.lcm 1

theorem lcmList_dvd {ms : List ℕ} {d : ℕ} (h : ∀ m ∈ ms, m ∣ d) : lcmList ms ∣ d := by
  induction ms with
  | nil => exact one_dvd d
  | cons m ms ih =>
    exact Nat.lcm_dvd (h m (by simp)) (ih (fun m' hm' => h m' (by simp [hm'])))

/-- Step 3 of Theorem 2: congruences modulo moduli with `lcm > s` force `s ≤ sₜ`. -/
theorem le_of_modEq_lcmList (ms : List ℕ) (s st : ℕ) (hlt : s < lcmList ms)
    (h : ∀ m ∈ ms, st ≡ s [MOD m]) : s ≤ st := by
  by_contra hc'
  have hc : st < s := not_le.mp hc'
  have hd : lcmList ms ∣ s - st :=
    lcmList_dvd (fun m hm => (Nat.modEq_iff_dvd' hc.le).1 (h m hm))
  have := Nat.le_of_dvd (by omega) hd
  omega

/-! ## The lower-bound construction `E(b, s, ms)` and the counter word -/

/-- All words of length `n`, in lexicographic order. -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

theorem mem_allWords {n : ℕ} {w : List Bool} : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWords]
  | succ n ih =>
    rcases w with _ | ⟨a, w⟩
    · simp [allWords]
    · cases a <;> simp [allWords, ih]

theorem length_allWords (n : ℕ) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allWords, ih, pow_succ]; ring

theorem length_filter_allWords (n r : ℕ) :
    ((allWords n).filter (fun w => decide (w.count true = r))).length = n.choose r := by
  induction n generalizing r with
  | zero => cases r <;> simp [allWords]
  | succ n ih =>
    simp only [allWords, List.filter_append, List.filter_map, List.length_append,
      List.length_map]
    have e0 : ((fun w : List Bool => decide (w.count true = r)) ∘ (false :: ·)) =
        fun w => decide (w.count true = r) := by
      funext w; simp
    rcases r with _ | r
    · have e1 : ((fun w : List Bool => decide (w.count true = 0)) ∘ (true :: ·)) =
          fun _ => false := by
        funext w; simp
      rw [e0, e1, ih 0]; simp
    · have e1 : ((fun w : List Bool => decide (w.count true = r + 1)) ∘ (true :: ·)) =
          fun w => decide (w.count true = r) := by
        funext w; simp
      rw [e0, e1, ih, ih, Nat.choose_succ_succ]
      ring

/-- The sub-block alphabet `S_{b, b/2}`, enumerated as `g_0, …, g_{M-1}`. -/
def wts (b : ℕ) : List (List Bool) :=
  (allWords b).filter (fun w => decide (w.count true = b / 2))

/-- `M = |S_{b, b/2}|`. -/
def Mb (b : ℕ) : ℕ := (wts b).length

theorem Mb_eq_choose (b : ℕ) : Mb b = b.choose (b / 2) := length_filter_allWords b (b / 2)

theorem Mb_pos (b : ℕ) : 0 < Mb b := by
  rw [Mb_eq_choose]; exact Nat.choose_pos (Nat.div_le_self b 2)

theorem mem_wts {b : ℕ} {w : List Bool} : w ∈ wts b ↔ w.length = b ∧ w.count true = b / 2 := by
  simp [wts, mem_allWords]

/-- `g_d`. -/
def gw (b d : ℕ) : List Bool := (wts b).getD d []

theorem gw_mem {b d : ℕ} (hd : d < Mb b) : gw b d ∈ wts b := by
  unfold gw
  rw [List.getD_eq_getElem _ _ hd]
  exact List.getElem_mem hd

theorem length_gw {b d : ℕ} (hd : d < Mb b) : (gw b d).length = b := (mem_wts.1 (gw_mem hd)).1

theorem count_gw {b d : ℕ} (hd : d < Mb b) : (gw b d).count true = b / 2 :=
  (mem_wts.1 (gw_mem hd)).2

/-- The delimiter `# = 0 ^ (b + 1)`. -/
def delim (b : ℕ) : List Bool := List.replicate (b + 1) false

/-- `#1`. -/
def piW (b : ℕ) : List Bool := delim b ++ [true]

/-- `1#`. -/
def sigW (b : ℕ) : List Bool := true :: delim b

/-- `1 0 ^ (b - 1)`. -/
def oneZ (b : ℕ) : List Bool := true :: List.replicate (b - 1) false

/-- Block `B_t = g_{d_0(t)} ⋯ g_{d_{s-1}(t)}`. -/
def block (b s t : ℕ) : List Bool := (List.range s).flatMap fun j => gw b (digit (Mb b) t j)

/-- The counter word `W = # 1 B_0 1 # 1 B_1 1 # ⋯ # 1 B_{M^s - 1} 1 #`. -/
def Wd (b s : ℕ) : List Bool :=
  delim b ++ (List.range (Mb b ^ s)).flatMap fun t => true :: block b s t ++ true :: delim b

theorem length_flatMap_const {α : Type*} (l : List α) (f : α → List Bool) (c : ℕ)
    (h : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    ring

theorem length_block (b s t : ℕ) : (block b s t).length = s * b := by
  unfold block
  rw [length_flatMap_const _ _ b (fun j _ => length_gw (digit_lt _ _ _ (Mb_pos b))),
    List.length_range]

theorem length_Wd (b s : ℕ) : (Wd b s).length = Mb b ^ s * (s * b + b + 3) + (b + 1) := by
  unfold Wd
  rw [List.length_append, length_flatMap_const _ _ (s * b + b + 3)]
  · simp [delim]; ring
  · intro t _
    simp [length_block, delim]; ring

/-- The `CRT` remainder union `R_{p,r}`: all `S ^ j` with `j < p`, `j ≠ r`. -/
def Rrem (b p r : ℕ) : RE :=
  sumL ((if 0 < r then [rep (opt (sumW (wts b))) (r - 1)] else []) ++
    (if r < p - 1 then [rep (sumW (wts b)) (r + 1) * rep (opt (sumW (wts b))) (p - 2 - r)]
      else []))

/-- `E_{1a}`: the word does not start with `#1`. -/
def E1a (b : ℕ) : RE :=
  sumL ((List.range (b + 2)).map fun j => lit ((piW b).take j)) +
    sumL ((List.range (b + 2)).map fun j =>
      lit ((piW b).take j ++ [!((piW b).getD j false)]) * allC)

/-- `E_{1b}`: the word does not end with `1#`. -/
def E1b (b : ℕ) : RE :=
  sumL ((List.range (b + 2)).map fun j => lit ((sigW b).drop (b + 2 - j))) +
    sumL ((List.range (b + 2)).map fun j =>
      allC * lit ([!((sigW b).getD (b + 1 - j) false)] ++ (sigW b).drop (b + 2 - j)))

/-- `E_{1c}`: the word contains `0 ^ (b + 2)`. -/
def E1c (b : ℕ) : RE := factorR (lit (List.replicate (b + 2) false))

/-- `E_{1d}`: the word contains an empty block `# 11 #`. -/
def E1d (b : ℕ) : RE := factorR (lit (delim b ++ [true, true] ++ delim b))

/-- Length-`b` words outside `S_{b,b/2} ∪ {1 0 ^ (b - 1)}`. -/
def Sbar (b : ℕ) : List (List Bool) :=
  (allWords b).filter fun w => decide (w.count true ≠ b / 2 ∧ w ≠ oneZ b)

/-- `E_{1e}`: a block that is not in `S⁺`. -/
def E1e (b : ℕ) : RE :=
  allC * lit (piW b) * (sumW (wts b)).star *
    (sumW (Sbar b) * allC + lit (oneZ b) * (char true + lit [false, true]) * allC +
      lit (oneZ b) * opt (char false) + rep (opt anyC) (b - 1))

/-- `E_len`: some block has `|C_t| / b ≢ s (mod p)` for a modulus `p`. -/
def Elen (b s : ℕ) (ms : List ℕ) : RE :=
  sumL (ms.map fun p => allC * lit (piW b) * (rep (sumW (wts b)) p).star * Rrem b p (s % p) *
    lit (sigW b) * allC)

/-- `g_{M-1}`. -/
def gLast (b : ℕ) : List Bool := gw b (Mb b - 1)

/-- `E_start`: the first block is not `g_0 ^ s`. -/
def Estart (b : ℕ) : RE :=
  lit (piW b) * (lit (gw b 0)).star * sumW ((wts b).drop 1) * allC

/-- `E_{end1}`: the last block is not `g_{M-1} ^ s`. -/
def Eend1 (b : ℕ) : RE :=
  allC * lit (piW b) * (sumW (wts b)).star * sumW (wts b).dropLast * (lit (gLast b)).star *
    lit (sigW b)

/-- `E_{end2}`: a block `g_{M-1}⁺` is followed by more blocks. -/
def Eend2 (b : ℕ) : RE :=
  allC * lit (piW b) * lit (gLast b) * (lit (gLast b)).star * lit (sigW b) * anyC * allC

/-- Branch A: delimiter propagation. -/
def Adelim (b : ℕ) : RE := lit (delim b) * rep (opt anyC) b

/-- Branch B: carry-in `0` preserves the sub-block. -/
def Acarry0 (b : ℕ) : RE :=
  lit (piW b) * (lit (gLast b)).star * sumW (wts b).dropLast * (sumW (wts b)).star *
    rep (opt anyC) (b - 1) * char false * rep anyC b

/-- One-indexed positions of the zeros of a word. -/
def zeroPos (w : List Bool) : List ℕ :=
  ((List.range w.length).filter fun i => !(w.getD i true)).map (· + 1)

/-- Branch C: carry-in `1` advances the sub-block to its cyclic successor. -/
def Acarry1 (b : ℕ) : RE :=
  lit (piW b) * (lit (gLast b)).star *
    sumL ((List.range (Mb b)).map fun d =>
      lit (gw b d) * sumL ((zeroPos (gw b ((d + 1) % Mb b))).map (rep anyC)))

/-- `E_step`: the single factored transition checker. -/
def Estep (b s : ℕ) : RE := gapR (Adelim b + Acarry0 b + Acarry1 b) (s * b + 2)

/-- The lower-bound expression `E(b, s, ms)`. -/
def Elower (b s : ℕ) (ms : List ℕ) : RE :=
  E1a b + E1b b + E1c b + E1d b + E1e b + Elen b s ms + Estart b + Eend1 b + Eend2 b +
    Estep b s

/-- The `s`-independent width overhead of `E(b, s, ms)`. -/
def Omega (b : ℕ) (ms : List ℕ) : ℕ :=
  b * 2 ^ b + Mb b * (2 * b ^ 2 + 10 * b) + 6 * b ^ 2 + 80 * b + 120 +
    3 * b * Mb b * ms.sum + (2 * b + 8) * ms.length

theorem alphaWidth_sumW_wts (b : ℕ) : alphaWidth (sumW (wts b)) ≤ Mb b * b :=
  alphaWidth_sumW_le _ _ (fun _ hw => (mem_wts.1 hw).1.le)

theorem length_piW (b : ℕ) : (piW b).length = b + 2 := by simp [piW, delim]

theorem length_sigW (b : ℕ) : (sigW b).length = b + 2 := by simp [sigW, delim]

theorem alphaWidth_E1a (b : ℕ) : alphaWidth (E1a b) ≤ (b + 2) * (2 * b + 7) := by
  have h1 : alphaWidth (sumL ((List.range (b + 2)).map fun j => lit ((piW b).take j))) ≤
      (b + 2) * (b + 2) := by
    refine (alphaWidth_sumL_le _ (b + 2) ?_).trans (by simp)
    intro r hr
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
    simp [length_piW]
  have h2 : alphaWidth (sumL ((List.range (b + 2)).map fun j =>
      lit ((piW b).take j ++ [!((piW b).getD j false)]) * allC)) ≤ (b + 2) * (b + 5) := by
    refine (alphaWidth_sumL_le _ (b + 5) ?_).trans (by simp)
    intro r hr
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
    simp [length_piW]
  simp only [E1a, alphaWidth_add]
  nlinarith

theorem alphaWidth_E1b (b : ℕ) : alphaWidth (E1b b) ≤ (b + 2) * (2 * b + 7) := by
  have h1 : alphaWidth (sumL ((List.range (b + 2)).map fun j =>
      lit ((sigW b).drop (b + 2 - j)))) ≤ (b + 2) * (b + 2) := by
    refine (alphaWidth_sumL_le _ (b + 2) ?_).trans (by simp)
    intro r hr
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
    simp [length_sigW]
  have h2 : alphaWidth (sumL ((List.range (b + 2)).map fun j =>
      allC * lit ([!((sigW b).getD (b + 1 - j) false)] ++ (sigW b).drop (b + 2 - j)))) ≤
      (b + 2) * (b + 5) := by
    refine (alphaWidth_sumL_le _ (b + 5) ?_).trans (by simp)
    intro r hr
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
    simp [length_sigW]; omega
  simp only [E1b, alphaWidth_add]
  nlinarith

theorem alphaWidth_E1e (b : ℕ) : alphaWidth (E1e b) ≤ b * 2 ^ b + Mb b * b + 5 * b + 14 := by
  have hS := alphaWidth_sumW_wts b
  have hbar : alphaWidth (sumW (Sbar b)) ≤ b * 2 ^ b := by
    refine (alphaWidth_sumW_le _ b (fun w hw => ?_)).trans ?_
    · simp only [Sbar, List.mem_filter, mem_allWords] at hw; exact hw.1.le
    · have : (Sbar b).length ≤ 2 ^ b := by
        rw [← length_allWords b]; exact List.length_filter_le _ _
      rw [mul_comm b]; exact Nat.mul_le_mul_right _ this
  simp only [E1e, alphaWidth_mul, alphaWidth_add, alphaWidth_allC, alphaWidth_lit,
    alphaWidth_star, alphaWidth_char, alphaWidth_opt, alphaWidth_rep, alphaWidth_anyC,
    length_piW, oneZ, List.length_cons, List.length_replicate, List.length_nil]
  have := Nat.sub_le b 1
  omega

theorem alphaWidth_Rrem (b p r : ℕ) (hr : r < p) :
    alphaWidth (Rrem b p r) ≤ 2 * p * (Mb b * b) := by
  have hS := alphaWidth_sumW_wts b
  unfold Rrem
  rw [alphaWidth_sumL]
  have m1 := Nat.mul_le_mul_left (r - 1) hS
  have m2 := Nat.mul_le_mul_left (r + 1) hS
  have m3 := Nat.mul_le_mul_left (p - 2 - r) hS
  split_ifs with h1 h2 h2 <;>
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, alphaWidth_rep, alphaWidth_opt, alphaWidth_mul, add_zero]
  · have hc : (r - 1) + (r + 1) + (p - 2 - r) ≤ 2 * p := by omega
    nlinarith [Nat.mul_le_mul_right (Mb b * b) hc]
  · have hc : r - 1 ≤ 2 * p := by omega
    nlinarith [Nat.mul_le_mul_right (Mb b * b) hc]
  · have hc : (r + 1) + (p - 2 - r) ≤ 2 * p := by omega
    nlinarith [Nat.mul_le_mul_right (Mb b * b) hc]
  · exact Nat.zero_le _

theorem alphaWidth_Elen (b s : ℕ) (ms : List ℕ) (hms : ∀ m ∈ ms, 2 ≤ m) :
    alphaWidth (Elen b s ms) ≤ 3 * b * Mb b * ms.sum + (2 * b + 8) * ms.length := by
  have hS := alphaWidth_sumW_wts b
  unfold Elen
  rw [alphaWidth_sumL]
  induction ms with
  | nil => simp
  | cons p ms ih =>
    have hp := hms p (by simp)
    have hR := alphaWidth_Rrem b p (s % p) (Nat.mod_lt _ (by omega))
    have ih' := ih (fun m hm => hms m (by simp [hm]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, alphaWidth_mul, alphaWidth_allC,
      alphaWidth_lit, alphaWidth_star, alphaWidth_rep, length_piW, length_sigW] at ih' ⊢
    nlinarith

theorem alphaWidth_Acarry1 (b : ℕ) :
    alphaWidth (Acarry1 b) ≤ Mb b * (2 * b ^ 2 + b) + 2 * b + 2 := by
  have hlast : (gLast b).length = b := length_gw (by have := Mb_pos b; omega)
  have hsum : alphaWidth (sumL ((List.range (Mb b)).map fun d =>
      lit (gw b d) * sumL ((zeroPos (gw b ((d + 1) % Mb b))).map (rep anyC)))) ≤
      Mb b * (2 * b ^ 2 + b) := by
    refine (alphaWidth_sumL_le _ (2 * b ^ 2 + b) ?_).trans (by simp)
    intro r hr
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
    have hd' : d < Mb b := List.mem_range.1 hd
    have hnext : (gw b ((d + 1) % Mb b)).length = b := length_gw (Nat.mod_lt _ (Mb_pos b))
    have hz : alphaWidth (sumL ((zeroPos (gw b ((d + 1) % Mb b))).map (rep anyC))) ≤
        b * (2 * b) := by
      have hlen : (zeroPos (gw b ((d + 1) % Mb b))).length ≤ b := by
        unfold zeroPos
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp [hnext])
      refine (alphaWidth_sumL_le _ (2 * b) ?_).trans ?_
      · intro r hr
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
        unfold zeroPos at hi
        obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
        have := List.mem_range.1 (List.mem_filter.1 hi').1
        rw [hnext] at this
        simp only [alphaWidth_rep, alphaWidth_anyC]; omega
      · rw [List.length_map]; exact Nat.mul_le_mul_right _ hlen
    simp only [alphaWidth_mul, alphaWidth_lit, length_gw hd']
    nlinarith
  simp only [Acarry1, alphaWidth_mul, alphaWidth_lit, alphaWidth_star, length_piW, hlast]
  omega

theorem alphaWidth_Estep (b s : ℕ) :
    alphaWidth (Estep b s) ≤ 2 * (s * b) + Mb b * (2 * b ^ 2 + 3 * b) + 14 * b + 15 := by
  have hS := alphaWidth_sumW_wts b
  have hC := alphaWidth_Acarry1 b
  have hlast : (gLast b).length = b := length_gw (by have := Mb_pos b; omega)
  have hdl : alphaWidth (sumW (wts b).dropLast) ≤ Mb b * b :=
    (alphaWidth_sumW_le _ b (fun w hw => (mem_wts.1 (List.dropLast_subset _ hw)).1.le)).trans
      (Nat.mul_le_mul_right _ (by simp [Mb]))
  simp only [Estep, alphaWidth_gapR, alphaWidth_add, Adelim, Acarry0, alphaWidth_mul,
    alphaWidth_lit, alphaWidth_star, alphaWidth_rep, alphaWidth_opt, alphaWidth_anyC,
    alphaWidth_char, length_piW, hlast, delim, List.length_replicate]
  have := Nat.sub_le b 1
  nlinarith

/-- Lemma 6(1) (with explicit, slightly larger constants): the width of `E(b, s, ms)` is at most
`2 s b + Omega b ms`; only the transition checker depends on `s`, through one `Σ ^ (s b + 2)`. -/
theorem alphaWidth_Elower (b s : ℕ) (ms : List ℕ) (hms : ∀ m ∈ ms, 2 ≤ m) :
    alphaWidth (Elower b s ms) ≤ 2 * (s * b) + Omega b ms := by
  have h1 := alphaWidth_E1a b
  have h2 := alphaWidth_E1b b
  have h5 := alphaWidth_E1e b
  have h6 := alphaWidth_Elen b s ms hms
  have h10 := alphaWidth_Estep b s
  have hS := alphaWidth_sumW_wts b
  have hlast : (gLast b).length = b := length_gw (by have := Mb_pos b; omega)
  have hg0 : (gw b 0).length = b := length_gw (Mb_pos b)
  have hdl : alphaWidth (sumW (wts b).dropLast) ≤ Mb b * b :=
    (alphaWidth_sumW_le _ b (fun w hw => (mem_wts.1 (List.dropLast_subset _ hw)).1.le)).trans
      (Nat.mul_le_mul_right _ (by simp [Mb]))
  have hd1 : alphaWidth (sumW ((wts b).drop 1)) ≤ Mb b * b :=
    (alphaWidth_sumW_le _ b (fun w hw => (mem_wts.1 (List.drop_subset _ _ hw)).1.le)).trans
      (Nat.mul_le_mul_right _ (by simp [Mb]))
  simp only [Elower, alphaWidth_add, E1c, E1d, Estart, Eend1, Eend2, alphaWidth_factorR,
    alphaWidth_mul, alphaWidth_lit, alphaWidth_star, alphaWidth_allC, alphaWidth_anyC,
    length_piW, length_sigW, hlast, hg0, delim, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  unfold Omega
  nlinarith

theorem false_mem_Elower (b s : ℕ) (ms : List ℕ) : [false] ∈ (Elower b s ms).matches' := by
  have h : [false] ∈ (E1a b).matches' := by
    unfold E1a
    refine mem_add.2 (Or.inl (mem_sumL.2 ⟨lit ((piW b).take 1), ?_, ?_⟩))
    · exact List.mem_map.2 ⟨1, List.mem_range.2 (by omega), rfl⟩
    · rw [mem_lit]; simp [piW, delim, List.replicate_succ]
  simp only [Elower, mem_add]
  tauto

/-- The singleton-complement theorem for `E(b, s, ms)` (Theorem 2 of the paper, with any moduli
of `lcm > s`).  It is proved in the paper and checked exhaustively in `verify.py` for small
parameters; here it is a hypothesis. -/
def SingletonComplementStatement : Prop :=
  ∀ b s : ℕ, ∀ ms : List ℕ, 4 ≤ b → Even b → 1 ≤ s → (∀ m ∈ ms, 2 ≤ m) → s < lcmList ms →
    ∀ x, x ∉ (Elower b s ms).matches' ↔ x = Wd b s

/-- `2 ^ b ≤ b · M` for even `b ≥ 2`. -/
theorem two_pow_le_mul_Mb (b : ℕ) (hb : 2 ≤ b) (he : Even b) : 2 ^ b ≤ b * Mb b := by
  obtain ⟨m, rfl⟩ := he
  have hm : 0 < m := by omega
  have := Nat.four_pow_le_two_mul_self_mul_centralBinom m hm
  rw [Mb_eq_choose, show (m + m) / 2 = m by omega, show m + m = 2 * m by ring,
    ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
  norm_num at this ⊢
  linarith

theorem block_choice (N : ℕ) (hN : 1 ≤ N) :
    ∃ b c : ℕ, 4 ≤ b ∧ Even b ∧ N * c ≤ b ∧ c ≤ b ∧ 2 ^ (b - c) ≤ Mb b := by
  refine ⟨2 ^ (2 * N + 2), 2 * N + 2, ?_, ?_, ?_⟩
  · calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact Nat.even_pow.2 ⟨even_two, by omega⟩
  have hNc : N * (2 * N + 2) ≤ 2 ^ (2 * N + 2) := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h3 : N * N ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul h1.le h1.le
    have h2 : 2 ^ (2 * N + 2) = 4 * (2 ^ N * 2 ^ N) := by ring
    rw [h2]
    nlinarith only [h3, hN]
  have hcb : 2 * N + 2 ≤ 2 ^ (2 * N + 2) :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hNc
  refine ⟨hNc, hcb, ?_⟩
  have h1 := two_pow_le_mul_Mb (2 ^ (2 * N + 2)) (by omega)
    (Nat.even_pow.2 ⟨even_two, by omega⟩)
  have : 2 ^ (2 * N + 2) * 2 ^ (2 ^ (2 * N + 2) - (2 * N + 2)) ≤
      2 ^ (2 * N + 2) * Mb (2 ^ (2 * N + 2)) := by
    rw [← pow_add, Nat.add_sub_of_le hcb]; exact h1
  exact Nat.le_of_mul_le_mul_left this (by positivity)

theorem rate_arith (N n A b c s : ℕ) (hN : 1 ≤ N) (hcb : c ≤ b) (hNc : N * c ≤ b)
    (hAn : A ≤ n) (hNA : N * A ≤ n) (hlt : n - A ≤ 2 * b * s) :
    n * (N - 2) ≤ 2 * N * ((b - c) * s) := by
  have e1 : N * (b - c) + N * c = N * b := by rw [← Nat.mul_add, Nat.sub_add_cancel hcb]
  have e2 : (N - 1) * b + b = N * b := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hNb : (N - 1) * b ≤ N * (b - c) := by omega
  have key : (N - 1) * (n - A) ≤ 2 * N * ((b - c) * s) :=
    calc (N - 1) * (n - A) ≤ (N - 1) * (2 * b * s) := Nat.mul_le_mul_left _ hlt
      _ = 2 * s * ((N - 1) * b) := by ring
      _ ≤ 2 * s * (N * (b - c)) := Nat.mul_le_mul_left _ hNb
      _ = 2 * N * ((b - c) * s) := by ring
  refine le_trans ?_ key
  rcases Nat.lt_or_ge N 2 with h2 | h2
  · simp [show N - 2 = 0 by omega]
  · have e3 : (N - 1) * (n - A) + (N - 1) * A = (N - 1) * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hAn]
    have e4 : (N - 1) * n = (N - 2) * n + n := by
      rw [show N - 1 = (N - 2) + 1 by omega]; ring
    have e5 : (N - 1) * A ≤ N * A := Nat.mul_le_mul_right _ (by omega)
    rw [mul_comm n (N - 2)]
    omega

theorem lcmList_pair (r : ℕ) : lcmList [r + 2, r + 2 + 1] = (r + 2) * (r + 2 + 1) := by
  have hco : Nat.Coprime (r + 2) (r + 2 + 1) :=
    (Nat.coprime_self_add_right).2 (Nat.coprime_one_right _)
  rw [← hco.lcm_eq_mul]
  simp [lcmList]

theorem moduli_pair_ge (r : ℕ) : ∀ m ∈ [r + 2, r + 2 + 1], 2 ≤ m := by
  intro m hm
  rcases List.mem_cons.1 hm with rfl | hm
  · omega
  rcases List.mem_cons.1 hm with rfl | hm
  · omega
  simp at hm

theorem Omega_pair (b r : ℕ) :
    Omega b [r + 2, r + 2 + 1] + 2 * b =
      (b * 2 ^ b + Mb b * (2 * b ^ 2 + 10 * b) + 6 * b ^ 2 + 80 * b + 120 + 15 * b * Mb b +
        2 * (2 * b + 8) + 2 * b) + 6 * b * Mb b * r := by
  simp only [Omega, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  ring

/-- Lower-bound rate, conditional on Theorem 2: for every `N ≥ 1` and all large `n` there is an
expression of width exactly `n` whose complement is a single word of length at least `2 ^ e`,
where `(N - 2) n ≤ 2 N e`, i.e. `e ≥ (1/2 - 1/N) n`. -/
theorem lower_rate (hT : SingletonComplementStatement) (N : ℕ) (hN : 1 ≤ N) :
    ∃ n₀, ∀ n ≥ n₀, ∃ E : RE, ∃ W : List Bool, ∃ e : ℕ, alphaWidth E = n ∧
      (∀ x, x ∉ E.matches' ↔ x = W) ∧ n * (N - 2) ≤ 2 * N * e ∧ 2 ^ e ≤ W.length := by
  obtain ⟨b, c, hb4, hbe, hNc, hcb, hMb⟩ := block_choice N hN
  obtain ⟨C, hC⟩ : ∃ C, C = 6 * b * Mb b := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = b * 2 ^ b + Mb b * (2 * b ^ 2 + 10 * b) + 6 * b ^ 2 + 80 * b + 120 +
      15 * b * Mb b + 2 * (2 * b + 8) + 2 * b := ⟨_, rfl⟩
  refine ⟨max (4 * N * D) (4 * N * C * (4 * N * C)) + 1, fun n hn => ?_⟩
  have hnD : 4 * N * D ≤ n := by
    have := le_max_left (4 * N * D) (4 * N * C * (4 * N * C)); omega
  have hnC : 4 * N * C * (4 * N * C) ≤ n := by
    have := le_max_right (4 * N * D) (4 * N * C * (4 * N * C)); omega
  obtain ⟨r, hr⟩ : ∃ r, r = Nat.sqrt n := ⟨_, rfl⟩
  have hrr : r * r ≤ n := by rw [hr]; exact Nat.sqrt_le n
  have hnr : n < (r + 1) * (r + 1) := by rw [hr]; exact Nat.lt_succ_sqrt n
  have hrC : 4 * N * C ≤ r := by rw [hr]; exact Nat.le_sqrt.2 hnC
  obtain ⟨Om, hOmdef⟩ : ∃ Om, Om = Omega b [r + 2, r + 2 + 1] := ⟨_, rfl⟩
  have hOm : Om + 2 * b = D + C * r := by
    rw [hOmdef, Omega_pair, hD, hC]
  have h2 : 4 * N * C * r ≤ n := le_trans (Nat.mul_le_mul_right r hrC) hrr
  have hbig : 2 * N * (Om + 2 * b) ≤ n := by
    rw [hOm]; linarith only [hnD, h2]
  have hΩn : Om + 2 * b ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hbig
  obtain ⟨s, hs⟩ : ∃ s, s = (n - Om) / (2 * b) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hs, Nat.le_div_iff_mul_le (by omega)]; omega
  have hsn : s ≤ n := by rw [hs]; exact le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have hlcm : s < lcmList [r + 2, r + 2 + 1] := by
    rw [lcmList_pair]; nlinarith only [hsn, hnr]
  have hm2 := moduli_pair_ge r
  have hW := hT b s [r + 2, r + 2 + 1] hb4 hbe hs1 hm2 hlcm
  have hwid := alphaWidth_Elower b s [r + 2, r + 2 + 1] hm2
  rw [← hOmdef] at hwid
  have hdm := Nat.div_add_mod (n - Om) (2 * b)
  have hmod := Nat.mod_lt (n - Om) (show 0 < 2 * b by omega)
  rw [← hs] at hdm
  have hsb : 2 * (s * b) ≤ n - Om := by
    linarith only [hdm, Nat.zero_le ((n - Om) % (2 * b))]
  have hfit : alphaWidth (Elower b s [r + 2, r + 2 + 1]) ≤ n := by omega
  have hlt : n - (Om + 2 * b) ≤ 2 * b * s := by
    have : n - Om ≤ 2 * b * s + 2 * b := by linarith only [hdm, hmod]
    omega
  refine ⟨pad (Elower b s [r + 2, r + 2 + 1]) (n - alphaWidth (Elower b s [r + 2, r + 2 + 1])),
    Wd b s, (b - c) * s, ?_, ?_, ?_, ?_⟩
  · rw [alphaWidth_pad]; omega
  · intro x; rw [matches_pad (false_mem_Elower b s _)]; exact hW x
  · exact rate_arith N n (Om + 2 * b) b c s hN hcb hNc hΩn
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hbig) hlt
  · calc 2 ^ ((b - c) * s) = (2 ^ (b - c)) ^ s := by rw [pow_mul]
      _ ≤ Mb b ^ s := Nat.pow_le_pow_left hMb s
      _ ≤ (Wd b s).length := by
        rw [length_Wd]
        exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _)

/-- `lower_rate` with real logarithms: conditional on Theorem 2, for every `ε > 0` and all large
`n` there is an expression of width `n` with singleton complement `{W}` and
`(1/2 - ε) n ≤ log₂ |W|`.  Hence `liminf log₂ h₁(n) / n ≥ 1/2` once `h₁(n)` is attained. -/
theorem lower_rate_real (hT : SingletonComplementStatement) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ E : RE, ∃ W : List Bool, alphaWidth E = n ∧
      (∀ x, x ∉ E.matches' ↔ x = W) ∧ (1 / 2 - ε) * n ≤ Real.logb 2 W.length := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  obtain ⟨n₀, hn₀⟩ := lower_rate hT N hN1
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨E, W, e, hE, hW, he, hlen⟩ := hn₀ n hn
  refine ⟨E, W, hE, hW, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1N : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hε] at hN; linarith
  have hlog : (e : ℝ) ≤ Real.logb 2 W.length := by
    have hpos : (0 : ℝ) < W.length := by
      have : 1 ≤ W.length := le_trans (Nat.one_le_two_pow) hlen
      exact_mod_cast this
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast]
    exact_mod_cast hlen
  have he' : (n : ℝ) * ((N : ℝ) - 2) ≤ 2 * N * e := by
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have : (N : ℝ) - 2 ≤ 0 := by
        have : (N : ℝ) < 2 := by exact_mod_cast h2
        linarith
      have : (n : ℝ) * ((N : ℝ) - 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      have : (0 : ℝ) ≤ 2 * N * e := by positivity
      linarith
    · have : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by push_cast [Nat.cast_sub h2]; ring
      rw [← this]; exact_mod_cast he
  have hdiv : (1 / 2 - 1 / (N : ℝ)) * n ≤ e := by
    rw [show (1 / 2 - 1 / (N : ℝ)) * n = (n * ((N : ℝ) - 2)) / (2 * N) by field_simp,
      div_le_iff₀ (by positivity)]
    linarith
  have : (1 / 2 - ε) * n ≤ (1 / 2 - 1 / (N : ℝ)) * n :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-! ## Upper bound: shortest rejected words of partitioned NFAs -/

section UpperBound

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Subset-construction step. -/
def stepSet (δ : Bool → Q → Finset Q) (a : Bool) (S : Finset Q) : Finset Q := S.biUnion (δ a)

/-- Subset reached from `S` after reading `w`. -/
def runSet (δ : Bool → Q → Finset Q) (S : Finset Q) (w : List Bool) : Finset Q :=
  w.foldl (fun S a => stepSet δ a S) S

omit [Fintype Q] in
theorem runSet_append (δ : Bool → Q → Finset Q) (S : Finset Q) (u v : List Bool) :
    runSet δ S (u ++ v) = runSet δ (runSet δ S u) v := by
  simp [runSet, List.foldl_append]

omit [Fintype Q] in
/-- Pigeonhole: if `R` contains every reachable subset, some rejected word is shorter than
`|R|`.  Hence a shortest rejected word has length below the number of reachable subsets. -/
theorem exists_short_reject (δ : Bool → Q → Finset Q) (S0 : Finset Q)
    (acc : Finset Q → Prop) (R : Finset (Finset Q)) (hR : ∀ w, runSet δ S0 w ∈ R) :
    ∀ n (w : List Bool), w.length = n → ¬ acc (runSet δ S0 w) →
      ∃ w' : List Bool, ¬ acc (runSet δ S0 w') ∧ w'.length < R.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    by_cases hlt : w.length < R.card
    · exact ⟨w, hw, hlt⟩
    · have hc : R.card < (Finset.range (w.length + 1)).card := by simp; omega
      obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
        (f := fun i => runSet δ S0 (w.take i)) (fun i _ => hR _)
      simp only [Finset.mem_range] at hi hj
      have cut : ∀ i j, i < j → j ≤ w.length →
          runSet δ S0 (w.take i) = runSet δ S0 (w.take j) →
          ∃ w' : List Bool, ¬ acc (runSet δ S0 w') ∧ w'.length < R.card := by
        intro i j hij hj e
        have hrun : runSet δ S0 (w.take i ++ w.drop j) = runSet δ S0 w := by
          rw [runSet_append, e, ← runSet_append, List.take_append_drop]
        have hlen : (w.take i ++ w.drop j).length < n := by
          simp only [List.length_append, List.length_take, List.length_drop]; omega
        exact ih _ hlen _ rfl (by rw [hrun]; exact hw)
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact cut i j h (by omega) heq
      · exact cut j i h (by omega) heq.symm

/-- Every subset reached after reading a nonempty word ending in `a` lies in `Q_a`. -/
theorem runSet_subset_class (δ : Bool → Q → Finset Q) (lab : Q → Option Bool)
    (hlab : ∀ a q p, p ∈ δ a q → lab p = some a) (S : Finset Q) (w : List Bool) (a : Bool) :
    runSet δ S (w ++ [a]) ⊆ Finset.univ.filter (fun q => lab q = some a) := by
  intro p hp
  rw [runSet_append] at hp
  simp only [runSet, List.foldl_cons, List.foldl_nil, stepSet, Finset.mem_biUnion] at hp
  obtain ⟨q, -, hq⟩ := hp
  simp [hlab a q p hq]

/-- Bound (1): reachable subsets are `{q₀}`, subsets of `Q_0` or subsets of `Q_1`. -/
theorem exists_reach_family_trivial (δ : Bool → Q → Finset Q) (lab : Q → Option Bool)
    (hlab : ∀ a q p, p ∈ δ a q → lab p = some a) (q0 : Q) :
    ∃ R : Finset (Finset Q),
      R.card ≤ 1 + 2 ^ (Finset.univ.filter (fun q => lab q = some false)).card +
        2 ^ (Finset.univ.filter (fun q => lab q = some true)).card ∧
      ∀ w, runSet δ {q0} w ∈ R := by
  refine ⟨insert {q0} ((Finset.univ.filter (fun q => lab q = some false)).powerset ∪
    (Finset.univ.filter (fun q => lab q = some true)).powerset), ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_union_le ((Finset.univ.filter (fun q => lab q = some false)).powerset)
      ((Finset.univ.filter (fun q => lab q = some true)).powerset)
    rw [Finset.card_powerset, Finset.card_powerset] at this
    omega
  · intro w
    induction w using List.reverseRecOn with
    | nil => exact Finset.mem_insert_self _ _
    | append_singleton w a _ =>
      have := runSet_subset_class δ lab hlab {q0} w a
      refine Finset.mem_insert_of_mem (Finset.mem_union.2 ?_)
      cases a
      · exact Or.inl (Finset.mem_powerset.2 this)
      · exact Or.inr (Finset.mem_powerset.2 this)

/-- Bound (2): every reachable subset is `run S (c ^ t)` for a start `S ∈ {{q₀}} ∪ 2^{Q_{¬c}}`;
so a bound `U` on the number of sets along each unary `c`-trajectory gives
`(1 + 2 ^ |Q_{¬c}|) U` reachable subsets. -/
theorem exists_reach_family_unary (δ : Bool → Q → Finset Q) (lab : Q → Option Bool)
    (hlab : ∀ a q p, p ∈ δ a q → lab p = some a) (q0 : Q) (c : Bool) (U : ℕ)
    (hU : ∀ S : Finset Q, ∃ T : Finset (Finset Q), T.card ≤ U ∧
      ∀ t, runSet δ S (List.replicate t c) ∈ T) :
    ∃ R : Finset (Finset Q),
      R.card ≤ (1 + 2 ^ (Finset.univ.filter (fun q => lab q = some (!c))).card) * U ∧
      ∀ w, runSet δ {q0} w ∈ R := by
  choose T hTc hT using hU
  set base := insert {q0} (Finset.univ.filter (fun q => lab q = some (!c))).powerset
  have hinv : ∀ w : List Bool, ∃ S ∈ base, ∃ t, runSet δ {q0} w = runSet δ S (List.replicate t c) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨{q0}, Finset.mem_insert_self _ _, 0, rfl⟩
    | append_singleton w a ih =>
      by_cases ha : a = c
      · subst ha
        obtain ⟨S, hS, t, e⟩ := ih
        refine ⟨S, hS, t + 1, ?_⟩
        rw [runSet_append, e, ← runSet_append, ← List.replicate_succ']
      · have hna : a = !c := by cases a <;> cases c <;> simp_all
        refine ⟨runSet δ {q0} (w ++ [a]), Finset.mem_insert_of_mem (Finset.mem_powerset.2 ?_),
          0, rfl⟩
        rw [← hna]; exact runSet_subset_class δ lab hlab {q0} w a
  refine ⟨base.biUnion T, ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ U (fun S _ => hTc S)).trans ?_
    rw [smul_eq_mul]
    apply Nat.mul_le_mul_right
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_powerset]; omega
  · intro w
    obtain ⟨S, hS, t, e⟩ := hinv w
    rw [e]; exact Finset.mem_biUnion.2 ⟨S, hS, hT S t⟩

/-- Counting sets along an eventually monotone periodic trajectory (the counting step of
Lemma 3): if `X (k + P) ⊇ X k` for all `k ≥ K`, then `X` takes at most `K + P (|Q| + 1)`
values. -/
theorem exists_traj_family (X : ℕ → Finset Q) (K P : ℕ) (hP : 0 < P)
    (hper : ∀ k, K ≤ k → X k ⊆ X (k + P)) :
    ∃ T : Finset (Finset Q), T.card ≤ K + P * (Fintype.card Q + 1) ∧ ∀ k, X k ∈ T := by
  classical
  have hmono : ∀ r j j', j ≤ j' → X (K + r + P * j) ⊆ X (K + r + P * j') := by
    intro r j j' hjj
    induction j' with
    | zero => rw [Nat.le_zero.1 hjj]
    | succ j' ih =>
      rcases Nat.lt_or_ge j (j' + 1) with h | h
      · refine (ih (by omega)).trans ?_
        have := hper (K + r + P * j') (by omega)
        rwa [show K + r + P * j' + P = K + r + P * (j' + 1) by ring] at this
      · rw [show j = j' + 1 by omega]
  set chain : ℕ → Finset (Finset Q) := fun r =>
    Finset.univ.filter (fun Y => ∃ j, X (K + r + P * j) = Y)
  have hchain : ∀ r, (chain r).card ≤ Fintype.card Q + 1 := by
    intro r
    have : (chain r).card ≤ (Finset.range (Fintype.card Q + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun Y => Y.card) (fun Y _ => ?_) ?_
      · simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Finset.card_le_univ Y)
      · intro Y hY Y' hY' e
        simp only [chain, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hY hY'
        obtain ⟨j, rfl⟩ := hY
        obtain ⟨j', rfl⟩ := hY'
        rcases le_total j j' with h | h
        · exact Finset.eq_of_subset_of_card_le (hmono r j j' h) (le_of_eq e.symm)
        · exact (Finset.eq_of_subset_of_card_le (hmono r j' j h) (le_of_eq e)).symm
    simpa using this
  refine ⟨(Finset.range K).image X ∪ (Finset.range P).biUnion chain, ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 : ((Finset.range K).image X).card ≤ K :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.range P).biUnion chain).card ≤ P * (Fintype.card Q + 1) := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun r _ => hchain r)).trans ?_
      simp
    omega
  · intro k
    rcases Nat.lt_or_ge k K with hk | hk
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨(k - K) % P, Finset.mem_range.2 (Nat.mod_lt _ hP), ?_⟩)
      simp only [chain, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(k - K) / P, ?_⟩
      congr 1
      have := Nat.mod_add_div (k - K) P
      omega

/-- Balancing (proof of Theorem 1): if the unary count is at most `4 ^ d` and `n₀ ≤ n₁`, the
smaller of the two reachable-subset bounds `A = 1 + 2^{n₀} + 2^{n₁}` and
`B = (1 + 2^{n₀}) U` satisfies `min(A, B)² ≤ 9 · 2 ^ (n₀ + n₁ + 2 d)`. -/
theorem balance_sq (n0 n1 d U : ℕ) (hU : U ≤ 4 ^ d) (h01 : n0 ≤ n1) :
    (min (1 + 2 ^ n0 + 2 ^ n1) ((1 + 2 ^ n0) * U)) ^ 2 ≤ 9 * 2 ^ (n0 + n1 + 2 * d) := by
  have p0 : 1 ≤ 2 ^ n0 := Nat.one_le_two_pow
  have p01 : 2 ^ n0 ≤ 2 ^ n1 := Nat.pow_le_pow_right (by norm_num) h01
  rcases le_or_gt n1 (n0 + 2 * d) with h | h
  · have hA : 1 + 2 ^ n0 + 2 ^ n1 ≤ 3 * 2 ^ n1 := by
      have : 1 ≤ 2 ^ n1 := Nat.one_le_two_pow
      omega
    have hp : 2 ^ n1 * 2 ^ n1 ≤ 2 ^ (n0 + n1 + 2 * d) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (min (1 + 2 ^ n0 + 2 ^ n1) ((1 + 2 ^ n0) * U)) ^ 2
        ≤ (3 * 2 ^ n1) ^ 2 := Nat.pow_le_pow_left ((min_le_left _ _).trans hA) 2
      _ = 9 * (2 ^ n1 * 2 ^ n1) := by ring
      _ ≤ 9 * 2 ^ (n0 + n1 + 2 * d) := Nat.mul_le_mul_left _ hp
  · have hB : (1 + 2 ^ n0) * U ≤ 2 * 2 ^ n0 * 4 ^ d :=
      Nat.mul_le_mul (by omega) hU
    have hp : (2 ^ n0 * 4 ^ d) * (2 ^ n0 * 4 ^ d) ≤ 2 ^ (n0 + n1 + 2 * d) := by
      have : (4 : ℕ) ^ d = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
      rw [this, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (min (1 + 2 ^ n0 + 2 ^ n1) ((1 + 2 ^ n0) * U)) ^ 2
        ≤ (2 * 2 ^ n0 * 4 ^ d) ^ 2 := Nat.pow_le_pow_left ((min_le_right _ _).trans hB) 2
      _ = 4 * ((2 ^ n0 * 4 ^ d) * (2 ^ n0 * 4 ^ d)) := by ring
      _ ≤ 9 * 2 ^ (n0 + n1 + 2 * d) := by nlinarith

/-- Upper bound for a partitioned NFA (Theorem 1 modulo the Glushkov construction and the
periodicity part of Lemma 3): if every unary `c`-trajectory satisfies
`X (k + P) ⊇ X k` for `k ≥ K`, with `K + P (|Q_c| + 1) + 1 ≤ 4 ^ d`, `|Q_{¬c}| ≤ |Q_c|`, and the
states are `{q₀} ⊔ Q_0 ⊔ Q_1`, then a rejected word exists with `|w|² < 9 · 2 ^ (n + 2 d)`
where `n = |Q_0| + |Q_1|`. -/
theorem short_reject_sq (δ : Bool → Q → Finset Q) (lab : Q → Option Bool)
    (hlab : ∀ a q p, p ∈ δ a q → lab p = some a) (q0 : Q)
    (c : Bool) (K P d : ℕ) (hP : 0 < P)
    (hper : ∀ S : Finset Q, ∀ k, K ≤ k →
      runSet δ S (List.replicate k c) ⊆ runSet δ S (List.replicate (k + P) c))
    (hd : K + P * ((Finset.univ.filter (fun q => lab q = some c)).card + 1) + 1 ≤ 4 ^ d)
    (hcls : (Finset.univ.filter (fun q => lab q = some (!c))).card ≤
      (Finset.univ.filter (fun q => lab q = some c)).card)
    (acc : Finset Q → Prop) (w : List Bool) (hw : ¬ acc (runSet δ {q0} w)) :
    ∃ w' : List Bool, ¬ acc (runSet δ {q0} w') ∧
      w'.length ^ 2 < 9 * 2 ^ ((Finset.univ.filter (fun q => lab q = some false)).card +
        (Finset.univ.filter (fun q => lab q = some true)).card + 2 * d) := by
  classical
  set n1 := (Finset.univ.filter (fun q => lab q = some c)).card with hn1
  set n0 := (Finset.univ.filter (fun q => lab q = some (!c))).card with hn0
  -- unary trajectories of `c` stay in `{q₀} ∪ Q_c` after one step; count them on `Q`
  -- through the counting lemma applied to the trajectory restricted to `Q_c`
  have hU : ∀ S : Finset Q, ∃ T : Finset (Finset Q), T.card ≤ K + P * (n1 + 1) + 1 ∧
      ∀ t, runSet δ S (List.replicate t c) ∈ T := by
    intro S
    -- trajectory after the first step, viewed inside the subtype `Q_c`
    set X : ℕ → Finset Q := fun k => runSet δ S (List.replicate (k + 1) c)
    have hX : ∀ k, X k ⊆ Finset.univ.filter (fun q => lab q = some c) := by
      intro k
      have := runSet_subset_class δ lab hlab S (List.replicate k c) c
      simpa [X, List.replicate_succ'] using this
    set Y : ℕ → Finset {q // lab q = some c} := fun k => (X k).subtype (fun q => lab q = some c)
    have hY : ∀ k, K ≤ k → Y k ⊆ Y (k + P) := by
      intro k hk
      have := hper S (k + 1) (by omega)
      intro y hy
      simp only [Y, Finset.mem_subtype] at hy ⊢
      have := this hy
      simpa [X, show k + 1 + P = k + P + 1 by ring] using this
    obtain ⟨T, hTc, hT⟩ := exists_traj_family Y K P hP hY
    have hcardQ : Fintype.card {q // lab q = some c} = n1 := by
      rw [Fintype.card_subtype]
    refine ⟨insert S (T.image (fun Z => Z.map (Function.Embedding.subtype _))), ?_, ?_⟩
    · refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_image_le (s := T) (f := fun Z => Z.map (Function.Embedding.subtype _))
      rw [hcardQ] at hTc
      omega
    · intro t
      rcases t with _ | t
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨Y t, hT t, ?_⟩)
        ext q
        simp only [Y, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hq
          have hl := hX t hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          exact ⟨⟨q, hl⟩, hq, rfl⟩
  obtain ⟨R1, hR1c, hR1⟩ := exists_reach_family_trivial δ lab hlab q0
  obtain ⟨R2, hR2c, hR2⟩ := exists_reach_family_unary δ lab hlab q0 c _ hU
  obtain ⟨w1, hw1, hl1⟩ := exists_short_reject δ {q0} acc R1 hR1 _ w rfl hw
  obtain ⟨w2, hw2, hl2⟩ := exists_short_reject δ {q0} acc R2 hR2 _ w rfl hw
  have hsum : (Finset.univ.filter (fun q => lab q = some false)).card +
      (Finset.univ.filter (fun q => lab q = some true)).card = n0 + n1 := by
    cases c <;> simp [n0, n1, add_comm]
  have hA : 1 + 2 ^ (Finset.univ.filter (fun q => lab q = some false)).card +
      2 ^ (Finset.univ.filter (fun q => lab q = some true)).card = 1 + 2 ^ n0 + 2 ^ n1 := by
    cases c
    · simp only [n0, n1, Bool.not_false]; omega
    · simp only [n0, n1, Bool.not_true]
  have hbal := balance_sq n0 n1 d (K + P * (n1 + 1) + 1) hd hcls
  -- pick the shorter of the two witnesses
  have hmin : ∃ w' : List Bool, ¬ acc (runSet δ {q0} w') ∧
      w'.length < min (1 + 2 ^ n0 + 2 ^ n1) ((1 + 2 ^ n0) * (K + P * (n1 + 1) + 1)) := by
    rcases le_total (1 + 2 ^ n0 + 2 ^ n1) ((1 + 2 ^ n0) * (K + P * (n1 + 1) + 1)) with h | h
    · exact ⟨w1, hw1, by rw [min_eq_left h]; rw [hA] at hR1c; omega⟩
    · rw [← hn0] at hR2c
      exact ⟨w2, hw2, by rw [min_eq_right h]; omega⟩
  obtain ⟨w', hw', hlen⟩ := hmin
  refine ⟨w', hw', ?_⟩
  rw [hsum]
  have : w'.length ^ 2 < (min (1 + 2 ^ n0 + 2 ^ n1)
      ((1 + 2 ^ n0) * (K + P * (n1 + 1) + 1))) ^ 2 := Nat.pow_lt_pow_left hlen (by norm_num)
  omega

end UpperBound

end EllulShallitLssnsExponent
