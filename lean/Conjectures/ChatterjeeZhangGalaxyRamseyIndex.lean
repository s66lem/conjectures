import Mathlib

/-!
# Ascending Ramsey indexes of 2-galaxies

For `1 ≤ x ≤ y`, `m = x + y`, `T k ≤ m < T (k + 1)` with `T k = k(k+1)/2` and `k ≥ 4`,
`AR(S_x + S_y) = k - 1` if `m = T k` and `x ≤ k - 2`, and `AR(S_x + S_y) = k` otherwise.

References: R. Chatterjee, P. Zhang, J. Combin. Math. Combin. Comput. 129 (2026) 3–16,
Conjecture 4.1; Electron. J. Math. 10 (2025) 1–10, Conjectures 4.1, 4.2 and Question 4.1.

The proof passes through an exact capacity model (`hasRamseyChain_twoGalaxy_iff`). Finite
tables are checked by `decide +kernel` on structurally recursive Boolean searches whose
soundness is proved (`back_sound`, `packB_iff`).
-/


namespace ChatterjeeZhangGalaxyRamseyIndex

open Finset

/-! ## Triangular numbers -/

/-- `T k = k(k+1)/2`. -/
def T (k : ℕ) : ℕ := k * (k + 1) / 2

theorem two_mul_T (k : ℕ) : 2 * T k = k * (k + 1) := by
  unfold T
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

theorem T_succ (k : ℕ) : T (k + 1) = T k + (k + 1) := by
  have h1 := two_mul_T (k + 1)
  have h2 := two_mul_T k
  have e : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

theorem T_ge (c k : ℕ) (h : c ≤ k) : c * (k + 1) ≤ 2 * T k := by
  rw [two_mul_T]; exact Nat.mul_le_mul_right _ h

theorem le_T (n : ℕ) : n ≤ T n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => rw [T_succ]; omega

theorem T_mono {m n : ℕ} (h : m ≤ n) : T m ≤ T n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h' | h'
    · have := ih (by omega); rw [T_succ]; omega
    · rw [show m = n + 1 by omega]

/-! ## Capacity model -/

/-- A level `S_p (at u) + S_q (at v)` in colour `col` (`true` = red). -/
structure Level where
  col : Bool
  p : ℕ
  q : ℕ

namespace Level

/-- Loads on the four (centre, colour) classes. -/
def ru (l : Level) : ℕ := if l.col then l.p else 0
def bu (l : Level) : ℕ := if l.col then 0 else l.p
def rv (l : Level) : ℕ := if l.col then l.q else 0
def bv (l : Level) : ℕ := if l.col then 0 else l.q

theorem load_sum (l : Level) : l.ru + l.bu + l.rv + l.bv = l.p + l.q := by
  rcases l with ⟨_ | _, p, q⟩ <;> simp [ru, bu, rv, bv]

/-- Colour swap. -/
def swc (l : Level) : Level := ⟨!l.col, l.p, l.q⟩
/-- Centre swap. -/
def swv (l : Level) : Level := ⟨l.col, l.q, l.p⟩

theorem swc_ru (l : Level) : l.swc.ru = l.bu := by rcases l with ⟨_ | _, p, q⟩ <;> rfl
theorem swc_bu (l : Level) : l.swc.bu = l.ru := by rcases l with ⟨_ | _, p, q⟩ <;> rfl
theorem swc_rv (l : Level) : l.swc.rv = l.bv := by rcases l with ⟨_ | _, p, q⟩ <;> rfl
theorem swc_bv (l : Level) : l.swc.bv = l.rv := by rcases l with ⟨_ | _, p, q⟩ <;> rfl
theorem swv_ru (l : Level) : l.swv.ru = l.rv := by rcases l with ⟨_ | _, p, q⟩ <;> rfl
theorem swv_bu (l : Level) : l.swv.bu = l.bv := by rcases l with ⟨_ | _, p, q⟩ <;> rfl
theorem swv_rv (l : Level) : l.swv.rv = l.ru := by rcases l with ⟨_ | _, p, q⟩ <;> rfl
theorem swv_bv (l : Level) : l.swv.bv = l.bu := by rcases l with ⟨_ | _, p, q⟩ <;> rfl

end Level

/-- Sorted containment: `S_p + S_q` embeds in `S_r + S_s`. -/
def ShapeLE (l l' : Level) : Prop :=
  max l.p l.q ≤ max l'.p l'.q ∧ min l.p l.q ≤ min l'.p l'.q

macro "shp" : tactic => `(tactic| (unfold ShapeLE; (try dsimp only); omega))

/-- `Reach n l A B C D`: a valid level sequence of length `n` ending in `l` with loads
`A, B, C, D` on red-u, blue-u, red-v, blue-v. -/
inductive Reach : ℕ → Level → ℕ → ℕ → ℕ → ℕ → Prop
  | zero (b : Bool) : Reach 0 ⟨b, 0, 0⟩ 0 0 0 0
  | step {n : ℕ} {l : Level} {A B C D : ℕ} (l' : Level) :
      Reach n l A B C D → l'.p + l'.q = n + 1 → ShapeLE l l' →
      Reach (n + 1) l' (A + l'.ru) (B + l'.bu) (C + l'.rv) (D + l'.bv)

namespace Reach

variable {n : ℕ} {l : Level} {A B C D : ℕ}

theorem step' (l' : Level) {A' B' C' D' : ℕ} (h : Reach n l A B C D)
    (hpq : l'.p + l'.q = n + 1) (hs : ShapeLE l l') (hA : A' = A + l'.ru)
    (hB : B' = B + l'.bu) (hC : C' = C + l'.rv) (hD : D' = D + l'.bv) :
    Reach (n + 1) l' A' B' C' D' := by
  subst hA hB hC hD; exact Reach.step l' h hpq hs

theorem red' {A' C' : ℕ} (h : Reach n l A B C D) (p q : ℕ) (hpq : p + q = n + 1)
    (hs : ShapeLE l ⟨true, p, q⟩) (hA : A' = A + p) (hC : C' = C + q) :
    Reach (n + 1) ⟨true, p, q⟩ A' B C' D := by
  subst hA hC; exact h.step' _ hpq hs rfl rfl rfl rfl

theorem blue' {B' D' : ℕ} (h : Reach n l A B C D) (p q : ℕ) (hpq : p + q = n + 1)
    (hs : ShapeLE l ⟨false, p, q⟩) (hB : B' = B + p) (hD : D' = D + q) :
    Reach (n + 1) ⟨false, p, q⟩ A B' C D' := by
  subst hB hD; exact h.step' _ hpq hs rfl rfl rfl rfl

theorem pq (h : Reach n l A B C D) : l.p + l.q = n := by
  cases h with
  | zero => rfl
  | step _ _ hpq _ => exact hpq

theorem total (h : Reach n l A B C D) : A + B + C + D = T n := by
  induction h with
  | zero => simp [T]
  | @step n l A B C D l' _ _ _ ih =>
    have h1 := l'.load_sum
    have h2 := T_succ n
    have h3 : l'.p + l'.q = n + 1 := by assumption
    omega

theorem swapCol (h : Reach n l A B C D) : Reach n l.swc B A D C := by
  induction h with
  | zero b => exact Reach.zero _
  | @step n l A B C D l' _ hpq hs ih =>
    exact ih.step' l'.swc hpq hs (by rw [Level.swc_ru]) (by rw [Level.swc_bu])
      (by rw [Level.swc_rv]) (by rw [Level.swc_bv])

theorem swapCtr (h : Reach n l A B C D) : Reach n l.swv C D A B := by
  induction h with
  | zero b => exact Reach.zero _
  | @step n l A B C D l' _ hpq hs ih =>
    refine ih.step' l'.swv (by simp only [Level.swv]; omega) ?_ (by rw [Level.swv_ru])
      (by rw [Level.swv_bu]) (by rw [Level.swv_rv]) (by rw [Level.swv_bv])
    unfold ShapeLE at hs ⊢; simp only [Level.swv]; omega

end Reach

/-- Existence of a valid level sequence of length `ℓ` within capacities `a, b, c, d`. -/
def MChain (a b c d ℓ : ℕ) : Prop :=
  ∃ l A B C D, Reach ℓ l A B C D ∧ A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ D ≤ d

namespace MChain

variable {a b c d ℓ : ℕ}

theorem swapCol (h : MChain a b c d ℓ) : MChain b a d c ℓ := by
  obtain ⟨l, A, B, C, D, hr, h1, h2, h3, h4⟩ := h
  exact ⟨_, _, _, _, _, hr.swapCol, h2, h1, h4, h3⟩

theorem swapCtr (h : MChain a b c d ℓ) : MChain c d a b ℓ := by
  obtain ⟨l, A, B, C, D, hr, h1, h2, h3, h4⟩ := h
  exact ⟨_, _, _, _, _, hr.swapCtr, h3, h4, h1, h2⟩

theorem mirror (h : MChain a b c d ℓ) : MChain d c b a ℓ := h.swapCol.swapCtr

theorem mono {a' b' c' d' : ℕ} (h : MChain a b c d ℓ) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (hd : d ≤ d') : MChain a' b' c' d' ℓ := by
  obtain ⟨l, A, B, C, D, hr, h1, h2, h3, h4⟩ := h
  exact ⟨l, A, B, C, D, hr, by omega, by omega, by omega, by omega⟩

theorem upper (h : MChain a b c d ℓ) : T ℓ ≤ a + b + c + d := by
  obtain ⟨l, A, B, C, D, hr, h1, h2, h3, h4⟩ := h
  have := hr.total; omega

end MChain

/-- Exact function form of the capacity model. -/
def FunChain (a b c d ℓ : ℕ) (f : ℕ → Level) : Prop :=
  (∀ i, 1 ≤ i → i ≤ ℓ → (f i).p + (f i).q = i) ∧
  (∀ i, 1 ≤ i → i < ℓ → ShapeLE (f i) (f (i + 1))) ∧
  (∑ i ∈ Icc 1 ℓ, (f i).ru) ≤ a ∧ (∑ i ∈ Icc 1 ℓ, (f i).bu) ≤ b ∧
  (∑ i ∈ Icc 1 ℓ, (f i).rv) ≤ c ∧ (∑ i ∈ Icc 1 ℓ, (f i).bv) ≤ d

/-- The capacity model: some level sequence `(col_i, p_i, q_i)`, `1 ≤ i ≤ ℓ`, with
`p_i + q_i = i`, sorted containment, and loads within the capacities. -/
def CapacityChain (a b c d ℓ : ℕ) : Prop := ∃ f, FunChain a b c d ℓ f

theorem sum_upd (f : ℕ → Level) (l' : Level) (n : ℕ) (g : Level → ℕ) :
    ∑ i ∈ Icc 1 (n + 1), g (if i = n + 1 then l' else f i) = ∑ i ∈ Icc 1 n, g (f i) + g l' := by
  rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega), if_pos (rfl : n + 1 = n + 1)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [if_neg (show i ≠ n + 1 by omega)]

theorem Icc_one_zero : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)

theorem Reach.toFun {n : ℕ} {l : Level} {A B C D : ℕ} (h : Reach n l A B C D) :
    ∃ f : ℕ → Level, (∀ i, 1 ≤ i → i ≤ n → (f i).p + (f i).q = i) ∧
      (∀ i, 1 ≤ i → i < n → ShapeLE (f i) (f (i + 1))) ∧ (1 ≤ n → f n = l) ∧
      (∑ i ∈ Icc 1 n, (f i).ru) = A ∧ (∑ i ∈ Icc 1 n, (f i).bu) = B ∧
      (∑ i ∈ Icc 1 n, (f i).rv) = C ∧ (∑ i ∈ Icc 1 n, (f i).bv) = D := by
  induction h with
  | zero b =>
    exact ⟨fun _ => ⟨b, 0, 0⟩, fun i h1 h2 => by omega, fun i h1 h2 => by omega,
      fun h => by omega, by simp, by simp, by simp, by simp⟩
  | @step n l A B C D l' _ hpq hs ih =>
    obtain ⟨f, h1, h2, h3, h4, h5, h6, h7⟩ := ih
    refine ⟨fun i => if i = n + 1 then l' else f i, ?_, ?_, fun _ => if_pos rfl,
      (sum_upd f l' n Level.ru).trans (by rw [h4]), (sum_upd f l' n Level.bu).trans (by rw [h5]),
      (sum_upd f l' n Level.rv).trans (by rw [h6]), (sum_upd f l' n Level.bv).trans (by rw [h7])⟩
    · intro i hi1 hi2
      dsimp only
      by_cases hi : i = n + 1
      · rw [if_pos hi, hpq, hi]
      · rw [if_neg hi]; exact h1 i hi1 (by omega)
    · intro i hi1 hi2
      dsimp only
      by_cases hi : i = n
      · rw [if_neg (show ¬ (i = n + 1) by omega), if_pos (show i + 1 = n + 1 by omega), hi,
          h3 (by omega)]
        exact hs
      · rw [if_neg (show ¬ (i = n + 1) by omega), if_neg (show ¬ (i + 1 = n + 1) by omega)]
        exact h2 i hi1 (by omega)

theorem Reach.ofFun (f : ℕ → Level) (ℓ : ℕ) (h1 : ∀ i, 1 ≤ i → i ≤ ℓ → (f i).p + (f i).q = i)
    (h2 : ∀ i, 1 ≤ i → i < ℓ → ShapeLE (f i) (f (i + 1))) :
    ∀ n, n ≤ ℓ → Reach n (if n = 0 then ⟨true, 0, 0⟩ else f n) (∑ i ∈ Icc 1 n, (f i).ru)
      (∑ i ∈ Icc 1 n, (f i).bu) (∑ i ∈ Icc 1 n, (f i).rv) (∑ i ∈ Icc 1 n, (f i).bv) := by
  intro n
  induction n with
  | zero => intro _; simpa [Icc_one_zero] using Reach.zero true
  | succ n ih =>
    intro hn
    rw [if_neg (show n + 1 ≠ 0 by omega)]
    refine (ih (by omega)).step' (f (n + 1)) (h1 _ (by omega) hn) ?_
      (Finset.sum_Icc_succ_top (by omega) _) (Finset.sum_Icc_succ_top (by omega) _)
      (Finset.sum_Icc_succ_top (by omega) _) (Finset.sum_Icc_succ_top (by omega) _)
    by_cases h0 : n = 0
    · rw [if_pos h0]; unfold ShapeLE; simp
    · rw [if_neg h0]; exact h2 n (by omega) (by omega)

theorem capacityChain_iff_mchain (a b c d ℓ : ℕ) : CapacityChain a b c d ℓ ↔ MChain a b c d ℓ := by
  constructor
  · rintro ⟨f, h1, h2, h3, h4, h5, h6⟩
    exact ⟨_, _, _, _, _, Reach.ofFun f ℓ h1 h2 ℓ le_rfl, h3, h4, h5, h6⟩
  · rintro ⟨l, A, B, C, D, hr, ha, hb, hc, hd⟩
    obtain ⟨f, h1, h2, -, h4, h5, h6, h7⟩ := hr.toFun
    exact ⟨f, h1, h2, by omega, by omega, by omega, by omega⟩

/-! ## Symmetry reductions -/

theorem sym_max {Q : ℕ → ℕ → ℕ → ℕ → Prop} (hQ1 : ∀ a b c d, Q a b c d → Q b a d c)
    (hQ2 : ∀ a b c d, Q a b c d → Q c d a b)
    (h : ∀ a b c d, b ≤ a → c ≤ a → d ≤ a → Q a b c d) : ∀ a b c d, Q a b c d := by
  intro a b c d
  by_cases ha : b ≤ a ∧ c ≤ a ∧ d ≤ a
  · exact h a b c d ha.1 ha.2.1 ha.2.2
  by_cases hb : a ≤ b ∧ c ≤ b ∧ d ≤ b
  · exact hQ1 _ _ _ _ (h b a d c hb.1 hb.2.2 hb.2.1)
  by_cases hc : a ≤ c ∧ b ≤ c ∧ d ≤ c
  · exact hQ2 _ _ _ _ (h c d a b hc.2.2 hc.1 hc.2.1)
  have hd : a ≤ d ∧ b ≤ d ∧ c ≤ d := by omega
  exact hQ2 _ _ _ _ (hQ1 _ _ _ _ (h d c b a hd.2.2 hd.2.1 hd.1))

theorem sort4 {P : ℕ → ℕ → ℕ → ℕ → Prop} (h12 : ∀ a b c d, P a b c d → P b a c d)
    (h23 : ∀ a b c d, P a b c d → P a c b d) (h34 : ∀ a b c d, P a b c d → P a b d c)
    (hs : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → P a b c d) : ∀ a b c d, P a b c d := by
  have s1 : ∀ a b c d, b ≤ c → c ≤ d → P a b c d := by
    intro a b c d hbc hcd
    rcases le_or_gt a b with h | h
    · exact hs a b c d h hbc hcd
    rcases le_or_gt a c with h' | h'
    · exact h12 _ _ _ _ (hs b a c d h.le h' hcd)
    rcases le_or_gt a d with h'' | h''
    · exact h12 _ _ _ _ (h23 _ _ _ _ (hs b c a d hbc h'.le h''))
    · exact h12 _ _ _ _ (h23 _ _ _ _ (h34 _ _ _ _ (hs b c d a hbc hcd h''.le)))
  have s2 : ∀ a b c d, c ≤ d → P a b c d := by
    intro a b c d hcd
    rcases le_or_gt b c with h | h
    · exact s1 a b c d h hcd
    rcases le_or_gt b d with h' | h'
    · exact h23 _ _ _ _ (s1 a c b d h.le h')
    · exact h23 _ _ _ _ (h34 _ _ _ _ (s1 a c d b hcd h'.le))
  intro a b c d
  rcases le_or_gt c d with h | h
  · exact s2 a b c d h
  · exact h34 _ _ _ _ (s2 a b d c h.le)

/-! ## Star packings -/

/-- `StarP n a b c d`: the items `1, …, n` pack into bins of capacities `a, b, c, d`. -/
def StarP : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, _, _ => True
  | s + 1, a, b, c, d =>
    (s + 1 ≤ a ∧ StarP s (a - (s + 1)) b c d) ∨ (s + 1 ≤ b ∧ StarP s a (b - (s + 1)) c d) ∨
    (s + 1 ≤ c ∧ StarP s a b (c - (s + 1)) d) ∨ (s + 1 ≤ d ∧ StarP s a b c (d - (s + 1)))

theorem StarP_succ (s a b c d : ℕ) : StarP (s + 1) a b c d ↔
    ((s + 1 ≤ a ∧ StarP s (a - (s + 1)) b c d) ∨ (s + 1 ≤ b ∧ StarP s a (b - (s + 1)) c d) ∨
    (s + 1 ≤ c ∧ StarP s a b (c - (s + 1)) d) ∨ (s + 1 ≤ d ∧ StarP s a b c (d - (s + 1)))) :=
  Iff.rfl

/-- Boolean search for `StarP`. -/
def packB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | s + 1, a, b, c, d =>
    (decide (s + 1 ≤ a) && packB s (a - (s + 1)) b c d) ||
    (decide (s + 1 ≤ b) && packB s a (b - (s + 1)) c d) ||
    (decide (s + 1 ≤ c) && packB s a b (c - (s + 1)) d) ||
    (decide (s + 1 ≤ d) && packB s a b c (d - (s + 1)))

theorem packB_iff : ∀ s a b c d, packB s a b c d = true ↔ StarP s a b c d
  | 0, _, _, _, _ => by simp [packB, StarP]
  | s + 1, a, b, c, d => by
    rw [StarP_succ]
    simp only [packB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, packB_iff s]
    tauto

namespace StarP

theorem swap12 : ∀ s a b c d, StarP s a b c d ↔ StarP s b a c d
  | 0, _, _, _, _ => Iff.rfl
  | s + 1, a, b, c, d => by
    rw [StarP_succ, StarP_succ, swap12 s (a - (s + 1)) b c d, swap12 s a (b - (s + 1)) c d,
      swap12 s a b (c - (s + 1)) d, swap12 s a b c (d - (s + 1))]
    tauto

theorem swap23 : ∀ s a b c d, StarP s a b c d ↔ StarP s a c b d
  | 0, _, _, _, _ => Iff.rfl
  | s + 1, a, b, c, d => by
    rw [StarP_succ, StarP_succ, swap23 s (a - (s + 1)) b c d, swap23 s a (b - (s + 1)) c d,
      swap23 s a b (c - (s + 1)) d, swap23 s a b c (d - (s + 1))]
    tauto

theorem swap34 : ∀ s a b c d, StarP s a b c d ↔ StarP s a b d c
  | 0, _, _, _, _ => Iff.rfl
  | s + 1, a, b, c, d => by
    rw [StarP_succ, StarP_succ, swap34 s (a - (s + 1)) b c d, swap34 s a (b - (s + 1)) c d,
      swap34 s a b (c - (s + 1)) d, swap34 s a b c (d - (s + 1))]
    tauto

theorem mono : ∀ s a b c d a' b' c' d', StarP s a b c d → a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' →
    StarP s a' b' c' d'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | s + 1, a, b, c, d, a', b', c', d', h, ha, hb, hc, hd => by
    rw [StarP_succ] at h ⊢
    rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
    · exact Or.inl ⟨by omega, mono s _ _ _ _ _ _ _ _ h (by omega) hb hc hd⟩
    · exact Or.inr (Or.inl ⟨by omega, mono s _ _ _ _ _ _ _ _ h ha (by omega) hc hd⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, mono s _ _ _ _ _ _ _ _ h ha hb (by omega) hd⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, mono s _ _ _ _ _ _ _ _ h ha hb hc (by omega)⟩))

/-- A packing gives a star chain. -/
theorem reach : ∀ s a b c d, StarP s a b c d →
    ∃ l A B C D, Reach s l A B C D ∧ min l.p l.q = 0 ∧ A ≤ a ∧ B ≤ b ∧ C ≤ c ∧ D ≤ d
  | 0, _, _, _, _, _ =>
    ⟨_, 0, 0, 0, 0, Reach.zero true, by simp, by omega, by omega, by omega, by omega⟩
  | s + 1, a, b, c, d, h => by
    rw [StarP_succ] at h
    rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
    · obtain ⟨l, A, B, C, D, hr, hl, ha, hb, hc, hd⟩ := reach s _ _ _ _ h
      have := hr.pq
      exact ⟨_, _, _, _, _, hr.red' (s + 1) 0 (by omega) (by shp) rfl rfl, by simp, by omega,
        hb, by omega, hd⟩
    · obtain ⟨l, A, B, C, D, hr, hl, ha, hb, hc, hd⟩ := reach s _ _ _ _ h
      have := hr.pq
      exact ⟨_, _, _, _, _, hr.blue' (s + 1) 0 (by omega) (by shp) rfl rfl, by simp, ha,
        by omega, hc, by omega⟩
    · obtain ⟨l, A, B, C, D, hr, hl, ha, hb, hc, hd⟩ := reach s _ _ _ _ h
      have := hr.pq
      exact ⟨_, _, _, _, _, hr.red' 0 (s + 1) (by omega) (by shp) rfl rfl, by simp, by omega,
        hb, by omega, hd⟩
    · obtain ⟨l, A, B, C, D, hr, hl, ha, hb, hc, hd⟩ := reach s _ _ _ _ h
      have := hr.pq
      exact ⟨_, _, _, _, _, hr.blue' 0 (s + 1) (by omega) (by shp) rfl rfl, by simp, ha,
        by omega, hc, by omega⟩

theorem mchain {s a b c d : ℕ} (h : StarP s a b c d) : MChain a b c d s := by
  obtain ⟨l, A, B, C, D, hr, -, h1, h2, h3, h4⟩ := reach s a b c d h
  exact ⟨l, A, B, C, D, hr, h1, h2, h3, h4⟩

/-- With three bins of capacity at most 4, items `5, …, n` all go to the fourth bin. -/
theorem descent {a b c : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    ∀ n, 4 ≤ n → ∀ d, StarP n a b c d → T n - T 4 ≤ d ∧ StarP 4 a b c (d - (T n - T 4)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro d h; simpa using h
  | succ n hn ih =>
    intro d h
    rw [StarP_succ] at h
    have h1 := T_succ n
    have h2 := T_mono hn
    rcases h with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, h⟩
    · omega
    · omega
    · omega
    · obtain ⟨h3, h4⟩ := ih _ h
      have e : d - (n + 1) - (T n - T 4) = d - (T (n + 1) - T 4) := by omega
      exact ⟨by omega, by rw [← e]; exact h4⟩

theorem ascent {a b c d : ℕ} (h : StarP 4 a b c d) :
    ∀ n, 4 ≤ n → StarP n a b c (d + (T n - T 4)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n hn ih =>
    rw [StarP_succ]
    have h1 := T_succ n
    have h2 := T_mono hn
    have e : d + (T (n + 1) - T 4) - (n + 1) = d + (T n - T 4) := by omega
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by rw [e]; exact ih⟩))

end StarP

/-! ## Exceptional patterns -/

/-- Three of the four capacities are at most 4. -/
abbrev ThreeSmall (a b c d : ℕ) : Prop :=
  (a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4) ∨ (a ≤ 4 ∧ b ≤ 4 ∧ d ≤ 4) ∨ (a ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4) ∨
    (b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4)

/-- Two of the four capacities equal `t`. -/
abbrev Twin (t a b c d : ℕ) : Prop :=
  (a = t ∧ b = t) ∨ (a = t ∧ c = t) ∨ (a = t ∧ d = t) ∨ (b = t ∧ c = t) ∨ (b = t ∧ d = t) ∨
    (c = t ∧ d = t)

/-- The slack-0 exceptions used in Lemma P0. -/
abbrev Exc0 (a b c d : ℕ) : Prop := ThreeSmall a b c d ∨ Twin 1 a b c d ∨ Twin 2 a b c d

/-- Sorted entries of a triple. -/
abbrev lo3 (p q r : ℕ) : ℕ := min p (min q r)
abbrev hi3 (p q r : ℕ) : ℕ := max p (max q r)
abbrev mid3 (p q r : ℕ) : ℕ := p + q + r - lo3 p q r - hi3 p q r

/-- The sorted triple lies in `E1 = {(1,1,1),(1,2,2),(2,2,2),(2,3,3),(3,3,3),(4,4,4)}`. -/
abbrev E1tri (p q r : ℕ) : Prop :=
  (lo3 p q r = 1 ∧ mid3 p q r = 1 ∧ hi3 p q r = 1) ∨ (lo3 p q r = 1 ∧ mid3 p q r = 2 ∧ hi3 p q r = 2) ∨
  (lo3 p q r = 2 ∧ mid3 p q r = 2 ∧ hi3 p q r = 2) ∨ (lo3 p q r = 2 ∧ mid3 p q r = 3 ∧ hi3 p q r = 3) ∨
  (lo3 p q r = 3 ∧ mid3 p q r = 3 ∧ hi3 p q r = 3) ∨ (lo3 p q r = 4 ∧ mid3 p q r = 4 ∧ hi3 p q r = 4)

/-- The sorted triple lies in `L0 = {(1,3,3),(1,4,4),(2,3,3),(3,3,3),(3,4,4),(4,4,4)}`. -/
abbrev L0tri (p q r : ℕ) : Prop :=
  (lo3 p q r = 1 ∧ mid3 p q r = 3 ∧ hi3 p q r = 3) ∨ (lo3 p q r = 1 ∧ mid3 p q r = 4 ∧ hi3 p q r = 4) ∨
  (lo3 p q r = 2 ∧ mid3 p q r = 3 ∧ hi3 p q r = 3) ∨ (lo3 p q r = 3 ∧ mid3 p q r = 3 ∧ hi3 p q r = 3) ∨
  (lo3 p q r = 3 ∧ mid3 p q r = 4 ∧ hi3 p q r = 4) ∨ (lo3 p q r = 4 ∧ mid3 p q r = 4 ∧ hi3 p q r = 4)

/-- Two entries of a triple equal `t`. -/
abbrev Tw3 (t p q r : ℕ) : Prop := (p = t ∧ q = t) ∨ (p = t ∧ r = t) ∨ (q = t ∧ r = t)

/-- Slack-1 exceptional pattern: the three smallest capacities form an `E1` triple. -/
abbrev E1pat (a b c d : ℕ) : Prop := E1tri a b c ∨ E1tri a b d ∨ E1tri a c d ∨ E1tri b c d

/-- Slack-0 exceptional pattern: two capacities equal 1, or two equal 2, or the three
smallest form an `L0` triple. -/
abbrev E0pat (a b c d : ℕ) : Prop :=
  Twin 1 a b c d ∨ Twin 2 a b c d ∨ L0tri a b c ∨ L0tri a b d ∨ L0tri a c d ∨ L0tri b c d

instance (t a b c d : ℕ) : Decidable (Twin t a b c d) := by unfold Twin; infer_instance
instance (a b c d : ℕ) : Decidable (ThreeSmall a b c d) := by unfold ThreeSmall; infer_instance
instance (a b c d : ℕ) : Decidable (Exc0 a b c d) := by unfold Exc0; infer_instance
instance (p q r : ℕ) : Decidable (E1tri p q r) := by unfold E1tri; infer_instance
instance (p q r : ℕ) : Decidable (L0tri p q r) := by unfold L0tri; infer_instance
instance (t p q r : ℕ) : Decidable (Tw3 t p q r) := by unfold Tw3; infer_instance

/-! ## Kernel-checked finite tables -/

/-- Exhaustive check of `StarP k` on sorted 4-tuples of sum `N` outside `exc`. -/
def checkSorted (k N : ℕ) (exc : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (exc a b c d)] :
    Bool :=
  (List.range (N / 4 + 1)).all fun p1 => (List.range (N / 3 + 1)).all fun p2 =>
    (List.range (N / 2 + 1)).all fun p3 =>
      !(decide (p1 ≤ p2) && decide (p2 ≤ p3) && decide (p1 + p2 + p3 ≤ N) &&
          decide (p3 ≤ N - p1 - p2 - p3)) ||
        decide (exc p1 p2 p3 (N - p1 - p2 - p3)) || packB k p1 p2 p3 (N - p1 - p2 - p3)

theorem checkSorted_sound {k N : ℕ} {exc : ℕ → ℕ → ℕ → ℕ → Prop}
    [∀ a b c d, Decidable (exc a b c d)] (h : checkSorted k N exc = true) (a b c d : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hs : a + b + c + d = N) (he : ¬ exc a b c d) :
    StarP k a b c d := by
  simp only [checkSorted, List.all_eq_true, List.mem_range] at h
  have hd : N - a - b - c = d := by omega
  have := h a (by omega) b (by omega) c (by omega)
  rw [hd] at this
  have e1 : (decide (a ≤ b) && decide (b ≤ c) && decide (a + b + c ≤ N) && decide (c ≤ d)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have e2 : decide (exc a b c d) = false := decide_eq_false he
  rw [e1, e2] at this
  rw [← packB_iff]
  simpa using this

/-- Chain search, top level first: the next lower level must have sorted shape `≤ (B, S)`. -/
def back : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | r + 1, B, S, a, b, c, d =>
    (List.range (r + 2)).any fun u =>
      decide (max u (r + 1 - u) ≤ B) && decide (min u (r + 1 - u) ≤ S) &&
        ((decide (u ≤ a) && decide (r + 1 - u ≤ c) &&
            back r (max u (r + 1 - u)) (min u (r + 1 - u)) (a - u) b (c - (r + 1 - u)) d) ||
         (decide (u ≤ b) && decide (r + 1 - u ≤ d) &&
            back r (max u (r + 1 - u)) (min u (r + 1 - u)) a (b - u) c (d - (r + 1 - u))))

theorem back_sound : ∀ r B S a b c d, back r B S a b c d = true →
    ∃ l A' B' C' D', Reach r l A' B' C' D' ∧ max l.p l.q ≤ B ∧ min l.p l.q ≤ S ∧
      A' ≤ a ∧ B' ≤ b ∧ C' ≤ c ∧ D' ≤ d
  | 0, B, S, a, b, c, d, _ =>
    ⟨⟨true, 0, 0⟩, 0, 0, 0, 0, Reach.zero true, by simp, by simp, by omega, by omega, by omega,
      by omega⟩
  | r + 1, B, S, a, b, c, d, h => by
    simp only [back, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨u, hu, ⟨hB, hS⟩, h⟩ := h
    rcases h with ⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩
    · obtain ⟨l, A', B', C', D', hr, hm, hn, ha, hb, hc, hd⟩ := back_sound r _ _ _ _ _ _ h
      exact ⟨_, _, _, _, _, hr.red' u (r + 1 - u) (by omega) (by shp) rfl rfl, hB, hS,
        by omega, hb, by omega, hd⟩
    · obtain ⟨l, A', B', C', D', hr, hm, hn, ha, hb, hc, hd⟩ := back_sound r _ _ _ _ _ _ h
      exact ⟨_, _, _, _, _, hr.blue' u (r + 1 - u) (by omega) (by shp) rfl rfl, hB, hS,
        ha, by omega, hc, by omega⟩

/-- Exhaustive chain check over 4-tuples of sum `N` satisfying `cond`. -/
def checkAll (k N : ℕ) (cond : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b c d, Decidable (cond a b c d)] :
    Bool :=
  (List.range (N + 1)).all fun a => (List.range (N + 1 - a)).all fun b =>
    (List.range (N + 1 - a - b)).all fun c =>
      !(decide (cond a b c (N - a - b - c))) || back k k k a b c (N - a - b - c)

theorem checkAll_sound {k N : ℕ} {cond : ℕ → ℕ → ℕ → ℕ → Prop}
    [∀ a b c d, Decidable (cond a b c d)] (h : checkAll k N cond = true) (a b c d : ℕ)
    (hs : a + b + c + d = N) (hc : cond a b c d) : MChain a b c d k := by
  simp only [checkAll, List.all_eq_true, List.mem_range] at h
  have hd : N - a - b - c = d := by omega
  have := h a (by omega) b (by omega) c (by omega)
  rw [hd] at this
  rw [decide_eq_true hc] at this
  simp only [Bool.not_true, Bool.false_or] at this
  obtain ⟨l, A, B, C, D, hr, -, -, h1, h2, h3, h4⟩ := back_sound _ _ _ _ _ _ _ this
  exact ⟨l, A, B, C, D, hr, h1, h2, h3, h4⟩

abbrev MaxA (a b c d : ℕ) : Prop := b ≤ a ∧ c ≤ a ∧ d ≤ a
abbrev C1 (a b c d : ℕ) : Prop := MaxA a b c d ∧ True
abbrev C0 (k a b c d : ℕ) : Prop := MaxA a b c d ∧ (k - 1 ≤ a + b ∧ k - 1 ≤ c + d)
abbrev CL0 (k a b c d : ℕ) : Prop :=
  MaxA a b c d ∧ ((k - 1 ≤ a + b ∧ k - 1 ≤ c + d) ∧ ThreeSmall a b c d)

theorem chk_small3 : checkAll 3 (T 3 + 1) C1 = true := by decide +kernel
theorem chk_small4 : checkAll 4 (T 4 + 1) C1 = true ∧ checkAll 4 (T 4) (C0 4) = true := by
  decide +kernel
theorem chk_small5 : checkAll 5 (T 5 + 1) C1 = true ∧ checkAll 5 (T 5) (C0 5) = true := by
  decide +kernel
theorem chk_small6 : checkAll 6 (T 6 + 1) C1 = true ∧ checkAll 6 (T 6) (C0 6) = true := by
  decide +kernel
theorem chk_small7 : checkAll 7 (T 7 + 1) C1 = true ∧ checkAll 7 (T 7) (C0 7) = true := by
  decide +kernel
theorem chk_L0 : checkAll 8 (T 8) (CL0 8) = true ∧ checkAll 9 (T 9) (CL0 9) = true := by
  decide +kernel
theorem chk_pack8 : checkSorted 8 (T 8 + 1) ThreeSmall = true ∧ checkSorted 8 (T 8) Exc0 = true := by
  decide +kernel
theorem chk_pack9 : checkSorted 9 (T 9 + 1) ThreeSmall = true ∧ checkSorted 9 (T 9) Exc0 = true := by
  decide +kernel
theorem chk_pack10 :
    checkSorted 10 (T 10 + 1) ThreeSmall = true ∧ checkSorted 10 (T 10) Exc0 = true := by
  decide +kernel
theorem chk_phase1 : ∀ a, a < 5 → ∀ c, c < 5 → back 4 4 0 a 0 c (11 - a - c) = true := by
  decide +kernel
theorem chk_char1 : ∀ a, a < 5 → ∀ b, b < 5 → ∀ c, c < 5 →
    ((a + b + c ≤ 11 ∧ packB 4 a b c (11 - a - b - c) = true) ↔ ¬ E1tri a b c) := by
  decide +kernel
theorem chk_char0 : ∀ a, a < 5 → ∀ b, b < 5 → ∀ c, c < 5 →
    ((a + b + c ≤ 10 ∧ packB 4 a b c (10 - a - b - c) = true) ↔
      ¬ (Tw3 1 a b c ∨ Tw3 2 a b c ∨ L0tri a b c)) := by
  decide +kernel

/-- From a symmetric-reduced table to all 4-tuples. -/
theorem table_all {k N : ℕ} {extra : ℕ → ℕ → ℕ → ℕ → Prop}
    [∀ a b c d, Decidable (extra a b c d)]
    (hx1 : ∀ a b c d, extra a b c d → extra b a d c) (hx2 : ∀ a b c d, extra a b c d → extra c d a b)
    (h : checkAll k N (fun a b c d => MaxA a b c d ∧ extra a b c d) = true) :
    ∀ a b c d, a + b + c + d = N → extra a b c d → MChain a b c d k := by
  refine sym_max (Q := fun a b c d => a + b + c + d = N → extra a b c d → MChain a b c d k)
    ?_ ?_ ?_
  · intro a b c d hq hs he
    exact (hq (by omega) (hx1 _ _ _ _ he)).swapCol
  · intro a b c d hq hs he
    exact (hq (by omega) (hx2 _ _ _ _ he)).swapCtr
  · intro a b c d h1 h2 h3 hs he
    exact checkAll_sound h a b c d hs ⟨⟨h1, h2, h3⟩, he⟩

theorem small1 (k : ℕ) (hk3 : 3 ≤ k) (hk7 : k ≤ 7) (a b c d : ℕ) (hs : a + b + c + d = T k + 1) :
    MChain a b c d k := by
  have hc : checkAll k (T k + 1) C1 = true := by
    interval_cases k
    · exact chk_small3
    · exact chk_small4.1
    · exact chk_small5.1
    · exact chk_small6.1
    · exact chk_small7.1
  exact table_all (extra := fun _ _ _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) hc a b c d hs trivial

theorem small0 (k : ℕ) (hk4 : 4 ≤ k) (hk7 : k ≤ 7) (a b c d : ℕ) (hs : a + b + c + d = T k)
    (hx : k - 1 ≤ a + b) (hy : k - 1 ≤ c + d) : MChain a b c d k := by
  have hc : checkAll k (T k) (C0 k) = true := by
    interval_cases k
    · exact chk_small4.2
    · exact chk_small5.2
    · exact chk_small6.2
    · exact chk_small7.2
  exact table_all (extra := fun a b c d => k - 1 ≤ a + b ∧ k - 1 ≤ c + d)
    (fun _ _ _ _ h => ⟨by omega, by omega⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩) hc a b c d hs ⟨hx, hy⟩

theorem smallL0 (k : ℕ) (hk : k = 8 ∨ k = 9) (a b c d : ℕ) (hs : a + b + c + d = T k)
    (hx : k - 1 ≤ a + b) (hy : k - 1 ≤ c + d) (ht : ThreeSmall a b c d) : MChain a b c d k := by
  have hc : checkAll k (T k) (CL0 k) = true := by
    rcases hk with rfl | rfl
    · exact chk_L0.1
    · exact chk_L0.2
  exact table_all (extra := fun a b c d => (k - 1 ≤ a + b ∧ k - 1 ≤ c + d) ∧ ThreeSmall a b c d)
    (fun _ _ _ _ h => ⟨⟨by omega, by omega⟩, by simp only [ThreeSmall] at h ⊢; tauto⟩)
    (fun _ _ _ _ h => ⟨⟨h.1.2, h.1.1⟩, by simp only [ThreeSmall] at h ⊢; tauto⟩) hc a b c d hs
    ⟨⟨hx, hy⟩, ht⟩

/-! ## Packing lemmas P (slack 1) and P0 (slack 0) -/

theorem ts12 {a b c d : ℕ} (h : ThreeSmall b a c d) : ThreeSmall a b c d := by
  simp only [ThreeSmall] at h ⊢; tauto
theorem ts23 {a b c d : ℕ} (h : ThreeSmall a c b d) : ThreeSmall a b c d := by
  simp only [ThreeSmall] at h ⊢; tauto
theorem ts34 {a b c d : ℕ} (h : ThreeSmall a b d c) : ThreeSmall a b c d := by
  simp only [ThreeSmall] at h ⊢; tauto
theorem tw12 {t a b c d : ℕ} (h : Twin t b a c d) : Twin t a b c d := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
theorem tw23 {t a b c d : ℕ} (h : Twin t a c b d) : Twin t a b c d := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem tw34 {t a b c d : ℕ} (h : Twin t a b d c) : Twin t a b c d := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))))
theorem ex12 {a b c d : ℕ} (h : Exc0 b a c d) : Exc0 a b c d := by
  rcases h with h | h | h
  · exact Or.inl (ts12 h)
  · exact Or.inr (Or.inl (tw12 h))
  · exact Or.inr (Or.inr (tw12 h))
theorem ex23 {a b c d : ℕ} (h : Exc0 a c b d) : Exc0 a b c d := by
  rcases h with h | h | h
  · exact Or.inl (ts23 h)
  · exact Or.inr (Or.inl (tw23 h))
  · exact Or.inr (Or.inr (tw23 h))
theorem ex34 {a b c d : ℕ} (h : Exc0 a b d c) : Exc0 a b c d := by
  rcases h with h | h | h
  · exact Or.inl (ts34 h)
  · exact Or.inr (Or.inl (tw34 h))
  · exact Or.inr (Or.inr (tw34 h))

theorem ts_big_d {a b c x y : ℕ} (hx : 5 ≤ x) (h : ThreeSmall a b c x) : ThreeSmall a b c y := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact absurd h.2.2 (by omega)
  · exact absurd h.2.2 (by omega)
  · exact absurd h.2.2 (by omega)

theorem twin_big_d {t a b c x y : ℕ} (ht : t ≤ 4) (hx : 5 ≤ x) (h : Twin t a b c x) :
    Twin t a b c y := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h.2 (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact absurd h.2 (by omega)
  · exact absurd h.2 (by omega)

theorem ex_big_d {a b c x y : ℕ} (hx : 5 ≤ x) (h : Exc0 a b c x) : Exc0 a b c y := by
  rcases h with h | h | h
  · exact Or.inl (ts_big_d hx h)
  · exact Or.inr (Or.inl (twin_big_d (by omega) hx h))
  · exact Or.inr (Or.inr (twin_big_d (by omega) hx h))

theorem sym_sorted {k N : ℕ} {exc : ℕ → ℕ → ℕ → ℕ → Prop}
    (h12 : ∀ {a b c d}, exc b a c d → exc a b c d) (h23 : ∀ {a b c d}, exc a c b d → exc a b c d)
    (h34 : ∀ {a b c d}, exc a b d c → exc a b c d)
    (hs : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → a + b + c + d = N → ¬ exc a b c d →
      StarP k a b c d) :
    ∀ a b c d, a + b + c + d = N → ¬ exc a b c d → StarP k a b c d := by
  refine sort4 (P := fun a b c d => a + b + c + d = N → ¬ exc a b c d → StarP k a b c d)
    ?_ ?_ ?_ ?_
  · intro a b c d hp hs' he
    exact (StarP.swap12 _ _ _ _ _).mp (hp (by omega) (fun h' => he (h12 h')))
  · intro a b c d hp hs' he
    exact (StarP.swap23 _ _ _ _ _).mp (hp (by omega) (fun h' => he (h23 h')))
  · intro a b c d hp hs' he
    exact (StarP.swap34 _ _ _ _ _).mp (hp (by omega) (fun h' => he (h34 h')))
  · exact hs

theorem lemmaP (k : ℕ) (hk : 8 ≤ k) : ∀ a b c d, a + b + c + d = T k + 1 →
    ¬ ThreeSmall a b c d → StarP k a b c d := by
  rcases (show k = 8 ∨ k = 9 ∨ 10 ≤ k by omega) with h | h | h
  · subst h; exact sym_sorted ts12 ts23 ts34 (checkSorted_sound chk_pack8.1)
  · subst h; exact sym_sorted ts12 ts23 ts34 (checkSorted_sound chk_pack9.1)
  clear hk
  induction k, h using Nat.le_induction with
  | base => exact sym_sorted ts12 ts23 ts34 (checkSorted_sound chk_pack10.1)
  | succ k hk10 ih =>
    refine sym_sorted ts12 ts23 ts34 ?_
    intro a b c d hab hbc hcd hs hne
    have h1 := T_succ k
    have h2 := T_ge 11 (k + 1) (by omega)
    rw [StarP_succ]
    exact Or.inr (Or.inr (Or.inr ⟨by omega,
      ih a b c _ (by omega) (fun h' => hne (ts_big_d (by omega) h'))⟩))

theorem lemmaP0 (k : ℕ) (hk : 8 ≤ k) : ∀ a b c d, a + b + c + d = T k →
    ¬ Exc0 a b c d → StarP k a b c d := by
  rcases (show k = 8 ∨ k = 9 ∨ 10 ≤ k by omega) with h | h | h
  · subst h; exact sym_sorted ex12 ex23 ex34 (checkSorted_sound chk_pack8.2)
  · subst h; exact sym_sorted ex12 ex23 ex34 (checkSorted_sound chk_pack9.2)
  clear hk
  induction k, h using Nat.le_induction with
  | base => exact sym_sorted ex12 ex23 ex34 (checkSorted_sound chk_pack10.2)
  | succ k hk10 ih =>
    refine sym_sorted ex12 ex23 ex34 ?_
    intro a b c d hab hbc hcd hs hne
    have h1 := T_succ k
    have h2 := T_ge 11 (k + 1) (by omega)
    rw [StarP_succ]
    exact Or.inr (Or.inr (Or.inr ⟨by omega,
      ih a b c _ (by omega) (fun h' => hne (ex_big_d (by omega) h'))⟩))

/-! ## Subset sums -/

/-- `SS lo hi s`: `s` is a sum of distinct integers from `[lo, hi]`. -/
def SS (lo : ℕ) : ℕ → ℕ → Prop
  | 0, s => s = 0
  | hi + 1, s => SS lo hi s ∨ (lo ≤ hi + 1 ∧ hi + 1 ≤ s ∧ SS lo hi (s - (hi + 1)))

theorem SS_succ (lo hi s : ℕ) :
    SS lo (hi + 1) s ↔ SS lo hi s ∨ (lo ≤ hi + 1 ∧ hi + 1 ≤ s ∧ SS lo hi (s - (hi + 1))) :=
  Iff.rfl

instance SS.decidable (lo : ℕ) : ∀ hi s, Decidable (SS lo hi s)
  | 0, s => inferInstanceAs (Decidable (s = 0))
  | hi + 1, s =>
    have := SS.decidable lo hi s
    have := SS.decidable lo hi (s - (hi + 1))
    inferInstanceAs (Decidable (SS lo hi s ∨ (lo ≤ hi + 1 ∧ hi + 1 ≤ s ∧ SS lo hi (s - (hi + 1)))))

theorem SS_lt {lo : ℕ} : ∀ {hi s : ℕ}, hi < lo → SS lo hi s → s = 0
  | 0, _, _, h => h
  | hi + 1, s, hlt, h => by
    rw [SS_succ] at h
    rcases h with h | ⟨h1, -, -⟩
    · exact SS_lt (by omega) h
    · omega

theorem SS_one : ∀ hi s, s ≤ T hi → SS 1 hi s
  | 0, s, h => by
    have : T 0 = 0 := rfl
    show s = 0; omega
  | hi + 1, s, h => by
    rw [SS_succ]
    have ht := T_succ hi
    have hle := le_T hi
    by_cases hs : s ≤ T hi
    · exact Or.inl (SS_one hi s hs)
    · exact Or.inr ⟨by omega, by omega, SS_one hi _ (by omega)⟩

theorem SS_two : ∀ hi, 4 ≤ hi → ∀ s, s + 1 ≤ T hi → s ≠ 1 → s + 2 ≠ T hi → SS 2 hi s := by
  intro hi hhi
  induction hi, hhi using Nat.le_induction with
  | base =>
    have base : ∀ s, s < 10 → s ≠ 1 → s ≠ 8 → SS 2 4 s := by decide
    have : T 4 = 10 := rfl
    intro s h1 h2 h3; exact base s (by omega) h2 (by omega)
  | succ hi hhi ih =>
    intro s h1 h2 h3
    have ht := T_succ hi
    have hb := T_ge 4 hi hhi
    rw [SS_succ]
    by_cases hA : s + 1 ≤ T hi ∧ s + 2 ≠ T hi
    · exact Or.inl (ih s hA.1 h2 hA.2)
    · exact Or.inr ⟨by omega, by omega, ih _ (by omega) (by omega) (by omega)⟩

theorem SS_three : ∀ hi, 6 ≤ hi → ∀ s, s + 3 ≤ T hi → s ≠ 1 → s ≠ 2 → s + 4 ≠ T hi →
    s + 5 ≠ T hi → SS 3 hi s := by
  intro hi hhi
  induction hi, hhi using Nat.le_induction with
  | base =>
    have base : ∀ s, s < 19 → s ≠ 1 → s ≠ 2 → s ≠ 17 → s ≠ 16 → SS 3 6 s := by decide
    have : T 6 = 21 := rfl
    intro s h1 h2 h3 h4 h5; exact base s (by omega) h2 h3 (by omega) (by omega)
  | succ hi hhi ih =>
    intro s h1 h2 h3 h4 h5
    have ht := T_succ hi
    have hb := T_ge 6 hi hhi
    rw [SS_succ]
    by_cases hA : s + 3 ≤ T hi ∧ s + 4 ≠ T hi ∧ s + 5 ≠ T hi
    · exact Or.inl (ih s hA.1 h2 h3 hA.2.1 hA.2.2)
    · exact Or.inr ⟨by omega, by omega, ih _ (by omega) (by omega) (by omega) (by omega)
        (by omega)⟩

/-! ## Run lemmas -/

theorem starRunD {n : ℕ} {l : Level} {A B C D : ℕ} (h : Reach n l A B C D)
    (hl : min l.p l.q = 0) : ∀ t, ∃ l' D', Reach (n + t) l' A B C D' ∧ min l'.p l'.q = 0
  | 0 => ⟨l, D, h, hl⟩
  | t + 1 => by
    obtain ⟨l', D', h', hl'⟩ := starRunD h hl t
    have hpq := h'.pq
    exact ⟨⟨false, 0, n + t + 1⟩, D' + (n + t + 1),
      h'.blue' 0 (n + t + 1) (by omega) (by shp) (by omega) rfl, by simp⟩

theorem tailBU {n : ℕ} {l : Level} {A B C D : ℕ} (h : Reach n l A B C D)
    (hl : min l.p l.q ≤ 1) : ∀ t, ∃ l' D', Reach (n + t) l' A (B + t) C D' ∧ min l'.p l'.q ≤ 1
  | 0 => ⟨l, D, h, hl⟩
  | t + 1 => by
    obtain ⟨l', D', h', hl'⟩ := tailBU h hl t
    have hpq := h'.pq
    exact ⟨⟨false, 1, n + t⟩, D' + (n + t),
      h'.blue' 1 (n + t) (by omega) (by shp) (by omega) rfl, by simp⟩

theorem starSplit {n : ℕ} {l : Level} {A B C D : ℕ} (h : Reach n l A B C D)
    (hl : min l.p l.q = 0) : ∀ t σ, SS (n + 1) (n + t) σ →
      ∃ l' C', Reach (n + t) l' A (B + σ) C' D ∧ min l'.p l'.q = 0
  | 0, σ, hσ => by
    have : σ = 0 := SS_lt (by omega) hσ
    subst this; exact ⟨l, C, h, hl⟩
  | t + 1, σ, hσ => by
    rw [show n + (t + 1) = n + t + 1 from rfl, SS_succ] at hσ
    rcases hσ with hσ | ⟨h1, h2, hσ⟩
    · obtain ⟨l', C', h', hl'⟩ := starSplit h hl t σ hσ
      have hpq := h'.pq
      exact ⟨⟨true, 0, n + t + 1⟩, C' + (n + t + 1),
        h'.red' 0 (n + t + 1) (by omega) (by shp) (by omega) rfl, by simp⟩
    · obtain ⟨l', C', h', hl'⟩ := starSplit h hl t (σ - (n + t + 1)) hσ
      have hpq := h'.pq
      exact ⟨⟨false, n + t + 1, 0⟩, C',
        h'.blue' (n + t + 1) 0 (by omega) (by shp) (by omega) (by omega), by simp⟩

theorem tailChoice {m : ℕ} {l : Level} {A B C D : ℕ} (h : Reach (m + 2) l A B C D)
    (hl : min l.p l.q ≤ 1) : ∀ t s, SS (m + 1) (m + t) s →
      ∃ l' D', Reach (m + 2 + t) l' A (B + t + s) C D' ∧ min l'.p l'.q ≤ 1
  | 0, s, hs => by
    have : s = 0 := SS_lt (by omega) hs
    subst this; exact ⟨l, D, h, hl⟩
  | t + 1, s, hs => by
    rw [show m + (t + 1) = m + t + 1 from rfl, SS_succ] at hs
    rcases hs with hs | ⟨h1, h2, hs⟩
    · obtain ⟨l', D', h', hl'⟩ := tailChoice h hl t s hs
      have hpq := h'.pq
      exact ⟨⟨false, 1, m + 2 + t⟩, D' + (m + 2 + t),
        h'.blue' 1 (m + 2 + t) (by omega) (by shp) (by omega) rfl, by simp⟩
    · obtain ⟨l', D', h', hl'⟩ := tailChoice h hl t (s - (m + t + 1)) hs
      have hpq := h'.pq
      exact ⟨⟨false, m + 2 + t, 1⟩, D' + 1,
        h'.blue' (m + 2 + t) 1 (by omega) (by shp) (by omega) rfl, by simp⟩

/-! ## Constructions for `k ≥ 8` -/

/-- Slack 1, three capacities at most 4 (the big one at blue-v). -/
theorem beta_chain (k : ℕ) (hk : 8 ≤ k) (a b c d : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4)
    (hs : a + b + c + d = T k + 1) : MChain a b c d k := by
  obtain ⟨l0, A0, B0, C0, D0, h0, -, hm0, hA0, hB0, hC0, hD0⟩ :=
    back_sound _ _ _ _ _ _ _ (chk_phase1 a (by omega) c (by omega))
  have t0 := h0.total
  have hT4 : T 4 = 10 := rfl
  obtain ⟨l1, D1, h1, hl1⟩ := starRunD h0 (by omega) (k - b - 4)
  obtain ⟨l2, D2, h2, -⟩ := tailBU h1 (by omega) b
  have e : 4 + (k - b - 4) + b = k := by omega
  rw [e] at h2
  have t2 := h2.total
  exact ⟨l2, A0, B0 + b, C0, D2, h2, hA0, by omega, hC0, by omega⟩

theorem caseS1 (k : ℕ) (hk : 8 ≤ k) (b d : ℕ) (hs : 1 + b + 1 + d = T k) (hb : k - 2 ≤ b)
    (hd : k - 2 ≤ d) : MChain 1 b 1 d k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have t1 := T_succ j
  have t2 : T (j + 2) = T (j + 1) + (j + 2) := T_succ (j + 1)
  have pre : ∀ e, e ≤ 1 → Reach (0 + 2) ⟨true, 1, 1⟩ 1 e 1 (1 - e) := by
    intro e he
    interval_cases e
    · exact ((Reach.zero true).blue' 0 1 rfl (by shp) rfl rfl).red' 1 1 rfl (by shp) rfl rfl
    · exact ((Reach.zero true).blue' 1 0 rfl (by shp) rfl rfl).red' 1 1 rfl (by shp) rfl rfl
  have hb' : b - j ≤ T j + 1 := by omega
  obtain ⟨e, he, hs'⟩ : ∃ e, e ≤ 1 ∧ e ≤ b - j ∧ b - j - e ≤ T j := by
    by_cases h : b - j ≤ T j
    · exact ⟨0, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  have hSS : SS (0 + 1) (0 + j) (b - j - e) := by simpa using SS_one j _ hs'.2
  obtain ⟨l', D', h', -⟩ := tailChoice (pre e he) (by simp) j _ hSS
  have e2 : 0 + 2 + j = j + 2 := by omega
  rw [e2] at h'
  have tt := h'.total
  exact ⟨l', 1, e + j + (b - j - e), 1, D', h', le_rfl, by omega, le_rfl, by omega⟩

theorem caseS2 (k : ℕ) (hk : 8 ≤ k) (b d : ℕ) (hs : 2 + b + 2 + d = T k) (hb : k - 3 ≤ b)
    (hd : k - 3 ≤ d) : MChain 2 b 2 d k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have t1 : T (j + 2) = T (j + 1) + (j + 2) := T_succ (j + 1)
  have t2 : T (j + 3) = T (j + 2) + (j + 3) := T_succ (j + 2)
  have tb := T_ge 5 (j + 1) (by omega)
  have pre : ∀ g, g ≤ 2 → Reach (1 + 2) ⟨true, 1, 2⟩ 2 g 2 (2 - g) := by
    intro g hg
    have r1 : Reach 1 ⟨true, 1, 0⟩ 1 0 0 0 := (Reach.zero true).red' 1 0 rfl (by shp) rfl rfl
    interval_cases g
    · exact (r1.blue' 0 2 rfl (by shp) rfl rfl).red' 1 2 rfl (by shp) rfl rfl
    · exact (r1.blue' 1 1 rfl (by shp) rfl rfl).red' 1 2 rfl (by shp) rfl rfl
    · exact (r1.blue' 2 0 rfl (by shp) rfl rfl).red' 1 2 rfl (by shp) rfl rfl
  obtain ⟨g, hg, hgr, h1, h2, h3⟩ : ∃ g, g ≤ 2 ∧ g ≤ b - j ∧ b - j - g + 1 ≤ T (j + 1) ∧
      b - j - g ≠ 1 ∧ b - j - g + 2 ≠ T (j + 1) := by
    by_cases c1 : b - j = 1
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
    by_cases c2 : b - j + 2 = T (j + 1)
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
    by_cases c3 : b - j = T (j + 1)
    · exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
    by_cases c4 : b - j = T (j + 1) + 1
    · exact ⟨2, by omega, by omega, by omega, by omega, by omega⟩
    exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
  have hSS : SS (1 + 1) (1 + j) (b - j - g) := by
    rw [show 1 + 1 = 2 from rfl, show 1 + j = j + 1 by omega]
    exact SS_two (j + 1) (by omega) _ h1 h2 h3
  obtain ⟨l', D', h', -⟩ := tailChoice (pre g hg) (by simp) j _ hSS
  have e2 : 1 + 2 + j = j + 3 := by omega
  rw [e2] at h'
  have tt := h'.total
  exact ⟨l', 2, g + j + (b - j - g), 2, D', h', le_rfl, by omega, le_rfl, by omega⟩

theorem caseD1A (k : ℕ) (hk : 8 ≤ k) (b c : ℕ) (hs : 1 + b + c + 1 = T k) (hb : k - 1 ≤ b)
    (hSS : SS 2 (k - 1) (b - (k - 1))) : MChain 1 b c 1 k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have r1 : Reach 1 ⟨true, 1, 0⟩ 1 0 0 0 := (Reach.zero true).red' 1 0 rfl (by shp) rfl rfl
  have hSS' : SS (1 + 1) (1 + j) (b - (j + 1)) := by
    rw [show 1 + 1 = 2 from rfl, show 1 + j = j + 2 - 1 by omega]; simpa using hSS
  obtain ⟨l', C', h', hl'⟩ := starSplit r1 (by simp) j _ hSS'
  have hpq := h'.pq
  have h2 := h'.blue' (j + 1) 1 (by omega) (by shp) (B' := b) (D' := 1) (by omega) rfl
  rw [show 1 + j + 1 = j + 2 by omega] at h2
  have tt := h2.total
  exact ⟨_, 1, b, C', 1, h2, le_rfl, le_rfl, by omega, le_rfl⟩

theorem caseD1 (k : ℕ) (hk : 8 ≤ k) (b c : ℕ) (hs : 1 + b + c + 1 = T k) (hb : k - 2 ≤ b)
    (hc : k - 2 ≤ c) : MChain 1 b c 1 k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have t1 := T_succ j
  have tb := T_ge 7 j (by omega)
  have cond : ∀ b', j ≤ b' → b' - j + 1 ≤ T j → b' - j ≠ 1 → b' - j + 2 ≠ T j →
      SS 2 (j + 1 - 1) (b' - (j + 1 - 1)) := by
    intro b' h1 h2 h3 h4
    simpa using SS_two j (by omega) _ h2 h3 h4
  by_cases hB : j ≤ b ∧ b - j + 1 ≤ T j ∧ b - j ≠ 1 ∧ b - j + 2 ≠ T j
  · exact caseD1A _ hk b c hs (by omega) (cond b hB.1 hB.2.1 hB.2.2.1 hB.2.2.2)
  by_cases hC : j ≤ c ∧ c - j + 1 ≤ T j ∧ c - j ≠ 1 ∧ c - j + 2 ≠ T j
  · exact (caseD1A _ hk c b (by omega) (by omega) (cond c hC.1 hC.2.1 hC.2.2.1 hC.2.2.2)).mirror
  omega

theorem caseD2A (k : ℕ) (hk : 8 ≤ k) (b c : ℕ) (hs : 2 + b + c + 2 = T k)
    (hSS : SS 3 (k - 1) b) : MChain 2 b c 2 k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have r2 : Reach 2 ⟨false, 0, 2⟩ 1 0 0 2 :=
    ((Reach.zero true).red' 1 0 rfl (by shp) rfl rfl).blue' 0 2 rfl (by shp) rfl rfl
  have hSS' : SS (2 + 1) (2 + j) b := by
    rw [show 2 + 1 = 3 from rfl, show 2 + j = j + 3 - 1 by omega]; exact hSS
  obtain ⟨l', C', h', hl'⟩ := starSplit r2 (by simp) j _ hSS'
  have hpq := h'.pq
  have h2 := h'.red' 1 (j + 2) (by omega) (by shp) (A' := 2) (C' := C' + (j + 2)) rfl rfl
  rw [show 2 + j + 1 = j + 3 by omega, show 0 + b = b by omega] at h2
  have tt := h2.total
  exact ⟨_, 2, b, C' + (j + 2), 2, h2, le_rfl, le_rfl, by omega, le_rfl⟩

theorem caseD2 (k : ℕ) (hk : 8 ≤ k) (b c : ℕ) (hs : 2 + b + c + 2 = T k) (hb : k - 3 ≤ b)
    (hc : k - 3 ≤ c) : MChain 2 b c 2 k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have t1 := T_succ j
  have tb := T_ge 7 j (by omega)
  have cond : ∀ b', b' + 3 ≤ T j → b' ≠ 1 → b' ≠ 2 → b' + 4 ≠ T j → b' + 5 ≠ T j →
      SS 3 (j + 1 - 1) b' := by
    intro b' h1 h2 h3 h4 h5
    simpa using SS_three j (by omega) _ h1 h2 h3 h4 h5
  by_cases hB : b + 3 ≤ T j ∧ b ≠ 1 ∧ b ≠ 2 ∧ b + 4 ≠ T j ∧ b + 5 ≠ T j
  · exact caseD2A _ hk b c hs (cond b hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2)
  by_cases hC : c + 3 ≤ T j ∧ c ≠ 1 ∧ c ≠ 2 ∧ c + 4 ≠ T j ∧ c + 5 ≠ T j
  · exact (caseD2A _ hk c b (by omega)
      (cond c hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2)).mirror
  omega

/-! ## Model theorems -/

theorem model_slack1 (k : ℕ) (hk : 3 ≤ k) (a b c d : ℕ) (hs : a + b + c + d = T k + 1) :
    MChain a b c d k := by
  rcases Nat.lt_or_ge k 8 with h8 | h8
  · exact small1 k hk (by omega) a b c d hs
  by_cases ht : ThreeSmall a b c d
  · rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact beta_chain k h8 a b c d h1 h2 h3 hs
    · exact (beta_chain k h8 b a d c h2 h1 h3 (by omega)).swapCol
    · exact (beta_chain k h8 c d a b h2 h3 h1 (by omega)).swapCtr
    · exact (beta_chain k h8 d c b a h3 h2 h1 (by omega)).mirror
  · exact (lemmaP k h8 a b c d hs ht).mchain

theorem model_slack1_ge (k : ℕ) (hk : 3 ≤ k) (a b c d : ℕ) (hs : T k + 1 ≤ a + b + c + d) :
    MChain a b c d k := by
  have h := model_slack1 k hk (min a (T k + 1)) (min b (T k + 1 - min a (T k + 1)))
    (min c (T k + 1 - min a (T k + 1) - min b (T k + 1 - min a (T k + 1))))
    (T k + 1 - min a (T k + 1) - min b (T k + 1 - min a (T k + 1)) -
      min c (T k + 1 - min a (T k + 1) - min b (T k + 1 - min a (T k + 1)))) (by omega)
  exact h.mono (by omega) (by omega) (by omega) (by omega)

theorem model_slack0 (k : ℕ) (hk : 4 ≤ k) (a b c d : ℕ) (hs : a + b + c + d = T k)
    (hx : k - 1 ≤ a + b) (hy : k - 1 ≤ c + d) : MChain a b c d k := by
  rcases Nat.lt_or_ge k 8 with h8 | h8
  · exact small0 k hk (by omega) a b c d hs hx hy
  by_cases htw : Twin 1 a b c d ∨ Twin 2 a b c d
  · rcases htw with h | h <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      subst h1 h2
    all_goals first
      | omega
      | exact caseS1 k h8 _ _ (by omega) (by omega) (by omega)
      | exact caseS2 k h8 _ _ (by omega) (by omega) (by omega)
      | exact caseD1 k h8 _ _ (by omega) (by omega) (by omega)
      | exact caseD2 k h8 _ _ (by omega) (by omega) (by omega)
      | exact (caseS1 k h8 _ _ (by omega) (by omega) (by omega)).swapCol
      | exact (caseS2 k h8 _ _ (by omega) (by omega) (by omega)).swapCol
      | exact (caseD1 k h8 _ _ (by omega) (by omega) (by omega)).swapCol
      | exact (caseD2 k h8 _ _ (by omega) (by omega) (by omega)).swapCol
  by_cases ht : ThreeSmall a b c d
  · rcases Nat.lt_or_ge k 10 with h10 | h10
    · exact smallL0 k (by omega) a b c d hs hx hy ht
    · exfalso; clear htw; rcases ht with h | h | h | h <;> omega
  · refine (lemmaP0 k h8 a b c d hs (fun h' => ?_)).mchain
    rcases h' with h' | h' | h'
    · exact ht h'
    · exact htw (Or.inl h')
    · exact htw (Or.inr h')

theorem model_lower (k : ℕ) (hk : 4 ≤ k) (a b c d : ℕ) (hs : a + b + c + d = T k) :
    MChain a b c d (k - 1) := by
  have h1 := T_succ (k - 1)
  rw [show k - 1 + 1 = k by omega] at h1
  exact model_slack1_ge (k - 1) (by omega) a b c d (by omega)

theorem inv32 {n : ℕ} {l : Level} {A B C D : ℕ} (h : Reach n l A B C D) :
    A ≤ 1 → C ≤ 1 → A + C = 2 → 1 ≤ min l.p l.q ∧ n ≤ B + 2 := by
  induction h with
  | zero => intro _ _ h; omega
  | @step n l A B C D l' hr hpq hs ih =>
    intro hA hC hAC
    have tot := hr.total
    rcases l' with ⟨_ | _, p, q⟩
    · simp only [Level.ru, Level.bu, Level.rv, Bool.false_eq_true, if_false,
        add_zero] at hA hC hAC ⊢
      obtain ⟨i1, i2⟩ := ih hA hC hAC
      unfold ShapeLE at hs; dsimp only at hs hpq ⊢
      omega
    · simp only [Level.ru, Level.bu, Level.rv, if_true, add_zero] at hA hC hAC ⊢
      dsimp only at hpq ⊢
      by_cases h0 : n = 0
      · subst h0
        have : T 0 = 0 := rfl
        omega
      · omega

theorem prop32 (k x y : ℕ) (hx : 1 ≤ x) (hxk : x ≤ k - 2) (hs : x + y = T k) :
    ¬ MChain 1 (x - 1) 1 (y - 1) k := by
  rintro ⟨l, A, B, C, D, hr, h1, h2, h3, h4⟩
  have tot := hr.total
  have hy : 1 ≤ y := by have := le_T k; omega
  have := inv32 hr h1 h3 (by omega)
  omega

/-! ## Star-chain characterization (EJM Question 4.1) -/

theorem twin_red_a {t e a b c d : ℕ} (ht : t < e) (he : e ≤ a) (h : Twin t a b c d) :
    Twin t (a - e) b c d := by
  rcases h with h | h | h | h | h | h
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem twin_red_b {t e a b c d : ℕ} (ht : t < e) (he : e ≤ b) (h : Twin t a b c d) :
    Twin t a (b - e) c d := by
  rcases h with h | h | h | h | h | h
  · exact absurd h.2 (by omega)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem twin_red_c {t e a b c d : ℕ} (ht : t < e) (he : e ≤ c) (h : Twin t a b c d) :
    Twin t a b (c - e) d := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact absurd h.2 (by omega)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd h.2 (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact absurd h.1 (by omega)

theorem twin_red_d {t e a b c d : ℕ} (ht : t < e) (he : e ≤ d) (h : Twin t a b c d) :
    Twin t a b c (d - e) := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd h.2 (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact absurd h.2 (by omega)
  · exact absurd h.2 (by omega)

theorem twin_sum {t a b c d : ℕ} (h : Twin t a b c d) : 2 * t ≤ a + b + c + d := by
  rcases h with h | h | h | h | h | h <;> omega

theorem twin_free : ∀ n a b c d, StarP n a b c d → a + b + c + d = T n →
    ¬ Twin 1 a b c d ∧ ¬ Twin 2 a b c d
  | 0, a, b, c, d, _, hs => by
    have : T 0 = 0 := rfl
    exact ⟨fun h => by have := twin_sum h; omega, fun h => by have := twin_sum h; omega⟩
  | 1, a, b, c, d, _, hs => by
    have : T 1 = 1 := rfl
    exact ⟨fun h => by have := twin_sum h; omega, fun h => by have := twin_sum h; omega⟩
  | 2, a, b, c, d, h, hs => by
    have : T 2 = 3 := rfl
    rw [StarP_succ] at h
    have h' : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ 2 ≤ d := by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    refine ⟨fun h1 => ?_, fun h1 => by have := twin_sum h1; omega⟩
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  | n + 3, a, b, c, d, h, hs => by
    have t1 : T (n + 3) = T (n + 2) + (n + 3) := T_succ (n + 2)
    rw [StarP_succ] at h
    rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
    · obtain ⟨i1, i2⟩ := twin_free (n + 2) _ _ _ _ h (by omega)
      exact ⟨fun h' => i1 (twin_red_a (by omega) h0 h'), fun h' => i2 (twin_red_a (by omega) h0 h')⟩
    · obtain ⟨i1, i2⟩ := twin_free (n + 2) _ _ _ _ h (by omega)
      exact ⟨fun h' => i1 (twin_red_b (by omega) h0 h'), fun h' => i2 (twin_red_b (by omega) h0 h')⟩
    · obtain ⟨i1, i2⟩ := twin_free (n + 2) _ _ _ _ h (by omega)
      exact ⟨fun h' => i1 (twin_red_c (by omega) h0 h'), fun h' => i2 (twin_red_c (by omega) h0 h')⟩
    · obtain ⟨i1, i2⟩ := twin_free (n + 2) _ _ _ _ h (by omega)
      exact ⟨fun h' => i1 (twin_red_d (by omega) h0 h'), fun h' => i2 (twin_red_d (by omega) h0 h')⟩

/-- Core of the characterization with the three small capacities first. -/
theorem char_core (k : ℕ) (hk : 8 ≤ k) (a b c d : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    (a + b + c + d = T k + 1 → (StarP k a b c d ↔ ¬ E1tri a b c)) ∧
    (a + b + c + d = T k → (StarP k a b c d ↔ ¬ (Tw3 1 a b c ∨ Tw3 2 a b c ∨ L0tri a b c))) := by
  have hT4 : T 4 = 10 := rfl
  have hm := T_mono (show 4 ≤ k by omega)
  have tb := T_ge 8 k hk
  constructor
  · intro hs
    rw [← chk_char1 a (by omega) b (by omega) c (by omega)]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := StarP.descent ha hb hc k (by omega) d h
      refine ⟨by omega, (packB_iff _ _ _ _ _).mpr ?_⟩
      rw [show 11 - a - b - c = d - (T k - T 4) by omega]; exact h2
    · rintro ⟨h1, h2⟩
      have := StarP.ascent ((packB_iff _ _ _ _ _).mp h2) k (by omega)
      rw [show 11 - a - b - c + (T k - T 4) = d by omega] at this; exact this
  · intro hs
    rw [← chk_char0 a (by omega) b (by omega) c (by omega)]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := StarP.descent ha hb hc k (by omega) d h
      refine ⟨by omega, (packB_iff _ _ _ _ _).mpr ?_⟩
      rw [show 10 - a - b - c = d - (T k - T 4) by omega]; exact h2
    · rintro ⟨h1, h2⟩
      have := StarP.ascent ((packB_iff _ _ _ _ _).mp h2) k (by omega)
      rw [show 10 - a - b - c + (T k - T 4) = d by omega] at this; exact this

theorem E1tri_small {p q r : ℕ} (h : E1tri p q r) : p ≤ 4 ∧ q ≤ 4 ∧ r ≤ 4 := by
  simp only [E1tri, lo3, hi3, mid3] at h; omega
theorem L0tri_small {p q r : ℕ} (h : L0tri p q r) : p ≤ 4 ∧ q ≤ 4 ∧ r ≤ 4 := by
  simp only [L0tri, lo3, hi3, mid3] at h; omega

theorem starP_iff_slack1 (k : ℕ) (hk : 8 ≤ k) (a b c d : ℕ) (hs : a + b + c + d = T k + 1) :
    StarP k a b c d ↔ ¬ E1pat a b c d := by
  have tb := T_ge 8 k hk
  by_cases ht : ThreeSmall a b c d
  · rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [(char_core k hk a b c d h1 h2 h3).1 hs]
      constructor
      · intro h h'; apply h
        rcases h' with h' | h' | h' | h'
        · exact h'
        all_goals (have := E1tri_small h'; omega)
      · intro h h'; exact h (Or.inl h')
    · rw [StarP.swap34, (char_core k hk a b d c h1 h2 h3).1 (by omega)]
      constructor
      · intro h h'; apply h
        rcases h' with h' | h' | h' | h'
        · have := E1tri_small h'; omega
        · exact h'
        all_goals (have := E1tri_small h'; omega)
      · intro h h'; exact h (Or.inr (Or.inl h'))
    · rw [StarP.swap23, StarP.swap34, (char_core k hk a c d b h1 h2 h3).1 (by omega)]
      constructor
      · intro h h'; apply h
        rcases h' with h' | h' | h' | h'
        · have := E1tri_small h'; omega
        · have := E1tri_small h'; omega
        · exact h'
        · have := E1tri_small h'; omega
      · intro h h'; exact h (Or.inr (Or.inr (Or.inl h')))
    · rw [StarP.swap12, StarP.swap23, StarP.swap34, (char_core k hk b c d a h1 h2 h3).1 (by omega)]
      constructor
      · intro h h'; apply h
        rcases h' with h' | h' | h' | h'
        · have := E1tri_small h'; omega
        · have := E1tri_small h'; omega
        · have := E1tri_small h'; omega
        · exact h'
      · intro h h'; exact h (Or.inr (Or.inr (Or.inr h')))
  · have hn : ¬ E1pat a b c d := by
      rintro (h | h | h | h)
      · exact ht (Or.inl (E1tri_small h))
      · exact ht (Or.inr (Or.inl (E1tri_small h)))
      · exact ht (Or.inr (Or.inr (Or.inl (E1tri_small h))))
      · exact ht (Or.inr (Or.inr (Or.inr (E1tri_small h))))
    exact ⟨fun _ => hn, fun _ => lemmaP k hk a b c d hs ht⟩

theorem four_small_false {k a b c d : ℕ} (hk : 8 ≤ k) (hs : T k ≤ a + b + c + d) (ha : a ≤ 4)
    (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4) : False := by
  have := T_ge 8 k hk; omega

theorem tw3_abc {t a b c d : ℕ} (h : Tw3 t a b c) : Twin t a b c d := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
theorem tw3_abd {t a b c d : ℕ} (h : Tw3 t a b d) : Twin t a b c d := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem tw3_acd {t a b c d : ℕ} (h : Tw3 t a c d) : Twin t a b c d := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
theorem tw3_bcd {t a b c d : ℕ} (h : Tw3 t b c d) : Twin t a b c d := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem starP_iff_slack0 (k : ℕ) (hk : 8 ≤ k) (a b c d : ℕ) (hs : a + b + c + d = T k) :
    StarP k a b c d ↔ ¬ E0pat a b c d := by
  have hs2 : T k ≤ a + b + c + d := by omega
  have tw : StarP k a b c d → ¬ Twin 1 a b c d ∧ ¬ Twin 2 a b c d :=
    fun h => twin_free k a b c d h hs
  by_cases ht : ThreeSmall a b c d
  · rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have key := (char_core k hk a b c d h1 h2 h3).2 hs
      constructor
      · intro h h'
        obtain ⟨n1, n2⟩ := tw h
        apply key.mp h
        rcases h' with h' | h' | h' | h' | h' | h'
        · exact absurd h' n1
        · exact absurd h' n2
        · exact Or.inr (Or.inr h')
        · exact (four_small_false hk hs2 h1 h2 h3 (L0tri_small h').2.2).elim
        · exact (four_small_false hk hs2 h1 h2 h3 (L0tri_small h').2.2).elim
        · exact (four_small_false hk hs2 h1 h2 h3 (L0tri_small h').2.2).elim
      · intro h; apply key.mpr; intro h'; apply h
        rcases h' with h' | h' | h'
        · exact Or.inl (tw3_abc h')
        · exact Or.inr (Or.inl (tw3_abc h'))
        · exact Or.inr (Or.inr (Or.inl h'))
    · rw [StarP.swap34]
      have key := (char_core k hk a b d c h1 h2 h3).2 (by omega)
      constructor
      · intro h h'
        obtain ⟨n1, n2⟩ := tw ((StarP.swap34 k a b c d).mpr h)
        apply key.mp h
        rcases h' with h' | h' | h' | h' | h' | h'
        · exact absurd h' n1
        · exact absurd h' n2
        · exact (four_small_false hk hs2 h1 h2 (L0tri_small h').2.2 h3).elim
        · exact Or.inr (Or.inr h')
        · exact (four_small_false hk hs2 h1 h2 (L0tri_small h').2.1 h3).elim
        · exact (four_small_false hk hs2 h1 h2 (L0tri_small h').2.1 h3).elim
      · intro h; apply key.mpr; intro h'; apply h
        rcases h' with h' | h' | h'
        · exact Or.inl (tw3_abd h')
        · exact Or.inr (Or.inl (tw3_abd h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · rw [StarP.swap23, StarP.swap34]
      have key := (char_core k hk a c d b h1 h2 h3).2 (by omega)
      constructor
      · intro h h'
        obtain ⟨n1, n2⟩ := tw ((StarP.swap23 k a b c d).mpr ((StarP.swap34 k a c b d).mpr h))
        apply key.mp h
        rcases h' with h' | h' | h' | h' | h' | h'
        · exact absurd h' n1
        · exact absurd h' n2
        · exact (four_small_false hk hs2 h1 (L0tri_small h').2.1 h2 h3).elim
        · exact (four_small_false hk hs2 h1 (L0tri_small h').2.1 h2 h3).elim
        · exact Or.inr (Or.inr h')
        · exact (four_small_false hk hs2 h1 (L0tri_small h').1 h2 h3).elim
      · intro h; apply key.mpr; intro h'; apply h
        rcases h' with h' | h' | h'
        · exact Or.inl (tw3_acd h')
        · exact Or.inr (Or.inl (tw3_acd h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · rw [StarP.swap12, StarP.swap23, StarP.swap34]
      have key := (char_core k hk b c d a h1 h2 h3).2 (by omega)
      constructor
      · intro h h'
        obtain ⟨n1, n2⟩ := tw ((StarP.swap12 k a b c d).mpr ((StarP.swap23 k b a c d).mpr
          ((StarP.swap34 k b c a d).mpr h)))
        apply key.mp h
        rcases h' with h' | h' | h' | h' | h' | h'
        · exact absurd h' n1
        · exact absurd h' n2
        · exact (four_small_false hk hs2 (L0tri_small h').1 h1 h2 h3).elim
        · exact (four_small_false hk hs2 (L0tri_small h').1 h1 h2 h3).elim
        · exact (four_small_false hk hs2 (L0tri_small h').1 h1 h2 h3).elim
        · exact Or.inr (Or.inr h')
      · intro h; apply key.mpr; intro h'; apply h
        rcases h' with h' | h' | h'
        · exact Or.inl (tw3_bcd h')
        · exact Or.inr (Or.inl (tw3_bcd h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
  · constructor
    · intro h h'
      obtain ⟨n1, n2⟩ := tw h
      rcases h' with h' | h' | h' | h' | h' | h'
      · exact n1 h'
      · exact n2 h'
      · exact ht (Or.inl (L0tri_small h'))
      · exact ht (Or.inr (Or.inl (L0tri_small h')))
      · exact ht (Or.inr (Or.inr (Or.inl (L0tri_small h'))))
      · exact ht (Or.inr (Or.inr (Or.inr (L0tri_small h'))))
    · intro h
      exact lemmaP0 k hk a b c d hs (fun h' => by
        rcases h' with h' | h' | h'
        · exact ht h'
        · exact h (Or.inl h')
        · exact h (Or.inr (Or.inl h')))

/-! ## The graph `S_x + S_y` and ascending Ramsey indexes -/

/-- The 2-galaxy `S_x + S_y`: disjoint union of the stars `K_{1,x}` and `K_{1,y}`. -/
def twoGalaxy (x y : ℕ) : SimpleGraph ((Unit ⊕ Fin x) ⊕ (Unit ⊕ Fin y)) :=
  completeBipartiteGraph Unit (Fin x) ⊕g completeBipartiteGraph Unit (Fin y)

section Chains

variable {V : Type*} (G : SimpleGraph V)

/-- `H 1, …, H ℓ` is a Ramsey chain for the red-blue colouring `c`: each `H i` is
monochromatic of colour `col i` with `i` edges, the `H i` are pairwise edge-disjoint, and
`H i` is isomorphic to a subgraph of `H (i + 1)`. -/
def IsRamseyChain (c : G.edgeSet → Bool) (ℓ : ℕ) (H : ℕ → G.Subgraph) (col : ℕ → Bool) : Prop :=
  (∀ i, 1 ≤ i → i ≤ ℓ → ∀ e (he : e ∈ (H i).edgeSet), c ⟨e, (H i).edgeSet_subset he⟩ = col i) ∧
  (∀ i, 1 ≤ i → i ≤ ℓ → (H i).edgeSet.ncard = i) ∧
  (∀ i j, 1 ≤ i → i ≤ ℓ → 1 ≤ j → j ≤ ℓ → i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet) ∧
  (∀ i, 1 ≤ i → i < ℓ → (H i).coe.IsContained (H (i + 1)).coe)

def HasRamseyChain (c : G.edgeSet → Bool) (ℓ : ℕ) : Prop :=
  ∃ H col, IsRamseyChain G c ℓ H col

/-- A Ramsey chain in which every `H i` is a star (all edges share a vertex). -/
def HasStarRamseyChain (c : G.edgeSet → Bool) (ℓ : ℕ) : Prop :=
  ∃ H col, IsRamseyChain G c ℓ H col ∧ ∀ i, 1 ≤ i → i ≤ ℓ → ∃ w, ∀ e ∈ (H i).edgeSet, w ∈ e

/-- `AR_c(G)`: the maximum length of a Ramsey chain for `c`. -/
noncomputable def ramseyIndexColoring (c : G.edgeSet → Bool) : ℕ :=
  sSup {ℓ | HasRamseyChain G c ℓ}

/-- `AR(G) = min_c AR_c(G)`. -/
noncomputable def ascendingRamseyIndex : ℕ := sInf (Set.range (ramseyIndexColoring G))

variable {G}

theorem hasRamseyChain_zero (c : G.edgeSet → Bool) : HasRamseyChain G c 0 := by
  unfold HasRamseyChain IsRamseyChain
  exact ⟨fun _ => ⊥, fun _ => true, fun i h1 h2 => absurd h1 (by omega),
    fun i h1 h2 => absurd h1 (by omega), fun i j h1 h2 => absurd h1 (by omega),
    fun i h1 h2 => absurd h1 (by omega)⟩

theorem HasRamseyChain.mono {c : G.edgeSet → Bool} {ℓ ℓ' : ℕ} (h : HasRamseyChain G c ℓ)
    (hl : ℓ' ≤ ℓ) : HasRamseyChain G c ℓ' := by
  obtain ⟨H, col, h1, h2, h3, h4⟩ := h
  exact ⟨H, col, fun i a b => h1 i a (by omega), fun i a b => h2 i a (by omega),
    fun i j a b c' d => h3 i j a (by omega) c' (by omega), fun i a b => h4 i a (by omega)⟩

theorem le_ramseyIndexColoring {c : G.edgeSet → Bool} {k : ℕ}
    (hb : BddAbove {ℓ | HasRamseyChain G c ℓ}) (h : HasRamseyChain G c k) :
    k ≤ ramseyIndexColoring G c :=
  le_csSup hb h

theorem ramseyIndexColoring_le {c : G.edgeSet → Bool} {k : ℕ}
    (h : ¬ HasRamseyChain G c (k + 1)) : ramseyIndexColoring G c ≤ k :=
  csSup_le ⟨0, hasRamseyChain_zero c⟩ fun ℓ hℓ => by
    by_contra hlt
    exact h (HasRamseyChain.mono hℓ (by omega))

theorem ascendingRamseyIndex_eq {k : ℕ} (hb : ∀ c, BddAbove {ℓ | HasRamseyChain G c ℓ})
    (hall : ∀ c, HasRamseyChain G c k) (c0 : G.edgeSet → Bool)
    (h0 : ¬ HasRamseyChain G c0 (k + 1)) : ascendingRamseyIndex G = k := by
  apply le_antisymm
  · exact (csInf_le (OrderBot.bddBelow _) (Set.mem_range_self c0)).trans
      (ramseyIndexColoring_le h0)
  · exact le_csInf ⟨_, Set.mem_range_self c0⟩ (by
      rintro _ ⟨c, rfl⟩
      exact le_ramseyIndexColoring (hb c) (hall c))

end Chains

/-! ## Structure of `S_x + S_y` -/

variable {x y : ℕ}

abbrev GV (x y : ℕ) := (Unit ⊕ Fin x) ⊕ (Unit ⊕ Fin y)

/-- Centre of `S_x`. -/
abbrev cu : GV x y := .inl (.inl ())
/-- Centre of `S_y`. -/
abbrev cv : GV x y := .inr (.inl ())
/-- Leaves. -/
abbrev lu (j : Fin x) : GV x y := .inl (.inr j)
abbrev lv (j : Fin y) : GV x y := .inr (.inr j)

theorem adj_cu_lu (j : Fin x) : (twoGalaxy x y).Adj cu (lu j) := by simp [twoGalaxy]
theorem adj_cv_lv (j : Fin y) : (twoGalaxy x y).Adj cv (lv j) := by simp [twoGalaxy]

theorem edge_cases {e : Sym2 (GV x y)} (he : e ∈ (twoGalaxy x y).edgeSet) :
    (∃ j, e = s(cu, lu j)) ∨ (∃ j, e = s(cv, lv j)) := by
  induction e using Sym2.ind with
  | h v w =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases v with ((⟨⟩ | j) | (⟨⟩ | j)) <;> rcases w with ((⟨⟩ | j') | (⟨⟩ | j')) <;>
      simp [twoGalaxy] at he
    · exact Or.inl ⟨j', rfl⟩
    · exact Or.inl ⟨j, Sym2.eq_swap⟩
    · exact Or.inr ⟨j', rfl⟩
    · exact Or.inr ⟨j, Sym2.eq_swap⟩

theorem adj_center {v w : GV x y} (h : (twoGalaxy x y).Adj v w) :
    v.isLeft = w.isLeft ∧ (v.isLeft = true → v = cu ∨ w = cu) ∧
      (v.isLeft = false → v = cv ∨ w = cv) := by
  rcases v with ((⟨⟩ | j) | (⟨⟩ | j)) <;> rcases w with ((⟨⟩ | j') | (⟨⟩ | j')) <;>
    simp [twoGalaxy] at h ⊢

open Classical in
/-- Leaves of `S_x` joined to the centre in `H`. -/
noncomputable def PU (H : (twoGalaxy x y).Subgraph) : Finset (Fin x) :=
  univ.filter fun j => H.Adj cu (lu j)

open Classical in
/-- Leaves of `S_y` joined to the centre in `H`. -/
noncomputable def PV (H : (twoGalaxy x y).Subgraph) : Finset (Fin y) :=
  univ.filter fun j => H.Adj cv (lv j)

theorem mem_PU {H : (twoGalaxy x y).Subgraph} {j : Fin x} : j ∈ PU H ↔ H.Adj cu (lu j) := by
  simp [PU]

theorem mem_PV {H : (twoGalaxy x y).Subgraph} {j : Fin y} : j ∈ PV H ↔ H.Adj cv (lv j) := by
  simp [PV]

theorem edgeSet_eq (H : (twoGalaxy x y).Subgraph) :
    H.edgeSet = (fun j => s(cu, lu j)) '' (↑(PU H) : Set (Fin x)) ∪
      (fun j => s(cv, lv j)) '' (↑(PV H) : Set (Fin y)) := by
  ext e
  constructor
  · intro he
    rcases edge_cases (H.edgeSet_subset he) with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨j, mem_PU.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp he), rfl⟩
    · exact Or.inr ⟨j, mem_PV.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp he), rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact SimpleGraph.Subgraph.mem_edgeSet.mpr (mem_PU.mp hj)
    · exact SimpleGraph.Subgraph.mem_edgeSet.mpr (mem_PV.mp hj)

theorem ncard_edgeSet (H : (twoGalaxy x y).Subgraph) :
    H.edgeSet.ncard = (PU H).card + (PV H).card := by
  have i1 : Function.Injective (fun j : Fin x => (s(cu, lu j) : Sym2 (GV x y))) := by
    intro j j' h; simpa using h
  have i2 : Function.Injective (fun j : Fin y => (s(cv, lv j) : Sym2 (GV x y))) := by
    intro j j' h; simpa using h
  have hd : Disjoint ((fun j : Fin x => (s(cu, lu j) : Sym2 (GV x y))) '' (↑(PU H) : Set (Fin x)))
      ((fun j : Fin y => (s(cv, lv j) : Sym2 (GV x y))) '' (↑(PV H) : Set (Fin y))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, _, rfl⟩ ⟨j', _, h⟩
    simp at h
  rw [edgeSet_eq, Set.ncard_union_eq hd, Set.ncard_image_of_injective _ i1,
    Set.ncard_image_of_injective _ i2, Set.ncard_coe_finset, Set.ncard_coe_finset]

theorem PU_disj {H K : (twoGalaxy x y).Subgraph} (h : Disjoint H.edgeSet K.edgeSet) :
    Disjoint (PU H) (PU K) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  exact Set.disjoint_left.mp h (SimpleGraph.Subgraph.mem_edgeSet.mpr (mem_PU.mp h1))
    (SimpleGraph.Subgraph.mem_edgeSet.mpr (mem_PU.mp h2))

theorem PV_disj {H K : (twoGalaxy x y).Subgraph} (h : Disjoint H.edgeSet K.edgeSet) :
    Disjoint (PV H) (PV K) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  exact Set.disjoint_left.mp h (SimpleGraph.Subgraph.mem_edgeSet.mpr (mem_PV.mp h1))
    (SimpleGraph.Subgraph.mem_edgeSet.mpr (mem_PV.mp h2))

theorem edge_disj {H K : (twoGalaxy x y).Subgraph} (hu : Disjoint (PU H) (PU K))
    (hv : Disjoint (PV H) (PV K)) : Disjoint H.edgeSet K.edgeSet := by
  rw [Set.disjoint_left]
  intro e h1 h2
  rcases edge_cases (H.edgeSet_subset h1) with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Finset.disjoint_left.mp hu (mem_PU.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp h1))
      (mem_PU.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp h2))
  · exact Finset.disjoint_left.mp hv (mem_PV.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp h1))
      (mem_PV.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp h2))

/-! ### Colour classes -/

theorem eu (j : Fin x) : s(cu, lu j) ∈ (twoGalaxy x y).edgeSet :=
  (SimpleGraph.mem_edgeSet _).mpr (adj_cu_lu j)
theorem ev (j : Fin y) : s(cv, lv j) ∈ (twoGalaxy x y).edgeSet :=
  (SimpleGraph.mem_edgeSet _).mpr (adj_cv_lv j)

/-- Red leaves at `u`, blue leaves at `u`, red leaves at `v`, blue leaves at `v`. -/
def RU (c : (twoGalaxy x y).edgeSet → Bool) : Finset (Fin x) :=
  univ.filter fun j => c ⟨_, eu j⟩ = true
def BU (c : (twoGalaxy x y).edgeSet → Bool) : Finset (Fin x) :=
  univ.filter fun j => c ⟨_, eu j⟩ = false
def RV (c : (twoGalaxy x y).edgeSet → Bool) : Finset (Fin y) :=
  univ.filter fun j => c ⟨_, ev j⟩ = true
def BV (c : (twoGalaxy x y).edgeSet → Bool) : Finset (Fin y) :=
  univ.filter fun j => c ⟨_, ev j⟩ = false

theorem RU_BU_disj (c : (twoGalaxy x y).edgeSet → Bool) : Disjoint (RU c) (BU c) := by
  rw [Finset.disjoint_left]; intro j h1 h2; simp only [RU, BU, mem_filter] at h1 h2; simp_all

theorem RV_BV_disj (c : (twoGalaxy x y).edgeSet → Bool) : Disjoint (RV c) (BV c) := by
  rw [Finset.disjoint_left]; intro j h1 h2; simp only [RV, BV, mem_filter] at h1 h2; simp_all

theorem RU_add_BU (c : (twoGalaxy x y).edgeSet → Bool) : (RU c).card + (BU c).card = x := by
  have hu : RU c ∪ BU c = univ := by
    ext j
    simp only [RU, BU, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases h : c ⟨_, eu j⟩ = true <;> simp [h]
  rw [← Finset.card_union_of_disjoint (RU_BU_disj c), hu, card_univ, Fintype.card_fin]

theorem RV_add_BV (c : (twoGalaxy x y).edgeSet → Bool) : (RV c).card + (BV c).card = y := by
  have hu : RV c ∪ BV c = univ := by
    ext j
    simp only [RV, BV, mem_union, mem_filter, mem_univ, true_and, iff_true]
    by_cases h : c ⟨_, ev j⟩ = true <;> simp [h]
  rw [← Finset.card_union_of_disjoint (RV_BV_disj c), hu, card_univ, Fintype.card_fin]

/-! ### Containment gives sorted shape containment -/

open Classical in
noncomputable def nbr (K : (twoGalaxy x y).Subgraph) (w : GV x y) : Finset (GV x y) :=
  univ.filter fun z => K.Adj w z

theorem mem_nbr {K : (twoGalaxy x y).Subgraph} {w z : GV x y} : z ∈ nbr K w ↔ K.Adj w z := by
  simp [nbr]

noncomputable def cnt (K : (twoGalaxy x y).Subgraph) : Bool → ℕ
  | true => (PU K).card
  | false => (PV K).card

theorem nbr_card_le (K : (twoGalaxy x y).Subgraph) (w : GV x y) :
    (nbr K w).card ≤ cnt K w.isLeft := by
  classical
  rcases w with ((⟨⟩ | j) | (⟨⟩ | j))
  · show _ ≤ (PU K).card
    calc (nbr K cu).card ≤ ((PU K).image (lu (y := y))).card := by
          apply Finset.card_le_card
          intro z hz
          rw [mem_nbr] at hz
          have hG := K.adj_sub hz
          rcases z with ((⟨⟩ | j') | (⟨⟩ | j')) <;> simp [twoGalaxy] at hG
          exact Finset.mem_image.mpr ⟨j', mem_PU.mpr hz, rfl⟩
      _ ≤ (PU K).card := Finset.card_image_le
  · show _ ≤ (PU K).card
    by_cases hj : K.Adj (lu j) cu
    · calc (nbr K (lu j)).card ≤ ({cu} : Finset (GV x y)).card := by
            apply Finset.card_le_card
            intro z hz
            rw [mem_nbr] at hz
            have hG := K.adj_sub hz
            rcases z with ((⟨⟩ | j') | (⟨⟩ | j')) <;> simp [twoGalaxy] at hG
            simp
        _ ≤ (PU K).card := by
            rw [Finset.card_singleton]
            exact Finset.card_pos.mpr ⟨j, mem_PU.mpr hj.symm⟩
    · calc (nbr K (lu j)).card ≤ (∅ : Finset (GV x y)).card := by
            apply Finset.card_le_card
            intro z hz
            rw [mem_nbr] at hz
            exfalso
            have hG := K.adj_sub hz
            rcases z with ((⟨⟩ | j') | (⟨⟩ | j')) <;> simp [twoGalaxy] at hG
            exact hj hz
        _ ≤ (PU K).card := by rw [Finset.card_empty]; exact Nat.zero_le _
  · show _ ≤ (PV K).card
    calc (nbr K cv).card ≤ ((PV K).image (lv (x := x))).card := by
          apply Finset.card_le_card
          intro z hz
          rw [mem_nbr] at hz
          have hG := K.adj_sub hz
          rcases z with ((⟨⟩ | j') | (⟨⟩ | j')) <;> simp [twoGalaxy] at hG
          exact Finset.mem_image.mpr ⟨j', mem_PV.mpr hz, rfl⟩
      _ ≤ (PV K).card := Finset.card_image_le
  · show _ ≤ (PV K).card
    by_cases hj : K.Adj (lv j) cv
    · calc (nbr K (lv j)).card ≤ ({cv} : Finset (GV x y)).card := by
            apply Finset.card_le_card
            intro z hz
            rw [mem_nbr] at hz
            have hG := K.adj_sub hz
            rcases z with ((⟨⟩ | j') | (⟨⟩ | j')) <;> simp [twoGalaxy] at hG
            simp
        _ ≤ (PV K).card := by
            rw [Finset.card_singleton]
            exact Finset.card_pos.mpr ⟨j, mem_PV.mpr hj.symm⟩
    · calc (nbr K (lv j)).card ≤ (∅ : Finset (GV x y)).card := by
            apply Finset.card_le_card
            intro z hz
            rw [mem_nbr] at hz
            exfalso
            have hG := K.adj_sub hz
            rcases z with ((⟨⟩ | j') | (⟨⟩ | j')) <;> simp [twoGalaxy] at hG
            exact hj hz
        _ ≤ (PV K).card := by rw [Finset.card_empty]; exact Nat.zero_le _

theorem card_nbr_map (H K : (twoGalaxy x y).Subgraph) (φ : SimpleGraph.Copy H.coe K.coe)
    (a : GV x y) (ha : a ∈ H.verts) : (nbr H a).card ≤ (nbr K (φ.toHom ⟨a, ha⟩).1).card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun z => if hz : z ∈ H.verts then (φ.toHom ⟨z, hz⟩).1 else z) ?_ ?_
  · intro z hz
    rw [Finset.mem_coe, mem_nbr] at hz
    have hzv : z ∈ H.verts := H.edge_vert hz.symm
    rw [Finset.mem_coe, mem_nbr]
    simp only [dif_pos hzv]
    exact φ.toHom.map_adj (show H.coe.Adj ⟨a, ha⟩ ⟨z, hzv⟩ from hz)
  · intro z1 hz1 z2 hz2 h
    rw [Finset.mem_coe, mem_nbr] at hz1 hz2
    have h1 : z1 ∈ H.verts := H.edge_vert hz1.symm
    have h2 : z2 ∈ H.verts := H.edge_vert hz2.symm
    simp only [dif_pos h1, dif_pos h2] at h
    exact congrArg Subtype.val (φ.injective (Subtype.ext h))

theorem PU_le_nbr (H : (twoGalaxy x y).Subgraph) : (PU H).card ≤ (nbr H cu).card := by
  classical
  calc (PU H).card = ((PU H).image (lu (y := y))).card :=
        (Finset.card_image_of_injective _ (fun a b h => by simpa using h)).symm
    _ ≤ _ := Finset.card_le_card (fun z hz => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact mem_nbr.mpr (mem_PU.mp hj))

theorem PV_le_nbr (H : (twoGalaxy x y).Subgraph) : (PV H).card ≤ (nbr H cv).card := by
  classical
  calc (PV H).card = ((PV H).image (lv (x := x))).card :=
        (Finset.card_image_of_injective _ (fun a b h => by simpa using h)).symm
    _ ≤ _ := Finset.card_le_card (fun z hz => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        exact mem_nbr.mpr (mem_PV.mp hj))

theorem sides_ne {H : (twoGalaxy x y).Subgraph} (f : H.verts → GV x y)
    (hf : ∀ p q, f p = f q → p.1 = q.1)
    (hadj : ∀ p q : H.verts, H.Adj p.1 q.1 → (twoGalaxy x y).Adj (f p) (f q))
    (p1 p2 q1 q2 : H.verts) (hp : H.Adj p1.1 p2.1) (hq : H.Adj q1.1 q2.1)
    (hpq : p1.1 ≠ q1.1 ∧ p1.1 ≠ q2.1 ∧ p2.1 ≠ q1.1 ∧ p2.1 ≠ q2.1) :
    (f p1).isLeft ≠ (f q1).isLeft := by
  intro heq
  obtain ⟨-, cp1, cp2⟩ := adj_center (hadj p1 p2 hp)
  obtain ⟨-, cq1, cq2⟩ := adj_center (hadj q1 q2 hq)
  obtain ⟨n11, n12, n21, n22⟩ := hpq
  cases hb : (f p1).isLeft
  · have e1 := cp2 hb
    have e2 := cq2 (heq.symm.trans hb)
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact n11 (hf _ _ (e1.trans e2.symm))
    · exact n12 (hf _ _ (e1.trans e2.symm))
    · exact n21 (hf _ _ (e1.trans e2.symm))
    · exact n22 (hf _ _ (e1.trans e2.symm))
  · have e1 := cp1 hb
    have e2 := cq1 (heq.symm.trans hb)
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact n11 (hf _ _ (e1.trans e2.symm))
    · exact n12 (hf _ _ (e1.trans e2.symm))
    · exact n21 (hf _ _ (e1.trans e2.symm))
    · exact n22 (hf _ _ (e1.trans e2.symm))

theorem copy_shape (H K : (twoGalaxy x y).Subgraph) (hc : H.coe.IsContained K.coe) :
    ((PU H).card ≤ (PU K).card ∧ (PV H).card ≤ (PV K).card) ∨
    ((PU H).card ≤ (PV K).card ∧ (PV H).card ≤ (PU K).card) := by
  obtain ⟨φ⟩ := hc
  let f : H.verts → GV x y := fun p => (φ.toHom p).1
  have hf : ∀ p q, f p = f q → p.1 = q.1 := fun p q h =>
    congrArg Subtype.val (φ.injective (Subtype.ext h))
  have hadj : ∀ p q : H.verts, H.Adj p.1 q.1 → (twoGalaxy x y).Adj (f p) (f q) :=
    fun p q h => K.adj_sub (φ.toHom.map_adj h)
  have bU : ∀ hm : cu ∈ H.verts, (PU H).card ≤ cnt K (f ⟨cu, hm⟩).isLeft := fun hm =>
    (PU_le_nbr H).trans ((card_nbr_map H K φ cu hm).trans (nbr_card_le K _))
  have bV : ∀ hm : cv ∈ H.verts, (PV H).card ≤ cnt K (f ⟨cv, hm⟩).isLeft := fun hm =>
    (PV_le_nbr H).trans ((card_nbr_map H K φ cv hm).trans (nbr_card_le K _))
  have cc : ∀ b, cnt K b = (PU K).card ∨ cnt K b = (PV K).card := by
    intro b; cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  by_cases hu : (PU H).card = 0
  · by_cases hv : (PV H).card = 0
    · left; omega
    · obtain ⟨j', hj'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hv)
      have hm : cv ∈ H.verts := H.edge_vert (mem_PV.mp hj')
      have := bV hm
      rcases cc (f ⟨cv, hm⟩).isLeft with h | h <;> omega
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu)
    have hmu : cu ∈ H.verts := H.edge_vert (mem_PU.mp hj)
    have hU := bU hmu
    by_cases hv : (PV H).card = 0
    · rcases cc (f ⟨cu, hmu⟩).isLeft with h | h <;> omega
    · obtain ⟨j', hj'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hv)
      have hmv : cv ∈ H.verts := H.edge_vert (mem_PV.mp hj')
      have hV := bV hmv
      have hne := sides_ne f hf hadj ⟨cu, hmu⟩ ⟨lu j, H.edge_vert (mem_PU.mp hj).symm⟩
        ⟨cv, hmv⟩ ⟨lv j', H.edge_vert (mem_PV.mp hj').symm⟩ (mem_PU.mp hj) (mem_PV.mp hj')
        (by simp)
      cases hb : (f ⟨cu, hmu⟩).isLeft
      · have hb' : (f ⟨cv, hmv⟩).isLeft = true := by
          cases h' : (f ⟨cv, hmv⟩).isLeft
          · exact absurd (hb.trans h'.symm) hne
          · rfl
        rw [hb] at hU; rw [hb'] at hV
        simp only [cnt] at hU hV
        right; omega
      · have hb' : (f ⟨cv, hmv⟩).isLeft = false := by
          cases h' : (f ⟨cv, hmv⟩).isLeft
          · rfl
          · exact absurd (hb.trans h'.symm) hne
        rw [hb] at hU; rw [hb'] at hV
        simp only [cnt] at hU hV
        left; omega

/-! ### Graph chain → capacity model -/

theorem sum_card_le {α : Type*} [DecidableEq α] (S : Finset α) (P : ℕ → Finset α) (ℓ : ℕ)
    (hsub : ∀ i ∈ Icc 1 ℓ, P i ⊆ S)
    (hdisj : ∀ i ∈ Icc 1 ℓ, ∀ j ∈ Icc 1 ℓ, i ≠ j → Disjoint (P i) (P j)) :
    ∑ i ∈ Icc 1 ℓ, (P i).card ≤ S.card := by
  rw [← Finset.card_biUnion (fun i hi j hj hij => hdisj i hi j hj hij)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

theorem load_le {α : Type*} [DecidableEq α] (Q : ℕ → Finset α) (col : ℕ → Bool) (ℓ : ℕ)
    (b : Bool) (S : Finset α) (hsub : ∀ i ∈ Icc 1 ℓ, col i = b → Q i ⊆ S)
    (hdisj : ∀ i ∈ Icc 1 ℓ, ∀ j ∈ Icc 1 ℓ, i ≠ j → Disjoint (Q i) (Q j)) :
    ∑ i ∈ Icc 1 ℓ, (if col i = b then (Q i).card else 0) ≤ S.card := by
  have := sum_card_le S (fun i => if col i = b then Q i else ∅) ℓ
    (fun i hi => by
      show (if col i = b then Q i else ∅) ⊆ S
      split_ifs with h
      · exact hsub i hi h
      · exact Finset.empty_subset _)
    (fun i hi j hj hij => by
      show Disjoint (if col i = b then Q i else ∅) (if col j = b then Q j else ∅)
      split_ifs
      · exact hdisj i hi j hj hij
      all_goals simp)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
  show _ = (if col i = b then Q i else ∅).card
  split_ifs <;> simp

theorem chain_to_model {c : (twoGalaxy x y).edgeSet → Bool} {ℓ : ℕ}
    {H : ℕ → (twoGalaxy x y).Subgraph} {col : ℕ → Bool}
    (hc : IsRamseyChain (twoGalaxy x y) c ℓ H col) :
    FunChain (RU c).card (BU c).card (RV c).card (BV c).card ℓ
      (fun i => ⟨col i, (PU (H i)).card, (PV (H i)).card⟩) := by
  classical
  obtain ⟨hmono, hcard, hdisj, hcont⟩ := hc
  have colU : ∀ i ∈ Icc 1 ℓ, ∀ j ∈ PU (H i), c ⟨_, eu j⟩ = col i := fun i hi j hj =>
    hmono i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 _ (mem_PU.mp hj)
  have colV : ∀ i ∈ Icc 1 ℓ, ∀ j ∈ PV (H i), c ⟨_, ev j⟩ = col i := fun i hi j hj =>
    hmono i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 _ (mem_PV.mp hj)
  have dU : ∀ i ∈ Icc 1 ℓ, ∀ j ∈ Icc 1 ℓ, i ≠ j → Disjoint (PU (H i)) (PU (H j)) :=
    fun i hi j hj hij => PU_disj (hdisj i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
      (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hij)
  have dV : ∀ i ∈ Icc 1 ℓ, ∀ j ∈ Icc 1 ℓ, i ≠ j → Disjoint (PV (H i)) (PV (H j)) :=
    fun i hi j hj hij => PV_disj (hdisj i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
      (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hij)
  refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, ?_, ?_, ?_, ?_⟩
  · show (PU (H i)).card + (PV (H i)).card = i
    rw [← ncard_edgeSet]; exact hcard i h1 h2
  · have := copy_shape _ _ (hcont i h1 h2)
    show max (PU (H i)).card (PV (H i)).card ≤ max (PU (H (i + 1))).card (PV (H (i + 1))).card ∧
      min (PU (H i)).card (PV (H i)).card ≤ min (PU (H (i + 1))).card (PV (H (i + 1))).card
    omega
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (load_le (fun i => PU (H i)) col ℓ true (RU c) (fun i hi hb j hj => ?_) dU)
    · rfl
    · simp only [RU, mem_filter, mem_univ, true_and]; rw [colU i hi j hj, hb]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (load_le (fun i => PU (H i)) col ℓ false (BU c) (fun i hi hb j hj => ?_) dU)
    · show (if col i = true then 0 else _) = _
      cases col i <;> rfl
    · simp only [BU, mem_filter, mem_univ, true_and]; rw [colU i hi j hj, hb]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (load_le (fun i => PV (H i)) col ℓ true (RV c) (fun i hi hb j hj => ?_) dV)
    · rfl
    · simp only [RV, mem_filter, mem_univ, true_and]; rw [colV i hi j hj, hb]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (load_le (fun i => PV (H i)) col ℓ false (BV c) (fun i hi hb j hj => ?_) dV)
    · show (if col i = true then 0 else _) = _
      cases col i <;> rfl
    · simp only [BV, mem_filter, mem_univ, true_and]; rw [colV i hi j hj, hb]

/-! ### Capacity model → graph chain -/

theorem choose_slices {α : Type*} [DecidableEq α] (S : Finset α) (w : ℕ → ℕ) :
    ∀ ℓ, ∑ i ∈ Icc 1 ℓ, w i ≤ S.card →
      ∃ P : ℕ → Finset α, (∀ i, P i ⊆ S) ∧ (∀ i ∈ Icc 1 ℓ, (P i).card = w i) ∧
        (∀ i ∈ Icc 1 ℓ, ∀ j ∈ Icc 1 ℓ, i ≠ j → Disjoint (P i) (P j))
  | 0, _ => ⟨fun _ => ∅, fun _ => Finset.empty_subset _, by simp, by simp⟩
  | ℓ + 1, h => by
    rw [Finset.sum_Icc_succ_top (show 1 ≤ ℓ + 1 by omega)] at h
    obtain ⟨P, h1, h2, h3⟩ := choose_slices S w ℓ (by omega)
    have hU : ((Icc 1 ℓ).biUnion P).card = ∑ i ∈ Icc 1 ℓ, w i := by
      rw [Finset.card_biUnion (fun i hi j hj hij => h3 i hi j hj hij)]
      exact Finset.sum_congr rfl h2
    have hUS : (Icc 1 ℓ).biUnion P ⊆ S := Finset.biUnion_subset.mpr (fun i _ => h1 i)
    have hcard : w (ℓ + 1) ≤ (S \ (Icc 1 ℓ).biUnion P).card := by
      rw [Finset.card_sdiff_of_subset hUS]; omega
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hcard
    have key : ∀ i ∈ Icc 1 ℓ, Disjoint Q (P i) := fun i hi =>
      Finset.sdiff_disjoint.mono hQ (Finset.subset_biUnion_of_mem P hi)
    refine ⟨fun i => if i = ℓ + 1 then Q else P i, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs
      · exact hQ.trans Finset.sdiff_subset
      · exact h1 i
    · intro i hi
      dsimp only
      split_ifs with h
      · subst h; exact hQc
      · exact h2 i (by simp only [mem_Icc] at hi ⊢; omega)
    · intro i hi j hj hij
      dsimp only
      have hi' := mem_Icc.mp hi
      have hj' := mem_Icc.mp hj
      split_ifs with e1 e2 e2
      · exact absurd (e1.trans e2.symm) hij
      · exact key j (mem_Icc.mpr ⟨hj'.1, by omega⟩)
      · exact (key i (mem_Icc.mpr ⟨hi'.1, by omega⟩)).symm
      · exact h3 i (mem_Icc.mpr ⟨hi'.1, by omega⟩) j (mem_Icc.mpr ⟨hj'.1, by omega⟩) hij

/-- Adjacency of the subgraph with leaf sets `Su` at `u` and `Sv` at `v`. -/
def sAdj (Su : Finset (Fin x)) (Sv : Finset (Fin y)) : GV x y → GV x y → Prop
  | .inl (.inl _), .inl (.inr j) => j ∈ Su
  | .inl (.inr j), .inl (.inl _) => j ∈ Su
  | .inr (.inl _), .inr (.inr j) => j ∈ Sv
  | .inr (.inr j), .inr (.inl _) => j ∈ Sv
  | _, _ => False

/-- The subgraph `S_{|Su|} + S_{|Sv|}` on the leaf sets `Su`, `Sv`. -/
def mkSub (Su : Finset (Fin x)) (Sv : Finset (Fin y)) : (twoGalaxy x y).Subgraph where
  verts := {w | ∃ z, sAdj Su Sv w z}
  Adj := sAdj Su Sv
  adj_sub := by
    intro v w h
    rcases v with ((_ | j) | (_ | j)) <;> rcases w with ((_ | j') | (_ | j')) <;>
      simp [sAdj, twoGalaxy] at h ⊢
  edge_vert := fun {_ w} h => ⟨w, h⟩
  symm := ⟨fun v w h => by
    rcases v with ((_ | j) | (_ | j)) <;> rcases w with ((_ | j') | (_ | j')) <;>
      simp_all [sAdj]⟩

theorem PU_mkSub (Su : Finset (Fin x)) (Sv : Finset (Fin y)) : PU (mkSub Su Sv) = Su := by
  ext j; simp [PU, mkSub, sAdj]

theorem PV_mkSub (Su : Finset (Fin x)) (Sv : Finset (Fin y)) : PV (mkSub Su Sv) = Sv := by
  ext j; simp [PV, mkSub, sAdj]

theorem lu_mem_verts {Su : Finset (Fin x)} {Sv : Finset (Fin y)} {j : Fin x} :
    (Sum.inl (Sum.inr j) : GV x y) ∈ (mkSub Su Sv).verts ↔ j ∈ Su := by
  constructor
  · rintro ⟨z, hz⟩
    rcases z with ((_ | j') | (_ | j')) <;> first | exact hz | exact absurd hz (by simp [sAdj])
  · intro h; exact ⟨cu, h⟩

theorem lv_mem_verts {Su : Finset (Fin x)} {Sv : Finset (Fin y)} {j : Fin y} :
    (Sum.inr (Sum.inr j) : GV x y) ∈ (mkSub Su Sv).verts ↔ j ∈ Sv := by
  constructor
  · rintro ⟨z, hz⟩
    rcases z with ((_ | j') | (_ | j')) <;> first | exact hz | exact absurd hz (by simp [sAdj])
  · intro h; exact ⟨cv, h⟩

theorem mkSub_contained_of_map {Su Su' : Finset (Fin x)} {Sv Sv' : Finset (Fin y)}
    (F : GV x y → GV x y) (hadj : ∀ a b, sAdj Su Sv a b → sAdj Su' Sv' (F a) (F b))
    (hinj : ∀ a b, a ∈ (mkSub Su Sv).verts → b ∈ (mkSub Su Sv).verts → F a = F b → a = b) :
    (mkSub Su Sv).coe.IsContained (mkSub Su' Sv').coe := by
  have hv : ∀ a : (mkSub Su Sv).verts, F a.1 ∈ (mkSub Su' Sv').verts := by
    rintro ⟨a, z, hz⟩
    exact ⟨F z, hadj _ _ hz⟩
  let φ : (mkSub Su Sv).coe →g (mkSub Su' Sv').coe :=
    { toFun := fun a => ⟨F a.1, hv a⟩
      map_rel' := fun {a b} h => hadj _ _ h }
  exact ⟨φ.toCopy (fun a b h => Subtype.ext (hinj _ _ a.2 b.2 (congrArg Subtype.val h)))⟩

def mapS {Su Su' : Finset (Fin x)} {Sv Sv' : Finset (Fin y)} (e1 : Su ↪ Su') (e2 : Sv ↪ Sv') :
    GV x y → GV x y
  | .inl (.inl u) => .inl (.inl u)
  | .inl (.inr j) => if h : j ∈ Su then .inl (.inr (e1 ⟨j, h⟩).1) else .inl (.inr j)
  | .inr (.inl u) => .inr (.inl u)
  | .inr (.inr j) => if h : j ∈ Sv then .inr (.inr (e2 ⟨j, h⟩).1) else .inr (.inr j)

def mapX {Su Su' : Finset (Fin x)} {Sv Sv' : Finset (Fin y)} (e1 : Su ↪ Sv') (e2 : Sv ↪ Su') :
    GV x y → GV x y
  | .inl (.inl _) => .inr (.inl ())
  | .inl (.inr j) => if h : j ∈ Su then .inr (.inr (e1 ⟨j, h⟩).1) else .inl (.inr j)
  | .inr (.inl _) => .inl (.inl ())
  | .inr (.inr j) => if h : j ∈ Sv then .inl (.inr (e2 ⟨j, h⟩).1) else .inr (.inr j)

theorem mkSub_contained {Su Su' : Finset (Fin x)} {Sv Sv' : Finset (Fin y)}
    (h : (Su.card ≤ Su'.card ∧ Sv.card ≤ Sv'.card) ∨ (Su.card ≤ Sv'.card ∧ Sv.card ≤ Su'.card)) :
    (mkSub Su Sv).coe.IsContained (mkSub Su' Sv').coe := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨e1⟩ := Function.Embedding.nonempty_of_card_le (α := Su) (β := Su')
      (by simpa using h1)
    obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Sv) (β := Sv')
      (by simpa using h2)
    refine mkSub_contained_of_map (mapS e1 e2) ?_ ?_
    · intro a b hab
      rcases a with ((_ | j) | (_ | j)) <;> rcases b with ((_ | j') | (_ | j')) <;>
        simp only [sAdj] at hab <;> simp [mapS, sAdj, hab]
    · intro a b ha hb hab
      rcases a with ((_ | j) | (_ | j)) <;> rcases b with ((_ | j') | (_ | j')) <;>
        simp_all [mapS, lu_mem_verts, lv_mem_verts]
  · obtain ⟨e1⟩ := Function.Embedding.nonempty_of_card_le (α := Su) (β := Sv')
      (by simpa using h1)
    obtain ⟨e2⟩ := Function.Embedding.nonempty_of_card_le (α := Sv) (β := Su')
      (by simpa using h2)
    refine mkSub_contained_of_map (mapX e1 e2) ?_ ?_
    · intro a b hab
      rcases a with ((_ | j) | (_ | j)) <;> rcases b with ((_ | j') | (_ | j')) <;>
        simp only [sAdj] at hab <;> simp [mapX, sAdj, hab]
    · intro a b ha hb hab
      rcases a with ((_ | j) | (_ | j)) <;> rcases b with ((_ | j') | (_ | j')) <;>
        simp_all [mapX, lu_mem_verts, lv_mem_verts]

theorem model_to_chain (c : (twoGalaxy x y).edgeSet → Bool) (ℓ : ℕ) (f : ℕ → Level)
    (hf : FunChain (RU c).card (BU c).card (RV c).card (BV c).card ℓ f) :
    ∃ H : ℕ → (twoGalaxy x y).Subgraph, IsRamseyChain (twoGalaxy x y) c ℓ H (fun i => (f i).col) ∧
      ∀ i, 1 ≤ i → i ≤ ℓ → (PU (H i)).card = (f i).p ∧ (PV (H i)).card = (f i).q := by
  classical
  obtain ⟨hpq, hsh, hA, hB, hC, hD⟩ := hf
  obtain ⟨P1, s1, c1, d1⟩ := choose_slices (RU c) (fun i => (f i).ru) ℓ hA
  obtain ⟨P2, s2, c2, d2⟩ := choose_slices (BU c) (fun i => (f i).bu) ℓ hB
  obtain ⟨P3, s3, c3, d3⟩ := choose_slices (RV c) (fun i => (f i).rv) ℓ hC
  obtain ⟨P4, s4, c4, d4⟩ := choose_slices (BV c) (fun i => (f i).bv) ℓ hD
  let Su : ℕ → Finset (Fin x) := fun i => if (f i).col then P1 i else P2 i
  let Sv : ℕ → Finset (Fin y) := fun i => if (f i).col then P3 i else P4 i
  have cardU : ∀ i ∈ Icc 1 ℓ, (Su i).card = (f i).p := by
    intro i hi
    by_cases h : (f i).col = true
    · show (if (f i).col = true then P1 i else P2 i).card = _
      rw [if_pos h, c1 i hi]; simp [Level.ru, h]
    · show (if (f i).col = true then P1 i else P2 i).card = _
      rw [if_neg h, c2 i hi]; simp [Level.bu, h]
  have cardV : ∀ i ∈ Icc 1 ℓ, (Sv i).card = (f i).q := by
    intro i hi
    by_cases h : (f i).col = true
    · show (if (f i).col = true then P3 i else P4 i).card = _
      rw [if_pos h, c3 i hi]; simp [Level.rv, h]
    · show (if (f i).col = true then P3 i else P4 i).card = _
      rw [if_neg h, c4 i hi]; simp [Level.bv, h]
  have disjU : ∀ i ∈ Icc 1 ℓ, ∀ j ∈ Icc 1 ℓ, i ≠ j → Disjoint (Su i) (Su j) := by
    intro i hi j hj hij
    show Disjoint (if (f i).col = true then P1 i else P2 i) (if (f j).col = true then P1 j else P2 j)
    by_cases h1 : (f i).col = true <;> by_cases h2 : (f j).col = true <;>
      simp only [h1, h2, if_true, if_false, Bool.false_eq_true]
    · exact d1 i hi j hj hij
    · exact (RU_BU_disj c).mono (s1 i) (s2 j)
    · exact (RU_BU_disj c).symm.mono (s2 i) (s1 j)
    · exact d2 i hi j hj hij
  have disjV : ∀ i ∈ Icc 1 ℓ, ∀ j ∈ Icc 1 ℓ, i ≠ j → Disjoint (Sv i) (Sv j) := by
    intro i hi j hj hij
    show Disjoint (if (f i).col = true then P3 i else P4 i) (if (f j).col = true then P3 j else P4 j)
    by_cases h1 : (f i).col = true <;> by_cases h2 : (f j).col = true <;>
      simp only [h1, h2, if_true, if_false, Bool.false_eq_true]
    · exact d3 i hi j hj hij
    · exact (RV_BV_disj c).mono (s3 i) (s4 j)
    · exact (RV_BV_disj c).symm.mono (s4 i) (s3 j)
    · exact d4 i hi j hj hij
  refine ⟨fun i => mkSub (Su i) (Sv i), ⟨?_, ?_, ?_, ?_⟩, fun i h1 h2 => ?_⟩
  · intro i h1 h2 e he
    rcases edge_cases ((mkSub (Su i) (Sv i)).edgeSet_subset he) with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hj : j ∈ Su i := by
        rw [← PU_mkSub (Su i) (Sv i)]; exact mem_PU.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp he)
      by_cases h : (f i).col = true
      · have : j ∈ RU c := s1 i (by simpa [Su, h] using hj)
        simp only [RU, mem_filter, mem_univ, true_and] at this
        exact this.trans h.symm
      · have : j ∈ BU c := s2 i (by simpa [Su, h] using hj)
        simp only [BU, mem_filter, mem_univ, true_and] at this
        simp only [Bool.not_eq_true] at h
        exact this.trans h.symm
    · have hj : j ∈ Sv i := by
        rw [← PV_mkSub (Su i) (Sv i)]; exact mem_PV.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp he)
      by_cases h : (f i).col = true
      · have : j ∈ RV c := s3 i (by simpa [Sv, h] using hj)
        simp only [RV, mem_filter, mem_univ, true_and] at this
        exact this.trans h.symm
      · have : j ∈ BV c := s4 i (by simpa [Sv, h] using hj)
        simp only [BV, mem_filter, mem_univ, true_and] at this
        simp only [Bool.not_eq_true] at h
        exact this.trans h.symm
  · intro i h1 h2
    have hi : i ∈ Icc 1 ℓ := mem_Icc.mpr ⟨h1, h2⟩
    rw [ncard_edgeSet, PU_mkSub, PV_mkSub, cardU i hi, cardV i hi]
    exact hpq i h1 h2
  · intro i j h1 h2 h3 h4 hij
    have hu : Disjoint (PU (mkSub (Su i) (Sv i))) (PU (mkSub (Su j) (Sv j))) := by
      rw [PU_mkSub, PU_mkSub]
      exact disjU i (mem_Icc.mpr ⟨h1, h2⟩) j (mem_Icc.mpr ⟨h3, h4⟩) hij
    have hv : Disjoint (PV (mkSub (Su i) (Sv i))) (PV (mkSub (Su j) (Sv j))) := by
      rw [PV_mkSub, PV_mkSub]
      exact disjV i (mem_Icc.mpr ⟨h1, h2⟩) j (mem_Icc.mpr ⟨h3, h4⟩) hij
    exact edge_disj hu hv
  · intro i h1 h2
    apply mkSub_contained
    have hs := hsh i h1 h2
    unfold ShapeLE at hs
    rw [cardU i (mem_Icc.mpr ⟨h1, by omega⟩), cardU (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩),
      cardV i (mem_Icc.mpr ⟨h1, by omega⟩), cardV (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)]
    omega
  · simp only [PU_mkSub, PV_mkSub]
    exact ⟨cardU i (mem_Icc.mpr ⟨h1, h2⟩), cardV i (mem_Icc.mpr ⟨h1, h2⟩)⟩

/-- Bridge: genuine Ramsey chains in `S_x + S_y` are exactly capacity-model chains. -/
theorem hasRamseyChain_twoGalaxy_iff (c : (twoGalaxy x y).edgeSet → Bool) (ℓ : ℕ) :
    HasRamseyChain (twoGalaxy x y) c ℓ ↔
      CapacityChain (RU c).card (BU c).card (RV c).card (BV c).card ℓ := by
  constructor
  · rintro ⟨H, col, h⟩
    exact ⟨_, chain_to_model h⟩
  · rintro ⟨f, hf⟩
    obtain ⟨H, hH, -⟩ := model_to_chain c ℓ f hf
    exact ⟨H, _, hH⟩

/-! ### Star chains -/

theorem star_of_common {H : (twoGalaxy x y).Subgraph} {w : GV x y}
    (hw : ∀ e ∈ H.edgeSet, w ∈ e) : (PU H).card = 0 ∨ (PV H).card = 0 := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne.1)
  obtain ⟨j', hj'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne.2)
  have h1 := hw _ (SimpleGraph.Subgraph.mem_edgeSet.mpr (mem_PU.mp hj))
  have h2 := hw _ (SimpleGraph.Subgraph.mem_edgeSet.mpr (mem_PV.mp hj'))
  rw [Sym2.mem_iff] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp at h2

theorem common_of_star {H : (twoGalaxy x y).Subgraph} (h : (PU H).card = 0 ∨ (PV H).card = 0) :
    ∃ w, ∀ e ∈ H.edgeSet, w ∈ e := by
  rcases h with h | h
  · refine ⟨cv, fun e he => ?_⟩
    rcases edge_cases (H.edgeSet_subset he) with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd (mem_PU.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp he)) (by rw [Finset.card_eq_zero.mp h]; simp)
    · exact Sym2.mem_mk_left _ _
  · refine ⟨cu, fun e he => ?_⟩
    rcases edge_cases (H.edgeSet_subset he) with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Sym2.mem_mk_left _ _
    · exact absurd (mem_PV.mpr (SimpleGraph.Subgraph.mem_edgeSet.mp he)) (by rw [Finset.card_eq_zero.mp h]; simp)

theorem star_step (n : ℕ) (l : Level) (A B C D : ℕ) (hpq : l.p + l.q = n + 1)
    (hs : l.p = 0 ∨ l.q = 0) (h : StarP n A B C D) :
    StarP (n + 1) (A + l.ru) (B + l.bu) (C + l.rv) (D + l.bv) := by
  rcases l with ⟨_ | _, p, q⟩ <;> dsimp only at hpq hs <;> rw [StarP_succ] <;>
    simp only [Level.ru, Level.bu, Level.rv, Level.bv, Bool.false_eq_true, if_true, if_false]
  · rcases hs with hs | hs
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, StarP.mono _ _ _ _ _ _ _ _ _ h (by omega) (by omega)
        (by omega) (by omega)⟩))
    · exact Or.inr (Or.inl ⟨by omega, StarP.mono _ _ _ _ _ _ _ _ _ h (by omega) (by omega)
        (by omega) (by omega)⟩)
  · rcases hs with hs | hs
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, StarP.mono _ _ _ _ _ _ _ _ _ h (by omega) (by omega)
        (by omega) (by omega)⟩))
    · exact Or.inl ⟨by omega, StarP.mono _ _ _ _ _ _ _ _ _ h (by omega) (by omega)
        (by omega) (by omega)⟩

theorem fun_to_starP (f : ℕ → Level) :
    ∀ n, (∀ i, 1 ≤ i → i ≤ n → (f i).p + (f i).q = i ∧ ((f i).p = 0 ∨ (f i).q = 0)) →
      StarP n (∑ i ∈ Icc 1 n, (f i).ru) (∑ i ∈ Icc 1 n, (f i).bu) (∑ i ∈ Icc 1 n, (f i).rv)
        (∑ i ∈ Icc 1 n, (f i).bv)
  | 0, _ => trivial
  | n + 1, h => by
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
    obtain ⟨h1, h2⟩ := h (n + 1) (by omega) le_rfl
    exact star_step n _ _ _ _ _ h1 h2 (fun_to_starP f n (fun i a b => h i a (by omega)))

theorem starP_to_fun : ∀ n a b c d, StarP n a b c d →
    ∃ f : ℕ → Level, (∀ i, 1 ≤ i → i ≤ n → (f i).p + (f i).q = i ∧ ((f i).p = 0 ∨ (f i).q = 0)) ∧
      (∑ i ∈ Icc 1 n, (f i).ru) ≤ a ∧ (∑ i ∈ Icc 1 n, (f i).bu) ≤ b ∧
      (∑ i ∈ Icc 1 n, (f i).rv) ≤ c ∧ (∑ i ∈ Icc 1 n, (f i).bv) ≤ d
  | 0, _, _, _, _, _ => ⟨fun _ => ⟨true, 0, 0⟩, fun i h1 h2 => absurd h1 (by omega),
      by simp, by simp, by simp, by simp⟩
  | n + 1, a, b, c, d, h => by
    rw [StarP_succ] at h
    have ext : ∀ (l : Level) (a' b' c' d' : ℕ), l.p + l.q = n + 1 → (l.p = 0 ∨ l.q = 0) →
        StarP n a' b' c' d' → a' + l.ru ≤ a → b' + l.bu ≤ b → c' + l.rv ≤ c → d' + l.bv ≤ d →
        ∃ f : ℕ → Level, (∀ i, 1 ≤ i → i ≤ n + 1 → (f i).p + (f i).q = i ∧
          ((f i).p = 0 ∨ (f i).q = 0)) ∧
          (∑ i ∈ Icc 1 (n + 1), (f i).ru) ≤ a ∧ (∑ i ∈ Icc 1 (n + 1), (f i).bu) ≤ b ∧
          (∑ i ∈ Icc 1 (n + 1), (f i).rv) ≤ c ∧ (∑ i ∈ Icc 1 (n + 1), (f i).bv) ≤ d := by
      intro l a' b' c' d' hl hs hp ha hb hc hd
      obtain ⟨f, hf, h1, h2, h3, h4⟩ := starP_to_fun n a' b' c' d' hp
      refine ⟨fun i => if i = n + 1 then l else f i, fun i i1 i2 => ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only
        by_cases hi : i = n + 1
        · rw [if_pos hi, hi]; exact ⟨hl, hs⟩
        · rw [if_neg hi]; exact hf i i1 (by omega)
      · rw [sum_upd f l n Level.ru]; omega
      · rw [sum_upd f l n Level.bu]; omega
      · rw [sum_upd f l n Level.rv]; omega
      · rw [sum_upd f l n Level.bv]; omega
    rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
    · exact ext ⟨true, n + 1, 0⟩ _ _ _ _ rfl (Or.inr rfl) h
        (by simp [Level.ru]; omega) (by simp [Level.bu]) (by simp [Level.rv]) (by simp [Level.bv])
    · exact ext ⟨false, n + 1, 0⟩ _ _ _ _ rfl (Or.inr rfl) h
        (by simp [Level.ru]) (by simp [Level.bu]; omega) (by simp [Level.rv]) (by simp [Level.bv])
    · exact ext ⟨true, 0, n + 1⟩ _ _ _ _ (by simp) (Or.inl rfl) h
        (by simp [Level.ru]) (by simp [Level.bu]) (by simp [Level.rv]; omega) (by simp [Level.bv])
    · exact ext ⟨false, 0, n + 1⟩ _ _ _ _ (by simp) (Or.inl rfl) h
        (by simp [Level.ru]) (by simp [Level.bu]) (by simp [Level.rv]) (by simp [Level.bv]; omega)

/-- Bridge for star chains: a star Ramsey chain of length `k` exists iff `1, …, k` pack into
the four colour classes. -/
theorem hasStarRamseyChain_twoGalaxy_iff (c : (twoGalaxy x y).edgeSet → Bool) (k : ℕ) :
    HasStarRamseyChain (twoGalaxy x y) c k ↔
      StarP k (RU c).card (BU c).card (RV c).card (BV c).card := by
  constructor
  · rintro ⟨H, col, hc, hst⟩
    obtain ⟨hpq, -, hA, hB, hC, hD⟩ := chain_to_model hc
    refine StarP.mono _ _ _ _ _ _ _ _ _ (fun_to_starP _ k (fun i h1 h2 => ⟨hpq i h1 h2, ?_⟩))
      hA hB hC hD
    obtain ⟨w, hw⟩ := hst i h1 h2
    exact star_of_common hw
  · intro h
    obtain ⟨f, hf, hA, hB, hC, hD⟩ := starP_to_fun k _ _ _ _ h
    have hfc : FunChain (RU c).card (BU c).card (RV c).card (BV c).card k f := by
      refine ⟨fun i h1 h2 => (hf i h1 h2).1, fun i h1 h2 => ?_, hA, hB, hC, hD⟩
      obtain ⟨p1, s1⟩ := hf i h1 (by omega)
      obtain ⟨p2, s2⟩ := hf (i + 1) (by omega) (by omega)
      unfold ShapeLE; omega
    obtain ⟨H, hH, hcard⟩ := model_to_chain c k f hfc
    refine ⟨H, _, hH, fun i h1 h2 => common_of_star ?_⟩
    obtain ⟨e1, e2⟩ := hcard i h1 h2
    rw [e1, e2]; exact (hf i h1 h2).2

/-! ### A colouring with prescribed red counts -/

def gcol (a b : ℕ) : GV x y → Bool
  | .inl (.inr j) => decide (j.val < a)
  | .inr (.inr j) => decide (j.val < b)
  | _ => false

/-- Red exactly on the first `a` leaves of `S_x` and the first `b` leaves of `S_y`. -/
def colOf (a b : ℕ) : (twoGalaxy x y).edgeSet → Bool := fun e =>
  Sym2.lift ⟨fun v w => gcol a b v || gcol a b w, fun _ _ => Bool.or_comm _ _⟩ e.1

theorem RU_colOf (a b : ℕ) (ha : a ≤ x) : (RU (colOf (x := x) (y := y) a b)).card = a := by
  have : RU (colOf (x := x) (y := y) a b) = univ.filter (fun j : Fin x => j.val < a) := by
    ext j; simp [RU, colOf, gcol]
  rw [this, Fin.card_filter_val_lt]; omega

theorem RV_colOf (a b : ℕ) (hb : b ≤ y) : (RV (colOf (x := x) (y := y) a b)).card = b := by
  have : RV (colOf (x := x) (y := y) a b) = univ.filter (fun j : Fin y => j.val < b) := by
    ext j; simp [RV, colOf, gcol]
  rw [this, Fin.card_filter_val_lt]; omega

/-! ## Main theorems -/

theorem capacities_surj (a b : ℕ) (ha : a ≤ x) (hb : b ≤ y) :
    ∃ c : (twoGalaxy x y).edgeSet → Bool, (RU c).card = a ∧ (BU c).card = x - a ∧
      (RV c).card = b ∧ (BV c).card = y - b := by
  refine ⟨colOf a b, RU_colOf a b ha, ?_, RV_colOf a b hb, ?_⟩
  · have := RU_add_BU (colOf (x := x) (y := y) a b); have := RU_colOf (x := x) (y := y) a b ha
    omega
  · have := RV_add_BV (colOf (x := x) (y := y) a b); have := RV_colOf (x := x) (y := y) a b hb
    omega

theorem chain_iff_mchain (c : (twoGalaxy x y).edgeSet → Bool) (ℓ : ℕ) :
    HasRamseyChain (twoGalaxy x y) c ℓ ↔
      MChain (RU c).card (BU c).card (RV c).card (BV c).card ℓ :=
  (hasRamseyChain_twoGalaxy_iff c ℓ).trans (capacityChain_iff_mchain _ _ _ _ _)

theorem bdd_twoGalaxy (c : (twoGalaxy x y).edgeSet → Bool) :
    BddAbove {ℓ | HasRamseyChain (twoGalaxy x y) c ℓ} :=
  ⟨x + y, fun ℓ hℓ => by
    have h1 := ((chain_iff_mchain c ℓ).mp hℓ).upper
    have h2 := le_T ℓ
    have h3 := RU_add_BU c
    have h4 := RV_add_BV c
    omega⟩

/-- Upper bound: `AR(S_x + S_y) ≤ k` whenever `x + y < T_{k+1}` (too few edges for a chain of
length `k + 1`). -/
theorem ascendingRamseyIndex_le_k (x y k : ℕ) (hhi : x + y < (k + 1) * (k + 2) / 2) :
    ascendingRamseyIndex (twoGalaxy x y) ≤ k := by
  rw [show (k + 1) * (k + 2) / 2 = T (k + 1) from rfl] at hhi
  refine (csInf_le (OrderBot.bddBelow _) (Set.mem_range_self (colOf 0 0))).trans
    (ramseyIndexColoring_le ?_)
  rw [chain_iff_mchain]
  intro h
  have := h.upper
  have := RU_add_BU (colOf (x := x) (y := y) 0 0)
  have := RV_add_BV (colOf (x := x) (y := y) 0 0)
  omega

/-- Upper bound `k - 1` for `x + y = T_k`, `1 ≤ x ≤ k - 2`: the colouring whose red edges form
`2 S_1` (one red edge at each centre) has no Ramsey chain of length `k`. -/
theorem ascendingRamseyIndex_le_k_sub_one (x y k : ℕ) (hx : 1 ≤ x) (hxk : x ≤ k - 2)
    (hm : x + y = k * (k + 1) / 2) : ascendingRamseyIndex (twoGalaxy x y) ≤ k - 1 := by
  rw [show k * (k + 1) / 2 = T k from rfl] at hm
  have hT := le_T k
  refine (csInf_le (OrderBot.bddBelow _) (Set.mem_range_self (colOf 1 1))).trans
    (ramseyIndexColoring_le ?_)
  rw [chain_iff_mchain, show k - 1 + 1 = k by omega]
  have e1 := RU_colOf (x := x) (y := y) 1 1 hx
  have e2 := RV_colOf (x := x) (y := y) 1 1 (by omega)
  have h1 := RU_add_BU (colOf (x := x) (y := y) 1 1)
  have h2 := RV_add_BV (colOf (x := x) (y := y) 1 1)
  have e3 : (BU (colOf (x := x) (y := y) 1 1)).card = x - 1 := by omega
  have e4 : (BV (colOf (x := x) (y := y) 1 1)).card = y - 1 := by omega
  rw [e1, e2, e3, e4]
  exact prop32 k x y hx hxk hm

/-- **Main theorem.** For `1 ≤ x ≤ y`, `m = x + y`, `T_k ≤ m < T_{k+1}`, `k ≥ 4`:
`AR(S_x + S_y) = k - 1` if `m = T_k` and `x ≤ k - 2`, and `AR(S_x + S_y) = k` otherwise. -/
theorem chatterjee_zhang_twoGalaxy_ramsey_index (x y k : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hk : 4 ≤ k) (hlo : k * (k + 1) / 2 ≤ x + y) (hhi : x + y < (k + 1) * (k + 2) / 2) :
    ascendingRamseyIndex (twoGalaxy x y) =
      if x + y = k * (k + 1) / 2 ∧ x ≤ k - 2 then k - 1 else k := by
  have hT : k * (k + 1) / 2 = T k := rfl
  have hT1 : (k + 1) * (k + 2) / 2 = T (k + 1) := rfl
  rw [hT] at hlo ⊢
  rw [hT1] at hhi
  have hb : ∀ c, BddAbove {ℓ | HasRamseyChain (twoGalaxy x y) c ℓ} := bdd_twoGalaxy
  split_ifs with h
  · obtain ⟨hm, hxk⟩ := h
    refine ascendingRamseyIndex_eq hb (fun c => ?_) (colOf 1 1) ?_
    · rw [chain_iff_mchain]
      have h1 := RU_add_BU c
      have h2 := RV_add_BV c
      exact model_lower k hk _ _ _ _ (by omega)
    · have hT' := le_T k
      rw [chain_iff_mchain, show k - 1 + 1 = k by omega]
      have e1 := RU_colOf (x := x) (y := y) 1 1 hx
      have e2 := RV_colOf (x := x) (y := y) 1 1 (by omega)
      have h1 := RU_add_BU (colOf (x := x) (y := y) 1 1)
      have h2 := RV_add_BV (colOf (x := x) (y := y) 1 1)
      have e3 : (BU (colOf (x := x) (y := y) 1 1)).card = x - 1 := by omega
      have e4 : (BV (colOf (x := x) (y := y) 1 1)).card = y - 1 := by omega
      rw [e1, e2, e3, e4]
      exact prop32 k x y hx hxk hm
  · refine ascendingRamseyIndex_eq hb (fun c => ?_) (colOf 0 0) ?_
    · rw [chain_iff_mchain]
      have h1 := RU_add_BU c
      have h2 := RV_add_BV c
      by_cases hm : x + y = T k
      · exact model_slack0 k hk _ _ _ _ (by omega) (by omega) (by omega)
      · exact model_slack1_ge k (by omega) _ _ _ _ (by omega)
    · rw [chain_iff_mchain]
      intro h'
      have := h'.upper
      have := RU_add_BU (colOf (x := x) (y := y) 0 0)
      have := RV_add_BV (colOf (x := x) (y := y) 0 0)
      omega

/-- JCMCC 129 (2026) Conjecture 4.1: for a 2-galaxy of size `m` with `T_k ≤ m < T_{k+1}`,
`k ≥ 4`, `AR = k` if `m > T_k`, and `AR ∈ {k - 1, k}` if `m = T_k`. -/
theorem jcmcc_conjecture_4_1 (x y k : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) (hk : 4 ≤ k)
    (hlo : k * (k + 1) / 2 ≤ x + y) (hhi : x + y < (k + 1) * (k + 2) / 2) :
    (k * (k + 1) / 2 < x + y → ascendingRamseyIndex (twoGalaxy x y) = k) ∧
    (x + y = k * (k + 1) / 2 →
      ascendingRamseyIndex (twoGalaxy x y) = k - 1 ∨ ascendingRamseyIndex (twoGalaxy x y) = k) := by
  have hT : k * (k + 1) / 2 = T k := rfl
  have h := chatterjee_zhang_twoGalaxy_ramsey_index x y k hx hxy hk hlo hhi
  rw [hT] at h ⊢
  constructor
  · intro hm
    rw [h]
    exact if_neg (fun h' => by omega)
  · intro _
    rw [h]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- EJM 10 (2025) Conjecture 4.1: `H = S_x + S_{m-x}`, `5 ≤ x ≤ m/2`, `T_k ≤ m < T_{k+1}`,
`k ≥ 4`. -/
theorem ejm_conjecture_4_1 (x m k : ℕ) (hx : 5 ≤ x) (hxm : x ≤ m / 2) (hk : 4 ≤ k)
    (hlo : k * (k + 1) / 2 ≤ m) (hhi : m < (k + 1) * (k + 2) / 2) :
    ascendingRamseyIndex (twoGalaxy x (m - x)) =
      if m = k * (k + 1) / 2 ∧ x ≤ k - 2 then k - 1 else k := by
  have := chatterjee_zhang_twoGalaxy_ramsey_index x (m - x) k (by omega) (by omega) hk
    (by rw [show x + (m - x) = m by omega]; exact hlo)
    (by rw [show x + (m - x) = m by omega]; exact hhi)
  rwa [show x + (m - x) = m by omega] at this

/-- EJM 10 (2025) Conjecture 4.2: `AR(S_x + S_{m-x}) = k` for `5 ≤ x ≤ m/2`, `k ≥ 5`, when
`m = T_k` and `x ≥ k - 1`, or `m = T_k + 1` and `x ≥ k - 2`. -/
theorem ejm_conjecture_4_2 (x m k : ℕ) (hx : 5 ≤ x) (hxm : x ≤ m / 2) (hk : 5 ≤ k)
    (h : (m = k * (k + 1) / 2 ∧ k - 1 ≤ x) ∨ (m = k * (k + 1) / 2 + 1 ∧ k - 2 ≤ x)) :
    ascendingRamseyIndex (twoGalaxy x (m - x)) = k := by
  have hT : k * (k + 1) / 2 = T k := rfl
  have hT1 : (k + 1) * (k + 2) / 2 = T (k + 1) := rfl
  have h1 := T_succ k
  rw [hT] at h
  have := ejm_conjecture_4_1 x m k hx hxm (by omega) (by rw [hT]; omega) (by rw [hT1]; omega)
  rw [this, hT]
  exact if_neg (fun h' => by omega)

/-- EJM 10 (2025) Question 4.1 for `k ≥ 8` and `m ∈ {T_k, T_k + 1}`: a colouring of
`S_x + S_y` has a star Ramsey chain of length `k` iff its four colour classes avoid the
exceptional patterns `E1pat` (`m = T_k + 1`) or `E0pat` (`m = T_k`). -/
theorem ejm_question_4_1_packing (x y k : ℕ) (hk : 8 ≤ k) (c : (twoGalaxy x y).edgeSet → Bool) :
    (x + y = k * (k + 1) / 2 + 1 → (HasStarRamseyChain (twoGalaxy x y) c k ↔
      ¬ E1pat (RU c).card (BU c).card (RV c).card (BV c).card)) ∧
    (x + y = k * (k + 1) / 2 → (HasStarRamseyChain (twoGalaxy x y) c k ↔
      ¬ E0pat (RU c).card (BU c).card (RV c).card (BV c).card)) := by
  have hT : k * (k + 1) / 2 = T k := rfl
  have h1 := RU_add_BU c
  have h2 := RV_add_BV c
  rw [hasStarRamseyChain_twoGalaxy_iff, hT]
  exact ⟨fun hs => starP_iff_slack1 k hk _ _ _ _ (by omega),
    fun hs => starP_iff_slack0 k hk _ _ _ _ (by omega)⟩

end ChatterjeeZhangGalaxyRamseyIndex
