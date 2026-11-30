import Mathlib

/-!
# Spahn–Zeilberger: shortest missionaries-and-cannibals crossings

G. Spahn, D. Zeilberger, *Variations on the Missionaries and Cannibals Problem*,
Discrete Math. Lett. 11 (2023) 84–90, doi:10.47443/dml.2022.186 (arXiv:2210.12269).

`M` missionaries and `C` cannibals cross with a boat holding at most `B`; on both banks and in
the boat the missionaries, when present together with cannibals, lead by at least `d`.
`shortestCount M C B d` is the number of shortest walks from everybody-at-the-start to
everybody-across in `stateGraph M C B d`.

Main results.

* `conjecture_3_1`: `shortestCount (i + 5) i 3 1 = Nat.fib (i + 4)` for `i ≥ 3`;
  `conjecture_3_1_boundary`: the value is `4` for `i = 1, 2`.
* `conjecture_4_1_corrected`: for `A41 n = shortestCount (n + 9) n 2 0`,
  `Σ A41 n xⁿ · (1 - 39x + 337x² - 384x³ + 4x⁴) = num41` in `ℤ⟦X⟧`.
* `conjecture_4_1_printed_false`, `conjecture_4_1_printed_ne`: the printed numerator gives
  constant term `-1`; `conjecture_4_1_sign_restored_ne`: restoring the sign fails at `x⁷`.

General tools: `rigidity`, `W_succ_tight` (every shortest walk is tight when
`M + C ≡ B mod (B - 1)`), `agree` (locality), `deadEnd` and `legal_interior` (confinement),
`bandStep` and `cut` (the transfer matrix), `transfer` (the transfer theorem), and `tab_spec`
(a memoized evaluator used for the finitely many base values).
-/

namespace SpahnZeilbergerRiverCrossing

/-! ## The puzzle -/

/-- A group of `a` missionaries and `b` cannibals is safe with margin `d`: if both kinds are
present, the missionaries outnumber the cannibals by at least `d`. -/
def Safe (d a b : ℕ) : Prop := a = 0 ∨ b = 0 ∨ b + d ≤ a

instance (d a b : ℕ) : Decidable (Safe d a b) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- With `M` missionaries and `C` cannibals in total, `m` missionaries and `c` cannibals on the
starting bank form a legal configuration: both banks are safe. -/
def Legal (M C d m c : ℕ) : Prop := m ≤ M ∧ c ≤ C ∧ Safe d m c ∧ Safe d (M - m) (C - c)

instance (M C d m c : ℕ) : Decidable (Legal M C d m c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A boat load of `e₁` missionaries and `e₂` cannibals: between `1` and `B` people, safe. -/
def BoatOK (B d e₁ e₂ : ℕ) : Prop := 1 ≤ e₁ + e₂ ∧ e₁ + e₂ ≤ B ∧ Safe d e₁ e₂

instance (B d e₁ e₂ : ℕ) : Decidable (BoatOK B d e₁ e₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A state: missionaries on the starting bank, cannibals on the starting bank, and whether the
boat is at the starting bank. -/
abbrev St := ℕ × ℕ × Bool

/-- A crossing from the starting bank: the boat takes a legal load to the far bank. -/
def Forward (B d : ℕ) (x y : St) : Prop :=
  x.2.2 = true ∧ y.2.2 = false ∧
    ∃ e₁ e₂, BoatOK B d e₁ e₂ ∧ x.1 = y.1 + e₁ ∧ x.2.1 = y.2.1 + e₂

theorem forward_iff {B d : ℕ} {x y : St} : Forward B d x y ↔
    x.2.2 = true ∧ y.2.2 = false ∧ y.1 ≤ x.1 ∧ y.2.1 ≤ x.2.1 ∧
      BoatOK B d (x.1 - y.1) (x.2.1 - y.2.1) := by
  constructor
  · rintro ⟨h1, h2, e₁, e₂, hb, h3, h4⟩
    refine ⟨h1, h2, by omega, by omega, ?_⟩
    rw [show x.1 - y.1 = e₁ by omega, show x.2.1 - y.2.1 = e₂ by omega]
    exact hb
  · rintro ⟨h1, h2, h3, h4, hb⟩
    exact ⟨h1, h2, _, _, hb, by omega, by omega⟩

instance (B d : ℕ) (x y : St) : Decidable (Forward B d x y) :=
  decidable_of_iff _ forward_iff.symm

/-- The finite state space for `M` missionaries and `C` cannibals. -/
abbrev Sp (M C : ℕ) := Fin (M + 1) × Fin (C + 1) × Bool

/-- Forget the bounds. -/
def toSt {M C : ℕ} (x : Sp M C) : St := (x.1.val, x.2.1.val, x.2.2)

theorem toSt_injective {M C : ℕ} : Function.Injective (toSt : Sp M C → St) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [toSt, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [Fin.ext h1, Fin.ext h2, h3]

/-- The state graph: legal states, joined by a single legal crossing (in either direction). -/
def stateGraph (M C B d : ℕ) : SimpleGraph (Sp M C) where
  Adj x y := Legal M C d x.1 x.2.1 ∧ Legal M C d y.1 y.2.1 ∧
    (Forward B d (toSt x) (toSt y) ∨ Forward B d (toSt y) (toSt x))
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => by
    obtain ⟨-, -, h | h⟩ := h <;> exact absurd (h.1.symm.trans h.2.1) (by decide)⟩

instance (M C B d : ℕ) : DecidableRel (stateGraph M C B d).Adj := fun x y =>
  inferInstanceAs (Decidable (Legal M C d x.1 x.2.1 ∧ Legal M C d y.1 y.2.1 ∧
    (Forward B d (toSt x) (toSt y) ∨ Forward B d (toSt y) (toSt x))))

/-- Everybody on the starting bank, with the boat. -/
def start (M C : ℕ) : Sp M C := (Fin.last M, Fin.last C, true)

/-- Everybody on the far bank, with the boat. -/
def goal (M C : ℕ) : Sp M C := (0, 0, false)

/-- The length of a shortest solution. -/
noncomputable def minSteps (M C B d : ℕ) : ℕ := (stateGraph M C B d).dist (start M C) (goal M C)

/-- The number of solutions of length `L`. -/
noncomputable def solutionCount (M C B d L : ℕ) : ℕ :=
  Nat.card {p : (stateGraph M C B d).Walk (start M C) (goal M C) // p.length = L}

/-- The number of shortest solutions. -/
noncomputable def shortestCount (M C B d : ℕ) : ℕ := solutionCount M C B d (minSteps M C B d)

/-! ## Walk counts by dynamic programming over an arbitrary legality test -/

/-- All boat loads. -/
def loads (B d : ℕ) : List (ℕ × ℕ) :=
  (List.range (B + 1) ×ˢ List.range (B + 1)).filter fun e => decide (BoatOK B d e.1 e.2)

theorem mem_loads {B d : ℕ} {e : ℕ × ℕ} : e ∈ loads B d ↔ BoatOK B d e.1 e.2 := by
  unfold loads
  rw [List.mem_filter, List.mem_product, List.mem_range, List.mem_range, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨⟨by have := h.2.1; omega, by have := h.2.1; omega⟩, h⟩⟩

theorem loads_nodup (B d : ℕ) : (loads B d).Nodup :=
  (List.Nodup.product List.nodup_range List.nodup_range).filter _

/-- One crossing with load `e`, keeping only targets passing the test `P`. -/
def step (P : ℕ → ℕ → Bool) (x : St) (e : ℕ × ℕ) : Option St :=
  if x.2.2 then
    if e.1 ≤ x.1 ∧ e.2 ≤ x.2.1 ∧ P (x.1 - e.1) (x.2.1 - e.2) = true then
      some (x.1 - e.1, x.2.1 - e.2, false) else none
  else if P (x.1 + e.1) (x.2.1 + e.2) = true then some (x.1 + e.1, x.2.1 + e.2, true) else none

theorem step_eq_some {P : ℕ → ℕ → Bool} {x : St} {e : ℕ × ℕ} {y : St} :
    step P x e = some y ↔
      (x.2.2 = true ∧ e.1 ≤ x.1 ∧ e.2 ≤ x.2.1 ∧ P (x.1 - e.1) (x.2.1 - e.2) = true ∧
        y = (x.1 - e.1, x.2.1 - e.2, false)) ∨
      (x.2.2 = false ∧ P (x.1 + e.1) (x.2.1 + e.2) = true ∧
        y = (x.1 + e.1, x.2.1 + e.2, true)) := by
  rcases x with ⟨m, c, b⟩
  cases b
  · by_cases h : P (m + e.1) (c + e.2) = true
    · rw [step, if_neg (by simp), if_pos h, Option.some.injEq]
      constructor
      · intro hy; exact Or.inr ⟨rfl, h, hy.symm⟩
      · rintro (⟨h1, -⟩ | ⟨-, -, hy⟩)
        · exact absurd h1 (by simp)
        · exact hy.symm
    · rw [step, if_neg (by simp), if_neg h]
      constructor
      · intro hy; exact absurd hy (by simp)
      · rintro (⟨h1, -⟩ | ⟨-, h1, -⟩)
        · exact absurd h1 (by simp)
        · exact absurd h1 h
  · by_cases h : e.1 ≤ m ∧ e.2 ≤ c ∧ P (m - e.1) (c - e.2) = true
    · rw [step, if_pos rfl, if_pos h, Option.some.injEq]
      constructor
      · intro hy; exact Or.inl ⟨rfl, h.1, h.2.1, h.2.2, hy.symm⟩
      · rintro (⟨-, -, -, -, hy⟩ | ⟨h1, -⟩)
        · exact hy.symm
        · exact absurd h1 (by simp)
    · rw [step, if_pos rfl, if_neg h]
      constructor
      · intro hy; exact absurd hy (by simp)
      · rintro (⟨-, h1, h2, h3, -⟩ | ⟨h1, -⟩)
        · exact absurd ⟨h1, h2, h3⟩ h
        · exact absurd h1 (by simp)

theorem step_some_true {P : ℕ → ℕ → Bool} {m c : ℕ} {e : ℕ × ℕ}
    (h : e.1 ≤ m ∧ e.2 ≤ c ∧ P (m - e.1) (c - e.2) = true) :
    step P (m, c, true) e = some (m - e.1, c - e.2, false) :=
  step_eq_some.2 (Or.inl ⟨rfl, h.1, h.2.1, h.2.2, rfl⟩)

theorem step_some_false {P : ℕ → ℕ → Bool} {m c : ℕ} {e : ℕ × ℕ}
    (h : P (m + e.1) (c + e.2) = true) :
    step P (m, c, false) e = some (m + e.1, c + e.2, true) :=
  step_eq_some.2 (Or.inr ⟨rfl, h, rfl⟩)

theorem step_none_true {P : ℕ → ℕ → Bool} {m c : ℕ} {e : ℕ × ℕ}
    (h : ¬(e.1 ≤ m ∧ e.2 ≤ c ∧ P (m - e.1) (c - e.2) = true)) :
    step P (m, c, true) e = none := by
  cases hs : step P (m, c, true) e with
  | none => rfl
  | some y =>
    rcases step_eq_some.1 hs with ⟨-, h1, h2, h3, -⟩ | ⟨h1, -⟩
    · exact absurd ⟨h1, h2, h3⟩ h
    · exact absurd h1 (by simp)

theorem step_none_false {P : ℕ → ℕ → Bool} {m c : ℕ} {e : ℕ × ℕ}
    (h : ¬P (m + e.1) (c + e.2) = true) : step P (m, c, false) e = none := by
  cases hs : step P (m, c, false) e with
  | none => rfl
  | some y =>
    rcases step_eq_some.1 hs with ⟨h1, -⟩ | ⟨-, h1, -⟩
    · exact absurd h1 (by simp)
    · exact absurd h1 h

/-- `W P B d n x`: the number of `n`-crossing walks from `x` to the goal `(0, 0, false)` whose
states after `x` all pass the test `P`. -/
def W (P : ℕ → ℕ → Bool) (B d : ℕ) : ℕ → St → ℕ
  | 0, x => if x = (0, 0, false) then 1 else 0
  | n + 1, x => ((loads B d).map fun e => (step P x e).elim 0 (W P B d n)).sum

theorem W_succ (P : ℕ → ℕ → Bool) (B d n : ℕ) (x : St) :
    W P B d (n + 1) x = ((loads B d).map fun e => (step P x e).elim 0 (W P B d n)).sum := rfl

theorem exists_of_sum_ne_zero {l : List ℕ} (h : l.sum ≠ 0) : ∃ v ∈ l, v ≠ 0 := by
  by_contra hc
  exact h (List.sum_eq_zero fun x hx => by
    by_contra hne
    exact hc ⟨x, hx, hne⟩)

/-- Extra people that the final forward crossing can carry. -/
def extra (B : ℕ) (b : Bool) : ℕ := if b then B + 1 else 0

theorem extra_true (B : ℕ) : extra B true = B + 1 := rfl

theorem extra_false (B : ℕ) : extra B false = 0 := rfl

/-- Side of the boat with `n` crossings left on a walk to the goal. -/
def bOf (n : ℕ) : Bool := decide (n % 2 = 1)

theorem bOf_succ (n : ℕ) : bOf (n + 1) = !bOf n := by
  unfold bOf
  by_cases h : n % 2 = 1
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

/-- **Rigidity.** Each forward crossing removes at most `B` people from the starting bank and
each return brings at least one back, so `n` remaining crossings empty at most
`(n (B - 1) + extra) / 2` people. -/
theorem rigidity {P : ℕ → ℕ → Bool} {B d : ℕ} (hB : 1 ≤ B) :
    ∀ n x, W P B d n x ≠ 0 →
      2 * (x.1 + x.2.1) ≤ n * (B - 1) + extra B x.2.2 ∧ x.2.2 = bOf n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x = (0, 0, false) := by
      by_contra h
      exact hx (by rw [W, if_neg h])
    subst hx0
    exact ⟨by simp [extra_false], rfl⟩
  | succ n ih =>
    rintro ⟨m, c, b⟩ hx
    rw [W_succ] at hx
    obtain ⟨v, hv, hv0⟩ := exists_of_sum_ne_zero hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hb1, hb2, -⟩ := mem_loads.1 he
    have hq : (n + 1) * (B - 1) = n * (B - 1) + (B - 1) := add_one_mul _ _
    cases h : step P (m, c, b) e with
    | none => rw [h] at hv0; exact absurd rfl hv0
    | some y =>
      rw [h] at hv0
      obtain ⟨hy1, hy2⟩ := ih y hv0
      rcases step_eq_some.1 h with ⟨h1, h2, h3, -, rfl⟩ | ⟨h1, -, rfl⟩
      · have hb : b = true := h1
        subst hb
        have h2' : e.1 ≤ m := h2
        have h3' : e.2 ≤ c := h3
        have hy1' : 2 * (m - e.1 + (c - e.2)) ≤ n * (B - 1) + 0 := hy1
        have hy2' : false = bOf n := hy2
        refine ⟨?_, ?_⟩
        · show 2 * (m + c) ≤ (n + 1) * (B - 1) + (B + 1)
          omega
        · show true = bOf (n + 1)
          rw [bOf_succ, ← hy2']
          rfl
      · have hb : b = false := h1
        subst hb
        have hy1' : 2 * (m + e.1 + (c + e.2)) ≤ n * (B - 1) + (B + 1) := hy1
        have hy2' : true = bOf n := hy2
        refine ⟨?_, ?_⟩
        · show 2 * (m + c) ≤ (n + 1) * (B - 1) + 0
          omega
        · show false = bOf (n + 1)
          rw [bOf_succ, ← hy2']
          rfl

/-- Equality in the rigidity bound. -/
def Tight (B n : ℕ) (x : St) : Prop := 2 * (x.1 + x.2.1) = n * (B - 1) + extra B x.2.2

/-- Size of a tight load: `B` forward, one back. -/
def lsz (B : ℕ) (b : Bool) : ℕ := if b then B else 1

theorem lsz_true (B : ℕ) : lsz B true = B := rfl

theorem lsz_false (B : ℕ) : lsz B false = 1 := rfl

/-- Loads that keep a walk tight. -/
def tLoads (B d : ℕ) (b : Bool) : List (ℕ × ℕ) :=
  (loads B d).filter fun e => decide (e.1 + e.2 = lsz B b)

theorem mem_tLoads {B d : ℕ} {b : Bool} {e : ℕ × ℕ} :
    e ∈ tLoads B d b ↔ BoatOK B d e.1 e.2 ∧ e.1 + e.2 = lsz B b := by
  unfold tLoads
  rw [List.mem_filter, mem_loads, decide_eq_true_iff]

theorem tLoads_nodup (B d : ℕ) (b : Bool) : (tLoads B d b).Nodup := (loads_nodup B d).filter _

theorem sum_map_filter_eq {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ)
    (h : ∀ a ∈ l, p a = false → f a = 0) : (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    cases hp : p a
    · rw [if_neg (by simp), h a (by simp) hp, zero_add]
    · rw [if_pos rfl, List.map_cons, List.sum_cons]

/-- **Tight reduction.** From a tight state only tight loads contribute. -/
theorem W_succ_tight {P : ℕ → ℕ → Bool} {B d n : ℕ} {x : St} (hB : 1 ≤ B)
    (hx : Tight B (n + 1) x) :
    W P B d (n + 1) x = ((tLoads B d x.2.2).map fun e => (step P x e).elim 0 (W P B d n)).sum := by
  rw [W_succ, tLoads]
  apply sum_map_filter_eq
  intro e he hpe
  obtain ⟨hb1, hb2, -⟩ := mem_loads.1 he
  rw [decide_eq_false_iff_not] at hpe
  cases h : step P x e with
  | none => rfl
  | some y =>
    by_contra hy
    have hr := (rigidity hB n y hy).1
    have hq : (n + 1) * (B - 1) = n * (B - 1) + (B - 1) := add_one_mul _ _
    rcases x with ⟨m, c, b⟩
    rcases step_eq_some.1 h with ⟨h1, h2, h3, -, rfl⟩ | ⟨h1, -, rfl⟩
    · have hb : b = true := h1
      subst hb
      have hx' : 2 * (m + c) = (n + 1) * (B - 1) + (B + 1) := hx
      have hr' : 2 * (m - e.1 + (c - e.2)) ≤ n * (B - 1) + 0 := hr
      have hpe' : ¬e.1 + e.2 = B := hpe
      have h2' : e.1 ≤ m := h2
      have h3' : e.2 ≤ c := h3
      omega
    · have hb : b = false := h1
      subst hb
      have hx' : 2 * (m + c) = (n + 1) * (B - 1) + 0 := hx
      have hr' : 2 * (m + e.1 + (c + e.2)) ≤ n * (B - 1) + (B + 1) := hr
      have hpe' : ¬e.1 + e.2 = 1 := hpe
      omega

theorem step_tight {P : ℕ → ℕ → Bool} {B d n : ℕ} {x y : St} {e : ℕ × ℕ}
    (hx : Tight B (n + 1) x) (he : e ∈ tLoads B d x.2.2) (h : step P x e = some y) :
    Tight B n y := by
  obtain ⟨⟨hb1, hb2, -⟩, hsz⟩ := mem_tLoads.1 he
  have hq : (n + 1) * (B - 1) = n * (B - 1) + (B - 1) := add_one_mul _ _
  rcases x with ⟨m, c, b⟩
  rcases step_eq_some.1 h with ⟨h1, h2, h3, -, rfl⟩ | ⟨h1, -, rfl⟩
  · have hb : b = true := h1
    subst hb
    have hx' : 2 * (m + c) = (n + 1) * (B - 1) + (B + 1) := hx
    have hsz' : e.1 + e.2 = B := hsz
    have h2' : e.1 ≤ m := h2
    have h3' : e.2 ≤ c := h3
    show 2 * (m - e.1 + (c - e.2)) = n * (B - 1) + 0
    omega
  · have hb : b = false := h1
    subst hb
    have hx' : 2 * (m + c) = (n + 1) * (B - 1) + 0 := hx
    have hsz' : e.1 + e.2 = 1 := hsz
    show 2 * (m + e.1 + (c + e.2)) = n * (B - 1) + (B + 1)
    omega

theorem step_side {P : ℕ → ℕ → Bool} {x y : St} {e : ℕ × ℕ} (h : step P x e = some y) :
    y.2.2 = !x.2.2 := by
  rcases x with ⟨m, c, b⟩
  rcases step_eq_some.1 h with ⟨h1, -, -, -, rfl⟩ | ⟨h1, -, rfl⟩
  · simp only at h1 ⊢; rw [h1]; rfl
  · simp only at h1 ⊢; rw [h1]; rfl

/-! ## Memoized evaluation along tight layers -/

/-- People on the starting bank in a tight state with `n` crossings left. -/
def sOf (B n : ℕ) : ℕ := n / 2 * (B - 1) + if n % 2 = 1 then B else 0

theorem tight_iff_layer {B n : ℕ} {x : St} (hB : 1 ≤ B) (hx : x.2.2 = bOf n) :
    Tight B n x ↔ x.1 + x.2.1 = sOf B n := by
  unfold Tight sOf
  rw [hx]
  have key : n * (B - 1) = 2 * (n / 2 * (B - 1)) + n % 2 * (B - 1) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    ring
  by_cases h : n % 2 = 1
  · rw [show bOf n = true from decide_eq_true h, extra_true, if_pos h]
    rw [h, one_mul] at key
    omega
  · rw [show bOf n = false from decide_eq_false h, extra_false, if_neg h]
    rw [show n % 2 = 0 by omega, zero_mul] at key
    omega

/-- One layer of the memoized table. -/
def nextTab (P : ℕ → ℕ → Bool) (B d n : ℕ) (t : List ℕ) : List ℕ :=
  (List.range (sOf B (n + 1) + 1)).map fun m =>
    ((tLoads B d (bOf (n + 1))).map fun e =>
      (step P (m, sOf B (n + 1) - m, bOf (n + 1)) e).elim 0 (fun y => t.getD y.1 0)).sum

/-- `tab P B d n`, entry `m`: the walk count from the tight state `(m, sOf B n - m, bOf n)`.
Written with `Nat.rec` so that kernel evaluation shares each layer. -/
def tab (P : ℕ → ℕ → Bool) (B d : ℕ) (n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [1] (fun k t => nextTab P B d k t) n

theorem tab_zero (P : ℕ → ℕ → Bool) (B d : ℕ) : tab P B d 0 = [1] := rfl

theorem tab_succ (P : ℕ → ℕ → Bool) (B d n : ℕ) :
    tab P B d (n + 1) = nextTab P B d n (tab P B d n) := rfl

theorem tab_spec {P : ℕ → ℕ → Bool} {B d : ℕ} (hB : 1 ≤ B) :
    ∀ n m, m ≤ sOf B n → (tab P B d n).getD m 0 = W P B d n (m, sOf B n - m, bOf n) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have h0 : sOf B 0 = 0 := by simp [sOf]
    have : m = 0 := by omega
    subst this
    rw [tab_zero, h0]
    rfl
  | succ n ih =>
    intro m hm
    have hT : Tight B (n + 1) (m, sOf B (n + 1) - m, bOf (n + 1)) :=
      (tight_iff_layer hB rfl).2 (by simp only; omega)
    rw [tab_succ, nextTab, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega), Option.map_some, Option.getD_some,
      W_succ_tight hB hT]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    cases h : step P (m, sOf B (n + 1) - m, bOf (n + 1)) e with
    | none => rfl
    | some y =>
      have hy := step_tight hT he h
      have hs : y.2.2 = bOf n := by rw [step_side h, bOf_succ]; simp
      have hl := (tight_iff_layer hB hs).1 hy
      show (tab P B d n).getD y.1 0 = W P B d n y
      rw [ih y.1 (by omega)]
      rcases y with ⟨a, b, c⟩
      simp only at hs hl ⊢
      rw [hs, show sOf B n - a = b by omega]

/-! ## Locality -/

/-- Legality test of the instance with `M` missionaries and `C` cannibals. -/
def legalB (M C d m c : ℕ) : Bool := decide (Legal M C d m c)

/-- Legality while the far bank holds both kinds: then it is safe iff `m + d ≤ r + c`. -/
def locB (r d m c : ℕ) : Bool := decide (Safe d m c ∧ m + d ≤ r + c)

theorem legalB_iff {M C d m c : ℕ} : legalB M C d m c = true ↔ Legal M C d m c :=
  decide_eq_true_iff

/-- **Locality.** Two legality tests that agree on all states with at most `N / 2` people on
the starting bank give the same walk counts for walks too short to leave that region. -/
theorem agree {P Q : ℕ → ℕ → Bool} {B d N : ℕ} (hB : 1 ≤ B)
    (hPQ : ∀ m c, 2 * (m + c) ≤ N → P m c = Q m c) :
    ∀ n x, n * (B - 1) + 2 ≤ N → W P B d n x = W Q B d n x := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hn
    rw [add_one_mul] at hn
    have hW : W P B d n = W Q B d n := funext fun y => ih y (by omega)
    rw [W_succ, W_succ, hW]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    rcases x with ⟨m, c, b⟩
    cases b
    · have h0 : P (m + e.1) (c + e.2) ≠ Q (m + e.1) (c + e.2) →
          W Q B d n (m + e.1, c + e.2, true) = 0 := by
        intro hne
        by_contra h0
        have h1 : 2 * (m + e.1 + (c + e.2)) ≤ n * (B - 1) + (B + 1) := (rigidity hB n _ h0).1
        exact hne (hPQ _ _ (by omega))
      by_cases hp : P (m + e.1) (c + e.2) = true <;>
        by_cases hq : Q (m + e.1) (c + e.2) = true
      · rw [step_some_false hp, step_some_false hq]
      · rw [step_some_false hp, step_none_false hq]
        exact h0 (fun h => hq (h ▸ hp))
      · rw [step_none_false hp, step_some_false hq]
        exact (h0 (fun h => hp (h ▸ hq))).symm
      · rw [step_none_false hp, step_none_false hq]
    · have h0 : P (m - e.1) (c - e.2) ≠ Q (m - e.1) (c - e.2) →
          W Q B d n (m - e.1, c - e.2, false) = 0 := by
        intro hne
        by_contra h0
        have h1 : 2 * (m - e.1 + (c - e.2)) ≤ n * (B - 1) + 0 := (rigidity hB n _ h0).1
        exact hne (hPQ _ _ (by omega))
      by_cases hp : e.1 ≤ m ∧ e.2 ≤ c ∧ P (m - e.1) (c - e.2) = true <;>
        by_cases hq : e.1 ≤ m ∧ e.2 ≤ c ∧ Q (m - e.1) (c - e.2) = true
      · rw [step_some_true hp, step_some_true hq]
      · rw [step_some_true hp, step_none_true hq]
        exact h0 (fun h => hq ⟨hp.1, hp.2.1, h ▸ hp.2.2⟩)
      · rw [step_none_true hp, step_some_true hq]
        exact (h0 (fun h => hp ⟨hq.1, hq.2.1, h ▸ hq.2.2⟩)).symm
      · rw [step_none_true hp, step_none_true hq]

theorem legalB_eq_locB {r C d m c : ℕ} (hm : m < r + C) (hc : c < C) :
    legalB (r + C) C d m c = locB r d m c := by
  unfold legalB locB
  refine decide_eq_decide.2 ?_
  unfold Legal Safe
  constructor
  · intro h; omega
  · intro h; omega

theorem agree_loc {r B d i n : ℕ} (hB : 1 ≤ B) (hn : n * (B - 1) + 2 ≤ 2 * i - 2) (x : St) :
    W (legalB (r + i) i d) B d n x = W (locB r d) B d n x :=
  agree hB (fun _ _ h => legalB_eq_locB (by omega) (by omega)) n x hn

/-! ## Confinement -/

/-- **Dead end.** Once the far bank has no missionaries and enough cannibals, a tight walk can
never bring a missionary across again, so it cannot finish. -/
theorem deadEnd {r C B d : ℕ} (hB : 1 ≤ B) (hdB : d ≤ B) (hM : 1 ≤ r + C) :
    ∀ n c b, Tight B n (r + C, c, b) → (if b then B + 1 else 2 * B + 1) ≤ C - c + d →
      W (legalB (r + C) C d) B d n (r + C, c, b) = 0 := by
  intro n
  induction n with
  | zero =>
    intro c b _ _
    rw [W, if_neg]
    intro h
    exact absurd (Prod.mk.inj h).1 (by omega)
  | succ n ih =>
    intro c b hT hth
    rw [W_succ_tight hB hT]
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    obtain ⟨⟨hb1, hb2, -⟩, hsz⟩ := mem_tLoads.1 he
    cases h : step (legalB (r + C) C d) (r + C, c, b) e with
    | none => rfl
    | some y =>
      have hTy := step_tight hT he h
      show W (legalB (r + C) C d) B d n y = 0
      rcases step_eq_some.1 h with ⟨h1, h2, h3, h4, rfl⟩ | ⟨h1, h4, rfl⟩
      · have hb : b = true := h1
        subst hb
        have hth' : B + 1 ≤ C - c + d := hth
        have hsz' : e.1 + e.2 = B := hsz
        have h3' : e.2 ≤ c := h3
        obtain ⟨-, -, -, hs⟩ := legalB_iff.1 h4
        have hs' : Safe d (r + C - (r + C - e.1)) (C - (c - e.2)) := hs
        unfold Safe at hs'
        have he1 : e.1 = 0 := by omega
        have hTy' : Tight B n (r + C - e.1, c - e.2, false) := hTy
        rw [he1, Nat.sub_zero] at hTy'
        show W (legalB (r + C) C d) B d n (r + C - e.1, c - e.2, false) = 0
        rw [he1, Nat.sub_zero]
        apply ih _ _ hTy'
        show 2 * B + 1 ≤ C - (c - e.2) + d
        omega
      · have hb : b = false := h1
        subst hb
        have hth' : 2 * B + 1 ≤ C - c + d := hth
        have hsz' : e.1 + e.2 = 1 := hsz
        obtain ⟨hl1, -, -, -⟩ := legalB_iff.1 h4
        have hl1' : r + C + e.1 ≤ r + C := hl1
        have he1 : e.1 = 0 := by omega
        have hTy' : Tight B n (r + C + e.1, c + e.2, true) := hTy
        rw [he1, Nat.add_zero] at hTy'
        show W (legalB (r + C) C d) B d n (r + C + e.1, c + e.2, true) = 0
        rw [he1, Nat.add_zero]
        apply ih _ _ hTy'
        show B + 1 ≤ C - (c + e.2) + d
        omega

theorem legal_interior {r C d m c : ℕ} (h1 : 1 ≤ m) (h2 : 1 ≤ c) (h3 : m < r + C)
    (h4 : c < C) : legalB (r + C) C d m c = true ↔ c + d ≤ m ∧ m + d ≤ c + r := by
  rw [legalB_iff]
  unfold Legal Safe
  constructor
  · intro h; omega
  · intro h; omega

/-! ## The band transfer operator -/

/-- `a - b` lies in the band `[d, r - d]`. -/
def bandN (r d a b : ℕ) : Prop := d + b ≤ a ∧ a + d ≤ r + b

instance (r d a b : ℕ) : Decidable (bandN r d a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- One round trip (a tight forward crossing, then a tight return) inside the band, acting on
functions of `u = m - c`. -/
def T (r B d : ℕ) {R : Type*} [AddCommMonoid R] (g : ℕ → R) (u : ℕ) : R :=
  ((tLoads B d true).map fun e =>
    if bandN r d (u + e.2) e.1 then
      ((tLoads B d false).map fun f =>
        if bandN r d (u + e.2 + f.1) (e.1 + f.2) then g (u + e.2 + f.1 - (e.1 + f.2)) else 0).sum
    else 0).sum

theorem T_congr {r B d : ℕ} {R : Type*} [AddCommMonoid R] {g g' : ℕ → R} {u : ℕ}
    (h : ∀ e ∈ tLoads B d true, ∀ f ∈ tLoads B d false, bandN r d (u + e.2 + f.1) (e.1 + f.2) →
      g (u + e.2 + f.1 - (e.1 + f.2)) = g' (u + e.2 + f.1 - (e.1 + f.2))) :
    T r B d g u = T r B d g' u := by
  unfold T
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  split_ifs
  · apply congrArg List.sum
    apply List.map_congr_left
    intro f hf
    split_ifs with h2
    · exact h e he f hf h2
    · rfl
  · rfl

theorem T_congr_band {r B d : ℕ} {R : Type*} [AddCommMonoid R] {g g' : ℕ → R} {u : ℕ}
    (h : ∀ v, d ≤ v → v + d ≤ r → g v = g' v) : T r B d g u = T r B d g' u :=
  T_congr fun _ _ _ _ hb => h _ (by unfold bandN at hb; omega) (by unfold bandN at hb; omega)

theorem T_zero {r B d : ℕ} {R : Type*} [AddCommMonoid R] (u : ℕ) :
    T r B d (fun _ => (0 : R)) u = 0 := by
  unfold T
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv
  split_ifs
  · apply List.sum_eq_zero
    intro w hw
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hw
    split_ifs <;> rfl
  · rfl

theorem T_add {r B d : ℕ} {R : Type*} [AddCommMonoid R] (g h : ℕ → R) (u : ℕ) :
    T r B d (fun v => g v + h v) u = T r B d g u + T r B d h u := by
  unfold T
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  split_ifs
  · rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro f _
    split_ifs
    · rfl
    · rw [add_zero]
  · rw [add_zero]

theorem T_mul {r B d : ℕ} (a : ℤ) (g : ℕ → ℤ) (u : ℕ) :
    T r B d (fun v => a * g v) u = a * T r B d g u := by
  unfold T
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  split_ifs
  · rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro f _
    split_ifs
    · rfl
    · rw [mul_zero]
  · rw [mul_zero]

theorem T_cast {r B d : ℕ} (g : ℕ → ℕ) (u : ℕ) :
    ((T r B d g u : ℕ) : ℤ) = T r B d (fun v => (g v : ℤ)) u := by
  unfold T
  rw [Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split_ifs
  · rw [Nat.cast_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro f _
    simp only [Function.comp]
    split_ifs
    · rfl
    · exact Nat.cast_zero
  · exact Nat.cast_zero

/-! ## From the state graph to walk counts -/

theorem adj_def {M C B d : ℕ} {x y : Sp M C} :
    (stateGraph M C B d).Adj x y ↔ Legal M C d x.1 x.2.1 ∧ Legal M C d y.1 y.2.1 ∧
      (Forward B d (toSt x) (toSt y) ∨ Forward B d (toSt y) (toSt x)) := Iff.rfl

theorem adj_iff_step {M C B d : ℕ} {x y : Sp M C} (hx : Legal M C d x.1 x.2.1) :
    (stateGraph M C B d).Adj x y ↔
      ∃ e ∈ loads B d, step (legalB M C d) (toSt x) e = some (toSt y) := by
  rcases x with ⟨⟨m, hm⟩, ⟨c, hc⟩, b⟩
  rcases y with ⟨⟨m', hm'⟩, ⟨c', hc'⟩, b'⟩
  rw [adj_def]
  simp only [toSt] at hx ⊢
  constructor
  · rintro ⟨-, hy, ⟨h1, h2, e₁, e₂, hb, h3, h4⟩ | ⟨h1, h2, e₁, e₂, hb, h3, h4⟩⟩
    · simp only at h1 h2 h3 h4
      subst h1 h2
      have hP : legalB M C d (m - e₁) (c - e₂) = true := by
        rw [show m - e₁ = m' by omega, show c - e₂ = c' by omega]
        exact legalB_iff.2 hy
      refine ⟨(e₁, e₂), mem_loads.2 hb, ?_⟩
      rw [step_some_true ⟨(by omega : e₁ ≤ m), (by omega : e₂ ≤ c), hP⟩]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      omega
    · simp only at h1 h2 h3 h4
      subst h1 h2
      have hP : legalB M C d (m + e₁) (c + e₂) = true := by
        rw [← h3, ← h4]
        exact legalB_iff.2 hy
      refine ⟨(e₁, e₂), mem_loads.2 hb, ?_⟩
      rw [step_some_false hP]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      omega
  · rintro ⟨e, he, h⟩
    have hb := mem_loads.1 he
    rcases step_eq_some.1 h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h4, h5⟩
    · simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5
      obtain ⟨rfl, rfl, rfl⟩ := h5
      subst h1
      exact ⟨hx, legalB_iff.1 h4,
        Or.inl ⟨rfl, rfl, e.1, e.2, hb, by dsimp only; omega, by dsimp only; omega⟩⟩
    · simp only [Prod.mk.injEq] at h1 h4 h5
      obtain ⟨rfl, rfl, rfl⟩ := h5
      subst h1
      exact ⟨hx, legalB_iff.1 h4, Or.inr ⟨rfl, rfl, e.1, e.2, hb, rfl, rfl⟩⟩

theorem elim_sum {α β : Type*} (l : List α) (g : α → Option β) (f : β → ℕ) :
    (l.map fun e => (g e).elim 0 f).sum = ((l.filterMap g).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : g a with
    | none => simp [h, ih]
    | some b => simp [h, ih]

theorem step_inj {P : ℕ → ℕ → Bool} {x : St} {a a' : ℕ × ℕ} {y : St}
    (ha : step P x a = some y) (ha' : step P x a' = some y) : a = a' := by
  rcases x with ⟨m, c, b⟩
  rcases step_eq_some.1 ha with ⟨h1, h2, h3, -, h5⟩ | ⟨h1, -, h5⟩ <;>
    rcases step_eq_some.1 ha' with ⟨h1', h2', h3', -, h5'⟩ | ⟨h1', -, h5'⟩
  · rw [h5] at h5'
    simp only [Prod.mk.injEq] at h2 h3 h2' h3' h5'
    exact Prod.ext (by omega) (by omega)
  · simp only at h1 h1'
    rw [h1] at h1'
    exact absurd h1' (by decide)
  · simp only at h1 h1'
    rw [h1] at h1'
    exact absurd h1' (by decide)
  · rw [h5] at h5'
    simp only [Prod.mk.injEq] at h5'
    exact Prod.ext (by omega) (by omega)

theorem sum_nbr {M C B d : ℕ} (x : Sp M C) (hx : Legal M C d x.1 x.2.1) (f : St → ℕ) :
    ∑ y ∈ (stateGraph M C B d).neighborFinset x, f (toSt y) =
      ((loads B d).map fun e => (step (legalB M C d) (toSt x) e).elim 0 f).sum := by
  rw [elim_sum, ← List.sum_toFinset f
      ((loads_nodup B d).filterMap fun _ _ _ ha ha' => step_inj ha ha'),
    ← Finset.sum_image (fun a _ b _ h => toSt_injective h)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
    List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (adj_iff_step hx).1 hy
  · rintro ⟨e, he, h⟩
    have hl : legalB M C d z.1 z.2.1 = true := by
      rcases step_eq_some.1 h with ⟨-, -, -, h4, rfl⟩ | ⟨-, h4, rfl⟩ <;> exact h4
    obtain ⟨hzm, hzc, -, -⟩ := legalB_iff.1 hl
    exact ⟨(⟨z.1, by omega⟩, ⟨z.2.1, by omega⟩, z.2.2), (adj_iff_step hx).2 ⟨e, he, h⟩, rfl⟩

theorem toSt_goal {M C : ℕ} : toSt (goal M C) = (0, 0, false) := by simp [toSt, goal]

/-- Entries of powers of the adjacency matrix are the dynamic-programming walk counts. -/
theorem pow_apply_eq_W {M C B d : ℕ} (n : ℕ) : ∀ x : Sp M C, Legal M C d x.1 x.2.1 →
    ((stateGraph M C B d).adjMatrix ℕ ^ n) x (goal M C) = W (legalB M C d) B d n (toSt x) := by
  induction n with
  | zero =>
    intro x _
    rw [pow_zero, Matrix.one_apply, W]
    by_cases h : x = goal M C
    · rw [if_pos h, if_pos (by rw [h, toSt_goal])]
    · rw [if_neg h, if_neg (fun h' => h (toSt_injective (h'.trans toSt_goal.symm)))]
  | succ n ih =>
    intro x hx
    rw [pow_succ', SimpleGraph.adjMatrix_mul_apply, W_succ, ← sum_nbr x hx]
    apply Finset.sum_congr rfl
    intro y hy
    exact ih y (adj_def.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)).2.1

theorem pow_apply_illegal {M C B d : ℕ} (n : ℕ) (x y : Sp M C)
    (hx : ¬Legal M C d x.1 x.2.1) : ((stateGraph M C B d).adjMatrix ℕ ^ (n + 1)) x y = 0 := by
  rw [pow_succ', SimpleGraph.adjMatrix_mul_apply]
  apply Finset.sum_eq_zero
  intro z hz
  exact absurd (adj_def.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hz)).1 hx

/-! ## The bank-swapping symmetry and the cut formula -/

/-- Swap the banks and the boat. -/
def flipS {M C : ℕ} (x : Sp M C) : Sp M C := (Fin.rev x.1, Fin.rev x.2.1, !x.2.2)

theorem flipS_flipS {M C : ℕ} (x : Sp M C) : flipS (flipS x) = x := by simp [flipS]

/-- `flipS` as a permutation. -/
def flipE (M C : ℕ) : Equiv.Perm (Sp M C) := Function.Involutive.toPerm flipS flipS_flipS

theorem val_flipS1 {M C : ℕ} (x : Sp M C) : ((flipS x).1 : ℕ) = M - x.1 := by
  simp only [flipS, Fin.val_rev]
  omega

theorem val_flipS2 {M C : ℕ} (x : Sp M C) : ((flipS x).2.1 : ℕ) = C - x.2.1 := by
  simp only [flipS, Fin.val_rev]
  omega

theorem toSt_flipS {M C : ℕ} (x : Sp M C) : toSt (flipS x) = (M - x.1, C - x.2.1, !x.2.2) := by
  simp only [toSt, val_flipS1, val_flipS2]
  rfl

theorem legal_sub {M C d m c : ℕ} (hm : m ≤ M) (hc : c ≤ C) :
    Legal M C d (M - m) (C - c) ↔ Legal M C d m c := by
  unfold Legal
  rw [Nat.sub_sub_self hm, Nat.sub_sub_self hc]
  constructor <;> rintro ⟨-, -, h1, h2⟩ <;> exact ⟨by omega, by omega, h2, h1⟩

theorem forward_flip {M C B d m c m' c' : ℕ} {b b' : Bool} (hm : m ≤ M) (hc : c ≤ C)
    (hm' : m' ≤ M) (hc' : c' ≤ C) :
    Forward B d (M - m, C - c, !b) (M - m', C - c', !b') ↔ Forward B d (m', c', b') (m, c, b) := by
  rw [forward_iff, forward_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, hb⟩
    refine ⟨by simpa using h2, by simpa using h1, by dsimp only at h3 ⊢; omega,
      by dsimp only at h4 ⊢; omega, ?_⟩
    dsimp only at hb ⊢
    rwa [show M - m - (M - m') = m' - m by omega, show C - c - (C - c') = c' - c by omega] at hb
  · rintro ⟨h1, h2, h3, h4, hb⟩
    refine ⟨by simpa using h2, by simpa using h1, by dsimp only at h3 ⊢; omega,
      by dsimp only at h4 ⊢; omega, ?_⟩
    dsimp only at hb ⊢
    rwa [show M - m - (M - m') = m' - m by omega, show C - c - (C - c') = c' - c by omega]

theorem adj_flip {M C B d : ℕ} (x y : Sp M C) :
    (stateGraph M C B d).Adj (flipS x) (flipS y) ↔ (stateGraph M C B d).Adj x y := by
  rw [adj_def, adj_def, toSt_flipS, toSt_flipS, val_flipS1, val_flipS2, val_flipS1, val_flipS2,
    legal_sub x.1.is_le x.2.1.is_le, legal_sub y.1.is_le y.2.1.is_le,
    forward_flip x.1.is_le x.2.1.is_le y.1.is_le y.2.1.is_le,
    forward_flip y.1.is_le y.2.1.is_le x.1.is_le x.2.1.is_le]
  exact and_congr Iff.rfl (and_congr Iff.rfl Or.comm)

theorem adj_submatrix_flip {M C B d : ℕ} :
    ((stateGraph M C B d).adjMatrix ℕ).submatrix (flipE M C) (flipE M C) =
      (stateGraph M C B d).adjMatrix ℕ := by
  ext x y
  rw [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  exact if_congr (adj_flip x y) rfl rfl

theorem pow_submatrix_flip {M C B d : ℕ} (n : ℕ) :
    ((stateGraph M C B d).adjMatrix ℕ ^ n).submatrix (flipE M C) (flipE M C) =
      (stateGraph M C B d).adjMatrix ℕ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Matrix.submatrix_one_equiv _
  | succ n ih =>
    rw [pow_succ, ← Matrix.submatrix_mul_equiv _ _ _ (flipE M C) _, ih, adj_submatrix_flip]

theorem pow_flip {M C B d : ℕ} (n : ℕ) (x y : Sp M C) :
    ((stateGraph M C B d).adjMatrix ℕ ^ n) (flipS x) (flipS y) =
      ((stateGraph M C B d).adjMatrix ℕ ^ n) x y :=
  congrFun (congrFun (pow_submatrix_flip n) x) y

theorem pow_symm {M C B d : ℕ} (n : ℕ) (x y : Sp M C) :
    ((stateGraph M C B d).adjMatrix ℕ ^ n) x y = ((stateGraph M C B d).adjMatrix ℕ ^ n) y x :=
  (((stateGraph M C B d).isSymm_adjMatrix).pow n).apply y x

theorem flipS_start {M C : ℕ} : flipS (start M C) = goal M C := by simp [flipS, start, goal]

/-- **Cut formula.** Split a walk after `a` crossings; the first piece is counted backwards
from the goal through the bank-swapping symmetry. -/
theorem cut {M C B d : ℕ} (a b : ℕ) :
    ((stateGraph M C B d).adjMatrix ℕ ^ (a + b)) (start M C) (goal M C) =
      ∑ y, ((stateGraph M C B d).adjMatrix ℕ ^ a) (flipS y) (goal M C) *
        ((stateGraph M C B d).adjMatrix ℕ ^ b) y (goal M C) := by
  rw [pow_add, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [pow_symm a (start M C) y, ← pow_flip a y (start M C), flipS_start]

theorem solutionCount_eq {M C B d : ℕ} (L : ℕ) :
    solutionCount M C B d L = ((stateGraph M C B d).adjMatrix ℕ ^ L) (start M C) (goal M C) := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id, solutionCount,
    ← Nat.card_eq_fintype_card]
  rfl

theorem legal_start {r i d : ℕ} (hdr : d ≤ r) : Legal (r + i) i d (r + i) i := by
  unfold Legal Safe
  omega

theorem toSt_start {M C : ℕ} : toSt (start M C) = (M, C, true) := by simp [toSt, start]

/-- If the tight walk count is positive, it is the number of shortest solutions. -/
theorem shortest_eq {r B d i K : ℕ} (hB : 2 ≤ B) (hdr : d ≤ r)
    (hT : 2 * i + r = K * (B - 1) + B)
    (hpos : 0 < W (legalB (r + i) i d) B d (2 * K + 1) (r + i, i, true)) :
    shortestCount (r + i) i B d = W (legalB (r + i) i d) B d (2 * K + 1) (r + i, i, true) := by
  have hst : Legal (r + i) i d (start (r + i) i).1 (start (r + i) i).2.1 := by
    simp only [start, Fin.val_last]
    exact legal_start hdr
  have hW : ∀ n, solutionCount (r + i) i B d n =
      W (legalB (r + i) i d) B d n (r + i, i, true) := by
    intro n
    rw [solutionCount_eq, pow_apply_eq_W n _ hst, toSt_start]
  have hdist : minSteps (r + i) i B d = 2 * K + 1 := by
    have h1 : 0 < solutionCount (r + i) i B d (2 * K + 1) := by rw [hW]; exact hpos
    obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 h1).1
    obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist ⟨p⟩
    have hle : minSteps (r + i) i B d ≤ 2 * K + 1 := hp ▸ SimpleGraph.dist_le p
    have : Nonempty {p : (stateGraph (r + i) i B d).Walk (start (r + i) i) (goal (r + i) i) //
        p.length = minSteps (r + i) i B d} := ⟨⟨q, hq⟩⟩
    have h2 : 0 < solutionCount (r + i) i B d (minSteps (r + i) i B d) := Nat.card_pos
    rw [hW] at h2
    have hr := (rigidity (by omega) _ _ (Nat.pos_iff_ne_zero.1 h2)).1
    rw [extra_true] at hr
    simp only at hr
    have hmul : (2 * K + 1) * (B - 1) ≤ minSteps (r + i) i B d * (B - 1) := by
      have : (2 * K + 1) * (B - 1) = 2 * (K * (B - 1)) + (B - 1) := by ring
      omega
    have := Nat.le_of_mul_le_mul_right hmul (by omega)
    omega
  rw [shortestCount, hdist, hW]

/-! ## The transfer theorem -/

/-- People on the starting bank at round `j`: `2 j + 1` crossings left, boat at the start. -/
def sR (B j : ℕ) : ℕ := j * (B - 1) + B

/-- The state with `s` people on the starting bank and `m - c = u`, boat at the start. -/
def bst (s u : ℕ) : St := ((s + u) / 2, s - (s + u) / 2, true)

/-- Round-`j` walk counts of the instance `(r + i, i)`, indexed by `u = m - c`. -/
def Fi (r B d i j u : ℕ) : ℕ :=
  if (sR B j + u) % 2 = 0 then W (legalB (r + i) i d) B d (2 * j + 1) (bst (sR B j) u) else 0

/-- End vector: round-`j0` walk counts in the window model. -/
def Evec (r B d j0 u : ℕ) : ℕ :=
  if (sR B j0 + u) % 2 = 0 then W (locB r d) B d (2 * j0 + 1) (bst (sR B j0) u) else 0

/-- Start vector: `2 k`-crossing walk counts in the window model from the bank-swapped state. -/
def Vvec (r B d k u : ℕ) : ℕ :=
  W (locB r d) B d (2 * k)
    ((k * (B - 1) + r - u) / 2, k * (B - 1) - (k * (B - 1) + r - u) / 2, false)

/-- Iterates of the band operator on the end vector. -/
def Titer (r B d j0 t : ℕ) : ℕ → ℕ := (fun g => T r B d g)^[t] (Evec r B d j0)

theorem Titer_zero (r B d j0 : ℕ) : Titer r B d j0 0 = Evec r B d j0 := rfl

theorem Titer_succ (r B d j0 t u : ℕ) :
    Titer r B d j0 (t + 1) u = T r B d (Titer r B d j0 t) u := by
  unfold Titer
  rw [Function.iterate_succ_apply']

/-- The band `[d, r - d]` of values of `u = m - c`. -/
def bandList (r d : ℕ) : List ℕ := List.range' d (r + 1 - 2 * d)

theorem mem_bandList {r d u : ℕ} : u ∈ bandList r d ↔ d ≤ u ∧ u + d ≤ r := by
  unfold bandList
  rw [List.mem_range'_1]
  omega

/-- **Band step.** Deep inside the instance, one round trip from a band state stays in the band,
and the legal round trips are exactly those counted by `T`. -/
theorem bandStep {r C B d n c u : ℕ} (hB : 1 ≤ B) (hT : Tight B (n + 2) (c + u, c, true))
    (hc : B + 1 ≤ c) (hm : c + u + 2 ≤ r + C) (hc2 : c + 2 ≤ C) :
    W (legalB (r + C) C d) B d (n + 2) (c + u, c, true) =
      T r B d (fun v => W (legalB (r + C) C d) B d n (bst (2 * c + u - (B - 1)) v)) u := by
  rw [W_succ_tight hB hT]
  unfold T
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨hbo, hsz⟩ := mem_tLoads.1 he
  simp only at hsz
  rw [lsz_true] at hsz
  have hw : (e.1 ≤ c + u ∧ e.2 ≤ c ∧ legalB (r + C) C d (c + u - e.1) (c - e.2) = true) ↔
      bandN r d (u + e.2) e.1 := by
    rw [legal_interior (by omega) (by omega) (by omega) (by omega)]
    unfold bandN
    constructor
    · intro h; omega
    · intro h; omega
  by_cases hb : bandN r d (u + e.2) e.1
  · have hs := step_some_true (P := legalB (r + C) C d) (hw.2 hb)
    rw [if_pos hb, hs]
    have hT' := step_tight hT he hs
    show W (legalB (r + C) C d) B d (n + 1) (c + u - e.1, c - e.2, false) = _
    rw [W_succ_tight hB hT']
    apply congrArg List.sum
    apply List.map_congr_left
    intro f hf
    obtain ⟨-, hfs⟩ := mem_tLoads.1 hf
    simp only at hfs
    rw [lsz_false] at hfs
    have hz : legalB (r + C) C d (c + u - e.1 + f.1) (c - e.2 + f.2) = true ↔
        bandN r d (u + e.2 + f.1) (e.1 + f.2) := by
      rw [legal_interior (by omega) (by omega) (by omega) (by omega)]
      unfold bandN
      constructor
      · intro h; omega
      · intro h; omega
    by_cases hb2 : bandN r d (u + e.2 + f.1) (e.1 + f.2)
    · rw [if_pos hb2, step_some_false (hz.2 hb2)]
      show W _ B d n _ = W _ B d n _
      congr 1
      unfold bandN at hb hb2
      simp only [bst, Prod.mk.injEq, and_true]
      omega
    · rw [if_neg hb2, step_none_false (fun h => hb2 (hz.1 h))]
      rfl
  · rw [if_neg hb, step_none_true (fun h => hb (hw.1 h))]
    rfl

theorem Frec {r B d i j : ℕ} (hB : 2 ≤ B) (hj1 : 2 * B + 2 + r ≤ sR B (j + 1) + d)
    (hj2 : sR B (j + 1) + 4 ≤ 2 * i + d) {u : ℕ} (hu1 : d ≤ u) (hu2 : u + d ≤ r) :
    Fi r B d i (j + 1) u = T r B d (Fi r B d i j) u := by
  have hs : sR B (j + 1) = sR B j + (B - 1) := by unfold sR; rw [add_one_mul]; omega
  have hsj : sR B (j + 1) = (j + 1) * (B - 1) + B := rfl
  by_cases hp : (sR B (j + 1) + u) % 2 = 0
  · rw [Fi, if_pos hp]
    have hbst : bst (sR B (j + 1)) u =
        ((sR B (j + 1) - u) / 2 + u, (sR B (j + 1) - u) / 2, true) := by
      simp only [bst, Prod.mk.injEq, and_true]
      omega
    have hTi : Tight B (2 * j + 1 + 2) ((sR B (j + 1) - u) / 2 + u, (sR B (j + 1) - u) / 2, true) := by
      unfold Tight
      rw [extra_true]
      simp only
      have : (2 * j + 1 + 2) * (B - 1) = 2 * ((j + 1) * (B - 1)) + (B - 1) := by ring
      omega
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, hbst,
      bandStep (by omega) hTi (by omega) (by omega) (by omega)]
    apply T_congr
    intro e he f hf hb2
    obtain ⟨-, he2⟩ := mem_tLoads.1 he
    rw [lsz_true] at he2
    obtain ⟨-, hf2⟩ := mem_tLoads.1 hf
    rw [lsz_false] at hf2
    unfold bandN at hb2
    rw [Fi, if_pos (by omega),
      show 2 * ((sR B (j + 1) - u) / 2) + u - (B - 1) = sR B j by omega]
  · rw [Fi, if_neg hp]
    symm
    rw [T_congr (g' := fun _ => 0), T_zero]
    intro e he f hf hb2
    obtain ⟨-, he2⟩ := mem_tLoads.1 he
    rw [lsz_true] at he2
    obtain ⟨-, hf2⟩ := mem_tLoads.1 hf
    rw [lsz_false] at hf2
    unfold bandN at hb2
    rw [Fi, if_neg (by omega)]

theorem F_Titer {r B d i j0 K' : ℕ} (hB : 2 ≤ B) (hj : 2 * B + 2 + r ≤ sR B (j0 + 1) + d)
    (hK : sR B K' + 4 ≤ 2 * i + d) (hl2 : (2 * j0 + 1) * (B - 1) + 2 ≤ 2 * i - 2) :
    ∀ t, j0 + t ≤ K' → ∀ u, d ≤ u → u + d ≤ r → Fi r B d i (j0 + t) u = Titer r B d j0 t u := by
  intro t
  induction t with
  | zero =>
    intro _ u _ _
    rw [Nat.add_zero, Titer_zero]
    unfold Fi Evec
    rw [agree_loc (by omega) hl2]
  | succ t ih =>
    intro ht u hu1 hu2
    have hm1 := Nat.mul_le_mul_right (B - 1) (show j0 + 1 ≤ j0 + t + 1 by omega)
    have hm2 := Nat.mul_le_mul_right (B - 1) (show j0 + t + 1 ≤ K' by omega)
    rw [← Nat.add_assoc, Frec hB (by unfold sR at hj ⊢; omega) (by unfold sR at hK ⊢; omega)
      hu1 hu2, Titer_succ]
    exact T_congr_band (fun v hv1 hv2 => ih (by omega) v hv1 hv2)

/-- **Transfer theorem.** For a σ = 0 instance `(r + i, i)` deep enough, the tight walk count is
`Σ_u V(u) (T^(K' - j0) E)(u)` with `V`, `E` and `T` independent of `i`. -/
theorem transfer {r B d k j0 i K' : ℕ} (hB : 2 ≤ B) (hdB : d ≤ B) (hdr : d ≤ r)
    (hrB : B ≤ r + 2) (hT : 2 * i + r = (K' + k) * (B - 1) + B)
    (hk1 : r + 4 ≤ k * (B - 1) + d) (hj : 2 * B + 2 + r ≤ sR B (j0 + 1) + d) (hmid : j0 ≤ K')
    (hl1 : 2 * k * (B - 1) + 2 ≤ 2 * i - 2) (hl2 : (2 * j0 + 1) * (B - 1) + 2 ≤ 2 * i - 2) :
    W (legalB (r + i) i d) B d (2 * (K' + k) + 1) (r + i, i, true) =
      ((bandList r d).map fun u => Vvec r B d k u * Titer r B d j0 (K' - j0) u).sum := by
  have hTr : (K' + k) * (B - 1) = K' * (B - 1) + k * (B - 1) := add_mul _ _ _
  have hj0K := Nat.mul_le_mul_right (B - 1) hmid
  have hsj : sR B (j0 + 1) = (j0 + 1) * (B - 1) + B := rfl
  have hj01 : (j0 + 1) * (B - 1) = j0 * (B - 1) + (B - 1) := add_one_mul _ _
  have h2K : (2 * K' + 1) * (B - 1) = 2 * (K' * (B - 1)) + (B - 1) := by ring
  have h2k : 2 * k * (B - 1) = 2 * (k * (B - 1)) := by ring
  have hst : Legal (r + i) i d (start (r + i) i).1 (start (r + i) i).2.1 := by
    simp only [start, Fin.val_last]
    exact legal_start hdr
  rw [← toSt_start, ← pow_apply_eq_W _ _ hst, show 2 * (K' + k) + 1 = 2 * k + (2 * K' + 1) by ring,
    cut]
  -- The surviving middle states: band values of `u` of the right parity.
  set s := sR B K' with hs
  have hsK : s = K' * (B - 1) + B := rfl
  let good : List ℕ := (bandList r d).filter fun u => decide ((s + u) % 2 = 0)
  let yU : ℕ → Sp (r + i) i := fun u =>
    (⟨min ((s + u) / 2) (r + i), by omega⟩, ⟨min (s - (s + u) / 2) i, by omega⟩, true)
  have mem_good : ∀ {u}, u ∈ good ↔ d ≤ u ∧ u + d ≤ r ∧ (s + u) % 2 = 0 := by
    intro u
    simp only [good, List.mem_filter, mem_bandList, decide_eq_true_iff, and_assoc]
  have toSt_yU : ∀ u, d ≤ u → u + d ≤ r → toSt (yU u) = ((s + u) / 2, s - (s + u) / 2, true) := by
    intro u hu1 hu2
    simp only [toSt, yU, Prod.mk.injEq, and_true]
    omega
  set A := (stateGraph (r + i) i B d).adjMatrix ℕ
  let f : Sp (r + i) i → ℕ := fun y => (A ^ (2 * k)) (flipS y) (goal _ _) * (A ^ (2 * K' + 1)) y (goal _ _)
  have hzero : ∀ y, f y ≠ 0 → ∃ u ∈ good, yU u = y := by
    intro y hy
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hy
    have hyl : Legal (r + i) i d y.1 y.2.1 := by
      by_contra h
      exact h2 (pow_apply_illegal _ _ _ h)
    have hfl : Legal (r + i) i d (flipS y).1 (flipS y).2.1 := by
      rw [val_flipS1, val_flipS2, legal_sub y.1.is_le y.2.1.is_le]
      exact hyl
    rw [pow_apply_eq_W _ _ hyl] at h2
    rw [pow_apply_eq_W _ _ hfl, toSt_flipS] at h1
    rcases y with ⟨⟨m, hm⟩, ⟨c, hc⟩, b⟩
    simp only [toSt] at h1 h2 hyl
    have r2 := rigidity (by omega) _ _ h2
    have r1 := rigidity (by omega) _ _ h1
    simp only at r1 r2
    have hb : b = true := by
      rw [r2.2]
      exact decide_eq_true (by omega)
    subst hb
    rw [extra_true] at r2
    rw [Bool.not_true, extra_false] at r1
    have hsum : m + c = s := by omega
    rcases (show m = r + i ∨ m = 0 ∨ c = 0 ∨ c = i ∨ (1 ≤ m ∧ m < r + i ∧ 1 ≤ c ∧ c < i) by
      omega) with hmM | hm0 | hc0 | hcC | hint
    · subst hmM
      exfalso
      apply h2
      apply deadEnd (by omega) hdB (by omega)
      · show 2 * (r + i + c) = (2 * K' + 1) * (B - 1) + (B + 1)
        omega
      · show B + 1 ≤ i - c + d
        omega
    · subst hm0
      exfalso
      apply h1
      rw [Nat.sub_zero]
      apply deadEnd (by omega) hdB (by omega)
      · show 2 * (r + i + (i - c)) = 2 * k * (B - 1) + 0
        omega
      · show 2 * B + 1 ≤ i - (i - c) + d
        omega
    · subst hc0
      exfalso
      unfold Legal Safe at hyl
      omega
    · subst hcC
      exfalso
      unfold Legal Safe at hyl
      omega
    · have hband := (legal_interior (r := r) (C := i) (d := d) hint.1 hint.2.2.1 hint.2.1
        hint.2.2.2).1 (legalB_iff.2 hyl)
      refine ⟨m - c, mem_good.2 ⟨by omega, by omega, by omega⟩, ?_⟩
      apply toSt_injective
      rw [toSt_yU _ (by omega) (by omega)]
      simp only [toSt, Prod.mk.injEq, and_true]
      omega
  have hval : ∀ u ∈ good, f (yU u) = Vvec r B d k u * Fi r B d i K' u := by
    intro u hu
    obtain ⟨hu1, hu2, hp⟩ := mem_good.1 hu
    have ht := toSt_yU u hu1 hu2
    have hyl : Legal (r + i) i d (yU u).1 (yU u).2.1 := by
      have e1 : ((yU u).1 : ℕ) = (s + u) / 2 := by simp only [toSt] at ht; exact (Prod.mk.inj ht).1
      have e2 : ((yU u).2.1 : ℕ) = s - (s + u) / 2 := by
        simp only [toSt] at ht; exact (Prod.mk.inj (Prod.mk.inj ht).2).1
      rw [e1, e2, ← legalB_iff, legal_interior (by omega) (by omega) (by omega) (by omega)]
      omega
    have hfl : Legal (r + i) i d (flipS (yU u)).1 (flipS (yU u)).2.1 := by
      rw [val_flipS1, val_flipS2, legal_sub (yU u).1.is_le (yU u).2.1.is_le]
      exact hyl
    simp only [f]
    rw [pow_apply_eq_W _ _ hyl, pow_apply_eq_W _ _ hfl, toSt_flipS, ht, agree_loc (by omega) hl1]
    have e1 : ((yU u).1 : ℕ) = (s + u) / 2 := by simp only [toSt] at ht; exact (Prod.mk.inj ht).1
    have e2 : ((yU u).2.1 : ℕ) = s - (s + u) / 2 := by
      simp only [toSt] at ht; exact (Prod.mk.inj (Prod.mk.inj ht).2).1
    have e3 : (yU u).2.2 = true := rfl
    rw [e1, e2, e3, Fi, if_pos hp, Vvec]
    congr 2
    simp only [Bool.not_true, Prod.mk.injEq, and_true]
    omega
  have hinj : ∀ a ∈ good.toFinset, ∀ b ∈ good.toFinset, yU a = yU b → a = b := by
    intro a ha b hb hab
    rw [List.mem_toFinset, mem_good] at ha hb
    have := congrArg toSt hab
    rw [toSt_yU a ha.1 ha.2.1, toSt_yU b hb.1 hb.2.1] at this
    simp only [Prod.mk.injEq, and_true] at this
    omega
  have hnodup : good.Nodup := (List.nodup_range').filter _
  calc ∑ y, f y = ∑ y ∈ good.toFinset.image yU, f y := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro y _ hy
          by_contra hne
          obtain ⟨u, hu, rfl⟩ := hzero y hne
          exact hy (Finset.mem_image.2 ⟨u, List.mem_toFinset.2 hu, rfl⟩)
    _ = ∑ u ∈ good.toFinset, f (yU u) := Finset.sum_image hinj
    _ = (good.map fun u => f (yU u)).sum := List.sum_toFinset _ hnodup
    _ = (good.map fun u => Vvec r B d k u * Fi r B d i K' u).sum :=
          congrArg List.sum (List.map_congr_left hval)
    _ = ((bandList r d).map fun u => Vvec r B d k u * Fi r B d i K' u).sum := by
          refine (sum_map_filter_eq _ _ _ ?_).symm
          intro u _ hpu
          rw [decide_eq_false_iff_not] at hpu
          rw [Fi, if_neg hpu, mul_zero]
    _ = ((bandList r d).map fun u => Vvec r B d k u * Titer r B d j0 (K' - j0) u).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro u hu
          rw [mem_bandList] at hu
          have := F_Titer (i := i) (K' := K') hB hj (by omega) hl2 (K' - j0)
            (by omega) u hu.1 hu.2
          rw [Nat.add_sub_cancel' hmid] at this
          rw [this]

/-! ## Reading the window vectors off the memoized tables -/

theorem Evec_eq_tab {r B d j0 u : ℕ} (hB : 1 ≤ B) (hu : u ≤ sR B j0) :
    Evec r B d j0 u = if (sR B j0 + u) % 2 = 0 then
      (tab (locB r d) B d (2 * j0 + 1)).getD ((sR B j0 + u) / 2) 0 else 0 := by
  have hs : sOf B (2 * j0 + 1) = sR B j0 := by
    unfold sOf sR
    rw [if_pos (by omega), show (2 * j0 + 1) / 2 = j0 by omega]
  have hb : bOf (2 * j0 + 1) = true := decide_eq_true (by omega)
  unfold Evec
  split_ifs
  · rw [tab_spec hB _ _ (by rw [hs]; omega), hs, hb]
    rfl
  · rfl

theorem Vvec_eq_tab {r B d k u : ℕ} (hB : 1 ≤ B) (hu : r ≤ k * (B - 1) + u) :
    Vvec r B d k u = (tab (locB r d) B d (2 * k)).getD ((k * (B - 1) + r - u) / 2) 0 := by
  have hs : sOf B (2 * k) = k * (B - 1) := by
    unfold sOf
    rw [if_neg (by omega), show 2 * k / 2 = k by omega, Nat.add_zero]
  have hb : bOf (2 * k) = false := decide_eq_false (by omega)
  rw [tab_spec hB _ _ (by rw [hs]; omega), hs, hb]
  rfl

theorem base_eq_tab {r B d i K : ℕ} (hB : 1 ≤ B) (hT : 2 * i + r = K * (B - 1) + B) :
    W (legalB (r + i) i d) B d (2 * K + 1) (r + i, i, true) =
      (tab (legalB (r + i) i d) B d (2 * K + 1)).getD (r + i) 0 := by
  have hs : sOf B (2 * K + 1) = 2 * i + r := by
    unfold sOf
    rw [if_pos (by omega), show (2 * K + 1) / 2 = K by omega]
    omega
  have hb : bOf (2 * K + 1) = true := decide_eq_true (by omega)
  rw [tab_spec hB _ _ (by rw [hs]; omega), hs, hb, show 2 * i + r - (r + i) = i by omega]

/-! ## Conjecture 3.1: `(r, B, d) = (5, 3, 1)` -/

/-- Closes small arithmetic side goals. -/
macro "zarith" : tactic => `(tactic| first | omega | (norm_num <;> omega))

theorem tLoads31_true : tLoads 3 1 true = [(0, 3), (2, 1), (3, 0)] := by decide

theorem tLoads31_false : tLoads 3 1 false = [(0, 1), (1, 0)] := by decide

theorem T31_1 (g : ℕ → ℕ) : T 5 3 1 g 1 = g 3 := by
  simp [T, tLoads31_true, tLoads31_false, bandN]

theorem T31_3 (g : ℕ → ℕ) : T 5 3 1 g 3 = g 1 + g 3 := by
  simp [T, tLoads31_true, tLoads31_false, bandN]

theorem T31_even (g : ℕ → ℕ) (h2 : g 2 = 0) (h4 : g 4 = 0) :
    T 5 3 1 g 2 = 0 ∧ T 5 3 1 g 4 = 0 := by
  simp [T, tLoads31_true, tLoads31_false, bandN, h2, h4]

theorem Evec31 : ∀ u < 5, Evec 5 3 1 4 u = [0, 5, 0, 8, 0].getD u 0 := by
  intro u hu
  rw [Evec_eq_tab (by norm_num : 1 ≤ 3) (show u ≤ sR 3 4 by unfold sR; omega)]
  revert u
  decide +kernel

theorem Vvec31 : ∀ u < 5, Vvec 5 3 1 4 u = [5, 5, 8, 8, 3].getD u 0 := by
  intro u hu
  rw [Vvec_eq_tab (by norm_num : 1 ≤ 3) (show 5 ≤ 4 * (3 - 1) + u by zarith)]
  revert u
  decide +kernel

/-- The middle iteration is the Fibonacci recurrence. -/
theorem Titer31 : ∀ t, Titer 5 3 1 4 t 1 = Nat.fib (t + 5) ∧ Titer 5 3 1 4 t 2 = 0 ∧
    Titer 5 3 1 4 t 3 = Nat.fib (t + 6) ∧ Titer 5 3 1 4 t 4 = 0
  | 0 => by
    rw [Titer_zero, Evec31 1 (by norm_num), Evec31 2 (by norm_num), Evec31 3 (by norm_num),
      Evec31 4 (by norm_num)]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := Titer31 t
    obtain ⟨e2, e4⟩ := T31_even _ h2 h4
    rw [Titer_succ, Titer_succ, Titer_succ, Titer_succ, T31_1, T31_3, h1, h3]
    refine ⟨rfl, e2, ?_, e4⟩
    rw [show t + 1 + 6 = t + 5 + 2 by omega, Nat.fib_add_two (n := t + 5),
      show t + 5 + 1 = t + 6 by omega]

theorem conj31_transfer {i : ℕ} (hi : 11 ≤ i) :
    W (legalB (5 + i) i 1) 3 1 (2 * (i - 3 + 4) + 1) (5 + i, i, true) =
      ((bandList 5 1).map fun u => Vvec 5 3 1 4 u * Titer 5 3 1 4 (i - 3 - 4) u).sum :=
  transfer (r := 5) (B := 3) (d := 1) (k := 4) (j0 := 4) (i := i) (K' := i - 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    (by norm_num [sR]) (by omega) (by omega) (by omega)

theorem conj31_value {i : ℕ} (hi : 11 ≤ i) :
    W (legalB (5 + i) i 1) 3 1 (2 * (i + 1) + 1) (5 + i, i, true) = Nat.fib (i + 4) := by
  have hW := conj31_transfer hi
  rw [show 2 * (i - 3 + 4) + 1 = 2 * (i + 1) + 1 by omega, show i - 3 - 4 = i - 7 by omega,
    show bandList 5 1 = [1, 2, 3, 4] from rfl] at hW
  rw [hW]
  obtain ⟨h1, h2, h3, h4⟩ := Titer31 (i - 7)
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil, h1, h2, h3, h4,
    Vvec31 1 (by norm_num), Vvec31 3 (by norm_num), Nat.mul_zero, Nat.mul_zero]
  have hf : Nat.fib (i + 4) = 5 * Nat.fib (i - 7 + 5) + 8 * Nat.fib (i - 7 + 6) := by
    rw [show i + 4 = 5 + (i - 7 + 5) + 1 by omega, Nat.fib_add,
      show i - 7 + 5 + 1 = i - 7 + 6 by omega]
    rfl
  rw [hf]
  show 5 * Nat.fib (i - 7 + 5) + (0 + (8 * Nat.fib (i - 7 + 6) + (0 + 0))) =
    5 * Nat.fib (i - 7 + 5) + 8 * Nat.fib (i - 7 + 6)
  simp only [Nat.zero_add, Nat.add_zero]

theorem conj31_large {i : ℕ} (hi : 11 ≤ i) : shortestCount (i + 5) i 3 1 = Nat.fib (i + 4) := by
  rw [add_comm i 5, shortest_eq (r := 5) (B := 3) (d := 1) (i := i) (K := i + 1) (by norm_num)
    (by norm_num) (by omega) (by rw [conj31_value hi]; exact Nat.fib_pos.2 (by omega)),
    conj31_value hi]

theorem conj31_base (i v : ℕ)
    (hv : (tab (legalB (5 + i) i 1) 3 1 (2 * (i + 1) + 1)).getD (5 + i) 0 = v) (hpos : 0 < v) :
    shortestCount (i + 5) i 3 1 = v := by
  have hT : 2 * i + 5 = (i + 1) * (3 - 1) + 3 := by zarith
  rw [add_comm i 5, shortest_eq (r := 5) (B := 3) (d := 1) (i := i) (K := i + 1) (by zarith)
    (by zarith) hT (by rw [base_eq_tab (by norm_num) hT, hv]; exact hpos),
    base_eq_tab (by norm_num) hT, hv]

/-- **Conjecture 3.1 (Spahn–Zeilberger), proved.** With `i + 5` missionaries, `i` cannibals,
boat capacity `3` and safety margin `1`, the number of shortest solutions is `F_{i+4}` for every
`i ≥ 3`. -/
theorem conjecture_3_1 (i : ℕ) (hi : 3 ≤ i) : shortestCount (i + 5) i 3 1 = Nat.fib (i + 4) := by
  rcases (show i ≤ 10 ∨ 11 ≤ i by omega) with h | h
  · interval_cases i
    · exact (conj31_base 3 13 (by decide +kernel) (by norm_num)).trans rfl
    · exact (conj31_base 4 21 (by decide +kernel) (by norm_num)).trans rfl
    · exact (conj31_base 5 34 (by decide +kernel) (by norm_num)).trans rfl
    · exact (conj31_base 6 55 (by decide +kernel) (by norm_num)).trans rfl
    · exact (conj31_base 7 89 (by decide +kernel) (by norm_num)).trans rfl
    · exact (conj31_base 8 144 (by decide +kernel) (by norm_num)).trans rfl
    · exact (conj31_base 9 233 (by decide +kernel) (by norm_num)).trans rfl
    · exact (conj31_base 10 377 (by decide +kernel) (by norm_num)).trans rfl
  · exact conj31_large h

/-- The bound `i ≥ 3` in Conjecture 3.1 is needed: for `i = 1, 2` there are `4` shortest
solutions, while `F_5 = 5` and `F_6 = 8`. -/
theorem conjecture_3_1_boundary :
    shortestCount (1 + 5) 1 3 1 = 4 ∧ shortestCount (2 + 5) 2 3 1 = 4 ∧
      Nat.fib (1 + 4) = 5 ∧ Nat.fib (2 + 4) = 8 :=
  ⟨conj31_base 1 4 (by decide +kernel) (by norm_num),
    conj31_base 2 4 (by decide +kernel) (by norm_num), rfl, rfl⟩

/-! ## Conjecture 4.1: `(r, B, d) = (9, 2, 0)` -/

theorem tLoads41_true : tLoads 2 0 true = [(0, 2), (1, 1), (2, 0)] := by decide

theorem tLoads41_false : tLoads 2 0 false = [(0, 1), (1, 0)] := by decide

/-- End vector `E`, entries `u = 0, …, 9`. -/
def E41 : List ℕ :=
  [23518778, 0, 44777602, 0, 56997682, 0, 51941742, 0, 30682918, 0]

/-- Start vector `V`, entries `u = 0, …, 9`. -/
def V41 : List ℕ :=
  [30682918, 82624660, 82624660, 108939424, 108939424, 101775284, 101775284, 68296380, 68296380,
    23518778]

/-- Iterates of the band operator as lists, for kernel evaluation. -/
def TL41 (t : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) E41
    (fun _ l => (List.range 10).map fun u => T 9 2 0 (fun v => l.getD v 0) u) t

theorem Evec41 : ∀ u < 10, Evec 9 2 0 12 u = E41.getD u 0 := by
  intro u hu
  rw [Evec_eq_tab (by norm_num : 1 ≤ 2) (show u ≤ sR 2 12 by unfold sR; omega)]
  revert u
  decide +kernel

theorem Vvec41 : ∀ u < 10, Vvec 9 2 0 13 u = V41.getD u 0 := by
  intro u hu
  rw [Vvec_eq_tab (by norm_num : 1 ≤ 2) (show 9 ≤ 13 * (2 - 1) + u by zarith)]
  revert u
  decide +kernel

theorem Titer41 : ∀ t u, u < 10 → Titer 9 2 0 12 t u = (TL41 t).getD u 0 := by
  intro t
  induction t with
  | zero => intro u hu; rw [Titer_zero]; exact Evec41 u hu
  | succ t ih =>
    intro u hu
    rw [Titer_succ, T_congr_band (r := 9) (B := 2) (d := 0)
      (g' := fun v => (TL41 t).getD v 0) (fun v _ hv => ih v (by omega))]
    show _ = (((List.range 10).map fun u => T 9 2 0 (fun v => (TL41 t).getD v 0) u)).getD u 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu, Option.map_some,
      Option.getD_some]

/-- `vZ t u`: the iterates as integers. -/
def vZ (t u : ℕ) : ℤ := (Titer 9 2 0 12 t u : ℤ)

theorem vZ_succ (t u : ℕ) : T 9 2 0 (fun v => vZ t v) u = vZ (t + 1) u := by
  show _ = ((Titer 9 2 0 12 (t + 1) u : ℕ) : ℤ)
  rw [Titer_succ, T_cast]
  rfl

/-- The reversed denominator `z⁴ - 39 z³ + 337 z² - 384 z + 4` applied to the iterates with
stride two. -/
def comb41 (t u : ℕ) : ℤ :=
  4 * vZ t u + (-384) * vZ (t + 2) u + 337 * vZ (t + 4) u + (-39) * vZ (t + 6) u + vZ (t + 8) u

theorem comb41_succ (t u : ℕ) : comb41 (t + 1) u = T 9 2 0 (fun v => comb41 t v) u := by
  unfold comb41
  rw [T_add, T_add, T_add, T_add, T_mul, T_mul, T_mul, T_mul, vZ_succ, vZ_succ, vZ_succ,
    vZ_succ, vZ_succ, show t + 1 + 2 = t + 2 + 1 by omega, show t + 1 + 4 = t + 4 + 1 by omega,
    show t + 1 + 6 = t + 6 + 1 by omega, show t + 1 + 8 = t + 8 + 1 by omega]

theorem comb41_zero : ∀ u < 10, comb41 0 u = 0 := by
  intro u hu
  have h : 4 * (TL41 0).getD u 0 + 337 * (TL41 4).getD u 0 + (TL41 8).getD u 0 =
      384 * (TL41 2).getD u 0 + 39 * (TL41 6).getD u 0 := by
    revert u
    decide +kernel
  have hz := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at hz
  show 4 * vZ 0 u + (-384) * vZ 2 u + 337 * vZ 4 u + (-39) * vZ 6 u + vZ 8 u = 0
  unfold vZ
  rw [Titer41 0 u hu, Titer41 2 u hu, Titer41 4 u hu, Titer41 6 u hu, Titer41 8 u hu]
  linarith

theorem comb41_eq_zero : ∀ t u, u < 10 → comb41 t u = 0 := by
  intro t
  induction t with
  | zero => exact comb41_zero
  | succ t ih =>
    intro u _
    rw [comb41_succ, T_congr_band (r := 9) (B := 2) (d := 0) (g' := fun _ => (0 : ℤ))
      (fun v _ hv => ih v (by omega)), T_zero]

theorem T41_up (g : ℕ → ℕ) : g 1 ≤ T 9 2 0 g 0 := by
  simp [T, tLoads41_true, tLoads41_false, bandN]

theorem T41_down (g : ℕ → ℕ) : g 0 ≤ T 9 2 0 g 1 := by
  simp [T, tLoads41_true, tLoads41_false, bandN]
  omega

theorem Titer41_pos : ∀ t, 23518778 ≤ Titer 9 2 0 12 (2 * t) 0
  | 0 => le_of_eq (Evec41 0 (by norm_num)).symm
  | t + 1 => by
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, Titer_succ]
    refine le_trans (Titer41_pos t) (le_trans ?_ (T41_up _))
    rw [Titer_succ]
    exact T41_down _

/-- The shortest-solution counts of Conjecture 4.1: `n + 9` missionaries, `n` cannibals, boat
capacity `2`, margin `0`. -/
noncomputable def A41 (n : ℕ) : ℕ := shortestCount (n + 9) n 2 0

theorem A41_large {n : ℕ} (hn : 15 ≤ n) :
    A41 n = ((bandList 9 0).map fun u => Vvec 9 2 0 13 u * Titer 9 2 0 12 (2 * n - 18) u).sum := by
  have hW := transfer (r := 9) (B := 2) (d := 0) (k := 13) (j0 := 12) (i := n) (K' := 2 * n - 6)
    (by zarith) (by zarith) (by zarith) (by zarith) (by zarith) (by zarith) (by decide)
    (by zarith) (by zarith) (by zarith)
  rw [show 2 * (2 * n - 6 + 13) + 1 = 2 * (2 * n + 7) + 1 by omega,
    show 2 * n - 6 - 12 = 2 * n - 18 by omega] at hW
  have hpos : 0 < W (legalB (9 + n) n 0) 2 0 (2 * (2 * n + 7) + 1) (9 + n, n, true) := by
    rw [hW, show bandList 9 0 = 0 :: List.range' 1 9 from rfl, List.map_cons, List.sum_cons,
      Vvec41 0 (by norm_num)]
    have h1 := Titer41_pos (n - 9)
    rw [show 2 * (n - 9) = 2 * n - 18 by omega] at h1
    have h0 : V41.getD 0 0 = 30682918 := rfl
    rw [h0]
    have : 0 < 30682918 * Titer 9 2 0 12 (2 * n - 18) 0 := Nat.mul_pos (by norm_num) (by omega)
    omega
  rw [A41, add_comm n 9, shortest_eq (r := 9) (B := 2) (d := 0) (i := n) (K := 2 * n + 7)
    (by zarith) (by zarith) (by zarith) hpos, hW]

theorem A41_base (n v : ℕ)
    (hv : (tab (legalB (9 + n) n 0) 2 0 (2 * (2 * n + 7) + 1)).getD (9 + n) 0 = v)
    (hpos : 0 < v) : A41 n = v := by
  have hT : 2 * n + 9 = (2 * n + 7) * (2 - 1) + 2 := by zarith
  rw [A41, add_comm n 9, shortest_eq (r := 9) (B := 2) (d := 0) (i := n) (K := 2 * n + 7)
    (by zarith) (by zarith) hT (by rw [base_eq_tab (by norm_num) hT, hv]; exact hpos),
    base_eq_tab (by norm_num) hT, hv]

theorem A41_mid (n v : ℕ) (hn : 15 ≤ n)
    (hv : ((List.range 10).map fun u => V41.getD u 0 * (TL41 (2 * n - 18)).getD u 0).sum = v) :
    A41 n = v := by
  rw [A41_large hn, ← hv, show bandList 9 0 = List.range 10 from List.range_eq_range'.symm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  rw [List.mem_range] at hu
  rw [Vvec41 u hu, Titer41 _ u hu]

/-- The values `a(0), …, a(18)`. -/
def vals41 : List ℤ :=
  [1, 6765, 1000240, 39397000, 1170245712, 32801594236, 900077096916, 24498084513376,
    664690445564748, 18012571294856260, 487893264488822784, 13212743927456338684,
    357791151653506475316, 9688439174212494924832, 262345251782140898650476,
    7103799769053120918866788, 192356770620781217015828544,
    5208635354967210969061289116, 141039356874827227528306300884]

theorem A41_eq_vals : ∀ k < 19, (A41 k : ℤ) = vals41.getD k 0 := by
  intro k hk
  interval_cases k
  · exact congrArg Nat.cast (A41_base 0 1 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 1 6765 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 2 1000240 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 3 39397000 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 4 1170245712 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 5 32801594236 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 6 900077096916 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 7 24498084513376 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 8 664690445564748 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 9 18012571294856260 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 10 487893264488822784 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast (A41_base 11 13212743927456338684 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast
      (A41_base 12 357791151653506475316 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast
      (A41_base 13 9688439174212494924832 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast
      (A41_base 14 262345251782140898650476 (by decide +kernel) (by norm_num))
  · exact congrArg Nat.cast
      (A41_mid 15 7103799769053120918866788 (by norm_num) (by decide +kernel))
  · exact congrArg Nat.cast
      (A41_mid 16 192356770620781217015828544 (by norm_num) (by decide +kernel))
  · exact congrArg Nat.cast
      (A41_mid 17 5208635354967210969061289116 (by norm_num) (by decide +kernel))
  · exact congrArg Nat.cast
      (A41_mid 18 141039356874827227528306300884 (by norm_num) (by decide +kernel))

theorem five_comb (l : List ℕ) (V : ℕ → ℤ) (x : ℕ → ℕ → ℤ) (t : ℕ)
    (h : ∀ u ∈ l, 4 * x t u + (-384) * x (t + 2) u + 337 * x (t + 4) u + (-39) * x (t + 6) u +
      x (t + 8) u = 0) :
    4 * (l.map fun u => V u * x t u).sum + (-384) * (l.map fun u => V u * x (t + 2) u).sum +
      337 * (l.map fun u => V u * x (t + 4) u).sum +
      (-39) * (l.map fun u => V u * x (t + 6) u).sum + (l.map fun u => V u * x (t + 8) u).sum =
      0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hl := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    linear_combination V a * ha + hl

theorem A41_cast {m : ℕ} (hm : 15 ≤ m) (j : ℕ) : (A41 (m + j) : ℤ) =
    ((bandList 9 0).map fun u => (Vvec 9 2 0 13 u : ℤ) * vZ (2 * m - 18 + 2 * j) u).sum := by
  rw [A41_large (by omega), Nat.cast_list_sum, List.map_map,
    show 2 * (m + j) - 18 = 2 * m - 18 + 2 * j by omega]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp [vZ]

/-- For `n ≥ 15` the counts satisfy the recurrence of the conjectured denominator. -/
theorem A41_rec {m : ℕ} (hm : 15 ≤ m) :
    (A41 (m + 4) : ℤ) - 39 * A41 (m + 3) + 337 * A41 (m + 2) - 384 * A41 (m + 1) +
      4 * A41 m = 0 := by
  have key := five_comb (bandList 9 0) (fun u => (Vvec 9 2 0 13 u : ℤ)) vZ (2 * m - 18)
    (fun u hu => comb41_eq_zero _ u (by rw [mem_bandList] at hu; omega))
  have h0 : (A41 m : ℤ) =
      ((bandList 9 0).map fun u => (Vvec 9 2 0 13 u : ℤ) * vZ (2 * m - 18) u).sum :=
    A41_cast hm 0
  have h1 : (A41 (m + 1) : ℤ) =
      ((bandList 9 0).map fun u => (Vvec 9 2 0 13 u : ℤ) * vZ (2 * m - 18 + 2) u).sum :=
    A41_cast hm 1
  have h2 : (A41 (m + 2) : ℤ) =
      ((bandList 9 0).map fun u => (Vvec 9 2 0 13 u : ℤ) * vZ (2 * m - 18 + 4) u).sum :=
    A41_cast hm 2
  have h3 : (A41 (m + 3) : ℤ) =
      ((bandList 9 0).map fun u => (Vvec 9 2 0 13 u : ℤ) * vZ (2 * m - 18 + 6) u).sum :=
    A41_cast hm 3
  have h4 : (A41 (m + 4) : ℤ) =
      ((bandList 9 0).map fun u => (Vvec 9 2 0 13 u : ℤ) * vZ (2 * m - 18 + 8) u).sum :=
    A41_cast hm 4
  rw [h0, h1, h2, h3, h4]
  linear_combination key

/-- Denominator `1 - 39 x + 337 x² - 384 x³ + 4 x⁴` (coefficients from `x⁰`). -/
def den41 : List ℤ := [1, -39, 337, -384, 4]

/-- Corrected numerator (the authors' Maple output):
`-(1774224 x⁷ - 63279616 x⁶ - 54735368 x⁵ + 31754164 x⁴ - 2667061 x³ - 736742 x² - 6726 x - 1)`. -/
def num41 : List ℤ := [1, 6726, 736742, 2667061, -31754164, 54735368, 63279616, -1774224]

/-- Numerator as printed in Discrete Math. Lett. 11 (2023), Conjecture 4.1:
`-1774224 x⁷ - 63279616 x⁶ - 54735368 x⁵ + 31754164 x⁴ - 2667061 x³ - 736742 x² - 6726 x - 1`. -/
def numPrinted41 : List ℤ :=
  [-1, -6726, -736742, -2667061, 31754164, -54735368, -63279616, -1774224]

/-- The low coefficients, a finite check. -/
theorem low41 : ∀ n < 19, ∑ k ∈ Finset.range (n + 1), vals41.getD k 0 * den41.getD (n - k) 0 =
    num41.getD n 0 := by
  decide +kernel

theorem coeff_den41 (a : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 4 + 1), a k * den41.getD (m + 4 - k) 0 =
      a (m + 4) - 39 * a (m + 3) + 337 * a (m + 2) - 384 * a (m + 1) + 4 * a m := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_eq_zero]
  · rw [show m + 4 - (m + 4) = 0 by omega, show m + 4 - (m + 3) = 1 by omega,
      show m + 4 - (m + 2) = 2 by omega, show m + 4 - (m + 1) = 3 by omega,
      show m + 4 - m = 4 by omega, show den41.getD 0 0 = 1 from rfl,
      show den41.getD 1 0 = -39 from rfl, show den41.getD 2 0 = 337 from rfl,
      show den41.getD 3 0 = -384 from rfl, show den41.getD 4 0 = 4 from rfl]
    ring
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [List.getD_eq_default den41 0 (show den41.length ≤ m + 4 - k by
      rw [show den41.length = 5 from rfl]; omega), mul_zero]

/-- **Conjecture 4.1 (corrected form), proved.** The generating function of the numbers of
shortest solutions with `n + 9` missionaries, `n` cannibals, boat capacity `2`, margin `0` is
`-(1774224x⁷ - 63279616x⁶ - 54735368x⁵ + 31754164x⁴ - 2667061x³ - 736742x² - 6726x - 1) /
(4x⁴ - 384x³ + 337x² - 39x + 1)`, stated as `A(x) · den(x) = num(x)` in `ℤ⟦X⟧`. -/
theorem conjecture_4_1_corrected :
    PowerSeries.mk (fun n => (A41 n : ℤ)) * PowerSeries.mk (fun n => den41.getD n 0) =
      PowerSeries.mk (fun n => num41.getD n 0) := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  show ∑ k ∈ Finset.range (n + 1), (A41 k : ℤ) * den41.getD (n - k) 0 = num41.getD n 0
  rcases (show n < 19 ∨ 19 ≤ n by omega) with hn | hn
  · rw [← low41 n hn]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [A41_eq_vals k (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [coeff_den41 (fun k => (A41 k : ℤ)) m, List.getD_eq_default num41 0 (show num41.length ≤ m + 4 by
      rw [show num41.length = 8 from rfl]; omega)]
    exact A41_rec (by omega)

/-- **Conjecture 4.1 as printed is false.** Any power series `b` with `b · den = numPrinted`
has constant term `-1`, while there is exactly one shortest solution for `n = 0`. -/
theorem conjecture_4_1_printed_false (b : ℕ → ℤ)
    (h : PowerSeries.mk b * PowerSeries.mk (fun n => den41.getD n 0) =
      PowerSeries.mk (fun n => numPrinted41.getD n 0)) :
    b 0 = -1 ∧ b 0 ≠ A41 0 := by
  have h0 := congrArg (PowerSeries.coeff 0) h
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h0
  have hb : b 0 = -1 := by
    have e1 : den41.getD (0, 0).2 0 = 1 := rfl
    have e2 : numPrinted41.getD 0 0 = -1 := rfl
    rw [e1, e2, mul_one] at h0
    exact h0
  refine ⟨hb, ?_⟩
  rw [hb, A41_eq_vals 0 (by norm_num)]
  decide

theorem conjecture_4_1_printed_ne :
    PowerSeries.mk (fun n => (A41 n : ℤ)) * PowerSeries.mk (fun n => den41.getD n 0) ≠
      PowerSeries.mk (fun n => numPrinted41.getD n 0) :=
  fun h => (conjecture_4_1_printed_false _ h).2 rfl

/-- Restoring only the overall sign still fails: the coefficient of `x⁷` has the wrong sign. -/
theorem conjecture_4_1_sign_restored_ne :
    PowerSeries.mk (fun n => (A41 n : ℤ)) * PowerSeries.mk (fun n => den41.getD n 0) ≠
      PowerSeries.mk (fun n => -numPrinted41.getD n 0) := by
  rw [conjecture_4_1_corrected]
  intro h
  have h7 := congrArg (PowerSeries.coeff 7) h
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h7
  exact absurd h7 (by decide)

end SpahnZeilbergerRiverCrossing
