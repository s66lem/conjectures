import Mathlib

/-!
# Periodic points of the `{213, 231}`-avoiding stack-sorting map

K. Berlow, *Restricted stacks as functions*, Discrete Math. 344(11) (2021) 112571
(arXiv:2008.01164), Conjecture 5.1: the only periodic points of `s_{132,213}` and
`s_{231,213}` are the identity and its reverse. O. Zhang, *The order of the
(123,132)-avoiding stack sort*, Enumer. Combin. Appl. 5:3 (2025) #S2R18, restates it as
Conjecture 4.2. This file proves the `s_{213,231}` half for every `n ≥ 1`.

Conventions. A permutation of size `n` is a list `π` with `π ~ List.range n` (`IsPerm`), so
values are `0, …, n - 1`; `idPerm n` and `revPerm n` are the identity and its reverse. A stack
is a list whose head is the top. The machine `sT P` (Berlow; Cerbai–Claesson–Ferrari) reads the
input left to right: the next entry `x` is pushed onto the stack `S` if the new stack `x :: S`
satisfies `P`, otherwise the top of `S` is popped to the output and the test is repeated; an
entry arriving at an empty stack is pushed; at the end the stack is popped to the output.
`s213_231 = sT Legal`, where `Legal` says the stack read top to bottom avoids `213` and `231`
(`Avoids213`, `Avoids231`, stated with `List.Sublist`).

Main results:

* `legal_cons_iff`, `legal_cons_iff_pushOK`, `s213_231_eq_fast`: on a legal stack the push test
  is "`S.length ≤ 1` or `x` is not strictly between `min S` and `max S`";
* `s213_231_perm`: `s213_231` maps permutations of size `n` to permutations of size `n`;
* `s213_231_getLast` (F1): the last output entry is the first input entry;
* `stack_invariant` (F2): during the run on `b :: w` the stack is `X ++ [b]`, its entries above
  `b` increase going up and its entries below `b` decrease going up;
* `s213_231_comp`: `s213_231` commutes with the complement `x ↦ n - 1 - x`;
* `ext_monovariant` (Lemma A): with `ext u` the number of entries of `u` that are the minimum or
  maximum of the suffix they start, `ext π + [π₁ ∉ {0, n - 1}] ≤ ext (s213_231 π)`;
* `s213_231_id`, `s213_231_rev`: `s213_231` swaps `idPerm n` and `revPerm n`;
* `berlow_conjecture_5_1_213_231`: for `n ≥ 1`, `π` is a periodic point iff it is
  `idPerm n` or `revPerm n`.
-/

open scoped List

namespace BerlowZhangStackSorting213231

/-! ## Patterns and the restricted-stack machine -/

/-- `l` (a stack read top to bottom) avoids `213`: no subsequence `a b c` with `b < a < c`. -/
def Avoids213 (l : List ℕ) : Prop := ∀ a b c : ℕ, [a, b, c] <+ l → ¬ (b < a ∧ a < c)

/-- `l` avoids `231`: no subsequence `a b c` with `c < a < b`. -/
def Avoids231 (l : List ℕ) : Prop := ∀ a b c : ℕ, [a, b, c] <+ l → ¬ (c < a ∧ a < b)

/-- A stack is legal for `T = {213, 231}` if, read top to bottom, it avoids both patterns. -/
def Legal (l : List ℕ) : Prop := Avoids213 l ∧ Avoids231 l

theorem legal_nil : Legal [] :=
  ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

theorem pair_sublist : ∀ {S : List ℕ} {a c : ℕ}, a ∈ S → c ∈ S → a ≠ c →
    [a, c] <+ S ∨ [c, a] <+ S
  | [], _, _, ha, _, _ => by simp at ha
  | y :: S, a, c, ha, hc, hne => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hc with rfl | hc'
      · exact absurd rfl hne
      · exact Or.inl (List.Sublist.cons_cons a (List.singleton_sublist.2 hc'))
    · rcases List.mem_cons.1 hc with rfl | hc'
      · exact Or.inr (List.Sublist.cons_cons c (List.singleton_sublist.2 ha'))
      · rcases pair_sublist ha' hc' hne with h | h
        · exact Or.inl (List.Sublist.cons y h)
        · exact Or.inr (List.Sublist.cons y h)

/-- Pushing `x` onto `S` gives a legal stack iff `S` is legal and `x` does not lie strictly
between two entries of `S`. -/
theorem legal_cons_iff {x : ℕ} {S : List ℕ} :
    Legal (x :: S) ↔ Legal S ∧ ¬ ∃ a ∈ S, ∃ c ∈ S, a < x ∧ x < c := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun a b c h => h1 a b c (List.Sublist.cons x h),
      fun a b c h => h2 a b c (List.Sublist.cons x h)⟩, ?_⟩
    rintro ⟨a, ha, c, hc, hax, hxc⟩
    rcases pair_sublist ha hc (by omega) with h | h
    · exact h1 x a c (List.Sublist.cons_cons x h) ⟨hax, hxc⟩
    · exact h2 x c a (List.Sublist.cons_cons x h) ⟨hax, hxc⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun a b c h => ?_, fun a b c h => ?_⟩
    · rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
      · exact h1 a b c h
      · injection hr with e1 e2
        subst e1 e2
        rintro ⟨hba, hac⟩
        exact h3 ⟨b, h.subset (by simp), c, h.subset (by simp), hba, hac⟩
    · rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
      · exact h2 a b c h
      · injection hr with e1 e2
        subst e1 e2
        rintro ⟨hca, hab⟩
        exact h3 ⟨c, h.subset (by simp), b, h.subset (by simp), hca, hab⟩

/-- Decision procedure for `Legal`, by recursion through `legal_cons_iff`. -/
def decLegal : (l : List ℕ) → Decidable (Legal l)
  | [] => isTrue legal_nil
  | _ :: S =>
    haveI := decLegal S
    decidable_of_iff _ legal_cons_iff.symm

instance : DecidablePred Legal := decLegal

theorem legal_single (x : ℕ) : Legal [x] :=
  legal_cons_iff.2 ⟨legal_nil, by simp⟩

theorem legal_pair (y b : ℕ) : Legal [y, b] :=
  legal_cons_iff.2 ⟨legal_single b, by
    rintro ⟨a, ha, c, hc, h1, h2⟩
    rw [List.mem_singleton] at ha hc
    omega⟩

/-- One input step of the restricted-stack machine with stack condition `P`: returns the
entries popped (in output order) and the new stack (head = top). -/
def stackInsert (P : List ℕ → Prop) [DecidablePred P] (x : ℕ) :
    List ℕ → List ℕ × List ℕ
  | [] => ([], [x])
  | y :: S =>
    if P (x :: y :: S) then ([], x :: y :: S)
    else (y :: (stackInsert P x S).1, (stackInsert P x S).2)

/-- Run the machine on the remaining input, starting from stack `S`; at the end the stack is
popped top to bottom. -/
def stackRun (P : List ℕ → Prop) [DecidablePred P] : List ℕ → List ℕ → List ℕ
  | [], S => S
  | x :: xs, S => (stackInsert P x S).1 ++ stackRun P xs (stackInsert P x S).2

/-- The restricted-stack map `s_T` for the stack condition `P`. -/
def sT (P : List ℕ → Prop) [DecidablePred P] (π : List ℕ) : List ℕ := stackRun P π []

/-- Berlow's map `s_{213,231}`. -/
def s213_231 : List ℕ → List ℕ := sT Legal

/-- Permutations of size `n`, with values `0, …, n - 1`. -/
def IsPerm (n : ℕ) (π : List ℕ) : Prop := π.Perm (List.range n)

def idPerm (n : ℕ) : List ℕ := List.range n

def revPerm (n : ℕ) : List ℕ := (List.range n).reverse

/-! ## The fast push criterion -/

/-- Push test on the current stack `S`: at most one entry, or `x` is not strictly between
`min S` and `max S`. -/
def PushOK (x : ℕ) (S : List ℕ) : Prop :=
  S.length ≤ 1 ∨ ¬ (S.min?.any (· < x) = true ∧ S.max?.any (x < ·) = true)

instance (x : ℕ) (S : List ℕ) : Decidable (PushOK x S) := by
  unfold PushOK; infer_instance

def fastInsert (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [x])
  | y :: S =>
    if PushOK x (y :: S) then ([], x :: y :: S)
    else (y :: (fastInsert x S).1, (fastInsert x S).2)

def fastRun : List ℕ → List ℕ → List ℕ
  | [], S => S
  | x :: xs, S => (fastInsert x S).1 ++ fastRun xs (fastInsert x S).2

/-- The `{213, 231}` machine with the min/max push test. -/
def s213_231_fast (π : List ℕ) : List ℕ := fastRun π []

theorem min_any_iff (x : ℕ) (S : List ℕ) : S.min?.any (· < x) = true ↔ ∃ a ∈ S, a < x := by
  cases h : S.min? with
  | none =>
    rw [List.min?_eq_none_iff] at h
    subst h
    simp
  | some m =>
    rw [List.min?_eq_some_iff] at h
    rw [Option.any_some, decide_eq_true_eq]
    exact ⟨fun hm => ⟨m, h.1, hm⟩, fun ⟨a, ha, hax⟩ => lt_of_le_of_lt (h.2 a ha) hax⟩

theorem max_any_iff (x : ℕ) (S : List ℕ) : S.max?.any (x < ·) = true ↔ ∃ c ∈ S, x < c := by
  cases h : S.max? with
  | none =>
    rw [List.max?_eq_none_iff] at h
    subst h
    simp
  | some m =>
    rw [List.max?_eq_some_iff] at h
    rw [Option.any_some, decide_eq_true_eq]
    exact ⟨fun hm => ⟨m, h.1, hm⟩, fun ⟨c, hc, hxc⟩ => lt_of_lt_of_le hxc (h.2 c hc)⟩

/-- On a legal stack, the literal pattern test coincides with the min/max test. -/
theorem legal_cons_iff_pushOK {x : ℕ} {S : List ℕ} (hS : Legal S) :
    Legal (x :: S) ↔ PushOK x S := by
  rw [legal_cons_iff, PushOK, min_any_iff, max_any_iff]
  constructor
  · rintro ⟨-, h⟩
    right
    rintro ⟨⟨a, ha, hax⟩, ⟨c, hc, hxc⟩⟩
    exact h ⟨a, ha, c, hc, hax, hxc⟩
  · intro h
    refine ⟨hS, ?_⟩
    rintro ⟨a, ha, c, hc, hax, hxc⟩
    rcases h with h | h
    · cases S with
      | nil => simp at ha
      | cons s t =>
        cases t with
        | nil =>
          rw [List.mem_singleton] at ha hc
          omega
        | cons u v =>
          simp only [List.length_cons] at h
          omega
    · exact h ⟨⟨a, ha, hax⟩, ⟨c, hc, hxc⟩⟩

/-! ## Basic facts about the machine -/

section Generic

variable {P : List ℕ → Prop} [DecidablePred P]

/-- Each step pops a prefix `(stackInsert P y S).1` of the stack and pushes `y`. -/
theorem ins_spec (y : ℕ) : ∀ S : List ℕ,
    ∃ T, S = (stackInsert P y S).1 ++ T ∧ (stackInsert P y S).2 = y :: T
  | [] => ⟨[], rfl, rfl⟩
  | t :: S => by
    by_cases hc : P (y :: t :: S)
    · exact ⟨t :: S, by simp [stackInsert, hc]⟩
    · obtain ⟨T, h1, h2⟩ := ins_spec y S
      refine ⟨T, ?_, ?_⟩
      · simp only [stackInsert, if_neg hc]
        exact congrArg (t :: ·) h1
      · simp only [stackInsert, if_neg hc]
        exact h2

/-- If `y :: T0` passes the test, popping stops before reaching `T0`. -/
theorem ins_stop (y : ℕ) (T0 : List ℕ) (hT0 : P (y :: T0)) :
    ∀ A : List ℕ, ∃ Pp A', stackInsert P y (A ++ T0) = (Pp, y :: (A' ++ T0))
  | [] => by
    cases T0 with
    | nil => exact ⟨[], [], rfl⟩
    | cons t T0 =>
      refine ⟨[], [], ?_⟩
      simp only [List.nil_append, stackInsert]
      rw [if_pos hT0]
  | a :: A => by
    obtain ⟨Pp, A', h⟩ := ins_stop y T0 hT0 A
    by_cases hc : P (y :: a :: (A ++ T0))
    · refine ⟨[], a :: A, ?_⟩
      simp only [List.cons_append, stackInsert]
      rw [if_pos hc]
    · refine ⟨a :: Pp, A', ?_⟩
      simp only [List.cons_append, stackInsert]
      rw [if_neg hc, h]

theorem stackRun_perm : ∀ (R S : List ℕ), (stackRun P R S).Perm (R ++ S)
  | [], S => List.Perm.refl S
  | y :: R, S => by
    obtain ⟨T, hT1, hT2⟩ := ins_spec (P := P) y S
    have ih := stackRun_perm R (y :: T)
    simp only [stackRun]
    rw [hT2]
    generalize (stackInsert P y S).1 = Pp at hT1 ⊢
    subst hT1
    refine (ih.append_left Pp).trans ?_
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append, List.count_cons]
    omega

theorem mem_stackRun {R S : List ℕ} {v : ℕ} (h : v ∈ stackRun P R S) : v ∈ R ∨ v ∈ S :=
  List.mem_append.1 ((stackRun_perm R S).mem_iff.1 h)

/-- (R1) If everything below `z` and all remaining input satisfy `Q`, then so does everything
output after `z`. -/
theorem run_after_of_input (Q : ℕ → Prop) (z : ℕ) :
    ∀ (R A St : List ℕ), (∀ u ∈ St, Q u) → (∀ y ∈ R, Q y) →
      ∃ p q, stackRun P R (A ++ z :: St) = p ++ z :: q ∧ ∀ v ∈ q, Q v
  | [], A, St, hS, _ => ⟨A, St, rfl, hS⟩
  | y :: R, A, St, hS, hR => by
    have hR' : ∀ v ∈ R, Q v := fun v hv => hR v (List.mem_cons_of_mem y hv)
    have hy : Q y := hR y List.mem_cons_self
    obtain ⟨T, hT1, hT2⟩ := ins_spec (P := P) y (A ++ z :: St)
    simp only [stackRun]
    rw [hT2]
    generalize (stackInsert P y (A ++ z :: St)).1 = Pp at hT1 ⊢
    rcases List.append_eq_append_iff.1 hT1 with ⟨xs, h1, h2⟩ | ⟨ys, h1, h2⟩
    · subst h1
      cases xs with
      | nil =>
        rw [List.nil_append] at h2
        subst h2
        obtain ⟨p, q, hpq, hq⟩ := run_after_of_input Q z R [y] St hS hR'
        refine ⟨A ++ p, q, ?_, hq⟩
        rw [show y :: z :: St = [y] ++ z :: St from rfl, hpq]
        simp
      | cons w xs =>
        rw [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        refine ⟨A, xs ++ stackRun P R (y :: T), by simp, ?_⟩
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact hS v (List.mem_append_left T hv)
        · rcases mem_stackRun hv with hv | hv
          · exact hR' v hv
          · rcases List.mem_cons.1 hv with rfl | hv
            · exact hy
            · exact hS v (List.mem_append_right xs hv)
    · subst h1 h2
      obtain ⟨p, q, hpq, hq⟩ := run_after_of_input Q z R (y :: ys) St hS hR'
      refine ⟨Pp ++ p, q, ?_, hq⟩
      rw [show y :: (ys ++ z :: St) = (y :: ys) ++ z :: St from rfl, hpq]
      simp

/-- (R2) If every remaining input entry can be pushed directly onto `z :: St`, then `z` is never
popped, so everything output after `z` comes from `St`. -/
theorem run_after_of_stuck (Q : ℕ → Prop) (z : ℕ) (St : List ℕ) (hS : ∀ u ∈ St, Q u) :
    ∀ (R A : List ℕ), (∀ y ∈ R, P (y :: z :: St)) →
      ∃ p q, stackRun P R (A ++ z :: St) = p ++ z :: q ∧ ∀ v ∈ q, Q v
  | [], A, _ => ⟨A, St, rfl, hS⟩
  | y :: R, A, hR => by
    obtain ⟨Pp, A', h⟩ := ins_stop (P := P) y (z :: St) (hR y List.mem_cons_self) A
    obtain ⟨p, q, hpq, hq⟩ :=
      run_after_of_stuck Q z St hS R (y :: A') (fun v hv => hR v (List.mem_cons_of_mem y hv))
    refine ⟨Pp ++ p, q, ?_, hq⟩
    simp only [stackRun, h]
    rw [show y :: (A' ++ z :: St) = (y :: A') ++ z :: St from rfl, hpq, List.append_assoc]

end Generic

theorem legal_ins (y : ℕ) : ∀ S : List ℕ, Legal S → Legal (stackInsert Legal y S).2
  | [], _ => legal_single y
  | t :: S, hS => by
    by_cases hc : Legal (y :: t :: S)
    · simp only [stackInsert, if_pos hc]
      exact hc
    · simp only [stackInsert, if_neg hc]
      exact legal_ins y S (legal_cons_iff.1 hS).1

theorem stackInsert_eq_fast (x : ℕ) :
    ∀ S : List ℕ, Legal S → stackInsert Legal x S = fastInsert x S
  | [], _ => rfl
  | y :: S, hS => by
    have hiff := legal_cons_iff_pushOK (x := x) hS
    have ih := stackInsert_eq_fast x S (legal_cons_iff.1 hS).1
    by_cases hc : PushOK x (y :: S)
    · simp only [stackInsert, fastInsert, if_pos hc, if_pos (hiff.2 hc)]
    · simp only [stackInsert, fastInsert, if_neg hc, if_neg (mt hiff.1 hc), ih]

theorem stackRun_eq_fast : ∀ (R S : List ℕ), Legal S → stackRun Legal R S = fastRun R S
  | [], _, _ => rfl
  | x :: R, S, hS => by
    have h := stackInsert_eq_fast x S hS
    have hl := legal_ins x S hS
    rw [h] at hl
    simp only [stackRun, fastRun, h]
    rw [stackRun_eq_fast R _ hl]

/-- The literal machine equals the min/max machine. -/
theorem s213_231_eq_fast (π : List ℕ) : s213_231 π = s213_231_fast π :=
  stackRun_eq_fast π [] legal_nil

theorem s213_231_cons (b : ℕ) (w : List ℕ) : s213_231 (b :: w) = stackRun Legal w [b] := rfl

theorem s213_231_perm' (π : List ℕ) : (s213_231 π).Perm π := by
  show (stackRun Legal π []).Perm π
  simpa using stackRun_perm (P := Legal) π []

/-- `s213_231` maps `S_n` to `S_n`. -/
theorem s213_231_perm (n : ℕ) (π : List ℕ) (hπ : IsPerm n π) : IsPerm n (s213_231 π) :=
  (s213_231_perm' π).trans hπ

/-! ## The bottom entry and the stack invariants -/

/-- One step with `b` at the bottom of a legal stack: `b` stays at the bottom. -/
theorem step_bottom (b y : ℕ) (q X : List ℕ) (hX : Legal (X ++ [b])) :
    ∃ P1 A, stackRun Legal (y :: q) (X ++ [b]) = P1 ++ stackRun Legal q (y :: (A ++ [b])) ∧
      Legal (y :: (A ++ [b])) := by
  obtain ⟨P1, A, h⟩ := ins_stop (P := Legal) y [b] (legal_pair y b) X
  have hl := legal_ins y (X ++ [b]) hX
  rw [h] at hl
  exact ⟨P1, A, by simp only [stackRun, h], hl⟩

theorem run_prefix (b : ℕ) (q : List ℕ) : ∀ (p X : List ℕ), Legal (X ++ [b]) →
    ∃ O X', stackRun Legal (p ++ q) (X ++ [b]) = O ++ stackRun Legal q (X' ++ [b]) ∧
      Legal (X' ++ [b])
  | [], X, hX => ⟨[], X, rfl, hX⟩
  | y :: p, X, hX => by
    obtain ⟨P1, A, h1, hA⟩ := step_bottom b y (p ++ q) X hX
    obtain ⟨O, X', h2, hX'⟩ := run_prefix b q p (y :: A) hA
    refine ⟨P1 ++ O, X', ?_, hX'⟩
    rw [List.cons_append, h1, List.append_assoc]
    exact congrArg (P1 ++ ·) h2

theorem run_end (b : ℕ) : ∀ (R X : List ℕ), Legal (X ++ [b]) →
    ∃ O, stackRun Legal R (X ++ [b]) = O ++ [b]
  | [], X, _ => ⟨X, rfl⟩
  | y :: R, X, hX => by
    obtain ⟨P1, A, h1, hA⟩ := step_bottom b y R X hX
    obtain ⟨O, h2⟩ := run_end b R (y :: A) hA
    exact ⟨P1 ++ O, by
      rw [h1]
      exact (congrArg (P1 ++ ·) h2).trans (List.append_assoc P1 O [b]).symm⟩

/-- (F1) The first input entry is never popped before the end, so it is the last output entry. -/
theorem s213_231_getLast (π : List ℕ) : (s213_231 π).getLast? = π.head? := by
  cases π with
  | nil => rfl
  | cons b w =>
    obtain ⟨O, h⟩ := run_end b w [] (legal_single b)
    have h' : stackRun Legal w [b] = O ++ [b] := h
    rw [s213_231_cons, h']
    simp

theorem filter_gt_pairwise (b : ℕ) : ∀ X : List ℕ, Legal (X ++ [b]) →
    (X.filter (fun x => b < x)).Pairwise (fun x y => y ≤ x)
  | [], _ => by simp
  | x :: X, hX => by
    have h : Legal (X ++ [b]) ∧ ¬ ∃ a ∈ X ++ [b], ∃ c ∈ X ++ [b], a < x ∧ x < c :=
      legal_cons_iff.1 hX
    have ih := filter_gt_pairwise b X h.1
    rw [List.filter_cons]
    split
    · next hx =>
      refine List.Pairwise.cons (fun y hy => ?_) ih
      have hy' := List.mem_filter.1 hy
      by_contra hc
      exact h.2 ⟨b, by simp, y, List.mem_append_left _ hy'.1, by simpa using hx, by omega⟩
    · exact ih

theorem filter_lt_pairwise (b : ℕ) : ∀ X : List ℕ, Legal (X ++ [b]) →
    (X.filter (fun x => x < b)).Pairwise (fun x y => x ≤ y)
  | [], _ => by simp
  | x :: X, hX => by
    have h : Legal (X ++ [b]) ∧ ¬ ∃ a ∈ X ++ [b], ∃ c ∈ X ++ [b], a < x ∧ x < c :=
      legal_cons_iff.1 hX
    have ih := filter_lt_pairwise b X h.1
    rw [List.filter_cons]
    split
    · next hx =>
      refine List.Pairwise.cons (fun y hy => ?_) ih
      have hy' := List.mem_filter.1 hy
      by_contra hc
      exact h.2 ⟨y, List.mem_append_left _ hy'.1, b, by simp, by omega, by simpa using hx⟩
    · exact ih

/-- (F2) After reading `b :: p` the stack is `X ++ [b]` (top first); its entries above `b`
increase going up and its entries below `b` decrease going up. -/
theorem stack_invariant (b : ℕ) (p q : List ℕ) :
    ∃ O X, s213_231 (b :: (p ++ q)) = O ++ stackRun Legal q (X ++ [b]) ∧ Legal (X ++ [b]) ∧
      (X.filter (fun x => b < x)).Pairwise (fun x y => y ≤ x) ∧
      (X.filter (fun x => x < b)).Pairwise (fun x y => x ≤ y) := by
  obtain ⟨O, X, h, hX⟩ := run_prefix b q p [] (legal_single b)
  exact ⟨O, X, h, hX, filter_gt_pairwise b X hX, filter_lt_pairwise b X hX⟩

/-! ## Complement symmetry -/

/-- The complement `x ↦ n - 1 - x` on `{0, …, n - 1}`. -/
def complement (n x : ℕ) : ℕ := n - 1 - x

theorem legal_map_complement (n : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x < n) →
    (Legal (l.map (complement n)) ↔ Legal l)
  | [], _ => Iff.rfl
  | x :: S, h => by
    have hS : ∀ y ∈ S, y < n := fun y hy => h y (List.mem_cons_of_mem x hy)
    have hx := h x List.mem_cons_self
    rw [List.map_cons, legal_cons_iff, legal_cons_iff, legal_map_complement n S hS]
    refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
    · rintro ⟨a, ha, c, hc, h1, h2⟩
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      have := hS a' ha'
      have := hS c' hc'
      unfold complement at h1 h2
      exact ⟨c', hc', a', ha', by omega, by omega⟩
    · rintro ⟨a, ha, c, hc, h1, h2⟩
      have := hS a ha
      have := hS c hc
      refine ⟨complement n c, List.mem_map.2 ⟨c, hc, rfl⟩, complement n a,
        List.mem_map.2 ⟨a, ha, rfl⟩, ?_, ?_⟩ <;> unfold complement <;> omega

theorem ins_complement (n y : ℕ) : ∀ S : List ℕ, (∀ x ∈ y :: S, x < n) →
    stackInsert Legal (complement n y) (S.map (complement n)) =
      ((stackInsert Legal y S).1.map (complement n), (stackInsert Legal y S).2.map (complement n))
  | [], _ => rfl
  | t :: S, h => by
    have key : Legal (complement n y :: complement n t :: S.map (complement n)) ↔
        Legal (y :: t :: S) := legal_map_complement n (y :: t :: S) h
    have ih := ins_complement n y S (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h _ List.mem_cons_self
      · exact h x (List.mem_cons_of_mem y (List.mem_cons_of_mem t hx)))
    by_cases hc : Legal (y :: t :: S)
    · simp only [List.map_cons, stackInsert, if_pos (key.2 hc), if_pos hc, List.map_nil]
    · simp only [List.map_cons, stackInsert, if_neg (mt key.1 hc), if_neg hc, ih]

theorem run_complement (n : ℕ) : ∀ (R S : List ℕ), (∀ x ∈ R, x < n) → (∀ x ∈ S, x < n) →
    stackRun Legal (R.map (complement n)) (S.map (complement n)) =
      (stackRun Legal R S).map (complement n)
  | [], _, _, _ => rfl
  | y :: R, S, hR, hS => by
    have h1 := ins_complement n y S (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hR _ List.mem_cons_self
      · exact hS x hx)
    obtain ⟨T, hT1, hT2⟩ := ins_spec (P := Legal) y S
    have hS' : ∀ x ∈ (stackInsert Legal y S).2, x < n := by
      rw [hT2]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hR _ List.mem_cons_self
      · exact hS x (by rw [hT1]; exact List.mem_append_right _ hx)
    have ih := run_complement n R _ (fun x hx => hR x (List.mem_cons_of_mem y hx)) hS'
    simp only [List.map_cons, stackRun, h1, List.map_append]
    rw [ih]

/-- `s213_231` commutes with the complement. -/
theorem s213_231_comp (n : ℕ) (π : List ℕ) (h : ∀ x ∈ π, x < n) :
    s213_231 (π.map (complement n)) = (s213_231 π).map (complement n) :=
  run_complement n π [] h (fun _ hx => absurd hx List.not_mem_nil)

/-! ## The monovariant -/

/-- Entries of `u` that are the minimum or maximum of the suffix they start. -/
def extList : List ℕ → List ℕ
  | [] => []
  | x :: u => if (∀ y ∈ u, y ≤ x) ∨ (∀ y ∈ u, x ≤ y) then x :: extList u else extList u

/-- `ext u` = number of right-to-left maxima plus right-to-left minima, counting the last
entry once. -/
def ext (u : List ℕ) : ℕ := (extList u).length

theorem mem_extList (z : ℕ) : ∀ u : List ℕ, z ∈ extList u ↔
    ∃ p q, u = p ++ z :: q ∧ ((∀ y ∈ q, y ≤ z) ∨ (∀ y ∈ q, z ≤ y))
  | [] => by simp [extList]
  | x :: u => by
    have ih := mem_extList z u
    constructor
    · intro h
      simp only [extList] at h
      split_ifs at h with hx
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨[], u, rfl, hx⟩
        · obtain ⟨p, q, rfl, hq⟩ := ih.1 h
          exact ⟨x :: p, q, rfl, hq⟩
      · obtain ⟨p, q, rfl, hq⟩ := ih.1 h
        exact ⟨x :: p, q, rfl, hq⟩
    · rintro ⟨p, q, hu, hq⟩
      cases p with
      | nil =>
        rw [List.nil_append, List.cons.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        simp only [extList, if_pos hq]
        exact List.mem_cons_self
      | cons w p =>
        rw [List.cons_append, List.cons.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        have := ih.2 ⟨p, q, rfl, hq⟩
        simp only [extList]
        split_ifs
        · exact List.mem_cons_of_mem _ this
        · exact this

theorem extList_sublist : ∀ u : List ℕ, extList u <+ u
  | [] => List.Sublist.slnil
  | x :: u => by
    simp only [extList]
    split_ifs
    · exact List.Sublist.cons_cons x (extList_sublist u)
    · exact List.Sublist.cons x (extList_sublist u)

theorem ext_cons_le (x : ℕ) (u : List ℕ) : ext (x :: u) ≤ ext u + 1 := by
  unfold ext
  simp only [extList]
  split_ifs
  · exact le_of_eq (List.length_cons)
  · exact Nat.le_succ _

theorem ext_cons_of_not (x : ℕ) (u : List ℕ) (h : ¬ ((∀ y ∈ u, y ≤ x) ∨ (∀ y ∈ u, x ≤ y))) :
    ext (x :: u) = ext u := by
  unfold ext
  simp only [extList, if_neg h]

/-- Every entry of `w` that is extremal in its suffix stays extremal in its suffix of
`s213_231 (b :: w)`. -/
theorem extList_sub (b : ℕ) (w : List ℕ) (hnd : (b :: w).Nodup) (z : ℕ)
    (hz : z ∈ extList w) : z ∈ extList (stackRun Legal w [b]) := by
  obtain ⟨p, q, rfl, hq⟩ := (mem_extList z w).1 hz
  have hzb : z ≠ b := by
    rintro rfl
    exact (List.nodup_cons.1 hnd).1 (by simp)
  obtain ⟨O, X, h1, hX⟩ := run_prefix b (z :: q) p [] (legal_single b)
  obtain ⟨P1, A, h2, hA⟩ := step_bottom b z q X hX
  have hbA : b ∈ A ++ [b] := by simp
  have hrun : stackRun Legal (p ++ z :: q) [b] =
      O ++ P1 ++ stackRun Legal q ([] ++ z :: (A ++ [b])) := by
    rw [List.append_assoc]
    exact h1.trans (congrArg (O ++ ·) h2)
  rw [mem_extList, hrun]
  have hlegal := (legal_cons_iff.1 hA).2
  rcases Nat.lt_or_gt_of_ne hzb with hlt | hgt
  · have hT : ∀ u ∈ A ++ [b], z ≤ u := fun u hu => by
      by_contra hc
      exact hlegal ⟨u, hu, b, hbA, by omega, hlt⟩
    rcases hq with hq | hq
    · obtain ⟨p', q', hr, hq'⟩ := run_after_of_stuck (P := Legal) (fun v => z ≤ v) z
        (A ++ [b]) hT q [] (fun y hy => legal_cons_iff.2 ⟨hA, by
          rintro ⟨a, ha, c, -, h1, -⟩
          have hza : z ≤ a := by
            rcases List.mem_cons.1 ha with rfl | ha
            · exact le_rfl
            · exact hT a ha
          have := hq y hy
          omega⟩)
      exact ⟨O ++ P1 ++ p', q', by rw [hr]; simp, Or.inr hq'⟩
    · obtain ⟨p', q', hr, hq'⟩ :=
        run_after_of_input (P := Legal) (fun v => z ≤ v) z q [] (A ++ [b]) hT hq
      exact ⟨O ++ P1 ++ p', q', by rw [hr]; simp, Or.inr hq'⟩
  · have hT : ∀ u ∈ A ++ [b], u ≤ z := fun u hu => by
      by_contra hc
      exact hlegal ⟨b, hbA, u, hu, hgt, by omega⟩
    rcases hq with hq | hq
    · obtain ⟨p', q', hr, hq'⟩ :=
        run_after_of_input (P := Legal) (fun v => v ≤ z) z q [] (A ++ [b]) hT hq
      exact ⟨O ++ P1 ++ p', q', by rw [hr]; simp, Or.inl hq'⟩
    · obtain ⟨p', q', hr, hq'⟩ := run_after_of_stuck (P := Legal) (fun v => v ≤ z) z
        (A ++ [b]) hT q [] (fun y hy => legal_cons_iff.2 ⟨hA, by
          rintro ⟨a, -, c, hc, -, h2⟩
          have hcz : c ≤ z := by
            rcases List.mem_cons.1 hc with rfl | hc
            · exact le_rfl
            · exact hT c hc
          have := hq y hy
          omega⟩)
      exact ⟨O ++ P1 ++ p', q', by rw [hr]; simp, Or.inl hq'⟩

/-- Lemma A: `ext` never decreases, and increases strictly when `π₁ ∉ {0, n - 1}`. -/
theorem ext_monovariant (n : ℕ) (hn : 1 ≤ n) (π : List ℕ) (hπ : IsPerm n π) :
    ext π + (if π.head? = some 0 ∨ π.head? = some (n - 1) then 0 else 1) ≤
      ext (s213_231 π) := by
  have hnd : π.Nodup := hπ.nodup_iff.2 List.nodup_range
  have hmem : ∀ x, x ∈ π ↔ x < n := fun x => hπ.mem_iff.trans List.mem_range
  cases π with
  | nil =>
    have := (hmem 0).2 (by omega)
    simp at this
  | cons b w =>
    rw [s213_231_cons]
    have hsub : (b :: extList w).length ≤ ext (stackRun Legal w [b]) := by
      have hnd' : (b :: extList w).Nodup := by
        rw [List.nodup_cons]
        exact ⟨fun h => (List.nodup_cons.1 hnd).1 ((extList_sublist w).subset h),
          List.Nodup.sublist (extList_sublist w) (List.nodup_cons.1 hnd).2⟩
      refine (hnd'.subperm ?_).length_le
      intro x hx
      rcases List.mem_cons.1 hx with hxb | hx
      · rw [hxb]
        obtain ⟨O, h⟩ := run_end b w [] (legal_single b)
        rw [mem_extList]
        exact ⟨O, [], h, Or.inl (by simp)⟩
      · exact extList_sub b w hnd x hx
    rw [List.length_cons] at hsub
    have hle := ext_cons_le b w
    split_ifs with hb
    · unfold ext at hsub hle ⊢
      omega
    · have hnot : ¬ ((∀ y ∈ w, y ≤ b) ∨ (∀ y ∈ w, b ≤ y)) := by
        rw [List.head?_cons, Option.some.injEq, Option.some.injEq, not_or] at hb
        have hbn : b < n := (hmem b).1 List.mem_cons_self
        have h0 : 0 ∈ w := by
          rcases List.mem_cons.1 ((hmem 0).2 (by omega)) with h | h
          · exact absurd h.symm hb.1
          · exact h
        have h1 : n - 1 ∈ w := by
          rcases List.mem_cons.1 ((hmem (n - 1)).2 (by omega)) with h | h
          · exact absurd h.symm hb.2
          · exact h
        rintro (h | h)
        · have := h _ h1
          omega
        · have := h _ h0
          omega
      rw [ext_cons_of_not b w hnot]
      unfold ext at hsub ⊢
      omega

/-! ## Identity and reverse -/

theorem push_of_extreme {y : ℕ} {St : List ℕ} (hSt : Legal St)
    (h : (∀ c ∈ St, c ≤ y) ∨ (∀ c ∈ St, y ≤ c)) : stackInsert Legal y St = ([], y :: St) := by
  cases St with
  | nil => rfl
  | cons t S =>
    have hc : Legal (y :: t :: S) := legal_cons_iff.2 ⟨hSt, by
      rintro ⟨a, ha, c, hc, h1, h2⟩
      rcases h with h | h
      · have := h c hc
        omega
      · have := h a ha
        omega⟩
    simp only [stackInsert, if_pos hc]

theorem run_incr : ∀ (R St : List ℕ), Legal St → R.Pairwise (· ≤ ·) →
    (∀ c ∈ St, ∀ y ∈ R, c ≤ y) → stackRun Legal R St = R.reverse ++ St
  | [], _, _, _, _ => rfl
  | y :: R, St, hSt, hR, hle => by
    have hpush := push_of_extreme hSt (Or.inl fun c hc => hle c hc y List.mem_cons_self)
    have hl := legal_ins y St hSt
    rw [hpush] at hl
    rw [List.pairwise_cons] at hR
    have hle' : ∀ c ∈ y :: St, ∀ u ∈ R, c ≤ u := by
      intro c hc u hu
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hR.1 u hu
      · exact hle c hc u (List.mem_cons_of_mem y hu)
    simp only [stackRun, hpush, List.nil_append]
    rw [run_incr R (y :: St) hl hR.2 hle']
    simp

theorem run_decr : ∀ (R St : List ℕ), Legal St → R.Pairwise (fun a b => b ≤ a) →
    (∀ c ∈ St, ∀ y ∈ R, y ≤ c) → stackRun Legal R St = R.reverse ++ St
  | [], _, _, _, _ => rfl
  | y :: R, St, hSt, hR, hle => by
    have hpush := push_of_extreme hSt (Or.inr fun c hc => hle c hc y List.mem_cons_self)
    have hl := legal_ins y St hSt
    rw [hpush] at hl
    rw [List.pairwise_cons] at hR
    have hle' : ∀ c ∈ y :: St, ∀ u ∈ R, u ≤ c := by
      intro c hc u hu
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hR.1 u hu
      · exact hle c hc u (List.mem_cons_of_mem y hu)
    simp only [stackRun, hpush, List.nil_append]
    rw [run_decr R (y :: St) hl hR.2 hle']
    simp

theorem range_pairwise_le (n : ℕ) : (List.range n).Pairwise (· ≤ ·) :=
  List.pairwise_lt_range.imp (fun h => le_of_lt h)

theorem s213_231_id (n : ℕ) : s213_231 (idPerm n) = revPerm n := by
  show stackRun Legal (List.range n) [] = (List.range n).reverse
  rw [run_incr _ [] legal_nil (range_pairwise_le n) (fun _ hc => absurd hc List.not_mem_nil),
    List.append_nil]

theorem s213_231_rev (n : ℕ) : s213_231 (revPerm n) = idPerm n := by
  show stackRun Legal (List.range n).reverse [] = List.range n
  have hdec : (List.range n).reverse.Pairwise (fun a b => b ≤ a) :=
    List.pairwise_reverse.2 (range_pairwise_le n)
  rw [run_decr _ [] legal_nil hdec (fun _ hc => absurd hc List.not_mem_nil),
    List.reverse_reverse, List.append_nil]

/-! ## Periodic points -/

theorem head_ne_last {l : List ℕ} (hnd : l.Nodup) (hl : 2 ≤ l.length) {a : ℕ}
    (h1 : l.head? = some a) (h2 : l.getLast? = some a) : False := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 h2
  cases l with
  | nil => simp at hl
  | cons x t =>
    rw [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases ys with
    | nil =>
      rw [List.nil_append] at hys
      have ht : t = [] := (List.cons.inj hys).2
      subst ht
      simp at hl
    | cons y0 ys =>
      rw [List.cons_append] at hys
      have ht : t = ys ++ [x] := (List.cons.inj hys).2
      exact (List.nodup_cons.1 hnd).1 (by rw [ht]; simp)

/-- If the run never pops before the last input entry `M` and outputs `M` first, nothing is
popped at all; the final stack is legal. -/
theorem push_of_head {y M : ℕ} {R St : List ℕ} (hMS : M ∉ St)
    (hh : (stackRun Legal (y :: R) St).head? = some M) :
    stackInsert Legal y St = ([], y :: St) := by
  obtain ⟨T, hT1, hT2⟩ := ins_spec (P := Legal) y St
  simp only [stackRun] at hh
  generalize stackInsert Legal y St = I at hT1 hT2 hh ⊢
  obtain ⟨Pp, St2⟩ := I
  simp only at hT1 hT2 hh
  subst hT2
  cases Pp with
  | nil =>
    rw [List.nil_append] at hT1
    subst hT1
    rfl
  | cons p0 P' =>
    exfalso
    rw [List.cons_append, List.head?_cons, Option.some.injEq] at hh
    apply hMS
    rw [hT1, ← hh]
    exact List.mem_cons_self

theorem legal_of_head (M : ℕ) : ∀ (R0 St : List ℕ), Legal St → M ∉ R0 → M ∉ St →
    (stackRun Legal (R0 ++ [M]) St).head? = some M → Legal ((R0 ++ [M]).reverse ++ St)
  | [], St, hSt, _, hMS, hh => by
    have h := push_of_head hMS hh
    have hl := legal_ins M St hSt
    rw [h] at hl
    simpa using hl
  | y :: R0, St, hSt, hMR, hMS, hh => by
    have hMy : M ≠ y := fun e => hMR (by rw [e]; exact List.mem_cons_self)
    have hMR' : M ∉ R0 := fun e => hMR (List.mem_cons_of_mem y e)
    have h := push_of_head hMS hh
    have hl := legal_ins y St hSt
    rw [h] at hl
    have hh' : (stackRun Legal (R0 ++ [M]) (y :: St)).head? = some M := by
      simp only [List.cons_append, stackRun, h, List.nil_append] at hh
      exact hh
    have hMyS : M ∉ y :: St := fun hm => (List.mem_cons.1 hm).elim hMy hMS
    have := legal_of_head M R0 (y :: St) hl hMR' hMyS hh'
    simpa using this

theorem pairwise_of_legal_bottom (b : ℕ) : ∀ X : List ℕ, Legal (X ++ [b]) →
    (∀ x ∈ X, b < x) → (X ++ [b]).Pairwise (fun x y => y ≤ x)
  | [], _, _ => by simp
  | x :: X, hX, hpos => by
    have h : Legal (X ++ [b]) ∧ ¬ ∃ a ∈ X ++ [b], ∃ c ∈ X ++ [b], a < x ∧ x < c :=
      legal_cons_iff.1 hX
    rw [List.cons_append, List.pairwise_cons]
    refine ⟨fun y hy => ?_, pairwise_of_legal_bottom b X h.1
      (fun u hu => hpos u (List.mem_cons_of_mem x hu))⟩
    by_contra hc
    exact h.2 ⟨b, by simp, y, hy, hpos x List.mem_cons_self, by omega⟩

/-- An orbit element `0 … (n-1)` whose image starts with `n - 1` is the identity. -/
theorem eq_id_of_head_zero (n : ℕ) (hn : 2 ≤ n) (π : List ℕ) (hπ : IsPerm n π)
    (h0 : π.head? = some 0) (hl : π.getLast? = some (n - 1))
    (hs : (s213_231 π).head? = some (n - 1)) : π = idPerm n := by
  have hnd : π.Nodup := hπ.nodup_iff.2 List.nodup_range
  cases π with
  | nil => simp at h0
  | cons b w =>
    rw [List.head?_cons, Option.some.injEq] at h0
    subst h0
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hl
    cases ys with
    | nil =>
      rw [List.nil_append] at hys
      have := (List.cons.inj hys).1
      omega
    | cons y0 w0 =>
      rw [List.cons_append] at hys
      have hw : w = w0 ++ [n - 1] := (List.cons.inj hys).2
      subst hw
      rw [s213_231_cons] at hs
      have hM0 : n - 1 ∉ w0 := fun h => by
        have h3 : [n - 1, n - 1] <+ w0 ++ [n - 1] :=
          (List.singleton_sublist.2 h).append (List.Sublist.refl [n - 1])
        have := List.Nodup.sublist h3 (List.nodup_cons.1 hnd).2
        simp at this
      have hM1 : n - 1 ∉ [0] := by
        rw [List.mem_singleton]
        omega
      have hL := legal_of_head (n - 1) w0 [0] (legal_single 0) hM0 hM1 hs
      have hpos : ∀ x ∈ (w0 ++ [n - 1]).reverse, 0 < x := by
        intro x hx
        rw [List.mem_reverse] at hx
        rcases Nat.eq_zero_or_pos x with h | h
        · subst h
          exact absurd hx (List.nodup_cons.1 hnd).1
        · exact h
      have hsort := pairwise_of_legal_bottom 0 _ hL hpos
      have hsort' : (0 :: (w0 ++ [n - 1])).Pairwise (· ≤ ·) := by
        have := (List.pairwise_reverse (R := (· ≤ ·))).2 hsort
        simpa using this
      exact List.Perm.eq_of_pairwise' hsort' (range_pairwise_le n) hπ

theorem map_complement_range (n : ℕ) :
    (List.range n).map (complement n) = (List.range n).reverse := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [complement]

theorem map_complement_invol (n : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x < n) →
    (l.map (complement n)).map (complement n) = l
  | [], _ => rfl
  | x :: l, h => by
    have hx := h x List.mem_cons_self
    rw [List.map_cons, List.map_cons,
      map_complement_invol n l (fun y hy => h y (List.mem_cons_of_mem x hy))]
    congr 1
    unfold complement
    omega

theorem isPerm_complement {n : ℕ} {π : List ℕ} (hπ : IsPerm n π) :
    IsPerm n (π.map (complement n)) := by
  have h1 : (π.map (complement n)).Perm ((List.range n).map (complement n)) :=
    List.Perm.map (complement n) hπ
  rw [map_complement_range] at h1
  exact h1.trans (List.reverse_perm _)

theorem periodic_classification (n : ℕ) (hn : 1 ≤ n) (π : List ℕ) (hπ : IsPerm n π)
    (k : ℕ) (hk : 0 < k) (hper : s213_231^[k] π = π) : π = idPerm n ∨ π = revPerm n := by
  have hperm : ∀ i, IsPerm n (s213_231^[i] π) := by
    intro i
    induction i with
    | zero => exact hπ
    | succ i ih =>
      rw [Function.iterate_succ_apply' s213_231 i π]
      exact s213_231_perm n _ ih
  have hhead : ∀ i, (s213_231^[i] π).head? = some 0 ∨
      (s213_231^[i] π).head? = some (n - 1) := by
    have mono : ∀ i, ext (s213_231^[i] π) ≤ ext (s213_231^[i + 1] π) := fun i => by
      rw [Function.iterate_succ_apply' s213_231 i π]
      have := ext_monovariant n hn _ (hperm i)
      split_ifs at this <;> omega
    have hmono := monotone_nat_of_le_succ (f := fun i => ext (s213_231^[i] π)) mono
    intro i
    by_contra hne
    have hstrict : ext (s213_231^[i] π) + 1 ≤ ext (s213_231^[i + 1] π) := by
      rw [Function.iterate_succ_apply' s213_231 i π]
      have := ext_monovariant n hn _ (hperm i)
      rw [if_neg hne] at this
      exact this
    have h3 : ext (s213_231^[i + 1] π) ≤ ext (s213_231^[i + k] π) := hmono (by omega)
    rw [Function.iterate_add_apply s213_231 i k π, hper] at h3
    omega
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · left
    obtain rfl : n = 1 := by omega
    have h1 : π.Perm [0] := hπ
    rw [List.perm_singleton.1 h1]
    rfl
  · have hσl : (s213_231 π).getLast? = π.head? := s213_231_getLast π
    have hσ : (s213_231 π).head? = some 0 ∨ (s213_231 π).head? = some (n - 1) := by
      have := hhead 1
      rwa [Function.iterate_one] at this
    have h0 : π.head? = some 0 ∨ π.head? = some (n - 1) := hhead 0
    have hlast : π.getLast? = some 0 ∨ π.getLast? = some (n - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e : s213_231 (s213_231^[j] π) = π := by
        rw [← Function.iterate_succ_apply' s213_231 j π]
        exact hper
      rw [← e, s213_231_getLast]
      exact hhead j
    have hndπ : π.Nodup := hπ.nodup_iff.2 List.nodup_range
    have hlenπ : 2 ≤ π.length := by
      rw [hπ.length_eq, List.length_range]
      exact hn2
    have hσp := s213_231_perm n π hπ
    have hndσ : (s213_231 π).Nodup := hσp.nodup_iff.2 List.nodup_range
    have hlenσ : 2 ≤ (s213_231 π).length := by
      rw [hσp.length_eq, List.length_range]
      exact hn2
    rcases h0 with h0 | h0
    · left
      have hl : π.getLast? = some (n - 1) :=
        hlast.resolve_left (fun h => head_ne_last hndπ hlenπ h0 h)
      have hs : (s213_231 π).head? = some (n - 1) :=
        hσ.resolve_left (fun h => head_ne_last hndσ hlenσ h (hσl.trans h0))
      exact eq_id_of_head_zero n hn2 π hπ h0 hl hs
    · right
      have hl : π.getLast? = some 0 :=
        hlast.resolve_right (fun h => head_ne_last hndπ hlenπ h0 h)
      have hs : (s213_231 π).head? = some 0 :=
        hσ.resolve_right (fun h => head_ne_last hndσ hlenσ h (hσl.trans h0))
      have hbound : ∀ x ∈ π, x < n := fun x hx => List.mem_range.1 (hπ.mem_iff.1 hx)
      have key := eq_id_of_head_zero n hn2 _ (isPerm_complement hπ)
        (by rw [List.head?_map, h0]; simp [complement])
        (by rw [List.getLast?_map, hl]; simp [complement])
        (by rw [s213_231_comp n π hbound, List.head?_map, hs]; simp [complement])
      have := congrArg (List.map (complement n)) key
      rw [map_complement_invol n π hbound] at this
      rw [this]
      exact map_complement_range n

/-- Berlow's Conjecture 5.1 (Zhang's Conjecture 4.2) for `s_{213,231}`: for `n ≥ 1` the
periodic points of `s213_231` on permutations of size `n` are exactly `idPerm n` and
`revPerm n`. -/
theorem berlow_conjecture_5_1_213_231 (n : ℕ) (hn : 1 ≤ n) (π : List ℕ)
    (hπ : IsPerm n π) :
    (∃ k : ℕ, 0 < k ∧ (s213_231^[k] π) = π) ↔ (π = idPerm n ∨ π = revPerm n) := by
  constructor
  · rintro ⟨k, hk, hper⟩
    exact periodic_classification n hn π hπ k hk hper
  · rintro (rfl | rfl)
    · refine ⟨2, two_pos, ?_⟩
      show s213_231 (s213_231 (idPerm n)) = idPerm n
      rw [s213_231_id, s213_231_rev]
    · refine ⟨2, two_pos, ?_⟩
      show s213_231 (s213_231 (revPerm n)) = revPerm n
      rw [s213_231_rev, s213_231_id]

end BerlowZhangStackSorting213231
