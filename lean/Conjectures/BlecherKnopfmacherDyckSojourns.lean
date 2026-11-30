import Mathlib

/-!
# Dyck paths with first sojourn highest

A. Blecher and A. Knopfmacher, *Dyck paths with first sojourn highest*, Contributions to
Discrete Mathematics 20(2) (2025), 98–108. Conjecture on p. 106: the number of Dyck paths of
semilength `n` with `r` sojourns whose first sojourn is strictly the highest equals the number
of Dyck paths of semilength `n` with at least `r + 1` sojourns whose first sojourn is weakly
the highest.

Conventions. A step word is a `List Bool`; `true` is an up step `u` and `false` a down step
`d`. A Dyck path never goes below the x-axis and ends on it (`IsDyck`). The height of a path is
its maximal level (`height_spec`). The sojourns of a Dyck path are the pieces between
consecutive returns to the x-axis (`sojourns`); they are exactly the primitive Dyck paths
(`IsPrimitive`) whose concatenation is the path, and this list is unique (`sojourns_bijection`).

Main results:

* `blecher_knopfmacher_refined`: for `r ≥ 1` and `h ≥ 1`, paths with `r` sojourns whose first
  sojourn is strictly highest of height `h + 1` are equinumerous with paths with at least
  `r + 1` sojourns whose first sojourn is weakly highest of height `h`;
* `blecher_knopfmacher_conjecture`: the conjecture for all `n` and `r ≥ 1` with
  `(n, r) ≠ (1, 1)`;
* `blecher_knopfmacher_one_one`: at `(n, r) = (1, 1)` the two counts are `1` and `0`.

The bijection. Write a path with first sojourn strictly highest as `u Q d E₁ ⋯ E_{r-1}` and
split `Q = A D' B` at its first sojourn `D'` of maximal height. The image is
`D' (u A d) E₁ ⋯ E_{r-1} B` (`phi`); the inverse (`psi`) reads off `D'`, `u A d`, the next
`r - 1` sojourns and the remaining sojourns `B`.
-/

namespace BlecherKnopfmacherDyckSojourns

/-! ## Dyck paths -/

/-- Contribution of one step to the level. -/
def step : Bool → ℤ
  | true => 1
  | false => -1

/-- Level reached after reading a step word from level `0`. -/
def level : List Bool → ℤ
  | [] => 0
  | true :: w => level w + 1
  | false :: w => level w - 1

/-- A Dyck path: every prefix has nonnegative level and the whole word has level `0`. -/
structure IsDyck (w : List Bool) : Prop where
  level_eq : level w = 0
  nonneg : ∀ k, 0 ≤ level (w.take k)

theorem isDyck_iff_bounded (w : List Bool) :
    IsDyck w ↔ level w = 0 ∧ ∀ k < w.length + 1, 0 ≤ level (w.take k) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k _ => h2 k⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k => ?_⟩
    rcases Nat.lt_or_ge k (w.length + 1) with hk | hk
    · exact h2 k hk
    · rw [List.take_of_length_le (show w.length ≤ k by omega), h1]

instance : DecidablePred IsDyck := fun w =>
  decidable_of_iff _ (isDyck_iff_bounded w).symm

/-- Height of a step word read from level `0`: `height (b :: w)` is `max 0 (±1 + height w)`.
`height_spec` shows that this is the maximal level of a prefix. -/
def height : List Bool → ℕ
  | [] => 0
  | true :: w => height w + 1
  | false :: w => height w - 1

/-- The paths of semilength `n`. -/
def dyckPaths (n : ℕ) : Finset (List Bool) :=
  (Finset.univ.image fun v : List.Vector Bool (2 * n) => v.toList).filter IsDyck

/-! ## Sojourns -/

/-- A primitive Dyck path (a sojourn): a nonempty Dyck path touching the x-axis only at its
two ends. -/
def IsPrimitive (s : List Bool) : Prop :=
  IsDyck s ∧ s ≠ [] ∧ ∀ k, 0 < k → k < s.length → 0 < level (s.take k)

/-- Scan a step word, cutting it whenever the level returns to `0`. Here `d` is the current
level and `cur` the current piece in reverse order. -/
def sojournsAux : ℤ → List Bool → List Bool → List (List Bool)
  | _, _, [] => []
  | d, cur, b :: w =>
    if d + step b = 0 then (b :: cur).reverse :: sojournsAux 0 [] w
    else sojournsAux (d + step b) (b :: cur) w

/-- The sojourns of a path: its pieces between consecutive returns to the x-axis. -/
def sojourns (w : List Bool) : List (List Bool) := sojournsAux 0 [] w

/-- The first sojourn is strictly higher than every other sojourn. -/
def FirstStrictlyHighest : List (List Bool) → Prop
  | [] => False
  | s :: rest => ∀ t ∈ rest, height t < height s

/-- The first sojourn is at least as high as every other sojourn. -/
def FirstWeaklyHighest : List (List Bool) → Prop
  | [] => False
  | s :: rest => ∀ t ∈ rest, height t ≤ height s

instance : DecidablePred FirstStrictlyHighest := fun L =>
  match L with
  | [] => inferInstanceAs (Decidable False)
  | s :: rest => inferInstanceAs (Decidable (∀ t ∈ rest, height t < height s))

instance : DecidablePred FirstWeaklyHighest := fun L =>
  match L with
  | [] => inferInstanceAs (Decidable False)
  | s :: rest => inferInstanceAs (Decidable (∀ t ∈ rest, height t ≤ height s))

/-- Height of the first sojourn. -/
def firstHeight (w : List Bool) : ℕ := height ((sojourns w).headD [])

/-- Paths of semilength `n` with exactly `r` sojourns, the first strictly highest. -/
def V (n r : ℕ) : Finset (List Bool) :=
  (dyckPaths n).filter fun w => (sojourns w).length = r ∧ FirstStrictlyHighest (sojourns w)

/-- Paths of semilength `n` with at least `r + 1` sojourns, the first weakly highest. -/
def W (n r : ℕ) : Finset (List Bool) :=
  (dyckPaths n).filter fun w => r + 1 ≤ (sojourns w).length ∧ FirstWeaklyHighest (sojourns w)

/-- `V n r` refined by the height of the first sojourn. -/
def Vh (n r h : ℕ) : Finset (List Bool) := (V n r).filter fun w => firstHeight w = h

/-- `W n r` refined by the height of the first sojourn. -/
def Wh (n r h : ℕ) : Finset (List Bool) := (W n r).filter fun w => firstHeight w = h

/-! ## Levels and heights -/

theorem level_append (a b : List Bool) : level (a ++ b) = level a + level b := by
  induction a with
  | nil => simp [level]
  | cons x a ih => cases x <;> simp only [List.cons_append, level, ih] <;> omega

theorem level_take_append (a b : List Bool) (k : ℕ) :
    level ((a ++ b).take k) = level (a.take k) + level (b.take (k - a.length)) := by
  rw [List.take_append, level_append]

theorem level_take_false (j : ℕ) : -1 ≤ level (([false] : List Bool).take j) := by
  cases j <;> simp [level]

theorem height_spec (w : List Bool) :
    (∀ k, level (w.take k) ≤ height w) ∧ ∃ k, level (w.take k) = height w := by
  induction w with
  | nil => exact ⟨fun k => by simp [level, height], ⟨0, by simp [level, height]⟩⟩
  | cons b w ih =>
    obtain ⟨h1, k0, hk0⟩ := ih
    cases b
    · refine ⟨fun k => ?_, ?_⟩
      · cases k with
        | zero => simp [level]
        | succ k =>
          have := h1 k
          simp only [List.take_succ_cons, level, height]
          omega
      · by_cases hw : height w = 0
        · exact ⟨0, by simp [level, height, hw]⟩
        · exact ⟨k0 + 1, by simp only [List.take_succ_cons, level, height]; omega⟩
    · refine ⟨fun k => ?_, ⟨k0 + 1, by simp only [List.take_succ_cons, level, height]; omega⟩⟩
      cases k with
      | zero => simp [level]
      | succ k =>
        have := h1 k
        simp only [List.take_succ_cons, level, height]
        omega

theorem height_append_cast (a b : List Bool) :
    (height (a ++ b) : ℤ) = max (height a : ℤ) (level a + height b) := by
  induction a with
  | nil => simp only [List.nil_append, height, level]; omega
  | cons x a ih => cases x <;> simp only [List.cons_append, height, level] <;> omega

/-! ## Basic Dyck path facts -/

theorem IsDyck.nil : IsDyck [] := ⟨rfl, fun k => by simp [level]⟩

theorem IsDyck.append {a b : List Bool} (ha : IsDyck a) (hb : IsDyck b) : IsDyck (a ++ b) :=
  ⟨by simp [level_append, ha.level_eq, hb.level_eq], fun k => by
    rw [level_take_append]
    have := ha.nonneg k
    have := hb.nonneg (k - a.length)
    omega⟩

theorem IsDyck.wrap {m : List Bool} (hm : IsDyck m) : IsDyck (true :: (m ++ [false])) := by
  refine ⟨by simp [level, level_append, hm.level_eq], fun k => ?_⟩
  cases k with
  | zero => simp [level]
  | succ k =>
    simp only [List.take_succ_cons, level]
    rw [level_take_append]
    have := hm.nonneg k
    have := level_take_false (k - m.length)
    omega

theorem height_append {a : List Bool} (ha : IsDyck a) (b : List Bool) :
    height (a ++ b) = max (height a) (height b) := by
  have := height_append_cast a b
  rw [ha.level_eq] at this
  omega

theorem height_wrap {m : List Bool} (hm : IsDyck m) :
    height (true :: (m ++ [false])) = height m + 1 := by
  simp only [height]
  rw [height_append hm]
  simp [height]

/-- The prefix of a word before its first step below level `0` is a Dyck path. -/
theorem exists_split (n : ℕ) : ∀ w : List Bool, w.length ≤ n → (∃ k, level (w.take k) < 0) →
    ∃ m r, w = m ++ false :: r ∧ IsDyck m := by
  induction n with
  | zero =>
    intro w hw ⟨k, hk⟩
    cases w with
    | nil => simp [level] at hk
    | cons b w => simp at hw
  | succ n ih =>
    intro w hw ⟨k, hk⟩
    cases w with
    | nil => simp [level] at hk
    | cons b w =>
      cases b with
      | false => exact ⟨[], w, rfl, IsDyck.nil⟩
      | true =>
        have hwl : w.length ≤ n := by simp at hw; omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
          cases k with
          | zero => simp [level] at hk
          | succ j => exact ⟨j, rfl⟩
        simp only [List.take_succ_cons, level] at hk
        obtain ⟨m1, r1, rfl, hm1⟩ := ih w hwl ⟨j, by omega⟩
        rw [level_take_append] at hk
        have h0 := hm1.nonneg j
        have hr1 : ∃ k, level (r1.take k) < 0 := by
          cases hj : j - m1.length with
          | zero => rw [hj] at hk; simp [level] at hk; omega
          | succ i =>
            rw [hj] at hk
            simp only [List.take_succ_cons, level] at hk
            exact ⟨i, by omega⟩
        obtain ⟨m2, r2, rfl, hm2⟩ := ih r1 (by simp at hwl; omega) hr1
        refine ⟨true :: (m1 ++ false :: m2), r2, by simp, ?_⟩
        have e : true :: (m1 ++ false :: m2) = true :: (m1 ++ [false]) ++ m2 := by simp
        rw [e]
        exact hm1.wrap.append hm2

/-- First-return decomposition of a nonempty Dyck path. -/
theorem IsDyck.decomp {w : List Bool} (hw : IsDyck w) (hne : w ≠ []) :
    ∃ m r, w = true :: (m ++ false :: r) ∧ IsDyck m ∧ IsDyck r := by
  obtain ⟨h0, hnn⟩ := hw
  cases w with
  | nil => exact absurd rfl hne
  | cons b w =>
    cases b with
    | false =>
      have := hnn 1
      simp [level] at this
    | true =>
      obtain ⟨m, r, rfl, hm⟩ := exists_split w.length w le_rfl ⟨w.length, by
        rw [List.take_of_length_le le_rfl]
        simp only [level] at h0
        omega⟩
      refine ⟨m, r, rfl, hm, ⟨?_, fun k => ?_⟩⟩
      · simp only [level, level_append, hm.level_eq] at h0
        omega
      · have h := hnn (m.length + 1 + k + 1)
        simp only [List.take_succ_cons, level] at h
        rw [level_take_append, List.take_of_length_le (by omega : m.length ≤ m.length + 1 + k),
          show m.length + 1 + k - m.length = k + 1 by omega] at h
        simp only [List.take_succ_cons, level, hm.level_eq] at h
        omega

theorem isPrimitive_iff (s : List Bool) :
    IsPrimitive s ↔ ∃ m, IsDyck m ∧ s = true :: (m ++ [false]) := by
  constructor
  · rintro ⟨hs, hne, hpos⟩
    obtain ⟨m, r, rfl, hm, -⟩ := hs.decomp hne
    refine ⟨m, hm, ?_⟩
    cases r with
    | nil => rfl
    | cons b r =>
      exfalso
      have h := hpos (m.length + 1 + 1) (by omega)
        (by simp only [List.length_cons, List.length_append]; omega)
      simp only [List.take_succ_cons, level] at h
      rw [level_take_append, List.take_of_length_le (by omega : m.length ≤ m.length + 1),
        show m.length + 1 - m.length = 1 by omega] at h
      simp [level, hm.level_eq] at h
  · rintro ⟨m, hm, rfl⟩
    refine ⟨hm.wrap, by simp, fun k hk hk' => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [List.length_cons, List.length_append, List.length_nil] at hk'
    simp only [List.take_succ_cons, level]
    rw [level_take_append, show j - m.length = 0 by omega]
    have := hm.nonneg j
    simp only [List.take_zero, level]
    omega

theorem IsPrimitive.one_le_height {s : List Bool} (hs : IsPrimitive s) : 1 ≤ height s := by
  obtain ⟨m, hm, rfl⟩ := (isPrimitive_iff s).1 hs
  rw [height_wrap hm]
  omega

theorem isDyck_flatten : ∀ L : List (List Bool), (∀ s ∈ L, IsDyck s) → IsDyck L.flatten
  | [], _ => IsDyck.nil
  | s :: L, h => by
    rw [List.flatten_cons]
    exact (h s (by simp)).append (isDyck_flatten L fun t ht => h t (List.mem_cons_of_mem _ ht))

/-! ## The sojourn decomposition -/

theorem sojournsAux_append (m rest : List Bool) : ∀ (d : ℤ) (cur : List Bool),
    (∀ k, 1 ≤ d + level (m.take k)) →
    sojournsAux d cur (m ++ rest) = sojournsAux (d + level m) (m.reverse ++ cur) rest := by
  induction m with
  | nil => intro d cur _; simp [level]
  | cons b m ih =>
    intro d cur h
    have hs : ∀ k, 1 ≤ d + step b + level (m.take k) := fun k => by
      have := h (k + 1)
      cases b <;> simp only [List.take_succ_cons, level, step] at this ⊢ <;> omega
    have hne : d + step b ≠ 0 := by
      have := hs 0
      simp [level] at this
      omega
    have e : d + level (b :: m) = d + step b + level m := by
      cases b <;> simp only [level, step] <;> omega
    rw [List.cons_append, sojournsAux.eq_2, if_neg hne, ih _ _ hs, e]
    simp

theorem sojourns_wrap {m : List Bool} (hm : IsDyck m) (rest : List Bool) :
    sojourns (true :: (m ++ false :: rest)) = (true :: (m ++ [false])) :: sojourns rest := by
  have h1 : (0 : ℤ) + step true ≠ 0 := by simp [step]
  have h2 : (0 : ℤ) + step true + level m + step false = 0 := by simp [hm.level_eq, step]
  unfold sojourns
  rw [sojournsAux.eq_2, if_neg h1,
    sojournsAux_append m (false :: rest) _ _ (fun k => by
      have := hm.nonneg k
      simp only [step]
      omega),
    sojournsAux.eq_2, if_pos h2]
  simp

theorem sojourns_flatten_of_primitive :
    ∀ L : List (List Bool), (∀ s ∈ L, IsPrimitive s) → sojourns L.flatten = L
  | [], _ => rfl
  | s :: L, h => by
    obtain ⟨m, hm, rfl⟩ := (isPrimitive_iff s).1 (h s (by simp))
    have e : (true :: (m ++ [false])) ++ L.flatten = true :: (m ++ false :: L.flatten) := by simp
    rw [List.flatten_cons, e, sojourns_wrap hm,
      sojourns_flatten_of_primitive L fun t ht => h t (List.mem_cons_of_mem _ ht)]

theorem sojourns_spec (n : ℕ) : ∀ w : List Bool, w.length ≤ n → IsDyck w →
    (sojourns w).flatten = w ∧ ∀ s ∈ sojourns w, IsPrimitive s := by
  induction n with
  | zero =>
    intro w hl _
    cases w with
    | nil => exact ⟨rfl, by simp [sojourns, sojournsAux]⟩
    | cons b w => simp at hl
  | succ n ih =>
    intro w hl hw
    rcases eq_or_ne w [] with rfl | hne
    · exact ⟨rfl, by simp [sojourns, sojournsAux]⟩
    obtain ⟨m, r, rfl, hm, hr⟩ := hw.decomp hne
    rw [sojourns_wrap hm]
    obtain ⟨h1, h2⟩ := ih r (by simp at hl; omega) hr
    refine ⟨by simp [h1], fun s hs => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact (isPrimitive_iff _).2 ⟨m, hm, rfl⟩
    · exact h2 s hs

/-- Dyck paths correspond bijectively to lists of primitive Dyck paths: a Dyck path is the
concatenation of its sojourns, each sojourn is primitive, and the sojourns of a concatenation
of primitive Dyck paths are exactly those paths. -/
theorem sojourns_bijection :
    (∀ w, IsDyck w → (sojourns w).flatten = w ∧ ∀ s ∈ sojourns w, IsPrimitive s) ∧
    (∀ L : List (List Bool), (∀ s ∈ L, IsPrimitive s) →
      IsDyck L.flatten ∧ sojourns L.flatten = L) :=
  ⟨fun w hw => sojourns_spec _ w le_rfl hw, fun L hL =>
    ⟨isDyck_flatten L fun s hs => (hL s hs).1, sojourns_flatten_of_primitive L hL⟩⟩

/-! ## Heights of concatenations -/

theorem height_flatten_le : ∀ {L : List (List Bool)}, (∀ s ∈ L, IsDyck s) → ∀ {k : ℕ},
    (∀ s ∈ L, height s ≤ k) → height L.flatten ≤ k
  | [], _, _, _ => by simp [height]
  | s :: L, hL, _, hk => by
    rw [List.flatten_cons, height_append (hL s (by simp))]
    exact max_le (hk s (by simp))
      (height_flatten_le (fun t ht => hL t (List.mem_cons_of_mem _ ht))
        fun t ht => hk t (List.mem_cons_of_mem _ ht))

theorem le_height_flatten : ∀ {L : List (List Bool)}, (∀ s ∈ L, IsDyck s) → ∀ {s},
    s ∈ L → height s ≤ height L.flatten
  | [], _, _, hs => by simp at hs
  | t :: L, hL, s, hs => by
    rw [List.flatten_cons, height_append (hL t (by simp))]
    rcases List.mem_cons.1 hs with rfl | hs
    · exact le_max_left _ _
    · exact le_trans (le_height_flatten (fun u hu => hL u (List.mem_cons_of_mem _ hu)) hs)
        (le_max_right _ _)

/-! ## Splitting at the first sojourn of a given height -/

/-- Split a list of sojourns at its first member of height `h`. -/
def splitHigh (h : ℕ) : List (List Bool) → List (List Bool) × List Bool × List (List Bool)
  | [] => ([], [], [])
  | s :: rest =>
    if height s = h then ([], s, rest)
    else (s :: (splitHigh h rest).1, (splitHigh h rest).2.1, (splitHigh h rest).2.2)

theorem splitHigh_spec (h : ℕ) (L : List (List Bool)) : ∀ (A B : List (List Bool))
    (d : List Bool), splitHigh h L = (A, d, B) → (∃ s ∈ L, height s = h) →
    L = A ++ d :: B ∧ height d = h ∧ ∀ a ∈ A, height a ≠ h := by
  induction L with
  | nil => rintro A B d - ⟨s, hs, -⟩; simp at hs
  | cons s L ih =>
    intro A B d hsp hex
    by_cases hs : height s = h
    · simp only [splitHigh, if_pos hs, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      exact ⟨rfl, hs, by simp⟩
    · simp only [splitHigh, if_neg hs, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      have hex' : ∃ t ∈ L, height t = h := by
        obtain ⟨t, ht, hth⟩ := hex
        rcases List.mem_cons.1 ht with rfl | ht
        · exact absurd hth hs
        · exact ⟨t, ht, hth⟩
      obtain ⟨e1, e2, e3⟩ := ih _ _ _ rfl hex'
      refine ⟨by rw [List.cons_append, ← e1], e2, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hs
      · exact e3 a ha

theorem splitHigh_eq (h : ℕ) (d : List Bool) (hd : height d = h) (B : List (List Bool)) :
    ∀ A : List (List Bool), (∀ a ∈ A, height a ≠ h) → splitHigh h (A ++ d :: B) = (A, d, B)
  | [], _ => by simp [splitHigh, hd]
  | a :: A, hA => by
    have ha : height a ≠ h := hA a (by simp)
    have ih := splitHigh_eq h d hd B A fun x hx => hA x (List.mem_cons_of_mem _ hx)
    simp [splitHigh, ha, ih]

/-! ## The bijection -/

/-- Interior `m` of a sojourn `u m d`. -/
def inner (s : List Bool) : List Bool := s.tail.dropLast

theorem inner_wrap (m : List Bool) : inner (true :: (m ++ [false])) = m := by simp [inner]

/-- `u (A D' B) d E₁ ⋯ E_{r-1} ↦ D' (u A d) E₁ ⋯ E_{r-1} B`, where `D'` is the first sojourn
of `A D' B` of maximal height. -/
def phi (p : List Bool) : List Bool :=
  match sojourns p with
  | [] => []
  | D :: Es =>
    (splitHigh (height (inner D)) (sojourns (inner D))).2.1 ++
      (true :: ((splitHigh (height (inner D)) (sojourns (inner D))).1.flatten ++ [false])) ++
      Es.flatten ++ (splitHigh (height (inner D)) (sojourns (inner D))).2.2.flatten

/-- `D' (u A d) E₁ ⋯ E_{r-1} B ↦ u (A D' B) d E₁ ⋯ E_{r-1}`. -/
def psi (r : ℕ) (w : List Bool) : List Bool :=
  match sojourns w with
  | D' :: S :: rest =>
    (true :: (inner S ++ D' ++ (rest.drop (r - 1)).flatten ++ [false])) ++
      (rest.take (r - 1)).flatten
  | _ => []

theorem mem_dyckPaths {n : ℕ} {w : List Bool} : w ∈ dyckPaths n ↔ w.length = 2 * n ∧ IsDyck w := by
  simp only [dyckPaths, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, rfl⟩, h⟩
    exact ⟨v.toList_length, h⟩
  · rintro ⟨hl, h⟩
    exact ⟨⟨⟨w, hl⟩, rfl⟩, h⟩

theorem mem_V {n r : ℕ} {p : List Bool} : p ∈ V n r ↔
    p.length = 2 * n ∧ IsDyck p ∧ (sojourns p).length = r ∧
      FirstStrictlyHighest (sojourns p) := by
  simp only [V, Finset.mem_filter, mem_dyckPaths, and_assoc]

theorem mem_W {n r : ℕ} {w : List Bool} : w ∈ W n r ↔
    w.length = 2 * n ∧ IsDyck w ∧ r + 1 ≤ (sojourns w).length ∧
      FirstWeaklyHighest (sojourns w) := by
  simp only [W, Finset.mem_filter, mem_dyckPaths, and_assoc]

theorem phi_mem {n r h : ℕ} {p : List Bool} (hp : p ∈ V n r)
    (hh : firstHeight p = h + 1) (h1 : 1 ≤ h) :
    phi p ∈ W n r ∧ firstHeight (phi p) = h ∧ psi r (phi p) = p := by
  rw [mem_V] at hp
  obtain ⟨hlen, hpd, hcount, hfs⟩ := hp
  obtain ⟨hflat, hprim⟩ := sojourns_spec _ p le_rfl hpd
  obtain ⟨D, Es, hDE⟩ : ∃ D Es, sojourns p = D :: Es := by
    rcases hs : sojourns p with _ | ⟨D, Es⟩
    · rw [hs] at hfs
      simp [FirstStrictlyHighest] at hfs
    · exact ⟨D, Es, rfl⟩
  rw [hDE] at hcount hfs hprim hflat
  simp only [FirstStrictlyHighest] at hfs
  obtain ⟨Q, hQ, rfl⟩ := (isPrimitive_iff D).1 (hprim D (by simp))
  have hQh : height Q = h := by
    have : firstHeight p = height Q + 1 := by simp [firstHeight, hDE, height_wrap hQ]
    omega
  obtain ⟨qflat, qprim⟩ := sojourns_spec _ Q le_rfl hQ
  have qdyck : ∀ s ∈ sojourns Q, IsDyck s := fun s hs => (qprim s hs).1
  have hle : ∀ s ∈ sojourns Q, height s ≤ h := fun s hs => by
    have := le_height_flatten qdyck hs
    rwa [qflat, hQh] at this
  have hex : ∃ s ∈ sojourns Q, height s = h := by
    by_contra hne
    push Not at hne
    have := height_flatten_le qdyck (k := h - 1) fun s hs => by
      have := hle s hs
      have := hne s hs
      omega
    rw [qflat, hQh] at this
    omega
  obtain ⟨A, D', B, hsp⟩ : ∃ A D' B, splitHigh h (sojourns Q) = (A, D', B) := ⟨_, _, _, rfl⟩
  obtain ⟨hsplit, hDh, hA⟩ := splitHigh_spec h (sojourns Q) A B D' hsp hex
  rw [hsplit] at qprim qflat hle
  have hAprim : ∀ a ∈ A, IsPrimitive a := fun a ha => qprim a (by simp [ha])
  have hD'prim : IsPrimitive D' := qprim D' (by simp)
  have hBprim : ∀ b ∈ B, IsPrimitive b := fun b hb => qprim b (by simp [hb])
  have hEsprim : ∀ e ∈ Es, IsPrimitive e := fun e he => hprim e (List.mem_cons_of_mem _ he)
  have hAh : ∀ a ∈ A, height a < h := fun a ha =>
    lt_of_le_of_ne (hle a (by simp [ha])) (hA a ha)
  have hBh : ∀ b ∈ B, height b ≤ h := fun b hb => hle b (by simp [hb])
  have hEsh : ∀ e ∈ Es, height e ≤ h := fun e he => by
    have := hfs e he
    rw [height_wrap hQ, hQh] at this
    omega
  have hAd : IsDyck A.flatten := isDyck_flatten A fun a ha => (hAprim a ha).1
  have hSprim : IsPrimitive (true :: (A.flatten ++ [false])) :=
    (isPrimitive_iff _).2 ⟨A.flatten, hAd, rfl⟩
  have hSh : height (true :: (A.flatten ++ [false])) ≤ h := by
    rw [height_wrap hAd]
    have := height_flatten_le (fun a ha => (hAprim a ha).1) (k := h - 1) fun a ha => by
      have := hAh a ha
      omega
    omega
  have hphi : phi p = (D' :: (true :: (A.flatten ++ [false])) :: (Es ++ B)).flatten := by
    simp only [phi, hDE, inner_wrap, hQh, hsp]
    simp
  have hall : ∀ s ∈ D' :: (true :: (A.flatten ++ [false])) :: (Es ++ B), IsPrimitive s := by
    intro s hs
    simp only [List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | rfl | hs | hs
    exacts [hD'prim, hSprim, hEsprim s hs, hBprim s hs]
  have hsoj : sojourns (phi p) = D' :: (true :: (A.flatten ++ [false])) :: (Es ++ B) := by
    rw [hphi]
    exact sojourns_flatten_of_primitive _ hall
  have hEl : Es.length = r - 1 := by
    simp only [List.length_cons] at hcount
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_W]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hphi, ← hlen, ← hflat, ← qflat]
      simp only [List.flatten_cons, List.flatten_append, List.length_append, List.length_cons]
      omega
    · rw [hphi]
      exact isDyck_flatten _ fun s hs => (hall s hs).1
    · rw [hsoj]
      simp only [List.length_cons, List.length_append]
      omega
    · rw [hsoj]
      simp only [FirstWeaklyHighest]
      intro t ht
      rw [hDh]
      simp only [List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ht | ht
      exacts [hSh, hEsh t ht, hBh t ht]
  · simp [firstHeight, hsoj, hDh]
  · simp only [psi, hsoj]
    rw [inner_wrap, List.drop_left' hEl, List.take_left' hEl, ← hflat, ← qflat]
    simp

theorem psi_mem {n r h : ℕ} (hr : 1 ≤ r) {w : List Bool} (hw : w ∈ W n r)
    (hh : firstHeight w = h) :
    psi r w ∈ V n r ∧ firstHeight (psi r w) = h + 1 ∧ phi (psi r w) = w := by
  rw [mem_W] at hw
  obtain ⟨hlen, hwd, hcount, hwh⟩ := hw
  obtain ⟨hflat, hprim⟩ := sojourns_spec _ w le_rfl hwd
  obtain ⟨D', S, rest, hsoj⟩ : ∃ D' S rest, sojourns w = D' :: S :: rest := by
    rcases hs : sojourns w with _ | ⟨D', _ | ⟨S, rest⟩⟩
    · rw [hs] at hcount
      simp at hcount
    · rw [hs] at hcount
      simp only [List.length_cons, List.length_nil] at hcount
      omega
    · exact ⟨D', S, rest, rfl⟩
  have hD'h : height D' = h := by
    rw [← hh]
    simp [firstHeight, hsoj]
  rw [hsoj] at hcount hwh hprim hflat
  simp only [FirstWeaklyHighest] at hwh
  have hD'prim : IsPrimitive D' := hprim D' (by simp)
  obtain ⟨Am, hAm, rfl⟩ := (isPrimitive_iff S).1 (hprim S (by simp))
  have hAmh : height Am < h := by
    have := hwh (true :: (Am ++ [false])) (by simp)
    rw [height_wrap hAm] at this
    omega
  have hrl : r - 1 ≤ rest.length := by
    simp only [List.length_cons] at hcount
    omega
  obtain ⟨Es, B, rfl, hEl⟩ : ∃ Es B, rest = Es ++ B ∧ Es.length = r - 1 :=
    ⟨rest.take (r - 1), rest.drop (r - 1), (List.take_append_drop _ _).symm, by
      rw [List.length_take]
      omega⟩
  have hBprim : ∀ b ∈ B, IsPrimitive b := fun b hb => hprim b (by simp [hb])
  have hEsprim : ∀ e ∈ Es, IsPrimitive e := fun e he => hprim e (by simp [he])
  have hBh : ∀ b ∈ B, height b ≤ h := fun b hb => (hwh b (by simp [hb])).trans hD'h.le
  have hEsh : ∀ e ∈ Es, height e ≤ h := fun e he => (hwh e (by simp [he])).trans hD'h.le
  have hBd : IsDyck B.flatten := isDyck_flatten B fun b hb => (hBprim b hb).1
  have hQ : IsDyck (Am ++ D' ++ B.flatten) := (hAm.append hD'prim.1).append hBd
  have hQh : height (Am ++ D' ++ B.flatten) = h := by
    rw [height_append (hAm.append hD'prim.1), height_append hAm, hD'h]
    have := height_flatten_le (fun b hb => (hBprim b hb).1) hBh
    omega
  have hpsi : psi r w = ((true :: (Am ++ D' ++ B.flatten ++ [false])) :: Es).flatten := by
    simp only [psi, hsoj, inner_wrap, List.drop_left' hEl, List.take_left' hEl]
    simp
  have hall : ∀ s ∈ (true :: (Am ++ D' ++ B.flatten ++ [false])) :: Es, IsPrimitive s := by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact (isPrimitive_iff _).2 ⟨_, hQ, rfl⟩
    · exact hEsprim s hs
  have hsoj' : sojourns (psi r w) = (true :: (Am ++ D' ++ B.flatten ++ [false])) :: Es := by
    rw [hpsi]
    exact sojourns_flatten_of_primitive _ hall
  obtain ⟨af, ap⟩ := sojourns_spec _ Am le_rfl hAm
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_V]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpsi, ← hlen, ← hflat]
      simp only [List.flatten_cons, List.flatten_append, List.length_append, List.length_cons]
      omega
    · rw [hpsi]
      exact isDyck_flatten _ fun s hs => (hall s hs).1
    · rw [hsoj']
      simp only [List.length_cons]
      omega
    · rw [hsoj']
      simp only [FirstStrictlyHighest]
      intro t ht
      rw [height_wrap hQ, hQh]
      have := hEsh t ht
      omega
  · simp only [firstHeight, hsoj', List.headD_cons]
    rw [height_wrap hQ, hQh]
  · have hsQ : sojourns (Am ++ D' ++ B.flatten) = sojourns Am ++ D' :: B := by
      have e : Am ++ D' ++ B.flatten = (sojourns Am ++ D' :: B).flatten := by simp [af]
      rw [e]
      refine sojourns_flatten_of_primitive _ fun s hs => ?_
      simp only [List.mem_append, List.mem_cons] at hs
      rcases hs with hs | rfl | hs
      exacts [ap s hs, hD'prim, hBprim s hs]
    have hAs : ∀ a ∈ sojourns Am, height a ≠ h := fun a ha => by
      have := le_height_flatten (fun s hs => (ap s hs).1) ha
      rw [af] at this
      omega
    simp only [phi, hsoj', inner_wrap, hQh, hsQ, splitHigh_eq h D' hD'h B _ hAs]
    rw [← hflat]
    simp [af]

/-! ## Main results -/

/-- Height-refined bijection: first sojourn strictly highest of height `h + 1` with `r`
sojourns, versus first sojourn weakly highest of height `h` with at least `r + 1` sojourns. -/
theorem blecher_knopfmacher_refined (n r h : ℕ) (hr : 1 ≤ r) (hh : 1 ≤ h) :
    (Vh n r (h + 1)).card = (Wh n r h).card := by
  apply Finset.card_nbij' phi (psi r)
  · intro p hp
    simp only [Finset.mem_coe, Vh, Wh, Finset.mem_filter] at hp ⊢
    obtain ⟨a, b, -⟩ := phi_mem hp.1 hp.2 hh
    exact ⟨a, b⟩
  · intro w hw
    simp only [Finset.mem_coe, Vh, Wh, Finset.mem_filter] at hw ⊢
    obtain ⟨a, b, -⟩ := psi_mem hr hw.1 hw.2
    exact ⟨a, b⟩
  · intro p hp
    simp only [Finset.mem_coe, Vh, Finset.mem_filter] at hp
    exact (phi_mem hp.1 hp.2 hh).2.2
  · intro w hw
    simp only [Finset.mem_coe, Wh, Finset.mem_filter] at hw
    exact (psi_mem hr hw.1 hw.2).2.2

/-- Away from `(n, r) = (1, 1)` the first sojourn of a path in `V n r` has height at least
`2`. -/
theorem two_le_firstHeight {n r : ℕ} {p : List Bool} (hp : p ∈ V n r) (hnr : (n, r) ≠ (1, 1)) :
    2 ≤ firstHeight p := by
  rw [mem_V] at hp
  obtain ⟨hlen, hpd, hcount, hfs⟩ := hp
  obtain ⟨hflat, hprim⟩ := sojourns_spec _ p le_rfl hpd
  obtain ⟨D, Es, hDE⟩ : ∃ D Es, sojourns p = D :: Es := by
    rcases hs : sojourns p with _ | ⟨D, Es⟩
    · rw [hs] at hfs
      simp [FirstStrictlyHighest] at hfs
    · exact ⟨D, Es, rfl⟩
  have hfh : firstHeight p = height D := by simp [firstHeight, hDE]
  rw [hDE] at hcount hfs hprim hflat
  simp only [FirstStrictlyHighest] at hfs
  obtain ⟨Q, hQ, rfl⟩ := (isPrimitive_iff D).1 (hprim D (by simp))
  rw [hfh, height_wrap hQ]
  by_contra hlt
  have hQ0 : Q = [] := by
    rcases eq_or_ne Q [] with h | h
    · exact h
    · obtain ⟨m, r', rfl, -, -⟩ := hQ.decomp h
      simp only [height] at hlt
      omega
  subst hQ0
  have hEs : Es = [] := by
    rcases Es with _ | ⟨e, Es⟩
    · rfl
    · exfalso
      have h1 := hfs e (by simp)
      have h2 := (hprim e (by simp)).one_le_height
      simp [height] at h1
      omega
  subst hEs
  apply hnr
  rw [← hflat] at hlen
  simp only [List.length_cons, List.length_nil] at hcount
  simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_cons,
    List.length_nil] at hlen
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

/-- The Blecher–Knopfmacher conjecture for all `n` and all `r ≥ 1` with `(n, r) ≠ (1, 1)`. -/
theorem blecher_knopfmacher_conjecture (n r : ℕ) (hr : 1 ≤ r) (hnr : (n, r) ≠ (1, 1)) :
    (V n r).card = (W n r).card := by
  have key : ∀ p ∈ V n r, phi p ∈ W n r ∧ psi r (phi p) = p := fun p hp => by
    have h2 := two_le_firstHeight hp hnr
    obtain ⟨a, -, c⟩ := phi_mem hp (h := firstHeight p - 1) (by omega) (by omega)
    exact ⟨a, c⟩
  apply Finset.card_nbij' phi (psi r)
  · intro p hp
    exact (key p hp).1
  · intro w hw
    exact (psi_mem hr hw rfl).1
  · intro p hp
    exact (key p hp).2
  · intro w hw
    exact (psi_mem hr hw rfl).2.2

theorem mem_dyckPaths_one {w : List Bool} : w ∈ dyckPaths 1 ↔ w = [true, false] := by
  rw [mem_dyckPaths]
  constructor
  · rintro ⟨hl, hd⟩
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
    · simp only [List.length_nil] at hl
      omega
    · simp only [List.length_cons, List.length_nil] at hl
      omega
    · have h1 := hd.nonneg 1
      have h2 := hd.level_eq
      cases a <;> cases b <;> simp [level] at h1 h2 ⊢
    · simp only [List.length_cons] at hl
      omega
  · rintro rfl
    exact ⟨rfl, (by decide : IsDyck [true, false])⟩

/-- At `(n, r) = (1, 1)` the statement fails: the path `ud` is counted on the left only. -/
theorem blecher_knopfmacher_one_one : (V 1 1).card = 1 ∧ (W 1 1).card = 0 := by
  have hs : sojourns [true, false] = [[true, false]] := by decide
  have hV : V 1 1 = {[true, false]} := by
    ext w
    rw [mem_V, Finset.mem_singleton]
    constructor
    · rintro ⟨hl, hd, -⟩
      exact mem_dyckPaths_one.1 (mem_dyckPaths.2 ⟨hl, hd⟩)
    · rintro rfl
      obtain ⟨hl, hd⟩ := mem_dyckPaths.1 (mem_dyckPaths_one.2 rfl)
      exact ⟨hl, hd, by simp [hs], by simp [hs, FirstStrictlyHighest]⟩
  have hW : W 1 1 = ∅ := by
    ext w
    rw [mem_W]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hl hd hc
    rw [mem_dyckPaths_one.1 (mem_dyckPaths.2 ⟨hl, hd⟩), hs] at hc
    simp at hc
  rw [hV, hW]
  exact ⟨rfl, rfl⟩

end BlecherKnopfmacherDyckSojourns
