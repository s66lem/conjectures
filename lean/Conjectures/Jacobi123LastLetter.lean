import Mathlib

/-!
# Last letter of 123-avoiding Jacobi permutations

Henke, Hoffman, Stephens, Yuan and Zhuang, *Restricted Jacobi permutations*,
Enumerative Combinatorics and Applications 7:1 (2027) #S2R2 (arXiv:2509.11494),
Problem 9.1: determine the distribution of `last` over `J_n(123)`.

For a word `w` and a letter `x` with `w = u ++ x :: v`, `ρ(x)` is the maximal prefix of `v`
whose letters are all larger than `x`. A permutation is *Jacobi* if `|ρ(x)|` is even for every
letter `x`. Permutations of `Fin n` are read as the words `σ(0) σ(1) ⋯ σ(n-1)` with values
`0, …, n-1`; both properties depend only on the relative order of the letters, so they agree
with the paper's 1-based conventions. The last letter in the paper's notation is
`σ(n-1) + 1`.

Main results, with `j n = |J_n(123)|`, `a n ℓ = #{σ ∈ J_n(123) : last(σ) = ℓ}`,
`F = ∑ j n Xⁿ` and `A ℓ = ∑ a n ℓ Xⁿ` in `ℤ⟦X⟧`:

* `F_functional_eq : (1 - X^2 * F^2) * (F - 1) = X * F`;
* `a_last_one : a n 1 = j (n - 1)` for `n ≥ 1`;
* `A_ell_gf : A ℓ * F ^ (ℓ - 2) = X^2 * F * (F - 1) ^ (ℓ - 1)` for `ℓ ≥ 2`;
* `A_ell_closed : A ℓ = X^2 * F^2 * (1 - F⁻¹) ^ (ℓ - 1)` for `ℓ ≥ 2`, where `F⁻¹` is
  `PowerSeries.invOfUnit F 1`; this is `x² F^(3-ℓ) (F-1)^(ℓ-1)`.

Proof outline. Every `σ ∈ J_{n+1}(123)` ending in its minimum is obtained from a unique
`τ ∈ J_n(123)` by appending a new smallest letter. Every other `σ ∈ J_{n+2}(123)` ends in a
descent `y x` with `x ≥ 1`, and deleting these two letters gives `τ ∈ J_n(123)`. With
`cap τ` the least ascent top of `τ` (or `|τ|` if `τ` is decreasing), the admissible pairs are
exactly `1 ≤ x < y ≤ cap τ + 1`, and the new word has `cap = x`. This gives a recursion for
`N n c = #{τ ∈ J_n(123) : cap τ = c}`; induction on the degree shows that `N n c` is the
`n`-th coefficient of `q^c` with `q = 1 - F⁻¹`, and that `q = X + X^2 q F^2`.
-/

namespace Jacobi123LastLetter

open Finset PowerSeries
open scoped List

/-! ## Definitions -/

/-- `rho x v` is the maximal prefix of `v` consisting of letters larger than `x`. -/
def rho (x : ℕ) (v : List ℕ) : List ℕ := v.takeWhile fun y => decide (x < y)

/-- A word is Jacobi if `|ρ(x)|` is even for every letter `x`. -/
def IsJacobi (w : List ℕ) : Prop :=
  ∀ u x v, w = u ++ x :: v → Even (rho x v).length

/-- A word avoids `123` if it has no increasing subsequence of length three. -/
def Avoids123 (w : List ℕ) : Prop :=
  ∀ a b c, [a, b, c] <+ w → ¬ (a < b ∧ b < c)

/-- The one-line word `σ(0) σ(1) ⋯ σ(n-1)` of a permutation of `Fin n`. -/
def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i : ℕ)

/-- Jacobi permutations. -/
abbrev IsJacobiPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop := IsJacobi (word σ)

/-- `123`-avoiding permutations. -/
abbrev Avoids123Perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop := Avoids123 (word σ)

theorem isJacobi_nil : IsJacobi [] := by
  intro u x v h
  rcases u with _ | ⟨y, u⟩ <;> simp at h

theorem isJacobi_cons {x : ℕ} {v : List ℕ} :
    IsJacobi (x :: v) ↔ Even (rho x v).length ∧ IsJacobi v := by
  constructor
  · intro h
    refine ⟨h [] x v rfl, ?_⟩
    intro u y w hw
    exact h (x :: u) y w (by simp [hw])
  · rintro ⟨h1, h2⟩ u y w hw
    rcases u with _ | ⟨z, u⟩
    · simp only [List.nil_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact h1
    · simp only [List.cons_append, List.cons.injEq] at hw
      exact h2 u y w hw.2

/-- Boolean form of `IsJacobi`, used only for decidability. -/
def jacB : List ℕ → Bool
  | [] => true
  | x :: v => decide (Even (rho x v).length) && jacB v

theorem isJacobi_iff_jacB : ∀ w, IsJacobi w ↔ jacB w = true
  | [] => by simp [jacB, isJacobi_nil]
  | x :: v => by rw [isJacobi_cons, isJacobi_iff_jacB v]; simp [jacB]

instance : DecidablePred IsJacobi := fun w => decidable_of_iff _ (isJacobi_iff_jacB w).symm

theorem avoids123_iff_bounded (w : List ℕ) : Avoids123 w ↔
    ∀ a ∈ w, ∀ b ∈ w, ∀ c ∈ w, [a, b, c] <+ w → ¬ (a < b ∧ b < c) := by
  constructor
  · intro h a _ b _ c _ hs
    exact h a b c hs
  · intro h a b c hs
    exact h a (hs.subset (by simp)) b (hs.subset (by simp)) c (hs.subset (by simp)) hs

instance : DecidablePred Avoids123 := fun w =>
  decidable_of_iff _ (avoids123_iff_bounded w).symm

/-- The paper's examples: `416972` is Jacobi and `417926` is not (written here 0-based). -/
theorem example_jacobi : IsJacobi [3, 0, 5, 8, 6, 1] := by decide

theorem example_not_jacobi : ¬ IsJacobi [3, 0, 6, 8, 1, 5] := by decide

/-- `J_n(123)`: the `123`-avoiding Jacobi permutations of `Fin n`. -/
def J123 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => IsJacobiPerm σ ∧ Avoids123Perm σ

/-- `j_n(123) = |J_n(123)|`. -/
def j (n : ℕ) : ℕ := (J123 n).card

/-- `a(n, ℓ)`: the number of `σ ∈ J_n(123)` whose last letter (1-based) is `ℓ`. -/
def a (n ℓ : ℕ) : ℕ :=
  ((J123 n).filter fun σ => ∃ i : Fin n, i.val + 1 = n ∧ (σ i : ℕ) + 1 = ℓ).card

/-- `F(x) = ∑ j_n(123) xⁿ`. -/
noncomputable def F : PowerSeries ℤ := PowerSeries.mk fun n => (j n : ℤ)

/-- `A_ℓ(x) = ∑ a(n, ℓ) xⁿ`. -/
noncomputable def A (ℓ : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (a n ℓ : ℤ)

/-! ## Words and permutations -/

/-- `w` lists `0, …, n-1` in some order. -/
def PL (n : ℕ) (w : List ℕ) : Prop := w.Nodup ∧ w.length = n ∧ ∀ a ∈ w, a < n

theorem word_injective (n : ℕ) : Function.Injective (word (n := n)) := by
  intro σ τ h
  have h' : (fun i => (σ i : ℕ)) = fun i => (τ i : ℕ) := List.ofFn_injective h
  exact Equiv.ext fun i => Fin.ext (congrFun h' i)

theorem pl_word {n : ℕ} (σ : Equiv.Perm (Fin n)) : PL n (word σ) := by
  refine ⟨?_, by simp [word], ?_⟩
  · exact List.nodup_ofFn.mpr fun i k h => σ.injective (Fin.ext h)
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (σ i).isLt

theorem exists_word {n : ℕ} {w : List ℕ} (hw : PL n w) :
    ∃ σ : Equiv.Perm (Fin n), word σ = w := by
  obtain ⟨hnd, hlen, hlt⟩ := hw
  subst hlen
  let f : Fin w.length → Fin w.length := fun i => ⟨w[i.val], hlt _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro i k h
    have : w[i.val] = w[k.val] := congrArg Fin.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  exact List.ofFn_getElem

/-- `J_n(123)` as a set of words. -/
def Jl (n : ℕ) : Finset (List ℕ) := (J123 n).image word

theorem mem_Jl {n : ℕ} {w : List ℕ} : w ∈ Jl n ↔ PL n w ∧ IsJacobi w ∧ Avoids123 w := by
  constructor
  · intro h
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
    simp only [J123, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact ⟨pl_word σ, hσ⟩
  · rintro ⟨hp, hj⟩
    obtain ⟨σ, rfl⟩ := exists_word hp
    exact Finset.mem_image.mpr ⟨σ, by simpa [J123] using hj, rfl⟩

theorem card_Jl (n : ℕ) : (Jl n).card = j n :=
  Finset.card_image_of_injective _ (word_injective n)

theorem card_filter_congr' {α : Type*} {s : Finset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x ∈ s, p x ↔ q x) : (s.filter p).card = (s.filter q).card :=
  congrArg Finset.card (Finset.filter_congr h)

theorem card_filter_conv {n : ℕ} (p : Equiv.Perm (Fin n) → Prop) [DecidablePred p]
    (p' : List ℕ → Prop) [DecidablePred p'] (h : ∀ σ, p σ ↔ p' (word σ)) :
    ((J123 n).filter p).card = ((Jl n).filter p').card := by
  rw [Jl, Finset.filter_image, Finset.card_image_of_injective _ (word_injective n)]
  exact card_filter_congr' fun σ _ => h σ

theorem last_conv {n : ℕ} (σ : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    (∃ i : Fin n, i.val + 1 = n ∧ (σ i : ℕ) + 1 = ℓ) ↔
      (word σ).getLast? = some (ℓ - 1) ∧ 1 ≤ ℓ := by
  cases n with
  | zero =>
    constructor
    · rintro ⟨i, _⟩
      exact i.elim0
    · rintro ⟨h, _⟩
      simp [word] at h
  | succ n =>
    have hw : word σ = (List.ofFn fun i : Fin n => (σ i.castSucc : ℕ)) ++
        [(σ (Fin.last n) : ℕ)] := by
      rw [word, List.ofFn_succ_last]
    rw [hw, List.getLast?_concat]
    constructor
    · rintro ⟨i, hi, hσ⟩
      have : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst this
      refine ⟨?_, by omega⟩
      simp only [Option.some.injEq]
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨Fin.last n, by simp, ?_⟩
      simp only [Option.some.injEq] at h1
      omega

/-! ## Appending letters -/

/-- Make room for a new value `v`. -/
def shift (v a : ℕ) : ℕ := if a < v then a else a + 1

/-- Append the new value `v` to a word on `0, …, n-1`, relabelling the old letters. -/
def app (w : List ℕ) (v : ℕ) : List ℕ := w.map (shift v) ++ [v]

/-- Inverse of `shift v` away from `v`. -/
def unshift (v a : ℕ) : ℕ := if a < v then a else a - 1

theorem shift_strictMono (v : ℕ) : StrictMono (shift v) := by
  intro a b h
  unfold shift
  split_ifs <;> omega

theorem shift_ne (v a : ℕ) : shift v a ≠ v := by
  unfold shift
  split_ifs <;> omega

theorem shift_zero (a : ℕ) : shift 0 a = a + 1 := by
  simp [shift]

theorem shift_of_le {x y : ℕ} (h : x ≤ y) : shift x y = y + 1 := by
  unfold shift
  rw [if_neg (by omega)]

theorem pl_app {n : ℕ} {τ : List ℕ} {v : ℕ} (h : PL n τ) (hv : v ≤ n) : PL (n + 1) (app τ v) := by
  obtain ⟨hnd, hlen, hlt⟩ := h
  refine ⟨?_, by simp [app, hlen], ?_⟩
  · rw [app, List.nodup_append]
    refine ⟨hnd.map (shift_strictMono v).injective, List.nodup_singleton v, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    exact shift_ne _ c
  · intro a ha
    simp only [app, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨c, hc, rfl⟩ | rfl
    · have := hlt c hc
      unfold shift
      split_ifs <;> omega
    · omega

theorem pl_decomp {n : ℕ} {w : List ℕ} (h : PL (n + 1) w) :
    ∃ τ v, PL n τ ∧ v ≤ n ∧ w = app τ v := by
  obtain ⟨hnd, hlen, hlt⟩ := h
  obtain ⟨w', v, rfl⟩ : ∃ w' v, w = w' ++ [v] := by
    rcases List.eq_nil_or_concat w with h0 | ⟨L, b, hL⟩
    · subst h0
      simp at hlen
    · exact ⟨L, b, by simpa using hL⟩
  have hv : v < n + 1 := hlt v (by simp)
  have hnd' := List.nodup_append.mp hnd
  have hvw : v ∉ w' := fun hm => hnd'.2.2 v hm v (by simp) rfl
  have hshift : ∀ a ∈ w', shift v (unshift v a) = a := by
    intro a ha
    have : a ≠ v := fun h => hvw (h ▸ ha)
    unfold shift unshift
    split_ifs <;> omega
  have hmap : (w'.map (unshift v)).map (shift v) = w' := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w']
    exact List.map_congr_left fun a ha => hshift a ha
  have hlen' : w'.length = n := by simpa using hlen
  refine ⟨w'.map (unshift v), v, ⟨?_, by simp [hlen'], ?_⟩, by omega, ?_⟩
  · exact List.Nodup.of_map (shift v) (hmap.symm ▸ hnd'.1)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have h1 := hlt b (by simp [hb])
    have h2 : b ≠ v := fun h => hvw (h ▸ hb)
    unfold unshift
    split_ifs <;> omega
  · rw [app, hmap]

theorem app_inj {τ τ' : List ℕ} {v v' : ℕ} (h : app τ v = app τ' v') : τ = τ' ∧ v = v' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, and_true] at h2
  subst h2
  exact ⟨List.map_injective_iff.mpr (shift_strictMono v).injective h1, rfl⟩

theorem pl_mem {n : ℕ} {τ : List ℕ} (h : PL n τ) {a : ℕ} (ha : a < n) : a ∈ τ := by
  obtain ⟨hnd, hlen, hlt⟩ := h
  have hsub : τ.toFinset ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hcard : τ.toFinset.card = n := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have heq : τ.toFinset = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have : a ∈ τ.toFinset := heq ▸ Finset.mem_range.mpr ha
  exact List.mem_toFinset.mp this

/-! ## Sublists of `m ++ [z]` -/

theorem sublist_concat_iff {l m : List ℕ} {z : ℕ} :
    l <+ m ++ [z] ↔ l <+ m ∨ ∃ l', l = l' ++ [z] ∧ l' <+ m := by
  rw [List.sublist_append_iff]
  constructor
  · rintro ⟨l₁, l₂, rfl, h1, h2⟩
    rcases List.sublist_cons_iff.mp h2 with h | ⟨r, rfl, hr⟩
    · rw [List.sublist_nil] at h
      subst h
      left
      simpa using h1
    · rw [List.sublist_nil] at hr
      subst hr
      right
      exact ⟨l₁, rfl, h1⟩
  · rintro (h | ⟨l', rfl, h⟩)
    · exact ⟨l, [], by simp, h, List.nil_sublist _⟩
    · exact ⟨l', [z], rfl, h, List.Sublist.refl _⟩

theorem pair_concat {a b z : ℕ} {m : List ℕ} (h : [a, b] <+ m ++ [z]) :
    [a, b] <+ m ∨ (a ∈ m ∧ b = z) := by
  rcases sublist_concat_iff.mp h with h | ⟨l', he, hl'⟩
  · exact Or.inl h
  · right
    rcases l' with _ | ⟨c, _ | ⟨d, l''⟩⟩ <;> simp at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨List.singleton_sublist.mp hl', rfl⟩

theorem triple_concat {a b c z : ℕ} {m : List ℕ} (h : [a, b, c] <+ m ++ [z]) :
    [a, b, c] <+ m ∨ ([a, b] <+ m ∧ c = z) := by
  rcases sublist_concat_iff.mp h with h | ⟨l', he, hl'⟩
  · exact Or.inl h
  · right
    rcases l' with _ | ⟨d, _ | ⟨e, _ | ⟨f, l''⟩⟩⟩ <;> simp at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨hl', rfl⟩

/-! ## Ascent tops and `cap` -/

/-- Every ascent top of `l` is at least `c`. -/
def NoAsc (l : List ℕ) (c : ℕ) : Prop := ∀ a b, [a, b] <+ l → a < b → c ≤ b

theorem noAsc_iff_bounded (l : List ℕ) (c : ℕ) :
    NoAsc l c ↔ ∀ a ∈ l, ∀ b ∈ l, [a, b] <+ l → a < b → c ≤ b := by
  constructor
  · intro h a _ b _ hs hab
    exact h a b hs hab
  · intro h a b hs hab
    exact h a (hs.subset (by simp)) b (hs.subset (by simp)) hs hab

instance (l : List ℕ) : DecidablePred (NoAsc l) := fun c =>
  decidable_of_iff _ (noAsc_iff_bounded l c).symm

/-- The least ascent top of `l`, or `l.length` if `l` has no ascent. -/
def cap (l : List ℕ) : ℕ := Nat.findGreatest (NoAsc l) l.length

theorem noAsc_mono {l : List ℕ} {c c' : ℕ} (h : NoAsc l c) (hc : c' ≤ c) : NoAsc l c' := by
  intro a b hs hab
  exact le_trans hc (h a b hs hab)

theorem noAsc_iff_le_cap {l : List ℕ} {c : ℕ} (hc : c ≤ l.length) : NoAsc l c ↔ c ≤ cap l := by
  unfold cap
  constructor
  · intro h
    exact Nat.le_findGreatest hc h
  · intro h
    have h0 : NoAsc l 0 := by
      intro _ _ _ _
      exact Nat.zero_le _
    exact noAsc_mono (Nat.findGreatest_spec (Nat.zero_le _) h0) h

theorem cap_le (l : List ℕ) : cap l ≤ l.length := Nat.findGreatest_le _

theorem cap_eq {l : List ℕ} {k : ℕ} (hk : k ≤ l.length)
    (h : ∀ c ≤ l.length, NoAsc l c ↔ c ≤ k) : cap l = k := by
  unfold cap
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hk, fun _ => (h k hk).mpr le_rfl, fun n hn hnl hP => ?_⟩
  have := (h n hnl).mp hP
  omega

theorem cap_pos {n : ℕ} {w : List ℕ} (hl : w.length = n + 1) : 1 ≤ cap w := by
  refine (noAsc_iff_le_cap (by omega)).mp ?_
  intro _ _ _ hab
  omega

theorem noAsc_concat {l : List ℕ} {z c : ℕ} :
    NoAsc (l ++ [z]) c ↔ NoAsc l c ∧ ∀ a ∈ l, a < z → c ≤ z := by
  constructor
  · intro h
    refine ⟨?_, fun a ha haz => h a z ?_ haz⟩
    · intro a b hs hab
      exact h a b (hs.trans (List.sublist_append_left l [z])) hab
    · simpa using (List.singleton_sublist.mpr ha).append (List.Sublist.refl [z])
  · rintro ⟨h1, h2⟩ a b hs hab
    rcases pair_concat hs with hs | ⟨ha, rfl⟩
    · exact h1 a b hs hab
    · exact h2 a ha hab

theorem noAsc_map {g : ℕ → ℕ} (hg : StrictMono g) {l : List ℕ} {c : ℕ} :
    NoAsc (l.map g) c ↔ ∀ a b, [a, b] <+ l → a < b → c ≤ g b := by
  constructor
  · intro h a b hs hab
    exact h (g a) (g b) (by simpa using hs.map g) (hg hab)
  · intro h a b hs hab
    obtain ⟨l', hl', he⟩ := List.sublist_map_iff.mp hs
    rcases l' with _ | ⟨a', _ | ⟨b', _ | ⟨c', l''⟩⟩⟩ <;> simp at he
    obtain ⟨rfl, rfl⟩ := he
    exact h a' b' hl' (hg.lt_iff_lt.mp hab)

/-! ## `123`-avoidance under appending and relabelling -/

theorem avoids123_concat {l : List ℕ} {z : ℕ} : Avoids123 (l ++ [z]) ↔ Avoids123 l ∧ NoAsc l z := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b c hs
      exact h a b c (hs.trans (List.sublist_append_left l [z]))
    intro a b hs hab
    by_contra hbz
    exact h a b z (by simpa using hs.append (List.Sublist.refl [z])) ⟨hab, by omega⟩
  · rintro ⟨h1, h2⟩ a b c hs ⟨hab, hbc⟩
    rcases triple_concat hs with hs1 | ⟨hs2, rfl⟩
    · exact h1 a b c hs1 ⟨hab, hbc⟩
    · have := h2 a b hs2 hab
      omega

theorem avoids123_map {g : ℕ → ℕ} (hg : StrictMono g) (l : List ℕ) :
    Avoids123 (l.map g) ↔ Avoids123 l := by
  constructor
  · intro h a b c hs hlt
    exact h (g a) (g b) (g c) (by simpa using hs.map g) ⟨hg hlt.1, hg hlt.2⟩
  · intro h a b c hs hlt
    obtain ⟨l', hl', he⟩ := List.sublist_map_iff.mp hs
    rcases l' with _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', l''⟩⟩⟩⟩ <;> simp at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact h a' b' c' hl' ⟨hg.lt_iff_lt.mp hlt.1, hg.lt_iff_lt.mp hlt.2⟩

/-! ## The Jacobi property under appending and relabelling -/

theorem rho_map {g : ℕ → ℕ} (hg : StrictMono g) (x : ℕ) (v : List ℕ) :
    (rho (g x) (v.map g)).length = (rho x v).length := by
  unfold rho
  rw [List.takeWhile_map, List.length_map]
  have : ((fun y => decide (g x < y)) ∘ g) = fun y => decide (x < y) := by
    funext y
    simp [hg.lt_iff_lt]
  rw [this]

theorem isJacobi_map {g : ℕ → ℕ} (hg : StrictMono g) : ∀ l : List ℕ,
    IsJacobi (l.map g) ↔ IsJacobi l
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, isJacobi_cons, isJacobi_cons, rho_map hg, isJacobi_map hg l]

theorem rho_append_of_all (x : ℕ) (m l : List ℕ) (hall : ∀ b ∈ l, x < b) :
    rho x (l ++ m) = l ++ rho x m := by
  unfold rho
  exact List.takeWhile_append_of_pos (by simpa using hall)

theorem rho_self_of_all (x : ℕ) (l : List ℕ) (hall : ∀ b ∈ l, x < b) : rho x l = l := by
  have := rho_append_of_all x [] l hall
  simpa [rho] using this

theorem rho_append_of_not (x : ℕ) (m : List ℕ) :
    ∀ l : List ℕ, (¬ ∀ b ∈ l, x < b) → rho x (l ++ m) = rho x l
  | [], h => absurd (fun b hb => by simp at hb) h
  | y :: l, h => by
    by_cases hy : x < y
    · have h' : ¬ ∀ b ∈ l, x < b := fun hl => h fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        exacts [hy, hl b hb]
      have ih := rho_append_of_not x m l h'
      unfold rho at ih ⊢
      simp [hy, ih]
    · unfold rho
      simp [hy]

theorem isJacobi_append {m : List ℕ} (hm : IsJacobi m) : ∀ l : List ℕ,
    (∀ u x w, l = u ++ x :: w → (∀ b ∈ w, x < b) → Even (rho x m).length) →
      (IsJacobi (l ++ m) ↔ IsJacobi l)
  | [], _ => by
    simp only [List.nil_append]
    exact ⟨fun _ => isJacobi_nil, fun _ => hm⟩
  | x :: l, h => by
    have ih := isJacobi_append hm l fun u y w hw hb => h (x :: u) y w (by simp [hw]) hb
    rw [List.cons_append, isJacobi_cons, isJacobi_cons, ih]
    by_cases hall : ∀ b ∈ l, x < b
    · have hE := h [] x l rfl hall
      rw [rho_append_of_all x m l hall, rho_self_of_all x l hall, List.length_append,
        Nat.even_add]
      simp only [hE, iff_true]
    · rw [rho_append_of_not x m l hall]

theorem isJacobi_append_right {m : List ℕ} : ∀ {l : List ℕ}, IsJacobi (l ++ m) → IsJacobi m
  | [], h => h
  | x :: l, h => by
    rw [List.cons_append, isJacobi_cons] at h
    exact isJacobi_append_right h.2

theorem isJacobi_single (z : ℕ) : IsJacobi [z] :=
  isJacobi_cons.mpr ⟨by simp [rho], isJacobi_nil⟩

theorem isJacobi_pair {x y : ℕ} (hxy : x < y) : IsJacobi [y, x] := by
  refine isJacobi_cons.mpr ⟨?_, isJacobi_single x⟩
  have : rho y [x] = [] := by simp [rho, show ¬ y < x by omega]
  rw [this]
  simp

/-- If `l` contains `0` and every ascent top of `l` is at least `y`, then no right-to-left
minimum of `l` other than `0` lies below `y`; so appending the descent `y x` keeps the parity
of every `ρ`. -/
theorem rlmin_cond {l : List ℕ} {x y : ℕ} (h0 : 0 ∈ l) (hxy : x < y) (hx : 0 < x)
    (hN : NoAsc l y) :
    ∀ u a w, l = u ++ a :: w → (∀ b ∈ w, a < b) → Even (rho a [y, x]).length := by
  intro u a w hl hw
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h1 : rho 0 [y, x] = [y, x] := by
      simp [rho, hx, show 0 < y by omega]
    rw [h1]
    simp
  · have h0u : 0 ∈ u := by
      rw [hl, List.mem_append, List.mem_cons] at h0
      rcases h0 with h0 | h0 | h0
      · exact h0
      · omega
      · have := hw 0 h0
        omega
    have ha_mem : a ∈ a :: w := List.mem_cons.mpr (Or.inl rfl)
    have hs : [0, a] <+ l := by
      rw [hl]
      simpa using (List.singleton_sublist.mpr h0u).append (List.singleton_sublist.mpr ha_mem)
    have := hN 0 a hs ha
    have h1 : rho a [y, x] = [] := by
      simp [rho, show ¬ a < y by omega]
    rw [h1]
    simp

/-! ## Appending the minimum -/

theorem J_app_zero {τ : List ℕ} :
    (IsJacobi (app τ 0) ∧ Avoids123 (app τ 0)) ↔ (IsJacobi τ ∧ Avoids123 τ) := by
  have hg := shift_strictMono 0
  rw [app, avoids123_concat, avoids123_map hg,
    isJacobi_append (isJacobi_single 0) (τ.map (shift 0))
      (fun u a w _ _ => by simp [rho]),
    isJacobi_map hg]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    intro _ _ _ _
    exact Nat.zero_le _

theorem cap_app_zero {n : ℕ} {τ : List ℕ} (h : PL n τ) : cap (app τ 0) = cap τ + 1 := by
  have hlen : (app τ 0).length = n + 1 := (pl_app h (Nat.zero_le n)).2.1
  have hτ : τ.length = n := h.2.1
  have hc := cap_le τ
  apply cap_eq (by omega)
  intro c hcl
  rw [app, noAsc_concat, noAsc_map (shift_strictMono 0)]
  constructor
  · rintro ⟨h1, -⟩
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · omega
    · have h2 : NoAsc τ (c - 1) := by
        intro a b hs hab
        have := h1 a b hs hab
        rw [shift_zero] at this
        omega
      have := (noAsc_iff_le_cap (by omega)).mp h2
      omega
  · intro hc'
    have hN : NoAsc τ (cap τ) := (noAsc_iff_le_cap (by omega)).mpr le_rfl
    refine ⟨fun a b hs hab => ?_, fun a _ ha => absurd ha (Nat.not_lt_zero a)⟩
    have := hN a b hs hab
    rw [shift_zero]
    omega

/-! ## Appending a descent `y x` with `x ≥ 1` -/

theorem app_app_eq (τ : List ℕ) (x y : ℕ) :
    app (app τ y) x = τ.map (shift x ∘ shift y) ++ [shift x y, x] := by
  simp [app]

theorem shift2_ge {x y b : ℕ} (h : x ≤ y) : y + 1 ≤ (shift x ∘ shift y) b ↔ y ≤ b := by
  simp only [Function.comp_apply]
  unfold shift
  split_ifs <;> omega

theorem shift2_zero {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) : (shift x ∘ shift y) 0 = 0 := by
  simp only [Function.comp_apply]
  unfold shift
  split_ifs <;> omega

theorem noAsc_l {n : ℕ} {τ : List ℕ} {x y : ℕ} (h : PL n τ) (hxy : x ≤ y) (hy : y ≤ n) :
    NoAsc (τ.map (shift x ∘ shift y)) (y + 1) ↔ y ≤ cap τ := by
  have hτ : τ.length = n := h.2.1
  rw [noAsc_map ((shift_strictMono x).comp (shift_strictMono y)),
    ← noAsc_iff_le_cap (by omega)]
  constructor
  · intro H a b hs hab
    exact (shift2_ge hxy).mp (H a b hs hab)
  · intro H a b hs hab
    exact (shift2_ge hxy).mpr (H a b hs hab)

theorem zero_mem_l {n : ℕ} {τ : List ℕ} {x y : ℕ} (h : PL n τ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ n) : 0 ∈ τ.map (shift x ∘ shift y) :=
  List.mem_map.mpr ⟨0, pl_mem h (by omega), shift2_zero hx (by omega)⟩

theorem J_app2 {n : ℕ} {τ : List ℕ} {x y : ℕ} (h : PL n τ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ n) :
    (IsJacobi (app (app τ y) x) ∧ Avoids123 (app (app τ y) x)) ↔
      ((IsJacobi τ ∧ Avoids123 τ) ∧ y ≤ cap τ) := by
  have hg : StrictMono (shift x ∘ shift y) := (shift_strictMono x).comp (shift_strictMono y)
  have hform : app (app τ y) x = τ.map (shift x ∘ shift y) ++ [y + 1, x] := by
    rw [app_app_eq, shift_of_le hxy]
  have hform' : app (app τ y) x = (τ.map (shift x ∘ shift y) ++ [y + 1]) ++ [x] := by
    rw [hform, List.append_assoc]
    rfl
  have h0 := zero_mem_l h hx hxy hy
  have hNA := noAsc_l h hxy hy
  have hJ : NoAsc (τ.map (shift x ∘ shift y)) (y + 1) →
      (IsJacobi (τ.map (shift x ∘ shift y) ++ [y + 1, x]) ↔ IsJacobi τ) := fun hN => by
    rw [isJacobi_append (isJacobi_pair (by omega)) _
      (rlmin_cond h0 (by omega) (by omega) hN), isJacobi_map hg]
  have hA : Avoids123 ((τ.map (shift x ∘ shift y) ++ [y + 1]) ++ [x]) ↔
      Avoids123 τ ∧ NoAsc (τ.map (shift x ∘ shift y)) (y + 1) := by
    rw [avoids123_concat, avoids123_concat, noAsc_concat, avoids123_map hg]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, noAsc_mono h2 (by omega), fun _ _ _ => by omega⟩
  constructor
  · rintro ⟨hj, ha⟩
    rw [hform'] at ha
    obtain ⟨ha1, hN⟩ := hA.mp ha
    rw [hform, hJ hN] at hj
    exact ⟨⟨hj, ha1⟩, hNA.mp hN⟩
  · rintro ⟨⟨hj, ha⟩, hc⟩
    have hN := hNA.mpr hc
    refine ⟨?_, ?_⟩
    · rw [hform, hJ hN]
      exact hj
    · rw [hform']
      exact hA.mpr ⟨ha, hN⟩

theorem cap_app2 {n : ℕ} {τ : List ℕ} {x y : ℕ} (h : PL n τ) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ n) (hc : y ≤ cap τ) : cap (app (app τ y) x) = x := by
  have hform' : app (app τ y) x = (τ.map (shift x ∘ shift y) ++ [y + 1]) ++ [x] := by
    rw [app_app_eq, shift_of_le hxy, List.append_assoc]
    rfl
  have h0 := zero_mem_l h hx hxy hy
  have hN := (noAsc_l h hxy hy).mpr hc
  have hlen : (app (app τ y) x).length = n + 2 := (pl_app (pl_app h hy) (by omega)).2.1
  apply cap_eq (by omega)
  intro c _
  rw [hform', noAsc_concat, noAsc_concat]
  constructor
  · rintro ⟨-, h2⟩
    exact h2 0 (List.mem_append_left _ h0) (by omega)
  · intro hcx
    exact ⟨⟨noAsc_mono hN (by omega), fun _ _ _ => by omega⟩, fun _ _ _ => hcx⟩

/-! ## Decomposing words of `J_n(123)` by their last letters -/

theorem jl_zero : Jl 0 = {[]} := by
  ext w
  rw [mem_Jl, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨-, hlen, -⟩, -⟩
    exact List.eq_nil_of_length_eq_zero hlen
  · rintro rfl
    refine ⟨⟨List.nodup_nil, rfl, by simp⟩, isJacobi_nil, ?_⟩
    intro a b c h
    simp at h

theorem jl_app_zero {n : ℕ} {τ : List ℕ} : app τ 0 ∈ Jl (n + 1) ↔ τ ∈ Jl n := by
  constructor
  · intro h
    obtain ⟨hp, hJ⟩ := mem_Jl.mp h
    obtain ⟨τ', v, hp', -, he⟩ := pl_decomp hp
    obtain ⟨rfl, rfl⟩ := app_inj he
    exact mem_Jl.mpr ⟨hp', J_app_zero.mp hJ⟩
  · intro h
    obtain ⟨hp, hJ⟩ := mem_Jl.mp h
    exact mem_Jl.mpr ⟨pl_app hp (Nat.zero_le _), J_app_zero.mpr hJ⟩

theorem last_jl_one {w : List ℕ} (hw : w ∈ Jl 1) : w.getLast? = some 0 := by
  obtain ⟨τ, v, -, hv, rfl⟩ := pl_decomp (mem_Jl.mp hw).1
  have : v = 0 := by omega
  subst this
  simp [app]

theorem decomp2 {k : ℕ} {w : List ℕ} {x : ℕ} (hw : w ∈ Jl (k + 2)) (hl : w.getLast? = some x)
    (hx : x ≠ 0) :
    ∃ τ y, τ ∈ Jl k ∧ x ≤ y ∧ y ≤ cap τ ∧ y < k + 1 ∧ w = app (app τ y) x := by
  obtain ⟨hp, hj, ha⟩ := mem_Jl.mp hw
  obtain ⟨w1, v, hp1, hv, rfl⟩ := pl_decomp hp
  have hvx : v = x := by simpa [app] using hl
  subst hvx
  obtain ⟨τ, y, hpτ, hy, rfl⟩ := pl_decomp hp1
  have hxy : v ≤ y := by
    by_contra hlt'
    have hlt : y < v := by omega
    have hs : shift v y = y := by
      unfold shift
      rw [if_pos hlt]
    rw [app_app_eq, hs] at hj
    have h2 := isJacobi_append_right hj
    rw [isJacobi_cons] at h2
    have : rho y [v] = [v] := by simp [rho, hlt]
    rw [this] at h2
    exact absurd h2.1 (by simp)
  have hJ := (J_app2 hpτ (by omega) hxy (by omega)).mp ⟨hj, ha⟩
  exact ⟨τ, y, mem_Jl.mpr ⟨hpτ, hJ.1⟩, hxy, hJ.2, by omega, rfl⟩

theorem cap_eq_last {k : ℕ} {w : List ℕ} {x : ℕ} (hw : w ∈ Jl (k + 2))
    (hl : w.getLast? = some x) (hx : x ≠ 0) : cap w = x := by
  obtain ⟨τ, y, hτ, hxy, hc, hy, rfl⟩ := decomp2 hw hl hx
  exact cap_app2 (mem_Jl.mp hτ).1 (by omega) hxy (by omega) hc

theorem card_last_zero (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    ((Jl (n + 1)).filter fun w => w.getLast? = some 0 ∧ P w).card =
      ((Jl n).filter fun τ => P (app τ 0)).card := by
  symm
  apply Finset.card_bij (fun τ _ => app τ 0)
  · intro τ hτ
    simp only [Finset.mem_filter] at hτ ⊢
    exact ⟨jl_app_zero.mpr hτ.1, by simp [app], hτ.2⟩
  · intro τ₁ _ τ₂ _ h
    exact (app_inj h).1
  · intro w hw
    simp only [Finset.mem_filter] at hw
    obtain ⟨hwJ, hl, hP⟩ := hw
    obtain ⟨τ, v, -, -, rfl⟩ := pl_decomp (mem_Jl.mp hwJ).1
    have : v = 0 := by simpa [app] using hl
    subst this
    exact ⟨τ, Finset.mem_filter.mpr ⟨jl_app_zero.mp hwJ, hP⟩, rfl⟩

theorem card_last_pos (k x : ℕ) (hx : 1 ≤ x) :
    ((Jl (k + 2)).filter fun w => w.getLast? = some x).card =
      (((Jl k) ×ˢ Finset.range (k + 1)).filter fun p => x ≤ p.2 ∧ p.2 ≤ cap p.1).card := by
  symm
  apply Finset.card_bij (fun p _ => app (app p.1 p.2) x)
  · rintro ⟨τ, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    obtain ⟨⟨hτ, hy⟩, hxy, hc⟩ := hp
    obtain ⟨hpτ, hJ⟩ := mem_Jl.mp hτ
    exact ⟨mem_Jl.mpr ⟨pl_app (pl_app hpτ (by omega)) (by omega),
      (J_app2 hpτ hx hxy (by omega)).mpr ⟨hJ, hc⟩⟩, by simp [app]⟩
  · rintro ⟨τ₁, y₁⟩ _ ⟨τ₂, y₂⟩ _ h
    have h' : app (app τ₁ y₁) x = app (app τ₂ y₂) x := h
    obtain ⟨h1, -⟩ := app_inj h'
    obtain ⟨rfl, rfl⟩ := app_inj h1
    rfl
  · intro w hw
    simp only [Finset.mem_filter] at hw
    obtain ⟨τ, y, hτ, hxy, hc, hy, rfl⟩ := decomp2 hw.1 hw.2 (by omega)
    refine ⟨(τ, y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hτ, hy⟩, hxy, hc⟩

/-! ## Counting by `cap` -/

/-- `N n c = #{w ∈ J_n(123) : cap w = c}`. -/
noncomputable def Ncnt (n c : ℕ) : ℕ := ((Jl n).filter fun w => cap w = c).card

/-- `T n e = #{w ∈ J_n(123) : cap w ≥ e}`. -/
noncomputable def Tcnt (n e : ℕ) : ℕ := ((Jl n).filter fun w => e ≤ cap w).card

/-- `V n d = ∑_{d ≤ e ≤ n} T n e`. -/
noncomputable def Vcnt (n d : ℕ) : ℕ := ∑ e ∈ Finset.Ico d (n + 1), Tcnt n e

theorem prod_count (k x : ℕ) :
    (((Jl k) ×ˢ Finset.range (k + 1)).filter fun p => x ≤ p.2 ∧ p.2 ≤ cap p.1).card =
      Vcnt k x := by
  rw [Finset.card_filter, Finset.sum_product_right]
  have hin : ∀ y ∈ Finset.range (k + 1),
      (∑ τ ∈ Jl k, if x ≤ (τ, y).2 ∧ (τ, y).2 ≤ cap (τ, y).1 then 1 else 0) =
        if x ≤ y then Tcnt k y else 0 := by
    intro y _
    by_cases hxy : x ≤ y
    · rw [if_pos hxy, Tcnt, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro τ _
      simp [hxy]
    · simp [hxy]
  rw [Finset.sum_congr rfl hin, ← Finset.sum_filter, Vcnt]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem N_zero (c : ℕ) : Ncnt 0 c = if c = 0 then 1 else 0 := by
  have hcap : cap [] = 0 := Nat.le_zero.mp (cap_le [])
  unfold Ncnt
  rw [jl_zero, Finset.filter_singleton, hcap]
  by_cases hc : c = 0
  · subst hc
    simp
  · simp [hc, Ne.symm hc]

theorem N_succ_zero (n : ℕ) : Ncnt (n + 1) 0 = 0 := by
  unfold Ncnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw h
  have := cap_pos (mem_Jl.mp hw).1.2.1
  omega

theorem N_rec (n c : ℕ) : Ncnt (n + 1) (c + 1) = Ncnt n c +
    ((Jl (n + 1)).filter fun w => cap w = c + 1 ∧ ¬ w.getLast? = some 0).card := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Jl (n + 1)).filter fun w => cap w = c + 1) (fun w => w.getLast? = some 0)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have h2 : ((Jl (n + 1)).filter fun w => cap w = c + 1 ∧ w.getLast? = some 0).card =
      Ncnt n c := by
    rw [card_filter_congr' (q := fun w => w.getLast? = some 0 ∧ cap w = c + 1)
      (fun w _ => and_comm), card_last_zero n (fun w => cap w = c + 1)]
    exact card_filter_congr' fun τ hτ => by rw [cap_app_zero (mem_Jl.mp hτ).1]; omega
  rw [Ncnt, ← h1, h2]

theorem R_zero (c : ℕ) :
    ((Jl 1).filter fun w => cap w = c + 1 ∧ ¬ w.getLast? = some 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw ⟨_, h⟩
  exact h (last_jl_one hw)

theorem R_succ (k c : ℕ) :
    ((Jl (k + 2)).filter fun w => cap w = c + 1 ∧ ¬ w.getLast? = some 0).card =
      Vcnt k (c + 1) := by
  rw [card_filter_congr' (q := fun w => w.getLast? = some (c + 1)) ?_,
    card_last_pos k (c + 1) (by omega), prod_count]
  intro w hw
  have hne : w ≠ [] := by
    intro h0
    have := (mem_Jl.mp hw).1.2.1
    rw [h0] at this
    simp at this
  obtain ⟨x, hx⟩ : ∃ x, w.getLast? = some x := ⟨w.getLast hne, List.getLast?_eq_some_getLast hne⟩
  constructor
  · rintro ⟨hc, hne0⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hne0 hx
    rw [hx, ← cap_eq_last hw hx hx0, hc]
  · intro h
    exact ⟨cap_eq_last hw h (by omega), by rw [h]; simp⟩

theorem sum_N (n : ℕ) : ∑ c ∈ Finset.range (n + 1), Ncnt n c = j n := by
  rw [← card_Jl, Finset.card_eq_sum_card_fiberwise (f := cap) (t := Finset.range (n + 1))]
  · rfl
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_range] at hw ⊢
    have := cap_le w
    have := (mem_Jl.mp hw).1.2.1
    omega

theorem T_eq (n e : ℕ) : Tcnt n e = ∑ L ∈ Finset.Ico e (n + 1), Ncnt n L := by
  rw [Tcnt, Finset.card_eq_sum_card_fiberwise (f := cap) (t := Finset.Ico e (n + 1))]
  · apply Finset.sum_congr rfl
    intro L hL
    rw [Finset.mem_Ico] at hL
    rw [Finset.filter_filter, Ncnt]
    exact card_filter_congr' fun w _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hw ⊢
    have := cap_le w
    have := (mem_Jl.mp hw.1).1.2.1
    omega

/-! ## Counts of the last letter -/

theorem a_conv (n ℓ : ℕ) :
    a n ℓ = ((Jl n).filter fun w => w.getLast? = some (ℓ - 1) ∧ 1 ≤ ℓ).card := by
  unfold a
  exact card_filter_conv _ _ fun σ => last_conv σ ℓ

theorem a_zero (ℓ : ℕ) : a 0 ℓ = 0 := by
  rw [a_conv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw ⟨h1, _⟩
  rw [jl_zero, Finset.mem_singleton] at hw
  subst hw
  simp at h1

theorem a_succ_one (n : ℕ) : a (n + 1) 1 = j n := by
  rw [a_conv, card_filter_congr' (q := fun w => w.getLast? = some 0 ∧ True) (fun w _ => by simp),
    card_last_zero n (fun _ => True), Finset.filter_true_of_mem (fun _ _ => trivial), card_Jl]

theorem a_one (x : ℕ) (hx : 1 ≤ x) : a 1 (x + 1) = 0 := by
  rw [a_conv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw ⟨h1, _⟩
  rw [last_jl_one hw] at h1
  simp only [Option.some.injEq, Nat.add_sub_cancel] at h1
  omega

theorem a_two_plus (k x : ℕ) (hx : 1 ≤ x) : a (k + 2) (x + 1) = Vcnt k x := by
  rw [a_conv, card_filter_congr' (q := fun w => w.getLast? = some x) (fun w _ => by simp),
    card_last_pos k x hx, prod_count]

/-! ## Generating functions -/

theorem j_zero : j 0 = 1 := by
  rw [← card_Jl, jl_zero, Finset.card_singleton]

theorem F_const : constantCoeff F = 1 := by
  rw [F, constantCoeff_mk, j_zero, Nat.cast_one]

/-- The inverse of `F` in `ℤ⟦X⟧`. -/
noncomputable def G : PowerSeries ℤ := PowerSeries.invOfUnit F 1

/-- `q = 1 - F⁻¹`. -/
noncomputable def q : PowerSeries ℤ := 1 - G

/-- The defect of the equation `q = X + X² q F²`. -/
noncomputable def Eser : PowerSeries ℤ := q - X - X ^ 2 * (q * F ^ 2)

theorem Eser_def : Eser = q - X - X ^ 2 * (q * F ^ 2) := rfl

theorem hFG : F * G = 1 := mul_invOfUnit F 1 (by rw [F_const, Units.val_one])

theorem G_const : constantCoeff G = 1 := by
  have h := congrArg constantCoeff hFG
  rw [map_mul, map_one, F_const, one_mul] at h
  exact h

theorem hq0 : constantCoeff q = 0 := by
  rw [q, map_sub, map_one, G_const, sub_self]

theorem hq_mul : q * F = F - 1 := by
  rw [q]
  linear_combination (-1 : PowerSeries ℤ) * hFG

theorem coeff_q_pow_mul {d n : ℕ} (h : n < d) (Y : PowerSeries ℤ) :
    coeff n (q ^ d * Y) = 0 := by
  obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.mpr hq0
  rw [hr, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

/-- Truncated geometric series: `q^d S F = ∑_{d ≤ e ≤ n} q^e S + O(X^{n+1})`. -/
theorem TL (S : PowerSeries ℤ) (n : ℕ) : ∀ k d, n + 1 ≤ d + k →
    coeff n (q ^ d * S * F) = ∑ e ∈ Finset.Ico d (n + 1), coeff n (q ^ e * S) := by
  intro k
  induction k with
  | zero =>
    intro d hd
    rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, mul_assoc,
      coeff_q_pow_mul (by omega)]
  | succ k ih =>
    intro d hd
    by_cases hdn : n + 1 ≤ d
    · rw [Finset.Ico_eq_empty_of_le hdn, Finset.sum_empty, mul_assoc,
        coeff_q_pow_mul (by omega)]
    · have hsplit : q ^ d * S * F = q ^ d * S + q ^ (d + 1) * S * F := by
        linear_combination (-(q ^ d * S)) * hq_mul
      rw [hsplit, map_add, ih (d + 1) (by omega),
        Finset.sum_eq_sum_Ico_succ_bot (show d < n + 1 by omega)]

theorem T_coeff {n : ℕ} (hN : ∀ L, (Ncnt n L : ℤ) = coeff n (q ^ L)) (e : ℕ) :
    (Tcnt n e : ℤ) = coeff n (q ^ e * F) := by
  rw [T_eq, Nat.cast_sum]
  have := TL 1 n (n + 1) e (by omega)
  simp only [mul_one] at this
  rw [this]
  exact Finset.sum_congr rfl fun L _ => hN L

theorem V_coeff {n : ℕ} (hN : ∀ L, (Ncnt n L : ℤ) = coeff n (q ^ L)) (d : ℕ) :
    (Vcnt n d : ℤ) = coeff n (q ^ d * F ^ 2) := by
  rw [Vcnt, Nat.cast_sum, Finset.sum_congr rfl fun e _ => T_coeff hN e]
  have := TL F n (n + 1) d (by omega)
  rw [show q ^ d * F ^ 2 = q ^ d * F * F by ring, this]

/-- The coefficient of `q` is forced by the total count `j n`. -/
theorem auto {n : ℕ} (hn : 1 ≤ n) (h : ∀ c, c ≠ 1 → (Ncnt n c : ℤ) = coeff n (q ^ c)) :
    (Ncnt n 1 : ℤ) = coeff n (q ^ 1) := by
  have hsum : ∑ c ∈ Finset.range (n + 1), ((Ncnt n c : ℤ) - coeff n (q ^ c)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ c ∈ Finset.range (n + 1), (Ncnt n c : ℤ) = (j n : ℤ) := by
      rw [← Nat.cast_sum, sum_N]
    have h2 := TL 1 n (n + 1) 0 (by omega)
    simp only [pow_zero, one_mul, mul_one, ← Finset.range_eq_Ico, F, coeff_mk] at h2
    rw [h1, ← h2, sub_self]
  rw [Finset.sum_eq_single 1 (fun c _ hc => by rw [h c hc, sub_self])
    (fun h1 => absurd (Finset.mem_range.mpr (by omega)) h1)] at hsum
  linarith

theorem main (n : ℕ) : (∀ c, (Ncnt n c : ℤ) = coeff n (q ^ c)) ∧ coeff n Eser = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · refine ⟨fun c => ?_, ?_⟩
      · rcases c with _ | c
        · simp [N_zero]
        · simp [N_zero, coeff_zero_eq_constantCoeff_apply, hq0]
      · simp [Eser_def, coeff_zero_eq_constantCoeff_apply, hq0]
    · have hN : ∀ c, c ≠ 1 → (Ncnt 1 c : ℤ) = coeff 1 (q ^ c) := by
        intro c hc
        rcases c with _ | _ | c
        · rw [N_succ_zero]
          simp
        · exact absurd rfl hc
        · rw [N_rec 0 (c + 1), R_zero, N_zero, if_neg (by omega),
            show q ^ (c + 1 + 1) = q ^ (c + 1 + 1) * 1 by ring, coeff_q_pow_mul (by omega)]
          simp
      have hN1 := auto le_rfl hN
      have h11 : (Ncnt 1 1 : ℤ) = 1 := by
        rw [N_rec 0 0, R_zero, N_zero]
        simp
      refine ⟨fun c => ?_, ?_⟩
      · by_cases hc : c = 1
        · subst hc
          exact hN1
        · exact hN c hc
      · rw [pow_one] at hN1
        rw [Eser_def, map_sub, map_sub, coeff_X, if_pos rfl, coeff_X_pow_mul',
          if_neg (by omega), ← hN1, h11]
        simp
    · obtain ⟨hNk, -⟩ := ih k (by omega)
      obtain ⟨hNk1, -⟩ := ih (k + 1) (by omega)
      have hlow : X ^ (k + 2) ∣ Eser := PowerSeries.X_pow_dvd_iff.mpr fun m hm => (ih m hm).2
      obtain ⟨E', hE'⟩ := hlow
      obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.mpr hq0
      have hN : ∀ c, c ≠ 1 → (Ncnt (k + 2) c : ℤ) = coeff (k + 2) (q ^ c) := by
        intro c hc
        rcases c with _ | _ | c
        · rw [N_succ_zero]
          simp
        · exact absurd rfl hc
        · have hid : q ^ (c + 2) = X ^ 1 * q ^ (c + 1) + X ^ 2 * (q ^ (c + 2) * F ^ 2) +
              X ^ (k + 3) * (r * q ^ c * E') := by
            linear_combination (-(q ^ (c + 1))) * Eser_def + (q ^ c * Eser) * hr +
              (q ^ c * X * r) * hE'
          have h2 := congrArg (coeff (k + 2)) hid
          rw [map_add, map_add, coeff_X_pow_mul (q ^ (c + 1)) 1 (k + 1),
            coeff_X_pow_mul _ 2 k, coeff_X_pow_mul', if_neg (by omega), add_zero] at h2
          rw [N_rec (k + 1) (c + 1), R_succ k (c + 1), Nat.cast_add, hNk1, V_coeff hNk]
          exact h2.symm
      have hN1 := auto (by omega) hN
      refine ⟨fun c => ?_, ?_⟩
      · by_cases hc : c = 1
        · subst hc
          exact hN1
        · exact hN c hc
      · have h2 : (Ncnt (k + 2) 1 : ℤ) = coeff k (q ^ 1 * F ^ 2) := by
          rw [N_rec (k + 1) 0, R_succ k 0, N_succ_zero, Nat.cast_add, Nat.cast_zero, zero_add,
            V_coeff hNk]
        rw [pow_one] at hN1 h2
        rw [Eser_def, map_sub, map_sub, coeff_X, if_neg (by omega), coeff_X_pow_mul _ 2 k,
          ← hN1, ← h2]
        simp

theorem N_coeff (n c : ℕ) : (Ncnt n c : ℤ) = coeff n (q ^ c) := (main n).1 c

theorem Eser_eq_zero : Eser = 0 := PowerSeries.ext fun n => by rw [(main n).2, map_zero]

theorem q_eq : q - X - X ^ 2 * (q * F ^ 2) = 0 := Eser_eq_zero

theorem A_eq (m : ℕ) : A (m + 2) = X ^ 2 * (q ^ (m + 1) * F ^ 2) := by
  ext n
  rcases n with _ | _ | k
  · rw [A, coeff_mk, a_zero, coeff_X_pow_mul', if_neg (by omega), Nat.cast_zero]
  · rw [A, coeff_mk, coeff_X_pow_mul', if_neg (by omega), a_one (m + 1) (by omega),
      Nat.cast_zero]
  · rw [A, coeff_mk, coeff_X_pow_mul _ 2 k, a_two_plus k (m + 1) (by omega),
      V_coeff fun L => N_coeff k L]

/-! ## Main theorems -/

/-- `F = ∑ j_n(123) xⁿ` satisfies `(1 - x² F²)(F - 1) = x F`. -/
theorem F_functional_eq : (1 - X ^ 2 * F ^ 2) * (F - 1) = X * F := by
  linear_combination F * q_eq - (1 - X ^ 2 * F ^ 2) * hq_mul

/-- Equivalent form: `F = 1 + x F + x² F² (F - 1)`. -/
theorem F_eq : F = 1 + X * F + X ^ 2 * F ^ 2 * (F - 1) := by
  linear_combination F_functional_eq

/-- `a(n, 1) = j_{n-1}(123)` for `n ≥ 1`. -/
theorem a_last_one (n : ℕ) (hn : 1 ≤ n) : a n 1 = j (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_succ_one, Nat.add_sub_cancel]

/-- For `ℓ ≥ 2`, `A_ℓ · F^(ℓ-2) = x² F (F - 1)^(ℓ-1)`. -/
theorem A_ell_gf (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    A ℓ * F ^ (ℓ - 2) = X ^ 2 * F * (F - 1) ^ (ℓ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  rw [A_eq m, show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega, ← hq_mul]
  ring

/-- For `ℓ ≥ 2`, `A_ℓ = x² F² (1 - F⁻¹)^(ℓ-1)`, i.e. `x² F^(3-ℓ) (F - 1)^(ℓ-1)`. -/
theorem A_ell_closed (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    A ℓ = X ^ 2 * F ^ 2 * (1 - PowerSeries.invOfUnit F 1) ^ (ℓ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  rw [A_eq m, show m + 2 - 1 = m + 1 by omega]
  show X ^ 2 * (q ^ (m + 1) * F ^ 2) = X ^ 2 * F ^ 2 * q ^ (m + 1)
  ring

end Jacobi123LastLetter
