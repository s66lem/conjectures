import Mathlib.Tactic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Joseph–Propp–Roby Conjecture 3.19: whirling noncrossing restricted growth words

M. Joseph, J. Propp, T. Roby, *Whirling injections, surjections, and other functions between
finite sets*, Discrete Math. Theor. Comput. Sci. 27:3 (2025), arXiv:1711.02411v6, §3.3.

## Conventions
Positions are `0, …, n-1` (paper position `p` is our position `p - 1`) and labels are
`0, 1, 2, …` (paper label `c` is our label `c - 1`). So the paper's `f(2) = 1` is `f ⟨1, _⟩ = 0`
and the paper's `f(n) = 1` is `f ⟨n - 1, _⟩ = 0`.

* `IsRG f` is Proposition 3.3: label `c + 1` occurs only after an occurrence of label `c`.
  It forces `f 0 = 0` (`IsRG.apply_zero`).
* `IsNoncrossing f` is Proposition 3.15: there is no `u < v < w < z` with
  `f u = f w ≠ f v = f z`.
* `RGnc n` (codomain `[n]`) and `RGncK n k` (codomain `[k]`, surjective, i.e. exactly `k` blocks)
  are both instances of `Fam n K S`; see `mem_RGnc` and `mem_RGncK`.
* `whirlAt F K i f` is Definition 2.3: add `1` modulo `K` to `f i` until the word lies in `F`
  again (`K = n` for `RGnc n`, `K = k` for `RGncK n k`, as stated after Proposition 3.3).
* For `σ : Equiv.Perm (Fin (n - 1))`, `whirl F K σ` whirls positions `σ 0 + 1, σ 1 + 1, …,
  σ (n - 2) + 1` in this order. This is the paper's `w_σ = w_{σ(n)} ∘ ⋯ ∘ w_{σ(2)}` for the
  permutation `p ↦ σ (p - 2) + 2` of `{2, …, n}`.

## Main results
* `key_lemma_iff`: whirling position `i ≥ 1` turns "`i` is in the block of `i - 1` or alone"
  before the whirl into "`i` is in the block of `i + 1` or alone" after it (position `n` read as
  `0`), on every `Fam n K S`. The block count changes by the change of the "alone" flag
  (`blocks_whirlAt`).
* `joseph_propp_roby_conjecture_3_19_rgnc`, `joseph_propp_roby_conjecture_3_19_rgnck`: on every
  periodic trajectory of `w_σ`, for every order `σ`, the number of words with `f(2) = 1` equals
  the number with `f(n) = 1`. The `_orbit` versions state it for the orbit as a set of words.
* `whirlAt_bijective_*`, `whirl_bijective_*`: the whirling maps are bijections.

## Proof idea
For a round of whirls, the potential `Φ_s(h) = #blocks(h) + Σ_j α_j(s) [h j = h (j+1)]`, with
`α_j(s) ∈ {0, 1}` recording which bond carries the token after `s` steps, is invariant
(`Phi_step`). Over a whole round it changes by `[f(n) = 1] - [f(2) = 1]` (`Phi_boundary`), and
the sum over a periodic trajectory telescopes to `0`.
-/

namespace JosephProppRobyRGnc

open Finset Function

variable {n : ℕ}

/-! ## Words, families and whirling -/

/-- A word of length `n`; labels are natural numbers starting at `0`. -/
abbrev Word (n : ℕ) := Fin n → ℕ

/-- Restricted growth (Proposition 3.3): label `c + 1` at `p` needs label `c` strictly before
`p`. -/
def IsRG (f : Word n) : Prop := ∀ p : Fin n, ∀ c : ℕ, f p = c + 1 → ∃ q, q < p ∧ f q = c

/-- Noncrossing (Proposition 3.15): no subsequence `a b a b` with `a ≠ b`. -/
def IsNoncrossing (f : Word n) : Prop :=
  ∀ u v w z : Fin n, u < v → v < w → w < z → f u = f w → f v = f z → f u = f v

/-- Noncrossing RG-words with codomain `[K]`; if `S` holds they are also onto `[K]`. -/
def Fam (n K : ℕ) (S : Prop) : Set (Word n) :=
  {f | IsRG f ∧ IsNoncrossing f ∧ (∀ p, f p < K) ∧ (S → ∀ c < K, ∃ p, f p = c)}

/-- `RGnc(n)`: noncrossing RG-words of length `n`, codomain `[n]`. -/
def RGnc (n : ℕ) : Set (Word n) := Fam n n False

/-- `RGnc(n, k)`: noncrossing RG-words with exactly `k` blocks, i.e. onto the codomain `[k]`. -/
def RGncK (n k : ℕ) : Set (Word n) := Fam n k True

theorem mem_Fam {K : ℕ} {S : Prop} {f : Word n} :
    f ∈ Fam n K S ↔
      IsRG f ∧ IsNoncrossing f ∧ (∀ p, f p < K) ∧ (S → ∀ c < K, ∃ p, f p = c) := Iff.rfl

theorem mem_RGnc {f : Word n} : f ∈ RGnc n ↔ IsRG f ∧ IsNoncrossing f ∧ ∀ p, f p < n := by
  simp [RGnc, Fam]

theorem mem_RGncK {k : ℕ} {f : Word n} :
    f ∈ RGncK n k ↔ IsRG f ∧ IsNoncrossing f ∧ (∀ p, f p < k) ∧ ∀ c < k, ∃ p, f p = c := by
  simp [RGncK, Fam]

/-- Whirling at `i` (Definition 2.3): the least `s ≥ 1` such that adding `s` modulo `K` to `f i`
gives a word of `F`. If there is none, `f` is returned (this never happens for `f ∈ F`). -/
noncomputable def whirlAt (F : Set (Word n)) (K : ℕ) (i : Fin n) (f : Word n) : Word n :=
  @dite _ (∃ s, 0 < s ∧ update f i ((f i + s) % K) ∈ F) (Classical.propDecidable _)
    (fun h => update f i ((f i + @Nat.find _ (Classical.decPred _) h) % K)) (fun _ => f)

/-- Position `j + 1`. -/
def lift (j : Fin (n - 1)) : Fin n := ⟨j.val + 1, by have := j.isLt; omega⟩

/-- The word after the first `s` whirls of a round in the order `σ`. -/
noncomputable def roundPrefix (F : Set (Word n)) (K : ℕ) (σ : Equiv.Perm (Fin (n - 1)))
    (f : Word n) : ℕ → Word n
  | 0 => f
  | s + 1 => if h : s < n - 1 then whirlAt F K (lift (σ ⟨s, h⟩)) (roundPrefix F K σ f s)
      else roundPrefix F K σ f s

/-- `w_σ`: whirl positions `σ 0 + 1, …, σ (n - 2) + 1` in this order. -/
noncomputable def whirl (F : Set (Word n)) (K : ℕ) (σ : Equiv.Perm (Fin (n - 1)))
    (f : Word n) : Word n :=
  roundPrefix F K σ f (n - 1)

theorem roundPrefix_succ (F : Set (Word n)) (K : ℕ) (σ : Equiv.Perm (Fin (n - 1)))
    (f : Word n) (s : ℕ) :
    roundPrefix F K σ f (s + 1) = if h : s < n - 1 then
      whirlAt F K (lift (σ ⟨s, h⟩)) (roundPrefix F K σ f s) else roundPrefix F K σ f s := rfl

/-! ## Indicators, bonds and blocks -/

/-- The indicator of a proposition, as an integer. -/
noncomputable def ind (P : Prop) : ℤ := @ite ℤ P (Classical.propDecidable P) 1 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h

theorem ind_neg {P : Prop} (h : ¬P) : ind P = 0 := if_neg h

theorem ind_eq_ite (P : Prop) [Decidable P] : ind P = if P then 1 else 0 := by
  by_cases h : P
  · rw [ind_pos h, if_pos h]
  · rw [ind_neg h, if_neg h]

theorem ind_or {P Q : Prop} (h : P → ¬Q) : ind P + ind Q = ind (P ∨ Q) := by
  by_cases hP : P
  · rw [ind_pos hP, ind_neg (h hP), ind_pos (Or.inl hP)]; norm_num
  · by_cases hQ : Q
    · rw [ind_neg hP, ind_pos hQ, ind_pos (Or.inr hQ)]; norm_num
    · rw [ind_neg hP, ind_neg hQ, ind_neg (by tauto)]; norm_num

/-- The cyclic successor of a position: `n - 1` is followed by `0`. -/
def next (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by have := i.isLt; omega⟩

/-- The predecessor of a position `i ≥ 1`. -/
def prev (i : Fin n) : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- The bond `e_j`: positions `j` and `j + 1` (cyclically) share a block. -/
def bond (j : Fin n) (h : Word n) : Prop := h j = h (next j)

/-- Position `i` is a singleton block. -/
def alone (i : Fin n) (h : Word n) : Prop := ∀ j, j ≠ i → h j ≠ h i

/-- The number of blocks. -/
def blocks (h : Word n) : ℕ := (univ.image h).card

theorem next_of_lt {i : Fin n} (h : i.val + 1 < n) : next i = ⟨i.val + 1, h⟩ := by
  unfold next; rw [dif_pos h]

theorem next_eq {i j : Fin n} (hj : j.val = i.val + 1) : next i = j := by
  rw [next_of_lt (show i.val + 1 < n by have := j.isLt; omega)]; exact Fin.ext hj.symm

theorem next_eq_zero {i : Fin n} (h : i.val + 1 = n) : next i = ⟨0, by omega⟩ := by
  unfold next; rw [dif_neg (by omega)]

theorem next_ne_of {i j : Fin n} (hi : 1 ≤ i.val) (h : j.val + 1 ≠ i.val) : next j ≠ i := by
  intro e
  by_cases hl : j.val + 1 < n
  · rw [next_of_lt hl] at e; exact h (congrArg Fin.val e)
  · have h' := congrArg Fin.val e
    rw [next_eq_zero (i := j) (by omega)] at h'
    have h'' : (0 : ℕ) = i.val := h'
    omega

theorem next_ne {i : Fin n} (hi : 1 ≤ i.val) : next i ≠ i := next_ne_of hi (by omega)

theorem prev_lt {i : Fin n} (hi : 1 ≤ i.val) : prev i < i :=
  Fin.lt_def.mpr (by show i.val - 1 < i.val; omega)

theorem next_prev {i : Fin n} (hi : 1 ≤ i.val) : next (prev i) = i :=
  next_eq (by show i.val = i.val - 1 + 1; omega)

theorem bond_prev {i : Fin n} (hi : 1 ≤ i.val) (f : Word n) :
    bond (prev i) f ↔ f (prev i) = f i := by
  unfold bond; rw [next_prev hi]

theorem bond_update {i : Fin n} (hi : 1 ≤ i.val) (f : Word n) (y : ℕ) :
    bond i (update f i y) ↔ y = f (next i) := by
  unfold bond; rw [update_self, update_of_ne (next_ne hi)]

theorem alone_update {f : Word n} {i : Fin n} {y : ℕ} :
    alone i (update f i y) ↔ ∀ j, j ≠ i → f j ≠ y := by
  unfold alone
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  rw [update_self, update_of_ne hj]

theorem bond_not_alone {i : Fin n} (hi : 1 ≤ i.val) {g : Word n} : bond i g → ¬alone i g :=
  fun hb ha => ha (next i) (next_ne hi) hb.symm

theorem bond_prev_not_alone {i : Fin n} (hi : 1 ≤ i.val) {f : Word n} :
    bond (prev i) f → ¬alone i f := fun hb ha =>
  ha (prev i) (ne_of_lt (prev_lt hi)) ((bond_prev hi f).mp hb)

theorem alone_iff_not_mem (h : Word n) (i : Fin n) :
    alone i h ↔ h i ∉ (univ.erase i).image h := by
  simp [alone]

theorem blocks_eq (h : Word n) (i : Fin n) :
    (blocks h : ℤ) = (((univ.erase i).image h).card : ℤ) + ind (alone i h) := by
  have himg : univ.image h = insert (h i) ((univ.erase i).image h) := by
    rw [← image_insert, insert_erase (mem_univ i)]
  unfold blocks
  rw [himg]
  by_cases hm : h i ∈ (univ.erase i).image h
  · rw [insert_eq_of_mem hm, ind_neg ((alone_iff_not_mem h i).not.mpr (not_not.mpr hm))]
    omega
  · rw [card_insert_of_notMem hm, ind_pos ((alone_iff_not_mem h i).mpr hm)]
    omega

theorem blocks_update (f : Word n) (i : Fin n) (y : ℕ) :
    (blocks (update f i y) : ℤ) - blocks f = ind (alone i (update f i y)) - ind (alone i f) := by
  rw [blocks_eq (update f i y) i, blocks_eq f i]
  have : (univ.erase i).image (update f i y) = (univ.erase i).image f :=
    image_congr fun j hj => update_of_ne (ne_of_mem_erase hj) y f
  rw [this]; ring

/-! ## Restricted growth facts -/

theorem IsRG.exists_lt {f : Word n} (hf : IsRG f) :
    ∀ (d : ℕ) (p : Fin n), f p = d → ∀ c, c < d → ∃ q, q < p ∧ f q = c
  | 0, _, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | d + 1, p, hp, c, hc => by
    obtain ⟨q, hqp, hq⟩ := hf p d hp
    by_cases h : c < d
    · obtain ⟨r, hrq, hr⟩ := IsRG.exists_lt hf d q hq c h
      exact ⟨r, hrq.trans hqp, hr⟩
    · have : c = d := by omega
      exact ⟨q, hqp, hq.trans this.symm⟩

theorem IsRG.apply_zero {f : Word n} (hf : IsRG f) (p : Fin n) (hp : p.val = 0) : f p = 0 := by
  by_contra h
  obtain ⟨q, hq, -⟩ := hf p (f p - 1) (by omega)
  have := Fin.lt_def.mp hq
  omega

/-- Label `c` occurs strictly before position `i`. -/
def old (f : Word n) (i : Fin n) (c : ℕ) : Prop := ∃ p, p < i ∧ f p = c

theorem exists_N {f : Word n} (hRG : IsRG f) {K : ℕ} (hcod : ∀ p, f p < K) (i : Fin n) :
    ∃ N, ∀ c, old f i c ↔ c < N := by
  classical
  have hex : ∃ c, ¬old f i c := ⟨K, fun ⟨p, _, hp⟩ => absurd (hcod p) (by omega)⟩
  refine ⟨Nat.find hex, fun c => ⟨fun hc => ?_, fun hc => not_not.mp (Nat.find_min hex hc)⟩⟩
  by_contra hlt'
  have hlt : Nat.find hex ≤ c := Nat.le_of_not_lt hlt'
  apply Nat.find_spec hex
  obtain ⟨p, hp, hpc⟩ := hc
  rcases Nat.lt_or_eq_of_le hlt with h | h
  · obtain ⟨q, hq, hqc⟩ := hRG.exists_lt c p hpc _ h
    exact ⟨q, hq.trans hp, hqc⟩
  · exact ⟨p, hp, hpc.trans h.symm⟩

/-- Changing the value at `i` to `c ≤ N` keeps the family conditions other than noncrossing,
provided the label `f i` survives elsewhere. -/
theorem mem_update {K : ℕ} {S : Prop} {f : Word n} (hf : f ∈ Fam n K S) {i : Fin n} {N c : ℕ}
    (hN : ∀ c, old f i c ↔ c < N) (hc : c < K) (hcN : c ≤ N)
    (hR : ∀ p, f p = f i + 1 → ∃ q, q < p ∧ q ≠ i ∧ f q = f i)
    (hS : S → ∃ q, q ≠ i ∧ f q = f i) (hNC : IsNoncrossing (update f i c)) :
    update f i c ∈ Fam n K S := by
  obtain ⟨hRG, -, hcod, hsurj⟩ := hf
  refine ⟨fun p d hp => ?_, hNC, fun p => ?_, fun hS' d hd => ?_⟩
  · by_cases hpi : p = i
    · rw [hpi, update_self] at hp
      obtain ⟨q, hq, hqd⟩ := (hN d).mpr (by omega)
      exact ⟨q, by rw [hpi]; exact hq, by rw [update_of_ne (ne_of_lt hq)]; exact hqd⟩
    · rw [update_of_ne hpi] at hp
      obtain ⟨q, hqp, hqd⟩ := hRG p d hp
      by_cases hqi : q = i
      · rw [hqi] at hqd
        obtain ⟨q', hq'p, hq'i, hq'⟩ := hR p (by rw [hp, hqd])
        exact ⟨q', hq'p, by rw [update_of_ne hq'i, hq', hqd]⟩
      · exact ⟨q, hqp, by rw [update_of_ne hqi]; exact hqd⟩
  · by_cases hpi : p = i
    · rw [hpi, update_self]; exact hc
    · rw [update_of_ne hpi]; exact hcod p
  · obtain ⟨p, hp⟩ := hsurj hS' d hd
    by_cases hpi : p = i
    · obtain ⟨q, hqi, hq⟩ := hS hS'
      exact ⟨q, by rw [update_of_ne hqi, hq, ← hpi]; exact hp⟩
    · exact ⟨p, by rw [update_of_ne hpi]; exact hp⟩

theorem survivor_of {f : Word n} (hRG : IsRG f) {i q0 : Fin n} (hq0 : q0 ≠ i)
    (hfq0 : f q0 = f i) (hlt : ∀ p, i < p → f p = f i + 1 → q0 < p) :
    (∀ p, f p = f i + 1 → ∃ q, q < p ∧ q ≠ i ∧ f q = f i) ∧ ∃ q, q ≠ i ∧ f q = f i := by
  refine ⟨fun p hp => ?_, ⟨q0, hq0, hfq0⟩⟩
  obtain ⟨q, hqp, hq⟩ := hRG p (f i) hp
  by_cases hqi : q = i
  · exact ⟨q0, hlt p (by rw [← hqi]; exact hqp) hp, hq0, hfq0⟩
  · exact ⟨q, hqp, hqi, hq⟩

theorem survivor_of_mem {K : ℕ} {S : Prop} {f : Word n} {i : Fin n} {c : ℕ} (hc : c ≠ f i)
    (hg : update f i c ∈ Fam n K S) (hx : f i < K) :
    (∀ p, f p = f i + 1 → ∃ q, q < p ∧ q ≠ i ∧ f q = f i) ∧ (S → ∃ q, q ≠ i ∧ f q = f i) := by
  obtain ⟨hgRG, -, -, hgS⟩ := hg
  refine ⟨fun p hp => ?_, fun hS => ?_⟩
  · have hpi : p ≠ i := by
      intro h; rw [h] at hp; omega
    obtain ⟨q, hqp, hq⟩ := hgRG p (f i) (by rw [update_of_ne hpi]; exact hp)
    have hqi : q ≠ i := by
      intro h; rw [h, update_self] at hq; exact hc hq
    exact ⟨q, hqp, hqi, by rw [update_of_ne hqi] at hq; exact hq⟩
  · obtain ⟨q, hq⟩ := hgS hS (f i) hx
    have hqi : q ≠ i := by
      intro h; rw [h, update_self] at hq; exact hc hq
    exact ⟨q, hqi, by rw [update_of_ne hqi] at hq; exact hq⟩

/-! ## Crossing patterns -/

theorem not_nc {g : Word n} {u v w z : Fin n} (h1 : u < v) (h2 : v < w) (h3 : w < z)
    (e1 : g u = g w) (e2 : g v = g z) (ne : g u ≠ g v) : ¬IsNoncrossing g :=
  fun h => ne (h u v w z h1 h2 h3 e1 e2)

/-- `a … c … a c` with `a = f (i - 1)`, `c` at `p < i - 1`, and `c` written at `i`. -/
theorem not_nc_left {f : Word n} (hRG : IsRG f) {i p : Fin n} (hi : 1 ≤ i.val) (hp : p < i)
    {c : ℕ} (hpc : f p = c) (hac : f (prev i) < c) : ¬IsNoncrossing (update f i c) := by
  have hpr := prev_lt hi
  have hpv' : (prev i).val = i.val - 1 := rfl
  have hpi : p ≠ prev i := fun h => by rw [h] at hpc; omega
  have hpv : p < prev i := Fin.lt_def.mpr (by
    have := Fin.lt_def.mp hp
    have : p.val ≠ (prev i).val := fun h => hpi (Fin.ext h)
    omega)
  obtain ⟨q, hqp, hq⟩ := hRG.exists_lt c p hpc (f (prev i)) hac
  have hqi : q ≠ i := ne_of_lt (hqp.trans (hpv.trans hpr))
  refine not_nc hqp hpv hpr ?_ ?_ ?_
  · rw [update_of_ne hqi, update_of_ne (ne_of_lt hpr), hq]
  · rw [update_of_ne (ne_of_lt hp), update_self, hpc]
  · rw [update_of_ne hqi, update_of_ne (ne_of_lt hp), hq, hpc]; exact ne_of_lt hac

/-- `c … b … c b` with `b` at `p < i` and at `i + 1`, `c` at `q < p`, and `c` written at `i`. -/
theorem not_nc_mid {f : Word n} {i j p q : Fin n} (hj : j.val = i.val + 1) (hqp : q < p)
    (hp : p < i) {b c : ℕ} (hpb : f p = b) (hqc : f q = c) (hjb : f j = b) (hbc : c ≠ b) :
    ¬IsNoncrossing (update f i c) := by
  have hij : i < j := Fin.lt_def.mpr (by omega)
  have hqi : q ≠ i := ne_of_lt (hqp.trans hp)
  have hpi : p ≠ i := ne_of_lt hp
  have hji : j ≠ i := ne_of_gt hij
  refine not_nc hqp hp hij ?_ ?_ ?_
  · rw [update_of_ne hqi, update_self, hqc]
  · rw [update_of_ne hpi, update_of_ne hji, hpb, hjb]
  · rw [update_of_ne hqi, update_of_ne hpi, hqc, hpb]; exact hbc

/-- `d c d … c` with `d` at `q < i` and at `i + 1`, `c` written at `i` and at `p > i + 1`. -/
theorem not_nc_right {f : Word n} {i j q p : Fin n} (hj : j.val = i.val + 1) (hq : q < i)
    (hjp : j < p) {c d : ℕ} (hqd : f q = d) (hjd : f j = d) (hpc : f p = c) (hcd : d ≠ c) :
    ¬IsNoncrossing (update f i c) := by
  have hij : i < j := Fin.lt_def.mpr (by omega)
  have hqi : q ≠ i := ne_of_lt hq
  have hji : j ≠ i := ne_of_gt hij
  have hpi : p ≠ i := ne_of_gt (hij.trans hjp)
  refine not_nc hq hij hjp ?_ ?_ ?_
  · rw [update_of_ne hqi, update_of_ne hji, hqd, hjd]
  · rw [update_self, update_of_ne hpi, hpc]
  · rw [update_of_ne hqi, update_self, hqd]; exact hcd

/-- Copying the label of an adjacent position into `i` keeps a word noncrossing. -/
theorem nc_update_adj {f : Word n} (hf : IsNoncrossing f) {i j : Fin n}
    (hadj : j.val + 1 = i.val ∨ i.val + 1 = j.val) : IsNoncrossing (update f i (f j)) := by
  have hji : j ≠ i := by
    intro h; rw [h] at hadj; omega
  intro u v w z h1 h2 h3 e1 e2
  by_contra hne
  have hr : ∀ p, update f i (f j) p = f (if p = i then j else p) := by
    intro p
    by_cases hp : p = i
    · rw [if_pos hp, hp, update_self]
    · rw [if_neg hp, update_of_ne hp]
  have hmono : ∀ p q, p < q → update f i (f j) p ≠ update f i (f j) q →
      (if p = i then j else p) < (if q = i then j else q) := by
    intro p q hpq hpq'
    have hpq0 := Fin.lt_def.mp hpq
    by_cases hp : p = i <;> by_cases hq : q = i
    · exact absurd hpq (by rw [hp, hq]; exact lt_irrefl i)
    · rw [if_pos hp, if_neg hq, Fin.lt_def]
      have hqj : q ≠ j := fun h => hpq' (by rw [hp, h, hr j, if_neg hji, hr i, if_pos rfl])
      have h' : q.val ≠ j.val := fun h => hqj (Fin.ext h)
      have := congrArg Fin.val hp
      omega
    · rw [if_neg hp, if_pos hq, Fin.lt_def]
      have hpj : p ≠ j := fun h => hpq' (by rw [hq, h, hr j, if_neg hji, hr i, if_pos rfl])
      have h' : p.val ≠ j.val := fun h => hpj (Fin.ext h)
      have := congrArg Fin.val hq
      omega
    · rw [if_neg hp, if_neg hq]; exact hpq
  have h1' := hmono u v h1 hne
  have h2' := hmono v w h2 (fun h => hne (e1.trans h.symm))
  have h3' := hmono w z h3 (fun h => hne (e1.trans (h.trans e2.symm)))
  apply hne
  rw [hr u, hr v]
  rw [hr u, hr w] at e1
  rw [hr v, hr z] at e2
  exact hf _ _ _ _ h1' h2' h3' e1 e2

/-- Copying the label of position `0` into the last position keeps a word noncrossing. -/
theorem nc_update_cyc {f : Word n} (hf : IsNoncrossing f) {i j : Fin n} (hi : i.val + 1 = n)
    (hj : j.val = 0) : IsNoncrossing (update f i (f j)) := by
  intro u v w z h1 h2 h3 e1 e2
  have h1v := Fin.lt_def.mp h1
  have h2v := Fin.lt_def.mp h2
  have h3v := Fin.lt_def.mp h3
  have hz := z.isLt
  by_contra hne
  have hwi : w ≠ i := fun h => by have := congrArg Fin.val h; omega
  have hvi : v ≠ i := fun h => by have := congrArg Fin.val h; omega
  have hui : u ≠ i := fun h => by have := congrArg Fin.val h; omega
  rw [update_of_ne hui, update_of_ne hwi] at e1
  rw [update_of_ne hui, update_of_ne hvi] at hne
  by_cases hzi : z = i
  · rw [hzi, update_self, update_of_ne hvi] at e2
    have huj : u ≠ j := fun h => by rw [h] at hne; exact hne e2.symm
    have h0 : j < u := Fin.lt_def.mpr (by
      have : u.val ≠ j.val := fun h => huj (Fin.ext h)
      omega)
    exact hne ((hf j u v w h0 h1 h2 e2.symm e1).symm.trans e2.symm)
  · rw [update_of_ne hzi, update_of_ne hvi] at e2
    exact hne (hf u v w z h1 h2 h3 e1 e2)

/-! ## The cyclic search -/

/-- The number of steps of `+1 mod K` from `x` to `c` (from `1` to `K`). -/
def off (K x c : ℕ) : ℕ := if x < c then c - x else c + K - x

theorem off_mod {K x s : ℕ} (hx : x < K) (hs0 : 0 < s) (hsK : s ≤ K) :
    off K x ((x + s) % K) = s := by
  unfold off
  by_cases h : x + s < K
  · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
  · have : (x + s) % K = x + s - K := by
      rw [Nat.mod_eq_sub_mod (show x + s ≥ K by omega),
        Nat.mod_eq_of_lt (show x + s - K < K by omega)]
    rw [this]; split_ifs <;> omega

theorem mod_off {K x c : ℕ} (hx : x < K) (hc : c < K) : (x + off K x c) % K = c := by
  unfold off
  split_ifs with h
  · rw [show x + (c - x) = c by omega, Nat.mod_eq_of_lt hc]
  · rw [show x + (c + K - x) = c + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

theorem off_pos {K x c : ℕ} (hx : x < K) : 0 < off K x c := by
  unfold off; split_ifs <;> omega

/-- `whirlAt` writes the first value of `F` met by the cyclic search. -/
theorem whirlAt_spec {F : Set (Word n)} {K : ℕ} {i : Fin n} {f : Word n} (hf : f ∈ F)
    (hx : f i < K) :
    ∃ y, y < K ∧ whirlAt F K i f = update f i y ∧ update f i y ∈ F ∧
      ∀ c, c < K → update f i c ∈ F → off K (f i) y ≤ off K (f i) c := by
  have hK : 0 < K := by omega
  have hKF : update f i ((f i + K) % K) ∈ F := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx, update_eq_self]; exact hf
  have hex : ∃ s, 0 < s ∧ update f i ((f i + s) % K) ∈ F := ⟨K, hK, hKF⟩
  have hspec := @Nat.find_spec _ (Classical.decPred _) hex
  have hle : @Nat.find _ (Classical.decPred _) hex ≤ K :=
    @Nat.find_min' _ (Classical.decPred _) hex K ⟨hK, hKF⟩
  refine ⟨(f i + @Nat.find _ (Classical.decPred _) hex) % K, Nat.mod_lt _ hK, ?_, hspec.2, ?_⟩
  · rw [whirlAt, dif_pos hex]
  · intro c hc hcF
    rw [off_mod hx hspec.1 hle]
    exact @Nat.find_min' _ (Classical.decPred _) hex _
      ⟨off_pos hx, by rw [mod_off hx hc]; exact hcF⟩

theorem whirlAt_mem {F : Set (Word n)} {K : ℕ} {i : Fin n} {f : Word n} (hf : f ∈ F)
    (hx : f i < K) : whirlAt F K i f ∈ F := by
  obtain ⟨y, -, hw, hyF, -⟩ := whirlAt_spec hf hx
  rw [hw]; exact hyF

theorem whirlAt_apply_ne {F : Set (Word n)} {K : ℕ} {i : Fin n} {f : Word n} (hf : f ∈ F)
    (hx : f i < K) {p : Fin n} (hp : p ≠ i) : whirlAt F K i f p = f p := by
  obtain ⟨y, -, hw, -, -⟩ := whirlAt_spec hf hx
  rw [hw, update_of_ne hp]

theorem whirlAt_inj {F : Set (Word n)} {K : ℕ} {i : Fin n} {f f' : Word n} (hf : f ∈ F)
    (hf' : f' ∈ F) (hx : f i < K) (hx' : f' i < K)
    (h : whirlAt F K i f = whirlAt F K i f') : f = f' := by
  obtain ⟨y, hyK, hw, -, hmin⟩ := whirlAt_spec hf hx
  obtain ⟨y', hyK', hw', -, hmin'⟩ := whirlAt_spec hf' hx'
  rw [hw, hw'] at h
  have hoff : ∀ p, p ≠ i → f p = f' p := fun p hp => by
    have := congrFun h p; rwa [update_of_ne hp, update_of_ne hp] at this
  have hyy : y = y' := by
    have := congrFun h i; rwa [update_self, update_self] at this
  have hupd : ∀ c, update f i c = update f' i c := fun c => by
    funext p
    by_cases hp : p = i
    · rw [hp, update_self, update_self]
    · rw [update_of_ne hp, update_of_ne hp, hoff p hp]
  have h1 := hmin (f' i) hx' (by rw [hupd, update_eq_self]; exact hf')
  have h2 := hmin' (f i) hx (by rw [← hupd, update_eq_self]; exact hf)
  have hxx : f i = f' i := by
    rw [← hyy] at h2
    unfold off at h1 h2
    by_contra hne
    split_ifs at h1 h2 <;> omega
  funext p
  by_cases hp : p = i
  · rw [hp]; exact hxx
  · exact hoff p hp

/-! ## The Key Lemma -/

theorem Fam_cod {K : ℕ} {S : Prop} {f : Word n} (hf : f ∈ Fam n K S) (p : Fin n) : f p < K :=
  (mem_Fam.mp hf).2.2.1 p

/-- The Key Lemma for a value `y` chosen by the cyclic search. -/
theorem key_iff {K : ℕ} {S : Prop} {f : Word n} (hf : f ∈ Fam n K S) {i : Fin n}
    (hi : 1 ≤ i.val) {y : ℕ} (hyF : update f i y ∈ Fam n K S)
    (hmin : ∀ c, c < K → update f i c ∈ Fam n K S → off K (f i) y ≤ off K (f i) c) :
    (y = f (next i) ∨ ∀ j, j ≠ i → f j ≠ y) ↔ (f (prev i) = f i ∨ alone i f) := by
  obtain ⟨hRG, hNC, hcod, -⟩ := id hf
  obtain ⟨N, hN⟩ := exists_N hRG hcod i
  have hxK := hcod i
  have hpi : prev i < i := prev_lt hi
  have hprevv : (prev i).val + 1 = i.val := by show i.val - 1 + 1 = i.val; omega
  have hold : ∀ p, p < i → f p < N := fun p hp => (hN _).mp ⟨p, hp, rfl⟩
  have ha : f (prev i) < N := hold _ hpi
  have h0 : 0 < N := by
    have := hold ⟨0, by omega⟩ (Fin.lt_def.mpr (by show 0 < i.val; omega))
    rwa [hRG.apply_zero ⟨0, by omega⟩ rfl] at this
  have hxN : f i ≤ N := by
    by_contra hc
    obtain ⟨q, hq, hqv⟩ := hRG i (f i - 1) (by omega)
    have := hold q hq
    omega
  have hbig : ∀ c, N < c → update f i c ∉ Fam n K S := by
    intro c hc hcF
    obtain ⟨q, hq, hqv⟩ := (mem_Fam.mp hcF).1 i (c - 1) (by rw [update_self]; omega)
    rw [update_of_ne (ne_of_lt hq)] at hqv
    have := hold q hq
    omega
  have hcK : ∀ c, update f i c ∈ Fam n K S → c < K := fun c hc => by
    have := Fam_cod hc i; rwa [update_self] at this
  have hyle : y ≤ N := by
    by_contra h; exact hbig y (by omega) hyF
  have hNV : ∀ j : Fin n, j.val = i.val + 1 → f j ≤ N ∨ f j = f i + 1 := by
    intro j hj
    rcases Nat.eq_zero_or_pos (f j) with h | h
    · left; omega
    · obtain ⟨q, hq, hqv⟩ := hRG j (f j - 1) (by omega)
      by_cases hqi : q = i
      · right; rw [hqi] at hqv; omega
      · left
        have hq' : q < i := Fin.lt_def.mpr (by
          have := Fin.lt_def.mp hq
          have : q.val ≠ i.val := fun h => hqi (Fin.ext h)
          omega)
        have := hold q hq'
        omega
  have hf0 : f ⟨0, by omega⟩ = 0 := hRG.apply_zero ⟨0, by omega⟩ rfl
  rcases Nat.lt_or_ge (f i) N with hxlt | hxge
  · -- Case I: the label of `i` already occurs before `i`.
    obtain ⟨q0, hq0, hfq0⟩ := (hN (f i)).mpr hxlt
    obtain ⟨hR, hS⟩ := survivor_of hRG (ne_of_lt hq0) hfq0 (fun p hp _ => hq0.trans hp)
    have hmem : ∀ c, c < K → c ≤ N → IsNoncrossing (update f i c) →
        update f i c ∈ Fam n K S :=
      fun c hc hcN hnc => mem_update hf hN hc hcN hR (fun _ => hS) hnc
    have hP1 : ∀ c, f (prev i) < c → c < N → update f i c ∉ Fam n K S := by
      intro c hac hcN hcF
      obtain ⟨p, hp, hpc⟩ := (hN c).mpr hcN
      exact not_nc_left hRG hi hp hpc hac (mem_Fam.mp hcF).2.1
    have hxa : f i ≤ f (prev i) := by
      by_contra hc
      exact hP1 (f i) (not_le.mp hc) hxlt (by rw [update_eq_self]; exact hf)
    by_cases hxa' : f (prev i) = f i
    · -- Case I.1: `i` is in the block of `i - 1`.
      refine iff_of_true ?_ (Or.inl hxa')
      by_cases hNa : update f i N ∈ Fam n K S
      · have hNK := hcK N hNa
        have h1 := hmin N hNK hNa
        have h3 : y ≤ f (prev i) ∨ N ≤ y := by
          by_contra h
          exact hP1 y (by omega) (by omega) hyF
        have hyN : y = N := by
          unfold off at h1; split_ifs at h1 <;> omega
        by_cases hb : ∃ j : Fin n, j.val = i.val + 1 ∧ f j = N
        · obtain ⟨j, hj, hjN⟩ := hb
          left; rw [next_eq hj, hjN]; exact hyN
        · right
          intro j hji hjy
          rw [hyN] at hjy
          rcases lt_trichotomy j i with hlt | heq | hgt
          · have := hold j hlt; omega
          · exact hji heq
          · have hgtv := Fin.lt_def.mp hgt
            by_cases hj1 : j.val = i.val + 1
            · exact hb ⟨j, hj1, hjy⟩
            · have hi1 : i.val + 1 < n := by have := j.isLt; omega
              obtain ⟨j1, hj1v⟩ : ∃ j1 : Fin n, j1.val = i.val + 1 := ⟨⟨i.val + 1, hi1⟩, rfl⟩
              have hj1N : f j1 ≠ N := fun h => hb ⟨j1, hj1v, h⟩
              have hj1lt : f j1 < N := by rcases hNV j1 hj1v with h | h <;> omega
              obtain ⟨q, hq, hqv⟩ := (hN _).mpr hj1lt
              exact not_nc_right hj1v hq (Fin.lt_def.mpr (by omega)) hqv rfl hjy hj1N
                (mem_Fam.mp hNa).2.1
      · left
        have hyx : y ≤ f i := by
          have hyN : y ≠ N := fun h => hNa (h ▸ hyF)
          by_contra h
          exact hP1 y (by omega) (by omega) hyF
        by_cases hlast : i.val + 1 < n
        · obtain ⟨j, hj⟩ : ∃ j : Fin n, j.val = i.val + 1 := ⟨⟨i.val + 1, hlast⟩, rfl⟩
          rw [next_eq hj]
          have hbN : f j ≤ N := by rcases hNV j hj with h | h <;> omega
          have hbF := hmem _ (hcod j) hbN (nc_update_adj hNC (Or.inr hj.symm))
          have hjne : f j ≠ N := fun h => hNa (by rw [← h]; exact hbF)
          have hbx : f j ≤ f i := by
            by_contra h
            exact hP1 (f j) (by omega) (by omega) hbF
          have h1 := hmin (f j) (hcod j) hbF
          have hyb : ¬y < f j := by
            intro hlt
            obtain ⟨p, hp, hpb⟩ := (hN (f j)).mpr (by omega)
            obtain ⟨q, hq, hqy⟩ := hRG.exists_lt (f j) p hpb y hlt
            exact not_nc_mid hj hq hp hpb hqy rfl (by omega) (mem_Fam.mp hyF).2.1
          unfold off at h1; split_ifs at h1 <;> omega
        · have hn1 : i.val + 1 = n := by have := i.isLt; omega
          rw [next_eq_zero hn1, hf0]
          have h0F : update f i 0 ∈ Fam n K S := by
            have e : update f i 0 = update f i (f ⟨0, by omega⟩) := by rw [hf0]
            rw [e]
            exact hmem _ (hcod _) (by omega) (nc_update_cyc hNC hn1 rfl)
          have h1 := hmin 0 (by omega) h0F
          unfold off at h1; split_ifs at h1 <;> omega
    · -- Case I.2: `i` is neither with `i - 1` nor alone.
      refine iff_of_false ?_ ?_
      · have haK := hcod (prev i)
        have haF := hmem _ (hcod _) ha.le (nc_update_adj hNC (Or.inl hprevv))
        have h1 := hmin _ (hcod _) haF
        have hyx1 : f i < y := by
          unfold off at h1; split_ifs at h1 <;> omega
        have hyx2 : y ≤ f (prev i) := by
          unfold off at h1; split_ifs at h1 <;> omega
        obtain ⟨q, hq, hqy⟩ := (hN y).mpr (by omega)
        rintro (h | h)
        · by_cases hlast : i.val + 1 < n
          · obtain ⟨j, hj⟩ : ∃ j : Fin n, j.val = i.val + 1 := ⟨⟨i.val + 1, hlast⟩, rfl⟩
            rw [next_eq hj] at h
            have hbN : f j ≤ N := by rcases hNV j hj with h' | h' <;> omega
            rcases Nat.lt_or_ge (f j) N with hbN' | hbN'
            · have hbx : f j ≤ f i := by
                by_contra hc'
                have hc : f i < f j := not_le.mp hc'
                obtain ⟨p, hp, hpb⟩ := (hN (f j)).mpr hbN'
                obtain ⟨q', hq', hq'x⟩ := hRG.exists_lt (f j) p hpb (f i) hc
                have := not_nc_mid hj hq' hp hpb hq'x rfl (by omega)
                rw [update_eq_self] at this
                exact this hNC
              omega
            · omega
          · have hn1 : i.val + 1 = n := by have := i.isLt; omega
            rw [next_eq_zero hn1, hf0] at h
            omega
        · exact h q (ne_of_lt hq) hqy
      · rintro (h | h)
        · exact hxa' h
        · exact h q0 (ne_of_lt hq0) hfq0
  · -- Case II: `i` is the first occurrence of its label `N`.
    have hxN' : f i = N := le_antisymm hxN hxge
    have hLa : f (prev i) ≠ f i := by omega
    rcases Nat.lt_or_ge y N with hyN | hyN
    · have hyne : y ≠ f i := by omega
      obtain ⟨hR, hS⟩ := survivor_of_mem hyne hyF (hcod i)
      have hmem : ∀ c, c < K → c ≤ N → IsNoncrossing (update f i c) →
          update f i c ∈ Fam n K S :=
        fun c hc hcN hnc => mem_update hf hN hc hcN hR hS hnc
      obtain ⟨q, hq, hqy⟩ := (hN y).mpr hyN
      have hnot_alone : ¬∀ j, j ≠ i → f j ≠ y := fun h => h q (ne_of_lt hq) hqy
      by_cases hal : alone i f
      · refine iff_of_true (Or.inl ?_) (Or.inr hal)
        by_cases hlast : i.val + 1 < n
        · obtain ⟨j, hj⟩ : ∃ j : Fin n, j.val = i.val + 1 := ⟨⟨i.val + 1, hlast⟩, rfl⟩
          rw [next_eq hj]
          have hji : j ≠ i := fun h => by rw [h] at hj; omega
          have hbne : f j ≠ N := fun h => hal j hji (by rw [h, hxN'])
          have hbne' : f j ≠ N + 1 := by
            intro h
            obtain ⟨q', hq', hq'i, hq'v⟩ := hR j (by rw [h, hxN'])
            have hq'lt : q' < i := Fin.lt_def.mpr (by
              have := Fin.lt_def.mp hq'
              have : q'.val ≠ i.val := fun e => hq'i (Fin.ext e)
              omega)
            have := hold q' hq'lt
            omega
          have hbN : f j < N := by rcases hNV j hj with h | h <;> omega
          have hbF := hmem _ (hcod j) hbN.le (nc_update_adj hNC (Or.inr hj.symm))
          have h1 := hmin _ (hcod j) hbF
          have hyb : ¬y < f j := by
            intro hlt
            obtain ⟨p, hp, hpb⟩ := (hN (f j)).mpr hbN
            obtain ⟨q', hq', hq'y⟩ := hRG.exists_lt (f j) p hpb y hlt
            exact not_nc_mid hj hq' hp hpb hq'y rfl (by omega) (mem_Fam.mp hyF).2.1
          unfold off at h1; split_ifs at h1 <;> omega
        · have hn1 : i.val + 1 = n := by have := i.isLt; omega
          rw [next_eq_zero hn1, hf0]
          have h0F : update f i 0 ∈ Fam n K S := by
            have e : update f i 0 = update f i (f ⟨0, by omega⟩) := by rw [hf0]
            rw [e]
            exact hmem _ (hcod _) (by omega) (nc_update_cyc hNC hn1 rfl)
          have h1 := hmin 0 (by omega) h0F
          unfold off at h1; split_ifs at h1 <;> omega
      · refine iff_of_false ?_ ?_
        · rintro (h | h)
          · obtain ⟨j', hj'i, hj'v⟩ : ∃ j, j ≠ i ∧ f j = f i := by
              by_contra hne
              exact hal fun j hj e => hne ⟨j, hj, e⟩
            have hgt : i < j' := by
              rcases lt_trichotomy j' i with hlt | heq | hgt
              · have := hold j' hlt; omega
              · exact absurd heq hj'i
              · exact hgt
            have hgtv := Fin.lt_def.mp hgt
            have hlast : i.val + 1 < n := by have := j'.isLt; omega
            obtain ⟨j, hj⟩ : ∃ j : Fin n, j.val = i.val + 1 := ⟨⟨i.val + 1, hlast⟩, rfl⟩
            rw [next_eq hj] at h
            have hj'ne : j' ≠ j := fun e => by rw [e] at hj'v; omega
            have hjj' : j < j' := Fin.lt_def.mpr (by
              have : j'.val ≠ j.val := fun e => hj'ne (Fin.ext e)
              omega)
            have := not_nc_right hj hq hjj' hqy h.symm hj'v (by omega)
            rw [update_eq_self] at this
            exact this hNC
          · exact hnot_alone h
        · rintro (h | h)
          · exact hLa h
          · exact hal h
    · have hyx : y = f i := by omega
      have hbne : f i ≠ f (next i) := by
        by_cases hlast : i.val + 1 < n
        · obtain ⟨j, hj⟩ : ∃ j : Fin n, j.val = i.val + 1 := ⟨⟨i.val + 1, hlast⟩, rfl⟩
          rw [next_eq hj]
          intro hb
          have hji : j ≠ i := fun h => by rw [h] at hj; omega
          obtain ⟨hR, hS⟩ := survivor_of hRG hji hb.symm (fun p hp hpv => Fin.lt_def.mpr (by
            have := Fin.lt_def.mp hp
            have : p.val ≠ j.val := fun e => by
              have hpj : p = j := Fin.ext e
              rw [hpj] at hpv
              omega
            omega))
          have haF := mem_update hf hN (hcod _) ha.le hR (fun _ => hS)
            (nc_update_adj hNC (Or.inl hprevv))
          have h1 := hmin _ (hcod _) haF
          unfold off at h1; split_ifs at h1 <;> omega
        · have hn1 : i.val + 1 = n := by have := i.isLt; omega
          rw [next_eq_zero hn1, hf0]
          omega
      rw [hyx]
      constructor
      · rintro (h | h)
        · exact absurd h hbne
        · exact Or.inr h
      · rintro (h | h)
        · exact absurd h hLa
        · exact Or.inr h

/-- **Key Lemma.** Whirling position `i ≥ 1` turns "`i` shares a block with `i - 1` or is alone"
into "`i` shares a block with `i + 1` (cyclically) or is alone". -/
theorem key_lemma_iff {K : ℕ} {S : Prop} {f : Word n} (hf : f ∈ Fam n K S) {i : Fin n}
    (hi : 1 ≤ i.val) :
    (bond i (whirlAt (Fam n K S) K i f) ∨ alone i (whirlAt (Fam n K S) K i f)) ↔
      (bond (prev i) f ∨ alone i f) := by
  obtain ⟨y, -, hw, hyF, hmin⟩ := whirlAt_spec hf (Fam_cod hf i)
  rw [hw, bond_update hi, alone_update, bond_prev hi]
  exact key_iff hf hi hyF hmin

/-- **Key Lemma**, counting form: `e_i(g) + s_i(g) = e_{i-1}(f) + s_i(f)`. -/
theorem key_lemma {K : ℕ} {S : Prop} {f : Word n} (hf : f ∈ Fam n K S) {i : Fin n}
    (hi : 1 ≤ i.val) :
    ind (bond i (whirlAt (Fam n K S) K i f)) + ind (alone i (whirlAt (Fam n K S) K i f)) =
      ind (bond (prev i) f) + ind (alone i f) := by
  rw [ind_or (bond_not_alone hi), ind_or (bond_prev_not_alone hi), key_lemma_iff hf hi]

/-- The block count changes by the change of the "alone" flag at `i`. -/
theorem blocks_whirlAt {K : ℕ} {S : Prop} {f : Word n} (hf : f ∈ Fam n K S) (i : Fin n) :
    (blocks (whirlAt (Fam n K S) K i f) : ℤ) - blocks f =
      ind (alone i (whirlAt (Fam n K S) K i f)) - ind (alone i f) := by
  obtain ⟨y, -, hw, -, -⟩ := whirlAt_spec hf (Fam_cod hf i)
  rw [hw]; exact blocks_update f i y

theorem key_lemma_rgnc {f : Word n} (hf : f ∈ RGnc n) {i : Fin n} (hi : 1 ≤ i.val) :
    (bond i (whirlAt (RGnc n) n i f) ∨ alone i (whirlAt (RGnc n) n i f)) ↔
      (bond (prev i) f ∨ alone i f) := key_lemma_iff hf hi

theorem key_lemma_rgnck {k : ℕ} {f : Word n} (hf : f ∈ RGncK n k) {i : Fin n}
    (hi : 1 ≤ i.val) :
    (bond i (whirlAt (RGncK n k) k i f) ∨ alone i (whirlAt (RGncK n k) k i f)) ↔
      (bond (prev i) f ∨ alone i f) := key_lemma_iff hf hi

/-! ## Bijectivity -/

theorem whirlAt_mem_Fam {K : ℕ} {S : Prop} {f : Word n} (hf : f ∈ Fam n K S) (i : Fin n) :
    whirlAt (Fam n K S) K i f ∈ Fam n K S := whirlAt_mem hf (Fam_cod hf i)

theorem roundPrefix_mem {K : ℕ} {S : Prop} (σ : Equiv.Perm (Fin (n - 1))) {f : Word n}
    (hf : f ∈ Fam n K S) : ∀ s, roundPrefix (Fam n K S) K σ f s ∈ Fam n K S
  | 0 => hf
  | s + 1 => by
    rw [roundPrefix_succ]
    split_ifs
    · exact whirlAt_mem_Fam (roundPrefix_mem σ hf s) _
    · exact roundPrefix_mem σ hf s

theorem roundPrefix_inj {K : ℕ} {S : Prop} (σ : Equiv.Perm (Fin (n - 1))) {f g : Word n}
    (hf : f ∈ Fam n K S) (hg : g ∈ Fam n K S) :
    ∀ s, roundPrefix (Fam n K S) K σ f s = roundPrefix (Fam n K S) K σ g s → f = g
  | 0, h => h
  | s + 1, h => by
    rw [roundPrefix_succ, roundPrefix_succ] at h
    split_ifs at h
    · exact roundPrefix_inj σ hf hg s (whirlAt_inj (roundPrefix_mem σ hf s)
        (roundPrefix_mem σ hg s) (Fam_cod (roundPrefix_mem σ hf s) _)
        (Fam_cod (roundPrefix_mem σ hg s) _) h)
    · exact roundPrefix_inj σ hf hg s h

theorem finite_Fam (K : ℕ) (S : Prop) : Finite (Fam n K S) :=
  Finite.of_injective (fun f : Fam n K S => fun p => (⟨f.1 p, Fam_cod f.2 p⟩ : Fin K)) (by
    intro f g h
    apply Subtype.ext
    funext p
    exact congrArg Fin.val (congrFun h p))

/-- `w_i` as a self-map of the family. -/
noncomputable def whirlAtF (K : ℕ) (S : Prop) (i : Fin n) : Fam n K S → Fam n K S :=
  fun f => ⟨whirlAt (Fam n K S) K i f.1, whirlAt_mem_Fam f.2 i⟩

/-- `w_σ` as a self-map of the family. -/
noncomputable def whirlF (K : ℕ) (S : Prop) (σ : Equiv.Perm (Fin (n - 1))) :
    Fam n K S → Fam n K S :=
  fun f => ⟨whirl (Fam n K S) K σ f.1, roundPrefix_mem σ f.2 (n - 1)⟩

theorem whirlAtF_bijective (K : ℕ) (S : Prop) (i : Fin n) : Bijective (whirlAtF K S i) := by
  have := finite_Fam (n := n) K S
  refine Finite.injective_iff_bijective.mp fun f g h => Subtype.ext ?_
  exact whirlAt_inj f.2 g.2 (Fam_cod f.2 i) (Fam_cod g.2 i) (congrArg Subtype.val h)

theorem whirlF_bijective (K : ℕ) (S : Prop) (σ : Equiv.Perm (Fin (n - 1))) :
    Bijective (whirlF K S σ) := by
  have := finite_Fam (n := n) K S
  refine Finite.injective_iff_bijective.mp fun f g h => Subtype.ext ?_
  exact roundPrefix_inj σ f.2 g.2 (n - 1) (congrArg Subtype.val h)

theorem whirlAt_bijective_rgnc (i : Fin n) :
    Bijective (whirlAtF n False i : RGnc n → RGnc n) := whirlAtF_bijective n False i

theorem whirlAt_bijective_rgnck (k : ℕ) (i : Fin n) :
    Bijective (whirlAtF k True i : RGncK n k → RGncK n k) := whirlAtF_bijective k True i

theorem whirl_bijective_rgnc (σ : Equiv.Perm (Fin (n - 1))) :
    Bijective (whirlF n False σ : RGnc n → RGnc n) := whirlF_bijective n False σ

theorem whirl_bijective_rgnck (k : ℕ) (σ : Equiv.Perm (Fin (n - 1))) :
    Bijective (whirlF k True σ : RGncK n k → RGncK n k) := whirlF_bijective k True σ

theorem whirlF_iterate {K : ℕ} {S : Prop} (σ : Equiv.Perm (Fin (n - 1))) (x : Fam n K S) :
    ∀ r, ((whirlF K S σ)^[r] x).1 = (whirl (Fam n K S) K σ)^[r] x.1
  | 0 => rfl
  | r + 1 => by
    rw [iterate_succ_apply', iterate_succ_apply', ← whirlF_iterate σ x r]
    rfl

theorem mem_periodicPts_whirl {K : ℕ} {S : Prop} (σ : Equiv.Perm (Fin (n - 1)))
    {f : Word n} (hf : f ∈ Fam n K S) : f ∈ periodicPts (whirl (Fam n K S) K σ) := by
  have := finite_Fam (n := n) K S
  obtain ⟨m, hm, hper⟩ := (whirlF_bijective K S σ).1.mem_periodicPts ⟨f, hf⟩
  refine ⟨m, hm, ?_⟩
  have := congrArg Subtype.val hper.eq
  rw [whirlF_iterate] at this
  exact this

/-! ## The token potential -/

/-- The step of the round at which position `p ≥ 1` is whirled. -/
def tau (σ : Equiv.Perm (Fin (n - 1))) (p : ℕ) : ℕ :=
  if h : p - 1 < n - 1 then (σ.symm ⟨p - 1, h⟩).val else 0

theorem tau_lift (σ : Equiv.Perm (Fin (n - 1))) (t : Fin (n - 1)) :
    tau σ ((σ t).val + 1) = t.val := by
  have h : (σ t).val + 1 - 1 < n - 1 := by have := (σ t).isLt; omega
  have e : (⟨(σ t).val + 1 - 1, h⟩ : Fin (n - 1)) = σ t :=
    Fin.ext (by show (σ t).val + 1 - 1 = (σ t).val; omega)
  rw [tau, dif_pos h, e, Equiv.symm_apply_apply]

theorem tau_eq_iff (σ : Equiv.Perm (Fin (n - 1))) (t : Fin (n - 1)) {p : ℕ} (hp1 : 1 ≤ p)
    (hpn : p < n) : tau σ p = t.val ↔ p = (σ t).val + 1 := by
  constructor
  · intro h
    have hlt : p - 1 < n - 1 := by omega
    rw [tau, dif_pos hlt] at h
    have h2 : σ.symm ⟨p - 1, hlt⟩ = t := Fin.ext h
    have h3 : (⟨p - 1, hlt⟩ : Fin (n - 1)) = σ t := by rw [← h2, Equiv.apply_symm_apply]
    have h4 : p - 1 = (σ t).val := congrArg Fin.val h3
    omega
  · rintro rfl; exact tau_lift σ t

theorem tau_lt (σ : Equiv.Perm (Fin (n - 1))) (hn : 2 ≤ n) (p : ℕ) : tau σ p < n - 1 := by
  unfold tau
  split_ifs with h
  · exact (σ.symm _).isLt
  · omega

/-- `D σ p s = 1` if position `p` has been whirled in the first `s` steps; position `0` counts as
whirled and positions `≥ n` as never whirled. -/
def D (σ : Equiv.Perm (Fin (n - 1))) (p s : ℕ) : ℤ :=
  if p = 0 then 1 else if p < n ∧ tau σ p < s then 1 else 0

/-- `C σ j = 1` if position `j + 1` is whirled before position `j` (for `1 ≤ j ≤ n - 2`). -/
def C (σ : Equiv.Perm (Fin (n - 1))) (j : ℕ) : ℤ :=
  if 1 ≤ j ∧ j + 1 < n ∧ tau σ (j + 1) < tau σ j then 1 else 0

/-- `alpha σ j s = 1` if bond `j` carries the token after `s` steps of the round. -/
def alpha (σ : Equiv.Perm (Fin (n - 1))) (j s : ℕ) : ℤ := D σ j s - D σ (j + 1) s + C σ j

/-- The round potential. -/
noncomputable def Phi (σ : Equiv.Perm (Fin (n - 1))) (s : ℕ) (h : Word n) : ℤ :=
  (blocks h : ℤ) + ∑ j : Fin n, alpha σ j.val s * ind (bond j h)

theorem D_succ (σ : Equiv.Perm (Fin (n - 1))) (t : Fin (n - 1)) (p : ℕ) :
    D σ p (t.val + 1) = D σ p t.val + if p = (σ t).val + 1 then 1 else 0 := by
  unfold D
  by_cases he : p = (σ t).val + 1
  · have h1 : tau σ p = t.val := by rw [he]; exact tau_lift σ t
    have := (σ t).isLt
    split_ifs <;> omega
  · by_cases hp : 1 ≤ p ∧ p < n
    · have h1 : tau σ p ≠ t.val := fun h => he ((tau_eq_iff σ t hp.1 hp.2).mp h)
      split_ifs <;> omega
    · split_ifs <;> omega

theorem alpha_succ (σ : Equiv.Perm (Fin (n - 1))) (t : Fin (n - 1)) (j : ℕ) :
    alpha σ j (t.val + 1) = alpha σ j t.val + (if j = (σ t).val + 1 then 1 else 0) -
      (if j + 1 = (σ t).val + 1 then 1 else 0) := by
  unfold alpha; rw [D_succ σ t j, D_succ σ t (j + 1)]; ring

theorem D_of_zero (σ : Equiv.Perm (Fin (n - 1))) (s : ℕ) : D σ 0 s = 1 := by
  unfold D; rw [if_pos rfl]

theorem D_of_lt (σ : Equiv.Perm (Fin (n - 1))) {p : ℕ} (s : ℕ) (hp1 : 1 ≤ p) (hpn : p < n) :
    D σ p s = if tau σ p < s then 1 else 0 := by
  have h0 : ¬p = 0 := by omega
  unfold D
  rw [if_neg h0]
  by_cases h : tau σ p < s
  · rw [if_pos ⟨hpn, h⟩, if_pos h]
  · rw [if_neg (fun hh => h hh.2), if_neg h]

theorem D_of_ge (σ : Equiv.Perm (Fin (n - 1))) {p : ℕ} (s : ℕ) (hp1 : 1 ≤ p) (hpn : n ≤ p) :
    D σ p s = 0 := by
  have h0 : ¬p = 0 := by omega
  have h1 : ¬(p < n ∧ tau σ p < s) := fun hh => by omega
  unfold D
  rw [if_neg h0, if_neg h1]

theorem C_of (σ : Equiv.Perm (Fin (n - 1))) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 < n) :
    C σ j = if tau σ (j + 1) < tau σ j then 1 else 0 := by
  unfold C
  by_cases h : tau σ (j + 1) < tau σ j
  · rw [if_pos ⟨hj1, hjn, h⟩, if_pos h]
  · rw [if_neg (fun hh => h hh.2.2), if_neg h]

theorem C_of_not (σ : Equiv.Perm (Fin (n - 1))) {j : ℕ} (hj : ¬(1 ≤ j ∧ j + 1 < n)) :
    C σ j = 0 := by
  unfold C
  rw [if_neg (fun hh => hj ⟨hh.1, hh.2.1⟩)]

theorem alpha_self (σ : Equiv.Perm (Fin (n - 1))) (t : Fin (n - 1)) :
    alpha σ ((σ t).val + 1) t.val = 0 := by
  have h1 : tau σ ((σ t).val + 1) = t.val := tau_lift σ t
  have hlt := (σ t).isLt
  have hA : D σ ((σ t).val + 1) t.val = 0 := by
    rw [D_of_lt σ (p := (σ t).val + 1) t.val (by omega) (by omega), h1, if_neg (lt_irrefl _)]
  unfold alpha
  rw [hA]
  by_cases hl : (σ t).val + 1 + 1 < n
  · rw [D_of_lt σ t.val (by omega) hl, C_of σ (by omega) hl, h1]
    ring
  · rw [D_of_ge σ (p := (σ t).val + 1 + 1) t.val (by omega) (by omega),
      C_of_not σ (fun hh => hl hh.2)]
    ring

theorem alpha_prev (σ : Equiv.Perm (Fin (n - 1))) (t : Fin (n - 1)) :
    alpha σ (σ t).val t.val = 1 := by
  have h1 : tau σ ((σ t).val + 1) = t.val := tau_lift σ t
  have hlt := (σ t).isLt
  have hA : D σ ((σ t).val + 1) t.val = 0 := by
    rw [D_of_lt σ (p := (σ t).val + 1) t.val (by omega) (by omega), h1, if_neg (lt_irrefl _)]
  unfold alpha
  rw [hA]
  by_cases h0 : (σ t).val = 0
  · have hD : D σ (σ t).val t.val = 1 := by rw [h0]; exact D_of_zero σ _
    have hC : ¬(1 ≤ (σ t).val ∧ (σ t).val + 1 < n) := fun hh => by omega
    rw [hD, C_of_not σ hC]
    ring
  · have h2 : tau σ (σ t).val ≠ t.val := fun h => by
      have := (tau_eq_iff σ t (by omega) (by omega)).mp h
      omega
    rw [D_of_lt σ (p := (σ t).val) t.val (by omega) (by omega),
      C_of σ (j := (σ t).val) (by omega) (by omega), h1]
    by_cases hc : tau σ (σ t).val < t.val
    · have hc' : ¬t.val < tau σ (σ t).val := by omega
      rw [if_pos hc, if_neg hc']
      ring
    · have hc' : t.val < tau σ (σ t).val := by omega
      rw [if_neg hc, if_pos hc']
      ring

theorem D_zero (σ : Equiv.Perm (Fin (n - 1))) (p : ℕ) : D σ p 0 = if p = 0 then 1 else 0 := by
  unfold D; split_ifs <;> omega

theorem D_full (σ : Equiv.Perm (Fin (n - 1))) (hn : 2 ≤ n) (p : ℕ) :
    D σ p (n - 1) = if p = 0 then 1 else if p < n then 1 else 0 := by
  have := tau_lt σ hn p
  unfold D; split_ifs <;> omega

/-- One whirl of a round leaves the potential unchanged. -/
theorem Phi_step (σ : Equiv.Perm (Fin (n - 1))) (t : Fin (n - 1)) {g h : Word n}
    (hg : ∀ p, p ≠ lift (σ t) → g p = h p)
    (hkey : ind (bond (lift (σ t)) g) + ind (alone (lift (σ t)) g) =
      ind (bond (prev (lift (σ t))) h) + ind (alone (lift (σ t)) h))
    (hbl : (blocks g : ℤ) - blocks h = ind (alone (lift (σ t)) g) - ind (alone (lift (σ t)) h)) :
    Phi σ (t.val + 1) g = Phi σ t.val h := by
  have hiv : (lift (σ t)).val = (σ t).val + 1 := rfl
  have hi : 1 ≤ (lift (σ t)).val := by omega
  have hprev : (prev (lift (σ t))).val = (σ t).val := by
    show (σ t).val + 1 - 1 = (σ t).val; omega
  have hterm : ∀ j : Fin n, alpha σ j.val (t.val + 1) * ind (bond j g) -
      alpha σ j.val t.val * ind (bond j h) =
      (if j = lift (σ t) then ind (bond (lift (σ t)) g) else 0) -
      (if j = prev (lift (σ t)) then ind (bond (prev (lift (σ t))) h) else 0) := by
    intro j
    have hA := alpha_succ σ t j.val
    by_cases hji : j = lift (σ t)
    · have hjv : j.val = (σ t).val + 1 := by rw [hji, hiv]
      have h0 : alpha σ j.val t.val = 0 := by rw [hjv]; exact alpha_self σ t
      have h1 : alpha σ j.val (t.val + 1) = 1 := by rw [hA, h0]; split_ifs <;> omega
      have hjp : ¬j = prev (lift (σ t)) := fun e => by have := congrArg Fin.val e; omega
      rw [h1, h0, if_pos hji, if_neg hjp, hji]; ring
    · by_cases hjp : j = prev (lift (σ t))
      · have hjv : j.val = (σ t).val := by rw [hjp, hprev]
        have h0 : alpha σ j.val t.val = 1 := by rw [hjv]; exact alpha_prev σ t
        have h1 : alpha σ j.val (t.val + 1) = 0 := by rw [hA, h0]; split_ifs <;> omega
        rw [h1, h0, if_neg hji, if_pos hjp, hjp]; ring
      · have hjv1 : j.val ≠ (σ t).val + 1 := fun e => hji (Fin.ext (e.trans hiv.symm))
        have hjv2 : j.val + 1 ≠ (σ t).val + 1 := fun e => hjp (Fin.ext (by omega))
        have h1 : alpha σ j.val (t.val + 1) = alpha σ j.val t.val := by
          rw [hA]; split_ifs <;> omega
        have hb : bond j g ↔ bond j h := by
          unfold bond
          rw [hg j hji, hg (next j) (next_ne_of hi hjv2)]
        rw [h1, if_neg hji, if_neg hjp, hb]; ring
  have hS : ∑ j : Fin n, alpha σ j.val (t.val + 1) * ind (bond j g) -
      ∑ j : Fin n, alpha σ j.val t.val * ind (bond j h) =
      ind (bond (lift (σ t)) g) - ind (bond (prev (lift (σ t))) h) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ => hterm j),
      Finset.sum_sub_distrib]
    simp
  unfold Phi
  linarith

/-- Over one round the potential is unchanged. -/
theorem Phi_round {K : ℕ} {S : Prop} (σ : Equiv.Perm (Fin (n - 1))) {f : Word n}
    (hf : f ∈ Fam n K S) :
    ∀ s, s ≤ n - 1 → Phi σ s (roundPrefix (Fam n K S) K σ f s) = Phi σ 0 f
  | 0, _ => rfl
  | s + 1, hs => by
    have hlt : s < n - 1 := by omega
    have hmem := roundPrefix_mem σ hf s
    rw [roundPrefix_succ, dif_pos hlt, ← Phi_round σ hf s (by omega)]
    have hi : 1 ≤ (lift (σ ⟨s, hlt⟩)).val := by
      show 1 ≤ (σ ⟨s, hlt⟩).val + 1; omega
    exact Phi_step σ ⟨s, hlt⟩
      (fun p hp => whirlAt_apply_ne hmem (Fam_cod hmem _) hp)
      (key_lemma hmem hi) (blocks_whirlAt hmem _)

theorem sum_ite_val {c : ℕ} (hc : c < n) (F : Fin n → ℤ) :
    (∑ x : Fin n, if x.val = c then F x else 0) = F ⟨c, hc⟩ := by
  rw [Finset.sum_eq_single ⟨c, hc⟩]
  · exact if_pos rfl
  · intro b _ hb; exact if_neg (fun h => hb (Fin.ext h))
  · intro h; exact absurd (mem_univ _) h

/-- Comparing the potential at the end and at the start of a round on the same word. -/
theorem Phi_boundary (σ : Equiv.Perm (Fin (n - 1))) (hn : 2 ≤ n) (h : Word n) :
    Phi σ (n - 1) h = Phi σ 0 h - ind (bond ⟨0, by omega⟩ h) +
      ind (bond ⟨n - 1, by omega⟩ h) := by
  have hterm : ∀ j : Fin n, alpha σ j.val (n - 1) * ind (bond j h) -
      alpha σ j.val 0 * ind (bond j h) =
      (if j.val = n - 1 then ind (bond j h) else 0) -
        (if j.val = 0 then ind (bond j h) else 0) := by
    intro j
    have hj := j.isLt
    have hdiff : alpha σ j.val (n - 1) - alpha σ j.val 0 =
        (if j.val = n - 1 then 1 else 0) - (if j.val = 0 then 1 else 0) := by
      unfold alpha
      rw [D_full σ hn, D_full σ hn, D_zero, D_zero]
      have c0 : ¬j.val + 1 = 0 := by omega
      by_cases hz : j.val = 0
      · have c1 : j.val + 1 < n := by omega
        have c2 : ¬j.val = n - 1 := by omega
        simp only [if_pos hz, if_neg c0, if_pos c1, if_neg c2]
        ring
      · have c3 : j.val < n := hj
        by_cases hl : j.val = n - 1
        · have c4 : ¬j.val + 1 < n := by omega
          simp only [if_neg hz, if_neg c0, if_pos c3, if_neg c4, if_pos hl]
          ring
        · have c4 : j.val + 1 < n := by omega
          simp only [if_neg hz, if_neg c0, if_pos c3, if_pos c4, if_neg hl]
          ring
    rw [← sub_mul, hdiff]
    split_ifs <;> ring
  have hS : Phi σ (n - 1) h - Phi σ 0 h =
      ind (bond ⟨n - 1, by omega⟩ h) - ind (bond ⟨0, by omega⟩ h) := by
    have e : Phi σ (n - 1) h - Phi σ 0 h = ∑ j : Fin n, alpha σ j.val (n - 1) * ind (bond j h) -
        ∑ j : Fin n, alpha σ j.val 0 * ind (bond j h) := by
      unfold Phi; ring
    rw [e, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ => hterm j),
      Finset.sum_sub_distrib, sum_ite_val (c := n - 1) (by omega) (fun j => ind (bond j h)),
      sum_ite_val (c := 0) (by omega) (fun j => ind (bond j h))]
  linarith

theorem bond_zero_iff (hn : 2 ≤ n) {h : Word n} (hRG : IsRG h) :
    bond ⟨0, by omega⟩ h ↔ h ⟨1, by omega⟩ = 0 := by
  unfold bond
  rw [next_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl, hRG.apply_zero ⟨0, by omega⟩ rfl]
  exact eq_comm

theorem bond_last_iff (hn : 2 ≤ n) {h : Word n} (hRG : IsRG h) :
    bond ⟨n - 1, by omega⟩ h ↔ h ⟨n - 1, by omega⟩ = 0 := by
  unfold bond
  rw [next_eq_zero (i := ⟨n - 1, by omega⟩) (by show n - 1 + 1 = n; omega),
    hRG.apply_zero ⟨0, by omega⟩ rfl]

/-! ## Homomesy -/

theorem orbit_balance {K : ℕ} {S : Prop} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1)))
    {f : Word n} (hf : f ∈ Fam n K S) {L : ℕ} (hL : (whirl (Fam n K S) K σ)^[L] f = f) :
    ∑ r ∈ range L, ind (((whirl (Fam n K S) K σ)^[r] f) ⟨1, by omega⟩ = 0) =
      ∑ r ∈ range L, ind (((whirl (Fam n K S) K σ)^[r] f) ⟨n - 1, by omega⟩ = 0) := by
  have hmem : ∀ r, (whirl (Fam n K S) K σ)^[r] f ∈ Fam n K S := by
    intro r
    induction r with
    | zero => exact hf
    | succ r ih => rw [iterate_succ_apply']; exact roundPrefix_mem σ ih (n - 1)
  have hstep : ∀ r, Phi σ 0 ((whirl (Fam n K S) K σ)^[r + 1] f) =
      Phi σ 0 ((whirl (Fam n K S) K σ)^[r] f) +
        ind (bond ⟨0, by omega⟩ ((whirl (Fam n K S) K σ)^[r + 1] f)) -
        ind (bond ⟨n - 1, by omega⟩ ((whirl (Fam n K S) K σ)^[r + 1] f)) := by
    intro r
    have h1 : Phi σ (n - 1) ((whirl (Fam n K S) K σ)^[r + 1] f) =
        Phi σ 0 ((whirl (Fam n K S) K σ)^[r] f) := by
      rw [iterate_succ_apply']; exact Phi_round σ (hmem r) (n - 1) le_rfl
    have h2 := Phi_boundary σ hn ((whirl (Fam n K S) K σ)^[r + 1] f)
    linarith
  have htel : ∑ r ∈ range L, (ind (bond ⟨0, by omega⟩ ((whirl (Fam n K S) K σ)^[r + 1] f)) -
      ind (bond ⟨n - 1, by omega⟩ ((whirl (Fam n K S) K σ)^[r + 1] f))) = 0 := by
    have := Finset.sum_range_sub (fun r => Phi σ 0 ((whirl (Fam n K S) K σ)^[r] f)) L
    simp only [hL, iterate_zero_apply, sub_self] at this
    exact (Finset.sum_congr rfl fun r _ => by rw [hstep r]; ring).trans this
  have hshift : ∀ G : ℕ → ℤ, G L = G 0 → ∑ r ∈ range L, G (r + 1) = ∑ r ∈ range L, G r := by
    intro G hG
    have h1 := Finset.sum_range_succ' G L
    have h2 := Finset.sum_range_succ G L
    linarith
  rw [Finset.sum_sub_distrib] at htel
  have e0 : ∑ r ∈ range L, ind (bond ⟨0, by omega⟩ ((whirl (Fam n K S) K σ)^[r + 1] f)) =
      ∑ r ∈ range L, ind (bond ⟨0, by omega⟩ ((whirl (Fam n K S) K σ)^[r] f)) :=
    hshift (fun r => ind (bond ⟨0, by omega⟩ ((whirl (Fam n K S) K σ)^[r] f)))
      (by simp only [hL, iterate_zero_apply])
  have e1 : ∑ r ∈ range L, ind (bond ⟨n - 1, by omega⟩ ((whirl (Fam n K S) K σ)^[r + 1] f)) =
      ∑ r ∈ range L, ind (bond ⟨n - 1, by omega⟩ ((whirl (Fam n K S) K σ)^[r] f)) :=
    hshift (fun r => ind (bond ⟨n - 1, by omega⟩ ((whirl (Fam n K S) K σ)^[r] f)))
      (by simp only [hL, iterate_zero_apply])
  calc ∑ r ∈ range L, ind (((whirl (Fam n K S) K σ)^[r] f) ⟨1, by omega⟩ = 0)
      = ∑ r ∈ range L, ind (bond ⟨0, by omega⟩ ((whirl (Fam n K S) K σ)^[r] f)) :=
        Finset.sum_congr rfl fun r _ => by rw [bond_zero_iff hn (mem_Fam.mp (hmem r)).1]
    _ = ∑ r ∈ range L, ind (bond ⟨n - 1, by omega⟩ ((whirl (Fam n K S) K σ)^[r] f)) := by
        linarith
    _ = ∑ r ∈ range L, ind (((whirl (Fam n K S) K σ)^[r] f) ⟨n - 1, by omega⟩ = 0) :=
        Finset.sum_congr rfl fun r _ => by rw [bond_last_iff hn (mem_Fam.mp (hmem r)).1]

theorem card_eq_sum_ind {L : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (((range L).filter P).card : ℤ) = ∑ r ∈ range L, ind (P r) := by
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun r _ => (ind_eq_ite (P r)).symm

/-- Conjecture 3.19 on a general family `Fam n K S`. -/
theorem conjecture_3_19_Fam {K : ℕ} {S : Prop} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1)))
    {f : Word n} (hf : f ∈ Fam n K S) {L : ℕ} (hL : (whirl (Fam n K S) K σ)^[L] f = f) :
    ((range L).filter (fun r => ((whirl (Fam n K S) K σ)^[r] f) ⟨1, by omega⟩ = 0)).card =
      ((range L).filter
        (fun r => ((whirl (Fam n K S) K σ)^[r] f) ⟨n - 1, by omega⟩ = 0)).card := by
  have h := orbit_balance hn σ hf hL
  have e1 := card_eq_sum_ind (L := L)
    (fun r => ((whirl (Fam n K S) K σ)^[r] f) ⟨1, by omega⟩ = 0)
  have e2 := card_eq_sum_ind (L := L)
    (fun r => ((whirl (Fam n K S) K σ)^[r] f) ⟨n - 1, by omega⟩ = 0)
  exact_mod_cast e1.trans (h.trans e2.symm)

theorem orbit_card_eq {W : Word n → Word n} {f : Word n} (P Q : Word n → Prop)
    [DecidablePred P] [DecidablePred Q]
    (h : ((range (minimalPeriod W f)).filter (fun r => P (W^[r] f))).card =
      ((range (minimalPeriod W f)).filter (fun r => Q (W^[r] f))).card) :
    (((range (minimalPeriod W f)).image (fun r => W^[r] f)).filter P).card =
      (((range (minimalPeriod W f)).image (fun r => W^[r] f)).filter Q).card := by
  have hinj : Set.InjOn (fun r => W^[r] f) ↑(range (minimalPeriod W f)) :=
    fun a ha b hb hab => iterate_injOn_Iio_minimalPeriod
      (Set.mem_Iio.mpr (mem_range.mp (mem_coe.mp ha)))
      (Set.mem_Iio.mpr (mem_range.mp (mem_coe.mp hb))) hab
  rw [filter_image, filter_image,
    card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset (fun r => P (W^[r] f)) _))),
    card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset (fun r => Q (W^[r] f)) _)))]
  exact h

theorem conjecture_3_19_Fam_orbit {K : ℕ} {S : Prop} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin (n - 1))) {f : Word n} (hf : f ∈ Fam n K S) :
    0 < minimalPeriod (whirl (Fam n K S) K σ) f ∧
      (((range (minimalPeriod (whirl (Fam n K S) K σ) f)).image
        (fun r => (whirl (Fam n K S) K σ)^[r] f)).filter
          (fun g => g ⟨1, by omega⟩ = 0)).card =
      (((range (minimalPeriod (whirl (Fam n K S) K σ) f)).image
        (fun r => (whirl (Fam n K S) K σ)^[r] f)).filter
          (fun g => g ⟨n - 1, by omega⟩ = 0)).card :=
  ⟨minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_whirl σ hf),
    orbit_card_eq _ _ (conjecture_3_19_Fam hn σ hf iterate_minimalPeriod)⟩

/-- **Joseph–Propp–Roby Conjecture 3.19 for `RGnc(n)`.** For every order `σ` and every periodic
trajectory `f, w_σ f, …, w_σ^{L-1} f` (`w_σ^L f = f`), the number of words with `f(2) = 1`
equals the number with `f(n) = 1`. -/
theorem joseph_propp_roby_conjecture_3_19_rgnc (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n - 1)))
    {f : Word n} (hf : f ∈ RGnc n) {L : ℕ} (hL : (whirl (RGnc n) n σ)^[L] f = f) :
    ((range L).filter (fun r => ((whirl (RGnc n) n σ)^[r] f) ⟨1, by omega⟩ = 0)).card =
      ((range L).filter (fun r => ((whirl (RGnc n) n σ)^[r] f) ⟨n - 1, by omega⟩ = 0)).card :=
  conjecture_3_19_Fam hn σ hf hL

/-- **Joseph–Propp–Roby Conjecture 3.19 for `RGnc(n, k)`**, every `k` and every order `σ`
(Theorem 3.18 is the case `σ = id`). -/
theorem joseph_propp_roby_conjecture_3_19_rgnck (hn : 2 ≤ n) (k : ℕ)
    (σ : Equiv.Perm (Fin (n - 1))) {f : Word n} (hf : f ∈ RGncK n k) {L : ℕ}
    (hL : (whirl (RGncK n k) k σ)^[L] f = f) :
    ((range L).filter (fun r => ((whirl (RGncK n k) k σ)^[r] f) ⟨1, by omega⟩ = 0)).card =
      ((range L).filter
        (fun r => ((whirl (RGncK n k) k σ)^[r] f) ⟨n - 1, by omega⟩ = 0)).card :=
  conjecture_3_19_Fam hn σ hf hL

/-- Conjecture 3.19 for `RGnc(n)`, stated on the `w_σ`-orbit of `f` as a set of words. -/
theorem joseph_propp_roby_conjecture_3_19_rgnc_orbit (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin (n - 1))) {f : Word n} (hf : f ∈ RGnc n) :
    0 < minimalPeriod (whirl (RGnc n) n σ) f ∧
      (((range (minimalPeriod (whirl (RGnc n) n σ) f)).image
        (fun r => (whirl (RGnc n) n σ)^[r] f)).filter
          (fun g => g ⟨1, by omega⟩ = 0)).card =
      (((range (minimalPeriod (whirl (RGnc n) n σ) f)).image
        (fun r => (whirl (RGnc n) n σ)^[r] f)).filter
          (fun g => g ⟨n - 1, by omega⟩ = 0)).card :=
  conjecture_3_19_Fam_orbit hn σ hf

/-- Conjecture 3.19 for `RGnc(n, k)`, stated on the `w_σ`-orbit of `f` as a set of words. -/
theorem joseph_propp_roby_conjecture_3_19_rgnck_orbit (hn : 2 ≤ n) (k : ℕ)
    (σ : Equiv.Perm (Fin (n - 1))) {f : Word n} (hf : f ∈ RGncK n k) :
    0 < minimalPeriod (whirl (RGncK n k) k σ) f ∧
      (((range (minimalPeriod (whirl (RGncK n k) k σ) f)).image
        (fun r => (whirl (RGncK n k) k σ)^[r] f)).filter
          (fun g => g ⟨1, by omega⟩ = 0)).card =
      (((range (minimalPeriod (whirl (RGncK n k) k σ) f)).image
        (fun r => (whirl (RGncK n k) k σ)^[r] f)).filter
          (fun g => g ⟨n - 1, by omega⟩ = 0)).card :=
  conjecture_3_19_Fam_orbit hn σ hf

end JosephProppRobyRGnc
