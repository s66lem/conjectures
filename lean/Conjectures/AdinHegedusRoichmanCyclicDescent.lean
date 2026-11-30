import Mathlib

/-!
# Adin–Hegedüs–Roichman, Conjecture 7.12: rotation-invariant cyclic descent images

R. M. Adin, P. Hegedüs, Y. Roichman, *Higher Lie characters and cyclic descent extension on
conjugacy classes*, Algebraic Combinatorics 6(6) (2023) 1557–1591, doi:10.5802/alco.323,
arXiv:1909.04460.

For `π ∈ S_n`, Cellini's cyclic descent set is `cDes(π) = {i ∈ [n] : π(i) > π(i+1)}` with
`π(n+1) = π(1)`.

> **Conjecture 7.12.** For `n > 1`, the image of Cellini's cyclic descent map on a conjugacy
> class `C` is invariant under cyclic rotation if and only if `n ∈ {3, 4}` and `C` is the
> conjugacy class of `(n-1)`-cycles.

`adin_hegedus_roichman_conjecture_7_12` proves the conjecture.

## Conventions

Positions are `Fin n`, 0-indexed: `i ∈ cdes σ ↔ σ (finRotate n i) < σ i`, where
`finRotate n i = i + 1 (mod n)`. `rot D` is the rotation `D + 1` of a set of positions, and
`cdesImage π` is the image of `cdes` on the conjugacy class of `π`.

## Proof outline

* `exists_grass`: every conjugacy class contains a permutation `σ` that is increasing on the
  positions `[0, ℓ)` and `[ℓ, n)`, where `ℓ` is the number of nontrivial cycles. It is built by
  inserting one point at a time (`ins`), adding cycles from the longest to the shortest, then
  appending fixed points.

* For such `σ ≠ 1`, `cdes σ` is `{ℓ-1}` or `{ℓ-1, n-1}`.
* Rotation closure applied to a singleton reaches `{n-1}`, the descent set of the identity only
  (`eq_one_of_cdes`).
* Closure under `D ↦ D + 1` on a finite set gives closure under `D ↦ D - 1` (`back_closed`).
* `card_cycleType_le`: if `cdes σ ⊆ {d-1, n-2}` then `σ` has at most `d` nontrivial cycles. This
  excludes the rotation `{ℓ-2, n-2}` of `{ℓ-1, n-1}` when `ℓ ≥ 2`.
* `ℓ = 1`, a `k`-cycle with fixed points: the rotation `{0, 1}` forces `k ≥ n - 1`
  (`card_support_ge`). For `k = n - 1` and `n ≥ 5`, the witness `wit` has descent set
  `{0, 1, n-1}`, whose rotation `{n-2, n-1, 0}` is the descent set of no cycle
  (`not_isCycle_of_cdes`).
* `n = 3, 4`: the two exceptional classes are closed (`decide`).
-/

namespace AdinHegedusRoichmanCyclicDescent

open Equiv Equiv.Perm Finset

/-! ## Definitions -/

/-- Cellini's cyclic descent set, 0-indexed: `i` is a cyclic descent of `σ` when
`σ (i + 1) < σ i`, positions read modulo `n`. -/
def cdes {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => σ (finRotate n i) < σ i

/-- Cyclic rotation `D ↦ D + 1` of a set of positions. -/
def rot {n : ℕ} (D : Finset (Fin n)) : Finset (Fin n) :=
  D.map (finRotate n).toEmbedding

/-- The image of `cdes` on the conjugacy class of `π`. -/
def cdesImage {n : ℕ} (π : Perm (Fin n)) : Set (Finset (Fin n)) :=
  {D | ∃ σ, IsConj π σ ∧ cdes σ = D}

/-- The image of `cdes` on the conjugacy class of `π` is invariant under cyclic rotation. -/
def RotClosed {n : ℕ} (π : Perm (Fin n)) : Prop :=
  ∀ D ∈ cdesImage π, rot D ∈ cdesImage π

variable {n : ℕ}

/-! ## Positions and rotation -/

theorem mem_cdes {σ : Perm (Fin n)} {i : Fin n} : i ∈ cdes σ ↔ σ (finRotate n i) < σ i := by
  simp [cdes]

theorem finRotate_val (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last m
    · subst h; simp
    · have h' : ¬ (i.val + 1 = m + 1) := fun h' => h (Fin.ext (by simp; omega))
      rw [if_neg h, if_neg h']

theorem finRotate_mk (i : ℕ) (h : i + 1 < n) : finRotate n ⟨i, by omega⟩ = ⟨i + 1, h⟩ :=
  Fin.ext (by rw [finRotate_val]; exact if_neg (show ¬ (i + 1 = n) by omega))

theorem finRotate_last' (h : 1 ≤ n) : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ :=
  Fin.ext (by rw [finRotate_val]; exact if_pos (show n - 1 + 1 = n by omega))

theorem mem_cdes_mk {σ : Perm (Fin n)} (i : ℕ) (hi : i + 1 < n) :
    (⟨i, by omega⟩ : Fin n) ∈ cdes σ ↔ σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩ := by
  rw [mem_cdes, finRotate_mk i hi]

theorem mem_cdes_last {σ : Perm (Fin n)} (h : 1 ≤ n) :
    (⟨n - 1, by omega⟩ : Fin n) ∈ cdes σ ↔ σ ⟨0, by omega⟩ < σ ⟨n - 1, by omega⟩ := by
  rw [mem_cdes, finRotate_last' h]

theorem mem_rot_iff {D : Finset (Fin n)} {i : Fin n} : finRotate n i ∈ rot D ↔ i ∈ D :=
  Finset.mem_map' _

theorem rot_singleton (i : Fin n) : rot {i} = {finRotate n i} := by simp [rot]

/-- An ascent at a position that is not a cyclic descent. -/
theorem asc {σ : Perm (Fin n)} {i : ℕ} (hi : i + 1 < n) (h : (⟨i, by omega⟩ : Fin n) ∉ cdes σ) :
    σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩ := by
  rw [mem_cdes_mk i hi, not_lt] at h
  refine lt_of_le_of_ne h fun he => ?_
  have := congrArg Fin.val (σ.injective he)
  exact absurd this (show ¬ (i = i + 1) by omega)

/-- `σ (n - 1) < σ 0` when `n - 1` is not a cyclic descent. -/
theorem last_lt {σ : Perm (Fin n)} (h1 : 2 ≤ n) (h : (⟨n - 1, by omega⟩ : Fin n) ∉ cdes σ) :
    σ ⟨n - 1, by omega⟩ < σ ⟨0, by omega⟩ := by
  rw [mem_cdes_last (by omega), not_lt] at h
  refine lt_of_le_of_ne h fun he => ?_
  have := congrArg Fin.val (σ.injective he)
  exact absurd this (show ¬ (n - 1 = 0) by omega)

/-! ## Monotone blocks -/

theorem mono_of_succ {f : Fin n → Fin n} {lo hi : ℕ}
    (h : ∀ i : ℕ, ∀ hi1 : i + 1 < n, lo ≤ i → i + 1 < hi → f ⟨i, by omega⟩ < f ⟨i + 1, hi1⟩) :
    ∀ i j : Fin n, lo ≤ i.val → i < j → j.val < hi → f i < f j := by
  intro i j hlo hij hj
  suffices ∀ j : ℕ, ∀ hjn : j < n, i.val < j → j < hi → f i < f ⟨j, hjn⟩ from
    this j.val j.isLt hij hj
  intro j
  induction j with
  | zero => intro _ h; omega
  | succ j ih =>
    intro hjn hij hj
    have step := h j hjn (by omega) hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
    · exact lt_trans (ih (by omega) hlt (by omega)) step
    · have : i = ⟨j, by omega⟩ := Fin.ext heq
      rw [this]; exact step

theorem gap_of_mono {f : Fin n → Fin n} {lo hi : ℕ}
    (hm : ∀ i j : Fin n, lo ≤ i.val → i < j → j.val < hi → f i < f j) :
    ∀ i j : Fin n, lo ≤ i.val → i ≤ j → j.val < hi → (f i).val + (j.val - i.val) ≤ (f j).val := by
  intro i j hlo hij hj
  suffices ∀ j : ℕ, ∀ hjn : j < n, i.val ≤ j → j < hi →
      (f i).val + (j - i.val) ≤ (f ⟨j, hjn⟩).val from this j.val j.isLt hij hj
  intro j
  induction j with
  | zero =>
    intro hjn hij _
    have : i = ⟨0, hjn⟩ := Fin.ext (show i.val = 0 by omega)
    subst this; simp
  | succ j ih =>
    intro hjn hij hj
    rcases Nat.lt_or_eq_of_le hij with hlt | heq
    · have h1 := ih (by omega) (by omega) (by omega)
      have h2 := hm ⟨j, by omega⟩ ⟨j + 1, hjn⟩ (show lo ≤ j by omega)
        (Fin.lt_def.2 (show j < j + 1 by omega)) hj
      rw [Fin.lt_def] at h2
      omega
    · have : i = ⟨j + 1, hjn⟩ := Fin.ext heq
      subst this; simp

/-- Values below `v` placed in an increasing block of positions starting at `lo` occupy the
first `v` positions of the block, in order. -/
theorem isl {σ : Perm (Fin n)} {lo hi v : ℕ} (hv : v ≤ n)
    (hm : ∀ i j : Fin n, lo ≤ i.val → i < j → j.val < hi → σ i < σ j)
    (hloc : ∀ u : Fin n, u.val < v → lo ≤ (σ.symm u).val ∧ (σ.symm u).val < hi) :
    ∀ t, t < v → ∃ h : lo + t < n, lo + t < hi ∧ (σ ⟨lo + t, h⟩).val = t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  have hu : t < n := by omega
  obtain ⟨hm1, hm2⟩ := hloc ⟨t, hu⟩ ht
  have hσm : σ (σ.symm ⟨t, hu⟩) = ⟨t, hu⟩ := σ.apply_symm_apply _
  have key : (σ.symm ⟨t, hu⟩).val = lo + t := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨h1, -, h2⟩ := ih ((σ.symm ⟨t, hu⟩).val - lo) (by omega) (by omega)
      have hpos : (⟨lo + ((σ.symm ⟨t, hu⟩).val - lo), h1⟩ : Fin n) = σ.symm ⟨t, hu⟩ :=
        Fin.ext (show lo + ((σ.symm ⟨t, hu⟩).val - lo) = (σ.symm ⟨t, hu⟩).val by omega)
      rw [hpos, hσm] at h2
      change t = (σ.symm ⟨t, hu⟩).val - lo at h2
      omega
    · have hp : lo + t < n := by omega
      have hlt' : σ ⟨lo + t, hp⟩ < σ (σ.symm ⟨t, hu⟩) :=
        hm _ _ (show lo ≤ lo + t by omega) (Fin.lt_def.2 hgt) hm2
      rw [hσm, Fin.lt_def] at hlt'
      change (σ ⟨lo + t, hp⟩).val < t at hlt'
      obtain ⟨h1, -, h2⟩ := ih (σ ⟨lo + t, hp⟩).val hlt' (by omega)
      have hinj : (⟨lo + (σ ⟨lo + t, hp⟩).val, h1⟩ : Fin n) = ⟨lo + t, hp⟩ :=
        σ.injective (Fin.ext h2)
      have := congrArg Fin.val hinj
      change lo + (σ ⟨lo + t, hp⟩).val = lo + t at this
      omega
  refine ⟨by omega, by omega, ?_⟩
  have : (⟨lo + t, by omega⟩ : Fin n) = σ.symm ⟨t, hu⟩ := Fin.ext key.symm
  rw [this, hσm]

/-- A permutation without cyclic descents other than `n - 1` is the identity. -/
theorem eq_one_of_cdes {σ : Perm (Fin n)} (h : ∀ i ∈ cdes σ, i.val + 1 = n) : σ = 1 := by
  have hm : ∀ i j : Fin n, 0 ≤ i.val → i < j → j.val < n → σ i < σ j :=
    mono_of_succ (fun i hi1 _ _ => asc hi1 (fun hm => by have := h _ hm; change i + 1 = n at this; omega))
  have key := isl (σ := σ) (lo := 0) (hi := n) (v := n) le_rfl hm
    (fun u _ => ⟨Nat.zero_le _, (σ.symm u).isLt⟩)
  refine Equiv.ext fun i => Fin.ext ?_
  obtain ⟨_, _, h2⟩ := key i.val i.isLt
  have e : (⟨0 + i.val, by omega⟩ : Fin n) = i := Fin.ext (show 0 + i.val = i.val by omega)
  rw [e] at h2
  rw [Perm.one_apply]
  exact h2

theorem cdes_one (hn : 2 ≤ n) : cdes (1 : Perm (Fin n)) = {⟨n - 1, by omega⟩} := by
  ext i
  have := i.isLt
  rw [mem_cdes, Perm.one_apply, Perm.one_apply, Fin.lt_def, finRotate_val, Finset.mem_singleton,
    Fin.ext_iff]
  change _ ↔ i.val = n - 1
  split_ifs <;> first | contradiction | (constructor <;> intro <;> omega)

/-! ## Inserting points -/

/-- Insert a new fixed point at position `x`, relabelling the old points by `x.succAbove`. -/
def extFix {M : ℕ} (x : Fin (M + 1)) (σ : Perm (Fin M)) : Perm (Fin (M + 1)) :=
  σ.extendDomain (finSuccAboveEquiv x)

theorem extFix_self {M : ℕ} (x : Fin (M + 1)) (σ : Perm (Fin M)) : extFix x σ x = x :=
  extendDomain_apply_not_subtype _ _ (by simp)

theorem extFix_succAbove {M : ℕ} (x : Fin (M + 1)) (σ : Perm (Fin M)) (q : Fin M) :
    extFix x σ (x.succAbove q) = x.succAbove (σ q) := by
  have := extendDomain_apply_image σ (finSuccAboveEquiv x) q
  simpa [extFix, finSuccAboveEquiv_apply] using this

theorem cycleType_extFix {M : ℕ} (x : Fin (M + 1)) (σ : Perm (Fin M)) :
    (extFix x σ).cycleType = σ.cycleType :=
  cycleType_extendDomain _

theorem card_support_extFix {M : ℕ} (x : Fin (M + 1)) (σ : Perm (Fin M)) :
    #(extFix x σ).support = #σ.support := by
  rw [← sum_cycleType, ← sum_cycleType, cycleType_extFix]

/-- Insert a new point `x` into the cycle of `σ` through `p`, right after `p`. -/
def ins {M : ℕ} (x : Fin (M + 1)) (p : Fin M) (σ : Perm (Fin M)) : Perm (Fin (M + 1)) :=
  extFix x σ * swap x (x.succAbove p)

theorem ins_self {M : ℕ} (x : Fin (M + 1)) (p : Fin M) (σ : Perm (Fin M)) :
    ins x p σ x = x.succAbove (σ p) := by
  rw [ins, Perm.mul_apply, swap_apply_left, extFix_succAbove]

theorem ins_p {M : ℕ} (x : Fin (M + 1)) (p : Fin M) (σ : Perm (Fin M)) :
    ins x p σ (x.succAbove p) = x := by
  rw [ins, Perm.mul_apply, swap_apply_right, extFix_self]

theorem ins_q {M : ℕ} (x : Fin (M + 1)) (p : Fin M) (σ : Perm (Fin M)) {q : Fin M}
    (hq : q ≠ p) : ins x p σ (x.succAbove q) = x.succAbove (σ q) := by
  rw [ins, Perm.mul_apply, swap_apply_of_ne_of_ne (Fin.succAbove_ne x q)
    (fun h => hq (Fin.succAbove_right_injective h)), extFix_succAbove]

theorem succAbove_val {M : ℕ} (x : Fin (M + 1)) (q : Fin M) :
    (x.succAbove q).val = if q.val < x.val then q.val else q.val + 1 := by
  by_cases h : q.val < x.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa using h)), if_pos h]
    simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp; omega)), if_neg h]
    simp

/-- Inserting a fixed point `x` of a cycle `c` after a moved point `y` gives a cycle. -/
theorem grow_cycle {α : Type*} [DecidableEq α] [Fintype α] {c : Perm α} (hc : c.IsCycle)
    {x y : α} (hx : c x = x) (hy : c y ≠ y) :
    (c * swap x y).IsCycle ∧ (c * swap x y).support = insert x c.support := by
  have hxy : x ≠ y := by rintro rfl; exact hy hx
  have dy : (c * swap x y) y = x := by rw [Perm.mul_apply, swap_apply_right, hx]
  have dx : (c * swap x y) x = c y := by rw [Perm.mul_apply, swap_apply_left]
  have dw : ∀ w, w ≠ x → w ≠ y → (c * swap x y) w = c w := fun w h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hcyx : c y ≠ x := fun h => hxy (c.injective (hx.trans h.symm))
  refine ⟨⟨x, by rw [dx]; exact hcyx, fun w hw => ?_⟩, ?_⟩
  · have key : ∀ k : ℕ, (c * swap x y).SameCycle x ((c ^ k) y) := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, Perm.one_apply]
        exact SameCycle.symm (show (c * swap x y).SameCycle y x from ⟨1, by rw [zpow_one, dy]⟩)
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        by_cases hk : (c ^ k) y = y
        · rw [hk, ← dx]
          exact sameCycle_apply_right.2 (SameCycle.refl _ _)
        · have hkx : (c ^ k) y ≠ x := fun h =>
            hxy ((c ^ k).injective ((pow_apply_eq_self_of_apply_eq_self hx k).trans h.symm))
          rw [← dw _ hkx hk]
          exact sameCycle_apply_right.2 ih
    by_cases h1 : w = x
    · rw [h1]
    by_cases h2 : w = y
    · rw [h2]; simpa using key 0
    have hcw : c w ≠ w := by rwa [← dw w h1 h2]
    obtain ⟨k, -, hk⟩ := (hc.sameCycle hy hcw).exists_pow_eq'
    rw [← hk]; exact key k
  · ext w
    simp only [mem_support, Finset.mem_insert]
    by_cases h1 : w = x
    · rw [h1, dx]; simp [hcyx]
    · by_cases h2 : w = y
      · rw [h2, dy]; simp [hy, hxy]
      · rw [dw w h1 h2]; simp [h1]

/-! ## Two-block (Grassmannian) representatives -/

/-- `σ` is increasing on the positions `[0, b)` and on the positions `[b, n)`. -/
def Grass (σ : Perm (Fin n)) (b : ℕ) : Prop :=
  ∀ i j : Fin n, i < j → (j.val < b ∨ b ≤ i.val) → σ i < σ j

theorem extFix_zero_succ {M : ℕ} (τ : Perm (Fin M)) (q : Fin M) : extFix 0 τ q.succ = (τ q).succ := by
  have := extFix_succAbove (0 : Fin (M + 1)) τ q
  simpa using this

theorem grass_extFix_zero {M ℓ : ℕ} {τ : Perm (Fin M)} (hG : Grass τ ℓ) :
    Grass (extFix 0 τ) (ℓ + 1) := by
  intro i j hij hb
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact absurd hij (Fin.not_lt_zero _)
  rw [extFix_zero_succ]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · rw [extFix_self]; exact Fin.succ_pos _
  rw [extFix_zero_succ, Fin.succ_lt_succ_iff]
  rw [Fin.succ_lt_succ_iff] at hij
  apply hG i' j' hij
  simp only [Fin.val_succ] at hb
  omega

theorem extFix_last_castSucc {M : ℕ} (σ : Perm (Fin M)) (q : Fin M) :
    extFix (Fin.last M) σ q.castSucc = (σ q).castSucc := by
  have := extFix_succAbove (Fin.last M) σ q
  simpa using this

theorem grass_extFix_last {M b : ℕ} {σ : Perm (Fin M)} (hG : Grass σ b) :
    Grass (extFix (Fin.last M) σ) b := by
  intro i j hij hc
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [extFix_last_castSucc, extFix_last_castSucc, Fin.castSucc_lt_castSucc_iff]
      rw [Fin.castSucc_lt_castSucc_iff] at hij
      exact hG i' j' hij (by simpa using hc)
    · exact absurd hij (not_lt.2 (Fin.le_last _))
  · rw [extFix_self]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · rw [extFix_last_castSucc]; exact Fin.castSucc_lt_last _
    · exact absurd hij (lt_irrefl _)

/-- Appending fixed points keeps the two-block shape and the cycle type. -/
theorem pad {M b : ℕ} (σ : Perm (Fin M)) (hG : Grass σ b) :
    ∀ n', M ≤ n' → ∃ σ' : Perm (Fin n'), Grass σ' b ∧ σ'.cycleType = σ.cycleType := by
  intro n' h
  induction n', h using Nat.le_induction with
  | base => exact ⟨σ, hG, rfl⟩
  | succ n' _ ih =>
    obtain ⟨σ', hG', hc⟩ := ih
    exact ⟨extFix (Fin.last n') σ', grass_extFix_last hG', by rw [cycleType_extFix, hc]⟩

/-- In a two-block permutation, the values below `σ 0` fill the start of the second block. -/
theorem second_block {M b : ℕ} {σ : Perm (Fin M)} (hG : Grass σ b) (hb : 1 ≤ b) (hbM : b ≤ M) :
    ∀ t, t < (σ ⟨0, by omega⟩).val → ∃ h : b + t < M, (σ ⟨b + t, h⟩).val = t := by
  have key := isl (σ := σ) (lo := b) (hi := M) (v := (σ ⟨0, by omega⟩).val)
    (le_of_lt (σ ⟨0, by omega⟩).isLt)
    (fun i j hi hij _ => hG i j hij (Or.inr hi))
    (fun u hu => by
      refine ⟨?_, (σ.symm u).isLt⟩
      by_contra hlt
      push Not at hlt
      have hq : σ (σ.symm u) = u := σ.apply_symm_apply u
      rcases Nat.eq_zero_or_pos (σ.symm u).val with h0 | h0
      · have : σ.symm u = ⟨0, by omega⟩ := Fin.ext h0
        rw [this] at hq
        rw [hq] at hu
        exact lt_irrefl _ hu
      · have := hG ⟨0, by omega⟩ (σ.symm u) (Fin.lt_def.2 h0) (Or.inl hlt)
        rw [hq, Fin.lt_def] at this
        omega)
  intro t ht
  obtain ⟨h, -, h2⟩ := key t ht
  exact ⟨h, h2⟩

theorem zero_add_le {M b : ℕ} {σ : Perm (Fin M)} (hG : Grass σ b) (hb : 1 ≤ b) (hbM : b ≤ M) :
    (σ ⟨0, by omega⟩).val + b ≤ M := by
  rcases Nat.eq_zero_or_pos (σ ⟨0, by omega⟩).val with h | h
  · omega
  · obtain ⟨hlt, -⟩ := second_block hG hb hbM ((σ ⟨0, by omega⟩).val - 1) (by omega)
    omega

theorem second_block_iff {M b : ℕ} {σ : Perm (Fin M)} (hG : Grass σ b) (hb : 1 ≤ b)
    (hbM : b ≤ M) (q : Fin M) (hq : b ≤ q.val) :
    q.val < (σ ⟨0, by omega⟩).val + b ↔ (σ q).val < (σ ⟨0, by omega⟩).val := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := second_block hG hb hbM (q.val - b) (by omega)
    have : (⟨b + (q.val - b), h1⟩ : Fin M) = q := Fin.ext (show b + (q.val - b) = q.val by omega)
    rw [this] at h2; omega
  · intro h
    obtain ⟨h1, h2⟩ := second_block hG hb hbM (σ q).val h
    have : (⟨b + (σ q).val, h1⟩ : Fin M) = q := σ.injective (Fin.ext h2)
    have := congrArg Fin.val this
    change b + (σ q).val = q.val at this
    omega

/-- One growth step: insert `x = σ 0 + b` after position `0`. -/
theorem gstep {M b : ℕ} {σ : Perm (Fin M)} (hG : Grass σ b) (hb : 1 ≤ b) (hbM : b ≤ M)
    (hA : ∀ i : Fin M, 1 ≤ i.val → i.val < b → (σ ⟨0, by omega⟩).val + b ≤ (σ i).val)
    (x : Fin (M + 1)) (hx : x.val = (σ ⟨0, by omega⟩).val + b) :
    Grass (ins x ⟨0, by omega⟩ σ) b ∧ ins x ⟨0, by omega⟩ σ ⟨0, by omega⟩ = x ∧
    ∀ i : Fin (M + 1), ∀ hi : i.val < M, 1 ≤ i.val → i.val < b →
      (ins x ⟨0, by omega⟩ σ i).val = (σ ⟨i.val, hi⟩).val + 1 := by
  have hM : 0 < M := by omega
  have hsb := second_block_iff hG hb hbM
  have hxpos : 0 < x.val := by omega
  have e0 : x.succAbove ⟨0, hM⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [succAbove_val]; exact if_pos hxpos)
  have vx : (ins x ⟨0, hM⟩ σ x).val = (σ ⟨0, hM⟩).val := by
    rw [ins_self, succAbove_val, if_pos (by omega)]
  have v0 : ins x ⟨0, hM⟩ σ ⟨0, by omega⟩ = x := by rw [← e0, ins_p]
  have vq : ∀ q : Fin M, q.val ≠ 0 → (ins x ⟨0, hM⟩ σ (x.succAbove q)).val =
      if (σ q).val < x.val then (σ q).val else (σ q).val + 1 := by
    intro q hq
    rw [ins_q _ _ _ (fun h => hq (by rw [h])), succAbove_val]
  have hne0 : ∀ q : Fin M, q.val ≠ 0 → (σ q).val ≠ (σ ⟨0, hM⟩).val := fun q hq h =>
    hq (congrArg Fin.val (σ.injective (Fin.ext h)))
  refine ⟨?_, v0, ?_⟩
  · intro i j hij hblk
    rw [Fin.lt_def] at hij ⊢
    rcases Fin.eq_self_or_eq_succAbove x i with hi | ⟨q1, hi⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove x j with hj | ⟨q2, hj⟩ <;> rw [hi, hj] at hij hblk ⊢
    · omega
    · have h2 := succAbove_val x q2
      have q2ge : x.val ≤ q2.val := by rw [h2] at hij; split_ifs at hij <;> omega
      rw [vx, vq q2 (by omega)]
      have h3 : ¬ (σ q2).val < (σ ⟨0, hM⟩).val := fun h => by
        have := (hsb q2 (by omega)).2 h; omega
      have h4 := hne0 q2 (by omega)
      split_ifs <;> first | contradiction | omega
    · have h1 := succAbove_val x q1
      have q1lt : q1.val < x.val := by rw [h1] at hij; split_ifs at hij <;> omega
      rw [h1, if_pos q1lt] at hblk
      have q1b : b ≤ q1.val := by omega
      rw [vq q1 (by omega), vx]
      have := (hsb q1 q1b).1 (by omega)
      split_ifs <;> first | contradiction | omega
    · have h1 := succAbove_val x q1
      have h2 := succAbove_val x q2
      rw [h1, h2] at hij
      rw [h1, h2] at hblk
      have q12 : q1.val < q2.val := by split_ifs at hij <;> omega
      by_cases hq1 : q1.val = 0
      · have e : q1 = ⟨0, hM⟩ := Fin.ext hq1
        have hq2b : q2.val < b := by split_ifs at hblk <;> omega
        rw [e, ins_p, vq q2 (by omega)]
        have := hA q2 (by omega) hq2b
        split_ifs <;> first | contradiction | omega
      · rw [vq q1 hq1, vq q2 (by omega)]
        have hlt : σ q1 < σ q2 := hG q1 q2 (Fin.lt_def.2 q12) (by split_ifs at hblk <;> omega)
        rw [Fin.lt_def] at hlt
        split_ifs <;> first | contradiction | omega
  · intro i hi h1 h2
    have hiq : x.succAbove ⟨i.val, hi⟩ = i :=
      Fin.ext (by rw [succAbove_val]; exact if_pos (show i.val < x.val by omega))
    have key : (ins x ⟨0, hM⟩ σ (x.succAbove ⟨i.val, hi⟩)).val = (σ ⟨i.val, hi⟩).val + 1 := by
      rw [vq _ (show i.val ≠ 0 by omega)]
      have := hA ⟨i.val, hi⟩ h1 h2
      rw [if_neg (by omega)]
    rwa [hiq] at key

/-- Data carried through the growth of one new cycle of length `j`. -/
abbrev GrowInv {m : ℕ} (τ : Perm (Fin m)) (ℓ j N : ℕ) (σ : Perm (Fin N)) : Prop :=
  ∃ h0 : 0 < N, Grass σ (ℓ + 1) ∧ (σ ⟨0, h0⟩).val = (j - 1) * (ℓ + 1) ∧
    (∀ i : Fin N, ∀ hi : i.val - 1 < m, 1 ≤ i.val → i.val < ℓ + 1 →
      (σ i).val = (τ ⟨i.val - 1, hi⟩).val + j) ∧
    ∃ r c : Perm (Fin N), σ = r * c ∧ Disjoint r c ∧ c.IsCycle ∧ (⟨0, h0⟩ : Fin N) ∈ c.support ∧
      #c.support = j ∧ r.cycleType = τ.cycleType

/-- Add a new cycle of length `k`, shorter than the cycles already present. -/
theorem growth {m ℓ : ℕ} (τ : Perm (Fin m)) (hG : Grass τ ℓ) (hℓ : ℓ ≤ m) (k : ℕ) (hk : 2 ≤ k)
    (hA : ∀ i : Fin m, i.val < ℓ → (k - 1) * ℓ ≤ (τ i).val) :
    ∃ σ : Perm (Fin (m + k)), Grass σ (ℓ + 1) ∧ σ.cycleType = τ.cycleType + {k} ∧
      ∀ i : Fin (m + k), i.val < ℓ + 1 → (k - 1) * (ℓ + 1) ≤ (σ i).val := by
  have claim : ∀ s : ℕ, s + 2 ≤ k → ∃ N, N = m + s + 2 ∧ ∃ σ : Perm (Fin N),
      GrowInv τ ℓ (s + 2) N σ := by
    intro s
    induction s with
    | zero =>
      intro _
      -- prepend a fixed point, then make it a 2-cycle
      set σ1 : Perm (Fin (m + 1)) := extFix 0 τ with hσ1
      have hG1 : Grass σ1 (ℓ + 1) := grass_extFix_zero hG
      have v10 : σ1 ⟨0, by omega⟩ = ⟨0, by omega⟩ := extFix_self 0 τ
      have v1i : ∀ i : Fin (m + 1), ∀ hi : i.val - 1 < m, 1 ≤ i.val →
          (σ1 i).val = (τ ⟨i.val - 1, hi⟩).val + 1 := by
        intro i hi h1
        obtain ⟨q, rfl⟩ : ∃ q : Fin m, i = q.succ :=
          ⟨⟨i.val - 1, hi⟩, Fin.ext (by rw [Fin.val_succ]; exact (show i.val = i.val - 1 + 1 by omega))⟩
        have e : (⟨q.succ.val - 1, hi⟩ : Fin m) = q := Fin.ext (by simp)
        rw [e, hσ1, extFix_zero_succ, Fin.val_succ]
      have hkl : ℓ ≤ (k - 1) * ℓ := Nat.le_mul_of_pos_left ℓ (by omega)
      have hA1 : ∀ i : Fin (m + 1), 1 ≤ i.val → i.val < ℓ + 1 →
          (σ1 ⟨0, by omega⟩).val + (ℓ + 1) ≤ (σ1 i).val := by
        intro i h1 h2
        rw [v10, v1i i (by omega) h1]
        have := hA ⟨i.val - 1, by omega⟩ (show i.val - 1 < ℓ by omega)
        change 0 + (ℓ + 1) ≤ _
        omega
      have hx : (⟨ℓ + 1, by omega⟩ : Fin (m + 1 + 1)).val = (σ1 ⟨0, by omega⟩).val + (ℓ + 1) := by
        rw [v10]; show ℓ + 1 = 0 + (ℓ + 1); omega
      obtain ⟨hG2, v20, v2i⟩ := gstep hG1 (by omega) (by omega) hA1 _ hx
      refine ⟨m + 1 + 1, by omega, ins ⟨ℓ + 1, by omega⟩ ⟨0, by omega⟩ σ1, by omega, hG2, ?_, ?_, ?_⟩
      · rw [v20]; simp
      · intro i hi h1 h2
        rw [v2i i (by omega) h1 h2, v1i ⟨i.val, by omega⟩ hi h1]
      · refine ⟨extFix ⟨ℓ + 1, by omega⟩ σ1, swap ⟨ℓ + 1, by omega⟩
          ((⟨ℓ + 1, by omega⟩ : Fin (m + 1 + 1)).succAbove ⟨0, by omega⟩), rfl, ?_, ?_, ?_, ?_, ?_⟩
        · have e0 : (⟨ℓ + 1, by omega⟩ : Fin (m + 1 + 1)).succAbove ⟨0, by omega⟩ =
              ⟨0, by omega⟩ := Fin.ext (by rw [succAbove_val]; exact if_pos (by simp))
          intro a
          by_cases ha : a = ⟨ℓ + 1, by omega⟩
          · left; rw [ha, extFix_self]
          by_cases hb : a = ⟨0, by omega⟩
          · left; rw [hb, ← e0, extFix_succAbove, v10]
          · right; rw [e0]; exact swap_apply_of_ne_of_ne ha hb
        · exact isCycle_swap (Fin.succAbove_ne _ _).symm
        · rw [support_swap (Fin.succAbove_ne _ _).symm]
          have e0 : (⟨ℓ + 1, by omega⟩ : Fin (m + 1 + 1)).succAbove ⟨0, by omega⟩ =
              ⟨0, by omega⟩ := Fin.ext (by rw [succAbove_val]; exact if_pos (by simp))
          rw [e0]; simp
        · exact card_support_swap (Fin.succAbove_ne _ _).symm
        · rw [cycleType_extFix, hσ1, cycleType_extFix]
    | succ s ih =>
      intro hs
      obtain ⟨N, hN, σ, h0, hGσ, hσ0, hσi, r, c, hrc, hdis, hcyc, h0c, hcard, hrt⟩ := ih (by omega)
      subst hN
      have hbN : ℓ + 1 ≤ m + s + 2 := by omega
      have hle := zero_add_le hGσ (by omega) hbN
      have P1 : (s + 2) * (ℓ + 1) = (s + 1) * (ℓ + 1) + (ℓ + 1) := by ring
      have P2 : (s + 2) * (ℓ + 1) = (s + 2) * ℓ + (s + 2) := by ring
      have P3 : (s + 2) * ℓ ≤ (k - 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
      have hσ0' : (σ ⟨0, by omega⟩).val = (s + 1) * (ℓ + 1) := by
        rw [hσ0, show s + 2 - 1 = s + 1 by omega]
      have hx : (⟨(s + 2) * (ℓ + 1), by omega⟩ : Fin (m + s + 2 + 1)).val =
          (σ ⟨0, by omega⟩).val + (ℓ + 1) := by
        change (s + 2) * (ℓ + 1) = _; omega
      have hA' : ∀ i : Fin (m + s + 2), 1 ≤ i.val → i.val < ℓ + 1 →
          (σ ⟨0, by omega⟩).val + (ℓ + 1) ≤ (σ i).val := by
        intro i h1 h2
        rw [hσi i (by omega) h1 h2]
        have := hA ⟨i.val - 1, by omega⟩ (show i.val - 1 < ℓ by omega)
        omega
      obtain ⟨hG', v0, vi⟩ := gstep hGσ (by omega) hbN hA' _ hx
      set x : Fin (m + s + 2 + 1) := ⟨(s + 2) * (ℓ + 1), by omega⟩ with hxdef
      have hxpos : 0 < x.val := by
        change 0 < (s + 2) * (ℓ + 1); positivity
      have e0 : x.succAbove ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (by rw [succAbove_val]; exact if_pos hxpos)
      refine ⟨m + s + 2 + 1, by omega, ins x ⟨0, by omega⟩ σ, by omega, hG', ?_, ?_, ?_⟩
      · rw [v0]; change (s + 2) * (ℓ + 1) = (s + 1 + 2 - 1) * (ℓ + 1)
        rw [show s + 1 + 2 - 1 = s + 2 by omega]
      · intro i hi h1 h2
        rw [vi i (by omega) h1 h2, hσi ⟨i.val, by omega⟩ hi h1 h2]
        change (τ ⟨i.val - 1, hi⟩).val + (s + 2) + 1 = (τ ⟨i.val - 1, hi⟩).val + (s + 1 + 2)
        omega
      · -- the new cycle
        have hcx : extFix x c x = x := extFix_self x c
        have hcy : extFix x c (x.succAbove ⟨0, by omega⟩) ≠ x.succAbove ⟨0, by omega⟩ := by
          rw [extFix_succAbove]
          intro h
          exact mem_support.1 h0c (Fin.succAbove_right_injective h)
        have hcyc' : (extFix x c).IsCycle := hcyc.extendDomain _
        obtain ⟨hcyc2, hsupp⟩ := grow_cycle hcyc' hcx hcy
        have hrx : extFix x r x = x := extFix_self x r
        have hdis' : Disjoint (extFix x r) (extFix x c) := hdis.extendDomain _
        have hxnot : x ∉ (extFix x c).support := by rw [mem_support, not_not]; exact hcx
        refine ⟨extFix x r, extFix x c * swap x (x.succAbove ⟨0, by omega⟩), ?_, ?_, hcyc2, ?_, ?_, ?_⟩
        · rw [ins, hrc, extFix, extFix, extFix, ← extendDomain_mul, mul_assoc]
        · rw [disjoint_iff_disjoint_support, hsupp, Finset.disjoint_insert_right]
          exact ⟨by rw [mem_support, not_not]; exact hrx,
            disjoint_iff_disjoint_support.1 hdis'⟩
        · rw [hsupp, ← e0]
          exact Finset.mem_insert_of_mem (mem_support.2 hcy)
        · rw [hsupp, card_insert_of_notMem hxnot, card_support_extFix, hcard]
        · rw [cycleType_extFix, hrt]
  obtain ⟨N, hN, σ, h0, hGσ, hσ0, hσi, r, c, hrc, hdis, hcyc, -, hcard, hrt⟩ :=
    claim (k - 2) (by omega)
  have hN' : N = m + k := by omega
  subst hN'
  refine ⟨σ, hGσ, ?_, ?_⟩
  · rw [hrc, hdis.cycleType_mul, hrt, hcyc.cycleType, hcard, show k - 2 + 2 = k by omega]
  · intro i hi
    have e : k - 2 + 2 - 1 = k - 1 := by omega
    rcases Nat.eq_zero_or_pos i.val with h | h
    · have : i = ⟨0, h0⟩ := Fin.ext h
      exact le_of_eq (by rw [this, hσ0, e])
    · rw [hσi i (by omega) h hi]
      have := hA ⟨i.val - 1, by omega⟩ (show i.val - 1 < ℓ by omega)
      have P : (k - 1) * (ℓ + 1) = (k - 1) * ℓ + (k - 1) := by ring
      omega

/-- Two-block representatives for every list of cycle lengths, listed in increasing order. -/
theorem build : ∀ A : List ℕ, (∀ a ∈ A, 2 ≤ a) → A.Pairwise (· ≤ ·) →
    ∃ N, N = A.sum ∧ ∃ σ : Perm (Fin N), Grass σ A.length ∧ σ.cycleType = (A : Multiset ℕ) ∧
      ∀ k', (∀ a ∈ A, k' ≤ a) → ∀ i : Fin N, i.val < A.length → (k' - 1) * A.length ≤ (σ i).val
  | [], _, _ => ⟨0, rfl, 1, fun i => i.elim0, by simp, fun _ _ i => i.elim0⟩
  | k :: A, h2, hs => by
    rw [List.pairwise_cons] at hs
    obtain ⟨N, hN, τ, hG, hct, hb⟩ :=
      build A (fun a ha => h2 a (List.mem_cons_of_mem _ ha)) hs.2
    subst hN
    have hk : 2 ≤ k := h2 k (by simp)
    have hℓ : A.length ≤ A.sum := List.length_le_sum_of_one_le A
      (fun a ha => by have := h2 a (List.mem_cons_of_mem _ ha); omega)
    obtain ⟨σ, hG', hct', hb'⟩ := growth τ hG hℓ k hk (hb k hs.1)
    refine ⟨A.sum + k, by simp only [List.sum_cons]; omega, σ, by simpa using hG', ?_, ?_⟩
    · rw [hct', hct, add_comm, Multiset.singleton_add, Multiset.cons_coe]
    · intro k' hk' i hi
      have hkk : k' ≤ k := hk' k (by simp)
      have h1 := hb' i (by simpa using hi)
      have h3 : (k' - 1) * (A.length + 1) ≤ (k - 1) * (A.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [List.length_cons]
      omega

/-- Every conjugacy class contains a permutation increasing on the positions `[0, ℓ)` and
`[ℓ, n)`, where `ℓ` is the number of nontrivial cycles. -/
theorem exists_grass (π : Perm (Fin n)) :
    ∃ σ : Perm (Fin n), σ.cycleType = π.cycleType ∧ Grass σ (Multiset.card π.cycleType) := by
  have hAe : ((π.cycleType.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = π.cycleType :=
    Multiset.sort_eq _ _
  obtain ⟨N, hN, σ, hG, hct, -⟩ := build (π.cycleType.sort (· ≤ ·))
    (fun a ha => two_le_of_mem_cycleType ((Multiset.mem_sort _).1 ha))
    (Multiset.pairwise_sort _ _)
  have hsum : (π.cycleType.sort (· ≤ ·)).sum = π.cycleType.sum := by
    rw [← Multiset.sum_coe, hAe]
  have hlen : (π.cycleType.sort (· ≤ ·)).length = Multiset.card π.cycleType :=
    Multiset.length_sort _
  have hle : N ≤ n := by
    rw [hN, hsum]; simpa using sum_cycleType_le π
  obtain ⟨σ', hG', hct'⟩ := pad σ hG n hle
  exact ⟨σ', by rw [hct', hct, hAe], by rwa [hlen] at hG'⟩

/-- The cyclic descent set of a two-block permutation lies in `{b - 1, n - 1}`. -/
theorem cdes_of_grass {σ : Perm (Fin n)} {b : ℕ} (hG : Grass σ b) :
    ∀ i ∈ cdes σ, i.val + 1 = b ∨ i.val + 1 = n := by
  intro i hi
  by_contra hne
  push Not at hne
  have hi1 : i.val + 1 < n := by have := i.isLt; omega
  have hm : (⟨i.val, i.isLt⟩ : Fin n) ∈ cdes σ := hi
  rw [mem_cdes_mk i.val hi1] at hm
  exact absurd (hG ⟨i.val, i.isLt⟩ ⟨i.val + 1, hi1⟩ (Fin.lt_def.2 (show i.val < i.val + 1 by omega))
    (show i.val + 1 < b ∨ b ≤ i.val by omega)) (not_lt.2 hm.le)

/-! ## Obstructions -/

/-- If every cyclic descent of `σ` lies in `{d - 1, n - 2}`, then `σ` has at most `d`
nontrivial cycles. -/
theorem card_cycleType_le {σ : Perm (Fin n)} {d : ℕ} (hd : 1 ≤ d) (hdn : d + 1 < n)
    (h : ∀ i ∈ cdes σ, i.val = d - 1 ∨ i.val = n - 2) : Multiset.card σ.cycleType ≤ d := by
  have nd : ∀ i : ℕ, ∀ hi : i + 1 < n, i ≠ d - 1 → i ≠ n - 2 →
      σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩ :=
    fun i hi h1 h2 => asc hi (fun hm => by
      rcases h _ hm with e | e
      · exact h1 e
      · exact h2 e)
  have hA : ∀ i j : Fin n, 0 ≤ i.val → i < j → j.val < d → σ i < σ j :=
    mono_of_succ (fun i hi1 _ h2 => nd i hi1 (by omega) (by omega))
  have hB : ∀ i j : Fin n, d ≤ i.val → i < j → j.val < n - 1 → σ i < σ j :=
    mono_of_succ (fun i hi1 h1 h2 => nd i hi1 (by omega) (by omega))
  have hz : σ ⟨n - 1, by omega⟩ < σ ⟨0, by omega⟩ := by
    refine last_lt (by omega) fun hm => ?_
    rcases h _ hm with e | e
    · change n - 1 = d - 1 at e; omega
    · change n - 1 = n - 2 at e; omega
  have key : ∀ c ∈ σ.cycleFactorsFinset, ∃ i ∈ c.support, i.val < d := by
    intro c hc
    rw [mem_cycleFactorsFinset_iff] at hc
    obtain ⟨hcyc, hcσ⟩ := hc
    by_contra hcon
    push Not at hcon
    have hne := hcyc.nonempty_support
    have hm : c.support.min' hne ∈ c.support := c.support.min'_mem hne
    have hmin : ∀ y ∈ c.support, c.support.min' hne ≤ y := fun y hy => c.support.min'_le y hy
    set m := c.support.min' hne with hmdef
    have hσm : σ m = c m := (hcσ m hm).symm
    have hcm : c m ∈ c.support := apply_mem_support.2 hm
    have hmd : d ≤ m.val := hcon m hm
    have hcu : c (c⁻¹ m) = m := by simp
    have hu : c⁻¹ m ∈ c.support := by
      rw [mem_support, hcu]
      intro hh
      apply mem_support.1 hm
      calc c m = c (c⁻¹ m) := by rw [← hh]
        _ = m := hcu
    have hσu : σ (c⁻¹ m) = m := by rw [← hcσ _ hu, hcu]
    have hσmge : m ≤ σ m := by rw [hσm]; exact hmin _ hcm
    have hum : m < c⁻¹ m := by
      refine lt_of_le_of_ne (hmin _ hu) fun e => ?_
      rw [← e] at hσu
      exact mem_support.1 hm (hσm ▸ hσu)
    rcases Nat.lt_or_ge (c⁻¹ m).val (n - 1) with hu1 | hu1
    · have := hB m (c⁻¹ m) hmd hum hu1
      rw [hσu] at this
      exact absurd hσmge (not_le.2 this)
    · have hcl := (c⁻¹ m).isLt
      have hun : c⁻¹ m = ⟨n - 1, by omega⟩ := Fin.ext (show (c⁻¹ m).val = n - 1 by omega)
      rw [hun] at hσu
      rw [Fin.lt_def, hσu] at hz
      have hloc : ∀ w : Fin n, w.val < m.val → d ≤ (σ.symm w).val ∧ (σ.symm w).val < n - 1 := by
        intro w hw
        have hq : σ (σ.symm w) = w := σ.apply_symm_apply w
        constructor
        · by_contra hlt
          push Not at hlt
          rcases Nat.eq_zero_or_pos (σ.symm w).val with h0 | h0
          · have : σ.symm w = ⟨0, by omega⟩ := Fin.ext h0
            rw [this] at hq
            rw [hq] at hz
            omega
          · have := hA ⟨0, by omega⟩ (σ.symm w) (le_refl _) (Fin.lt_def.2 h0) hlt
            rw [hq, Fin.lt_def] at this
            change (σ ⟨0, by omega⟩).val < w.val at this
            omega
        · by_contra hge
          push Not at hge
          have : σ.symm w = ⟨n - 1, by omega⟩ :=
            Fin.ext (by have := (σ.symm w).isLt; change (σ.symm w).val = n - 1; omega)
          rw [this, hσu] at hq
          rw [hq] at hw
          exact lt_irrefl _ hw
      obtain ⟨h1, -, h2⟩ := isl (σ := σ) (le_of_lt m.isLt) hB hloc (m.val - d) (by omega)
      have : (⟨d + (m.val - d), h1⟩ : Fin n) = m := Fin.ext (show d + (m.val - d) = m.val by omega)
      rw [this] at h2
      rw [Fin.le_def] at hσmge
      omega
  have hcard : #σ.cycleFactorsFinset ≤ #((univ : Finset (Fin d)).map (Fin.castLEEmb (show d ≤ n by omega))) := by
    refine Finset.card_le_card_of_forall_subsingleton (fun c i => i ∈ c.support) ?_ ?_
    · intro c hc
      obtain ⟨i, hi, hid⟩ := key c hc
      exact ⟨i, Finset.mem_map.2 ⟨⟨i.val, hid⟩, Finset.mem_univ _, Fin.ext rfl⟩, hi⟩
    · intro i _ c1 hc1 c2 hc2
      rw [cycle_is_cycleOf hc1.2 hc1.1, cycle_is_cycleOf hc2.2 hc2.1]
  rw [cycleType_def, Multiset.card_map]
  simpa using hcard

/-- If `0` is a cyclic descent and every cyclic descent is `0` or `1`, then `σ` fixes at most
the position `1`. -/
theorem card_support_ge {σ : Perm (Fin n)} (hn : 3 ≤ n) (h0 : (⟨0, by omega⟩ : Fin n) ∈ cdes σ)
    (h : ∀ i ∈ cdes σ, i.val ≤ 1) : n - 1 ≤ #σ.support := by
  have d0 : σ ⟨0 + 1, by omega⟩ < σ ⟨0, by omega⟩ := (mem_cdes_mk 0 (by omega)).1 h0
  have hz : σ ⟨n - 1, by omega⟩ < σ ⟨0, by omega⟩ :=
    last_lt (by omega) fun hm => by have := h _ hm; change n - 1 ≤ 1 at this; omega
  have hm : ∀ i j : Fin n, 2 ≤ i.val → i < j → j.val < n → σ i < σ j :=
    mono_of_succ (fun i hi1 h1 _ => asc hi1 (fun hm => by
      have := h _ hm; change i ≤ 1 at this; omega))
  have hg := gap_of_mono hm
  have hfix : ∀ i : Fin n, i.val ≠ 1 → σ i ≠ i := by
    intro i hi he
    rcases Nat.lt_or_ge i.val 2 with h2 | h2
    · have : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
      rw [this] at he
      rw [he, Fin.lt_def] at d0
      change (σ ⟨0 + 1, _⟩).val < 0 at d0
      omega
    · have hi' := i.isLt
      have h3 := hg i ⟨n - 1, by omega⟩ h2 (Fin.le_def.2 (show i.val ≤ n - 1 by omega))
        (show n - 1 < n by omega)
      rw [he] at h3
      rw [Fin.lt_def] at hz
      have := (σ ⟨0, by omega⟩).isLt
      change i.val + (n - 1 - i.val) ≤ (σ ⟨n - 1, _⟩).val at h3
      omega
  have hsub : (univ.erase (⟨1, by omega⟩ : Fin n)) ⊆ σ.support := by
    intro i hi
    rw [mem_support]
    exact hfix i (fun h1 => (Finset.mem_erase.1 hi).1 (Fin.ext h1))
  have := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this

/-- No cycle has cyclic descent set `{0, n - 2, n - 1}`. -/
theorem not_isCycle_of_cdes {σ : Perm (Fin n)} (hn : 4 ≤ n)
    (h : ∀ i : Fin n, i ∈ cdes σ ↔ i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1) :
    ¬ σ.IsCycle := by
  intro hcyc
  have d0 : σ ⟨0 + 1, by omega⟩ < σ ⟨0, by omega⟩ :=
    (mem_cdes_mk 0 (by omega)).1 ((h _).2 (Or.inl rfl))
  have dl : σ ⟨0, by omega⟩ < σ ⟨n - 1, by omega⟩ :=
    (mem_cdes_last (by omega)).1 ((h _).2 (Or.inr (Or.inr rfl)))
  have d2 : σ ⟨n - 2 + 1, by omega⟩ < σ ⟨n - 2, by omega⟩ :=
    (mem_cdes_mk (n - 2) (by omega)).1 ((h _).2 (Or.inr (Or.inl rfl)))
  have e2 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    Fin.ext (show n - 2 + 1 = n - 1 by omega)
  rw [e2] at d2
  rw [Fin.lt_def] at d0 dl d2
  change (σ ⟨1, _⟩).val < (σ ⟨0, _⟩).val at d0
  have hmono : ∀ i j : Fin n, 1 ≤ i.val → i < j → j.val < n - 1 → σ i < σ j :=
    mono_of_succ (fun i hi1 h1 h2 => asc hi1 (fun hm => by
      rcases (h _).1 hm with e | e | e
      · change i = 0 at e; omega
      · change i = n - 2 at e; omega
      · change i = n - 1 at e; omega))
  have hn2 := (σ ⟨n - 2, by omega⟩).isLt
  have hloc : ∀ u : Fin n, u.val < (σ ⟨0, by omega⟩).val →
      1 ≤ (σ.symm u).val ∧ (σ.symm u).val < n - 1 := by
    intro u hu
    have hq : σ (σ.symm u) = u := σ.apply_symm_apply u
    have hq' := (σ.symm u).isLt
    constructor
    · by_contra hlt
      have : σ.symm u = ⟨0, by omega⟩ := Fin.ext (show (σ.symm u).val = 0 by omega)
      rw [this] at hq
      rw [hq] at hu
      exact lt_irrefl _ hu
    · by_contra hge
      have : σ.symm u = ⟨n - 1, by omega⟩ := Fin.ext (show (σ.symm u).val = n - 1 by omega)
      rw [this] at hq
      rw [hq] at dl
      omega
  have hisl := isl (σ := σ) (le_of_lt (σ ⟨0, by omega⟩).isLt) hmono hloc
  have hinv : ∀ i : Fin n, i.val ≤ (σ ⟨0, by omega⟩).val → (σ i).val ≤ (σ ⟨0, by omega⟩).val := by
    intro i hi
    rcases Nat.eq_zero_or_pos i.val with h0 | h0
    · have : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [this]
    · obtain ⟨h1, -, h2⟩ := hisl (i.val - 1) (by omega)
      have : (⟨1 + (i.val - 1), h1⟩ : Fin n) = i := Fin.ext (show 1 + (i.val - 1) = i.val by omega)
      rw [this] at h2
      omega
  have hpow : ∀ k : ℕ, ((σ ^ k) ⟨0, by omega⟩).val ≤ (σ ⟨0, by omega⟩).val := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hinv _ ih
  have hσ0 : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := fun he => by
    rw [he] at d0; change _ < 0 at d0; omega
  set y := σ.symm ⟨n - 1, by omega⟩ with hy
  have hσy : σ y = ⟨n - 1, by omega⟩ := σ.apply_symm_apply _
  have hyfix : σ y ≠ y := by
    intro he
    have : y = ⟨n - 1, by omega⟩ := he.symm.trans hσy
    rw [this] at hσy
    rw [hσy] at d2
    change n - 1 < (σ ⟨n - 2, _⟩).val at d2
    omega
  obtain ⟨k, -, hk⟩ := (hcyc.sameCycle hσ0 hyfix).exists_pow_eq'
  have h1 := hpow k
  rw [hk] at h1
  have h2 := hinv y h1
  rw [hσy] at h2
  change n - 1 ≤ _ at h2
  omega

/-! ## The witness for `(n - 1)`-cycles -/

/-- For `n ≥ 5`: the `(n - 1)`-cycle `0 → n-2 → n-3 → ⋯ → 3 → 1 → 2 → 0` fixing `n - 1`,
in one-line notation `[n-2, 2, 0, 1, 3, 4, …, n-3, n-1]`. -/
def wit (n : ℕ) (hn : 5 ≤ n) : Perm (Fin n) :=
  swap ⟨1, by omega⟩ ⟨2, by omega⟩ * (Fin.cycleRange (⟨n - 2, by omega⟩ : Fin n))⁻¹ *
    (swap ⟨1, by omega⟩ ⟨2, by omega⟩)⁻¹

theorem cycleType_wit (hn : 5 ≤ n) : (wit n hn).cycleType = {n - 1} := by
  have : NeZero n := ⟨by omega⟩
  rw [wit, cycleType_conj, cycleType_inv, Fin.cycleType_cycleRange (fun h => by
    have := congrArg Fin.val h
    simp at this
    omega)]
  exact congrArg (fun x => ({x} : Multiset ℕ)) (show n - 2 + 1 = n - 1 by omega)

theorem wit_val (hn : 5 ≤ n) (i : Fin n) :
    (wit n hn i).val = if i.val = 0 then n - 2 else if i.val = 1 then 2 else if i.val = 2 then 0
      else if i.val = 3 then 1 else if i.val = n - 1 then n - 1 else i.val - 1 := by
  have hs : ∀ z : Fin n, (swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ z).val =
      if z.val = 1 then 2 else if z.val = 2 then 1 else z.val := by
    intro z
    by_cases h1 : z.val = 1
    · rw [show z = ⟨1, by omega⟩ from Fin.ext h1, swap_apply_left]; rfl
    by_cases h2 : z.val = 2
    · rw [show z = ⟨2, by omega⟩ from Fin.ext h2, swap_apply_right]; rfl
    rw [swap_apply_of_ne_of_ne (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e])), if_neg h1,
      if_neg h2]
  have hc : ∀ z : Fin n, ((Fin.cycleRange (⟨n - 2, by omega⟩ : Fin n))⁻¹ z).val =
      if z.val = 0 then n - 2 else if z.val ≤ n - 2 then z.val - 1 else z.val := by
    intro z
    have hz := z.isLt
    by_cases h0 : z.val = 0
    · have : (Fin.cycleRange (⟨n - 2, by omega⟩ : Fin n))⁻¹ z = ⟨n - 2, by omega⟩ := by
        rw [Perm.inv_eq_iff_eq]
        refine Fin.ext ?_
        rw [Fin.coe_cycleRange_of_le le_rfl, if_pos rfl]
        exact h0
      rw [this, if_pos h0]
    by_cases h1 : z.val ≤ n - 2
    · have : (Fin.cycleRange (⟨n - 2, by omega⟩ : Fin n))⁻¹ z = ⟨z.val - 1, by omega⟩ := by
        rw [Perm.inv_eq_iff_eq]
        refine Fin.ext ?_
        rw [Fin.coe_cycleRange_of_le (Fin.le_def.2 (show z.val - 1 ≤ n - 2 by omega)),
          if_neg (fun e => by have := congrArg Fin.val e; change z.val - 1 = n - 2 at this; omega)]
        change z.val = z.val - 1 + 1
        omega
      rw [this, if_neg h0, if_pos h1]
    · have : (Fin.cycleRange (⟨n - 2, by omega⟩ : Fin n))⁻¹ z = z := by
        rw [Perm.inv_eq_iff_eq, Fin.cycleRange_of_gt (Fin.lt_def.2 (show n - 2 < z.val by omega))]
      rw [this, if_neg h0, if_neg h1]
  rw [wit, swap_inv, Perm.mul_apply, Perm.mul_apply, hs, hc, hs]
  have := i.isLt
  split_ifs <;> first | contradiction | omega

theorem mem_cdes_wit (hn : 5 ≤ n) (i : Fin n) :
    i ∈ cdes (wit n hn) ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = n - 1 := by
  rw [mem_cdes, Fin.lt_def, wit_val, wit_val, finRotate_val]
  have := i.isLt
  split_ifs <;> first | contradiction | (constructor <;> intro <;> omega)

theorem mem_cdes_wit_rot (hn : 5 ≤ n) (i : Fin n) :
    finRotate n i ∈ cdes (wit n hn) ↔ i.val = 0 ∨ i.val = n - 2 ∨ i.val = n - 1 := by
  rw [mem_cdes_wit, finRotate_val]
  have := i.isLt
  by_cases h : i.val + 1 = n
  · rw [if_pos h]
    constructor
    · intro; omega
    · intro; left; rfl
  · rw [if_neg h]
    constructor
    · rintro (h1 | h1 | h1) <;> omega
    · rintro (h1 | h1 | h1) <;> omega

/-! ## Small cases -/

theorem cycleType_eq_two_iff (σ : Perm (Fin n)) : σ.cycleType = {2} ↔ #σ.support = 2 := by
  constructor
  · intro h; rw [← sum_cycleType, h]; simp
  · intro h; rw [(card_support_eq_two.1 h).isCycle.cycleType, h]

/-- The 3-cycles of `S_4`. -/
def threeCycles : List (Perm (Fin 4)) :=
  [swap 0 1 * swap 1 2, swap 0 2 * swap 2 1, swap 0 1 * swap 1 3, swap 0 3 * swap 3 1,
    swap 0 2 * swap 2 3, swap 0 3 * swap 3 2, swap 1 2 * swap 2 3, swap 1 3 * swap 3 2]

theorem small3 : ∀ a b c : Fin 3, Function.Injective ![a, b, c] →
    (univ.filter fun x => ![a, b, c] x ≠ x).card = 2 →
    ∃ τ ∈ ([swap 0 1, swap 0 2, swap 1 2] : List (Perm (Fin 3))),
      (univ.filter fun x => τ x ≠ x).card = 2 ∧
      cdes τ = rot (univ.filter fun i => ![a, b, c] (finRotate 3 i) < ![a, b, c] i) := by
  decide +kernel

theorem small4 : ∀ a b c d : Fin 4, Function.Injective ![a, b, c, d] →
    (univ.filter fun x => ![a, b, c, d] x ≠ x).card = 3 →
    ∃ τ ∈ threeCycles, (univ.filter fun x => τ x ≠ x).card = 3 ∧
      cdes τ = rot (univ.filter fun i => ![a, b, c, d] (finRotate 4 i) < ![a, b, c, d] i) := by
  decide +kernel

theorem memImage {π : Perm (Fin n)} {D : Finset (Fin n)} :
    D ∈ cdesImage π ↔ ∃ σ : Perm (Fin n), σ.cycleType = π.cycleType ∧ cdes σ = D := by
  simp only [cdesImage, Set.mem_ofPred_eq, isConj_iff_cycleType_eq]
  constructor <;> rintro ⟨σ, h1, h2⟩ <;> exact ⟨σ, h1.symm, h2⟩

theorem closed3 (π : Perm (Fin 3)) (hπ : π.IsSwap) : RotClosed π := by
  have hπt : π.cycleType = {2} := (cycleType_eq_two_iff π).2 (card_support_eq_two.2 hπ)
  intro D hD
  obtain ⟨σ, hσt, rfl⟩ := memImage.1 hD
  have hs : #σ.support = 2 := (cycleType_eq_two_iff σ).1 (hσt.trans hπt)
  have key := small3 (σ 0) (σ 1) (σ 2)
  have hf : ![σ 0, σ 1, σ 2] = ⇑σ := by funext i; fin_cases i <;> rfl
  rw [hf] at key
  obtain ⟨τ, -, hτs, hτc⟩ := key σ.injective hs
  exact memImage.2 ⟨τ, ((cycleType_eq_two_iff τ).2 hτs).trans hπt.symm, hτc⟩

theorem closed4 (π : Perm (Fin 4)) (hπ : π.IsThreeCycle) : RotClosed π := by
  intro D hD
  obtain ⟨σ, hσt, rfl⟩ := memImage.1 hD
  have hs : #σ.support = 3 := card_support_eq_three_iff.2 (hσt.trans hπ)
  have key := small4 (σ 0) (σ 1) (σ 2) (σ 3)
  have hf : ![σ 0, σ 1, σ 2, σ 3] = ⇑σ := by funext i; fin_cases i <;> rfl
  rw [hf] at key
  obtain ⟨τ, -, hτs, hτc⟩ := key σ.injective hs
  exact memImage.2 ⟨τ, Eq.trans (card_support_eq_three_iff.1 hτs) (Eq.symm hπ), hτc⟩

/-! ## Closure lemmas -/

/-- On the finite set `S`, closure under `D ↦ D + 1` gives closure under `D ↦ D - 1`. -/
theorem back_closed {S : Set (Finset (Fin n))} (h : ∀ D ∈ S, rot D ∈ S) :
    ∀ D ∈ S, ∃ D' ∈ S, rot D' = D := by
  let f : S → S := fun D => ⟨rot D.1, h D.1 D.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (Finset.map_injective _ (congrArg Subtype.val hab))
  intro D hD
  obtain ⟨⟨D', hD'⟩, he⟩ := Finite.surjective_of_injective hf ⟨D, hD⟩
  exact ⟨D', hD', congrArg Subtype.val he⟩

theorem singleton_mem {S : Set (Finset (Fin n))} (h : ∀ D ∈ S, rot D ∈ S) :
    ∀ j i : ℕ, ∀ hij : i + j < n, ({⟨i, by omega⟩} : Finset (Fin n)) ∈ S →
      ({⟨i + j, hij⟩} : Finset (Fin n)) ∈ S := by
  intro j
  induction j with
  | zero => intro i _ hi; exact hi
  | succ j ih =>
    intro i hij hi
    have h1 := h _ (ih i (by omega) hi)
    rw [rot_singleton, finRotate_mk (i + j) (by omega)] at h1
    exact h1

/-! ## Main theorem -/

theorem forward (hn : 2 ≤ n) (π : Perm (Fin n)) (hR : RotClosed π) :
    (n = 3 ∧ π.IsSwap) ∨ (n = 4 ∧ π.IsThreeCycle) := by
  have hS : ∀ D ∈ cdesImage π, rot D ∈ cdesImage π := hR
  have hback := back_closed hS
  have last_one : ({⟨n - 1, by omega⟩} : Finset (Fin n)) ∈ cdesImage π → π = 1 := by
    intro h
    obtain ⟨σ, hσ, hd⟩ := memImage.1 h
    have := eq_one_of_cdes (σ := σ) (fun i hi => by
      rw [hd, Finset.mem_singleton] at hi
      rw [hi]; change n - 1 + 1 = n; omega)
    rw [this, cycleType_one] at hσ
    exact cycleType_eq_zero.1 hσ.symm
  by_cases h1 : π = 1
  · exfalso
    have hmem : cdes (1 : Perm (Fin n)) ∈ cdesImage π := memImage.2 ⟨1, by rw [h1], rfl⟩
    obtain ⟨σ, hσ, hd⟩ := memImage.1 (hS _ hmem)
    rw [h1, cycleType_one, cycleType_eq_zero] at hσ
    rw [hσ, cdes_one (by omega), rot_singleton, finRotate_last' (by omega),
      Finset.singleton_inj, Fin.ext_iff] at hd
    change n - 1 = 0 at hd
    omega
  obtain ⟨σ, hσt, hG⟩ := exists_grass π
  set ℓ := Multiset.card π.cycleType with hℓ
  have hℓpos : 1 ≤ ℓ := card_cycleType_pos.2 h1
  have h2ℓ : 2 * ℓ ≤ n := by
    have hA := Multiset.card_nsmul_le_sum (s := π.cycleType) (a := 2)
      (fun x hx => two_le_of_mem_cycleType hx)
    have hB := sum_cycleType_le π
    rw [Fintype.card_fin] at hB
    rw [smul_eq_mul] at hA
    omega
  have hσ1 : σ ≠ 1 := fun h => h1 (by
    rw [h, cycleType_one] at hσt
    exact cycleType_eq_zero.1 hσt.symm)
  have hsub := cdes_of_grass hG
  have hmem0 : cdes σ ∈ cdesImage π := memImage.2 ⟨σ, hσt, rfl⟩
  have hd0 : (⟨ℓ - 1, by omega⟩ : Fin n) ∈ cdes σ := by
    by_contra hno
    apply hσ1
    apply eq_one_of_cdes
    intro i hi
    rcases hsub i hi with e | e
    · have he : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (show i.val = ℓ - 1 by omega)
      rw [he] at hi
      exact absurd hi hno
    · exact e
  by_cases hl : (⟨n - 1, by omega⟩ : Fin n) ∈ cdes σ
  · have hpair : ∀ i : Fin n, i ∈ cdes σ ↔ i.val = ℓ - 1 ∨ i.val = n - 1 := by
      intro i
      constructor
      · intro hi; rcases hsub i hi with e | e <;> omega
      · rintro (e | e)
        · rwa [show i = ⟨ℓ - 1, by omega⟩ from Fin.ext e]
        · rwa [show i = ⟨n - 1, by omega⟩ from Fin.ext e]
    rcases Nat.lt_or_ge 1 ℓ with hℓ2 | hℓ1
    · -- `ℓ ≥ 2`: the rotation `{ℓ-2, n-2}` has too few nontrivial cycles
      exfalso
      obtain ⟨D', hD', hrot⟩ := hback _ hmem0
      obtain ⟨σ', hσ't, hσ'd⟩ := memImage.1 hD'
      have hle := card_cycleType_le (σ := σ') (d := ℓ - 1) (by omega) (by omega) (fun i hi => by
        rw [hσ'd] at hi
        have h2 : finRotate n i ∈ cdes σ := by rw [← hrot]; exact mem_rot_iff.2 hi
        have h3 := (hpair _).1 h2
        rw [finRotate_val] at h3
        have := i.isLt
        split_ifs at h3 <;> omega)
      rw [hσ't] at hle
      omega
    · -- `ℓ = 1`: a single nontrivial cycle of length `k`
      have hℓ1' : ℓ = 1 := by omega
      obtain ⟨k, hk⟩ := Multiset.card_eq_one.1 hℓ1'
      have hk2 : 2 ≤ k := two_le_of_mem_cycleType (σ := π) (by rw [hk]; simp)
      have hn3 : 3 ≤ n := by
        by_contra hlt
        have hn2 : n = 2 := by omega
        have e0 : (⟨ℓ - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (show ℓ - 1 = 0 by omega)
        rw [e0] at hd0
        have a0 := (mem_cdes_mk (σ := σ) 0 (by omega)).1 hd0
        have a1 := (mem_cdes_last (σ := σ) (by omega)).1 hl
        have e : (⟨0 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (show 0 + 1 = n - 1 by omega)
        rw [e] at a0
        exact absurd a0 (not_lt.2 a1.le)
      have hsuppσ : #σ.support = k := by rw [← sum_cycleType, hσt, hk]; simp
      -- `σ` fixes `n - 1`, so `k ≤ n - 1`
      have hfixl : σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
        have a1 := (mem_cdes_last (σ := σ) (by omega)).1 hl
        set q := σ.symm ⟨n - 1, by omega⟩ with hq
        have hσq : σ q = ⟨n - 1, by omega⟩ := σ.apply_symm_apply _
        have hql := q.isLt
        rcases Nat.lt_or_ge q.val (n - 1) with hq1 | hq1
        · exfalso
          rcases Nat.eq_zero_or_pos q.val with hq0 | hq0
          · have : q = ⟨0, by omega⟩ := Fin.ext hq0
            rw [this] at hσq
            rw [hσq, Fin.lt_def] at a1
            have hb := (σ ⟨n - 1, by omega⟩).isLt
            change n - 1 < _ at a1
            omega
          · have h5 := hG q ⟨n - 1, by omega⟩ (Fin.lt_def.2 hq1) (Or.inr (by omega))
            rw [hσq, Fin.lt_def] at h5
            have hb := (σ ⟨n - 1, by omega⟩).isLt
            change n - 1 < _ at h5
            omega
        · have hqe : q = ⟨n - 1, by omega⟩ := Fin.ext (show q.val = n - 1 by omega)
          rw [hqe] at hσq
          exact hσq
      have hkle : k ≤ n - 1 := by
        have hsub' : σ.support ⊆ univ.erase ⟨n - 1, by omega⟩ := by
          intro i hi
          refine Finset.mem_erase.2 ⟨fun e => ?_, mem_univ _⟩
          rw [e, mem_support] at hi
          exact hi hfixl
        have := Finset.card_le_card hsub'
        rw [Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hsuppσ] at this
        exact this
      -- the rotation `{0, 1}` forces at most one fixed point
      obtain ⟨σ'', hσ''t, hσ''d⟩ := memImage.1 (hS _ hmem0)
      have hkge : n - 1 ≤ k := by
        have := card_support_ge (σ := σ'') hn3 (by
            rw [hσ''d, ← finRotate_last' (by omega)]
            exact mem_rot_iff.2 hl)
          (fun i hi => by
            rw [hσ''d] at hi
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
            have h3 := (hpair j).1 hj
            change (finRotate n j).val ≤ 1
            rw [finRotate_val]
            split_ifs <;> omega)
        rw [← sum_cycleType, hσ''t, hk] at this
        simpa using this
      have hkn : k = n - 1 := by omega
      rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with h3 | h4 | h5
      · left
        refine ⟨h3, card_support_eq_two.1 ?_⟩
        rw [← (cycleType_eq_two_iff π), hk, show k = 2 by omega]
      · right
        refine ⟨h4, ?_⟩
        change π.cycleType = {3}
        rw [hk, show k = 3 by omega]
      · exfalso
        have hw : cdes (wit n h5) ∈ cdesImage π :=
          memImage.2 ⟨wit n h5, by rw [cycleType_wit, hk, hkn], rfl⟩
        obtain ⟨D', hD', hrot⟩ := hback _ hw
        obtain ⟨σ3, hσ3t, hσ3d⟩ := memImage.1 hD'
        have hcyc : σ3.IsCycle := by
          rw [← card_cycleType_eq_one, hσ3t, hk]; simp
        refine not_isCycle_of_cdes (by omega) (fun i => ?_) hcyc
        rw [hσ3d, ← mem_rot_iff, hrot, mem_cdes_wit_rot]
  · -- `cdes σ = {ℓ - 1}`: rotations reach `{n - 1}`
    exfalso
    have hsing : cdes σ = {⟨ℓ - 1, by omega⟩} := by
      ext i
      rw [Finset.mem_singleton]
      constructor
      · intro hi
        rcases hsub i hi with e | e
        · exact Fin.ext (by change i.val = ℓ - 1; omega)
        · have he : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.val = n - 1 by omega)
          rw [he] at hi
          exact absurd hi hl
      · rintro rfl; exact hd0
    have := singleton_mem hS (n - ℓ) (ℓ - 1) (by omega) (hsing ▸ hmem0)
    have e : (⟨ℓ - 1 + (n - ℓ), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (show ℓ - 1 + (n - ℓ) = n - 1 by omega)
    rw [e] at this
    exact h1 (last_one this)

/-- **Adin–Hegedüs–Roichman, Conjecture 7.12.** For `n ≥ 2`, the image of Cellini's cyclic
descent map on the conjugacy class of `π ∈ S_n` is invariant under cyclic rotation if and only if
`n = 3` and `π` is a transposition, or `n = 4` and `π` is a 3-cycle. -/
theorem adin_hegedus_roichman_conjecture_7_12 (hn : 2 ≤ n) (π : Perm (Fin n)) :
    RotClosed π ↔ (n = 3 ∧ π.IsSwap) ∨ (n = 4 ∧ π.IsThreeCycle) := by
  refine ⟨forward hn π, ?_⟩
  rintro (⟨rfl, hπ⟩ | ⟨rfl, hπ⟩)
  · exact closed3 π hπ
  · exact closed4 π hπ

end AdinHegedusRoichmanCyclicDescent
