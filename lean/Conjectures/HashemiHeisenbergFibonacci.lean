import Mathlib

/-!
# t-step Fibonacci sequences in the Heisenberg group of order `p³`

Sources.
* [HP] M. Hashemi, M. Pirzadeh, *The t-Fibonacci sequences in some finite groups with center
  Z(G) = G′*, J. Combin. Math. Combin. Comput. 120 (2024) 91–100, doi:10.61091/jcmcc120-008.
  Conjecture (end of §3): `LEN_t(G_p) = K(t, p)` for every `t ≥ 3` and every prime `p > 2`.
* [MDH] E. Mehraban, Ö. Deveci, E. Hincal, NNTDM 29(4) (2023) 827–841, open question at the end
  of §3 (seed `(c, a, b)`): `L_t = p K_t(p)` if `p ∣ t - 1`, and `L_t = K_t(p)` otherwise.
* [MGH] E. Mehraban, T. A. Gulliver, E. Hincal, Appl. Math. E-Notes 25 (2025) 348–359, open
  question (seed `(a, b, c)`): `L_k(H(p,p,p)) = K_k(p²)`.

Conventions.
* `Heis p` is the group of triples `(a, b, c)` over `ZMod p` with
  `(a,b,c)(a',b',c') = (a+a', b+b', c+c'+b a')`; `hx = (1,0,0)`, `hy = (0,1,0)`,
  `hz = (0,0,1) = hy⁻¹ hx⁻¹ hy hx` is central.  It is isomorphic (`equivUT`) to the group
  `UT p` of upper unitriangular `3 × 3` matrices over `ZMod p` and, for `p ≠ 2`, to the
  symmetric (Baker–Campbell–Hausdorff) coordinates `HeisSym p` (`equivSym`).
* `paperSeq t s` is the t-Fibonacci sequence of [HP, Definition 1] with seed list `s`,
  0-indexed: `paperSeq t s n` is the paper's `x_{n+1}`.  For `n` below the seed length it is the
  seed, for `length s ≤ n < t` it is the product of all earlier terms, and for `n ≥ t` it is the
  ordered product of the previous `t` terms.  `LEN t s` is its period.
* `wallNat t n` is the t-step Fibonacci number `F_n(t)` (`F_0 = ⋯ = F_{t-2} = 0`,
  `F_{t-1} = 1`) and `K t m` is the period of `F_n(t) mod m`.

Main results.
* `root_mul_root`: if `α`, `β`, `α β` are roots of `f = X^t - ∑_{k<t} X^k` in a field with
  `2 ≠ 0`, then `α = 1 ∨ β = 1`; `fpoly_isRoot_one_iff_dvd`: `1` is a root iff `p ∣ t - 1`.
* `main_window`: for every odd prime `p`, `t ≥ 2` and every t-Fibonacci sequence in `Heis p`,
  the window is `p K`-periodic; it is `K`-periodic when `p ∤ t - 1`; when `p ∣ t - 1` it is
  `K`-periodic iff `Ib · a_n = Ia · b_n` for all `n`, with `Ia = ∑_{k<t} (k+1) a_k`.
* `fpoly_squarefree_of_resonant`, `natCast_K_ne_zero`: for `p ∣ t - 1`, `f` is squarefree and
  `p ∤ K(t,p)`.
* `minimalPeriod_eq_of_invariant`: with exact abelian period `K` and a spanning abelian
  sequence, the period is `p K` iff `p ∣ t - 1` and `I = (Ia, Ib) ≠ 0`, and `K` otherwise.
* `LEN_HP`, `LEN_MDH`, `LEN_MGH`: `LEN = p K(t,p)` if `p ∣ t - 1` and `K(t,p)` otherwise, for the
  seeds `(x, y)`, `(c, a, b)` and `(a, b, c)` (`c = [a, b]`).
* `HP_conjecture_false`, `HP_conjecture_iff`, `MDH_question_true`, `MGH_question_false`,
  `K_four_three`, `LEN_four_three`, `K_three_nine`.
-/

namespace HashemiHeisenbergFibonacci

open Polynomial Function commutatorElement

/-! ## 1. t-Fibonacci sequences in a monoid -/

section MonoidSeq

variable {G : Type*} [Monoid G]

/-- Window step `(g₀, …, g_{t-1}) ↦ (g₁, …, g_{t-1}, g₀ g₁ ⋯ g_{t-1})`. -/
def step (t : ℕ) (w : Fin t → G) : Fin t → G := fun i =>
  if h : (i : ℕ) + 1 < t then w ⟨(i : ℕ) + 1, h⟩ else (List.ofFn w).prod

theorem step_of_lt {t : ℕ} (w : Fin t → G) (i : Fin t) (h : (i : ℕ) + 1 < t) :
    step t w i = w ⟨(i : ℕ) + 1, h⟩ := dif_pos h

theorem step_last (t : ℕ) (w : Fin (t + 1) → G) :
    step (t + 1) w (Fin.last t) = (List.ofFn w).prod := dif_neg (by simp)

/-- The t-Fibonacci sequence with seed `s` ([HP, Definition 1]), 0-indexed. -/
def paperSeq (t : ℕ) (s : List G) (n : ℕ) : G :=
  if n < s.length then s.getD n 1
  else if _h : n < t then (List.ofFn fun i : Fin n => paperSeq t s i).prod
  else (List.ofFn fun i : Fin t => paperSeq t s (n - t + i)).prod
termination_by n
decreasing_by
  all_goals first
    | exact Fin.isLt _
    | (have := Fin.isLt ‹Fin t›; omega)

theorem paperSeq_lt (t : ℕ) (s : List G) {n : ℕ} (hn : n < s.length) :
    paperSeq t s n = s.getD n 1 := by
  rw [paperSeq, if_pos hn]

theorem paperSeq_prefix (t : ℕ) (s : List G) {n : ℕ} (h1 : s.length ≤ n) (h2 : n < t) :
    paperSeq t s n = (List.ofFn fun i : Fin n => paperSeq t s i).prod := by
  rw [paperSeq, if_neg (by omega), dif_pos h2]

theorem paperSeq_rec (t : ℕ) (s : List G) (hs : s.length ≤ t) (m : ℕ) :
    paperSeq t s (m + t) = (List.ofFn fun i : Fin t => paperSeq t s (m + i)).prod := by
  rw [paperSeq, if_neg (by omega), dif_neg (by omega)]
  simp only [Nat.add_sub_cancel]

/-- `x` satisfies `x (m + t) = x m * x (m + 1) * ⋯ * x (m + t - 1)` for all `m`. -/
def IsTFib (t : ℕ) (x : ℕ → G) : Prop :=
  ∀ m, x (m + t) = (List.ofFn fun i : Fin t => x (m + i)).prod

theorem isTFib_paperSeq (t : ℕ) (s : List G) (hs : s.length ≤ t) : IsTFib t (paperSeq t s) :=
  paperSeq_rec t s hs

/-- The window `(x m, …, x (m + t - 1))`. -/
def win (t : ℕ) (x : ℕ → G) (m : ℕ) : Fin t → G := fun i => x (m + i)

theorem win_succ {t : ℕ} {x : ℕ → G} (hx : IsTFib t x) (m : ℕ) :
    win t x (m + 1) = step t (win t x m) := by
  funext i
  by_cases h : (i : ℕ) + 1 < t
  · rw [step_of_lt _ _ h]
    simp only [win]
    congr 1
    omega
  · rw [step, dif_neg h]
    simp only [win]
    rw [show m + 1 + (i : ℕ) = m + t by omega, hx m]
    rfl

theorem iterate_win {t : ℕ} {x : ℕ → G} (hx : IsTFib t x) (n : ℕ) :
    (step t)^[n] (win t x 0) = win t x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, win_succ hx]

theorem isPeriodicPt_win_iff {t : ℕ} (ht : 0 < t) {x : ℕ → G} (hx : IsTFib t x) (n : ℕ) :
    IsPeriodicPt (step t) n (win t x 0) ↔ ∀ m, x (m + n) = x m := by
  unfold IsPeriodicPt IsFixedPt
  rw [iterate_win hx]
  constructor
  · intro h m
    have key : ∀ m, win t x (m + n) = win t x m := by
      intro m
      induction m with
      | zero => simpa using h
      | succ m ih =>
        rw [show m + 1 + n = (m + n) + 1 by omega, win_succ hx, ih, ← win_succ hx]
    have := congrFun (key m) ⟨0, ht⟩
    simpa [win] using this
  · intro h
    funext i
    simp only [win, Nat.zero_add]
    rw [Nat.add_comm]
    exact h i

/-- Ordered product `y a * y (a + 1) * ⋯ * y (a + n - 1)`. -/
def lprod (y : ℕ → G) (a n : ℕ) : G := ((List.range n).map fun i => y (a + i)).prod

theorem lprod_zero (y : ℕ → G) (a : ℕ) : lprod y a 0 = 1 := rfl

theorem lprod_succ (y : ℕ → G) (a n : ℕ) : lprod y a (n + 1) = lprod y a n * y (a + n) := by
  simp [lprod, List.range_succ]

theorem lprod_succ_left (y : ℕ → G) (a n : ℕ) :
    lprod y a (n + 1) = y a * lprod y (a + 1) n := by
  induction n with
  | zero => rw [lprod_succ, lprod_zero, lprod_zero, one_mul, mul_one, Nat.add_zero]
  | succ n ih =>
    rw [lprod_succ, ih, lprod_succ, mul_assoc, show a + 1 + n = a + (n + 1) by omega]

theorem ofFn_prod_eq_lprod (y : ℕ → G) (a n : ℕ) :
    (List.ofFn fun i : Fin n => y (a + i)).prod = lprod y a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton, lprod_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

theorem lprod_congr {y z : ℕ → G} {a b n : ℕ} (h : ∀ i < n, y (a + i) = z (b + i)) :
    lprod y a n = lprod z b n := by
  unfold lprod
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem lprod_skip {y : ℕ → G} : ∀ (r a n : ℕ), (∀ i < r, y (a + i) = 1) →
    lprod y a (r + n) = lprod y (a + r) n := by
  intro r
  induction r with
  | zero => intro a n _; simp
  | succ r ih =>
    intro a n h
    have h0 : y a = 1 := by simpa using h 0 (by omega)
    rw [show r + 1 + n = (r + n) + 1 by omega, lprod_succ_left, h0, one_mul,
      ih (a + 1) n (fun i hi => by rw [show a + 1 + i = a + (i + 1) by omega]; exact h _ (by omega))]
    congr 1
    omega

theorem getD_replicate_append (r : ℕ) (s : List G) (i : ℕ) :
    (List.replicate r 1 ++ s).getD i 1 = if i < r then 1 else s.getD (i - r) 1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp

/-- The seed padded on the left by `t - length s` identities. -/
def padSeed (t : ℕ) (s : List G) : List G := List.replicate (t - s.length) 1 ++ s

theorem padSeed_length {t : ℕ} {s : List G} (hs : s.length ≤ t) : (padSeed t s).length = t := by
  simp [padSeed]
  omega

theorem paperSeq_padSeed_lt {t : ℕ} {s : List G} (hs : s.length ≤ t) {i : ℕ} (hi : i < t) :
    paperSeq t (padSeed t s) i =
      if i < t - s.length then 1 else s.getD (i - (t - s.length)) 1 := by
  rw [paperSeq_lt t _ (by rw [padSeed_length hs]; exact hi), padSeed, getD_replicate_append]

/-- The paper's prefix-product initialisation is the t-Fibonacci sequence of the padded seed,
shifted by `t - length s`. -/
theorem paperSeq_eq_padSeed {t : ℕ} {s : List G} (hs : s.length ≤ t) :
    ∀ k, paperSeq t s k = paperSeq t (padSeed t s) (k + (t - s.length)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hL : (padSeed t s).length = t := padSeed_length hs
  rcases lt_or_ge k s.length with hk | hk
  · rw [paperSeq_lt t s hk, paperSeq_padSeed_lt hs (by omega), if_neg (by omega)]
    congr 1
    omega
  rcases lt_or_ge k t with hkt | hkt
  · rw [paperSeq_prefix t s hk hkt, show k + (t - s.length) = (k - s.length) + t by omega,
      paperSeq_rec t _ (by omega) (k - s.length)]
    have e1 := ofFn_prod_eq_lprod (paperSeq t (padSeed t s)) (k - s.length) t
    have e2 := ofFn_prod_eq_lprod (paperSeq t s) 0 k
    simp only [Nat.zero_add] at e2
    rw [e1, e2]
    have e3 : lprod (paperSeq t (padSeed t s)) (k - s.length) t =
        lprod (paperSeq t (padSeed t s)) (k - s.length) ((t - k) + k) := by
      rw [Nat.sub_add_cancel hkt.le]
    rw [e3, lprod_skip]
    · symm
      apply lprod_congr
      intro i hi
      rw [Nat.zero_add, ih i hi]
      congr 1
      omega
    · intro i hi
      rw [paperSeq_padSeed_lt hs (by omega), if_pos (by omega)]
  · rw [show k = (k - t) + t by omega, paperSeq_rec t s hs,
      show (k - t) + t + (t - s.length) = ((k - t) + (t - s.length)) + t by omega,
      paperSeq_rec t _ (by omega)]
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    rw [ih _ (by have := i.isLt; omega)]
    congr 1
    omega

/-- `LEN_t(G; s)`: the period of the t-Fibonacci sequence with seed `s`. -/
noncomputable def LEN (t : ℕ) (s : List G) : ℕ := minimalPeriod (step t) (win t (paperSeq t s) 0)

theorem win_paperSeq_eq {t : ℕ} {s : List G} (hs : s.length ≤ t) :
    win t (paperSeq t s) 0 = (step t)^[t - s.length] (win t (paperSeq t (padSeed t s)) 0) := by
  rw [iterate_win (isTFib_paperSeq t _ (padSeed_length hs).le)]
  funext i
  simp only [win, Nat.zero_add]
  rw [paperSeq_eq_padSeed hs, Nat.add_comm]

end MonoidSeq

section GroupSeq

variable {H : Type*} [Group H]

theorem step_injective (t : ℕ) : Injective (step (G := H) t) := by
  intro w w' h
  have hs : ∀ j : Fin t, 0 < (j : ℕ) → w j = w' j := by
    intro j hj
    have h2 : ((j : ℕ) - 1) + 1 < t := by omega
    have h1 := congrFun h ⟨(j : ℕ) - 1, by omega⟩
    rw [step_of_lt _ _ h2, step_of_lt _ _ h2] at h1
    have e : j = ⟨(j : ℕ) - 1 + 1, h2⟩ := Fin.ext (by simp; omega)
    rw [e]
    exact h1
  cases t with
  | zero => funext i; exact i.elim0
  | succ t =>
    have hl := congrFun h (Fin.last t)
    rw [step_last, step_last] at hl
    simp only [List.ofFn_succ, List.prod_cons] at hl
    have htail : (List.ofFn fun i : Fin t => w i.succ) = List.ofFn fun i => w' i.succ := by
      congr 1
      funext i
      exact hs i.succ (by simp)
    rw [htail] at hl
    have h0 : w 0 = w' 0 := mul_right_cancel hl
    funext j
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have : j = 0 := Fin.ext hj
      rw [this]
      exact h0
    · exact hs j hj

theorem mem_periodicPts_step [Finite H] (t : ℕ) (w : Fin t → H) :
    w ∈ periodicPts (step t) := by
  obtain ⟨m, n, hmn, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (step (G := H) t)^[n] w)
  rcases lt_or_gt_of_ne hmn with h | h
  · refine mk_mem_periodicPts (n := n - m) (by omega) ?_
    show (step t)^[n - m] w = w
    apply (step_injective (H := H) t).iterate m
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
    exact he.symm
  · refine mk_mem_periodicPts (n := m - n) (by omega) ?_
    show (step t)^[m - n] w = w
    apply (step_injective (H := H) t).iterate n
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
    exact he

theorem LEN_eq_padSeed [Finite H] {t : ℕ} {s : List H} (hs : s.length ≤ t) :
    LEN t s = minimalPeriod (step t) (win t (paperSeq t (padSeed t s)) 0) := by
  rw [LEN, win_paperSeq_eq hs, minimalPeriod_apply_iterate (mem_periodicPts_step _ _)]

/-- `LEN t s` is the least positive `n` with `x (m + n) = x m` for all `m`. -/
theorem LEN_spec [Finite H] {t : ℕ} (ht : 0 < t) {s : List H} (hs : s.length ≤ t) :
    0 < LEN t s ∧ (∀ m, paperSeq t s (m + LEN t s) = paperSeq t s m) ∧
      ∀ n, 0 < n → (∀ m, paperSeq t s (m + n) = paperSeq t s m) → LEN t s ≤ n := by
  have hx := isTFib_paperSeq t s hs
  refine ⟨minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_step _ _),
    (isPeriodicPt_win_iff ht hx _).mp (isPeriodicPt_minimalPeriod _ _), ?_⟩
  intro n hn h
  exact IsPeriodicPt.minimalPeriod_le hn ((isPeriodicPt_win_iff ht hx n).mpr h)

end GroupSeq

/-! ## 2. The Heisenberg group of order `p³` -/

instance neZero_of_prime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- Coordinates `(a, b, c)` for `x^a y^b z^c`, `z = [y, x] = y⁻¹ x⁻¹ y x`. -/
@[ext] structure Heis (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
deriving DecidableEq

namespace Heis

variable {p : ℕ}

instance : Mul (Heis p) := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.b * h.a⟩⟩
instance : One (Heis p) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis p) := ⟨fun g => ⟨-g.a, -g.b, g.a * g.b - g.c⟩⟩

@[simp] theorem mul_a (g h : Heis p) : (g * h).a = g.a + h.a := rfl
@[simp] theorem mul_b (g h : Heis p) : (g * h).b = g.b + h.b := rfl
@[simp] theorem mul_c (g h : Heis p) : (g * h).c = g.c + h.c + g.b * h.a := rfl
@[simp] theorem one_a : (1 : Heis p).a = 0 := rfl
@[simp] theorem one_b : (1 : Heis p).b = 0 := rfl
@[simp] theorem one_c : (1 : Heis p).c = 0 := rfl
@[simp] theorem inv_a (g : Heis p) : g⁻¹.a = -g.a := rfl
@[simp] theorem inv_b (g : Heis p) : g⁻¹.b = -g.b := rfl
@[simp] theorem inv_c (g : Heis p) : g⁻¹.c = g.a * g.b - g.c := rfl

instance : Group (Heis p) where
  mul_assoc g h k := by ext <;> simp only [mul_a, mul_b, mul_c] <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    ext <;> simp only [mul_a, mul_b, mul_c, inv_a, inv_b, inv_c, one_a, one_b, one_c] <;> ring

/-- Coordinate equivalence with `ZMod p × ZMod p × ZMod p`. -/
def equivProd : Heis p ≃ ZMod p × ZMod p × ZMod p where
  toFun g := (g.a, g.b, g.c)
  invFun v := ⟨v.1, v.2.1, v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero p] : Fintype (Heis p) := Fintype.ofEquiv _ equivProd.symm

instance [NeZero p] : Finite (Heis p) := Finite.of_fintype _

theorem card [NeZero p] : Fintype.card (Heis p) = p ^ 3 := by
  rw [Fintype.card_congr equivProd]
  simp [Fintype.card_prod, ZMod.card]
  ring

/-- The generator `x`. -/
def hx : Heis p := ⟨1, 0, 0⟩
/-- The generator `y`. -/
def hy : Heis p := ⟨0, 1, 0⟩
/-- The central generator `z = [y, x]`. -/
def hz : Heis p := ⟨0, 0, 1⟩

theorem hz_eq : (hz : Heis p) = hy⁻¹ * hx⁻¹ * hy * hx := by
  ext <;> simp [hx, hy, hz]

theorem commutatorElement_hx_hy : ⁅(hx : Heis p), (hy : Heis p)⁆ = hz⁻¹ := by
  rw [commutatorElement_def]
  ext <;> simp [hx, hy, hz]

theorem comm_hx_hy' : (hx : Heis p)⁻¹ * hy⁻¹ * hx * hy = hz⁻¹ := by
  ext <;> simp [hx, hy, hz]

theorem hz_central (g : Heis p) : hz * g = g * hz := by
  ext <;> simp only [mul_a, mul_b, mul_c, hz] <;> ring

theorem commutatorElement_central (g : Heis p) :
    ⁅(hx : Heis p), (hy : Heis p)⁆ * g = g * ⁅(hx : Heis p), (hy : Heis p)⁆ := by
  rw [commutatorElement_hx_hy]
  ext <;> simp only [mul_a, mul_b, mul_c, inv_a, inv_b, inv_c, hz] <;> ring

theorem hx_pow (n : ℕ) : (hx : Heis p) ^ n = ⟨n, 0, 0⟩ := by
  induction n with
  | zero => rw [pow_zero]; ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [hx]

theorem hy_pow (n : ℕ) : (hy : Heis p) ^ n = ⟨0, n, 0⟩ := by
  induction n with
  | zero => rw [pow_zero]; ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [hy]

theorem hz_pow (n : ℕ) : (hz : Heis p) ^ n = ⟨0, 0, n⟩ := by
  induction n with
  | zero => rw [pow_zero]; ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [hz]

theorem hx_pow_p : (hx : Heis p) ^ p = 1 := by
  rw [hx_pow]; ext <;> simp

theorem hy_pow_p : (hy : Heis p) ^ p = 1 := by
  rw [hy_pow]; ext <;> simp

/-- Normal form `g = x^a y^b z^c` ([HP, Corollary 2]). -/
theorem normal_form [NeZero p] (g : Heis p) :
    g = hx ^ g.a.val * hy ^ g.b.val * hz ^ g.c.val := by
  rw [hx_pow, hy_pow, hz_pow]
  ext <;> simp

theorem normal_form_unique [NeZero p] (a b c a' b' c' : ZMod p)
    (h : (⟨a, 0, 0⟩ : Heis p) * ⟨0, b, 0⟩ * ⟨0, 0, c⟩ = ⟨a', 0, 0⟩ * ⟨0, b', 0⟩ * ⟨0, 0, c'⟩) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h1 := congrArg Heis.a h
  have h2 := congrArg Heis.b h
  have h3 := congrArg Heis.c h
  simp at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### Upper unitriangular matrices -/

/-- `(a, b, c) ↦ [[1, b, c], [0, 1, a], [0, 0, 1]]`. -/
def toMatrix (g : Heis p) : Matrix (Fin 3) (Fin 3) (ZMod p) := !![1, g.b, g.c; 0, 1, g.a; 0, 0, 1]

theorem toMatrix_mul (g h : Heis p) : toMatrix (g * h) = toMatrix g * toMatrix h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem toMatrix_one : toMatrix (1 : Heis p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix]

/-- The embedding into `GL₃(ZMod p)`. -/
def toGL : Heis p →* Matrix.GeneralLinearGroup (Fin 3) (ZMod p) where
  toFun g := ⟨toMatrix g, toMatrix g⁻¹, by rw [← toMatrix_mul, mul_inv_cancel, toMatrix_one],
    by rw [← toMatrix_mul, inv_mul_cancel, toMatrix_one]⟩
  map_one' := Units.ext toMatrix_one
  map_mul' g h := Units.ext (toMatrix_mul g h)

theorem toGL_val (g : Heis p) :
    ((toGL g : Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) : Matrix (Fin 3) (Fin 3) (ZMod p)) =
      toMatrix g := rfl

theorem toGL_injective : Injective (toGL (p := p)) := by
  intro g h e
  have e' := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) =>
    (M : Matrix (Fin 3) (Fin 3) (ZMod p))) e
  simp only [toGL_val] at e'
  have h1 := congrFun (congrFun e' 1) 2
  have h2 := congrFun (congrFun e' 0) 1
  have h3 := congrFun (congrFun e' 0) 2
  simp [toMatrix] at h1 h2 h3
  ext <;> assumption

/-- The group `UT p` of upper unitriangular `3 × 3` matrices over `ZMod p`. -/
def UT (p : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := (toGL (p := p)).range

theorem mem_UT_iff (M : Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) :
    M ∈ UT p ↔ (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 0 = 1 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 1 = 1 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 2 2 = 1 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 0 = 0 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 2 0 = 0 ∧
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 2 1 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp [toGL_val, toMatrix]
  · rintro ⟨h00, h11, h22, h10, h20, h21⟩
    refine ⟨⟨(M : Matrix (Fin 3) (Fin 3) (ZMod p)) 1 2, (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 1,
      (M : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 2⟩, ?_⟩
    apply Units.ext
    rw [toGL_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMatrix, h00, h11, h22, h10, h20, h21]

/-- `Heis p` is isomorphic to the upper unitriangular group. -/
noncomputable def equivUT : Heis p ≃* UT p := MonoidHom.ofInjective toGL_injective

end Heis

/-! ### Symmetric (Baker–Campbell–Hausdorff) coordinates -/

/-- Coordinates `(x, y, z)` with `(x,y,z)(x',y',z') = (x+x', y+y', z+z'+(y x' - x y')/2)`. -/
@[ext] structure HeisSym (p : ℕ) where
  x : ZMod p
  y : ZMod p
  z : ZMod p

namespace HeisSym

variable {p : ℕ} [Fact p.Prime]

instance : Mul (HeisSym p) :=
  ⟨fun g h => ⟨g.x + h.x, g.y + h.y, g.z + h.z + (g.y * h.x - g.x * h.y) / 2⟩⟩
instance : One (HeisSym p) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (HeisSym p) := ⟨fun g => ⟨-g.x, -g.y, -g.z⟩⟩

@[simp] theorem mul_x (g h : HeisSym p) : (g * h).x = g.x + h.x := rfl
@[simp] theorem mul_y (g h : HeisSym p) : (g * h).y = g.y + h.y := rfl
@[simp] theorem mul_z (g h : HeisSym p) :
    (g * h).z = g.z + h.z + (g.y * h.x - g.x * h.y) / 2 := rfl
@[simp] theorem one_x : (1 : HeisSym p).x = 0 := rfl
@[simp] theorem one_y : (1 : HeisSym p).y = 0 := rfl
@[simp] theorem one_z : (1 : HeisSym p).z = 0 := rfl
@[simp] theorem inv_x (g : HeisSym p) : g⁻¹.x = -g.x := rfl
@[simp] theorem inv_y (g : HeisSym p) : g⁻¹.y = -g.y := rfl
@[simp] theorem inv_z (g : HeisSym p) : g⁻¹.z = -g.z := rfl

instance : Group (HeisSym p) where
  mul_assoc g h k := by ext <;> simp only [mul_x, mul_y, mul_z] <;> ring
  one_mul g := by ext <;> simp only [mul_x, mul_y, mul_z, one_x, one_y, one_z] <;> ring
  mul_one g := by ext <;> simp only [mul_x, mul_y, mul_z, one_x, one_y, one_z] <;> ring
  inv_mul_cancel g := by
    ext <;> simp only [mul_x, mul_y, mul_z, inv_x, inv_y, inv_z, one_x, one_y, one_z] <;> ring

theorem two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

/-- `(a, b, c) ↦ (a, b, c - a b / 2)` is an isomorphism for odd `p`. -/
def equivSym (hp2 : p ≠ 2) : Heis p ≃* HeisSym p where
  toFun g := ⟨g.a, g.b, g.c - g.a * g.b / 2⟩
  invFun h := ⟨h.x, h.y, h.z + h.x * h.y / 2⟩
  left_inv g := by ext <;> simp
  right_inv h := by ext <;> simp
  map_mul' g h := by
    have h2 := two_ne_zero' hp2
    ext
    · simp
    · simp
    · simp only [Heis.mul_a, Heis.mul_b, Heis.mul_c, mul_z]
      field_simp
      ring

end HeisSym

/-! ## 3. Shift operators on sequences -/

section Ops

variable {E : Type*} [Field E]

/-- The shift `y ↦ (n ↦ y (n + 1))`. -/
def shift : Module.End E (ℕ → E) where
  toFun y n := y (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_apply (y : ℕ → E) (n : ℕ) : shift y n = y (n + 1) := rfl

theorem shift_pow_apply (k : ℕ) (y : ℕ → E) (n : ℕ) : (shift ^ k) y n = y (n + k) := by
  induction k generalizing y n with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, shift_apply, Nat.add_assoc]

/-- `op q = q(shift)`. -/
noncomputable def op (q : E[X]) : Module.End E (ℕ → E) := aeval (shift (E := E)) q

theorem op_mul (q r : E[X]) : op (q * r) = op q * op r := map_mul _ _ _

theorem op_mul_apply (q r : E[X]) (y : ℕ → E) : op (q * r) y = op q (op r y) := by
  rw [op_mul, Module.End.mul_apply]

theorem op_add_apply (q r : E[X]) (y : ℕ → E) : op (q + r) y = op q y + op r y := by
  rw [op, map_add]; rfl

theorem op_sub_apply (q r : E[X]) (y : ℕ → E) (n : ℕ) :
    op (q - r) y n = op q y n - op r y n := by
  rw [op, map_sub]; rfl

theorem op_one_apply (y : ℕ → E) : op 1 y = y := by
  rw [op, map_one]; rfl

theorem op_comm (q r : E[X]) (y : ℕ → E) : op q (op r y) = op r (op q y) := by
  rw [← op_mul_apply, mul_comm, op_mul_apply]

theorem op_X_pow_apply (k : ℕ) (y : ℕ → E) (n : ℕ) : op (X ^ k) y n = y (n + k) := by
  rw [op, map_pow, aeval_X, shift_pow_apply]

theorem op_X_apply (y : ℕ → E) (n : ℕ) : op X y n = y (n + 1) := by
  rw [op, aeval_X, shift_apply]

theorem op_C_apply (c : E) (y : ℕ → E) : op (C c) y = c • y := by
  rw [op, aeval_C]; rfl

theorem op_X_sub_C_apply (α : E) (y : ℕ → E) (n : ℕ) :
    op (X - C α) y n = y (n + 1) - α * y n := by
  rw [op_sub_apply, op_X_apply, op_C_apply, Pi.smul_apply, smul_eq_mul]

theorem op_sum_apply {ι : Type*} (s : Finset ι) (q : ι → E[X]) (y : ℕ → E) (n : ℕ) :
    op (∑ i ∈ s, q i) y n = ∑ i ∈ s, op (q i) y n := by
  rw [op, map_sum, LinearMap.sum_apply, Finset.sum_apply]; rfl

theorem op_apply (q : E[X]) (y : ℕ → E) (n : ℕ) :
    op q y n = ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * y (n + k) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow q]
  rw [op_sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [op_mul_apply, op_C_apply, Pi.smul_apply, op_X_pow_apply, smul_eq_mul]

/-- `y (n + K) = y n` for all `n`. -/
def Per (K : ℕ) (y : ℕ → E) : Prop := ∀ n, y (n + K) = y n

theorem per_iff {K : ℕ} {y : ℕ → E} : Per K y ↔ op (X ^ K - 1) y = 0 := by
  have e : ∀ n, op (X ^ K - 1) y n = y (n + K) - y n := by
    intro n
    rw [op_sub_apply, op_X_pow_apply, op_one_apply]
  constructor
  · intro h
    funext n
    rw [Pi.zero_apply, e, h n, sub_self]
  · intro h n
    have := congrFun h n
    rw [Pi.zero_apply, e] at this
    exact sub_eq_zero.mp this

theorem Per.op {K : ℕ} {y : ℕ → E} (h : Per K y) (q : E[X]) : Per K (op q y) := by
  rw [per_iff] at h ⊢
  rw [op_comm, h, map_zero]

omit [Field E] in
theorem Per.mul_left {K : ℕ} {y : ℕ → E} (h : Per K y) : ∀ j n, y (n + j * K) = y n := by
  intro j
  induction j with
  | zero => intro n; simp
  | succ j ih =>
    intro n
    rw [show n + (j + 1) * K = (n + j * K) + K by ring, h, ih]

theorem eq_zero_of_coprime {q r : E[X]} (h : IsCoprime q r) {y : ℕ → E} (hq : op q y = 0)
    (hr : op r y = 0) : y = 0 := by
  obtain ⟨u, v, huv⟩ := h
  have e : op (u * q + v * r) y = y := by rw [huv, op_one_apply]
  rw [← e, op_add_apply, op_mul_apply, op_mul_apply, hq, hr, map_zero, map_zero, add_zero]

/-- `y` is killed by some `g(shift)` with `g` coprime to `f`. -/
def Good (f : E[X]) (y : ℕ → E) : Prop := ∃ g : E[X], IsCoprime f g ∧ op g y = 0

theorem good_zero (f : E[X]) : Good f 0 := ⟨1, isCoprime_one_right, map_zero _⟩

theorem Good.add {f : E[X]} {y₁ y₂ : ℕ → E} (h₁ : Good f y₁) (h₂ : Good f y₂) :
    Good f (y₁ + y₂) := by
  obtain ⟨g₁, c₁, e₁⟩ := h₁
  obtain ⟨g₂, c₂, e₂⟩ := h₂
  refine ⟨g₁ * g₂, c₁.mul_right c₂, ?_⟩
  have k1 : op (g₁ * g₂) y₁ = 0 := by rw [mul_comm, op_mul_apply, e₁, map_zero]
  have k2 : op (g₁ * g₂) y₂ = 0 := by rw [op_mul_apply, e₂, map_zero]
  rw [map_add, k1, k2, add_zero]

theorem good_sum {f : E[X]} {ι : Type*} (s : Finset ι) (y : ι → ℕ → E)
    (h : ∀ i ∈ s, Good f (y i)) : Good f (∑ i ∈ s, y i) :=
  Finset.sum_induction _ _ (fun _ _ => Good.add) (good_zero f) h

theorem exists_solve {f : E[X]} {y : ℕ → E} (hg : Good f y) {K : ℕ} (hy : Per K y) :
    ∃ z, Per K z ∧ op f z = y := by
  obtain ⟨g, ⟨u, v, huv⟩, hgy⟩ := hg
  refine ⟨op u y, hy.op u, ?_⟩
  have e : op (u * f + v * g) y = y := by rw [huv, op_one_apply]
  rw [op_add_apply, op_mul_apply v, hgy, map_zero, add_zero, mul_comm, op_mul_apply] at e
  exact e

/-- `∏_{α ∈ l} (X - α)`. -/
noncomputable def lp (l : List E) : E[X] := (l.map fun α => X - C α).prod

theorem op_X_sub_C_mul (α β : E) (a b : ℕ → E) :
    op (X - C (α * β)) (a * b) = op (X - C α) a * op X b + α • (a * op (X - C β) b) := by
  funext n
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, op_X_sub_C_apply,
    op_X_apply]
  ring

theorem good_mul_lists (f : E[X]) : ∀ (l₁ l₂ : List E) (a b : ℕ → E), op (lp l₁) a = 0 →
    op (lp l₂) b = 0 → (∀ α ∈ l₁, ∀ β ∈ l₂, ¬ f.IsRoot (α * β)) → Good f (a * b) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ a b ha _ _
    have : a = 0 := by
      have e : lp ([] : List E) = 1 := by simp [lp]
      rwa [e, op_one_apply] at ha
    rw [this, zero_mul]
    exact good_zero f
  | cons α l₁ ih =>
    intro l₂
    induction l₂ with
    | nil =>
      intro a b _ hb _
      have : b = 0 := by
        have e : lp ([] : List E) = 1 := by simp [lp]
        rwa [e, op_one_apply] at hb
      rw [this, mul_zero]
      exact good_zero f
    | cons β l₂ ih₂ =>
      intro a b ha hb hr
      have hl1 : lp (α :: l₁) = (X - C α) * lp l₁ := by simp [lp]
      have hl2 : lp (β :: l₂) = (X - C β) * lp l₂ := by simp [lp]
      have ha' : op (lp l₁) (op (X - C α) a) = 0 := by
        rw [← op_mul_apply, mul_comm, ← hl1, ha]
      have hsb : op (lp (β :: l₂)) (op X b) = 0 := by
        rw [op_comm, hb, map_zero]
      have hb' : op (lp l₂) (op (X - C β) b) = 0 := by
        rw [← op_mul_apply, mul_comm, ← hl2, hb]
      obtain ⟨g₁, c₁, e₁⟩ := ih (β :: l₂) (op (X - C α) a) (op X b) ha' hsb
        (fun α' h₁ β' h₂ => hr α' (by simp [h₁]) β' h₂)
      obtain ⟨g₂, c₂, e₂⟩ := ih₂ a (op (X - C β) b) ha hb'
        (fun α' h₁ β' h₂ => hr α' h₁ β' (by simp [h₂]))
      have c₀ : IsCoprime f (X - C (α * β)) := by
        refine IsCoprime.symm ((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_)
        rw [dvd_iff_isRoot]
        exact hr α (by simp) β (by simp)
      refine ⟨(X - C (α * β)) * (g₁ * g₂), c₀.mul_right (c₁.mul_right c₂), ?_⟩
      have k1 : op (g₁ * g₂) (op (X - C α) a * op X b) = 0 := by
        rw [mul_comm g₁ g₂, op_mul_apply, e₁, map_zero]
      have k2 : op (g₁ * g₂) (α • (a * op (X - C β) b)) = 0 := by
        rw [op_mul_apply, map_smul, e₂, smul_zero, map_zero]
      rw [show (X - C (α * β)) * (g₁ * g₂) = (g₁ * g₂) * (X - C (α * β)) from mul_comm _ _,
        op_mul_apply, op_X_sub_C_mul, map_add, k1, k2, add_zero]

theorem op_lp_roots [IsAlgClosed E] {q : E[X]} (hq : q ≠ 0) {y : ℕ → E} (h : op q y = 0) :
    op (lp q.roots.toList) y = 0 := by
  have hm : (q.roots.map fun a => X - C a).prod = lp q.roots.toList := by
    rw [lp]
    conv_lhs => rw [← Multiset.coe_toList q.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hq' : C q.leadingCoeff * lp q.roots.toList = q := by
    rw [← hm]
    exact C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  rw [← hq', op_mul_apply, op_C_apply] at h
  exact (smul_eq_zero.mp h).resolve_left hlc

theorem good_mul [IsAlgClosed E] (f q₁ q₂ : E[X]) (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) {a b : ℕ → E}
    (ha : op q₁ a = 0) (hb : op q₂ b = 0)
    (hr : ∀ α β, q₁.IsRoot α → q₂.IsRoot β → ¬ f.IsRoot (α * β)) : Good f (a * b) :=
  good_mul_lists f _ _ a b (op_lp_roots h₁ ha) (op_lp_roots h₂ hb) fun α hα β hβ =>
    hr α β (isRoot_of_mem_roots (Multiset.mem_toList.mp hα))
      (isRoot_of_mem_roots (Multiset.mem_toList.mp hβ))

end Ops

/-! ## 4. The polynomial `f = X^t - ∑_{k<t} X^k` -/

section Poly

variable {E : Type*} [Field E]

/-- `f(X) = X^t - ∑_{k<t} X^k`. -/
noncomputable def fpoly (t : ℕ) : E[X] := X ^ t - ∑ k ∈ Finset.range t, X ^ k

/-- `f₁(X) = ∑_{k<t} (k+1) X^k`; `(X - 1) f₁ = f` when `t = 1` in `E`. -/
noncomputable def f1poly (t : ℕ) : E[X] := ∑ k ∈ Finset.range t, C ((k : E) + 1) * X ^ k

/-- `y (n + t) = ∑_{k<t} y (n + k)` for all `n`. -/
def IsSol (t : ℕ) (y : ℕ → E) : Prop := ∀ n, y (n + t) = ∑ k ∈ Finset.range t, y (n + k)

theorem op_fpoly_apply (t : ℕ) (y : ℕ → E) (n : ℕ) :
    op (fpoly t) y n = y (n + t) - ∑ k ∈ Finset.range t, y (n + k) := by
  rw [fpoly, op_sub_apply, op_X_pow_apply, op_sum_apply]
  simp only [op_X_pow_apply]

theorem op_f1poly_apply (t : ℕ) (y : ℕ → E) (n : ℕ) :
    op (f1poly t) y n = ∑ k ∈ Finset.range t, ((k : E) + 1) * y (n + k) := by
  rw [f1poly, op_sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [op_mul_apply, op_C_apply, Pi.smul_apply, op_X_pow_apply, smul_eq_mul]

theorem isSol_iff {t : ℕ} {y : ℕ → E} : IsSol t y ↔ op (fpoly t) y = 0 := by
  constructor
  · intro h
    funext n
    rw [Pi.zero_apply, op_fpoly_apply, h n, sub_self]
  · intro h n
    have := congrFun h n
    rw [Pi.zero_apply, op_fpoly_apply] at this
    exact sub_eq_zero.mp this

theorem eval_fpoly (t : ℕ) (α : E) :
    (fpoly t : E[X]).eval α = α ^ t - ∑ k ∈ Finset.range t, α ^ k := by
  simp [fpoly, eval_finsetSum]

theorem degree_geom_lt (t : ℕ) : (∑ k ∈ Finset.range t, (X : E[X]) ^ k).degree < t := by
  have e : (∑ k ∈ Finset.range t, (X : E[X]) ^ k) = ∑ i : Fin t, C (1 : E) * X ^ (i : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp
  rw [e]
  exact degree_sum_fin_lt _

theorem fpoly_monic (t : ℕ) : (fpoly t : E[X]).Monic := monic_X_pow_sub (degree_geom_lt t)

theorem fpoly_degree (t : ℕ) : (fpoly t : E[X]).degree = t := by
  have h := degree_geom_lt (E := E) t
  rw [fpoly, degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact h

theorem fpoly_natDegree (t : ℕ) : (fpoly t : E[X]).natDegree = t :=
  natDegree_eq_of_degree_eq_some (fpoly_degree t)

theorem fpoly_ne_zero (t : ℕ) : (fpoly t : E[X]) ≠ 0 := (fpoly_monic t).ne_zero

theorem fpoly_ne_one {t : ℕ} (ht : 0 < t) : (fpoly t : E[X]) ≠ 1 := by
  intro h
  have := fpoly_natDegree (E := E) t
  rw [h, natDegree_one] at this
  omega

/-- Every root of `f` satisfies `α^t (2 - α) = 1`. -/
theorem root_identity {t : ℕ} {α : E} (h : (fpoly t : E[X]).IsRoot α) :
    α ^ t * (2 - α) = 1 := by
  have h1 : α ^ t - ∑ k ∈ Finset.range t, α ^ k = 0 := by
    rw [← eval_fpoly]; exact h
  have h2 := geom_sum_mul α t
  linear_combination (1 - α) * h1 - h2

/-- **Key product lemma.** If `α`, `β` and `α β` are roots of `f` and `2 ≠ 0`, then
`2 (1 - α)(1 - β) = 0`, hence `α = 1` or `β = 1`. -/
theorem root_mul_root (h2 : (2 : E) ≠ 0) {t : ℕ} {α β : E} (hα : (fpoly t : E[X]).IsRoot α)
    (hβ : (fpoly t : E[X]).IsRoot β) (hαβ : (fpoly t : E[X]).IsRoot (α * β)) :
    α = 1 ∨ β = 1 := by
  have ea := root_identity hα
  have eb := root_identity hβ
  have eab := root_identity hαβ
  have hne : α ^ t * β ^ t ≠ 0 := by
    refine mul_ne_zero (fun h0 => ?_) (fun h0 => ?_)
    · rw [h0, zero_mul] at ea; exact zero_ne_one ea
    · rw [h0, zero_mul] at eb; exact zero_ne_one eb
  rw [mul_pow] at eab
  have key : α ^ t * β ^ t * (2 * ((1 - α) * (1 - β))) = 0 := by
    linear_combination (β ^ t * (2 - β)) * ea + eb - eab
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hne
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h h2
  rcases mul_eq_zero.mp h with h | h
  · left; linear_combination -h
  · right; linear_combination -h

theorem eval_one_fpoly (t : ℕ) : (fpoly t : E[X]).eval 1 = 1 - t := by
  rw [eval_fpoly]
  simp

theorem eval_zero_fpoly {t : ℕ} (ht : 0 < t) : (fpoly t : E[X]).eval 0 = -1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [eval_fpoly, Finset.sum_range_succ']
  simp

theorem fpoly_isRoot_one_iff {t : ℕ} : (fpoly t : E[X]).IsRoot 1 ↔ (t : E) = 1 := by
  rw [IsRoot.def, eval_one_fpoly, sub_eq_zero, eq_comm]

/-- In characteristic `p`, `(t : E) = 1` iff `p ∣ t - 1`. -/
theorem natCast_eq_one_iff {p : ℕ} [CharP E p] {t : ℕ} (ht : 1 ≤ t) :
    (t : E) = 1 ↔ p ∣ t - 1 := by
  rw [← CharP.cast_eq_zero_iff E p, Nat.cast_sub ht, Nat.cast_one, sub_eq_zero]

/-- In characteristic `p`, `1` is a root of `f` iff `p ∣ t - 1`. -/
theorem fpoly_isRoot_one_iff_dvd {p : ℕ} [CharP E p] {t : ℕ} (ht : 1 ≤ t) :
    (fpoly t : E[X]).IsRoot 1 ↔ p ∣ t - 1 := by
  rw [fpoly_isRoot_one_iff, natCast_eq_one_iff ht]

theorem X_sub_one_mul_f1poly (t : ℕ) :
    (X - C 1) * (f1poly t : E[X]) =
      C (t : E) * X ^ t - ∑ k ∈ Finset.range t, (X : E[X]) ^ k := by
  induction t with
  | zero => simp [f1poly]
  | succ t ih =>
    rw [f1poly, Finset.sum_range_succ, mul_add, ← f1poly, ih, Finset.sum_range_succ]
    push_cast
    simp only [map_add, map_one]
    ring

theorem fpoly_eq_mul {t : ℕ} (ht1 : (t : E) = 1) :
    (fpoly t : E[X]) = (X - C 1) * f1poly t := by
  rw [X_sub_one_mul_f1poly, ht1, map_one, one_mul, fpoly]

theorem sum_add_one_mul_two (t : ℕ) :
    (∑ k ∈ Finset.range t, ((k : E) + 1)) * 2 = t * (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

theorem sum_cast_mul_two (t : ℕ) : (∑ k ∈ Finset.range t, (k : E)) * 2 = t * (t - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

theorem sum_sum_lt (t : ℕ) (x : ℕ → E) :
    ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, x i =
      ∑ i ∈ Finset.range t, ((t : E) - 1 - i) * x i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ (fun j => ∑ i ∈ Finset.range j, x i), ih,
      Finset.sum_range_succ (fun i => ((↑(t + 1) : E) - 1 - ↑i) * x i)]
    have e : ∀ i ∈ Finset.range t,
        ((t : E) - 1 - i) * x i + x i = ((↑(t + 1) : E) - 1 - i) * x i := fun i _ => by
      push_cast; ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e]
    push_cast
    ring

section Resonant

variable (h2 : (2 : E) ≠ 0) {t : ℕ} (ht1 : (t : E) = 1)
include h2 ht1

theorem sum_add_one_eq_one : ∑ k ∈ Finset.range t, ((k : E) + 1) = 1 := by
  have := sum_add_one_mul_two (E := E) t
  rw [ht1] at this
  exact mul_right_cancel₀ h2 (by rw [this]; ring)

theorem sum_cast_eq_zero : ∑ k ∈ Finset.range t, (k : E) = 0 := by
  have := sum_cast_mul_two (E := E) t
  rw [ht1, sub_self, mul_zero] at this
  exact (mul_eq_zero.mp this).resolve_right h2

theorem f1poly_eval_one : (f1poly t : E[X]).eval 1 = 1 := by
  simp only [f1poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  exact sum_add_one_eq_one h2 ht1

theorem f1poly_ne_zero : (f1poly t : E[X]) ≠ 0 := by
  intro h
  have := f1poly_eval_one h2 ht1
  rw [h, eval_zero] at this
  exact zero_ne_one this

theorem root_f1poly {α : E} (h : (f1poly t : E[X]).IsRoot α) :
    (fpoly t : E[X]).IsRoot α ∧ α ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [fpoly_eq_mul ht1, IsRoot.def, eval_mul, h.eq_zero, mul_zero]
  · rintro rfl
    have := f1poly_eval_one h2 ht1
    rw [h.eq_zero] at this
    exact zero_ne_one this

/-- For `p ∣ t - 1` (that is, `t = 1` in `E`), `f` is separable over an algebraically closed
field. -/
theorem fpoly_separable_of_resonant [IsAlgClosed E] (ht : 2 ≤ t) :
    (fpoly t : E[X]).Separable := by
  show IsCoprime _ _
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed E E]
  intro a
  simp only [coe_aeval_eq_eval]
  by_contra hcon
  obtain ⟨hfa, hda⟩ := not_or.mp hcon
  rw [not_not] at hfa hda
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hg : (X - C 1) * (fpoly (s + 1) : E[X]) =
      X ^ (s + 1 + 1) - (X ^ (s + 1) + X ^ (s + 1)) + 1 := by
    have := geom_sum_mul (X : E[X]) (s + 1)
    rw [fpoly, map_one]
    linear_combination (-1 : E[X]) * this
  have hd : eval a (derivative ((X - C 1) * (fpoly (s + 1) : E[X]))) = 0 := by
    rw [derivative_mul]
    simp [hfa, hda]
  rw [hg] at hd
  have hd' : eval a (derivative (X ^ (s + 1 + 1) - (X ^ (s + 1) + X ^ (s + 1)) + 1 : E[X])) =
      ((↑(s + 1) : E) + 1) * a ^ (s + 1) - 2 * (↑(s + 1) : E) * a ^ s := by
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_one, eval_add,
      eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero, Nat.add_sub_cancel]
    push_cast
    ring
  have hd2 : ((↑(s + 1) : E) + 1) * a ^ (s + 1) - 2 * (↑(s + 1) : E) * a ^ s = 0 := by
    rw [hd'] at hd
    exact hd
  rw [ht1] at hd2
  have h3 : 2 * a ^ s * (a - 1) = 0 := by linear_combination hd2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h2 h5
    · have ha0 : a = 0 := (pow_eq_zero_iff (by omega)).mp h5
      rw [ha0, eval_zero_fpoly (by omega)] at hfa
      exact neg_ne_zero.mpr one_ne_zero hfa
  · have ha1 : a = 1 := by linear_combination h4
    rw [ha1, fpoly_eq_mul ht1, derivative_mul] at hda
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add,
      eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hda
    rw [f1poly_eval_one h2 ht1] at hda
    exact one_ne_zero hda

end Resonant

/-- If `W` has the Wall initial window `(0, …, 0, 1)` and satisfies the recurrence, then every
polynomial killing `W` is divisible by `f`. -/
theorem fpoly_dvd_of_op_eq_zero {t : ℕ} (ht : 0 < t) {W : ℕ → E}
    (hW0 : ∀ i, i + 1 < t → W i = 0) (hW1 : W (t - 1) = 1) (hWs : IsSol t W)
    {q : E[X]} (hq : op q W = 0) : fpoly t ∣ q := by
  have hm := fpoly_monic (E := E) t
  rw [← modByMonic_eq_zero_iff_dvd hm]
  have hr : op (q %ₘ fpoly t) W = 0 := by
    have e := modByMonic_add_div q (fpoly t)
    have h2 : op q W = op (q %ₘ fpoly t) W + op (q /ₘ fpoly t) (op (fpoly t) W) := by
      conv_lhs => rw [← e]
      rw [op_add_apply, op_mul_apply, op_comm]
    rw [isSol_iff.mp hWs, map_zero, add_zero, hq] at h2
    exact h2.symm
  by_contra hne
  have hdeg : (q %ₘ fpoly t).natDegree < t := by
    have := natDegree_modByMonic_lt q hm (fpoly_ne_one ht)
    rwa [fpoly_natDegree] at this
  have h3 := congrFun hr (t - 1 - (q %ₘ fpoly t).natDegree)
  rw [Pi.zero_apply, op_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    show t - 1 - (q %ₘ fpoly t).natDegree + (q %ₘ fpoly t).natDegree = t - 1 by omega,
    hW1, mul_one] at h3
  · exact hne (leadingCoeff_eq_zero.mp h3)
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [hW0 _ (by omega), mul_zero]

theorem per_of_dvd {t K : ℕ} (hdvd : (fpoly t : E[X]) ∣ X ^ K - 1) {y : ℕ → E}
    (hy : IsSol t y) : Per K y := by
  obtain ⟨e, he⟩ := hdvd
  rw [per_iff, he, op_mul_apply, op_comm, isSol_iff.mp hy, map_zero]

/-- In the resonant case the Wall period `K` is prime to `p`. -/
theorem natCast_ne_zero_of_resonant [IsAlgClosed E] {p : ℕ} [Fact p.Prime] [CharP E p]
    (h2 : (2 : E) ≠ 0) {t K : ℕ} (ht : 2 ≤ t) (ht1 : (t : E) = 1) {W : ℕ → E}
    (hW0 : ∀ i, i + 1 < t → W i = 0) (hW1 : W (t - 1) = 1) (hWs : IsSol t W)
    (hKpos : 0 < K) (hWK : Per K W) (hmin : ∀ d, 0 < d → Per d W → K ≤ d) :
    (K : E) ≠ 0 := by
  intro hK0
  rw [CharP.cast_eq_zero_iff E p] at hK0
  obtain ⟨K', rfl⟩ := hK0
  have hp1 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hK'pos : 0 < K' := Nat.pos_of_ne_zero (by rintro rfl; simp at hKpos)
  have hdvd : (fpoly t : E[X]) ∣ X ^ (p * K') - 1 :=
    fpoly_dvd_of_op_eq_zero (by omega) hW0 hW1 hWs (per_iff.mp hWK)
  have hpow : (X ^ (p * K') - 1 : E[X]) = (X ^ K' - 1) ^ p := by
    rw [sub_pow_char, one_pow, ← pow_mul, Nat.mul_comm p K']
  rw [hpow] at hdvd
  have hsq := (fpoly_separable_of_resonant h2 ht1 ht).squarefree
  have hdvd' := (hsq.dvd_pow_iff_dvd (Fact.out : p.Prime).ne_zero).mp hdvd
  have := hmin K' hK'pos (per_of_dvd hdvd' hWs)
  nlinarith

end Poly

/-! ## 5. The central coordinate over an algebraically closed field -/

section Core

variable {E : Type*} [Field E]

theorem f1poly_eval_zero {t : ℕ} (ht : 0 < t) : (f1poly t : E[X]).eval 0 = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp [f1poly, eval_finsetSum, Finset.sum_range_succ']

/-- `∑_{j<t} (∑_{i<j} B (n+i)) A (n+j)`, the cross term in the central coordinate of
`x_n x_{n+1} ⋯ x_{n+t-1}`. -/
def Hc (t : ℕ) (A B : ℕ → E) (n : ℕ) : E :=
  ∑ j ∈ Finset.range t, (∑ i ∈ Finset.range j, B (n + i)) * A (n + j)

theorem Hc_per {t K : ℕ} {A B : ℕ → E} (hA : Per K A) (hB : Per K B) : Per K (Hc t A B) := by
  intro n
  unfold Hc
  apply Finset.sum_congr rfl
  intro j _
  rw [show n + K + j = (n + j) + K by omega, hA]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show n + K + i = (n + i) + K by omega, hB]

theorem Hc_eq_sum (t : ℕ) (A B : ℕ → E) :
    Hc t A B = ∑ j ∈ Finset.range t, ∑ i ∈ Finset.range j, op (X ^ i) B * op (X ^ j) A := by
  funext n
  simp only [Hc, Finset.sum_apply, Pi.mul_apply, op_X_pow_apply, Finset.sum_mul]

theorem Hc_add_left (t : ℕ) (A₁ A₂ B : ℕ → E) (n : ℕ) :
    Hc t (A₁ + A₂) B n = Hc t A₁ B n + Hc t A₂ B n := by
  simp only [Hc, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem Hc_add_right (t : ℕ) (A B₁ B₂ : ℕ → E) (n : ℕ) :
    Hc t A (B₁ + B₂) n = Hc t A B₁ n + Hc t A B₂ n := by
  simp only [Hc, Pi.add_apply, Finset.sum_add_distrib, add_mul]

theorem Hc_const_right (t : ℕ) (A : ℕ → E) (b : E) (n : ℕ) :
    Hc t A (fun _ => b) n = b * ∑ j ∈ Finset.range t, (j : E) * A (n + j) := by
  simp only [Hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Hc_const_left (t : ℕ) (a : E) (B : ℕ → E) (n : ℕ) :
    Hc t (fun _ => a) B n = a * ∑ i ∈ Finset.range t, ((t : E) - 1 - i) * B (n + i) := by
  simp only [Hc]
  rw [← Finset.sum_mul, sum_sum_lt t (fun i => B (n + i)), mul_comm]

/-- Every t-Fibonacci central sequence is `p K`-periodic. -/
theorem central_per_pK {p : ℕ} [CharP E p] {t K : ℕ} {A B C : ℕ → E} (hA : IsSol t A)
    (hB : IsSol t B) (hC : ∀ n, C (n + t) = ∑ k ∈ Finset.range t, C (n + k) + Hc t A B n)
    (hper : ∀ y : ℕ → E, IsSol t y → Per K y) : Per (p * K) C := by
  have hH := Hc_per (t := t) (hper A hA) (hper B hB)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → E, ∀ n, δ n = C (n + K) - C n := ⟨_, fun n => rfl⟩
  have hδs : IsSol t δ := by
    intro n
    have e1 : C (n + t + K) = ∑ k ∈ Finset.range t, C (n + k + K) + Hc t A B n := by
      rw [show n + t + K = (n + K) + t by omega, hC, hH n]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega
    simp only [hδ, Finset.sum_sub_distrib]
    rw [e1, hC n]
    ring
  have hδK := hper δ hδs
  have key : ∀ j n, C (n + j * K) = C n + j * δ n := by
    intro j
    induction j with
    | zero => intro n; simp
    | succ j ih =>
      intro n
      rw [show n + (j + 1) * K = (n + j * K) + K by ring]
      have e := hδ (n + j * K)
      rw [hδK.mul_left j n, ih n] at e
      push_cast
      linear_combination -e
  intro n
  rw [key p n, CharP.cast_eq_zero E p, zero_mul, add_zero]

/-- **Non-resonant case.** If `t ≠ 1` in `E`, the central sequence is `K`-periodic. -/
theorem central_per_NR [IsAlgClosed E] (h2 : (2 : E) ≠ 0) {t K : ℕ} (ht1 : (t : E) ≠ 1)
    {A B C : ℕ → E} (hA : IsSol t A) (hB : IsSol t B)
    (hC : ∀ n, C (n + t) = ∑ k ∈ Finset.range t, C (n + k) + Hc t A B n)
    (hper : ∀ y : ℕ → E, IsSol t y → Per K y) : Per K C := by
  have hf0 := fpoly_ne_zero (E := E) t
  have hgood : Good (fpoly t) (Hc t A B) := by
    rw [Hc_eq_sum]
    refine good_sum _ _ (fun j _ => good_sum _ _ (fun i _ => ?_))
    refine good_mul (fpoly t) (fpoly t) (fpoly t) hf0 hf0 ?_ ?_ ?_
    · rw [op_comm, isSol_iff.mp hB, map_zero]
    · rw [op_comm, isSol_iff.mp hA, map_zero]
    · intro α β hα hβ hαβ
      rcases root_mul_root h2 hα hβ hαβ with h | h
      · rw [h] at hα
        exact ht1 (fpoly_isRoot_one_iff.mp hα)
      · rw [h] at hβ
        exact ht1 (fpoly_isRoot_one_iff.mp hβ)
  obtain ⟨z, hz, hfz⟩ := exists_solve hgood (Hc_per (hper A hA) (hper B hB))
  have hCz : IsSol t (C - z) := by
    intro n
    have h1 := hC n
    have h3 := congrFun hfz n
    rw [op_fpoly_apply] at h3
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    linear_combination h1 - h3
  intro n
  have := hper _ hCz n
  simp only [Pi.sub_apply] at this
  linear_combination this + hz n

/-- **Resonant case.** If `t = 1` in `E` and `K ≠ 0` in `E`, the central sequence is
`K`-periodic iff `b₁ A = a₁ B`, where `a₁ = ∑_{k<t} (k+1) A k` and `b₁ = ∑_{k<t} (k+1) B k`. -/
theorem central_per_R [IsAlgClosed E] (h2 : (2 : E) ≠ 0) {t K : ℕ} (ht : 2 ≤ t)
    (ht1 : (t : E) = 1) (hK : (K : E) ≠ 0) {A B C : ℕ → E} (hA : IsSol t A) (hB : IsSol t B)
    (hC : ∀ n, C (n + t) = ∑ k ∈ Finset.range t, C (n + k) + Hc t A B n)
    (hper : ∀ y : ℕ → E, IsSol t y → Per K y) :
    Per K C ↔ ∀ n, (∑ k ∈ Finset.range t, ((k : E) + 1) * B k) * A n =
      (∑ k ∈ Finset.range t, ((k : E) + 1) * A k) * B n := by
  obtain ⟨a1, ha1⟩ : ∃ a1 : E, a1 = ∑ k ∈ Finset.range t, ((k : E) + 1) * A k := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b1 : E, b1 = ∑ k ∈ Finset.range t, ((k : E) + 1) * B k := ⟨_, rfl⟩
  rw [← ha1, ← hb1]
  have hfeq := fpoly_eq_mul (E := E) ht1
  have hs1 := sum_add_one_eq_one h2 ht1
  have hsj := sum_cast_eq_zero h2 ht1
  have hf1ne := f1poly_ne_zero h2 ht1
  have hconst : ∀ y : ℕ → E, IsSol t y → ∀ n,
      op (f1poly t) y n = ∑ k ∈ Finset.range t, ((k : E) + 1) * y k := by
    intro y hy n
    induction n with
    | zero => rw [op_f1poly_apply]; simp
    | succ n ih =>
      have h0 : op (X - Polynomial.C 1) (op (f1poly t) y) = 0 := by
        rw [← op_mul_apply, ← hfeq]
        exact isSol_iff.mp hy
      have := congrFun h0 n
      rw [Pi.zero_apply, op_X_sub_C_apply, one_mul, sub_eq_zero] at this
      rw [this, ih]
  obtain ⟨A', hA'⟩ : ∃ A' : ℕ → E, ∀ n, A' n = A n - a1 := ⟨_, fun n => rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℕ → E, ∀ n, B' n = B n - b1 := ⟨_, fun n => rfl⟩
  have hf1A : op (f1poly t) A' = 0 := by
    funext n
    rw [Pi.zero_apply, op_f1poly_apply]
    have e := hconst A hA n
    rw [op_f1poly_apply] at e
    simp only [hA', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs1, e, ha1]
    ring
  have hf1B : op (f1poly t) B' = 0 := by
    funext n
    rw [Pi.zero_apply, op_f1poly_apply]
    have e := hconst B hB n
    rw [op_f1poly_apply] at e
    simp only [hB', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs1, e, hb1]
    ring
  have hsolA' : IsSol t A' := isSol_iff.mpr (by rw [hfeq, op_mul_apply, hf1A, map_zero])
  have hsolB' : IsSol t B' := isSol_iff.mpr (by rw [hfeq, op_mul_apply, hf1B, map_zero])
  obtain ⟨D, hD⟩ : ∃ D : ℕ → E, ∀ n, D n = b1 * A n - a1 * B n := ⟨_, fun n => rfl⟩
  have hD' : D = b1 • A' - a1 • B' := by
    funext n
    rw [hD, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hA', hB', smul_eq_mul, smul_eq_mul]
    ring
  have hf1D : op (f1poly t) D = 0 := by
    rw [hD', map_sub, map_smul, map_smul, hf1A, hf1B, smul_zero, smul_zero, sub_zero]
  have hsolD : IsSol t D := isSol_iff.mpr (by rw [hfeq, op_mul_apply, hf1D, map_zero])
  have hAeq : A = A' + fun _ => a1 := by
    funext m
    simp only [Pi.add_apply, hA']
    ring
  have hBeq : B = B' + fun _ => b1 := by
    funext m
    simp only [Pi.add_apply, hB']
    ring
  have hdec : ∀ n, Hc t A B n = Hc t A' B' n - D (n + t) := by
    intro n
    have e1 : Hc t A B n = Hc t A' B' n + b1 * ∑ j ∈ Finset.range t, (j : E) * A' (n + j) +
        a1 * ∑ i ∈ Finset.range t, ((t : E) - 1 - i) * B' (n + i) +
        b1 * ∑ j ∈ Finset.range t, (j : E) * a1 := by
      rw [hAeq, hBeq, Hc_add_left, Hc_add_right, Hc_add_right, Hc_const_right t A' b1 n,
        Hc_const_left t a1 B' n, Hc_const_right t (fun _ => a1) b1 n]
      ring
    have e2 : b1 * ∑ j ∈ Finset.range t, (j : E) * a1 = 0 := by
      rw [← Finset.sum_mul, hsj, zero_mul, mul_zero]
    have e3 : a1 * ∑ i ∈ Finset.range t, ((t : E) - 1 - i) * B' (n + i) =
        -(a1 * ∑ i ∈ Finset.range t, (i : E) * B' (n + i)) := by
      rw [ht1, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have e4 : ∑ j ∈ Finset.range t, (j : E) * D (n + j) = - D (n + t) := by
      have h1 := congrFun hf1D n
      rw [Pi.zero_apply, op_f1poly_apply] at h1
      have h3 : ∑ j ∈ Finset.range t, (j : E) * D (n + j) =
          ∑ j ∈ Finset.range t, ((j : E) + 1) * D (n + j) -
            ∑ j ∈ Finset.range t, D (n + j) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [h3, h1, ← hsolD n]
      ring
    have e5 : ∑ j ∈ Finset.range t, (j : E) * D (n + j) =
        b1 * ∑ j ∈ Finset.range t, (j : E) * A' (n + j) -
          a1 * ∑ j ∈ Finset.range t, (j : E) * B' (n + j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hD', Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    linear_combination e1 + e2 + e3 + e4 - e5
  have hgood : Good (fpoly t) (Hc t A' B') := by
    rw [Hc_eq_sum]
    refine good_sum _ _ (fun j _ => good_sum _ _ (fun i _ => ?_))
    refine good_mul (fpoly t) (f1poly t) (f1poly t) hf1ne hf1ne ?_ ?_ ?_
    · rw [op_comm, hf1B, map_zero]
    · rw [op_comm, hf1A, map_zero]
    · intro α β hα hβ hαβ
      obtain ⟨hα1, hα2⟩ := root_f1poly h2 ht1 hα
      obtain ⟨hβ1, hβ2⟩ := root_f1poly h2 ht1 hβ
      rcases root_mul_root h2 hα1 hβ1 hαβ with h | h
      · exact hα2 h
      · exact hβ2 h
  obtain ⟨z, hz, hfz⟩ := exists_solve hgood (Hc_per (hper _ hsolA') (hper _ hsolB'))
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → E, ∀ n, Y n = C n - z n := ⟨_, fun n => rfl⟩
  have hfY : ∀ n, op (fpoly t) Y n = - D (n + t) := by
    intro n
    rw [op_fpoly_apply]
    simp only [hY, Finset.sum_sub_distrib]
    have h1 := hC n
    have h3 := congrFun hfz n
    rw [op_fpoly_apply] at h3
    rw [hdec n] at h1
    linear_combination h1 - h3
  constructor
  · intro hCK n
    have hYK : Per K Y := by
      intro m
      rw [hY, hY, hCK m, hz m]
    have hY1 : op (X ^ K - 1) Y = 0 := per_iff.mp hYK
    have hfY' : op (fpoly t) Y = - op (X ^ t) D := by
      funext m
      rw [hfY, Pi.neg_apply, op_X_pow_apply]
    have hY2 : op (f1poly t * fpoly t) Y = 0 := by
      rw [op_mul_apply, hfY', map_neg, op_comm, hf1D, map_zero, neg_zero]
    classical
    have hsq : Squarefree (X ^ K - 1 : E[X]) := by
      have := separable_X_pow_sub_C (1 : E) hK one_ne_zero
      rw [map_one] at this
      exact this.squarefree
    have hg1 : EuclideanDomain.gcd (X ^ K - 1 : E[X]) (f1poly t * fpoly t) ∣ X ^ K - 1 :=
      EuclideanDomain.gcd_dvd_left _ _
    have hg2 : EuclideanDomain.gcd (X ^ K - 1 : E[X]) (f1poly t * fpoly t) ∣
        f1poly t * fpoly t := EuclideanDomain.gcd_dvd_right _ _
    have hgY : op (EuclideanDomain.gcd (X ^ K - 1 : E[X]) (f1poly t * fpoly t)) Y = 0 := by
      rw [EuclideanDomain.gcd_eq_gcd_ab, op_add_apply, op_mul_apply, op_mul_apply, op_comm, hY1,
        map_zero, zero_add, op_comm, hY2, map_zero]
    have hsqg : Squarefree (EuclideanDomain.gcd (X ^ K - 1 : E[X]) (f1poly t * fpoly t)) :=
      hsq.squarefree_of_dvd hg1
    have hg3 : EuclideanDomain.gcd (X ^ K - 1 : E[X]) (f1poly t * fpoly t) ∣ fpoly t ^ 2 :=
      hg2.trans ⟨X - Polynomial.C 1, by rw [hfeq]; ring⟩
    obtain ⟨e, he⟩ := (hsqg.dvd_pow_iff_dvd two_ne_zero).mp hg3
    have hfY0 : op (fpoly t) Y = 0 := by
      rw [he, op_mul_apply, op_comm, hgY, map_zero]
    have hDt : op (X ^ t) D = 0 := by
      have h5 := hfY'
      rw [hfY0] at h5
      exact neg_eq_zero.mp h5.symm
    have hcop : IsCoprime (X ^ t : E[X]) (f1poly t) := by
      apply IsCoprime.pow_left
      rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero,
        f1poly_eval_zero (by omega)]
      exact one_ne_zero
    have hD0 : D = 0 := eq_zero_of_coprime hcop hDt hf1D
    have h6 := congrFun hD0 n
    rw [Pi.zero_apply, hD] at h6
    linear_combination h6
  · intro hDz
    have hsolY : IsSol t Y := by
      rw [isSol_iff]
      funext n
      rw [Pi.zero_apply, hfY, hD, hDz, sub_self, neg_zero]
    intro n
    have h7 := hper Y hsolY n
    rw [hY, hY] at h7
    linear_combination h7 + hz n

end Core

/-! ## 6. t-step Fibonacci numbers and Wall numbers -/

section Wall

/-- Seed `(0, …, 0, 1)` of `F_n(t)`, written multiplicatively. -/
def wallSeed (t : ℕ) : List (Multiplicative ℕ) :=
  List.replicate (t - 1) 1 ++ [Multiplicative.ofAdd 1]

/-- The t-step Fibonacci numbers `F_n(t)`: `F_0 = ⋯ = F_{t-2} = 0`, `F_{t-1} = 1`,
`F_{n+t} = F_n + ⋯ + F_{n+t-1}`. -/
def wallNat (t n : ℕ) : ℕ := Multiplicative.toAdd (paperSeq t (wallSeed t) n)

theorem wallSeed_length {t : ℕ} (ht : 0 < t) : (wallSeed t).length = t := by
  simp [wallSeed]
  omega

theorem wallNat_lt {t : ℕ} (ht : 0 < t) {i : ℕ} (hi : i < t) :
    wallNat t i = if i = t - 1 then 1 else 0 := by
  rw [wallNat, paperSeq_lt t (wallSeed t) (by rw [wallSeed_length ht]; exact hi), wallSeed,
    getD_replicate_append]
  by_cases h : i < t - 1
  · rw [if_pos h, if_neg (show ¬ i = t - 1 by omega)]
    rfl
  · rw [if_neg h, if_pos (show i = t - 1 by omega), show i - (t - 1) = 0 by omega]
    rfl

theorem toAdd_prod_ofFn {M : Type*} [AddCommMonoid M] (g : ℕ → Multiplicative M) (m n : ℕ) :
    Multiplicative.toAdd (List.ofFn fun i : Fin n => g (m + i)).prod =
      ∑ i ∈ Finset.range n, Multiplicative.toAdd (g (m + i)) := by
  rw [List.prod_ofFn, toAdd_prod,
    Fin.sum_univ_eq_sum_range (fun i => Multiplicative.toAdd (g (m + i)))]

theorem wallNat_rec {t : ℕ} (ht : 0 < t) (m : ℕ) :
    wallNat t (m + t) = ∑ i ∈ Finset.range t, wallNat t (m + i) := by
  rw [wallNat, paperSeq_rec t _ (by rw [wallSeed_length ht]),
    toAdd_prod_ofFn (paperSeq t (wallSeed t)) m t]
  rfl

/-- `F_n(t) mod m` in `Multiplicative (ZMod m)`. -/
def wallMod (t m n : ℕ) : Multiplicative (ZMod m) :=
  Multiplicative.ofAdd ((wallNat t n : ℕ) : ZMod m)

theorem isTFib_wallMod {t : ℕ} (ht : 0 < t) (m : ℕ) : IsTFib t (wallMod t m) := by
  intro n
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod_ofFn (wallMod t m) n t]
  show ((wallNat t (n + t) : ℕ) : ZMod m) = ∑ i ∈ Finset.range t, ((wallNat t (n + i) : ℕ) : ZMod m)
  rw [wallNat_rec ht, Nat.cast_sum]

/-- `K(t, m)`: the period of `F_n(t) mod m` (the Wall number). -/
noncomputable def K (t m : ℕ) : ℕ := minimalPeriod (step t) (win t (wallMod t m) 0)

theorem isPeriodicPt_wall_iff {t m : ℕ} (ht : 0 < t) (d : ℕ) :
    IsPeriodicPt (step t) d (win t (wallMod t m) 0) ↔
      ∀ n, ((wallNat t (n + d) : ℕ) : ZMod m) = wallNat t n := by
  rw [isPeriodicPt_win_iff ht (isTFib_wallMod ht m)]
  constructor
  · intro h n
    exact congrArg Multiplicative.toAdd (h n)
  · intro h n
    exact congrArg Multiplicative.ofAdd (h n)

/-- `K(t, m)` is the least period of `F_n(t) mod m`. -/
theorem K_spec {t m : ℕ} [NeZero m] (ht : 0 < t) :
    0 < K t m ∧ (∀ n, ((wallNat t (n + K t m) : ℕ) : ZMod m) = wallNat t n) ∧
      ∀ d, 0 < d → (∀ n, ((wallNat t (n + d) : ℕ) : ZMod m) = wallNat t n) → K t m ≤ d :=
  ⟨minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_step _ _),
    (isPeriodicPt_wall_iff ht _).mp (isPeriodicPt_minimalPeriod _ _),
    fun d hd h => IsPeriodicPt.minimalPeriod_le hd ((isPeriodicPt_wall_iff ht d).mpr h)⟩

theorem K_dvd {t m : ℕ} (ht : 0 < t) {d : ℕ}
    (h : ∀ n, ((wallNat t (n + d) : ℕ) : ZMod m) = wallNat t n) : K t m ∣ d :=
  ((isPeriodicPt_wall_iff ht d).mpr h).minimalPeriod_dvd

theorem wallMod_win {t m : ℕ} (ht : 0 < t) :
    win t (wallMod t m) 0 =
      fun i : Fin t => Multiplicative.ofAdd (if (i : ℕ) = t - 1 then (1 : ZMod m) else 0) := by
  funext i
  simp only [win, wallMod, Nat.zero_add]
  rw [wallNat_lt ht i.isLt]
  split_ifs <;> simp

end Wall

/-! ## 7. Transport to the Heisenberg group -/

section HeisCoords

variable {p : ℕ}

theorem heis_prod_ofFn (g : ℕ → Heis p) (m : ℕ) : ∀ n : ℕ,
    (List.ofFn fun i : Fin n => g (m + i)).prod =
      ⟨∑ i ∈ Finset.range n, (g (m + i)).a, ∑ i ∈ Finset.range n, (g (m + i)).b,
        ∑ i ∈ Finset.range n, (g (m + i)).c +
          ∑ j ∈ Finset.range n, (∑ i ∈ Finset.range j, (g (m + i)).b) * (g (m + j)).a⟩ := by
  intro n
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ext
    · simp [Finset.sum_range_succ]
    · simp [Finset.sum_range_succ]
    · simp only [Heis.mul_c, Finset.sum_range_succ]
      ring

theorem coords_rec {t : ℕ} {x : ℕ → Heis p} (hx : IsTFib t x) (m : ℕ) :
    (x (m + t)).a = ∑ i ∈ Finset.range t, (x (m + i)).a ∧
    (x (m + t)).b = ∑ i ∈ Finset.range t, (x (m + i)).b ∧
    (x (m + t)).c = ∑ i ∈ Finset.range t, (x (m + i)).c +
      ∑ j ∈ Finset.range t, (∑ i ∈ Finset.range j, (x (m + i)).b) * (x (m + j)).a := by
  rw [hx m, heis_prod_ofFn x m t]
  exact ⟨rfl, rfl, rfl⟩

/-- `I_a = ∑_{k<t} (k+1) a_k`. -/
def Ia (t : ℕ) (x : ℕ → Heis p) : ZMod p := ∑ k ∈ Finset.range t, ((k : ZMod p) + 1) * (x k).a

/-- `I_b = ∑_{k<t} (k+1) b_k`. -/
def Ib (t : ℕ) (x : ℕ → Heis p) : ZMod p := ∑ k ∈ Finset.range t, ((k : ZMod p) + 1) * (x k).b

end HeisCoords

section Transport

variable {p : ℕ} [hp : Fact p.Prime]

/-- An algebraic closure of `ZMod p`. -/
abbrev Ebar (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

theorem two_ne_zero_Ebar (hp2 : p ≠ 2) : (2 : Ebar p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : Ebar p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (Ebar p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')

/-- `F_n(t)` in `Ebar p`. -/
noncomputable def wallE (p t : ℕ) [Fact p.Prime] (n : ℕ) : Ebar p := (wallNat t n : Ebar p)

theorem wallE_facts {t : ℕ} (ht : 2 ≤ t) :
    (∀ i, i + 1 < t → wallE p t i = 0) ∧ wallE p t (t - 1) = 1 ∧ IsSol t (wallE p t) ∧
      0 < K t p ∧ Per (K t p) (wallE p t) ∧
      ∀ d, 0 < d → Per d (wallE p t) → K t p ≤ d := by
  have ht0 : 0 < t := by omega
  obtain ⟨hKpos, hKper, hKmin⟩ := K_spec (m := p) ht0
  have hcast : ∀ k : ℕ, algebraMap (ZMod p) (Ebar p) (k : ZMod p) = (k : Ebar p) :=
    fun k => map_natCast _ k
  have hinj : Injective (algebraMap (ZMod p) (Ebar p)) := (algebraMap (ZMod p) (Ebar p)).injective
  refine ⟨fun i hi => ?_, ?_, fun n => ?_, hKpos, fun n => ?_, fun d hd h => hKmin d hd ?_⟩
  · simp only [wallE]
    rw [wallNat_lt ht0 (i := i) (by omega), if_neg (show ¬ i = t - 1 by omega), Nat.cast_zero]
  · simp only [wallE]
    rw [wallNat_lt ht0 (i := t - 1) (by omega), if_pos rfl, Nat.cast_one]
  · simp only [wallE]
    rw [wallNat_rec ht0, Nat.cast_sum]
  · simp only [wallE]
    rw [← hcast, ← hcast, hKper n]
  · intro n
    apply hinj
    rw [hcast, hcast]
    exact h n

theorem per_K_of_isSol {t : ℕ} (ht : 2 ≤ t) {y : ℕ → Ebar p} (hy : IsSol t y) :
    Per (K t p) y := by
  obtain ⟨hW0, hW1, hWs, _, hWK, _⟩ := wallE_facts (p := p) ht
  exact per_of_dvd (fpoly_dvd_of_op_eq_zero (by omega) hW0 hW1 hWs (per_iff.mp hWK)) hy

/-- In the resonant case `p ∣ t - 1`, the polynomial `f` is separable over `ZMod p`. -/
theorem fpoly_separable_ZMod {t : ℕ} (hp2 : p ≠ 2) (ht : 2 ≤ t) (hd : p ∣ t - 1) :
    (fpoly t : (ZMod p)[X]).Separable := by
  have ht1 : (t : Ebar p) = 1 := (natCast_eq_one_iff (p := p) (by omega)).mpr hd
  have hmap : (fpoly t : (ZMod p)[X]).map (algebraMap (ZMod p) (Ebar p)) = fpoly t := by
    simp [fpoly, Polynomial.map_sum]
  rw [← separable_map (algebraMap (ZMod p) (Ebar p)), hmap]
  exact fpoly_separable_of_resonant (two_ne_zero_Ebar hp2) ht1 ht

/-- In the resonant case `p ∣ t - 1`, `p ∤ K(t, p)`. -/
theorem not_dvd_K {t : ℕ} (hp2 : p ≠ 2) (ht : 2 ≤ t) (hd : p ∣ t - 1) : ¬ p ∣ K t p := by
  obtain ⟨hW0, hW1, hWs, hKpos, hWK, hmin⟩ := wallE_facts (p := p) ht
  have ht1 : (t : Ebar p) = 1 := (natCast_eq_one_iff (p := p) (by omega)).mpr hd
  have := natCast_ne_zero_of_resonant (p := p) (two_ne_zero_Ebar hp2) ht ht1 hW0 hW1 hWs hKpos
    hWK hmin
  rwa [Ne, CharP.cast_eq_zero_iff (Ebar p) p] at this

/-- **Main theorem (window form).** For every odd prime `p`, every `t ≥ 2` and every
t-Fibonacci sequence `x` in `Heis p`: the window is `p K`-periodic; if `p ∤ t - 1` it is
`K`-periodic; if `p ∣ t - 1` it is `K`-periodic iff `I_b a_n = I_a b_n` for all `n`. -/
theorem main_window (hp2 : p ≠ 2) {t : ℕ} (ht : 2 ≤ t) {x : ℕ → Heis p} (hx : IsTFib t x) :
    IsPeriodicPt (step t) (p * K t p) (win t x 0) ∧
    (¬ p ∣ t - 1 → IsPeriodicPt (step t) (K t p) (win t x 0)) ∧
    (p ∣ t - 1 → (IsPeriodicPt (step t) (K t p) (win t x 0) ↔
      ∀ n, Ib t x * (x n).a = Ia t x * (x n).b)) := by
  have hinj : Injective (algebraMap (ZMod p) (Ebar p)) := (algebraMap (ZMod p) (Ebar p)).injective
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Ebar p, ∀ n, A n = algebraMap (ZMod p) (Ebar p) (x n).a :=
    ⟨_, fun n => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Ebar p, ∀ n, B n = algebraMap (ZMod p) (Ebar p) (x n).b :=
    ⟨_, fun n => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Ebar p, ∀ n, C n = algebraMap (ZMod p) (Ebar p) (x n).c :=
    ⟨_, fun n => rfl⟩
  have hAs : IsSol t A := by
    intro n
    simp only [hA, (coords_rec hx n).1, map_sum]
  have hBs : IsSol t B := by
    intro n
    simp only [hB, (coords_rec hx n).2.1, map_sum]
  have hCs : ∀ n, C (n + t) = ∑ k ∈ Finset.range t, C (n + k) + Hc t A B n := by
    intro n
    simp only [hC, (coords_rec hx n).2.2, map_add, map_sum, map_mul, Hc, hA, hB]
  have hper : ∀ y, IsSol t y → Per (K t p) y := fun y hy => per_K_of_isSol ht hy
  have h2 := two_ne_zero_Ebar hp2
  have hAK := hper A hAs
  have hBK := hper B hBs
  have hiff : ∀ d, Per d A → Per d B →
      (IsPeriodicPt (step t) d (win t x 0) ↔ Per d C) := by
    intro d hAd hBd
    rw [isPeriodicPt_win_iff (by omega) hx]
    constructor
    · intro h n
      rw [hC, hC, h n]
    · intro h n
      have ha := hAd n
      have hb := hBd n
      have hc := h n
      rw [hA, hA] at ha
      rw [hB, hB] at hb
      rw [hC, hC] at hc
      exact Heis.ext (hinj ha) (hinj hb) (hinj hc)
  refine ⟨(hiff _ (fun n => hAK.mul_left p n) (fun n => hBK.mul_left p n)).mpr
    (central_per_pK hAs hBs hCs hper), fun hnd => ?_, fun hd => ?_⟩
  · refine (hiff _ hAK hBK).mpr (central_per_NR h2 (fun h => hnd ?_) hAs hBs hCs hper)
    exact (natCast_eq_one_iff (p := p) (by omega)).mp h
  · obtain ⟨hW0, hW1, hWs, hKpos, hWK, hmin⟩ := wallE_facts (p := p) ht
    have ht1 : (t : Ebar p) = 1 := (natCast_eq_one_iff (p := p) (by omega)).mpr hd
    have hK := natCast_ne_zero_of_resonant (p := p) h2 ht ht1 hW0 hW1 hWs hKpos hWK hmin
    rw [hiff _ hAK hBK, central_per_R h2 ht ht1 hK hAs hBs hCs hper]
    have eIa : algebraMap (ZMod p) (Ebar p) (Ia t x) =
        ∑ k ∈ Finset.range t, ((k : Ebar p) + 1) * A k := by
      simp [Ia, hA, map_sum]
    have eIb : algebraMap (ZMod p) (Ebar p) (Ib t x) =
        ∑ k ∈ Finset.range t, ((k : Ebar p) + 1) * B k := by
      simp [Ib, hB, map_sum]
    rw [← eIa, ← eIb]
    constructor
    · intro h n
      apply hinj
      have h3 := h n
      rw [hA, hB] at h3
      rw [map_mul, map_mul]
      exact h3
    · intro h n
      rw [hA, hB, ← map_mul, ← map_mul, h n]

/-- Abelian part of the window is the image of `step` under the coordinate maps. -/
theorem minimalPeriod_eq_pK (hp2 : p ≠ 2) {t : ℕ} (ht : 2 ≤ t) {x : ℕ → Heis p}
    (hx : IsTFib t x) (hab : ∀ d, IsPeriodicPt (step t) d (win t x 0) → K t p ∣ d)
    (hd : p ∣ t - 1) (hD : ¬ ∀ n, Ib t x * (x n).a = Ia t x * (x n).b) :
    minimalPeriod (step t) (win t x 0) = p * K t p := by
  obtain ⟨hpK, _, hR⟩ := main_window hp2 ht hx
  have hKpos : 0 < K t p := (K_spec (m := p) (by omega)).1
  have hnot : ¬ IsPeriodicPt (step t) (K t p) (win t x 0) := fun h => hD ((hR hd).mp h)
  obtain ⟨r, hr⟩ := hab _ (isPeriodicPt_minimalPeriod (step t) (win t x 0))
  have hLpK := hpK.minimalPeriod_dvd
  rw [hr, Nat.mul_comm p] at hLpK
  have hrp : r ∣ p := Nat.dvd_of_mul_dvd_mul_left hKpos hLpK
  rcases (Nat.dvd_prime hp.out).mp hrp with h | h
  · exfalso
    apply hnot
    rw [h, mul_one] at hr
    rw [← hr]
    exact isPeriodicPt_minimalPeriod _ _
  · rw [hr, h, Nat.mul_comm]

theorem minimalPeriod_eq_K (hp2 : p ≠ 2) {t : ℕ} (ht : 2 ≤ t) {x : ℕ → Heis p}
    (hx : IsTFib t x) (hab : ∀ d, IsPeriodicPt (step t) d (win t x 0) → K t p ∣ d)
    (h : ¬ p ∣ t - 1 ∨ ∀ n, Ib t x * (x n).a = Ia t x * (x n).b) :
    minimalPeriod (step t) (win t x 0) = K t p := by
  obtain ⟨_, hNR, hR⟩ := main_window hp2 ht hx
  have hper : IsPeriodicPt (step t) (K t p) (win t x 0) := by
    by_cases hd : p ∣ t - 1
    · exact (hR hd).mpr (h.resolve_left (not_not.mpr hd))
    · exact hNR hd
  exact Nat.dvd_antisymm hper.minimalPeriod_dvd
    (hab _ (isPeriodicPt_minimalPeriod (step t) (win t x 0)))

theorem invariant_iff {t : ℕ} {x : ℕ → Heis p}
    (hspan : ∃ m₁ m₂, (x m₁).a * (x m₂).b - (x m₂).a * (x m₁).b ≠ 0) :
    (∀ n, Ib t x * (x n).a = Ia t x * (x n).b) ↔ (Ia t x = 0 ∧ Ib t x = 0) := by
  obtain ⟨m₁, m₂, hdet⟩ := hspan
  constructor
  · intro h
    have h1 := h m₁
    have h2 := h m₂
    have e1 : Ib t x * ((x m₁).a * (x m₂).b - (x m₂).a * (x m₁).b) = 0 := by
      linear_combination (x m₂).b * h1 - (x m₁).b * h2
    have e2 : Ia t x * ((x m₁).a * (x m₂).b - (x m₂).a * (x m₁).b) = 0 := by
      linear_combination (x m₂).a * h1 - (x m₁).a * h2
    exact ⟨(mul_eq_zero.mp e2).resolve_right hdet, (mul_eq_zero.mp e1).resolve_right hdet⟩
  · rintro ⟨h1, h2⟩ n
    rw [h1, h2]
    ring

theorem wallZ_lt {t : ℕ} (ht : 0 < t) {i : ℕ} (hi : i < t) :
    ((wallNat t i : ℕ) : ZMod p) = if i = t - 1 then 1 else 0 := by
  rw [wallNat_lt ht hi]
  split_ifs <;> simp

/-- **Invariant form.** If the abelian sequence has exact period `K` and spans `ZMod p ^ 2`,
then the period is `p K` iff `p ∣ t - 1` and `I = (I_a, I_b) ≠ 0`. -/
theorem minimalPeriod_eq_of_invariant (hp2 : p ≠ 2) {t : ℕ} (ht : 2 ≤ t) {x : ℕ → Heis p}
    (hx : IsTFib t x) (hab : ∀ d, IsPeriodicPt (step t) d (win t x 0) → K t p ∣ d)
    (hspan : ∃ m₁ m₂, (x m₁).a * (x m₂).b - (x m₂).a * (x m₁).b ≠ 0) :
    (p ∣ t - 1 → (Ia t x ≠ 0 ∨ Ib t x ≠ 0) →
      minimalPeriod (step t) (win t x 0) = p * K t p) ∧
    (Ia t x = 0 ∧ Ib t x = 0 → minimalPeriod (step t) (win t x 0) = K t p) ∧
    (¬ p ∣ t - 1 → minimalPeriod (step t) (win t x 0) = K t p) := by
  refine ⟨fun hd hI => minimalPeriod_eq_pK hp2 ht hx hab hd ?_, fun hI =>
    minimalPeriod_eq_K hp2 ht hx hab (Or.inr ((invariant_iff hspan).mpr hI)),
    fun hnd => minimalPeriod_eq_K hp2 ht hx hab (Or.inl hnd)⟩
  rw [invariant_iff hspan]
  rintro ⟨h1, h2⟩
  rcases hI with h | h
  · exact h h1
  · exact h h2

/-- Seeds whose abelian window is a pair of unit vectors at positions `ia ≠ ib`. -/
theorem minimalPeriod_of_unit_window (hp2 : p ≠ 2) {t : ℕ} (ht : 2 ≤ t) {x : ℕ → Heis p}
    (hx : IsTFib t x) (hab : ∀ d, IsPeriodicPt (step t) d (win t x 0) → K t p ∣ d)
    (ia ib : ℕ) (hia : ia < t) (hib : ib < t) (hne : ia ≠ ib)
    (ha : ∀ i < t, (x i).a = if i = ia then 1 else 0)
    (hb : ∀ i < t, (x i).b = if i = ib then 1 else 0)
    (hI : p ∣ t - 1 → ((ia : ZMod p) + 1 ≠ 0 ∨ (ib : ZMod p) + 1 ≠ 0)) :
    minimalPeriod (step t) (win t x 0) = if p ∣ t - 1 then p * K t p else K t p := by
  have eIa : Ia t x = (ia : ZMod p) + 1 := by
    rw [Ia, Finset.sum_eq_single ia]
    · rw [ha ia hia, if_pos rfl, mul_one]
    · intro k hk hk'
      rw [ha k (Finset.mem_range.mp hk), if_neg hk', mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hia) h
  have eIb : Ib t x = (ib : ZMod p) + 1 := by
    rw [Ib, Finset.sum_eq_single ib]
    · rw [hb ib hib, if_pos rfl, mul_one]
    · intro k hk hk'
      rw [hb k (Finset.mem_range.mp hk), if_neg hk', mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hib) h
  split_ifs with hd
  · refine minimalPeriod_eq_pK hp2 ht hx hab hd ?_
    intro h
    have h1 := h ia
    have h2 := h ib
    rw [ha ia hia, hb ia hia, if_pos rfl, if_neg hne, eIa, eIb] at h1
    rw [ha ib hib, hb ib hib, if_pos rfl, if_neg (Ne.symm hne), eIa, eIb] at h2
    simp only [mul_one, mul_zero] at h1 h2
    rcases hI hd with h3 | h3
    · exact h3 h2.symm
    · exact h3 h1
  · exact minimalPeriod_eq_K hp2 ht hx hab (Or.inl hd)

theorem eq_of_isSol {F : Type*} [Field F] {t : ℕ} {y z : ℕ → F} (hy : IsSol t y)
    (hz : IsSol t z) (h0 : ∀ i < t, y i = z i) : ∀ n, y n = z n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases lt_or_ge n t with hn | hn
  · exact h0 n hn
  · rw [show n = (n - t) + t by omega, hy, hz]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    exact ih _ (by omega)

theorem wallZ_isSol {t : ℕ} (ht : 0 < t) : IsSol t (fun n => ((wallNat t n : ℕ) : ZMod p)) := by
  intro n
  show ((wallNat t (n + t) : ℕ) : ZMod p) =
    ∑ k ∈ Finset.range t, ((wallNat t (n + k) : ℕ) : ZMod p)
  rw [wallNat_rec ht, Nat.cast_sum]

theorem b_isSol {t : ℕ} {x : ℕ → Heis p} (hx : IsTFib t x) : IsSol t (fun n => (x n).b) :=
  fun n => (coords_rec hx n).2.1

theorem a_isSol {t : ℕ} {x : ℕ → Heis p} (hx : IsTFib t x) : IsSol t (fun n => (x n).a) :=
  fun n => (coords_rec hx n).1

/-- Exact abelian period when the `b`-window is the Wall window. -/
theorem hab_of_b {t : ℕ} (ht : 2 ≤ t) {x : ℕ → Heis p} (hx : IsTFib t x)
    (hb : ∀ i < t, (x i).b = if i = t - 1 then 1 else 0) :
    ∀ d, IsPeriodicPt (step t) d (win t x 0) → K t p ∣ d := by
  intro d hd
  have hper := (isPeriodicPt_win_iff (by omega) hx d).mp hd
  have hbw : ∀ n, (x n).b = ((wallNat t n : ℕ) : ZMod p) :=
    eq_of_isSol (b_isSol hx) (wallZ_isSol (by omega)) (fun i hi => by
      rw [hb i hi, wallZ_lt (by omega) hi])
  refine K_dvd (by omega) ?_
  intro n
  rw [← hbw, ← hbw, hper n]

/-- Exact abelian period when the abelian window is `a = e_{t-3}`, `b = e_{t-2}`. -/
theorem hab_of_ab {t : ℕ} (ht : 3 ≤ t) {x : ℕ → Heis p} (hx : IsTFib t x)
    (ha : ∀ i < t, (x i).a = if i = t - 3 then 1 else 0)
    (hb : ∀ i < t, (x i).b = if i = t - 2 then 1 else 0) :
    ∀ d, IsPeriodicPt (step t) d (win t x 0) → K t p ∣ d := by
  intro d hd
  have hper := (isPeriodicPt_win_iff (by omega) hx d).mp hd
  have hys : IsSol t (fun n => (x (n + 1)).b - (x n).a) := by
    intro n
    show (x (n + t + 1)).b - (x (n + t)).a =
      ∑ k ∈ Finset.range t, ((x (n + k + 1)).b - (x (n + k)).a)
    rw [show n + t + 1 = (n + 1) + t by omega, (coords_rec hx (n + 1)).2.1,
      (coords_rec hx n).1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [show n + 1 + k = n + k + 1 by omega]
  have hbt : (x t).b = 1 := by
    have e := (coords_rec hx 0).2.1
    simp only [Nat.zero_add] at e
    rw [e, Finset.sum_eq_single (t - 2)]
    · rw [hb (t - 2) (by omega), if_pos rfl]
    · intro k hk hk'
      rw [hb k (Finset.mem_range.mp hk), if_neg hk']
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hyw : ∀ n, (x (n + 1)).b - (x n).a = ((wallNat t n : ℕ) : ZMod p) :=
    eq_of_isSol hys (wallZ_isSol (by omega)) (fun i hi => by
      show (x (i + 1)).b - (x i).a = ((wallNat t i : ℕ) : ZMod p)
      rw [wallZ_lt (by omega) hi]
      by_cases h1 : i + 1 < t
      · rw [hb (i + 1) h1, ha i hi, if_neg (show ¬ i = t - 1 by omega)]
        by_cases h3 : i = t - 3
        · rw [if_pos (show i + 1 = t - 2 by omega), if_pos h3, sub_self]
        · rw [if_neg (show ¬ i + 1 = t - 2 by omega), if_neg h3, sub_self]
      · rw [show i + 1 = t by omega, hbt, ha i hi, if_neg (show ¬ i = t - 3 by omega),
          if_pos (show i = t - 1 by omega), sub_zero])
  refine K_dvd (by omega) ?_
  intro n
  rw [← hyw, ← hyw, show n + d + 1 = (n + 1) + d by omega, hper, hper]

end Transport

/-! ## 8. The three published seeds -/

section SeedWindows

variable {p : ℕ}

theorem commutator_a : (⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆).a = 0 := by
  rw [Heis.commutatorElement_hx_hy]
  simp [Heis.hz]

theorem commutator_b : (⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆).b = 0 := by
  rw [Heis.commutatorElement_hx_hy]
  simp [Heis.hz]

/-- [HP] seed `(x, y)`: padded window values. -/
theorem window_HP {t : ℕ} (ht : 2 ≤ t) {i : ℕ} (hi : i < t) :
    (paperSeq t (padSeed t [(Heis.hx : Heis p), Heis.hy]) i).a = (if i = t - 2 then 1 else 0) ∧
    (paperSeq t (padSeed t [(Heis.hx : Heis p), Heis.hy]) i).b = (if i = t - 1 then 1 else 0) := by
  have hlen : ([(Heis.hx : Heis p), Heis.hy] : List (Heis p)).length = 2 := rfl
  have hs := (le_of_eq hlen).trans (show 2 ≤ t by omega)
  rw [paperSeq_padSeed_lt hs hi, hlen]
  rcases (by omega : i < t - 2 ∨ i = t - 2 ∨ i = t - 1) with h | h | h
  · rw [if_pos h, if_neg (show ¬ i = t - 2 by omega), if_neg (show ¬ i = t - 1 by omega)]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (show ¬ i < t - 2 by omega), if_pos h, if_neg (show ¬ i = t - 1 by omega),
      show i - (t - 2) = 0 by omega]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (show ¬ i < t - 2 by omega), if_neg (show ¬ i = t - 2 by omega), if_pos h,
      show i - (t - 2) = 1 by omega]
    exact ⟨rfl, rfl⟩

/-- [MDH] seed `(c, a, b)`, `c = [a, b]`: padded window values. -/
theorem window_MDH {t : ℕ} (ht : 3 ≤ t) {i : ℕ} (hi : i < t) :
    (paperSeq t (padSeed t [⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆, Heis.hx, Heis.hy]) i).a =
      (if i = t - 2 then 1 else 0) ∧
    (paperSeq t (padSeed t [⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆, Heis.hx, Heis.hy]) i).b =
      (if i = t - 1 then 1 else 0) := by
  have hlen : ([⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆, Heis.hx, Heis.hy] :
      List (Heis p)).length = 3 := rfl
  have hs := (le_of_eq hlen).trans (show 3 ≤ t by omega)
  rw [paperSeq_padSeed_lt hs hi, hlen]
  rcases (by omega : i < t - 3 ∨ i = t - 3 ∨ i = t - 2 ∨ i = t - 1) with h | h | h | h
  · rw [if_pos h, if_neg (show ¬ i = t - 2 by omega), if_neg (show ¬ i = t - 1 by omega)]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (show ¬ i < t - 3 by omega), if_neg (show ¬ i = t - 2 by omega),
      if_neg (show ¬ i = t - 1 by omega), show i - (t - 3) = 0 by omega]
    exact ⟨commutator_a, commutator_b⟩
  · rw [if_neg (show ¬ i < t - 3 by omega), if_pos h, if_neg (show ¬ i = t - 1 by omega),
      show i - (t - 3) = 1 by omega]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (show ¬ i < t - 3 by omega), if_neg (show ¬ i = t - 2 by omega), if_pos h,
      show i - (t - 3) = 2 by omega]
    exact ⟨rfl, rfl⟩

/-- [MGH] seed `(a, b, c)`, `c = [a, b]`: padded window values. -/
theorem window_MGH {t : ℕ} (ht : 3 ≤ t) {i : ℕ} (hi : i < t) :
    (paperSeq t (padSeed t [Heis.hx, Heis.hy, ⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆]) i).a =
      (if i = t - 3 then 1 else 0) ∧
    (paperSeq t (padSeed t [Heis.hx, Heis.hy, ⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆]) i).b =
      (if i = t - 2 then 1 else 0) := by
  have hlen : ([Heis.hx, Heis.hy, ⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆] :
      List (Heis p)).length = 3 := rfl
  have hs := (le_of_eq hlen).trans (show 3 ≤ t by omega)
  rw [paperSeq_padSeed_lt hs hi, hlen]
  rcases (by omega : i < t - 3 ∨ i = t - 3 ∨ i = t - 2 ∨ i = t - 1) with h | h | h | h
  · rw [if_pos h, if_neg (show ¬ i = t - 3 by omega), if_neg (show ¬ i = t - 2 by omega)]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (show ¬ i < t - 3 by omega), if_pos h, if_neg (show ¬ i = t - 2 by omega),
      show i - (t - 3) = 0 by omega]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (show ¬ i < t - 3 by omega), if_neg (show ¬ i = t - 3 by omega), if_pos h,
      show i - (t - 3) = 1 by omega]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (show ¬ i < t - 3 by omega), if_neg (show ¬ i = t - 3 by omega),
      if_neg (show ¬ i = t - 2 by omega), show i - (t - 3) = 2 by omega]
    exact ⟨commutator_a, commutator_b⟩

theorem natCast_sub_add_one {t k : ℕ} (hk : k ≤ t) :
    (((t - k : ℕ) : ZMod p) + 1) = (t : ZMod p) - k + 1 := by
  rw [Nat.cast_sub hk]

end SeedWindows

section Seeds

variable {p : ℕ} [hp : Fact p.Prime]

/-- **[HP] seed `(x, y)`.** `LEN_t(G_p) = p K(t,p)` if `p ∣ t - 1` and `K(t,p)` otherwise. -/
theorem LEN_HP (hp2 : p ≠ 2) {t : ℕ} (ht : 2 ≤ t) :
    LEN t [(Heis.hx : Heis p), Heis.hy] = if p ∣ t - 1 then p * K t p else K t p := by
  have hs : ([(Heis.hx : Heis p), Heis.hy] : List (Heis p)).length ≤ t := by
    rw [show ([(Heis.hx : Heis p), Heis.hy] : List (Heis p)).length = 2 from rfl]; omega
  rw [LEN_eq_padSeed hs]
  have hx := isTFib_paperSeq t _ (padSeed_length hs).le
  have ha := fun i (hi : i < t) => (window_HP (p := p) ht hi).1
  have hb := fun i (hi : i < t) => (window_HP (p := p) ht hi).2
  refine minimalPeriod_of_unit_window hp2 ht hx (hab_of_b ht hx hb) (t - 2) (t - 1)
    (by omega) (by omega) (by omega) ha hb (fun hd => Or.inr ?_)
  rw [natCast_sub_add_one (t := t) (k := 1) (by omega), Nat.cast_one, sub_add_cancel,
    (natCast_eq_one_iff (E := ZMod p) (p := p) (t := t) (by omega)).mpr hd]
  exact one_ne_zero

/-- **[MDH] seed `(c, a, b)`.** -/
theorem LEN_MDH (hp2 : p ≠ 2) {t : ℕ} (ht : 3 ≤ t) :
    LEN t [⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆, Heis.hx, Heis.hy] =
      if p ∣ t - 1 then p * K t p else K t p := by
  have hs : ([⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆, Heis.hx, Heis.hy] :
      List (Heis p)).length ≤ t := by
    rw [show ([⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆, Heis.hx, Heis.hy] :
      List (Heis p)).length = 3 from rfl]; omega
  rw [LEN_eq_padSeed hs]
  have hx := isTFib_paperSeq t _ (padSeed_length hs).le
  have ha := fun i (hi : i < t) => (window_MDH (p := p) ht hi).1
  have hb := fun i (hi : i < t) => (window_MDH (p := p) ht hi).2
  refine minimalPeriod_of_unit_window hp2 (by omega) hx (hab_of_b (by omega) hx hb) (t - 2)
    (t - 1) (by omega) (by omega) (by omega) ha hb (fun hd => Or.inr ?_)
  rw [natCast_sub_add_one (t := t) (k := 1) (by omega), Nat.cast_one, sub_add_cancel,
    (natCast_eq_one_iff (E := ZMod p) (p := p) (t := t) (by omega)).mpr hd]
  exact one_ne_zero

/-- **[MGH] seed `(a, b, c)`.** -/
theorem LEN_MGH (hp2 : p ≠ 2) {t : ℕ} (ht : 3 ≤ t) :
    LEN t [Heis.hx, Heis.hy, ⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆] =
      if p ∣ t - 1 then p * K t p else K t p := by
  have hs : ([Heis.hx, Heis.hy, ⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆] :
      List (Heis p)).length ≤ t := by
    rw [show ([Heis.hx, Heis.hy, ⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆] :
      List (Heis p)).length = 3 from rfl]; omega
  rw [LEN_eq_padSeed hs]
  have hx := isTFib_paperSeq t _ (padSeed_length hs).le
  have ha := fun i (hi : i < t) => (window_MGH (p := p) ht hi).1
  have hb := fun i (hi : i < t) => (window_MGH (p := p) ht hi).2
  refine minimalPeriod_of_unit_window hp2 (by omega) hx (hab_of_ab ht hx ha hb) (t - 3)
    (t - 2) (by omega) (by omega) (by omega) ha hb (fun hd => Or.inl ?_)
  rw [natCast_sub_add_one (t := t) (k := 3) (by omega),
    (natCast_eq_one_iff (E := ZMod p) (p := p) (t := t) (by omega)).mpr hd]
  intro h
  have h1 : (1 : ZMod p) = 0 := by linear_combination -h
  exact one_ne_zero h1

end Seeds

/-! ## 9. Concrete values and the three published statements -/

section Concrete

/-- List form of `step`: `l ↦ tail l ++ [prod l]`. -/
def lstep {G : Type*} [Monoid G] (l : List G) : List G := l.tail ++ [l.prod]

theorem ofFn_step {G : Type*} [Monoid G] (t : ℕ) (w : Fin (t + 1) → G) :
    List.ofFn (step (t + 1) w) = lstep (List.ofFn w) := by
  have htail : (List.ofFn w).tail = List.ofFn fun i : Fin t => w i.succ := by
    rw [List.ofFn_succ, List.tail_cons]
  rw [List.ofFn_succ_last, step_last, lstep, htail]
  congr 2
  funext i
  rw [step_of_lt w (Fin.castSucc i) (by simp)]
  congr 1

theorem isPeriodicPt_step_iff_lstep {G : Type*} [Monoid G] (t : ℕ) (w : Fin (t + 1) → G)
    (n : ℕ) : IsPeriodicPt (step (t + 1)) n w ↔ lstep^[n] (List.ofFn w) = List.ofFn w := by
  have hs : ∀ m, List.ofFn ((step (t + 1))^[m] w) = lstep^[m] (List.ofFn w) := fun m =>
    (Function.Semiconj.iterate_right
      (show Function.Semiconj List.ofFn (step (t + 1)) lstep from fun v => ofFn_step t v) m) w
  unfold IsPeriodicPt IsFixedPt
  rw [← hs]
  exact List.ofFn_inj.symm

theorem minimalPeriod_eq_of_divisors {α : Type*} {f : α → α} {x : α} {n : ℕ} (hn : 0 < n)
    (h : IsPeriodicPt f n x) (h' : ∀ d ∈ n.divisors, d ≠ n → ¬ IsPeriodicPt f d x) :
    minimalPeriod f x = n := by
  by_contra hne
  exact h' _ (Nat.mem_divisors.mpr ⟨h.minimalPeriod_dvd, hn.ne'⟩) hne
    (isPeriodicPt_minimalPeriod f x)

/-- `K(4, 3) = 26`. -/
theorem K_four_three : K 4 3 = 26 := by
  rw [K, wallMod_win (t := 4) (m := 3) (by norm_num)]
  refine minimalPeriod_eq_of_divisors (n := 26) (by norm_num) ?_ ?_
  · exact (isPeriodicPt_step_iff_lstep 3 _ 26).mpr (by decide +kernel)
  · intro d hd hne
    have hdiv : Nat.divisors 26 = {1, 2, 13, 26} := by decide
    rw [hdiv] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact fun h => absurd ((isPeriodicPt_step_iff_lstep 3 _ _).mp h) (by decide +kernel)
    · exact fun h => absurd ((isPeriodicPt_step_iff_lstep 3 _ _).mp h) (by decide +kernel)
    · exact fun h => absurd ((isPeriodicPt_step_iff_lstep 3 _ _).mp h) (by decide +kernel)
    · exact absurd rfl hne

/-- `K(3, 3) = 13`. -/
theorem K_three_three : K 3 3 = 13 := by
  rw [K, wallMod_win (t := 3) (m := 3) (by norm_num)]
  refine minimalPeriod_eq_of_divisors (n := 13) (by norm_num) ?_ ?_
  · exact (isPeriodicPt_step_iff_lstep 2 _ 13).mpr (by decide +kernel)
  · intro d hd hne
    have hdiv : Nat.divisors 13 = {1, 13} := by decide
    rw [hdiv] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact fun h => absurd ((isPeriodicPt_step_iff_lstep 2 _ _).mp h) (by decide +kernel)
    · exact absurd rfl hne

/-- `K_3(9) = 39`. -/
theorem K_three_nine : K 3 9 = 39 := by
  rw [K, wallMod_win (t := 3) (m := 9) (by norm_num)]
  refine minimalPeriod_eq_of_divisors (n := 39) (by norm_num) ?_ ?_
  · exact (isPeriodicPt_step_iff_lstep 2 _ 39).mpr (by decide +kernel)
  · intro d hd hne
    have hdiv : Nat.divisors 39 = {1, 3, 13, 39} := by decide
    rw [hdiv] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact fun h => absurd ((isPeriodicPt_step_iff_lstep 2 _ _).mp h) (by decide +kernel)
    · exact fun h => absurd ((isPeriodicPt_step_iff_lstep 2 _ _).mp h) (by decide +kernel)
    · exact fun h => absurd ((isPeriodicPt_step_iff_lstep 2 _ _).mp h) (by decide +kernel)
    · exact absurd rfl hne

/-- `LEN_4(G_3) = 78 = 3 K(4,3)`; [HP, Table 2] lists `26`. -/
theorem LEN_four_three : LEN 4 [(Heis.hx : Heis 3), Heis.hy] = 78 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [LEN_HP (p := 3) (t := 4) (by norm_num) (by norm_num), K_four_three]
  decide

/-- `L_3(H(3,3,3); (a, b, c)) = 13`. -/
theorem LEN_MGH_three : LEN 3 [Heis.hx, Heis.hy, ⁅(Heis.hx : Heis 3), (Heis.hy : Heis 3)⁆] = 13 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [LEN_MGH (p := 3) (t := 3) (by norm_num) le_rfl, K_three_three]
  decide

/-- The [HP] conjecture: `LEN_t(G_p) = K(t, p)` for all `t ≥ 3` and primes `p > 2`. -/
def HPConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ t, 3 ≤ t → LEN t [(Heis.hx : Heis p), Heis.hy] = K t p

/-- The [HP] conjecture is false (`t = 4`, `p = 3`). -/
theorem HP_conjecture_false : ¬ HPConjecture := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 := h 3 (by norm_num) 4 (by norm_num)
  rw [LEN_four_three, K_four_three] at h1
  exact absurd h1 (by decide)

/-- The [HP] conjecture holds for `(t, p)` exactly when `p ∤ t - 1`. -/
theorem HP_conjecture_iff {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {t : ℕ} (ht : 2 ≤ t) :
    LEN t [(Heis.hx : Heis p), Heis.hy] = K t p ↔ ¬ p ∣ t - 1 := by
  rw [LEN_HP hp2 ht]
  have hKpos : 0 < K t p := (K_spec (m := p) (by omega)).1
  have hp1 := hp.out.two_le
  split_ifs with hd
  · simp only [hd, not_true_eq_false, iff_false]
    intro h
    have : p * K t p = 1 * K t p := by rw [h, one_mul]
    have := Nat.eq_of_mul_eq_mul_right hKpos this
    omega
  · simp only [hd, not_false_eq_true]

/-- The [MDH] open question: for the seed `(c, a, b)`,
`L_t = p K_t(p)` if `p ∣ t - 1` and `L_t = K_t(p)` otherwise. -/
def MDHQuestion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ t, 3 ≤ t →
    LEN t [⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆, Heis.hx, Heis.hy] =
      if p ∣ t - 1 then p * K t p else K t p

/-- The [MDH] open question has a positive answer for every odd prime. -/
theorem MDH_question_true : MDHQuestion := fun _ _ hp2 _ ht => LEN_MDH hp2 ht

/-- The [MGH] open question: `L_k(H(p,p,p); (a, b, c)) = K_k(p²)` for primes `p`, `k ≥ 3`. -/
def MGHQuestion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ k, 3 ≤ k →
    LEN k [Heis.hx, Heis.hy, ⁅(Heis.hx : Heis p), (Heis.hy : Heis p)⁆] = K k (p ^ 2)

/-- The [MGH] open question has a negative answer: `L_3(H(3,3,3)) = 13 ≠ 39 = K_3(9)`. -/
theorem MGH_question_false : ¬ MGHQuestion := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 := h 3 3 le_rfl
  rw [LEN_MGH_three, show (3 : ℕ) ^ 2 = 9 by norm_num, K_three_nine] at h1
  exact absurd h1 (by decide)

/-- Smallest counterexample family to [HP]: for every odd prime `p` and `t ≥ 3` with
`p ∣ t - 1`, `LEN_t(G_p) = p K(t,p) ≠ K(t,p)`. -/
theorem HP_counterexample_family {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {t : ℕ}
    (ht : 3 ≤ t) (hd : p ∣ t - 1) :
    LEN t [(Heis.hx : Heis p), Heis.hy] = p * K t p ∧
      LEN t [(Heis.hx : Heis p), Heis.hy] ≠ K t p := by
  refine ⟨by rw [LEN_HP (t := t) hp2 (by omega), if_pos hd], ?_⟩
  rw [Ne, HP_conjecture_iff (t := t) hp2 (by omega)]
  exact not_not.mpr hd

end Concrete

end HashemiHeisenbergFibonacci
