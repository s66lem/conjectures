import Mathlib

/-!
# Joseph–Propp–Roby Conjecture 2.28: piecewise-linear toggling on `P_r(n)`

M. Joseph, J. Propp, T. Roby, *Whirling injections, surjections, and other functions between
finite sets*, DMTCS 27:3 (2025), doi:10.46298/dmtcs.14126, arXiv:1711.02411v6, §2.7.

For an integer `n > 0` and real `0 ≤ r ≤ n / 2`, the polytope is
`P_r(n) = {v ∈ [0,1]^n : r ≤ v_1 + ⋯ + v_n ≤ n - r}` (Definition 2.24). The toggle `t_i`
replaces `v_i` by `L + R - v_i`, where `[L, R]` is the interval of values of coordinate `i`
that keep the point in `P_r(n)` (Definition 2.25):
`L = max 0 (r - ∑_{j ≠ i} v_j)` and `R = min 1 (n - r - ∑_{j ≠ i} v_j)`.
Conjecture 2.28 asserts that under `T_π = t_{π(n)} ∘ ⋯ ∘ t_{π(1)}` the coordinate sum is
(asymptotically) homomesic with average `n / 2`.

We prove the uniform deviation bound
`|∑_{k=1}^{K-1} (s(T_π^k v) - n/2)| ≤ (n - r)/2` (`uniform_deviation_bound`), and the same
bound for `∑_{k=0}^{K-1}` (`uniform_deviation_bound_range`), for every `n ≥ 1`, real
`0 ≤ r ≤ n/2`, `v ∈ P_r(n)` and permutation `π`. Both the asymptotic statement and exact
orbit averages on periodic orbits follow.

The proof unfolds the orbit into one sequence `y : ℕ → ℝ`: `y 0, …, y (n-1)` are the
coordinates `v (π 0), …, v (π (n-1))`, and `y (u + n)` is the value written by the toggle that
overwrites `y u`. The coordinates present at that moment are `y (u+1), …, y (u+n-1)`. The core
is a fractional Hall inequality (`hall_inequality`) proved by a joint induction on two
quantities `Fq` and `Hq`.
-/

open Finset Filter Topology

namespace JosephProppRobyPLToggle

/-! ## Unfolded sequences -/

/-- Prefix sums `pre y t = y 0 + ⋯ + y (t - 1)`. -/
def pre (y : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ range t, y j

/-- A valid unfolded sequence with window length `n` and window bounds `[a, b]`. Here
`y (u + n)` is the toggled value replacing `y u`, and `∑ j ∈ Ico (u+1) (u+n), y j` is the sum
of the other `n - 1` coordinates at that moment. -/
structure Valid (n : ℕ) (a b : ℝ) (y : ℕ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ y t
  le_one : ∀ t, y t ≤ 1
  window_lo : ∀ u, a ≤ ∑ j ∈ Ico u (u + n), y j
  window_hi : ∀ u, ∑ j ∈ Ico u (u + n), y j ≤ b
  rule : ∀ u, y (u + n) = max 0 (a - ∑ j ∈ Ico (u + 1) (u + n), y j) +
      min 1 (b - ∑ j ∈ Ico (u + 1) (u + n), y j) - y u

section Abstract

variable {n : ℕ} {a b : ℝ} {y : ℕ → ℝ}

lemma pre_succ (y : ℕ → ℝ) (t : ℕ) : pre y (t + 1) = pre y t + y t := by
  simp only [pre, Finset.sum_range_succ]

lemma sum_Ico_eq_pre (y : ℕ → ℝ) {m k : ℕ} (h : m ≤ k) :
    ∑ j ∈ Ico m k, y j = pre y k - pre y m := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hmk ih => rw [Finset.sum_Ico_succ_top hmk, ih, pre_succ]; ring

lemma sum_Ico_one_sub (y : ℕ → ℝ) {m k : ℕ} (h : m ≤ k) :
    ∑ j ∈ Ico m k, (1 - y j) = ((k : ℝ) - m) - (pre y k - pre y m) := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hmk ih => rw [Finset.sum_Ico_succ_top hmk, ih, pre_succ]; push_cast; ring

lemma sum_Ico_half (y : ℕ → ℝ) {m k : ℕ} (h : m ≤ k) :
    ∑ j ∈ Ico m k, (y j - 1 / 2) = pre y k - pre y m - ((k : ℝ) - m) / 2 := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hmk ih => rw [Finset.sum_Ico_succ_top hmk, ih, pre_succ]; push_cast; ring

lemma pre_mono (hV : Valid n a b y) {i j : ℕ} (h : i ≤ j) : pre y i ≤ pre y j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [pre_succ]; linarith [hV.nonneg j]

lemma pre_sub_le (hV : Valid n a b y) {i j : ℕ} (h : i ≤ j) :
    pre y j - pre y i ≤ (j : ℝ) - i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih => rw [pre_succ]; push_cast; linarith [hV.le_one j]

lemma win_lo_pre (hV : Valid n a b y) (u : ℕ) : a ≤ pre y (u + n) - pre y u := by
  rw [← sum_Ico_eq_pre y (Nat.le_add_right u n)]; exact hV.window_lo u

lemma win_hi_pre (hV : Valid n a b y) (u : ℕ) : pre y (u + n) - pre y u ≤ b := by
  rw [← sum_Ico_eq_pre y (Nat.le_add_right u n)]; exact hV.window_hi u

/-- Sum of the `n - 1` coordinates other than the one being toggled at time `u + n`. -/
def Sp (n : ℕ) (y : ℕ → ℝ) (u : ℕ) : ℝ := pre y (u + n) - pre y (u + 1)

lemma Sp_nonneg (hV : Valid n a b y) (hn : 1 ≤ n) (u : ℕ) : 0 ≤ Sp n y u := by
  unfold Sp; linarith [pre_mono hV (show u + 1 ≤ u + n by omega)]

lemma rule_pre (hV : Valid n a b y) (hn : 1 ≤ n) (u : ℕ) :
    y (u + n) + y u = max 0 (a - Sp n y u) + min 1 (b - Sp n y u) := by
  have h := hV.rule u
  rw [sum_Ico_eq_pre y (by omega : u + 1 ≤ u + n)] at h
  unfold Sp; linarith

/-- `Fq s e = ∑_{j ∈ (s, e + n]} y j - ∑_{j ∈ [s, e]} (1 - y j)`. -/
def Fq (n : ℕ) (y : ℕ → ℝ) (s e : ℕ) : ℝ :=
  pre y (e + n + 1) - pre y (s + 1) - ((e : ℝ) + 1 - s - (pre y (e + 1) - pre y s))

/-- `Hq s e = b + ∑_{j ∈ (s, e)} y j - ∑_{j ∈ [s, e]} (1 - y j)`. -/
def Hq (b : ℝ) (y : ℕ → ℝ) (s e : ℕ) : ℝ :=
  b + (pre y e - pre y (s + 1)) - ((e : ℝ) + 1 - s - (pre y (e + 1) - pre y s))

lemma Fq_self (s : ℕ) : Fq n y s s = Sp n y s + (y (s + n) + y s) - 1 := by
  unfold Fq Sp
  rw [pre_succ y (s + n), pre_succ y s]; ring

lemma Fq_succ (s e : ℕ) :
    Fq n y s (e + 1) = Fq n y s e + (y (e + 1 + n) + y (e + 1)) - 1 := by
  unfold Fq
  rw [show e + 1 + n + 1 = e + n + 1 + 1 by omega, pre_succ y (e + n + 1), pre_succ y (e + 1),
    show e + n + 1 = e + 1 + n by omega]
  push_cast; ring

lemma Fq_eq_Hq (s e : ℕ) : Fq n y s e = Hq b y s e + (y (e + n) + y e) + Sp n y e - b := by
  unfold Fq Hq Sp
  rw [pre_succ y (e + n), pre_succ y e]; ring

lemma Hq_add (hab : a + b = n) (s d : ℕ) : Hq b y s (d + n) = Fq n y s d + Sp n y d - a := by
  unfold Hq Fq Sp
  push_cast; linarith

/-- Joint induction: `Hq s e ≥ 0` and `Fq s e ≥ 0` for all `s ≤ e`, when `b ≥ 1`. -/
theorem FH_nonneg (hV : Valid n a b y) (hn : 1 ≤ n) (hab : a + b = n) (hb : 1 ≤ b) (s : ℕ) :
    ∀ e, s ≤ e → 0 ≤ Hq b y s e ∧ 0 ≤ Fq n y s e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro hse
    have hH : 0 ≤ Hq b y s e := by
      by_cases hlt : e < s + n
      · -- `[s, e]` lies in the window `[s, s + n)`.
        rcases Nat.eq_or_lt_of_le hse with heq | hse'
        · rw [← heq]; unfold Hq; linarith
        · have h1 := pre_sub_le hV (show e + 1 ≤ s + n by omega)
          push_cast at h1
          unfold Hq
          linarith [win_lo_pre hV s, pre_mono hV (show s + 1 ≤ e by omega)]
      · obtain ⟨d, rfl⟩ : ∃ d, e = d + n := ⟨e - n, by omega⟩
        have hR4 := Hq_add (y := y) hab s d
        have hFd := (ih d (by omega) (by omega)).2
        by_cases hS : a ≤ Sp n y d
        · linarith
        · replace hS : Sp n y d < a := lt_of_not_ge hS
          have hL : max 0 (a - Sp n y d) = a - Sp n y d := max_eq_right (by linarith)
          have hr := rule_pre hV hn d
          rw [hL] at hr
          rcases Nat.eq_or_lt_of_le (show s ≤ d by omega) with hsd | hsd
          · have h0 : Fq n y s d = Sp n y d + (y (d + n) + y d) - 1 := by
              rw [← hsd]; exact Fq_self s
            rcases min_cases (1 : ℝ) (b - Sp n y d) with hm | hm
            · linarith [Sp_nonneg hV hn d, hm.1]
            · linarith [hm.1]
          · obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
            rcases min_cases (1 : ℝ) (b - Sp n y (c + 1)) with hm | hm
            · linarith [(ih c (by omega) (by omega)).2, Fq_succ (n := n) (y := y) s c, hm.1]
            · linarith [(ih (c + 1) (by omega) (by omega)).1,
                Fq_eq_Hq (n := n) (b := b) (y := y) s (c + 1), hm.1]
    refine ⟨hH, ?_⟩
    rcases Nat.eq_or_lt_of_le hse with heq | hlt
    · rw [← heq]
      have hr := rule_pre hV hn s
      rcases min_cases (1 : ℝ) (b - Sp n y s) with hm | hm
      · linarith [Fq_self (n := n) (y := y) s, Sp_nonneg hV hn s, le_max_left 0 (a - Sp n y s),
          hm.1]
      · linarith [Fq_self (n := n) (y := y) s, le_max_left 0 (a - Sp n y s), hm.1]
    · obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
      have hr := rule_pre hV hn (c + 1)
      rcases min_cases (1 : ℝ) (b - Sp n y (c + 1)) with hm | hm
      · linarith [(ih c (by omega) (by omega)).2, Fq_succ (n := n) (y := y) s c,
          le_max_left 0 (a - Sp n y (c + 1)), hm.1]
      · linarith [Fq_eq_Hq (n := n) (b := b) (y := y) s (c + 1),
          le_max_left 0 (a - Sp n y (c + 1)), hm.1]

theorem Fq_nonneg (hV : Valid n a b y) (hn : 1 ≤ n) (ha : 0 ≤ a) (hab : a + b = n)
    (hle : a ≤ b) {s e : ℕ} (hse : s ≤ e) : 0 ≤ Fq n y s e := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- `n = 1`: every toggle maps `x` to `1 - x`, so `Fq` vanishes.
    obtain rfl : n = 1 := by omega
    have hab' : a + b = 1 := by exact_mod_cast hab
    have hSp : ∀ u, Sp 1 y u = 0 := fun u => by unfold Sp; ring
    have hstep : ∀ u, y (u + 1) + y u = 1 := by
      intro u
      have hr := rule_pre hV hn u
      rw [hSp, sub_zero, sub_zero, max_eq_right ha, min_eq_right (by linarith)] at hr
      linarith
    induction e, hse using Nat.le_induction with
    | base => linarith [Fq_self (n := 1) (y := y) s, hSp s, hstep s]
    | succ e _ ih => linarith [Fq_succ (n := 1) (y := y) s e, hstep (e + 1)]
  · have hb : 1 ≤ b := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      linarith
    exact (FH_nonneg hV hn hab hb s e hse).2

/-- **Hall inequality.** The hole mass on `[s, e]` is at most the ball mass on `(s, e + n]`. -/
theorem hall_inequality (hV : Valid n a b y) (hn : 1 ≤ n) (ha : 0 ≤ a) (hab : a + b = n)
    (hle : a ≤ b) {s e : ℕ} (hse : s ≤ e) :
    ∑ j ∈ Icc s e, (1 - y j) ≤ ∑ j ∈ Ioc s (e + n), y j := by
  have h1 : Icc s e = Ico s (e + 1) := by ext j; simp only [mem_Icc, mem_Ico]; omega
  have h2 : Ioc s (e + n) = Ico (s + 1) (e + n + 1) := by
    ext j; simp only [mem_Ioc, mem_Ico]; omega
  rw [h1, h2, sum_Ico_one_sub y (show s ≤ e + 1 by omega),
    sum_Ico_eq_pre y (show s + 1 ≤ e + n + 1 by omega)]
  have h3 := Fq_nonneg hV hn ha hab hle hse
  unfold Fq at h3
  push_cast
  linarith

/-- Replacing `y` by `1 - y` preserves validity (uses `a + b = n`). -/
theorem complement_valid (hV : Valid n a b y) (hn : 1 ≤ n) (hab : a + b = n) :
    Valid n a b (fun t => 1 - y t) := by
  refine ⟨fun t => ?_, fun t => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · show 0 ≤ 1 - y t
    linarith [hV.le_one t]
  · show 1 - y t ≤ 1
    linarith [hV.nonneg t]
  · show a ≤ ∑ j ∈ Ico u (u + n), (1 - y j)
    rw [sum_Ico_one_sub y (Nat.le_add_right u n)]
    push_cast
    linarith [win_hi_pre hV u]
  · show ∑ j ∈ Ico u (u + n), (1 - y j) ≤ b
    rw [sum_Ico_one_sub y (Nat.le_add_right u n)]
    push_cast
    linarith [win_lo_pre hV u]
  · show 1 - y (u + n) = max 0 (a - ∑ j ∈ Ico (u + 1) (u + n), (1 - y j)) +
      min 1 (b - ∑ j ∈ Ico (u + 1) (u + n), (1 - y j)) - (1 - y u)
    rw [sum_Ico_one_sub y (by omega : u + 1 ≤ u + n)]
    have hc : ((u + n : ℕ) : ℝ) - ((u + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast; ring
    rw [hc]
    have hr := rule_pre hV hn u
    unfold Sp at hr
    rcases max_cases (0 : ℝ) (a - ((n : ℝ) - 1 - (pre y (u + n) - pre y (u + 1)))) with
      h1 | h1 <;>
    rcases min_cases (1 : ℝ) (b - ((n : ℝ) - 1 - (pre y (u + n) - pre y (u + 1)))) with
      h2 | h2 <;>
    rcases max_cases (0 : ℝ) (a - (pre y (u + n) - pre y (u + 1))) with h3 | h3 <;>
    rcases min_cases (1 : ℝ) (b - (pre y (u + n) - pre y (u + 1))) with h4 | h4 <;>
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- Uniform deviation bound in prefix-sum form, for all `s ≤ t`. -/
theorem prefix_dev_bound (hV : Valid n a b y) (hn : 1 ≤ n) (ha : 0 ≤ a) (hab : a + b = n)
    (hle : a ≤ b) {s t : ℕ} (hst : s ≤ t) :
    |pre y t - pre y s - ((t : ℝ) - s) / 2| ≤ b / 2 := by
  rcases Nat.eq_or_lt_of_le hst with h | h
  · have h0 : pre y t - pre y s - ((t : ℝ) - s) / 2 = 0 := by rw [h]; ring
    rw [h0, abs_zero]; linarith
  obtain ⟨e, rfl⟩ : ∃ e, t = e + 1 := ⟨t - 1, by omega⟩
  have hse : s ≤ e := by omega
  have hF := Fq_nonneg hV hn ha hab hle hse
  have hF' := Fq_nonneg (complement_valid hV hn hab) hn ha hab hle hse
  have hpc : ∀ m, pre (fun j => 1 - y j) m = (m : ℝ) - pre y m := by
    intro m; simp [pre, Finset.sum_sub_distrib]
  unfold Fq at hF hF'
  simp only [hpc] at hF'
  have hw := win_hi_pre hV (e + 1)
  have hw' := win_lo_pre hV (e + 1)
  rw [show e + 1 + n = e + n + 1 by omega] at hw hw'
  have hm' := pre_sub_le hV (show s ≤ s + 1 by omega)
  push_cast at hF' hm' ⊢
  rw [abs_le]
  constructor <;> linarith [pre_mono hV (show s ≤ s + 1 by omega)]

/-- **Uniform deviation bound for blocks.** `|∑_{j ∈ [s, e]} (y j - 1/2)| ≤ b / 2`. -/
theorem window_dev_bound (hV : Valid n a b y) (hn : 1 ≤ n) (ha : 0 ≤ a) (hab : a + b = n)
    (hle : a ≤ b) {s e : ℕ} (hse : s ≤ e) :
    |∑ j ∈ Icc s e, (y j - 1 / 2)| ≤ b / 2 := by
  have h1 : Icc s e = Ico s (e + 1) := by ext j; simp only [mem_Icc, mem_Ico]; omega
  rw [h1, sum_Ico_half y (show s ≤ e + 1 by omega)]
  exact prefix_dev_bound hV hn ha hab hle (by omega)

end Abstract

/-! ## The polytope `P_r(n)` and piecewise-linear toggles -/

/-- The polytope `P_r(n) = {v ∈ [0,1]^n : r ≤ ∑ v ≤ n - r}` (Definition 2.24). -/
def P (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {v | (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ r ≤ ∑ i, v i ∧ ∑ i, v i ≤ (n : ℝ) - r}

lemma mem_P {n : ℕ} {r : ℝ} {v : Fin n → ℝ} :
    v ∈ P n r ↔ (∀ i, 0 ≤ v i ∧ v i ≤ 1) ∧ r ≤ ∑ i, v i ∧ ∑ i, v i ≤ (n : ℝ) - r := Iff.rfl

/-- The cardinality statistic `s(v) = v_1 + ⋯ + v_n`. -/
def coordSum {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, v i

/-- The piecewise-linear toggle `t_i` (Definition 2.25): coordinate `i` becomes `L + R - v i`
with `L = max 0 (r - ∑_{j ≠ i} v j)` and `R = min 1 (n - r - ∑_{j ≠ i} v j)`. -/
def toggle {n : ℕ} (r : ℝ) (i : Fin n) (v : Fin n → ℝ) : Fin n → ℝ :=
  Function.update v i
    (max 0 (r - ∑ j ∈ univ.erase i, v j) + min 1 (((n : ℝ) - r) - ∑ j ∈ univ.erase i, v j) - v i)

/-- `sweep r π w m` applies `toggle (π 0), …, toggle (π (m - 1))` to `w`, in this order. -/
def sweep {n : ℕ} (r : ℝ) (π : Equiv.Perm (Fin n)) (w : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => w
  | m + 1 => if h : m < n then toggle r (π ⟨m, h⟩) (sweep r π w m) else sweep r π w m

/-- `T_π = t_{π(n)} ∘ ⋯ ∘ t_{π(1)}`: toggle `π 0` first and `π (n - 1)` last. -/
def toggleOrder {n : ℕ} (r : ℝ) (π : Equiv.Perm (Fin n)) (w : Fin n → ℝ) : Fin n → ℝ :=
  sweep r π w n

section Toggle

variable {n : ℕ}

lemma sum_eq_add_erase (w : Fin n → ℝ) (i : Fin n) :
    ∑ j, w j = w i + ∑ j ∈ univ.erase i, w j :=
  (Finset.add_sum_erase _ _ (mem_univ i)).symm

lemma toggle_erase_sum (r : ℝ) (i : Fin n) (v : Fin n → ℝ) :
    ∑ j ∈ univ.erase i, toggle r i v j = ∑ j ∈ univ.erase i, v j :=
  Finset.sum_congr rfl fun _ hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

lemma toggle_self (r : ℝ) (i : Fin n) (v : Fin n → ℝ) :
    toggle r i v i = max 0 (r - ∑ j ∈ univ.erase i, v j) +
      min 1 (((n : ℝ) - r) - ∑ j ∈ univ.erase i, v j) - v i :=
  Function.update_self _ _ _

lemma toggle_ne (r : ℝ) {i j : Fin n} (h : j ≠ i) (v : Fin n → ℝ) : toggle r i v j = v j :=
  Function.update_of_ne h _ _

lemma coordSum_toggle (r : ℝ) (i : Fin n) (w : Fin n → ℝ) :
    coordSum (toggle r i w) = coordSum w - w i + toggle r i w i := by
  unfold coordSum
  rw [sum_eq_add_erase (toggle r i w) i, toggle_erase_sum, sum_eq_add_erase w i]
  ring

/-- Each toggle preserves `P_r(n)`. -/
theorem toggle_mem {r : ℝ} (i : Fin n) {v : Fin n → ℝ} (hv : v ∈ P n r) :
    toggle r i v ∈ P n r := by
  obtain ⟨h01, hlo, hhi⟩ := mem_P.1 hv
  have hsum := sum_eq_add_erase v i
  have hx := toggle_self r i v
  have hsum' := sum_eq_add_erase (toggle r i v) i
  rw [toggle_erase_sum] at hsum'
  have hvi := h01 i
  have hL3 : max 0 (r - ∑ j ∈ univ.erase i, v j) ≤ v i := max_le hvi.1 (by linarith)
  have hR3 : v i ≤ min 1 (((n : ℝ) - r) - ∑ j ∈ univ.erase i, v j) :=
    le_min hvi.2 (by linarith)
  have hL1 := le_max_left 0 (r - ∑ j ∈ univ.erase i, v j)
  have hL2 := le_max_right 0 (r - ∑ j ∈ univ.erase i, v j)
  have hR1 := min_le_left 1 (((n : ℝ) - r) - ∑ j ∈ univ.erase i, v j)
  have hR2 := min_le_right 1 (((n : ℝ) - r) - ∑ j ∈ univ.erase i, v j)
  refine mem_P.2 ⟨fun j => ?_, ?_, ?_⟩
  · by_cases hj : j = i
    · rw [hj, hx]; constructor <;> linarith
    · rw [toggle_ne r hj]; exact h01 j
  · rw [hsum', hx]; linarith
  · rw [hsum', hx]; linarith

/-- Each toggle is an involution (on all of `ℝ^n`). -/
theorem toggle_involutive (r : ℝ) (i : Fin n) : Function.Involutive (toggle (n := n) r i) := by
  intro v
  funext j
  by_cases hj : j = i
  · rw [hj, toggle_self, toggle_erase_sum, toggle_self]; ring
  · rw [toggle_ne r hj, toggle_ne r hj]

lemma sweep_succ_of_lt (r : ℝ) (π : Equiv.Perm (Fin n)) (w : Fin n → ℝ) {m : ℕ} (h : m < n) :
    sweep r π w (m + 1) = toggle r (π ⟨m, h⟩) (sweep r π w m) := by
  rw [sweep, dif_pos h]

end Toggle

/-! ## Unfolding the orbit -/

section Dynamics

/-- The position (in the order `π`) toggled at global time `t`. -/
def idx {n : ℕ} (hn : 0 < n) (t : ℕ) : Fin n := ⟨t % n, Nat.mod_lt t hn⟩

/-- `run t` is the state after `t` single toggles, the `t`-th one at coordinate `π (t % n)`. -/
def run {n : ℕ} (hn : 0 < n) (r : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => v
  | t + 1 => toggle r (π (idx hn t)) (run hn r π v t)

/-- The unfolded sequence: `ySeq t` is the value of the coordinate toggled at time `t`, just
before that toggle. -/
def ySeq {n : ℕ} (hn : 0 < n) (r : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (t : ℕ) : ℝ :=
  run hn r π v t (π (idx hn t))

variable {n : ℕ} (hn : 0 < n) (r : ℝ) (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ)

lemma ySeq_def (t : ℕ) : ySeq hn r π v t = run hn r π v t (π (idx hn t)) := rfl

lemma run_succ (t : ℕ) : run hn r π v (t + 1) = toggle r (π (idx hn t)) (run hn r π v t) := rfl

lemma idx_add_n (t : ℕ) : idx hn (t + n) = idx hn t := Fin.ext (Nat.add_mod_right t n)

lemma idx_add_ne {t d : ℕ} (h0 : 0 < d) (h1 : d < n) : idx hn (t + d) ≠ idx hn t := by
  intro h
  have h' : (t + d) % n = t % n := congrArg Fin.val h
  have h2 : t + d ≡ t + 0 [MOD n] := h'
  have h3 : d % n = 0 % n := Nat.ModEq.add_left_cancel' t h2
  rw [Nat.mod_eq_of_lt h1, Nat.zero_mod] at h3
  omega

lemma idx_mk (k m : ℕ) (hm : m < n) : idx hn (n * k + m) = ⟨m, hm⟩ :=
  Fin.ext (by
    show (n * k + m) % n = m
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm])

lemma run_mem (hv : v ∈ P n r) (t : ℕ) : run hn r π v t ∈ P n r := by
  induction t with
  | zero => exact hv
  | succ t ih => rw [run_succ]; exact toggle_mem _ ih

/-- A coordinate is unchanged by toggles at other positions. -/
lemma run_untouched (t : ℕ) (i : Fin n) :
    ∀ d, (∀ e < d, idx hn (t + e) ≠ i) → run hn r π v (t + d) (π i) = run hn r π v t (π i) := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    rw [show t + (d + 1) = t + d + 1 by omega, run_succ,
      toggle_ne r (fun h' => h d (Nat.lt_succ_self d) (π.injective h').symm)]
    exact ih (fun e he => h e (by omega))

lemma ySeq_add_n (t : ℕ) : ySeq hn r π v (t + n) = run hn r π v (t + 1) (π (idx hn t)) := by
  rw [ySeq_def, idx_add_n hn t, show t + n = t + 1 + (n - 1) by omega]
  exact run_untouched hn r π v (t + 1) (idx hn t) (n - 1) (fun e he => by
    rw [show t + 1 + e = t + (1 + e) by omega]
    exact idx_add_ne hn (by omega) (by omega))

lemma sum_Ico_shift (y : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Ico (t + 1) (t + 1 + n), y j = ∑ j ∈ Ico t (t + n), y j - y t + y (t + n) := by
  rw [sum_Ico_eq_pre y (Nat.le_add_right (t + 1) n), sum_Ico_eq_pre y (Nat.le_add_right t n),
    show t + 1 + n = t + n + 1 by omega, pre_succ y (t + n), pre_succ y t]
  ring

/-- The window `[t, t + n)` of the unfolded sequence holds the coordinates of `run t`. -/
lemma window_eq (t : ℕ) : ∑ j ∈ Ico t (t + n), ySeq hn r π v j = coordSum (run hn r π v t) := by
  induction t with
  | zero =>
    rw [zero_add, ← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range]
    unfold coordSum
    rw [← Equiv.sum_comp π (run hn r π v 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : idx hn (i : ℕ) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hu : ∀ e < (i : ℕ), idx hn (0 + e) ≠ i := by
      intro e he h
      have h2 : (0 + e) % n = (i : ℕ) := congrArg Fin.val h
      rw [zero_add, Nat.mod_eq_of_lt (lt_trans he i.isLt)] at h2
      omega
    have h3 := run_untouched hn r π v 0 i i hu
    rw [zero_add] at h3
    rw [ySeq_def, hi, h3]
  | succ t ih =>
    rw [sum_Ico_shift, ih, ySeq_add_n, ySeq_def, run_succ, coordSum_toggle]

lemma run_sweep (k : ℕ) :
    ∀ m ≤ n, run hn r π v (n * k + m) = sweep r π (run hn r π v (n * k)) m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hlt : m < n := by omega
    rw [show n * k + (m + 1) = n * k + m + 1 by omega, run_succ, ih hlt.le, idx_mk hn k m hlt,
      sweep_succ_of_lt r π _ hlt]

lemma run_mul (k : ℕ) : run hn r π v (n * k) = (toggleOrder r π)^[k] v := by
  induction k with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, show n * (k + 1) = n * k + n by ring,
      run_sweep hn r π v k n le_rfl]
    rfl

lemma coordSum_iter (k : ℕ) :
    coordSum ((toggleOrder r π)^[k] v) =
      pre (ySeq hn r π v) (n * k + n) - pre (ySeq hn r π v) (n * k) := by
  rw [← run_mul hn r π v k, ← window_eq hn r π v (n * k),
    sum_Ico_eq_pre _ (Nat.le_add_right _ _)]

/-- The unfolded sequence is valid for window `n` and bounds `[r, n - r]`. -/
theorem ySeq_valid (hv : v ∈ P n r) : Valid n r ((n : ℝ) - r) (ySeq hn r π v) := by
  refine ⟨fun t => ?_, fun t => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · exact ((mem_P.1 (run_mem hn r π v hv t)).1 _).1
  · exact ((mem_P.1 (run_mem hn r π v hv t)).1 _).2
  · rw [window_eq]; exact (mem_P.1 (run_mem hn r π v hv u)).2.1
  · rw [window_eq]; exact (mem_P.1 (run_mem hn r π v hv u)).2.2
  · have hsplit : ∑ j ∈ Ico (u + 1) (u + n), ySeq hn r π v j =
        ∑ j ∈ univ.erase (π (idx hn u)), run hn r π v u j := by
      have h1 := window_eq hn r π v u
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : u < u + n)] at h1
      unfold coordSum at h1
      rw [sum_eq_add_erase (run hn r π v u) (π (idx hn u)), ySeq_def hn r π v u] at h1
      linarith
    rw [hsplit, ySeq_add_n, run_succ, toggle_self, ySeq_def hn r π v u]

/-- Positions of the unfolded sequence: `y (n k + m) = (T_π^k v) (π m)`. -/
lemma ySeq_iter (k : ℕ) (m : Fin n) :
    ySeq hn r π v (n * k + m) = ((toggleOrder r π)^[k] v) (π m) := by
  have hi : idx hn (n * k + m) = m := Fin.ext (by
    show (n * k + (m : ℕ)) % n = m
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.isLt])
  have hu : ∀ e < (m : ℕ), idx hn (n * k + e) ≠ m := by
    intro e he h
    have h2 : (n * k + e) % n = (m : ℕ) := congrArg Fin.val h
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_trans he m.isLt)] at h2
    omega
  rw [ySeq_def, hi, run_untouched hn r π v (n * k) m m hu, run_mul]

/-- **Unfolding.** The orbit of `v` under `T_π` unfolds into one valid sequence `y` with
`y (u + n) = L + R - y u`, windows in `[r, n - r]`, `y (n k + m) = (T_π^k v) (π m)` and
`s(T_π^k v) = ∑_{j ∈ [n k, n k + n)} y j`. -/
theorem unfold_valid (hv : v ∈ P n r) :
    Valid n r ((n : ℝ) - r) (ySeq hn r π v) ∧
    (∀ (k : ℕ) (m : Fin n), ySeq hn r π v (n * k + m) = ((toggleOrder r π)^[k] v) (π m)) ∧
    ∀ k : ℕ, coordSum ((toggleOrder r π)^[k] v) =
      ∑ j ∈ Ico (n * k) (n * k + n), ySeq hn r π v j :=
  ⟨ySeq_valid hn r π v hv, ySeq_iter hn r π v, fun k => by
    rw [← run_mul hn r π v k, ← window_eq hn r π v (n * k)]⟩

lemma sum_range_dev (K : ℕ) :
    ∑ k ∈ range K, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2) =
      pre (ySeq hn r π v) (n * K) - pre (ySeq hn r π v) 0 -
        (((n * K : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) / 2 := by
  induction K with
  | zero => simp [pre]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, coordSum_iter hn, show n * (K + 1) = n * K + n by ring]
    push_cast; ring

lemma sum_Ico_dev {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Ico 1 K, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2) =
      pre (ySeq hn r π v) (n * K) - pre (ySeq hn r π v) (n * 1) -
        (((n * K : ℕ) : ℝ) - ((n * 1 : ℕ) : ℝ)) / 2 := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [Finset.sum_Ico_succ_top hK, ih, coordSum_iter hn, show n * (K + 1) = n * K + n by ring]
    push_cast; ring

end Dynamics

/-! ## Main theorems -/

section Main

variable {n : ℕ} {r : ℝ}

/-- **Uniform deviation bound** (sharp form): for `K ≥ 1`,
`|∑_{k=1}^{K-1} (s(T_π^k v) - n/2)| ≤ (n - r)/2`. -/
theorem uniform_deviation_bound (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : 2 * r ≤ n)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ P n r) {K : ℕ} (hK : 1 ≤ K) :
    |∑ k ∈ Ico 1 K, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2)| ≤ ((n : ℝ) - r) / 2 := by
  have hn0 : 0 < n := hn
  rw [sum_Ico_dev hn0 r π v hK]
  exact prefix_dev_bound (ySeq_valid hn0 r π v hv) hn hr (by ring) (by linarith)
    (Nat.mul_le_mul (le_refl n) hK)

/-- **Uniform deviation bound from `k = 0`**: `|∑_{k=0}^{K-1} (s(T_π^k v) - n/2)| ≤ (n - r)/2`
for every `K`. -/
theorem uniform_deviation_bound_range (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : 2 * r ≤ n)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ P n r) (K : ℕ) :
    |∑ k ∈ range K, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2)| ≤ ((n : ℝ) - r) / 2 := by
  have hn0 : 0 < n := hn
  rw [sum_range_dev hn0 r π v K]
  exact prefix_dev_bound (ySeq_valid hn0 r π v hv) hn hr (by ring) (by linarith)
    (Nat.zero_le _)

/-- The `k ∈ [0, K)` corollary in the weaker forms `(n - r)/2 + |s(v) - n/2|` and `n - r`. -/
theorem uniform_deviation_bound_range_weak (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : 2 * r ≤ n)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ P n r) (K : ℕ) :
    |∑ k ∈ range K, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2)| ≤
        ((n : ℝ) - r) / 2 + |coordSum v - (n : ℝ) / 2| ∧
      |∑ k ∈ range K, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2)| ≤ (n : ℝ) - r := by
  have h := uniform_deviation_bound_range hn hr hrn π hv K
  exact ⟨by linarith [abs_nonneg (coordSum v - (n : ℝ) / 2)], by linarith⟩

/-- **Joseph–Propp–Roby Conjecture 2.28 (asymptotic homomesy).** For every `n ≥ 1`, real
`0 ≤ r ≤ n/2`, order `π` and `v ∈ P_r(n)`, the Cesàro averages of the coordinate sum along the
`T_π`-orbit of `v` converge to `n / 2`. -/
theorem joseph_propp_roby_conjecture_2_28_asymptotic (hn : 1 ≤ n) (hr : 0 ≤ r)
    (hrn : 2 * r ≤ n) (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ P n r) :
    Tendsto (fun K : ℕ => (∑ k ∈ range K, coordSum ((toggleOrder r π)^[k] v)) / (K : ℝ))
      atTop (𝓝 ((n : ℝ) / 2)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (((n : ℝ) - r) / 2))
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb := uniform_deviation_bound_range hn hr hrn π hv K
  have heq : (∑ k ∈ range K, coordSum ((toggleOrder r π)^[k] v)) / (K : ℝ) - (n : ℝ) / 2 =
      (∑ k ∈ range K, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2)) / K := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hK'.ne']
  show ‖(∑ k ∈ range K, coordSum ((toggleOrder r π)^[k] v)) / (K : ℝ) - (n : ℝ) / 2‖ ≤
    ((n : ℝ) - r) / 2 / K
  rw [heq, Real.norm_eq_abs, abs_div, abs_of_pos hK']
  gcongr

/-- **Joseph–Propp–Roby Conjecture 2.28 (exact homomesy on periodic orbits).** If
`T_π^L v = v` with `L > 0`, the average of the coordinate sum over the orbit is `n / 2`. -/
theorem joseph_propp_roby_conjecture_2_28_periodic (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : 2 * r ≤ n)
    (π : Equiv.Perm (Fin n)) {v : Fin n → ℝ} (hv : v ∈ P n r) {L : ℕ} (hL : 0 < L)
    (hper : (toggleOrder r π)^[L] v = v) :
    (∑ k ∈ range L, coordSum ((toggleOrder r π)^[k] v)) / (L : ℝ) = (n : ℝ) / 2 := by
  have hiter : ∀ m, (toggleOrder r π)^[L * m] v = v := by
    intro m
    induction m with
    | zero => rw [Nat.mul_zero]; rfl
    | succ m ih => rw [show L * (m + 1) = L * m + L by ring, Function.iterate_add_apply, hper, ih]
  have hrep : ∀ m : ℕ, ∑ k ∈ range (L * m), (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2) =
      (m : ℝ) * ∑ k ∈ range L, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hx : ∀ x, (toggleOrder r π)^[L * m + x] v = (toggleOrder r π)^[x] v := by
        intro x
        rw [Nat.add_comm, Function.iterate_add_apply, hiter]
      rw [show L * (m + 1) = L * m + L by ring, Finset.sum_range_add, ih]
      simp only [hx]
      push_cast; ring
  have hD : ∑ k ∈ range L, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2) = 0 := by
    by_contra hne
    have hpos := abs_pos.2 hne
    obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) - r) / 2 /
      |∑ k ∈ range L, (coordSum ((toggleOrder r π)^[k] v) - (n : ℝ) / 2)|)
    have hb := uniform_deviation_bound_range hn hr hrn π hv (L * m)
    rw [hrep, abs_mul, Nat.abs_cast] at hb
    rw [div_lt_iff₀ hpos] at hm
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sub_eq_zero] at hD
  rw [hD, mul_div_cancel_left₀ _ (Nat.cast_pos.2 hL).ne']

end Main

end JosephProppRobyPLToggle
