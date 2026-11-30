import Mathlib.Tactic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Joseph–Propp–Roby Conjecture 2.11: whirling `m`-surjections

M. Joseph, J. Propp, T. Roby, *Whirling injections, surjections, and other functions between
finite sets*, Discrete Math. Theor. Comput. Sci. 27:3 (2025), arXiv:1711.02411.

`Sur_m(n,k)` is the set of `f : [n] → [k]` taking every value at least `m` times. For a position
`p`, the whirl `w_p` adds `1` modulo `k` to `f p` until the result is again in `Sur_m(n,k)`
(Definition 2.3, here `whirlAtPaper`), and `w = w_n ∘ ⋯ ∘ w_1` (Definition 2.6). The statistic
`η_j(f) = #f⁻¹({j})` is `eta j f` (Definition 2.9).

**Conjecture 2.11.** Under `w` on `Sur_m(n,k)`, `η_j` is `n/k`-mesic for every `j ∈ [k]`.

We prove it for every whirling order `π`: every orbit `O` satisfies `k · Σ_{f ∈ O} η_j(f) = n · |O|`
(`joseph_propp_roby_conjecture_2_11_general`, `joseph_propp_roby_conjecture_2_11_orbit`,
`joseph_propp_roby_conjecture_2_11`), so `k / gcd(n,k)` divides every orbit size
(`orbit_length_dvd`).

## Proof outline
1. `whirlAtPaper_eq`: on `Sur_m(n,k)` the whirl `w_p` leaves `f` unchanged if `η_{f p}(f) = m` and
   otherwise replaces `f p` by `f p + 1` (`whirlAt`). `whirl_bijective`: `w_π` is a bijection.
2. Reading sequence: `readSeq t` is the function after `t` single whirls and `readVal t` is the value
   read at time `t`. The window `win (readVal) t n` lists the values of `readSeq t` in whirling order,
   and `readVal (t + n)` is `readVal t` or `readVal t + 1` (rule R).
3. `psi_one_step`: the potential `m - mu i (window)` changes by `[i-stop] - [(i+1)-stop]` per step.
   Telescoping over a period gives `stoplight_balance`; a counting identity then gives
   `occurrence_balance`, and hence all value counts over a period agree.
-/

namespace JosephProppRoby

open Finset Function

variable {n k : ℕ}

/-! ## Values modulo `k` -/

/-- `x + 1` modulo `k`. -/
def succMod (x : Fin k) : Fin k :=
  ⟨if x.val + 1 = k then 0 else x.val + 1, by have := x.isLt; split <;> omega⟩

theorem succMod_val' (x : Fin k) :
    (succMod x).val = if x.val + 1 = k then 0 else x.val + 1 := rfl

theorem succMod_val (x : Fin k) : (succMod x).val = (x.val + 1) % k := by
  have := x.isLt
  rw [succMod_val']
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem succMod_ne (hk : 2 ≤ k) (x : Fin k) : succMod x ≠ x := by
  intro h
  have h' := congrArg Fin.val h
  rw [succMod_val'] at h'
  have := x.isLt
  split_ifs at h' <;> omega

theorem ne_succMod (hk : 2 ≤ k) (x : Fin k) : x ≠ succMod x := fun h => succMod_ne hk x h.symm

theorem succMod_inj {x y : Fin k} (h : succMod x = succMod y) : x = y := by
  have h' := congrArg Fin.val h
  rw [succMod_val', succMod_val'] at h'
  have := x.isLt
  have := y.isLt
  apply Fin.ext
  split_ifs at h' <;> omega

theorem succMod_iterate_val (x : Fin k) (s : ℕ) : (succMod^[s] x).val = (x.val + s) % k := by
  induction s with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ s ih => rw [iterate_succ_apply', succMod_val, ih, Nat.mod_add_mod, Nat.add_assoc]

theorem succMod_iterate_self (x : Fin k) : succMod^[k] x = x :=
  Fin.ext (by rw [succMod_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])

theorem succMod_iterate_ne (x : Fin k) {s : ℕ} (h0 : 0 < s) (hs : s < k) :
    succMod^[s] x ≠ x := by
  intro h
  have h' := congrArg Fin.val h
  rw [succMod_iterate_val] at h'
  have := x.isLt
  by_cases hlt : x.val + s < k
  · rw [Nat.mod_eq_of_lt hlt] at h'
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    omega

/-! ## `Sur_m(n,k)` and single whirls -/

/-- Definition 2.9: `η_j(f) = #f⁻¹({j})`. -/
def eta (j : Fin k) (f : Fin n → Fin k) : ℕ := (univ.filter (fun q => f q = j)).card

/-- `f ∈ Sur_m(n,k)`: every value in `[k]` is taken at least `m` times. -/
abbrev IsSur (m : ℕ) (f : Fin n → Fin k) : Prop := ∀ j, m ≤ eta j f

/-- The family `Sur_m(n,k)`. -/
abbrev Sur (m n k : ℕ) := {f : Fin n → Fin k // IsSur m f}

theorem eta_update (f : Fin n → Fin k) (p : Fin n) (y j : Fin k) :
    eta j (update f p y) + (if f p = j then 1 else 0) = eta j f + (if y = j then 1 else 0) := by
  unfold eta
  rw [card_filter, card_filter, ← add_sum_erase _ _ (mem_univ p),
    ← add_sum_erase _ _ (mem_univ p)]
  simp only [update_self]
  have : ∑ x ∈ univ.erase p, (if update f p y x = j then 1 else 0) =
      ∑ x ∈ univ.erase p, (if f x = j then 1 else 0) :=
    sum_congr rfl fun x hx => by rw [update_of_ne (ne_of_mem_erase hx)]
  rw [this]
  ring

/-- One loop of Definition 2.3: add `1` modulo `k` to the value at `p`, stop as soon as the
function lies in `Sur_m(n,k)`, and give up after `r` tries. -/
def whirlLoop (m : ℕ) (p : Fin n) : ℕ → (Fin n → Fin k) → (Fin n → Fin k)
  | 0, g => g
  | r + 1, g =>
    if IsSur m (update g p (succMod (g p))) then update g p (succMod (g p))
    else whirlLoop m p r (update g p (succMod (g p)))

/-- Definition 2.3 for `Sur_m(n,k)`. After `k` increments the value is back to `f p`, so for
`f ∈ Sur_m(n,k)` at most `k` tries are needed. -/
def whirlAtPaper (m : ℕ) (p : Fin n) (f : Fin n → Fin k) : Fin n → Fin k := whirlLoop m p k f

/-- Closed form of the whirl at `p` (Lemma 1): increment `f p` modulo `k` unless the value `f p`
is taken exactly `m` times. Agrees with `whirlAtPaper` on `Sur_m(n,k)` (`whirlAtPaper_eq`). -/
def whirlAt (m : ℕ) (p : Fin n) (f : Fin n → Fin k) : Fin n → Fin k :=
  if m < eta (f p) f then update f p (succMod (f p)) else f

theorem update_succ_isSur {m : ℕ} {p : Fin n} {f : Fin n → Fin k} (hf : IsSur m f)
    (h : m < eta (f p) f) : IsSur m (update f p (succMod (f p))) := by
  intro j
  have e := eta_update f p (succMod (f p)) j
  have hj := hf j
  by_cases h1 : f p = j
  · subst h1
    rw [if_pos rfl] at e
    split_ifs at e <;> omega
  · rw [if_neg h1] at e
    split_ifs at e <;> omega

theorem whirlAt_isSur {m : ℕ} {p : Fin n} {f : Fin n → Fin k} (hf : IsSur m f) :
    IsSur m (whirlAt m p f) := by
  unfold whirlAt
  split_ifs with h
  · exact update_succ_isSur hf h
  · exact hf

theorem whirlAt_apply_ne (m : ℕ) {p q : Fin n} (f : Fin n → Fin k) (h : q ≠ p) :
    whirlAt m p f q = f q := by
  unfold whirlAt
  split_ifs
  · exact update_of_ne h _ _
  · rfl

theorem whirlAt_apply_self (m : ℕ) (p : Fin n) (f : Fin n → Fin k) :
    whirlAt m p f p = if m < eta (f p) f then succMod (f p) else f p := by
  unfold whirlAt
  split_ifs <;> simp

theorem whirlAt_inj {m : ℕ} {p : Fin n} {f g : Fin n → Fin k} (hf : IsSur m f)
    (hg : IsSur m g) (h : whirlAt m p f = whirlAt m p g) : f = g := by
  have key : ∀ {f g : Fin n → Fin k}, IsSur m g → ¬ m < eta (f p) f → m < eta (g p) g →
      f = update g p (succMod (g p)) → f = g := by
    intro f g hg h1 _ e
    by_cases hy : succMod (g p) = g p
    · rw [e, hy, update_eq_self]
    · exfalso
      have hfp : f p = succMod (g p) := by rw [e, update_self]
      have e2 := eta_update g p (succMod (g p)) (succMod (g p))
      rw [← e, if_neg (fun h' => hy h'.symm), if_pos rfl] at e2
      have := hg (succMod (g p))
      rw [hfp] at h1
      omega
  unfold whirlAt at h
  split_ifs at h with h1 h2 h2
  · have hp := congrFun h p
    simp only [update_self] at hp
    have hx := succMod_inj hp
    funext q
    by_cases hq : q = p
    · rw [hq]
      exact hx
    · have hq' := congrFun h q
      rwa [update_of_ne hq, update_of_ne hq] at hq'
  · exact (key hf h2 h1 h.symm).symm
  · exact key hg h1 h2 h
  · exact h

theorem whirlLoop_of_isSur {m : ℕ} {p : Fin n} {g : Fin n → Fin k} {r : ℕ} (hr : 0 < r)
    (h : IsSur m (update g p (succMod (g p)))) :
    whirlLoop m p r g = update g p (succMod (g p)) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [whirlLoop, if_pos h]

theorem whirlLoop_stuck {m : ℕ} {p : Fin n} {f : Fin n → Fin k} (hfix : eta (f p) f = m) :
    ∀ r s, s + r = k → whirlLoop m p r (update f p (succMod^[s] (f p))) = f := by
  intro r
  induction r with
  | zero =>
    intro s hs
    simp only [whirlLoop]
    rw [show s = k by omega, succMod_iterate_self, update_eq_self]
  | succ r ih =>
    intro s hs
    have hiter : succMod (succMod^[s] (f p)) = succMod^[s + 1] (f p) :=
      (iterate_succ_apply' succMod s (f p)).symm
    simp only [whirlLoop, update_self, update_idem]
    rw [hiter]
    split_ifs with hS
    · by_cases hs1 : s + 1 = k
      · rw [hs1, succMod_iterate_self, update_eq_self]
      · exfalso
        have e := eta_update f p (succMod^[s + 1] (f p)) (f p)
        rw [if_pos rfl, if_neg (succMod_iterate_ne (f p) (by omega) (by omega))] at e
        have := hS (f p)
        omega
    · exact ih (s + 1) (by omega)

/-- Lemma 1: on `Sur_m(n,k)` the literal Definition 2.3 equals the closed form `whirlAt`. -/
theorem whirlAtPaper_eq {m : ℕ} {p : Fin n} {f : Fin n → Fin k} (hf : IsSur m f) :
    whirlAtPaper m p f = whirlAt m p f := by
  unfold whirlAtPaper whirlAt
  split_ifs with h
  · exact whirlLoop_of_isSur (Fin.pos (f p)) (update_succ_isSur hf h)
  · have h0 := whirlLoop_stuck (m := m) (p := p) (le_antisymm (not_lt.mp h) (hf _)) k 0
      (by omega)
    simpa only [iterate_zero, id_eq, update_eq_self] using h0

/-! ## Whirling in an arbitrary order -/

/-- Definition 2.6 for the order `π`: whirl the positions `π 0, π 1, …, π (n-1)` in turn, i.e.
`w_π = w_{π(n-1)} ∘ ⋯ ∘ w_{π(0)}`. -/
def whirl (m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin n → Fin k) : Fin n → Fin k :=
  (List.ofFn π).foldl (fun g q => whirlAt m q g) f

/-- `whirl` built from the literal Definition 2.3. -/
def whirlPaper (m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin n → Fin k) : Fin n → Fin k :=
  (List.ofFn π).foldl (fun g q => whirlAtPaper m q g) f

theorem foldl_isSur (m : ℕ) : ∀ (l : List (Fin n)) {f : Fin n → Fin k}, IsSur m f →
    IsSur m (l.foldl (fun g q => whirlAt m q g) f)
  | [], _, hf => hf
  | _ :: l, _, hf => foldl_isSur m l (whirlAt_isSur hf)

theorem foldl_inj (m : ℕ) : ∀ (l : List (Fin n)) {f g : Fin n → Fin k}, IsSur m f → IsSur m g →
    l.foldl (fun g q => whirlAt m q g) f = l.foldl (fun g q => whirlAt m q g) g → f = g
  | [], _, _, _, _, h => h
  | _ :: l, _, _, hf, hg, h =>
    whirlAt_inj hf hg (foldl_inj m l (whirlAt_isSur hf) (whirlAt_isSur hg) h)

theorem foldl_paper (m : ℕ) : ∀ (l : List (Fin n)) {f : Fin n → Fin k}, IsSur m f →
    l.foldl (fun g q => whirlAtPaper m q g) f = l.foldl (fun g q => whirlAt m q g) f
  | [], _, _ => rfl
  | q :: l, f, hf => by
    simp only [List.foldl_cons]
    rw [whirlAtPaper_eq hf]
    exact foldl_paper m l (whirlAt_isSur hf)

theorem whirlPaper_eq (m : ℕ) (π : Equiv.Perm (Fin n)) {f : Fin n → Fin k} (hf : IsSur m f) :
    whirlPaper m π f = whirl m π f :=
  foldl_paper m _ hf

/-- `w_π` as a self-map of `Sur_m(n,k)`. -/
def whirlSur (m : ℕ) (π : Equiv.Perm (Fin n)) (f : Sur m n k) : Sur m n k :=
  ⟨whirl m π f.1, foldl_isSur m _ f.2⟩

/-- The standard left-to-right whirling `w = w_n ∘ ⋯ ∘ w_1` of the paper. -/
def whirlStd (m : ℕ) : Sur m n k → Sur m n k := whirlSur m (Equiv.refl _)

/-- Whirling in any order is a bijection of `Sur_m(n,k)`. -/
theorem whirl_bijective (m : ℕ) (π : Equiv.Perm (Fin n)) :
    Bijective (whirlSur (k := k) m π) :=
  Finite.injective_iff_bijective.mp fun f g h =>
    Subtype.ext (foldl_inj m _ f.2 g.2 (congrArg Subtype.val h))

theorem whirlSur_iterate (m : ℕ) (π : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (f : Sur m n k), ((whirlSur m π)^[r] f).1 = (whirl m π)^[r] f.1
  | 0, _ => rfl
  | r + 1, f => by
    rw [iterate_succ_apply, iterate_succ_apply, whirlSur_iterate m π r]
    rfl

/-! ## Words and the potential `Ψ = m - μ` -/

/-- Number of occurrences of `v` in a list. -/
def cnt (v : Fin k) : List (Fin k) → ℕ
  | [] => 0
  | x :: l => (if x = v then 1 else 0) + cnt v l

theorem cnt_append (v : Fin k) (l₁ l₂ : List (Fin k)) :
    cnt v (l₁ ++ l₂) = cnt v l₁ + cnt v l₂ := by
  induction l₁ with
  | nil => simp [cnt]
  | cons x l ih =>
    simp only [List.cons_append, cnt, ih]
    omega

/-- `μ_i(u)`: the least number of letters to delete from the `{i, i+1}`-letters of `u` so that
every remaining `i+1` precedes every remaining `i`. Letters outside `{i, i+1}` are ignored. -/
def mu (i : Fin k) : List (Fin k) → ℕ
  | [] => 0
  | x :: v => if x = i then min (cnt (succMod i) v) (mu i v + 1) else mu i v

theorem mu_le_cnt (i : Fin k) : ∀ v : List (Fin k), mu i v ≤ cnt i v
  | [] => Nat.zero_le _
  | x :: v => by
    have := mu_le_cnt i v
    simp only [mu, cnt]
    split_ifs <;> omega

theorem mu_le_cntB (i : Fin k) : ∀ v : List (Fin k), mu i v ≤ cnt (succMod i) v
  | [] => Nat.zero_le _
  | x :: v => by
    have := mu_le_cntB i v
    simp only [mu, cnt]
    split_ifs <;> omega

/-- (F1) and letters outside `{i, i+1}`: appending a letter other than `i+1` keeps `μ_i`. -/
theorem mu_snoc_notB {i c : Fin k} (hc : c ≠ succMod i) :
    ∀ v : List (Fin k), mu i (v ++ [c]) = mu i v
  | [] => by simp [mu, cnt]
  | x :: v => by
    have ih := mu_snoc_notB hc v
    have hcnt : cnt (succMod i) (v ++ [c]) = cnt (succMod i) v := by
      simp [cnt_append, cnt, hc]
    simp only [List.cons_append, mu, ih, hcnt]

/-- (F4): appending `i+1`. -/
theorem mu_snoc_B (hk : 2 ≤ k) (i : Fin k) :
    ∀ v : List (Fin k), mu i (v ++ [succMod i]) = min (cnt i v) (mu i v + 1)
  | [] => by simp [mu, cnt, succMod_ne hk]
  | x :: v => by
    have ih := mu_snoc_B hk i v
    have hcnt : cnt (succMod i) (v ++ [succMod i]) = cnt (succMod i) v + 1 := by
      simp [cnt_append, cnt]
    simp only [List.cons_append, mu, cnt, ih, hcnt]
    split_ifs <;> omega

/-- The five-case one-step lemma. The window `x :: v` is replaced by `v ++ [y]`, where `y` follows
rule (R). With `Ψ(u) = m - μ_i(u)` (truncated), `Ψ` rises by one at an `i`-stop, falls by one at an
`(i+1)`-stop, and is unchanged otherwise. -/
theorem psi_one_step (hk : 2 ≤ k) (m : ℕ) (i x : Fin k) (v : List (Fin k))
    (hA : m ≤ cnt i (x :: v)) (hB : m ≤ cnt (succMod i) (x :: v)) (y : Fin k)
    (hy : y = if m < cnt x (x :: v) then succMod x else x) :
    (m - mu i (v ++ [y])) + (if x = succMod i ∧ y = succMod i then 1 else 0) =
      (m - mu i (x :: v)) + (if x = i ∧ y = i then 1 else 0) := by
  have hiB : i ≠ succMod i := ne_succMod hk i
  have hBi : succMod i ≠ i := succMod_ne hk i
  have hmA := mu_le_cnt i v
  have hmB := mu_le_cntB i v
  by_cases hxi : x = i
  · rw [hxi] at hA hB hy ⊢
    have e1 : mu i (i :: v) = min (cnt (succMod i) v) (mu i v + 1) := by simp [mu]
    have c1 : cnt i (i :: v) = 1 + cnt i v := by simp [cnt]
    have c2 : cnt (succMod i) (i :: v) = cnt (succMod i) v := by simp [cnt, hiB]
    rw [e1]
    by_cases hc : m < cnt i (i :: v)
    · -- `i` moves to `i+1`
      rw [if_pos hc] at hy
      rw [hy, mu_snoc_B hk, if_neg (fun h => hiB h.1), if_neg (fun h => hBi h.2)]
      omega
    · -- `i`-stop
      rw [if_neg hc] at hy
      rw [hy, mu_snoc_notB hiB, if_neg (fun h => hiB h.1), if_pos ⟨rfl, rfl⟩]
      omega
  · by_cases hxB : x = succMod i
    · rw [hxB] at hA hB hy ⊢
      have e1 : mu i (succMod i :: v) = mu i v := by simp [mu, hBi]
      have c1 : cnt (succMod i) (succMod i :: v) = 1 + cnt (succMod i) v := by simp [cnt]
      have c2 : cnt i (succMod i :: v) = cnt i v := by simp [cnt, hBi]
      rw [e1]
      by_cases hc : m < cnt (succMod i) (succMod i :: v)
      · -- `i+1` moves to `i+2`
        rw [if_pos hc] at hy
        have hne : succMod (succMod i) ≠ succMod i := succMod_ne hk _
        rw [hy, mu_snoc_notB hne, if_neg (fun h => hne h.2), if_neg (fun h => hBi h.1)]
      · -- `(i+1)`-stop
        rw [if_neg hc] at hy
        rw [hy, mu_snoc_B hk, if_pos ⟨rfl, rfl⟩, if_neg (fun h => hBi h.1)]
        omega
    · -- front letter outside `{i, i+1}`
      have hyB : y ≠ succMod i := by
        intro h
        split_ifs at hy
        · exact hxi (succMod_inj (hy.symm.trans h))
        · exact hxB (hy.symm.trans h)
      have e1 : mu i (x :: v) = mu i v := by simp [mu, hxi]
      rw [mu_snoc_notB hyB, e1, if_neg (fun h => hxB h.1), if_neg (fun h => hxi h.1)]

/-- The occurrence identity behind Step A. -/
theorem occ_step (hk : 2 ≤ k) (x y v : Fin k) (hxy : y = x ∨ y = succMod x) :
    (if y = succMod v then 1 else 0) + (if x = v ∧ y = v then 1 else 0) =
      (if x = succMod v ∧ y = succMod v then 1 else 0) + (if x = v then 1 else 0) := by
  rcases hxy with rfl | rfl
  · simp only [and_self]
  · by_cases h1 : x = v
    · subst h1
      simp [succMod_ne hk, ne_succMod hk]
    · have h3 : succMod x ≠ succMod v := fun h => h1 (succMod_inj h)
      simp [h1, h3]

/-! ## Windows and periodic sums -/

/-- The window `[a t, a (t+1), …, a (t+s-1)]`. -/
def win (a : ℕ → Fin k) (t : ℕ) : ℕ → List (Fin k)
  | 0 => []
  | s + 1 => a t :: win a (t + 1) s

theorem win_snoc (a : ℕ → Fin k) : ∀ (s t : ℕ), win a t (s + 1) = win a t s ++ [a (t + s)]
  | 0, t => by simp [win]
  | s + 1, t => by
    show a t :: win a (t + 1) (s + 1) = (a t :: win a (t + 1) s) ++ [a (t + (s + 1))]
    rw [win_snoc a s (t + 1), List.cons_append, show t + 1 + s = t + (s + 1) by omega]

theorem cnt_win (a : ℕ → Fin k) (v : Fin k) (t : ℕ) :
    ∀ s, cnt v (win a t s) = ∑ i ∈ range s, if a (t + i) = v then 1 else 0
  | 0 => by simp [win, cnt]
  | s + 1 => by
    rw [win_snoc, cnt_append, cnt_win a v t s, sum_range_succ]
    simp [cnt]

theorem win_periodic (a : ℕ → Fin k) (T : ℕ) (h : ∀ u, a (u + T) = a u) :
    ∀ s t, win a (t + T) s = win a t s
  | 0, _ => rfl
  | s + 1, t => by
    show a (t + T) :: win a (t + T + 1) s = a t :: win a (t + 1) s
    rw [h, Nat.add_right_comm t T 1, win_periodic a T h s (t + 1)]

theorem mod_inj {t s s' : ℕ} (hs : s < n) (hs' : s' < n) (h : (t + s) % n = (t + s') % n) :
    s = s' := by
  have := Nat.ModEq.add_left_cancel' t h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at this

theorem sum_shift_one {T : ℕ} (g : ℕ → ℕ) (h : g T = g 0) :
    ∑ t ∈ range T, g (t + 1) = ∑ t ∈ range T, g t := by
  have h1 := sum_range_succ' g T
  have h2 := sum_range_succ g T
  omega

theorem sum_shift {T : ℕ} (g : ℕ → ℕ) (h : ∀ t, g (t + T) = g t) :
    ∀ d, ∑ t ∈ range T, g (t + d) = ∑ t ∈ range T, g t
  | 0 => rfl
  | d + 1 => by
    have h1 : ∑ t ∈ range T, g (t + (d + 1)) = ∑ t ∈ range T, (fun u => g (u + d)) (t + 1) :=
      sum_congr rfl fun t _ => by
        show g (t + (d + 1)) = g (t + 1 + d)
        congr 1
        omega
    have hc : (fun u => g (u + d)) T = (fun u => g (u + d)) 0 := by
      show g (T + d) = g (0 + d)
      rw [Nat.zero_add, Nat.add_comm T d]
      exact h d
    rw [h1]
    exact (sum_shift_one (fun u => g (u + d)) hc).trans (sum_shift g h d)

/-! ## The reading sequence -/

section Orbit

variable [NeZero n]

/-- The position whirled at time `t`: `π (t mod n)`. -/
def pos (π : Equiv.Perm (Fin n)) (t : ℕ) : Fin n :=
  π ⟨t % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- `g_t`: the function after `t` single whirls in the order `π`, starting from `f`. -/
def readSeq (m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin n → Fin k) : ℕ → (Fin n → Fin k)
  | 0 => f
  | t + 1 => whirlAt m (pos π t) (readSeq m π f t)

/-- `a_t = g_t(p_t)`: the value read (and then whirled) at time `t`. -/
def readVal (m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin n → Fin k) (t : ℕ) : Fin k :=
  readSeq m π f t (pos π t)

/-- `S_v`: the number of `v`-stops `t ∈ [0, nL)`, i.e. `a_t = a_{t+n} = v`. -/
def stops (m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin n → Fin k) (L : ℕ) (v : Fin k) : ℕ :=
  ∑ t ∈ range (n * L), if readVal m π f t = v ∧ readVal m π f (t + n) = v then 1 else 0

/-- `O_v`: the number of times `t ∈ [0, nL)` with `a_t = v`. -/
def occ (m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin n → Fin k) (L : ℕ) (v : Fin k) : ℕ :=
  ∑ t ∈ range (n * L), if readVal m π f t = v then 1 else 0

variable {m : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin n → Fin k}

theorem pos_eq_of_mod {u v : ℕ} (h : u % n = v % n) : pos π u = pos π v := by
  unfold pos
  exact congrArg π (Fin.ext h)

theorem pos_ne {u v : ℕ} (h : u % n ≠ v % n) : pos π u ≠ pos π v :=
  fun e => h (congrArg Fin.val (π.injective e))

theorem pos_add_mul (t r : ℕ) : pos π (t + n * r) = pos π t :=
  pos_eq_of_mod (Nat.add_mul_mod_self_left t n r)

theorem readSeq_isSur (hf : IsSur m f) : ∀ t, IsSur m (readSeq m π f t)
  | 0 => hf
  | t + 1 => whirlAt_isSur (readSeq_isSur hf t)

theorem readSeq_untouched (q : Fin n) (d : ℕ) : ∀ e : ℕ,
    (∀ u, d ≤ u → u < d + e → pos π u ≠ q) → readSeq m π f (d + e) q = readSeq m π f d q
  | 0, _ => rfl
  | e + 1, h => by
    show whirlAt m (pos π (d + e)) (readSeq m π f (d + e)) q = _
    rw [whirlAt_apply_ne m _ (Ne.symm (h (d + e) (by omega) (by omega)))]
    exact readSeq_untouched q d e fun u h1 h2 => h u h1 (by omega)

theorem readVal_add_of_lt {t s : ℕ} (hs : s < n) :
    readVal m π f (t + s) = readSeq m π f t (pos π (t + s)) := by
  unfold readVal
  apply readSeq_untouched
  intro u h1 h2
  apply pos_ne
  intro h
  have := mod_inj (t := t) (s := u - t) (s' := s) (by omega) hs
    (by rwa [Nat.add_sub_cancel' h1])
  omega

/-- Rule (R): `a_{t+n} = a_t + 1` if the value `a_t` is taken more than `m` times by `g_t`,
and `a_{t+n} = a_t` otherwise. -/
theorem readVal_add_n (t : ℕ) : readVal m π f (t + n) =
    if m < eta (readVal m π f t) (readSeq m π f t) then succMod (readVal m π f t)
    else readVal m π f t := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : pos π (t + n) = pos π t := by simpa using pos_add_mul (π := π) t 1
  unfold readVal
  rw [hp]
  have h1 : readSeq m π f (t + 1 + (n - 1)) (pos π t) = readSeq m π f (t + 1) (pos π t) := by
    apply readSeq_untouched
    intro u h1 h2
    apply pos_ne
    intro h
    have := mod_inj (t := t) (s := u - t) (s' := 0) (by omega) hn
      (by rw [Nat.add_sub_cancel' (by omega), Nat.add_zero]; exact h)
    omega
  rw [show t + n = t + 1 + (n - 1) by omega, h1]
  exact whirlAt_apply_self m _ _

theorem readVal_step (t : ℕ) :
    readVal m π f (t + n) = readVal m π f t ∨
      readVal m π f (t + n) = succMod (readVal m π f t) := by
  rw [readVal_add_n]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The window of length `n` at time `t` lists the values of `g_t`, so its letter counts are the
fibre sizes of `g_t`. -/
theorem cnt_win_readVal (t : ℕ) (v : Fin k) :
    cnt v (win (readVal m π f) t n) = eta v (readSeq m π f t) := by
  rw [cnt_win]
  have h1 : ∀ i ∈ range n, (if readVal m π f (t + i) = v then 1 else 0) =
      (if readSeq m π f t (pos π (t + i)) = v then 1 else 0) := by
    intro i hi
    rw [readVal_add_of_lt (mem_range.mp hi)]
  rw [sum_congr rfl h1, sum_range]
  have hinj : Injective (fun i : Fin n => pos π (t + i)) := by
    intro i j h
    have h' := congrArg Fin.val (π.injective h)
    exact Fin.ext (mod_inj i.isLt j.isLt h')
  unfold eta
  rw [card_filter]
  exact (Finite.injective_iff_bijective.mp hinj).sum_comp
    (fun q => if readSeq m π f t q = v then 1 else 0)

theorem win_n_cons (t : ℕ) (a : ℕ → Fin k) : win a t n = a t :: win a (t + 1) (n - 1) := by
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  rw [hn', Nat.add_sub_cancel]
  rfl

theorem win_n_snoc (t : ℕ) (a : ℕ → Fin k) : win a t n = win a t (n - 1) ++ [a (t + (n - 1))] := by
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  rw [hn', Nat.add_sub_cancel]
  exact win_snoc a n' t

theorem readSeq_eq_foldl (f : Fin n → Fin k) : ∀ s, s ≤ n →
    readSeq m π f s = ((List.ofFn π).take s).foldl (fun g q => whirlAt m q g) f
  | 0, _ => by simp [readSeq]
  | s + 1, hs => by
    rw [List.take_add_one, List.getElem?_ofFn, dif_pos (by omega : s < n), Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ← readSeq_eq_foldl f s (by omega)]
    show whirlAt m (pos π s) (readSeq m π f s) = _
    rw [show pos π s = π ⟨s, by omega⟩ from congrArg π (Fin.ext (Nat.mod_eq_of_lt (by omega)))]

theorem readSeq_n (f : Fin n → Fin k) : readSeq m π f n = whirl m π f := by
  rw [readSeq_eq_foldl f n le_rfl, List.take_of_length_le (by simp)]
  rfl

theorem readSeq_add (f : Fin n → Fin k) :
    ∀ t, readSeq m π f (n + t) = readSeq m π (whirl m π f) t
  | 0 => readSeq_n f
  | t + 1 => by
    show whirlAt m (pos π (n + t)) (readSeq m π f (n + t)) = whirlAt m (pos π t) _
    rw [readSeq_add f t, pos_eq_of_mod (Nat.add_mod_left n t)]

theorem readSeq_mul_add : ∀ (r : ℕ) (f : Fin n → Fin k) (t : ℕ),
    readSeq m π f (n * r + t) = readSeq m π ((whirl m π)^[r] f) t
  | 0, f, t => by simp
  | r + 1, f, t => by
    rw [show n * (r + 1) + t = n + (n * r + t) by ring, readSeq_add, readSeq_mul_add r,
      iterate_succ_apply]

theorem readSeq_mul (r : ℕ) (f : Fin n → Fin k) :
    readSeq m π f (n * r) = (whirl m π)^[r] f :=
  (readSeq_mul_add r f 0).trans rfl

theorem readVal_periodic {L : ℕ} (hL : (whirl m π)^[L] f = f) (t : ℕ) :
    readVal m π f (t + n * L) = readVal m π f t := by
  unfold readVal
  rw [pos_add_mul, Nat.add_comm t (n * L), readSeq_mul_add, hL]

/-- One step of the potential along the reading sequence. -/
theorem psi_step_readVal (hk : 2 ≤ k) (hf : IsSur m f) (i : Fin k) (t : ℕ) :
    (m - mu i (win (readVal m π f) (t + 1) n)) +
        (if readVal m π f t = succMod i ∧ readVal m π f (t + n) = succMod i then 1 else 0) =
      (m - mu i (win (readVal m π f) t n)) +
        (if readVal m π f t = i ∧ readVal m π f (t + n) = i then 1 else 0) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hS := readSeq_isSur (π := π) hf t
  have hA : m ≤ cnt i (win (readVal m π f) t n) := by
    rw [cnt_win_readVal]
    exact hS i
  have hB : m ≤ cnt (succMod i) (win (readVal m π f) t n) := by
    rw [cnt_win_readVal]
    exact hS _
  have hy : readVal m π f (t + n) = if m < cnt (readVal m π f t) (win (readVal m π f) t n)
      then succMod (readVal m π f t) else readVal m π f t := by
    rw [cnt_win_readVal]
    exact readVal_add_n t
  rw [win_n_cons t (readVal m π f)] at hA hB hy ⊢
  rw [win_n_snoc (t + 1) (readVal m π f), show t + 1 + (n - 1) = t + n by omega]
  exact psi_one_step hk m i (readVal m π f t) _ hA hB (readVal m π f (t + n)) hy

/-- Step B: over a period, `i`-stops and `(i+1)`-stops are equinumerous. -/
theorem stoplight_balance (hk : 2 ≤ k) (hf : IsSur m f) {L : ℕ}
    (hL : (whirl m π)^[L] f = f) (i : Fin k) :
    stops m π f L (succMod i) = stops m π f L i := by
  have hper : ∀ u, readVal m π f (u + n * L) = readVal m π f u := readVal_periodic hL
  have hsum : ∑ t ∈ range (n * L), ((m - mu i (win (readVal m π f) (t + 1) n)) +
        (if readVal m π f t = succMod i ∧ readVal m π f (t + n) = succMod i then 1 else 0)) =
      ∑ t ∈ range (n * L), ((m - mu i (win (readVal m π f) t n)) +
        (if readVal m π f t = i ∧ readVal m π f (t + n) = i then 1 else 0)) :=
    sum_congr rfl fun t _ => psi_step_readVal hk hf i t
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hshift : ∑ t ∈ range (n * L), (m - mu i (win (readVal m π f) (t + 1) n)) =
      ∑ t ∈ range (n * L), (m - mu i (win (readVal m π f) t n)) :=
    sum_shift_one (fun t => m - mu i (win (readVal m π f) t n)) (by
      show m - mu i (win (readVal m π f) (n * L) n) = m - mu i (win (readVal m π f) 0 n)
      rw [← Nat.zero_add (n * L), win_periodic _ _ hper])
  unfold stops
  omega

/-- Step A combined with Step B: over a period, the values `i` and `i+1` are read equally often. -/
theorem occurrence_balance (hk : 2 ≤ k) (hf : IsSur m f) {L : ℕ}
    (hL : (whirl m π)^[L] f = f) (i : Fin k) :
    occ m π f L (succMod i) = occ m π f L i := by
  have hper : ∀ u, readVal m π f (u + n * L) = readVal m π f u := readVal_periodic hL
  have hstop := stoplight_balance hk hf hL i
  have hsum : ∑ t ∈ range (n * L), ((if readVal m π f (t + n) = succMod i then 1 else 0) +
        (if readVal m π f t = i ∧ readVal m π f (t + n) = i then 1 else 0)) =
      ∑ t ∈ range (n * L),
        ((if readVal m π f t = succMod i ∧ readVal m π f (t + n) = succMod i then 1 else 0) +
        (if readVal m π f t = i then 1 else 0)) :=
    sum_congr rfl fun t _ =>
      occ_step hk (readVal m π f t) (readVal m π f (t + n)) i (readVal_step t)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hshift : ∑ t ∈ range (n * L), (if readVal m π f (t + n) = succMod i then 1 else 0) =
      ∑ t ∈ range (n * L), (if readVal m π f t = succMod i then 1 else 0) :=
    sum_shift (fun t => if readVal m π f t = succMod i then 1 else 0)
      (fun t => by simp only [hper]) n
  unfold stops at hstop
  unfold occ
  omega

theorem occ_eq_sum_eta (L : ℕ) (j : Fin k) :
    occ m π f L j = ∑ r ∈ range L, eta j ((whirl m π)^[r] f) := by
  unfold occ
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show n * (L + 1) = n * L + n by ring, sum_range_add, ih, sum_range_succ,
      ← cnt_win (readVal m π f) j (n * L) n, cnt_win_readVal, readSeq_mul]

theorem homomesy_readVal (hf : IsSur m f) {L : ℕ} (hL : (whirl m π)^[L] f = f) (j : Fin k) :
    k * occ m π f L j = n * L := by
  have h0 : 0 < k := Fin.pos j
  have hall : ∀ d (hd : d < k), occ m π f L ⟨d, hd⟩ = occ m π f L ⟨0, h0⟩ := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hk : 2 ≤ k := by omega
      have hs : succMod (⟨d, by omega⟩ : Fin k) = ⟨d + 1, hd⟩ := by
        apply Fin.ext
        show (if d + 1 = k then 0 else d + 1) = d + 1
        rw [if_neg (by omega)]
      rw [← hs, occurrence_balance hk hf hL, ih (by omega)]
  have hconst : ∀ v : Fin k, occ m π f L v = occ m π f L j :=
    fun v => (hall v.val v.isLt).trans (hall j.val j.isLt).symm
  have htot : ∑ v : Fin k, occ m π f L v = n * L := by
    unfold occ
    rw [sum_comm]
    simp
  have hsum : ∑ v : Fin k, occ m π f L v = k * occ m π f L j := by
    simp only [hconst, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hsum, htot]

theorem homomesy_raw (hf : IsSur m f) {L : ℕ} (hL : (whirl m π)^[L] f = f) (j : Fin k) :
    k * ∑ r ∈ range L, eta j ((whirl m π)^[r] f) = n * L := by
  rw [← occ_eq_sum_eta]
  exact homomesy_readVal hf hL j

end Orbit

/-! ## Main results -/

/-- Conjecture 2.11 for every whirling order `π`: if `w_π^L f = f` (for instance `L` the orbit
length), then `k · Σ_{r<L} η_j(w_π^r f) = n · L`. -/
theorem joseph_propp_roby_conjecture_2_11_general (m : ℕ) (π : Equiv.Perm (Fin n))
    (f : Sur m n k) (L : ℕ) (hL : (whirlSur m π)^[L] f = f) (j : Fin k) :
    k * ∑ r ∈ range L, eta j ((whirlSur m π)^[r] f).1 = n * L := by
  simp only [whirlSur_iterate]
  have hL' := congrArg Subtype.val hL
  rw [whirlSur_iterate] at hL'
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [eta]
  · have : NeZero n := ⟨by omega⟩
    exact homomesy_raw f.2 hL' j

/-- Every `w_π`-orbit has positive length and the average of `η_j` over it is `n / k`. -/
theorem joseph_propp_roby_conjecture_2_11_orbit (m : ℕ) (π : Equiv.Perm (Fin n))
    (f : Sur m n k) (j : Fin k) :
    0 < minimalPeriod (whirlSur m π) f ∧
      (∑ r ∈ range (minimalPeriod (whirlSur m π) f), (eta j ((whirlSur m π)^[r] f).1 : ℚ)) /
        (minimalPeriod (whirlSur m π) f : ℚ) = (n : ℚ) / k := by
  have hpos : 0 < minimalPeriod (whirlSur m π) f :=
    minimalPeriod_pos_of_mem_periodicPts ((whirl_bijective m π).injective.mem_periodicPts f)
  refine ⟨hpos, ?_⟩
  have h := joseph_propp_roby_conjecture_2_11_general m π f _ iterate_minimalPeriod j
  have hk : (0 : ℚ) < k := by exact_mod_cast Fin.pos j
  have hL : (0 : ℚ) < minimalPeriod (whirlSur m π) f := by exact_mod_cast hpos
  rw [div_eq_div_iff hL.ne' hk.ne']
  have h' : (∑ r ∈ range (minimalPeriod (whirlSur m π) f), eta j ((whirlSur m π)^[r] f).1) * k =
      n * minimalPeriod (whirlSur m π) f := by
    rw [mul_comm]
    exact h
  exact_mod_cast h'

/-- **Joseph–Propp–Roby Conjecture 2.11.** Under the left-to-right whirling `w` on `Sur_m(n,k)`,
`η_j` is `n/k`-mesic for every `j ∈ [k]`: its average over every orbit is `n / k`. -/
theorem joseph_propp_roby_conjecture_2_11 (m : ℕ) (f : Sur m n k) (j : Fin k) :
    0 < minimalPeriod (whirlStd m) f ∧
      (∑ r ∈ range (minimalPeriod (whirlStd m) f), (eta j ((whirlStd m)^[r] f).1 : ℚ)) /
        (minimalPeriod (whirlStd m) f : ℚ) = (n : ℚ) / k :=
  joseph_propp_roby_conjecture_2_11_orbit m (Equiv.refl _) f j

/-- Every orbit length is a multiple of `k / gcd(n, k)`. -/
theorem orbit_length_dvd (hk : 0 < k) (m : ℕ) (π : Equiv.Perm (Fin n)) (f : Sur m n k) :
    k / Nat.gcd n k ∣ minimalPeriod (whirlSur m π) f := by
  have h := joseph_propp_roby_conjecture_2_11_general m π f _ iterate_minimalPeriod ⟨0, hk⟩
  have hg : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_left n hk
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  rw [Nat.gcd_comm]
  apply hcop.dvd_of_dvd_mul_left
  refine ⟨∑ r ∈ range (minimalPeriod (whirlSur m π) f), eta ⟨0, hk⟩ ((whirlSur m π)^[r] f).1,
    Nat.eq_of_mul_eq_mul_right hg ?_⟩
  calc n / Nat.gcd k n * minimalPeriod (whirlSur m π) f * Nat.gcd k n
      = n / Nat.gcd k n * Nat.gcd k n * minimalPeriod (whirlSur m π) f := by ring
    _ = n * minimalPeriod (whirlSur m π) f := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_right k n)]
    _ = k * ∑ r ∈ range (minimalPeriod (whirlSur m π) f),
          eta ⟨0, hk⟩ ((whirlSur m π)^[r] f).1 := h.symm
    _ = k / Nat.gcd k n * Nat.gcd k n * ∑ r ∈ range (minimalPeriod (whirlSur m π) f),
          eta ⟨0, hk⟩ ((whirlSur m π)^[r] f).1 := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left k n)]
    _ = k / Nat.gcd k n * (∑ r ∈ range (minimalPeriod (whirlSur m π) f),
          eta ⟨0, hk⟩ ((whirlSur m π)^[r] f).1) * Nat.gcd k n := by ring

end JosephProppRoby
