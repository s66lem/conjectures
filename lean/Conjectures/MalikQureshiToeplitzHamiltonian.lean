import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Malik–Qureshi Conjecture 5.1: Hamiltonicity of `T_n⟨1, 3, 7; t⟩`

S. Malik and A. M. Qureshi, *Hamiltonicity in directed Toeplitz graphs with s₁ = 1 and s₂ = 3*,
Discrete Math. Lett. 16 (2025) 35–42, DOI 10.47443/dml.2025.109.

Vertices are `0, …, n-1` (the paper's `1, …, n` shifted by one); arcs are `v → v+1, v+3, v+7`
and `v → v-t`.

Proof architecture:
* `IsHCF N s`: the successor function `s` traces one cycle through `{0, …, N-1}`;
  `isHamiltonian_of_hcf` turns it into the `Fin n ≃ Fin n` specification.
* `subdiv_hcf`: if every old arc becomes a path of the new successor and every new vertex lies on
  such a path, the new successor is again one cycle. Both the subdivision lift `lift` and the
  paper's Remark 2.1 extension `extA` are instances.
* Certificates are checked by `Cert.ok` (a `Bool` evaluated by the kernel); words are stored as
  base-10 numerals whose digits are the steps (`0` = backward arc).
* `coverage` reduces every target `(t, d)` with `t > T` to a finite window.
-/

namespace MalikQureshiToeplitzHamiltonian

/-! ## Specification -/

/-- Arc of `T_n⟨1, 3, 7; t⟩` on `0`-indexed vertices. -/
def ToeplitzArc (n t : ℕ) (u v : Fin n) : Prop :=
  v.val = u.val + 1 ∨ v.val = u.val + 3 ∨ v.val = u.val + 7 ∨ u.val = v.val + t

/-- `T_n⟨1, 3, 7; t⟩` has a directed Hamiltonian cycle `cyc 0 → cyc 1 → ⋯ → cyc (n-1) → cyc 0`. -/
def IsHamiltonian (n t : ℕ) : Prop :=
  ∃ cyc : Fin n ≃ Fin n, ∀ i : Fin n, ToeplitzArc n t (cyc i) (cyc (finRotate n i))

/-! ## Successor-function cycles -/

/-- The orbit of `0` under `s` is a cycle covering exactly `{0, …, N-1}`. -/
def IsHCF (N : ℕ) (s : ℕ → ℕ) : Prop :=
  0 < N ∧ (∀ v, v < N → s v < N) ∧ (∃ L, 0 < L ∧ s^[L] 0 = 0) ∧ (∀ v, v < N → ∃ k, s^[k] 0 = v)

abbrev ArcT (t v y : ℕ) : Prop := y = v + 1 ∨ y = v + 3 ∨ y = v + 7 ∨ v = y + t

theorem iterate_lt {N : ℕ} {s : ℕ → ℕ} (h : ∀ v, v < N → s v < N) {x : ℕ} (hx : x < N) :
    ∀ k, s^[k] x < N
  | 0 => hx
  | k + 1 => by rw [Function.iterate_succ_apply']; exact h _ (iterate_lt h hx k)

theorem isHamiltonian_of_hcf {N t : ℕ} {s : ℕ → ℕ} (hs : IsHCF N s)
    (harc : ∀ v, v < N → ArcT t v (s v)) : IsHamiltonian N t := by
  obtain ⟨hN, hmap, ⟨L, hL, hL0⟩, hcov⟩ := hs
  have hper : (0 : ℕ) ∈ Function.periodicPts s := Function.mk_mem_periodicPts hL hL0
  have hp0 : 0 < Function.minimalPeriod s 0 := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := s) (x := 0)
  have hlt : ∀ k, s^[k] 0 < N := iterate_lt hmap hN
  have himg : (Finset.range (Function.minimalPeriod s 0)).image (fun k => s^[k] 0) ⊆
      Finset.range N := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨k, -, rfl⟩ := hx
    exact hlt k
  have hcard : ((Finset.range (Function.minimalPeriod s 0)).image (fun k => s^[k] 0)).card =
      Function.minimalPeriod s 0 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hinj (by simpa using ha) (by simpa using hb) hab
  have hsup : Finset.range N ⊆
      (Finset.range (Function.minimalPeriod s 0)).image (fun k => s^[k] 0) := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_range] at hv ⊢
    obtain ⟨k, rfl⟩ := hcov v hv
    exact ⟨k % Function.minimalPeriod s 0, Nat.mod_lt _ hp0, Function.iterate_mod_minimalPeriod_eq⟩
  have hpN : Function.minimalPeriod s 0 = N := by
    have h1 := Finset.card_le_card himg
    have h2 := Finset.card_le_card hsup
    rw [Finset.card_range, hcard] at h1 h2
    omega
  have hinjN : Function.Injective (fun i : Fin N => (⟨s^[i.val] 0, hlt _⟩ : Fin N)) := by
    intro a b hab
    simp only [Fin.mk.injEq] at hab
    exact Fin.ext (hinj (by simp [hpN]) (by simp [hpN]) hab)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinjN), fun i => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hper' : s^[M + 1] 0 = 0 := by rw [← hpN]; exact Function.iterate_minimalPeriod
  simp only [ToeplitzArc, Equiv.ofBijective_apply]
  rw [coe_finRotate]
  split_ifs with hi
  · have h := harc (s^[i.val] 0) (hlt _)
    have hs : s (s^[i.val] 0) = 0 := by
      rw [← Function.iterate_succ_apply' s i.val, hi, Fin.val_last, hper']
    rw [hs] at h
    simpa [ArcT] using h
  · have h := harc (s^[i.val] 0) (hlt _)
    rwa [← Function.iterate_succ_apply' s i.val] at h

/-- Subdivision principle: each old arc `x → s x` becomes an `s'`-path from `rel x` to
`rel (s x)`, and every new vertex lies on one of these paths. -/
theorem subdiv_hcf {N N' : ℕ} {s s' rel : ℕ → ℕ} (hs : IsHCF N s) (hN' : 0 < N')
    (h0 : rel 0 = 0) (hmap : ∀ v, v < N' → s' v < N')
    (hstep : ∀ x, x < N → ∃ l, 0 < l ∧ s'^[l] (rel x) = rel (s x))
    (hcov : ∀ u, u < N' → ∃ x, x < N ∧ ∃ m, s'^[m] (rel x) = u) : IsHCF N' s' := by
  obtain ⟨hN, hm, ⟨L, hL, hL0⟩, hc⟩ := hs
  have key : ∀ k, ∃ m, k ≤ m ∧ s'^[m] 0 = rel (s^[k] 0) := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, by simp [h0]⟩
    | succ k ih =>
      obtain ⟨m, hkm, hm'⟩ := ih
      obtain ⟨l, hl, hl'⟩ := hstep _ (iterate_lt hm hN k)
      refine ⟨l + m, by omega, ?_⟩
      rw [Function.iterate_add_apply, hm', hl', Function.iterate_succ_apply']
  refine ⟨hN', hmap, ?_, ?_⟩
  · obtain ⟨m, hLm, hm'⟩ := key L
    exact ⟨m, by omega, by rw [hm', hL0, h0]⟩
  · intro u hu
    obtain ⟨x, hx, m, hm'⟩ := hcov u hu
    obtain ⟨k, rfl⟩ := hc x hx
    obtain ⟨m', -, hm''⟩ := key k
    exact ⟨m + m', by rw [Function.iterate_add_apply, hm'', hm']⟩

/-! ## The subdivision lift -/

/-- Relabelling after inserting `S` vertices just after vertex `c`. -/
def rel (c S x : ℕ) : ℕ := if x ≤ c then x else x + S

/-- Insert the forward block `w` after vertex `c`: old vertices keep their steps, block vertex
`c + 1 + q` steps by `w[q]`, and arcs crossing the cut are routed through the block. -/
def lift (s : ℕ → ℕ) (c : ℕ) (w : List ℕ) (v : ℕ) : ℕ :=
  if v ≤ c then s v
  else if v ≤ c + w.length then v + w.getD (v - c - 1) 0
  else rel c w.length (s (v - w.length))

theorem lift_low {s : ℕ → ℕ} {c : ℕ} {w : List ℕ} {v : ℕ} (h : v ≤ c) : lift s c w v = s v := by
  unfold lift; rw [if_pos h]

theorem lift_mid {s : ℕ → ℕ} {c : ℕ} {w : List ℕ} {v : ℕ} (h1 : c < v) (h2 : v ≤ c + w.length) :
    lift s c w v = v + w.getD (v - c - 1) 0 := by
  unfold lift; rw [if_neg (by omega), if_pos h2]

theorem lift_high {s : ℕ → ℕ} {c : ℕ} {w : List ℕ} {v : ℕ} (h : c < v) :
    lift s c w (v + w.length) = rel c w.length (s v) := by
  unfold lift; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

/-- Steps from offset `r` of the window `c - 6, …, c + S`: `p` gives the 7 steps before the cut. -/
def loc (p : ℕ → ℕ) (w : List ℕ) (r : ℕ) : ℕ :=
  if r ≤ 6 then r + p r else r + w.getD (r - 7) 0

/-- Iterate `f` from `x` while the current point is `≤ B`, recording visited points. -/
def walk (f : ℕ → ℕ) (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x => if x ≤ B then x :: walk f B k (f x) else [x]

theorem mem_walk {f : ℕ → ℕ} {B : ℕ} :
    ∀ {k x y : ℕ}, y ∈ walk f B k x → ∃ m, f^[m] x = y ∧ ∀ j, j < m → f^[j] x ≤ B
  | 0, x, y, h => by
    simp only [walk, List.mem_singleton] at h
    exact ⟨0, h.symm, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, x, y, h => by
    unfold walk at h
    split_ifs at h with hx
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨0, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · obtain ⟨m, hm, hj⟩ := mem_walk h
        refine ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm, fun j hj' => ?_⟩
        cases j with
        | zero => simpa using hx
        | succ j => rw [Function.iterate_succ_apply]; exact hj j (by omega)
    · simp only [List.mem_singleton] at h
      exact ⟨0, h.symm, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- Local hypothesis of the lift: block steps are `1, 3, 7`; each arc crossing the cut walks
through the block and leaves it exactly `S` further on; these walks cover the block. -/
abbrev LocOK (p : ℕ → ℕ) (w : List ℕ) : Prop :=
  (∀ q, q < w.length → w.getD q 0 = 1 ∨ w.getD q 0 = 3 ∨ w.getD q 0 = 7) ∧
  (∀ r, r < 7 → 6 < r + p r →
    r + p r + w.length ∈ walk (loc p w) (6 + w.length) (w.length + 8) r) ∧
  (∀ q, q < w.length → ∃ r, r < 7 ∧ 6 < r + p r ∧
    7 + q ∈ walk (loc p w) (6 + w.length) (w.length + 8) r)

/-- The 7 vertices `c - 6, …, c` step forward by `p 0, …, p 6`. -/
def localAt (s : ℕ → ℕ) (c : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ r, r < 7 → s (c - 6 + r) = c - 6 + r + p r

theorem loc_step {s : ℕ → ℕ} {c : ℕ} {p : ℕ → ℕ} {w : List ℕ} {y : ℕ} (hc : 6 ≤ c)
    (hl : localAt s c p) (hy : y ≤ 6 + w.length) :
    lift s c w (c - 6 + y) = c - 6 + loc p w y := by
  unfold loc
  by_cases h6 : y ≤ 6
  · rw [if_pos h6, lift_low (by omega), hl y (by omega)]
    omega
  · rw [if_neg h6, lift_mid (by omega) (by omega),
      show c - 6 + y - c - 1 = y - 7 by omega]
    omega

theorem loc_iter {s : ℕ → ℕ} {c : ℕ} {p : ℕ → ℕ} {w : List ℕ} (hc : 6 ≤ c)
    (hl : localAt s c p) :
    ∀ m r, (∀ j, j < m → (loc p w)^[j] r ≤ 6 + w.length) →
      (lift s c w)^[m] (c - 6 + r) = c - 6 + (loc p w)^[m] r
  | 0, _, _ => rfl
  | m + 1, r, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      loc_iter hc hl m r (fun j hj => h j (by omega))]
    exact loc_step hc hl (h m (by omega))

theorem lift_hcf {N : ℕ} {s : ℕ → ℕ} {c : ℕ} {p : ℕ → ℕ} {w : List ℕ}
    (hs : IsHCF N s) (h7 : ∀ v, v < N → s v ≤ v + 7) (hc : 6 ≤ c) (hcN : c + 8 ≤ N)
    (hl : localAt s c p) (hok : LocOK p w) : IsHCF (N + w.length) (lift s c w) := by
  obtain ⟨hw, hexit, hblock⟩ := hok
  have hmapN := hs.2.1
  refine subdiv_hcf (rel := rel c w.length) hs (by omega) (by simp [rel]) ?_ ?_ ?_
  · intro v hv
    by_cases h1 : v ≤ c
    · rw [lift_low h1]; have := hmapN v (by omega); omega
    by_cases h2 : v ≤ c + w.length
    · rw [lift_mid (by omega) h2]
      have := hw (v - c - 1) (by omega); omega
    · obtain ⟨u, rfl⟩ : ∃ u, v = u + w.length := ⟨v - w.length, by omega⟩
      rw [lift_high (by omega)]
      have := hmapN u (by omega)
      unfold rel; split_ifs <;> omega
  · intro x hx
    by_cases h1 : x ≤ c
    · by_cases h2 : s x ≤ c
      · refine ⟨1, one_pos, ?_⟩
        rw [Function.iterate_one]
        unfold rel; rw [if_pos h1, if_pos h2, lift_low h1]
      · have hx6 : c - 6 ≤ x := by have := h7 x hx; omega
        have hxr : x = c - 6 + (x - (c - 6)) := by omega
        have hsx := hl (x - (c - 6)) (by omega)
        rw [← hxr] at hsx
        have hcross : 6 < x - (c - 6) + p (x - (c - 6)) := by omega
        obtain ⟨m, hm, hj⟩ := mem_walk (hexit (x - (c - 6)) (by omega) hcross)
        have hit := loc_iter (w := w) hc hl m (x - (c - 6)) hj
        rw [hm, ← hxr] at hit
        refine ⟨m, ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos m with rfl | hpos
          · simp only [Function.iterate_zero, id_eq] at hm; omega
          · exact hpos
        · unfold rel; rw [if_pos h1, if_neg h2, hit]; omega
    · refine ⟨1, one_pos, ?_⟩
      unfold rel; rw [if_neg h1, Function.iterate_one, lift_high (by omega)]; rfl
  · intro u hu
    by_cases h1 : u ≤ c
    · exact ⟨u, by omega, 0, by unfold rel; rw [if_pos h1]; rfl⟩
    by_cases h2 : u ≤ c + w.length
    · obtain ⟨r, hr7, hcr, hmem⟩ := hblock (u - c - 1) (by omega)
      obtain ⟨m, hm, hj⟩ := mem_walk hmem
      refine ⟨c - 6 + r, by omega, m, ?_⟩
      rw [show rel c w.length (c - 6 + r) = c - 6 + r by unfold rel; rw [if_pos (by omega)],
        loc_iter hc hl m r hj, hm]
      omega
    · refine ⟨u - w.length, by omega, 0, ?_⟩
      rw [Function.iterate_zero_apply]; unfold rel; rw [if_neg (by omega)]; omega

abbrev Fwd (v y : ℕ) : Prop := y = v + 1 ∨ y = v + 3 ∨ y = v + 7

theorem lift_arcs {N : ℕ} {s : ℕ → ℕ} {c : ℕ} {p : ℕ → ℕ} {w : List ℕ} (hcN : c < N)
    (hok : LocOK p w) (harc : ∀ v, v < N → Fwd v (s v) ∨ s v ≤ v) :
    ∀ v', v' < N + w.length → Fwd v' (lift s c w v') ∨
      ∃ v, v < N ∧ s v ≤ v ∧ v' = rel c w.length v ∧ lift s c w v' = rel c w.length (s v) := by
  intro v' hv'
  by_cases h1 : v' ≤ c
  · rw [lift_low h1]
    rcases harc v' (by omega) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨v', by omega, h, by unfold rel; rw [if_pos h1],
        by unfold rel; rw [if_pos (by omega)]⟩
  by_cases h2 : v' ≤ c + w.length
  · left; rw [lift_mid (by omega) h2]
    have := hok.1 (v' - c - 1) (by omega); omega
  · obtain ⟨v, rfl⟩ : ∃ v, v' = v + w.length := ⟨v' - w.length, by omega⟩
    rw [lift_high (by omega)]
    rcases harc v (by omega) with h | h
    · left; unfold rel; rw [if_neg (by omega)]; omega
    · exact Or.inr ⟨v, by omega, h, by unfold rel; rw [if_neg (by omega)], rfl⟩

abbrev Cross (c u v : ℕ) : Prop := u ≤ c ∧ c < v

theorem cross_rel (c S x u v : ℕ) :
    Cross (rel c S x) (rel c S u) (rel c S v) ↔ Cross x u v := by
  unfold Cross rel
  split_ifs <;> omega

theorem localAt_low {s : ℕ → ℕ} {c x : ℕ} {w : List ℕ} {p : ℕ → ℕ} (hx6 : 6 ≤ x) (hx : x ≤ c)
    (h : localAt s x p) : localAt (lift s c w) x p := by
  intro r hr; rw [lift_low (by omega)]; exact h r hr

theorem localAt_high {s : ℕ → ℕ} {c x : ℕ} {w : List ℕ} {p : ℕ → ℕ} (hx : c + 7 ≤ x)
    (h : localAt s x p) : localAt (lift s c w) (x + w.length) p := by
  intro r hr
  rw [show x + w.length - 6 + r = (x - 6 + r) + w.length by omega, lift_high (by omega), h r hr]
  unfold rel; rw [if_neg (by omega)]; omega

theorem top_lift {s : ℕ → ℕ} {c N : ℕ} {w : List ℕ} (hcN : c + 8 ≤ N) (ht : s (N - 3) = N - 2) :
    lift s c w (N + w.length - 3) = N + w.length - 2 := by
  rw [show N + w.length - 3 = (N - 3) + w.length by omega, lift_high (by omega), ht]
  unfold rel; rw [if_neg (by omega)]; omega

/-! ## Invariant of a certificate under its lifts -/

/-- State of a lifted certificate: one cycle, forward arcs or backward arcs of length `t`
crossing the M-cut and exactly one D-cut, local data at the cuts, and optionally the top arc. -/
structure Inv (hM hD tp : Bool) (pM p1 p2 : ℕ → ℕ) (N t cM c1 c2 : ℕ) (s : ℕ → ℕ) : Prop where
  hc : IsHCF N s
  arcs : ∀ v, v < N → Fwd v (s v) ∨ (s v + t = v ∧ (hM = true → Cross cM (s v) v) ∧
    (hD = true → (Cross c1 (s v) v ↔ ¬ Cross c2 (s v) v)))
  locM : hM = true → localAt s cM pM ∧ 6 ≤ cM ∧ cM + 8 ≤ N
  locD : hD = true → localAt s c1 p1 ∧ localAt s c2 p2 ∧ 6 ≤ c1 ∧ c1 + 7 ≤ c2 ∧ c2 + 8 ≤ N
  sep : hM = true → hD = true → c1 + 7 ≤ cM ∧ cM + 7 ≤ c2
  top : tp = true → 3 ≤ N ∧ s (N - 3) = N - 2

section Steps

variable {hM hD tp : Bool} {pM p1 p2 : ℕ → ℕ} {N t cM c1 c2 : ℕ} {s : ℕ → ℕ}

theorem Inv.harc (I : Inv hM hD tp pM p1 p2 N t cM c1 c2 s) :
    ∀ v, v < N → Fwd v (s v) ∨ s v ≤ v :=
  fun v hv => (I.arcs v hv).imp_right (fun h => by omega)

theorem Inv.h7 (I : Inv hM hD tp pM p1 p2 N t cM c1 c2 s) : ∀ v, v < N → s v ≤ v + 7 := by
  intro v hv
  rcases I.harc v hv with h | h <;> omega

theorem harc_lift {s : ℕ → ℕ} {N c : ℕ} {p : ℕ → ℕ} {w : List ℕ} (hcN : c < N) (hok : LocOK p w)
    (harc : ∀ v, v < N → Fwd v (s v) ∨ s v ≤ v) :
    ∀ v, v < N + w.length → Fwd v (lift s c w v) ∨ lift s c w v ≤ v := by
  intro v hv
  rcases lift_arcs hcN hok harc v hv with h | ⟨u, hu, hle, rfl, he⟩
  · exact Or.inl h
  · right; rw [he]; unfold rel; split_ifs <;> omega

theorem Inv.stepM {wM : List ℕ} (I : Inv hM hD tp pM p1 p2 N t cM c1 c2 s) (hm : hM = true)
    (hok : LocOK pM wM) :
    Inv hM hD tp pM p1 p2 (N + wM.length) (t + wM.length) cM c1 (c2 + wM.length)
      (lift s cM wM) := by
  obtain ⟨hlM, hcM6, hcMN⟩ := I.locM hm
  refine ⟨lift_hcf I.hc I.h7 hcM6 hcMN hlM hok, ?_, ?_, ?_, ?_, ?_⟩
  · intro v' hv'
    rcases lift_arcs (N := N) (c := cM) (by omega) hok I.harc v' hv' with h | ⟨v, hv, hle, rfl, hs'⟩
    · exact Or.inl h
    right
    rcases I.arcs v hv with hf | ⟨hlen, hX, hY⟩
    · exfalso; omega
    rw [hs']
    have hc := hX hm
    refine ⟨?_, fun _ => ?_, fun hd => ?_⟩
    · unfold rel; rw [if_pos hc.1, if_neg (by omega)]; omega
    · have e := cross_rel cM wM.length cM (s v) v
      rw [show rel cM wM.length cM = cM by unfold rel; rw [if_pos le_rfl]] at e
      exact e.2 hc
    · obtain ⟨hs1, hs2⟩ := I.sep hm hd
      have e1 := cross_rel cM wM.length c1 (s v) v
      have e2 := cross_rel cM wM.length c2 (s v) v
      rw [show rel cM wM.length c1 = c1 by unfold rel; rw [if_pos (by omega)]] at e1
      rw [show rel cM wM.length c2 = c2 + wM.length by unfold rel; rw [if_neg (by omega)]] at e2
      rw [e1, e2]; exact hY hd
  · intro _; exact ⟨fun r hr => by rw [lift_low (by omega)]; exact hlM r hr, hcM6, by omega⟩
  · intro hd
    obtain ⟨hl1, hl2, h16, h12, h2N⟩ := I.locD hd
    obtain ⟨hs1, hs2⟩ := I.sep hm hd
    exact ⟨localAt_low h16 (by omega) hl1, localAt_high (by omega) hl2, h16, by omega, by omega⟩
  · intro _ hd
    obtain ⟨hs1, hs2⟩ := I.sep hm hd
    exact ⟨hs1, by omega⟩
  · intro htp
    obtain ⟨h3, ht⟩ := I.top htp
    exact ⟨by omega, top_lift hcMN ht⟩

theorem Inv.stepD {w1 w2 : List ℕ} (I : Inv hM hD tp pM p1 p2 N t cM c1 c2 s) (hd : hD = true)
    (hok1 : LocOK p1 w1) (hok2 : LocOK p2 w2) (hlen : w2.length = w1.length) :
    Inv hM hD tp pM p1 p2 (N + w2.length + w1.length) (t + w1.length) (cM + w1.length) c1
      (c2 + w1.length) (lift (lift s c2 w2) c1 w1) := by
  obtain ⟨hl1, hl2, h16, h12, h2N⟩ := I.locD hd
  have hc1 := lift_hcf I.hc I.h7 (by omega) h2N hl2 hok2
  have harc1 := harc_lift (N := N) (c := c2) (by omega) hok2 I.harc
  have h71 : ∀ v, v < N + w2.length → lift s c2 w2 v ≤ v + 7 := by
    intro v hv; rcases harc1 v hv with h | h <;> omega
  have hl1' : localAt (lift s c2 w2) c1 p1 := localAt_low h16 (by omega) hl1
  refine ⟨lift_hcf hc1 h71 h16 (by omega) hl1' hok1, ?_, ?_, ?_, ?_, ?_⟩
  · intro v' hv'
    rcases lift_arcs (N := N + w2.length) (c := c1) (by omega) hok1 harc1 v' hv' with h | ⟨v1, hv1, hle1, rfl, he1⟩
    · exact Or.inl h
    rcases lift_arcs (N := N) (c := c2) (by omega) hok2 I.harc v1 hv1 with hf | ⟨v, hv, hle, rfl, he⟩
    · exfalso; omega
    rcases I.arcs v hv with hf | ⟨hlen, hX, hY⟩
    · exfalso; omega
    right
    rw [he1, he]
    have hY' := hY hd
    refine ⟨?_, fun hm => ?_, fun _ => ?_⟩
    · have key : (s v ≤ c1 ∧ c1 < v ∧ (c2 < s v ∨ v ≤ c2)) ∨
          ((c1 < s v ∨ v ≤ c1) ∧ s v ≤ c2 ∧ c2 < v) := by
        by_cases h2 : s v ≤ c2 ∧ c2 < v
        · right
          have h1 : ¬(s v ≤ c1 ∧ c1 < v) := mt hY'.1 (not_not.2 h2)
          omega
        · left
          have h1 : s v ≤ c1 ∧ c1 < v := hY'.2 h2
          omega
      unfold rel; split_ifs <;> omega
    · obtain ⟨hs1, hs2⟩ := I.sep hm hd
      have e := cross_rel c2 w2.length cM (s v) v
      have e' := cross_rel c1 w1.length (rel c2 w2.length cM) (rel c2 w2.length (s v))
        (rel c2 w2.length v)
      rw [show rel c2 w2.length cM = cM by unfold rel; rw [if_pos (by omega)]] at e e'
      rw [show rel c1 w1.length cM = cM + w1.length by unfold rel; rw [if_neg (by omega)]] at e'
      exact e'.2 (e.2 (hX hm))
    · have a1 := cross_rel c2 w2.length c1 (s v) v
      have b1 := cross_rel c1 w1.length (rel c2 w2.length c1) (rel c2 w2.length (s v))
        (rel c2 w2.length v)
      have a2 := cross_rel c2 w2.length c2 (s v) v
      have b2 := cross_rel c1 w1.length (rel c2 w2.length c2) (rel c2 w2.length (s v))
        (rel c2 w2.length v)
      rw [show rel c2 w2.length c1 = c1 by unfold rel; rw [if_pos (by omega)]] at a1 b1
      rw [show rel c1 w1.length c1 = c1 by unfold rel; rw [if_pos le_rfl]] at b1
      rw [show rel c2 w2.length c2 = c2 by unfold rel; rw [if_pos le_rfl]] at a2 b2
      rw [show rel c1 w1.length c2 = c2 + w1.length by unfold rel; rw [if_neg (by omega)]] at b2
      rw [b1, b2, a1, a2]; exact hY'
  · intro hm
    obtain ⟨hlM, hcM6, hcMN⟩ := I.locM hm
    obtain ⟨hs1, hs2⟩ := I.sep hm hd
    exact ⟨localAt_high (by omega) (localAt_low hcM6 (by omega) hlM), by omega, by omega⟩
  · intro _
    exact ⟨localAt_low h16 le_rfl hl1', localAt_high h12 (localAt_low (by omega) le_rfl hl2),
      h16, by omega, by omega⟩
  · intro hm _
    obtain ⟨hs1, hs2⟩ := I.sep hm hd
    exact ⟨by omega, by omega⟩
  · intro htp
    obtain ⟨h3, ht⟩ := I.top htp
    refine ⟨by omega, ?_⟩
    have ht1 := top_lift (w := w2) h2N ht
    exact top_lift (by omega) ht1

end Steps

/-- `N`-vertex Hamiltonian cycle of `T_N⟨1,3,7;t⟩` as a successor function; if `tp`, it uses
the arc `N-3 → N-2` (the paper's `(n-2, n-1)`). -/
def HasHC (N t : ℕ) (tp : Bool) : Prop :=
  ∃ s, IsHCF N s ∧ (∀ v, v < N → ArcT t v (s v)) ∧ (tp = true → 3 ≤ N ∧ s (N - 3) = N - 2)

theorem Inv.hasHC {hM hD tp : Bool} {pM p1 p2 : ℕ → ℕ} {N t cM c1 c2 : ℕ} {s : ℕ → ℕ}
    (I : Inv hM hD tp pM p1 p2 N t cM c1 c2 s) : HasHC N t tp :=
  ⟨s, I.hc, fun v hv => by rcases I.arcs v hv with h | ⟨h, -⟩ <;> omega, I.top⟩

theorem iterM {hM hD tp : Bool} {pM p1 p2 : ℕ → ℕ} {N t cM c1 c2 : ℕ} {wM : List ℕ}
    (hm : hM = true) (hok : LocOK pM wM) (h : ∃ s, Inv hM hD tp pM p1 p2 N t cM c1 c2 s) :
    ∀ i, ∃ s, Inv hM hD tp pM p1 p2 (N + wM.length * i) (t + wM.length * i) cM c1
      (c2 + wM.length * i) s
  | 0 => by simpa using h
  | i + 1 => by
    obtain ⟨s, I⟩ := iterM hm hok h i
    have := I.stepM hm hok
    simp only [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨_, this⟩

theorem iterD {hM hD tp : Bool} {pM p1 p2 : ℕ → ℕ} {N t cM c1 c2 : ℕ} {w1 w2 : List ℕ}
    (hd : hD = true) (hok1 : LocOK p1 w1) (hok2 : LocOK p2 w2) (hlen : w2.length = w1.length)
    (h : ∃ s, Inv hM hD tp pM p1 p2 N t cM c1 c2 s) :
    ∀ j, ∃ s, Inv hM hD tp pM p1 p2 (N + (w1.length + w1.length) * j) (t + w1.length * j)
      (cM + w1.length * j) c1 (c2 + w1.length * j) s
  | 0 => by simpa using h
  | j + 1 => by
    obtain ⟨s, I⟩ := iterD hd hok1 hok2 hlen h j
    have := I.stepD hd hok1 hok2 hlen
    rw [hlen] at this
    simp only [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨_, this⟩

/-! ## Certificates -/

/-- A base Hamiltonian cycle at `(t, n)` with optional M-lift `(cM, wM)`, D-lift
`(c1, w1), (c2, w2)` and top-arc flag. `W` lists the steps of vertices `0, …, n-1` as decimal
digits, most significant first, with `0` for the backward arc. -/
structure Cert where
  t : ℕ
  n : ℕ
  W : ℕ
  cM : ℕ
  wM : List ℕ
  c1 : ℕ
  w1 : List ℕ
  c2 : ℕ
  w2 : List ℕ
  tp : Bool

def digit (n W v : ℕ) : ℕ := W / 10 ^ (n - 1 - v) % 10

def succW (t n W v : ℕ) : ℕ := if digit n W v = 0 then v - t else v + digit n W v

namespace Cert

def s (C : Cert) : ℕ → ℕ := succW C.t C.n C.W
def hM (C : Cert) : Bool := !C.wM.isEmpty
def hD (C : Cert) : Bool := !C.w1.isEmpty
def a (C : Cert) : ℕ := C.wM.length
def b (C : Cert) : ℕ := C.w1.length
def d (C : Cert) : ℕ := C.n - C.t
def pM (C : Cert) (r : ℕ) : ℕ := digit C.n C.W (C.cM - 6 + r)
def p1 (C : Cert) (r : ℕ) : ℕ := digit C.n C.W (C.c1 - 6 + r)
def p2 (C : Cert) (r : ℕ) : ℕ := digit C.n C.W (C.c2 - 6 + r)

abbrev arcOK (C : Cert) (v : ℕ) : Prop :=
  Fwd v (C.s v) ∨ (C.s v + C.t = v ∧ (C.hM = true → Cross C.cM (C.s v) v) ∧
    (C.hD = true → (Cross C.c1 (C.s v) v ↔ ¬ Cross C.c2 (C.s v) v)))

abbrev fwdWin (C : Cert) (c : ℕ) : Prop := ∀ r, r < 7 → digit C.n C.W (c - 6 + r) ≠ 0

/-- Everything `Cert.ok` checks besides the single-cycle property. -/
abbrev prop (C : Cert) : Prop :=
  0 < C.t ∧ C.t < C.n ∧ (∀ v, v < C.n → C.arcOK v) ∧
  (C.hM = true → 6 ≤ C.cM ∧ C.cM + 8 ≤ C.n ∧ C.fwdWin C.cM ∧ LocOK C.pM C.wM) ∧
  (C.hD = true → 6 ≤ C.c1 ∧ C.c1 + 7 ≤ C.c2 ∧ C.c2 + 8 ≤ C.n ∧ C.w2.length = C.w1.length ∧
    C.fwdWin C.c1 ∧ C.fwdWin C.c2 ∧ LocOK C.p1 C.w1 ∧ LocOK C.p2 C.w2) ∧
  (C.hM = true → C.hD = true → C.c1 + 7 ≤ C.cM ∧ C.cM + 7 ≤ C.c2) ∧
  (C.tp = true → 3 ≤ C.n ∧ C.s (C.n - 3) = C.n - 2)

end Cert

/-- Orbit of `v` for `k` steps; the second component accumulates the visited set as bits. -/
def orbit (s : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, v, m => (v, m)
  | k + 1, v, m => orbit s k (s v) (m ||| 2 ^ v)

theorem orbit_fst (s : ℕ → ℕ) : ∀ k v m, (orbit s k v m).1 = s^[k] v
  | 0, _, _ => rfl
  | k + 1, v, m => by rw [orbit, orbit_fst s k, Function.iterate_succ_apply]

theorem orbit_snd (s : ℕ → ℕ) : ∀ k v m u, (orbit s k v m).2.testBit u = true →
    m.testBit u = true ∨ ∃ i, s^[i] v = u
  | 0, _, _, _, h => Or.inl h
  | k + 1, v, m, u, h => by
    rw [orbit] at h
    rcases orbit_snd s k (s v) _ u h with h | ⟨i, hi⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
      rcases h with h | rfl
      · exact Or.inl h
      · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨i + 1, by rw [Function.iterate_succ_apply]; exact hi⟩

def hcCheck (N : ℕ) (s : ℕ → ℕ) : Bool :=
  decide (0 < N) && (orbit s N 0 0).1 == 0 && (orbit s N 0 0).2 == 2 ^ N - 1 &&
    decide (∀ v, v < N → s v < N)

theorem hcCheck_sound {N : ℕ} {s : ℕ → ℕ} (h : hcCheck N s = true) : IsHCF N s := by
  simp only [hcCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hN, h0⟩, hm⟩, hmap⟩ := h
  refine ⟨hN, hmap, ⟨N, hN, by rw [← orbit_fst s N 0 0, h0]⟩, fun v hv => ?_⟩
  have hb : (orbit s N 0 0).2.testBit v = true := by
    rw [hm, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact hv
  rcases orbit_snd s N 0 0 v hb with h | h
  · simp at h
  · exact h

/-- The certificate check, split into small decidable pieces. -/
def Cert.ok (C : Cert) : Bool :=
  hcCheck C.n C.s && decide (0 < C.t ∧ C.t < C.n) && decide (∀ v, v < C.n → C.arcOK v) &&
  decide (C.hM = true → 6 ≤ C.cM ∧ C.cM + 8 ≤ C.n ∧ C.fwdWin C.cM) &&
  decide (C.hM = true → LocOK C.pM C.wM) &&
  decide (C.hD = true → 6 ≤ C.c1 ∧ C.c1 + 7 ≤ C.c2 ∧ C.c2 + 8 ≤ C.n ∧ C.w2.length = C.w1.length) &&
  decide (C.hD = true → C.fwdWin C.c1 ∧ C.fwdWin C.c2) &&
  decide (C.hD = true → LocOK C.p1 C.w1) && decide (C.hD = true → LocOK C.p2 C.w2) &&
  decide (C.hM = true → C.hD = true → C.c1 + 7 ≤ C.cM ∧ C.cM + 7 ≤ C.c2) &&
  decide (C.tp = true → 3 ≤ C.n ∧ C.s (C.n - 3) = C.n - 2)

theorem Cert.ok_spec {C : Cert} (h : C.ok = true) : hcCheck C.n C.s = true ∧ C.prop := by
  simp only [Cert.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhc, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨hhc, h1.1, h1.2, h2, fun hm => ⟨(h3 hm).1, (h3 hm).2.1, (h3 hm).2.2, h4 hm⟩,
    fun hd => ⟨(h5 hd).1, (h5 hd).2.1, (h5 hd).2.2.1, (h5 hd).2.2.2, (h6 hd).1, (h6 hd).2, h7 hd,
      h8 hd⟩, h9, h10⟩

theorem Cert.inv {C : Cert} (h : C.ok = true) :
    Inv C.hM C.hD C.tp C.pM C.p1 C.p2 C.n C.t C.cM C.c1 C.c2 C.s := by
  obtain ⟨hhc, -, -, harc, hM, hD, hsep, htp⟩ := Cert.ok_spec h
  have hloc : ∀ c, C.fwdWin c → localAt C.s c (fun r => digit C.n C.W (c - 6 + r)) := by
    intro c hc r hr
    simp only [Cert.s, succW]
    rw [if_neg (hc r hr)]
  refine ⟨hcCheck_sound hhc, harc, fun hm => ?_, fun hd => ?_, hsep, htp⟩
  · obtain ⟨h6, hN, hw, -⟩ := hM hm
    exact ⟨hloc _ hw, h6, hN⟩
  · obtain ⟨h6, h12, hN, -, hw1, hw2, -⟩ := hD hd
    exact ⟨hloc _ hw1, hloc _ hw2, h6, h12, hN⟩

/-- Each certificate yields Hamiltonian cycles on its whole cone. -/
theorem Cert.cone {C : Cert} (h : C.ok = true) (i j : ℕ) (hi : i ≠ 0 → C.hM = true)
    (hj : j ≠ 0 → C.hD = true) :
    HasHC (C.n + (C.b + C.b) * j + C.a * i) (C.t + C.b * j + C.a * i) C.tp := by
  have I := Cert.inv h
  obtain ⟨-, -, -, -, hM, hD, -, -⟩ := Cert.ok_spec h
  have hJ : ∃ s, Inv C.hM C.hD C.tp C.pM C.p1 C.p2 (C.n + (C.b + C.b) * j) (C.t + C.b * j)
      (C.cM + C.b * j) C.c1 (C.c2 + C.b * j) s := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨_, by simpa using I⟩
    · obtain ⟨-, -, -, hlen, -, -, hok1, hok2⟩ := hD (hj (by omega))
      exact iterD (hj (by omega)) hok1 hok2 hlen ⟨_, I⟩ j
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · obtain ⟨s, I'⟩ := hJ
    simpa using I'.hasHC
  · obtain ⟨-, -, -, hok⟩ := hM (hi (by omega))
    obtain ⟨s, I'⟩ := iterM (hi (by omega)) hok hJ i
    exact I'.hasHC

/-! ## Certificate data (generated from the strike-123a JSON files) -/

def certs4_0 : List Cert := [
  ⟨16, 22, 3771317333777111000110, 11, [7,1,1,1,7,3,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨16, 24, 333373337337713100011110, 9, [7,3,1,3,7,3,3,3,7,3], 0, [], 0, [], true⟩,
  ⟨16, 28, 7711117313777111000111111110, 15, [7,3,3,3,7,7,7,1,1,1], 0, [], 0, [], true⟩,
  ⟨16, 26, 11377111777111730310011110, 14, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], true⟩,
  ⟨16, 30, 771111377111733300011111111110, 13, [3,3,7,7,7,1,1,1,7,3], 0, [], 0, [], true⟩,
  ⟨16, 32, 77111177111173330001111111111110, 15, [7,7,7,1,1,1,7,3,3,3], 0, [], 0, [], true⟩,
  ⟨18, 26, 13337731713373731303001110, 16, [3,7,3,3,3,7,3,7,3,1], 0, [], 0, [], true⟩,
  ⟨18, 24, 377131777111777111000110, 12, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], true⟩,
  ⟨18, 36, 771111771111337333000111111111111110, 0, [], 12, [3,3,3,7,7,1,1,1,1,3], 27, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨18, 34, 3333731313337373130001111111111110, 15, [1,3,7,3,3,3,7,3,7,3], 0, [], 0, [], true⟩,
  ⟨18, 32, 37711113731377711100011111111110, 17, [7,3,3,3,7,7,7,1,1,1], 0, [], 0, [], true⟩,
  ⟨18, 28, 3333337333733373330001111110, 11, [7,3,1,3,7,3,3,3,7,3], 0, [], 0, [], true⟩,
  ⟨18, 30, 111337711177711173031300111110, 16, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], true⟩,
  ⟨20, 28, 3771117771117337713100011110, 12, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], true⟩,
  ⟨20, 26, 37717113777111777111000110, 13, [7,3,3,3,7,7,7,1,1,1], 0, [], 0, [], true⟩,
  ⟨20, 30, 771111777111773171330001111110, 12, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], true⟩,
  ⟨20, 36, 373171131373137771110001111111111110, 19, [7,3,3,3,7,7,7,1,1,1], 0, [], 0, [], true⟩,
  ⟨20, 38, 33771111771111777111000111111111111110, 0, [], 7, [3,3,3,3,7,7,1,1,1,1], 29, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨20, 40, 7711117711113731713300011111111111111110, 0, [], 12, [3,3,3,7,7,1,1,1,1,3], 29, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨20, 32, 33731313733373377131000111111110, 11, [7,3,7,3,1,3,7,3,3,3], 0, [], 0, [], true⟩]

def certs4_1 : List Cert := [
  ⟨20, 34, 1113131771117373177101130313101110, 13, [3,3,7,7,7,1,1,1,7,3], 0, [], 0, [], true⟩,
  ⟨22, 30, 377111777111777111733300011110, 12, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], true⟩,
  ⟨22, 28, 7313777111777111777111000110, 9, [7,3,3,3,7,7,7,1,1,1], 0, [], 0, [], true⟩,
  ⟨22, 42, 771111771111377111733300011111111111111110, 19, [3,3,7,7,7,1,1,1,7,3], 0, [], 0, [], true⟩,
  ⟨22, 32, 77111177711177711173330001111110, 12, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], true⟩,
  ⟨22, 44, 77111177111177111173330001111111111111111110, 21, [7,7,7,1,1,1,7,3,3,3], 0, [], 0, [], true⟩,
  ⟨22, 34, 3333373171337333777111000111111110, 18, [1,1,1,7,3,3,3,7,7,7], 0, [], 0, [], true⟩,
  ⟨22, 40, 3333377111177111777111000111111111111110, 0, [], 7, [1,1,1,3,3,3,3,7,7,1], 31, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨22, 36, 731313333373337333733300011111111110, 15, [7,3,1,3,7,3,3,3,7,3], 0, [], 0, [], true⟩,
  ⟨22, 38, 31711111317113737313730011711111313100, 19, [7,3,3,3,7,3,7,3,1,3], 0, [], 0, [], true⟩,
  ⟨24, 46, 3333731313333333337373130001111111111111111110, 21, [1,3,7,3,3,3,7,3,7,3], 7, [1,3,3,3,3,3,7,3,1,3], 35, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨24, 30, 337337717113733373337333000110, 16, [3,7,3,1,3,7,3,3,3,7], 0, [], 0, [], true⟩,
  ⟨24, 36, 333333377131777111777111000111111110, 18, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], true⟩,
  ⟨24, 32, 13337333733373337333733303001110, 9, [7,3,1,3,7,3,3,3,7,3], 0, [], 0, [], true⟩,
  ⟨24, 38, 33731711317731713373731300011111111110, 22, [3,7,3,3,3,7,3,7,3,1], 0, [], 0, [], true⟩,
  ⟨24, 34, 3333337771117771117771110001111110, 9, [1,1,7,3,3,3,7,7,7,1], 0, [], 0, [], true⟩,
  ⟨24, 48, 771111771111771111377131000111111111111111111110, 0, [], 18, [3,3,3,7,7,1,1,1,1,3], 33, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨24, 44, 33333337711117711177711100011111111111111110, 0, [], 9, [1,1,1,3,3,3,3,7,7,1], 33, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨24, 40, 3333731313337333733373330001111111111110, 17, [7,3,1,3,7,3,3,3,7,3], 0, [], 0, [], true⟩,
  ⟨24, 42, 111111111113731373731373031731711313001110, 17, [3,3,7,3,7,3,1,3,7,3], 0, [], 0, [], true⟩]

def certs4_2 : List Cert := [
  ⟨26, 48, 333373131373131373137771110001111111111111111110, 25, [7,3,3,3,7,7,7,1,1,1], 7, [1,3,3,3,3,3,7,3,1,3], 39, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨26, 52, 3333731313731313731313733300011111111111111111111110, 25, [7,3,7,3,1,3,7,3,3,3], 7, [1,3,3,3,3,3,7,3,1,3], 39, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨26, 50, 33333337711113731313777111000111111111111111111110, 25, [7,3,3,3,7,7,7,1,1,1], 9, [1,1,1,3,3,3,3,7,7,1], 39, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨26, 44, 33333333333333733373337333000111111111111110, 19, [7,3,1,3,7,3,3,3,7,3], 0, [], 0, [], true⟩,
  ⟨26, 46, 1111111111313171137771117303173171131031313100, 23, [7,3,3,3,7,7,7,1,1,1], 0, [], 0, [], true⟩,
  ⟨28, 46, 3333731313337313733373377131000111111111111110, 21, [7,3,1,3,7,3,3,3,7,3], 7, [1,3,3,3,3,3,7,3,1,3], 37, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨28, 48, 333771111373131373337333733300011111111111111110, 21, [7,3,1,3,7,3,3,3,7,3], 7, [1,3,3,3,3,7,7,1,1,1], 37, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨28, 52, 3337313177111133337313777111000111111111111111111110, 27, [7,3,3,3,7,7,7,1,1,1], 7, [3,3,3,3,3,7,3,1,3,1], 41, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨28, 54, 333333333731313333333377711100011111111111111111111110, 25, [1,1,7,3,3,3,7,7,7,1], 10, [1,3,1,3,3,3,3,3,7,3], 39, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨28, 50, 31313333337711117711717711710011310111111111111110, 0, [], 7, [3,7,3,1,3,1,3,3,3,3], 41, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 52, 3333731313333333337333733373330001111111111111111110, 23, [7,3,1,3,7,3,3,3,7,3], 7, [1,3,3,3,3,3,7,3,1,3], 39, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 48, 337313137313177131777111777111000111111111111110, 24, [3,3,3,7,7,7,1,1,1,7], 7, [3,3,3,3,7,3,1,3,1,3], 39, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 50, 33731313333731711373337337713100011111111111111110, 22, [3,7,3,1,3,7,3,3,3,7], 7, [3,3,3,3,7,3,1,3,1,3], 39, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 56, 77111177111177111137711177711100011111111111111111111110, 0, [], 18, [3,3,3,7,7,1,1,1,1,3], 39, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 54, 711113377111133731711373771171001131011111111111111110, 0, [], 11, [1,3,3,3,3,7,7,1,1,1], 43, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨32, 50, 33771111771111777111777111777111000111111111111110, 26, [3,3,3,7,7,7,1,1,1,7], 7, [3,3,3,3,7,7,1,1,1,1], 41, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨32, 64, 3333731313731313731313731313733300011111111111111111111111111110, 31, [7,3,7,3,1,3,7,3,3,3], 7, [1,3,3,3,3,3,7,3,1,3], 45, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨32, 56, 77111133333333333333733373377131000111111111111111111110, 25, [7,3,1,3,7,3,3,3,7,3], 7, [3,3,7,7,1,1,1,1,3,3], 41, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨32, 62, 33333333771111771111731313777111000111111111111111111111111110, 31, [7,3,3,3,7,7,7,1,1,1], 10, [1,1,1,3,3,3,3,7,7,1], 45, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨32, 58, 1111111117313173131377117177117103137711110011111111111110, 0, [], 7, [1,1,1,1,1,1,1,1,1,1], 41, [3,3,3,3,7,7,1,1,1,1], true⟩]

def certs4_3 : List Cert := [
  ⟨34, 58, 3731313333333333333373337333737313000111111111111111111110, 25, [7,3,1,3,7,3,3,3,7,3], 7, [3,3,3,7,3,1,3,1,3,3], 43, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨34, 54, 333333333377111177711177711177711100011111111111111110, 28, [3,3,3,7,7,7,1,1,1,7], 12, [1,1,1,3,3,3,3,7,7,1], 43, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨34, 60, 333373131377111173131373337337713100011111111111111111111110, 25, [7,3,7,3,1,3,7,3,3,3], 7, [1,3,3,3,3,3,7,3,1,3], 43, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨34, 62, 11711313333333373131337313737711710310310111111111111111111110, 27, [3,3,7,3,7,3,1,3,7,3], 10, [3,7,3,1,3,1,3,3,3,3], 47, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨36, 64, 7313133333333333333333337333733373330001111111111111111111111110, 29, [7,3,1,3,7,3,3,3,7,3], 7, [3,3,7,3,1,3,1,3,3,3], 45, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨36, 66, 111171171131373131333731711373731377011130310111111111111111111110, 33, [7,3,3,3,7,3,7,3,1,3], 18, [3,3,3,3,7,3,1,3,1,3], 51, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨38, 60, 333333333771111771117771117771117771110001111111111111111110, 26, [3,3,3,7,7,7,1,1,1,7], 11, [1,1,1,3,3,3,3,7,7,1], 47, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨40, 66, 771111771111771111377111777111777111733300011111111111111111111110, 36, [3,3,3,7,7,7,1,1,1,7], 18, [3,3,3,7,7,1,1,1,1,3], 50, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨40, 64, 3333377111177111177111777111777111777111000111111111111111111110, 28, [3,3,3,7,7,7,1,1,1,7], 7, [1,1,1,3,3,3,3,7,7,1], 49, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨42, 68, 33333337711117711117711177711177711177711100011111111111111111111110, 30, [3,3,3,7,7,7,1,1,1,7], 9, [1,1,1,3,3,3,3,7,7,1], 51, [1,1,1,1,1,1,1,1,1,1], true⟩]

theorem certs4_0ok : certs4_0.all Cert.ok = true := by decide +kernel

theorem certs4_1ok : certs4_1.all Cert.ok = true := by decide +kernel

theorem certs4_2ok : certs4_2.all Cert.ok = true := by decide +kernel

theorem certs4_3ok : certs4_3.all Cert.ok = true := by decide +kernel

def certs4 : List Cert := certs4_0 ++ certs4_1 ++ certs4_2 ++ certs4_3

theorem certs4_ok : certs4.all Cert.ok = true := by
  simp only [certs4, List.all_append, certs4_0ok, certs4_1ok, certs4_2ok, certs4_3ok, Bool.and_self]

def certs5_0 : List Cert := [
  ⟨16, 33, 111111111113773307373137373100100, 0, [], 7, [1,1,1,1,1,1,1,1,1,1], 23, [3,3,3,7,3,7,3,1,3,7], true⟩,
  ⟨16, 35, 77317133733377310000111111111111110, 0, [], 0, [], 0, [], true⟩,
  ⟨16, 23, 13773377377177170100100, 7, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨16, 31, 7333737317717713000011111111110, 15, [7,7,3,3,7,7,3,7,7,1,7,7,1,3], 0, [], 0, [], true⟩,
  ⟨16, 29, 11111113773377330733373300100, 12, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨16, 27, 111113773377337703173300100, 10, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨16, 25, 1113773771377731073300100, 8, [1,3,7,7,3,7,7,1,3,7,7,3,7,7], 0, [], 0, [], true⟩,
  ⟨18, 37, 7771117771117377130000111111111111110, 0, [], 12, [3,3,3,7,7,7,1,1,1,7], 28, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨18, 39, 111111111111111771071337333733373300100, 0, [], 7, [1,1,1,1,1,1,1,1,1,1], 28, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨18, 35, 31711117317137733700711711011310110, 16, [7,7,3,7,7,1,7,7,1,3,7,7,3,3], 0, [], 0, [], true⟩,
  ⟨18, 25, 1377337733773377370100100, 7, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨18, 33, 111111111377337733073337373100100, 14, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨18, 31, 1111111377337733770317373100100, 12, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨18, 29, 77711177731773771300001111110, 17, [7,7,3,7,7,1,3,7,7,3,7,7,1,3], 0, [], 0, [], true⟩,
  ⟨18, 27, 313377337777117733003303100, 9, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨20, 41, 73337333733373337733000011111111111111110, 0, [], 9, [7,3,1,3,7,3,3,3,7,3], 30, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨20, 43, 1111111111111111177107133733373337373100100, 0, [], 7, [1,1,1,1,1,1,1,1,1,1], 30, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨20, 39, 111171111731713773370731303337011110110, 18, [7,7,3,7,7,1,7,7,1,3,7,7,3,3], 0, [], 0, [], true⟩,
  ⟨20, 37, 1111111111137733773307373137373100100, 16, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨20, 35, 11111111137733773377071137373100100, 14, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩]

def certs5_1 : List Cert := [
  ⟨20, 33, 111373771177337733770711001011110, 16, [7,7,1,7,7,1,3,7,7,3,3,7,7,3], 0, [], 0, [], true⟩,
  ⟨20, 31, 7373177177177137773100001111110, 14, [7,7,3,3,7,7,3,7,7,1,7,7,1,3], 0, [], 0, [], true⟩,
  ⟨20, 27, 137733773377377177170100100, 7, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨20, 29, 11137733773377377137073100100, 8, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨22, 45, 111111111111111113773307333733373337373100100, 0, [], 7, [1,1,1,1,1,1,1,1,1,1], 32, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨22, 47, 33337333737313733377310003131011111111111111110, 0, [], 9, [7,3,1,3,7,3,3,3,7,3], 36, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨22, 43, 1111111111111113773377031733373337373100100, 20, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨22, 41, 33337333737313773377330003131011111111110, 18, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨22, 39, 773171771171771377771100001111111111110, 16, [7,3,3,7,7,3,7,7,1,7,7,1,3,7], 0, [], 0, [], true⟩,
  ⟨22, 37, 3333773171771377377137000113101111110, 14, [7,3,3,7,7,3,7,7,1,7,7,1,3,7], 0, [], 0, [], true⟩,
  ⟨22, 35, 11111113773377337737710713373300100, 12, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨22, 33, 333373377377137733773300031310110, 10, [7,1,7,7,1,3,7,7,3,3,7,7,3,7], 0, [], 0, [], true⟩,
  ⟨22, 29, 13773377337733773377370100100, 7, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨22, 31, 3133773377771177771177001103100, 9, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨24, 49, 7771117771117333733377330000111111111111111111110, 0, [], 12, [3,3,3,7,7,7,1,1,1,7], 34, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨24, 51, 777111737711717711717711000011111111111111111111110, 0, [], 7, [3,3,7,7,7,1,1,1,7,3], 34, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨24, 47, 73337333733377711177771100001111111111111111110, 0, [], 9, [7,3,1,3,7,3,3,3,7,3], 34, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨24, 45, 111111111111111377337733073337333733373300100, 20, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨24, 43, 1111111111111377337733770317333733373300100, 18, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨24, 41, 73337333733377377137773100001111111111110, 16, [1,7,7,1,3,7,7,3,3,7,7,3,7,7], 0, [], 0, [], true⟩]

def certs5_2 : List Cert := [
  ⟨24, 39, 333373337337733773377731000313101111110, 16, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨24, 37, 1111111377337733773377330733373300100, 12, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨24, 35, 73731377731773771771771300001111110, 17, [7,1,3,7,7,3,3,7,7,3,7,7,1,7], 0, [], 0, [], true⟩,
  ⟨24, 31, 1377337733773377377177170100100, 7, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨24, 33, 313377337773177337777117003103100, 9, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨26, 49, 1111111111111111137733773307333733373337373100100, 22, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 36, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨26, 47, 11111111111111137733773377031733373337373100100, 21, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 7, [1,1,1,1,1,1,1,1,1,1], 38, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨26, 45, 111111111111137737713777310733373337373100100, 21, [7,3,7,7,1,3,7,7,3,7,7,1,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 36, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨26, 55, 1111111111111111111111177107133733373337333733373300100, 0, [], 7, [1,1,1,1,1,1,1,1,1,1], 36, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨26, 51, 737313733373771171377177130000111111111111111111110, 24, [3,7,7,3,3,7,7,3,7,7,1,7,7,1], 7, [3,3,7,3,7,3,1,3,7,3], 38, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨26, 43, 7771117771117777117733773300001111111111110, 24, [7,7,1,7,7,1,3,7,7,3,3,7,7,3], 0, [], 0, [], true⟩,
  ⟨26, 41, 11111111137733773377337733073337373100100, 14, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨26, 39, 111111137733773377337733770317373100100, 12, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨26, 37, 1111137733773377337773177307173100100, 10, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨26, 35, 31337733777711777711773771001303100, 9, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨26, 33, 137733773377337733773377370100100, 7, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨28, 55, 1111111111111111111113773377031733373337333733373300100, 26, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 40, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨28, 51, 731373337337717113773377771100031011111111111111110, 22, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [7,3,7,3,1,3,7,3,3,3], 40, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨28, 47, 73337333733373377337733777310000111111111111110, 24, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 9, [7,3,1,3,7,3,3,3,7,3], 38, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨28, 53, 31337333733377317137717717710013031011111111111111110, 24, [3,7,7,3,3,7,7,3,7,7,1,7,7,1], 9, [7,3,1,3,7,3,3,3,7,3], 42, [1,1,1,1,1,1,1,1,1,1], true⟩]

def certs5_3 : List Cert := [
  ⟨28, 49, 3333773171771171771377337733000313101111111111110, 20, [7,3,3,7,7,3,7,7,1,7,7,1,3,7], 0, [], 0, [], true⟩,
  ⟨28, 45, 773171771171771377771177771100001111111111110, 16, [7,3,3,7,7,3,7,7,1,7,7,1,3,7], 0, [], 0, [], true⟩,
  ⟨28, 43, 3333733373377337773177337733000313101111110, 16, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨28, 41, 11111113773377337733773377330733373300100, 12, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨28, 39, 333373377377137777117733773300031310110, 10, [7,1,7,7,1,3,7,7,3,3,7,7,3,7], 0, [], 0, [], true⟩,
  ⟨28, 37, 3133773377771177771177771177001103100, 9, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨28, 35, 33777317733773377377137773170001100, 13, [7,7,1,7,7,1,3,7,7,3,3,7,7,3], 0, [], 0, [], true⟩,
  ⟨30, 59, 11111111111111111111111377337703173337333733373377171100100, 28, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 42, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨30, 57, 333373337333733373337337737713000313101111111111111111110, 26, [7,1,7,7,1,3,7,7,3,3,7,7,3,7], 9, [7,3,1,3,7,3,3,3,7,3], 44, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 55, 3333733373337333733377337773170001131011111111111111110, 25, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 9, [7,3,1,3,7,3,3,3,7,3], 44, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 51, 777111733373731771771771377731000011111111111111110, 24, [7,7,3,3,7,7,3,7,7,1,7,7,1,3], 7, [3,3,7,7,7,1,1,1,7,3], 40, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 49, 7731717313733377337737713777310000111111111111110, 26, [3,7,7,1,3,7,7,3,7,7,1,3,7,7], 12, [3,7,3,7,3,1,3,7,3,3], 40, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 53, 77711173337771117377177137773100001111111111111111110, 22, [1,3,7,7,3,3,7,7,3,7,7,1,7,7], 7, [3,3,7,7,7,1,1,1,7,3], 40, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨30, 47, 33337731713377337733777317773100031310111111110, 17, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 0, [], 0, [], true⟩,
  ⟨32, 61, 1111111111111111111111137733773307333733373337333733373300100, 28, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 42, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨32, 59, 11111111111111111111137733773377031733373337333733373300100, 26, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 44, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨32, 57, 111111111111111111137737713777310733373337333733373300100, 24, [1,3,7,7,3,7,7,1,3,7,7,3,7,7], 7, [1,1,1,1,1,1,1,1,1,1], 42, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨32, 53, 11111111111111137733773377337733073337333733373300100, 21, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 7, [1,1,1,1,1,1,1,1,1,1], 42, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨32, 55, 3771317333733373731777711773771300031011111111111111110, 31, [7,7,3,7,7,1,3,7,7,3,7,7,1,3], 15, [7,3,1,3,7,3,3,3,7,3], 45, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨32, 63, 333373337373137373137373137773170001131011111111111111111111110, 0, [], 9, [7,3,1,3,7,3,3,3,7,3], 46, [1,1,1,1,1,1,1,1,1,1], true⟩]

def certs5_4 : List Cert := [
  ⟨32, 51, 111111111111137733773377337733770317333733373300100, 18, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 0, [], 0, [], true⟩,
  ⟨34, 65, 11111111111111111111111113773377330733373337333733373337373100100, 30, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 44, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨34, 63, 111111111111111111111113773377337703173337333733373337373100100, 28, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 46, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨34, 57, 111111111111111113773377337733773307333733373337373100100, 22, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 44, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨34, 55, 1111111111111113773377337733773377031733373771171300100, 21, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 7, [1,1,1,1,1,1,1,1,1,1], 43, [3,1,3,7,3,3,3,7,3,7], true⟩,
  ⟨34, 61, 3333733373771171771171771377377137000113101111111111111111110, 26, [7,3,3,7,7,3,7,7,1,7,7,1,3,7], 9, [7,3,1,3,7,3,3,3,7,3], 48, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨34, 59, 33337333737313737317717717713773370001131011111111111111110, 28, [7,7,3,3,7,7,3,7,7,1,7,7,1,3], 9, [7,3,1,3,7,3,3,3,7,3], 48, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨36, 61, 1111111111111111111377337733773377330733373337373137373100100, 24, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 46, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨36, 63, 777111777111777111737711773377337733000011111111111111111111110, 30, [7,7,1,7,7,1,3,7,7,3,3,7,7,3], 12, [3,3,3,7,7,7,1,1,1,7], 46, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨36, 59, 73337333733373337337733773771771771300001111111111111111110, 24, [3,7,7,1,7,7,1,3,7,7,3,3,7,7], 9, [7,3,1,3,7,3,3,3,7,3], 46, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨38, 61, 1111111111111111137733773377337733773307333733373337373100100, 22, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 48, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨38, 69, 733373731373337373137771117773177377130000111111111111111111111111110, 37, [7,7,3,7,7,1,3,7,7,3,7,7,1,3], 7, [1,3,7,3,3,3,7,3,7,3], 51, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨38, 65, 73337333737711717711717713777711777711000011111111111111111111110, 26, [7,3,3,7,7,3,7,7,1,7,7,1,3,7], 9, [7,3,1,3,7,3,3,3,7,3], 48, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨38, 63, 733373337337713173337777117737713777310000111111111111111111110, 32, [7,7,3,7,7,1,3,7,7,3,7,7,1,3], 9, [7,3,1,3,7,3,3,3,7,3], 48, [1,1,1,1,1,1,1,1,1,1], true⟩,
  ⟨40, 67, 1111111111111111111113773377337733773377031733373337333773171300100, 26, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 52, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨42, 71, 11111111111111111111111377337733773377337703173337333733373337373100100, 28, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 54, [7,3,1,3,7,3,3,3,7,3], true⟩,
  ⟨46, 77, 11111111111111111111111113773377337733773377330733373337333733373377171100100, 30, [7,3,7,7,1,7,7,1,3,7,7,3,3,7], 7, [1,1,1,1,1,1,1,1,1,1], 56, [7,3,1,3,7,3,3,3,7,3], true⟩]

theorem certs5_0ok : certs5_0.all Cert.ok = true := by decide +kernel

theorem certs5_1ok : certs5_1.all Cert.ok = true := by decide +kernel

theorem certs5_2ok : certs5_2.all Cert.ok = true := by decide +kernel

theorem certs5_3ok : certs5_3.all Cert.ok = true := by decide +kernel

theorem certs5_4ok : certs5_4.all Cert.ok = true := by decide +kernel

def certs5 : List Cert := certs5_0 ++ certs5_1 ++ certs5_2 ++ certs5_3 ++ certs5_4

theorem certs5_ok : certs5.all Cert.ok = true := by
  simp only [certs5, List.all_append, certs5_0ok, certs5_1ok, certs5_2ok, certs5_3ok, certs5_4ok, Bool.and_self]

def certs6_0 : List Cert := [
  ⟨16, 34, 3377111177117773000731313333300110, 0, [], 7, [3,3,3,3,7,7,1,1,1,1], 25, [3,3,3,7,3,1,3,1,3,3], true⟩,
  ⟨16, 36, 777317733773377300000111111111111110, 0, [], 0, [], 0, [], true⟩,
  ⟨18, 38, 77771177337733777300000111111111111110, 0, [], 0, [], 0, [], true⟩,
  ⟨18, 40, 7113137313137717710073031333333333001110, 0, [], 11, [3,3,3,3,7,3,1,3,1,3], 29, [7,3,1,3,1,3,3,3,3,3], true⟩,
  ⟨20, 44, 11113337711117713177077130073131333330313100, 0, [], 10, [1,1,3,3,3,3,7,7,1,1], 33, [3,3,3,7,3,1,3,1,3,3], true⟩]

def certs6_1 : List Cert := [
  ⟨20, 42, 777711777317733777710000011111111111111110, 0, [], 0, [], 0, [], true⟩,
  ⟨22, 46, 3333337317113177137773000771111377111133001110, 0, [], 7, [1,3,1,3,3,3,3,3,7,3], 31, [3,3,3,7,7,1,1,1,1,3], true⟩,
  ⟨22, 48, 773377337773177377177100000111111111111111111110, 0, [], 0, [], 0, [], true⟩,
  ⟨24, 50, 33337733777317737717717700013330011111111111111110, 0, [], 0, [], 0, [], true⟩,
  ⟨24, 52, 3333333333731713377317730003333373131333031313101110, 0, [], 11, [1,3,1,3,3,3,3,3,7,3], 33, [1,3,1,3,3,3,3,3,7,3], true⟩]

def certs6_2 : List Cert := [
  ⟨26, 56, 11313771111731717313733777017033037711113330313131310110, 0, [], 10, [3,3,3,3,7,7,1,1,1,1], 39, [3,3,3,3,7,7,1,1,1,1], true⟩,
  ⟨28, 58, 1377111137713777317773177771070031333333300111111111111110, 0, [], 7, [3,3,3,3,7,7,1,1,1,1], 38, [7,3,1,3,1,3,3,3,3,3], true⟩,
  ⟨30, 62, 73131373131373137373177337737700013333373171131071111101111110, 0, [], 11, [3,3,3,3,7,3,1,3,1,3], 39, [3,1,3,1,3,3,3,3,3,7], true⟩,
  ⟨32, 68, 73171171131377111133377731773771000333373131373171171131001111111110, 0, [], 17, [3,3,3,3,7,7,1,1,1,1], 41, [3,1,3,3,3,3,3,7,3,1], true⟩,
  ⟨34, 70, 7777117777117777117777117777117773000001111111111111111111111111111110, 0, [], 0, [], 0, [], true⟩]

def certs6_3 : List Cert := [
  ⟨44, 90, 333377337777117777117777117777117733773377730003333001111111111111111111111111111111111110, 0, [], 0, [], 0, [], true⟩,
  ⟨54, 110, 77337773177731777317777117777117777117777117777117777100000111111111111111111111111111111111111111111111111110, 0, [], 0, [], 0, [], true⟩,
  ⟨64, 130, 7777117777117777117777117777117777117777117777117777117777117773000001111111111111111111111111111111111111111111111111111111111110, 0, [], 0, [], 0, [], true⟩,
  ⟨74, 150, 333333731317711777711773771377731773377337777117733777317733773377731777710003333333771111001111111111111111111111111111111111111111111111111111111110, 0, [], 7, [1,3,1,3,3,3,3,3,7,3], 86, [1,1,1,3,3,3,3,7,7,1], true⟩]

theorem certs6_0ok : certs6_0.all Cert.ok = true := by decide +kernel

theorem certs6_1ok : certs6_1.all Cert.ok = true := by decide +kernel

theorem certs6_2ok : certs6_2.all Cert.ok = true := by decide +kernel

theorem certs6_3ok : certs6_3.all Cert.ok = true := by decide +kernel

def certs6 : List Cert := certs6_0 ++ certs6_1 ++ certs6_2 ++ certs6_3

theorem certs6_ok : certs6.all Cert.ok = true := by
  simp only [certs6, List.all_append, certs6_0ok, certs6_1ok, certs6_2ok, certs6_3ok, Bool.and_self]

def certsG_0 : List Cert := [
  ⟨16, 19, 7711117711113333000, 7, [1,1,1,1,3,3,7,7,1,1,1,1,7,7], 0, [], 0, [], false⟩,
  ⟨16, 20, 11313131313131310110, 7, [3,1,3,1,3,1,3,1], 0, [], 0, [], false⟩,
  ⟨16, 21, 773771771771771300000, 7, [1,3,7,7,3,3,7,7,3,7,7,1,7,7], 0, [], 0, [], false⟩,
  ⟨18, 20, 31313131313131313100, 7, [3,1,3,1,3,1,3,1], 0, [], 0, [], false⟩,
  ⟨18, 21, 333333771111771111000, 8, [1,1,1,3,3,3,3,7,7,1], 0, [], 0, [], false⟩,
  ⟨18, 22, 7771117771117771110000, 12, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], false⟩,
  ⟨18, 23, 77377137733773771300000, 7, [7,3,7,7,1,3,7,7,3,7,7,1,3,7], 0, [], 0, [], false⟩,
  ⟨20, 24, 113131313131313131310110, 7, [3,1,3,1,3,1,3,1], 0, [], 0, [], false⟩,
  ⟨20, 23, 77111177111177111133000, 7, [1,1,1,1,3,3,7,7,1,1,1,1,7,7], 0, [], 0, [], false⟩,
  ⟨20, 25, 7733773771771377771100000, 7, [7,1,7,7,1,3,7,7,3,3,7,7,3,7], 0, [], 0, [], false⟩,
  ⟨22, 24, 313131313131313131313100, 7, [3,1,3,1,3,1,3,1], 0, [], 0, [], false⟩,
  ⟨22, 25, 7711117711117711113333000, 7, [1,1,1,1,3,3,7,7,1,1,1,1,7,7], 0, [], 0, [], false⟩,
  ⟨22, 26, 73377131733377317173130000, 13, [7,1,1,1,7,3,3,3,7,7], 0, [], 0, [], false⟩,
  ⟨22, 27, 777317733773377731773300000, 11, [7,7,1,7,7,1,3,7,7,3,3,7,7,3], 0, [], 0, [], false⟩,
  ⟨24, 27, 771111771111771111771111000, 7, [1,1,1,1,3,3,7,7,1,1,1,1,7,7], 0, [], 0, [], false⟩,
  ⟨24, 29, 77377137733773771771771300000, 7, [7,3,7,7,1,3,7,7,3,7,7,1,3,7], 0, [], 0, [], false⟩,
  ⟨26, 30, 777111777111777111773171330000, 12, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], false⟩,
  ⟨26, 29, 77111177111177111177111133000, 7, [1,1,1,1,3,3,7,7,1,1,1,1,7,7], 0, [], 0, [], false⟩,
  ⟨26, 31, 7733773771771377771177771100000, 7, [7,1,7,7,1,3,7,7,3,3,7,7,3,7], 0, [], 0, [], false⟩,
  ⟨28, 33, 773377731773377337773177771100000, 15, [7,7,1,7,7,1,3,7,7,3,3,7,7,3], 0, [], 0, [], false⟩,
  ⟨30, 34, 7771117771117771117771117771110000, 12, [3,3,3,7,7,7,1,1,1,7], 0, [], 0, [], false⟩,
  ⟨32, 35, 77111177111177111177111173171131000, 7, [1,1,1,1,3,3,7,7,1,1,1,1,7,7], 0, [], 0, [], false⟩,
  ⟨34, 38, 73377131773171337771117771117771110000, 20, [1,7,3,3,3,7,7,7,1,1], 0, [], 0, [], false⟩,
  ⟨42, 45, 771111771111771111771111771111771111771111000, 7, [1,1,1,1,3,3,7,7,1,1,1,1,7,7], 0, [], 0, [], false⟩]

theorem certsG_0ok : certsG_0.all Cert.ok = true := by decide +kernel

def certsG : List Cert := certsG_0

theorem certsG_ok : certsG.all Cert.ok = true := certsG_0ok

/-! ## Cone coverage -/

/-- `(t, d)` lies in the cone of `C` (here `d = n - t`). -/
def covers (C : Cert) (t d : ℕ) : Prop :=
  ∃ i j, (i ≠ 0 → C.hM = true) ∧ (j ≠ 0 → C.hD = true) ∧ t = C.t + C.b * j + C.a * i ∧
    d = C.d + C.b * j

def coverJ (C : Cert) (d : ℕ) : ℕ := if C.hD = true then (d - C.d) / C.b else 0

def coverI (C : Cert) (t d : ℕ) : ℕ :=
  if C.hM = true then (t - (C.t + C.b * coverJ C d)) / C.a else 0

/-- Candidate cone indices, verified exactly. -/
def coverB (C : Cert) (t d : ℕ) : Bool :=
  C.t + C.b * coverJ C d + C.a * coverI C t d == t && C.d + C.b * coverJ C d == d

theorem covers_of_coverB {C : Cert} {t d : ℕ} (h : coverB C t d = true) : covers C t d := by
  simp only [coverB, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨coverI C t d, coverJ C d, fun hi => ?_, fun hj => ?_, h.1.symm, h.2.symm⟩
  · by_contra hm; exact hi (by simp [coverI, hm])
  · by_contra hd; exact hj (by simp [coverJ, hd])

theorem covers_addA {C : Cert} {t d A : ℕ} (h : covers C t d) (hm : C.hM = true)
    (hA : C.a ∣ A) : covers C (t + A) d := by
  obtain ⟨i, j, hi, hj, rfl, rfl⟩ := h
  obtain ⟨k, rfl⟩ := hA
  exact ⟨i + k, j, fun _ => hm, hj, by ring, rfl⟩

theorem covers_addB {C : Cert} {t d B : ℕ} (h : covers C t d) (hd : C.hD = true)
    (hB : C.b = B) : covers C (t + B) (d + B) := by
  obtain ⟨i, j, hi, hj, rfl, rfl⟩ := h
  subst hB
  exact ⟨i, j + 1, hi, fun _ => hd, by ring, by ring⟩

/-- Lifts a window witness must carry so that targets above the window reduce into it. -/
abbrev Req (C : Cert) (Dhi Mhi t d : ℕ) : Prop :=
  (d < Dhi → C.hM = true) ∧ (Dhi ≤ d → t < d + Mhi → C.hD = true) ∧
    (Dhi ≤ d → d + Mhi ≤ t → C.hM = true ∧ C.hD = true)

/-- Finite window check (`t ≤ T`), evaluated by the kernel. -/
abbrev WinOK (certs : List Cert) (tgt : ℕ → ℕ → Bool) (dB : ℕ → ℕ) (A B T Dhi Mhi : ℕ) : Prop :=
  ∀ t, t < T + 1 → ∀ d, d < dB t → tgt t d = true →
    ∃ C ∈ certs, coverB C t d = true ∧ (T < t + max A B → Req C Dhi Mhi t d)

/-- Boolean form of `WinOK` (the `Decidable` instance of `WinOK` itself is too large). -/
def winB (certs : List Cert) (tgt : ℕ → ℕ → Bool) (dB : ℕ → ℕ) (A B T Dhi Mhi : ℕ) : Bool :=
  (List.range (T + 1)).all fun t => (List.range (dB t)).all fun d =>
    !tgt t d || certs.any fun C => coverB C t d && decide (T < t + max A B → Req C Dhi Mhi t d)

theorem winB_sound {certs : List Cert} {tgt : ℕ → ℕ → Bool} {dB : ℕ → ℕ} {A B T Dhi Mhi : ℕ}
    (h : winB certs tgt dB A B T Dhi Mhi = true) : WinOK certs tgt dB A B T Dhi Mhi := by
  intro t ht d hd htg
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h t (List.mem_range.2 ht)) d
    (List.mem_range.2 hd)
  rw [htg, Bool.not_true, Bool.false_or, List.any_eq_true] at h1
  obtain ⟨C, hC, hc⟩ := h1
  rw [Bool.and_eq_true] at hc
  exact ⟨C, hC, hc.1, of_decide_eq_true hc.2⟩

theorem coverage (certs : List Cert) (tgt : ℕ → ℕ → Bool) (dB : ℕ → ℕ) (A B T Dhi Mhi : ℕ)
    (hA0 : 0 < A) (hB0 : 0 < B) (hT : Mhi + A + Dhi + B ≤ T)
    (hAdv : ∀ C ∈ certs, C.hM = true → C.a ∣ A) (hBeq : ∀ C ∈ certs, C.hD = true → C.b = B)
    (hdB : ∀ t d, tgt t d = true → d < dB t)
    (h1 : ∀ t d, T < t → tgt t d = true → d < Dhi → tgt (t - A) d = true)
    (h2 : ∀ t d, T < t → tgt t d = true → Dhi ≤ d → t < d + Mhi → tgt (t - B) (d - B) = true)
    (h3 : ∀ t d, T < t → tgt t d = true → Dhi ≤ d → d + Mhi + A ≤ t → tgt (t - A) d = true)
    (h4 : ∀ t d, T < t → tgt t d = true → Dhi ≤ d → d + Mhi ≤ t → t < d + Mhi + A →
      tgt (t - B) (d - B) = true)
    (hwin : WinOK certs tgt dB A B T Dhi Mhi) :
    ∀ t d, tgt t d = true → ∃ C ∈ certs, covers C t d := by
  have claim : ∀ t d, tgt t d = true →
      ∃ C ∈ certs, covers C t d ∧ (T < t + max A B → Req C Dhi Mhi t d) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro d hd
      by_cases htT : t ≤ T
      · obtain ⟨C, hC, hcov, hreq⟩ := hwin t (by omega) d (hdB t d hd) hd
        exact ⟨C, hC, covers_of_coverB hcov, hreq⟩
      have hmax : A ≤ max A B ∧ B ≤ max A B := ⟨le_max_left _ _, le_max_right _ _⟩
      by_cases hD : d < Dhi
      · obtain ⟨C, hC, hcov, hreq⟩ := ih (t - A) (by omega) d (h1 t d (by omega) hd hD)
        have hm := (hreq (by omega)).1 hD
        have := covers_addA hcov hm (hAdv C hC hm)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact ⟨C, hC, this, fun _ => ⟨fun _ => hm, fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩⟩
      by_cases hM : t < d + Mhi
      · obtain ⟨C, hC, hcov, hreq⟩ :=
          ih (t - B) (by omega) (d - B) (h2 t d (by omega) hd (by omega) hM)
        have hdd := (hreq (by omega)).2.1 (by omega) (by omega)
        have := covers_addB hcov hdd (hBeq C hC hdd)
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
        exact ⟨C, hC, this, fun _ => ⟨fun h => absurd h hD, fun _ _ => hdd,
          fun _ h => absurd h (by omega)⟩⟩
      by_cases hMA : d + Mhi + A ≤ t
      · obtain ⟨C, hC, hcov, hreq⟩ := ih (t - A) (by omega) d (h3 t d (by omega) hd (by omega) hMA)
        obtain ⟨hm, hdd⟩ := (hreq (by omega)).2.2 (by omega) (by omega)
        have := covers_addA hcov hm (hAdv C hC hm)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact ⟨C, hC, this, fun _ => ⟨fun h => absurd h hD, fun _ _ => hdd, fun _ _ => ⟨hm, hdd⟩⟩⟩
      · obtain ⟨C, hC, hcov, hreq⟩ :=
          ih (t - B) (by omega) (d - B) (h4 t d (by omega) hd (by omega) (by omega) (by omega))
        obtain ⟨hm, hdd⟩ := (hreq (by omega)).2.2 (by omega) (by omega)
        have := covers_addB hcov hdd (hBeq C hC hdd)
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
        exact ⟨C, hC, this, fun _ => ⟨fun h => absurd h hD, fun _ _ => hdd, fun _ _ => ⟨hm, hdd⟩⟩⟩
  intro t d hd
  obtain ⟨C, hC, hcov, -⟩ := claim t d hd
  exact ⟨C, hC, hcov⟩

theorem Cert.hasHC_of_covers {C : Cert} {t d : ℕ} (h : C.ok = true) (hc : covers C t d) :
    HasHC (t + d) t C.tp := by
  obtain ⟨-, -, htn, -⟩ := Cert.ok_spec h
  obtain ⟨i, j, hi, hj, rfl, rfl⟩ := hc
  have e : C.t + C.b * j + C.a * i + (C.d + C.b * j) = C.n + (C.b + C.b) * j + C.a * i := by
    simp only [Cert.d]; ring_nf; omega
  rw [e]
  exact Cert.cone h i j hi hj

/-! ## Remark 2.1 extension (Lemma A) -/

/-- Replace the arc `n-3 → n-2` by `n-3 → n → n+1 → ⋯ → n+t-2 → n-2`. -/
def extA (s : ℕ → ℕ) (n t v : ℕ) : ℕ :=
  if v = n - 3 then n else if v < n then s v else if v < n + t - 2 then v + 1 else n - 2

theorem extA_run {s : ℕ → ℕ} {n t : ℕ} (hn : 3 ≤ n) :
    ∀ j, j ≤ t - 2 → (extA s n t)^[j] n = n + j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', extA_run hn j (by omega)]
    unfold extA
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rfl

theorem lemmaA {n t : ℕ} (h : HasHC n t true) (ht : 4 ≤ t) : HasHC (n + (t - 1)) t true := by
  obtain ⟨s, hs, harc, htop⟩ := h
  obtain ⟨h3', htop'⟩ := htop rfl
  clear htop
  have hmap := hs.2.1
  have hlong : (extA s n t)^[t] (n - 3) = n - 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      show extA s n (k + 2) (n - 3) = n by unfold extA; rw [if_pos rfl],
      extA_run h3' k (by omega)]
    unfold extA
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨extA s n t, subdiv_hcf (rel := id) hs (by omega) rfl ?_ ?_ ?_, ?_, fun _ => ⟨by omega, ?_⟩⟩
  · intro v hv
    unfold extA
    split_ifs with h1 h2 h3
    · omega
    · have := hmap v h2; omega
    · omega
    · omega
  · intro x hx
    by_cases hx3 : x = n - 3
    · subst hx3; exact ⟨t, by omega, by simp only [id]; rw [hlong, htop']⟩
    · refine ⟨1, one_pos, ?_⟩
      simp only [id, Function.iterate_one]
      unfold extA; rw [if_neg hx3, if_pos hx]
  · intro u hu
    by_cases hun : u < n
    · exact ⟨u, hun, 0, rfl⟩
    · refine ⟨n - 3, by omega, u - n + 1, ?_⟩
      simp only [id]
      rw [Function.iterate_succ_apply,
        show extA s n t (n - 3) = n by unfold extA; rw [if_pos rfl],
        extA_run h3' (u - n) (by omega)]
      omega
  · intro v hv
    unfold extA
    split_ifs with h1 h2 h3
    · omega
    · exact harc v h2
    · omega
    · omega
  · unfold extA
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega

/-! ## The case `n = t + 1` -/

theorem hasHC_d1 {t : ℕ} : HasHC (t + 1) t false := by
  let s : ℕ → ℕ := fun v => if v + 1 < t + 1 then v + 1 else 0
  have hit : ∀ k, k ≤ t → s^[k] 0 = k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [s]; rw [if_pos (by omega)]
  refine ⟨s, ⟨by omega, fun v hv => ?_, ⟨t + 1, by omega, ?_⟩, fun v hv => ⟨v, hit v (by omega)⟩⟩,
    fun v hv => ?_, fun h => absurd h (by decide)⟩
  · simp only [s]; split_ifs <;> omega
  · rw [Function.iterate_succ_apply', hit t le_rfl]; simp only [s]; rw [if_neg (by omega)]
  · simp only [s]; split_ifs <;> omega

/-! ## Coverage of each family -/

def tgtG (t d : ℕ) : Bool := decide (16 ≤ t ∧ t % 2 = 0 ∧ 2 ≤ d ∧ d ≤ 5 ∧ ¬ (d = 2 ∧ t % 4 = 0))
def tgt4 (t d : ℕ) : Bool := decide (16 ≤ t ∧ t % 2 = 0 ∧ 6 ≤ d ∧ d % 2 = 0 ∧ d ≤ t)
def tgt5 (t d : ℕ) : Bool := decide (16 ≤ t ∧ t % 2 = 0 ∧ 7 ≤ d ∧ d % 2 = 1 ∧ d ≤ t + 4)
def tgt6 (t d : ℕ) : Bool := decide (16 ≤ t ∧ t % 2 = 0 ∧ (d = t + 2 ∨ d = t + 4))

theorem winG : WinOK certsG tgtG (fun _ => 6) 280 1 296 6 0 := winB_sound (by decide +kernel)
theorem win4 : WinOK certs4 tgt4 (· + 5) 10 10 80 26 24 := winB_sound (by decide +kernel)
theorem win5 : WinOK certs5 tgt5 (· + 5) 14 10 80 27 24 := winB_sound (by decide +kernel)
theorem win6 : WinOK certs6 tgt6 (· + 5) 10 10 80 0 0 := winB_sound (by decide +kernel)

theorem coverG : ∀ t d, tgtG t d = true → ∃ C ∈ certsG, covers C t d :=
  coverage certsG tgtG (fun _ => 6) 280 1 296 6 0 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
    (by intro t d h; simp only [tgtG, decide_eq_true_eq] at h; omega)
    (by intro t d _ h _; simp only [tgtG, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h h'; simp only [tgtG, decide_eq_true_eq] at h; omega)
    (by intro t d _ h h'; simp only [tgtG, decide_eq_true_eq] at h; omega)
    (by intro t d _ h h'; simp only [tgtG, decide_eq_true_eq] at h; omega) winG

theorem cover4 : ∀ t d, tgt4 t d = true → ∃ C ∈ certs4, covers C t d :=
  coverage certs4 tgt4 (· + 5) 10 10 80 26 24 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
    (by intro t d h; simp only [tgt4, decide_eq_true_eq] at h; omega)
    (by intro t d _ h _; simp only [tgt4, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h _ _; simp only [tgt4, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h _ _; simp only [tgt4, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h _ _ _; simp only [tgt4, decide_eq_true_eq] at h ⊢; omega) win4

theorem cover5 : ∀ t d, tgt5 t d = true → ∃ C ∈ certs5, covers C t d :=
  coverage certs5 tgt5 (· + 5) 14 10 80 27 24 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
    (by intro t d h; simp only [tgt5, decide_eq_true_eq] at h; omega)
    (by intro t d _ h _; simp only [tgt5, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h _ _; simp only [tgt5, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h _ _; simp only [tgt5, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h _ _ _; simp only [tgt5, decide_eq_true_eq] at h ⊢; omega) win5

theorem cover6 : ∀ t d, tgt6 t d = true → ∃ C ∈ certs6, covers C t d :=
  coverage certs6 tgt6 (· + 5) 10 10 80 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
    (by intro t d h; simp only [tgt6, decide_eq_true_eq] at h; omega)
    (by intro t d _ h _; simp only [tgt6, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h _ _; simp only [tgt6, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h _ _; simp only [tgt6, decide_eq_true_eq] at h ⊢; omega)
    (by intro t d _ h _ _ _; simp only [tgt6, decide_eq_true_eq] at h ⊢; omega) win6

theorem hasHC_of_family {certs : List Cert} {t d : ℕ} (hok : certs.all Cert.ok = true)
    (h : ∃ C ∈ certs, covers C t d) : ∃ tp, HasHC (t + d) t tp := by
  obtain ⟨C, hC, hc⟩ := h
  exact ⟨_, Cert.hasHC_of_covers (List.all_eq_true.1 hok C hC) hc⟩

theorem hasHC_top_of_family {certs : List Cert} {t d : ℕ} (hok : certs.all Cert.ok = true)
    (htp : certs.all Cert.tp = true) (h : ∃ C ∈ certs, covers C t d) : HasHC (t + d) t true := by
  obtain ⟨C, hC, hc⟩ := h
  have := Cert.hasHC_of_covers (List.all_eq_true.1 hok C hC) hc
  rwa [List.all_eq_true.1 htp C hC] at this

/-- H-points `6 ≤ d ≤ t + 4`: cycles through the top arc. -/
theorem hasHC_mid {t d : ℕ} (ht : 16 ≤ t) (he : t % 2 = 0) (h6 : 6 ≤ d) (hd : d ≤ t + 4) :
    HasHC (t + d) t true := by
  by_cases hodd : d % 2 = 1
  · exact hasHC_top_of_family certs5_ok (by decide +kernel)
      (cover5 t d (by simp only [tgt5, decide_eq_true_eq]; omega))
  by_cases hle : d ≤ t
  · exact hasHC_top_of_family certs4_ok (by decide +kernel)
      (cover4 t d (by simp only [tgt4, decide_eq_true_eq]; omega))
  · exact hasHC_top_of_family certs6_ok (by decide +kernel)
      (cover6 t d (by simp only [tgt6, decide_eq_true_eq]; omega))

/-- All `d ≥ 6`, by iterating Lemma A downward in steps of `t - 1`. -/
theorem hasHC_large {t : ℕ} (ht : 16 ≤ t) (he : t % 2 = 0) :
    ∀ d, 6 ≤ d → HasHC (t + d) t true := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro h6
    by_cases hd : d ≤ t + 4
    · exact hasHC_mid ht he h6 hd
    · have h := lemmaA (ih (d - (t - 1)) (by omega) (by omega)) (by omega)
      rwa [show t + (d - (t - 1)) + (t - 1) = t + d by omega] at h

/-! ## Main theorems -/

/-- For every even `t ≥ 16` and `n ≥ t + 1`, `T_n⟨1, 3, 7; t⟩` is Hamiltonian unless
`t ≡ 0 (mod 4)` and `n = t + 2`. -/
theorem toeplitz_hamiltonian_of_even {n t : ℕ} (ht : 16 ≤ t) (he : t % 2 = 0) (hn : t + 1 ≤ n)
    (hx : ¬ (t % 4 = 0 ∧ n = t + 2)) : IsHamiltonian n t := by
  obtain ⟨d, rfl⟩ : ∃ d, n = t + d := ⟨n - t, by omega⟩
  have hH : ∃ tp, HasHC (t + d) t tp := by
    by_cases h1 : d = 1
    · subst h1; exact ⟨_, hasHC_d1⟩
    by_cases h5 : d ≤ 5
    · exact hasHC_of_family certsG_ok (coverG t d (by simp only [tgtG, decide_eq_true_eq]; omega))
    · exact ⟨_, hasHC_large ht he d (by omega)⟩
  obtain ⟨_, s, hs, harc, -⟩ := hH
  exact isHamiltonian_of_hcf hs harc

/-- Conjecture 5.1(i), with the point `n = t + 2`, `t ≡ 0 (mod 4)` excluded: there the graph is
non-Hamiltonian by the paper's Theorem 5.1 (see `not_hamiltonian_t_add_two`). -/
theorem conjecture_5_1_part_i {n t : ℕ} (ht : 16 ≤ t) (he : t % 2 = 0) (hn : t + 1 ≤ n)
    (_hmod : n % 4 = 1 ∨ n % 4 = 2) (hx : ¬ (t % 4 = 0 ∧ n = t + 2)) : IsHamiltonian n t :=
  toeplitz_hamiltonian_of_even ht he hn hx

/-- Conjecture 5.1(ii). -/
theorem conjecture_5_1_part_ii {n t : ℕ} (ht : 16 ≤ t) (ht2 : t % 4 = 2) (hn : t + 1 ≤ n)
    (_hmod : n % 4 = 3) : IsHamiltonian n t :=
  toeplitz_hamiltonian_of_even ht (by omega) hn (by omega)

end MalikQureshiToeplitzHamiltonian
