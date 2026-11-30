import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Complete Realizability of Proper Total Domination Triples
(Chartrand–Salehi–Zhang, `Discrete Math. Lett.` **17**, 2026, Problem 3.1)

This file resolves Problem 3.1 of G. Chartrand, E. Salehi, and P. Zhang,
*Realizability in Proper Total Domination in Graphs*, Discrete Mathematics Letters **17** (2026),
37–44 (DOI `10.47443/dml.2026.029`):

> **Problem 3.1.** Does there exist a triple `a, b, c` with
> `(a, b, c) ∈ {(3, 4, 4), (3, 4, 5), (4, 5, 5), (4, 5, 6)}` or `5 ≤ a ≤ b ≤ 2a - 2` (`b ≤ c`)
> that is not realizable as `(γ_t(G), γ_pt(G), Γ_pt(G))` of a connected graph `G`?

We prove unconditionally that the answer is **No**: every triple in
`{(3, 4, 4), (3, 4, 5), (4, 5, 5), (4, 5, 6)}` and every triple `(a, b, c)` with `5 ≤ a ≤ b ≤ c`
is realizable by an explicit connected finite simple graph (`problem_3_1_resolved`).

Constructions formalized:
1. Four explicit connected graphs on `8`–`9` vertices for `(3,4,4)`, `(3,4,5)`, `(4,5,5)`, `(4,5,6)`.
2. Explicit connected rigid graphs `E₂` (`n = 15`, `(6,6,6)`) and `R₈` (`n = 18`, `(8,8,8)`).
3. Infinite family `O(k)` (`k ≥ 3`) realizing `(2k - 1, 2k - 1, 2k - 1)` (all odd `a ≥ 5`).
4. Infinite family `H(k, p, q)` (`k ≥ 3`, `p + q ≥ 1`) realizing `(2k - 1, 2k - 1 + p, 2k - 1 + p + q)`.
5. Infinite family `Ev(k, p, q)` (`k ≥ 3`, `p + q ≥ 1`) realizing `(2k, 2k + p, 2k + p + q)`.
6. Infinite family `J(3, k)` (`k ≥ 3`) realizing `(2k + 4, 2k + 4, 2k + 4)` (all even `a ≥ 10`).
-/

namespace ProperTotalDominationTriples

/-! ### Core definitions (Chartrand–Salehi–Zhang §1) -/

/-- Number of neighbors of `v` in `S`, denoted `σ_S(v) = |N_G(v) ∩ S|`. -/
def sigma {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ S).card

/-- `S` is a *total dominating set* (TD set) if every vertex has at least one neighbor in `S`. -/
def IsTotalDominating {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ v : V, 0 < sigma G S v

/-- `S` is a *proper total dominating set* (pt-dominating set) if `S` is total dominating and
`σ_S(u) ≠ σ_S(v)` for every edge `uv`. -/
def IsProperTotalDominating {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Prop :=
  IsTotalDominating G S ∧ ∀ u v : V, G.Adj u v → sigma G S u ≠ sigma G S v

/-- `G` realizes `(γ_t, γ_pt, Γ_pt) = (a, b, c)`: `G` is connected, minimum TD size is `a`,
minimum pt-dominating size is `b`, and maximum pt-dominating size is `c`. -/
def RealizesTriple {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b c : ℕ) : Prop :=
  G.Connected ∧
    (∃ S : Finset V, IsTotalDominating G S ∧ S.card = a) ∧
    (∀ S : Finset V, IsTotalDominating G S → a ≤ S.card) ∧
    (∃ S : Finset V, IsProperTotalDominating G S ∧ S.card = b) ∧
    (∃ S : Finset V, IsProperTotalDominating G S ∧ S.card = c) ∧
    (∀ S : Finset V, IsProperTotalDominating G S → b ≤ S.card ∧ S.card ≤ c)

/-- A triple `(a, b, c)` is realizable if some finite connected simple graph realizes it. -/
def IsRealizable (a b c : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    RealizesTriple G a b c

/-! ### Universal helper lemmas (sum representation, Support Lemma, Blade Lemma) -/

private def ind (P : Prop) [Decidable P] : ℕ :=
  if P then 1 else 0

private lemma ind_le_one (P : Prop) [Decidable P] : ind P ≤ 1 := by
  unfold ind; split_ifs <;> omega

private lemma ind_eq_zero {P : Prop} [Decidable P] : ind P = 0 ↔ ¬ P := by
  unfold ind; split_ifs <;> simp_all

private lemma ind_eq_one {P : Prop} [Decidable P] : ind P = 1 ↔ P := by
  unfold ind; split_ifs <;> simp_all

private lemma sigma_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) :
    sigma G S v = ∑ u : V, if G.Adj v u ∧ u ∈ S then 1 else 0 := by
  unfold sigma
  rw [← Finset.card_filter]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

private lemma card_eq_sum_ind {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    S.card = ∑ u : V, ind (u ∈ S) := by
  simp only [ind, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext u
  simp

/-- **Support Lemma:** if `ℓ` has unique neighbor `v`, then every total dominating set contains `v`. -/
lemma mem_of_unique_neighbor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {ℓ v : V}
    (hTD : IsTotalDominating G S) (huniq : ∀ u : V, G.Adj ℓ u → u = v) :
    v ∈ S := by
  have hpos := hTD ℓ
  unfold sigma at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
  rw [← huniq u hu.1]
  exact hu.2

/-- **Blade Lemma:** if `{u, w}` is a blade at `h` (`N(u) = {w, h}`, `N(w) = {u, h}`), then every
pt-dominating set `S` contains `h` and exactly one of `u, w`. -/
lemma blade_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {u w h : V} (hPT : IsProperTotalDominating G S)
    (huw : G.Adj u w) (huh : G.Adj u h) (hwh : G.Adj w h)
    (hne_uw : u ≠ w) (hne_uh : u ≠ h) (hne_wh : w ≠ h)
    (hNu : ∀ x : V, G.Adj u x → x = w ∨ x = h)
    (hNw : ∀ x : V, G.Adj w x → x = u ∨ x = h) :
    h ∈ S ∧ ((u ∈ S ∧ w ∉ S) ∨ (u ∉ S ∧ w ∈ S)) := by
  have hsig_u : sigma G S u = ind (w ∈ S) + ind (h ∈ S) := by
    rw [sigma_eq_sum]
    have hsub : ∀ x : V, (if G.Adj u x ∧ x ∈ S then 1 else 0) =
        (if x = w then ind (w ∈ S) else 0) + (if x = h then ind (h ∈ S) else 0) := by
      intro x
      by_cases hxw : x = w
      · subst hxw; simp [huw, hne_wh, ind]
      · by_cases hxh : x = h
        · subst hxh; simp [huh, hxw, ind]
        · have hna : ¬ G.Adj u x := fun hadj => by rcases hNu x hadj with rfl | rfl <;> contradiction
          simp [hna, hxw, hxh]
    simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, if_false]
  have hsig_w : sigma G S w = ind (u ∈ S) + ind (h ∈ S) := by
    rw [sigma_eq_sum]
    have hsub : ∀ x : V, (if G.Adj w x ∧ x ∈ S then 1 else 0) =
        (if x = u then ind (u ∈ S) else 0) + (if x = h then ind (h ∈ S) else 0) := by
      intro x
      by_cases hxu : x = u
      · subst hxu; simp [huw.symm, hne_uh, ind]
      · by_cases hxh : x = h
        · subst hxh; simp [hwh, hxu, ind]
        · have hna : ¬ G.Adj w x := fun hadj => by rcases hNw x hadj with rfl | rfl <;> contradiction
          simp [hna, hxu, hxh]
    simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, if_false]
  have hne : sigma G S u ≠ sigma G S w := hPT.2 u w huw
  have hpos_u : 0 < sigma G S u := hPT.1 u
  have hpos_w : 0 < sigma G S w := hPT.1 w
  rw [hsig_u, hsig_w] at hne
  rw [hsig_u] at hpos_u
  rw [hsig_w] at hpos_w
  unfold ind at hne hpos_u hpos_w
  by_cases huS : u ∈ S <;> by_cases hwS : w ∈ S <;> by_cases hhS : h ∈ S <;> simp_all

/-! ### Bitmask reflection engine for the 6 finite graphs (`(3,4,4)`, `(3,4,5)`, `(4,5,5)`, `(4,5,6)`, `E₂`, `R₈`) -/

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allPow2 d lo f && allPow2 d (lo + 2 ^ d) f

private lemma allPow2_spec :
    ∀ (d lo : ℕ) (f : ℕ → Bool), allPow2 d lo f = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, f, h, k, hlo, hhi => by
    have hk : k = lo := by omega
    rw [hk]; exact h
  | d + 1, lo, f, h, k, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : k < lo + 2 ^ d
    · exact allPow2_spec d lo f h.1 k hlo hlt
    · exact allPow2_spec d (lo + 2 ^ d) f h.2 k (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private def popcountN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => popcountN k m + if m.testBit k then 1 else 0

private lemma popcountN_eq_card_aux (n : ℕ) (m : ℕ) :
    ∀ k ≤ n, popcountN k m = (Finset.univ.filter fun v : Fin n => v.val < k ∧ m.testBit v.val).card
  | 0, _ => by simp [popcountN]
  | k + 1, hk => by
    rw [popcountN, popcountN_eq_card_aux n m k (by omega)]
    let kFin : Fin n := ⟨k, by omega⟩
    by_cases hbit : m.testBit k = true
    · rw [if_pos hbit]
      have hset :
          (Finset.univ.filter fun v : Fin n => v.val < k + 1 ∧ m.testBit v.val) =
          insert kFin (Finset.univ.filter fun v : Fin n => v.val < k ∧ m.testBit v.val) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hb⟩
          by_cases hvk : v.val = k
          · left; exact Fin.ext hvk
          · right; exact ⟨by omega, hb⟩
        · rintro (rfl | ⟨hlt, hb⟩)
          · exact ⟨by simp [kFin], hbit⟩
          · exact ⟨by omega, hb⟩
      have hnm : kFin ∉ Finset.univ.filter (fun v : Fin n => v.val < k ∧ m.testBit v.val) := by
        simp [kFin]
      rw [hset, Finset.card_insert_of_notMem hnm]
    · rw [if_neg hbit, Nat.add_zero]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hb⟩; exact ⟨by omega, hb⟩
      · rintro ⟨hlt, hb⟩
        refine ⟨?_, hb⟩
        by_contra hge
        have hvk : v.val = k := by omega
        exact hbit (hvk ▸ hb)

private lemma popcountN_eq_card {n : ℕ} (m : ℕ) :
    popcountN n m = (Finset.univ.filter fun v : Fin n => m.testBit v.val).card := by
  rw [popcountN_eq_card_aux n m n (le_refl n)]
  congr 1; ext v; simp

private def maskGraph (n : ℕ) (adj : Fin n → ℕ)
    (hsym : ∀ u v : Fin n, (adj u).testBit v.val = (adj v).testBit u.val)
    (hirr : ∀ v : Fin n, (adj v).testBit v.val = false) : SimpleGraph (Fin n) where
  Adj u v := (adj u).testBit v.val = true
  symm := ⟨fun u v h => by rw [← hsym u v]; exact h⟩
  loopless := ⟨fun v h => by rw [hirr v] at h; exact Bool.false_ne_true h⟩

private instance (n : ℕ) (adj : Fin n → ℕ) (hsym) (hirr) :
    DecidableRel (maskGraph n adj hsym hirr).Adj :=
  fun u v => inferInstanceAs (Decidable ((adj u).testBit v.val = true))

private def maskToFinset (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => m.testBit v.val

private lemma sigma_maskGraph {n : ℕ} (adj : Fin n → ℕ) (hsym) (hirr) (S : Finset (Fin n)) (m : ℕ)
    (hm : ∀ v : Fin n, m.testBit v.val = decide (v ∈ S)) (v : Fin n) :
    sigma (maskGraph n adj hsym hirr) S v = popcountN n (adj v &&& m) := by
  unfold sigma
  rw [popcountN_eq_card]
  congr 1
  ext u
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  simp [maskGraph, Nat.testBit_and, hm u]

private def expandMask {n : ℕ} (forced : ℕ) : List (Fin n) → ℕ → ℕ
  | [], _ => forced
  | v :: vs, bits => (if bits % 2 == 1 then 2 ^ v.val else 0) ||| expandMask forced vs (bits / 2)

private def compressMask {n : ℕ} (S : Finset (Fin n)) : List (Fin n) → ℕ
  | [] => 0
  | v :: vs => (if v ∈ S then 1 else 0) + 2 * compressMask S vs

private lemma compressMask_lt {n : ℕ} (S : Finset (Fin n)) :
    ∀ vs : List (Fin n), compressMask S vs < 2 ^ vs.length
  | [] => by simp [compressMask]
  | v :: vs => by
    simp only [compressMask, List.length_cons, pow_succ']
    have ih := compressMask_lt S vs
    split_ifs <;> omega

private lemma expandMask_testBit {n : ℕ} (forced : ℕ) (S : Finset (Fin n))
    (hforced : ∀ u : Fin n, forced.testBit u.val = true → u ∈ S) :
    ∀ (vs : List (Fin n)) (u : Fin n),
      (expandMask forced vs (compressMask S vs)).testBit u.val =
        (forced.testBit u.val || (decide (u ∈ vs) && decide (u ∈ S)))
  | [], u => by simp [expandMask]
  | v :: vs, u => by
    have hdiv : ((if v ∈ S then 1 else 0) + 2 * compressMask S vs) / 2 = compressMask S vs := by
      split_ifs <;> omega
    have hmod : (((if v ∈ S then 1 else 0) + 2 * compressMask S vs) % 2 == 1) = decide (v ∈ S) := by
      by_cases hv : v ∈ S <;> simp [hv]
    simp only [expandMask, compressMask, Nat.testBit_or, hdiv, hmod]
    rw [expandMask_testBit forced S hforced vs u]
    by_cases huv : u = v
    · subst huv
      by_cases huS : u ∈ S <;> by_cases hf : forced.testBit u.val = true
      · simp [huS, hf, Nat.testBit_two_pow]
      · simp [huS, hf, Nat.testBit_two_pow]
      · exact absurd (hforced u hf) huS
      · simp [huS, hf]
    · have hne : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
      have htb : (if decide (v ∈ S) = true then 2 ^ v.val else 0).testBit u.val = false := by
        split_ifs
        · rw [Nat.testBit_two_pow]; exact beq_eq_false_iff_ne.mpr hne
        · exact Nat.zero_testBit u.val
      rw [htb, Bool.false_or]
      simp [huv]

private def allFin (n : ℕ) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

private lemma allFin_spec {n : ℕ} {p : Fin n → Bool} (h : allFin n p = true) (v : Fin n) :
    p v = true :=
  List.all_eq_true.mp h v (List.mem_finRange v)

private def isTDMask (n : ℕ) (adj : Fin n → ℕ) (m : ℕ) : Bool :=
  allFin n fun v => decide (0 < popcountN n (adj v &&& m))

private def isPTMask (n : ℕ) (adj : Fin n → ℕ) (m : ℕ) : Bool :=
  isTDMask n adj m &&
    allFin n fun u =>
      allFin n fun v =>
        !(adj u).testBit v.val ||
          decide (popcountN n (adj u &&& m) ≠ popcountN n (adj v &&& m))

private lemma connected_of_dist {n : ℕ} (hn : 0 < n) (adj : Fin n → ℕ) (hsym) (hirr)
    (dist : Fin n → ℕ)
    (hstep : allFin n fun v =>
      (v.val == 0) || (List.finRange n).any fun u =>
        (adj u).testBit v.val && decide (dist u < dist v)) :
    (maskGraph n adj hsym hirr).Connected := by
  have hreach : ∀ (d : ℕ) (v : Fin n), dist v ≤ d →
      (maskGraph n adj hsym hirr).Reachable ⟨0, hn⟩ v := by
    intro d
    induction d with
    | zero =>
      intro v hv
      by_cases hv0 : v.val = 0
      · have : v = ⟨0, hn⟩ := Fin.ext hv0
        subst this; exact SimpleGraph.Reachable.refl _
      · have hs := allFin_spec hstep v
        have hfb : (v.val == 0) = false := beq_eq_false_iff_ne.mpr hv0
        rw [hfb, Bool.false_or, List.any_eq_true] at hs
        rcases hs with ⟨u, _, hu⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
        omega
    | succ d ih =>
      intro v hv
      by_cases hv0 : v.val = 0
      · have : v = ⟨0, hn⟩ := Fin.ext hv0
        subst this; exact SimpleGraph.Reachable.refl _
      · have hs := allFin_spec hstep v
        have hfb : (v.val == 0) = false := beq_eq_false_iff_ne.mpr hv0
        rw [hfb, Bool.false_or, List.any_eq_true] at hs
        rcases hs with ⟨u, _, hu⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
        exact (ih u (by omega)).trans (SimpleGraph.Adj.reachable hu.1)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  exact (hreach (dist u) u (le_refl _)).symm.trans (hreach (dist v) v (le_refl _))

private def checkMask (n a b c forced : ℕ) (adj : Fin n → ℕ) (free : List (Fin n)) (bits : ℕ) : Bool :=
  let m := expandMask forced free bits
  (!isTDMask n adj m || decide (a ≤ popcountN n m)) &&
  (!isPTMask n adj m || (decide (b ≤ popcountN n m) && decide (popcountN n m ≤ c)))

private lemma realizesTriple_of_bitmask_cert {n a b c : ℕ} (hn : 0 < n) (adj : Fin n → ℕ)
    (hsym : ∀ u v : Fin n, (adj u).testBit v.val = (adj v).testBit u.val)
    (hirr : ∀ v : Fin n, (adj v).testBit v.val = false)
    (dist : Fin n → ℕ)
    (hstep : allFin n fun v =>
      (v.val == 0) || (List.finRange n).any fun u =>
        (adj u).testBit v.val && decide (dist u < dist v))
    (forced : ℕ) (free : List (Fin n))
    (hforcedLeaf : allFin n fun u =>
      !forced.testBit u.val || (List.finRange n).any fun ℓ =>
        allFin n fun x => (adj ℓ).testBit x.val == (x.val == u.val))
    (hcover : allFin n fun u => forced.testBit u.val || free.contains u)
    (wTD wMin wMax : ℕ)
    (hwTD : isTDMask n adj wTD = true ∧ popcountN n wTD = a)
    (hwMin : isPTMask n adj wMin = true ∧ popcountN n wMin = b)
    (hwMax : isPTMask n adj wMax = true ∧ popcountN n wMax = c)
    (hbound : ∀ bits < 2 ^ free.length, checkMask n a b c forced adj free bits = true) :
    RealizesTriple (maskGraph n adj hsym hirr) a b c := by
  let G := maskGraph n adj hsym hirr
  have hTD_of : ∀ m, isTDMask n adj m = true → IsTotalDominating G (maskToFinset n m) := by
    intro m hm v
    have h1 := decide_eq_true_eq.mp (allFin_spec hm v)
    rw [sigma_maskGraph adj hsym hirr (maskToFinset n m) m (fun u => by simp [maskToFinset])]
    exact h1
  have hPT_of : ∀ m, isPTMask n adj m = true → IsProperTotalDominating G (maskToFinset n m) := by
    intro m hm
    simp only [isPTMask, Bool.and_eq_true] at hm
    refine ⟨hTD_of m hm.1, fun u v huv => ?_⟩
    have h1 := allFin_spec (allFin_spec hm.2 u) v
    have huv' : (adj u).testBit v.val = true := huv
    rw [huv'] at h1
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    rw [sigma_maskGraph adj hsym hirr (maskToFinset n m) m (fun x => by simp [maskToFinset]),
      sigma_maskGraph adj hsym hirr (maskToFinset n m) m (fun x => by simp [maskToFinset])]
    exact h1
  have hcard_of : ∀ m, (maskToFinset n m).card = popcountN n m := fun m =>
    (popcountN_eq_card m).symm
  have hforced_sub : ∀ S : Finset (Fin n), IsTotalDominating G S →
      ∀ u : Fin n, forced.testBit u.val = true → u ∈ S := by
    intro S hTD u hfu
    have hl := allFin_spec hforcedLeaf u
    rw [hfu] at hl
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at hl
    rcases hl with ⟨ℓ, _, hℓ⟩
    refine mem_of_unique_neighbor G hTD (ℓ := ℓ) fun x hx => ?_
    have hx' := beq_iff_eq.mp (allFin_spec hℓ x)
    have hxa : (adj ℓ).testBit x.val = true := hx
    rw [hxa] at hx'
    exact Fin.ext (beq_iff_eq.mp hx'.symm)
  have hmatch : ∀ S : Finset (Fin n), IsTotalDominating G S →
      ∀ u : Fin n, (expandMask forced free (compressMask S free)).testBit u.val = decide (u ∈ S) := by
    intro S hTD u
    rw [expandMask_testBit forced S (hforced_sub S hTD) free u]
    have hc := allFin_spec hcover u
    simp only [Bool.or_eq_true, List.contains_eq_mem] at hc
    rcases hc with hfu | hufree
    · rw [hfu, Bool.true_or]
      exact (decide_eq_true (hforced_sub S hTD u hfu)).symm
    · by_cases hfu : forced.testBit u.val = true
      · rw [hfu, Bool.true_or]
        exact (decide_eq_true (hforced_sub S hTD u hfu)).symm
      · have hfb : forced.testBit u.val = false := Bool.eq_false_iff.mpr hfu
        rw [hfb, Bool.false_or, hufree, Bool.true_and]
  have hcardS : ∀ S : Finset (Fin n), IsTotalDominating G S →
      popcountN n (expandMask forced free (compressMask S free)) = S.card := by
    intro S hTD
    rw [popcountN_eq_card]
    congr 1; ext u
    simp [hmatch S hTD u]
  have hTD_to : ∀ S : Finset (Fin n), IsTotalDominating G S →
      isTDMask n adj (expandMask forced free (compressMask S free)) = true := by
    intro S hTD
    rw [isTDMask, allFin, List.all_eq_true]
    intro v _
    have hpos := hTD v
    rw [sigma_maskGraph adj hsym hirr S _ (hmatch S hTD)] at hpos
    exact decide_eq_true hpos
  have hPT_to : ∀ S : Finset (Fin n), IsProperTotalDominating G S →
      isPTMask n adj (expandMask forced free (compressMask S free)) = true := by
    intro S hPT
    simp only [isPTMask, Bool.and_eq_true]
    refine ⟨hTD_to S hPT.1, ?_⟩
    rw [allFin, List.all_eq_true]; intro u _
    rw [allFin, List.all_eq_true]; intro v _
    by_cases huv : (adj u).testBit v.val = true
    · have hne := hPT.2 u v huv
      rw [sigma_maskGraph adj hsym hirr S _ (hmatch S hPT.1),
        sigma_maskGraph adj hsym hirr S _ (hmatch S hPT.1)] at hne
      simp [huv, hne]
    · have hf : (adj u).testBit v.val = false := Bool.eq_false_iff.mpr huv
      simp [hf]
  refine ⟨connected_of_dist hn adj hsym hirr dist hstep,
    ⟨maskToFinset n wTD, hTD_of wTD hwTD.1, (hcard_of wTD).trans hwTD.2⟩,
    ?_,
    ⟨maskToFinset n wMin, hPT_of wMin hwMin.1, (hcard_of wMin).trans hwMin.2⟩,
    ⟨maskToFinset n wMax, hPT_of wMax hwMax.1, (hcard_of wMax).trans hwMax.2⟩,
    ?_⟩
  · intro S hTD
    have hb := hbound (compressMask S free) (compressMask_lt S free)
    unfold checkMask at hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
    rw [hTD_to S hTD] at hb
    have hle : a ≤ popcountN n (expandMask forced free (compressMask S free)) := by
      rcases hb.1 with h | h
      · exact absurd h (by decide)
      · exact h
    rwa [hcardS S hTD] at hle
  · intro S hPT
    have hb := hbound (compressMask S free) (compressMask_lt S free)
    unfold checkMask at hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
    rw [hPT_to S hPT] at hb
    have hlu : b ≤ popcountN n (expandMask forced free (compressMask S free)) ∧
        popcountN n (expandMask forced free (compressMask S free)) ≤ c := by
      rcases hb.2 with h | h
      · exact absurd h (by decide)
      · exact h
    rwa [hcardS S hPT.1] at hlu

/-! ### Instantiations for the 6 finite witnesses -/

private def adj344 : Fin 8 → ℕ
  | 0 => 240 | 1 => 48 | 2 => 80 | 3 => 96 | 4 => 135 | 5 => 139 | 6 => 141 | 7 => 113
private def dist344 : Fin 8 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1

private lemma bound344_0 : allPow2 7 0 (checkMask 8 3 4 4 0 adj344 (List.finRange 8)) = true := by decide
private lemma bound344_1 : allPow2 7 128 (checkMask 8 3 4 4 0 adj344 (List.finRange 8)) = true := by decide

/-- `(3, 4, 4)` is realizable (order 8). -/
theorem realizable_3_4_4 : IsRealizable 3 4 4 := by
  refine ⟨Fin 8, inferInstance, inferInstance, maskGraph 8 adj344 (by decide) (by decide), inferInstance, ?_⟩
  refine realizesTriple_of_bitmask_cert (by decide) adj344 (by decide) (by decide) dist344
    (by decide) 0 (List.finRange 8) (by decide) (by decide) 49 113 113
    (by decide) (by decide) (by decide) ?_
  intro bits hbits
  simp only [List.length_finRange] at hbits
  by_cases h0 : bits < 128
  · exact allPow2_spec 7 0 _ bound344_0 bits (by omega) (by omega)
  · exact allPow2_spec 7 128 _ bound344_1 bits (by omega) (by omega)

private def adj345 : Fin 9 → ℕ
  | 0 => 496 | 1 => 80 | 2 => 96 | 3 => 384 | 4 => 387 | 5 => 389 | 6 => 263 | 7 => 57 | 8 => 121
private def dist345 : Fin 9 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1

private lemma bound345_0 : allPow2 7 0 (checkMask 9 3 4 5 0 adj345 (List.finRange 9)) = true := by decide
private lemma bound345_1 : allPow2 7 128 (checkMask 9 3 4 5 0 adj345 (List.finRange 9)) = true := by decide
private lemma bound345_2 : allPow2 7 256 (checkMask 9 3 4 5 0 adj345 (List.finRange 9)) = true := by decide
private lemma bound345_3 : allPow2 7 384 (checkMask 9 3 4 5 0 adj345 (List.finRange 9)) = true := by decide

/-- `(3, 4, 5)` is realizable (order 9). -/
theorem realizable_3_4_5 : IsRealizable 3 4 5 := by
  refine ⟨Fin 9, inferInstance, inferInstance, maskGraph 9 adj345 (by decide) (by decide), inferInstance, ?_⟩
  refine realizesTriple_of_bitmask_cert (by decide) adj345 (by decide) (by decide) dist345
    (by decide) 0 (List.finRange 9) (by decide) (by decide) 193 368 313
    (by decide) (by decide) (by decide) ?_
  intro bits hbits
  simp only [List.length_finRange] at hbits
  by_cases h0 : bits < 128
  · exact allPow2_spec 7 0 _ bound345_0 bits (by omega) (by omega)
  by_cases h1 : bits < 256
  · exact allPow2_spec 7 128 _ bound345_1 bits (by omega) (by omega)
  by_cases h2 : bits < 384
  · exact allPow2_spec 7 256 _ bound345_2 bits (by omega) (by omega)
  exact allPow2_spec 7 384 _ bound345_3 bits (by omega) (by omega)

private def adj455 : Fin 8 → ℕ
  | 0 => 208 | 1 => 224 | 2 => 64 | 3 => 128 | 4 => 1 | 5 => 2 | 6 => 135 | 7 => 75
private def dist455 : Fin 8 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 1 | 7 => 1
private def free455 : List (Fin 8) := [2, 3, 4, 5]

private lemma bound455 : allPow2 4 0 (checkMask 8 4 5 5 195 adj455 free455) = true := by decide

/-- `(4, 5, 5)` is realizable (order 8). -/
theorem realizable_4_5_5 : IsRealizable 4 5 5 := by
  refine ⟨Fin 8, inferInstance, inferInstance, maskGraph 8 adj455 (by decide) (by decide), inferInstance, ?_⟩
  refine realizesTriple_of_bitmask_cert (by decide) adj455 (by decide) (by decide) dist455
    (by decide) 195 free455 (by decide) (by decide) 195 199 199
    (by decide) (by decide) (by decide) ?_
  intro bits hbits
  exact allPow2_spec 4 0 _ bound455 bits (by omega) (by simpa [free455] using hbits)

private def adj456 : Fin 8 → ℕ
  | 0 => 48 | 1 => 80 | 2 => 96 | 3 => 192 | 4 => 131 | 5 => 133 | 6 => 14 | 7 => 56
private def dist456 : Fin 8 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 1 | 6 => 3 | 7 => 2

private lemma bound456_0 : allPow2 7 0 (checkMask 8 4 5 6 0 adj456 (List.finRange 8)) = true := by decide
private lemma bound456_1 : allPow2 7 128 (checkMask 8 4 5 6 0 adj456 (List.finRange 8)) = true := by decide

/-- `(4, 5, 6)` is realizable (order 8). -/
theorem realizable_4_5_6 : IsRealizable 4 5 6 := by
  refine ⟨Fin 8, inferInstance, inferInstance, maskGraph 8 adj456 (by decide) (by decide), inferInstance, ?_⟩
  refine realizesTriple_of_bitmask_cert (by decide) adj456 (by decide) (by decide) dist456
    (by decide) 0 (List.finRange 8) (by decide) (by decide) 83 248 126
    (by decide) (by decide) (by decide) ?_
  intro bits hbits
  simp only [List.length_finRange] at hbits
  by_cases h0 : bits < 128
  · exact allPow2_spec 7 0 _ bound456_0 bits (by omega) (by omega)
  · exact allPow2_spec 7 128 _ bound456_1 bits (by omega) (by omega)

private def adjE2 : Fin 15 → ℕ
  | 0 => 22588 | 1 => 22620 | 2 => 23683 | 3 => 23811 | 4 => 24067
  | 5 => 1 | 6 => 2 | 7 => 4 | 8 => 8 | 9 => 16
  | 10 => 20508 | 11 => 31 | 12 => 25631 | 13 => 4096 | _ => 5151
private def distE2 : Fin 15 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 3 | 7 => 2
  | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 1 | 12 => 1 | 13 => 2 | _ => 1
private def freeE2 : List (Fin 15) := [5, 6, 7, 8, 9, 10, 11, 13, 14]

private lemma boundE2_0 : allPow2 7 0 (checkMask 15 6 6 6 4127 adjE2 freeE2) = true := by decide
private lemma boundE2_1 : allPow2 7 128 (checkMask 15 6 6 6 4127 adjE2 freeE2) = true := by decide
private lemma boundE2_2 : allPow2 7 256 (checkMask 15 6 6 6 4127 adjE2 freeE2) = true := by decide
private lemma boundE2_3 : allPow2 7 384 (checkMask 15 6 6 6 4127 adjE2 freeE2) = true := by decide

/-- `(6, 6, 6)` is realizable (`E₂`, order 15). -/
theorem realizable_6_6_6 : IsRealizable 6 6 6 := by
  refine ⟨Fin 15, inferInstance, inferInstance, maskGraph 15 adjE2 (by decide) (by decide), inferInstance, ?_⟩
  refine realizesTriple_of_bitmask_cert (by decide) adjE2 (by decide) (by decide) distE2
    (by decide) 4127 freeE2 (by decide) (by decide) 4127 4127 4127
    (by decide) (by decide) (by decide) ?_
  intro bits hbits
  have hlt : bits < 512 := by simpa [freeE2] using hbits
  by_cases h0 : bits < 128
  · exact allPow2_spec 7 0 _ boundE2_0 bits (by omega) (by omega)
  by_cases h1 : bits < 256
  · exact allPow2_spec 7 128 _ boundE2_1 bits (by omega) (by omega)
  by_cases h2 : bits < 384
  · exact allPow2_spec 7 256 _ boundE2_2 bits (by omega) (by omega)
  exact allPow2_spec 7 384 _ boundE2_3 bits (by omega) (by omega)

private def adjR8 : Fin 18 → ℕ
  | 0 => 196960 | 1 => 197280 | 2 => 132256 | 3 => 2240 | 4 => 4288
  | 5 => 204807 | 6 => 81945 | 7 => 163870
  | 8 => 1 | 9 => 2 | 10 => 4 | 11 => 8 | 12 => 16 | 13 => 32 | 14 => 64 | 15 => 128
  | 16 => 99 | _ => 167
private def distR8 : Fin 18 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 1 | 6 => 1 | 7 => 2
  | 8 => 1 | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3 | 13 => 2 | 14 => 2 | 15 => 3
  | 16 => 1 | _ => 1
private def freeR8 : List (Fin 18) := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

private lemma boundR8_0 : allPow2 7 0 (checkMask 18 8 8 8 255 adjR8 freeR8) = true := by decide
private lemma boundR8_1 : allPow2 7 128 (checkMask 18 8 8 8 255 adjR8 freeR8) = true := by decide
private lemma boundR8_2 : allPow2 7 256 (checkMask 18 8 8 8 255 adjR8 freeR8) = true := by decide
private lemma boundR8_3 : allPow2 7 384 (checkMask 18 8 8 8 255 adjR8 freeR8) = true := by decide
private lemma boundR8_4 : allPow2 7 512 (checkMask 18 8 8 8 255 adjR8 freeR8) = true := by decide
private lemma boundR8_5 : allPow2 7 640 (checkMask 18 8 8 8 255 adjR8 freeR8) = true := by decide
private lemma boundR8_6 : allPow2 7 768 (checkMask 18 8 8 8 255 adjR8 freeR8) = true := by decide
private lemma boundR8_7 : allPow2 7 896 (checkMask 18 8 8 8 255 adjR8 freeR8) = true := by decide

/-- `(8, 8, 8)` is realizable (`R₈`, order 18). -/
theorem realizable_8_8_8 : IsRealizable 8 8 8 := by
  refine ⟨Fin 18, inferInstance, inferInstance, maskGraph 18 adjR8 (by decide) (by decide), inferInstance, ?_⟩
  refine realizesTriple_of_bitmask_cert (by decide) adjR8 (by decide) (by decide) distR8
    (by decide) 255 freeR8 (by decide) (by decide) 255 255 255
    (by decide) (by decide) (by decide) ?_
  intro bits hbits
  have hlt : bits < 1024 := by simpa [freeR8] using hbits
  by_cases h0 : bits < 128
  · exact allPow2_spec 7 0 _ boundR8_0 bits (by omega) (by omega)
  by_cases h1 : bits < 256
  · exact allPow2_spec 7 128 _ boundR8_1 bits (by omega) (by omega)
  by_cases h2 : bits < 384
  · exact allPow2_spec 7 256 _ boundR8_2 bits (by omega) (by omega)
  by_cases h3 : bits < 512
  · exact allPow2_spec 7 384 _ boundR8_3 bits (by omega) (by omega)
  by_cases h4 : bits < 640
  · exact allPow2_spec 7 512 _ boundR8_4 bits (by omega) (by omega)
  by_cases h5 : bits < 768
  · exact allPow2_spec 7 640 _ boundR8_5 bits (by omega) (by omega)
  by_cases h6 : bits < 896
  · exact allPow2_spec 7 768 _ boundR8_6 bits (by omega) (by omega)
  exact allPow2_spec 7 896 _ boundR8_7 bits (by omega) (by omega)

/-! ### Family 1: `O(k)` realizing `(2k - 1, 2k - 1, 2k - 1)` for all `k ≥ 3` -/

private inductive OVert (k : ℕ)
  | a (i : Fin (k - 1))
  | b (j : Fin k)
  | la (i : Fin (k - 1))
  | lb (j : Fin k)
  | t
  | z
  deriving DecidableEq

private def OVert.equivSum (k : ℕ) :
    OVert k ≃ Fin (k - 1) ⊕ Fin k ⊕ Fin (k - 1) ⊕ Fin k ⊕ Unit ⊕ Unit where
  toFun
    | .a i => .inl i
    | .b j => .inr (.inl j)
    | .la i => .inr (.inr (.inl i))
    | .lb j => .inr (.inr (.inr (.inl j)))
    | .t => .inr (.inr (.inr (.inr (.inl ()))))
    | .z => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl i => .a i
    | .inr (.inl j) => .b j
    | .inr (.inr (.inl i)) => .la i
    | .inr (.inr (.inr (.inl j))) => .lb j
    | .inr (.inr (.inr (.inr (.inl ())))) => .t
    | .inr (.inr (.inr (.inr (.inr ())))) => .z
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with i | (j | (i | (j | (u | u))))
    · rfl
    · rfl
    · rfl
    · rfl
    · cases u; rfl
    · cases u; rfl

private instance (k : ℕ) : Fintype (OVert k) := Fintype.ofEquiv _ (OVert.equivSum k).symm

private lemma OVert.sum_univ {k : ℕ} (f : OVert k → ℕ) :
    ∑ v : OVert k, f v =
      (∑ i : Fin (k - 1), f (.a i)) + (∑ j : Fin k, f (.b j)) +
      (∑ i : Fin (k - 1), f (.la i)) + (∑ j : Fin k, f (.lb j)) +
      f .t + f .z := by
  rw [← (OVert.equivSum k).symm.sum_comp]
  simp only [OVert.equivSum, Equiv.coe_fn_symm_mk, Fintype.sum_sum_type, Fintype.sum_unique] <;> omega

private def OAdj {k : ℕ} : OVert k → OVert k → Prop
  | .a _, .b _ => True
  | .b _, .a _ => True
  | .a i, .la i' => i = i'
  | .la i', .a i => i = i'
  | .b j, .lb j' => j = j'
  | .lb j', .b j => j = j'
  | .b _, .t => True
  | .t, .b _ => True
  | .a _, .z => True
  | .z, .a _ => True
  | .b j, .z => j.val < 2
  | .z, .b j => j.val < 2
  | _, _ => False

private instance (k : ℕ) : DecidableRel (@OAdj k) := by
  intro u v; cases u <;> cases v <;> simp only [OAdj] <;> infer_instance

private abbrev OGraph (k : ℕ) : SimpleGraph (OVert k) where
  Adj := OAdj
  symm := ⟨fun u v h => by cases u <;> cases v <;> simpa [OAdj] using h⟩
  loopless := ⟨fun v h => by cases v <;> simp [OAdj] at h⟩

private instance (k : ℕ) : DecidableRel (OGraph k).Adj :=
  inferInstanceAs (DecidableRel (@OAdj k))

@[local simp] private def isCoreO {k : ℕ} : OVert k → Bool
  | .a _ | .b _ => true
  | _ => false

private def coreO (k : ℕ) : Finset (OVert k) :=
  Finset.univ.filter fun v => isCoreO v = true

private lemma mem_coreO {k : ℕ} (v : OVert k) :
    v ∈ coreO k ↔ isCoreO v = true := by
  unfold coreO
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_coreO {k : ℕ} (hk : 3 ≤ k) : (coreO k).card = 2 * k - 1 := by
  rw [card_eq_sum_ind, OVert.sum_univ]
  simp [mem_coreO, ind] <;> omega

private lemma OGraph_connected {k : ℕ} (hk : 3 ≤ k) : (OGraph k).Connected := by
  let b0 : OVert k := .b ⟨0, by omega⟩
  have hreach : ∀ v : OVert k, (OGraph k).Reachable .t v := by
    intro v
    have htb0 : (OGraph k).Adj .t b0 := trivial
    cases v with
    | t => exact SimpleGraph.Reachable.refl _
    | b j => exact SimpleGraph.Adj.reachable (show (OGraph k).Adj .t (.b j) from trivial)
    | lb j =>
      exact (SimpleGraph.Adj.reachable (show (OGraph k).Adj .t (.b j) from trivial)).trans
        (SimpleGraph.Adj.reachable (show (OGraph k).Adj (.b j) (.lb j) from rfl))
    | a i =>
      exact (SimpleGraph.Adj.reachable htb0).trans
        (SimpleGraph.Adj.reachable (show (OGraph k).Adj b0 (.a i) from trivial))
    | la i =>
      exact ((SimpleGraph.Adj.reachable htb0).trans
        (SimpleGraph.Adj.reachable (show (OGraph k).Adj b0 (.a i) from trivial))).trans
        (SimpleGraph.Adj.reachable (show (OGraph k).Adj (.a i) (.la i) from rfl))
    | z =>
      exact (SimpleGraph.Adj.reachable htb0).trans
        (SimpleGraph.Adj.reachable (show (OGraph k).Adj b0 .z by simp [OGraph, OAdj, b0]))
  have : Nonempty (OVert k) := ⟨.t⟩
  exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)

private lemma coreO_sub_of_TD {k : ℕ} {S : Finset (OVert k)} (hTD : IsTotalDominating (OGraph k) S) :
    coreO k ⊆ S := by
  intro v hv
  rw [mem_coreO] at hv
  cases v with
  | a i =>
    refine mem_of_unique_neighbor (OGraph k) hTD (ℓ := .la i) fun u hu => ?_
    cases u <;> simp [OGraph, OAdj] at hu; exact congrArg OVert.a hu
  | b j =>
    refine mem_of_unique_neighbor (OGraph k) hTD (ℓ := .lb j) fun u hu => ?_
    cases u <;> simp [OGraph, OAdj] at hu; exact congrArg OVert.b hu
  | _ => simp [isCoreO] at hv

private noncomputable def weight (P : Prop) : ℕ := by
  classical
  exact if P then 1 else 0

private lemma weight_ite (P : Prop) [Decidable P] : weight P = (if P then 1 else 0) := by
  by_cases h : P <;> simp [weight, h]

private lemma sigma_eq_weight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) :
    sigma G S v = ∑ u : V, weight (G.Adj v u ∧ u ∈ S) := by
  rw [sigma_eq_sum]
  exact Finset.sum_congr rfl fun u _ => (weight_ite _).symm

private lemma count_fin_lt2 {k : ℕ} (hk : 3 ≤ k) :
    (∑ j : Fin k, if j.val < 2 then 1 else 0) = 2 := by
  have h1 : ∀ j : Fin k, (if j.val < 2 then 1 else 0) =
      (if j = ⟨0, by omega⟩ then 1 else 0) + (if j = ⟨1, by omega⟩ then 1 else 0) := by
    intro j
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0; simp
    · by_cases h1 : j = ⟨1, by omega⟩
      · subst h1; simp
      · have hge : ¬ j.val < 2 := by
          intro hlt
          have : j.val = 0 ∨ j.val = 1 := by omega
          rcases this with h | h
          · exact h0 (Fin.ext h)
          · exact h1 (Fin.ext h)
        simp [h0, h1, hge]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma count_fin_lt3 {k : ℕ} (hk : 3 ≤ k) :
    (∑ j : Fin k, if j.val < 3 then 1 else 0) = 3 := by
  have h1 : ∀ j : Fin k, (if j.val < 3 then 1 else 0) =
      (if j = ⟨0, by omega⟩ then 1 else 0) + (if j = ⟨1, by omega⟩ then 1 else 0) +
      (if j = ⟨2, by omega⟩ then 1 else 0) := by
    intro j
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0; simp
    · by_cases h1 : j = ⟨1, by omega⟩
      · subst h1; simp
      · by_cases h2 : j = ⟨2, by omega⟩
        · subst h2; simp
        · have hge : ¬ j.val < 3 := by
            intro hlt
            have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
            rcases this with h | h | h
            · exact h0 (Fin.ext h)
            · exact h1 (Fin.ext h)
            · exact h2 (Fin.ext h)
          simp [h0, h1, h2, hge]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma O_sigma_of_core {k : ℕ} (hk : 3 ≤ k) {S : Finset (OVert k)} (hcore : coreO k ⊆ S) :
    (∀ i, sigma (OGraph k) S (.a i) = k + ind (.la i ∈ S) + ind (.z ∈ S)) ∧
    (∀ j, sigma (OGraph k) S (.b j) = (k - 1) + ind (.lb j ∈ S) + ind (.t ∈ S) +
      if j.val < 2 then ind (.z ∈ S) else 0) ∧
    (∀ i, sigma (OGraph k) S (.la i) = 1) ∧
    (∀ j, sigma (OGraph k) S (.lb j) = 1) ∧
    sigma (OGraph k) S .t = k ∧
    sigma (OGraph k) S .z = k + 1 := by
  have haS : ∀ i, OVert.a i ∈ S := fun i => hcore (by simp [mem_coreO])
  have hbS : ∀ j, OVert.b j ∈ S := fun j => hcore (by simp [mem_coreO])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [sigma_eq_weight, OVert.sum_univ]
    simp only [OAdj, true_and, false_and]
    simp [weight_ite, hbS, ind, ite_and, Finset.sum_ite_eq] <;> omega
  · intro j
    rw [sigma_eq_weight, OVert.sum_univ]
    simp only [OAdj, true_and, false_and]
    simp [weight_ite, haS, ind, ite_and, Finset.sum_ite_eq] <;> split_ifs <;> omega
  · intro i
    rw [sigma_eq_weight, OVert.sum_univ]
    simp only [OAdj, false_and]
    simp [weight_ite, haS]
  · intro j
    rw [sigma_eq_weight, OVert.sum_univ]
    simp only [OAdj, false_and]
    simp [weight_ite, hbS]
  · rw [sigma_eq_weight, OVert.sum_univ]
    simp only [OAdj, true_and, false_and]
    simp [weight_ite, hbS]
  · rw [sigma_eq_weight, OVert.sum_univ]
    simp only [OAdj, true_and, false_and]
    simp only [weight_ite, haS, hbS, and_true, if_true, if_false,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, add_zero, zero_add]
    rw [count_fin_lt2 hk]
    omega

/-- **Theorem O:** For every `k ≥ 3`, `O(k)` realizes `(2k - 1, 2k - 1, 2k - 1)`. -/
theorem realizable_odd_rigid (k : ℕ) (hk : 3 ≤ k) :
    IsRealizable (2 * k - 1) (2 * k - 1) (2 * k - 1) := by
  refine ⟨OVert k, inferInstance, inferInstance, OGraph k, inferInstance, ?_⟩
  have hcorePT : IsProperTotalDominating (OGraph k) (coreO k) := by
    obtain ⟨sa, sb, sla, slb, st, sz⟩ := O_sigma_of_core hk (Finset.Subset.refl _)
    have hnot : (∀ i, OVert.la i ∉ coreO k) ∧ (∀ j, OVert.lb j ∉ coreO k) ∧
        OVert.t ∉ coreO k ∧ OVert.z ∉ coreO k := by
      refine ⟨fun i => by simp [mem_coreO], fun j => by simp [mem_coreO], by simp [mem_coreO], by simp [mem_coreO]⟩
    have hval : (∀ i, sigma (OGraph k) (coreO k) (.a i) = k) ∧
        (∀ j, sigma (OGraph k) (coreO k) (.b j) = k - 1) ∧
        (∀ i, sigma (OGraph k) (coreO k) (.la i) = 1) ∧
        (∀ j, sigma (OGraph k) (coreO k) (.lb j) = 1) ∧
        sigma (OGraph k) (coreO k) .t = k ∧
        sigma (OGraph k) (coreO k) .z = k + 1 := by
      refine ⟨fun i => by rw [sa, ind_eq_zero.mpr (hnot.1 i), ind_eq_zero.mpr hnot.2.2.2]; omega,
        fun j => by rw [sb, ind_eq_zero.mpr (hnot.2.1 j), ind_eq_zero.mpr hnot.2.2.1,
          ind_eq_zero.mpr hnot.2.2.2]; split_ifs <;> omega,
        sla, slb, st, sz⟩
    refine ⟨fun v => ?_, fun u v huv => ?_⟩
    · cases v with
      | a i => rw [hval.1]; omega
      | b j => rw [hval.2.1]; omega
      | la i => rw [hval.2.2.1]; omega
      | lb j => rw [hval.2.2.2.1]; omega
      | t => rw [hval.2.2.2.2.1]; omega
      | z => rw [hval.2.2.2.2.2]; omega
    · cases u <;> cases v <;> simp only [OGraph, OAdj] at huv
      all_goals try exact False.elim huv
      all_goals simp only [hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1, hval.2.2.2.2.2]
      all_goals omega
  have huniq : ∀ S : Finset (OVert k), IsProperTotalDominating (OGraph k) S → S = coreO k := by
    intro S hPT
    have hcore := coreO_sub_of_TD hPT.1
    obtain ⟨sa, sb, _, _, st, sz⟩ := O_sigma_of_core hk hcore
    have hlam_a : ∀ i, ind (.la i ∈ S) = ind (.z ∈ S) := fun i => by
      have hne := hPT.2 (.a i) .z trivial
      rw [sa, sz] at hne
      have h1 := ind_le_one (OVert.la i ∈ S)
      have h2 := ind_le_one (OVert.z ∈ S)
      omega
    have hz0 : ind (.z ∈ S) = 0 := by
      by_contra hne
      have hz1 : ind (.z ∈ S) = 1 := by have := ind_le_one (OVert.z ∈ S); omega
      let a0 : Fin (k - 1) := ⟨0, by omega⟩
      let b0 : Fin k := ⟨0, by omega⟩
      have h1 := hPT.2 (.b b0) .t trivial
      have h2 := hPT.2 (.b b0) .z (by simp [OGraph, OAdj, b0])
      have h3 := hPT.2 (.b b0) (.a a0) trivial
      rw [sb, st] at h1
      rw [sb, sz] at h2
      rw [sb, sa, hlam_a a0] at h3
      have hl := ind_le_one (OVert.lb b0 ∈ S)
      have ht := ind_le_one (OVert.t ∈ S)
      simp only [if_pos (show b0.val < 2 from Nat.zero_lt_succ _)] at h1 h2 h3
      omega
    have ht0 : ind (.t ∈ S) = 0 := by
      let b0 : Fin k := ⟨0, by omega⟩
      have h1 := hPT.2 (.b b0) .t trivial
      have h2 := hPT.2 (.b b0) .z (by simp [OGraph, OAdj, b0])
      rw [sb, st] at h1; rw [sb, sz] at h2
      simp only [if_pos (show b0.val < 2 from Nat.zero_lt_succ _), hz0] at h1 h2
      have hl := ind_le_one (OVert.lb b0 ∈ S)
      have ht := ind_le_one (OVert.t ∈ S)
      omega
    have hlb0 : ∀ j, ind (.lb j ∈ S) = 0 := fun j => by
      have h1 := hPT.2 (.b j) .t trivial
      rw [sb, st, ht0, hz0] at h1
      have hl := ind_le_one (OVert.lb j ∈ S)
      split_ifs at h1 <;> omega
    ext v
    constructor
    · intro hvS
      cases v with
      | a i => simp [mem_coreO]
      | b j => simp [mem_coreO]
      | la i =>
        have : OVert.la i ∉ S := ind_eq_zero.mp (by rw [hlam_a i, hz0])
        exact absurd hvS this
      | lb j =>
        have : OVert.lb j ∉ S := ind_eq_zero.mp (hlb0 j)
        exact absurd hvS this
      | t => exact absurd hvS (ind_eq_zero.mp ht0)
      | z => exact absurd hvS (ind_eq_zero.mp hz0)
    · exact fun hv => hcore hv
  refine ⟨OGraph_connected hk,
    ⟨coreO k, hcorePT.1, card_coreO hk⟩,
    fun S hTD => by rw [← card_coreO hk]; exact Finset.card_le_card (coreO_sub_of_TD hTD),
    ⟨coreO k, hcorePT, card_coreO hk⟩,
    ⟨coreO k, hcorePT, card_coreO hk⟩,
    fun S hPT => by rw [huniq S hPT, card_coreO hk]; exact ⟨le_refl _, le_refl _⟩⟩

/-! ### Family 2: `H(k, p, q)` realizing `(2k - 1, 2k - 1 + p, 2k - 1 + p + q)` (`k ≥ 3`, `p + q ≥ 1`) -/

private inductive HVert (k p q : ℕ)
  | a0
  | aRest (i : Fin (k - 2))
  | b (j : Fin k)
  | laRest (i : Fin (k - 2))
  | lb (j : Fin k)
  | t
  | w
  | blade (r : Fin p) (side : Bool)
  | leaf0 (s : Fin q)
  deriving DecidableEq

private def HVert.equivSum (k p q : ℕ) :
    HVert k p q ≃
      Unit ⊕ Fin (k - 2) ⊕ Fin k ⊕ Fin (k - 2) ⊕ Fin k ⊕ Unit ⊕ Unit ⊕ (Fin p × Bool) ⊕ Fin q where
  toFun
    | .a0 => .inl ()
    | .aRest i => .inr (.inl i)
    | .b j => .inr (.inr (.inl j))
    | .laRest i => .inr (.inr (.inr (.inl i)))
    | .lb j => .inr (.inr (.inr (.inr (.inl j))))
    | .t => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .w => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | .blade r s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, s))))))))
    | .leaf0 s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))
  invFun
    | .inl () => .a0
    | .inr (.inl i) => .aRest i
    | .inr (.inr (.inl j)) => .b j
    | .inr (.inr (.inr (.inl i))) => .laRest i
    | .inr (.inr (.inr (.inr (.inl j)))) => .lb j
    | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .t
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .w
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, s)))))))) => .blade r s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s))))))) => .leaf0 s
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with u | (i | (j | (i | (j | (u | (u | (⟨r, s⟩ | s)))))))
    · cases u; rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · cases u; rfl
    · cases u; rfl
    · rfl
    · rfl

private instance (k p q : ℕ) : Fintype (HVert k p q) :=
  Fintype.ofEquiv _ (HVert.equivSum k p q).symm

private lemma HVert.sum_univ {k p q : ℕ} (f : HVert k p q → ℕ) :
    ∑ v : HVert k p q, f v =
      f .a0 + (∑ i : Fin (k - 2), f (.aRest i)) + (∑ j : Fin k, f (.b j)) +
      (∑ i : Fin (k - 2), f (.laRest i)) + (∑ j : Fin k, f (.lb j)) +
      f .t + f .w + (∑ r : Fin p, (f (.blade r false) + f (.blade r true))) +
      (∑ s : Fin q, f (.leaf0 s)) := by
  rw [← (HVert.equivSum k p q).symm.sum_comp]
  simp only [HVert.equivSum, Equiv.coe_fn_symm_mk, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm (f (.blade _ true))] <;> omega

private def HAdj {k p q : ℕ} : HVert k p q → HVert k p q → Prop
  | .a0, .b _ => True
  | .b _, .a0 => True
  | .aRest _, .b _ => True
  | .b _, .aRest _ => True
  | .aRest i, .laRest i' => i = i'
  | .laRest i', .aRest i => i = i'
  | .b j, .lb j' => j = j'
  | .lb j', .b j => j = j'
  | .b _, .t => True
  | .t, .b _ => True
  | .aRest _, .w => True
  | .w, .aRest _ => True
  | .b j, .w => j.val < 3
  | .w, .b j => j.val < 3
  | .a0, .blade _ _ => True
  | .blade _ _, .a0 => True
  | .blade r s, .blade r' s' => r = r' ∧ s ≠ s'
  | .a0, .leaf0 _ => True
  | .leaf0 _, .a0 => True
  | _, _ => False

private instance (k p q : ℕ) : DecidableRel (@HAdj k p q) := by
  intro u v; cases u <;> cases v <;> simp only [HAdj] <;> infer_instance

private abbrev HGraph (k p q : ℕ) : SimpleGraph (HVert k p q) where
  Adj := HAdj
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [HAdj] at h ⊢
    all_goals first | exact h | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h => by
    cases v <;> simp only [HAdj] at h
    exact h.2 rfl⟩

private instance (k p q : ℕ) : DecidableRel (HGraph k p q).Adj :=
  inferInstanceAs (DecidableRel (@HAdj k p q))

@[local simp] private def isCoreH0 {k p q : ℕ} : HVert k p q → Bool | .aRest _ | .b _ => true | _ => false
@[local simp] private def isTdH {k p q : ℕ} : HVert k p q → Bool | .a0 | .aRest _ | .b _ => true | _ => false
@[local simp] private def isPtMinH {k p q : ℕ} : HVert k p q → Bool
  | .a0 | .aRest _ | .b _ | .blade _ false => true | _ => false
@[local simp] private def isPtMaxH {k p q : ℕ} : HVert k p q → Bool
  | .a0 | .aRest _ | .b _ | .blade _ false | .leaf0 _ => true | _ => false

private def coreH0 (k p q : ℕ) : Finset (HVert k p q) :=
  Finset.univ.filter fun v => isCoreH0 v = true

private lemma mem_coreH0 {k p q : ℕ} (v : HVert k p q) :
    v ∈ coreH0 k p q ↔ isCoreH0 v = true := by
  unfold coreH0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def tdH (k p q : ℕ) : Finset (HVert k p q) :=
  Finset.univ.filter fun v => isTdH v = true

private lemma mem_tdH {k p q : ℕ} (v : HVert k p q) :
    v ∈ tdH k p q ↔ isTdH v = true := by
  unfold tdH
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def ptMinH (k p q : ℕ) : Finset (HVert k p q) :=
  Finset.univ.filter fun v => isPtMinH v = true

private lemma mem_ptMinH {k p q : ℕ} (v : HVert k p q) :
    v ∈ ptMinH k p q ↔ isPtMinH v = true := by
  unfold ptMinH
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def ptMaxH (k p q : ℕ) : Finset (HVert k p q) :=
  Finset.univ.filter fun v => isPtMaxH v = true

private lemma mem_ptMaxH {k p q : ℕ} (v : HVert k p q) :
    v ∈ ptMaxH k p q ↔ isPtMaxH v = true := by
  unfold ptMaxH
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma HGraph_connected {k p q : ℕ} (hk : 3 ≤ k) : (HGraph k p q).Connected := by
  let b0 : HVert k p q := .b ⟨0, by omega⟩
  have hreach : ∀ v : HVert k p q, (HGraph k p q).Reachable .t v := by
    intro v
    have htb0 : (HGraph k p q).Adj .t b0 := trivial
    cases v with
    | t => exact SimpleGraph.Reachable.refl _
    | b j => exact SimpleGraph.Adj.reachable (show (HGraph k p q).Adj .t (.b j) from trivial)
    | lb j =>
      exact (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj .t (.b j) from trivial)).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj (.b j) (.lb j) from rfl))
    | a0 =>
      exact (SimpleGraph.Adj.reachable htb0).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj b0 .a0 from trivial))
    | aRest i =>
      exact (SimpleGraph.Adj.reachable htb0).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj b0 (.aRest i) from trivial))
    | laRest i =>
      exact ((SimpleGraph.Adj.reachable htb0).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj b0 (.aRest i) from trivial))).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj (.aRest i) (.laRest i) from rfl))
    | w =>
      exact (SimpleGraph.Adj.reachable htb0).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj b0 .w by simp [HGraph, HAdj, b0]))
    | blade r s =>
      exact ((SimpleGraph.Adj.reachable htb0).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj b0 .a0 from trivial))).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj .a0 (.blade r s) from trivial))
    | leaf0 s =>
      exact ((SimpleGraph.Adj.reachable htb0).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj b0 .a0 from trivial))).trans
        (SimpleGraph.Adj.reachable (show (HGraph k p q).Adj .a0 (.leaf0 s) from trivial))
  haveI : Nonempty (HVert k p q) := ⟨.t⟩
  exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)

private lemma coreH0_sub_of_TD {k p q : ℕ} {S : Finset (HVert k p q)}
    (hTD : IsTotalDominating (HGraph k p q) S) : coreH0 k p q ⊆ S := by
  intro v hv
  rw [mem_coreH0] at hv
  cases v with
  | aRest i =>
    refine mem_of_unique_neighbor (HGraph k p q) hTD (ℓ := .laRest i) fun u hu => ?_
    cases u <;> simp [HGraph, HAdj] at hu; exact congrArg HVert.aRest hu
  | b j =>
    refine mem_of_unique_neighbor (HGraph k p q) hTD (ℓ := .lb j) fun u hu => ?_
    cases u <;> simp [HGraph, HAdj] at hu; exact congrArg HVert.b hu
  | _ => simp at hv

private lemma sigma_pos_of_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (w : V)
    (hvw : G.Adj v w) (hw : w ∈ S) : 0 < sigma G S v :=
  Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, hw⟩⟩

private lemma H_TD_card_ge {k p q : ℕ} (hk : 3 ≤ k) (hpq : 1 ≤ p + q)
    {S : Finset (HVert k p q)} (hTD : IsTotalDominating (HGraph k p q) S) :
    2 * k - 1 ≤ S.card := by
  have hsub := coreH0_sub_of_TD hTD
  have hcard0 : (coreH0 k p q).card = 2 * k - 2 := by
    rw [card_eq_sum_ind, HVert.sum_univ]
    simp [mem_coreH0, ind] <;> omega
  -- Must contain some vertex outside coreH0 to dominate a blade or leaf of a0
  have hex : ∃ v ∈ S, v ∉ coreH0 k p q := by
    by_cases hp : 0 < p
    · let r0 : Fin p := ⟨0, hp⟩
      have hpos := hTD (.blade r0 false)
      unfold sigma at hpos
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      refine ⟨u, hu.2, ?_⟩
      cases u <;> simp [HGraph, HAdj, mem_coreH0] at hu ⊢
    · have hq : 0 < q := by omega
      let s0 : Fin q := ⟨0, hq⟩
      have ha0 : HVert.a0 ∈ S := by
        refine mem_of_unique_neighbor (HGraph k p q) hTD (ℓ := .leaf0 s0) fun u hu => ?_
        cases u <;> simp [HGraph, HAdj] at hu; rfl
      exact ⟨.a0, ha0, by simp [mem_coreH0]⟩
  rcases hex with ⟨v, hvS, hvNot⟩
  have hsub' : insert v (coreH0 k p q) ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, hsub⟩
  have hle := Finset.card_le_card hsub'
  rw [Finset.card_insert_of_notMem hvNot, hcard0] at hle
  omega

private lemma H_sigma (k p q : ℕ) (hk : 3 ≤ k) : ∀ S : Finset (HVert k p q),
    (∀ i, HVert.aRest i ∈ S) → (∀ j, HVert.b j ∈ S) → HVert.a0 ∈ S →
    (∀ r, ind (HVert.blade r false ∈ S) + ind (HVert.blade r true ∈ S) = 1) →
    (sigma (HGraph k p q) S .a0 = k + p + ∑ s : Fin q, ind (.leaf0 s ∈ S)) ∧
    (∀ i, sigma (HGraph k p q) S (.aRest i) = k + ind (.laRest i ∈ S) + ind (.w ∈ S)) ∧
    (∀ j, sigma (HGraph k p q) S (.b j) = (k - 1) + ind (.lb j ∈ S) + ind (.t ∈ S) +
      if j.val < 3 then ind (.w ∈ S) else 0) ∧
    (∀ i, sigma (HGraph k p q) S (.laRest i) = 1) ∧
    (∀ j, sigma (HGraph k p q) S (.lb j) = 1) ∧
    sigma (HGraph k p q) S .t = k ∧
    sigma (HGraph k p q) S .w = k + 1 ∧
    (∀ r s, sigma (HGraph k p q) S (.blade r s) = 1 + ind (.blade r (!s) ∈ S)) ∧
    (∀ s, sigma (HGraph k p q) S (.leaf0 s) = 1) := by
  intro S haR hb ha0 hbl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sigma_eq_weight, HVert.sum_univ]
    simp only [HAdj, true_and, false_and]
    simp only [weight_ite, hb, if_true, if_false,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, add_zero, zero_add]
    have hblSum : (∑ r : Fin p, ((if HVert.blade r false ∈ S then 1 else 0) +
        (if HVert.blade r true ∈ S then 1 else 0))) = p := by
      have : ∀ r : Fin p, (if HVert.blade r false ∈ S then 1 else 0) +
          (if HVert.blade r true ∈ S then 1 else 0) = 1 := hbl
      simp [this]
    rw [hblSum]
    simp only [ind]
  · intro i
    rw [sigma_eq_weight, HVert.sum_univ]
    simp only [HAdj, true_and, false_and]
    simp [weight_ite, hb, ind, ite_and, Finset.sum_ite_eq] <;> omega
  · intro j
    rw [sigma_eq_weight, HVert.sum_univ]
    simp only [HAdj, true_and, false_and]
    simp [weight_ite, haR, ha0, ind, ite_and, Finset.sum_ite_eq] <;> omega
  · intro i
    rw [sigma_eq_weight, HVert.sum_univ]
    simp only [HAdj, false_and]
    simp [weight_ite, haR]
  · intro j
    rw [sigma_eq_weight, HVert.sum_univ]
    simp only [HAdj, false_and]
    simp [weight_ite, hb]
  · rw [sigma_eq_weight, HVert.sum_univ]
    simp only [HAdj, true_and, false_and]
    simp [weight_ite, hb]
  · rw [sigma_eq_weight, HVert.sum_univ]
    simp only [HAdj, true_and, false_and]
    simp only [weight_ite, haR, hb, and_true, if_true, if_false,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, add_zero, zero_add]
    rw [count_fin_lt3 hk]
    omega
  · intro r s
    rw [sigma_eq_weight, HVert.sum_univ]
    have hbl1 : ∀ r' : Fin p,
        ((if (r = r' ∧ s ≠ false) ∧ HVert.blade r' false ∈ S then 1 else 0) +
         (if (r = r' ∧ s ≠ true) ∧ HVert.blade r' true ∈ S then 1 else 0)) =
        if r = r' then ind (HVert.blade r (!s) ∈ S) else 0 := by
      intro r'
      by_cases hrr : r = r'
      · subst hrr; cases s <;> simp [ind]
      · simp [hrr]
    simp only [HAdj, true_and, false_and]
    simp only [weight_ite, ha0, if_true, if_false,
      Finset.sum_const_zero, add_zero, zero_add]
    simp only [hbl1, Finset.sum_ite_eq, Finset.mem_univ, if_true] <;> omega
  · intro s
    rw [sigma_eq_weight, HVert.sum_univ]
    simp only [HAdj, true_and, false_and]
    simp [weight_ite, ha0]
-- Helper: any S = tdH ∪ {blade r false} ∪ L (L ⊆ leaf0) is PT

private lemma H_pt_of_std (k p q : ℕ) (hk : 3 ≤ k) : ∀ S : Finset (HVert k p q),
    (∀ i, HVert.aRest i ∈ S) → (∀ j, HVert.b j ∈ S) → HVert.a0 ∈ S →
    (∀ i, HVert.laRest i ∉ S) → (∀ j, HVert.lb j ∉ S) →
    HVert.t ∉ S → HVert.w ∉ S →
    (∀ r, HVert.blade r false ∈ S ∧ HVert.blade r true ∉ S) →
    IsProperTotalDominating (HGraph k p q) S := by
  intro S haR hb ha0 hla hlb ht hw hbl
  have hbl1 : ∀ r, ind (HVert.blade r false ∈ S) + ind (HVert.blade r true ∈ S) = 1 := fun r => by
    rw [ind_eq_one.mpr (hbl r).1, ind_eq_zero.mpr (hbl r).2]
  obtain ⟨sa0, saR, sb, sla, slb, st, sw, sbl, sl0⟩ := H_sigma k p q hk S haR hb ha0 hbl1
  have hval : sigma (HGraph k p q) S .a0 = k + p + ∑ s : Fin q, ind (.leaf0 s ∈ S) ∧
      (∀ i, sigma (HGraph k p q) S (.aRest i) = k) ∧
      (∀ j, sigma (HGraph k p q) S (.b j) = k - 1) ∧
      (∀ i, sigma (HGraph k p q) S (.laRest i) = 1) ∧
      (∀ j, sigma (HGraph k p q) S (.lb j) = 1) ∧
      sigma (HGraph k p q) S .t = k ∧
      sigma (HGraph k p q) S .w = k + 1 ∧
      (∀ r, sigma (HGraph k p q) S (.blade r false) = 1) ∧
      (∀ r, sigma (HGraph k p q) S (.blade r true) = 2) ∧
      (∀ s, sigma (HGraph k p q) S (.leaf0 s) = 1) := by
    refine ⟨sa0,
      fun i => by rw [saR, ind_eq_zero.mpr (hla i), ind_eq_zero.mpr hw]; omega,
      fun j => by rw [sb, ind_eq_zero.mpr (hlb j), ind_eq_zero.mpr ht, ind_eq_zero.mpr hw]; split_ifs <;> omega,
      sla, slb, st, sw,
      fun r => by rw [sbl]; simp [ind_eq_zero.mpr (hbl r).2],
      fun r => by rw [sbl]; simp [ind_eq_one.mpr (hbl r).1],
      sl0⟩
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · cases v with
    | a0 => rw [hval.1]; omega
    | aRest i => rw [hval.2.1]; omega
    | b j => rw [hval.2.2.1]; omega
    | laRest i => rw [hval.2.2.2.1]; omega
    | lb j => rw [hval.2.2.2.2.1]; omega
    | t => rw [hval.2.2.2.2.2.1]; omega
    | w => rw [hval.2.2.2.2.2.2.1]; omega
    | blade r s => cases s <;> simp only [hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1] <;> omega
    | leaf0 s => rw [hval.2.2.2.2.2.2.2.2.2]; omega
  · cases u <;> cases v <;> simp only [HGraph, HAdj] at huv
    all_goals try exact False.elim huv
    case blade.blade r1 s1 r2 s2 =>
      cases s1 <;> cases s2
      · exact absurd rfl huv.2
      · rw [hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1]; omega
      · rw [hval.2.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.1]; omega
      · exact absurd rfl huv.2
    case a0.blade r s =>
      cases s <;> simp only [hval.1, hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1] <;> omega
    case blade.a0 r s =>
      cases s <;> simp only [hval.1, hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1] <;> omega
    all_goals simp only [hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1,
      hval.2.2.2.2.2.1, hval.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.2]
    all_goals omega

/-- **Theorem H:** For every `k ≥ 3` and `p + q ≥ 1`, `H(k, p, q)` realizes
`(2k - 1, 2k - 1 + p, 2k - 1 + p + q)`. -/
theorem realizable_odd_nonrigid (k p q : ℕ) (hk : 3 ≤ k) (hpq : 1 ≤ p + q) :
    IsRealizable (2 * k - 1) (2 * k - 1 + p) (2 * k - 1 + p + q) := by
  refine ⟨HVert k p q, inferInstance, inferInstance, HGraph k p q, inferInstance, ?_⟩
  have htdH : IsTotalDominating (HGraph k p q) (tdH k p q) := by
    intro v
    cases v with
    | a0 => exact sigma_pos_of_neighbor _ _ (.b ⟨0, by omega⟩) trivial (by simp [mem_tdH])
    | aRest i => exact sigma_pos_of_neighbor _ _ (.b ⟨0, by omega⟩) trivial (by simp [mem_tdH])
    | b j => exact sigma_pos_of_neighbor _ _ .a0 trivial (by simp [mem_tdH])
    | laRest i => exact sigma_pos_of_neighbor _ _ (.aRest i) rfl (by simp [mem_tdH])
    | lb j => exact sigma_pos_of_neighbor _ _ (.b j) rfl (by simp [mem_tdH])
    | t => exact sigma_pos_of_neighbor _ _ (.b ⟨0, by omega⟩) trivial (by simp [mem_tdH])
    | w => exact sigma_pos_of_neighbor _ _ (.b ⟨0, by omega⟩) (Nat.zero_lt_succ _) (by simp [mem_tdH])
    | blade r s => exact sigma_pos_of_neighbor _ _ .a0 trivial (by simp [mem_tdH])
    | leaf0 s => exact sigma_pos_of_neighbor _ _ .a0 trivial (by simp [mem_tdH])
  have hcard_tdH : (tdH k p q).card = 2 * k - 1 := by
    rw [card_eq_sum_ind, HVert.sum_univ]; simp [mem_tdH, ind]; omega
  have hPT_min : IsProperTotalDominating (HGraph k p q) (ptMinH k p q) :=
    H_pt_of_std k p q hk _ (fun _ => by simp [mem_ptMinH]) (fun _ => by simp [mem_ptMinH]) (by simp [mem_ptMinH])
      (fun _ => by simp [mem_ptMinH]) (fun _ => by simp [mem_ptMinH]) (by simp [mem_ptMinH]) (by simp [mem_ptMinH])
      (fun _ => by simp [mem_ptMinH])
  have hcard_min : (ptMinH k p q).card = 2 * k - 1 + p := by
    rw [card_eq_sum_ind, HVert.sum_univ]; simp [mem_ptMinH, ind]; omega
  have hPT_max : IsProperTotalDominating (HGraph k p q) (ptMaxH k p q) :=
    H_pt_of_std k p q hk _ (fun _ => by simp [mem_ptMaxH]) (fun _ => by simp [mem_ptMaxH]) (by simp [mem_ptMaxH])
      (fun _ => by simp [mem_ptMaxH]) (fun _ => by simp [mem_ptMaxH]) (by simp [mem_ptMaxH]) (by simp [mem_ptMaxH])
      (fun _ => by simp [mem_ptMaxH])
  have hcard_max : (ptMaxH k p q).card = 2 * k - 1 + p + q := by
    rw [card_eq_sum_ind, HVert.sum_univ]; simp [mem_ptMaxH, ind]; omega
  refine ⟨HGraph_connected hk,
    ⟨tdH k p q, htdH, hcard_tdH⟩,
    fun S hTD => H_TD_card_ge hk hpq hTD,
    ⟨ptMinH k p q, hPT_min, hcard_min⟩,
    ⟨ptMaxH k p q, hPT_max, hcard_max⟩,
    ?_⟩
  intro S hPT
  have hcore0 := coreH0_sub_of_TD hPT.1
  have haR : ∀ i, HVert.aRest i ∈ S := fun i => hcore0 (by simp [mem_coreH0])
  have hb : ∀ j, HVert.b j ∈ S := fun j => hcore0 (by simp [mem_coreH0])
  have hbl_all : ∀ r : Fin p,
      HVert.a0 ∈ S ∧ ((HVert.blade r false ∈ S ∧ HVert.blade r true ∉ S) ∨
        (HVert.blade r false ∉ S ∧ HVert.blade r true ∈ S)) := fun r => by
    apply blade_spec (HGraph k p q) hPT
    · simp [HGraph, HAdj]
    · trivial
    · trivial
    · simp
    · simp
    · simp
    all_goals
      intro x hx
      cases x <;> simp_all [HGraph, HAdj]
  have ha0 : HVert.a0 ∈ S := by
    by_cases hp : 0 < p
    · exact (hbl_all ⟨0, hp⟩).1
    · have hq : 0 < q := by omega
      refine mem_of_unique_neighbor (HGraph k p q) hPT.1 (ℓ := .leaf0 ⟨0, hq⟩) fun u hu => ?_
      cases u <;> simp [HGraph, HAdj] at hu; rfl
  have hbl1 : ∀ r, ind (HVert.blade r false ∈ S) + ind (HVert.blade r true ∈ S) = 1 := fun r => by
    rcases (hbl_all r).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ind_eq_one.mpr h1, ind_eq_zero.mpr h2]
    · rw [ind_eq_zero.mpr h1, ind_eq_one.mpr h2]
  obtain ⟨_, saR, sb, _, _, st, sw, _, _⟩ := H_sigma k p q hk S haR hb ha0 hbl1
  have hlamR : ∀ i, ind (.laRest i ∈ S) = ind (.w ∈ S) := fun i => by
    have hne := hPT.2 (.aRest i) .w trivial
    rw [saR, sw] at hne
    have h1 := ind_le_one (HVert.laRest i ∈ S); have h2 := ind_le_one (HVert.w ∈ S); omega
  have hw0 : ind (.w ∈ S) = 0 := by
    by_contra hne
    have hw1 : ind (.w ∈ S) = 1 := by have := ind_le_one (HVert.w ∈ S); omega
    let i0 : Fin (k - 2) := ⟨0, by omega⟩
    let b0 : Fin k := ⟨0, by omega⟩
    have h1 := hPT.2 (.b b0) .t trivial
    have h2 := hPT.2 (.b b0) .w (by simp [HGraph, HAdj, b0])
    have h3 := hPT.2 (.b b0) (.aRest i0) trivial
    rw [sb, st] at h1; rw [sb, sw] at h2; rw [sb, saR, hlamR i0] at h3
    simp only [if_pos (show b0.val < 3 from Nat.zero_lt_succ _)] at h1 h2 h3
    have hl := ind_le_one (HVert.lb b0 ∈ S); have ht := ind_le_one (HVert.t ∈ S); omega
  have ht0 : ind (.t ∈ S) = 0 := by
    let b0 : Fin k := ⟨0, by omega⟩
    have h1 := hPT.2 (.b b0) .t trivial
    have h2 := hPT.2 (.b b0) .w (by simp [HGraph, HAdj, b0])
    rw [sb, st] at h1; rw [sb, sw] at h2
    simp only [if_pos (show b0.val < 3 from Nat.zero_lt_succ _), hw0] at h1 h2
    have hl := ind_le_one (HVert.lb b0 ∈ S); have ht := ind_le_one (HVert.t ∈ S); omega
  have hlb0 : ∀ j, ind (.lb j ∈ S) = 0 := fun j => by
    have h1 := hPT.2 (.b j) .t trivial
    rw [sb, st, ht0, hw0] at h1
    have hl := ind_le_one (HVert.lb j ∈ S)
    split_ifs at h1 <;> omega
  have hcard : S.card = 2 * k - 1 + p + ∑ s : Fin q, ind (.leaf0 s ∈ S) := by
    rw [card_eq_sum_ind, HVert.sum_univ]
    have h1 : ind (HVert.a0 ∈ S) = 1 := ind_eq_one.mpr ha0
    have h2 : (∑ i : Fin (k - 2), ind (HVert.aRest i ∈ S)) = k - 2 := by
      simp [fun i => ind_eq_one.mpr (haR i)]
    have h3 : (∑ j : Fin k, ind (HVert.b j ∈ S)) = k := by
      simp [fun j => ind_eq_one.mpr (hb j)]
    have h4 : (∑ i : Fin (k - 2), ind (HVert.laRest i ∈ S)) = 0 := by
      simp [hlamR, hw0]
    have h5 : (∑ j : Fin k, ind (HVert.lb j ∈ S)) = 0 := by simp [hlb0]
    have h6 : (∑ r : Fin p, (ind (HVert.blade r false ∈ S) + ind (HVert.blade r true ∈ S))) = p := by
      simp [hbl1]
    rw [h1, h2, h3, h4, h5, ht0, hw0, h6]
    omega
  have hqle : (∑ s : Fin q, ind (HVert.leaf0 s ∈ S)) ≤ q := by
    calc
      (∑ s : Fin q, ind (HVert.leaf0 s ∈ S)) ≤ ∑ _s : Fin q, 1 :=
        Finset.sum_le_sum fun s _ => ind_le_one _
      _ = q := by simp
  omega

/-! ### Family 3: `Ev(k, p, q)` realizing `(2k, 2k + p, 2k + p + q)` (`k ≥ 3`, `p + q ≥ 1`) -/

private inductive EvVert (k p q : ℕ)
  | a (i : Fin (k - 1))
  | b (j : Fin k)
  | la (i : Fin (k - 1))
  | lb (j : Fin k)
  | t
  | z
  | h
  | blade (r : Fin p) (side : Bool)
  | leafH (s : Fin q)
  deriving DecidableEq

private def EvVert.equivSum (k p q : ℕ) :
    EvVert k p q ≃
      Fin (k - 1) ⊕ Fin k ⊕ Fin (k - 1) ⊕ Fin k ⊕ Unit ⊕ Unit ⊕ Unit ⊕ (Fin p × Bool) ⊕ Fin q where
  toFun
    | .a i => .inl i
    | .b j => .inr (.inl j)
    | .la i => .inr (.inr (.inl i))
    | .lb j => .inr (.inr (.inr (.inl j)))
    | .t => .inr (.inr (.inr (.inr (.inl ()))))
    | .z => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | .h => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | .blade r s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, s))))))))
    | .leafH s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))
  invFun
    | .inl i => .a i
    | .inr (.inl j) => .b j
    | .inr (.inr (.inl i)) => .la i
    | .inr (.inr (.inr (.inl j))) => .lb j
    | .inr (.inr (.inr (.inr (.inl ())))) => .t
    | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .z
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .h
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, s)))))))) => .blade r s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s))))))) => .leafH s
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with i | (j | (i | (j | (u | (u | (u | (⟨r, s⟩ | s)))))))
    · rfl
    · rfl
    · rfl
    · rfl
    · cases u; rfl
    · cases u; rfl
    · cases u; rfl
    · rfl
    · rfl

private instance (k p q : ℕ) : Fintype (EvVert k p q) :=
  Fintype.ofEquiv _ (EvVert.equivSum k p q).symm

private lemma EvVert.sum_univ {k p q : ℕ} (f : EvVert k p q → ℕ) :
    ∑ v : EvVert k p q, f v =
      (∑ i : Fin (k - 1), f (.a i)) + (∑ j : Fin k, f (.b j)) +
      (∑ i : Fin (k - 1), f (.la i)) + (∑ j : Fin k, f (.lb j)) +
      f .t + f .z + f .h + (∑ r : Fin p, (f (.blade r false) + f (.blade r true))) +
      (∑ s : Fin q, f (.leafH s)) := by
  rw [← (EvVert.equivSum k p q).symm.sum_comp]
  simp only [EvVert.equivSum, Equiv.coe_fn_symm_mk, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm (f (.blade _ true))] <;> omega

private def EvAdj {k p q : ℕ} : EvVert k p q → EvVert k p q → Prop
  | .a _, .b _ => True
  | .b _, .a _ => True
  | .a i, .la i' => i = i'
  | .la i', .a i => i = i'
  | .b j, .lb j' => j = j'
  | .lb j', .b j => j = j'
  | .b _, .t => True
  | .t, .b _ => True
  | .a _, .z => True
  | .z, .a _ => True
  | .b j, .z => j.val < 3
  | .z, .b j => j.val < 3
  | .h, .a _ => True
  | .a _, .h => True
  | .h, .b _ => True
  | .b _, .h => True
  | .h, .t => True
  | .t, .h => True
  | .h, .blade _ _ => True
  | .blade _ _, .h => True
  | .blade r s, .blade r' s' => r = r' ∧ s ≠ s'
  | .h, .leafH _ => True
  | .leafH _, .h => True
  | _, _ => False

private instance (k p q : ℕ) : DecidableRel (@EvAdj k p q) := by
  intro u v; cases u <;> cases v <;> simp only [EvAdj] <;> infer_instance

private abbrev EvGraph (k p q : ℕ) : SimpleGraph (EvVert k p q) where
  Adj := EvAdj
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [EvAdj] at h ⊢
    all_goals first | exact h | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h => by
    cases v <;> simp only [EvAdj] at h
    exact h.2 rfl⟩

private instance (k p q : ℕ) : DecidableRel (EvGraph k p q).Adj :=
  inferInstanceAs (DecidableRel (@EvAdj k p q))

@[local simp] private def isCoreEv {k p q : ℕ} : EvVert k p q → Bool | .a _ | .b _ => true | _ => false
@[local simp] private def isTdEv {k p q : ℕ} : EvVert k p q → Bool | .a _ | .b _ | .h => true | _ => false
@[local simp] private def isPtMinEv {k p q : ℕ} : EvVert k p q → Bool
  | .a _ | .b _ | .h | .blade _ false => true | _ => false
@[local simp] private def isPtMaxEv {k p q : ℕ} : EvVert k p q → Bool
  | .a _ | .b _ | .h | .blade _ false | .leafH _ => true | _ => false

private def coreEv (k p q : ℕ) : Finset (EvVert k p q) :=
  Finset.univ.filter fun v => isCoreEv v = true

private lemma mem_coreEv {k p q : ℕ} (v : EvVert k p q) :
    v ∈ coreEv k p q ↔ isCoreEv v = true := by
  unfold coreEv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def tdEv (k p q : ℕ) : Finset (EvVert k p q) :=
  Finset.univ.filter fun v => isTdEv v = true

private lemma mem_tdEv {k p q : ℕ} (v : EvVert k p q) :
    v ∈ tdEv k p q ↔ isTdEv v = true := by
  unfold tdEv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def ptMinEv (k p q : ℕ) : Finset (EvVert k p q) :=
  Finset.univ.filter fun v => isPtMinEv v = true

private lemma mem_ptMinEv {k p q : ℕ} (v : EvVert k p q) :
    v ∈ ptMinEv k p q ↔ isPtMinEv v = true := by
  unfold ptMinEv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def ptMaxEv (k p q : ℕ) : Finset (EvVert k p q) :=
  Finset.univ.filter fun v => isPtMaxEv v = true

private lemma mem_ptMaxEv {k p q : ℕ} (v : EvVert k p q) :
    v ∈ ptMaxEv k p q ↔ isPtMaxEv v = true := by
  unfold ptMaxEv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma EvGraph_connected {k p q : ℕ} (hk : 3 ≤ k) : (EvGraph k p q).Connected := by
  let b0 : EvVert k p q := .b ⟨0, by omega⟩
  have hreach : ∀ v : EvVert k p q, (EvGraph k p q).Reachable .h v := by
    intro v
    cases v with
    | h => exact SimpleGraph.Reachable.refl _
    | a i => exact SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj .h (.a i) from trivial)
    | b j => exact SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj .h (.b j) from trivial)
    | t => exact SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj .h .t from trivial)
    | blade r s => exact SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj .h (.blade r s) from trivial)
    | leafH s => exact SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj .h (.leafH s) from trivial)
    | la i =>
      exact (SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj .h (.a i) from trivial)).trans
        (SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj (.a i) (.la i) from rfl))
    | lb j =>
      exact (SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj .h (.b j) from trivial)).trans
        (SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj (.b j) (.lb j) from rfl))
    | z =>
      exact (SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj .h b0 from trivial)).trans
        (SimpleGraph.Adj.reachable (show (EvGraph k p q).Adj b0 .z by simp [EvGraph, EvAdj, b0]))
  haveI : Nonempty (EvVert k p q) := ⟨.h⟩
  exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)

private lemma coreEv_sub_of_TD {k p q : ℕ} {S : Finset (EvVert k p q)}
    (hTD : IsTotalDominating (EvGraph k p q) S) : coreEv k p q ⊆ S := by
  intro v hv
  rw [mem_coreEv] at hv
  cases v with
  | a i =>
    refine mem_of_unique_neighbor (EvGraph k p q) hTD (ℓ := .la i) fun u hu => ?_
    cases u <;> simp [EvGraph, EvAdj] at hu; exact congrArg EvVert.a hu
  | b j =>
    refine mem_of_unique_neighbor (EvGraph k p q) hTD (ℓ := .lb j) fun u hu => ?_
    cases u <;> simp [EvGraph, EvAdj] at hu; exact congrArg EvVert.b hu
  | _ => simp at hv

private lemma Ev_TD_card_ge {k p q : ℕ} (hk : 3 ≤ k) (hpq : 1 ≤ p + q)
    {S : Finset (EvVert k p q)} (hTD : IsTotalDominating (EvGraph k p q) S) :
    2 * k ≤ S.card := by
  have hsub := coreEv_sub_of_TD hTD
  have hcard0 : (coreEv k p q).card = 2 * k - 1 := by
    rw [card_eq_sum_ind, EvVert.sum_univ]; simp [mem_coreEv, ind]; omega
  have hex : ∃ v ∈ S, v ∉ coreEv k p q := by
    by_cases hp : 0 < p
    · let r0 : Fin p := ⟨0, hp⟩
      have hpos := hTD (.blade r0 false)
      unfold sigma at hpos
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      refine ⟨u, hu.2, ?_⟩
      cases u <;> simp [EvGraph, EvAdj, mem_coreEv] at hu ⊢
    · have hq : 0 < q := by omega
      let s0 : Fin q := ⟨0, hq⟩
      have hh : EvVert.h ∈ S := by
        refine mem_of_unique_neighbor (EvGraph k p q) hTD (ℓ := .leafH s0) fun u hu => ?_
        cases u <;> simp [EvGraph, EvAdj] at hu; rfl
      exact ⟨.h, hh, by simp [mem_coreEv]⟩
  rcases hex with ⟨v, hvS, hvNot⟩
  have hsub' : insert v (coreEv k p q) ⊆ S := Finset.insert_subset_iff.mpr ⟨hvS, hsub⟩
  have hle := Finset.card_le_card hsub'
  rw [Finset.card_insert_of_notMem hvNot, hcard0] at hle
  omega

private lemma Ev_sigma (k p q : ℕ) (hk : 3 ≤ k) : ∀ S : Finset (EvVert k p q),
    (∀ i, EvVert.a i ∈ S) → (∀ j, EvVert.b j ∈ S) → EvVert.h ∈ S →
    (∀ r, ind (EvVert.blade r false ∈ S) + ind (EvVert.blade r true ∈ S) = 1) →
    (∀ i, sigma (EvGraph k p q) S (.a i) = k + 1 + ind (.la i ∈ S) + ind (.z ∈ S)) ∧
    (∀ j, sigma (EvGraph k p q) S (.b j) = k + ind (.lb j ∈ S) + ind (.t ∈ S) +
      if j.val < 3 then ind (.z ∈ S) else 0) ∧
    (∀ i, sigma (EvGraph k p q) S (.la i) = 1) ∧
    (∀ j, sigma (EvGraph k p q) S (.lb j) = 1) ∧
    sigma (EvGraph k p q) S .t = k + 1 ∧
    sigma (EvGraph k p q) S .z = k + 2 ∧
    sigma (EvGraph k p q) S .h = (2 * k - 1) + ind (.t ∈ S) + p + ∑ s : Fin q, ind (.leafH s ∈ S) ∧
    (∀ r s, sigma (EvGraph k p q) S (.blade r s) = 1 + ind (.blade r (!s) ∈ S)) ∧
    (∀ s, sigma (EvGraph k p q) S (.leafH s) = 1) := by
  intro S ha hb hh hbl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [sigma_eq_weight, EvVert.sum_univ]
    simp only [EvAdj, true_and, false_and]
    simp [weight_ite, hb, hh, ind, ite_and, Finset.sum_ite_eq] <;> omega
  · intro j
    rw [sigma_eq_weight, EvVert.sum_univ]
    simp only [EvAdj, true_and, false_and]
    simp [weight_ite, ha, hh, ind, ite_and, Finset.sum_ite_eq] <;> split_ifs <;> omega
  · intro i
    rw [sigma_eq_weight, EvVert.sum_univ]
    simp only [EvAdj, false_and]
    simp [weight_ite, ha]
  · intro j
    rw [sigma_eq_weight, EvVert.sum_univ]
    simp only [EvAdj, false_and]
    simp [weight_ite, hb]
  · rw [sigma_eq_weight, EvVert.sum_univ]
    simp only [EvAdj, true_and, false_and]
    simp [weight_ite, hb, hh]
  · rw [sigma_eq_weight, EvVert.sum_univ]
    simp only [EvAdj, true_and, false_and]
    simp only [weight_ite, ha, hb, and_true, if_true, if_false,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, add_zero, zero_add]
    rw [count_fin_lt3 hk]
    omega
  · rw [sigma_eq_weight, EvVert.sum_univ]
    simp only [EvAdj, true_and, false_and]
    simp only [weight_ite, ha, hb, if_true, if_false,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, add_zero, zero_add]
    have hblSum : (∑ r : Fin p, ((if EvVert.blade r false ∈ S then 1 else 0) +
        (if EvVert.blade r true ∈ S then 1 else 0))) = p := by
      have : ∀ r : Fin p, (if EvVert.blade r false ∈ S then 1 else 0) +
          (if EvVert.blade r true ∈ S then 1 else 0) = 1 := hbl
      simp [this]
    rw [hblSum]
    simp only [ind] <;> omega
  · intro r s
    rw [sigma_eq_weight, EvVert.sum_univ]
    have hbl1 : ∀ r' : Fin p,
        ((if (r = r' ∧ s ≠ false) ∧ EvVert.blade r' false ∈ S then 1 else 0) +
         (if (r = r' ∧ s ≠ true) ∧ EvVert.blade r' true ∈ S then 1 else 0)) =
        if r = r' then ind (EvVert.blade r (!s) ∈ S) else 0 := by
      intro r'
      by_cases hrr : r = r'
      · subst hrr; cases s <;> simp [ind]
      · simp [hrr]
    simp only [EvAdj, true_and, false_and]
    simp only [weight_ite, hh, if_true, if_false,
      Finset.sum_const_zero, add_zero, zero_add]
    simp only [hbl1, Finset.sum_ite_eq, Finset.mem_univ, if_true] <;> omega
  · intro s
    rw [sigma_eq_weight, EvVert.sum_univ]
    simp only [EvAdj, true_and, false_and]
    simp [weight_ite, hh]

private lemma Ev_pt_of_std (k p q : ℕ) (hk : 3 ≤ k) : ∀ S : Finset (EvVert k p q),
    (∀ i, EvVert.a i ∈ S) → (∀ j, EvVert.b j ∈ S) → EvVert.h ∈ S →
    (∀ i, EvVert.la i ∉ S) → (∀ j, EvVert.lb j ∉ S) →
    EvVert.t ∉ S → EvVert.z ∉ S →
    (∀ r, EvVert.blade r false ∈ S ∧ EvVert.blade r true ∉ S) →
    IsProperTotalDominating (EvGraph k p q) S := by
  intro S ha hb hh hla hlb ht hz hbl
  have hbl1 : ∀ r, ind (EvVert.blade r false ∈ S) + ind (EvVert.blade r true ∈ S) = 1 := fun r => by
    rw [ind_eq_one.mpr (hbl r).1, ind_eq_zero.mpr (hbl r).2]
  obtain ⟨sa, sb, sla, slb, st, sz, sh, sbl, slh⟩ := Ev_sigma k p q hk S ha hb hh hbl1
  have hval : (∀ i, sigma (EvGraph k p q) S (.a i) = k + 1) ∧
      (∀ j, sigma (EvGraph k p q) S (.b j) = k) ∧
      (∀ i, sigma (EvGraph k p q) S (.la i) = 1) ∧
      (∀ j, sigma (EvGraph k p q) S (.lb j) = 1) ∧
      sigma (EvGraph k p q) S .t = k + 1 ∧
      sigma (EvGraph k p q) S .z = k + 2 ∧
      sigma (EvGraph k p q) S .h = (2 * k - 1) + p + ∑ s : Fin q, ind (.leafH s ∈ S) ∧
      (∀ r, sigma (EvGraph k p q) S (.blade r false) = 1) ∧
      (∀ r, sigma (EvGraph k p q) S (.blade r true) = 2) ∧
      (∀ s, sigma (EvGraph k p q) S (.leafH s) = 1) := by
    refine ⟨fun i => by rw [sa, ind_eq_zero.mpr (hla i), ind_eq_zero.mpr hz],
      fun j => by rw [sb, ind_eq_zero.mpr (hlb j), ind_eq_zero.mpr ht, ind_eq_zero.mpr hz]; split_ifs <;> omega,
      sla, slb, st, sz,
      by rw [sh, ind_eq_zero.mpr ht] <;> omega,
      fun r => by rw [sbl]; simp [ind_eq_zero.mpr (hbl r).2],
      fun r => by rw [sbl]; simp [ind_eq_one.mpr (hbl r).1],
      slh⟩
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · cases v with
    | a i => rw [hval.1]; omega
    | b j => rw [hval.2.1]; omega
    | la i => rw [hval.2.2.1]; omega
    | lb j => rw [hval.2.2.2.1]; omega
    | t => rw [hval.2.2.2.2.1]; omega
    | z => rw [hval.2.2.2.2.2.1]; omega
    | h => rw [hval.2.2.2.2.2.2.1]; omega
    | blade r s => cases s <;> simp only [hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1] <;> omega
    | leafH s => rw [hval.2.2.2.2.2.2.2.2.2]; omega
  · cases u <;> cases v <;> simp only [EvGraph, EvAdj] at huv
    all_goals try exact False.elim huv
    case blade.blade r1 s1 r2 s2 =>
      cases s1 <;> cases s2
      · exact absurd rfl huv.2
      · rw [hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1]; omega
      · rw [hval.2.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.1]; omega
      · exact absurd rfl huv.2
    case h.blade r s =>
      cases s <;> simp only [hval.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1] <;> omega
    case blade.h r s =>
      cases s <;> simp only [hval.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.1] <;> omega
    all_goals simp only [hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1,
      hval.2.2.2.2.2.1, hval.2.2.2.2.2.2.1, hval.2.2.2.2.2.2.2.2.2]
    all_goals omega

/-- **Theorem Ev:** For every `k ≥ 3` and `p + q ≥ 1`, `Ev(k, p, q)` realizes
`(2k, 2k + p, 2k + p + q)`. -/
theorem realizable_even_nonrigid (k p q : ℕ) (hk : 3 ≤ k) (hpq : 1 ≤ p + q) :
    IsRealizable (2 * k) (2 * k + p) (2 * k + p + q) := by
  refine ⟨EvVert k p q, inferInstance, inferInstance, EvGraph k p q, inferInstance, ?_⟩
  have htdEv : IsTotalDominating (EvGraph k p q) (tdEv k p q) := by
    intro v
    cases v with
    | a i => exact sigma_pos_of_neighbor _ _ .h trivial (by simp [mem_tdEv])
    | b j => exact sigma_pos_of_neighbor _ _ .h trivial (by simp [mem_tdEv])
    | la i => exact sigma_pos_of_neighbor _ _ (.a i) rfl (by simp [mem_tdEv])
    | lb j => exact sigma_pos_of_neighbor _ _ (.b j) rfl (by simp [mem_tdEv])
    | t => exact sigma_pos_of_neighbor _ _ .h trivial (by simp [mem_tdEv])
    | z => exact sigma_pos_of_neighbor _ _ (.b ⟨0, by omega⟩) (Nat.zero_lt_succ _) (by simp [mem_tdEv])
    | h => exact sigma_pos_of_neighbor _ _ (.b ⟨0, by omega⟩) trivial (by simp [mem_tdEv])
    | blade r s => exact sigma_pos_of_neighbor _ _ .h trivial (by simp [mem_tdEv])
    | leafH s => exact sigma_pos_of_neighbor _ _ .h trivial (by simp [mem_tdEv])
  have hcard_tdEv : (tdEv k p q).card = 2 * k := by
    rw [card_eq_sum_ind, EvVert.sum_univ]; simp [mem_tdEv, ind]; omega
  have hPT_min : IsProperTotalDominating (EvGraph k p q) (ptMinEv k p q) :=
    Ev_pt_of_std k p q hk _ (fun _ => by simp [mem_ptMinEv]) (fun _ => by simp [mem_ptMinEv]) (by simp [mem_ptMinEv])
      (fun _ => by simp [mem_ptMinEv]) (fun _ => by simp [mem_ptMinEv]) (by simp [mem_ptMinEv]) (by simp [mem_ptMinEv])
      (fun _ => by simp [mem_ptMinEv])
  have hcard_min : (ptMinEv k p q).card = 2 * k + p := by
    rw [card_eq_sum_ind, EvVert.sum_univ]; simp [mem_ptMinEv, ind]; omega
  have hPT_max : IsProperTotalDominating (EvGraph k p q) (ptMaxEv k p q) :=
    Ev_pt_of_std k p q hk _ (fun _ => by simp [mem_ptMaxEv]) (fun _ => by simp [mem_ptMaxEv]) (by simp [mem_ptMaxEv])
      (fun _ => by simp [mem_ptMaxEv]) (fun _ => by simp [mem_ptMaxEv]) (by simp [mem_ptMaxEv]) (by simp [mem_ptMaxEv])
      (fun _ => by simp [mem_ptMaxEv])
  have hcard_max : (ptMaxEv k p q).card = 2 * k + p + q := by
    rw [card_eq_sum_ind, EvVert.sum_univ]; simp [mem_ptMaxEv, ind]; omega
  refine ⟨EvGraph_connected hk,
    ⟨tdEv k p q, htdEv, hcard_tdEv⟩,
    fun S hTD => Ev_TD_card_ge hk hpq hTD,
    ⟨ptMinEv k p q, hPT_min, hcard_min⟩,
    ⟨ptMaxEv k p q, hPT_max, hcard_max⟩,
    ?_⟩
  intro S hPT
  have hcore := coreEv_sub_of_TD hPT.1
  have ha : ∀ i, EvVert.a i ∈ S := fun i => hcore (by simp [mem_coreEv])
  have hb : ∀ j, EvVert.b j ∈ S := fun j => hcore (by simp [mem_coreEv])
  have hbl_all : ∀ r : Fin p,
      EvVert.h ∈ S ∧ ((EvVert.blade r false ∈ S ∧ EvVert.blade r true ∉ S) ∨
        (EvVert.blade r false ∉ S ∧ EvVert.blade r true ∈ S)) := fun r => by
    apply blade_spec (EvGraph k p q) hPT
    · simp [EvGraph, EvAdj]
    · trivial
    · trivial
    · simp
    · simp
    · simp
    all_goals
      intro x hx
      cases x <;> simp_all [EvGraph, EvAdj]
  have hh : EvVert.h ∈ S := by
    by_cases hp : 0 < p
    · exact (hbl_all ⟨0, hp⟩).1
    · have hq : 0 < q := by omega
      refine mem_of_unique_neighbor (EvGraph k p q) hPT.1 (ℓ := .leafH ⟨0, hq⟩) fun u hu => ?_
      cases u <;> simp [EvGraph, EvAdj] at hu; rfl
  have hbl1 : ∀ r, ind (EvVert.blade r false ∈ S) + ind (EvVert.blade r true ∈ S) = 1 := fun r => by
    rcases (hbl_all r).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ind_eq_one.mpr h1, ind_eq_zero.mpr h2]
    · rw [ind_eq_zero.mpr h1, ind_eq_one.mpr h2]
  obtain ⟨sa, sb, _, _, st, sz, _, _, _⟩ := Ev_sigma k p q hk S ha hb hh hbl1
  have hlamA : ∀ i, ind (.la i ∈ S) = ind (.z ∈ S) := fun i => by
    have hne := hPT.2 (.a i) .z trivial
    rw [sa, sz] at hne
    have h1 := ind_le_one (EvVert.la i ∈ S); have h2 := ind_le_one (EvVert.z ∈ S); omega
  have hz0 : ind (.z ∈ S) = 0 := by
    by_contra hne
    have hz1 : ind (.z ∈ S) = 1 := by have := ind_le_one (EvVert.z ∈ S); omega
    let a0 : Fin (k - 1) := ⟨0, by omega⟩
    let b0 : Fin k := ⟨0, by omega⟩
    have h1 := hPT.2 (.b b0) .t trivial
    have h2 := hPT.2 (.b b0) .z (by simp [EvGraph, EvAdj, b0])
    have h3 := hPT.2 (.b b0) (.a a0) trivial
    rw [sb, st] at h1; rw [sb, sz] at h2; rw [sb, sa, hlamA a0] at h3
    simp only [if_pos (show b0.val < 3 from Nat.zero_lt_succ _)] at h1 h2 h3
    have hl := ind_le_one (EvVert.lb b0 ∈ S); have ht := ind_le_one (EvVert.t ∈ S); omega
  have ht0 : ind (.t ∈ S) = 0 := by
    let b0 : Fin k := ⟨0, by omega⟩
    have h1 := hPT.2 (.b b0) .t trivial
    have h2 := hPT.2 (.b b0) .z (by simp [EvGraph, EvAdj, b0])
    rw [sb, st] at h1; rw [sb, sz] at h2
    simp only [if_pos (show b0.val < 3 from Nat.zero_lt_succ _), hz0] at h1 h2
    have hl := ind_le_one (EvVert.lb b0 ∈ S); have ht := ind_le_one (EvVert.t ∈ S); omega
  have hlb0 : ∀ j, ind (.lb j ∈ S) = 0 := fun j => by
    have h1 := hPT.2 (.b j) .t trivial
    rw [sb, st, ht0, hz0] at h1
    have hl := ind_le_one (EvVert.lb j ∈ S)
    split_ifs at h1 <;> omega
  have hcard : S.card = 2 * k + p + ∑ s : Fin q, ind (.leafH s ∈ S) := by
    rw [card_eq_sum_ind, EvVert.sum_univ]
    have h1 : (∑ i : Fin (k - 1), ind (EvVert.a i ∈ S)) = k - 1 := by
      simp [fun i => ind_eq_one.mpr (ha i)]
    have h2 : (∑ j : Fin k, ind (EvVert.b j ∈ S)) = k := by
      simp [fun j => ind_eq_one.mpr (hb j)]
    have h3 : (∑ i : Fin (k - 1), ind (EvVert.la i ∈ S)) = 0 := by
      simp [hlamA, hz0]
    have h4 : (∑ j : Fin k, ind (EvVert.lb j ∈ S)) = 0 := by simp [hlb0]
    have h5 : ind (EvVert.h ∈ S) = 1 := ind_eq_one.mpr hh
    have h6 : (∑ r : Fin p, (ind (EvVert.blade r false ∈ S) + ind (EvVert.blade r true ∈ S))) = p := by
      simp [hbl1]
    rw [h1, h2, h3, h4, ht0, hz0, h5, h6]
    omega
  have hqle : (∑ s : Fin q, ind (EvVert.leafH s ∈ S)) ≤ q := by
    calc
      (∑ s : Fin q, ind (EvVert.leafH s ∈ S)) ≤ ∑ _s : Fin q, 1 :=
        Finset.sum_le_sum fun s _ => ind_le_one _
      _ = q := by simp
  omega

/-! ### Family 4: `J(3, k)` realizing `(2k + 4, 2k + 4, 2k + 4)` for all `k ≥ 3` (all even `a ≥ 10`) -/

private def JAdj (k : ℕ) : OVert 3 ⊕ OVert k → OVert 3 ⊕ OVert k → Prop
  | .inl u, .inl v => OAdj u v
  | .inr u, .inr v => OAdj u v
  | .inl .t, .inr .z => True
  | .inr .z, .inl .t => True
  | _, _ => False

private instance (k : ℕ) : DecidableRel (JAdj k) := by
  intro u v
  rcases u with u | u <;> rcases v with v | v
  · simp only [JAdj]; infer_instance
  · cases u <;> cases v <;> simp only [JAdj] <;> infer_instance
  · cases u <;> cases v <;> simp only [JAdj] <;> infer_instance
  · simp only [JAdj]; infer_instance

private abbrev JGraph (k : ℕ) : SimpleGraph (OVert 3 ⊕ OVert k) where
  Adj := JAdj k
  symm := ⟨fun u v h => by
    rcases u with u | u <;> rcases v with v | v
    · exact (OGraph 3).adj_symm h
    · cases u <;> cases v <;> simpa [JAdj] using h
    · cases u <;> cases v <;> simpa [JAdj] using h
    · exact (OGraph k).adj_symm h⟩
  loopless := ⟨fun v h => by
    rcases v with v | v
    · exact (OGraph 3).loopless.irrefl v h
    · exact (OGraph k).loopless.irrefl v h⟩

private instance (k : ℕ) : DecidableRel (JGraph k).Adj :=
  inferInstanceAs (DecidableRel (JAdj k))

@[local simp] private def isCoreJ {k : ℕ} : OVert 3 ⊕ OVert k → Bool
  | .inl (.a _) | .inl (.b _) | .inr (.a _) | .inr (.b _) => true
  | _ => false

private def coreJ (k : ℕ) : Finset (OVert 3 ⊕ OVert k) :=
  Finset.univ.filter fun v => isCoreJ v = true

private lemma mem_coreJ {k : ℕ} (v : OVert 3 ⊕ OVert k) :
    v ∈ coreJ k ↔ isCoreJ v = true := by
  unfold coreJ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_coreJ {k : ℕ} (hk : 3 ≤ k) : (coreJ k).card = 2 * k + 4 := by
  rw [card_eq_sum_ind, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
  simp [mem_coreJ, ind] <;> omega

private lemma JGraph_connected {k : ℕ} (hk : 3 ≤ k) : (JGraph k).Connected := by
  have hL : ∀ u v : OVert 3, (OGraph 3).Reachable u v →
      (JGraph k).Reachable (.inl u) (.inl v) := by
    intro u v hr
    obtain ⟨w⟩ := hr
    exact ⟨w.map ⟨Sum.inl, fun h => h⟩⟩
  have hR : ∀ u v : OVert k, (OGraph k).Reachable u v →
      (JGraph k).Reachable (.inr u) (.inr v) := by
    intro u v hr
    obtain ⟨w⟩ := hr
    exact ⟨w.map ⟨Sum.inr, fun h => h⟩⟩
  have hbridge : (JGraph k).Reachable (.inl .t) (.inr .z) :=
    SimpleGraph.Adj.reachable (show (JGraph k).Adj (.inl .t) (.inr .z) from trivial)
  have hbase : ∀ v : OVert 3 ⊕ OVert k, (JGraph k).Reachable (.inl .t) v := by
    intro v
    rcases v with u | u
    · exact hL .t u ((OGraph_connected (by decide : 3 ≤ 3)) .t u)
    · exact hbridge.trans (hR .z u ((OGraph_connected hk) .z u))
  haveI : Nonempty (OVert 3 ⊕ OVert k) := ⟨.inl .t⟩
  exact SimpleGraph.Connected.mk fun u v => (hbase u).symm.trans (hbase v)

private lemma J_core_sub (k : ℕ) : ∀ S : Finset (OVert 3 ⊕ OVert k), IsTotalDominating (JGraph k) S → coreJ k ⊆ S := by
  intro S hTD v hv
  rw [mem_coreJ] at hv
  rcases v with u | u
  · cases u with
    | a i =>
      refine mem_of_unique_neighbor (JGraph k) hTD (ℓ := .inl (.la i)) fun x hx => ?_
      rcases x with x | x
      · cases x <;> simp [JGraph, JAdj, OAdj] at hx; exact congrArg (Sum.inl ∘ OVert.a) hx
      · cases x <;> simp [JGraph, JAdj] at hx
    | b j =>
      refine mem_of_unique_neighbor (JGraph k) hTD (ℓ := .inl (.lb j)) fun x hx => ?_
      rcases x with x | x
      · cases x <;> simp [JGraph, JAdj, OAdj] at hx; exact congrArg (Sum.inl ∘ OVert.b) hx
      · cases x <;> simp [JGraph, JAdj] at hx
    | _ => simp at hv
  · cases u with
    | a i =>
      refine mem_of_unique_neighbor (JGraph k) hTD (ℓ := .inr (.la i)) fun x hx => ?_
      rcases x with x | x
      · cases x <;> simp [JGraph, JAdj] at hx
      · cases x <;> simp [JGraph, JAdj, OAdj] at hx; exact congrArg (Sum.inr ∘ OVert.a) hx
    | b j =>
      refine mem_of_unique_neighbor (JGraph k) hTD (ℓ := .inr (.lb j)) fun x hx => ?_
      rcases x with x | x
      · cases x <;> simp [JGraph, JAdj] at hx
      · cases x <;> simp [JGraph, JAdj, OAdj] at hx; exact congrArg (Sum.inr ∘ OVert.b) hx
    | _ => simp at hv
-- Sigma formulas for any S containing coreJ k

private lemma J_sigma (k : ℕ) (hk : 3 ≤ k) : ∀ S : Finset (OVert 3 ⊕ OVert k), coreJ k ⊆ S →
    (∀ i, sigma (JGraph k) S (.inl (.a i)) = 3 + ind (.inl (.la i) ∈ S) + ind (.inl .z ∈ S)) ∧
    (∀ j, sigma (JGraph k) S (.inl (.b j)) = 2 + ind (.inl (.lb j) ∈ S) + ind (.inl .t ∈ S) +
      if j.val < 2 then ind (.inl .z ∈ S) else 0) ∧
    (∀ i, sigma (JGraph k) S (.inl (.la i)) = 1) ∧
    (∀ j, sigma (JGraph k) S (.inl (.lb j)) = 1) ∧
    sigma (JGraph k) S (.inl .t) = 3 + ind (.inr .z ∈ S) ∧
    sigma (JGraph k) S (.inl .z) = 4 ∧
    (∀ i, sigma (JGraph k) S (.inr (.a i)) = k + ind (.inr (.la i) ∈ S) + ind (.inr .z ∈ S)) ∧
    (∀ j, sigma (JGraph k) S (.inr (.b j)) = (k - 1) + ind (.inr (.lb j) ∈ S) + ind (.inr .t ∈ S) +
      if j.val < 2 then ind (.inr .z ∈ S) else 0) ∧
    (∀ i, sigma (JGraph k) S (.inr (.la i)) = 1) ∧
    (∀ j, sigma (JGraph k) S (.inr (.lb j)) = 1) ∧
    sigma (JGraph k) S (.inr .t) = k ∧
    sigma (JGraph k) S (.inr .z) = (k + 1) + ind (.inl .t ∈ S) := by
  intro S hcore
  have ha1 : ∀ i, Sum.inl (OVert.a i) ∈ S := fun i => hcore (by simp [mem_coreJ])
  have hb1 : ∀ j, Sum.inl (OVert.b j) ∈ S := fun j => hcore (by simp [mem_coreJ])
  have ha2 : ∀ i, Sum.inr (OVert.a i) ∈ S := fun i => hcore (by simp [mem_coreJ])
  have hb2 : ∀ j, Sum.inr (OVert.b j) ∈ S := fun j => hcore (by simp [mem_coreJ])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, true_and, false_and]
    simp [weight_ite, hb1, ind, ite_and, Finset.sum_ite_eq] <;> omega
  · intro j; rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, true_and, false_and]
    simp [weight_ite, ha1, ind, ite_and, Finset.sum_ite_eq] <;> split_ifs <;> omega
  · intro i; rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, false_and]
    simp [weight_ite, ha1]
  · intro j; rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, false_and]
    simp [weight_ite, hb1]
  · rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, true_and, false_and]
    simp [weight_ite, hb1, ind]
  · rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, true_and, false_and]
    simp only [weight_ite, ha1, hb1, and_true, if_true, if_false,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, add_zero, zero_add]
    rw [count_fin_lt2 (by decide : 3 ≤ 3)]
  · intro i; rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, true_and, false_and]
    simp [weight_ite, hb2, ind, ite_and, Finset.sum_ite_eq] <;> omega
  · intro j; rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, true_and, false_and]
    simp [weight_ite, ha2, ind, ite_and, Finset.sum_ite_eq] <;> split_ifs <;> omega
  · intro i; rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, false_and]
    simp [weight_ite, ha2]
  · intro j; rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, false_and]
    simp [weight_ite, hb2]
  · rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, true_and, false_and]
    simp [weight_ite, hb2]
  · rw [sigma_eq_weight, Fintype.sum_sum_type, OVert.sum_univ, OVert.sum_univ]
    simp only [JAdj, OAdj, true_and, false_and]
    simp only [weight_ite, ha2, hb2, and_true, if_true, if_false,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, add_zero, zero_add]
    rw [count_fin_lt2 hk]
    simp only [ind]; omega
-- coreJ k is a PT set

private lemma J_core_pt (k : ℕ) (hk : 3 ≤ k) : IsProperTotalDominating (JGraph k) (coreJ k) := by
  obtain ⟨sa1, sb1, sla1, slb1, st1, sz1, sa2, sb2, sla2, slb2, st2, sz2⟩ :=
    J_sigma k hk (coreJ k) (Finset.Subset.refl _)
  have h0 : (∀ i, ind (Sum.inl (OVert.la i) ∈ coreJ k) = 0) ∧
      (∀ j, ind (Sum.inl (OVert.lb j) ∈ coreJ k) = 0) ∧
      ind (Sum.inl (OVert.t : OVert 3) ∈ coreJ k) = 0 ∧
      ind (Sum.inl (OVert.z : OVert 3) ∈ coreJ k) = 0 ∧
      (∀ i, ind (Sum.inr (OVert.la i) ∈ coreJ k) = 0) ∧
      (∀ j, ind (Sum.inr (OVert.lb j) ∈ coreJ k) = 0) ∧
      ind (Sum.inr (OVert.t : OVert k) ∈ coreJ k) = 0 ∧
      ind (Sum.inr (OVert.z : OVert k) ∈ coreJ k) = 0 := by
    refine ⟨fun _ => by simp [mem_coreJ, ind], fun _ => by simp [mem_coreJ, ind],
      by simp [mem_coreJ, ind], by simp [mem_coreJ, ind],
      fun _ => by simp [mem_coreJ, ind], fun _ => by simp [mem_coreJ, ind],
      by simp [mem_coreJ, ind], by simp [mem_coreJ, ind]⟩
  have hv : (∀ i, sigma (JGraph k) (coreJ k) (.inl (.a i)) = 3) ∧
      (∀ j, sigma (JGraph k) (coreJ k) (.inl (.b j)) = 2) ∧
      (∀ i, sigma (JGraph k) (coreJ k) (.inl (.la i)) = 1) ∧
      (∀ j, sigma (JGraph k) (coreJ k) (.inl (.lb j)) = 1) ∧
      sigma (JGraph k) (coreJ k) (.inl .t) = 3 ∧
      sigma (JGraph k) (coreJ k) (.inl .z) = 4 ∧
      (∀ i, sigma (JGraph k) (coreJ k) (.inr (.a i)) = k) ∧
      (∀ j, sigma (JGraph k) (coreJ k) (.inr (.b j)) = k - 1) ∧
      (∀ i, sigma (JGraph k) (coreJ k) (.inr (.la i)) = 1) ∧
      (∀ j, sigma (JGraph k) (coreJ k) (.inr (.lb j)) = 1) ∧
      sigma (JGraph k) (coreJ k) (.inr .t) = k ∧
      sigma (JGraph k) (coreJ k) (.inr .z) = k + 1 := by
    refine ⟨fun i => by rw [sa1, h0.1, h0.2.2.2.1],
      fun j => by rw [sb1, h0.2.1, h0.2.2.1, h0.2.2.2.1]; split_ifs <;> omega,
      sla1, slb1, by rw [st1, h0.2.2.2.2.2.2.2], sz1,
      fun i => by rw [sa2, h0.2.2.2.2.1, h0.2.2.2.2.2.2.2] <;> omega,
      fun j => by rw [sb2, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2]; split_ifs <;> omega,
      sla2, slb2, st2, by rw [sz2, h0.2.2.1]⟩
  refine ⟨fun v => ?_, fun u v huv => ?_⟩
  · rcases v with u | u <;> cases u <;>
      simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2] <;> omega
  · rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
      simp only [JGraph, JAdj, OAdj] at huv
    all_goals try exact False.elim huv
    all_goals simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2]
    all_goals omega
-- Every PT set equals coreJ k

private lemma J_unique (k : ℕ) (hk : 3 ≤ k) : ∀ S : Finset (OVert 3 ⊕ OVert k), IsProperTotalDominating (JGraph k) S → S = coreJ k := by
  intro S hPT
  have hcore := J_core_sub k S hPT.1
  obtain ⟨sa1, sb1, _, _, st1, sz1, sa2, sb2, _, _, st2, sz2⟩ := J_sigma k hk S hcore
  -- Block 1 forces τ₁ = 0
  have hlam1A : ∀ i, ind (Sum.inl (OVert.la i) ∈ S) = ind (Sum.inl (OVert.z : OVert 3) ∈ S) := fun i => by
    have hne := hPT.2 (.inl (.a i)) (.inl .z) trivial
    rw [sa1, sz1] at hne
    have h1 := ind_le_one (Sum.inl (OVert.la i) ∈ S)
    have h2 := ind_le_one (Sum.inl (OVert.z : OVert 3) ∈ S)
    omega
  have ht1_0 : ind (Sum.inl (OVert.t : OVert 3) ∈ S) = 0 := by
    let a0 : Fin (3 - 1) := ⟨0, by decide⟩
    let b0 : Fin 3 := ⟨0, by decide⟩
    have hbt := hPT.2 (.inl (.b b0)) (.inl .t) trivial
    have hbz := hPT.2 (.inl (.b b0)) (.inl .z) (by simp [JGraph, JAdj, OAdj, b0])
    have hba := hPT.2 (.inl (.b b0)) (.inl (.a a0)) trivial
    rw [sb1, st1] at hbt; rw [sb1, sz1] at hbz; rw [sb1, sa1, hlam1A a0] at hba
    simp only [if_pos (show b0.val < 2 from Nat.zero_lt_succ _)] at hbt hbz hba
    have h1 := ind_le_one (Sum.inl (OVert.lb b0) ∈ S)
    have h2 := ind_le_one (Sum.inl (OVert.t : OVert 3) ∈ S)
    have h3 := ind_le_one (Sum.inl (OVert.z : OVert 3) ∈ S)
    have h4 := ind_le_one (Sum.inr (OVert.z : OVert k) ∈ S)
    omega
  -- With τ₁ = 0, Block 2 has σ(z₂) = k + 1 and σ(t₂) = k, so Block 2 is forced to 0
  have hlam2A : ∀ i, ind (Sum.inr (OVert.la i) ∈ S) = ind (Sum.inr (OVert.z : OVert k) ∈ S) := fun i => by
    have hne := hPT.2 (.inr (.a i)) (.inr .z) trivial
    rw [sa2, sz2, ht1_0] at hne
    have h1 := ind_le_one (Sum.inr (OVert.la i) ∈ S)
    have h2 := ind_le_one (Sum.inr (OVert.z : OVert k) ∈ S)
    omega
  have hz2_0 : ind (Sum.inr (OVert.z : OVert k) ∈ S) = 0 := by
    by_contra hne
    have hz1 : ind (Sum.inr (OVert.z : OVert k) ∈ S) = 1 := by
      have := ind_le_one (Sum.inr (OVert.z : OVert k) ∈ S); omega
    let a0 : Fin (k - 1) := ⟨0, by omega⟩
    let b0 : Fin k := ⟨0, by omega⟩
    have h1 := hPT.2 (.inr (.b b0)) (.inr .t) trivial
    have h2 := hPT.2 (.inr (.b b0)) (.inr .z) (by simp [JGraph, JAdj, OAdj, b0])
    have h3 := hPT.2 (.inr (.b b0)) (.inr (.a a0)) trivial
    rw [sb2, st2] at h1; rw [sb2, sz2, ht1_0] at h2; rw [sb2, sa2, hlam2A a0] at h3
    simp only [if_pos (show b0.val < 2 from Nat.zero_lt_succ _)] at h1 h2 h3
    have hl := ind_le_one (Sum.inr (OVert.lb b0) ∈ S)
    have ht := ind_le_one (Sum.inr (OVert.t : OVert k) ∈ S)
    omega
  have ht2_0 : ind (Sum.inr (OVert.t : OVert k) ∈ S) = 0 := by
    let b0 : Fin k := ⟨0, by omega⟩
    have h1 := hPT.2 (.inr (.b b0)) (.inr .t) trivial
    have h2 := hPT.2 (.inr (.b b0)) (.inr .z) (by simp [JGraph, JAdj, OAdj, b0])
    rw [sb2, st2] at h1; rw [sb2, sz2, ht1_0] at h2
    simp only [if_pos (show b0.val < 2 from Nat.zero_lt_succ _), hz2_0] at h1 h2
    have hl := ind_le_one (Sum.inr (OVert.lb b0) ∈ S)
    have ht := ind_le_one (Sum.inr (OVert.t : OVert k) ∈ S)
    omega
  have hlb2_0 : ∀ j, ind (Sum.inr (OVert.lb j) ∈ S) = 0 := fun j => by
    have h1 := hPT.2 (.inr (.b j)) (.inr .t) trivial
    rw [sb2, st2, ht2_0, hz2_0] at h1
    have hl := ind_le_one (Sum.inr (OVert.lb j) ∈ S)
    split_ifs at h1 <;> omega
  -- Now ζ₂ = 0 gives σ(t₁) = 3, so Block 1 is forced to 0
  have hz1_0 : ind (Sum.inl (OVert.z : OVert 3) ∈ S) = 0 := by
    by_contra hne
    have hz1 : ind (Sum.inl (OVert.z : OVert 3) ∈ S) = 1 := by
      have := ind_le_one (Sum.inl (OVert.z : OVert 3) ∈ S); omega
    let a0 : Fin (3 - 1) := ⟨0, by decide⟩
    let b0 : Fin 3 := ⟨0, by decide⟩
    have h1 := hPT.2 (.inl (.b b0)) (.inl .t) trivial
    have h2 := hPT.2 (.inl (.b b0)) (.inl .z) (by simp [JGraph, JAdj, OAdj, b0])
    have h3 := hPT.2 (.inl (.b b0)) (.inl (.a a0)) trivial
    rw [sb1, st1, hz2_0] at h1; rw [sb1, sz1] at h2; rw [sb1, sa1, hlam1A a0] at h3
    simp only [if_pos (show b0.val < 2 from Nat.zero_lt_succ _), ht1_0] at h1 h2 h3
    have hl := ind_le_one (Sum.inl (OVert.lb b0) ∈ S)
    omega
  have hlb1_0 : ∀ j, ind (Sum.inl (OVert.lb j) ∈ S) = 0 := fun j => by
    have h1 := hPT.2 (.inl (.b j)) (.inl .t) trivial
    rw [sb1, st1, hz2_0, ht1_0, hz1_0] at h1
    have hl := ind_le_one (Sum.inl (OVert.lb j) ∈ S)
    split_ifs at h1 <;> omega
  ext v
  constructor
  · intro hvS
    rcases v with u | u
    · cases u with
      | a i => simp [mem_coreJ]
      | b j => simp [mem_coreJ]
      | la i => exact absurd hvS (ind_eq_zero.mp (by rw [hlam1A i, hz1_0]))
      | lb j => exact absurd hvS (ind_eq_zero.mp (hlb1_0 j))
      | t => exact absurd hvS (ind_eq_zero.mp ht1_0)
      | z => exact absurd hvS (ind_eq_zero.mp hz1_0)
    · cases u with
      | a i => simp [mem_coreJ]
      | b j => simp [mem_coreJ]
      | la i => exact absurd hvS (ind_eq_zero.mp (by rw [hlam2A i, hz2_0]))
      | lb j => exact absurd hvS (ind_eq_zero.mp (hlb2_0 j))
      | t => exact absurd hvS (ind_eq_zero.mp ht2_0)
      | z => exact absurd hvS (ind_eq_zero.mp hz2_0)
  · exact fun hv => hcore hv

/-- **Theorem J:** For every `k ≥ 3`, `J(3, k)` realizes `(2k + 4, 2k + 4, 2k + 4)`. -/
theorem realizable_even_rigid_ge_ten (k : ℕ) (hk : 3 ≤ k) :
    IsRealizable (2 * k + 4) (2 * k + 4) (2 * k + 4) := by
  refine ⟨OVert 3 ⊕ OVert k, inferInstance, inferInstance, JGraph k, inferInstance, ?_⟩
  have hcorePT := J_core_pt k hk
  refine ⟨JGraph_connected hk,
    ⟨coreJ k, hcorePT.1, card_coreJ hk⟩,
    fun S hTD => by rw [← card_coreJ hk]; exact Finset.card_le_card (J_core_sub k S hTD),
    ⟨coreJ k, hcorePT, card_coreJ hk⟩,
    ⟨coreJ k, hcorePT, card_coreJ hk⟩,
    fun S hPT => by rw [J_unique k hk S hPT, card_coreJ hk]; exact ⟨le_refl _, le_refl _⟩⟩

/-! ### Master dispatcher theorems resolving Problem 3.1 -/

/-- **Main Theorem (All Triples with `5 ≤ a ≤ b ≤ c`):**
Every triple `(a, b, c)` with `5 ≤ a ≤ b ≤ c` is realizable by a connected finite simple graph. -/
theorem realizable_all_ge_five (a b c : ℕ) (ha : 5 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    IsRealizable a b c := by
  by_cases hrigid : b = a ∧ c = a
  · obtain ⟨hb, hc⟩ := hrigid
    subst b
    subst c
    by_cases hodd : a % 2 = 1
    · have hk : 3 ≤ (a + 1) / 2 := by omega
      have hEq : 2 * ((a + 1) / 2) - 1 = a := by omega
      simpa [hEq] using realizable_odd_rigid ((a + 1) / 2) hk
    · by_cases ha6 : a = 6
      · subst ha6; exact realizable_6_6_6
      · by_cases ha8 : a = 8
        · subst ha8; exact realizable_8_8_8
        · have hk : 3 ≤ (a - 4) / 2 := by omega
          have hEq : 2 * ((a - 4) / 2) + 4 = a := by omega
          simpa [hEq] using realizable_even_rigid_ge_ten ((a - 4) / 2) hk
  · set p := b - a
    set q := c - b
    have hpq : 1 ≤ p + q := by omega
    by_cases hodd : a % 2 = 1
    · have hk : 3 ≤ (a + 1) / 2 := by omega
      have h1 : 2 * ((a + 1) / 2) - 1 = a := by omega
      have h2 : 2 * ((a + 1) / 2) - 1 + p = b := by omega
      have h3 : 2 * ((a + 1) / 2) - 1 + p + q = c := by omega
      convert realizable_odd_nonrigid ((a + 1) / 2) p q hk hpq using 1 <;> omega
    · have hk : 3 ≤ a / 2 := by omega
      have h1 : 2 * (a / 2) = a := by omega
      have h2 : 2 * (a / 2) + p = b := by omega
      have h3 : 2 * (a / 2) + p + q = c := by omega
      convert realizable_even_nonrigid (a / 2) p q hk hpq using 1 <;> omega

/-- **Resolution of Chartrand–Salehi–Zhang Problem 3.1 (`Discrete Math. Lett.` 17, 2026):**
The answer to Problem 3.1 is **No**: all four exceptional triples `(3,4,4)`, `(3,4,5)`,
`(4,5,5)`, `(4,5,6)` and every triple `(a, b, c)` with `5 ≤ a ≤ b ≤ c` (including the entire
open region `5 ≤ a ≤ b ≤ 2a - 2`) are realizable by connected finite simple graphs. -/
theorem problem_3_1_resolved :
    IsRealizable 3 4 4 ∧
    IsRealizable 3 4 5 ∧
    IsRealizable 4 5 5 ∧
    IsRealizable 4 5 6 ∧
    ∀ a b c : ℕ, 5 ≤ a → a ≤ b → b ≤ c → IsRealizable a b c :=
  ⟨realizable_3_4_4, realizable_3_4_5, realizable_4_5_5, realizable_4_5_6, realizable_all_ge_five⟩

end ProperTotalDominationTriples
