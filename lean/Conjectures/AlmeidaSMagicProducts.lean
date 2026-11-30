import Mathlib

/-!
# S-magic constants of `K(n,r) × C₄` and `K(n,r) □ C₄`

M. Almeida, *On S-magic labeling of graph products*, Bull. Inst. Combin. Appl. 106 (2026) 59–81,
Problems 2.8 and 2.15.

* `almeida_problem_2_8`: for `n ≥ 1`, `r ≥ 2`,
  `M(K(n,r) × C₄) = {(r-1)a : a ≥ n(4rn+1)}`.
* `almeida_problem_2_15`: for `r ≥ 2` and odd `n ≥ 3`,
  `M(K(n,r) □ C₄) = {h(n(r-1)+2) : h ≥ h_min}` with `h_min = 2nr+1` (`r` even), `2nr+2` (`r` odd).

The upper-bound constructions use explicit Skolem sequences of order `4s`, O'Keefe's explicit
hooked Skolem sequences of order `4k+2`, an explicit family for `n = 5`, and 4-block padding.
-/

namespace AlmeidaSMagicProducts

open Finset

/-! ## Definitions (Almeida, Def. 1.1) -/

/-- `l` is an S-magic labeling of `G` with constant `k`: distinct positive labels whose sum over
every open neighbourhood is `k`. -/
def IsSMagicLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : V → ℕ) (k : ℕ) : Prop :=
  Function.Injective l ∧ (∀ v, 0 < l v) ∧ ∀ v, ∑ u ∈ G.neighborFinset v, l u = k

/-- `M(G)`: the set of all S-magic constants of `G`. -/
def SMagicConstants {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℕ :=
  {k | ∃ l : V → ℕ, IsSMagicLabeling G l k}

/-- `K(n,r)`: `r` parts of size `n`; vertices are adjacent iff they lie in different parts. -/
def completeMultipartite (n r : ℕ) : SimpleGraph (Fin n × Fin r) where
  Adj x y := x.2 ≠ y.2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (n r : ℕ) : DecidableRel (completeMultipartite n r).Adj :=
  fun x y => inferInstanceAs (Decidable (x.2 ≠ y.2))

/-- The 4-cycle on `ZMod 4`. -/
def cycle4 : SimpleGraph (ZMod 4) where
  Adj a b := b - a = 1 ∨ a - b = 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rw [sub_self] at h; exact absurd h (by decide)⟩

instance : DecidableRel cycle4.Adj :=
  fun a b => inferInstanceAs (Decidable (b - a = 1 ∨ a - b = 1))

/-- Direct (tensor) product `G × H`. -/
def directProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : DecidableRel (directProd G H).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1 ∧ H.Adj x.2 y.2))

/-- Cartesian product `G □ H`. -/
def cartesianProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj x y := (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
    (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.1.ne rfl) (fun h => h.2.ne rfl)⟩

instance {V W : Type*} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (cartesianProd G H).Adj :=
  fun x y => inferInstanceAs
    (Decidable ((G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)))

/-- Vertex type of `K(n,r) · C₄`. -/
abbrev Vx (n r : ℕ) := (Fin n × Fin r) × ZMod 4

/-! ## Finite facts about `ZMod 4` -/

/-- Parity class of `m ∈ ZMod 4`. -/
def par (m : ZMod 4) : Bool := decide (m.val % 2 = 1)

lemma par_add2 : ∀ m : ZMod 4, par (m + 2) = par m := by decide
lemma low_add2 : ∀ m : ZMod 4, ((m + 2).val < 2 ↔ ¬ m.val < 2) := by decide
lemma par_low_inj : ∀ m m' : ZMod 4, par m = par m' → (m.val < 2 ↔ m'.val < 2) → m = m' := by
  decide
lemma z31 : ∀ m : ZMod 4, m + 3 + 1 = m := by decide
lemma z33 : ∀ m : ZMod 4, m + 3 + 3 = m + 2 := by decide
lemma z13 : ∀ m : ZMod 4, m + 1 + 2 = m + 3 := by decide
lemma z21 : ∀ m : ZMod 4, m + 2 + 1 = m + 3 := by decide
lemma z23 : ∀ m : ZMod 4, m + 2 + 3 = m + 1 := by decide
lemma z22 : ∀ m : ZMod 4, m + 2 + 2 = m := by decide
lemma c4_filter : ∀ m : ZMod 4, univ.filter (cycle4.Adj m) = {m + 1, m + 3} := by decide
lemma c4_ne : ∀ m : ZMod 4, m + 1 ≠ m + 3 := by decide

lemma sum_zmod4 {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ m, f m = f 0 + f 1 + f 2 + f 3 := by
  have h : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

lemma c4_sum {M : Type*} [AddCommMonoid M] (m : ZMod 4) (f : ZMod 4 → M) :
    ∑ m', (if cycle4.Adj m m' then f m' else 0) = f (m + 1) + f (m + 3) := by
  rw [← Finset.sum_filter, c4_filter, Finset.sum_pair (c4_ne m)]

/-! ## Generic helpers -/

lemma sum_nbr {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : V → ℕ)
    (v : V) : ∑ u ∈ G.neighborFinset v, l u = ∑ u, if G.Adj v u then l u else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp

lemma sum_ite_ne_add {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M] (f : α → M)
    (p : α) : (∑ q, if p ≠ q then f q else 0) + f p = ∑ q, f q := by
  have h : ∀ q, f q = (if p ≠ q then f q else 0) + (if p = q then f q else 0) := fun q => by
    by_cases hq : p = q <;> simp [hq]
  conv_rhs => rw [Finset.sum_congr rfl (fun q _ => h q), Finset.sum_add_distrib,
    Finset.sum_ite_eq]
  simp

lemma enc_lt {R c i n : ℕ} (hc : c < R) (hi : i < n) : c + R * i < R * n := by
  have : R * (i + 1) ≤ R * n := Nat.mul_le_mul_left R hi
  rw [Nat.mul_succ] at this
  omega

lemma enc_ge {R c i : ℕ} (hi : i ≠ 0) : R ≤ c + R * i := by
  have : R ≤ R * i := Nat.le_mul_of_pos_right R (Nat.pos_of_ne_zero hi)
  omega

lemma enc_inj {R c c' i i' : ℕ} (hc : c < R) (hc' : c' < R) (h : c + R * i = c' + R * i') :
    c = c' ∧ i = i' := by
  have h1 : (c + R * i) % R = c := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have h2 : (c' + R * i') % R = c' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc']
  have hcc : c = c' := by rw [← h1, ← h2, h]
  clear h1 h2
  exact ⟨hcc, Nat.eq_of_mul_eq_mul_left (by omega : 0 < R) (by omega : R * i = R * i')⟩

/-- Distinct positive integers: `N (N+1) ≤ 2 Σ`. -/
lemma finset_lb : ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  intro S
  refine Finset.induction_on_max S (by simp) ?_
  intro a s ha ih hpos
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  rw [Finset.card_insert_of_notMem has, Finset.sum_insert has]
  have h1 := ih (fun x hx => hpos x (Finset.mem_insert_of_mem hx))
  have ha0 := hpos a (Finset.mem_insert_self a s)
  have hcard : s.card + 1 ≤ a := by
    have hsub : s ⊆ Finset.Icc 1 (a - 1) := fun x hx => by
      have := ha x hx
      have := hpos x (Finset.mem_insert_of_mem hx)
      simp only [Finset.mem_Icc]
      omega
    have := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at this
    omega
  nlinarith

lemma injective_lb {α : Type*} [Fintype α] {f : α → ℕ} (hf : Function.Injective f)
    (hpos : ∀ x, 0 < f x) : Fintype.card α * (Fintype.card α + 1) ≤ 2 * ∑ x, f x := by
  have h := finset_lb (Finset.univ.image f) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    exact hpos y)
  rwa [Finset.card_image_of_injective _ hf, Finset.card_univ,
    Finset.sum_image (fun x _ y _ h => hf h)] at h

/-! ## Neighbourhood sums -/

section Nbr
variable {n r : ℕ}

lemma direct_sum (l : Vx n r → ℕ) (i : Fin n) (p : Fin r) (m : ZMod 4) :
    ∑ u ∈ (directProd (completeMultipartite n r) cycle4).neighborFinset ((i, p), m), l u
      = ∑ x : Fin n × Fin r, if p ≠ x.2 then l (x, m + 1) + l (x, m + 3) else 0 := by
  rw [sum_nbr, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hadj : ∀ m', (directProd (completeMultipartite n r) cycle4).Adj ((i, p), m) (x, m') ↔
      (p ≠ x.2 ∧ cycle4.Adj m m') := fun _ => Iff.rfl
  simp only [hadj]
  by_cases hx : p = x.2
  · simp [hx]
  · simp only [hx, ne_eq, not_false_eq_true, true_and, if_true]
    exact c4_sum m (fun m' => l (x, m'))

lemma cart_sum (l : Vx n r → ℕ) (i : Fin n) (p : Fin r) (m : ZMod 4) :
    ∑ u ∈ (cartesianProd (completeMultipartite n r) cycle4).neighborFinset ((i, p), m), l u
      = (∑ x : Fin n × Fin r, if p ≠ x.2 then l (x, m) else 0)
        + (l ((i, p), m + 1) + l ((i, p), m + 3)) := by
  rw [sum_nbr, Fintype.sum_prod_type]
  have hadj : ∀ x m', (cartesianProd (completeMultipartite n r) cycle4).Adj ((i, p), m) (x, m') ↔
      ((p ≠ x.2 ∧ m = m') ∨ ((i, p) = x ∧ cycle4.Adj m m')) := fun _ _ => Iff.rfl
  have hx : ∀ x : Fin n × Fin r, (∑ m', if (cartesianProd (completeMultipartite n r) cycle4).Adj
      ((i, p), m) (x, m') then l (x, m') else 0) = (if p ≠ x.2 then l (x, m) else 0)
        + (if (i, p) = x then l ((i, p), m + 1) + l ((i, p), m + 3) else 0) := by
    intro x
    simp only [hadj]
    rcases eq_or_ne (i, p) x with rfl | hne
    · simp only [ne_eq, not_true_eq_false, false_and, false_or, true_and, if_true, if_false,
        zero_add]
      exact c4_sum m (fun m' => l ((i, p), m'))
    · simp only [hne, false_and, or_false, if_false, add_zero]
      by_cases hpx : p = x.2
      · simp [hpx]
      · simp only [hpx, ne_eq, not_false_eq_true, true_and, if_true]
        rw [Finset.sum_ite_eq]
        simp
  rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

end Nbr

/-! ## Problem 2.8: `K(n,r) × C₄` -/

section ProblemA
variable {n r : ℕ}

/-- Block sum of part `q` over the parity class of `m`. -/
def blockA (l : Vx n r → ℕ) (q : Fin r) (m : ZMod 4) : ℕ :=
  ∑ j : Fin n, (l ((j, q), m) + l ((j, q), m + 2))

theorem direct_nec (hn : 1 ≤ n) (hr : 2 ≤ r) {l : Vx n r → ℕ} {k : ℕ}
    (hl : IsSMagicLabeling (directProd (completeMultipartite n r) cycle4) l k) :
    ∃ a, n * (4 * r * n + 1) ≤ a ∧ k = (r - 1) * a := by
  obtain ⟨hinj, hpos, hw⟩ := hl
  have key : ∀ p m, k + blockA l p m = ∑ q, blockA l q m := by
    intro p m
    have h := hw ((⟨0, by omega⟩, p), m + 3)
    rw [direct_sum, z31, z33] at h
    rw [← h, ← sum_ite_ne_add (fun q => blockA l q m) p]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p ≠ q
    · simp [hpq, blockA]
    · simp [hpq]
  have hr0 : 0 < r := by omega
  set β : ZMod 4 → ℕ := fun m => blockA l ⟨0, hr0⟩ m with hβ
  have hconst : ∀ q m, blockA l q m = β m := by
    intro q m
    have h1 := key q m
    have h2 := key ⟨0, hr0⟩ m
    simp only [hβ]
    omega
  have hsum : ∀ m, ∑ q, blockA l q m = r * β m := by
    intro m
    rw [Finset.sum_congr rfl (fun q _ => hconst q m), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hk : ∀ m, k = (r - 1) * β m := by
    intro m
    have h := key ⟨0, hr0⟩ m
    rw [hsum m] at h
    have hr1 : r * β m = (r - 1) * β m + β m := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      ring
    simp only [hβ] at h hr1 ⊢
    omega
  have h01 : β 0 = β 1 := by
    have := (hk 0).symm.trans (hk 1)
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  refine ⟨β 0, ?_, hk 0⟩
  have htot : ∑ v, l v = 2 * r * β 0 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Fin n × Fin r, ∑ m, l (x, m)
        = (l (x, 0) + l (x, 0 + 2)) + (l (x, 1) + l (x, 1 + 2)) := by
      intro x
      rw [sum_zmod4, show (0 : ZMod 4) + 2 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide]
      ring
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_add_distrib, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_comm (f := fun x y =>
        l ((x, y), 1) + l ((x, y), 1 + 2))]
    have h2 : ∀ m, ∑ q : Fin r, ∑ j : Fin n, (l ((j, q), m) + l ((j, q), m + 2)) = r * β m :=
      fun m => hsum m
    rw [h2, h2, ← h01]
    ring
  have hlb := injective_lb hinj hpos
  rw [htot] at hlb
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hlb
  have hr4 : 0 < 4 * r := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hr4
  have : n * r * 4 * (n * r * 4 + 1) = 4 * r * (n * (4 * r * n + 1)) := by ring
  nlinarith

/-- `t`-code of a vertex: distinct values `< 2rn`; values `< 2r` exactly on row `i = 0`. -/
def tA (e : Fin r × Bool ≃ Fin (2 * r)) (x : Fin n × Fin r) (m : ZMod 4) : ℕ :=
  (e (x.2, par m)).val + 2 * r * x.1.val

/-- The labeling realising `(r-1)(n(4rn+1)+E)`. -/
def lA (e : Fin r × Bool ≃ Fin (2 * r)) (E : ℕ) (v : Vx n r) : ℕ :=
  if v.2.val < 2 then tA e v.1 v.2 + 1
  else 4 * r * n - tA e v.1 v.2 + (if v.1.1.val = 0 then E else 0)

theorem direct_suff (hr : 2 ≤ r) (a : ℕ) (ha : n * (4 * r * n + 1) ≤ a) :
    (r - 1) * a ∈ SMagicConstants (directProd (completeMultipartite n r) cycle4) := by
  have hcard : Fintype.card (Fin r × Bool) = Fintype.card (Fin (2 * r)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]; ring
  set e : Fin r × Bool ≃ Fin (2 * r) := Fintype.equivOfCardEq hcard
  set E := a - n * (4 * r * n + 1) with hE
  have ht : ∀ (x : Fin n × Fin r) m, tA e x m < 2 * r * n := fun x m => enc_lt (e (x.2, par m)).isLt x.1.isLt
  have hN : 4 * r * n = 2 * (2 * r * n) := by ring
  have ht0 : ∀ (x : Fin n × Fin r) m, x.1.val = 0 → tA e x m < 2 * r := fun x m h => by
    simp only [tA, h, mul_zero, add_zero]; exact (e _).isLt
  have ht1 : ∀ (x : Fin n × Fin r) m, x.1.val ≠ 0 → 2 * r ≤ tA e x m := fun x m h => enc_ge h
  have hpair : ∀ (x : Fin n × Fin r) m, lA e E (x, m) + lA e E (x, m + 2)
      = 4 * r * n + 1 + (if x.1.val = 0 then E else 0) := by
    intro x m
    have h1 : tA e x (m + 2) = tA e x m := by simp only [tA, par_add2]
    have h3 := ht x m
    simp only [lA]
    rw [h1]
    by_cases hm : m.val < 2
    · rw [if_pos hm, if_neg (fun h => (low_add2 m).mp h hm)]
      split_ifs <;> omega
    · rw [if_neg hm, if_pos ((low_add2 m).mpr hm)]
      split_ifs <;> omega
  refine ⟨lA e E, ?_, ?_, ?_⟩
  · -- injectivity
    rintro ⟨x, m⟩ ⟨y, m'⟩ h
    have hx := ht x m
    have hy := ht y m'
    have key : tA e x m = tA e y m' ∧ (m.val < 2 ↔ m'.val < 2) := by
      simp only [lA] at h
      by_cases hm : m.val < 2 <;> by_cases hm' : m'.val < 2
      · rw [if_pos hm, if_pos hm'] at h; exact ⟨by omega, by tauto⟩
      · rw [if_pos hm, if_neg hm'] at h; split_ifs at h <;> omega
      · rw [if_neg hm, if_pos hm'] at h; split_ifs at h <;> omega
      · rw [if_neg hm, if_neg hm'] at h
        refine ⟨?_, by tauto⟩
        by_cases hx0 : x.1.val = 0 <;> by_cases hy0 : y.1.val = 0
        · rw [if_pos hx0, if_pos hy0] at h; omega
        · rw [if_pos hx0, if_neg hy0] at h
          have := ht0 x m hx0; have := ht1 y m' hy0; omega
        · rw [if_neg hx0, if_pos hy0] at h
          have := ht1 x m hx0; have := ht0 y m' hy0; omega
        · rw [if_neg hx0, if_neg hy0] at h; omega
    obtain ⟨h1, h2⟩ := key
    obtain ⟨hc, hi⟩ := enc_inj (e (x.2, par m)).isLt (e (y.2, par m')).isLt h1
    have he : (x.2, par m) = (y.2, par m') := e.injective (Fin.ext hc)
    simp only [Prod.mk.injEq] at he
    have hm : m = m' := par_low_inj m m' he.2 h2
    have hxy : x = y := Prod.ext (Fin.ext hi) he.1
    rw [hxy, hm]
  · -- positivity
    rintro ⟨x, m⟩
    have := ht x m
    simp only [lA]
    split_ifs <;> omega
  · -- constant weight
    rintro ⟨⟨i, p⟩, m⟩
    rw [direct_sum]
    have hrow : ∀ x : Fin n × Fin r, lA e E (x, m + 1) + lA e E (x, m + 3)
        = 4 * r * n + 1 + (if x.1.val = 0 then E else 0) := fun x => by
      rw [← z13 m]; exact hpair x (m + 1)
    simp only [hrow]
    have hcol : ∀ q : Fin r, ∑ j : Fin n, (4 * r * n + 1 + (if j.val = 0 then E else 0))
        = a := by
      intro q
      have hn : 0 < n := Fin.pos i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have : ∑ j : Fin n, (if j.val = 0 then E else 0) = E := by
        have hj : ∀ j : Fin n, (if j.val = 0 then E else 0)
            = (if (⟨0, hn⟩ : Fin n) = j then E else 0) := by
          intro j
          by_cases h : j.val = 0
          · rw [if_pos h, if_pos (Fin.ext h.symm)]
          · rw [if_neg h, if_neg (fun h' => h (by rw [← h']))]
        rw [Finset.sum_congr rfl (fun j _ => hj j)]
        simp
      rw [this]
      omega
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h3 : ∀ q : Fin r, ∑ j : Fin n, (if p ≠ q then 4 * r * n + 1
        + (if j.val = 0 then E else 0) else 0) = if p ≠ q then a else 0 := by
      intro q
      by_cases hpq : p ≠ q
      · simp only [if_pos hpq]; exact hcol q
      · simp [hpq]
    simp only [h3]
    have h4 := sum_ite_ne_add (fun _ : Fin r => a) p
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
    have hr1 : r * a = (r - 1) * a + a := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      ring
    omega

theorem almeida_problem_2_8 (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r) :
    SMagicConstants (directProd (completeMultipartite n r) cycle4)
      = {k | ∃ a, n * (4 * r * n + 1) ≤ a ∧ k = (r - 1) * a} := by
  ext k
  constructor
  · rintro ⟨l, hl⟩
    exact direct_nec hn hr hl
  · rintro ⟨a, ha, rfl⟩
    exact direct_suff hr a ha

end ProblemA

/-! ## Problem 2.15: sufficiency from balanced partitions -/

/-- `Good n r B`: `2r` groups (`ι`) of `n` slots (`κ`) carrying distinct values in `[1, B]`
with signs such that every group has zero signed sum. -/
def Good (n r B : ℕ) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (V : ι → κ → ℕ) (σ : ι → κ → Bool),
    Fintype.card ι = 2 * r ∧ Fintype.card κ = n ∧
    (∀ a k, 1 ≤ V a k ∧ V a k ≤ B) ∧
    (∀ a k b j, V a k = V b j → a = b ∧ k = j) ∧
    (∀ a, ∑ k, (if σ a k then V a k else 0) = ∑ k, (if σ a k then 0 else V a k))

lemma low_add2b : ∀ m : ZMod 4, decide ((m + 2).val < 2) = !decide (m.val < 2) := by decide
lemma bool3 : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide

section ProblemB
variable {n r : ℕ}

/-- The labeling of `K(n,r) □ C₄` built from a balanced partition. -/
def lB {ι κ : Type} (e1 : Fin r × Bool ≃ ι) (e2 : Fin n ≃ κ) (V : ι → κ → ℕ)
    (σ : ι → κ → Bool) (h : ℕ) (v : Vx n r) : ℕ :=
  if decide (v.2.val < 2) = σ (e1 (v.1.2, par v.2)) (e2 v.1.1)
  then h + V (e1 (v.1.2, par v.2)) (e2 v.1.1) else h - V (e1 (v.1.2, par v.2)) (e2 v.1.1)

lemma lB_pair {ι κ : Type} (e1 : Fin r × Bool ≃ ι) (e2 : Fin n ≃ κ) (V : ι → κ → ℕ)
    (σ : ι → κ → Bool) {h : ℕ} (hVh : ∀ a k, V a k < h) (x : Fin n × Fin r) (m : ZMod 4) :
    lB e1 e2 V σ h (x, m) + lB e1 e2 V σ h (x, m + 2) = 2 * h := by
  simp only [lB, par_add2, low_add2b]
  have := hVh (e1 (x.2, par m)) (e2 x.1)
  cases decide (m.val < 2) <;> cases σ (e1 (x.2, par m)) (e2 x.1) <;> simp <;> omega

lemma row_sum {κ : Type} [Fintype κ] (V : κ → ℕ) (σ : κ → Bool) (h : ℕ) (hV : ∀ k, V k < h)
    (hbal : ∑ k, (if σ k then V k else 0) = ∑ k, (if σ k then 0 else V k)) (d : Bool) :
    ∑ k, (if d = σ k then h + V k else h - V k) = Fintype.card κ * h := by
  cases d
  · have key : ∀ k, (if false = σ k then h + V k else h - V k) + (if σ k then V k else 0)
        = h + (if σ k then 0 else V k) := by
      intro k; have := hV k
      cases σ k
      all_goals simp
      all_goals omega
    have hs := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => key k)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hs
    omega
  · have key : ∀ k, (if true = σ k then h + V k else h - V k) + (if σ k then 0 else V k)
        = h + (if σ k then V k else 0) := by
      intro k; have := hV k
      cases σ k
      all_goals simp
      all_goals omega
    have hs := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => key k)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hs
    omega

theorem cart_suff (hr : 2 ≤ r) {B h : ℕ} (hg : Good n r B) (hh : B < h) :
    h * (n * (r - 1) + 2) ∈ SMagicConstants (cartesianProd (completeMultipartite n r) cycle4) := by
  obtain ⟨ι, κ, _, _, V, σ, hι, hκ, hV, hinj, hbal⟩ := hg
  obtain ⟨e1⟩ : Nonempty (Fin r × Bool ≃ ι) := ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hι]; ring)⟩
  obtain ⟨e2⟩ : Nonempty (Fin n ≃ κ) := ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hκ])⟩
  have hVh : ∀ a k, V a k < h := fun a k => by have := hV a k; omega
  have hrow : ∀ (q : Fin r) (m : ZMod 4), ∑ j : Fin n, lB e1 e2 V σ h ((j, q), m) = n * h := by
    intro q m
    have h1 := Equiv.sum_comp e2 (fun k => if decide (m.val < 2) = σ (e1 (q, par m)) k
      then h + V (e1 (q, par m)) k else h - V (e1 (q, par m)) k)
    have h2 := row_sum (V (e1 (q, par m))) (σ (e1 (q, par m))) h (fun k => hVh _ k) (hbal _)
      (decide (m.val < 2))
    rw [hκ] at h2
    exact h1.trans h2
  refine ⟨lB e1 e2 V σ h, ?_, ?_, ?_⟩
  · rintro ⟨⟨i, p⟩, m⟩ ⟨⟨i', p'⟩, m'⟩ heq
    have h1 := hV (e1 (p, par m)) (e2 i)
    have h2 := hV (e1 (p', par m')) (e2 i')
    simp only [lB] at heq
    by_cases c1 : decide (m.val < 2) = σ (e1 (p, par m)) (e2 i) <;>
      by_cases c2 : decide (m'.val < 2) = σ (e1 (p', par m')) (e2 i')
    · rw [if_pos c1, if_pos c2] at heq
      obtain ⟨ha, hk⟩ := hinj _ _ _ _ (by omega : V (e1 (p, par m)) (e2 i)
        = V (e1 (p', par m')) (e2 i'))
      have he1 := e1.injective ha
      have he2 := e2.injective hk
      simp only [Prod.mk.injEq] at he1
      rw [ha, hk] at c1
      have hm := par_low_inj m m' he1.2 (decide_eq_decide.mp (c1.trans c2.symm))
      rw [he2, he1.1, hm]
    · rw [if_pos c1, if_neg c2] at heq; omega
    · rw [if_neg c1, if_pos c2] at heq; omega
    · rw [if_neg c1, if_neg c2] at heq
      obtain ⟨ha, hk⟩ := hinj _ _ _ _ (by omega : V (e1 (p, par m)) (e2 i)
        = V (e1 (p', par m')) (e2 i'))
      have he1 := e1.injective ha
      have he2 := e2.injective hk
      simp only [Prod.mk.injEq] at he1
      rw [ha, hk] at c1
      have hm := par_low_inj m m' he1.2 (decide_eq_decide.mp (bool3 _ _ _ c1 c2))
      rw [he2, he1.1, hm]
  · rintro ⟨⟨i, p⟩, m⟩
    have := hV (e1 (p, par m)) (e2 i)
    simp only [lB]
    split_ifs <;> omega
  · rintro ⟨⟨i, p⟩, m⟩
    rw [cart_sum, ← z13 m, lB_pair e1 e2 V σ hVh]
    have h2 : (∑ x : Fin n × Fin r, if p ≠ x.2 then lB e1 e2 V σ h (x, m) else 0)
        = ∑ q, if p ≠ q then n * h else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p ≠ q
      · simp only [if_pos hpq]; exact hrow q m
      · simp [hpq]
    rw [h2]
    have h4 : (∑ q, if p ≠ q then n * h else 0) + n * h = ∑ _q : Fin r, n * h :=
      sum_ite_ne_add (fun _ : Fin r => n * h) p
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
    have hr1 : r * (n * h) = (r - 1) * (n * h) + n * h := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      ring
    have hgoal : h * (n * (r - 1) + 2) = (r - 1) * (n * h) + 2 * h := by ring
    omega

/-! ## Problem 2.15: necessity -/

/-- Row sum `S^m_p`. -/
def rowS (l : Vx n r → ℕ) (p : Fin r) (m : ZMod 4) : ℕ := ∑ j : Fin n, l ((j, p), m)

lemma cancel_r {r X Y : ℕ} (hr : 2 ≤ r) (h : X + r * Y = Y + r * X) : X = Y := by
  have h' := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at h'
  have hm : ((r : ℤ) - 1) * ((X : ℤ) - Y) = 0 := by linear_combination (-1 : ℤ) * h'
  rcases mul_eq_zero.mp hm with h1 | h1
  · have : (2 : ℤ) ≤ r := by exact_mod_cast hr
    linarith
  · have : (X : ℤ) = Y := by linarith
    exact_mod_cast this

lemma gauss (N : ℕ) : 2 * ∑ t ∈ Finset.Icc 1 N, t = N * (N + 1) := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

/-- Index of the two `C₄`-antipodal pairs. -/
def bz (b : Bool) : ZMod 4 := if b then 1 else 0

lemma bz1 : ∀ b b' : Bool, bz b = bz b' → b = b' := by decide
lemma bz2 : ∀ b b' : Bool, bz b ≠ bz b' + 2 := by decide
lemma bz3 : ∀ b b' : Bool, bz b + 2 = bz b' + 2 → b = b' := by decide
lemma zne2 : ∀ m : ZMod 4, m ≠ m + 2 := by decide
lemma zcases : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 0 + 2 ∨ m = 1 + 2 := by decide

/-- The smaller label of each antipodal pair. -/
def phiB (l : Vx n r → ℕ) (z : Fin n × Fin r × Bool) : ℕ :=
  min (l ((z.1, z.2.1), bz z.2.2)) (l ((z.1, z.2.1), bz z.2.2 + 2))

theorem cart_nec (hn : 3 ≤ n) (hodd : n % 2 = 1) (hr : 2 ≤ r) {l : Vx n r → ℕ} {k : ℕ}
    (hl : IsSMagicLabeling (cartesianProd (completeMultipartite n r) cycle4) l k) :
    ∃ h, (if Even r then 2 * n * r + 1 else 2 * n * r + 2) ≤ h ∧ k = h * (n * (r - 1) + 2) := by
  obtain ⟨hinj, hpos, hw⟩ := hl
  obtain ⟨i0⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p0⟩ : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  -- weight equation at ((i,p),m)
  have E : ∀ i p m, k + rowS l p m
      = (∑ q, rowS l q m) + (l ((i, p), m + 1) + l ((i, p), m + 3)) := by
    intro i p m
    have h := hw ((i, p), m)
    rw [cart_sum] at h
    have h2 : (∑ x : Fin n × Fin r, if p ≠ x.2 then l (x, m) else 0)
        = ∑ q, if p ≠ q then rowS l q m else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p ≠ q
      · simp [hpq, rowS]
      · simp [hpq]
    have h3 : (∑ q, if p ≠ q then rowS l q m else 0) + rowS l p m = ∑ q, rowS l q m :=
      sum_ite_ne_add (fun q => rowS l q m) p
    omega
  have hA : ∀ p m, rowS l p m + ∑ q, rowS l q (m + 2) = rowS l p (m + 2) + ∑ q, rowS l q m := by
    intro p m
    have h1 := E i0 p m
    have h2 := E i0 p (m + 2)
    rw [z21, z23] at h2
    omega
  have hT : ∀ m, ∑ q, rowS l q m = ∑ q, rowS l q (m + 2) := by
    intro m
    have hs := Finset.sum_congr rfl (fun p (_ : p ∈ Finset.univ) => hA p m)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hs
    exact cancel_r hr hs
  have hS : ∀ p m, rowS l p m = rowS l p (m + 2) := by
    intro p m; have := hA p m; have := hT m; omega
  have hB : ∀ p m, n * k + n * rowS l p m = n * ∑ q, rowS l q m + 2 * rowS l p (m + 1) := by
    intro p m
    have hs := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => E i p m)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hs
    have e1 : ∑ i : Fin n, l ((i, p), m + 1) = rowS l p (m + 1) := rfl
    have e3 : ∑ i : Fin n, l ((i, p), m + 3) = rowS l p (m + 1) := by
      show rowS l p (m + 3) = _
      rw [← z13 m, ← hS p (m + 1)]
    omega
  have hz1 : (0 : ZMod 4) + 1 = 1 := by decide
  have hz2 : (1 : ZMod 4) + 1 = 0 + 2 := by decide
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  -- all parts have the same row sums
  have hconst : ∀ p, rowS l p 0 = rowS l p0 0 ∧ rowS l p 1 = rowS l p0 1 := by
    intro p
    have a0 := hB p 0
    have a1 := hB p 1
    have b0 := hB p0 0
    have b1 := hB p0 1
    rw [hz1] at a0 b0
    rw [hz2, ← hS p 0] at a1
    rw [hz2, ← hS p0 0] at b1
    have c0 := congrArg (Nat.cast : ℕ → ℤ) a0
    have c1 := congrArg (Nat.cast : ℕ → ℤ) a1
    have d0 := congrArg (Nat.cast : ℕ → ℤ) b0
    have d1 := congrArg (Nat.cast : ℕ → ℤ) b1
    push_cast at c0 c1 d0 d1
    have hx : ((n : ℤ) * n - 4) * ((rowS l p 0 : ℤ) - rowS l p0 0) = 0 := by
      linear_combination (n : ℤ) * (c0 - d0) + 2 * (c1 - d1)
    rcases mul_eq_zero.mp hx with h1 | h1
    · nlinarith
    · have hx' : (rowS l p 0 : ℤ) = rowS l p0 0 := by linarith
      have hy : (2 : ℤ) * ((rowS l p 1 : ℤ) - rowS l p0 1) = 0 := by
        linear_combination -(c0 - d0) + (n : ℤ) * hx'
      have hy' : (rowS l p 1 : ℤ) = rowS l p0 1 := by linarith
      exact ⟨by exact_mod_cast hx', by exact_mod_cast hy'⟩
  have hsum : ∀ m : ZMod 4, (∀ q, rowS l q m = rowS l p0 m) →
      ∑ q, rowS l q m = r * rowS l p0 m := by
    intro m hc
    rw [Finset.sum_congr rfl (fun q _ => hc q), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hT0 := hsum 0 (fun q => (hconst q).1)
  have hT1 := hsum 1 (fun q => (hconst q).2)
  have hxy : rowS l p0 0 = rowS l p0 1 := by
    have b0 := hB p0 0
    have b1 := hB p0 1
    rw [hz1, hT0] at b0
    rw [hz2, ← hS p0 0, hT1] at b1
    have c0 := congrArg (Nat.cast : ℕ → ℤ) b0
    have c1 := congrArg (Nat.cast : ℕ → ℤ) b1
    push_cast at c0 c1
    have hx : ((n : ℤ) * ((r : ℤ) - 1) - 2) * ((rowS l p0 0 : ℤ) - rowS l p0 1) = 0 := by
      linear_combination c1 - c0
    rcases mul_eq_zero.mp hx with h1 | h1
    · nlinarith
    · have : (rowS l p0 0 : ℤ) = rowS l p0 1 := by linarith
      exact_mod_cast this
  set x0 := rowS l p0 0 with hx0def
  have hrow : ∀ p m, rowS l p m = x0 := by
    intro p m
    rcases zcases m with rfl | rfl | rfl | rfl
    · exact (hconst p).1
    · rw [(hconst p).2, ← hxy]
    · rw [← hS p 0]; exact (hconst p).1
    · rw [← hS p 1, (hconst p).2, ← hxy]
  have hTall : ∀ m, ∑ q, rowS l q m = r * x0 := by
    intro m
    rw [Finset.sum_congr rfl (fun q _ => hrow q m), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hP : ∀ i p m, k + x0 = r * x0 + (l ((i, p), m + 1) + l ((i, p), m + 3)) := by
    intro i p m
    have := E i p m
    rw [hrow p m, hTall m] at this
    exact this
  have hnk : n * k + n * x0 = n * (r * x0) + 2 * x0 := by
    have := hB p0 0
    rw [hTall 0, hrow p0 (0 + 1)] at this
    exact this
  set P0 := l ((i0, p0), 0 + 1) + l ((i0, p0), 0 + 3) with hP0
  have hkP : k + x0 = r * x0 + P0 := hP i0 p0 0
  have hnP : n * P0 = 2 * x0 := by
    have c0 := congrArg (Nat.cast : ℕ → ℤ) hnk
    have c1 := congrArg (Nat.cast : ℕ → ℤ) hkP
    push_cast at c0 c1
    have : (n : ℤ) * P0 = 2 * x0 := by linear_combination c0 - (n : ℤ) * c1
    exact_mod_cast this
  have hnodd : ¬ Even n := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact hodd
  obtain ⟨h, hh⟩ : Even P0 := by
    have hev : Even (n * P0) := ⟨x0, by omega⟩
    rcases Nat.even_mul.mp hev with h1 | h1
    · exact absurd h1 hnodd
    · exact h1
  have hxh : x0 = n * h := by
    have : n * P0 = 2 * (n * h) := by rw [hh]; ring
    omega
  have hpair : ∀ i p (b : Bool), l ((i, p), bz b) + l ((i, p), bz b + 2) = 2 * h := by
    intro i p b
    have := hP i p (bz b + 3)
    rw [z31, z33] at this
    omega
  -- lower bound through the smaller element of each pair
  have hlt : ∀ z, 0 < phiB l z ∧ phiB l z < h := by
    rintro ⟨i, p, b⟩
    have hs := hpair i p b
    have hne : l ((i, p), bz b) ≠ l ((i, p), bz b + 2) := fun he =>
      zne2 (bz b) (congrArg Prod.snd (hinj he))
    have h1 := hpos ((i, p), bz b)
    have h2 := hpos ((i, p), bz b + 2)
    simp only [phiB, Nat.min_def]
    split_ifs <;> omega
  have hphi_inj : Function.Injective (phiB l) := by
    rintro ⟨i, p, b⟩ ⟨i', p', b'⟩ he
    simp only [phiB, Nat.min_def] at he
    split_ifs at he
    all_goals
      have hv := hinj he
      simp only [Prod.mk.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, hm⟩ := hv
      first
        | rw [bz1 b b' hm]
        | rw [bz3 b b' hm]
        | exact absurd hm (bz2 b b')
        | exact absurd hm.symm (bz2 b' b)
  have hrowpar : ∀ p b, 2 ∣ (∑ i, phiB l (i, p, b)) + n * h := by
    intro p b
    have h1 : ∀ i, 2 ∣ l ((i, p), bz b) + phiB l (i, p, b) := by
      intro i
      have hs := hpair i p b
      simp only [phiB, Nat.min_def]
      split_ifs <;> omega
    have h2 := Finset.dvd_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
    rw [Finset.sum_add_distrib] at h2
    have h3 : ∑ i : Fin n, l ((i, p), bz b) = n * h := by
      show rowS l p (bz b) = _
      rw [hrow, hxh]
    rw [h3] at h2
    omega
  have hpar : 2 ∣ ∑ z, phiB l z := by
    have hW := Finset.dvd_sum (fun pb (_ : pb ∈ (Finset.univ : Finset (Fin r × Bool))) =>
      hrowpar pb.1 pb.2)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, smul_eq_mul] at hW
    have hS' : ∑ z, phiB l z = ∑ pb : Fin r × Bool, ∑ i, phiB l (i, pb.1, pb.2) :=
      (Fintype.sum_prod_type (phiB l)).trans Finset.sum_comm
    rw [← hS'] at hW
    have h2 : 2 ∣ r * 2 * (n * h) := ⟨r * (n * h), by ring⟩
    generalize r * 2 * (n * h) = X at hW h2
    omega
  set I := Finset.univ.image (phiB l) with hI
  have hIcard : I.card = 2 * n * r := by
    rw [hI, Finset.card_image_of_injective _ hphi_inj, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hIsub : I ⊆ Finset.Icc 1 (h - 1) := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
    have := hlt z
    simp only [Finset.mem_Icc]
    omega
  have hle : 2 * n * r ≤ h - 1 := by
    have := Finset.card_le_card hIsub
    rw [hIcard, Nat.card_Icc] at this
    omega
  have hk : k = h * (n * (r - 1) + 2) := by
    have e : k + n * h = r * (n * h) + 2 * h := by rw [← hxh]; omega
    have e2 : k + n * h = ((r - 1) + 1) * (n * h) + 2 * h := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]; exact e
    generalize r - 1 = t at e2 ⊢
    linarith
  have hnr : 0 < 2 * n * r := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  refine ⟨h, ?_, hk⟩
  by_cases hev : Even r
  · rw [if_pos hev]; omega
  · rw [if_neg hev]
    by_contra hlt2
    have hh1 : h - 1 = 2 * n * r := by omega
    have hIeq : I = Finset.Icc 1 (2 * n * r) := by
      rw [hh1] at hIsub
      exact Finset.eq_of_subset_of_card_le hIsub (by rw [hIcard, Nat.card_Icc]; omega)
    have hsumI : ∑ z, phiB l z = ∑ t ∈ Finset.Icc 1 (2 * n * r), t := by
      rw [← hIeq, hI, Finset.sum_image (fun x _ y _ hxy => hphi_inj hxy)]
    obtain ⟨c, hc⟩ := hpar
    have hg := gauss (2 * n * r)
    rw [← hsumI, hc] at hg
    have e2 : 2 * n * r * (2 * n * r + 1) = 2 * (n * r * (2 * n * r + 1)) := by ring
    rw [e2] at hg
    have hodd' : Odd (n * r * (2 * n * r + 1)) :=
      Nat.odd_mul.mpr ⟨Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr hodd, Nat.not_even_iff_odd.mp hev⟩,
        ⟨n * r, by ring⟩⟩
    generalize n * r * (2 * n * r + 1) = Q at hg hodd'
    rcases hodd' with ⟨t, ht⟩
    omega

/-! ## Balanced partitions -/

lemma pad4 (y : ℕ) :
    (∑ t : Fin 4, if decide (t.val = 0 ∨ t.val = 3) = true then y + t.val + 1 else 0)
      = ∑ t : Fin 4, if decide (t.val = 0 ∨ t.val = 3) = true then 0 else y + t.val + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if decide (i = 0 ∨ i = 3) = true then y + i + 1 else 0) 4,
    Fin.sum_univ_eq_sum_range (fun i => if decide (i = 0 ∨ i = 3) = true then 0 else y + i + 1) 4]
  simp [Finset.sum_range_succ]
  omega

/-- 4-block padding: `{y, y+3}` against `{y+1, y+2}`. -/
theorem good_pad {B : ℕ} (hg : Good n r B) : Good (n + 4) r (B + 8 * r) := by
  obtain ⟨ι, κ, _, _, V, σ, hι, hκ, hV, hinj, hbal⟩ := hg
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin (2 * r)) := ⟨Fintype.equivOfCardEq (by rw [hι, Fintype.card_fin])⟩
  refine ⟨ι, κ ⊕ Fin 4, inferInstance, inferInstance,
    fun a s => Sum.elim (V a) (fun t => B + 4 * (e a).val + t.val + 1) s,
    fun a s => Sum.elim (σ a) (fun t => decide (t.val = 0 ∨ t.val = 3)) s,
    hι, by rw [Fintype.card_sum, hκ, Fintype.card_fin], ?_, ?_, ?_⟩
  · intro a s
    rcases s with k | t
    · have := hV a k; simp only [Sum.elim_inl]; omega
    · have := (e a).isLt; have := t.isLt; simp only [Sum.elim_inr]; omega
  · intro a s b s' heq
    rcases s with k | t <;> rcases s' with k' | t'
    · obtain ⟨h1, h2⟩ := hinj a k b k' heq; exact ⟨h1, by rw [h2]⟩
    · have := hV a k; simp only [Sum.elim_inl, Sum.elim_inr] at heq; omega
    · have := hV b k'; simp only [Sum.elim_inl, Sum.elim_inr] at heq; omega
    · simp only [Sum.elim_inr] at heq
      have ht := t.isLt
      have ht' := t'.isLt
      have h1 : (e a).val = (e b).val := by omega
      have h2 : t.val = t'.val := by omega
      exact ⟨e.injective (Fin.ext h1), by rw [Fin.ext h2]⟩
  · intro a
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    show (∑ k, (if σ a k then V a k else 0))
        + (∑ t : Fin 4, if decide (t.val = 0 ∨ t.val = 3) = true
            then B + 4 * (e a).val + t.val + 1 else 0)
      = (∑ k, (if σ a k then 0 else V a k))
        + (∑ t : Fin 4, if decide (t.val = 0 ∨ t.val = 3) = true
            then 0 else B + 4 * (e a).val + t.val + 1)
    rw [hbal a, pad4]

/-- Builder for `n = 3` from a Skolem-type sequence: triples `{d, A d + 2r, A d + d + 2r}`. -/
theorem good3 (r L : ℕ) (A : ℕ → ℕ)
    (hb : ∀ d, 1 ≤ d → d ≤ 2 * r → 1 ≤ A d ∧ A d + d ≤ L)
    (h1 : ∀ d d', 1 ≤ d → d ≤ 2 * r → 1 ≤ d' → d' ≤ 2 * r → A d = A d' → d = d')
    (h2 : ∀ d d', 1 ≤ d → d ≤ 2 * r → 1 ≤ d' → d' ≤ 2 * r → A d + d = A d' + d' → d = d')
    (h3 : ∀ d d', 1 ≤ d → d ≤ 2 * r → 1 ≤ d' → d' ≤ 2 * r → A d ≠ A d' + d') :
    Good 3 r (2 * r + L) := by
  refine ⟨Fin (2 * r), Fin 3, inferInstance, inferInstance,
    fun a k => ![a.val + 1, A (a.val + 1) + 2 * r, A (a.val + 1) + (a.val + 1) + 2 * r] k,
    fun _ k => ![true, true, false] k, Fintype.card_fin _, Fintype.card_fin _, ?_, ?_, ?_⟩
  · intro a k
    have ha := a.isLt
    have := hb (a.val + 1) (by omega) (by omega)
    fin_cases k <;> simp <;> omega
  · intro a k b j heq
    have ha := a.isLt
    have hb' := b.isLt
    have hba := hb (a.val + 1) (by omega) (by omega)
    have hbb := hb (b.val + 1) (by omega) (by omega)
    have g1 := h1 (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) (by omega)
    have g2 := h2 (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) (by omega)
    have g3 := h3 (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) (by omega)
    have g4 := h3 (b.val + 1) (a.val + 1) (by omega) (by omega) (by omega) (by omega)
    fin_cases k <;> fin_cases j
    all_goals simp at heq ⊢
    all_goals omega
  · intro a
    simp [Fin.sum_univ_three]
    omega

/-- Skolem sequence of order `4s`: `d ↦ a_d` with pairs `(a_d, a_d + d)` tiling `[1, 8s]`. -/
def askol (s d : ℕ) : ℕ :=
  if d % 2 = 0 then 4 * s + (4 * s + 2 - d) / 2 - 1
  else if d = 1 then s
  else if d = 2 * s - 1 then 2 * s
  else if d = 4 * s - 1 then 2 * s + 1
  else if 2 * s + 1 ≤ d then (4 * s - 1 - d) / 2
  else s + (2 * s - 1 - d) / 2 + 1

/-- O'Keefe's hooked Skolem sequence of order `4k+2`: pairs tile `[1, 8k+3] ∪ {8k+5}`. -/
def ahook (k d : ℕ) : ℕ :=
  if d = 4 * k + 2 then 4 * k + 3
  else if d % 2 = 0 then (4 * k + 2 - d) / 2
  else if d = 1 then 7 * k + 3
  else if d = 2 * k + 1 then 4 * k + 2
  else if d = 4 * k + 1 then 2 * k + 1
  else if 2 * k + 3 ≤ d then 4 * k + 3 + (4 * k + 1 - d) / 2
  else 5 * k + 2 + (2 * k + 1 - d) / 2

lemma askol_bd (s d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 2 * (2 * s)) :
    1 ≤ askol s d ∧ askol s d + d ≤ 8 * s := by
  unfold askol; split_ifs <;> omega

lemma askol_i1 (s d d' : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 2 * (2 * s)) (h3 : 1 ≤ d') (h4 : d' ≤ 2 * (2 * s))
    (h : askol s d = askol s d') : d = d' := by
  unfold askol at h; split_ifs at h <;> omega

lemma askol_i2 (s d d' : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 2 * (2 * s)) (h3 : 1 ≤ d') (h4 : d' ≤ 2 * (2 * s))
    (h : askol s d + d = askol s d' + d') : d = d' := by
  unfold askol at h; split_ifs at h <;> omega

lemma askol_i3 (s d d' : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 2 * (2 * s)) (h3 : 1 ≤ d') (h4 : d' ≤ 2 * (2 * s)) :
    askol s d ≠ askol s d' + d' := by
  intro h; unfold askol at h; split_ifs at h <;> omega

lemma ahook_bd (k d : ℕ) (hk : 1 ≤ k) (h1 : 1 ≤ d) (h2 : d ≤ 2 * (2 * k + 1)) :
    1 ≤ ahook k d ∧ ahook k d + d ≤ 8 * k + 5 := by
  unfold ahook; split_ifs <;> omega

lemma ahook_i1 (k d d' : ℕ) (hk : 1 ≤ k) (h1 : 1 ≤ d) (h2 : d ≤ 2 * (2 * k + 1)) (h3 : 1 ≤ d') (h4 : d' ≤ 2 * (2 * k + 1))
    (h : ahook k d = ahook k d') : d = d' := by
  unfold ahook at h; split_ifs at h <;> omega

lemma ahook_i2 (k d d' : ℕ) (hk : 1 ≤ k) (h1 : 1 ≤ d) (h2 : d ≤ 2 * (2 * k + 1)) (h3 : 1 ≤ d') (h4 : d' ≤ 2 * (2 * k + 1))
    (h : ahook k d + d = ahook k d' + d') : d = d' := by
  unfold ahook at h; split_ifs at h <;> omega

lemma ahook_i3 (k d d' : ℕ) (hk : 1 ≤ k) (h1 : 1 ≤ d) (h2 : d ≤ 2 * (2 * k + 1)) (h3 : 1 ≤ d') (h4 : d' ≤ 2 * (2 * k + 1)) :
    ahook k d ≠ ahook k d' + d' := by
  intro h; unfold ahook at h; split_ifs at h <;> omega

theorem good3_even (s : ℕ) : Good 3 (2 * s) (6 * (2 * s)) := by
  have := good3 (2 * s) (8 * s) (askol s) (askol_bd s) (askol_i1 s) (askol_i2 s) (askol_i3 s)
  rwa [show 2 * (2 * s) + 8 * s = 6 * (2 * s) by ring] at this

theorem good3_odd (k : ℕ) (hk : 1 ≤ k) : Good 3 (2 * k + 1) (6 * (2 * k + 1) + 1) := by
  have := good3 (2 * k + 1) (8 * k + 5) (ahook k) (ahook_bd k · hk) (ahook_i1 k · · hk)
    (ahook_i2 k · · hk) (ahook_i3 k · · hk)
  rwa [show 2 * (2 * k + 1) + (8 * k + 5) = 6 * (2 * k + 1) + 1 by ring] at this

/-- `n = 5`, `r = 2u`: group type `t < 4`, slot `c < 5` (slots `< 3 - t % 2` are positive),
index `j < u`. -/
def v5e (u : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, 0, j => 2 * j + 1
  | 0, 1, j => 10 * u + j + 1
  | 0, 2, j => 15 * u - j
  | 0, 3, j => 12 * u + j + 1
  | 0, 4, j => 13 * u + j + 1
  | 1, 0, j => 2 * j + 2
  | 1, 1, j => 18 * u + j + 1
  | 1, 2, j => 4 * u + j + 1
  | 1, 3, j => 5 * u + j + 1
  | 1, 4, j => 9 * u + j + 1
  | 2, 0, j => 2 * u + 2 * j + 1
  | 2, 1, j => 11 * u + j + 1
  | 2, 2, j => 18 * u - j
  | 2, 3, j => 15 * u + j + 1
  | 2, 4, j => 16 * u + j + 1
  | 3, 0, j => 2 * u + 2 * j + 2
  | 3, 1, j => 19 * u + j + 1
  | 3, 2, j => 6 * u + j + 1
  | 3, 3, j => 7 * u + j + 1
  | 3, 4, j => 8 * u + j + 1
  | _, _, _ => 0

/-- `n = 5`, `r` odd: group type `t < 2`, slot `c < 5` (slots `< 2` positive), index `j < r`;
the value `3r + 1` is unused. -/
def v5o (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, 0, j => 3 * r + 2 * j + 2
  | 0, 1, j => 7 * r + j + 2
  | 0, 2, j => j + 1
  | 0, 3, j => 2 * r + j + 1
  | 0, 4, j => 8 * r + j + 2
  | 1, 0, j => 3 * r + 2 * j + 3
  | 1, 1, j => 9 * r + j + 2
  | 1, 2, j => r + j + 1
  | 1, 3, j => 5 * r + j + 2
  | 1, 4, j => 6 * r + j + 2
  | _, _, _ => 0

lemma v5e_bd (u t c j : ℕ) (ht : t < 4) (hc : c < 5) (hj : j < u) :
    1 ≤ v5e u t c j ∧ v5e u t c j ≤ 20 * u := by
  interval_cases t <;> interval_cases c <;> simp only [v5e] <;> omega

lemma v5e_surj (u v : ℕ) (hv1 : 1 ≤ v) (hv2 : v ≤ 20 * u) :
    ∃ t c j, t < 4 ∧ c < 5 ∧ j < u ∧ v5e u t c j = v := by
  by_cases h0 : v ≤ 2 * u
  · by_cases p0 : v % 2 = 1
    · exact ⟨0, 0, (v - 1) / 2, by omega, by omega, by omega, by simp only [v5e]; omega⟩
    · exact ⟨1, 0, (v - 2) / 2, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h1 : v ≤ 4 * u
  · by_cases p1 : v % 2 = 1
    · exact ⟨2, 0, (v - 2 * u - 1) / 2, by omega, by omega, by omega, by simp only [v5e]; omega⟩
    · exact ⟨3, 0, (v - 2 * u - 2) / 2, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h2 : v ≤ 5 * u
  · exact ⟨1, 2, v - 4 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h3 : v ≤ 6 * u
  · exact ⟨1, 3, v - 5 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h4 : v ≤ 7 * u
  · exact ⟨3, 2, v - 6 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h5 : v ≤ 8 * u
  · exact ⟨3, 3, v - 7 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h6 : v ≤ 9 * u
  · exact ⟨3, 4, v - 8 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h7 : v ≤ 10 * u
  · exact ⟨1, 4, v - 9 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h8 : v ≤ 11 * u
  · exact ⟨0, 1, v - 10 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h9 : v ≤ 12 * u
  · exact ⟨2, 1, v - 11 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h10 : v ≤ 13 * u
  · exact ⟨0, 3, v - 12 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h11 : v ≤ 14 * u
  · exact ⟨0, 4, v - 13 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h12 : v ≤ 15 * u
  · exact ⟨0, 2, 15 * u - v, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h13 : v ≤ 16 * u
  · exact ⟨2, 3, v - 15 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h14 : v ≤ 17 * u
  · exact ⟨2, 4, v - 16 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h15 : v ≤ 18 * u
  · exact ⟨2, 2, 18 * u - v, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  by_cases h16 : v ≤ 19 * u
  · exact ⟨1, 1, v - 18 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩
  exact ⟨3, 1, v - 19 * u - 1, by omega, by omega, by omega, by simp only [v5e]; omega⟩

lemma v5o_bd (r t c j : ℕ) (ht : t < 2) (hc : c < 5) (hj : j < r) :
    (1 ≤ v5o r t c j ∧ v5o r t c j ≤ 10 * r + 1) ∧ v5o r t c j ≠ 3 * r + 1 := by
  interval_cases t <;> interval_cases c <;> simp only [v5o] <;> omega

lemma v5o_surj (r v : ℕ) (hv1 : 1 ≤ v) (hv2 : v ≤ 10 * r + 1) (hv3 : v ≠ 3 * r + 1) :
    ∃ t c j, t < 2 ∧ c < 5 ∧ j < r ∧ v5o r t c j = v := by
  by_cases h0 : v ≤ r
  · exact ⟨0, 2, v - 1, by omega, by omega, by omega, by simp only [v5o]; omega⟩
  by_cases h1 : v ≤ 2 * r
  · exact ⟨1, 2, v - r - 1, by omega, by omega, by omega, by simp only [v5o]; omega⟩
  by_cases h2 : v ≤ 3 * r
  · exact ⟨0, 3, v - 2 * r - 1, by omega, by omega, by omega, by simp only [v5o]; omega⟩
  by_cases h3 : v ≤ 5 * r + 1
  · by_cases p3 : (v - 3 * r) % 2 = 0
    · exact ⟨0, 0, (v - 3 * r - 2) / 2, by omega, by omega, by omega, by simp only [v5o]; omega⟩
    · exact ⟨1, 0, (v - 3 * r - 3) / 2, by omega, by omega, by omega, by simp only [v5o]; omega⟩
  by_cases h4 : v ≤ 6 * r + 1
  · exact ⟨1, 3, v - 5 * r - 2, by omega, by omega, by omega, by simp only [v5o]; omega⟩
  by_cases h5 : v ≤ 7 * r + 1
  · exact ⟨1, 4, v - 6 * r - 2, by omega, by omega, by omega, by simp only [v5o]; omega⟩
  by_cases h6 : v ≤ 8 * r + 1
  · exact ⟨0, 1, v - 7 * r - 2, by omega, by omega, by omega, by simp only [v5o]; omega⟩
  by_cases h7 : v ≤ 9 * r + 1
  · exact ⟨0, 4, v - 8 * r - 2, by omega, by omega, by omega, by simp only [v5o]; omega⟩
  exact ⟨1, 1, v - 9 * r - 2, by omega, by omega, by omega, by simp only [v5o]; omega⟩

/-- A map onto a finite set of the same size is injective. -/
lemma inj_of_surj {D : Type*} [Fintype D] [DecidableEq D] (f : D → ℕ) (S : Finset ℕ)
    (hcard : Fintype.card D = S.card) (hbd : ∀ x, f x ∈ S) (hsurj : ∀ v ∈ S, ∃ x, f x = v) :
    Function.Injective f := by
  have himg : Finset.univ.image f = S := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ hbd x, hsurj v⟩
  have h : Set.InjOn f (Finset.univ : Finset D) :=
    Finset.card_image_iff.mp (by rw [himg, Finset.card_univ, hcard])
  intro x y hxy
  exact h (Finset.mem_coe.2 (Finset.mem_univ x)) (Finset.mem_coe.2 (Finset.mem_univ y)) hxy

theorem good5_even (u : ℕ) : Good 5 (2 * u) (10 * (2 * u)) := by
  refine ⟨Fin 4 × Fin u, Fin 5, inferInstance, inferInstance,
    fun a c => v5e u a.1.val c.val a.2.val, fun a c => decide (c.val < 3 - a.1.val % 2),
    by simp only [Fintype.card_prod, Fintype.card_fin]; ring, Fintype.card_fin _, ?_, ?_, ?_⟩
  · intro a c
    have := v5e_bd u a.1.val c.val a.2.val a.1.isLt c.isLt a.2.isLt
    exact ⟨this.1, by rw [show 10 * (2 * u) = 20 * u by ring]; exact this.2⟩
  · intro a c b c' h
    have hi := inj_of_surj (fun x : (Fin 4 × Fin u) × Fin 5 => v5e u x.1.1.val x.2.val x.1.2.val)
      (Finset.Icc 1 (20 * u))
      (by simp only [Fintype.card_prod, Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel]; ring)
      (fun x => Finset.mem_Icc.2 (v5e_bd u _ _ _ x.1.1.isLt x.2.isLt x.1.2.isLt))
      (fun v hv => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hv
        obtain ⟨t, c, j, ht, hc, hj, he⟩ := v5e_surj u v h1 h2
        exact ⟨((⟨t, ht⟩, ⟨j, hj⟩), ⟨c, hc⟩), he⟩)
    have := @hi (a, c) (b, c') h
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1, this.2⟩
  · rintro ⟨⟨t, ht⟩, ⟨j, hj⟩⟩
    rw [Fin.sum_univ_eq_sum_range
        (fun c => if decide (c < 3 - t % 2) = true then v5e u t c j else 0) 5,
      Fin.sum_univ_eq_sum_range
        (fun c => if decide (c < 3 - t % 2) = true then 0 else v5e u t c j) 5]
    interval_cases t <;> simp [Finset.sum_range_succ, v5e] <;> omega

theorem good5_odd (r : ℕ) : Good 5 r (10 * r + 1) := by
  refine ⟨Fin 2 × Fin r, Fin 5, inferInstance, inferInstance,
    fun a c => v5o r a.1.val c.val a.2.val, fun _ c => decide (c.val < 2),
    by simp only [Fintype.card_prod, Fintype.card_fin], Fintype.card_fin _, ?_, ?_, ?_⟩
  · intro a c
    exact (v5o_bd r a.1.val c.val a.2.val a.1.isLt c.isLt a.2.isLt).1
  · intro a c b c' h
    have hmem : 3 * r + 1 ∈ Finset.Icc 1 (10 * r + 1) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hi := inj_of_surj (fun x : (Fin 2 × Fin r) × Fin 5 => v5o r x.1.1.val x.2.val x.1.2.val)
      ((Finset.Icc 1 (10 * r + 1)).erase (3 * r + 1))
      (by
        rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega)
      (fun x => by
        have := v5o_bd r _ _ _ x.1.1.isLt x.2.isLt x.1.2.isLt
        exact Finset.mem_erase.2 ⟨this.2, Finset.mem_Icc.2 this.1⟩)
      (fun v hv => by
        obtain ⟨h3, hv'⟩ := Finset.mem_erase.1 hv
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hv'
        obtain ⟨t, c, j, ht, hc, hj, he⟩ := v5o_surj r v h1 h2 h3
        exact ⟨((⟨t, ht⟩, ⟨j, hj⟩), ⟨c, hc⟩), he⟩)
    have := @hi (a, c) (b, c') h
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1, this.2⟩
  · rintro ⟨⟨t, ht⟩, ⟨j, hj⟩⟩
    rw [Fin.sum_univ_eq_sum_range
        (fun c => if decide (c < 2) = true then v5o r t c j else 0) 5,
      Fin.sum_univ_eq_sum_range
        (fun c => if decide (c < 2) = true then 0 else v5o r t c j) 5]
    interval_cases t <;> simp [Finset.sum_range_succ, v5o] <;> omega

/-- Balanced partitions for every odd `n ≥ 3` and `r ≥ 2`, with largest value `h_min - 1`. -/
theorem good_all (hr : 2 ≤ r) : ∀ n, 3 ≤ n → n % 2 = 1 →
    Good n r (if Even r then 2 * n * r else 2 * n * r + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hodd
    by_cases h7 : 7 ≤ n
    · have := good_pad (ih (n - 4) (by omega) (by omega) (by omega))
      rw [show n - 4 + 4 = n by omega] at this
      have e : 2 * n * r = 2 * (n - 4) * r + 8 * r := by
        have h4 : n = n - 4 + 4 := by omega
        rw [h4, Nat.add_sub_cancel]
        ring
      by_cases hev : Even r
      · rw [if_pos hev] at this ⊢; rw [e]; exact this
      · rw [if_neg hev] at this ⊢; rw [e, show 2 * (n - 4) * r + 8 * r + 1
          = 2 * (n - 4) * r + 1 + 8 * r by ring]; exact this
    · have h35 : n = 3 ∨ n = 5 := by omega
      by_cases hev : Even r
      · obtain ⟨u, rfl⟩ := hev
        rw [if_pos ⟨u, rfl⟩, show u + u = 2 * u by ring]
        rcases h35 with rfl | rfl
        · rw [show 2 * 3 * (2 * u) = 6 * (2 * u) by ring]; exact good3_even u
        · rw [show 2 * 5 * (2 * u) = 10 * (2 * u) by ring]; exact good5_even u
      · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
        rw [if_neg hev]
        rcases h35 with rfl | rfl
        · rw [show 2 * 3 * (2 * k + 1) + 1 = 6 * (2 * k + 1) + 1 by ring]
          exact good3_odd k (by omega)
        · rw [show 2 * 5 * (2 * k + 1) + 1 = 10 * (2 * k + 1) + 1 by ring]
          exact good5_odd (2 * k + 1)

theorem almeida_problem_2_15 (n r : ℕ) (hr : 2 ≤ r) (hn : 3 ≤ n) (hodd : Odd n) :
    SMagicConstants (cartesianProd (completeMultipartite n r) cycle4)
      = {k | ∃ h, (if Even r then 2 * n * r + 1 else 2 * n * r + 2) ≤ h ∧
          k = h * (n * (r - 1) + 2)} := by
  have hodd' := Nat.odd_iff.mp hodd
  ext k
  constructor
  · rintro ⟨l, hl⟩
    exact cart_nec hn hodd' hr hl
  · rintro ⟨h, hh, rfl⟩
    refine cart_suff hr (good_all hr n hn hodd') ?_
    split_ifs at hh ⊢ <;> omega

end ProblemB

end AlmeidaSMagicProducts
