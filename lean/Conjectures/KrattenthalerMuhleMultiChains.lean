import Mathlib

/-!
# Krattenthaler–Mühle, Conjecture 5.2: geometric multi-chains of `t`-filters

C. Krattenthaler and H. Mühle, *The rank enumeration of certain parabolic non-crossing
partitions*, Algebraic Combinatorics 5(3) (2022) 437–468, doi:10.5802/alco.219, §5.1.

`T_n = {(i, j) | 1 ≤ i < j ≤ n}` is ordered by `(i, j) ⪯ (k, l)` iff `i ≥ k` and `j ≤ l`, with
formal sum `(i, j) + (j, l) = (i, l)`. A multi-chain of filters `V_m ⊆ ⋯ ⊆ V_1` is geometric
(Definition 5.1) if, with `V_0 = T_n` and `V_k = V_m` for `k > m`,
`(27) V_i + V_j ⊆ V_{i+j}` for all `i, j ≥ 1`, and
`(28) (T_n ∖ V_i) + (T_n ∖ V_j) ⊆ T_n ∖ V_{i+j}` for all `i, j ≥ 1` with `i + j ≤ m`.
A `t`-filter is a filter of `T_{n;t} = {(i, j) ∈ T_n | j > t}`.

**Conjecture 5.2.** The number of geometric multi-chains of `t`-filters of length `m` is
`(mt + 1)/(mn + 1) · binom((m + 1)n - t, n - t)`.

Proof outline (all steps are formalized below):
1. `geomMultiChain_iff_array`: such chains are the arrays `k_{ij} = #{l | (i, j) ∈ V_l} ≤ m` with
   `min(m, k_{ab} + k_{bc}) ≤ k_{ac} ≤ k_{ab} + k_{bc} + 1` for `a < b < c` and `k_{ij} = 0` for `j ≤ t`.
2. `card_geom_eq_card_dyck`: the column sums `e_j = ∑_{i<j} k_{ij}` give a bijection onto the
   `m`-Dyck sequences `0 = e_1 ≤ ⋯ ≤ e_n`, `e_j ≤ m(j - 1)`, with `e_t = 0`. Injectivity uses the
   shadow tournament (`upset`, `beats_total`); surjectivity realizes `e` by rationals
   `x_1 > ⋯ > x_n` with `k_{ij} = min(m, ⌊x_i - x_j⌋)` (`realize`, `exists_array`).
3. `card_Seqs_mul`: the Raney count from `g(N, r) = g(N, r - 1) + g(N - 1, r + m)`.

Indices are `1`-based natural numbers as in the paper; `V : Fin m → Finset (ℕ × ℕ)` stores
`V_{l+1}` at position `l`.
-/

namespace KrattenthalerMuhleMultiChains

open Finset

/-! ## Definitions from §5.1 -/

/-- The triangular poset `T_n = {(i, j) | 1 ≤ i < j ≤ n}`. -/
def Tn (n : ℕ) : Finset (ℕ × ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1 < p.2

/-- The order (26): `(i, j) ⪯ (k, l)` iff `i ≥ k` and `j ≤ l`. -/
def Prec (p q : ℕ × ℕ) : Prop := q.1 ≤ p.1 ∧ p.2 ≤ q.2

/-- Formal sum of subsets: `A + B = {(i, l) | (i, j) ∈ A, (j, l) ∈ B}`. -/
def fsum (A B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  ((A ×ˢ B).filter fun x => x.1.2 = x.2.1).image fun x => (x.1.1, x.2.2)

/-- `T_{n;t} = {(i, j) ∈ T_n | j > t}`. -/
def Tnt (n t : ℕ) : Finset (ℕ × ℕ) := (Tn n).filter fun p => t < p.2

/-- `X` is a filter (up-set) of the poset `(P, ⪯)`. -/
def IsFilterIn (P X : Finset (ℕ × ℕ)) : Prop :=
  X ⊆ P ∧ ∀ p ∈ X, ∀ q ∈ P, Prec p q → q ∈ X

/-- `V_l` for every `l : ℕ`: `V_0 = T_n` and `V_l = V_m` for `l > m`. -/
def Vat (n m : ℕ) (V : Fin m → Finset (ℕ × ℕ)) (l : ℕ) : Finset (ℕ × ℕ) :=
  if h : 0 < l ∧ 0 < m then V ⟨min l m - 1, by omega⟩ else Tn n

/-- A multi-chain of `t`-filters `V_m ⊆ ⋯ ⊆ V_1`. -/
def IsMultiChainT (n m t : ℕ) (V : Fin m → Finset (ℕ × ℕ)) : Prop :=
  (∀ l, IsFilterIn (Tnt n t) (V l)) ∧ ∀ a b : Fin m, a ≤ b → V b ⊆ V a

/-- Conditions (27) and (28) of Definition 5.1. -/
def IsGeometric (n m : ℕ) (V : Fin m → Finset (ℕ × ℕ)) : Prop :=
  (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → fsum (Vat n m V i) (Vat n m V j) ⊆ Vat n m V (i + j)) ∧
  (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ m →
    fsum (Tn n \ Vat n m V i) (Tn n \ Vat n m V j) ⊆ Tn n \ Vat n m V (i + j))

open Classical in
/-- The geometric multi-chains of `t`-filters of length `m` (the set `NN^{(m)}_{n;t}`). Every
`t`-filter is a subset of `T_n`, so restricting to subsets of `T_n` loses nothing
(`mem_geomMultiChains`). -/
noncomputable def GeomMultiChains (n m t : ℕ) : Finset (Fin m → Finset (ℕ × ℕ)) :=
  (Fintype.piFinset fun _ => (Tn n).powerset).filter fun V =>
    IsMultiChainT n m t V ∧ IsGeometric n m V

/-! ## Arrays -/

/-- The inequality form of geometricity, for arrays on `T_n` with entries in `[0, m]`. -/
def IsGeomArray (n m : ℕ) (k : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j, 1 ≤ i → i < j → j ≤ n → k i j ≤ m) ∧
  ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ n →
    min m (k a b + k b c) ≤ k a c ∧ k a c ≤ k a b + k b c + 1

/-- The `t`-filter condition on arrays: `k_{ij} = 0` whenever `j ≤ t`. -/
def TVanish (t : ℕ) (k : ℕ → ℕ → ℕ) : Prop := ∀ i j, 1 ≤ i → i < j → j ≤ t → k i j = 0

/-- `k_{ij} = #{l | (i, j) ∈ V_l}`. -/
def kOf {m : ℕ} (V : Fin m → Finset (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  (univ.filter fun l : Fin m => (i, j) ∈ V l).card

/-- The chain `V_l = {(i, j) ∈ T_n | k_{ij} ≥ l}`. -/
def chainOf (n m : ℕ) (k : ℕ → ℕ → ℕ) (l : Fin m) : Finset (ℕ × ℕ) :=
  (Tn n).filter fun p => l.val < k p.1 p.2

/-- Column sum `e_j = ∑_{1 ≤ i < j} k_{ij}`. -/
def colSum (k : ℕ → ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Ico 1 j, k i j

/-- The column-sum map; `phi n V j` is `e_{j+1}`. -/
def phi (n : ℕ) {m : ℕ} (V : Fin m → Finset (ℕ × ℕ)) (j : Fin n) : ℕ :=
  colSum (kOf V) (j.val + 1)

/-- `m`-Dyck sequences `0 ≤ e_1 ≤ ⋯ ≤ e_n` with `e_j ≤ m(j - 1)` and `e_1 = ⋯ = e_t = 0`
(position `j : Fin n` holds `e_{j+1}`). These encode the `m`-Dyck paths that start with at
least `t` north steps. -/
def DyckT (n m t : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => range (m * n + 1)).filter fun e =>
    (∀ j : Fin n, e j ≤ m * j.val) ∧ (∀ a b : Fin n, a ≤ b → e a ≤ e b) ∧
      ∀ j : Fin n, j.val < t → e j = 0

/-! ## Basic membership lemmas -/

theorem mem_Tn {n a b : ℕ} : (a, b) ∈ Tn n ↔ 1 ≤ a ∧ a < b ∧ b ≤ n := by
  simp only [Tn, mem_filter, mem_product, mem_Icc]
  omega

theorem Tnt_subset (n t : ℕ) : Tnt n t ⊆ Tn n := filter_subset _ _

theorem mem_fsum {A B : Finset (ℕ × ℕ)} {q : ℕ × ℕ} :
    q ∈ fsum A B ↔ ∃ a b c, (a, b) ∈ A ∧ (b, c) ∈ B ∧ q = (a, c) := by
  constructor
  · intro hq
    obtain ⟨⟨⟨a, b⟩, ⟨b', c⟩⟩, hx, rfl⟩ := mem_image.1 hq
    obtain ⟨hab, hbb⟩ := mem_filter.1 hx
    obtain ⟨h1, h2⟩ := mem_product.1 hab
    change (a, b) ∈ A at h1
    change (b', c) ∈ B at h2
    change b = b' at hbb
    subst hbb
    exact ⟨a, b, c, h1, h2, rfl⟩
  · rintro ⟨a, b, c, h1, h2, rfl⟩
    exact mem_image.2 ⟨((a, b), (b, c)), mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, rfl⟩, rfl⟩

open Classical in
theorem mem_geomMultiChains {n m t : ℕ} {V : Fin m → Finset (ℕ × ℕ)} :
    V ∈ GeomMultiChains n m t ↔ IsMultiChainT n m t V ∧ IsGeometric n m V := by
  unfold GeomMultiChains
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun l => mem_powerset.2 ((h.1.1 l).1.trans (Tnt_subset n t)), h⟩

theorem mem_DyckT {n m t : ℕ} {e : Fin n → ℕ} :
    e ∈ DyckT n m t ↔ (∀ j : Fin n, e j ≤ m * j.val) ∧ (∀ a b : Fin n, a ≤ b → e a ≤ e b) ∧
      ∀ j : Fin n, j.val < t → e j = 0 := by
  unfold DyckT
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun j => mem_range.2 ?_, h⟩
    have h1 := h.1 j
    have h2 : m * j.val ≤ m * n := Nat.mul_le_mul_left m (le_of_lt j.isLt)
    omega

/-! ## Step 1: chains versus arrays -/

theorem kOf_le {m : ℕ} (V : Fin m → Finset (ℕ × ℕ)) (i j : ℕ) : kOf V i j ≤ m := by
  unfold kOf
  calc _ ≤ (univ : Finset (Fin m)).card := card_filter_le _ _
    _ = m := by simp

theorem mem_iff_lt_kOf {m : ℕ} {V : Fin m → Finset (ℕ × ℕ)}
    (hanti : ∀ a b : Fin m, a ≤ b → V b ⊆ V a) (a b : ℕ) (l : Fin m) :
    (a, b) ∈ V l ↔ l.val < kOf V a b := by
  constructor
  · intro h
    have hs : Iic l ⊆ univ.filter fun l' : Fin m => (a, b) ∈ V l' := by
      intro l' hl'
      rw [mem_Iic] at hl'
      rw [mem_filter]
      exact ⟨mem_univ _, hanti l' l hl' h⟩
    have h1 := card_le_card hs
    rw [Fin.card_Iic] at h1
    unfold kOf
    omega
  · intro h
    by_contra hn
    have hs : (univ.filter fun l' : Fin m => (a, b) ∈ V l') ⊆ Iio l := by
      intro l' hl'
      rw [mem_filter] at hl'
      rw [mem_Iio]
      by_contra hle
      exact hn (hanti l l' (not_lt.1 hle) hl'.2)
    have h1 := card_le_card hs
    rw [Fin.card_Iio] at h1
    unfold kOf at h
    omega

theorem mem_Vat {n m : ℕ} {V : Fin m → Finset (ℕ × ℕ)}
    (hanti : ∀ a b : Fin m, a ≤ b → V b ⊆ V a) (hsub : ∀ l, V l ⊆ Tn n) (a b l : ℕ) :
    (a, b) ∈ Vat n m V l ↔ (a, b) ∈ Tn n ∧ min l m ≤ kOf V a b := by
  unfold Vat
  split_ifs with h
  · have e := mem_iff_lt_kOf hanti a b ⟨min l m - 1, by omega⟩
    rw [e]
    constructor
    · intro h'
      have h'' : min l m - 1 < kOf V a b := h'
      exact ⟨hsub _ (e.2 h'), by omega⟩
    · rintro ⟨-, h'⟩
      show min l m - 1 < kOf V a b
      omega
  · constructor
    · intro hp
      exact ⟨hp, by omega⟩
    · exact fun h' => h'.1

theorem kOf_mono {n m t : ℕ} {V : Fin m → Finset (ℕ × ℕ)} (hV : IsMultiChainT n m t V)
    {a b c d : ℕ} (hq : (c, d) ∈ Tn n) (h1 : c ≤ a) (h2 : b ≤ d) : kOf V a b ≤ kOf V c d := by
  unfold kOf
  apply card_le_card
  intro l hl
  rw [mem_filter] at hl ⊢
  refine ⟨mem_univ _, ?_⟩
  have hp : (a, b) ∈ Tnt n t := (hV.1 l).1 hl.2
  have hqt : (c, d) ∈ Tnt n t := by
    rw [Tnt, mem_filter] at hp ⊢
    exact ⟨hq, lt_of_lt_of_le hp.2 h2⟩
  exact (hV.1 l).2 (a, b) hl.2 (c, d) hqt ⟨h1, h2⟩

/-- A geometric multi-chain of `t`-filters gives a geometric array vanishing on columns `≤ t`. -/
theorem kOf_geom {n m t : ℕ} {V : Fin m → Finset (ℕ × ℕ)}
    (hV : IsMultiChainT n m t V) (hG : IsGeometric n m V) :
    IsGeomArray n m (kOf V) ∧ TVanish t (kOf V) := by
  have hsub : ∀ l, V l ⊆ Tn n := fun l => (hV.1 l).1.trans (Tnt_subset n t)
  have hmem := mem_Vat hV.2 hsub
  refine ⟨⟨fun i j _ _ _ => kOf_le V i j, ?_⟩, ?_⟩
  · intro a b c ha hab hbc hc
    have hab' : (a, b) ∈ Tn n := mem_Tn.2 ⟨ha, hab, by omega⟩
    have hbc' : (b, c) ∈ Tn n := mem_Tn.2 ⟨by omega, hbc, hc⟩
    have hac' : (a, c) ∈ Tn n := mem_Tn.2 ⟨ha, by omega, hc⟩
    have kab := kOf_le V a b
    have kbc := kOf_le V b c
    have kac := kOf_le V a c
    have m1 : kOf V b c ≤ kOf V a c := kOf_mono hV hac' (le_of_lt hab) (le_refl c)
    have m2 : kOf V a b ≤ kOf V a c := kOf_mono hV hac' (le_refl a) (le_of_lt hbc)
    constructor
    · by_cases h0 : kOf V a b = 0
      · omega
      by_cases h0' : kOf V b c = 0
      · omega
      have hin : (a, c) ∈ fsum (Vat n m V (kOf V a b)) (Vat n m V (kOf V b c)) :=
        mem_fsum.2 ⟨a, b, c, (hmem a b _).2 ⟨hab', by omega⟩, (hmem b c _).2 ⟨hbc', by omega⟩, rfl⟩
      have h27 := ((hmem a c _).1 (hG.1 _ _ (by omega) (by omega) hin)).2
      omega
    · by_cases hbig : kOf V a b + kOf V b c + 2 ≤ m
      · have hin : (a, c) ∈ fsum (Tn n \ Vat n m V (kOf V a b + 1))
            (Tn n \ Vat n m V (kOf V b c + 1)) := by
          refine mem_fsum.2 ⟨a, b, c, ?_, ?_, rfl⟩
          · rw [mem_sdiff, hmem]
            exact ⟨hab', fun h => by have := h.2; omega⟩
          · rw [mem_sdiff, hmem]
            exact ⟨hbc', fun h => by have := h.2; omega⟩
        have h28 := mem_sdiff.1 (hG.2 _ _ (by omega) (by omega) (by omega) hin)
        rw [hmem] at h28
        have h2 : ¬ min (kOf V a b + 1 + (kOf V b c + 1)) m ≤ kOf V a c :=
          fun h => h28.2 ⟨hac', h⟩
        omega
      · omega
  · intro i j hi hij hjt
    unfold kOf
    rw [card_eq_zero, filter_eq_empty_iff]
    intro l _ hl
    have h1 := (hV.1 l).1 hl
    rw [Tnt, mem_filter] at h1
    exact absurd h1.2 (show ¬ t < j by omega)

theorem mem_chainOf {n m : ℕ} {k : ℕ → ℕ → ℕ} {l : Fin m} {a b : ℕ} :
    (a, b) ∈ chainOf n m k l ↔ (a, b) ∈ Tn n ∧ l.val < k a b := by
  unfold chainOf
  exact mem_filter

theorem mem_Vat_chainOf {n m : ℕ} {k : ℕ → ℕ → ℕ} (a b l : ℕ) :
    (a, b) ∈ Vat n m (chainOf n m k) l ↔ (a, b) ∈ Tn n ∧ min l m ≤ k a b := by
  unfold Vat
  split_ifs with h
  · rw [mem_chainOf]
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : min l m - 1 < k a b := h2
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, show min l m - 1 < k a b by omega⟩
  · constructor
    · intro hp
      exact ⟨hp, by omega⟩
    · exact fun h' => h'.1

theorem geomArray_mono {n m : ℕ} {k : ℕ → ℕ → ℕ} (hk : IsGeomArray n m k)
    {a b c d : ℕ} (hab : (a, b) ∈ Tn n) (hcd : (c, d) ∈ Tn n) (h1 : c ≤ a) (h2 : b ≤ d) :
    k a b ≤ k c d := by
  rw [mem_Tn] at hab hcd
  have s1 : k a b ≤ k c b := by
    rcases Nat.lt_or_ge c a with h | h
    · have g := (hk.2 c a b hcd.1 h hab.2.1 hab.2.2).1
      have g' := hk.1 a b hab.1 hab.2.1 hab.2.2
      omega
    · have e : c = a := by omega
      rw [e]
  have s2 : k c b ≤ k c d := by
    rcases Nat.lt_or_ge b d with h | h
    · have g := (hk.2 c b d hcd.1 (by omega) h hcd.2.2).1
      have g' := hk.1 c b hcd.1 (by omega) (by omega)
      omega
    · have e : b = d := by omega
      rw [e]
  exact s1.trans s2

/-- A geometric array vanishing on columns `≤ t` gives a geometric multi-chain of `t`-filters. -/
theorem chainOf_geom {n m t : ℕ} {k : ℕ → ℕ → ℕ} (hk : IsGeomArray n m k) (ht : TVanish t k) :
    IsMultiChainT n m t (chainOf n m k) ∧ IsGeometric n m (chainOf n m k) := by
  refine ⟨⟨fun l => ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rintro ⟨a, b⟩ hp
    rw [mem_chainOf] at hp
    rw [Tnt, mem_filter]
    refine ⟨hp.1, ?_⟩
    show t < b
    have hT := mem_Tn.1 hp.1
    by_contra hb
    have h0 := ht a b hT.1 hT.2.1 (by omega)
    have h3 := hp.2
    omega
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq
    rw [mem_chainOf] at hp ⊢
    have hq' : (c, d) ∈ Tn n := Tnt_subset n t hq
    exact ⟨hq', lt_of_lt_of_le hp.2 (geomArray_mono hk hp.1 hq' hpq.1 hpq.2)⟩
  · intro a b hab
    rintro ⟨c, d⟩ hp
    rw [mem_chainOf] at hp ⊢
    have hab' : a.val ≤ b.val := hab
    exact ⟨hp.1, by have := hp.2; omega⟩
  · intro i j hi hj q hq
    obtain ⟨a, b, c, h1, h2, rfl⟩ := mem_fsum.1 hq
    rw [mem_Vat_chainOf] at h1
    rw [mem_Vat_chainOf] at h2
    rw [mem_Vat_chainOf]
    have ha := mem_Tn.1 h1.1
    have hb := mem_Tn.1 h2.1
    have hG := (hk.2 a b c ha.1 ha.2.1 hb.2.1 hb.2.2).1
    have e1 := h1.2
    have e2 := h2.2
    exact ⟨mem_Tn.2 ⟨ha.1, by omega, hb.2.2⟩, by omega⟩
  · intro i j hi hj hij q hq
    obtain ⟨a, b, c, h1, h2, rfl⟩ := mem_fsum.1 hq
    rw [mem_sdiff, mem_Vat_chainOf] at h1
    rw [mem_sdiff, mem_Vat_chainOf] at h2
    rw [mem_sdiff, mem_Vat_chainOf]
    have ha := mem_Tn.1 h1.1
    have hb := mem_Tn.1 h2.1
    have hG := (hk.2 a b c ha.1 ha.2.1 hb.2.1 hb.2.2).2
    have hac : (a, c) ∈ Tn n := mem_Tn.2 ⟨ha.1, by omega, hb.2.2⟩
    have e1 : ¬ min i m ≤ k a b := fun h => h1.2 ⟨h1.1, h⟩
    have e2 : ¬ min j m ≤ k b c := fun h => h2.2 ⟨h2.1, h⟩
    exact ⟨hac, fun h => by have := h.2; omega⟩

theorem kOf_chainOf {n m : ℕ} {k : ℕ → ℕ → ℕ} {a b : ℕ} (hab : (a, b) ∈ Tn n)
    (hk : k a b ≤ m) : kOf (chainOf n m k) a b = k a b := by
  unfold kOf
  have e : (univ.filter fun l : Fin m => (a, b) ∈ chainOf n m k l) =
      univ.filter fun l : Fin m => (l : ℕ) < k a b := by
    refine filter_congr fun l _ => ?_
    rw [mem_chainOf]
    exact ⟨fun h => h.2, fun h => ⟨hab, h⟩⟩
  rw [e, Fin.card_filter_val_lt]
  omega

theorem chainOf_kOf {n m t : ℕ} {V : Fin m → Finset (ℕ × ℕ)} (hV : IsMultiChainT n m t V) :
    chainOf n m (kOf V) = V := by
  funext l
  ext ⟨a, b⟩
  rw [mem_chainOf, mem_iff_lt_kOf hV.2]
  exact ⟨fun h => h.2, fun h =>
    ⟨(hV.1 l).1.trans (Tnt_subset n t) ((mem_iff_lt_kOf hV.2 a b l).2 h), h⟩⟩

theorem chainOf_congr {n m : ℕ} {k k' : ℕ → ℕ → ℕ}
    (h : ∀ a b, (a, b) ∈ Tn n → k a b = k' a b) : chainOf n m k = chainOf n m k' := by
  funext l
  ext ⟨a, b⟩
  rw [mem_chainOf, mem_chainOf]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [← h a b h1]; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h a b h1]; exact h2⟩

/-- **Step 1.** Geometric multi-chains of `t`-filters correspond to geometric arrays vanishing on
columns `≤ t`, via `kOf` and `chainOf` (inverse to each other on `T_n`). -/
theorem geomMultiChain_iff_array {n m t : ℕ} :
    (∀ V : Fin m → Finset (ℕ × ℕ), V ∈ GeomMultiChains n m t →
        IsGeomArray n m (kOf V) ∧ TVanish t (kOf V) ∧ chainOf n m (kOf V) = V) ∧
    (∀ k : ℕ → ℕ → ℕ, IsGeomArray n m k → TVanish t k →
        chainOf n m k ∈ GeomMultiChains n m t ∧
          ∀ a b, (a, b) ∈ Tn n → kOf (chainOf n m k) a b = k a b) := by
  refine ⟨fun V hV => ?_, fun k hk ht => ?_⟩
  · rw [mem_geomMultiChains] at hV
    obtain ⟨h1, h2⟩ := kOf_geom hV.1 hV.2
    exact ⟨h1, h2, chainOf_kOf hV.1⟩
  · obtain ⟨h1, h2⟩ := chainOf_geom hk ht
    exact ⟨mem_geomMultiChains.2 ⟨h1, h2⟩, fun a b hab =>
      kOf_chainOf hab (hk.1 a b (mem_Tn.1 hab).1 (mem_Tn.1 hab).2.1 (mem_Tn.1 hab).2.2)⟩

/-! ## Step 2a: the column sums form an `m`-Dyck sequence -/

theorem colSum_le {n m : ℕ} {k : ℕ → ℕ → ℕ} (hk : IsGeomArray n m k) {j : ℕ} (hj : j ≤ n) :
    colSum k j ≤ m * (j - 1) := by
  unfold colSum
  have h := sum_le_card_nsmul (Ico 1 j) (fun i => k i j) m (fun i hi => by
    rw [mem_Ico] at hi
    exact hk.1 i j hi.1 hi.2 hj)
  rw [Nat.card_Ico, smul_eq_mul] at h
  exact h.trans_eq (Nat.mul_comm _ _)

theorem colSum_le_succ {n m : ℕ} {k : ℕ → ℕ → ℕ} (hk : IsGeomArray n m k) {l : ℕ}
    (hl : l + 1 ≤ n) : colSum k l ≤ colSum k (l + 1) := by
  unfold colSum
  calc ∑ i ∈ Ico 1 l, k i l ≤ ∑ i ∈ Ico 1 l, k i (l + 1) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_Ico] at hi
        have h1 := (hk.2 i l (l + 1) hi.1 hi.2 (by omega) hl).1
        have h2 := hk.1 i l hi.1 hi.2 (by omega)
        omega
    _ ≤ ∑ i ∈ Ico 1 (l + 1), k i (l + 1) :=
        sum_le_sum_of_subset (Ico_subset_Ico_right (by omega))

theorem colSum_mono {n m : ℕ} {k : ℕ → ℕ → ℕ} (hk : IsGeomArray n m k) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n) : colSum k a ≤ colSum k b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_refl _
  | succ b hab ih => exact (ih (by omega)).trans (colSum_le_succ hk hb)

theorem phi_mem {n m t : ℕ} {V : Fin m → Finset (ℕ × ℕ)} (hV : IsMultiChainT n m t V)
    (hG : IsGeometric n m V) : phi n V ∈ DyckT n m t := by
  obtain ⟨hk, ht⟩ := kOf_geom hV hG
  rw [mem_DyckT]
  refine ⟨fun j => ?_, fun a b hab => ?_, fun j hj => ?_⟩
  · have h := colSum_le hk (j := j.val + 1) (by have := j.isLt; omega)
    rw [Nat.add_sub_cancel] at h
    exact h
  · have hab' : a.val ≤ b.val := hab
    exact colSum_mono hk (show a.val + 1 ≤ b.val + 1 by omega) (by have := b.isLt; omega)
  · show colSum (kOf V) (j.val + 1) = 0
    unfold colSum
    exact sum_eq_zero fun i hi => by
      rw [mem_Ico] at hi
      exact ht i (j.val + 1) hi.1 hi.2 (by omega)

/-! ## Step 2b: injectivity via the shadow tournament

Read the pair `(a, c)` (with `1 ≤ c ≤ m`) as the shadow `x_a - c`. `Beats k a ca b cb` says that
the shadow `(a, ca)` lies above `(b, cb)`, which only depends on entries of `k` among `a, b`. -/

/-- The shadow tournament. -/
def Beats (k : ℕ → ℕ → ℕ) (a ca b cb : ℕ) : Prop :=
  (a = b ∧ ca < cb) ∨ (a < b ∧ ca ≤ cb + k a b) ∨ (b < a ∧ ca + k b a < cb)

theorem beats_total (k : ℕ → ℕ → ℕ) {a ca b cb : ℕ} (h : ¬ (a = b ∧ ca = cb)) :
    Beats k a ca b cb ∨ Beats k b cb a ca := by
  unfold Beats
  rcases lt_trichotomy a b with h1 | h1 | h1
  · by_cases h2 : ca ≤ cb + k a b
    · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩))
  · subst h1
    rcases Nat.lt_or_ge ca cb with h2 | h2
    · exact Or.inl (Or.inl ⟨rfl, h2⟩)
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · by_cases h2 : cb ≤ ca + k b a
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨h1, by omega⟩))

theorem beats_congr {k k' : ℕ → ℕ → ℕ} {j a ca b cb : ℕ}
    (h : ∀ u v, 1 ≤ u → u < v → v < j → k u v = k' u v)
    (ha : 1 ≤ a) (haj : a < j) (hb : 1 ≤ b) (hbj : b < j) :
    Beats k a ca b cb → Beats k' a ca b cb := by
  rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h1, by rw [← h a b ha h1 hbj]; exact h2⟩)
  · exact Or.inr (Or.inr ⟨h1, by rw [← h b a hb h1 haj]; exact h2⟩)

/-- **Up-set lemma.** Column `j` of a geometric array, `U_j = {(i, c) | c ≤ k_{ij}}`, is an
up-set of the shadow tournament. -/
theorem upset {n m : ℕ} {k : ℕ → ℕ → ℕ} (hk : IsGeomArray n m k) {j a ca b cb : ℕ}
    (hj : j ≤ n) (ha : 1 ≤ a) (haj : a < j) (hb : 1 ≤ b) (hbj : b < j)
    (hcb : cb ≤ k b j) (hca : ca ≤ m) (hbeat : Beats k a ca b cb) : ca ≤ k a j := by
  rcases hbeat with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    omega
  · have g := (hk.2 a b j ha h1 hbj hj).1
    omega
  · have g := (hk.2 b a j hb h1 haj hj).2
    omega

/-- **Injectivity.** A geometric array is determined by its column sums. Two up-sets of a
tournament are nested, so up-sets of equal size coincide; this is applied column by column. -/
theorem eq_of_colSum_eq {n m : ℕ} {k k' : ℕ → ℕ → ℕ} (hk : IsGeomArray n m k)
    (hk' : IsGeomArray n m k') (hs : ∀ j, 1 ≤ j → j ≤ n → colSum k j = colSum k' j) :
    ∀ j, j ≤ n → ∀ i, 1 ≤ i → i < j → k i j = k' i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have prev : ∀ u v, 1 ≤ u → u < v → v < j → k u v = k' u v :=
      fun u v hu huv hv => ih v hv (by omega) u hu huv
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0, hi0j, hne0⟩ := hne
    have hsum : ∑ i ∈ Ico 1 j, k i j = ∑ i ∈ Ico 1 j, k' i j := hs j (by omega) hj
    obtain ⟨i, hi, hlt⟩ : ∃ i ∈ Ico 1 j, k' i j < k i j := by
      by_contra h
      push Not at h
      have h' := (sum_eq_sum_iff_of_le h).1 hsum
      exact hne0 (h' i0 (mem_Ico.2 ⟨hi0, hi0j⟩))
    obtain ⟨i', hi', hlt'⟩ : ∃ i ∈ Ico 1 j, k i j < k' i j := by
      by_contra h
      push Not at h
      have h' := (sum_eq_sum_iff_of_le h).1 hsum.symm
      exact hne0 (h' i0 (mem_Ico.2 ⟨hi0, hi0j⟩)).symm
    rw [mem_Ico] at hi hi'
    have b1 := hk.1 i j hi.1 hi.2 hj
    have b1' := hk'.1 i' j hi'.1 hi'.2 hj
    have hne : ¬ (i = i' ∧ k i j = k' i' j) := by
      rintro ⟨rfl, h⟩
      omega
    rcases beats_total k hne with hb | hb
    · have hb' := beats_congr prev hi.1 hi.2 hi'.1 hi'.2 hb
      have h := upset hk' hj hi.1 hi.2 hi'.1 hi'.2 le_rfl b1 hb'
      omega
    · have h := upset hk hj hi'.1 hi'.2 hi.1 hi.2 le_rfl b1' hb
      omega

theorem phi_inj {n m t : ℕ} {V V' : Fin m → Finset (ℕ × ℕ)}
    (hV : IsMultiChainT n m t V) (hG : IsGeometric n m V)
    (hV' : IsMultiChainT n m t V') (hG' : IsGeometric n m V') (h : phi n V = phi n V') :
    V = V' := by
  obtain ⟨hk, -⟩ := kOf_geom hV hG
  obtain ⟨hk', -⟩ := kOf_geom hV' hG'
  have hs : ∀ j, 1 ≤ j → j ≤ n → colSum (kOf V) j = colSum (kOf V') j := by
    intro j hj1 hjn
    have h1 := congrFun h ⟨j - 1, by omega⟩
    change colSum (kOf V) (j - 1 + 1) = colSum (kOf V') (j - 1 + 1) at h1
    have e : j - 1 + 1 = j := by omega
    rwa [e] at h1
  have heq := eq_of_colSum_eq hk hk' hs
  calc V = chainOf n m (kOf V) := (chainOf_kOf hV).symm
    _ = chainOf n m (kOf V') := chainOf_congr fun a b hab => by
        have := mem_Tn.1 hab
        exact heq b this.2.2 a this.1 this.2.1
    _ = V' := chainOf_kOf hV'

/-! ## Step 2c: surjectivity via rational points

Points `x_1 > ⋯ > x_j` are chosen in `2^{-j} ℤ` so that consecutive shadows are at least `2^{-j}`
apart; the next point sits `2^{-(j+1)}` below a shadow (or below `x_j`). -/

/-- The shadows `(i, c)` with `1 ≤ i < l`, `1 ≤ c ≤ m`. -/
def shadows (m l : ℕ) : Finset (ℕ × ℕ) := Ico 1 l ×ˢ Icc 1 m

/-- Number of shadows `x_i - c` (`1 ≤ i < l`, `1 ≤ c ≤ m`) strictly above `y`. -/
def shCount (m : ℕ) (x : ℕ → ℚ) (l : ℕ) (y : ℚ) : ℕ :=
  ((shadows m l).filter fun q => y < x q.1 - (q.2 : ℚ)).card

/-- Rank of a shadow among the shadows of `x_1, …, x_j` (counted from the top). -/
def rankOf (m j : ℕ) (x : ℕ → ℚ) (q : ℕ × ℕ) : ℕ :=
  ((shadows m (j + 1)).filter fun q' => x q.1 - (q.2 : ℚ) ≤ x q'.1 - (q'.2 : ℚ)).card

/-- The invariant of the inductive construction of `x_1, …, x_j`. -/
structure Realizes (m : ℕ) (e : ℕ → ℕ) (x : ℕ → ℚ) (j : ℕ) : Prop where
  dec : ∀ i i', 1 ≤ i → i < i' → i' ≤ j → x i' < x i
  gen : ∀ i i', 1 ≤ i → i < i' → i' ≤ j → ∀ c : ℕ, 1 ≤ c → c ≤ m → x i' ≠ x i - c
  dyadic : ∀ i, 1 ≤ i → i ≤ j → ∃ z : ℤ, x i * 2 ^ j = z
  count : ∀ l, 1 ≤ l → l ≤ j → shCount m x l (x l) = e l

theorem mem_shadows {m l : ℕ} {q : ℕ × ℕ} :
    q ∈ shadows m l ↔ (1 ≤ q.1 ∧ q.1 < l) ∧ 1 ≤ q.2 ∧ q.2 ≤ m := by
  unfold shadows
  rw [mem_product, mem_Ico, mem_Icc]

theorem mem_shadows_mk {m l a b : ℕ} :
    (a, b) ∈ shadows m l ↔ (1 ≤ a ∧ a < l) ∧ 1 ≤ b ∧ b ≤ m := mem_shadows

theorem shCount_congr {m l : ℕ} {x x' : ℕ → ℚ} (h : ∀ i, i < l → x' i = x i) (y : ℚ) :
    shCount m x' l y = shCount m x l y := by
  unfold shCount
  have e : ((shadows m l).filter fun q => y < x' q.1 - (q.2 : ℚ)) =
      (shadows m l).filter fun q => y < x q.1 - (q.2 : ℚ) := by
    refine filter_congr fun q hq => ?_
    rw [mem_shadows] at hq
    rw [h q.1 hq.1.2]
  rw [e]

theorem gap {j : ℕ} {u v : ℚ} (hu : ∃ z : ℤ, u * 2 ^ j = z) (hv : ∃ z : ℤ, v * 2 ^ j = z)
    (h : u < v) : u * 2 ^ j + 1 ≤ v * 2 ^ j := by
  obtain ⟨zu, hzu⟩ := hu
  obtain ⟨zv, hzv⟩ := hv
  have hpos : (0 : ℚ) < 2 ^ j := by positivity
  have h1 : u * 2 ^ j < v * 2 ^ j := mul_lt_mul_of_pos_right h hpos
  rw [hzu, hzv] at h1 ⊢
  have h2 : zu < zv := by exact_mod_cast h1
  have h3 : zu + 1 ≤ zv := by omega
  exact_mod_cast h3

theorem below_shift {j : ℕ} {v p ε : ℚ} (hε : ε * 2 ^ j * 2 = 1)
    (hv : ∃ z : ℤ, v * 2 ^ j = z) (hp : ∃ z : ℤ, p * 2 ^ j = z) (h : v < p) : v < p - ε := by
  have g := gap hv hp h
  have hpos : (0 : ℚ) < 2 ^ j := by positivity
  have e1 : (p - ε) * 2 ^ j = p * 2 ^ j - ε * 2 ^ j := sub_mul p ε _
  have h1 : v * 2 ^ j < (p - ε) * 2 ^ j := by
    rw [e1]
    linarith
  exact lt_of_mul_lt_mul_right h1 hpos.le

/-- One step of the construction: a new point below `x_j` with a prescribed number `s` of
shadows above it, for any `s` between the count at `x_j` and the total number `m j`. -/
theorem choose_point {m j : ℕ} {x : ℕ → ℚ} (hj : 1 ≤ j)
    (ha : ∀ i i', 1 ≤ i → i < i' → i' ≤ j → x i' < x i)
    (hb : ∀ i i', 1 ≤ i → i < i' → i' ≤ j → ∀ c : ℕ, 1 ≤ c → c ≤ m → x i' ≠ x i - c)
    (hc : ∀ i, 1 ≤ i → i ≤ j → ∃ z : ℤ, x i * 2 ^ j = z)
    {s : ℕ} (hlo : shCount m x j (x j) ≤ s) (hhi : s ≤ m * j) :
    ∃ y : ℚ, y < x j ∧ (∀ i c : ℕ, 1 ≤ i → i ≤ j → 1 ≤ c → c ≤ m → y ≠ x i - c) ∧
      (∃ z : ℤ, y * 2 ^ (j + 1) = z) ∧ shCount m x (j + 1) y = s := by
  have hvalZ : ∀ q ∈ shadows m (j + 1), ∃ z : ℤ, (x q.1 - (q.2 : ℚ)) * 2 ^ j = z := by
    intro q hq
    rw [mem_shadows] at hq
    obtain ⟨z, hz⟩ := hc q.1 hq.1.1 (by omega)
    refine ⟨z - (q.2 : ℤ) * 2 ^ j, ?_⟩
    rw [sub_mul, hz]
    push_cast; ring
  have hxZ : ∃ z : ℤ, x j * 2 ^ j = z := hc j hj le_rfl
  have hne : ∀ q ∈ shadows m (j + 1), x q.1 - (q.2 : ℚ) ≠ x j := by
    intro q hq
    rw [mem_shadows] at hq
    rcases Nat.lt_or_ge q.1 j with h | h
    · exact (hb q.1 j hq.1.1 h le_rfl q.2 hq.2.1 hq.2.2).symm
    · have e : q.1 = j := by omega
      rw [e]
      have h1 : (1 : ℚ) ≤ q.2 := by exact_mod_cast hq.2.1
      intro h2
      linarith
  have hfeq : ((shadows m (j + 1)).filter fun q => x j ≤ x q.1 - (q.2 : ℚ)) =
      (shadows m j).filter fun q => x j < x q.1 - (q.2 : ℚ) := by
    ext q
    rw [mem_filter, mem_filter, mem_shadows, mem_shadows]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      have hne' := hne q (mem_shadows.2 ⟨⟨h1, h2⟩, h3, h4⟩)
      refine ⟨⟨⟨h1, ?_⟩, h3, h4⟩, lt_of_le_of_ne h5 (Ne.symm hne')⟩
      by_contra hq
      have e : q.1 = j := by omega
      rw [e] at h5
      have h6 : (1 : ℚ) ≤ q.2 := by exact_mod_cast h3
      linarith
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      exact ⟨⟨⟨h1, by omega⟩, h3, h4⟩, le_of_lt h5⟩
  have hcount_xj : ((shadows m (j + 1)).filter fun q => x j ≤ x q.1 - (q.2 : ℚ)).card =
      shCount m x j (x j) := by
    rw [hfeq]
    rfl
  have hp : ∃ p : ℚ, (∃ z : ℤ, p * 2 ^ j = z) ∧ p ≤ x j ∧
      ((shadows m (j + 1)).filter fun q => p ≤ x q.1 - (q.2 : ℚ)).card = s := by
    rcases Nat.eq_or_lt_of_le hlo with h | h
    · exact ⟨x j, hxZ, le_rfl, hcount_xj.trans h⟩
    have hinj : ∀ q ∈ shadows m (j + 1), ∀ q' ∈ shadows m (j + 1),
        x q.1 - (q.2 : ℚ) = x q'.1 - (q'.2 : ℚ) → q = q' := by
      intro q hq q' hq' heq
      rw [mem_shadows] at hq hq'
      rcases lt_trichotomy q.1 q'.1 with h1 | h1 | h1
      · exfalso
        have hlt := ha q.1 q'.1 hq.1.1 h1 (by omega)
        have hcc : q'.2 < q.2 := by
          have h2 : (q'.2 : ℚ) < q.2 := by linarith
          exact_mod_cast h2
        apply hb q.1 q'.1 hq.1.1 h1 (by omega) (q.2 - q'.2) (by omega) (by omega)
        rw [Nat.cast_sub hcc.le]
        linarith
      · have h2 : (q.2 : ℚ) = q'.2 := by
          rw [h1] at heq
          linarith
        have h2' : q.2 = q'.2 := by exact_mod_cast h2
        exact Prod.ext h1 h2'
      · exfalso
        have hlt := ha q'.1 q.1 hq'.1.1 h1 (by omega)
        have hcc : q.2 < q'.2 := by
          have h2 : (q.2 : ℚ) < q'.2 := by linarith
          exact_mod_cast h2
        apply hb q'.1 q.1 hq'.1.1 h1 (by omega) (q'.2 - q.2) (by omega) (by omega)
        rw [Nat.cast_sub hcc.le]
        linarith
    have hrank_pos : ∀ q ∈ shadows m (j + 1), 1 ≤ rankOf m j x q := fun q hq =>
      card_pos.2 ⟨q, mem_filter.2 ⟨hq, le_rfl⟩⟩
    have hrinj : ∀ q1 q2, q1 ∈ shadows m (j + 1) → q2 ∈ shadows m (j + 1) →
        rankOf m j x q1 = rankOf m j x q2 → q1 = q2 := by
      intro q1 q2 hq1 hq2 heq
      by_contra hne12
      have hv : x q1.1 - (q1.2 : ℚ) ≠ x q2.1 - (q2.2 : ℚ) :=
        fun h => hne12 (hinj q1 hq1 q2 hq2 h)
      rcases lt_or_gt_of_ne hv with hlt | hlt
      · have hr : rankOf m j x q2 < rankOf m j x q1 := by
          unfold rankOf
          apply card_lt_card
          rw [ssubset_iff_of_subset]
          · exact ⟨q1, mem_filter.2 ⟨hq1, le_rfl⟩,
              fun h => absurd (mem_filter.1 h).2 (not_le.2 hlt)⟩
          · intro q hq
            rw [mem_filter] at hq ⊢
            exact ⟨hq.1, le_trans hlt.le hq.2⟩
        omega
      · have hr : rankOf m j x q1 < rankOf m j x q2 := by
          unfold rankOf
          apply card_lt_card
          rw [ssubset_iff_of_subset]
          · exact ⟨q2, mem_filter.2 ⟨hq2, le_rfl⟩,
              fun h => absurd (mem_filter.1 h).2 (not_le.2 hlt)⟩
          · intro q hq
            rw [mem_filter] at hq ⊢
            exact ⟨hq.1, le_trans hlt.le hq.2⟩
        omega
    have hcard : (shadows m (j + 1)).card = j * m := by
      unfold shadows
      rw [card_product, Nat.card_Ico, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have hsurj := surj_on_of_inj_on_of_card_le (s := shadows m (j + 1))
      (t := Icc 1 (shadows m (j + 1)).card) (fun q _ => rankOf m j x q)
      (fun q hq => mem_Icc.2 ⟨hrank_pos q hq, card_filter_le _ _⟩)
      (fun q1 q2 hq1 hq2 heq => hrinj q1 q2 hq1 hq2 heq) (by rw [Nat.card_Icc]; omega)
    obtain ⟨q0, hq0, hq0s⟩ := hsurj s
      (mem_Icc.2 ⟨by omega, by rw [hcard, Nat.mul_comm]; exact hhi⟩)
    refine ⟨x q0.1 - (q0.2 : ℚ), hvalZ q0 hq0, ?_, hq0s.symm⟩
    by_contra hgt
    push Not at hgt
    have hsub : rankOf m j x q0 ≤
        ((shadows m (j + 1)).filter fun q => x j ≤ x q.1 - (q.2 : ℚ)).card := by
      unfold rankOf
      apply card_le_card
      intro q hq
      rw [mem_filter] at hq ⊢
      exact ⟨hq.1, le_trans hgt.le hq.2⟩
    rw [hcount_xj] at hsub
    omega
  obtain ⟨p, hpZ, hpx, hpc⟩ := hp
  have hε : (1 / 2 ^ (j + 1) : ℚ) * 2 ^ j * 2 = 1 := by
    rw [mul_assoc, ← pow_succ, one_div_mul_cancel (pow_ne_zero _ two_ne_zero)]
  have hεpos : (0 : ℚ) < 1 / 2 ^ (j + 1) := by positivity
  have hbelow : ∀ v : ℚ, (∃ z : ℤ, v * 2 ^ j = z) → v < p → v < p - 1 / 2 ^ (j + 1) :=
    fun v hv h => below_shift hε hv hpZ h
  refine ⟨p - 1 / 2 ^ (j + 1), by linarith, ?_, ?_, ?_⟩
  · intro i c hi hij hc1 hcm
    have hv := hvalZ (i, c) (mem_shadows_mk.2 ⟨⟨hi, by omega⟩, hc1, hcm⟩)
    rcases lt_or_ge (x i - (c : ℚ)) p with h | h
    · have h' := hbelow _ hv h
      intro heq
      linarith
    · intro heq
      linarith
  · obtain ⟨zp, hzp⟩ := hpZ
    refine ⟨2 * zp - 1, ?_⟩
    have e : (p - 1 / 2 ^ (j + 1)) * 2 ^ (j + 1) = 2 * (p * 2 ^ j) - 1 := by
      rw [sub_mul, one_div_mul_cancel (pow_ne_zero _ two_ne_zero), pow_succ]
      ring
    rw [e, hzp]
    push_cast; ring
  · have hfe : ((shadows m (j + 1)).filter fun q => p - 1 / 2 ^ (j + 1) < x q.1 - (q.2 : ℚ)) =
        (shadows m (j + 1)).filter fun q => p ≤ x q.1 - (q.2 : ℚ) := by
      refine filter_congr fun q hq => ?_
      constructor
      · intro h
        by_contra h'
        push Not at h'
        have h'' := hbelow _ (hvalZ q hq) h'
        linarith
      · intro h
        linarith
    show ((shadows m (j + 1)).filter fun q => p - 1 / 2 ^ (j + 1) < x q.1 - (q.2 : ℚ)).card = s
    rw [hfe, hpc]

/-- **Realization.** Every `m`-Dyck sequence `e` is realized by points `x_1 > ⋯ > x_n`: exactly
`e_l` shadows of `x_1, …, x_{l-1}` lie above `x_l`. -/
theorem realize {n m : ℕ} {e : ℕ → ℕ} (he1 : e 1 = 0)
    (hmono : ∀ l, 1 ≤ l → l + 1 ≤ n → e l ≤ e (l + 1))
    (hb : ∀ l, 1 ≤ l → l ≤ n → e l ≤ m * (l - 1)) :
    ∀ j, 1 ≤ j → j ≤ n → ∃ x : ℕ → ℚ, Realizes m e x j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun _ => 0, ⟨fun i i' hi hii' hi' => absurd hi' (by omega),
      fun i i' hi hii' hi' => absurd hi' (by omega), fun i _ _ => ⟨0, by simp⟩,
      fun l hl hl' => ?_⟩⟩
    have e1 : l = 1 := by omega
    subst e1
    simp [shCount, shadows, he1]
  | succ j hj ih =>
    intro hjn
    obtain ⟨x, ha, hbx, hc, hd⟩ := ih (by omega)
    have hhi : e (j + 1) ≤ m * j := by
      have h := hb (j + 1) (by omega) hjn
      rwa [Nat.add_sub_cancel] at h
    obtain ⟨y, hyx, hyne, hyZ, hyc⟩ := choose_point hj ha hbx hc (s := e (j + 1))
      (by rw [hd j hj le_rfl]; exact hmono j hj hjn) hhi
    refine ⟨Function.update x (j + 1) y, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i i' hi hii' hi'
      rw [Function.update_of_ne (show i ≠ j + 1 by omega)]
      by_cases h' : i' = j + 1
      · subst h'
        rw [Function.update_self]
        rcases Nat.lt_or_ge i j with h | h
        · exact hyx.trans (ha i j hi h le_rfl)
        · have e1 : i = j := by omega
          rw [e1]
          exact hyx
      · rw [Function.update_of_ne h']
        exact ha i i' hi hii' (by omega)
    · intro i i' hi hii' hi' c hc1 hcm
      rw [Function.update_of_ne (show i ≠ j + 1 by omega)]
      by_cases h' : i' = j + 1
      · subst h'
        rw [Function.update_self]
        exact hyne i c hi (by omega) hc1 hcm
      · rw [Function.update_of_ne h']
        exact hbx i i' hi hii' (by omega) c hc1 hcm
    · intro i hi hij
      by_cases h' : i = j + 1
      · subst h'
        rw [Function.update_self]
        exact hyZ
      · rw [Function.update_of_ne h']
        obtain ⟨z, hz⟩ := hc i hi (by omega)
        refine ⟨z * 2, ?_⟩
        rw [pow_succ, ← mul_assoc, hz]
        push_cast; ring
    · intro l hl hlj
      by_cases h' : l = j + 1
      · subst h'
        rw [Function.update_self, shCount_congr (l := j + 1) (x' := Function.update x (j + 1) y)
          (x := x) (fun i hi => Function.update_of_ne (show i ≠ j + 1 by omega) y x)]
        exact hyc
      · rw [Function.update_of_ne h', shCount_congr (l := l) (x' := Function.update x (j + 1) y)
          (x := x) (fun i hi => Function.update_of_ne (show i ≠ j + 1 by omega) y x)]
        exact hd l hl (by omega)

/-- The array `k_{ij} = min(m, ⌊x_i - x_j⌋)`. -/
def floorArr (m : ℕ) (x : ℕ → ℚ) (i j : ℕ) : ℕ := min m ⌊x i - x j⌋₊

theorem floorArr_geom {n m : ℕ} {x : ℕ → ℚ}
    (ha : ∀ i i', 1 ≤ i → i < i' → i' ≤ n → x i' < x i) : IsGeomArray n m (floorArr m x) := by
  refine ⟨fun i j _ _ _ => min_le_left _ _, ?_⟩
  intro a b c ha' hab hbc hc
  have h1 : 0 ≤ x a - x b := by linarith [ha a b ha' hab (by omega)]
  have h2 : 0 ≤ x b - x c := by linarith [ha b c (by omega) hbc hc]
  have hsum : x a - x c = (x a - x b) + (x b - x c) := by ring
  have lo : ⌊x a - x b⌋₊ + ⌊x b - x c⌋₊ ≤ ⌊x a - x c⌋₊ := by
    rw [hsum]
    apply Nat.le_floor
    have := add_le_add (Nat.floor_le h1) (Nat.floor_le h2)
    push_cast
    linarith
  have hi : ⌊x a - x c⌋₊ ≤ ⌊x a - x b⌋₊ + ⌊x b - x c⌋₊ + 1 := by
    rw [hsum]
    have f1 := Nat.lt_floor_add_one (x a - x b)
    have f2 := Nat.lt_floor_add_one (x b - x c)
    have h3 : ⌊(x a - x b) + (x b - x c)⌋₊ < ⌊x a - x b⌋₊ + ⌊x b - x c⌋₊ + 2 := by
      rw [Nat.floor_lt (show (0 : ℚ) ≤ (x a - x b) + (x b - x c) by linarith)]
      push_cast
      linarith
    omega
  show min m (min m ⌊x a - x b⌋₊ + min m ⌊x b - x c⌋₊) ≤ min m ⌊x a - x c⌋₊ ∧
    min m ⌊x a - x c⌋₊ ≤ min m ⌊x a - x b⌋₊ + min m ⌊x b - x c⌋₊ + 1
  constructor <;> omega

theorem card_filter_product {A B : Finset ℕ} (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((A ×ˢ B).filter P).card = ∑ a ∈ A, (B.filter fun b => P (a, b)).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [card_eq_sum_ones, sum_filter]

theorem colSum_floorArr {n m : ℕ} {x : ℕ → ℚ} {l : ℕ}
    (ha : ∀ i i', 1 ≤ i → i < i' → i' ≤ n → x i' < x i)
    (hb : ∀ i i', 1 ≤ i → i < i' → i' ≤ n → ∀ c : ℕ, 1 ≤ c → c ≤ m → x i' ≠ x i - c)
    (hl : l ≤ n) : colSum (floorArr m x) l = shCount m x l (x l) := by
  unfold colSum shCount shadows
  rw [card_filter_product]
  refine sum_congr rfl fun i hi => ?_
  show floorArr m x i l = ((Icc 1 m : Finset ℕ).filter fun c : ℕ => x l < x i - (c : ℚ)).card
  rw [mem_Ico] at hi
  have hz : 0 ≤ x i - x l := by linarith [ha i l hi.1 hi.2 hl]
  have e : (Icc 1 m : Finset ℕ).filter (fun c : ℕ => x l < x i - (c : ℚ)) =
      Icc 1 (floorArr m x i l) := by
    ext c
    rw [mem_filter, mem_Icc, mem_Icc]
    unfold floorArr
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : c ≤ ⌊x i - x l⌋₊ := Nat.le_floor (by linarith)
      exact ⟨h1, le_min h2 h4⟩
    · rintro ⟨h1, h2⟩
      have hc1 : c ≤ m := le_trans h2 (min_le_left _ _)
      have hc2 : c ≤ ⌊x i - x l⌋₊ := le_trans h2 (min_le_right _ _)
      refine ⟨⟨h1, hc1⟩, ?_⟩
      have h3 : (c : ℚ) ≤ x i - x l := (Nat.le_floor_iff hz).1 hc2
      have hne := hb i l hi.1 hi.2 hl c h1 hc1
      rcases h3.lt_or_eq with h | h
      · linarith
      · exact absurd (by linarith : x l = x i - c) hne
  rw [e, Nat.card_Icc, Nat.add_sub_cancel]

/-- Extension of `e : Fin n → ℕ` to `1`-based indices: `extend e l = e_l`. -/
def extend {n : ℕ} (e : Fin n → ℕ) (l : ℕ) : ℕ :=
  if h : 1 ≤ l ∧ l ≤ n then e ⟨l - 1, by omega⟩ else 0

theorem extend_succ {n : ℕ} (e : Fin n → ℕ) (j : Fin n) : extend e (j.val + 1) = e j := by
  unfold extend
  have hj := j.isLt
  rw [dif_pos (show 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n by omega)]
  exact congrArg e (Fin.ext (by simp))

/-- **Surjectivity.** Every `m`-Dyck sequence with `e_t = 0` is the column-sum vector of a
geometric array vanishing on columns `≤ t`. -/
theorem exists_array {n m t : ℕ} (hn : 1 ≤ n) (htn : t ≤ n) {e : Fin n → ℕ} (he : e ∈ DyckT n m t) :
    ∃ k : ℕ → ℕ → ℕ, IsGeomArray n m k ∧ TVanish t k ∧
      ∀ j : Fin n, colSum k (j.val + 1) = e j := by
  rw [mem_DyckT] at he
  obtain ⟨hb, hmono, hz⟩ := he
  have hext_le : ∀ l, 1 ≤ l → l ≤ n → extend e l ≤ m * (l - 1) := by
    intro l h1 h2
    unfold extend
    rw [dif_pos (show 1 ≤ l ∧ l ≤ n from ⟨h1, h2⟩)]
    exact hb ⟨l - 1, by omega⟩
  have he1 : extend e 1 = 0 := by
    have h := hext_le 1 le_rfl hn
    omega
  have hext_mono : ∀ l, 1 ≤ l → l + 1 ≤ n → extend e l ≤ extend e (l + 1) := by
    intro l h1 h2
    unfold extend
    rw [dif_pos (show 1 ≤ l ∧ l ≤ n by omega), dif_pos (show 1 ≤ l + 1 ∧ l + 1 ≤ n by omega)]
    exact hmono _ _ (Fin.mk_le_mk.2 (by omega))
  obtain ⟨x, ha, hbx, -, hd⟩ := realize he1 hext_mono hext_le n hn le_rfl
  refine ⟨floorArr m x, floorArr_geom ha, ?_, ?_⟩
  · intro i j hi hij hjt
    have hjn : j ≤ n := le_trans hjt htn
    have hsum : colSum (floorArr m x) j = 0 := by
      rw [colSum_floorArr ha hbx hjn, hd j (by omega) hjn]
      unfold extend
      rw [dif_pos (show 1 ≤ j ∧ j ≤ n by omega)]
      exact hz _ (show j - 1 < t by omega)
    have hle : floorArr m x i j ≤ colSum (floorArr m x) j := by
      unfold colSum
      exact single_le_sum (f := fun i => floorArr m x i j) (fun _ _ => Nat.zero_le _)
        (mem_Ico.2 ⟨hi, hij⟩)
    omega
  · intro j
    have hj := j.isLt
    rw [colSum_floorArr ha hbx (by omega), hd (j.val + 1) (by omega) (by omega), extend_succ]

/-! ## Step 2: the bijection -/

/-- **Step 2.** Geometric multi-chains of `t`-filters are equinumerous with `m`-Dyck sequences
starting with `t` zeros, via the column sums `phi`. -/
theorem card_geom_eq_card_dyck {n m t : ℕ} (hn : 1 ≤ n) (htn : t ≤ n) :
    (GeomMultiChains n m t).card = (DyckT n m t).card := by
  apply card_bij (fun V _ => phi n V)
  · intro V hV
    rw [mem_geomMultiChains] at hV
    exact phi_mem hV.1 hV.2
  · intro V hV V' hV' h
    rw [mem_geomMultiChains] at hV hV'
    exact phi_inj hV.1 hV.2 hV'.1 hV'.2 h
  · intro e he
    obtain ⟨k, hk, ht, hcol⟩ := exists_array hn htn he
    obtain ⟨hV, hG⟩ := chainOf_geom hk ht
    refine ⟨chainOf n m k, mem_geomMultiChains.2 ⟨hV, hG⟩, ?_⟩
    funext j
    show colSum (kOf (chainOf n m k)) (j.val + 1) = e j
    rw [← hcol j]
    unfold colSum
    have hj := j.isLt
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    exact kOf_chainOf (mem_Tn.2 ⟨hi.1, hi.2, by omega⟩) (hk.1 i _ hi.1 hi.2 (by omega))

/-! ## Step 3: the Raney count -/

/-- Sequences `0 ≤ f_0 ≤ ⋯ ≤ f_{N-1}` with `f_s < r + m s`. -/
def Seqs (m N r : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ => range (r + m * N)).filter fun f =>
    (∀ a b : Fin N, a ≤ b → f a ≤ f b) ∧ ∀ s : Fin N, f s < r + m * s.val

theorem mem_Seqs {m N r : ℕ} {f : Fin N → ℕ} :
    f ∈ Seqs m N r ↔ (∀ a b : Fin N, a ≤ b → f a ≤ f b) ∧ ∀ s : Fin N, f s < r + m * s.val := by
  unfold Seqs
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun s => mem_range.2 ?_, h⟩
    have h1 := h.2 s
    have h2 : m * s.val ≤ m * N := Nat.mul_le_mul_left m (le_of_lt s.isLt)
    omega

theorem card_Seqs_zero (m r : ℕ) : (Seqs m 0 r).card = 1 := by
  rw [card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext f
  rw [mem_Seqs, mem_singleton]
  constructor
  · intro _
    funext s
    exact s.elim0
  · intro _
    exact ⟨fun a => a.elim0, fun s => s.elim0⟩

theorem card_Seqs_succ_zero (m N : ℕ) : (Seqs m (N + 1) 0).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro f hf
  have h := (mem_Seqs.1 hf).2 0
  simp at h

/-- The recurrence `g(N + 1, r + 1) = g(N + 1, r) + g(N, r + 1 + m)`: split on `f_0 ≥ 1`
(subtract `1` everywhere) versus `f_0 = 0` (drop `f_0`). -/
theorem card_Seqs_succ_succ (m N r : ℕ) :
    (Seqs m (N + 1) (r + 1)).card = (Seqs m (N + 1) r).card + (Seqs m N (r + 1 + m)).card := by
  have h1 : ((Seqs m (N + 1) (r + 1)).filter fun f => ¬ f 0 = 0).card =
      (Seqs m (N + 1) r).card := by
    apply card_nbij' (fun f s => f s - 1) (fun g s => g s + 1)
    · intro f hf
      simp only [mem_coe, mem_filter, mem_Seqs] at hf ⊢
      obtain ⟨⟨hm, hb⟩, h0⟩ := hf
      have hpos : ∀ s, 1 ≤ f s := fun s => by
        have := hm 0 s (Fin.zero_le _)
        omega
      exact ⟨fun a b hab => by have := hm a b hab; omega,
        fun s => by have := hb s; have := hpos s; omega⟩
    · intro g hg
      simp only [mem_coe, mem_filter, mem_Seqs] at hg ⊢
      obtain ⟨hm, hb⟩ := hg
      exact ⟨⟨fun a b hab => by have := hm a b hab; omega, fun s => by have := hb s; omega⟩,
        by omega⟩
    · intro f hf
      simp only [mem_coe, mem_filter, mem_Seqs] at hf
      funext s
      have h2 := hf.1.1 0 s (Fin.zero_le _)
      have h3 := hf.2
      show f s - 1 + 1 = f s
      omega
    · intro g _
      funext s
      show g s + 1 - 1 = g s
      omega
  have h2 : ((Seqs m (N + 1) (r + 1)).filter fun f => f 0 = 0).card =
      (Seqs m N (r + 1 + m)).card := by
    apply card_nbij' (fun f => Fin.tail f) (fun g => (Fin.cons 0 g : Fin (N + 1) → ℕ))
    · intro f hf
      simp only [mem_coe, mem_filter, mem_Seqs] at hf ⊢
      obtain ⟨⟨hm, hb⟩, -⟩ := hf
      refine ⟨fun a b hab => hm _ _ (Fin.succ_le_succ_iff.2 hab), fun s => ?_⟩
      have h3 := hb s.succ
      rw [Fin.val_succ] at h3
      have e : m * (s.val + 1) = m * s.val + m := Nat.mul_succ m s.val
      show f s.succ < r + 1 + m + m * s.val
      omega
    · intro g hg
      simp only [mem_coe, mem_filter, mem_Seqs] at hg ⊢
      obtain ⟨hm, hb⟩ := hg
      refine ⟨⟨fun a b hab => ?_, fun s => ?_⟩, Fin.cons_zero _ _⟩
      · induction a using Fin.cases with
        | zero =>
          rw [Fin.cons_zero]
          exact Nat.zero_le _
        | succ a =>
          induction b using Fin.cases with
          | zero => exact absurd hab (not_le.2 (Fin.succ_pos a))
          | succ b =>
            rw [Fin.cons_succ, Fin.cons_succ]
            exact hm a b (Fin.succ_le_succ_iff.1 hab)
      · induction s using Fin.cases with
        | zero =>
          rw [Fin.cons_zero]
          omega
        | succ s =>
          rw [Fin.cons_succ, Fin.val_succ]
          have h3 := hb s
          have e : m * (s.val + 1) = m * s.val + m := Nat.mul_succ m s.val
          omega
    · intro f hf
      simp only [mem_coe, mem_filter] at hf
      show (Fin.cons 0 (Fin.tail f) : Fin (N + 1) → ℕ) = f
      rw [← hf.2]
      exact Fin.cons_self_tail f
    · intro g _
      show Fin.tail (Fin.cons 0 g : Fin (N + 1) → ℕ) = g
      exact Fin.tail_cons _ _
  have hsplit : ((Seqs m (N + 1) (r + 1)).filter fun f => f 0 = 0).card +
      ((Seqs m (N + 1) (r + 1)).filter fun f => ¬ f 0 = 0).card =
      (Seqs m (N + 1) (r + 1)).card :=
    card_filter_add_card_filter_not _
  omega

theorem raney_step (m N r c1 c2 a b : ℕ)
    (h1 : c1 * ((m + 1) * (N + 1) + r) = r * b)
    (h2 : c2 * ((m + 1) * (N + 1) + r) = (r + 1 + m) * a)
    (h4 : b * (N + 1) = a * (m * (N + 1) + r + 1)) :
    (c1 + c2) * ((m + 1) * (N + 1) + r + 1) = (r + 1) * (a + b) := by
  have hL : 0 < (m + 1) * (N + 1) + r := by positivity
  apply Nat.eq_of_mul_eq_mul_left hL
  have h1' : (c1 : ℤ) * ((m + 1) * (N + 1) + r) = r * b := by exact_mod_cast h1
  have h2' : (c2 : ℤ) * ((m + 1) * (N + 1) + r) = (r + 1 + m) * a := by exact_mod_cast h2
  have h4' : (b : ℤ) * (N + 1) = a * (m * (N + 1) + r + 1) := by exact_mod_cast h4
  have key : (((m : ℤ) + 1) * (N + 1) + r) * ((c1 + c2) * ((m + 1) * (N + 1) + r + 1)) =
      (((m : ℤ) + 1) * (N + 1) + r) * ((r + 1) * (a + b)) := by
    linear_combination (((m : ℤ) + 1) * (N + 1) + r + 1) * h1' +
      (((m : ℤ) + 1) * (N + 1) + r + 1) * h2' - ((m : ℤ) + 1) * h4'
  exact_mod_cast key

/-- **Raney count.** `g(N, r) · ((m + 1)N + r) = r · binom((m + 1)N + r, N)`. -/
theorem card_Seqs_mul (m : ℕ) : ∀ N r : ℕ,
    (Seqs m N r).card * ((m + 1) * N + r) = r * ((m + 1) * N + r).choose N := by
  intro N
  induction N with
  | zero =>
    intro r
    rw [card_Seqs_zero]
    simp
  | succ N ih =>
    intro r
    induction r with
    | zero =>
      rw [card_Seqs_succ_zero]
      simp
    | succ r ihr =>
      rw [card_Seqs_succ_succ]
      have e1 : (m + 1) * (N + 1) + (r + 1) = ((m + 1) * (N + 1) + r) + 1 := by ring
      have e2 : (m + 1) * N + (r + 1 + m) = (m + 1) * (N + 1) + r := by ring
      have h2 := ih (r + 1 + m)
      rw [e2] at h2
      have h4 := Nat.choose_succ_right_eq ((m + 1) * (N + 1) + r) N
      have e3 : (m + 1) * (N + 1) + r - N = m * (N + 1) + r + 1 := by
        have h5 : (m + 1) * (N + 1) + r = N + (m * (N + 1) + r + 1) := by ring
        omega
      rw [e3] at h4
      rw [e1, Nat.choose_succ_succ']
      exact raney_step m N r _ _ _ _ ihr h2 h4

/-- Index shift `s ↦ t + s`. -/
def finT {n t : ℕ} (htn : t ≤ n) (s : Fin (n - t)) : Fin n := ⟨t + s.val, by omega⟩

/-- Index shift `j ↦ j - t` for `j ≥ t`. -/
def finSub {n t : ℕ} (j : Fin n) (h : t ≤ j.val) : Fin (n - t) := ⟨j.val - t, by omega⟩

theorem finT_val {n t : ℕ} (htn : t ≤ n) (s : Fin (n - t)) : (finT htn s).val = t + s.val := rfl

theorem finSub_val {n t : ℕ} (j : Fin n) (h : t ≤ j.val) : (finSub j h).val = j.val - t := rfl

/-- Drop the first `t` (zero) entries of `e`. -/
def toSeq {n t : ℕ} (htn : t ≤ n) (e : Fin n → ℕ) (s : Fin (n - t)) : ℕ := e (finT htn s)

/-- Prepend `t` zeros. -/
def ofSeq {n t : ℕ} (f : Fin (n - t) → ℕ) (j : Fin n) : ℕ :=
  if h : t ≤ j.val then f (finSub j h) else 0

theorem card_dyck_eq_card_seqs {n m t : ℕ} (htn : t ≤ n) :
    (DyckT n m t).card = (Seqs m (n - t) (m * t + 1)).card := by
  apply card_nbij' (toSeq htn) (ofSeq (t := t))
  · intro e he
    rw [mem_coe, mem_DyckT] at he
    rw [mem_coe, mem_Seqs]
    obtain ⟨hb, hm, -⟩ := he
    refine ⟨fun a b hab => hm _ _ (Fin.le_iff_val_le_val.2 ?_), fun s => ?_⟩
    · rw [finT_val, finT_val]
      have hab' : a.val ≤ b.val := hab
      omega
    · show e (finT htn s) < m * t + 1 + m * s.val
      have h1 := hb (finT htn s)
      rw [finT_val, Nat.mul_add] at h1
      omega
  · intro f hf
    rw [mem_coe, mem_Seqs] at hf
    rw [mem_coe, mem_DyckT]
    obtain ⟨hm, hb⟩ := hf
    refine ⟨fun j => ?_, fun a b hab => ?_, fun j hj => ?_⟩
    · unfold ofSeq
      split_ifs with h
      · have h1 := hb (finSub j h)
        rw [finSub_val] at h1
        have e1 : m * (t + (j.val - t)) = m * t + m * (j.val - t) := Nat.mul_add _ _ _
        have e2 : t + (j.val - t) = j.val := by omega
        rw [e2] at e1
        omega
      · exact Nat.zero_le _
    · have hab' : a.val ≤ b.val := hab
      unfold ofSeq
      split_ifs with h1 h2 h2
      · exact hm _ _ (Fin.le_iff_val_le_val.2 (by rw [finSub_val, finSub_val]; omega))
      · omega
      · exact Nat.zero_le _
      · exact le_refl _
    · unfold ofSeq
      rw [dif_neg (show ¬ t ≤ j.val by omega)]
  · intro e he
    rw [mem_coe, mem_DyckT] at he
    funext j
    unfold ofSeq
    unfold toSeq
    split_ifs with h
    · exact congrArg e (Fin.ext (by rw [finT_val, finSub_val]; omega))
    · exact (he.2.2 j (by omega)).symm
  · intro f _
    funext s
    unfold toSeq
    unfold ofSeq
    rw [dif_pos (show t ≤ (finT htn s).val by rw [finT_val]; omega)]
    exact congrArg f (Fin.ext (by rw [finSub_val, finT_val]; omega))

/-! ## Main theorem -/

theorem card_geomMultiChains_mul {n m t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (m * n + 1) * (GeomMultiChains n m t).card =
      (m * t + 1) * ((m + 1) * n - t).choose (n - t) := by
  rw [card_geom_eq_card_dyck (by omega) htn, card_dyck_eq_card_seqs htn]
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le htn
  have hN : t + N - t = N := by omega
  rw [hN]
  have hR := card_Seqs_mul m N (m * t + 1)
  have eL : (m + 1) * (t + N) - t = m * t + (m + 1) * N := by
    have h1 : (m + 1) * (t + N) = t + (m * t + (m + 1) * N) := by ring
    omega
  rw [eL]
  have e1 : (m + 1) * N + (m * t + 1) = (m * t + (m + 1) * N) + 1 := by ring
  rw [e1] at hR
  have h5 := Nat.choose_mul_succ_eq (m * t + (m + 1) * N) N
  have e2 : m * t + (m + 1) * N + 1 - N = m * (t + N) + 1 := by
    have h1 : m * t + (m + 1) * N + 1 = N + (m * (t + N) + 1) := by ring
    omega
  rw [e2] at h5
  apply Nat.eq_of_mul_eq_mul_right (show 0 < m * t + (m + 1) * N + 1 by omega)
  calc (m * (t + N) + 1) * (Seqs m N (m * t + 1)).card * (m * t + (m + 1) * N + 1)
      = (m * (t + N) + 1) * ((Seqs m N (m * t + 1)).card * (m * t + (m + 1) * N + 1)) := by
        ring
    _ = (m * (t + N) + 1) * ((m * t + 1) * (m * t + (m + 1) * N + 1).choose N) := by rw [hR]
    _ = (m * t + 1) * ((m * t + (m + 1) * N + 1).choose N * (m * (t + N) + 1)) := by ring
    _ = (m * t + 1) * ((m * t + (m + 1) * N).choose N * (m * t + (m + 1) * N + 1)) := by
        rw [← h5]
    _ = (m * t + 1) * (m * t + (m + 1) * N).choose N * (m * t + (m + 1) * N + 1) := by ring

/-- **Krattenthaler–Mühle, Conjecture 5.2.** For all `m, n` and `t ∈ [n]`, the number of
geometric multi-chains of `t`-filters of length `m` is `(mt + 1)/(mn + 1) · binom((m+1)n - t, n - t)`,
stated as an identity in `ℕ`, as an exact division, and over `ℚ`. -/
theorem krattenthaler_muhle_conjecture_5_2 (n m t : ℕ) (ht : t ∈ Icc 1 n) :
    (m * n + 1) * (GeomMultiChains n m t).card =
        (m * t + 1) * ((m + 1) * n - t).choose (n - t) ∧
      (m * n + 1) ∣ (m * t + 1) * ((m + 1) * n - t).choose (n - t) ∧
      (GeomMultiChains n m t).card =
        (m * t + 1) * ((m + 1) * n - t).choose (n - t) / (m * n + 1) ∧
      ((GeomMultiChains n m t).card : ℚ) =
        (m * t + 1) / (m * n + 1) * ((m + 1) * n - t).choose (n - t) := by
  rw [mem_Icc] at ht
  have h := card_geomMultiChains_mul (m := m) ht.1 ht.2
  refine ⟨h, ⟨_, h.symm⟩, ?_, ?_⟩
  · rw [← h, Nat.mul_div_cancel_left _ (show 0 < m * n + 1 by omega)]
  · have hq : ((m * n + 1 : ℕ) : ℚ) * (GeomMultiChains n m t).card =
        ((m * t + 1 : ℕ) : ℚ) * ((m + 1) * n - t).choose (n - t) := by
      exact_mod_cast h
    push_cast at hq
    have hne : ((m : ℚ) * n + 1) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination hq

/-- Example 5.3: `n = 3`, `m = 2`, `t = 2` gives `5` geometric multi-chains. -/
theorem example_5_3 : (GeomMultiChains 3 2 2).card = 5 := by
  have h := (krattenthaler_muhle_conjecture_5_2 3 2 2 (mem_Icc.2 ⟨by norm_num, by norm_num⟩)).1
  have e : ((2 + 1) * 3 - 2).choose (3 - 2) = 7 := by decide
  rw [e] at h
  omega

end KrattenthalerMuhleMultiChains
