import Mathlib

/-! # Maximum strong diameter of products of cycles

S. Zhou, F. Li, *Minimum and maximum strong diameters of the Cartesian and strong products of
cycles*, J. Combin. Math. Combin. Comput. 125 (2025) 165–184, doi:10.61091/jcmcc125-12.

For a strong digraph `D`, `sd D u v` is the minimum number of arcs of a strongly connected
subdigraph of `D` containing `u` and `v`; `sdiam D` is the maximum of `sd` over all pairs, and
`SDIAM G` is the maximum of `sdiam D` over all strong orientations `D` of `G`.

* Conjecture 4.1: `SDIAM (C_n □ C_m) = m n` for `m ≥ n ≥ 3`, `m` even.
* Conjecture 4.3: `SDIAM (C_n ⊠ C_m) = m n` for `m, n ≥ 3`.

Main results.

* `HamPath.SDIAM_ge` (general lemma): if `G` has a Hamiltonian path `p_0, …, p_{N-1}` with
  non-adjacent ends such that every cut `{p_0, …, p_{k-1}} | {p_k, …, p_{N-1}}` is crossed by an
  edge other than the path edge (true for every 2-edge-connected graph), then orienting the path
  forwards and every other edge towards its lower-index end gives a strong orientation with
  `sd (p_0, p_{N-1}) ≥ N + 1`. Hence `SDIAM G ≥ N + 1`.
* `cartTorus_SDIAM_ge` (Theorem A): `SDIAM (C_n □ C_m) ≥ n m + 1` for all `n, m ≥ 3`, so
  Conjecture 4.1 fails in every case (`zhouLi_conj41_false`, `zhouLi_conj41_not`).
* `strongTorus_SDIAM_ge` (Theorem B): `SDIAM (C_n ⊠ C_m) ≥ n m + 1` for all `n, m ≥ 3` with
  `n ≠ m` or `n` even, so Conjecture 4.3 fails (`zhouLi_conj43_false`, `zhouLi_conj43_not`).
* `cartTorus_three_four`, `strongTorus_three_four`: `SDIAM ≥ 13 > 12` for `C_3 □ C_4` and
  `C_3 ⊠ C_4`.

Not covered here: `C_n ⊠ C_n` for odd `n`, and Conjecture 4.2 (`m` odd).
-/

namespace ZhouLiStrongDiameterTorus

open SimpleGraph Relation

variable {V : Type*}

/-! ## Orientations and strong distance -/

/-- `D` is an orientation of `G`: arcs are edges, and each edge gets exactly one direction. -/
def IsOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ x y, D x y → G.Adj x y) ∧ (∀ x y, G.Adj x y → D x y ∨ D y x) ∧ (∀ x y, D x y → ¬ D y x)

/-- `D` is strongly connected. -/
def IsStrong (D : V → V → Prop) : Prop := ∀ x y, ReflTransGen D x y

/-- `D` is a strong orientation of `G`. -/
def IsStrongOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  IsOrientation G D ∧ IsStrong D

/-- The arc relation of a finite arc set. -/
def arcRel (H : Finset (V × V)) (x y : V) : Prop := (x, y) ∈ H

/-- `(W, H)` is a strongly connected subdigraph of `D`. -/
def IsStrongSub (D : V → V → Prop) (W : Set V) (H : Finset (V × V)) : Prop :=
  (∀ a ∈ H, D a.1 a.2 ∧ a.1 ∈ W ∧ a.2 ∈ W) ∧ ∀ x ∈ W, ∀ y ∈ W, ReflTransGen (arcRel H) x y

/-- Strong distance: least arc count of a strongly connected subdigraph containing `u, v`. -/
noncomputable def sd (D : V → V → Prop) (u v : V) : ℕ :=
  sInf {k | ∃ (W : Set V) (H : Finset (V × V)), IsStrongSub D W H ∧ u ∈ W ∧ v ∈ W ∧ H.card = k}

/-- Strong diameter of a digraph. -/
noncomputable def sdiam [Fintype V] (D : V → V → Prop) : ℕ :=
  Finset.univ.sup fun a : V × V => sd D a.1 a.2

/-- Maximum strong diameter over all strong orientations of `G`. -/
noncomputable def SDIAM [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ D, IsStrongOrientation G D ∧ sdiam D = k}

theorem exists_strongSub_univ {D : V → V → Prop} [Fintype V] (hD : IsStrong D) :
    ∃ H : Finset (V × V), IsStrongSub D Set.univ H := by
  classical
  refine ⟨Finset.univ.filter fun a => D a.1 a.2, fun a ha => ⟨(Finset.mem_filter.mp ha).2,
    trivial, trivial⟩, fun x _ y _ => ?_⟩
  induction hD x y with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact (ih trivial).tail (by simp [arcRel, hbc])

theorem sd_le_card [Fintype V] {D : V → V → Prop} (hD : IsStrong D) (u v : V) :
    sd D u v ≤ Fintype.card (V × V) := by
  obtain ⟨H, hH⟩ := exists_strongSub_univ hD
  have hmem : H.card ∈ {k | ∃ (W : Set V) (H : Finset (V × V)),
      IsStrongSub D W H ∧ u ∈ W ∧ v ∈ W ∧ H.card = k} := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨Set.univ, H, hH, trivial, trivial, rfl⟩
  exact (Nat.sInf_le hmem).trans (Finset.card_le_univ H)

/-- Lower bound for `sd` from a bound on every arc set with mutual reachability. -/
theorem le_sd [Fintype V] {D : V → V → Prop} (hD : IsStrong D) {u v : V} {k : ℕ}
    (h : ∀ H : Finset (V × V), (∀ a ∈ H, D a.1 a.2) → ReflTransGen (arcRel H) u v →
      ReflTransGen (arcRel H) v u → k ≤ H.card) : k ≤ sd D u v := by
  obtain ⟨H, hH⟩ := exists_strongSub_univ hD
  have hmem : H.card ∈ {k | ∃ (W : Set V) (H : Finset (V × V)),
      IsStrongSub D W H ∧ u ∈ W ∧ v ∈ W ∧ H.card = k} := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨Set.univ, H, hH, trivial, trivial, rfl⟩
  apply le_csInf ⟨H.card, hmem⟩
  rintro _ ⟨W', H', hH', hu', hv', rfl⟩
  exact h H' (fun a ha => (hH'.1 a ha).1) (hH'.2 u hu' v hv') (hH'.2 v hv' u hu')

theorem le_SDIAM [Fintype V] {G : SimpleGraph V} {D : V → V → Prop}
    (hD : IsStrongOrientation G D) {k : ℕ} {u v : V} (h : k ≤ sd D u v) : k ≤ SDIAM G := by
  have hbdd : BddAbove {k | ∃ D, IsStrongOrientation G D ∧ sdiam D = k} := by
    refine ⟨Fintype.card (V × V), ?_⟩
    rintro _ ⟨D', hD', rfl⟩
    exact Finset.sup_le fun a _ => sd_le_card hD'.2 a.1 a.2
  calc k ≤ sd D u v := h
    _ ≤ sdiam D := Finset.le_sup (f := fun a : V × V => sd D a.1 a.2) (Finset.mem_univ (u, v))
    _ ≤ SDIAM G := le_csSup hbdd ⟨D, hD, rfl⟩

/-! ## Cut lemma -/

/-- If `a` reaches `b`, `a ∈ S` and `b ∉ S`, some step leaves `S`. -/
theorem cut_lemma {R : V → V → Prop} {S : V → Prop} {a b : V} (h : ReflTransGen R a b)
    (ha : S a) (hb : ¬ S b) : ∃ x y, R x y ∧ S x ∧ ¬ S y := by
  revert hb
  induction h with
  | refl => exact fun hb => absurd ha hb
  | @tail c d _ hcd ih =>
    intro hd
    by_cases hc : S c
    · exact ⟨c, d, hcd, hc, hd⟩
    · exact ih hc

/-! ## The back-arc orientation of a Hamiltonian path -/

/-- Forward along consecutive indices, otherwise towards the lower index. -/
def backArc (G : SimpleGraph V) (idx : V → ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ (idx y = idx x + 1 ∨ idx y + 1 < idx x)

/-- A Hamiltonian path of `G` numbered by `idx : V → {0, …, N-1}`, together with the cut
condition: every cut between `{idx < k}` and `{idx ≥ k}` is crossed by an edge whose ends are
not consecutive on the path. The cut condition holds whenever `G` is 2-edge-connected. -/
structure HamPath (G : SimpleGraph V) [Fintype V] (N : ℕ) (idx : V → ℕ) : Prop where
  inj : Function.Injective idx
  lt : ∀ x, idx x < N
  card : Fintype.card V = N
  two_le : 2 ≤ N
  path : ∀ x y, idx y = idx x + 1 → G.Adj x y
  cut : ∀ k, 1 ≤ k → k < N → ∃ x y, G.Adj x y ∧ idx y < k ∧ k ≤ idx x ∧ idx y + 2 ≤ idx x

theorem backArc_isOrientation (G : SimpleGraph V) {idx : V → ℕ} (hinj : Function.Injective idx) :
    IsOrientation G (backArc G idx) := by
  refine ⟨fun x y h => h.1, fun x y h => ?_, fun x y h h' => ?_⟩
  · have hne : idx x ≠ idx y := fun e => G.ne_of_adj h (hinj e)
    by_cases h1 : idx y = idx x + 1
    · exact Or.inl ⟨h, Or.inl h1⟩
    by_cases h2 : idx x = idx y + 1
    · exact Or.inr ⟨h.symm, Or.inl h2⟩
    rcases Nat.lt_or_gt_of_ne hne with h3 | h3
    · exact Or.inr ⟨h.symm, Or.inr (by omega)⟩
    · exact Or.inl ⟨h, Or.inr (by omega)⟩
  · rcases h.2 with h1 | h1 <;> rcases h'.2 with h2 | h2 <;> omega

section HamPath

variable [Fintype V] {G : SimpleGraph V} {N : ℕ} {idx : V → ℕ}

theorem HamPath.surj (hP : HamPath G N idx) : ∀ k < N, ∃ x, idx x = k := by
  intro k hk
  let f : V → Fin N := fun x => ⟨idx x, hP.lt x⟩
  have hf : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun x y h => hP.inj (congrArg Fin.val h), by simp [hP.card]⟩
  obtain ⟨x, hx⟩ := hf.2 ⟨k, hk⟩
  exact ⟨x, congrArg Fin.val hx⟩

theorem HamPath.forward (hP : HamPath G N idx) :
    ∀ d x y, idx y = idx x + d → ReflTransGen (backArc G idx) x y := by
  intro d
  induction d with
  | zero =>
    intro x y h
    have : y = x := hP.inj (by simpa using h)
    subst this
    exact ReflTransGen.refl
  | succ d ih =>
    intro x y h
    obtain ⟨z, hz⟩ := hP.surj (idx x + d) (by have := hP.lt y; omega)
    exact ReflTransGen.tail (ih x z hz) ⟨hP.path z y (by omega), Or.inl (by omega)⟩

theorem HamPath.reach_zero (hP : HamPath G N idx) {u : V} (hu : idx u = 0) :
    ∀ x, ReflTransGen (backArc G idx) x u := by
  have key : ∀ k, ∀ x, idx x = k → ReflTransGen (backArc G idx) x u := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    intro x hx
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have : x = u := hP.inj (by omega)
      subst this
      exact ReflTransGen.refl
    · obtain ⟨a, b, hab, hb, ha, hba⟩ := hP.cut k hpos (by have := hP.lt x; omega)
      have h1 := hP.forward (idx a - idx x) x a (by omega)
      have h2 : backArc G idx a b := ⟨hab, Or.inr (by omega)⟩
      exact (h1.tail h2).trans (ih (idx b) (by omega) b rfl)
  exact fun x => key _ x rfl

theorem HamPath.isStrong (hP : HamPath G N idx) {u : V} (hu : idx u = 0) :
    IsStrong (backArc G idx) :=
  fun x y => (hP.reach_zero hu x).trans (hP.forward (idx y) u y (by omega))

/-- Every arc set of the back-arc orientation in which `p_0` and `p_{N-1}` reach each other
contains all `N - 1` path arcs plus an arc out of `p_{N-1}` and a distinct arc into `p_0`. -/
theorem HamPath.card_le (hP : HamPath G N idx)
    (hends : ∀ x y, idx x = 0 → idx y = N - 1 → ¬ G.Adj x y) {u v : V} (hu : idx u = 0)
    (hv : idx v = N - 1) (H : Finset (V × V)) (hH : ∀ a ∈ H, backArc G idx a.1 a.2)
    (huv : ReflTransGen (arcRel H) u v) (hvu : ReflTransGen (arcRel H) v u) :
    N + 1 ≤ H.card := by
  classical
  have hN := hP.two_le
  have hne : v ≠ u := fun e => by rw [e] at hv; omega
  let A := H.filter fun a => idx a.2 = idx a.1 + 1
  have hrange : Finset.range (N - 1) ⊆ A.image fun a => idx a.1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨x, y, hxy, hx, hy⟩ := cut_lemma (S := fun z => idx z ≤ k) huv
      (show idx u ≤ k by omega) (show ¬ idx v ≤ k by omega)
    have hx' : idx x ≤ k := hx
    have hy' : ¬ idx y ≤ k := hy
    have hb : idx y = idx x + 1 ∨ idx y + 1 < idx x := (hH (x, y) hxy).2
    rw [Finset.mem_image]
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨hxy, show idx y = idx x + 1 by omega⟩,
      show idx x = k by omega⟩
  have hA : N - 1 ≤ A.card := by
    have := Finset.card_le_card hrange
    rw [Finset.card_range] at this
    exact this.trans Finset.card_image_le
  obtain ⟨x1, y1, h1, hx1, hy1⟩ := cut_lemma (S := fun z => z = v) hvu rfl hne.symm
  have hx1' : x1 = v := hx1
  rw [hx1'] at h1
  obtain ⟨x2, y2, h2, hx2, hy2⟩ := cut_lemma (S := fun z => z ≠ u) hvu hne (not_not.mpr rfl)
  have hy2' : y2 = u := by
    by_contra hc
    exact hy2 hc
  have hx2' : x2 ≠ u := hx2
  rw [hy2'] at h2
  have e1 : (v, y1) ∉ A := fun h => by
    have h' : idx y1 = idx v + 1 := (Finset.mem_filter.mp h).2
    have := hP.lt y1
    omega
  have e2 : (x2, u) ∉ A := fun h => by
    have h' : idx u = idx x2 + 1 := (Finset.mem_filter.mp h).2
    omega
  have e12 : (v, y1) ≠ (x2, u) := fun h => by
    obtain ⟨-, hyu⟩ := Prod.mk.inj h
    rw [hyu] at h1
    exact hends u v hu hv ((hH _ h1).1.symm)
  have hsub : insert (v, y1) (insert (x2, u) A) ⊆ H := by
    intro a ha
    rw [Finset.mem_insert, Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha
    · exact h1
    · exact h2
    · exact (Finset.mem_filter.mp ha).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert]; exact fun h => h.elim e12 e1),
    Finset.card_insert_of_notMem e2] at hcard
  omega

/-- **General lemma.** A Hamiltonian path with non-adjacent ends satisfying the cut condition
gives `SDIAM G ≥ N + 1`. -/
theorem HamPath.SDIAM_ge (hP : HamPath G N idx)
    (hends : ∀ x y, idx x = 0 → idx y = N - 1 → ¬ G.Adj x y) : N + 1 ≤ SDIAM G := by
  obtain ⟨u, hu⟩ := hP.surj 0 (by have := hP.two_le; omega)
  obtain ⟨v, hv⟩ := hP.surj (N - 1) (by have := hP.two_le; omega)
  have hS : IsStrongOrientation G (backArc G idx) :=
    ⟨backArc_isOrientation G hP.inj, hP.isStrong hu⟩
  exact le_SDIAM hS (u := u) (v := v)
    (le_sd hS.2 fun H hH huv hvu => hP.card_le hends hu hv H hH huv hvu)

theorem HamPath.mono {G' : SimpleGraph V} (hP : HamPath G N idx)
    (hle : ∀ x y, G.Adj x y → G'.Adj x y) : HamPath G' N idx :=
  ⟨hP.inj, hP.lt, hP.card, hP.two_le, fun x y h => hle x y (hP.path x y h), fun k h1 h2 => by
    obtain ⟨x, y, h, h'⟩ := hP.cut k h1 h2
    exact ⟨x, y, hle x y h, h'⟩⟩

end HamPath

/-- The cut condition follows from two back edges: `a ~ p_0` with `idx a ≥ 2`, and
`p_{N-1} ~ b` with `idx b ≤ idx a`. -/
theorem cut_of_back {G : SimpleGraph V} {N : ℕ} {idx : V → ℕ} {x0 a t b : V} (hx0 : idx x0 = 0) (ha : 2 ≤ idx a) (hax : G.Adj a x0)
    (ht : idx t = N - 1) (hba : idx b ≤ idx a) (hb : idx b + 2 ≤ N - 1) (htb : G.Adj t b) :
    ∀ k, 1 ≤ k → k < N → ∃ x y, G.Adj x y ∧ idx y < k ∧ k ≤ idx x ∧ idx y + 2 ≤ idx x := by
  intro k hk1 hkN
  by_cases hk : k ≤ idx a
  · exact ⟨a, x0, hax, by omega, hk, by omega⟩
  · exact ⟨t, b, htb, by omega, by omega, by omega⟩


/-- A Hamiltonian path with the cut condition and non-adjacent ends. -/
def GoodPath [Fintype V] (G : SimpleGraph V) (N : ℕ) : Prop :=
  ∃ idx, HamPath G N idx ∧ ∀ x y, idx x = 0 → idx y = N - 1 → ¬ G.Adj x y

theorem GoodPath.SDIAM_ge [Fintype V] {G : SimpleGraph V} {N : ℕ} (h : GoodPath G N) :
    N + 1 ≤ SDIAM G := by
  obtain ⟨idx, hP, hends⟩ := h
  exact hP.SDIAM_ge hends

/-- Transport along a graph isomorphism given by `f`. -/
theorem GoodPath.comap {V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} {N : ℕ} (f : V' ≃ V) (hf : ∀ x y, G'.Adj x y ↔ G.Adj (f x) (f y))
    (h : GoodPath G N) : GoodPath G' N := by
  obtain ⟨idx, hP, hends⟩ := h
  refine ⟨idx ∘ f, ⟨hP.inj.comp f.injective, fun x => hP.lt (f x),
    (Fintype.card_congr f).trans hP.card, hP.two_le,
    fun x y h => (hf x y).mpr (hP.path _ _ h), fun k h1 h2 => ?_⟩,
    fun x y hx hy hxy => hends _ _ hx hy ((hf x y).mp hxy)⟩
  obtain ⟨a, b, hab, h3, h4, h5⟩ := hP.cut k h1 h2
  refine ⟨f.symm a, f.symm b, (hf _ _).mpr ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.comp_apply, Equiv.apply_symm_apply] <;> assumption

/-! ## Products of cycles -/

/-- Strong product of simple graphs. -/
def strongProd {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h => ⟨fun e => h.1 e.symm, h.2.1.imp Eq.symm fun h => h.symm,
    h.2.2.imp Eq.symm fun h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem strongProd_adj {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {x y : α × β} :
    (strongProd G H).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2) :=
  Iff.rfl

/-- `C_n □ C_m`. -/
abbrev cartTorus (n m : ℕ) : SimpleGraph (Fin n × Fin m) := (cycleGraph n).boxProd (cycleGraph m)

/-- `C_n ⊠ C_m`. -/
abbrev strongTorus (n m : ℕ) : SimpleGraph (Fin n × Fin m) := strongProd (cycleGraph n) (cycleGraph m)

/-- Adjacency in `C_n` on values. -/
abbrev cyc (n a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = n) ∨ (b = 0 ∧ a + 1 = n)

theorem fin_sub_val {n : ℕ} (a b : Fin n) :
    ((a - b : Fin n) : ℕ) = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · exact Fin.coe_sub_iff_lt.mpr (show a < b from Nat.lt_of_not_le h)

theorem cyc_adj {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) : (cycleGraph n).Adj a b ↔ cyc n a b := by
  have := a.isLt
  have := b.isLt
  rw [cycleGraph_adj', fin_sub_val, fin_sub_val, cyc]
  split_ifs <;> constructor <;> intro h <;> omega

theorem cart_adj {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (x y : Fin n × Fin m) :
    (cartTorus n m).Adj x y ↔
      (cyc n x.1 y.1 ∧ x.2.val = y.2.val) ∨ (cyc m x.2 y.2 ∧ x.1.val = y.1.val) := by
  simp only [boxProd_adj, cyc_adj hn, cyc_adj hm, Fin.ext_iff]

theorem strong_adj {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (x y : Fin n × Fin m) :
    (strongTorus n m).Adj x y ↔ (x.1.val ≠ y.1.val ∨ x.2.val ≠ y.2.val) ∧
      (x.1.val = y.1.val ∨ cyc n x.1 y.1) ∧ (x.2.val = y.2.val ∨ cyc m x.2 y.2) := by
  simp only [strongProd_adj, cyc_adj hn, cyc_adj hm, ne_eq, Prod.ext_iff, Fin.ext_iff, not_and_or]

theorem cart_le_strong {n m : ℕ} (x y : Fin n × Fin m) (h : (cartTorus n m).Adj x y) :
    (strongTorus n m).Adj x y := by
  rw [boxProd_adj] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact strongProd_adj.mpr
      ⟨fun e => (cycleGraph n).ne_of_adj h1 (congrArg Prod.fst e), Or.inr h1, Or.inl h2⟩
  · exact strongProd_adj.mpr
      ⟨fun e => (cycleGraph m).ne_of_adj h1 (congrArg Prod.snd e), Or.inl h2, Or.inr h1⟩

theorem strongTorus_swap {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) {N : ℕ}
    (h : GoodPath (strongTorus m n) N) : GoodPath (strongTorus n m) N := by
  refine h.comap (Equiv.prodComm (Fin n) (Fin m)) fun x y => ?_
  rw [strong_adj hn hm, strong_adj hm hn]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1.symm, h3, h2⟩

/-! ## Block arithmetic for row-major numberings -/

theorem blk_eq {m r r' c c' : ℕ} (hc : c < m) (hc' : c' < m) (h : r * m + c = r' * m + c') :
    r = r' ∧ c = c' := by
  rcases lt_trichotomy r r' with hr | rfl | hr
  · have : (r + 1) * m ≤ r' * m := Nat.mul_le_mul_right m hr
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · exact ⟨rfl, by omega⟩
  · have : (r' + 1) * m ≤ r * m := Nat.mul_le_mul_right m hr
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem blk_succ {m r r' c c' : ℕ} (hc : c < m) (hc' : c' < m)
    (h : r' * m + c' = r * m + c + 1) :
    (r' = r ∧ c' = c + 1) ∨ (r' = r + 1 ∧ c + 1 = m ∧ c' = 0) := by
  by_cases hcm : c + 1 < m
  · exact Or.inl (blk_eq hc' hcm (by omega))
  · have h' : r' * m + c' = (r + 1) * m + 0 := by rw [Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨h1, h2⟩ := blk_eq hc' (by omega) h'
    exact Or.inr ⟨h1, by omega, h2⟩

theorem blk_lt {n m r c : ℕ} (hr : r < n) (hc : c < m) : r * m + c < n * m := by
  have : (r + 1) * m ≤ n * m := Nat.mul_le_mul_right m hr
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem top_idx {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : (n - 1) * m + (m - 1) = n * m - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  omega

theorem three_mul_le {n m : ℕ} (hn : 3 ≤ n) : 3 * m ≤ n * m := Nat.mul_le_mul_right m hn

/-- Vertices numbered `0` and `n m - 1` in a row-major numbering. -/
theorem blk_zero {m r c : ℕ} (hc : c < m) (h : r * m + c = 0) : r = 0 ∧ c = 0 :=
  blk_eq hc (by omega) (by rw [Nat.zero_mul]; exact h)

theorem blk_top {n m r c : ℕ} (hn : 1 ≤ n) (hc : c < m) (h : r * m + c = n * m - 1) :
    r = n - 1 ∧ c = m - 1 :=
  blk_eq hc (by omega) (h.trans (top_idx hn (by omega)).symm)

/-! ## The shifted snake -/

/-- Position within row `r`: row `0` is read cyclically from column `1`, odd rows left to right,
even rows `≥ 2` right to left. -/
def snakeCol (m r c : ℕ) : ℕ :=
  if r = 0 then (if c = 0 then m - 1 else c - 1) else if r % 2 = 1 then c else m - 1 - c

/-- Shifted-snake numbering of `Fin n × Fin m`. -/
def snakeIdx (n m : ℕ) (x : Fin n × Fin m) : ℕ := x.1.val * m + snakeCol m x.1.val x.2.val

theorem snakeCol_lt {m r c : ℕ} (hc : c < m) : snakeCol m r c < m := by
  unfold snakeCol; split_ifs <;> omega

theorem snakeCol_inj {m r c c' : ℕ} (hc : c < m) (hc' : c' < m)
    (h : snakeCol m r c = snakeCol m r c') : c = c' := by
  unfold snakeCol at h; split_ifs at h <;> omega

theorem snake_hamPath {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    HamPath (cartTorus n m) (n * m) (snakeIdx n m) := by
  have h3m := three_mul_le (m := m) hn
  refine ⟨fun x y h => ?_, fun x => blk_lt x.1.isLt (snakeCol_lt x.2.isLt), by simp, by omega,
    fun x y h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := blk_eq (snakeCol_lt x.2.isLt) (snakeCol_lt y.2.isLt) h
    rw [h1] at h2
    exact Prod.ext (Fin.ext h1) (Fin.ext (snakeCol_inj x.2.isLt y.2.isLt h2))
  · have := x.1.isLt; have := x.2.isLt; have := y.1.isLt; have := y.2.isLt
    unfold snakeIdx at h
    rw [cart_adj hn hm]
    unfold cyc
    rcases blk_succ (snakeCol_lt x.2.isLt) (snakeCol_lt y.2.isLt) h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · unfold snakeCol at h2; split_ifs at h2 <;> omega
    · unfold snakeCol at h2 h3; split_ifs at h2 h3 <;> omega
  · obtain ⟨c, hc, hcol⟩ : ∃ c, c < m ∧ snakeCol m (n - 1) c = m - 1 := by
      rcases Nat.mod_two_eq_zero_or_one (n - 1) with hp | hp
      · exact ⟨0, by omega, by unfold snakeCol; split_ifs <;> omega⟩
      · exact ⟨m - 1, by omega, by unfold snakeCol; split_ifs <;> omega⟩
    refine cut_of_back (x0 := ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin n × Fin m))
      (a := ((⟨1, by omega⟩, ⟨1, by omega⟩) : Fin n × Fin m))
      (t := ((⟨n - 1, by omega⟩, ⟨c, hc⟩) : Fin n × Fin m))
      (b := ((⟨0, by omega⟩, ⟨c, hc⟩) : Fin n × Fin m)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show 0 * m + snakeCol m 0 1 = 0
      simp [snakeCol]
    · show 2 ≤ 1 * m + snakeCol m 1 1
      unfold snakeCol; split_ifs <;> omega
    · rw [cart_adj hn hm]
      show (cyc n 1 0 ∧ 1 = 1) ∨ (cyc m 1 1 ∧ 1 = 0)
      unfold cyc; omega
    · show (n - 1) * m + snakeCol m (n - 1) c = n * m - 1
      rw [hcol, top_idx (by omega) (by omega)]
    · show 0 * m + snakeCol m 0 c ≤ 1 * m + snakeCol m 1 1
      have := snakeCol_lt (r := 0) hc
      omega
    · show 0 * m + snakeCol m 0 c + 2 ≤ n * m - 1
      have := snakeCol_lt (r := 0) hc
      omega
    · rw [cart_adj hn hm]
      show (cyc n (n - 1) 0 ∧ c = c) ∨ (cyc m c c ∧ n - 1 = 0)
      unfold cyc; omega

/-- The ends of the snake: `(0, 1)` and `(n - 1, c)` with `snakeCol m (n - 1) c = m - 1`. -/
theorem snake_ends {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (x y : Fin n × Fin m)
    (hx : snakeIdx n m x = 0) (hy : snakeIdx n m y = n * m - 1) :
    x.1.val = 0 ∧ x.2.val = 1 ∧ y.1.val = n - 1 ∧ snakeCol m (n - 1) y.2.val = m - 1 := by
  obtain ⟨hx1, hx2⟩ := blk_zero (snakeCol_lt x.2.isLt) hx
  obtain ⟨hy1, hy2⟩ := blk_top (by omega) (snakeCol_lt y.2.isLt) hy
  rw [hx1] at hx2
  rw [hy1] at hy2
  unfold snakeCol at hx2
  have := x.2.isLt
  refine ⟨hx1, ?_, hy1, hy2⟩
  split_ifs at hx2 <;> omega

theorem cartSnake_good {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) : GoodPath (cartTorus n m) (n * m) := by
  refine ⟨snakeIdx n m, snake_hamPath hn hm, fun x y hx hy hadj => ?_⟩
  obtain ⟨hx1, hx2, hy1, hy2⟩ := snake_ends hn hm x y hx hy
  have := y.2.isLt
  rw [cart_adj hn hm] at hadj
  unfold cyc at hadj
  unfold snakeCol at hy2
  split_ifs at hy2 <;> omega

theorem strongSnake_good {n m : ℕ} (hn : 3 ≤ n) (hm : 4 ≤ m) (hev : n % 2 = 0) :
    GoodPath (strongTorus n m) (n * m) := by
  refine ⟨snakeIdx n m, (snake_hamPath hn (by omega)).mono cart_le_strong,
    fun x y hx hy hadj => ?_⟩
  obtain ⟨hx1, hx2, hy1, hy2⟩ := snake_ends hn (by omega) x y hx hy
  have := y.2.isLt
  rw [strong_adj hn (by omega)] at hadj
  unfold cyc at hadj
  unfold snakeCol at hy2
  split_ifs at hy2 <;> omega

/-! ## The spiral (used for `n + 2 ≤ m`) -/

/-- Row `r` is read cyclically starting at column `-r`. -/
def spiralCol (m r c : ℕ) : ℕ := if c + r < m then c + r else c + r - m

/-- Spiral numbering of `Fin n × Fin m`. -/
def spiralIdx (n m : ℕ) (x : Fin n × Fin m) : ℕ := x.1.val * m + spiralCol m x.1.val x.2.val

theorem spiralCol_lt {m r c : ℕ} (hr : r < m) (hc : c < m) : spiralCol m r c < m := by
  unfold spiralCol; split_ifs <;> omega

theorem spiral_hamPath {n m : ℕ} (hn : 3 ≤ n) (hnm : n + 2 ≤ m) :
    HamPath (cartTorus n m) (n * m) (spiralIdx n m) := by
  have hm : 3 ≤ m := by omega
  have h3m := three_mul_le (m := m) hn
  have hlt : ∀ x : Fin n × Fin m, spiralCol m x.1.val x.2.val < m :=
    fun x => spiralCol_lt (by have := x.1.isLt; omega) x.2.isLt
  refine ⟨fun x y h => ?_, fun x => blk_lt x.1.isLt (hlt x), by simp, by omega,
    fun x y h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := blk_eq (hlt x) (hlt y) h
    have := x.1.isLt; have := x.2.isLt; have := y.1.isLt; have := y.2.isLt
    refine Prod.ext (Fin.ext h1) (Fin.ext ?_)
    unfold spiralCol at h2; split_ifs at h2 <;> omega
  · have := x.1.isLt; have := x.2.isLt; have := y.1.isLt; have := y.2.isLt
    unfold spiralIdx at h
    rw [cart_adj hn hm]
    unfold cyc
    rcases blk_succ (hlt x) (hlt y) h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · unfold spiralCol at h2; split_ifs at h2 <;> omega
    · unfold spiralCol at h2 h3; split_ifs at h2 h3 <;> omega
  · refine cut_of_back (x0 := ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin n × Fin m))
      (a := ((⟨1, by omega⟩, ⟨0, by omega⟩) : Fin n × Fin m))
      (t := ((⟨n - 1, by omega⟩, ⟨m - n, by omega⟩) : Fin n × Fin m))
      (b := ((⟨0, by omega⟩, ⟨m - n, by omega⟩) : Fin n × Fin m)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show 0 * m + spiralCol m 0 0 = 0
      unfold spiralCol; split_ifs <;> omega
    · show 2 ≤ 1 * m + spiralCol m 1 0
      unfold spiralCol; split_ifs <;> omega
    · rw [cart_adj hn hm]
      show (cyc n 1 0 ∧ 0 = 0) ∨ (cyc m 0 0 ∧ 1 = 0)
      unfold cyc; omega
    · show (n - 1) * m + spiralCol m (n - 1) (m - n) = n * m - 1
      have : spiralCol m (n - 1) (m - n) = m - 1 := by unfold spiralCol; split_ifs <;> omega
      rw [this, top_idx (by omega) (by omega)]
    · show 0 * m + spiralCol m 0 (m - n) ≤ 1 * m + spiralCol m 1 0
      unfold spiralCol; split_ifs <;> omega
    · show 0 * m + spiralCol m 0 (m - n) + 2 ≤ n * m - 1
      unfold spiralCol; split_ifs <;> omega
    · rw [cart_adj hn hm]
      show (cyc n (n - 1) 0 ∧ m - n = m - n) ∨ (cyc m (m - n) (m - n) ∧ n - 1 = 0)
      unfold cyc; omega

theorem strongSpiral_good {n m : ℕ} (hn : 3 ≤ n) (hnm : n + 2 ≤ m) :
    GoodPath (strongTorus n m) (n * m) := by
  have hm : 3 ≤ m := by omega
  refine ⟨spiralIdx n m, (spiral_hamPath hn hnm).mono cart_le_strong,
    fun x y hx hy hadj => ?_⟩
  have hlt : ∀ x : Fin n × Fin m, spiralCol m x.1.val x.2.val < m :=
    fun x => spiralCol_lt (by have := x.1.isLt; omega) x.2.isLt
  obtain ⟨hx1, hx2⟩ := blk_zero (hlt x) hx
  obtain ⟨hy1, hy2⟩ := blk_top (by omega) (hlt y) hy
  have := x.2.isLt; have := y.2.isLt
  rw [hx1] at hx2
  rw [hy1] at hy2
  rw [strong_adj hn hm] at hadj
  unfold cyc at hadj
  unfold spiralCol at hx2 hy2
  split_ifs at hx2 hy2 <;> omega

/-! ## The explicit path for `C_3 ⊠ C_4` -/

/-- Path `(0,0) (0,1) (1,0) (1,1) (2,0) (2,1) (0,2) (0,3) (1,2) (1,3) (2,3) (2,2)`. -/
def ex34 (x : Fin 3 × Fin 4) : ℕ := ![![0, 1, 6, 7], ![2, 3, 8, 9], ![4, 5, 11, 10]] x.1 x.2

theorem ex34_good : GoodPath (strongTorus 3 4) 12 := by
  have hadj := strong_adj (n := 3) (m := 4) (by norm_num) (by norm_num)
  have hpath : ∀ x y : Fin 3 × Fin 4, ex34 y = ex34 x + 1 →
      (x.1.val ≠ y.1.val ∨ x.2.val ≠ y.2.val) ∧ (x.1.val = y.1.val ∨ cyc 3 x.1 y.1) ∧
        (x.2.val = y.2.val ∨ cyc 4 x.2 y.2) := by decide
  have hends : ∀ x y : Fin 3 × Fin 4, ex34 x = 0 → ex34 y = 12 - 1 →
      ¬ ((x.1.val ≠ y.1.val ∨ x.2.val ≠ y.2.val) ∧ (x.1.val = y.1.val ∨ cyc 3 x.1 y.1) ∧
        (x.2.val = y.2.val ∨ cyc 4 x.2 y.2)) := by decide
  refine ⟨ex34, ⟨by decide, by decide, by simp, by norm_num,
    fun x y h => (hadj x y).mpr (hpath x y h), ?_⟩,
    fun x y hx hy h => hends x y hx hy ((hadj x y).mp h)⟩
  exact cut_of_back (x0 := (0, 0)) (a := (2, 3)) (t := (2, 2)) (b := (1, 2))
    (by decide) (by decide) ((hadj _ _).mpr (by decide)) (by decide) (by decide) (by decide)
    ((hadj _ _).mpr (by decide))

/-! ## Theorem A: Conjecture 4.1 is false -/

/-- **Theorem A.** `SDIAM (C_n □ C_m) ≥ n m + 1` for all `n, m ≥ 3`. -/
theorem cartTorus_SDIAM_ge {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    n * m + 1 ≤ SDIAM (cartTorus n m) :=
  (cartSnake_good hn hm).SDIAM_ge

/-- Conjecture 4.1 fails for every admissible `(n, m)`. -/
theorem zhouLi_conj41_false (n m : ℕ) (hn : 3 ≤ n) (hnm : n ≤ m) (_hm : m % 2 = 0) :
    n * m < SDIAM (cartTorus n m) :=
  cartTorus_SDIAM_ge hn (by omega)

theorem cartTorus_three_four : 13 ≤ SDIAM (cartTorus 3 4) :=
  cartTorus_SDIAM_ge (n := 3) (m := 4) (by norm_num) (by norm_num)

theorem zhouLi_conj41_not :
    ¬ ∀ n m : ℕ, 3 ≤ n → n ≤ m → m % 2 = 0 → SDIAM (cartTorus n m) = n * m := by
  intro h
  have := h 3 4 (by norm_num) (by norm_num) (by norm_num)
  have := cartTorus_three_four
  omega

/-! ## Theorem B: Conjecture 4.3 is false -/

theorem strongTorus_good {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (h : n ≠ m ∨ n % 2 = 0) :
    GoodPath (strongTorus n m) (n * m) := by
  by_cases c1 : n % 2 = 0 ∧ 4 ≤ m
  · exact strongSnake_good hn c1.2 c1.1
  by_cases c2 : m % 2 = 0 ∧ 4 ≤ n
  · rw [Nat.mul_comm]; exact strongTorus_swap hn hm (strongSnake_good hm c2.2 c2.1)
  by_cases c3 : n + 2 ≤ m
  · exact strongSpiral_good hn c3
  by_cases c4 : m + 2 ≤ n
  · rw [Nat.mul_comm]; exact strongTorus_swap hn hm (strongSpiral_good hm c4)
  by_cases c5 : n = 3 ∧ m = 4
  · obtain ⟨rfl, rfl⟩ := c5; exact ex34_good
  by_cases c6 : n = 4 ∧ m = 3
  · obtain ⟨rfl, rfl⟩ := c6; exact strongTorus_swap (by norm_num) (by norm_num) ex34_good
  omega

/-- **Theorem B.** `SDIAM (C_n ⊠ C_m) ≥ n m + 1` for `n, m ≥ 3` unless `n = m` is odd. -/
theorem strongTorus_SDIAM_ge {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (h : n ≠ m ∨ n % 2 = 0) :
    n * m + 1 ≤ SDIAM (strongTorus n m) :=
  (strongTorus_good hn hm h).SDIAM_ge

/-- Conjecture 4.3 fails whenever `n ≠ m` or `n = m` is even. -/
theorem zhouLi_conj43_false (n m : ℕ) (hn : 3 ≤ n) (hm : 3 ≤ m) (h : n ≠ m ∨ n % 2 = 0) :
    n * m < SDIAM (strongTorus n m) :=
  strongTorus_SDIAM_ge hn hm h

theorem strongTorus_three_four : 13 ≤ SDIAM (strongTorus 3 4) :=
  strongTorus_SDIAM_ge (n := 3) (m := 4) (by norm_num) (by norm_num) (Or.inl (by norm_num))

theorem zhouLi_conj43_not :
    ¬ ∀ n m : ℕ, 3 ≤ n → 3 ≤ m → SDIAM (strongTorus n m) = n * m := by
  intro h
  have := h 3 4 (by norm_num) (by norm_num)
  have := strongTorus_three_four
  omega

end ZhouLiStrongDiameterTorus
