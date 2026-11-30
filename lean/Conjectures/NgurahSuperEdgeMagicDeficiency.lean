import Mathlib

/-!
# Super edge-magic deficiency of `2C₄ ∪ Cₙ`

A. A. G. Ngurah, R. Simanjuntak, E. T. Baskoro, *On (super) edge-magic deficiency of some classes
of graphs*, Electron. J. Graph Theory Appl. 13(1) (2025) 43–56, doi:10.5614/ejgta.2025.13.1.4.

**Open Problem 1 (first sentence).** Determine `μ_s(2C₄ ∪ Cₙ)` when `n ≡ 0, 4 (mod 16)`.

This file proves `μ_s(2C₄ ∪ Cₙ) = 1` for every `n ≡ 0, 4 (mod 16)` with `n > 4`
(`ngurah_open_problem_1`).

## Definitions (paper, §1)

A graph of order `p` and size `q` is super edge-magic total (SEMT) if there is a bijection
`ϕ : V ∪ E → {1, …, p + q}` with `ϕ(V) = {1, …, p}` and `ϕ(u) + ϕ(uv) + ϕ(v)` constant over the
edges. `IsSEMT` uses the labels `{0, …, p + q - 1}`; subtracting `1` from every label maps one
version to the other and changes the constant by `3`. `isSEMT_iff` is Lemma 1.1 of the paper
(Figueroa-Centeno et al.). The deficiency `μ_s(G)` is the least `k` such that `G ∪ kK₁` is SEMT,
or `+∞` if there is none (`semd`).

## Proof outline

* Lower bound (`two_regular_semt_odd_card`): a 2-regular SEMT graph has odd order, and
  `2C₄ ∪ Cₙ` has even order `n + 8` for even `n`.
* Upper bound: `isSEMT_of_cover` reduces SEMT to two covering conditions on a vertex labeling.
  `grid_semt_of_valid` turns any sequence `γ` satisfying conditions (C) (`GridC`) and (D)
  (`GridD`) into a SEMT labeling of `2C₄ ∪ C_{2K} ∪ K₁`. The families `gammaZ` (`n = 16R + 32`) and
  `gammaF` (`n = 16R + 36`) satisfy (C) and (D); `n = 20` uses an explicit `γ`, and `n = 16` an
  explicit labeling.
-/

namespace NgurahSuperEdgeMagicDeficiency

open SimpleGraph Finset

section Definitions

variable {V : Type*}

/-- `f(u) + f(v)` for the edge `e = uv`. -/
def edgeSum (f : V → ℕ) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v => f u + f v, fun _ _ => Nat.add_comm _ _⟩ e

@[simp] theorem edgeSum_mk (f : V → ℕ) (u v : V) : edgeSum f s(u, v) = f u + f v := rfl

/-- Super edge-magic total: a bijection `ϕ : V ⊕ E → {0, …, p + q - 1}` sending the vertices to
`{0, …, p - 1}` with `ϕ(u) + ϕ(e) + ϕ(v)` constant over the edges `e = uv`. -/
def IsSEMT (G : SimpleGraph V) : Prop :=
  ∃ φ : V ⊕ G.edgeSet ≃ Fin (Nat.card V + Nat.card G.edgeSet),
    (∀ v, (φ (Sum.inl v) : ℕ) < Nat.card V) ∧
    ∃ c : ℕ, ∀ (e : G.edgeSet) (u v : V), (e : Sym2 V) = s(u, v) →
      (φ (Sum.inl u) : ℕ) + φ (Sum.inr e) + φ (Sum.inl v) = c

/-- `G ∪ kK₁`. -/
def addIsolated (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) := G ⊕g ⊥

/-- The super edge-magic deficiency `μ_s(G) ∈ ℕ ∪ {+∞}`. -/
noncomputable def semd (G : SimpleGraph V) : WithTop ℕ :=
  sInf {k : WithTop ℕ | ∃ m : ℕ, k = m ∧ IsSEMT (addIsolated G m)}

/-- `2C₄ ∪ Cₙ` (a graph of this shape for `n ≥ 3`). -/
def twoC4UnionCn (n : ℕ) : SimpleGraph (Fin 4 ⊕ Fin 4 ⊕ Fin n) :=
  cycleGraph 4 ⊕g (cycleGraph 4 ⊕g cycleGraph n)

end Definitions

section Lemma11

variable {V : Type*}

/-- Lemma 1.1: `G` is SEMT iff some bijection `f : V → {0, …, p - 1}` makes the edge sums
`f(u) + f(v)` exactly `q` consecutive integers. -/
theorem isSEMT_iff [Finite V] (G : SimpleGraph V) :
    IsSEMT G ↔ ∃ f : V ≃ Fin (Nat.card V), ∃ s : ℕ,
      edgeSum (fun v => (f v : ℕ)) '' G.edgeSet = Set.Ico s (s + Nat.card G.edgeSet) := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨φ, hV, c, hc⟩
    let fV : V → Fin (Nat.card V) := fun v => ⟨φ (Sum.inl v), hV v⟩
    have fV_inj : Function.Injective fV := fun x y h => by
      have h' := congrArg Fin.val h
      exact Sum.inl_injective (φ.injective (Fin.ext h'))
    have fV_bij : Function.Bijective fV :=
      (Fintype.bijective_iff_injective_and_card fV).2
        ⟨fV_inj, by rw [Fintype.card_fin, Nat.card_eq_fintype_card]⟩
    have hsurjE : ∀ k, Nat.card V ≤ k → (hk : k < Nat.card V + Nat.card G.edgeSet) →
        ∃ e : G.edgeSet, (φ (Sum.inr e) : ℕ) = k := by
      intro k hk1 hk2
      rcases h : φ.symm ⟨k, hk2⟩ with v | e
      · have := hV v
        rw [← h, Equiv.apply_symm_apply] at this
        exact absurd (show k < Nat.card V from this) (by omega)
      · exact ⟨e, by rw [← h, Equiv.apply_symm_apply]⟩
    have hlt : ∀ e : G.edgeSet, Nat.card V ≤ φ (Sum.inr e) := by
      intro e
      by_contra hle
      obtain ⟨v, hv⟩ := fV_bij.2 ⟨_, not_le.1 hle⟩
      have hv' := congrArg Fin.val hv
      have : φ (Sum.inl v) = φ (Sum.inr e) := Fin.ext hv'
      exact Sum.inl_ne_inr (φ.injective this)
    have hsum : ∀ e : G.edgeSet,
        edgeSum (fun v => ((Equiv.ofBijective fV fV_bij) v : ℕ)) e.1 + φ (Sum.inr e) = c := by
      rintro ⟨e, he⟩
      revert he
      refine Sym2.ind (fun u v he => ?_) e
      have := hc ⟨s(u, v), he⟩ u v rfl
      simp only [edgeSum_mk, Equiv.ofBijective_apply]
      change (φ (Sum.inl u) : ℕ) + φ (Sum.inl v) + _ = c
      omega
    refine ⟨Equiv.ofBijective fV fV_bij, c + 1 - (Nat.card V + Nat.card G.edgeSet), ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_Ico]
    constructor
    · rintro ⟨e, he, rfl⟩
      have h1 : edgeSum (fun v => ((Equiv.ofBijective fV fV_bij) v : ℕ)) e +
          φ (Sum.inr ⟨e, he⟩) = c := hsum ⟨e, he⟩
      have h2 := hlt ⟨e, he⟩
      have h3 := (φ (Sum.inr ⟨e, he⟩)).isLt
      omega
    · rintro ⟨hx1, hx2⟩
      obtain ⟨e0, he0⟩ := hsurjE (Nat.card V + Nat.card G.edgeSet - 1) (by omega) (by omega)
      have hc0 := hsum e0
      obtain ⟨e, he⟩ := hsurjE (c - x) (by omega) (by omega)
      have hce := hsum e
      exact ⟨e.1, e.2, by omega⟩
  · rintro ⟨f, s, himg⟩
    have := Fintype.ofFinite G.edgeSet
    have hmem : ∀ e : G.edgeSet, s ≤ edgeSum (fun v => (f v : ℕ)) e.1 ∧
        edgeSum (fun v => (f v : ℕ)) e.1 < s + Nat.card G.edgeSet := by
      intro e
      have : edgeSum (fun v => (f v : ℕ)) e.1 ∈ Set.Ico s (s + Nat.card G.edgeSet) :=
        himg ▸ Set.mem_image_of_mem _ e.2
      exact Set.mem_Ico.1 this
    let σ : G.edgeSet → Fin (Nat.card G.edgeSet) := fun e =>
      ⟨edgeSum (fun v => (f v : ℕ)) e.1 - s, by have := hmem e; omega⟩
    have σ_surj : Function.Surjective σ := by
      intro k
      have hk' := k.isLt
      have hk : s + k.val ∈ edgeSum (fun v => (f v : ℕ)) '' G.edgeSet := by
        rw [himg]; exact Set.mem_Ico.2 ⟨by omega, by omega⟩
      obtain ⟨e, he, hek⟩ := hk
      exact ⟨⟨e, he⟩, Fin.ext (by show edgeSum (fun v => (f v : ℕ)) e - s = k.val; omega)⟩
    have σ_bij : Function.Bijective σ :=
      (Fintype.bijective_iff_surjective_and_card σ).2
        ⟨σ_surj, by rw [Fintype.card_fin, Nat.card_eq_fintype_card]⟩
    let φ : V ⊕ G.edgeSet ≃ Fin (Nat.card V + Nat.card G.edgeSet) :=
      (Equiv.sumCongr f ((Equiv.ofBijective σ σ_bij).trans Fin.revPerm)).trans finSumFinEquiv
    refine ⟨φ, fun v => ?_, s + Nat.card V + Nat.card G.edgeSet - 1, ?_⟩
    · simp only [φ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_apply_left, Fin.val_castAdd]
      exact (f v).isLt
    · rintro ⟨e, he⟩ u v huv
      have hm := hmem ⟨e, he⟩
      change e = s(u, v) at huv
      subst huv
      simp only [edgeSum_mk] at hm
      simp only [φ, σ, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        Equiv.ofBijective_apply, Fin.revPerm_apply, Fin.val_rev, edgeSum_mk]
      omega

end Lemma11

section Parity

variable {V : Type*}

/-- Weighted degree-sum formula: `∑_{uv ∈ E} (F u + F v) = ∑_v deg(v) F(v)`. -/
theorem sum_edgeSum_eq_sum_degree_mul [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : V → ℕ) :
    ∑ e ∈ G.edgeFinset, edgeSum F e = ∑ v, G.degree v * F v := by
  have h1 : ∑ d : G.Dart, edgeSum F d.edge = 2 * ∑ e ∈ G.edgeFinset, edgeSum F e := by
    rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := G.edgeFinset)
      (g := Dart.edge) (fun d _ => by rw [mem_edgeFinset]; exact d.edge_mem) (edgeSum F),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_const, smul_eq_mul, G.dart_edge_fiber_card e (mem_edgeFinset.1 he)]
  have h2 : ∑ d : G.Dart, edgeSum F d.edge = ∑ d : G.Dart, F d.fst + ∑ d : G.Dart, F d.snd := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => rfl
  have h3 : ∑ d : G.Dart, F d.snd = ∑ d : G.Dart, F d.fst :=
    Equiv.sum_comp (Function.Involutive.toPerm Dart.symm Dart.symm_involutive) (fun d => F d.fst)
  have h4 : ∑ d : G.Dart, F d.fst = ∑ v, G.degree v * F v := by
    rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
      (g := fun d : G.Dart => d.fst) (fun _ _ => Finset.mem_univ _) F]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_const, smul_eq_mul, dart_fst_fiber_card_eq_degree]
  omega

/-- A 2-regular SEMT graph has odd order. -/
theorem two_regular_semt_odd_card [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 2) (h : IsSEMT G) :
    Odd (Fintype.card V) := by
  obtain ⟨f, s, himg⟩ := (isSEMT_iff G).1 h
  have hp : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hq : Nat.card G.edgeSet = #G.edgeFinset := by
    rw [Nat.card_eq_fintype_card, edgeFinset_card]
  have hhs := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hhs
  have himgF : G.edgeFinset.image (edgeSum (fun v => (f v : ℕ))) =
      Finset.Ico s (s + #G.edgeFinset) := by
    apply Finset.coe_injective
    rw [Finset.coe_image, coe_edgeFinset, Finset.coe_Ico, himg, hq]
  have hinj : Set.InjOn (edgeSum (fun v => (f v : ℕ))) (G.edgeFinset : Set (Sym2 V)) := by
    rw [← Finset.card_image_iff, himgF, Nat.card_Ico]
    omega
  have hS : ∑ x ∈ G.edgeFinset.image (edgeSum (fun v => (f v : ℕ))), x =
      ∑ e ∈ G.edgeFinset, edgeSum (fun v => (f v : ℕ)) e := Finset.sum_image hinj
  have hW := sum_edgeSum_eq_sum_degree_mul G (fun v => (f v : ℕ))
  simp only [hreg] at hW
  rw [← Finset.mul_sum] at hW
  set p := Fintype.card V with hpdef
  have hpos : 0 < p := Fintype.card_pos
  have hqp : #G.edgeFinset = p := by omega
  rw [himgF, hqp] at hS
  have hF : ∑ v, (f v : ℕ) = ∑ i ∈ Finset.range p, i := by
    rw [Equiv.sum_comp f (fun i : Fin (Nat.card V) => (i : ℕ)),
      Fin.sum_univ_eq_sum_range (fun i => i), hp]
  have hI : ∑ x ∈ Finset.Ico s (s + p), x = p * s + ∑ i ∈ Finset.range p, i := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hG := Finset.sum_range_id_mul_two p
  have key : p * s = ∑ i ∈ Finset.range p, i := by omega
  have h2 : p * (2 * s) = p * (p - 1) := by
    calc p * (2 * s) = 2 * (p * s) := by ring
      _ = p * (p - 1) := by omega
  have h3 := Nat.eq_of_mul_eq_mul_left hpos h2
  exact ⟨s, by omega⟩

/-- `Nat.card` form of `two_regular_semt_odd_card`. -/
theorem not_isSEMT_of_two_regular_even_card [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hreg : ∀ v, Nat.card (G.neighborSet v) = 2) (heven : Even (Fintype.card V)) :
    ¬ IsSEMT G := by
  classical
  intro h
  have hodd := two_regular_semt_odd_card G (fun v => by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; exact hreg v) h
  exact (Nat.not_even_iff_odd.2 hodd) heven

end Parity

section LowerBound

theorem natCard_neighborSet_sum_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) : Nat.card ((G ⊕g H).neighborSet (Sum.inl v)) = Nat.card (G.neighborSet v) := by
  rw [neighborSet_sum_inl]
  exact Nat.card_image_of_injective Sum.inl_injective _

theorem natCard_neighborSet_sum_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) : Nat.card ((G ⊕g H).neighborSet (Sum.inr w)) = Nat.card (H.neighborSet w) := by
  rw [neighborSet_sum_inr]
  exact Nat.card_image_of_injective Sum.inr_injective _

theorem natCard_neighborSet_cycleGraph (m : ℕ) (v : Fin (m + 3)) :
    Nat.card ((cycleGraph (m + 3)).neighborSet v) = 2 := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, cycleGraph_degree_three_le]

theorem twoC4UnionCn_natCard_neighborSet (m : ℕ) (x : Fin 4 ⊕ Fin 4 ⊕ Fin (m + 3)) :
    Nat.card ((twoC4UnionCn (m + 3)).neighborSet x) = 2 := by
  rcases x with x | x | x
  · rw [twoC4UnionCn, natCard_neighborSet_sum_inl]
    exact natCard_neighborSet_cycleGraph 1 x
  · rw [twoC4UnionCn, natCard_neighborSet_sum_inr, natCard_neighborSet_sum_inl]
    exact natCard_neighborSet_cycleGraph 1 x
  · rw [twoC4UnionCn, natCard_neighborSet_sum_inr, natCard_neighborSet_sum_inr]
    exact natCard_neighborSet_cycleGraph m x

/-- For even `n ≥ 4`, `2C₄ ∪ Cₙ` is not SEMT. -/
theorem twoC4UnionCn_not_semt_even (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    ¬ IsSEMT (twoC4UnionCn n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine not_isSEMT_of_two_regular_even_card _ (twoC4UnionCn_natCard_neighborSet m) ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  obtain ⟨r, hr⟩ := he
  exact ⟨r + 4, by omega⟩

/-- For even `n ≥ 4`, `2C₄ ∪ Cₙ ∪ 0K₁` is not SEMT. -/
theorem addIsolated_zero_not_semt (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    ¬ IsSEMT (addIsolated (twoC4UnionCn n) 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine not_isSEMT_of_two_regular_even_card _ ?_ ?_
  · rintro (x | x)
    · rw [addIsolated, natCard_neighborSet_sum_inl]
      exact twoC4UnionCn_natCard_neighborSet m x
    · exact x.elim0
  · simp only [Fintype.card_sum, Fintype.card_fin]
    obtain ⟨r, hr⟩ := he
    exact ⟨r + 4, by omega⟩

theorem one_le_semd_of {V : Type*} (G : SimpleGraph V) (h0 : ¬ IsSEMT (addIsolated G 0)) :
    1 ≤ semd G := by
  apply le_sInf
  rintro k ⟨m, rfl, hm⟩
  have : m ≠ 0 := by rintro rfl; exact h0 hm
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

theorem semd_eq_one_of {V : Type*} (G : SimpleGraph V) (h0 : ¬ IsSEMT (addIsolated G 0))
    (h1 : IsSEMT (addIsolated G 1)) : semd G = 1 :=
  le_antisymm (sInf_le ⟨1, by simp, h1⟩) (one_le_semd_of G h0)

/-- `μ_s(2C₄ ∪ Cₙ) ≥ 1` for even `n ≥ 4`. -/
theorem one_le_semd_twoC4UnionCn (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    1 ≤ semd (twoC4UnionCn n) :=
  one_le_semd_of _ (addIsolated_zero_not_semt n hn he)

end LowerBound

section Cover

/-- The edges of `G` are the pairs `a i b i`, `i : I`. -/
def IsEdgeDesc {W I : Type*} (G : SimpleGraph W) (a b : I → W) : Prop :=
  ∀ x y, G.Adj x y ↔ ∃ i, (a i = x ∧ b i = y) ∨ (a i = y ∧ b i = x)

/-- SEMT from a labeling `g : W → ℕ` whose values cover `{1, …, |W|}` and whose edge sums cover
`|I|` consecutive integers starting at `s`. Bijectivity follows by counting. -/
theorem isSEMT_of_cover {W I : Type*} [Fintype W] [Fintype I] (G : SimpleGraph W) (a b : I → W)
    (hG : IsEdgeDesc G a b) (g : W → ℕ) (s : ℕ) (hs : 2 ≤ s)
    (hg : ∀ ℓ < Fintype.card W + 1, 1 ≤ ℓ → ∃ x, g x = ℓ)
    (hsum : ∀ d < s + Fintype.card I, s ≤ d → ∃ i, g (a i) + g (b i) = d) : IsSEMT G := by
  classical
  choose h hh using fun ℓ : Fin (Fintype.card W) =>
    hg (ℓ.val + 1) (by have := ℓ.isLt; omega) (by omega)
  have h_inj : Function.Injective h := fun x y hxy => Fin.ext (by
    have h1 := hh x
    have h2 := hh y
    rw [hxy] at h1
    omega)
  have h_bij : Function.Bijective h :=
    (Fintype.bijective_iff_injective_and_card h).2 ⟨h_inj, by simp⟩
  let f : W ≃ Fin (Nat.card W) :=
    (Equiv.ofBijective h h_bij).symm.trans (finCongr Nat.card_eq_fintype_card.symm)
  have hf : ∀ x, (f x : ℕ) + 1 = g x := by
    intro x
    have := hh ((Equiv.ofBijective h h_bij).symm x)
    rw [show h ((Equiv.ofBijective h h_bij).symm x) = x from
      (Equiv.ofBijective h h_bij).apply_symm_apply x] at this
    simp [f, this]
  choose k hk using fun t : Fin (Fintype.card I) =>
    hsum (s + t.val) (by have := t.isLt; omega) (by omega)
  have k_inj : Function.Injective k := fun x y hxy => Fin.ext (by
    have h1 := hk x
    have h2 := hk y
    rw [hxy] at h1
    omega)
  have k_bij : Function.Bijective k :=
    (Fintype.bijective_iff_injective_and_card k).2 ⟨k_inj, by simp⟩
  have hS : ∀ i, g (a i) + g (b i) = s + ((Equiv.ofBijective k k_bij).symm i : ℕ) := by
    intro i
    have := hk ((Equiv.ofBijective k k_bij).symm i)
    rwa [show k ((Equiv.ofBijective k k_bij).symm i) = i from
      (Equiv.ofBijective k k_bij).apply_symm_apply i] at this
  have hS_inj : ∀ i j, g (a i) + g (b i) = g (a j) + g (b j) → i = j := by
    intro i j hij
    rw [hS i, hS j] at hij
    exact (Equiv.ofBijective k k_bij).symm.injective (Fin.ext (by omega))
  have hE : ∀ e : Sym2 W, e ∈ G.edgeSet ↔ ∃ i, s(a i, b i) = e := by
    intro e
    refine Sym2.ind (fun x y => ?_) e
    rw [mem_edgeSet, hG x y]
    simp only [Sym2.eq_iff]
  have hcardE : Nat.card G.edgeSet = Fintype.card I := by
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_eq_of_bijective
      (fun i => (⟨s(a i, b i), (hE _).2 ⟨i, rfl⟩⟩ : G.edgeSet)) ⟨?_, ?_⟩).symm
    · intro i j hij
      apply hS_inj
      have := congrArg (fun e : G.edgeSet => edgeSum g e.1) hij
      simpa using this
    · rintro ⟨e, he⟩
      obtain ⟨i, rfl⟩ := (hE e).1 he
      exact ⟨i, rfl⟩
  rw [isSEMT_iff]
  refine ⟨f, s - 2, ?_⟩
  ext t
  simp only [Set.mem_image, Set.mem_Ico, hcardE]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨i, rfl⟩ := (hE e).1 he
    have := hS i
    have := hf (a i)
    have := hf (b i)
    have := ((Equiv.ofBijective k k_bij).symm i).isLt
    simp only [edgeSum_mk]
    omega
  · rintro ⟨ht1, ht2⟩
    obtain ⟨i, hi⟩ := hsum (t + 2) (by omega) (by omega)
    refine ⟨s(a i, b i), (hE _).2 ⟨i, rfl⟩, ?_⟩
    have := hf (a i)
    have := hf (b i)
    simp only [edgeSum_mk]
    omega

/-- Successor on `Fin m` (mod `m`). -/
def finSucc {m : ℕ} (x : Fin m) : Fin m :=
  ⟨(x.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

theorem finSucc_val {m : ℕ} (x : Fin m) :
    (finSucc x).val = if x.val + 1 < m then x.val + 1 else 0 := by
  have := x.isLt
  show (x.val + 1) % m = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show x.val + 1 = m by omega, Nat.mod_self]

theorem fin_sub_val {m : ℕ} (u v : Fin m) :
    (u - v).val = if v.val ≤ u.val then u.val - v.val else m + u.val - v.val := by
  split_ifs with h
  · exact Fin.coe_sub_iff_le.2 (Fin.le_iff_val_le_val.2 h)
  · exact Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 (by omega))

theorem cycleGraph_adj_iff_finSucc {m : ℕ} (hm : 2 ≤ m) (u v : Fin m) :
    (cycleGraph m).Adj u v ↔ finSucc u = v ∨ finSucc v = u := by
  have hu := u.isLt
  have hv := v.isLt
  rw [cycleGraph_adj', fin_sub_val, fin_sub_val]
  simp only [Fin.ext_iff, finSucc_val]
  constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

/-- Edge index: the vertex `i` of `2C₄ ∪ Cₙ` and its successor on its cycle. -/
def cyc (n : ℕ) : Fin 4 ⊕ Fin 4 ⊕ Fin n → Fin 4 ⊕ Fin 4 ⊕ Fin n :=
  Sum.map finSucc (Sum.map finSucc finSucc)

theorem addIsolated_twoC4UnionCn_desc (n k : ℕ) (hn : 2 ≤ n) :
    IsEdgeDesc (addIsolated (twoC4UnionCn n) k) Sum.inl (fun i => Sum.inl (cyc n i)) := by
  have h4 := cycleGraph_adj_iff_finSucc (m := 4) (by norm_num)
  have hn' := cycleGraph_adj_iff_finSucc hn
  unfold IsEdgeDesc
  rintro ((x | x | x) | x) ((y | y | y) | y) <;>
    simp [addIsolated, twoC4UnionCn, cyc, h4, hn', exists_or]

theorem finSucc_fin4 :
    finSucc (0 : Fin 4) = 1 ∧ finSucc (1 : Fin 4) = 2 ∧ finSucc (2 : Fin 4) = 3 ∧
      finSucc (3 : Fin 4) = 0 := by
  decide

end Cover

section Grid

/-- Row labels `ρ₀ = 3`, `ρ_j = j + 5`. -/
def rho (j : ℕ) : ℕ := if j = 0 then 3 else j + 5

/-- `j + 1 (mod K)`. -/
def nextIdx {K : ℕ} (j : Fin K) : Fin K :=
  ⟨if j.val + 1 < K then j.val + 1 else 0, by have := j.isLt; split_ifs <;> omega⟩

/-- Condition (C): `γ` covers `{5, …, K + 5} \ {K/2 + 3}`. -/
def GridC (K : ℕ) (γ : Fin K → ℕ) : Prop :=
  ∀ c < K + 6, 5 ≤ c → c ≠ K / 2 + 3 → ∃ j : Fin K, γ j = c

/-- Condition (D): the diagonals `ρ_j + γ_j` and `ρ_j + γ_{j+1}` cover `{10, …, 2K + 9}`. -/
def GridD (K : ℕ) (γ : Fin K → ℕ) : Prop :=
  ∀ d < 2 * K + 10, 10 ≤ d → ∃ j : Fin K, rho j + γ j = d ∨ rho j + γ (nextIdx j) = d

/-- The grid labeling of `2C₄ ∪ C_{2K} ∪ K₁` (labels `1, …, 2K + 9`). Vertex `w_{2j}` gets
`γ_j + K + 4` and `w_{2j+1}` gets `ρ_j`. -/
def gridLabel (K : ℕ) (γ : Fin K → ℕ) : (Fin 4 ⊕ Fin 4 ⊕ Fin (2 * K)) ⊕ Fin 1 → ℕ
  | .inl (.inl i) => ![1, K + 5, 2, K + 7] i
  | .inl (.inr (.inl i)) => ![4, K + 6, 5, K + 8] i
  | .inl (.inr (.inr i)) =>
      if i.val % 2 = 0 then γ ⟨i.val / 2, by have := i.isLt; omega⟩ + K + 4 else rho (i.val / 2)
  | .inr _ => K / 2 + K + 7

theorem gridLabel_even (K : ℕ) (γ : Fin K → ℕ) (j : Fin K) (h : 2 * j.val < 2 * K) :
    gridLabel K γ (.inl (.inr (.inr ⟨2 * j.val, h⟩))) = γ j + K + 4 := by
  have e : ∀ h' : 2 * j.val / 2 < K, γ ⟨2 * j.val / 2, h'⟩ = γ j := fun h' =>
    congrArg γ (Fin.ext (by show 2 * j.val / 2 = j.val; omega))
  simp only [gridLabel]
  rw [if_pos (by omega), e]

theorem gridLabel_odd (K : ℕ) (γ : Fin K → ℕ) (j : ℕ) (h : 2 * j + 1 < 2 * K) :
    gridLabel K γ (.inl (.inr (.inr ⟨2 * j + 1, h⟩))) = rho j := by
  simp only [gridLabel]
  rw [if_neg (by omega)]
  congr 1
  omega

theorem finSucc_even (K j : ℕ) (h : 2 * j < 2 * K) (h' : 2 * j + 1 < 2 * K) :
    finSucc (⟨2 * j, h⟩ : Fin (2 * K)) = ⟨2 * j + 1, h'⟩ := by
  apply Fin.ext
  rw [finSucc_val]
  show (if 2 * j + 1 < 2 * K then 2 * j + 1 else 0) = 2 * j + 1
  rw [if_pos h']

theorem finSucc_odd (K : ℕ) (j : Fin K) (h : 2 * j.val + 1 < 2 * K)
    (h' : 2 * (nextIdx j).val < 2 * K) :
    finSucc (⟨2 * j.val + 1, h⟩ : Fin (2 * K)) = ⟨2 * (nextIdx j).val, h'⟩ := by
  apply Fin.ext
  rw [finSucc_val]
  simp only [nextIdx]
  split_ifs <;> omega

/-- Grid reduction: conditions (C) and (D) give a SEMT labeling of `2C₄ ∪ C_{2K} ∪ K₁`. -/
theorem grid_semt_of_valid (K : ℕ) (hK : 1 ≤ K) (γ : Fin K → ℕ) (hC : GridC K γ)
    (hD : GridD K γ) : IsSEMT (addIsolated (twoC4UnionCn (2 * K)) 1) := by
  refine isSEMT_of_cover _ Sum.inl (fun i => Sum.inl (cyc (2 * K) i))
    (addIsolated_twoC4UnionCn_desc _ _ (by omega)) (gridLabel K γ) (K + 6) (by omega) ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin]
    intro ℓ hℓ h1
    rcases (by omega : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5 ∨ (6 ≤ ℓ ∧ ℓ ≤ K + 4) ∨
        ℓ = K + 5 ∨ ℓ = K + 6 ∨ ℓ = K + 7 ∨ ℓ = K + 8 ∨ K + 9 ≤ ℓ) with
      h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨.inl (.inl 0), by simp [gridLabel]; omega⟩
    · exact ⟨.inl (.inl 2), by simp [gridLabel]; omega⟩
    · refine ⟨.inl (.inr (.inr ⟨2 * 0 + 1, by omega⟩)), ?_⟩
      rw [gridLabel_odd]
      simp [rho, h]
    · exact ⟨.inl (.inr (.inl 0)), by simp [gridLabel]; omega⟩
    · exact ⟨.inl (.inr (.inl 2)), by simp [gridLabel]; omega⟩
    · refine ⟨.inl (.inr (.inr ⟨2 * (ℓ - 5) + 1, by omega⟩)), ?_⟩
      rw [gridLabel_odd]
      simp only [rho]
      split_ifs <;> omega
    · exact ⟨.inl (.inl 1), by simp [gridLabel]; omega⟩
    · exact ⟨.inl (.inr (.inl 1)), by simp [gridLabel]; omega⟩
    · exact ⟨.inl (.inl 3), by simp [gridLabel]; omega⟩
    · exact ⟨.inl (.inr (.inl 3)), by simp [gridLabel]; omega⟩
    · by_cases hX : ℓ - (K + 4) = K / 2 + 3
      · exact ⟨.inr 0, by simp only [gridLabel]; omega⟩
      · obtain ⟨j, hj⟩ := hC (ℓ - (K + 4)) (by omega) (by omega) hX
        have := j.isLt
        refine ⟨.inl (.inr (.inr ⟨2 * j.val, by omega⟩)), ?_⟩
        rw [gridLabel_even]
        omega
  · simp only [Fintype.card_sum, Fintype.card_fin]
    intro d hd1 hd2
    rcases (by omega : d = K + 6 ∨ d = K + 7 ∨ d = K + 8 ∨ d = K + 9 ∨ d = K + 10 ∨
        d = K + 11 ∨ d = K + 12 ∨ d = K + 13 ∨ K + 14 ≤ d) with
      h | h | h | h | h | h | h | h | h
    · exact ⟨.inl 0, by simp [cyc, gridLabel, finSucc_fin4]; omega⟩
    · exact ⟨.inl 1, by simp [cyc, gridLabel, finSucc_fin4]; omega⟩
    · exact ⟨.inl 3, by simp [cyc, gridLabel, finSucc_fin4]; omega⟩
    · exact ⟨.inl 2, by simp [cyc, gridLabel, finSucc_fin4]; omega⟩
    · exact ⟨.inr (.inl 0), by simp [cyc, gridLabel, finSucc_fin4]; omega⟩
    · exact ⟨.inr (.inl 1), by simp [cyc, gridLabel, finSucc_fin4]; omega⟩
    · exact ⟨.inr (.inl 3), by simp [cyc, gridLabel, finSucc_fin4]; omega⟩
    · exact ⟨.inr (.inl 2), by simp [cyc, gridLabel, finSucc_fin4]; omega⟩
    · obtain ⟨j, hj | hj⟩ := hD (d - (K + 4)) (by omega) (by omega)
      · have := j.isLt
        refine ⟨.inr (.inr ⟨2 * j.val, by omega⟩), ?_⟩
        simp only [cyc, Sum.map_inr]
        rw [finSucc_even K j.val _ (by omega), gridLabel_even, gridLabel_odd]
        omega
      · have := j.isLt
        have := (nextIdx j).isLt
        refine ⟨.inr (.inr ⟨2 * j.val + 1, by omega⟩), ?_⟩
        simp only [cyc, Sum.map_inr]
        rw [finSucc_odd K j _ (by omega), gridLabel_odd, gridLabel_even]
        omega

end Grid

section Families

/-- Family Z, `n = 16R + 32`, `K = 8R + 16`. -/
def gammaZ (R j : ℕ) : ℕ :=
  if j = 0 then 7 else if j = 1 then 8 else if j = 2 then 6
  else if j < 4 * R + 3 then
    (if (j - 3) % 4 = 3 then 4 * ((j - 3) / 4) + 5 else 4 * ((j - 3) / 4) + 10 + (j - 3) % 4)
  else if j = 4 * R + 3 then 4 * R + 12
  else if j = 4 * R + 4 then 4 * R + 9
  else if j = 4 * R + 5 then 4 * R + 14
  else if j = 4 * R + 6 then 4 * R + 5
  else if j = 4 * R + 7 then 4 * R + 10
  else if j = 4 * R + 8 then 4 * R + 13
  else j + 6

/-- Family F, `n = 16R + 36`, `K = 8R + 18`. -/
def gammaF (R j : ℕ) : ℕ :=
  if j < 4 * R + 4 then
    (if j % 4 = 3 then (if j = 3 then 5 else 4 * (j / 4) + 2) else 4 * (j / 4) + 7 + j % 4)
  else if j = 4 * R + 4 then 4 * R + 13
  else if j = 4 * R + 5 then 4 * R + 10
  else if j = 4 * R + 6 then 4 * R + 15
  else if j = 4 * R + 7 then 4 * R + 6
  else if j = 4 * R + 8 then 4 * R + 11
  else if j = 4 * R + 9 then 4 * R + 14
  else j + 6

theorem rho_spec (j : ℕ) : (j = 0 → rho j = 3) ∧ (j ≠ 0 → rho j = j + 5) := by
  unfold rho
  split_ifs <;> omega

theorem gammaZ_spec (R j : ℕ) :
    (j = 0 → gammaZ R j = 7) ∧ (j = 1 → gammaZ R j = 8) ∧ (j = 2 → gammaZ R j = 6) ∧
    (3 ≤ j ∧ j < 4 * R + 3 ∧ (j - 3) % 4 = 3 → gammaZ R j = 4 * ((j - 3) / 4) + 5) ∧
    (3 ≤ j ∧ j < 4 * R + 3 ∧ (j - 3) % 4 ≠ 3 →
      gammaZ R j = 4 * ((j - 3) / 4) + 10 + (j - 3) % 4) ∧
    (j = 4 * R + 3 → gammaZ R j = 4 * R + 12) ∧ (j = 4 * R + 4 → gammaZ R j = 4 * R + 9) ∧
    (j = 4 * R + 5 → gammaZ R j = 4 * R + 14) ∧ (j = 4 * R + 6 → gammaZ R j = 4 * R + 5) ∧
    (j = 4 * R + 7 → gammaZ R j = 4 * R + 10) ∧ (j = 4 * R + 8 → gammaZ R j = 4 * R + 13) ∧
    (4 * R + 9 ≤ j → gammaZ R j = j + 6) := by
  generalize hv : gammaZ R j = v
  unfold gammaZ at hv
  split_ifs at hv <;> omega

theorem gammaF_spec (R j : ℕ) :
    (j = 3 → gammaF R j = 5) ∧
    (j < 4 * R + 4 ∧ j % 4 = 3 ∧ j ≠ 3 → gammaF R j = 4 * (j / 4) + 2) ∧
    (j < 4 * R + 4 ∧ j % 4 ≠ 3 → gammaF R j = 4 * (j / 4) + 7 + j % 4) ∧
    (j = 4 * R + 4 → gammaF R j = 4 * R + 13) ∧ (j = 4 * R + 5 → gammaF R j = 4 * R + 10) ∧
    (j = 4 * R + 6 → gammaF R j = 4 * R + 15) ∧ (j = 4 * R + 7 → gammaF R j = 4 * R + 6) ∧
    (j = 4 * R + 8 → gammaF R j = 4 * R + 11) ∧ (j = 4 * R + 9 → gammaF R j = 4 * R + 14) ∧
    (4 * R + 10 ≤ j → gammaF R j = j + 6) := by
  generalize hv : gammaF R j = v
  unfold gammaF at hv
  split_ifs at hv <;> omega

theorem gridC_of {K : ℕ} (γ : ℕ → ℕ) (j : ℕ) (hj : j < K) {c : ℕ} (h : γ j = c) :
    ∃ j' : Fin K, γ j'.val = c :=
  ⟨⟨j, hj⟩, h⟩

theorem gridD_left {K : ℕ} (γ : ℕ → ℕ) (j : ℕ) (hj : j < K) {d : ℕ} (h : rho j + γ j = d) :
    ∃ j' : Fin K, rho j' + γ j'.val = d ∨ rho j' + γ (nextIdx j').val = d :=
  ⟨⟨j, hj⟩, Or.inl h⟩

theorem gridD_right {K : ℕ} (γ : ℕ → ℕ) (j : ℕ) (hj : j + 1 < K) {d : ℕ}
    (h : rho j + γ (j + 1) = d) :
    ∃ j' : Fin K, rho j' + γ j'.val = d ∨ rho j' + γ (nextIdx j').val = d := by
  refine ⟨⟨j, by omega⟩, Or.inr ?_⟩
  have e : (nextIdx (⟨j, by omega⟩ : Fin K)).val = j + 1 := if_pos hj
  rw [e]
  exact h

theorem gridD_wrap {K : ℕ} (γ : ℕ → ℕ) (hK : 0 < K) {d : ℕ} (h : rho (K - 1) + γ 0 = d) :
    ∃ j' : Fin K, rho j' + γ j'.val = d ∨ rho j' + γ (nextIdx j').val = d := by
  refine ⟨⟨K - 1, by omega⟩, Or.inr ?_⟩
  have e : (nextIdx (⟨K - 1, by omega⟩ : Fin K)).val = 0 :=
    if_neg (show ¬ (K - 1 + 1 < K) by omega)
  rw [e]
  exact h

theorem gridC_Z (R : ℕ) : GridC (8 * R + 16) (fun j => gammaZ R j.val) := by
  intro c hc2 hc1 hc3
  rcases (by omega : c = 6 ∨ c = 7 ∨ c = 8 ∨ (c ≤ 4 * R + 5 ∧ c % 4 = 1) ∨
      (10 ≤ c ∧ c ≤ 4 * R + 8 ∧ c % 4 ≠ 1) ∨ c = 4 * R + 9 ∨ c = 4 * R + 10 ∨
      c = 4 * R + 12 ∨ c = 4 * R + 13 ∨ c = 4 * R + 14 ∨ 4 * R + 15 ≤ c) with
    h | h | h | h | h | h | h | h | h | h | h
  · exact gridC_of (gammaZ R) (2) (by omega) (by
      have := gammaZ_spec R (2)
      omega)
  · exact gridC_of (gammaZ R) (0) (by omega) (by
      have := gammaZ_spec R (0)
      omega)
  · exact gridC_of (gammaZ R) (1) (by omega) (by
      have := gammaZ_spec R (1)
      omega)
  · exact gridC_of (gammaZ R) (6 + 4 * ((c - 5) / 4)) (by omega) (by
      have := gammaZ_spec R (6 + 4 * ((c - 5) / 4))
      omega)
  · exact gridC_of (gammaZ R) (c - 7) (by omega) (by
      have := gammaZ_spec R (c - 7)
      omega)
  · exact gridC_of (gammaZ R) (4 * R + 4) (by omega) (by
      have := gammaZ_spec R (4 * R + 4)
      omega)
  · exact gridC_of (gammaZ R) (4 * R + 7) (by omega) (by
      have := gammaZ_spec R (4 * R + 7)
      omega)
  · exact gridC_of (gammaZ R) (4 * R + 3) (by omega) (by
      have := gammaZ_spec R (4 * R + 3)
      omega)
  · exact gridC_of (gammaZ R) (4 * R + 8) (by omega) (by
      have := gammaZ_spec R (4 * R + 8)
      omega)
  · exact gridC_of (gammaZ R) (4 * R + 5) (by omega) (by
      have := gammaZ_spec R (4 * R + 5)
      omega)
  · exact gridC_of (gammaZ R) (c - 6) (by omega) (by
      have := gammaZ_spec R (c - 6)
      omega)

theorem gridD_Z (R : ℕ) : GridD (8 * R + 16) (fun j => gammaZ R j.val) := by
  intro d hd2 hd1
  rcases (by omega : d ≤ 14 ∨ (15 ≤ d ∧ d ≤ 8 * R + 14) ∨ (8 * R + 15 ≤ d ∧ d ≤ 8 * R + 28) ∨
      8 * R + 29 ≤ d) with h | h | h | h
  · interval_cases d
    · exact gridD_left (gammaZ R) (0) (by omega) (by
        have := gammaZ_spec R (0)
        have := rho_spec (0)
        omega)
    · exact gridD_right (gammaZ R) (0) (by omega) (by
        have := gammaZ_spec R (0 + 1)
        have := rho_spec (0)
        omega)
    · exact gridD_right (gammaZ R) (1) (by omega) (by
        have := gammaZ_spec R (1 + 1)
        have := rho_spec (1)
        omega)
    · exact gridD_left (gammaZ R) (2) (by omega) (by
        have := gammaZ_spec R (2)
        have := rho_spec (2)
        omega)
    · exact gridD_left (gammaZ R) (1) (by omega) (by
        have := gammaZ_spec R (1)
        have := rho_spec (1)
        omega)
  · obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 8 ∧ d = 8 * t + 15 + r :=
      ⟨(d - 15) / 8, (d - 15) % 8, by omega, by omega⟩
    have ht : t < R := by omega
    interval_cases r
    · exact gridD_right (gammaZ R) (5 + 4 * t) (by omega) (by
        have := gammaZ_spec R (5 + 4 * t + 1)
        have := rho_spec (5 + 4 * t)
        omega)
    · exact gridD_left (gammaZ R) (6 + 4 * t) (by omega) (by
        have := gammaZ_spec R (6 + 4 * t)
        have := rho_spec (6 + 4 * t)
        omega)
    · exact gridD_right (gammaZ R) (2 + 4 * t) (by omega) (by
        have := gammaZ_spec R (2 + 4 * t + 1)
        have := rho_spec (2 + 4 * t)
        omega)
    · exact gridD_left (gammaZ R) (3 + 4 * t) (by omega) (by
        have := gammaZ_spec R (3 + 4 * t)
        have := rho_spec (3 + 4 * t)
        omega)
    · exact gridD_right (gammaZ R) (3 + 4 * t) (by omega) (by
        have := gammaZ_spec R (3 + 4 * t + 1)
        have := rho_spec (3 + 4 * t)
        omega)
    · exact gridD_left (gammaZ R) (4 + 4 * t) (by omega) (by
        have := gammaZ_spec R (4 + 4 * t)
        have := rho_spec (4 + 4 * t)
        omega)
    · exact gridD_right (gammaZ R) (4 + 4 * t) (by omega) (by
        have := gammaZ_spec R (4 + 4 * t + 1)
        have := rho_spec (4 + 4 * t)
        omega)
    · exact gridD_left (gammaZ R) (5 + 4 * t) (by omega) (by
        have := gammaZ_spec R (5 + 4 * t)
        have := rho_spec (5 + 4 * t)
        omega)
  · obtain ⟨k, hk1, hk2, rfl⟩ : ∃ k, 15 ≤ k ∧ k ≤ 28 ∧ d = 8 * R + k :=
      ⟨d - 8 * R, by omega, by omega, by omega⟩
    interval_cases k
    · exact gridD_right (gammaZ R) (4 * R + 5) (by omega) (by
        have := gammaZ_spec R (4 * R + 5 + 1)
        have := rho_spec (4 * R + 5)
        omega)
    · exact gridD_left (gammaZ R) (4 * R + 6) (by omega) (by
        have := gammaZ_spec R (4 * R + 6)
        have := rho_spec (4 * R + 6)
        omega)
    · exact gridD_right (gammaZ R) (4 * R + 3) (by omega) (by
        have := gammaZ_spec R (4 * R + 3 + 1)
        have := rho_spec (4 * R + 3)
        omega)
    · exact gridD_left (gammaZ R) (4 * R + 4) (by omega) (by
        have := gammaZ_spec R (4 * R + 4)
        have := rho_spec (4 * R + 4)
        omega)
    · exact gridD_right (gammaZ R) (4 * R + 2) (by omega) (by
        have := gammaZ_spec R (4 * R + 2 + 1)
        have := rho_spec (4 * R + 2)
        omega)
    · exact gridD_left (gammaZ R) (4 * R + 3) (by omega) (by
        have := gammaZ_spec R (4 * R + 3)
        have := rho_spec (4 * R + 3)
        omega)
    · exact gridD_right (gammaZ R) (4 * R + 6) (by omega) (by
        have := gammaZ_spec R (4 * R + 6 + 1)
        have := rho_spec (4 * R + 6)
        omega)
    · exact gridD_left (gammaZ R) (4 * R + 7) (by omega) (by
        have := gammaZ_spec R (4 * R + 7)
        have := rho_spec (4 * R + 7)
        omega)
    · exact gridD_right (gammaZ R) (4 * R + 4) (by omega) (by
        have := gammaZ_spec R (4 * R + 4 + 1)
        have := rho_spec (4 * R + 4)
        omega)
    · exact gridD_left (gammaZ R) (4 * R + 5) (by omega) (by
        have := gammaZ_spec R (4 * R + 5)
        have := rho_spec (4 * R + 5)
        omega)
    · exact gridD_right (gammaZ R) (4 * R + 7) (by omega) (by
        have := gammaZ_spec R (4 * R + 7 + 1)
        have := rho_spec (4 * R + 7)
        omega)
    · exact gridD_left (gammaZ R) (4 * R + 8) (by omega) (by
        have := gammaZ_spec R (4 * R + 8)
        have := rho_spec (4 * R + 8)
        omega)
    · exact gridD_wrap (K := 8 * R + 16) (gammaZ R) (by omega) (by
        have := gammaZ_spec R 0
        have := rho_spec (8 * R + 16 - 1)
        omega)
    · exact gridD_right (gammaZ R) (4 * R + 8) (by omega) (by
        have := gammaZ_spec R (4 * R + 8 + 1)
        have := rho_spec (4 * R + 8)
        omega)
  · rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact gridD_right (gammaZ R) (4 * R + 9 + (d - 8 * R - 30) / 2) (by omega) (by
        have := gammaZ_spec R (4 * R + 9 + (d - 8 * R - 30) / 2 + 1)
        have := rho_spec (4 * R + 9 + (d - 8 * R - 30) / 2)
        omega)
    · exact gridD_left (gammaZ R) (4 * R + 9 + (d - 8 * R - 29) / 2) (by omega) (by
        have := gammaZ_spec R (4 * R + 9 + (d - 8 * R - 29) / 2)
        have := rho_spec (4 * R + 9 + (d - 8 * R - 29) / 2)
        omega)

theorem gridC_F (R : ℕ) : GridC (8 * R + 18) (fun j => gammaF R j.val) := by
  intro c hc2 hc1 hc3
  rcases (by omega : c = 5 ∨ (7 ≤ c ∧ c ≤ 4 * R + 9 ∧ c % 4 ≠ 2) ∨
      (c % 4 = 2 ∧ 6 ≤ c ∧ c ≤ 4 * R + 2) ∨ c = 4 * R + 6 ∨ c = 4 * R + 10 ∨
      c = 4 * R + 11 ∨ c = 4 * R + 13 ∨ c = 4 * R + 14 ∨ c = 4 * R + 15 ∨ 4 * R + 16 ≤ c) with
    h | h | h | h | h | h | h | h | h | h
  · exact gridC_of (gammaF R) (3) (by omega) (by
      have := gammaF_spec R (3)
      omega)
  · exact gridC_of (gammaF R) (c - 7) (by omega) (by
      have := gammaF_spec R (c - 7)
      omega)
  · exact gridC_of (gammaF R) (c + 1) (by omega) (by
      have := gammaF_spec R (c + 1)
      omega)
  · exact gridC_of (gammaF R) (4 * R + 7) (by omega) (by
      have := gammaF_spec R (4 * R + 7)
      omega)
  · exact gridC_of (gammaF R) (4 * R + 5) (by omega) (by
      have := gammaF_spec R (4 * R + 5)
      omega)
  · exact gridC_of (gammaF R) (4 * R + 8) (by omega) (by
      have := gammaF_spec R (4 * R + 8)
      omega)
  · exact gridC_of (gammaF R) (4 * R + 4) (by omega) (by
      have := gammaF_spec R (4 * R + 4)
      omega)
  · exact gridC_of (gammaF R) (4 * R + 9) (by omega) (by
      have := gammaF_spec R (4 * R + 9)
      omega)
  · exact gridC_of (gammaF R) (4 * R + 6) (by omega) (by
      have := gammaF_spec R (4 * R + 6)
      omega)
  · exact gridC_of (gammaF R) (c - 6) (by omega) (by
      have := gammaF_spec R (c - 6)
      omega)

theorem gridD_F (R : ℕ) : GridD (8 * R + 18) (fun j => gammaF R j.val) := by
  intro d hd2 hd1
  rcases (by omega : d ≤ 16 ∨ (17 ≤ d ∧ d ≤ 8 * R + 16) ∨ (8 * R + 17 ≤ d ∧ d ≤ 8 * R + 30) ∨
      8 * R + 31 ≤ d) with h | h | h | h
  · interval_cases d
    · exact gridD_left (gammaF R) (0) (by omega) (by
        have := gammaF_spec R (0)
        have := rho_spec (0)
        omega)
    · exact gridD_right (gammaF R) (0) (by omega) (by
        have := gammaF_spec R (0 + 1)
        have := rho_spec (0)
        omega)
    · exact gridD_right (gammaF R) (2) (by omega) (by
        have := gammaF_spec R (2 + 1)
        have := rho_spec (2)
        omega)
    · exact gridD_left (gammaF R) (3) (by omega) (by
        have := gammaF_spec R (3)
        have := rho_spec (3)
        omega)
    · exact gridD_left (gammaF R) (1) (by omega) (by
        have := gammaF_spec R (1)
        have := rho_spec (1)
        omega)
    · exact gridD_right (gammaF R) (1) (by omega) (by
        have := gammaF_spec R (1 + 1)
        have := rho_spec (1)
        omega)
    · exact gridD_left (gammaF R) (2) (by omega) (by
        have := gammaF_spec R (2)
        have := rho_spec (2)
        omega)
  · obtain ⟨t, r, hr, ht1, rfl⟩ : ∃ t r, r < 8 ∧ 1 ≤ t ∧ d = 8 * t + 9 + r :=
      ⟨(d - 9) / 8, (d - 9) % 8, by omega, by omega, by omega⟩
    have ht : t ≤ R := by omega
    interval_cases r
    · exact gridD_right (gammaF R) (4 * t + 2) (by omega) (by
        have := gammaF_spec R (4 * t + 2 + 1)
        have := rho_spec (4 * t + 2)
        omega)
    · exact gridD_left (gammaF R) (4 * t + 3) (by omega) (by
        have := gammaF_spec R (4 * t + 3)
        have := rho_spec (4 * t + 3)
        omega)
    · exact gridD_right (gammaF R) (4 * t - 1) (by omega) (by
        have := gammaF_spec R (4 * t - 1 + 1)
        have := rho_spec (4 * t - 1)
        omega)
    · exact gridD_left (gammaF R) (4 * t) (by omega) (by
        have := gammaF_spec R (4 * t)
        have := rho_spec (4 * t)
        omega)
    · exact gridD_right (gammaF R) (4 * t) (by omega) (by
        have := gammaF_spec R (4 * t + 1)
        have := rho_spec (4 * t)
        omega)
    · exact gridD_left (gammaF R) (4 * t + 1) (by omega) (by
        have := gammaF_spec R (4 * t + 1)
        have := rho_spec (4 * t + 1)
        omega)
    · exact gridD_right (gammaF R) (4 * t + 1) (by omega) (by
        have := gammaF_spec R (4 * t + 1 + 1)
        have := rho_spec (4 * t + 1)
        omega)
    · exact gridD_left (gammaF R) (4 * t + 2) (by omega) (by
        have := gammaF_spec R (4 * t + 2)
        have := rho_spec (4 * t + 2)
        omega)
  · obtain ⟨k, hk1, hk2, rfl⟩ : ∃ k, 17 ≤ k ∧ k ≤ 30 ∧ d = 8 * R + k :=
      ⟨d - 8 * R, by omega, by omega, by omega⟩
    interval_cases k
    · exact gridD_right (gammaF R) (4 * R + 6) (by omega) (by
        have := gammaF_spec R (4 * R + 6 + 1)
        have := rho_spec (4 * R + 6)
        omega)
    · exact gridD_left (gammaF R) (4 * R + 7) (by omega) (by
        have := gammaF_spec R (4 * R + 7)
        have := rho_spec (4 * R + 7)
        omega)
    · exact gridD_right (gammaF R) (4 * R + 4) (by omega) (by
        have := gammaF_spec R (4 * R + 4 + 1)
        have := rho_spec (4 * R + 4)
        omega)
    · exact gridD_left (gammaF R) (4 * R + 5) (by omega) (by
        have := gammaF_spec R (4 * R + 5)
        have := rho_spec (4 * R + 5)
        omega)
    · exact gridD_right (gammaF R) (4 * R + 3) (by omega) (by
        have := gammaF_spec R (4 * R + 3 + 1)
        have := rho_spec (4 * R + 3)
        omega)
    · exact gridD_left (gammaF R) (4 * R + 4) (by omega) (by
        have := gammaF_spec R (4 * R + 4)
        have := rho_spec (4 * R + 4)
        omega)
    · exact gridD_right (gammaF R) (4 * R + 7) (by omega) (by
        have := gammaF_spec R (4 * R + 7 + 1)
        have := rho_spec (4 * R + 7)
        omega)
    · exact gridD_left (gammaF R) (4 * R + 8) (by omega) (by
        have := gammaF_spec R (4 * R + 8)
        have := rho_spec (4 * R + 8)
        omega)
    · exact gridD_right (gammaF R) (4 * R + 5) (by omega) (by
        have := gammaF_spec R (4 * R + 5 + 1)
        have := rho_spec (4 * R + 5)
        omega)
    · exact gridD_left (gammaF R) (4 * R + 6) (by omega) (by
        have := gammaF_spec R (4 * R + 6)
        have := rho_spec (4 * R + 6)
        omega)
    · exact gridD_right (gammaF R) (4 * R + 8) (by omega) (by
        have := gammaF_spec R (4 * R + 8 + 1)
        have := rho_spec (4 * R + 8)
        omega)
    · exact gridD_left (gammaF R) (4 * R + 9) (by omega) (by
        have := gammaF_spec R (4 * R + 9)
        have := rho_spec (4 * R + 9)
        omega)
    · exact gridD_wrap (K := 8 * R + 18) (gammaF R) (by omega) (by
        have := gammaF_spec R 0
        have := rho_spec (8 * R + 18 - 1)
        omega)
    · exact gridD_right (gammaF R) (4 * R + 9) (by omega) (by
        have := gammaF_spec R (4 * R + 9 + 1)
        have := rho_spec (4 * R + 9)
        omega)
  · rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact gridD_right (gammaF R) (4 * R + 10 + (d - 8 * R - 32) / 2) (by omega) (by
        have := gammaF_spec R (4 * R + 10 + (d - 8 * R - 32) / 2 + 1)
        have := rho_spec (4 * R + 10 + (d - 8 * R - 32) / 2)
        omega)
    · exact gridD_left (gammaF R) (4 * R + 10 + (d - 8 * R - 31) / 2) (by omega) (by
        have := gammaF_spec R (4 * R + 10 + (d - 8 * R - 31) / 2)
        have := rho_spec (4 * R + 10 + (d - 8 * R - 31) / 2)
        omega)

/-- Family Z: `2C₄ ∪ C_{16R+32} ∪ K₁` is SEMT. -/
theorem familyZ_semt (R : ℕ) : IsSEMT (addIsolated (twoC4UnionCn (16 * R + 32)) 1) := by
  have := grid_semt_of_valid (8 * R + 16) (by omega) _ (gridC_Z R) (gridD_Z R)
  rwa [show 2 * (8 * R + 16) = 16 * R + 32 by ring] at this

/-- Family F: `2C₄ ∪ C_{16R+36} ∪ K₁` is SEMT. -/
theorem familyF_semt (R : ℕ) : IsSEMT (addIsolated (twoC4UnionCn (16 * R + 36)) 1) := by
  have := grid_semt_of_valid (8 * R + 18) (by omega) _ (gridC_F R) (gridD_F R)
  rwa [show 2 * (8 * R + 18) = 16 * R + 36 by ring] at this

/-- `γ` for `n = 20` (`K = 10`). -/
def gamma20 : Fin 10 → ℕ := ![11, 7, 5, 10, 13, 6, 9, 12, 14, 15]

theorem semt_20 : IsSEMT (addIsolated (twoC4UnionCn 20) 1) :=
  grid_semt_of_valid 10 (by norm_num) gamma20 (by unfold GridC; decide +kernel)
    (by unfold GridD; decide +kernel)

/-- Labeling of `2C₄ ∪ C₁₆ ∪ K₁` (edge sums `15, …, 38`). -/
def label16 : (Fin 4 ⊕ Fin 4 ⊕ Fin 16) ⊕ Fin 1 → ℕ
  | .inl (.inl i) => ![3, 21, 14, 20] i
  | .inl (.inr (.inl i)) => ![17, 19, 11, 8] i
  | .inl (.inr (.inr i)) => ![24, 5, 22, 10, 23, 15, 1, 25, 6, 9, 12, 16, 2, 18, 4, 13] i
  | .inr _ => 7

theorem semt_16 : IsSEMT (addIsolated (twoC4UnionCn 16) 1) :=
  isSEMT_of_cover _ Sum.inl (fun i => Sum.inl (cyc 16 i))
    (addIsolated_twoC4UnionCn_desc 16 1 (by norm_num)) label16 15 (by norm_num)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; decide +kernel)
    (by simp only [Fintype.card_sum, Fintype.card_fin]; decide +kernel)

end Families

section Main

/-- `2C₄ ∪ Cₙ ∪ K₁` is SEMT for `n ≡ 0, 4 (mod 16)`, `n > 4`. -/
theorem twoC4UnionCn_plus_K1_semt (n : ℕ) (hn : 4 < n) (hmod : n % 16 = 0 ∨ n % 16 = 4) :
    IsSEMT (addIsolated (twoC4UnionCn n) 1) := by
  rcases (by omega : n = 16 ∨ n = 20 ∨ (32 ≤ n ∧ n % 16 = 0) ∨ (36 ≤ n ∧ n % 16 = 4)) with
    h | h | h | h
  · subst h; exact semt_16
  · subst h; exact semt_20
  · obtain ⟨R, rfl⟩ : ∃ R, n = 16 * R + 32 := ⟨(n - 32) / 16, by omega⟩
    exact familyZ_semt R
  · obtain ⟨R, rfl⟩ : ∃ R, n = 16 * R + 36 := ⟨(n - 36) / 16, by omega⟩
    exact familyF_semt R

/-- **Open Problem 1 (first sentence).** `μ_s(2C₄ ∪ Cₙ) = 1` for `n ≡ 0, 4 (mod 16)`, `n > 4`. -/
theorem ngurah_open_problem_1 (n : ℕ) (hn : 4 < n) (hmod : n % 16 = 0 ∨ n % 16 = 4) :
    semd (twoC4UnionCn n) = 1 :=
  semd_eq_one_of _ (addIsolated_zero_not_semt n (by omega) ⟨n / 2, by omega⟩)
    (twoC4UnionCn_plus_K1_semt n hn hmod)

end Main

end NgurahSuperEdgeMagicDeficiency
