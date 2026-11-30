import Mathlib

/-!
# Low–Kapbasov: `R(C₆^k) = 2k + 5` for every `k ≥ 6`

R. M. Low and A. Kapbasov, *Diagonal graph Ramsey numbers of even cycles with pendant edges*,
Australas. J. Combin. 94(1) (2026), 221–234, p. 232, conjecture `R(C₆^k) = 2k + 6` for even
`k ≥ 2` (Conjecture 4.1) and `R(C_n^k) = R(K_{1,k+n/2})` for even `n ≥ 6`, `k ≥ n/2`
(Conjecture 4.2). Here `C₆^k` is a 6-cycle with `k` pendant edges at one cycle vertex.

* `not_ramsey_2k_add_4`: the colouring red `2K_{k+2}`, blue `K_{k+2,k+2}` of `K_{2k+4}` has no
  monochromatic `C₆^k`.
* `ramsey_2k_add_5`: every 2-colouring of `K_{2k+5}` has a monochromatic `C₆^k` when `k ≥ 6`.
* `ramseyC6k_eq_2k_add_5`: `R(C₆^k) = 2k + 5` for `k ≥ 6`.
* `ramseyStar_eq`: `R(K_{1,k+3}) = 2k + 6` for even `k`.
* `conjecture_4_1_false`, `conjecture_4_2_false`: both conjectures fail (at `n = 6`, `k = 6`).

A colouring of `K_N` is a graph `G` on `Fin N`: `G` is the red graph and `Gᶜ` the blue graph.
-/

namespace LowKapbasovRamseyC6k

open Finset Classical

variable {V : Type*}

/-- `G` contains `C₆^k`: a 6-cycle `v a x y z b` and `k` neighbours of `v` off the cycle. -/
def HasC6k (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ v a x y z b : V, [v, a, x, y, z, b].Nodup ∧
    G.Adj v a ∧ G.Adj a x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z b ∧ G.Adj b v ∧
    ∃ P : Finset V, P.card = k ∧ (∀ p ∈ P, p ∉ [v, a, x, y, z, b]) ∧ ∀ p ∈ P, G.Adj v p

/-- A monochromatic `C₆^k` in the colouring with red graph `G`. -/
def HasMonoC6k (G : SimpleGraph V) (k : ℕ) : Prop := HasC6k G k ∨ HasC6k Gᶜ k

/-- Every 2-colouring of `K_N` contains a monochromatic `C₆^k`. -/
def RamseyPropC6k (N k : ℕ) : Prop := ∀ G : SimpleGraph (Fin N), HasMonoC6k G k

/-- The diagonal Ramsey number `R(C₆^k)` (`0` if no `N` works). -/
noncomputable def ramseyC6k (k : ℕ) : ℕ := sInf {N | RamseyPropC6k N k}

/-- `G` contains the star `K_{1,m}`. -/
def HasStar (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ v : V, ∃ P : Finset V, P.card = m ∧ ∀ p ∈ P, G.Adj v p

/-- Every 2-colouring of `K_N` contains a monochromatic `K_{1,m}`. -/
def RamseyPropStar (N m : ℕ) : Prop := ∀ G : SimpleGraph (Fin N), HasStar G m ∨ HasStar Gᶜ m

/-- The diagonal Ramsey number `R(K_{1,m})` (`0` if no `N` works). -/
noncomputable def ramseyStar (m : ℕ) : ℕ := sInf {N | RamseyPropStar N m}

/-! ## Basic constructions -/

theorem cadj {G : SimpleGraph V} {x y : V} (h : x ≠ y) (h' : ¬ G.Adj x y) : Gᶜ.Adj x y :=
  (SimpleGraph.compl_adj G x y).mpr ⟨h, h'⟩

theorem nodup5 {a b c d e : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    [a, b, c, d, e].Nodup := by
  simp [*]

theorem nodup5_ne {a b c d e : V} (h : [a, b, c, d, e].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1.1, h.2.1.2.1, h.2.1.2.2, h.2.2.1.1,
    h.2.2.1.2, h.2.2.2.1⟩

/-- Build a `C₆^k` from the cycle, the non-adjacent distinctness facts, and `≥ k` pendants. -/
theorem hasC6k_mk {G : SimpleGraph V} {k : ℕ} {v a x y z b : V}
    (hva : G.Adj v a) (hax : G.Adj a x) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzb : G.Adj z b)
    (hbv : G.Adj b v) (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (hay : a ≠ y) (haz : a ≠ z)
    (hab : a ≠ b) (hxz : x ≠ z) (hxb : x ≠ b) (hyb : y ≠ b) (P : Finset V) (hP : k ≤ P.card)
    (hPv : ∀ p ∈ P, G.Adj v p) (hPc : ∀ p ∈ P, p ≠ a ∧ p ≠ x ∧ p ≠ y ∧ p ≠ z ∧ p ≠ b) :
    HasC6k G k := by
  obtain ⟨Q, hQP, hQ⟩ := exists_subset_card_eq hP
  have hva' := hva.ne
  have hax' := hax.ne
  have hxy' := hxy.ne
  have hyz' := hyz.ne
  have hzb' := hzb.ne
  have hvb : v ≠ b := hbv.ne.symm
  refine ⟨v, a, x, y, z, b, ?_, hva, hax, hxy, hyz, hzb, hbv, Q, hQ, ?_,
    fun p hp => hPv p (hQP hp)⟩
  · simp [hva', hvx, hvy, hvz, hvb, hax', hay, haz, hab, hxy', hxz, hxb, hyz', hyb, hzb']
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hPc p (hQP hp)
    have h0 : p ≠ v := (hPv p (hQP hp)).ne.symm
    simp [h0, h1, h2, h3, h4, h5]

/-- Images of a `C₆^k` under an injective homomorphism. -/
theorem hasC6k_of_hom {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ {i j : V}, G.Adj i j → H.Adj (f i) (f j)) {k : ℕ} (h : HasC6k G k) :
    HasC6k H k := by
  obtain ⟨v, a, x, y, z, b, hnd, hva, hax, hxy, hyz, hzb, hbv, P, hP, hPd, hPv⟩ := h
  refine ⟨f v, f a, f x, f y, f z, f b, ?_, hf hva, hf hax, hf hxy, hf hyz, hf hzb, hf hbv,
    P.map f, by rw [card_map, hP], ?_, ?_⟩
  · simpa using hnd.map f.injective
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    have := hPd q hq
    simpa [f.injective.eq_iff] using this
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    exact hf (hPv q hq)

theorem hasStar_of_hom {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (hf : ∀ {i j : V}, G.Adj i j → H.Adj (f i) (f j)) {m : ℕ} (h : HasStar G m) :
    HasStar H m := by
  obtain ⟨v, P, hP, hPv⟩ := h
  refine ⟨f v, P.map f, by rw [card_map, hP], ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
  exact hf (hPv q hq)

/-- Restricting a colouring of `K_M` to `K_N` along `Fin.castLE`. -/
theorem mono_restrict {N M : ℕ} (hNM : N ≤ M) (P : ∀ {U : Type} (_ : SimpleGraph U), Prop)
    (hP : ∀ {U W : Type} (G : SimpleGraph U) (H : SimpleGraph W) (f : U ↪ W),
      (∀ {i j : U}, G.Adj i j → H.Adj (f i) (f j)) → P G → P H)
    (h : ∀ G : SimpleGraph (Fin N), P G ∨ P Gᶜ) (G : SimpleGraph (Fin M)) : P G ∨ P Gᶜ := by
  let f : Fin N ↪ Fin M := Fin.castLEEmb hNM
  rcases h (G.comap f) with h' | h'
  · exact Or.inl (hP _ _ f (fun hij => hij) h')
  · refine Or.inr (hP _ _ f ?_ h')
    intro i j hij
    rw [SimpleGraph.compl_adj] at hij ⊢
    exact ⟨fun e => hij.1 (f.injective e), hij.2⟩

theorem ramseyPropC6k_mono {N M k : ℕ} (hNM : N ≤ M) (h : RamseyPropC6k N k) :
    RamseyPropC6k M k :=
  mono_restrict hNM (fun G => HasC6k G k) (fun _ _ f hf hG => hasC6k_of_hom f hf hG) h

theorem ramseyPropStar_mono {N M m : ℕ} (hNM : N ≤ M) (h : RamseyPropStar N m) :
    RamseyPropStar M m :=
  mono_restrict hNM (fun G => HasStar G m) (fun _ _ f hf hG => hasStar_of_hom f hf hG) h

/-! ## Neighbourhoods as finsets -/

section Nb

variable [Fintype V]

/-- The neighbourhood of `v` as a finset. -/
noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)

@[simp] theorem mem_nb {G : SimpleGraph V} {v w : V} : w ∈ nb G v ↔ G.Adj v w := by
  simp [nb]

theorem mem_nb_compl {G : SimpleGraph V} {v w : V} : w ∈ nb Gᶜ v ↔ v ≠ w ∧ ¬ G.Adj v w := by
  rw [mem_nb, SimpleGraph.compl_adj]

theorem card_nb_add (G : SimpleGraph V) (v : V) :
    (nb G v).card + (nb Gᶜ v).card = Fintype.card V - 1 := by
  have hd : Disjoint (nb G v) (nb Gᶜ v) := by
    rw [disjoint_left]
    intro w h1 h2
    exact (mem_nb_compl.mp h2).2 (mem_nb.mp h1)
  have hu : nb G v ∪ nb Gᶜ v = univ.erase v := by
    ext w
    rw [mem_union, mem_nb, mem_nb_compl, mem_erase]
    constructor
    · rintro (h | h)
      · exact ⟨h.ne.symm, mem_univ w⟩
      · exact ⟨h.1.symm, mem_univ w⟩
    · intro h
      by_cases h' : G.Adj v w
      · exact Or.inl h'
      · exact Or.inr ⟨fun e => h.1 e.symm, h'⟩
  rw [← card_union_of_disjoint hd, hu, card_erase_of_mem (mem_univ v), card_univ]

end Nb

/-! ## Lower bound: red `2K_{k+2}`, blue `K_{k+2,k+2}` -/

/-- The side of `i` in `Fin (2k+4) = [0, k+2) ⊔ [k+2, 2k+4)`. -/
def side (k : ℕ) (i : Fin (2 * k + 4)) : Bool := decide ((i : ℕ) < k + 2)

/-- Red graph of the lower-bound colouring: two disjoint cliques of size `k + 2`. -/
def lbGraph (k : ℕ) : SimpleGraph (Fin (2 * k + 4)) where
  Adj i j := i ≠ j ∧ side k i = side k j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem lbGraph_adj {k : ℕ} {i j : Fin (2 * k + 4)} :
    (lbGraph k).Adj i j ↔ i ≠ j ∧ side k i = side k j := Iff.rfl

theorem card_side (k : ℕ) (c : Bool) :
    (univ.filter (fun i : Fin (2 * k + 4) => side k i = c)).card ≤ k + 2 := by
  calc _ ≤ (range (k + 2)).card := by
        apply card_le_card_of_injOn
          (fun i : Fin (2 * k + 4) => if c then (i : ℕ) else (i : ℕ) - (k + 2))
        · intro i hi
          rw [mem_coe, mem_filter] at hi
          rw [mem_coe, mem_range]
          have := i.isLt
          have h2 := hi.2
          unfold side at h2
          cases c
          · simp only [decide_eq_false_iff_not, not_lt] at h2
            simp only [Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [decide_eq_true_eq] at h2
            simpa using h2
        · intro i hi j hj h
          rw [mem_coe, mem_filter] at hi hj
          have hi2 := hi.2
          have hj2 := hj.2
          unfold side at hi2 hj2
          apply Fin.ext
          cases c
          · simp only [decide_eq_false_iff_not, not_lt] at hi2 hj2
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            omega
          · simpa using h
    _ = k + 2 := card_range _

theorem not_hasC6k_lbGraph (k : ℕ) : ¬ HasC6k (lbGraph k) k := by
  rintro ⟨v, a, x, y, z, b, hnd, hva, hax, hxy, hyz, hzb, -, P, hP, hPd, hPv⟩
  have sa : side k a = side k v := (lbGraph_adj.mp hva).2.symm
  have sx : side k x = side k v := (lbGraph_adj.mp hax).2.symm.trans sa
  have sy : side k y = side k v := (lbGraph_adj.mp hxy).2.symm.trans sx
  have sz : side k z = side k v := (lbGraph_adj.mp hyz).2.symm.trans sy
  have sb : side k b = side k v := (lbGraph_adj.mp hzb).2.symm.trans sz
  have hsub : [v, a, x, y, z, b].toFinset ∪ P ⊆
      univ.filter (fun i : Fin (2 * k + 4) => side k i = side k v) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_union.mp hw with hw | hw
    · simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with h | h | h | h | h | h <;> rw [h] <;> assumption
    · exact (lbGraph_adj.mp (hPv w hw)).2.symm
  have hdisj : Disjoint [v, a, x, y, z, b].toFinset P := by
    rw [disjoint_left]
    intro w h1 h2
    exact hPd w h2 (List.mem_toFinset.mp h1)
  have h6 : [v, a, x, y, z, b].toFinset.card = 6 := List.toFinset_card_of_nodup hnd
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, h6, hP] at h1
  have := card_side k (side k v)
  omega

theorem not_hasC6k_lbGraph_compl (k : ℕ) : ¬ HasC6k (lbGraph k)ᶜ k := by
  rintro ⟨v, a, x, y, z, b, hnd, hva, hax, hxy, hyz, hzb, -, P, hP, hPd, hPv⟩
  have opp : ∀ {i j : Fin (2 * k + 4)}, (lbGraph k)ᶜ.Adj i j → side k j = !side k i := by
    intro i j h
    rw [SimpleGraph.compl_adj, lbGraph_adj] at h
    have h2 : side k i ≠ side k j := fun e => h.2 ⟨h.1, e⟩
    revert h2
    cases side k i <;> cases side k j <;> simp
  have sa : side k a = !side k v := opp hva
  have sx : side k x = side k v := by rw [opp hax, sa, Bool.not_not]
  have sy : side k y = !side k v := by rw [opp hxy, sx]
  have sz : side k z = side k v := by rw [opp hyz, sy, Bool.not_not]
  have sb : side k b = !side k v := by rw [opp hzb, sz]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have h3 : ({a, y, b} : Finset (Fin (2 * k + 4))).card = 3 :=
    card_eq_three.mpr ⟨a, y, b, hnd.2.1.2.1, hnd.2.1.2.2.2, hnd.2.2.2.1.2, rfl⟩
  have hsub : {a, y, b} ∪ P ⊆
      univ.filter (fun i : Fin (2 * k + 4) => side k i = !side k v) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_union.mp hw with hw | hw
    · simp only [mem_insert, mem_singleton] at hw
      rcases hw with h | h | h <;> rw [h] <;> assumption
    · exact opp (hPv w hw)
  have hdisj : Disjoint ({a, y, b} : Finset (Fin (2 * k + 4))) P := by
    rw [disjoint_left]
    intro w h1 h2
    have := hPd w h2
    simp only [mem_insert, mem_singleton] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    rcases h1 with rfl | rfl | rfl
    · exact this.2.1 rfl
    · exact this.2.2.2.1 rfl
    · exact this.2.2.2.2.2 rfl
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, h3, hP] at h1
  have := card_side k (!side k v)
  omega

/-- Lower bound: `R(C₆^k) > 2k + 4`. -/
theorem not_ramsey_2k_add_4 (k : ℕ) : ¬ RamseyPropC6k (2 * k + 4) k := by
  intro h
  rcases h (lbGraph k) with h | h
  · exact not_hasC6k_lbGraph k h
  · exact not_hasC6k_lbGraph_compl k h

/-! ## Lemma P -/

section LemmaP

variable [Fintype V]

/-- **Lemma P.** A red path `a x y z b` with `a ≠ b` in `A = N(v)`, avoiding `v`, with at most
`e` interior vertices in `A`, closes a red `C₆^k` when `|A| ≥ k + 2 + e`. -/
theorem lemma_P {G : SimpleGraph V} {k e : ℕ} {v a x y z b : V}
    (hA : k + 2 + e ≤ (nb G v).card) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (hax : G.Adj a x) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzb : G.Adj z b)
    (hay : a ≠ y) (haz : a ≠ z) (hxz : x ≠ z) (hxb : x ≠ b) (hyb : y ≠ b)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hint : (({x, y, z} : Finset V) ∩ nb G v).card ≤ e) : HasC6k G k := by
  have hsub : nb G v \ ({a, b} ∪ ({x, y, z} ∩ nb G v)) = nb G v \ {a, b, x, y, z} := by
    ext w
    simp only [mem_sdiff, mem_union, mem_inter, mem_insert, mem_singleton]
    tauto
  have hcard : k ≤ (nb G v \ {a, b, x, y, z}).card := by
    rw [← hsub]
    have h1 := le_card_sdiff ({a, b} ∪ ({x, y, z} ∩ nb G v)) (nb G v)
    have h2 := card_union_le ({a, b} : Finset V) ({x, y, z} ∩ nb G v)
    have h3 : ({a, b} : Finset V).card ≤ 2 := card_le_two
    omega
  refine hasC6k_mk ha hax hxy hyz hzb hb.symm hvx hvy hvz hay haz hab hxz hxb hyb _ hcard ?_ ?_
  · intro p hp
    exact mem_nb.mp (mem_sdiff.mp hp).1
  · intro p hp
    have := (mem_sdiff.mp hp).2
    simp only [mem_insert, mem_singleton, not_or] at this
    tauto

end LemmaP

/-! ## Two small Ramsey-type lemmas -/

/-- A path on five distinct vertices of `S`. -/
def HasP5In (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ a b c d e : V, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ e ∈ S ∧ [a, b, c, d, e].Nodup ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e

theorem hasP5In_mk {G : SimpleGraph V} {S : Finset V} {a b c d e : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    HasP5In G S := by
  exact ⟨a, b, c, d, e, ha, hb, hc, hd, he,
    nodup5 hab.ne hac had hae hbc.ne hbd hbe hcd.ne hce hde.ne, hab, hbc, hcd, hde⟩

theorem p5_aux {G : SimpleGraph V} {S : Finset V} (hS : 6 ≤ S.card) {a b c d : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (hdb : d ≠ b) (hdc : d ≠ c) (hda : G.Adj d a) :
    HasP5In G S ∨ HasP5In Gᶜ S := by
  have h4 : 1 < (S \ {a, b, c, d}).card := by
    have := le_card_sdiff ({a, b, c, d} : Finset V) S
    have : ({a, b, c, d} : Finset V).card ≤ 4 := card_le_four
    omega
  obtain ⟨e, f, he, hf, hef⟩ := one_lt_card_iff.mp h4
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at he hf
  obtain ⟨heS, hea, heb, hec, hed⟩ := he
  obtain ⟨hfS, hfa, hfb, hfc, hfd⟩ := hf
  have hab' := hab.ne
  have hbc' := hbc.ne
  have hac' := hac.ne
  by_cases h1 : G.Adj c e
  · exact Or.inl (hasP5In_mk hd ha hb hc heS hda hab hbc h1 hdb hdc (Ne.symm hed) hac'
      (Ne.symm hea) (Ne.symm heb))
  by_cases h2 : G.Adj c f
  · exact Or.inl (hasP5In_mk hd ha hb hc hfS hda hab hbc h2 hdb hdc (Ne.symm hfd) hac'
      (Ne.symm hfa) (Ne.symm hfb))
  by_cases h3 : G.Adj b e
  · exact Or.inl (hasP5In_mk hd ha hc hb heS hda hac hbc.symm h3 hdc hdb (Ne.symm hed) hab'
      (Ne.symm hea) (Ne.symm hec))
  by_cases h4 : G.Adj b f
  · exact Or.inl (hasP5In_mk hd ha hc hb hfS hda hac hbc.symm h4 hdc hdb (Ne.symm hfd) hab'
      (Ne.symm hfa) (Ne.symm hfc))
  by_cases h5 : G.Adj d e
  · exact Or.inl (hasP5In_mk heS hd ha hb hc h5.symm hda hab hbc hea heb hec hdb hdc hac')
  by_cases h6 : G.Adj d f
  · exact Or.inl (hasP5In_mk hfS hd ha hb hc h6.symm hda hab hbc hfa hfb hfc hdb hdc hac')
  refine Or.inr (hasP5In_mk hd heS hb hfS hc (cadj (Ne.symm hed) h5)
    (cadj heb fun h => h3 h.symm) (cadj (Ne.symm hfb) h4) (cadj hfc fun h => h2 h.symm)
    hdb (Ne.symm hfd) hdc hef hec hbc')

theorem p5_of_triangle {G : SimpleGraph V} {S : Finset V} (hS : 6 ≤ S.card) {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) : HasP5In G S ∨ HasP5In Gᶜ S := by
  by_cases hex : ∃ d ∈ S, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ (G.Adj d a ∨ G.Adj d b ∨ G.Adj d c)
  · obtain ⟨d, hd, hda, hdb, hdc, h | h | h⟩ := hex
    · exact p5_aux hS ha hb hc hd hab hbc hac hdb hdc h
    · exact p5_aux hS hb ha hc hd hab.symm hac hbc hda hdc h
    · exact p5_aux hS hc ha hb hd hac.symm hab hbc.symm hda hdb h
  · simp only [not_exists, not_and, not_or] at hex
    have h3 : 2 < (S \ {a, b, c}).card := by
      have := le_card_sdiff ({a, b, c} : Finset V) S
      have : ({a, b, c} : Finset V).card ≤ 3 := card_le_three
      omega
    obtain ⟨d, hd, e, he, f, hf, hde, hdf, hef⟩ := two_lt_card.mp h3
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hd he hf
    obtain ⟨hdS, hda, hdb, hdc⟩ := hd
    obtain ⟨heS, hea, heb, hec⟩ := he
    obtain ⟨hfS, hfa, hfb, hfc⟩ := hf
    have hd' := hex d hdS hda hdb hdc
    have he' := hex e heS hea heb hec
    have hf' := hex f hfS hfa hfb hfc
    refine Or.inr (hasP5In_mk hdS ha heS hb hfS (cadj hda hd'.1)
      (cadj (Ne.symm hea) fun h => he'.1 h.symm) (cadj heb he'.2.1)
      (cadj (Ne.symm hfb) fun h => hf'.2.1 h.symm) hde hdb hdf hab.ne (Ne.symm hfa) hef)

/-- A monochromatic triangle through a vertex with three neighbours of one colour. -/
theorem tri_aux {G : SimpleGraph V} {S : Finset V} {x : V} [DecidablePred (G.Adj x)] (hx : x ∈ S)
    (h3 : 2 < ((S.erase x).filter (G.Adj x)).card) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) ∨
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Gᶜ.Adj a b ∧ Gᶜ.Adj b c ∧ Gᶜ.Adj a c) := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp h3
  simp only [mem_filter, mem_erase] at ha hb hc
  by_cases h1 : G.Adj a b
  · exact Or.inl ⟨x, hx, a, ha.1.2, b, hb.1.2, ha.2, h1, hb.2⟩
  by_cases h2 : G.Adj b c
  · exact Or.inl ⟨x, hx, b, hb.1.2, c, hc.1.2, hb.2, h2, hc.2⟩
  by_cases h3 : G.Adj a c
  · exact Or.inl ⟨x, hx, a, ha.1.2, c, hc.1.2, ha.2, h3, hc.2⟩
  exact Or.inr ⟨a, ha.1.2, b, hb.1.2, c, hc.1.2, cadj hab h1, cadj hbc h2, cadj hac h3⟩

/-- `R(P₅, P₅) ≤ 6` inside any vertex set of size at least six. -/
theorem ramsey_P5_P5_finset (G : SimpleGraph V) (S : Finset V) (hS : 6 ≤ S.card) :
    HasP5In G S ∨ HasP5In Gᶜ S := by
  obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
  have hsplit := card_filter_add_card_filter_not (s := S.erase x) (G.Adj x)
  have hcard : (S.erase x).card = S.card - 1 := card_erase_of_mem hx
  have key : ∀ H : SimpleGraph V,
      (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, H.Adj a b ∧ H.Adj b c ∧ H.Adj a c) →
      HasP5In H S ∨ HasP5In Hᶜ S := by
    rintro H ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩
    exact p5_of_triangle hS ha hb hc h1 h2 h3
  have tri : (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) ∨
      (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Gᶜ.Adj a b ∧ Gᶜ.Adj b c ∧ Gᶜ.Adj a c) := by
    by_cases h : 2 < ((S.erase x).filter (G.Adj x)).card
    · exact tri_aux hx h
    · have h' : 2 < ((S.erase x).filter (Gᶜ.Adj x)).card := by
        have : (S.erase x).filter (Gᶜ.Adj x) = (S.erase x).filter (fun a => ¬ G.Adj x a) := by
          ext w
          simp only [mem_filter, mem_erase, SimpleGraph.compl_adj]
          constructor
          · rintro ⟨h1, -, h3⟩
            exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            exact ⟨h1, fun e => h1.1 e.symm, h3⟩
        rw [this]
        omega
      have := tri_aux (G := Gᶜ) hx h'
      rw [compl_compl] at this
      exact this.symm
  rcases tri with t | t
  · exact key G t
  · have := key Gᶜ t
    rw [compl_compl] at this
    exact this.symm

/-- `R(P₅, P₅) ≤ 6`: every graph on six vertices or its complement contains `P₅`. -/
theorem ramsey_P5_P5 (H : SimpleGraph (Fin 6)) : HasP5In H univ ∨ HasP5In Hᶜ univ :=
  ramsey_P5_P5_finset H univ (by simp)

/-- If the complement of `G` restricted to a 5-set `S` has maximum degree at most one, then `G`
has a Hamiltonian path in `S` starting at any prescribed `u ∈ S`. -/
theorem ham_path_K5_minus_matching (G : SimpleGraph V) (S : Finset V) (hS : S.card = 5)
    {u : V} (hu : u ∈ S)
    (hdeg : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z) :
    ∃ w₁ w₂ w₃ w₄ : V, w₁ ∈ S ∧ w₂ ∈ S ∧ w₃ ∈ S ∧ w₄ ∈ S ∧ [u, w₁, w₂, w₃, w₄].Nodup ∧
      G.Adj u w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ w₃ ∧ G.Adj w₃ w₄ := by
  have h4 : 1 < (S.erase u).card := by rw [card_erase_of_mem hu]; omega
  obtain ⟨y, z, hy, hz, hyz⟩ := one_lt_card_iff.mp h4
  rw [mem_erase] at hy hz
  obtain ⟨w, hwS, hwu, huw⟩ : ∃ w ∈ S, w ≠ u ∧ G.Adj u w := by
    rcases hdeg u hu y hy.2 z hz.2 (Ne.symm hy.1) (Ne.symm hz.1) hyz with h | h
    · exact ⟨y, hy.2, hy.1, h⟩
    · exact ⟨z, hz.2, hz.1, h⟩
  have h3 : ((S.erase u).erase w).card = 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hwu, hwS⟩), card_erase_of_mem hu]
    omega
  obtain ⟨p, q, r, hpq, hpr, hqr, hR⟩ := card_eq_three.mp h3
  have hp : p ∈ (S.erase u).erase w := by rw [hR]; simp
  have hq : q ∈ (S.erase u).erase w := by rw [hR]; simp
  have hr : r ∈ (S.erase u).erase w := by rw [hR]; simp
  simp only [mem_erase] at hp hq hr
  obtain ⟨hpw, hpu, hpS⟩ := hp
  obtain ⟨hqw, hqu, hqS⟩ := hq
  obtain ⟨hrw, hru, hrS⟩ := hr
  have hqp := Ne.symm hpq
  have hrp := Ne.symm hpr
  have hrq := Ne.symm hqr
  have hup := Ne.symm hpu
  have huq := Ne.symm hqu
  have hur := Ne.symm hru
  have hwp := Ne.symm hpw
  have hwq := Ne.symm hqw
  have hwr := Ne.symm hrw
  have huw' := Ne.symm hwu
  by_cases hpq' : G.Adj p q
  · by_cases hqr' : G.Adj q r
    · by_cases hpr' : G.Adj p r
      · rcases hdeg w hwS p hpS q hqS hwp hwq hpq with h | h
        · exact ⟨w, p, q, r, hwS, hpS, hqS, hrS,
            nodup5 huw' hup huq hur hwp hwq hwr hpq hpr hqr, huw, h, hpq', hqr'⟩
        · exact ⟨w, q, p, r, hwS, hqS, hpS, hrS,
            nodup5 huw' huq hup hur hwq hwp hwr hqp hqr hpr, huw, h, hpq'.symm, hpr'⟩
      · have hpw' : G.Adj w p := by
          rcases hdeg p hpS r hrS w hwS hpr hpw hrw with h | h
          · exact absurd h hpr'
          · exact h.symm
        exact ⟨w, p, q, r, hwS, hpS, hqS, hrS,
          nodup5 huw' hup huq hur hwp hwq hwr hpq hpr hqr, huw, hpw', hpq', hqr'⟩
    · have hqw' : G.Adj w q := by
        rcases hdeg q hqS r hrS w hwS hqr hqw hrw with h | h
        · exact absurd h hqr'
        · exact h.symm
      have hpr' : G.Adj p r := by
        rcases hdeg r hrS q hqS p hpS hrq hrp hqp with h | h
        · exact absurd h.symm hqr'
        · exact h.symm
      exact ⟨w, q, p, r, hwS, hqS, hpS, hrS,
        nodup5 huw' huq hup hur hwq hwp hwr hqp hqr hpr, huw, hqw', hpq'.symm, hpr'⟩
  · have hpr' : G.Adj p r := by
      rcases hdeg p hpS q hqS r hrS hpq hpr hqr with h | h
      · exact absurd h hpq'
      · exact h
    have hqr' : G.Adj q r := by
      rcases hdeg q hqS p hpS r hrS hqp hqr hpr with h | h
      · exact absurd h.symm hpq'
      · exact h
    have hpw' : G.Adj w p := by
      rcases hdeg p hpS q hqS w hwS hpq hpw hqw with h | h
      · exact absurd h hpq'
      · exact h.symm
    exact ⟨w, p, r, q, hwS, hpS, hrS, hqS,
      nodup5 huw' hup hur huq hwp hwr hwq hpr hpq hrq, huw, hpw', hpr', hqr'.symm⟩

/-! ## Upper bound: every 2-colouring of `K_{2k+5}` contains a monochromatic `C₆^k`

Throughout, `v` is a vertex of maximum monochromatic degree, attained in red, `A = N_red(v)`
and `B = N_blue(v)`. -/

section Upper

variable [Fintype V] {G : SimpleGraph V} {k : ℕ} {v : V}

theorem ne_of_mem_nb {w : V} (h : w ∈ nb G v) : v ≠ w := (mem_nb.mp h).ne

theorem ne_of_mem_nb_compl {w : V} (h : w ∈ nb Gᶜ v) : v ≠ w := (mem_nb_compl.mp h).1

theorem ne_AB {a w : V} (ha : a ∈ nb G v) (hw : w ∈ nb Gᶜ v) : a ≠ w := by
  rintro rfl
  exact (mem_nb_compl.mp hw).2 (mem_nb.mp ha)

theorem A_or_B {u : V} (h : v ≠ u) : u ∈ nb G v ∨ u ∈ nb Gᶜ v := by
  by_cases h' : G.Adj v u
  · exact Or.inl (mem_nb.mpr h')
  · exact Or.inr (mem_nb_compl.mpr ⟨h, h'⟩)

/-- Red neighbours of `w` inside `A = N(v)`. -/
noncomputable def redA (G : SimpleGraph V) (v w : V) : Finset V := (nb G v).filter (G.Adj w)

/-- Red non-neighbours of `w` inside `A = N(v)`. -/
noncomputable def blueA (G : SimpleGraph V) (v w : V) : Finset V :=
  (nb G v).filter (fun a => ¬ G.Adj w a)

@[simp] theorem mem_redA {w a : V} : a ∈ redA G v w ↔ G.Adj v a ∧ G.Adj w a := by
  simp [redA]

@[simp] theorem mem_blueA {w a : V} : a ∈ blueA G v w ↔ G.Adj v a ∧ ¬ G.Adj w a := by
  simp [blueA]

theorem redA_subset (w : V) : redA G v w ⊆ nb G v := filter_subset _ _

theorem blueA_subset (w : V) : blueA G v w ⊆ nb G v := filter_subset _ _

theorem card_redA_add_blueA (w : V) :
    (redA G v w).card + (blueA G v w).card = (nb G v).card := by
  unfold redA blueA
  exact card_filter_add_card_filter_not _

theorem card_nb_le_split (G : SimpleGraph V) (v w : V) :
    (nb G w).card ≤ 1 + (redA G v w).card + ((nb Gᶜ v).filter (G.Adj w)).card := by
  have hsub : nb G w ⊆ insert v (redA G v w ∪ (nb Gᶜ v).filter (G.Adj w)) := by
    intro u hu
    rw [mem_nb] at hu
    rw [mem_insert, mem_union, mem_redA, mem_filter]
    by_cases hvu : v = u
    · exact Or.inl hvu.symm
    · rcases A_or_B (G := G) hvu with h | h
      · exact Or.inr (Or.inl ⟨mem_nb.mp h, hu⟩)
      · exact Or.inr (Or.inr ⟨h, hu⟩)
  calc (nb G w).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_insert_le _ _
    _ ≤ _ := by
      have := card_union_le (redA G v w) ((nb Gᶜ v).filter (G.Adj w))
      omega

/-- Claim 1: a red path `a w a' w' a''` (`a, a', a'' ∈ A`, `w, w' ∈ B`) closes a red `C₆^k`. -/
theorem path_ABABA {e : ℕ} (hA : k + 2 + e ≤ (nb G v).card) (he : 1 ≤ e) {w w' a a' a'' : V}
    (hw : w ∈ nb Gᶜ v) (hw' : w' ∈ nb Gᶜ v) (hww : w ≠ w')
    (ha : a ∈ nb G v) (ha' : a' ∈ nb G v) (ha'' : a'' ∈ nb G v)
    (h1 : G.Adj w a) (h2 : G.Adj w a') (h3 : G.Adj w' a') (h4 : G.Adj w' a'')
    (haa' : a ≠ a') (ha'a'' : a' ≠ a'') (haa'' : a ≠ a'') : HasC6k G k := by
  refine lemma_P (e := e) hA (mem_nb.mp ha) (mem_nb.mp ha'') haa'' h1.symm h2 h3.symm h4 haa'
    (ne_AB ha hw') hww (Ne.symm (ne_AB ha'' hw)) ha'a'' (ne_of_mem_nb_compl hw)
    (ne_of_mem_nb ha') (ne_of_mem_nb_compl hw') ?_
  calc (({w, a', w'} : Finset V) ∩ nb G v).card ≤ ({a'} : Finset V).card := by
        apply card_le_card
        intro t ht
        rw [mem_inter, mem_insert, mem_insert, mem_singleton] at ht
        rw [mem_singleton]
        rcases ht with ⟨h | h | h, ht⟩
        · exact absurd h (ne_AB ht hw)
        · exact h
        · exact absurd h (ne_AB ht hw')
    _ ≤ e := by rw [card_singleton]; exact he

/-- Claim 2: a red path `x y z` in `B` with distinct red neighbours `a` of `x` and `b` of `z`
in `A` closes a red `C₆^k`. -/
theorem path_BBB (hA : k + 2 ≤ (nb G v).card) {x y z a b : V}
    (hx : x ∈ nb Gᶜ v) (hy : y ∈ nb Gᶜ v) (hz : z ∈ nb Gᶜ v) (hxz : x ≠ z)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (ha : a ∈ nb G v) (hb : b ∈ nb G v)
    (hxa : G.Adj x a) (hzb : G.Adj z b) (hab : a ≠ b) : HasC6k G k := by
  refine lemma_P (e := 0) (by omega) (mem_nb.mp ha) (mem_nb.mp hb) hab hxa.symm hxy hyz hzb
    (ne_AB ha hy) (ne_AB ha hz) hxz (Ne.symm (ne_AB hb hx)) (Ne.symm (ne_AB hb hy))
    (ne_of_mem_nb_compl hx) (ne_of_mem_nb_compl hy) (ne_of_mem_nb_compl hz) ?_
  have hd : Disjoint ({x, y, z} : Finset V) (nb G v) := by
    rw [disjoint_left]
    intro t ht h
    rw [mem_insert, mem_insert, mem_singleton] at ht
    rcases ht with ht | ht | ht
    · exact ne_AB h hx ht
    · exact ne_AB h hy ht
    · exact ne_AB h hz ht
  rw [disjoint_iff_inter_eq_empty.mp hd, card_empty]

/-- Consequence (S): red `A`-sets of size `≥ 3` of distinct `B`-vertices are disjoint. -/
theorem disjoint_redA {e : ℕ} (hA : k + 2 + e ≤ (nb G v).card) (he : 1 ≤ e)
    (hno : ¬ HasC6k G k) {w w' : V} (hw : w ∈ nb Gᶜ v) (hw' : w' ∈ nb Gᶜ v) (hww : w ≠ w')
    (h3 : 3 ≤ (redA G v w).card) (h3' : 3 ≤ (redA G v w').card) :
    Disjoint (redA G v w) (redA G v w') := by
  by_contra hnd
  obtain ⟨a', h1, h2⟩ := not_disjoint_iff.mp hnd
  obtain ⟨a, ha⟩ : ((redA G v w).erase a').Nonempty := by
    rw [← card_pos, card_erase_of_mem h1]
    omega
  obtain ⟨a'', ha''⟩ : (((redA G v w').erase a').erase a).Nonempty := by
    rw [← card_pos]
    have := card_erase_of_mem h2
    have := pred_card_le_card_erase (s := (redA G v w').erase a') (a := a)
    omega
  obtain ⟨haa', ha⟩ := mem_erase.mp ha
  obtain ⟨ha''a, ha''⟩ := mem_erase.mp ha''
  obtain ⟨ha''a', ha''⟩ := mem_erase.mp ha''
  have ha1 := mem_redA.mp ha
  have h1' := mem_redA.mp h1
  have h2' := mem_redA.mp h2
  have ha2 := mem_redA.mp ha''
  exact hno (path_ABABA hA he hw hw' hww (mem_nb.mpr ha1.1) (mem_nb.mpr h1'.1)
    (mem_nb.mpr ha2.1) ha1.2 h1'.2 h2'.2 ha2.2 haa' (Ne.symm ha''a') (Ne.symm ha''a))

theorem sum_redA_le {e : ℕ} (hA : k + 2 + e ≤ (nb G v).card) (he : 1 ≤ e)
    (hno : ¬ HasC6k G k) (T : Finset V) (hT : T ⊆ nb Gᶜ v)
    (h3 : ∀ w ∈ T, 3 ≤ (redA G v w).card) :
    ∑ w ∈ T, (redA G v w).card ≤ (nb G v).card := by
  rw [← card_biUnion]
  · apply card_le_card
    intro a ha
    obtain ⟨w, -, hw⟩ := mem_biUnion.mp ha
    exact redA_subset w hw
  · intro w hw w' hw' hne
    exact disjoint_redA hA he hno (hT hw) (hT hw') hne (h3 w hw) (h3 w' hw')

/-- The blue cycle `u a₁ u₁ v u₂ a₃` with pendants at `u` from its blue `A`-neighbours. -/
theorem blue_cycle {u u₁ u₂ : V} (hu : u ∈ nb Gᶜ v) (hu₁ : u₁ ∈ nb Gᶜ v) (hu₂ : u₂ ∈ nb Gᶜ v)
    (h01 : u ≠ u₁) (h02 : u ≠ u₂) (h12 : u₁ ≠ u₂) (hbu : k + 2 ≤ (blueA G v u).card)
    (h1 : 2 ≤ (blueA G v u ∩ blueA G v u₁).card)
    (h2 : 2 ≤ (blueA G v u ∩ blueA G v u₂).card) : HasC6k Gᶜ k := by
  obtain ⟨a₁, ha₁⟩ : (blueA G v u ∩ blueA G v u₁).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨a₃, ha₃⟩ : ((blueA G v u ∩ blueA G v u₂).erase a₁).Nonempty := by
    rw [← card_pos]
    have := pred_card_le_card_erase (s := blueA G v u ∩ blueA G v u₂) (a := a₁)
    omega
  obtain ⟨ha₃₁, ha₃⟩ := mem_erase.mp ha₃
  rw [mem_inter, mem_blueA, mem_blueA] at ha₁ ha₃
  obtain ⟨⟨hva₁, hua₁⟩, -, hu₁a₁⟩ := ha₁
  obtain ⟨⟨hva₃, hua₃⟩, -, hu₂a₃⟩ := ha₃
  have hA₁ : a₁ ∈ nb G v := mem_nb.mpr hva₁
  have hA₃ : a₃ ∈ nb G v := mem_nb.mpr hva₃
  have hP : k ≤ (blueA G v u \ {a₁, a₃}).card := by
    have := le_card_sdiff ({a₁, a₃} : Finset V) (blueA G v u)
    have : ({a₁, a₃} : Finset V).card ≤ 2 := card_le_two
    omega
  refine hasC6k_mk (cadj (Ne.symm (ne_AB hA₁ hu)) hua₁)
    (cadj (ne_AB hA₁ hu₁) fun h => hu₁a₁ h.symm) (mem_nb.mp hu₁).symm (mem_nb.mp hu₂)
    (cadj (Ne.symm (ne_AB hA₃ hu₂)) hu₂a₃) (cadj (ne_AB hA₃ hu) fun h => hua₃ h.symm)
    h01 (Ne.symm (ne_of_mem_nb_compl hu)) h02 (Ne.symm (ne_of_mem_nb hA₁)) (ne_AB hA₁ hu₂)
    (Ne.symm ha₃₁) h12 (Ne.symm (ne_AB hA₃ hu₁)) (ne_of_mem_nb hA₃) _ hP ?_ ?_
  · intro p hp
    obtain ⟨hvp, hup⟩ := mem_blueA.mp (mem_sdiff.mp hp).1
    exact cadj (Ne.symm (ne_AB (mem_nb.mpr hvp) hu)) hup
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
    have hpA : p ∈ nb G v := blueA_subset u hp1
    rw [mem_insert, mem_singleton, not_or] at hp2
    exact ⟨hp2.1, ne_AB hpA hu₁, Ne.symm (ne_of_mem_nb hpA), ne_AB hpA hu₂, hp2.2⟩

/-- Cases `1 ≤ e ≤ k - 2` with some `u ∈ B` having at most `e` red neighbours in `A`. -/
theorem case_low (hV : Fintype.card V = 2 * k + 5) {e : ℕ} (hA : (nb G v).card = k + 2 + e)
    (he1 : 1 ≤ e) (he : e + 2 ≤ k) (hno : ¬ HasC6k G k) {u : V} (hu : u ∈ nb Gᶜ v)
    (hRu : (redA G v u).card ≤ e) : HasC6k Gᶜ k := by
  have hsum := card_nb_add G v
  rw [hV] at hsum
  have hbad : ((nb Gᶜ v).filter (fun w => ¬ (redA G v w).card ≤ k)).card ≤ 1 := by
    rw [card_le_one]
    intro w hw w' hw'
    by_contra hne
    rw [mem_filter] at hw hw'
    have hd := disjoint_redA (e := e) (by omega) he1 hno hw.1 hw'.1 hne (by omega) (by omega)
    have := card_union_of_disjoint hd
    have := card_le_card (union_subset (redA_subset (G := G) (v := v) w) (redA_subset w'))
    omega
  have hsplit :=
    card_filter_add_card_filter_not (s := nb Gᶜ v) (fun w => (redA G v w).card ≤ k)
  have h2 : 1 < (((nb Gᶜ v).filter (fun w => (redA G v w).card ≤ k)).erase u).card := by
    have := pred_card_le_card_erase
      (s := (nb Gᶜ v).filter (fun w => (redA G v w).card ≤ k)) (a := u)
    omega
  obtain ⟨u₁, u₂, hu₁, hu₂, h12⟩ := one_lt_card_iff.mp h2
  obtain ⟨hu₁u, hu₁⟩ := mem_erase.mp hu₁
  obtain ⟨hu₂u, hu₂⟩ := mem_erase.mp hu₂
  rw [mem_filter] at hu₁ hu₂
  have c0 := card_redA_add_blueA (G := G) (v := v) u
  have c1 := card_redA_add_blueA (G := G) (v := v) u₁
  have c2 := card_redA_add_blueA (G := G) (v := v) u₂
  have i1 := card_union_add_card_inter (blueA G v u) (blueA G v u₁)
  have i2 := card_union_add_card_inter (blueA G v u) (blueA G v u₂)
  have s1 := card_le_card (union_subset (blueA_subset (G := G) (v := v) u) (blueA_subset u₁))
  have s2 := card_le_card (union_subset (blueA_subset (G := G) (v := v) u) (blueA_subset u₂))
  exact blue_cycle hu hu₁.1 hu₂.1 (Ne.symm hu₁u) (Ne.symm hu₂u) h12 (by omega) (by omega)
    (by omega)

/-- Case `e = 1` with every `w ∈ B` having at least two red neighbours in `A`. -/
theorem case_e1_high (hV : Fintype.card V = 2 * k + 5) (hk : 6 ≤ k)
    (hA : (nb G v).card = k + 3) (hno : ¬ HasC6k G k)
    (h2 : ∀ w ∈ nb Gᶜ v, 2 ≤ (redA G v w).card) : HasC6k Gᶜ k := by
  have hsum := card_nb_add G v
  rw [hV] at hsum
  obtain ⟨u, hu, hRu⟩ : ∃ u ∈ nb Gᶜ v, (redA G v u).card ≤ 3 := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hs := sum_redA_le (e := 1) (by omega) le_rfl hno (nb Gᶜ v) subset_rfl
      (fun w hw => by have := hcon w hw; omega)
    have : ∑ _w ∈ nb Gᶜ v, 4 ≤ ∑ w ∈ nb Gᶜ v, (redA G v w).card :=
      sum_le_sum (fun w hw => hcon w hw)
    rw [sum_const, smul_eq_mul] at this
    omega
  obtain ⟨S, huS, hSB, hS⟩ := exists_subsuperset_card_eq (s := {u}) (t := nb Gᶜ v) (n := 5)
    (singleton_subset_iff.mpr hu) (by simp) (by omega)
  have huS' : u ∈ S := huS (mem_singleton_self u)
  have hdeg : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      Gᶜ.Adj x y ∨ Gᶜ.Adj x z := by
    intro x hx y hy z hz hxy hxz hyz
    by_contra hcon
    simp only [not_or, SimpleGraph.compl_adj, not_and, not_not] at hcon
    have hxy' := hcon.1 hxy
    have hxz' := hcon.2 hxz
    obtain ⟨a, ha⟩ : (redA G v y).Nonempty := by
      rw [← card_pos]
      have := h2 y (hSB hy)
      omega
    obtain ⟨b, hb⟩ : ((redA G v z).erase a).Nonempty := by
      rw [← card_pos]
      have := pred_card_le_card_erase (s := redA G v z) (a := a)
      have := h2 z (hSB hz)
      omega
    obtain ⟨hba, hb⟩ := mem_erase.mp hb
    have ha' := mem_redA.mp ha
    have hb' := mem_redA.mp hb
    exact hno (path_BBB (by omega) (hSB hy) (hSB hx) (hSB hz) hyz hxy'.symm hxz'
      (mem_nb.mpr ha'.1) (mem_nb.mpr hb'.1) ha'.2 hb'.2 (Ne.symm hba))
  obtain ⟨w₁, w₂, w₃, w₄, h1, h2', h3, h4, hnd, a1, a2, a3, a4⟩ :=
    ham_path_K5_minus_matching Gᶜ S hS huS' hdeg
  obtain ⟨-, m2, m3, m4, -, n6, n7, -, n9, -⟩ := nodup5_ne hnd
  have hP : k ≤ (blueA G v u).card := by
    have := card_redA_add_blueA (G := G) (v := v) u
    omega
  refine hasC6k_mk a1 a2 a3 a4 (mem_nb.mp (hSB h4)).symm (mem_nb.mp hu) m2 m3 m4 n6 n7
    (Ne.symm (ne_of_mem_nb_compl (hSB h1))) n9 (Ne.symm (ne_of_mem_nb_compl (hSB h2')))
    (Ne.symm (ne_of_mem_nb_compl (hSB h3))) _ hP ?_ ?_
  · intro p hp
    obtain ⟨hvp, hup⟩ := mem_blueA.mp hp
    exact cadj (Ne.symm (ne_AB (mem_nb.mpr hvp) hu)) hup
  · intro p hp
    have hpA : p ∈ nb G v := blueA_subset u hp
    exact ⟨ne_AB hpA (hSB h1), ne_AB hpA (hSB h2'), ne_AB hpA (hSB h3), ne_AB hpA (hSB h4),
      Ne.symm (ne_of_mem_nb hpA)⟩

/-- In the case `e ≥ k - 1`, some `w ∈ A` has red degree at most `k - 1`. -/
theorem exists_low_deg (hk : 6 ≤ k) (hA : 2 * k + 1 ≤ (nb G v).card)
    (hB : (nb Gᶜ v).card ≤ 3)
    (noAP5 : ∀ {a x y z b : V}, a ∈ nb G v → b ∈ nb G v → a ≠ b → G.Adj a x → G.Adj x y →
      G.Adj y z → G.Adj z b → a ≠ y → a ≠ z → x ≠ z → x ≠ b → y ≠ b → v ≠ x → v ≠ y →
      v ≠ z → False) :
    ∃ w ∈ nb G v, (nb G w).card + 1 ≤ k := by
  have noABA : ∀ {p y q β γ : V}, p ∈ nb G v → y ∈ nb G v → q ∈ nb G v → β ∈ nb Gᶜ v →
      γ ∈ nb Gᶜ v → p ≠ y → p ≠ q → y ≠ q → β ≠ γ → G.Adj p β → G.Adj y β → G.Adj y γ →
      G.Adj q γ → False := by
    intro p y q β γ hp hy hq hβ hγ hpy hpq hyq hβγ h1 h2 h3 h4
    exact noAP5 hp hq hpq h1 h2.symm h3 h4.symm hpy (ne_AB hp hγ) hβγ (Ne.symm (ne_AB hq hβ))
      hyq (ne_of_mem_nb_compl hβ) (ne_of_mem_nb hy) (ne_of_mem_nb_compl hγ)
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V,
      Y = (nb G v).filter (fun w => 2 ≤ ((nb Gᶜ v).filter (G.Adj w)).card) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : Finset V,
      A' = (nb G v).filter (fun w => ¬ 2 ≤ ((nb Gᶜ v).filter (G.Adj w)).card) := ⟨_, rfl⟩
  have mem_Y : ∀ {w}, w ∈ Y ↔ w ∈ nb G v ∧ 2 ≤ ((nb Gᶜ v).filter (G.Adj w)).card := by
    intro w
    rw [hY, mem_filter]
  have mem_A' : ∀ {w}, w ∈ A' ↔ w ∈ nb G v ∧ ¬ 2 ≤ ((nb Gᶜ v).filter (G.Adj w)).card := by
    intro w
    rw [hA', mem_filter]
  have hpart : Y.card + A'.card = (nb G v).card := by
    rw [hY, hA']
    exact card_filter_add_card_filter_not _
  -- `|Y| ≤ 3`
  have hY3 : Y.card ≤ 3 := by
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨y₁, hy₁⟩ : Y.Nonempty := by
      rw [← card_pos]
      omega
    obtain ⟨hy₁A, hy₁2⟩ := mem_Y.mp hy₁
    obtain ⟨b, b', hb, hb', hbb⟩ :=
      one_lt_card_iff.mp (show 1 < ((nb Gᶜ v).filter (G.Adj y₁)).card by omega)
    rw [mem_filter] at hb hb'
    have F : ∀ y ∈ Y, G.Adj y b ∨ G.Adj y b' := by
      intro y hy
      by_contra hc
      rw [not_or] at hc
      have hsub : (nb Gᶜ v).filter (G.Adj y) ⊆ ((nb Gᶜ v).erase b).erase b' := by
        intro t ht
        rw [mem_filter] at ht
        rw [mem_erase, mem_erase]
        refine ⟨fun h => hc.2 ?_, fun h => hc.1 ?_, ht.1⟩
        · rw [← h]
          exact ht.2
        · rw [← h]
          exact ht.2
      have := card_le_card hsub
      have h1 := card_erase_of_mem hb.1
      have h2 := card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hbb, hb'.1⟩)
      have := (mem_Y.mp hy).2
      omega
    have C : ∀ p ∈ Y.erase y₁, ∀ q ∈ Y.erase y₁, p ≠ q → G.Adj p b → G.Adj q b' → False := by
      intro p hp q hq hpq h1 h2
      obtain ⟨hpy, hp⟩ := mem_erase.mp hp
      obtain ⟨hqy, hq⟩ := mem_erase.mp hq
      exact noABA (mem_Y.mp hp).1 hy₁A (mem_Y.mp hq).1 hb.1 hb'.1 hpy hpq (Ne.symm hqy) hbb
        h1 hb.2 hb'.2 h2
    have h3 : 2 < (Y.erase y₁).card := by
      rw [card_erase_of_mem hy₁]
      omega
    have U : ∃ β ∈ nb Gᶜ v, ∃ β' ∈ nb Gᶜ v, β ≠ β' ∧
        ∀ q ∈ Y.erase y₁, G.Adj q β ∧ ¬ G.Adj q β' := by
      by_cases hex : ∃ p ∈ Y.erase y₁, G.Adj p b
      · obtain ⟨p, hp, hpb⟩ := hex
        have notb' : ∀ q ∈ Y.erase y₁, ¬ G.Adj q b' := by
          intro q hq hqb'
          by_cases hpq : p = q
          · subst hpq
            obtain ⟨p', hp', hp'p⟩ : ∃ p' ∈ Y.erase y₁, p' ≠ p := by
              obtain ⟨c, d, hc, hd, hcd⟩ :=
                one_lt_card_iff.mp (show 1 < (Y.erase y₁).card by omega)
              by_cases hcp : c = p
              · exact ⟨d, hd, fun h => hcd (hcp.trans h.symm)⟩
              · exact ⟨c, hc, hcp⟩
            have hp'b' : ¬ G.Adj p' b' := fun h => C p hp p' hp' (Ne.symm hp'p) hpb h
            have hp'b : G.Adj p' b := (F p' (mem_of_mem_erase hp')).resolve_right hp'b'
            exact C p' hp' p hq hp'p hp'b hqb'
          · exact C p hp q hq hpq hpb hqb'
        exact ⟨b, hb.1, b', hb'.1, hbb, fun q hq =>
          ⟨(F q (mem_of_mem_erase hq)).resolve_right (notb' q hq), notb' q hq⟩⟩
      · simp only [not_exists, not_and] at hex
        exact ⟨b', hb'.1, b, hb.1, Ne.symm hbb, fun q hq =>
          ⟨(F q (mem_of_mem_erase hq)).resolve_left (hex q hq), hex q hq⟩⟩
    obtain ⟨β, hβ, β', hβ', hββ', hU⟩ := U
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := two_lt_card.mp h3
    have getc : ∀ q ∈ Y.erase y₁, ∃ c ∈ nb Gᶜ v, c ≠ β ∧ c ≠ β' ∧ G.Adj q c := by
      intro q hq
      have h2q := (mem_Y.mp (mem_of_mem_erase hq)).2
      obtain ⟨c, hc⟩ : (((nb Gᶜ v).filter (G.Adj q)).erase β).Nonempty := by
        rw [← card_pos]
        have := pred_card_le_card_erase (s := (nb Gᶜ v).filter (G.Adj q)) (a := β)
        omega
      obtain ⟨hcβ, hc⟩ := mem_erase.mp hc
      rw [mem_filter] at hc
      refine ⟨c, hc.1, hcβ, fun h => (hU q hq).2 ?_, hc.2⟩
      rw [← h]
      exact hc.2
    have hsmall : (((nb Gᶜ v).erase β).erase β').card ≤ 1 := by
      have h1 := card_erase_of_mem hβ
      have h2 := card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hββ', hβ'⟩)
      omega
    obtain ⟨c, hcB, hcβ, hcβ', hc2⟩ := getc p₂ hp₂
    obtain ⟨c', hc'B, hc'β, hc'β', hc3⟩ := getc p₃ hp₃
    have hcc : c' = c := card_le_one.mp hsmall c'
      (mem_erase.mpr ⟨hc'β', mem_erase.mpr ⟨hc'β, hc'B⟩⟩) c
      (mem_erase.mpr ⟨hcβ', mem_erase.mpr ⟨hcβ, hcB⟩⟩)
    rw [hcc] at hc3
    exact noABA (mem_Y.mp (mem_of_mem_erase hp₁)).1 (mem_Y.mp (mem_of_mem_erase hp₂)).1
      (mem_Y.mp (mem_of_mem_erase hp₃)).1 hβ hcB h12 h13 h23 (Ne.symm hcβ) (hU p₁ hp₁).1
      (hU p₂ hp₂).1 hc2 hc3
  -- Suppose every `w ∈ A` has red degree at least `k`.
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have dA' : ∀ w ∈ A', k - 2 ≤ (redA G v w).card := by
    intro w hw
    obtain ⟨hwA, hw2⟩ := mem_A'.mp hw
    have := card_nb_le_split G v w
    have := hcon w hwA
    omega
  have hA'1 : ∀ w ∈ A', (A'.filter (G.Adj w)).card ≤ 1 := by
    intro w hw
    rw [card_le_one]
    intro n₁ hn₁ n₂ hn₂
    by_contra hne
    rw [mem_filter] at hn₁ hn₂
    have hwA := (mem_A'.mp hw).1
    have hn₁A := (mem_A'.mp hn₁.1).1
    have hn₂A := (mem_A'.mp hn₂.1).1
    have d1 := dA' n₁ hn₁.1
    have d2 := dA' n₂ hn₂.1
    obtain ⟨z, hz⟩ : (redA G v n₁ \ {w, n₂}).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff ({w, n₂} : Finset V) (redA G v n₁)
      have : ({w, n₂} : Finset V).card ≤ 2 := card_le_two
      omega
    obtain ⟨hz1, hz2⟩ := mem_sdiff.mp hz
    rw [mem_insert, mem_singleton, not_or] at hz2
    obtain ⟨x, hx⟩ : (redA G v n₂ \ {w, n₁, z}).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff ({w, n₁, z} : Finset V) (redA G v n₂)
      have : ({w, n₁, z} : Finset V).card ≤ 3 := card_le_three
      omega
    obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
    rw [mem_insert, mem_insert, mem_singleton, not_or, not_or] at hx2
    have hz1' := mem_redA.mp hz1
    have hx1' := mem_redA.mp hx1
    exact noAP5 (mem_nb.mpr hx1'.1) (mem_nb.mpr hz1'.1) hx2.2.2 hx1'.2.symm hn₂.2.symm hn₁.2
      hz1'.2 hx2.1 hx2.2.1 (Ne.symm hne) (Ne.symm hz2.2) (Ne.symm hz2.1) (ne_of_mem_nb hn₂A)
      (ne_of_mem_nb hwA) (ne_of_mem_nb hn₁A)
  have hYw : ∀ w ∈ A', Y ⊆ nb G w ∧ 3 ≤ Y.card := by
    intro w hw
    have h1 := hA'1 w hw
    have d := dA' w hw
    have hsub : redA G v w ⊆ A'.filter (G.Adj w) ∪ Y.filter (G.Adj w) := by
      intro a ha
      obtain ⟨hva, hwa⟩ := mem_redA.mp ha
      rw [mem_union, mem_filter, mem_filter]
      by_cases h2 : 2 ≤ ((nb Gᶜ v).filter (G.Adj a)).card
      · exact Or.inr ⟨mem_Y.mpr ⟨mem_nb.mpr hva, h2⟩, hwa⟩
      · exact Or.inl ⟨mem_A'.mpr ⟨mem_nb.mpr hva, h2⟩, hwa⟩
    have := card_le_card hsub
    have := card_union_le (A'.filter (G.Adj w)) (Y.filter (G.Adj w))
    have hYf : Y.filter (G.Adj w) = Y :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    refine ⟨fun y hy => ?_, by rw [← hYf]; omega⟩
    rw [← hYf, mem_filter] at hy
    exact mem_nb.mpr hy.2
  have hA'3 : 2 < A'.card := by omega
  obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h13, h23⟩ := two_lt_card.mp hA'3
  obtain ⟨hY1, hY3'⟩ := hYw w₁ hw₁
  obtain ⟨y₁, y₂, hy₁, hy₂, hyy⟩ := one_lt_card_iff.mp (show 1 < Y.card by omega)
  have nY : ∀ {w y : V}, w ∈ A' → y ∈ Y → w ≠ y := by
    intro w y hw hy h
    subst h
    exact (mem_A'.mp hw).2 (mem_Y.mp hy).2
  exact noAP5 (mem_A'.mp hw₁).1 (mem_A'.mp hw₃).1 h13 (mem_nb.mp (hY1 hy₁))
    (mem_nb.mp ((hYw w₂ hw₂).1 hy₁)).symm (mem_nb.mp ((hYw w₂ hw₂).1 hy₂))
    (mem_nb.mp ((hYw w₃ hw₃).1 hy₂)).symm h12 (nY hw₁ hy₂) hyy (Ne.symm (nY hw₃ hy₁)) h23
    (ne_of_mem_nb (mem_Y.mp hy₁).1) (ne_of_mem_nb (mem_A'.mp hw₂).1)
    (ne_of_mem_nb (mem_Y.mp hy₂).1)

/-- Case `e ≥ k - 1`. -/
theorem case_e_ge (hV : Fintype.card V = 2 * k + 5) (hk : 6 ≤ k) {e : ℕ}
    (hA : (nb G v).card = k + 2 + e) (he : k - 1 ≤ e) (hno : ¬ HasC6k G k) :
    HasC6k Gᶜ k := by
  have hsum := card_nb_add G v
  rw [hV] at hsum
  have noAP5 : ∀ {a x y z b : V}, a ∈ nb G v → b ∈ nb G v → a ≠ b → G.Adj a x → G.Adj x y →
      G.Adj y z → G.Adj z b → a ≠ y → a ≠ z → x ≠ z → x ≠ b → y ≠ b → v ≠ x → v ≠ y →
      v ≠ z → False := by
    intro a x y z b ha hb hab hax hxy hyz hzb hay haz hxz hxb hyb hvx hvy hvz
    refine hno (lemma_P (e := e) (by omega) (mem_nb.mp ha) (mem_nb.mp hb) hab hax hxy hyz hzb
      hay haz hxz hxb hyb hvx hvy hvz ?_)
    have : (({x, y, z} : Finset V) ∩ nb G v).card ≤ ({x, y, z} : Finset V).card :=
      card_le_card inter_subset_left
    have : ({x, y, z} : Finset V).card ≤ 3 := card_le_three
    omega
  obtain ⟨w, hwA, hwdeg⟩ := exists_low_deg hk (by omega) (by omega) noAP5
  have hwsum := card_nb_add G w
  rw [hV] at hwsum
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = ((nb G v).erase w).filter (fun a => ¬ G.Adj w a) :=
    ⟨_, rfl⟩
  have hUA : ∀ {a}, a ∈ U → a ∈ nb G v ∧ a ≠ w ∧ ¬ G.Adj w a := by
    intro a ha
    rw [hU, mem_filter, mem_erase] at ha
    exact ⟨ha.1.2, ha.1.1, ha.2⟩
  have hUcard : k + 2 ≤ U.card := by
    have hs := card_filter_add_card_filter_not (s := (nb G v).erase w) (G.Adj w)
    have he1 := card_erase_of_mem hwA
    have hsub : ((nb G v).erase w).filter (G.Adj w) ⊆ (nb G w).erase v := by
      intro a ha
      rw [mem_filter, mem_erase] at ha
      rw [mem_erase, mem_nb]
      exact ⟨fun h => ne_of_mem_nb ha.1.2 h.symm, ha.2⟩
    have := card_le_card hsub
    have := card_erase_of_mem (mem_nb.mpr (mem_nb.mp hwA).symm : v ∈ nb G w)
    rw [hU]
    omega
  rcases ramsey_P5_P5_finset G U (by omega) with
    ⟨a, b, c, d, f, ha, hb, hc, hd, hf, hnd, h1, h2, h3, h4⟩ |
    ⟨p, q, r, s, t, hp, hq, hr, hs, ht, hnd, h1, h2, h3, h4⟩
  · exfalso
    obtain ⟨-, n2, n3, n4, -, n6, n7, -, n9, -⟩ := nodup5_ne hnd
    exact noAP5 (hUA ha).1 (hUA hf).1 n4 h1 h2 h3 h4 n2 n3 n6 n7 n9
      (ne_of_mem_nb (hUA hb).1) (ne_of_mem_nb (hUA hc).1) (ne_of_mem_nb (hUA hd).1)
  · obtain ⟨-, n2, n3, n4, -, n6, n7, -, n9, -⟩ := nodup5_ne hnd
    have hP : k ≤ (nb Gᶜ w \ {p, q, r, s, t}).card := by
      have := le_card_sdiff ({p, q, r, s, t} : Finset V) (nb Gᶜ w)
      have : ({p, q, r, s, t} : Finset V).card ≤ 5 := card_le_five
      omega
    refine hasC6k_mk (cadj (Ne.symm (hUA hp).2.1) (hUA hp).2.2) h1 h2 h3 h4
      (cadj (hUA ht).2.1 fun h => (hUA ht).2.2 h.symm) (Ne.symm (hUA hq).2.1)
      (Ne.symm (hUA hr).2.1) (Ne.symm (hUA hs).2.1) n2 n3 n4 n6 n7 n9 _ hP ?_ ?_
    · intro x hx
      exact mem_nb.mp (mem_sdiff.mp hx).1
    · intro x hx
      have := (mem_sdiff.mp hx).2
      rw [mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at this
      simp only [not_or] at this
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩

/-- Regular case: if all red degrees are `k + 2` and there is no red `C₆^k`, every vertex of
`B` has at least `k + 1` red neighbours in `A`. -/
theorem reg_side (hV : Fintype.card V = 2 * k + 5) (hreg : ∀ u, (nb G u).card = k + 2)
    (hno : ¬ HasC6k G k) : ∀ x ∈ nb Gᶜ v, k + 1 ≤ (redA G v x).card := by
  have hsum := card_nb_add G v
  rw [hV, hreg v] at hsum
  have split : ∀ x ∈ nb Gᶜ v,
      (redA G v x).card + ((nb Gᶜ v).filter (G.Adj x)).card = k + 2 := by
    intro x hx
    rw [← hreg x]
    have hd : Disjoint (redA G v x) ((nb Gᶜ v).filter (G.Adj x)) := by
      rw [disjoint_left]
      intro a ha hb
      exact ne_AB (redA_subset x ha) (filter_subset _ _ hb) rfl
    rw [← card_union_of_disjoint hd]
    congr 1
    ext a
    rw [mem_union, mem_redA, mem_filter, mem_nb (G := G) (v := x)]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact h.2
    · intro h
      by_cases hva : v = a
      · subst hva
        exact absurd h.symm (mem_nb_compl.mp hx).2
      · rcases A_or_B (G := G) hva with h' | h'
        · exact Or.inl ⟨mem_nb.mp h', h⟩
        · exact Or.inr ⟨h', h⟩
  have pathL : ∀ {x y z a b : V}, x ∈ nb Gᶜ v → y ∈ nb Gᶜ v → z ∈ nb Gᶜ v → x ≠ z →
      G.Adj x y → G.Adj y z → a ∈ redA G v x → b ∈ redA G v z → a = b := by
    intro x y z a b hx hy hz hxz hxy hyz ha hb
    by_contra hab
    exact hno (path_BBB (by rw [hreg v]) hx hy hz hxz hxy hyz (redA_subset x ha)
      (redA_subset z hb) (mem_redA.mp ha).2 (mem_redA.mp hb).2 hab)
  have hMx : ∀ x ∈ nb Gᶜ v, (nb Gᶜ v).filter (G.Adj x) ⊆ (nb Gᶜ v).erase x := by
    intro x _ a ha
    rw [mem_filter] at ha
    exact mem_erase.mpr ⟨(G.ne_of_adj ha.2).symm, ha.1⟩
  have nonempty : ∀ x ∈ nb Gᶜ v, (redA G v x).Nonempty := by
    intro x hx
    rw [← card_pos]
    have := split x hx
    have := card_le_card (hMx x hx)
    rw [card_erase_of_mem hx] at this
    omega
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have hsx := split x hx
  obtain ⟨y₁, y₂, hy₁, hy₂, hyy⟩ :=
    one_lt_card_iff.mp (show 1 < ((nb Gᶜ v).filter (G.Adj x)).card by omega)
  rw [mem_filter] at hy₁ hy₂
  obtain ⟨a, ha⟩ := nonempty y₁ hy₁.1
  have hy₂a : ∀ b ∈ redA G v y₂, b = a := fun b hb =>
    (pathL hy₁.1 hx hy₂.1 hyy hy₁.2.symm hy₂.2 ha hb).symm
  have hy₁a : ∀ a' ∈ redA G v y₁, a' = a := by
    intro a' ha'
    obtain ⟨b, hb⟩ := nonempty y₂ hy₂.1
    rw [pathL hy₁.1 hx hy₂.1 hyy hy₁.2.symm hy₂.2 ha' hb, hy₂a b hb]
  have hc1 : (redA G v y₁).card ≤ 1 := by
    rw [card_le_one]
    intro a₁ h₁ a₂ h₂
    rw [hy₁a a₁ h₁, hy₁a a₂ h₂]
  have hall : ∀ w ∈ nb Gᶜ v, w ≠ y₁ → G.Adj y₁ w := by
    have hs := split y₁ hy₁.1
    have heq := eq_of_subset_of_card_le (hMx y₁ hy₁.1)
      (by rw [card_erase_of_mem hy₁.1]; omega)
    intro w hw hwy
    have : w ∈ (nb Gᶜ v).filter (G.Adj y₁) := by
      rw [heq]
      exact mem_erase.mpr ⟨hwy, hw⟩
    exact (mem_filter.mp this).2
  have haM : ∀ w ∈ nb Gᶜ v, G.Adj a w := by
    intro w hw
    by_cases h1 : w = y₁
    · rw [h1]
      exact (mem_redA.mp ha).2.symm
    by_cases h2 : w = y₂
    · obtain ⟨b, hb⟩ := nonempty y₂ hy₂.1
      rw [h2, ← hy₂a b hb]
      exact (mem_redA.mp hb).2.symm
    obtain ⟨c, hc⟩ := nonempty w hw
    obtain ⟨b, hb⟩ := nonempty y₂ hy₂.1
    have hcb := pathL hw hy₁.1 hy₂.1 h2 (hall w hw h1).symm (hall y₂ hy₂.1 (Ne.symm hyy)) hc hb
    rw [hcb, hy₂a b hb] at hc
    exact (mem_redA.mp hc).2.symm
  have hsub : insert v (nb Gᶜ v) ⊆ nb G a := by
    intro w hw
    rcases mem_insert.mp hw with hw | hw
    · rw [hw]
      exact mem_nb.mpr (mem_redA.mp ha).1.symm
    · exact mem_nb.mpr (haM w hw)
  have := card_le_card hsub
  rw [card_insert_of_notMem (fun h => ne_of_mem_nb_compl h rfl), hreg a] at this
  omega

/-- Case `e = 0`: the colouring is `(k+2)`-regular in both colours. -/
theorem case_e0 (hV : Fintype.card V = 2 * k + 5) (hk : 1 ≤ k) (hA : (nb G v).card = k + 2)
    (hmax : ∀ u, (nb G u).card ≤ k + 2 ∧ (nb Gᶜ u).card ≤ k + 2) (hno : ¬ HasC6k G k) :
    HasC6k Gᶜ k := by
  by_contra hno'
  have hreg : ∀ u, (nb G u).card = k + 2 := by
    intro u
    have h1 := card_nb_add G u
    rw [hV] at h1
    have := hmax u
    omega
  have hreg' : ∀ u, (nb Gᶜ u).card = k + 2 := by
    intro u
    have h1 := card_nb_add G u
    rw [hV] at h1
    have := hmax u
    omega
  have hred := reg_side (v := v) hV hreg hno
  have hblue := reg_side (G := Gᶜ) (v := v) hV hreg' hno'
  rw [compl_compl] at hblue
  have hswap : ∑ w ∈ nb G v, (redA Gᶜ v w).card = ∑ x ∈ nb Gᶜ v, (blueA G v x).card := by
    simp only [redA, blueA, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => sum_congr rfl fun w hw => ?_
    have hiff : Gᶜ.Adj w x ↔ ¬ G.Adj x w := by
      rw [SimpleGraph.compl_adj]
      constructor
      · intro h h'
        exact h.2 h'.symm
      · intro h
        exact ⟨ne_AB hw hx, fun h' => h h'.symm⟩
    by_cases h : G.Adj x w
    · rw [if_neg (fun h' => (hiff.mp h') h), if_neg (not_not.mpr h)]
    · rw [if_pos (hiff.mpr h), if_pos h]
  have htot : ∑ x ∈ nb Gᶜ v, ((redA G v x).card + (blueA G v x).card) =
      (k + 2) * (k + 2) := by
    rw [sum_congr rfl (fun x _ => card_redA_add_blueA (G := G) (v := v) x), sum_const,
      smul_eq_mul, hreg' v, hA]
  rw [sum_add_distrib] at htot
  have hr : (k + 2) * (k + 1) ≤ ∑ x ∈ nb Gᶜ v, (redA G v x).card := by
    calc (k + 2) * (k + 1) = ∑ _x ∈ nb Gᶜ v, (k + 1) := by
          rw [sum_const, smul_eq_mul, hreg' v]
      _ ≤ _ := sum_le_sum hred
  have hb : (k + 2) * (k + 1) ≤ ∑ w ∈ nb G v, (redA Gᶜ v w).card := by
    calc (k + 2) * (k + 1) = ∑ _w ∈ nb G v, (k + 1) := by rw [sum_const, smul_eq_mul, hA]
      _ ≤ _ := sum_le_sum hblue
  rw [hswap] at hb
  nlinarith

theorem core (hk : 6 ≤ k) (hV : Fintype.card V = 2 * k + 5)
    (hmax : ∀ u, (nb G u).card ≤ (nb G v).card ∧ (nb Gᶜ u).card ≤ (nb G v).card) :
    HasC6k G k ∨ HasC6k Gᶜ k := by
  have hsum := card_nb_add G v
  rw [hV] at hsum
  have hAB := (hmax v).2
  obtain ⟨e, he⟩ : ∃ e, (nb G v).card = k + 2 + e := ⟨(nb G v).card - (k + 2), by omega⟩
  by_cases hno : HasC6k G k
  · exact Or.inl hno
  right
  rcases Nat.lt_or_ge e 1 with h0 | h1
  · exact case_e0 (v := v) hV (by omega) (by omega)
      (fun u => ⟨by have := (hmax u).1; omega, by have := (hmax u).2; omega⟩) hno
  rcases Nat.lt_or_ge e (k - 1) with hmid | hhigh
  · by_cases hlow : ∃ u ∈ nb Gᶜ v, (redA G v u).card ≤ e
    · obtain ⟨u, hu, hRu⟩ := hlow
      exact case_low hV he h1 (by omega) hno hu hRu
    · simp only [not_exists, not_and, not_le] at hlow
      rcases Nat.lt_or_ge e 2 with he1 | he2
      · exact case_e1_high (v := v) hV hk (by omega) hno (fun w hw => by have := hlow w hw; omega)
      · exfalso
        have hs := sum_redA_le (e := e) (by omega) h1 hno (nb Gᶜ v) subset_rfl
          (fun w hw => by have := hlow w hw; omega)
        have hsum' : ∑ _w ∈ nb Gᶜ v, (e + 1) ≤ ∑ w ∈ nb Gᶜ v, (redA G v w).card :=
          sum_le_sum (fun w hw => hlow w hw)
        rw [sum_const, smul_eq_mul] at hsum'
        have hb4 : 4 ≤ (nb Gᶜ v).card := by omega
        have h4e : 4 * e ≤ (nb Gᶜ v).card * e := Nat.mul_le_mul_right e hb4
        have hAB' : (nb G v).card + (nb Gᶜ v).card = 2 * k + 4 := by omega
        nlinarith
  · exact case_e_ge (v := v) hV hk he (by omega) hno

end Upper

/-- Upper bound: every 2-colouring of `K_{2k+5}` contains a monochromatic `C₆^k` for `k ≥ 6`. -/
theorem ramsey_2k_add_5 (k : ℕ) (hk : 6 ≤ k) : RamseyPropC6k (2 * k + 5) k := by
  intro G
  obtain ⟨v, -, hv⟩ := exists_max_image (univ : Finset (Fin (2 * k + 5)))
    (fun u => max (nb G u).card (nb Gᶜ u).card) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hV : Fintype.card (Fin (2 * k + 5)) = 2 * k + 5 := Fintype.card_fin _
  by_cases h : (nb Gᶜ v).card ≤ (nb G v).card
  · have hm : max (nb G v).card (nb Gᶜ v).card = (nb G v).card := max_eq_left h
    refine core (v := v) hk hV (fun u => ?_)
    have hu : max (nb G u).card (nb Gᶜ u).card ≤ max (nb G v).card (nb Gᶜ v).card :=
      hv u (mem_univ u)
    rw [hm] at hu
    exact ⟨le_trans (le_max_left _ _) hu, le_trans (le_max_right _ _) hu⟩
  · have hm : max (nb G v).card (nb Gᶜ v).card = (nb Gᶜ v).card := max_eq_right (by omega)
    have := core (G := Gᶜ) (v := v) hk hV (fun u => by
      have hu : max (nb G u).card (nb Gᶜ u).card ≤ max (nb G v).card (nb Gᶜ v).card :=
        hv u (mem_univ u)
      rw [hm] at hu
      rw [compl_compl]
      exact ⟨le_trans (le_max_right _ _) hu, le_trans (le_max_left _ _) hu⟩)
    rw [compl_compl] at this
    exact this.symm

/-- `R(C₆^k) = 2k + 5` for every `k ≥ 6`. -/
theorem ramseyC6k_eq_2k_add_5 (k : ℕ) (hk : 6 ≤ k) : ramseyC6k k = 2 * k + 5 := by
  have hmem : 2 * k + 5 ∈ {N | RamseyPropC6k N k} := ramsey_2k_add_5 k hk
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra hlt
  rw [not_le] at hlt
  have h := Nat.sInf_mem ⟨_, hmem⟩
  exact not_ramsey_2k_add_4 k (ramseyPropC6k_mono (by omega) h)

/-! ## Star Ramsey numbers and the two conjectures -/

theorem ramseyPropStar_upper (k : ℕ) : RamseyPropStar (2 * k + 6) (k + 3) := by
  intro G
  have h := card_nb_add G (⟨0, by omega⟩ : Fin (2 * k + 6))
  rw [Fintype.card_fin] at h
  by_cases hr : k + 3 ≤ (nb G ⟨0, by omega⟩).card
  · obtain ⟨P, hP, hc⟩ := exists_subset_card_eq hr
    exact Or.inl ⟨_, P, hc, fun p hp => mem_nb.mp (hP hp)⟩
  · obtain ⟨P, hP, hc⟩ :=
      exists_subset_card_eq (show k + 3 ≤ (nb Gᶜ ⟨0, by omega⟩).card by omega)
    exact Or.inr ⟨_, P, hc, fun p hp => mem_nb.mp (hP hp)⟩

/-- Forward distance from `i` to `j` on the cycle `ℤ/n` (for `i, j < n`). -/
def fwd (n i j : ℕ) : ℕ := if i ≤ j then j - i else j + n - i

/-- The circulant graph on `Fin (2k+5)` joining vertices at cyclic distance at most `k/2 + 1`. -/
def circ (k : ℕ) : SimpleGraph (Fin (2 * k + 5)) where
  Adj i j := i ≠ j ∧ (fwd (2 * k + 5) i j ≤ k / 2 + 1 ∨ fwd (2 * k + 5) j i ≤ k / 2 + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem circ_adj {k : ℕ} {i j : Fin (2 * k + 5)} : (circ k).Adj i j ↔
    i ≠ j ∧ (fwd (2 * k + 5) i j ≤ k / 2 + 1 ∨ fwd (2 * k + 5) j i ≤ k / 2 + 1) := Iff.rfl

theorem card_nb_circ_le {k : ℕ} (hk : Even k) (i : Fin (2 * k + 5)) :
    (nb (circ k) i).card ≤ k + 2 := by
  obtain ⟨t, rfl⟩ := hk
  calc _ ≤ (range (t + t + 2)).card := by
        apply card_le_card_of_injOn (fun j : Fin (2 * (t + t) + 5) =>
          if fwd (2 * (t + t) + 5) i j ≤ (t + t) / 2 + 1 then fwd (2 * (t + t) + 5) i j - 1
          else fwd (2 * (t + t) + 5) i j - (t + t) - 3)
        · intro j hj
          rw [mem_coe, mem_nb, circ_adj] at hj
          rw [mem_coe, mem_range]
          dsimp only
          obtain ⟨hne, hj⟩ := hj
          have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
          have := i.isLt
          have := j.isLt
          unfold fwd at hj ⊢
          split_ifs at hj ⊢ <;> omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [mem_coe, mem_nb, circ_adj] at hj₁ hj₂
          obtain ⟨hne₁, hj₁⟩ := hj₁
          obtain ⟨hne₂, hj₂⟩ := hj₂
          have h1 : (i : ℕ) ≠ j₁ := fun h => hne₁ (Fin.ext h)
          have h2 : (i : ℕ) ≠ j₂ := fun h => hne₂ (Fin.ext h)
          have := i.isLt
          have := j₁.isLt
          have := j₂.isLt
          apply Fin.ext
          simp only at h
          unfold fwd at hj₁ hj₂ h
          split_ifs at hj₁ hj₂ h <;> omega
    _ = t + t + 2 := card_range _

theorem card_nb_circ_compl_le {k : ℕ} (hk : Even k) (i : Fin (2 * k + 5)) :
    (nb (circ k)ᶜ i).card ≤ k + 2 := by
  obtain ⟨t, rfl⟩ := hk
  calc _ ≤ (range (t + t + 2)).card := by
        apply card_le_card_of_injOn (fun j : Fin (2 * (t + t) + 5) =>
          fwd (2 * (t + t) + 5) i j - ((t + t) / 2 + 2))
        · intro j hj
          rw [mem_coe, mem_nb_compl, circ_adj] at hj
          rw [mem_coe, mem_range]
          dsimp only
          obtain ⟨hne, hj⟩ := hj
          have hj' := fun h => hj ⟨hne, h⟩
          simp only [imp_false, not_or, not_le] at hj'
          have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
          have := i.isLt
          have := j.isLt
          unfold fwd at hj' ⊢
          split_ifs at hj' ⊢ <;> omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [mem_coe, mem_nb_compl, circ_adj] at hj₁ hj₂
          obtain ⟨hne₁, hj₁⟩ := hj₁
          obtain ⟨hne₂, hj₂⟩ := hj₂
          have hj₁' := fun h => hj₁ ⟨hne₁, h⟩
          have hj₂' := fun h => hj₂ ⟨hne₂, h⟩
          simp only [imp_false, not_or, not_le] at hj₁' hj₂'
          have h1 : (i : ℕ) ≠ j₁ := fun h => hne₁ (Fin.ext h)
          have h2 : (i : ℕ) ≠ j₂ := fun h => hne₂ (Fin.ext h)
          have := i.isLt
          have := j₁.isLt
          have := j₂.isLt
          apply Fin.ext
          simp only at h
          unfold fwd at hj₁' hj₂' h
          split_ifs at hj₁' hj₂' h <;> omega
    _ = t + t + 2 := card_range _

/-- For even `k`, the circulant colouring of `K_{2k+5}` has no monochromatic `K_{1,k+3}`. -/
theorem not_ramseyPropStar (k : ℕ) (hk : Even k) : ¬ RamseyPropStar (2 * k + 5) (k + 3) := by
  intro h
  rcases h (circ k) with ⟨v, P, hP, hPv⟩ | ⟨v, P, hP, hPv⟩
  · have := card_le_card (show P ⊆ nb (circ k) v from fun p hp => mem_nb.mpr (hPv p hp))
    have := card_nb_circ_le hk v
    omega
  · have := card_le_card (show P ⊆ nb (circ k)ᶜ v from fun p hp => mem_nb.mpr (hPv p hp))
    have := card_nb_circ_compl_le hk v
    omega

/-- `R(K_{1,k+3}) = 2k + 6` for even `k` (Harary's theorem in this case). -/
theorem ramseyStar_eq (k : ℕ) (hk : Even k) : ramseyStar (k + 3) = 2 * k + 6 := by
  have hmem : 2 * k + 6 ∈ {N | RamseyPropStar N (k + 3)} := ramseyPropStar_upper k
  apply le_antisymm (Nat.sInf_le hmem)
  by_contra hlt
  rw [not_le] at hlt
  have h := Nat.sInf_mem ⟨_, hmem⟩
  exact not_ramseyPropStar k hk (ramseyPropStar_mono (by omega) h)

theorem ramseyC6k_ne_2k_add_6 (k : ℕ) (hk : 6 ≤ k) : ramseyC6k k ≠ 2 * k + 6 := by
  rw [ramseyC6k_eq_2k_add_5 k hk]
  omega

theorem ramseyC6k_ne_ramseyStar (k : ℕ) (hk : 6 ≤ k) (he : Even k) :
    ramseyC6k k ≠ ramseyStar (k + 3) := by
  rw [ramseyC6k_eq_2k_add_5 k hk, ramseyStar_eq k he]
  omega

/-- Conjecture 4.1 (`R(C₆^k) = 2k + 6` for every even `k ≥ 2`) is false. -/
theorem conjecture_4_1_false : ¬ ∀ k : ℕ, 2 ≤ k → Even k → ramseyC6k k = 2 * k + 6 :=
  fun h => ramseyC6k_ne_2k_add_6 6 le_rfl (h 6 (by norm_num) ⟨3, rfl⟩)

/-- Conjecture 4.2 at `n = 6` (`R(C₆^k) = R(K_{1,k+3})` for every `k ≥ 3`) is false. -/
theorem conjecture_4_2_false : ¬ ∀ k : ℕ, 3 ≤ k → ramseyC6k k = ramseyStar (k + 3) :=
  fun h => ramseyC6k_ne_ramseyStar 6 le_rfl ⟨3, rfl⟩ (h 6 (by norm_num))

end LowKapbasovRamseyC6k
