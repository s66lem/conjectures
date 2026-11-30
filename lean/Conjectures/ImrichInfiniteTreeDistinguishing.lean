import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Distinguishing infinite trees: a counterexample to Conjecture 4.3

W. Imrich, R. Kalinowski, F. Lehner, M. Pilśniak and M. Stawiski, *Distinguishing finite and
infinite trees of arbitrary cardinality*, Ars Math. Contemp., doi:10.26493/1855-3974.3485.2c5
(arXiv:2506.14402, Conjecture 10), conjecture that a tree `T` is 2-distinguishable if and only if
for every vertex `w` and neighbour `x`, `μ(x) ≤ a(T_x)` when `T_x` is finite and
`μ(x) ≤ 2 ^ |T_x|` when `T_x` is infinite.

* `lemma1_mu_le_a`: in every 2-distinguishable acyclic graph, `μ(w, x) ≤ a(T_x)` for all
  branches, finite or infinite. Hence the "only if" direction holds (`conjecture_only_if`).
* `theorem2`: if `Aut(T)` fixes a vertex or leaves an edge invariant, then `T` is
  2-distinguishable if and only if `μ(w, x) ≤ a(T_x)` for every vertex `w` and neighbour `x`.
* `conjecture_4_3_false`: the "if" direction fails for the countable tree `T` obtained by joining
  a vertex `w` to the roots of three copies of `Y`, where `Y` has `2 ^ n` pendant paths on `n`
  vertices at its root for every `n ≥ 1`.
-/

namespace ImrichInfiniteTreeDistinguishing

open SimpleGraph Cardinal

universe u

/-! ## Definitions -/

section Definitions

variable {V : Type u} (G : SimpleGraph V)

/-- `S` distinguishes `G`: the identity is the only automorphism preserving `S` setwise. -/
def IsDistinguishing (S : Set V) : Prop :=
  ∀ φ : G ≃g G, (∀ v, φ v ∈ S ↔ v ∈ S) → ∀ v, φ v = v

/-- `G` has a distinguishing 2-colouring. -/
def Is2Distinguishable : Prop :=
  ∃ S : Set V, IsDistinguishing G S

/-- `S` distinguishes the rooted graph `(G, r)`: only the identity of `Aut(G, r)` preserves `S`. -/
def IsRootedDistinguishing (r : V) (S : Set V) : Prop :=
  ∀ φ : G ≃g G, φ r = r → (∀ v, φ v ∈ S ↔ v ∈ S) → ∀ v, φ v = v

/-- Two distinguishing sets of `(G, r)` are equivalent when some `φ ∈ Aut(G, r)` maps one onto
the other. -/
def orbitSetoid (r : V) : Setoid {S : Set V // IsRootedDistinguishing G r S} where
  r S T := ∃ φ : G ≃g G, φ r = r ∧ ∀ v, φ v ∈ T.1 ↔ v ∈ S.1
  iseqv :=
    { refl := fun _ => ⟨RelIso.refl _, rfl, fun _ => Iff.rfl⟩
      symm := by
        rintro S T ⟨φ, hr, h⟩
        refine ⟨φ.symm, φ.injective (by rw [RelIso.apply_symm_apply, hr]), fun v => ?_⟩
        have := h (φ.symm v)
        rw [RelIso.apply_symm_apply] at this
        exact this.symm
      trans := by
        rintro S T U ⟨φ, hφ, h⟩ ⟨ψ, hψ, h'⟩
        refine ⟨φ.trans ψ, by rw [RelIso.trans_apply, hφ, hψ], fun v => ?_⟩
        rw [RelIso.trans_apply, h', h] }

/-- `a(G, r)`: the number of `Aut(G, r)`-inequivalent distinguishing sets of `(G, r)`. -/
noncomputable def rootedA (r : V) : Cardinal :=
  #(Quotient (orbitSetoid G r))

/-- The vertex set of the branch `T_x` at `w`: the component of `G - w` containing `x`. -/
def branchSet (w x : V) : Set V :=
  {v | ∃ p : G.Walk x v, w ∉ p.support}

theorem mem_branchSet_self {w x : V} (h : G.Adj w x) : x ∈ branchSet G w x :=
  ⟨Walk.nil, by simpa using G.ne_of_adj h⟩

/-- The branch `T_x` at `w`, as an induced subgraph. -/
abbrev Branch (w x : V) : SimpleGraph (branchSet G w x) :=
  G.induce (branchSet G w x)

/-- The branches `(T_x, x)` and `(T_y, y)` at `w` are isomorphic as rooted graphs. -/
def RootedIso (w x y : V) : Prop :=
  ∃ φ : Branch G w x ≃g Branch G w y, ∀ v, (φ v : V) = y ↔ (v : V) = x

/-- The multiplicity `μ(w, x)`: the number of neighbours `y` of `w` with `(T_y, y) ≅ (T_x, x)`. -/
noncomputable def mu (w x : V) : Cardinal :=
  #{y // G.Adj w y ∧ RootedIso G w x y}

/-- `a(T_x)` for the branch `T_x` at `w`, rooted at `x`. -/
noncomputable def aBranch (w x : V) (h : G.Adj w x) : Cardinal :=
  rootedA (Branch G w x) ⟨x, mem_branchSet_self G h⟩

/-- The right-hand side of Conjecture 4.3. -/
def ConjCondition : Prop :=
  ∀ w x (h : G.Adj w x),
    ((branchSet G w x).Finite → mu G w x ≤ aBranch G w x h) ∧
    ((branchSet G w x).Infinite → mu G w x ≤ 2 ^ #(branchSet G w x))

end Definitions

/-- Conjecture 4.3 of Imrich, Kalinowski, Lehner, Pilśniak and Stawiski. -/
def Conjecture_4_3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.IsTree → (Is2Distinguishable G ↔ ConjCondition G)

/-! ## Branches in acyclic graphs -/

section Branches

variable {V : Type u} {G : SimpleGraph V}

theorem not_mem_branchSet_self (w x : V) : w ∉ branchSet G w x := by
  rintro ⟨p, hp⟩
  exact hp p.end_mem_support

theorem branchSet_closed {w x u v : V} (hu : u ∈ branchSet G w x) (huv : G.Adj u v)
    (hv : v ≠ w) : v ∈ branchSet G w x := by
  obtain ⟨p, hp⟩ := hu
  exact ⟨p.concat huv, by simp [Walk.support_concat, hp, Ne.symm hv]⟩

/-- Distinct neighbours of `w` lie in disjoint branches. -/
theorem branch_eq_of_mem (hG : G.IsAcyclic) {w x y v : V} (hx : G.Adj w x) (hy : G.Adj w y)
    (hvx : v ∈ branchSet G w x) (hvy : v ∈ branchSet G w y) : x = y := by
  obtain ⟨p, hp⟩ := hvx
  obtain ⟨q, hq⟩ := hvy
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hG hx
  rw [isBridge_iff_forall_walk_mem_edges] at hb
  have h := hb (Walk.cons hy (q.append p.reverse))
  rw [Walk.edges_cons, List.mem_cons, Walk.edges_append, List.mem_append] at h
  rcases h with h | h | h
  · exact Sym2.congr_right.mp h
  · exact absurd (q.fst_mem_support_of_mem_edges h) hq
  · exact absurd (p.reverse.fst_mem_support_of_mem_edges h) (by simpa using hp)

theorem eq_of_adj_mem_branch (hG : G.IsAcyclic) {w x u : V} (hx : G.Adj w x)
    (hu : u ∈ branchSet G w x) (hwu : G.Adj w u) : u = x :=
  (branch_eq_of_mem hG hx hwu hu (mem_branchSet_self G hwu)).symm

/-- The only edge leaving the branch `T_z` at `w` is `zw`. -/
theorem adj_branch_out_iff (hG : G.IsAcyclic) {w z u v : V} (hz : G.Adj w z)
    (hu : u ∈ branchSet G w z) (hv : v ∉ branchSet G w z) : G.Adj u v ↔ v = w ∧ u = z := by
  constructor
  · intro h
    by_cases hvw : v = w
    · rw [hvw] at h
      exact ⟨hvw, eq_of_adj_mem_branch hG hz hu h.symm⟩
    · exact absurd (branchSet_closed hu h hvw) hv
  · rintro ⟨rfl, rfl⟩
    exact hz.symm

theorem fix_iff_of_root {s : Set V} {H : SimpleGraph s} (ψ : H ≃g H) {x : V} (hx : x ∈ s)
    (hr : ψ ⟨x, hx⟩ = ⟨x, hx⟩) (v : s) : (ψ v : V) = x ↔ (v : V) = x := by
  constructor
  · intro h
    have : ψ v = ψ ⟨x, hx⟩ := by rw [hr]; exact Subtype.ext h
    rw [ψ.injective this]
  · intro h
    rw [show v = ⟨x, hx⟩ from Subtype.ext h, hr]

variable {w x y : V}

theorem symm_root {φ : Branch G w x ≃g Branch G w y} (hφ : ∀ v, (φ v : V) = y ↔ (v : V) = x) :
    ∀ v, (φ.symm v : V) = x ↔ (v : V) = y := by
  intro v
  have := hφ (φ.symm v)
  rw [RelIso.apply_symm_apply] at this
  exact this.symm

theorem rooted_comp {z : V} (ι : Branch G w x ≃g Branch G w y)
    (hι : ∀ v, (ι v : V) = y ↔ (v : V) = x) (χ : Branch G w x ≃g Branch G w x)
    (hχ : ∀ v, (χ v : V) = x ↔ (v : V) = x) (κ : Branch G w x ≃g Branch G w z)
    (hκ : ∀ v, (κ v : V) = z ↔ (v : V) = x) :
    ∀ v, ((ι.symm.trans (χ.trans κ)) v : V) = z ↔ (v : V) = y := by
  intro v
  rw [RelIso.trans_apply, RelIso.trans_apply, hκ, hχ]
  exact symm_root hι v

/-! ### Gluing a rooted isomorphism of branches into an automorphism -/

open Classical in
/-- Map `T_x` onto `T_y` by `φ`, `T_y` onto `T_x` by `φ⁻¹`, and fix everything else. When
`x = y` this extends a rooted automorphism of `T_x` by the identity. -/
noncomputable def glueFun (φ : Branch G w x ≃g Branch G w y) (v : V) : V :=
  if h : v ∈ branchSet G w x then (φ ⟨v, h⟩ : V)
  else if h' : v ∈ branchSet G w y then (φ.symm ⟨v, h'⟩ : V) else v

theorem glueFun_mem1 (φ : Branch G w x ≃g Branch G w y) {v : V} (h : v ∈ branchSet G w x) :
    glueFun φ v = φ ⟨v, h⟩ := by
  unfold glueFun; rw [dif_pos h]

theorem glueFun_mem2 (φ : Branch G w x ≃g Branch G w y) {v : V} (h : v ∉ branchSet G w x)
    (h' : v ∈ branchSet G w y) : glueFun φ v = φ.symm ⟨v, h'⟩ := by
  unfold glueFun; rw [dif_neg h, dif_pos h']

theorem glueFun_out (φ : Branch G w x ≃g Branch G w y) {v : V} (h : v ∉ branchSet G w x)
    (h' : v ∉ branchSet G w y) : glueFun φ v = v := by
  unfold glueFun; rw [dif_neg h, dif_neg h']

theorem glueFun_symm_glueFun (hG : G.IsAcyclic) (hx : G.Adj w x) (hy : G.Adj w y)
    (φ : Branch G w x ≃g Branch G w y) (v : V) : glueFun φ.symm (glueFun φ v) = v := by
  by_cases h1 : v ∈ branchSet G w x
  · rw [glueFun_mem1 φ h1, glueFun_mem1 φ.symm (φ ⟨v, h1⟩).2]
    simp
  · by_cases h2 : v ∈ branchSet G w y
    · have hz := (φ.symm ⟨v, h2⟩).2
      have hz' : (φ.symm ⟨v, h2⟩ : V) ∉ branchSet G w y := by
        intro hc
        have hxy := branch_eq_of_mem hG hx hy hz hc
        subst hxy
        exact h1 h2
      rw [glueFun_mem2 φ h1 h2, glueFun_mem2 φ.symm hz' hz]
      simp
    · rw [glueFun_out φ h1 h2, glueFun_out φ.symm h2 h1]

theorem glueFun_adj (hG : G.IsAcyclic) (hx : G.Adj w x) (hy : G.Adj w y)
    (φ : Branch G w x ≃g Branch G w y) (hφ : ∀ v, (φ v : V) = y ↔ (v : V) = x)
    {a b : V} (hab : G.Adj a b) : G.Adj (glueFun φ a) (glueFun φ b) := by
  have hwy : w ∉ branchSet G w y := not_mem_branchSet_self w y
  have hφ' := symm_root hφ
  by_cases ha1 : a ∈ branchSet G w x
  · by_cases hb1 : b ∈ branchSet G w x
    · rw [glueFun_mem1 φ ha1, glueFun_mem1 φ hb1]
      exact (φ.map_rel_iff (a := ⟨a, ha1⟩) (b := ⟨b, hb1⟩)).2 hab
    · obtain ⟨hbw, hax⟩ := (adj_branch_out_iff hG hx ha1 hb1).1 hab
      have hb2 : b ∉ branchSet G w y := by rw [hbw]; exact hwy
      rw [glueFun_mem1 φ ha1, glueFun_out φ hb1 hb2, (hφ ⟨a, ha1⟩).2 hax, hbw]
      exact hy.symm
  · by_cases ha2 : a ∈ branchSet G w y
    · by_cases hb1 : b ∈ branchSet G w x
      · obtain ⟨haw, -⟩ := (adj_branch_out_iff hG hx hb1 ha1).1 hab.symm
        rw [haw] at ha2
        exact absurd ha2 hwy
      · by_cases hb2 : b ∈ branchSet G w y
        · rw [glueFun_mem2 φ ha1 ha2, glueFun_mem2 φ hb1 hb2]
          exact (φ.symm.map_rel_iff (a := ⟨a, ha2⟩) (b := ⟨b, hb2⟩)).2 hab
        · obtain ⟨hbw, hay⟩ := (adj_branch_out_iff hG hy ha2 hb2).1 hab
          rw [glueFun_mem2 φ ha1 ha2, glueFun_out φ hb1 hb2, (hφ' ⟨a, ha2⟩).2 hay, hbw]
          exact hx.symm
    · by_cases hb1 : b ∈ branchSet G w x
      · obtain ⟨haw, hbx⟩ := (adj_branch_out_iff hG hx hb1 ha1).1 hab.symm
        rw [glueFun_out φ ha1 ha2, glueFun_mem1 φ hb1, (hφ ⟨b, hb1⟩).2 hbx, haw]
        exact hy
      · by_cases hb2 : b ∈ branchSet G w y
        · obtain ⟨haw, hby⟩ := (adj_branch_out_iff hG hy hb2 ha2).1 hab.symm
          rw [glueFun_out φ ha1 ha2, glueFun_mem2 φ hb1 hb2, (hφ' ⟨b, hb2⟩).2 hby, haw]
          exact hx
        · rw [glueFun_out φ ha1 ha2, glueFun_out φ hb1 hb2]
          exact hab

/-- The automorphism of `G` swapping `T_x` and `T_y` along a rooted isomorphism. -/
noncomputable def glue (hG : G.IsAcyclic) (hx : G.Adj w x) (hy : G.Adj w y)
    (φ : Branch G w x ≃g Branch G w y) (hφ : ∀ v, (φ v : V) = y ↔ (v : V) = x) : G ≃g G where
  toFun := glueFun φ
  invFun := glueFun φ.symm
  left_inv := glueFun_symm_glueFun hG hx hy φ
  right_inv := glueFun_symm_glueFun hG hy hx φ.symm
  map_rel_iff' {a b} := by
    refine ⟨fun h => ?_, fun h => glueFun_adj hG hx hy φ hφ h⟩
    change G.Adj (glueFun φ a) (glueFun φ b) at h
    have := glueFun_adj hG hy hx φ.symm (symm_root hφ) h
    rwa [glueFun_symm_glueFun hG hx hy φ, glueFun_symm_glueFun hG hx hy φ] at this

theorem glue_apply (hG : G.IsAcyclic) (hx : G.Adj w x) (hy : G.Adj w y)
    (φ : Branch G w x ≃g Branch G w y) (hφ : ∀ v, (φ v : V) = y ↔ (v : V) = x) (v : V) :
    glue hG hx hy φ hφ v = glueFun φ v := rfl

theorem glue_preserves (hG : G.IsAcyclic) (hx : G.Adj w x) (hy : G.Adj w y)
    (φ : Branch G w x ≃g Branch G w y) (hφ : ∀ v, (φ v : V) = y ↔ (v : V) = x) (S : Set V)
    (hφS : ∀ z, (φ z : V) ∈ S ↔ (z : V) ∈ S) : ∀ v, glue hG hx hy φ hφ v ∈ S ↔ v ∈ S := by
  intro v
  rw [glue_apply]
  by_cases h1 : v ∈ branchSet G w x
  · rw [glueFun_mem1 φ h1]
    exact hφS ⟨v, h1⟩
  · by_cases h2 : v ∈ branchSet G w y
    · rw [glueFun_mem2 φ h1 h2]
      have := hφS (φ.symm ⟨v, h2⟩)
      rw [RelIso.apply_symm_apply] at this
      exact this.symm
    · rw [glueFun_out φ h1 h2]

end Branches

/-! ## Lemma 1: necessity for every branch -/

section Necessity

variable {V : Type u} {G : SimpleGraph V}

/-- **Lemma 1.** In a 2-distinguishable acyclic graph, `μ(w, x) ≤ a(T_x)` for every vertex `w`
and neighbour `x`, whether `T_x` is finite or infinite. -/
theorem lemma1_mu_le_a (hG : G.IsAcyclic) (h2 : Is2Distinguishable G) {w x : V}
    (hx : G.Adj w x) : mu G w x ≤ aBranch G w x hx := by
  obtain ⟨S, hS⟩ := h2
  have hiso : ∀ t : {y // G.Adj w y ∧ RootedIso G w x y}, RootedIso G w x t.1 := fun t => t.2.2
  choose ι hι using hiso
  have hroot := mem_branchSet_self G hx
  have hdist : ∀ t, IsRootedDistinguishing (Branch G w x) ⟨x, hroot⟩ {v | (ι t v : V) ∈ S} := by
    intro t ψ hψr hψS
    have hψ := fix_iff_of_root ψ hroot hψr
    have hθ := rooted_comp (ι t) (hι t) ψ hψ (ι t) (hι t)
    have hθS : ∀ z, (((ι t).symm.trans (ψ.trans (ι t))) z : V) ∈ S ↔ (z : V) ∈ S := by
      intro z
      have := hψS ((ι t).symm z)
      simp only [Set.mem_ofPred_eq, RelIso.apply_symm_apply] at this
      rw [RelIso.trans_apply, RelIso.trans_apply]
      exact this
    have hfix := hS _ (glue_preserves hG t.2.1 t.2.1 _ hθ S hθS)
    intro v
    have h1 := hfix (ι t v)
    rw [glue_apply, glueFun_mem1 _ (ι t v).2, Subtype.coe_eta, RelIso.trans_apply,
      RelIso.trans_apply, RelIso.symm_apply_apply] at h1
    exact (ι t).injective (Subtype.ext h1)
  let F : {y // G.Adj w y ∧ RootedIso G w x y} → Quotient (orbitSetoid (Branch G w x) ⟨x, hroot⟩) :=
    fun t => Quotient.mk _ ⟨_, hdist t⟩
  have hF : Function.Injective F := by
    intro t t' htt'
    obtain ⟨χ, hχr, hχ⟩ := Quotient.exact htt'
    have hχ' := fix_iff_of_root χ hroot hχr
    have hφ := rooted_comp (ι t) (hι t) χ hχ' (ι t') (hι t')
    have hφS : ∀ z, (((ι t).symm.trans (χ.trans (ι t'))) z : V) ∈ S ↔ (z : V) ∈ S := by
      intro z
      have := hχ ((ι t).symm z)
      simp only [Set.mem_ofPred_eq, RelIso.apply_symm_apply] at this
      rw [RelIso.trans_apply, RelIso.trans_apply]
      exact this
    have hfix := hS _ (glue_preserves hG t.2.1 t'.2.1 _ hφ S hφS)
    have h1 := hfix t.1
    rw [glue_apply, glueFun_mem1 _ (mem_branchSet_self G t.2.1)] at h1
    exact Subtype.ext (h1.symm.trans ((hφ ⟨t.1, mem_branchSet_self G t.2.1⟩).2 rfl))
  exact Cardinal.mk_le_of_injective hF

/-- The "only if" direction of Conjecture 4.3 holds for every acyclic graph. -/
theorem conjecture_only_if (hG : G.IsAcyclic) (h2 : Is2Distinguishable G) :
    ConjCondition G := by
  intro w x hx
  have h := lemma1_mu_le_a hG h2 hx
  refine ⟨fun _ => h, fun _ => h.trans ?_⟩
  exact Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans Cardinal.mk_set.le)

/-- In a countable graph the infinite clause of Conjecture 4.3 holds automatically. -/
theorem mu_le_of_countable [Countable V] {w x : V} (hB : (branchSet G w x).Infinite) :
    mu G w x ≤ 2 ^ #(branchSet G w x) := by
  have := hB.to_subtype
  exact ((Cardinal.mk_subtype_le _).trans (Cardinal.mk_le_aleph0.trans
    (Cardinal.aleph0_le_mk _))).trans (Cardinal.cantor _).le

theorem two_pow_le_rootedA {U : Type u} {H : SimpleGraph U} {r : U}
    (hrig : ∀ ψ : H ≃g H, ψ r = r → ∀ v, ψ v = v) : 2 ^ #U ≤ rootedA H r := by
  rw [← Cardinal.mk_set]
  refine Cardinal.mk_le_of_injective
    (f := fun S => Quotient.mk (orbitSetoid H r) ⟨S, fun ψ hψ _ => hrig ψ hψ⟩) ?_
  intro S T h
  obtain ⟨ψ, hψ, hST⟩ := Quotient.exact h
  ext v
  have := hST v
  rw [hrig ψ hψ v] at this
  exact this.symm

theorem RootedIso.finite {w x y : V} (h : RootedIso G w x y) (hx : (branchSet G w x).Finite) :
    (branchSet G w y).Finite := by
  obtain ⟨φ, -⟩ := h
  have := hx.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ φ.toEquiv)

theorem RootedIso.card_eq {w x y : V} (h : RootedIso G w x y) :
    #(branchSet G w x) = #(branchSet G w y) := by
  obtain ⟨φ, -⟩ := h
  exact Cardinal.mk_congr φ.toEquiv

end Necessity

/-! ## Theorem 2: sufficiency when `Aut(T)` fixes a vertex or an edge -/

section Corrected

variable {V : Type u} {G : SimpleGraph V}

theorem map_mem_branchSet (φ : G ≃g G) {w x v : V} (hv : v ∈ branchSet G w x) :
    φ v ∈ branchSet G (φ w) (φ x) := by
  obtain ⟨p, hp⟩ := hv
  refine ⟨p.map φ.toHom, ?_⟩
  rw [Walk.support_map, List.mem_map]
  rintro ⟨a, ha, hfa⟩
  have haw : a = w := φ.injective hfa
  rw [haw] at ha
  exact hp ha

/-- An automorphism maps the branch `T_x` at `w` onto the branch `T_{φ x}` at `φ w`. -/
def restrictBranch (φ : G ≃g G) {w x w' x' : V} (hw : φ w = w') (hx : φ x = x') :
    Branch G w x ≃g Branch G w' x' where
  toFun v := ⟨φ v, by subst hw hx; exact map_mem_branchSet φ v.2⟩
  invFun v := ⟨φ.symm v, by subst hw hx; simpa using map_mem_branchSet φ.symm v.2⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply _)
  right_inv v := Subtype.ext (φ.apply_symm_apply _)
  map_rel_iff' {a b} := φ.map_rel_iff (a := a.1) (b := b.1)

theorem restrictBranch_apply (φ : G ≃g G) {w x w' x' : V} (hw : φ w = w') (hx : φ x = x')
    (v : branchSet G w x) : (restrictBranch φ hw hx v : V) = φ v := rfl

theorem restrictBranch_root (φ : G ≃g G) {w x w' x' : V} (hw : φ w = w') (hx : φ x = x')
    (v : branchSet G w x) : (restrictBranch φ hw hx v : V) = x' ↔ (v : V) = x := by
  rw [restrictBranch_apply, ← hx, φ.apply_eq_iff_eq]

theorem rooted_trans3 {w a b b' : V} (ι : Branch G w a ≃g Branch G w b)
    (hι : ∀ v, (ι v : V) = b ↔ (v : V) = a) (ρ : Branch G w b ≃g Branch G w b')
    (hρ : ∀ v, (ρ v : V) = b' ↔ (v : V) = b) (κ : Branch G w a ≃g Branch G w b')
    (hκ : ∀ v, (κ v : V) = b' ↔ (v : V) = a) :
    ∀ u, ((ι.trans (ρ.trans κ.symm)) u : V) = a ↔ (u : V) = a := by
  intro u
  rw [RelIso.trans_apply, RelIso.trans_apply, symm_root hκ, hρ, hι]

/-- Every vertex other than `c` lies in the branch at `c` of some neighbour. -/
theorem exists_branch (hT : G.Connected) {c v : V} (hv : v ≠ c) :
    ∃ y, G.Adj c y ∧ v ∈ branchSet G c y := by
  classical
  obtain ⟨p⟩ := hT.preconnected c v
  have hq := p.bypass_isPath
  generalize hq' : p.bypass = q at hq
  cases q with
  | nil => exact absurd rfl hv
  | cons h r =>
    rw [Walk.cons_isPath_iff] at hq
    exact ⟨_, h, r, hq.2⟩

/-- The two sides of an edge cover the tree. -/
theorem mem_branch_or (hT : G.IsTree) {u v : V} (huv : G.Adj u v) (x : V) :
    x ∈ branchSet G v u ∨ x ∈ branchSet G u v := by
  classical
  by_cases hxu : x = u
  · left; rw [hxu]; exact mem_branchSet_self G huv.symm
  obtain ⟨y, hy, hx⟩ := exists_branch hT.connected hxu
  by_cases hyv : y = v
  · right; rw [← hyv]; exact hx
  left
  obtain ⟨p, hp⟩ := hx
  refine ⟨Walk.cons hy p, fun h => ?_⟩
  rw [Walk.support_cons, List.mem_cons] at h
  rcases h with h | h
  · exact G.ne_of_adj huv h.symm
  · have hvB : v ∈ branchSet G u y :=
      ⟨p.takeUntil v h, fun hu' => hp (p.support_takeUntil_subset_support h hu')⟩
    exact hyv (branch_eq_of_mem hT.isAcyclic hy huv hvB (mem_branchSet_self G huv))

/-- The two sides of an edge are disjoint. -/
theorem branch_disjoint (hT : G.IsTree) {u v x : V} (huv : G.Adj u v)
    (hA : x ∈ branchSet G v u) (hB : x ∈ branchSet G u v) : False := by
  obtain ⟨p, hp⟩ := hA
  obtain ⟨q, hq⟩ := hB
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  rw [isBridge_iff_forall_walk_mem_edges] at hb
  have h := hb (p.append q.reverse)
  rw [Walk.edges_append, List.mem_append] at h
  rcases h with h | h
  · exact hp (p.snd_mem_support_of_mem_edges h)
  · exact hq (by simpa using q.reverse.fst_mem_support_of_mem_edges h)

/-- Neighbours of `c` with rooted-isomorphic branches. -/
def twinSetoid (G : SimpleGraph V) (c : V) : Setoid {y // G.Adj c y} where
  r y y' := RootedIso G c y.1 y'.1
  iseqv :=
    { refl := fun _ => ⟨RelIso.refl _, fun _ => Iff.rfl⟩
      symm := fun ⟨φ, h⟩ => ⟨φ.symm, symm_root h⟩
      trans := fun ⟨φ, h⟩ ⟨ψ, h'⟩ => ⟨φ.trans ψ, fun v => by rw [RelIso.trans_apply, h', h]⟩ }

theorem theorem2_vertex (hT : G.IsTree) {c : V} (hc : ∀ φ : G ≃g G, φ c = c)
    (hcond : ∀ w x (h : G.Adj w x), mu G w x ≤ aBranch G w x h) : Is2Distinguishable G := by
  have hG := hT.isAcyclic
  have hrep : ∀ q : Quotient (twinSetoid G c),
      ∀ z : {y // Quotient.mk (twinSetoid G c) y = q}, RootedIso G c q.out.1 z.1.1 := by
    intro q z
    have : Quotient.mk (twinSetoid G c) q.out = Quotient.mk _ z.1 := by rw [Quotient.out_eq, z.2]
    exact Quotient.exact this
  have hemb : ∀ q : Quotient (twinSetoid G c),
      Nonempty ({y // Quotient.mk (twinSetoid G c) y = q} ↪
        Quotient (orbitSetoid (Branch G c q.out.1) ⟨q.out.1, mem_branchSet_self G q.out.2⟩)) := by
    intro q
    rw [← Cardinal.le_def]
    refine le_trans ?_ (hcond c q.out.1 q.out.2)
    refine Cardinal.mk_le_of_injective
      (f := fun z => (⟨z.1.1, z.1.2, hrep q z⟩ : {y // G.Adj c y ∧ RootedIso G c q.out.1 y})) ?_
    intro a b h
    have h' : a.1.1 = b.1.1 :=
      congrArg (fun t : {y // G.Adj c y ∧ RootedIso G c q.out.1 y} => t.1) h
    exact Subtype.ext (Subtype.ext h')
  have e := fun q => (hemb q).some
  choose ι hι using hrep
  obtain ⟨S, hSdef⟩ : ∃ S : Set V, ∀ v, v ∈ S ↔
      ∃ q, ∃ z : {y // Quotient.mk (twinSetoid G c) y = q},
        ∃ hv : v ∈ branchSet G c z.1.1, (ι q z).symm ⟨v, hv⟩ ∈ (e q z).out.1 :=
    ⟨_, fun _ => Iff.rfl⟩
  have hfact : ∀ q (z : {y // Quotient.mk (twinSetoid G c) y = q}) (u : branchSet G c q.out.1),
      (ι q z u : V) ∈ S ↔ u ∈ (e q z).out.1 := by
    intro q z u
    rw [hSdef]
    constructor
    · rintro ⟨q₁, ⟨⟨y₁, hy₁⟩, hq₁⟩, hv, hmem⟩
      obtain ⟨⟨z₁, hz₁⟩, hzq⟩ := z
      have hyy : y₁ = z₁ := branch_eq_of_mem hG hy₁ hz₁ hv (ι q ⟨⟨z₁, hz₁⟩, hzq⟩ u).2
      subst hyy hq₁ hzq
      simpa using hmem
    · intro hu
      exact ⟨q, z, (ι q z u).2, by simpa using hu⟩
  refine ⟨S, fun φ hφS => ?_⟩
  have hφc := hc φ
  have hadj : ∀ {y}, G.Adj c y → G.Adj c (φ y) := fun h => by
    have := φ.map_rel_iff.2 h
    rwa [hφc] at this
  -- Transport along `ι q z`, then `ρ`, then back along `ι q z'`.
  have hmove : ∀ q (z z' : {y // Quotient.mk (twinSetoid G c) y = q})
      (ρ : Branch G c z.1.1 ≃g Branch G c z'.1.1), (∀ x, (ρ x : V) = φ x) →
      ∀ u, ((ι q z).trans (ρ.trans (ι q z').symm)) u ∈ (e q z').out.1 ↔
        u ∈ (e q z).out.1 := by
    intro q z z' ρ hρ u
    rw [← hfact q z', ← hfact q z]
    have h1 : (ι q z' (((ι q z).trans (ρ.trans (ι q z').symm)) u) : V) = φ (ι q z u) := by
      rw [RelIso.trans_apply, RelIso.trans_apply, RelIso.apply_symm_apply, hρ]
    rw [h1]
    exact hφS _
  have hfixy : ∀ y (hy : G.Adj c y), φ y = y := by
    intro y hy
    have hρ := restrictBranch_root φ hφc (rfl : φ y = φ y)
    have htw : Quotient.mk (twinSetoid G c) ⟨φ y, hadj hy⟩ = Quotient.mk _ ⟨y, hy⟩ :=
      Quotient.sound ⟨(restrictBranch φ hφc rfl).symm, symm_root hρ⟩
    let q := Quotient.mk (twinSetoid G c) ⟨y, hy⟩
    let z : {y' // Quotient.mk (twinSetoid G c) y' = q} := ⟨⟨y, hy⟩, rfl⟩
    let z' : {y' // Quotient.mk (twinSetoid G c) y' = q} := ⟨⟨φ y, hadj hy⟩, htw⟩
    have hχ := rooted_trans3 (ι q z) (hι q z) (restrictBranch φ hφc rfl) hρ (ι q z') (hι q z')
    have heq : e q z = e q z' := by
      rw [← Quotient.out_eq (e q z), ← Quotient.out_eq (e q z')]
      exact Quotient.sound ⟨(ι q z).trans ((restrictBranch φ hφc rfl).trans (ι q z').symm),
        Subtype.ext ((hχ _).2 rfl), hmove q z z' (restrictBranch φ hφc rfl) (fun _ => rfl)⟩
    exact (congrArg (fun t => t.1.1) ((e q).injective heq)).symm
  have hfixB : ∀ y (hy : G.Adj c y) (v : V), v ∈ branchSet G c y → φ v = v := by
    intro y hy v hv
    let q := Quotient.mk (twinSetoid G c) ⟨y, hy⟩
    let z : {y' // Quotient.mk (twinSetoid G c) y' = q} := ⟨⟨y, hy⟩, rfl⟩
    have hρ := restrictBranch_root φ hφc (hfixy y hy)
    have hχ := rooted_trans3 (ι q z) (hι q z) (restrictBranch φ hφc (hfixy y hy)) hρ
      (ι q z) (hι q z)
    have hid := (e q z).out.2 ((ι q z).trans ((restrictBranch φ hφc (hfixy y hy)).trans
      (ι q z).symm)) (Subtype.ext ((hχ _).2 rfl))
      (hmove q z z (restrictBranch φ hφc (hfixy y hy)) (fun _ => rfl))
    have h2 := congrArg (ι q z) (hid ((ι q z).symm ⟨v, hv⟩))
    rw [RelIso.trans_apply, RelIso.trans_apply, RelIso.apply_symm_apply,
      RelIso.apply_symm_apply] at h2
    exact congrArg Subtype.val h2
  intro v
  by_cases hvc : v = c
  · rw [hvc, hφc]
  · obtain ⟨y, hy, hv⟩ := exists_branch hT.connected hvc
    exact hfixB y hy v hv

theorem nonempty_classes {w x : V} (hx : G.Adj w x) (h : mu G w x ≤ aBranch G w x hx) :
    Nonempty (Quotient (orbitSetoid (Branch G w x) ⟨x, mem_branchSet_self G hx⟩)) := by
  rw [← Cardinal.mk_ne_zero_iff]
  have h1 : (1 : Cardinal) ≤ mu G w x := Cardinal.one_le_iff_ne_zero.2
    (Cardinal.mk_ne_zero_iff.2 ⟨⟨x, hx, RelIso.refl _, fun _ => Iff.rfl⟩⟩)
  exact Cardinal.one_le_iff_ne_zero.1 (h1.trans h)

theorem theorem2_edge (hT : G.IsTree) {u v : V} (huv : G.Adj u v)
    (he : ∀ φ : G ≃g G, (φ u = u ∧ φ v = v) ∨ (φ u = v ∧ φ v = u))
    (hcond : ∀ w x (h : G.Adj w x), mu G w x ≤ aBranch G w x h) : Is2Distinguishable G := by
  have hu := mem_branchSet_self G huv.symm
  have hv := mem_branchSet_self G huv
  obtain ⟨X, hX⟩ := (nonempty_classes huv.symm (hcond v u huv.symm)).some.out
  -- A distinguishing set `Y` of `(T_v, v)` such that no rooted isomorphism `T_u → T_v` maps
  -- `X` onto `Y`.
  obtain ⟨Y, hY, hswap⟩ : ∃ Y : Set (branchSet G u v),
      IsRootedDistinguishing (Branch G u v) ⟨v, hv⟩ Y ∧
      ∀ ρ : Branch G v u ≃g Branch G u v, (∀ a, (ρ a : V) = v ↔ (a : V) = u) →
        ¬ ∀ a, ρ a ∈ Y ↔ a ∈ X := by
    by_cases hiso : ∃ ψ : Branch G v u ≃g Branch G u v, ∀ a, (ψ a : V) = v ↔ (a : V) = u
    · obtain ⟨ψ, hψ⟩ := hiso
      have hψr : ψ ⟨u, hu⟩ = ⟨v, hv⟩ := Subtype.ext ((hψ _).2 rfl)
      have hψr' : ψ.symm ⟨v, hv⟩ = ⟨u, hu⟩ := by rw [← hψr, RelIso.symm_apply_apply]
      refine ⟨{b | ψ.symm b ∉ X}, ?_, ?_⟩
      · intro θ hθr hθS
        have hid := hX (ψ.trans (θ.trans ψ.symm))
          (by rw [RelIso.trans_apply, RelIso.trans_apply, hψr, hθr, hψr'])
          (fun a => by
            have := hθS (ψ a)
            simp only [Set.mem_ofPred_eq, RelIso.symm_apply_apply] at this
            rw [RelIso.trans_apply, RelIso.trans_apply]
            exact not_iff_not.mp this)
        intro b
        have h2 := congrArg ψ (hid (ψ.symm b))
        rwa [RelIso.trans_apply, RelIso.trans_apply, RelIso.apply_symm_apply,
          RelIso.apply_symm_apply] at h2
      · intro ρ hρ hpres
        have hρr : ρ ⟨u, hu⟩ = ⟨v, hv⟩ := Subtype.ext ((hρ _).2 rfl)
        have h := hpres ⟨u, hu⟩
        rw [hρr, Set.mem_ofPred_eq, hψr'] at h
        by_cases hP : (⟨u, hu⟩ : branchSet G v u) ∈ X
        · exact h.2 hP hP
        · exact hP (h.1 hP)
    · obtain ⟨Y, hY⟩ := (nonempty_classes huv (hcond u v huv)).some.out
      exact ⟨Y, hY, fun ρ hρ _ => hiso ⟨ρ, hρ⟩⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Set V, ∀ x, x ∈ S ↔
      (∃ h : x ∈ branchSet G v u, (⟨x, h⟩ : branchSet G v u) ∈ X) ∨
      (∃ h : x ∈ branchSet G u v, (⟨x, h⟩ : branchSet G u v) ∈ Y) :=
    ⟨_, fun _ => Iff.rfl⟩
  have memA : ∀ a : branchSet G v u, (a : V) ∈ S ↔ a ∈ X := by
    intro a
    rw [hSdef]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, -⟩)
      · exact h
      · exact (branch_disjoint hT huv a.2 h).elim
    · exact fun h => Or.inl ⟨a.2, h⟩
  have memB : ∀ b : branchSet G u v, (b : V) ∈ S ↔ b ∈ Y := by
    intro b
    rw [hSdef]
    constructor
    · rintro (⟨h, -⟩ | ⟨_, h⟩)
      · exact (branch_disjoint hT huv h b.2).elim
      · exact h
    · exact fun h => Or.inr ⟨b.2, h⟩
  refine ⟨S, fun φ hφS => ?_⟩
  rcases he φ with ⟨hφu, hφv⟩ | ⟨hφu, hφv⟩
  · have hA := hX (restrictBranch φ hφv hφu) (Subtype.ext ((restrictBranch_root φ hφv hφu _).2 rfl))
      (fun a => (memA _).symm.trans ((hφS a).trans (memA a)))
    have hB := hY (restrictBranch φ hφu hφv) (Subtype.ext ((restrictBranch_root φ hφu hφv _).2 rfl))
      (fun b => (memB _).symm.trans ((hφS b).trans (memB b)))
    intro x
    rcases mem_branch_or hT huv x with h | h
    · exact congrArg Subtype.val (hA ⟨x, h⟩)
    · exact congrArg Subtype.val (hB ⟨x, h⟩)
  · exact (hswap (restrictBranch φ hφv hφu) (restrictBranch_root φ hφv hφu)
      (fun a => (memB _).symm.trans ((hφS a).trans (memA a)))).elim

/-- **Theorem 2.** If `Aut(T)` fixes a vertex or leaves an edge invariant, then `T` is
2-distinguishable if and only if `μ(w, x) ≤ a(T_x)` for every vertex `w` and neighbour `x`. -/
theorem theorem2 (hT : G.IsTree)
    (hAut : (∃ c, ∀ φ : G ≃g G, φ c = c) ∨
      ∃ u v, G.Adj u v ∧ ∀ φ : G ≃g G, (φ u = u ∧ φ v = v) ∨ (φ u = v ∧ φ v = u)) :
    Is2Distinguishable G ↔ ∀ w x (h : G.Adj w x), mu G w x ≤ aBranch G w x h := by
  refine ⟨fun h2 w x hx => lemma1_mu_le_a hT.isAcyclic h2 hx, fun hcond => ?_⟩
  rcases hAut with ⟨c, hc⟩ | ⟨u, v, huv, he⟩
  · exact theorem2_vertex hT hc hcond
  · exact theorem2_edge hT huv he hcond

end Corrected

/-! ## Trees given by a parent function -/

section Parent

variable {V : Type u} (par : V → Option V)

/-- The graph joining each vertex to its parent. -/
def parentGraph : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => par u = some v

/-- `anc m u` is the ancestor of `u` at distance `m`, if it exists. -/
def anc : ℕ → V → Option V
  | 0, u => some u
  | m + 1, u => (par u).bind (anc m)

/-- Descendants of `v`, including `v`. -/
def desc (v : V) : Set V :=
  {u | ∃ m, anc par m u = some v}

variable {par}

theorem parentGraph_adj {u v : V} :
    (parentGraph par).Adj u v ↔ u ≠ v ∧ (par u = some v ∨ par v = some u) :=
  SimpleGraph.fromRel_adj _ _ _

theorem anc_succ_of_par {u p : V} (h : par u = some p) (m : ℕ) :
    anc par (m + 1) u = anc par m p := by
  simp [anc, h]

theorem mem_desc_self (v : V) : v ∈ desc par v := ⟨0, rfl⟩

theorem mem_desc_of_par {u p v : V} (h : par u = some p) (hp : p ∈ desc par v) :
    u ∈ desc par v := by
  obtain ⟨m, hm⟩ := hp
  exact ⟨m + 1, by rw [anc_succ_of_par h]; exact hm⟩

theorem mem_desc_par {u p v : V} (h : par u = some p) (hu : u ∈ desc par v) (hne : u ≠ v) :
    p ∈ desc par v := by
  obtain ⟨m, hm⟩ := hu
  cases m with
  | zero => simp [anc] at hm; exact absurd hm hne
  | succ m => exact ⟨m, by rw [anc_succ_of_par h] at hm; exact hm⟩

variable (rk : V → ℕ) (hrk : ∀ u p, par u = some p → rk u = rk p + 1)
include hrk

theorem rk_of_anc {m : ℕ} {u v : V} (h : anc par m u = some v) : rk u = rk v + m := by
  induction m generalizing u with
  | zero => simp [anc] at h; subst h; simp
  | succ m ih =>
    cases hp : par u with
    | none => simp [anc, hp] at h
    | some p =>
      rw [anc_succ_of_par hp] at h
      have h1 := hrk u p hp
      have h2 := ih h
      omega

theorem par_not_mem_desc {u p : V} (h : par u = some p) : p ∉ desc par u := by
  rintro ⟨m, hm⟩
  have h1 := rk_of_anc rk hrk hm
  have h2 := hrk u p h
  omega

theorem adj_of_par {u p : V} (h : par u = some p) : (parentGraph par).Adj u p :=
  parentGraph_adj.2 ⟨fun e => by subst e; have := hrk _ _ h; omega, Or.inl h⟩

omit hrk in
theorem walk_stays_desc {u p : V} (h : par u = some p) {a b : V}
    (q : (parentGraph par).Walk a b) (ha : a ∈ desc par u) (hp : p ∉ q.support) :
    b ∈ desc par u := by
  induction q with
  | nil => exact ha
  | @cons a' c b' hac q ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hp
    refine ih ?_ hp.2
    rcases parentGraph_adj.1 hac with ⟨_, h1 | h1⟩
    · by_cases hau : a' = u
      · subst hau
        have : c = p := Option.some.inj (h1.symm.trans h)
        subst this
        exact absurd q.start_mem_support hp.2
      · exact mem_desc_par h1 ha hau
    · exact mem_desc_of_par h1 ha

omit hrk in
theorem walk_stays_out {u a b : V} (q : (parentGraph par).Walk a b) (ha : a ∉ desc par u)
    (hu : u ∉ q.support) : b ∉ desc par u := by
  induction q with
  | nil => exact ha
  | @cons a' c b' hac q ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hu
    refine ih ?_ hu.2
    intro hc
    rcases parentGraph_adj.1 hac with ⟨_, h1 | h1⟩
    · exact ha (mem_desc_of_par h1 hc)
    · have hcu : c ≠ u := fun e => hu.2 (by rw [← e]; exact q.start_mem_support)
      exact ha (mem_desc_par h1 hc hcu)

omit hrk in
theorem walk_del_stays_desc {u p : V} (h : par u = some p) {a b : V}
    (q : ((parentGraph par).deleteEdges {s(u, p)}).Walk a b) (ha : a ∈ desc par u) :
    b ∈ desc par u := by
  induction q with
  | nil => exact ha
  | @cons a' c b' hac q ih =>
    refine ih ?_
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hac
    rcases parentGraph_adj.1 hac.1 with ⟨_, h1 | h1⟩
    · by_cases hau : a' = u
      · subst hau
        have : c = p := Option.some.inj (h1.symm.trans h)
        subst this
        exact absurd rfl hac.2
      · exact mem_desc_par h1 ha hau
    · exact mem_desc_of_par h1 ha

theorem parentGraph_isAcyclic : (parentGraph par).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rcases parentGraph_adj.1 hab with ⟨_, h1 | h1⟩
  · rw [isBridge_iff]
    rintro ⟨q⟩
    exact par_not_mem_desc rk hrk h1 (walk_del_stays_desc h1 q (mem_desc_self a))
  · rw [Sym2.eq_swap, isBridge_iff]
    rintro ⟨q⟩
    exact par_not_mem_desc rk hrk h1 (walk_del_stays_desc h1 q (mem_desc_self b))

theorem exists_walk_to_anc (m : ℕ) {z v : V} (h : anc par m z = some v) :
    ∃ q : (parentGraph par).Walk z v,
      ∀ y ∈ q.support, (∃ a, anc par a z = some y) ∧ y ∈ desc par v := by
  induction m generalizing z with
  | zero =>
    simp [anc] at h
    subst h
    exact ⟨Walk.nil, fun y hy => by
      simp at hy; subst hy; exact ⟨⟨0, rfl⟩, mem_desc_self _⟩⟩
  | succ m ih =>
    cases hp : par z with
    | none => simp [anc, hp] at h
    | some p =>
      have h' := h
      rw [anc_succ_of_par hp] at h'
      obtain ⟨q, hq⟩ := ih h'
      refine ⟨Walk.cons (adj_of_par rk hrk hp) q, fun y hy => ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨⟨0, rfl⟩, ⟨m + 1, h⟩⟩
      · obtain ⟨⟨a, ha⟩, hd⟩ := hq y hy
        exact ⟨⟨a + 1, by rw [anc_succ_of_par hp]; exact ha⟩, hd⟩

variable (r : V) (hr : ∀ v, par v = none → v = r)
include hr

theorem exists_anc_root (n : ℕ) : ∀ z, rk z ≤ n → ∃ m, anc par m z = some r := by
  induction n with
  | zero =>
    intro z hz
    cases hp : par z with
    | none => exact ⟨0, by simp [anc, hr z hp]⟩
    | some p => have := hrk z p hp; omega
  | succ n ih =>
    intro z hz
    cases hp : par z with
    | none => exact ⟨0, by simp [anc, hr z hp]⟩
    | some p =>
      have := hrk z p hp
      obtain ⟨m, hm⟩ := ih p (by omega)
      exact ⟨m + 1, by rw [anc_succ_of_par hp]; exact hm⟩

theorem parentGraph_isTree : (parentGraph par).IsTree := by
  have hreach : ∀ z, (parentGraph par).Reachable z r := fun z => by
    obtain ⟨m, hm⟩ := exists_anc_root rk hrk r hr _ z le_rfl
    obtain ⟨q, -⟩ := exists_walk_to_anc rk hrk m hm
    exact ⟨q⟩
  exact ⟨{ preconnected := fun a b => (hreach a).trans (hreach b).symm, nonempty := ⟨r⟩ },
    parentGraph_isAcyclic rk hrk⟩

omit hr in
/-- The branch at `p` containing its child `u` consists of the descendants of `u`. -/
theorem branchSet_parent_child {u p : V} (h : par u = some p) :
    branchSet (parentGraph par) p u = desc par u := by
  ext z
  constructor
  · rintro ⟨q, hq⟩
    exact walk_stays_desc h q (mem_desc_self u) hq
  · rintro ⟨m, hm⟩
    obtain ⟨q, hq⟩ := exists_walk_to_anc rk hrk m hm
    refine ⟨q.reverse, fun hp => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hp
    exact par_not_mem_desc rk hrk h (hq p hp).2

/-- The branch at `u` containing its parent `p` consists of the non-descendants of `u`. -/
theorem branchSet_child_parent {u p : V} (h : par u = some p) :
    branchSet (parentGraph par) u p = (desc par u)ᶜ := by
  ext z
  constructor
  · rintro ⟨q, hq⟩
    exact walk_stays_out q (par_not_mem_desc rk hrk h) hq
  · intro hz
    obtain ⟨m1, h1⟩ := exists_anc_root rk hrk r hr _ p le_rfl
    obtain ⟨q1, hq1⟩ := exists_walk_to_anc rk hrk m1 h1
    obtain ⟨m2, h2⟩ := exists_anc_root rk hrk r hr _ z le_rfl
    obtain ⟨q2, hq2⟩ := exists_walk_to_anc rk hrk m2 h2
    refine ⟨q1.append q2.reverse, fun hu => ?_⟩
    rw [Walk.support_append, List.mem_append] at hu
    rcases hu with hu | hu
    · obtain ⟨a, ha⟩ := (hq1 u hu).1
      exact par_not_mem_desc rk hrk h ⟨a, ha⟩
    · rw [Walk.support_reverse] at hu
      obtain ⟨a, ha⟩ := (hq2 u (List.mem_reverse.mp (List.mem_of_mem_tail hu))).1
      exact hz ⟨a, ha⟩

end Parent

/-- A bijection commuting with the parent function is a graph automorphism. -/
def parentAut {V : Type u} {par : V → Option V} (f : V ≃ V)
    (hf : ∀ v, par (f v) = (par v).map f) : parentGraph par ≃g parentGraph par where
  toEquiv := f
  map_rel_iff' {a b} := by
    have key : ∀ x y : V, (par x).map f = some (f y) ↔ par x = some y := by
      intro x y
      cases par x <;> simp
    simp only [parentGraph_adj, hf, key, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-! ## The counterexample -/

/-- Vertices of `T`: the centre `w`, the copy roots `x_i`, and the vertex `j` of the `k`-th
pendant path on `n + 1` vertices in copy `i` (`j = 0` is adjacent to `x_i`). -/
inductive TV : Type
  | w : TV
  | root : Fin 3 → TV
  | path : Fin 3 → (n : ℕ) → Fin (2 ^ (n + 1)) → Fin (n + 1) → TV

namespace TV

def par : TV → Option TV
  | .w => none
  | .root _ => some .w
  | .path i _ _ ⟨0, _⟩ => some (.root i)
  | .path i n k ⟨j + 1, _⟩ => some (.path i n k ⟨j, by omega⟩)

def rk : TV → ℕ
  | .w => 0
  | .root _ => 1
  | .path _ _ _ j => j.val + 2

theorem rk_par : ∀ u p, par u = some p → rk u = rk p + 1
  | .w, _, h => by simp [par] at h
  | .root _, _, h => by simp [par] at h; subst h; rfl
  | .path _ _ _ ⟨0, _⟩, _, h => by simp [par] at h; subst h; rfl
  | .path _ _ _ ⟨j + 1, _⟩, _, h => by simp [par] at h; subst h; show j + 1 + 2 = j + 2 + 1; omega

theorem par_eq_none : ∀ v, par v = none → v = .w
  | .w, _ => rfl
  | .root _, h => by simp [par] at h
  | .path _ _ _ ⟨0, _⟩, h => by simp [par] at h
  | .path _ _ _ ⟨_ + 1, _⟩, h => by simp [par] at h

def code : TV → Option (Fin 3 × Option (Σ n : ℕ, Fin (2 ^ (n + 1)) × Fin (n + 1)))
  | .w => none
  | .root i => some (i, none)
  | .path i n k j => some (i, some ⟨n, k, j⟩)

theorem code_injective : Function.Injective code := by
  intro a b h
  cases a with
  | w => cases b <;> first | rfl | simp [code] at h
  | root i =>
    cases b with
    | w => simp [code] at h
    | root i' => simp [code] at h; rw [h]
    | path => simp [code] at h
  | path i n k j =>
    cases b with
    | w => simp [code] at h
    | root => simp [code] at h
    | path i' n' k' j' =>
      simp only [code, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, rfl, h⟩ := h
      simp only [heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

instance : Countable TV := code_injective.countable

end TV

open TV

/-- The tree `T`: three copies of `Y` with their roots joined to `w`. -/
abbrev Tg : SimpleGraph TV := parentGraph TV.par

theorem T_isTree : Tg.IsTree :=
  parentGraph_isTree TV.rk TV.rk_par TV.w TV.par_eq_none

theorem par_eq_root {y : TV} {i : Fin 3} (h : TV.par y = some (.root i)) :
    ∃ n k, y = .path i n k ⟨0, Nat.succ_pos n⟩ := by
  match y, h with
  | .w, h => simp [TV.par] at h
  | .root _, h => simp [TV.par] at h
  | .path _ n k ⟨0, _⟩, h => simp [TV.par] at h; subst h; exact ⟨n, k, rfl⟩
  | .path _ _ _ ⟨_ + 1, _⟩, h => simp [TV.par] at h

theorem par_eq_path {y : TV} {i : Fin 3} {n : ℕ} {k : Fin (2 ^ (n + 1))} {j : Fin (n + 1)}
    (h : TV.par y = some (.path i n k j)) :
    ∃ hj : j.val + 1 < n + 1, y = .path i n k ⟨j.val + 1, hj⟩ := by
  match y, h with
  | .w, h => simp [TV.par] at h
  | .root _, h => simp [TV.par] at h
  | .path _ _ _ ⟨0, _⟩, h => simp [TV.par] at h
  | .path i' n' k' ⟨j' + 1, hj'⟩, h =>
    simp only [TV.par, Option.some.injEq, TV.path.injEq] at h
    obtain ⟨rfl, rfl, h3, h4⟩ := h
    cases h3
    cases h4
    exact ⟨hj', rfl⟩

theorem path_adj {i : Fin 3} {n : ℕ} {k : Fin (2 ^ (n + 1))} {a b : Fin (n + 1)}
    (h : Tg.Adj (.path i n k a) (.path i n k b)) : a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  rcases parentGraph_adj.1 h with ⟨_, h1 | h1⟩
  · obtain ⟨_, he⟩ := par_eq_path h1
    injection he with _ _ _ h4
    have : a.val = b.val + 1 := congrArg Fin.val h4
    omega
  · obtain ⟨_, he⟩ := par_eq_path h1
    injection he with _ _ _ h4
    have : b.val = a.val + 1 := congrArg Fin.val h4
    omega

theorem anc_path (i : Fin 3) (n : ℕ) (k : Fin (2 ^ (n + 1))) :
    ∀ t a (h : a + t < n + 1),
      anc TV.par t (.path i n k ⟨a + t, h⟩) = some (.path i n k ⟨a, by omega⟩)
  | 0, _, _ => rfl
  | t + 1, a, h => by
    have hp : TV.par (.path i n k ⟨a + (t + 1), h⟩) = some (.path i n k ⟨a + t, by omega⟩) := rfl
    rw [anc_succ_of_par hp]
    exact anc_path i n k t a _

theorem path_mem_desc (i : Fin 3) (n : ℕ) (k : Fin (2 ^ (n + 1))) {a b : ℕ} (ha : a < n + 1)
    (hb : b < n + 1) (hab : a ≤ b) :
    TV.path i n k ⟨b, hb⟩ ∈ desc TV.par (.path i n k ⟨a, ha⟩) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact ⟨t, anc_path i n k t a hb⟩

theorem desc_path_sub {i : Fin 3} {n : ℕ} {k : Fin (2 ^ (n + 1))} :
    ∀ (m : ℕ) (z : TV) {a : ℕ} (ha : a < n + 1),
      anc TV.par m z = some (.path i n k ⟨a, ha⟩) →
        ∃ b, ∃ hb : b < n + 1, a ≤ b ∧ z = .path i n k ⟨b, hb⟩
  | 0, z, a, ha, h => ⟨a, ha, le_rfl, by simpa [anc] using h⟩
  | m + 1, z, a, ha, h => by
    cases hp : TV.par z with
    | none => simp [anc, hp] at h
    | some p =>
      rw [anc_succ_of_par hp] at h
      obtain ⟨b, hb, hab, rfl⟩ := desc_path_sub m p ha h
      obtain ⟨hb', rfl⟩ := par_eq_path hp
      exact ⟨b + 1, hb', by omega, rfl⟩

theorem desc_path_zero (i : Fin 3) (n : ℕ) (k : Fin (2 ^ (n + 1))) :
    desc TV.par (.path i n k ⟨0, Nat.succ_pos n⟩) = Set.range (TV.path i n k) := by
  ext z
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨b, hb, -, rfl⟩ := desc_path_sub m z _ hm
    exact ⟨_, rfl⟩
  · rintro ⟨⟨b, hb⟩, rfl⟩
    exact path_mem_desc i n k _ hb (Nat.zero_le b)

theorem path_injective (i : Fin 3) (n : ℕ) (k : Fin (2 ^ (n + 1))) :
    Function.Injective (TV.path i n k) := by
  intro a b h
  injection h

theorem fin3_ne_succ : ∀ i : Fin 3, i ≠ i + 1 := by decide

/-- Copy index of a vertex (`none` for the centre). -/
def cpy : TV → Option (Fin 3)
  | .w => none
  | .root i => some i
  | .path i _ _ _ => some i

theorem anc_w : ∀ (m : ℕ) {y : TV}, anc TV.par m .w = some y → y = .w
  | 0, _, h => by simpa [anc] using h.symm
  | m + 1, _, h => by simp [anc, TV.par] at h

theorem cpy_par : ∀ {z p : TV}, TV.par z = some p → p ≠ .w → cpy p = cpy z
  | .w, _, h, _ => by simp [TV.par] at h
  | .root _, _, h, hp => by simp [TV.par] at h; exact absurd h.symm hp
  | .path _ _ _ ⟨0, _⟩, _, h, _ => by simp [TV.par] at h; subst h; rfl
  | .path _ _ _ ⟨_ + 1, _⟩, _, h, _ => by simp [TV.par] at h; subst h; rfl

theorem cpy_anc : ∀ (m : ℕ) {z y : TV}, anc TV.par m z = some y → y ≠ .w → cpy y = cpy z
  | 0, _, _, h, _ => by simp [anc] at h; rw [h]
  | m + 1, z, y, h, hy => by
    cases hp : TV.par z with
    | none => simp [anc, hp] at h
    | some p =>
      rw [anc_succ_of_par hp] at h
      have hpw : p ≠ .w := by rintro rfl; exact hy (anc_w m h)
      rw [cpy_anc m h hy, cpy_par hp hpw]

theorem desc_root_infinite (i : Fin 3) : (desc TV.par (.root i)).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => TV.path i n ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.succ_pos n⟩) ?_ ?_
  · intro a b h
    exact (TV.path.inj h).2.1
  · intro n
    exact ⟨1, rfl⟩

theorem compl_desc_infinite {u : TV} (hu : u ≠ .w) : (desc TV.par u)ᶜ.Infinite := by
  obtain ⟨i, hi⟩ : ∃ i, cpy u = some i := by
    cases u with
    | w => exact absurd rfl hu
    | root i => exact ⟨i, rfl⟩
    | path i _ _ _ => exact ⟨i, rfl⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => TV.path (i + 1) n ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.succ_pos n⟩) ?_ ?_
  · intro a b h
    exact (TV.path.inj h).2.1
  · rintro n ⟨m, hm⟩
    have h1 := cpy_anc m hm hu
    rw [hi] at h1
    exact fin3_ne_succ i (Option.some.inj h1)

/-- Rooted paths are rigid. -/
theorem rigid_path {i : Fin 3} {n : ℕ} {k : Fin (2 ^ (n + 1))} {a : ℕ} {ha : a < n + 1}
    {s : Set TV} (hs : s = desc TV.par (.path i n k ⟨a, ha⟩)) (ψ : Tg.induce s ≃g Tg.induce s)
    (hv : TV.path i n k ⟨a, ha⟩ ∈ s) (hψ : ψ ⟨_, hv⟩ = ⟨_, hv⟩) : ∀ z, ψ z = z := by
  subst hs
  have mem : ∀ b (hb : b < n + 1), a ≤ b →
      TV.path i n k ⟨b, hb⟩ ∈ desc TV.par (.path i n k ⟨a, ha⟩) :=
    fun b hb hab => path_mem_desc i n k ha hb hab
  have key : ∀ b (hb : b < n + 1) (hab : a ≤ b), ψ ⟨_, mem b hb hab⟩ = ⟨_, mem b hb hab⟩ := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro hb hab
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact hψ
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        have hc : c < n + 1 := by omega
        have hac : a ≤ c := by omega
        have ihc := ih c (by omega) hc hac
        have hadj : Tg.Adj (TV.path i n k ⟨c + 1, hb⟩) (TV.path i n k ⟨c, hc⟩) :=
          adj_of_par TV.rk TV.rk_par rfl
        have hadj' := (ψ.map_rel_iff (a := ⟨_, mem (c + 1) hb hab⟩)
          (b := ⟨_, mem c hc hac⟩)).2 hadj
        rw [ihc] at hadj'
        obtain ⟨m, hm⟩ := (ψ ⟨_, mem (c + 1) hb hab⟩).2
        obtain ⟨d, hd, had, hdeq⟩ := desc_path_sub m _ ha hm
        have hadj2 : Tg.Adj (ψ ⟨_, mem (c + 1) hb hab⟩ : TV) (TV.path i n k ⟨c, hc⟩) := hadj'
        rw [hdeq] at hadj2
        rcases path_adj hadj2 with h1 | h1
        · have h1' : d + 1 = c := h1
          have ihd := ih d (by omega) hd had
          have : ψ ⟨_, mem (c + 1) hb hab⟩ = ψ ⟨_, mem d hd had⟩ := by
            rw [ihd]; exact Subtype.ext hdeq
          have h2 : TV.path i n k ⟨c + 1, hb⟩ = TV.path i n k ⟨d, hd⟩ :=
            congrArg Subtype.val (ψ.injective this)
          have h3 : c + 1 = d := congrArg Fin.val (path_injective i n k h2)
          omega
        · have h1' : c + 1 = d := h1
          obtain rfl := h1'
          exact Subtype.ext hdeq
  intro z
  obtain ⟨m, hm⟩ := z.2
  obtain ⟨b, hb, hab, hz⟩ := desc_path_sub m _ ha hm
  have : z = ⟨_, mem b hb hab⟩ := Subtype.ext hz
  rw [this]
  exact key b hb hab

theorem card_branch_root (i : Fin 3) (n : ℕ) (k : Fin (2 ^ (n + 1))) :
    #(branchSet Tg (.root i) (.path i n k ⟨0, Nat.succ_pos n⟩)) = ((n + 1 : ℕ) : Cardinal) := by
  rw [branchSet_parent_child TV.rk TV.rk_par
      (rfl : TV.par (.path i n k ⟨0, Nat.succ_pos n⟩) = some (.root i)), desc_path_zero,
    Cardinal.mk_range_eq _ (path_injective i n k), Cardinal.mk_fin]

/-- `T` satisfies the hypothesis of Conjecture 4.3 at every vertex and neighbour. -/
theorem T_condition : ConjCondition Tg := by
  intro u x' h
  refine ⟨fun hfin => ?_, fun hinf => mu_le_of_countable hinf⟩
  rcases parentGraph_adj.1 h with ⟨_, hp | hp⟩
  · -- `x'` is the parent of `u`: the branch is infinite.
    have hu : u ≠ .w := by rintro rfl; simp [TV.par] at hp
    rw [branchSet_child_parent TV.rk TV.rk_par TV.w TV.par_eq_none hp] at hfin
    exact absurd hfin (compl_desc_infinite hu)
  · -- `x'` is a child of `u`.
    have hB := branchSet_parent_child TV.rk TV.rk_par hp
    cases x' with
    | w => simp [TV.par] at hp
    | root i =>
      rw [hB] at hfin
      exact absurd hfin (desc_root_infinite i)
    | path i n k j =>
      rcases j with ⟨_ | j, hj⟩
      · -- `u = x_i`, `T_{x'}` is a path on `n + 1` vertices.
        simp only [TV.par, Option.some.injEq] at hp
        subst hp
        have hrig := two_pow_le_rootedA (H := Branch Tg (.root i) (.path i n k ⟨0, hj⟩))
          (r := ⟨_, mem_branchSet_self Tg h⟩) (fun ψ hψ => rigid_path hB ψ _ hψ)
        have hcard := card_branch_root i n k
        refine le_trans ?_ hrig
        rw [hcard, Cardinal.power_natCast]
        calc mu Tg (.root i) (.path i n k ⟨0, hj⟩)
            ≤ #(Set.range fun k' : Fin (2 ^ (n + 1)) => TV.path i n k' ⟨0, hj⟩) := by
              apply Cardinal.mk_subtype_mono
              rintro y ⟨hy, hiso⟩
              rcases parentGraph_adj.1 hy with ⟨_, h1 | h1⟩
              · simp only [TV.par, Option.some.injEq] at h1
                subst h1
                have hfin' := hiso.finite hfin
                rw [branchSet_child_parent TV.rk TV.rk_par TV.w TV.par_eq_none
                  (rfl : TV.par (.root i) = some .w)] at hfin'
                exact absurd hfin' (compl_desc_infinite (by simp))
              · obtain ⟨n', k', rfl⟩ := par_eq_root h1
                have h2 := hiso.card_eq
                rw [card_branch_root, card_branch_root, Nat.cast_inj] at h2
                obtain rfl : n' = n := by omega
                exact ⟨k', rfl⟩
          _ ≤ #(Fin (2 ^ (n + 1))) := Cardinal.mk_range_le
          _ = 2 ^ (n + 1) := by simp
      · -- `u` is a path vertex and `x'` its child.
        simp only [TV.par, Option.some.injEq] at hp
        subst hp
        have hrig := two_pow_le_rootedA (H := Branch Tg _ (.path i n k ⟨j + 1, hj⟩))
          (r := ⟨_, mem_branchSet_self Tg h⟩) (fun ψ hψ => rigid_path hB ψ _ hψ)
        refine le_trans (b := 1) ?_ (le_trans ?_ hrig)
        · refine Cardinal.le_one_iff_subsingleton.2 ⟨fun t t' => ?_⟩
          have hx : ∀ t : {y // Tg.Adj (.path i n k ⟨j, by omega⟩) y ∧
              RootedIso Tg (.path i n k ⟨j, by omega⟩) (.path i n k ⟨j + 1, hj⟩) y},
              t.1 = .path i n k ⟨j + 1, hj⟩ := by
            rintro ⟨y, hy, hiso⟩
            rcases parentGraph_adj.1 hy with ⟨_, h1 | h1⟩
            · have hfin' := hiso.finite hfin
              rw [branchSet_child_parent TV.rk TV.rk_par TV.w TV.par_eq_none h1] at hfin'
              exact absurd hfin' (compl_desc_infinite (by simp))
            · obtain ⟨_, rfl⟩ := par_eq_path h1
              rfl
          exact Subtype.ext ((hx t).trans (hx t').symm)
        · exact Cardinal.one_le_iff_ne_zero.2 (Cardinal.power_ne_zero _ two_ne_zero)

/-! ### `T` is not 2-distinguishable -/

/-- Permute the copies by `σ` and, inside copy `i`, the class-`n` paths by `π i n`. -/
def autFun (σ : Equiv.Perm (Fin 3)) (π : Fin 3 → (n : ℕ) → Equiv.Perm (Fin (2 ^ (n + 1)))) :
    TV → TV
  | .w => .w
  | .root i => .root (σ i)
  | .path i n k j => .path (σ i) n (π i n k) j

def autEquiv (σ : Equiv.Perm (Fin 3)) (π : Fin 3 → (n : ℕ) → Equiv.Perm (Fin (2 ^ (n + 1)))) :
    TV ≃ TV where
  toFun := autFun σ π
  invFun := autFun σ⁻¹ fun i n => (π (σ⁻¹ i) n)⁻¹
  left_inv v := by cases v <;> simp [autFun]
  right_inv v := by cases v <;> simp [autFun]

theorem par_autFun (σ : Equiv.Perm (Fin 3))
    (π : Fin 3 → (n : ℕ) → Equiv.Perm (Fin (2 ^ (n + 1)))) :
    ∀ v, TV.par (autFun σ π v) = (TV.par v).map (autFun σ π)
  | .w => rfl
  | .root _ => rfl
  | .path _ _ _ ⟨0, _⟩ => rfl
  | .path _ _ _ ⟨_ + 1, _⟩ => rfl

def autT (σ : Equiv.Perm (Fin 3)) (π : Fin 3 → (n : ℕ) → Equiv.Perm (Fin (2 ^ (n + 1)))) :
    Tg ≃g Tg :=
  parentAut (autEquiv σ π) (par_autFun σ π)

theorem autT_preserves (S : Set TV) (σ : Equiv.Perm (Fin 3))
    (π : Fin 3 → (n : ℕ) → Equiv.Perm (Fin (2 ^ (n + 1))))
    (hroot : ∀ i, TV.root (σ i) ∈ S ↔ TV.root i ∈ S)
    (hpath : ∀ i n k j, TV.path (σ i) n (π i n k) j ∈ S ↔ TV.path i n k j ∈ S) :
    ∀ v, autT σ π v ∈ S ↔ v ∈ S
  | .w => Iff.rfl
  | .root i => hroot i
  | .path i n k j => hpath i n k j

/-- Transpose the class-`n` paths `k` and `k'` of copy `i`. -/
def swapPerm (i : Fin 3) (n : ℕ) (k k' : Fin (2 ^ (n + 1))) :
    Fin 3 → (m : ℕ) → Equiv.Perm (Fin (2 ^ (m + 1))) :=
  Function.update (fun _ _ => 1) i
    (Function.update (β := fun m => Equiv.Perm (Fin (2 ^ (m + 1)))) (fun _ => 1) n
      (Equiv.swap k k'))

/-- Swap copies `a` and `b`, matching paths that carry the same word. -/
noncomputable def matchPerm (a b : Fin 3)
    (e : Fin 3 → (n : ℕ) → Fin (2 ^ (n + 1)) ≃ Set (Fin (n + 1))) :
    Fin 3 → (n : ℕ) → Equiv.Perm (Fin (2 ^ (n + 1))) :=
  fun i n => if i = a then (e a n).trans (e b n).symm
    else if i = b then (e b n).trans (e a n).symm else 1

theorem matchPerm_spec (S : Set TV) (a b : Fin 3)
    (e : Fin 3 → (n : ℕ) → Fin (2 ^ (n + 1)) ≃ Set (Fin (n + 1)))
    (he : ∀ i n k, e i n k = {j | TV.path i n k j ∈ S}) :
    ∀ i n k j, TV.path (Equiv.swap a b i) n (matchPerm a b e i n k) j ∈ S ↔
      TV.path i n k j ∈ S := by
  intro i n k j
  have key : ∀ c d : Fin 3, ∀ k,
      TV.path d n ((e d n).symm (e c n k)) j ∈ S ↔ TV.path c n k j ∈ S := by
    intro c d k
    have h1 := he d n ((e d n).symm (e c n k))
    rw [Equiv.apply_symm_apply] at h1
    exact (Set.ext_iff.mp ((he c n k).symm.trans h1) j).symm
  by_cases hia : i = a
  · simp [matchPerm, hia, key]
  · by_cases hib : i = b
    · have hba : b ≠ a := fun h => hia (hib.trans h)
      simp [matchPerm, hib, hba, key]
    · simp [matchPerm, hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]

/-- **Claim B.** `T` has no distinguishing 2-colouring. -/
theorem T_not_two_dist : ¬ Is2Distinguishable Tg := by
  rintro ⟨S, hS⟩
  -- Within a copy and a length class, the paths carry pairwise different words.
  have hinj : ∀ i n, Function.Injective fun k : Fin (2 ^ (n + 1)) =>
      ({j | TV.path i n k j ∈ S} : Set (Fin (n + 1))) := by
    intro i n k k' hkk'
    by_contra hne
    have hw : ∀ j, TV.path i n k j ∈ S ↔ TV.path i n k' j ∈ S :=
      fun j => Set.ext_iff.mp hkk' j
    have hpres := autT_preserves S 1 (swapPerm i n k k') (fun _ => Iff.rfl) (by
      intro i' m k'' j
      rw [Equiv.Perm.one_apply]
      rcases eq_or_ne i' i with rfl | hi
      · rcases eq_or_ne m n with rfl | hm
        · simp only [swapPerm, Function.update_self]
          rcases eq_or_ne k'' k with rfl | h1
          · rw [Equiv.swap_apply_left]; exact (hw j).symm
          · rcases eq_or_ne k'' k' with rfl | h2
            · rw [Equiv.swap_apply_right]; exact hw j
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · simp only [swapPerm, Function.update_self, Function.update_of_ne hm,
            Equiv.Perm.one_apply]
      · simp only [swapPerm, Function.update_of_ne hi, Equiv.Perm.one_apply])
    have h0 := hS _ hpres (TV.path i n k ⟨0, Nat.succ_pos n⟩)
    change TV.path ((1 : Equiv.Perm (Fin 3)) i) n (swapPerm i n k k' i n k) ⟨0, Nat.succ_pos n⟩ = _ at h0
    simp only [Equiv.Perm.one_apply, swapPerm, Function.update_self,
      Equiv.swap_apply_left] at h0
    injection h0 with _ _ h3 _
    exact hne h3.symm
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → (n : ℕ) → Fin (2 ^ (n + 1)) ≃ Set (Fin (n + 1)),
      ∀ i n k, e i n k = {j | TV.path i n k j ∈ S} :=
    ⟨fun i n => Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj i n, by simp [Fintype.card_set]⟩), fun _ _ _ => rfl⟩
  -- Two copy roots have the same colour.
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin 3 => TV.root i ∈ S) (by rw [Fintype.card_prop, Fintype.card_fin]; first | done | decide)
  have hfab' : (TV.root a ∈ S) = (TV.root b ∈ S) := hfab
  have hroot : ∀ i, TV.root (Equiv.swap a b i) ∈ S ↔ TV.root i ∈ S := by
    intro i
    by_cases hia : i = a
    · rw [hia, Equiv.swap_apply_left]; exact Iff.of_eq hfab'.symm
    · by_cases hib : i = b
      · rw [hib, Equiv.swap_apply_right]; exact Iff.of_eq hfab'
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
  have hfix := hS _ (autT_preserves S _ _ hroot (matchPerm_spec S a b e he)) (TV.root a)
  change TV.root (Equiv.swap a b a) = TV.root a at hfix
  rw [Equiv.swap_apply_left] at hfix
  injection hfix with h
  exact hab h.symm

/-- **Conjecture 4.3 is false**: `T` is a countable tree satisfying its hypothesis at every vertex
and neighbour, yet `T` is not 2-distinguishable. -/
theorem conjecture_4_3_false : ¬ Conjecture_4_3 := fun h =>
  T_not_two_dist ((h TV Tg T_isTree).2 T_condition)

end ImrichInfiniteTreeDistinguishing
