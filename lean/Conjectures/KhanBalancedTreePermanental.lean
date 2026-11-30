import Mathlib

open Polynomial Finset

namespace KhanBalancedTreePermanental

/-! ## Weighted principal permanents -/

section ZDef

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {R : Type*} [CommRing R]

/-- On `S × S` the matrix has diagonal `a j` and off-diagonal `b j` on edges (column data);
outside `S` it is the identity. -/
def zmat (S : Finset V) (a b : V → R) : Matrix V V R := fun i j =>
  if i ∈ S ∧ j ∈ S then (if i = j then a j else if G.Adj i j then b j else 0)
  else (if i = j then 1 else 0)

/-- The permanent of the `S`-block of `zmat`. -/
def Z (S : Finset V) (a b : V → R) : R := (zmat G S a b).permanent

variable {G}

lemma Z_eq (S : Finset V) (a b : V → R) :
    Z G S a b = ∑ σ : Equiv.Perm V, ∏ i, zmat G S a b (σ i) i := rfl

lemma prod_split (S : Finset V) (a b : V → R) (σ : Equiv.Perm V) (v : V) :
    ∏ i, zmat G S a b (σ i) i = zmat G S a b (σ v) v * ∏ i ∈ univ.erase v, zmat G S a b (σ i) i :=
  (Finset.mul_prod_erase _ _ (mem_univ v)).symm

omit [Fintype V] in
lemma zmat_erase_eq {S : Finset V} {a b : V → R} {v i j : V} (hi : i ≠ v) (hj : j ≠ v) :
    zmat G (S.erase v) a b i j = zmat G S a b i j := by
  simp [zmat, Finset.mem_erase, hi, hj]

lemma prod_erase {S : Finset V} (a b : V → R) (σ : Equiv.Perm V) (v : V) :
    ∏ i, zmat G (S.erase v) a b (σ i) i =
      if σ v = v then ∏ i ∈ univ.erase v, zmat G S a b (σ i) i else 0 := by
  rw [prod_split _ _ _ σ v]
  have hv : zmat G (S.erase v) a b (σ v) v = if σ v = v then 1 else 0 := by
    simp [zmat]
  rw [hv]
  split_ifs with h
  · rw [one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiv : i ≠ v := Finset.ne_of_mem_erase hi
    have hσi : σ i ≠ v := fun h' => hiv (σ.injective (h'.trans h.symm))
    exact zmat_erase_eq hσi hiv
  · rw [zero_mul]

omit [Fintype V] in
lemma zmat_self {S : Finset V} {a b : V → R} {v : V} (hv : v ∈ S) : zmat G S a b v v = a v := by
  simp [zmat, hv]

omit [Fintype V] in
lemma zmat_notMem_col {S : Finset V} {a b : V → R} {i j : V} (hj : j ∉ S) :
    zmat G S a b i j = if i = j then 1 else 0 := by
  simp [zmat, hj]

lemma Z_empty (a b : V → R) : Z G ∅ a b = 1 := by
  have : zmat G (∅ : Finset V) a b = 1 := by
    ext i j
    simp [zmat, Matrix.one_apply]
  rw [Z, this, Matrix.permanent_one]

lemma Z_congr {S : Finset V} {a b a' b' : V → R} (ha : ∀ v ∈ S, a v = a' v)
    (hb : ∀ v ∈ S, b v = b' v) : Z G S a b = Z G S a' b' := by
  have : zmat G S a b = zmat G S a' b' := by
    ext i j
    unfold zmat
    by_cases hj : j ∈ S
    · simp [ha j hj, hb j hj]
    · simp [hj]
  rw [Z, Z, this]

/-- Removing a vertex whose column is diagonal. -/
lemma Z_erase_of_col {S : Finset V} {a b : V → R} {v : V} (hv : v ∈ S)
    (hcol : ∀ w ∈ S, w ≠ v → G.Adj w v → b v = 0) :
    Z G S a b = a v * Z G (S.erase v) a b := by
  rw [Z_eq, Z_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_erase]
  split_ifs with h
  · rw [prod_split _ _ _ σ v, h, zmat_self hv]
  · rw [mul_zero]
    apply Finset.prod_eq_zero (mem_univ v)
    unfold zmat
    by_cases hs : σ v ∈ S
    · by_cases ha : G.Adj (σ v) v
      · simp [hs, hv, h, ha, hcol _ hs h ha]
      · simp [hs, hv, h, ha]
    · simp [hs, h]

lemma Z_scale {S : Finset V} (l a b : V → R) :
    Z G S (fun v => l v * a v) (fun v => l v * b v) = (∏ v ∈ S, l v) * Z G S a b := by
  rw [Z_eq, Z_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hterm : ∀ i, zmat G S (fun v => l v * a v) (fun v => l v * b v) (σ i) i =
      (if i ∈ S then l i else 1) * zmat G S a b (σ i) i := by
    intro i
    unfold zmat
    by_cases hi : i ∈ S
    · by_cases hs : σ i ∈ S
      · by_cases he : σ i = i
        · simp [hi, he]
        · by_cases ha : G.Adj (σ i) i <;> simp [hi, hs, he, ha]
      · have he : σ i ≠ i := fun h => hs (by rw [h]; exact hi)
        simp [hi, hs, he]
    · simp [hi]
  rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.univ_inter]

lemma map_Z {R' : Type*} [CommRing R'] (f : R →+* R') (S : Finset V) (a b : V → R) :
    f (Z G S a b) = Z G S (fun v => f (a v)) (fun v => f (b v)) := by
  rw [Z_eq, Z_eq, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold zmat
  split_ifs <;> simp

/-- Column-`u` linearity used for leaf elimination. -/
lemma Z_update {T : Finset V} {a b : V → R} {u : V} (hu : u ∈ T) (α β : R) :
    Z G T (Function.update a u (a u * α + b u * β)) (Function.update b u (b u * α)) =
      α * Z G T a b + b u * β * Z G (T.erase u) a b := by
  rw [Z_eq, Z_eq, Z_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_erase, prod_split _ _ _ σ u, prod_split (S := T) _ _ σ u]
  have hrest : ∏ i ∈ univ.erase u, zmat G T (Function.update a u (a u * α + b u * β))
      (Function.update b u (b u * α)) (σ i) i = ∏ i ∈ univ.erase u, zmat G T a b (σ i) i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiu : i ≠ u := Finset.ne_of_mem_erase hi
    simp [zmat, Function.update_of_ne hiu]
  rw [hrest]
  by_cases hs : σ u ∈ T
  · by_cases he : σ u = u
    · simp only [zmat, hu, he, and_self, if_true, Function.update_self]
      ring
    · by_cases ha : G.Adj (σ u) u
      · simp only [zmat, hs, hu, he, ha, and_self, if_true, if_false, Function.update_self]
        ring
      · simp only [zmat, hs, hu, he, ha, and_self, if_true, if_false]
        ring
  · have he : σ u ≠ u := fun h => hs (by rw [h]; exact hu)
    simp only [zmat, hs, hu, he, and_true, if_false]
    ring

/-- Expansion along a vertex `ℓ` whose only neighbour in `S` is `u`. -/
lemma Z_leaf {S : Finset V} {a b : V → R} {ℓ u : V} (hℓ : ℓ ∈ S) (hu : u ∈ S)
    (hadj : G.Adj ℓ u) (huniq : ∀ w ∈ S, G.Adj ℓ w → w = u) :
    Z G S a b = a ℓ * Z G (S.erase ℓ) a b + b ℓ * b u * Z G ((S.erase ℓ).erase u) a b := by
  have hℓu : ℓ ≠ u := G.ne_of_adj hadj
  have hu' : u ∈ univ.erase ℓ := Finset.mem_erase.2 ⟨hℓu.symm, mem_univ u⟩
  have key : ∀ σ : Equiv.Perm V, ∏ i, zmat G S a b (σ i) i =
      a ℓ * ∏ i, zmat G (S.erase ℓ) a b (σ i) i +
      (if σ ℓ = u ∧ σ u = ℓ then
        b ℓ * b u * ∏ i, zmat G ((S.erase ℓ).erase u) a b ((σ * Equiv.swap ℓ u) i) i
      else 0) := by
    intro σ
    rw [prod_erase]
    by_cases h1 : σ ℓ = ℓ
    · have hn : ¬ (σ ℓ = u ∧ σ u = ℓ) := fun h => hℓu (h1.symm.trans h.1)
      rw [if_pos h1, if_neg hn, add_zero, prod_split _ _ _ σ ℓ, h1, zmat_self hℓ]
    · rw [if_neg h1, mul_zero, zero_add]
      by_cases h2 : σ ℓ = u
      · by_cases h3 : σ u = ℓ
        · rw [if_pos ⟨h2, h3⟩, prod_split _ _ _ σ ℓ, prod_split _ _ _ _ ℓ,
            ← Finset.mul_prod_erase _ _ hu', ← Finset.mul_prod_erase _ _ hu']
          have e1 : (σ * Equiv.swap ℓ u) ℓ = ℓ := by
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, h3]
          have e2 : (σ * Equiv.swap ℓ u) u = u := by
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, h2]
          have hrest : ∏ i ∈ (univ.erase ℓ).erase u,
              zmat G ((S.erase ℓ).erase u) a b ((σ * Equiv.swap ℓ u) i) i =
              ∏ i ∈ (univ.erase ℓ).erase u, zmat G S a b (σ i) i := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hiu : i ≠ u := Finset.ne_of_mem_erase hi
            have hiℓ : i ≠ ℓ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            have hs : (σ * Equiv.swap ℓ u) i = σ i := by
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hiℓ hiu]
            have hσℓ : σ i ≠ ℓ := fun h => hiu (σ.injective (h.trans h3.symm))
            have hσu : σ i ≠ u := fun h => hiℓ (σ.injective (h.trans h2.symm))
            rw [hs, zmat_erase_eq hσu hiu, zmat_erase_eq hσℓ hiℓ]
          rw [hrest, e1, e2, h2, h3]
          have z1 : zmat G ((S.erase ℓ).erase u) a b ℓ ℓ = 1 := by
            rw [zmat_notMem_col (by simp)]; simp
          have z2 : zmat G ((S.erase ℓ).erase u) a b u u = 1 := by
            rw [zmat_notMem_col (by simp)]; simp
          have z3 : zmat G S a b u ℓ = b ℓ := by
            simp [zmat, hu, hℓ, hℓu.symm, hadj.symm]
          have z4 : zmat G S a b ℓ u = b u := by
            simp [zmat, hu, hℓ, hℓu, hadj]
          rw [z1, z2, z3, z4]
          ring
        · rw [if_neg (fun h => h3 h.2)]
          apply Finset.prod_eq_zero (mem_univ (σ.symm ℓ))
          have hi0ℓ : σ.symm ℓ ≠ ℓ := fun h => h1 (by
            have := σ.apply_symm_apply ℓ
            rwa [h] at this)
          have hi0u : σ.symm ℓ ≠ u := fun h => h3 (by
            rw [← h]; exact σ.apply_symm_apply ℓ)
          rw [σ.apply_symm_apply]
          unfold zmat
          by_cases hi0 : σ.symm ℓ ∈ S
          · have hna : ¬ G.Adj ℓ (σ.symm ℓ) := fun h => hi0u (huniq _ hi0 h)
            simp [hℓ, hi0, hi0ℓ.symm, hna]
          · simp [hi0, hi0ℓ.symm]
      · rw [if_neg (fun h => h2 h.1)]
        apply Finset.prod_eq_zero (mem_univ ℓ)
        unfold zmat
        by_cases hs : σ ℓ ∈ S
        · have hna : ¬ G.Adj (σ ℓ) ℓ := fun h => h2 (huniq _ hs h.symm)
          simp [hs, hℓ, h1, hna]
        · simp [hs, h1]
  rw [Z_eq, Finset.sum_congr rfl fun σ _ => key σ, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Z_eq]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap ℓ u)), Z_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsw : τ * Equiv.swap ℓ u * Equiv.swap ℓ u = τ := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, hsw]
  split_ifs with h
  · rfl
  · symm
    convert mul_zero (b ℓ * b u)
    by_cases hτℓ : τ ℓ = ℓ
    · have hτu : τ u ≠ u := fun h' => h ⟨h', hτℓ⟩
      apply Finset.prod_eq_zero (mem_univ u)
      rw [zmat_notMem_col (by simp)]
      simp [hτu]
    · apply Finset.prod_eq_zero (mem_univ ℓ)
      rw [zmat_notMem_col (by simp)]
      simp [hτℓ]

/-- Leaf elimination: absorb the leaf `ℓ` into its unique neighbour `u`. -/
lemma Z_elim_leaf {S : Finset V} {a b : V → R} {ℓ u : V} (hℓ : ℓ ∈ S) (hu : u ∈ S)
    (hadj : G.Adj ℓ u) (huniq : ∀ w ∈ S, G.Adj ℓ w → w = u) :
    Z G S a b = Z G (S.erase ℓ) (Function.update a u (a u * a ℓ + b u * b ℓ))
      (Function.update b u (b u * a ℓ)) := by
  rw [Z_update (Finset.mem_erase.2 ⟨(G.ne_of_adj hadj).symm, hu⟩), Z_leaf hℓ hu hadj huniq]
  ring

variable (G) in
/-- Neighbours of `v` inside `S`. -/
def nb (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

variable (G) in
/-- Degree of `v` inside `S`. -/
def dg (S : Finset V) (v : V) : ℕ := (nb G S v).card

lemma absorb_step (x y A B : R) (t : ℕ) :
    (x * A + y * B) * A ^ t + (t : R) * (y * A) * B * A ^ (t - 1) =
      x * A ^ (t + 1) + ((t + 1 : ℕ) : R) * y * B * A ^ (t + 1 - 1) := by
  cases t with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- Simultaneous elimination of a set `T` of leaves with common data `(A, B)`. -/
lemma Z_elim_leaves {S T : Finset V} (hTS : T ⊆ S) {A B : R} {a b : V → R}
    (hdat : ∀ ℓ ∈ T, a ℓ = A ∧ b ℓ = B)
    (hleaf : ∀ ℓ ∈ T, ∃ u ∈ S \ T, G.Adj ℓ u ∧ ∀ w ∈ S, G.Adj ℓ w → w = u) :
    Z G S a b = Z G (S \ T)
      (fun u => a u * A ^ dg G T u + (dg G T u : R) * b u * B * A ^ (dg G T u - 1))
      (fun u => b u * A ^ dg G T u) := by
  induction T using Finset.induction_on generalizing S a b with
  | empty => simp [dg, nb]
  | insert ℓ T₀ hℓT₀ ih =>
    obtain ⟨u, huST, hadj, huniq⟩ := hleaf ℓ (mem_insert_self _ _)
    have huS : u ∈ S := (mem_sdiff.1 huST).1
    have huT : u ∉ insert ℓ T₀ := (mem_sdiff.1 huST).2
    have hℓS : ℓ ∈ S := hTS (mem_insert_self _ _)
    have huℓ : u ≠ ℓ := fun h => huT (h ▸ mem_insert_self _ _)
    obtain ⟨hAℓ, hBℓ⟩ := hdat ℓ (mem_insert_self _ _)
    rw [Z_elim_leaf hℓS huS hadj huniq]
    rw [ih (S := S.erase ℓ)]
    · have hset : S.erase ℓ \ T₀ = S \ insert ℓ T₀ := by
        ext x
        simp only [mem_sdiff, mem_erase, mem_insert]
        tauto
      rw [hset]
      have hdeg : ∀ v ∈ S, dg G (insert ℓ T₀) v = dg G T₀ v + if v = u then 1 else 0 := by
        intro v hv
        unfold dg nb
        rw [Finset.filter_insert]
        by_cases hvu : v = u
        · subst hvu
          rw [if_pos hadj.symm, if_pos rfl, Finset.card_insert_of_notMem]
          simp [hℓT₀]
        · have hna : ¬ G.Adj v ℓ := fun h => hvu (huniq v hv h.symm)
          rw [if_neg hna, if_neg hvu, add_zero]
      apply Z_congr
      · intro v hv
        have hvS := (mem_sdiff.1 hv).1
        rw [hdeg v hvS]
        by_cases hvu : v = u
        · subst hvu
          simp only [Function.update_self, if_true, hAℓ, hBℓ]
          exact absorb_step _ _ _ _ _
        · simp [hvu]
      · intro v hv
        have hvS := (mem_sdiff.1 hv).1
        rw [hdeg v hvS]
        by_cases hvu : v = u
        · subst hvu
          simp only [Function.update_self, if_true, hAℓ]
          ring
        · simp [hvu]
    · exact fun x hx => mem_erase.2 ⟨fun h => hℓT₀ (h ▸ hx), hTS (mem_insert_of_mem hx)⟩
    · intro x hx
      have hxu : x ≠ u := fun h => huT (h ▸ mem_insert_of_mem hx)
      rw [Function.update_of_ne hxu, Function.update_of_ne hxu]
      exact hdat x (mem_insert_of_mem hx)
    · intro x hx
      obtain ⟨u', hu'ST, hadj', huniq'⟩ := hleaf x (mem_insert_of_mem hx)
      refine ⟨u', ?_, hadj', fun w hw h => huniq' w (mem_of_mem_erase hw) h⟩
      have h1 := mem_sdiff.1 hu'ST
      refine mem_sdiff.2 ⟨mem_erase.2 ⟨fun h => h1.2 (h ▸ mem_insert_self _ _), h1.1⟩,
        fun h => h1.2 (mem_insert_of_mem h)⟩

end ZDef

/-! ## Forests, sign conditions and connectivity inside a vertex set -/

section Forest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
/-- In an acyclic graph every nonempty vertex set has a vertex with at most one neighbour
inside it. -/
lemma exists_low_dg (hG : G.IsAcyclic) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, dg G S v ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
      p.length = n := by
    intro n
    induction n with
    | zero =>
      obtain ⟨s, hs⟩ := hS
      exact ⟨s, s, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp [hs], rfl⟩
    | succ n ih =>
      obtain ⟨u, v, p, hp, hsub, hlen⟩ := ih
      have hu : u ∈ S := hsub u p.start_mem_support
      obtain ⟨w1, hw1, w2, hw2, hne⟩ := Finset.one_lt_card.1 (hcon u hu)
      have hw : ∃ w ∈ nb G S u, w ∉ p.support := by
        by_contra hall
        push Not at hall
        have e1 := hG.eq_snd_of_adj_start hp (Finset.mem_filter.1 hw1).2 (hall w1 hw1)
        have e2 := hG.eq_snd_of_adj_start hp (Finset.mem_filter.1 hw2).2 (hall w2 hw2)
        exact hne (e1.trans e2.symm)
      obtain ⟨w, hwS, hwp⟩ := hw
      obtain ⟨hwS', hadj⟩ := Finset.mem_filter.1 hwS
      refine ⟨w, v, SimpleGraph.Walk.cons hadj.symm p, hp.cons hwp, ?_, by simp [hlen]⟩
      intro z hz
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hwS'
      · exact hsub z hz
  obtain ⟨u, v, p, hp, hsub, hlen⟩ := key S.card
  have hcard : p.support.toFinset.card = S.card + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support, hlen]
  have hsubset : p.support.toFinset ⊆ S := fun z hz => hsub z (List.mem_toFinset.1 hz)
  have := Finset.card_le_card hsubset
  omega

/-- Nonvanishing of `Z` on a forest-like set when all diagonal weights have real parts of one
strict sign and all edge weights are `-1`. -/
lemma Z_ne_zero_of_re {K : Finset V}
    (hK : ∀ T ⊆ K, T.Nonempty → ∃ v ∈ T, dg G T v ≤ 1) (ε : ℝ) :
    ∀ (T : Finset V), T ⊆ K → ∀ a : V → ℂ, (∀ v ∈ T, 0 < ε * (a v).re) →
      Z G T a (fun _ => -1) ≠ 0 := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hTK a ha
    rcases T.eq_empty_or_nonempty with hT | hT
    · rw [hT, Z_empty]; exact one_ne_zero
    obtain ⟨v, hv, hdv⟩ := hK T hTK hT
    have hav : a v ≠ 0 := by
      intro h
      have := ha v hv
      rw [h, Complex.zero_re, mul_zero] at this
      exact lt_irrefl _ this
    have hsub : T.erase v ⊆ K := (Finset.erase_subset v T).trans hTK
    have hd01 : dg G T v = 0 ∨ dg G T v = 1 := by omega
    rcases hd01 with hd | hd
    · rw [Z_erase_of_col hv]
      · exact mul_ne_zero hav (ih _ (Finset.erase_ssubset hv) hsub a
          (fun w hw => ha w (Finset.mem_of_mem_erase hw)))
      · intro w hw _ hadj
        have hmem : w ∈ nb G T v := Finset.mem_filter.2 ⟨hw, hadj.symm⟩
        rw [dg, Finset.card_eq_zero] at hd
        rw [hd] at hmem
        simp at hmem
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hd
      have hu1 : u ∈ nb G T v := by rw [hu]; exact Finset.mem_singleton_self u
      have huT : u ∈ T := (Finset.mem_filter.1 hu1).1
      have hadj : G.Adj v u := (Finset.mem_filter.1 hu1).2
      have huniq : ∀ w ∈ T, G.Adj v w → w = u := fun w hw h => by
        have hw1 : w ∈ nb G T v := Finset.mem_filter.2 ⟨hw, h⟩
        rw [hu] at hw1
        exact Finset.mem_singleton.1 hw1
      have huv : u ≠ v := (G.ne_of_adj hadj).symm
      have huT' : u ∈ T.erase v := Finset.mem_erase.2 ⟨huv, huT⟩
      rw [Z_elim_leaf hv huT hadj huniq]
      set a2 : V → ℂ := Function.update a u (a u + (a v)⁻¹) with ha2
      set l : V → ℂ := Function.update (fun _ => (1 : ℂ)) u (a v) with hl
      have hcongr : Z G (T.erase v) (Function.update a u (a u * a v + -1 * -1))
          (Function.update (fun _ => (-1 : ℂ)) u (-1 * a v)) =
          Z G (T.erase v) (fun w => l w * a2 w) (fun w => l w * -1) := by
        apply Z_congr
        · intro w _
          by_cases hwu : w = u
          · subst hwu
            simp only [l, a2, Function.update_self]
            field_simp
          · simp [l, a2, Function.update_of_ne hwu]
        · intro w _
          by_cases hwu : w = u
          · subst hwu; simp [l]
          · simp [l, Function.update_of_ne hwu]
      rw [hcongr, Z_scale]
      have hprod : ∏ w ∈ T.erase v, l w = a v := by
        rw [hl, Finset.prod_update_of_mem huT']
        simp
      rw [hprod]
      refine mul_ne_zero hav (ih _ (Finset.erase_ssubset hv) hsub a2 fun w hw => ?_)
      by_cases hwu : w = u
      · subst hwu
        simp only [a2, Function.update_self, Complex.add_re, Complex.inv_re]
        have h1 := ha w huT
        have h2 := ha v hv
        have hn : 0 < Complex.normSq (a v) := Complex.normSq_pos.2 hav
        have h3 : 0 < ε * ((a v).re / Complex.normSq (a v)) := by
          rw [← mul_div_assoc]; exact div_pos h2 hn
        linarith [mul_add ε (a w).re ((a v).re / Complex.normSq (a v))]
      · rw [show a2 w = a w from Function.update_of_ne hwu _ _]
        exact ha w (Finset.mem_of_mem_erase hw)

variable (G) in
/-- Vertices of `S` with at least two neighbours in `S`. -/
def strip (S : Finset V) : Finset V := S.filter (fun v => 2 ≤ dg G S v)

variable (G) in
/-- Iterated leaf stripping. -/
def lay : ℕ → Finset V
  | 0 => univ
  | j + 1 => strip G (lay j)

variable (G) in
/-- Any two vertices of `S` are joined by a walk inside `S`. -/
def ConnIn (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ S

omit [Fintype V] in
lemma interior_dg {S : Finset V} : ∀ {x y : V} (p : G.Walk x y), p.IsPath →
    (∀ z ∈ p.support, z ∈ S) → ∀ z ∈ p.support, z ≠ x → z ≠ y → 2 ≤ dg G S z
  | _, _, .nil, _, _, z, hz, hzx, _ => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact absurd hz hzx
  | x, _, .cons h q, hp, hsub, z, hz, hzx, hzy => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact absurd rfl hzx
    have hpc := (SimpleGraph.Walk.cons_isPath_iff h q).1 hp
    by_cases hz1 : z = q.getVert 0
    · rw [SimpleGraph.Walk.getVert_zero] at hz1
      subst hz1
      have hqnil : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne hzy
      have hx2 : q.snd ∈ q.support := q.getVert_mem_support 1
      have hne : x ≠ q.snd := fun e => hpc.2 (e ▸ hx2)
      apply Finset.one_lt_card.2
      refine ⟨x, ?_, q.snd, ?_, hne⟩
      · exact Finset.mem_filter.2 ⟨hsub x (by simp), h.symm⟩
      · exact Finset.mem_filter.2 ⟨hsub _ (by simp [hx2]), q.adj_snd hqnil⟩
    · rw [SimpleGraph.Walk.getVert_zero] at hz1
      exact interior_dg q hpc.1 (fun w hw => hsub w (by simp [hw])) z hz hz1 hzy

omit [Fintype V] in
lemma connIn_strip {S : Finset V} (h : ConnIn G S) : ConnIn G (strip G S) := by
  intro x hx y hy
  obtain ⟨p, hp⟩ := h x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1
  have hsub : ∀ z ∈ p.bypass.support, z ∈ S := fun z hz =>
    hp z (p.support_bypass_subset_support hz)
  refine ⟨p.bypass, fun z hz => Finset.mem_filter.2 ⟨hsub z hz, ?_⟩⟩
  by_cases hzx : z = x
  · subst hzx; exact (Finset.mem_filter.1 hx).2
  by_cases hzy : z = y
  · subst hzy; exact (Finset.mem_filter.1 hy).2
  exact interior_dg p.bypass p.bypass_isPath hsub z hz hzx hzy

omit [Fintype V] in
/-- The unique neighbour of a leaf of `S` lies in `strip S` whenever `strip S` contains a vertex
other than the leaf. -/
lemma nbr_mem_strip {S : Finset V} (hS : ConnIn G S) {ℓ u w : V} (hℓ : ℓ ∈ S)
    (huniq : ∀ x ∈ S, G.Adj ℓ x → x = u) (hw : w ∈ strip G S) (hℓw : ℓ ≠ w) :
    u ∈ strip G S := by
  obtain ⟨p, hp⟩ := hS ℓ hℓ w (Finset.mem_filter.1 hw).1
  have hsub : ∀ z ∈ p.bypass.support, z ∈ S := fun z hz =>
    hp z (p.support_bypass_subset_support hz)
  have hnil : ¬ p.bypass.Nil := SimpleGraph.Walk.not_nil_of_ne hℓw
  have hadj := p.bypass.adj_snd hnil
  have hsndS : p.bypass.snd ∈ S := hsub _ (p.bypass.getVert_mem_support 1)
  have hu : p.bypass.snd = u := huniq _ hsndS hadj
  by_cases hsw : p.bypass.snd = w
  · rw [← hu, hsw]; exact hw
  · rw [← hu]
    exact Finset.mem_filter.2 ⟨hsndS, interior_dg p.bypass p.bypass_isPath hsub _
      (p.bypass.getVert_mem_support 1) (G.ne_of_adj hadj).symm hsw⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma exists_nbr_of_connIn {T : Finset V} (hT : ConnIn G T) {v w : V} (hv : v ∈ T)
    (hw : w ∈ T) (hvw : v ≠ w) : ∃ x ∈ T, G.Adj v x := by
  obtain ⟨p, hp⟩ := hT v hv w hw
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hvw
  exact ⟨p.snd, hp _ (p.getVert_mem_support 1), p.adj_snd hnil⟩

end Forest

/-! ## The sequences `s_j`, `A_j`, `B_j` -/

section Seq

/-- `sP d (j + 1)` is `s_j`: `s_{-1} = 1`, `s_0 = x - 1`,
`s_j = (x - d) s_{j-1} + (d - 1) s_{j-2}`. -/
noncomputable def sP (d : ℕ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X - 1
  | n + 2 => (X - C (d : ℂ)) * sP d (n + 1) + ((d - 1 : ℕ) : ℂ[X]) * sP d n

/-- `ABseq d j = (A_j, B_j)`: the data of a vertex carrying a complete `(d-1)`-ary tree of
height `j` after its leaves have been eliminated. -/
noncomputable def ABseq (d : ℕ) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (X - 1, -1)
  | j + 1 => ((X - C (d : ℂ)) * (ABseq d j).1 ^ (d - 1) +
      ((d - 1 : ℕ) : ℂ[X]) * (-1) * (ABseq d j).2 * (ABseq d j).1 ^ (d - 1 - 1),
      (-1) * (ABseq d j).1 ^ (d - 1))

lemma sP_succ_succ (d n : ℕ) :
    sP d (n + 2) = (X - C (d : ℂ)) * sP d (n + 1) + ((d - 1 : ℕ) : ℂ[X]) * sP d n := by
  rw [sP]

lemma sP_monic (d : ℕ) : ∀ n, (sP d n).Monic ∧ (sP d n).natDegree = n
  | 0 => ⟨monic_one, natDegree_one⟩
  | 1 => by
    refine ⟨?_, ?_⟩
    · simpa [sP] using monic_X_sub_C (1 : ℂ)
    · simpa [sP] using natDegree_X_sub_C (1 : ℂ)
  | n + 2 => by
    obtain ⟨h1, h1'⟩ := sP_monic d (n + 1)
    obtain ⟨h0, h0'⟩ := sP_monic d n
    have hm : ((X - C (d : ℂ)) * sP d (n + 1)).Monic := (monic_X_sub_C _).mul h1
    have hdeg : ((X - C (d : ℂ)) * sP d (n + 1)).natDegree = n + 2 := by
      rw [(monic_X_sub_C _).natDegree_mul h1, natDegree_X_sub_C, h1']
      ring
    have hlt : (((d - 1 : ℕ) : ℂ[X]) * sP d n).degree <
        ((X - C (d : ℂ)) * sP d (n + 1)).degree := by
      rw [← map_natCast C, degree_eq_natDegree hm.ne_zero, hdeg]
      calc (C ((d - 1 : ℕ) : ℂ) * sP d n).degree ≤ (C ((d - 1 : ℕ) : ℂ)).degree + (sP d n).degree :=
            degree_mul_le _ _
        _ ≤ 0 + (sP d n).degree := by gcongr; exact degree_C_le
        _ = (n : WithBot ℕ) := by rw [zero_add, degree_eq_natDegree h0.ne_zero, h0']
        _ < ((n + 2 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : n < n + 2)
    rw [sP_succ_succ]
    exact ⟨hm.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hdeg]⟩

lemma sP_ne_zero (d n : ℕ) : sP d n ≠ 0 := (sP_monic d n).1.ne_zero

lemma eval_sP_succ_succ (d n : ℕ) (ρ : ℂ) :
    (sP d (n + 2)).eval ρ = (ρ - d) * (sP d (n + 1)).eval ρ + ((d - 1 : ℕ) : ℂ) * (sP d n).eval ρ := by
  rw [sP_succ_succ]
  simp

lemma sP_coprime (d : ℕ) (hd : 2 ≤ d) (ρ : ℂ) :
    ∀ n, ¬ ((sP d n).eval ρ = 0 ∧ (sP d (n + 1)).eval ρ = 0)
  | 0 => by simp [sP]
  | n + 1 => fun ⟨h1, h2⟩ => by
    have ih := sP_coprime d hd ρ n
    rw [eval_sP_succ_succ, h1, mul_zero, zero_add] at h2
    have hc : ((d - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : d - 1 ≠ 0)
    exact ih ⟨(mul_eq_zero.1 h2).resolve_left hc, h1⟩

/-- On the line `Re x = d` the ratios `s_j / s_{j-1}` have positive real part. -/
lemma sP_re_pos (d : ℕ) (hd : 2 ≤ d) (ρ : ℂ) (hρ : ρ.re = d) :
    ∀ n, (sP d n).eval ρ ≠ 0 ∧ 0 < ((sP d (n + 1)).eval ρ / (sP d n).eval ρ).re
  | 0 => by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    simp [sP, hρ]
    linarith
  | n + 1 => by
    obtain ⟨h0, hr⟩ := sP_re_pos d hd ρ hρ n
    have h1 : (sP d (n + 1)).eval ρ ≠ 0 := by
      intro h
      rw [h, zero_div, Complex.zero_re] at hr
      exact lt_irrefl _ hr
    refine ⟨h1, ?_⟩
    rw [eval_sP_succ_succ]
    set w := (sP d (n + 1)).eval ρ / (sP d n).eval ρ with hw
    have hw0 : w ≠ 0 := div_ne_zero h1 h0
    have hsplit : ((ρ - d) * (sP d (n + 1)).eval ρ + ((d - 1 : ℕ) : ℂ) * (sP d n).eval ρ) /
        (sP d (n + 1)).eval ρ = (ρ - d) + ((d - 1 : ℕ) : ℂ) * w⁻¹ := by
      rw [hw, inv_div]
      field_simp
    rw [hsplit, Complex.add_re, Complex.sub_re, hρ, Complex.natCast_re, sub_self, zero_add,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.inv_re]
    have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 hw0
    have hc : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    exact mul_pos hc (div_pos hr hn)

lemma sP_root_re_ne (d : ℕ) (hd : 2 ≤ d) {ρ : ℂ} (n : ℕ) (h : (sP d n).eval ρ = 0) :
    ρ.re ≠ d := fun hρ => (sP_re_pos d hd ρ hρ n).1 h

lemma exists_root_sP (d j : ℕ) : ∃ ρ : ℂ, (sP d (j + 1)).IsRoot ρ := by
  apply Complex.exists_root
  rw [degree_eq_natDegree (sP_ne_zero d _), (sP_monic d _).2]
  exact_mod_cast Nat.succ_pos j

lemma ABseq_rel (d : ℕ) (hd : 2 ≤ d) :
    ∀ j, (ABseq d j).1 * sP d j = -(ABseq d j).2 * sP d (j + 1)
  | 0 => by simp [ABseq, sP]
  | j + 1 => by
    have ih := ABseq_rel d hd j
    obtain ⟨k, hk⟩ : ∃ k, d - 1 = k + 1 := ⟨d - 2, by omega⟩
    rw [sP_succ_succ]
    simp only [ABseq, hk]
    push_cast
    linear_combination (-((k : ℂ[X]) + 1) * (ABseq d j).1 ^ k) * ih

lemma ABseq_fst_ne_zero (d : ℕ) (hd : 2 ≤ d) : ∀ j, (ABseq d j).1 ≠ 0
  | 0 => by simpa [ABseq] using X_sub_C_ne_zero (1 : ℂ)
  | j + 1 => by
    intro h
    have hrel := ABseq_rel d hd (j + 1)
    rw [h, zero_mul] at hrel
    have hB : (ABseq d (j + 1)).2 = (-1) * (ABseq d j).1 ^ (d - 1) := rfl
    rw [hB] at hrel
    have : (ABseq d j).1 ^ (d - 1) * sP d (j + 1 + 1) = 0 := by linear_combination -hrel
    rcases mul_eq_zero.1 this with h1 | h1
    · exact ABseq_fst_ne_zero d hd j (pow_eq_zero_iff (by omega) |>.1 h1)
    · exact sP_ne_zero d _ h1

lemma ABseq_snd_ne_zero (d : ℕ) (hd : 2 ≤ d) : ∀ j, (ABseq d j).2 ≠ 0
  | 0 => by simp [ABseq]
  | j + 1 => by
    show (-1) * (ABseq d j).1 ^ (d - 1) ≠ 0
    exact mul_ne_zero (by simp) (pow_ne_zero _ (ABseq_fst_ne_zero d hd j))

end Seq

/-! ## Root multiplicity after eliminating one layer of leaves -/

section Stage

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma rootMultiplicity_pow_eq {p : ℂ[X]} (hp : p ≠ 0) (ρ : ℂ) :
    ∀ n : ℕ, rootMultiplicity ρ (p ^ n) = n * rootMultiplicity ρ p
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),
      rootMultiplicity_pow_eq hp ρ n]
    ring

lemma Z_remove_zero_cols {R : Type*} [CommRing R] {S Q : Finset V} (hQS : Q ⊆ S)
    {a b : V → R} (hb : ∀ v ∈ Q, b v = 0) :
    Z G S a b = (∏ v ∈ Q, a v) * Z G (S \ Q) a b := by
  induction Q using Finset.induction_on generalizing S with
  | empty => simp
  | insert q Q hq ih =>
    have hqS : q ∈ S := hQS (mem_insert_self q Q)
    rw [Finset.prod_insert hq, Z_erase_of_col hqS (fun _ _ _ _ => hb q (mem_insert_self _ _)),
      ih (S := S.erase q)]
    · have hset : S.erase q \ Q = S \ insert q Q := by
        ext x
        simp only [mem_sdiff, mem_erase, mem_insert]
        tauto
      rw [hset]
      ring
    · exact fun x hx => mem_erase.2 ⟨fun h => hq (h ▸ hx), hQS (mem_insert_of_mem hx)⟩
    · exact fun v hv => hb v (mem_insert_of_mem hv)

omit [Fintype V] in
lemma sum_dg_eq_card {S L : Finset V}
    (hleaf : ∀ ℓ ∈ L, ∃ u ∈ S \ L, G.Adj ℓ u ∧ ∀ w ∈ S, G.Adj ℓ w → w = u) :
    ∑ u ∈ S \ L, dg G L u = L.card := by
  have h1 : ∀ u, dg G L u = ∑ ℓ ∈ L, if G.Adj u ℓ then 1 else 0 := fun u => by
    rw [dg, nb, Finset.card_filter]
  simp only [h1]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  obtain ⟨u, huST, hadj, huniq⟩ := hleaf ℓ hℓ
  rw [← Finset.card_filter]
  have : (S \ L).filter (fun x => G.Adj x ℓ) = {u} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hxa⟩
      exact huniq x (mem_sdiff.1 hx).1 hxa.symm
    · rintro rfl
      exact ⟨huST, hadj.symm⟩
  rw [this, card_singleton]

/-- Root multiplicity at a root of `s` after eliminating a layer `L` of leaves whose data is
`(A, B)`, where `A s' = -B s`. -/
theorem rootMult_stage {S L : Finset V} (hLS : L ⊆ S) {A B s s' : ℂ[X]} {ρ : ℂ} (δ : V → ℂ)
    (hrel : A * s' = -B * s) (hs : s.IsRoot ρ) (hs' : ¬ s'.IsRoot ρ) (hB : B ≠ 0)
    (hs0 : s ≠ 0)
    (hleaf : ∀ ℓ ∈ L, ∃ u ∈ S \ L, G.Adj ℓ u ∧ ∀ w ∈ S, G.Adj ℓ w → w = u)
    (hK : ∀ T ⊆ (S \ L).filter (fun v => dg G L v = 0), T.Nonempty → ∃ v ∈ T, dg G T v ≤ 1)
    (ε : ℝ) (hsign : ∀ v ∈ (S \ L).filter (fun v => dg G L v = 0), 0 < ε * (ρ - δ v).re) :
    rootMultiplicity ρ (Z G S (fun v => if v ∈ L then A else X - C (δ v))
        (fun v => if v ∈ L then B else -1)) =
      L.card * rootMultiplicity ρ B +
        (L.card - ((S \ L).filter (fun v => dg G L v ≠ 0)).card) * rootMultiplicity ρ s := by
  set Q := (S \ L).filter (fun v => dg G L v ≠ 0) with hQ
  set K := (S \ L).filter (fun v => dg G L v = 0) with hKdef
  set a' : V → ℂ[X] := fun u => (X - C (δ u)) * A ^ dg G L u +
    (dg G L u : ℂ[X]) * (-1) * B * A ^ (dg G L u - 1) with ha'
  set b' : V → ℂ[X] := fun u => (-1) * A ^ dg G L u with hb'
  have h1 : Z G S (fun v => if v ∈ L then A else X - C (δ v))
      (fun v => if v ∈ L then B else -1) = Z G (S \ L) a' b' := by
    rw [Z_elim_leaves (A := A) (B := B) hLS (fun ℓ hℓ => by simp [hℓ]) hleaf]
    apply Z_congr
    · intro v hv; simp [(mem_sdiff.1 hv).2, a']
    · intro v hv; simp [(mem_sdiff.1 hv).2, b']
  set a'' : V → ℂ[X] := fun u =>
    if dg G L u = 0 then X - C (δ u) else (X - C (δ u)) * s + (dg G L u : ℂ[X]) * s' with ha''
  set b'' : V → ℂ[X] := fun u => if dg G L u = 0 then -1 else -s with hb''
  set lam : V → ℂ[X] := fun u => (-1) ^ dg G L u * B ^ dg G L u * s ^ (dg G L u - 1) with hlamd
  have hk : ∀ m : ℕ, A ^ m * s' ^ m = (-B * s) ^ m := fun m => by rw [← mul_pow, hrel]
  have hpt : ∀ u, s' ^ dg G L u * a' u = lam u * a'' u ∧
      s' ^ dg G L u * b' u = lam u * b'' u := by
    intro u
    rcases Nat.eq_zero_or_pos (dg G L u) with h0 | hpos
    · simp [a', b', a'', b'', lam, h0]
    · obtain ⟨k, hk1⟩ : ∃ k, dg G L u = k + 1 := ⟨dg G L u - 1, by omega⟩
      simp only [a', b', a'', b'', lam, hk1, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero k)]
      constructor
      · have e : s' ^ (k + 1) * ((X - C (δ u)) * A ^ (k + 1) +
            ((k + 1 : ℕ) : ℂ[X]) * (-1) * B * A ^ k) =
            (X - C (δ u)) * (A ^ (k + 1) * s' ^ (k + 1)) -
              ((k + 1 : ℕ) : ℂ[X]) * B * s' * (A ^ k * s' ^ k) := by ring
        rw [e, hk, hk]
        ring
      · have e : s' ^ (k + 1) * ((-1) * A ^ (k + 1)) = -(A ^ (k + 1) * s' ^ (k + 1)) := by ring
        rw [e, hk]
        ring
  have hsum : ∑ u ∈ S \ L, dg G L u = L.card := sum_dg_eq_card hleaf
  have h2 : s' ^ L.card * Z G (S \ L) a' b' = (∏ u ∈ S \ L, lam u) * Z G (S \ L) a'' b'' := by
    rw [← hsum, ← Finset.prod_pow_eq_pow_sum,
      ← Z_scale (S := S \ L) (fun u => s' ^ dg G L u) a' b',
      ← Z_scale (S := S \ L) lam a'' b'']
    apply Z_congr
    · intro u _; exact (hpt u).1
    · intro u _; exact (hpt u).2
  have hsub1 : ∑ u ∈ S \ L, (dg G L u - 1) + Q.card = L.card := by
    rw [hQ, Finset.card_filter, ← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h0 : dg G L u = 0
    · simp [h0]
    · rw [if_pos h0]
      omega
  have hlam : ∏ u ∈ S \ L, lam u =
      (-1) ^ L.card * B ^ L.card * s ^ (L.card - Q.card) := by
    simp only [lam, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    congr 2
    omega
  have hQsub : Q ⊆ S \ L := Finset.filter_subset _ _
  have heval : (Z G (S \ L) a'' b'').eval ρ ≠ 0 := by
    have hm := map_Z (G := G) (Polynomial.evalRingHom ρ) (S \ L) a'' b''
    rw [Polynomial.coe_evalRingHom] at hm
    rw [hm, Z_remove_zero_cols hQsub]
    · have hset : (S \ L) \ Q = K := by
        ext x
        by_cases hx : dg G L x = 0 <;> simp [hQ, hKdef, hx]
      rw [hset]
      refine mul_ne_zero ?_ ?_
      · rw [Finset.prod_ne_zero_iff]
        intro u hu
        have h0 : dg G L u ≠ 0 := (mem_filter.1 hu).2
        have hs'0 : s'.eval ρ ≠ 0 := hs'
        simp only [a'', if_neg h0, eval_add, eval_mul,
          eval_natCast, hs.eq_zero, mul_zero, zero_add]
        exact mul_ne_zero (by exact_mod_cast h0) hs'0
      · have hc : Z G K (fun v => (a'' v).eval ρ) (fun v => (b'' v).eval ρ) =
            Z G K (fun v => ρ - δ v) (fun _ => -1) := by
          apply Z_congr
          · intro v hv
            have h0 : dg G L v = 0 := (mem_filter.1 hv).2
            simp [a'', h0]
          · intro v hv
            have h0 : dg G L v = 0 := (mem_filter.1 hv).2
            simp [b'', h0]
        rw [hc]
        exact Z_ne_zero_of_re hK ε K subset_rfl _ hsign
    · intro v hv
      have h0 : dg G L v ≠ 0 := (mem_filter.1 hv).2
      simp [b'', h0, hs.eq_zero]
  have hZ0 : Z G (S \ L) a'' b'' ≠ 0 := fun h => heval (by rw [h, eval_zero])
  have hm1n : (-1 : ℂ[X]) ^ L.card ≠ 0 := pow_ne_zero _ (by simp)
  have hmB : (-1 : ℂ[X]) ^ L.card * B ^ L.card ≠ 0 := mul_ne_zero hm1n (pow_ne_zero _ hB)
  have hlam0 : (-1 : ℂ[X]) ^ L.card * B ^ L.card * s ^ (L.card - Q.card) ≠ 0 :=
    mul_ne_zero hmB (pow_ne_zero _ hs0)
  rw [hlam] at h2
  have hP0 : Z G (S \ L) a' b' ≠ 0 := by
    intro h
    rw [h, mul_zero] at h2
    exact mul_ne_zero hlam0 hZ0 h2.symm
  have hs'n : s' ^ L.card ≠ 0 := pow_ne_zero _ (fun h => hs' (by rw [h]; simp))
  have hnr1 : ¬ (s' ^ L.card).IsRoot ρ := by
    simp only [IsRoot, eval_pow]
    exact pow_ne_zero _ hs'
  have hnr2 : ¬ ((-1 : ℂ[X]) ^ L.card).IsRoot ρ := by simp [IsRoot]
  have hm1 := congrArg (rootMultiplicity ρ) h2
  rw [rootMultiplicity_mul (mul_ne_zero hs'n hP0), rootMultiplicity_mul (mul_ne_zero hlam0 hZ0),
    rootMultiplicity_eq_zero hnr1, rootMultiplicity_eq_zero heval,
    rootMultiplicity_mul hlam0, rootMultiplicity_mul hmB, rootMultiplicity_eq_zero hnr2,
    rootMultiplicity_pow_eq hB, rootMultiplicity_pow_eq hs0] at hm1
  rw [h1]
  linarith

end Stage

/-! ## The signless Laplacian permanental polynomial -/

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The signless Laplacian `Q(G) = D(G) + A(G)`. -/
def signlessLaplacian : Matrix V V ℤ :=
  Matrix.diagonal (fun v => (G.degree v : ℤ)) + G.adjMatrix ℤ

/-- The signless Laplacian permanental polynomial `per(x I - Q(G))`. -/
noncomputable def permPoly : ℤ[X] :=
  ((X : ℤ[X]) • (1 : Matrix V V ℤ[X]) - (signlessLaplacian G).map C).permanent

/-- The star degree: the multiplicity of `1` as a root of `per(x I - Q(G))`. -/
noncomputable def starDegree : ℕ := rootMultiplicity 1 (permPoly G)

/-- The reversed polynomial `per(I - x Q(G))`. -/
noncomputable def psiPoly : ℤ[X] :=
  Z G univ (fun v => 1 - C (G.degree v : ℤ) * X) (fun _ => -X)

lemma permPoly_eq_Z :
    permPoly G = Z G univ (fun v => X - C (G.degree v : ℤ)) (fun _ => -1) := by
  unfold permPoly Z
  congr 1
  ext i j
  simp only [zmat, mem_univ, and_self, if_true, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, signlessLaplacian, Matrix.add_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases h : i = j
  · subst h; simp
  · by_cases ha : G.Adj i j <;> simp [h, ha]

lemma map_permPoly :
    (permPoly G).map (Int.castRingHom ℂ) =
      Z G univ (fun v => X - C (G.degree v : ℂ)) (fun _ => -1) := by
  rw [permPoly_eq_Z, ← Polynomial.coe_mapRingHom, map_Z]
  apply Z_congr <;> intro v _ <;> simp

end Defs

section Coeffs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `reflect` as an additive map, to push it through sums. -/
noncomputable def reflectHom (N : ℕ) : ℤ[X] →+ ℤ[X] where
  toFun := reflect N
  map_zero' := by simp
  map_add' f g := reflect_add f g N

omit [Fintype V] in
lemma reflect_prod (p : V → ℤ[X]) (hp : ∀ i, (p i).natDegree ≤ 1) :
    ∀ s : Finset V, reflect s.card (∏ i ∈ s, p i) = ∏ i ∈ s, reflect 1 (p i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      add_comm, reflect_mul _ _ (hp a), ih]
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ s, (p i).natDegree ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ => hp i
      _ = s.card := by simp

lemma zmat_univ_natDegree (σ : Equiv.Perm V) (i : V) :
    (zmat G univ (fun v => X - C (G.degree v : ℤ)) (fun _ => -1) (σ i) i).natDegree ≤ 1 := by
  simp only [zmat, mem_univ, and_self, if_true]
  split_ifs
  · exact natDegree_X_sub_C_le _
  · simp
  · simp

lemma reflect_permPoly : reflect (Fintype.card V) (permPoly G) = psiPoly G := by
  rw [permPoly_eq_Z, psiPoly, Z_eq, Z_eq]
  rw [show ∀ (s : Finset (Equiv.Perm V)) (f : Equiv.Perm V → ℤ[X]),
      reflect (Fintype.card V) (∑ σ ∈ s, f σ) = ∑ σ ∈ s, reflect (Fintype.card V) (f σ) from
      fun s f => map_sum (reflectHom (Fintype.card V)) f s]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.card_univ, reflect_prod _ (zmat_univ_natDegree σ)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [zmat, mem_univ, and_self, if_true]
  split_ifs
  · rw [reflect_sub, reflect_one_X, reflect_C, pow_one]
  · rw [reflect_neg, ← C_1, reflect_C, pow_one, map_one, one_mul]
  · simp

lemma psiPoly_coeff_zero : (psiPoly G).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, psiPoly, ← Polynomial.coe_evalRingHom, map_Z,
    Z_remove_zero_cols (Q := univ) subset_rfl (fun v _ => by simp)]
  simp [Z_empty]

lemma permPoly_natDegree_le : (permPoly G).natDegree ≤ Fintype.card V := by
  rw [permPoly_eq_Z, Z_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => zmat_univ_natDegree (G := G) σ i).trans (by simp)

lemma permPoly_coeff_card : (permPoly G).coeff (Fintype.card V) = 1 := by
  have h := congrArg (fun p => coeff p 0) (reflect_permPoly (G := G))
  simp only [coeff_reflect, revAt_zero] at h
  rw [h, psiPoly_coeff_zero]

lemma permPoly_natDegree : (permPoly G).natDegree = Fintype.card V :=
  natDegree_eq_of_le_of_coeff_ne_zero permPoly_natDegree_le (by rw [permPoly_coeff_card]; simp)

omit [Fintype V] in
/-- Products `∏ (1 - f v x)`: the first four coefficients. -/
lemma prod_lowcoeffs (f : V → ℤ) (S : Finset V) :
    (∏ v ∈ S, (1 - C (f v) * X)).coeff 0 = 1 ∧
    (∏ v ∈ S, (1 - C (f v) * X)).coeff 1 = -∑ v ∈ S, f v ∧
    2 * (∏ v ∈ S, (1 - C (f v) * X)).coeff 2 = (∑ v ∈ S, f v) ^ 2 - ∑ v ∈ S, f v ^ 2 ∧
    6 * (∏ v ∈ S, (1 - C (f v) * X)).coeff 3 =
      -((∑ v ∈ S, f v) ^ 3 - 3 * (∑ v ∈ S, f v) * (∑ v ∈ S, f v ^ 2) +
        2 * ∑ v ∈ S, f v ^ 3) := by
  induction S using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a S ha ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hexp : (1 - C (f a) * X) * ∏ v ∈ S, (1 - C (f v) * X) =
        ∏ v ∈ S, (1 - C (f v) * X) - C (f a) * (X * ∏ v ∈ S, (1 - C (f v) * X)) := by ring
    rw [hexp]
    simp only [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, mul_zero, sub_zero]
    refine ⟨h0, ?_, ?_, ?_⟩
    · rw [h1, h0]; ring
    · linear_combination h2 - 2 * f a * h1
    · linear_combination h3 - 3 * f a * h2

/-- `X^2 ∣ Z - ∏ a` when every edge weight is divisible by `X`. -/
lemma Z_sub_prod_dvd {S : Finset V} (a b : V → ℤ[X]) (hb : ∀ v, X ∣ b v) :
    X ^ 2 ∣ Z G S a b - ∏ v ∈ S, a v := by
  rw [Z_eq, ← Finset.add_sum_erase _ _ (mem_univ (1 : Equiv.Perm V))]
  have hid : ∏ i, zmat G S a b ((1 : Equiv.Perm V) i) i = ∏ v ∈ S, a v := by
    have : ∀ i, zmat G S a b ((1 : Equiv.Perm V) i) i = if i ∈ S then a i else 1 := by
      intro i; by_cases hi : i ∈ S <;> simp [zmat, hi]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hid, add_sub_cancel_left]
  refine Finset.dvd_sum fun σ hσ => ?_
  have hne : σ ≠ 1 := Finset.ne_of_mem_erase hσ
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  have hj : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
  have hij : σ i ≠ i := hi
  have hoff : ∀ k, σ k ≠ k → X ∣ zmat G S a b (σ k) k := by
    intro k hk
    unfold zmat
    split_ifs <;> first | exact hb k | exact dvd_zero _
  rw [prod_split _ _ _ σ i, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij, mem_univ _⟩),
    pow_two, ← mul_assoc]
  exact Dvd.dvd.mul_right (mul_dvd_mul (hoff i hi) (hoff _ hj)) _

end Coeffs

/-! ## Coefficients of `per(I - xQ)` for trees -/

section TreeCoeffs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
lemma nb_insert_erase {S : Finset V} {v x : V} (hv : v ∈ S) :
    nb G S x = if G.Adj x v then insert v (nb G (S.erase v) x) else nb G (S.erase v) x := by
  unfold nb
  conv_lhs => rw [← Finset.insert_erase hv]
  rw [Finset.filter_insert]

omit [Fintype V] in
lemma notMem_nb_erase {S : Finset V} {v x : V} : v ∉ nb G (S.erase v) x := by
  simp [nb]

variable (G) in
/-- Sum over ordered edges `(x, w)` inside `S` of `∏_{v ∈ S \ {x, w}} (1 - f v X)`. -/
noncomputable def Dsum (f : V → ℤ) (S : Finset V) : ℤ[X] :=
  ∑ x ∈ S, ∑ w ∈ nb G S x, ∏ v ∈ (S.erase x).erase w, (1 - C (f v) * X)

omit [Fintype V] in
lemma Dsum_split (f : V → ℤ) {S : Finset V} {v : V} (hv : v ∈ S) :
    Dsum G f S = ∑ w ∈ nb G S v, ∏ y ∈ (S.erase v).erase w, (1 - C (f y) * X) +
      ∑ x ∈ S.erase v, (if G.Adj x v then ∏ y ∈ (S.erase x).erase v, (1 - C (f y) * X) else 0) +
      (1 - C (f v) * X) * Dsum G f (S.erase v) := by
  rw [Dsum, ← Finset.add_sum_erase _ _ hv, add_assoc]
  congr 1
  rw [Dsum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxv : x ≠ v := Finset.ne_of_mem_erase hx
  have hrest : ∀ w ∈ nb G (S.erase v) x, ∏ y ∈ (S.erase x).erase w, (1 - C (f y) * X) =
      (1 - C (f v) * X) * ∏ y ∈ ((S.erase v).erase x).erase w, (1 - C (f y) * X) := by
    intro w hw
    have hwv : w ≠ v := fun h => notMem_nb_erase (h ▸ hw)
    have hvm : v ∈ (S.erase x).erase w :=
      Finset.mem_erase.2 ⟨hwv.symm, Finset.mem_erase.2 ⟨hxv.symm, hv⟩⟩
    rw [← Finset.mul_prod_erase _ _ hvm]
    congr 2
    rw [Finset.erase_right_comm, Finset.erase_right_comm (s := S)]
  rw [nb_insert_erase hv, Finset.mul_sum]
  split_ifs with ha
  · rw [Finset.sum_insert notMem_nb_erase]
    congr 1
    exact Finset.sum_congr rfl hrest
  · rw [zero_add]
    exact Finset.sum_congr rfl hrest

/-- `2 ψ ≡ 2 ∏ + X² D (mod X⁴)` on every vertex set of an acyclic graph. -/
lemma psi_mod4 (hG : G.IsAcyclic) (f : V → ℤ) : ∀ S : Finset V,
    X ^ 4 ∣ C 2 * Z G S (fun v => 1 - C (f v) * X) (fun _ => -X) -
      C 2 * ∏ v ∈ S, (1 - C (f v) * X) - X ^ 2 * Dsum G f S := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst hS; simp [Z_empty, Dsum]
    obtain ⟨v, hv, hdv⟩ := exists_low_dg hG hS
    have ihv := ih _ (Finset.erase_ssubset hv)
    have hd01 : dg G S v = 0 ∨ dg G S v = 1 := by omega
    rcases hd01 with hd | hd
    · have hnb : nb G S v = ∅ := Finset.card_eq_zero.1 hd
      have hZ : Z G S (fun v => 1 - C (f v) * X) (fun _ => -X) =
          (1 - C (f v) * X) * Z G (S.erase v) (fun v => 1 - C (f v) * X) (fun _ => -X) := by
        apply Z_erase_of_col hv
        intro w hw _ hadj
        have : w ∈ nb G S v := Finset.mem_filter.2 ⟨hw, hadj.symm⟩
        rw [hnb] at this
        simp at this
      have hD : Dsum G f S = (1 - C (f v) * X) * Dsum G f (S.erase v) := by
        rw [Dsum_split f hv, hnb, Finset.sum_empty, zero_add]
        have : ∑ x ∈ S.erase v, (if G.Adj x v then
            ∏ y ∈ (S.erase x).erase v, (1 - C (f y) * X) else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hna : ¬ G.Adj x v := by
            intro hadj
            have : x ∈ nb G S v := Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hx, hadj.symm⟩
            rw [hnb] at this
            simp at this
          simp [hna]
        rw [this, zero_add]
      rw [hZ, hD, ← Finset.mul_prod_erase _ _ hv]
      have e : C 2 * ((1 - C (f v) * X) * Z G (S.erase v) (fun v => 1 - C (f v) * X) (fun _ => -X)) -
          C 2 * ((1 - C (f v) * X) * ∏ y ∈ S.erase v, (1 - C (f y) * X)) -
          X ^ 2 * ((1 - C (f v) * X) * Dsum G f (S.erase v)) =
          (1 - C (f v) * X) * (C 2 * Z G (S.erase v) (fun v => 1 - C (f v) * X) (fun _ => -X) -
            C 2 * ∏ y ∈ S.erase v, (1 - C (f y) * X) - X ^ 2 * Dsum G f (S.erase v)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left ihv _
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hd
      have hu1 : u ∈ nb G S v := by rw [hu]; exact Finset.mem_singleton_self u
      have huS : u ∈ S := (Finset.mem_filter.1 hu1).1
      have hadj : G.Adj v u := (Finset.mem_filter.1 hu1).2
      have huniq : ∀ w ∈ S, G.Adj v w → w = u := fun w hw h => by
        have hw1 : w ∈ nb G S v := Finset.mem_filter.2 ⟨hw, h⟩
        rw [hu] at hw1
        exact Finset.mem_singleton.1 hw1
      have huv : u ≠ v := (G.ne_of_adj hadj).symm
      have huS' : u ∈ S.erase v := Finset.mem_erase.2 ⟨huv, huS⟩
      rw [Z_leaf hv huS hadj huniq]
      have hD : Dsum G f S = (1 - C (f v) * X) * Dsum G f (S.erase v) +
          2 * ∏ y ∈ (S.erase v).erase u, (1 - C (f y) * X) := by
        rw [Dsum_split f hv, hu, Finset.sum_singleton]
        have : ∑ x ∈ S.erase v, (if G.Adj x v then
            ∏ y ∈ (S.erase x).erase v, (1 - C (f y) * X) else 0) =
            ∏ y ∈ (S.erase v).erase u, (1 - C (f y) * X) := by
          rw [Finset.sum_eq_single_of_mem u huS']
          · rw [if_pos hadj.symm, Finset.erase_right_comm]
          · intro x hx hxu
            have hna : ¬ G.Adj x v := fun h =>
              hxu (huniq x (Finset.mem_of_mem_erase hx) h.symm)
            simp [hna]
        rw [this]
        ring
      have h2 := Z_sub_prod_dvd (G := G) (S := (S.erase v).erase u)
        (fun v => 1 - C (f v) * X) (fun _ => -X) (fun _ => by simp)
      obtain ⟨r, hr⟩ := h2
      rw [hD, ← Finset.mul_prod_erase _ _ hv]
      have e : C 2 * ((1 - C (f v) * X) * Z G (S.erase v) (fun v => 1 - C (f v) * X) (fun _ => -X) +
          -X * -X * Z G ((S.erase v).erase u) (fun v => 1 - C (f v) * X) (fun _ => -X)) -
          C 2 * ((1 - C (f v) * X) * ∏ y ∈ S.erase v, (1 - C (f y) * X)) -
          X ^ 2 * ((1 - C (f v) * X) * Dsum G f (S.erase v) +
            2 * ∏ y ∈ (S.erase v).erase u, (1 - C (f y) * X)) =
          (1 - C (f v) * X) * (C 2 * Z G (S.erase v) (fun v => 1 - C (f v) * X) (fun _ => -X) -
            C 2 * ∏ y ∈ S.erase v, (1 - C (f y) * X) - X ^ 2 * Dsum G f (S.erase v)) +
          X ^ 4 * (C 2 * r) := by
        rw [show X ^ 4 * (C 2 * r) = C 2 * X ^ 2 * (X ^ 2 * r) by ring, ← hr]
        simp only [map_ofNat]
        ring
      rw [e]
      exact dvd_add (Dvd.dvd.mul_left ihv _) (dvd_mul_right _ _)

omit [DecidableEq V] in
lemma sum_nb_swap (g : V → ℤ) :
    ∑ x, ∑ w ∈ nb G univ x, g w = ∑ w, (dg G univ w : ℤ) * g w := by
  simp only [nb, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [dg, nb, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x w
  · simp [h, h.symm]
  · have h' : ¬ G.Adj w x := fun h' => h h'.symm
    simp [h, h']

omit [DecidableEq V] in
lemma dg_univ (v : V) : dg G univ v = G.degree v := by
  rw [dg, nb, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

/-- Power sums of the degree sequence. -/
noncomputable def psum (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℤ :=
  ∑ v, (G.degree v : ℤ) ^ k

lemma psi_coeff_one : (psiPoly G).coeff 1 = -psum G 1 := by
  obtain ⟨r, hr⟩ := Z_sub_prod_dvd (G := G) (S := univ)
    (fun v => 1 - C (G.degree v : ℤ) * X) (fun _ => -X) (fun _ => by simp)
  have h := congrArg (fun p => coeff p 1) hr
  simp only [coeff_sub, coeff_X_pow_mul', show ¬ (2 ≤ 1) by omega, if_false] at h
  rw [psiPoly, sub_eq_zero.1 h, (prod_lowcoeffs _ _).2.1, psum]
  simp

lemma psi_tree_coeffs (hG : G.IsAcyclic) :
    2 * (psiPoly G).coeff 2 = psum G 1 ^ 2 - psum G 2 + psum G 1 ∧
    6 * (psiPoly G).coeff 3 = -(psum G 1 ^ 3 - 3 * psum G 1 * psum G 2 + 2 * psum G 3) -
      3 * (psum G 1 ^ 2 - 2 * psum G 2) := by
  set f : V → ℤ := fun v => (G.degree v : ℤ) with hf
  have p1 : psum G 1 = ∑ v, f v := by simp [psum, f]
  have p2 : psum G 2 = ∑ v, f v ^ 2 := rfl
  have p3 : psum G 3 = ∑ v, f v ^ 3 := rfl
  rw [p1, p2, p3]
  obtain ⟨r, hr⟩ := psi_mod4 hG f univ
  obtain ⟨_, _, h2, h3⟩ := prod_lowcoeffs f univ
  have hc2 := congrArg (fun p => coeff p 2) hr
  have hc3 := congrArg (fun p => coeff p 3) hr
  simp only [coeff_sub, coeff_C_mul, coeff_X_pow_mul'] at hc2 hc3
  rw [if_pos (by norm_num : 2 ≤ 2), if_neg (by norm_num : ¬ 4 ≤ 2),
    show (2 : ℕ) - 2 = 0 from rfl] at hc2
  rw [if_pos (by norm_num : 2 ≤ 3), if_neg (by norm_num : ¬ 4 ≤ 3),
    show (3 : ℕ) - 2 = 1 from rfl] at hc3
  have hcard : ∀ x, ((nb G univ x).card : ℤ) = f x := fun x => by
    simp only [f]; rw [← dg_univ]; rfl
  have hcard' : ∀ x, ((dg G univ x : ℕ) : ℤ) = f x := fun x => by
    simp only [f]; rw [dg_univ]
  have hD0 : (Dsum G f univ).coeff 0 = ∑ v, f v := by
    rw [Dsum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [finsetSum_coeff]
    simp only [(prod_lowcoeffs f _).1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hcard x
  have hin : ∀ x, ∀ w ∈ nb G univ x,
      (∏ v ∈ (univ.erase x).erase w, (1 - C (f v) * X)).coeff 1 =
        (f x - ∑ v, f v) + f w := by
    intro x w hw
    have hwx : w ≠ x := (G.ne_of_adj (Finset.mem_filter.1 hw).2).symm
    rw [(prod_lowcoeffs f _).2.1, Finset.sum_erase_eq_sub (Finset.mem_erase.2 ⟨hwx, mem_univ w⟩),
      Finset.sum_erase_eq_sub (mem_univ x)]
    ring
  have hD1 : (Dsum G f univ).coeff 1 = -(∑ v, f v) ^ 2 + 2 * ∑ v, f v ^ 2 := by
    rw [Dsum, finsetSum_coeff]
    have hx : ∀ x, (∑ w ∈ nb G univ x, ∏ v ∈ (univ.erase x).erase w, (1 - C (f v) * X)).coeff 1 =
        f x * f x - f x * ∑ v, f v + ∑ w ∈ nb G univ x, f w := by
      intro x
      rw [finsetSum_coeff, Finset.sum_congr rfl (hin x), Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, hcard x]
      ring
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_nb_swap f, ← Finset.sum_mul]
    simp only [hcard']
    simp only [← pow_two]
    ring
  constructor
  · rw [psiPoly]
    linear_combination hc2 + h2 + hD0
  · rw [psiPoly]
    linear_combination 3 * hc3 + h3 + 3 * hD1

end TreeCoeffs

/-! ## Leaf stripping of trees whose degrees lie in `{1, d}` -/

section Layers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Every vertex of `S` has `1` or `d` neighbours inside `S`. -/
def DegOK (d : ℕ) (S : Finset V) : Prop := ∀ v ∈ S, dg G S v = 1 ∨ dg G S v = d

variable (G) in
/-- The leaves removed at step `j`. -/
def Lyr (j : ℕ) : Finset V := lay G j \ lay G (j + 1)

variable (G) in
/-- Vertices of `lay (j+1)` adjacent to a vertex of `Lyr j`. -/
def qcnt (j : ℕ) : ℕ := ((lay G j \ Lyr G j).filter (fun v => dg G (Lyr G j) v ≠ 0)).card

omit [DecidableEq V] in
lemma lay_succ_eq (j : ℕ) : lay G (j + 1) = strip G (lay G j) := rfl

omit [DecidableEq V] in
lemma lay_succ_subset (j : ℕ) : lay G (j + 1) ⊆ lay G j := Finset.filter_subset _ _

lemma lay_sdiff_Lyr (j : ℕ) : lay G j \ Lyr G j = lay G (j + 1) := by
  unfold Lyr
  exact Finset.sdiff_sdiff_eq_self (lay_succ_subset j)

lemma Lyr_subset (j : ℕ) : Lyr G j ⊆ lay G j := Finset.sdiff_subset

lemma mem_Lyr {j : ℕ} {v : V} : v ∈ Lyr G j ↔ v ∈ lay G j ∧ dg G (lay G j) v < 2 := by
  simp only [Lyr, mem_sdiff, lay_succ_eq, strip, mem_filter, not_and, not_le]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

lemma card_lay_succ (j : ℕ) : (lay G (j + 1)).card = (lay G j).card - (Lyr G j).card := by
  rw [Lyr, Finset.card_sdiff_of_subset (lay_succ_subset j)]
  have := Finset.card_le_card (lay_succ_subset (G := G) j)
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma connIn_univ (hG : G.Connected) : ConnIn G univ := fun x _ y _ => by
  obtain ⟨p⟩ := hG.preconnected x y
  exact ⟨p, fun _ _ => mem_univ _⟩

lemma connIn_lay (hc : ConnIn G univ) : ∀ j, ConnIn G (lay G j)
  | 0 => hc
  | j + 1 => connIn_strip (connIn_lay hc j)

omit [Fintype V] in
lemma dg_split {S S' : Finset V} (h : S' ⊆ S) (u : V) :
    dg G S u = dg G S' u + dg G (S \ S') u := by
  unfold dg nb
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
  congr 1
  ext x
  by_cases hx : x ∈ S'
  · simp [hx, h hx]
  · simp [hx]

lemma leaf_nbr {d j : ℕ} (hc : ConnIn G (lay G j)) (hok : DegOK G d (lay G j)) (hd : 2 ≤ d)
    (hne : (lay G (j + 1)).Nonempty) :
    ∀ ℓ ∈ Lyr G j, ∃ u ∈ lay G (j + 1), G.Adj ℓ u ∧ ∀ w ∈ lay G j, G.Adj ℓ w → w = u := by
  intro ℓ hℓ
  obtain ⟨hℓl, hlt⟩ := mem_Lyr.1 hℓ
  have h1 : dg G (lay G j) ℓ = 1 := by
    rcases hok ℓ hℓl with h | h
    · exact h
    · omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
  have hu1 : u ∈ nb G (lay G j) ℓ := by rw [hu]; exact Finset.mem_singleton_self u
  have hadj : G.Adj ℓ u := (Finset.mem_filter.1 hu1).2
  have huniq : ∀ w ∈ lay G j, G.Adj ℓ w → w = u := fun w hw h => by
    have hw1 : w ∈ nb G (lay G j) ℓ := Finset.mem_filter.2 ⟨hw, h⟩
    rw [hu] at hw1
    exact Finset.mem_singleton.1 hw1
  obtain ⟨w, hw⟩ := hne
  have hℓw : ℓ ≠ w := fun h => (mem_sdiff.1 hℓ).2 (h ▸ hw)
  exact ⟨u, nbr_mem_strip hc hℓl huniq hw hℓw, hadj, huniq⟩

lemma leaf_nbr' {d j : ℕ} (hc : ConnIn G (lay G j)) (hok : DegOK G d (lay G j)) (hd : 2 ≤ d)
    (hne : (lay G (j + 1)).Nonempty) :
    ∀ ℓ ∈ Lyr G j, ∃ u ∈ lay G j \ Lyr G j, G.Adj ℓ u ∧ ∀ w ∈ lay G j, G.Adj ℓ w → w = u := by
  rw [lay_sdiff_Lyr]
  exact leaf_nbr hc hok hd hne

omit [DecidableEq V] in
lemma dg_eq_d_of_mem_succ {d j : ℕ} (hok : DegOK G d (lay G j)) {u : V}
    (hu : u ∈ lay G (j + 1)) : dg G (lay G j) u = d := by
  have h := (Finset.mem_filter.1 hu)
  rcases hok u h.1 with h1 | h1
  · have := h.2; omega
  · exact h1

variable (G) in
/-- Diagonal data after `j` layers have been eliminated. -/
noncomputable def dataA (d j : ℕ) : V → ℂ[X] :=
  fun v => if v ∈ Lyr G j then (ABseq d j).1 else X - C (d : ℂ)

variable (G) in
/-- Edge data after `j` layers have been eliminated. -/
noncomputable def dataB (d j : ℕ) : V → ℂ[X] :=
  fun v => if v ∈ Lyr G j then (ABseq d j).2 else -1

lemma ABseq_succ (d j : ℕ) : ABseq d (j + 1) =
    ((X - C (d : ℂ)) * (ABseq d j).1 ^ (d - 1) +
      ((d - 1 : ℕ) : ℂ[X]) * (-1) * (ABseq d j).2 * (ABseq d j).1 ^ (d - 1 - 1),
      (-1) * (ABseq d j).1 ^ (d - 1)) := rfl

lemma absorbed_data {d j : ℕ} (hd : 2 ≤ d) (hok : DegOK G d (lay G j)) (hok1 : DegOK G d (lay G (j + 1)))
    {u : V} (hu : u ∈ lay G (j + 1)) :
    (u ∈ Lyr G (j + 1) ∧ dg G (Lyr G j) u = d - 1) ∨
      (u ∉ Lyr G (j + 1) ∧ dg G (Lyr G j) u = 0) := by
  have hsplit := dg_split (G := G) (lay_succ_subset (G := G) j) u
  rw [dg_eq_d_of_mem_succ hok hu] at hsplit
  have hL : lay G j \ lay G (j + 1) = Lyr G j := rfl
  rw [hL] at hsplit
  by_cases hu1 : u ∈ Lyr G (j + 1)
  · left
    have := (mem_Lyr.1 hu1).2
    rcases hok1 u hu with h | h
    · exact ⟨hu1, by omega⟩
    · omega
  · right
    rcases hok1 u hu with h | h
    · exact absurd (mem_Lyr.2 ⟨hu, by omega⟩) hu1
    · exact ⟨hu1, by omega⟩

lemma phi_eq_layer {d : ℕ} (hd : 3 ≤ d) (hc : ConnIn G univ)
    (hdeg : ∀ v, G.degree v = 1 ∨ G.degree v = d) (j : ℕ) :
    (∀ i ≤ j, DegOK G d (lay G i)) → (lay G j).Nonempty →
      Z G univ (fun v => X - C (G.degree v : ℂ)) (fun _ => -1) =
        Z G (lay G j) (dataA G d j) (dataB G d j) := by
  induction j with
  | zero =>
    intro _ _
    apply Z_congr
    · intro v _
      have hm : v ∈ Lyr G 0 ↔ G.degree v = 1 := by
        rw [mem_Lyr, show lay G 0 = univ from rfl, dg_univ]
        rcases hdeg v with h | h
        · simp [h]
        · simp [h]; omega
      unfold dataA
      rcases hdeg v with h | h
      · rw [if_pos (hm.2 h), h]; simp [ABseq]
      · rw [if_neg (fun h' => by have := hm.1 h'; omega), h]
    · intro v _
      unfold dataB
      split_ifs <;> simp [ABseq]
  | succ j ih =>
    intro hok hne
    have hne' : (lay G j).Nonempty := hne.mono (lay_succ_subset j)
    rw [ih (fun i hi => hok i (by omega)) hne']
    have hokj := hok j (by omega)
    have hok1 := hok (j + 1) le_rfl
    rw [Z_elim_leaves (A := (ABseq d j).1) (B := (ABseq d j).2) (Lyr_subset j)
      (fun ℓ hℓ => by simp [dataA, dataB, hℓ])
      (leaf_nbr' (connIn_lay hc j) hokj (by omega) hne), lay_sdiff_Lyr]
    apply Z_congr
    · intro u hu
      have huL : u ∉ Lyr G j := fun h => (mem_sdiff.1 h).2 hu
      simp only [dataA, dataB, if_neg huL]
      rcases absorbed_data (by omega) hokj hok1 hu with ⟨hu1, ht⟩ | ⟨hu1, ht⟩
      · rw [if_pos hu1, ht, ABseq_succ]
      · rw [if_neg hu1, ht]; simp
    · intro u hu
      have huL : u ∉ Lyr G j := fun h => (mem_sdiff.1 h).2 hu
      simp only [dataB, if_neg huL]
      rcases absorbed_data (by omega) hokj hok1 hu with ⟨hu1, ht⟩ | ⟨hu1, ht⟩
      · rw [if_pos hu1, ht, ABseq_succ]
      · rw [if_neg hu1, ht]; simp

/-- The multiplicity formula at stage `j` for a tree with degrees in `{1, d}`. -/
theorem tree_stage {d : ℕ} (hd : 3 ≤ d) (hT : G.IsTree)
    (hdeg : ∀ v, G.degree v = 1 ∨ G.degree v = d) (j : ℕ)
    (hok : ∀ i ≤ j, DegOK G d (lay G i)) (h2 : 2 ≤ (lay G (j + 1)).card) {ρ : ℂ}
    (hρ : (sP d (j + 1)).IsRoot ρ) :
    rootMultiplicity ρ ((permPoly G).map (Int.castRingHom ℂ)) =
      (Lyr G j).card * rootMultiplicity ρ (ABseq d j).2 +
        ((Lyr G j).card - qcnt G j) * rootMultiplicity ρ (sP d (j + 1)) := by
  have hc := connIn_univ hT.connected
  have hne : (lay G (j + 1)).Nonempty := Finset.card_pos.1 (by omega)
  rw [map_permPoly, phi_eq_layer hd hc hdeg j hok (hne.mono (lay_succ_subset j))]
  have hre : (ρ - (d : ℂ)).re ≠ 0 := by
    rw [Complex.sub_re, Complex.natCast_re]
    exact sub_ne_zero.2 (sP_root_re_ne d (by omega) (j + 1) hρ)
  have hs' : ¬ (sP d j).IsRoot ρ := fun h => sP_coprime d (by omega) ρ j ⟨h, hρ⟩
  exact rootMult_stage (Lyr_subset j) (fun _ => (d : ℂ)) (ABseq_rel d (by omega) j) hρ hs'
    (ABseq_snd_ne_zero d (by omega) j) (sP_ne_zero d _)
    (leaf_nbr' (connIn_lay hc j) (hok j le_rfl) (by omega) hne)
    (fun T _ hT' => exists_low_dg hT.isAcyclic hT') (ρ - (d : ℂ)).re
    (fun _ _ => mul_self_pos.2 hre)

/-- Counting at stage `j`. -/
lemma stage_counts {d : ℕ} (hd : 3 ≤ d) (hc : ConnIn G univ) (j : ℕ)
    (hok : DegOK G d (lay G j)) (h2 : 2 ≤ (lay G (j + 1)).card) :
    qcnt G j ≤ (Lyr G j).card ∧ (Lyr G j).card ≤ (d - 1) * qcnt G j ∧
      ((d - 1) * qcnt G j = (Lyr G j).card → DegOK G d (lay G (j + 1))) ∧
      (DegOK G d (lay G (j + 1)) →
        (d - 1) * qcnt G j = (Lyr G j).card ∧ (Lyr G (j + 1)).card = qcnt G j) := by
  have hne : (lay G (j + 1)).Nonempty := Finset.card_pos.1 (by omega)
  have hsum := sum_dg_eq_card (leaf_nbr' (connIn_lay hc j) hok (by omega) hne)
  rw [lay_sdiff_Lyr] at hsum
  have hq : qcnt G j = ((lay G (j + 1)).filter (fun v => dg G (Lyr G j) v ≠ 0)).card := by
    rw [qcnt, lay_sdiff_Lyr]
  rw [hq]
  set Q := (lay G (j + 1)).filter (fun v => dg G (Lyr G j) v ≠ 0) with hQ
  -- `t u + dg (lay (j+1)) u = d` and `dg (lay (j+1)) u ≥ 1`
  have hrel : ∀ u ∈ lay G (j + 1), dg G (lay G (j + 1)) u + dg G (Lyr G j) u = d ∧
      1 ≤ dg G (lay G (j + 1)) u := by
    intro u hu
    have hsplit := dg_split (G := G) (lay_succ_subset (G := G) j) u
    rw [dg_eq_d_of_mem_succ hok hu] at hsplit
    refine ⟨hsplit.symm, ?_⟩
    obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne (by omega : 1 < (lay G (j + 1)).card) u
    obtain ⟨x, hx, hadj⟩ := exists_nbr_of_connIn (connIn_lay hc (j + 1)) hu hw (Ne.symm hwu)
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hadj⟩⟩
  have hQcard : Q.card = ∑ u ∈ lay G (j + 1), if dg G (Lyr G j) u ≠ 0 then 1 else 0 :=
    Finset.card_filter _ _
  have hsumite : ∑ u ∈ lay G (j + 1), dg G (Lyr G j) u =
      ∑ u ∈ lay G (j + 1), if dg G (Lyr G j) u ≠ 0 then dg G (Lyr G j) u else 0 :=
    Finset.sum_congr rfl fun u _ => by split_ifs with h <;> simp_all
  have hle : ∀ u ∈ lay G (j + 1), (if dg G (Lyr G j) u ≠ 0 then dg G (Lyr G j) u else 0) ≤
      if dg G (Lyr G j) u ≠ 0 then d - 1 else 0 := by
    intro u hu
    have := hrel u hu
    split_ifs <;> omega
  have hmulQ : (d - 1) * Q.card = ∑ u ∈ lay G (j + 1), if dg G (Lyr G j) u ≠ 0 then d - 1 else 0 := by
    rw [hQcard, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hQcard, ← hsum]
    exact Finset.sum_le_sum fun u _ => by split_ifs with h <;> omega
  · rw [← hsum, hsumite, hmulQ]
    exact Finset.sum_le_sum hle
  · intro heq
    rw [← hsum, hsumite, hmulQ] at heq
    have hpt := (Finset.sum_eq_sum_iff_of_le hle).1 heq.symm
    intro u hu
    have h1 := hrel u hu
    have h2' := hpt u hu
    by_cases h0 : dg G (Lyr G j) u = 0
    · right; omega
    · left
      rw [if_pos h0, if_pos h0] at h2'
      omega
  · intro hok1
    have hval : ∀ u ∈ lay G (j + 1), dg G (Lyr G j) u = 0 ∨ dg G (Lyr G j) u = d - 1 := by
      intro u hu
      have h1 := hrel u hu
      rcases hok1 u hu with h | h <;> omega
    constructor
    · rw [← hsum, hsumite, hmulQ]
      refine Finset.sum_congr rfl fun u hu => ?_
      rcases hval u hu with h | h <;> simp [h]
    · congr 1
      ext u
      rw [mem_Lyr, hQ, Finset.mem_filter]
      constructor
      · rintro ⟨hu, hlt⟩
        have h1 := hrel u hu
        exact ⟨hu, by omega⟩
      · rintro ⟨hu, h0⟩
        have h1 := hrel u hu
        rcases hval u hu with h | h
        · exact absurd h h0
        · exact ⟨hu, by omega⟩

end Layers

/-! ## The balanced tree `T(h, d)`

Vertices are numbered in breadth-first order. The root is `0`; the children of `p` are the
indices `k` with `cl d p ≤ k < cl d (p + 1)`, where `cl d 0 = 1` and `cl d p = p (d - 1) + 2`
for `p ≥ 1`. So the root has `d` children and every other vertex has `d - 1` children. Level `m`
ends at index `btN d m - 1`, and `T(h, d)` is the induced graph on `{0, …, btN d h - 1}`. -/

section Balanced

lemma isTree_iff_card' {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsTree ↔ G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

/-- Index of the first child of `p`. -/
def cl (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | p + 1 => (p + 1) * (d - 1) + 2

/-- `Ch d p k`: `k` is a child of `p`. -/
def Ch (d p k : ℕ) : Prop := cl d p ≤ k ∧ k < cl d (p + 1)

instance (d p k : ℕ) : Decidable (Ch d p k) :=
  inferInstanceAs (Decidable (cl d p ≤ k ∧ k < cl d (p + 1)))

/-- Number of vertices of `T(h, d)`. -/
def btN (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => cl d (btN d m)

lemma ch_irrefl (d p : ℕ) : ¬ Ch d p p := by
  rintro ⟨h1, h2⟩
  cases p with
  | zero => simp [cl] at h1
  | succ q =>
    simp only [cl] at h1 h2
    rcases Nat.eq_zero_or_pos (d - 1) with hc | hc
    · rw [hc] at h1 h2; omega
    · nlinarith

/-- The balanced tree `T(h, d)`: every non-leaf vertex has degree `d` and every leaf has
depth `h`. -/
def balancedTree (h d : ℕ) : SimpleGraph (Fin (btN d h)) where
  Adj i j := Ch d i j ∨ Ch d j i
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> exact ch_irrefl d i h⟩

instance (h d : ℕ) : DecidableRel (balancedTree h d).Adj :=
  fun i j => inferInstanceAs (Decidable (Ch d i j ∨ Ch d j i))

variable {d : ℕ}

lemma one_le_cl (p : ℕ) : 1 ≤ cl d p := by
  cases p with
  | zero => simp [cl]
  | succ q => simp only [cl]; omega

lemma cl_lt_succ (hd : 2 ≤ d) (p : ℕ) : cl d p < cl d (p + 1) := by
  have : 1 ≤ d - 1 := by omega
  cases p with
  | zero => simp only [cl]; omega
  | succ q => simp only [cl]; nlinarith

lemma cl_mono (hd : 2 ≤ d) {p q : ℕ} (h : p ≤ q) : cl d p ≤ cl d q := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (cl_lt_succ hd _).le

lemma lt_cl (hd : 2 ≤ d) (p : ℕ) : p < cl d p := by
  have : 1 ≤ d - 1 := by omega
  cases p with
  | zero => simp [cl]
  | succ q => simp only [cl]; nlinarith

lemma ch_lt (hd : 2 ≤ d) {p k : ℕ} (h : Ch d p k) : p < k := (lt_cl hd p).trans_le h.1

lemma ch_unique (hd : 2 ≤ d) {p p' k : ℕ} (h : Ch d p k) (h' : Ch d p' k) : p = p' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have h1 := cl_mono hd (show p + 1 ≤ p' by omega)
    have h2 := h.2
    have h3 := h'.1
    omega
  · have h1 := cl_mono hd (show p' + 1 ≤ p by omega)
    have h2 := h.1
    have h3 := h'.2
    omega

lemma exists_parent (hd : 2 ≤ d) : ∀ k, 1 ≤ k → ∃ p, Ch d p k
  | 0, h => absurd h (by omega)
  | k + 1, _ => by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine ⟨0, ?_, ?_⟩ <;> simp only [cl] <;> omega
    · obtain ⟨p, hp1, hp2⟩ := exists_parent hd k hk
      by_cases h : k + 1 < cl d (p + 1)
      · exact ⟨p, by omega, h⟩
      · exact ⟨p + 1, by omega, by have := cl_lt_succ hd (p + 1); omega⟩

lemma cl_diff (hd : 2 ≤ d) (p : ℕ) : cl d (p + 1) - cl d p = if p = 0 then d else d - 1 := by
  cases p with
  | zero => simp only [cl, if_true]; omega
  | succ q =>
    simp only [cl, Nat.succ_ne_zero, if_false]
    rw [show (q + 1 + 1) * (d - 1) = (q + 1) * (d - 1) + (d - 1) by ring]
    omega

lemma btN_succ (m : ℕ) : btN d (m + 1) = cl d (btN d m) := rfl

lemma one_le_btN (m : ℕ) : 1 ≤ btN d m := by
  cases m with
  | zero => simp [btN]
  | succ m => rw [btN_succ]; exact one_le_cl _

lemma btN_lt_succ (hd : 2 ≤ d) (m : ℕ) : btN d m < btN d (m + 1) := lt_cl hd _

lemma btN_mono (hd : 2 ≤ d) {m n : ℕ} (h : m ≤ n) : btN d m ≤ btN d n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (btN_lt_succ hd _).le

lemma btN_one (hd : 1 ≤ d) : btN d 1 = d + 1 := by
  simp only [btN, cl]; omega

lemma btN_succ_eq {m : ℕ} (hm : 1 ≤ btN d m) : btN d (m + 1) = btN d m * (d - 1) + 2 := by
  rw [btN_succ]
  obtain ⟨q, hq⟩ : ∃ q, btN d m = q + 1 := ⟨btN d m - 1, by omega⟩
  rw [hq]; rfl

/-- Counting a predicate on `Fin n` that only depends on values. -/
lemma card_fin_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter (fun k : Fin n => P k.val)).card = ((range n).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k.isLt, hk⟩
  · rintro ⟨hx, hP⟩; exact ⟨⟨x, hx⟩, hP, rfl⟩

lemma card_range_filter_Ico {n a b : ℕ} (hb : b ≤ n) :
    ((range n).filter (fun k => a ≤ k ∧ k < b)).card = b - a := by
  rw [show (range n).filter (fun k => a ≤ k ∧ k < b) = Finset.Ico a b by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega]
  simp

lemma card_fin_lt {n b : ℕ} (hb : b ≤ n) :
    (univ.filter (fun k : Fin n => k.val < b)).card = b := by
  have e : (univ.filter (fun k : Fin n => k.val < b)).card =
      ((range n).filter (fun k => 0 ≤ k ∧ k < b)).card := by
    rw [show (univ.filter (fun k : Fin n => k.val < b)) =
      (univ.filter (fun k : Fin n => 0 ≤ k.val ∧ k.val < b)) by simp]
    exact card_fin_filter n (fun k => 0 ≤ k ∧ k < b)
  rw [e, card_range_filter_Ico hb]
  simp

/-- The initial segment of the first `btN d m` vertices. -/
def seg (h m d : ℕ) : Finset (Fin (btN d h)) := univ.filter (fun k => k.val < btN d m)

lemma mem_seg {h m : ℕ} {i : Fin (btN d h)} : i ∈ seg h m d ↔ i.val < btN d m := by
  simp [seg]

lemma card_seg (hd : 2 ≤ d) {h m : ℕ} (hm : m ≤ h) : (seg h m d).card = btN d m :=
  card_fin_lt (btN_mono hd hm)

/-- Degrees inside an initial segment. -/
lemma dg_seg (hd : 2 ≤ d) {h m : ℕ} (hm : m ≤ h) (i : Fin (btN d h)) (hi : i.val < btN d m) :
    dg (balancedTree h d) (seg h m d) i =
      (if i.val = 0 then 0 else 1) +
        (if m = 0 then 0 else if i.val < btN d (m - 1) then cl d (i.val + 1) - cl d i.val else 0) := by
  have hsplit : nb (balancedTree h d) (seg h m d) i =
      (univ.filter (fun k : Fin (btN d h) => k.val < btN d m ∧ Ch d k.val i.val)) ∪
      (univ.filter (fun k : Fin (btN d h) => k.val < btN d m ∧ Ch d i.val k.val)) := by
    ext k
    simp only [nb, seg, mem_filter, mem_univ, true_and, mem_union]
    show (k.val < btN d m ∧ (Ch d i k ∨ Ch d k i)) ↔ _
    exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun h => Or.inr ⟨h1, h⟩) (fun h => Or.inl ⟨h1, h⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩)⟩
  have hdisj : Disjoint (univ.filter (fun k : Fin (btN d h) => k.val < btN d m ∧ Ch d k.val i.val))
      (univ.filter (fun k : Fin (btN d h) => k.val < btN d m ∧ Ch d i.val k.val)) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    have := ch_lt hd h1.2
    have := ch_lt hd h2.2
    omega
  have e1 : (univ.filter (fun k : Fin (btN d h) => k.val < btN d m ∧ Ch d k.val i.val)).card =
      ((range (btN d h)).filter (fun k => k < btN d m ∧ Ch d k i.val)).card :=
    card_fin_filter _ (fun k => k < btN d m ∧ Ch d k i.val)
  have e2 : (univ.filter (fun k : Fin (btN d h) => k.val < btN d m ∧ Ch d i.val k.val)).card =
      ((range (btN d h)).filter (fun k => k < btN d m ∧ Ch d i.val k)).card :=
    card_fin_filter _ (fun k => k < btN d m ∧ Ch d i.val k)
  rw [dg, hsplit, Finset.card_union_of_disjoint hdisj, e1, e2]
  congr 1
  · -- parents
    by_cases h0 : i.val = 0
    · rw [if_pos h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      have := hk.2.1
      have := one_le_cl (d := d) k
      omega
    · rw [if_neg h0]
      obtain ⟨p, hp⟩ := exists_parent hd i.val (by omega)
      rw [Finset.card_eq_one]
      refine ⟨p, ?_⟩
      ext k
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨_, _, hk⟩; exact ch_unique hd hk hp
      · rintro rfl
        have := ch_lt hd hp
        have := btN_mono hd hm
        exact ⟨by omega, by omega, hp⟩
  · -- children
    have hcl := cl_lt_succ hd i.val
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos rfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      have h1 : i.val = 0 := by simp only [btN] at hi; omega
      have := hk.2.1
      rw [h1] at this
      simp only [btN] at hk
      simp only [cl] at this
      omega
    · rw [if_neg hm0]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hNm : btN d (m' + 1) ≤ btN d h := btN_mono hd hm
      split_ifs with hlt
      · have hle : cl d (i.val + 1) ≤ btN d (m' + 1) := by
          rw [btN_succ]; exact cl_mono hd hlt
        rw [Finset.filter_congr (s := range (btN d h))
          (p := fun k => k < btN d (m' + 1) ∧ Ch d i.val k)
          (q := fun k => cl d i.val ≤ k ∧ k < cl d (i.val + 1))
          (fun k _ => ⟨fun h => h.2, fun h => ⟨by have := h.2; omega, h⟩⟩)]
        exact card_range_filter_Ico (hle.trans hNm)
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hk
        have hge : btN d (m' + 1) ≤ cl d i.val := by
          rw [btN_succ]; exact cl_mono hd (by omega)
        have := hk.2.1
        omega

/-- Degrees inside a segment of positive height. -/
lemma dg_seg_pos (hd : 2 ≤ d) {h m : ℕ} (hm : m ≤ h) (hm1 : 1 ≤ m) (i : Fin (btN d h))
    (hi : i.val < btN d m) :
    dg (balancedTree h d) (seg h m d) i = if i.val < btN d (m - 1) then d else 1 := by
  rw [dg_seg hd hm i hi, if_neg (by omega : m ≠ 0)]
  by_cases h1 : i.val < btN d (m - 1)
  · rw [if_pos h1, if_pos h1, cl_diff hd]
    by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos h0]; omega
    · rw [if_neg h0, if_neg h0]; omega
  · rw [if_neg h1, if_neg h1]
    have := one_le_btN (d := d) (m - 1)
    rw [if_neg (by omega)]

lemma seg_degOK (hd : 3 ≤ d) {h m : ℕ} (hm : m ≤ h) (hm1 : 1 ≤ m) :
    DegOK (balancedTree h d) d (seg h m d) := by
  intro i hi
  rw [dg_seg_pos (by omega) hm hm1 i (mem_seg.1 hi)]
  split_ifs
  · right; rfl
  · left; rfl

lemma strip_seg (hd : 3 ≤ d) {h m : ℕ} (hm : m ≤ h) (hm1 : 1 ≤ m) :
    strip (balancedTree h d) (seg h m d) = seg h (m - 1) d := by
  ext i
  rw [strip, mem_filter, mem_seg, mem_seg]
  constructor
  · rintro ⟨hi, h2⟩
    rw [dg_seg_pos (by omega) hm hm1 i hi] at h2
    by_contra hlt
    rw [if_neg hlt] at h2
    omega
  · intro hlt
    have hi : i.val < btN d m := by
      have := btN_lt_succ (d := d) (by omega) (m - 1)
      rw [show m - 1 + 1 = m by omega] at this
      omega
    refine ⟨hi, ?_⟩
    rw [dg_seg_pos (by omega) hm hm1 i hi, if_pos hlt]
    omega

lemma seg_top (h : ℕ) : seg h h d = univ := by
  ext i; simp [seg]

lemma lay_balanced (hd : 3 ≤ d) (h : ℕ) :
    ∀ j, j ≤ h → lay (balancedTree h d) j = seg h (h - j) d
  | 0, _ => by rw [Nat.sub_zero, seg_top]; rfl
  | j + 1, hj => by
    rw [lay_succ_eq, lay_balanced hd h j (by omega), strip_seg hd (by omega) (by omega),
      show h - j - 1 = h - (j + 1) by omega]

lemma balanced_degree (hd : 3 ≤ d) {h : ℕ} (hh : 1 ≤ h) (i : Fin (btN d h)) :
    (balancedTree h d).degree i = if i.val < btN d (h - 1) then d else 1 := by
  rw [← dg_univ, ← seg_top (d := d) h, dg_seg_pos (by omega) le_rfl hh i i.isLt]

lemma balanced_connected (hd : 2 ≤ d) (h : ℕ) : (balancedTree h d).Connected := by
  have h0 : 0 < btN d h := one_le_btN h
  have : Nonempty (Fin (btN d h)) := ⟨⟨0, h0⟩⟩
  have key : ∀ n (i : Fin (btN d h)), i.val = n → (balancedTree h d).Reachable ⟨0, h0⟩ i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have : i = ⟨0, h0⟩ := Fin.ext (by simp [hi, hn])
        rw [this]
      · obtain ⟨p, hp⟩ := exists_parent hd i.val (by omega)
        have hpi := ch_lt hd hp
        have hpN : p < btN d h := by have := i.isLt; omega
        have hr := ih p (by omega) ⟨p, hpN⟩ rfl
        exact hr.trans (SimpleGraph.Adj.reachable
          (show (balancedTree h d).Adj ⟨p, hpN⟩ i from Or.inl hp))
  exact SimpleGraph.Connected.mk fun u v => (key _ u rfl).symm.trans (key _ v rfl)

lemma balanced_isTree (hd : 3 ≤ d) {h : ℕ} (hh : 1 ≤ h) : (balancedTree h d).IsTree := by
  rw [isTree_iff_card']
  refine ⟨balanced_connected (by omega) h, ?_⟩
  have hsum := (balancedTree h d).sum_degrees_eq_twice_card_edges
  have hval : ∑ v, (balancedTree h d).degree v = d * btN d (h - 1) + (btN d h - btN d (h - 1)) := by
    simp only [balanced_degree hd hh]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    have hle : btN d (h - 1) ≤ btN d h := btN_mono (by omega) (by omega)
    have e1 : (univ.filter (fun k : Fin (btN d h) => k.val < btN d (h - 1))).card =
        btN d (h - 1) := card_fin_lt hle
    have e2 : (univ.filter (fun k : Fin (btN d h) => ¬ k.val < btN d (h - 1))).card =
        btN d h - btN d (h - 1) := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (btN d h))))
        (fun k : Fin (btN d h) => k.val < btN d (h - 1))
      rw [Finset.card_univ, Fintype.card_fin, e1] at this
      omega
    rw [e1, e2, mul_comm]
  have hN : btN d h = btN d (h - 1) * (d - 1) + 2 := by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact btN_succ_eq (one_le_btN h')
  rw [Fintype.card_fin]
  have key : 2 * (balancedTree h d).edgeFinset.card = 2 * (btN d h - 1) := by
    rw [← hsum, hval, hN]
    generalize btN d (h - 1) = N at *
    have hdn : d * N = N * (d - 1) + N := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
      simp only [Nat.add_sub_cancel_left]
      ring
    have ha : N ≤ N * (d - 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hdn]
    generalize N * (d - 1) = a at *
    omega
  have := one_le_btN (d := d) h
  omega

end Balanced

/-! ## Isomorphisms built layer by layer -/

section IsoBuild

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

variable (G H) in
/-- `f` restricts to an adjacency-preserving bijection `T → S`. -/
def LIso (S : Finset V) (T : Finset W) (f : W → V) : Prop :=
  (∀ x ∈ T, f x ∈ S) ∧ (∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) ∧ (∀ v ∈ S, ∃ x ∈ T, f x = v) ∧
    (∀ x ∈ T, ∀ y ∈ T, (H.Adj x y ↔ G.Adj (f x) (f y)))

omit [Fintype V] [Fintype W] [DecidableEq W] in
lemma dg_of_LIso {S : Finset V} {T : Finset W} {f : W → V} (hf : LIso G H S T f) {x : W}
    (hx : x ∈ T) : dg G S (f x) = dg H T x := by
  have himg : nb G S (f x) = (nb H T x).image f := by
    ext v
    simp only [nb, mem_filter, mem_image]
    constructor
    · rintro ⟨hv, hadj⟩
      obtain ⟨y, hy, rfl⟩ := hf.2.2.1 v hv
      exact ⟨y, ⟨hy, (hf.2.2.2 x hx y hy).2 hadj⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hadj⟩, rfl⟩
      exact ⟨hf.1 y hy, (hf.2.2.2 x hx y hy).1 hadj⟩
  rw [dg, dg, himg, Finset.card_image_of_injOn]
  intro a ha b hb hab
  exact hf.2.1 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab

omit [Fintype V] [Fintype W] in
/-- Extending an isomorphism across one layer of attached leaves. -/
lemma ext_LIso {S S' : Finset V} {T T' : Finset W} {f : W → V} (hf : LIso G H S' T' f)
    (hS : S' ⊆ S) (hT : T' ⊆ T)
    (hlS : ∀ x ∈ S \ S', ∃ y ∈ S', G.Adj x y ∧ ∀ z ∈ S, G.Adj x z → z = y)
    (hlT : ∀ x ∈ T \ T', ∃ y ∈ T', H.Adj x y ∧ ∀ z ∈ T, H.Adj x z → z = y)
    (hcnt : ∀ x ∈ T', (nb H (T \ T') x).card = (nb G (S \ S') (f x)).card) :
    ∃ F, LIso G H S T F := by
  classical
  have he : ∀ x ∈ T', Nonempty (↥(nb H (T \ T') x) ≃ ↥(nb G (S \ S') (f x))) := fun x hx =>
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcnt x hx)⟩
  let pT : W → W := fun w => if h : w ∈ T \ T' then (hlT w h).choose else w
  have hpT : ∀ w (h : w ∈ T \ T'), pT w ∈ T' ∧ H.Adj w (pT w) ∧
      ∀ z ∈ T, H.Adj w z → z = pT w := fun w h => by
    simp only [pT, dif_pos h]
    exact (hlT w h).choose_spec
  have hmem : ∀ w (h : w ∈ T \ T'), w ∈ nb H (T \ T') (pT w) := fun w h =>
    Finset.mem_filter.2 ⟨h, (hpT w h).2.1.symm⟩
  let F : W → V := fun w =>
    if hw : w ∈ T' then f w else
      if h : w ∈ T \ T' then ((he (pT w) (hpT w h).1).some ⟨w, hmem w h⟩).1 else f w
  have hFold : ∀ w ∈ T', F w = f w := fun w hw => by simp only [F, dif_pos hw]
  have hFnew : ∀ w (h : w ∈ T \ T'),
      F w = ((he (pT w) (hpT w h).1).some ⟨w, hmem w h⟩).1 := fun w h => by
    simp only [F, dif_neg (Finset.mem_sdiff.1 h).2, dif_pos h]
  -- the value at a new vertex is a new neighbour of the image of its parent
  have hval : ∀ w (h : w ∈ T \ T'), F w ∈ nb G (S \ S') (f (pT w)) := fun w h => by
    rw [hFnew w h]; exact ((he (pT w) (hpT w h).1).some ⟨w, hmem w h⟩).2
  have hvalS : ∀ w (h : w ∈ T \ T'), F w ∈ S \ S' := fun w h => (Finset.mem_filter.1 (hval w h)).1
  have hvalAdj : ∀ w (h : w ∈ T \ T'), G.Adj (f (pT w)) (F w) := fun w h =>
    (Finset.mem_filter.1 (hval w h)).2
  -- the parent of `F w` is `f (pT w)`
  have hGpar : ∀ w (h : w ∈ T \ T'), ∀ z ∈ S, G.Adj (F w) z → z = f (pT w) := fun w h z hz hadj => by
    obtain ⟨y, hy, hadjy, huniq⟩ := hlS _ (hvalS w h)
    rw [huniq z hz hadj, huniq _ (hS (hf.1 _ (hpT w h).1)) (hvalAdj w h).symm]
  -- equal parents and equal values give equal vertices
  have hinj_new : ∀ p q (hp : p ∈ T') (hq : q ∈ T') (a : ↥(nb H (T \ T') p))
      (b : ↥(nb H (T \ T') q)), p = q → ((he p hp).some a).1 = ((he q hq).some b).1 →
      a.1 = b.1 := by
    intro p q hp hq a b hpq hab
    subst hpq
    have := (he p hp).some.injective (Subtype.ext hab)
    rw [this]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hx' : x ∈ T'
    · rw [hFold x hx']; exact hS (hf.1 x hx')
    · exact (Finset.mem_sdiff.1 (hvalS x (Finset.mem_sdiff.2 ⟨hx, hx'⟩))).1
  · intro x hx y hy hxy
    by_cases hx' : x ∈ T' <;> by_cases hy' : y ∈ T'
    · rw [hFold x hx', hFold y hy'] at hxy; exact hf.2.1 x hx' y hy' hxy
    · have hy2 : y ∈ T \ T' := Finset.mem_sdiff.2 ⟨hy, hy'⟩
      have := (Finset.mem_sdiff.1 (hvalS y hy2)).2
      rw [hFold x hx'] at hxy
      exact absurd (hxy ▸ hf.1 x hx') this
    · have hx2 : x ∈ T \ T' := Finset.mem_sdiff.2 ⟨hx, hx'⟩
      have := (Finset.mem_sdiff.1 (hvalS x hx2)).2
      rw [hFold y hy'] at hxy
      exact absurd (hxy.symm ▸ hf.1 y hy') this
    · have hx2 : x ∈ T \ T' := Finset.mem_sdiff.2 ⟨hx, hx'⟩
      have hy2 : y ∈ T \ T' := Finset.mem_sdiff.2 ⟨hy, hy'⟩
      have hpar : pT x = pT y := by
        apply hf.2.1 _ (hpT x hx2).1 _ (hpT y hy2).1
        have h1 := hGpar y hy2 (f (pT x)) (hS (hf.1 _ (hpT x hx2).1))
          (by rw [← hxy]; exact (hvalAdj x hx2).symm)
        exact h1
      have := hinj_new _ _ (hpT x hx2).1 (hpT y hy2).1 ⟨x, hmem x hx2⟩ ⟨y, hmem y hy2⟩ hpar
        (by rw [← hFnew x hx2, ← hFnew y hy2]; exact hxy)
      exact this
  · intro v hv
    by_cases hv' : v ∈ S'
    · obtain ⟨x, hx, rfl⟩ := hf.2.2.1 v hv'
      exact ⟨x, hT hx, hFold x hx⟩
    · have hv2 : v ∈ S \ S' := Finset.mem_sdiff.2 ⟨hv, hv'⟩
      obtain ⟨y, hy, hadj, _⟩ := hlS v hv2
      obtain ⟨p, hp, rfl⟩ := hf.2.2.1 y hy
      have hvn : v ∈ nb G (S \ S') (f p) := Finset.mem_filter.2 ⟨hv2, hadj.symm⟩
      set a := (he p hp).some.symm ⟨v, hvn⟩ with ha
      have hw2 : a.1 ∈ T \ T' := (Finset.mem_filter.1 a.2).1
      have hpw : pT a.1 = p := ((hpT a.1 hw2).2.2 p (hT hp) (Finset.mem_filter.1 a.2).2.symm).symm
      refine ⟨a.1, (Finset.mem_sdiff.1 hw2).1, ?_⟩
      rw [hFnew a.1 hw2]
      have key : ∀ q (hq : q ∈ T') (b : ↥(nb H (T \ T') q)), q = p → b.1 = a.1 →
          ((he q hq).some b).1 = v := by
        intro q hq b hqp hb
        subst hqp
        have : b = a := Subtype.ext hb
        rw [this, ha, Equiv.apply_symm_apply]
      exact key (pT a.1) (hpT a.1 hw2).1 ⟨a.1, hmem a.1 hw2⟩ hpw rfl
  · intro x hx y hy
    by_cases hx' : x ∈ T' <;> by_cases hy' : y ∈ T'
    · rw [hFold x hx', hFold y hy']; exact hf.2.2.2 x hx' y hy'
    · have hy2 : y ∈ T \ T' := Finset.mem_sdiff.2 ⟨hy, hy'⟩
      rw [hFold x hx']
      constructor
      · intro hadj
        have := (hpT y hy2).2.2 x hx hadj.symm
        rw [this]; exact hvalAdj y hy2
      · intro hadj
        have h1 := hGpar y hy2 (f x) (hS (hf.1 x hx')) hadj.symm
        have h2 := hf.2.1 x hx' _ (hpT y hy2).1 h1
        rw [h2]; exact (hpT y hy2).2.1.symm
    · have hx2 : x ∈ T \ T' := Finset.mem_sdiff.2 ⟨hx, hx'⟩
      rw [hFold y hy']
      constructor
      · intro hadj
        have := (hpT x hx2).2.2 y hy hadj
        rw [this]; exact (hvalAdj x hx2).symm
      · intro hadj
        have h1 := hGpar x hx2 (f y) (hS (hf.1 y hy')) hadj
        have h2 := hf.2.1 y hy' _ (hpT x hx2).1 h1
        rw [h2]; exact (hpT x hx2).2.1
    · have hx2 : x ∈ T \ T' := Finset.mem_sdiff.2 ⟨hx, hx'⟩
      have hy2 : y ∈ T \ T' := Finset.mem_sdiff.2 ⟨hy, hy'⟩
      constructor
      · intro hadj
        have := (hpT x hx2).2.2 y hy hadj
        exact absurd (this ▸ (hpT x hx2).1) hy'
      · intro hadj
        have := hGpar x hx2 (F y) (Finset.mem_sdiff.1 (hvalS y hy2)).1 hadj
        exact absurd (this ▸ hf.1 _ (hpT x hx2).1) (Finset.mem_sdiff.1 (hvalS y hy2)).2

omit [DecidableEq V] in
lemma lay_anti (G : SimpleGraph V) [DecidableRel G.Adj] {i j : ℕ} (h : i ≤ j) :
    lay G j ⊆ lay G i := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact (lay_succ_subset _).trans ih

/-- Two trees whose leaf-stripping layers have the same shape are isomorphic. -/
theorem iso_of_layers {d h : ℕ} (hd : 2 ≤ d) (hcG : ConnIn G univ) (hcH : ConnIn H univ)
    (hokG : ∀ i < h, DegOK G d (lay G i)) (hokH : ∀ i < h, DegOK H d (lay H i))
    (h1G : (lay G h).card = 1) (h1H : (lay H h).card = 1) :
    ∀ k ≤ h, ∃ f, LIso G H (lay G (h - k)) (lay H (h - k)) f := by
  intro k
  induction k with
  | zero =>
    intro _
    show ∃ f, LIso G H (lay G h) (lay H h) f
    obtain ⟨g, hg⟩ := Finset.card_eq_one.1 h1G
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1H
    rw [hg, ht]
    refine ⟨fun _ => g, fun _ _ => mem_singleton_self g, fun x hx y hy _ => ?_,
      fun v hv => ⟨t, mem_singleton_self t, (mem_singleton.1 hv).symm⟩, fun x hx y hy => ?_⟩
    · rw [mem_singleton.1 hx, mem_singleton.1 hy]
    · rw [mem_singleton.1 hx, mem_singleton.1 hy]; simp
  | succ k ih =>
    intro hk
    obtain ⟨f, hf⟩ := ih (by omega)
    set j := h - (k + 1) with hj
    have hj1 : h - k = j + 1 := by omega
    rw [hj1] at hf
    have hneG : (lay G (j + 1)).Nonempty :=
      (Finset.card_pos.1 (by omega)).mono (lay_anti G (by omega : j + 1 ≤ h))
    have hneH : (lay H (j + 1)).Nonempty :=
      (Finset.card_pos.1 (by omega)).mono (lay_anti H (by omega : j + 1 ≤ h))
    have hokGj := hokG j (by omega)
    have hokHj := hokH j (by omega)
    refine ext_LIso hf (lay_succ_subset j) (lay_succ_subset j)
      (leaf_nbr (connIn_lay hcG j) hokGj hd hneG) (leaf_nbr (connIn_lay hcH j) hokHj hd hneH) ?_
    intro x hx
    have e1 := dg_split (G := H) (lay_succ_subset (G := H) j) x
    have e2 := dg_split (G := G) (lay_succ_subset (G := G) j) (f x)
    rw [dg_eq_d_of_mem_succ hokHj hx] at e1
    rw [dg_eq_d_of_mem_succ hokGj (hf.1 x hx), dg_of_LIso hf hx] at e2
    show dg H _ x = dg G _ (f x)
    omega

end IsoBuild

/-! ## Problem 5.1 among connected graphs -/

section Main

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

lemma card_and_psi_of_permPoly_eq (h : permPoly G = permPoly H) :
    Fintype.card V = Fintype.card W ∧ psiPoly G = psiPoly H := by
  have hc : Fintype.card V = Fintype.card W := by
    rw [← permPoly_natDegree (G := G), h, permPoly_natDegree]
  exact ⟨hc, by rw [← reflect_permPoly, ← reflect_permPoly, h, hc]⟩

omit [DecidableEq V] in
lemma psum_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    psum G 1 = ((∑ v, G.degree v : ℕ) : ℤ) := by
  simp [psum]

lemma psum_one_eq (h : permPoly G = permPoly H) : psum G 1 = psum H 1 := by
  have e1 := psi_coeff_one (G := G)
  rw [(card_and_psi_of_permPoly_eq h).2, psi_coeff_one] at e1
  exact (neg_inj.1 e1).symm

lemma card_edges_eq (h : permPoly G = permPoly H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have e := psum_one_eq h
  rw [psum_one, psum_one, SimpleGraph.sum_degrees_eq_twice_card_edges,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at e
  have : 2 * G.edgeFinset.card = 2 * H.edgeFinset.card := by exact_mod_cast e
  omega

omit [DecidableEq V] in
lemma moment_identity (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ∑ v, ((G.degree v : ℤ) - 1) * ((G.degree v : ℤ) - d) ^ 2 =
      psum G 3 - (2 * d + 1) * psum G 2 + (d ^ 2 + 2 * d) * psum G 1 -
        d ^ 2 * Fintype.card V := by
  have hpt : ∀ v, ((G.degree v : ℤ) - 1) * ((G.degree v : ℤ) - d) ^ 2 =
      (G.degree v : ℤ) ^ 3 - (2 * d + 1) * (G.degree v : ℤ) ^ 2 +
        (d ^ 2 + 2 * d) * (G.degree v : ℤ) ^ 1 - d ^ 2 := fun v => by ring
  rw [Finset.sum_congr rfl fun v _ => hpt v]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, psum]
  ring

omit [DecidableEq V] [DecidableEq W] in
/-- Equal low moments force degrees in `{1, d}`. -/
lemma degrees_of_moments {d : ℕ} (hn : Fintype.card V = Fintype.card W)
    (h1 : psum G 1 = psum H 1) (h2 : psum G 2 = psum H 2) (h3 : psum G 3 = psum H 3)
    (hH : ∀ w, H.degree w = 1 ∨ H.degree w = d) (hpos : ∀ v, 1 ≤ G.degree v) :
    ∀ v, G.degree v = 1 ∨ G.degree v = d := by
  have hzeroH : ∑ w, ((H.degree w : ℤ) - 1) * ((H.degree w : ℤ) - d) ^ 2 = 0 :=
    Finset.sum_eq_zero fun w _ => by rcases hH w with h | h <;> simp [h]
  have hzeroG : ∑ v, ((G.degree v : ℤ) - 1) * ((G.degree v : ℤ) - d) ^ 2 = 0 := by
    rw [moment_identity, h1, h2, h3, hn, ← moment_identity, hzeroH]
  have hnn : ∀ v ∈ (univ : Finset V), 0 ≤ ((G.degree v : ℤ) - 1) * ((G.degree v : ℤ) - d) ^ 2 :=
    fun v _ => mul_nonneg (by have := hpos v; omega) (sq_nonneg _)
  intro v
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzeroG v (mem_univ v)
  rcases mul_eq_zero.1 this with h | h
  · left; omega
  · right
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    omega

omit [DecidableEq V] in
lemma card_leaves_eq_aux {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 1 ∨ G.degree v = d) :
    psum G 1 = (univ.filter (fun v => G.degree v = 1)).card +
      d * (Fintype.card V - (univ.filter (fun v => G.degree v = 1)).card : ℤ) := by
  have hpt : ∀ v, (G.degree v : ℤ) ^ 1 = if G.degree v = 1 then 1 else (d : ℤ) := fun v => by
    rcases hdeg v with h | h
    · simp [h]
    · by_cases h1 : G.degree v = 1
      · simp [h1]
      · simp [h]
  rw [psum, Finset.sum_congr rfl fun v _ => hpt v, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hc := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset V)) (fun v => G.degree v = 1)
  rw [Finset.card_univ] at hc
  rw [← hc]
  push_cast
  ring

omit [DecidableEq V] in
lemma Lyr_zero_eq {d : ℕ} (hd : 3 ≤ d) (X : SimpleGraph V) [DecidableRel X.Adj] [DecidableEq V]
    (hX : ∀ v, X.degree v = 1 ∨ X.degree v = d) :
    Lyr X 0 = univ.filter (fun v => X.degree v = 1) := by
  ext v
  rw [mem_Lyr, show lay X 0 = univ from rfl, dg_univ, Finset.mem_filter]
  rcases hX v with hv | hv
  · simp [hv]
  · simp [hv]; omega

/-- `T(h, d)` is determined by `per(xI - Q)` among connected graphs. -/
theorem problem_5_1_connected (h d : ℕ) (hh : 2 ≤ h) (hd : 3 ≤ d)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hφ : permPoly G = permPoly (balancedTree h d)) :
    Nonempty (G ≃g balancedTree h d) := by
  have hBdeg : ∀ i, (balancedTree h d).degree i = 1 ∨ (balancedTree h d).degree i = d :=
    fun i => by rw [balanced_degree hd (by omega)]; split_ifs <;> simp
  set B := balancedTree h d with hBdef
  obtain ⟨hn, hψ⟩ := card_and_psi_of_permPoly_eq hφ
  have hBT : B.IsTree := balanced_isTree hd (by omega)
  -- `G` is a tree
  have hGT : G.IsTree := by
    rw [isTree_iff_card']
    refine ⟨hG, ?_⟩
    rw [card_edges_eq hφ, hn]
    exact ((isTree_iff_card' B).1 hBT).2
  -- degrees and moments
  have hNB : 2 ≤ Fintype.card (Fin (btN d h)) := by
    rw [Fintype.card_fin]
    have := btN_mono (d := d) (by omega) (by omega : 1 ≤ h)
    rw [btN_one (by omega)] at this
    omega
  have hpos : ∀ v, 1 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
      by_contra hc
      push Not at hc
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (hc a).trans (hc b).symm
      omega
    obtain ⟨x, _, hadj⟩ := exists_nbr_of_connIn (connIn_univ hG) (mem_univ v) (mem_univ w)
      (Ne.symm hw)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨x, by rw [SimpleGraph.mem_neighborFinset]; exact hadj⟩
  have h1 := psum_one_eq hφ
  obtain ⟨c2G, c3G⟩ := psi_tree_coeffs hGT.isAcyclic
  obtain ⟨c2B, c3B⟩ := psi_tree_coeffs hBT.isAcyclic
  rw [hψ] at c2G c3G
  have h2 : psum G 2 = psum B 2 := by rw [h1] at c2G; linarith
  have h3 : psum G 3 = psum B 3 := by rw [h1, h2] at c3G; linarith
  have hGdeg := degrees_of_moments hn h1 h2 h3 hBdeg hpos
  -- leaves
  have hleaf0 : (Lyr G 0).card = (Lyr B 0).card := by
    rw [Lyr_zero_eq hd G hGdeg, Lyr_zero_eq hd B hBdeg]
    have eG := card_leaves_eq_aux G hGdeg
    have eB := card_leaves_eq_aux B hBdeg
    rw [h1, eB, hn] at eG
    have hd3 : (3 : ℤ) ≤ d := by exact_mod_cast hd
    have hd1 : (d : ℤ) - 1 ≠ 0 := by omega
    have : ((d : ℤ) - 1) * ((univ.filter (fun v => G.degree v = 1)).card -
        (univ.filter (fun v => B.degree v = 1)).card) = 0 := by linear_combination eG
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hd1
    · exact_mod_cast sub_eq_zero.1 h
  -- the tree `B`
  have hlayB : ∀ j ≤ h, lay B j = seg h (h - j) d := lay_balanced hd h
  have hokB : ∀ i ≤ h - 1, DegOK B d (lay B i) := fun i hi => by
    rw [hlayB i (by omega)]; exact seg_degOK hd (by omega) (by omega)
  have hcardB : ∀ j ≤ h, (lay B j).card = btN d (h - j) := fun j hj => by
    rw [hlayB j hj, card_seg (by omega) (by omega)]
  have hcG := connIn_univ hG
  have hcB := connIn_univ hBT.connected
  -- the induction over layers
  have main : ∀ j ≤ h - 1, (∀ i ≤ j, DegOK G d (lay G i)) ∧ (lay G j).card = (lay B j).card ∧
      (Lyr G j).card = (Lyr B j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun i hi => ?_, ?_, hleaf0⟩
      · rw [Nat.le_zero.1 hi]
        intro v _
        rw [show lay G 0 = univ from rfl, dg_univ]
        exact hGdeg v
      · show (univ : Finset V).card = (univ : Finset (Fin (btN d h))).card
        rw [Finset.card_univ, Finset.card_univ, hn]
    | succ j ih =>
      intro hj
      obtain ⟨hokG, hlayc, hLc⟩ := ih (by omega)
      have hlay1 : (lay G (j + 1)).card = (lay B (j + 1)).card := by
        rw [card_lay_succ, card_lay_succ, hlayc, hLc]
      have h2B : 2 ≤ (lay B (j + 1)).card := by
        rw [hcardB (j + 1) (by omega)]
        have := btN_mono (d := d) (by omega) (by omega : 1 ≤ h - (j + 1))
        rw [btN_one (by omega)] at this
        omega
      have h2G : 2 ≤ (lay G (j + 1)).card := hlay1 ▸ h2B
      obtain ⟨ρ, hρ⟩ := exists_root_sP d j
      have tG := tree_stage hd hGT hGdeg j hokG h2G hρ
      have tB := tree_stage hd hBT hBdeg j (fun i hi => hokB i (by omega)) h2B hρ
      have hmap : (permPoly G).map (Int.castRingHom ℂ) = (permPoly B).map (Int.castRingHom ℂ) := by
        rw [hφ]
      rw [hmap, tB, hLc] at tG
      have he : 0 < rootMultiplicity ρ (sP d (j + 1)) :=
        (rootMultiplicity_pos (sP_ne_zero d _)).2 hρ
      have hq : (Lyr B j).card - qcnt G j = (Lyr B j).card - qcnt B j :=
        (Nat.eq_of_mul_eq_mul_right he (Nat.add_left_cancel tG)).symm
      have cG := stage_counts hd hcG j (hokG j le_rfl) h2G
      have cB := stage_counts hd hcB j (hokB j (by omega)) h2B
      have hokB1 := hokB (j + 1) hj
      obtain ⟨hB1, hB2⟩ := cB.2.2.2 hokB1
      have hqq : qcnt G j = qcnt B j := by
        have := cG.1; have := cB.1; omega
      have hokG1 : DegOK G d (lay G (j + 1)) := cG.2.2.1 (by rw [hqq, hB1, hLc])
      obtain ⟨_, hG2⟩ := cG.2.2.2 hokG1
      refine ⟨fun i hi => ?_, hlay1, by rw [hG2, hB2, hqq]⟩
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · exact hokG i (by omega)
      · rw [show i = j + 1 by omega]; exact hokG1
  obtain ⟨hokG, hlayc, hLc⟩ := main (h - 1) le_rfl
  have h1B : (lay B h).card = 1 := by rw [hcardB h le_rfl, Nat.sub_self]; rfl
  have h1G : (lay G h).card = 1 := by
    have e := card_lay_succ (G := G) (h - 1)
    have eB := card_lay_succ (G := B) (h - 1)
    rw [show h - 1 + 1 = h by omega] at e eB
    rw [e, hlayc, hLc, ← eB, h1B]
  obtain ⟨f, hf⟩ := iso_of_layers (d := d) (by omega) hcG hcB
    (fun i hi => hokG i (by omega)) (fun i hi => hokB i (by omega)) h1G h1B h le_rfl
  rw [Nat.sub_self] at hf
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => hf.2.1 x (mem_univ x) y (mem_univ y) hxy, fun v => ?_⟩
    obtain ⟨x, _, hx⟩ := hf.2.2.1 v (mem_univ v)
    exact ⟨x, hx⟩
  let e := Equiv.ofBijective f hbij
  refine ⟨{ toEquiv := e.symm, map_rel_iff' := ?_ }⟩
  intro a b
  have := hf.2.2.2 (e.symm a) (mem_univ _) (e.symm b) (mem_univ _)
  have ha : f (e.symm a) = a := e.apply_symm_apply a
  have hb : f (e.symm b) = b := e.apply_symm_apply b
  rw [ha, hb] at this
  exact this

end Main

/-! ## Concrete graphs and Theorem 4.9 -/

section Concrete

/-- The graph on `Fin n` with the listed edges. -/
def edgeGraph (n : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ p ∈ E, p.1 ≠ p.2) : SimpleGraph (Fin n) where
  Adj i j := (i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> exact hE _ h rfl⟩

instance (n : ℕ) (E : List (ℕ × ℕ)) (hE : ∀ p ∈ E, p.1 ≠ p.2) :
    DecidableRel (edgeGraph n E hE).Adj :=
  fun i j => inferInstanceAs (Decidable ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma not_connected_of_closed (C : Finset V) {a b : V} (ha : a ∈ C) (hb : b ∉ C)
    (hC : ∀ u w, G.Adj u w → u ∈ C → w ∈ C) : ¬ G.Connected := by
  intro hG
  obtain ⟨p⟩ := hG.preconnected a b
  have key : ∀ {u w : V} (q : G.Walk u w), u ∈ C → w ∈ C := by
    intro u w q
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (hC _ _ h hu)
  exact hb (key p ha)

omit [DecidableEq V] in
lemma degree_eq_dg (v : V) : G.degree v = (univ.filter (G.Adj v)).card := by
  rw [← dg_univ]; rfl

lemma Z_singleton {R : Type*} [CommRing R] (v : V) (a b : V → R) : Z G {v} a b = a v := by
  rw [Z_erase_of_col (mem_singleton_self v) (fun w hw hne _ => absurd (mem_singleton.1 hw) hne),
    Finset.erase_singleton, Z_empty, mul_one]

/-- A set in which every vertex has at most one smaller neighbour is forest-like. -/
lemma low_of_parent {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {K : Finset (Fin n)}
    (h : ∀ v ∈ K, (K.filter (fun w => w < v ∧ G.Adj v w)).card ≤ 1) :
    ∀ T ⊆ K, T.Nonempty → ∃ v ∈ T, dg G T v ≤ 1 := by
  intro T hTK hT
  refine ⟨T.max' hT, T.max'_mem hT, ?_⟩
  refine (Finset.card_le_card ?_).trans (h _ (hTK (T.max'_mem hT)))
  intro w hw
  obtain ⟨hwT, hadj⟩ := Finset.mem_filter.1 hw
  refine Finset.mem_filter.2 ⟨hTK hwT, lt_of_le_of_ne (T.le_max' w hwT) ?_, hadj⟩
  intro hwe
  exact G.irrefl (hwe ▸ hadj)

/-- Star degree from one round of leaf elimination, for graphs with degrees in `{1, 3}`. -/
lemma starDegree_eq_stage {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Finset (Fin n)) (hdeg : ∀ v, G.degree v = if v ∈ L then 1 else 3)
    (hleaf : ∀ ℓ ∈ L, ∃ u, u ∉ L ∧ G.Adj ℓ u ∧ ∀ w, G.Adj ℓ w → w = u)
    (hK : ∀ v ∈ (univ \ L).filter (fun v => dg G L v = 0),
      (((univ \ L).filter (fun v => dg G L v = 0)).filter (fun w => w < v ∧ G.Adj v w)).card ≤ 1) :
    starDegree G = L.card - ((univ \ L).filter (fun v => dg G L v ≠ 0)).card := by
  rw [starDegree, eq_rootMultiplicity_map (f := Int.castRingHom ℂ) Int.cast_injective, map_one,
    map_permPoly]
  have hZ : Z G univ (fun v => X - C (G.degree v : ℂ)) (fun _ => -1) =
      Z G univ (fun v => if v ∈ L then X - 1 else X - C (3 : ℂ))
        (fun v => if v ∈ L then -1 else -1) := by
    apply Z_congr
    · intro v _; rw [hdeg v]; split_ifs <;> simp
    · intro v _; simp
  have hleaf' : ∀ ℓ ∈ L, ∃ u ∈ univ \ L, G.Adj ℓ u ∧ ∀ w ∈ univ, G.Adj ℓ w → w = u := by
    intro ℓ hℓ
    obtain ⟨u, hu, hadj, huniq⟩ := hleaf ℓ hℓ
    exact ⟨u, Finset.mem_sdiff.2 ⟨mem_univ u, hu⟩, hadj, fun w _ h => huniq w h⟩
  have hst := rootMult_stage (G := G) (S := univ) (L := L) (subset_univ L) (fun _ => (3 : ℂ))
    (A := X - 1) (B := -1) (s := X - 1) (s' := 1) (ρ := 1) (by ring) (by simp) (by simp)
    (by simp) (by simpa using X_sub_C_ne_zero (1 : ℂ)) hleaf' (low_of_parent hK) (-1)
    (fun _ _ => by norm_num)
  rw [hZ]
  refine hst.trans ?_
  rw [rootMultiplicity_eq_zero (by simp : ¬ IsRoot (-1 : ℂ[X]) 1), ← C_1,
    rootMultiplicity_X_sub_C_self]
  ring

end Concrete

section Thm49

/-- `K_{1,3}` together with a 4-cycle `4 5 6 7` carrying the core vertices `8, 9, 10, 11, 12`,
filled up with leaves so that every non-leaf vertex has degree `3`. -/
def g49Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (4, 5), (5, 6), (6, 7), (7, 4), (5, 9), (6, 10), (7, 8), (8, 11),
    (8, 12), (4, 13), (9, 14), (9, 15), (10, 16), (10, 17), (11, 18), (11, 19), (12, 20),
    (12, 21)]

/-- A disconnected graph with the degree sequence of `T(3, 3)`. -/
abbrev g49 : SimpleGraph (Fin (btN 3 3)) := edgeGraph (btN 3 3) g49Edges (by decide)

instance (d h : ℕ) : NeZero (btN d h) := ⟨by have := one_le_btN (d := d) h; omega⟩

/-- The leaves of `g49`. -/
def L49 : Finset (Fin (btN 3 3)) := {1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21}

/-- The leaves of `T(3, 3)`. -/
def LB33 : Finset (Fin (btN 3 3)) := univ.filter (fun v => 10 ≤ v.val)

lemma g49_degree : ∀ v, g49.degree v = if v ∈ L49 then 1 else 3 := by
  intro v; rw [degree_eq_dg]; revert v; decide +kernel

lemma B33_degree : ∀ v, (balancedTree 3 3).degree v = if v ∈ LB33 then 1 else 3 := by
  intro v; rw [degree_eq_dg]; revert v; decide +kernel

lemma starDegree_B33 : starDegree (balancedTree 3 3) = 6 := by
  have h1 : ∀ ℓ ∈ LB33, ∃ u, u ∉ LB33 ∧ (balancedTree 3 3).Adj ℓ u ∧
      ∀ w, (balancedTree 3 3).Adj ℓ w → w = u := by decide +kernel
  have h2 : ∀ v ∈ (univ \ LB33).filter (fun v => dg (balancedTree 3 3) LB33 v = 0),
      (((univ \ LB33).filter (fun v => dg (balancedTree 3 3) LB33 v = 0)).filter
        (fun w => w < v ∧ (balancedTree 3 3).Adj v w)).card ≤ 1 := by decide +kernel
  have h3 : LB33.card - ((univ \ LB33).filter
      (fun v => dg (balancedTree 3 3) LB33 v ≠ 0)).card = 6 := by decide +kernel
  rw [starDegree_eq_stage _ LB33 B33_degree h1 h2, h3]

lemma starDegree_g49 : starDegree g49 = 6 := by
  have h1 : ∀ ℓ ∈ L49, ∃ u, u ∉ L49 ∧ g49.Adj ℓ u ∧ ∀ w, g49.Adj ℓ w → w = u := by
    decide +kernel
  have h2 : ∀ v ∈ (univ \ L49).filter (fun v => dg g49 L49 v = 0),
      (((univ \ L49).filter (fun v => dg g49 L49 v = 0)).filter
        (fun w => w < v ∧ g49.Adj v w)).card ≤ 1 := by decide +kernel
  have h3 : L49.card - ((univ \ L49).filter (fun v => dg g49 L49 v ≠ 0)).card = 6 := by
    decide +kernel
  rw [starDegree_eq_stage _ L49 g49_degree h1 h2, h3]

/-- Theorem 4.9 of the paper (a disconnected graph with the degree sequence of `T(h, d)` has
smaller star degree) fails for `T(3, 3)`. -/
theorem theorem_4_9_false :
    ¬ g49.Connected ∧
      Multiset.map (fun v => g49.degree v) univ.val =
        Multiset.map (fun v => (balancedTree 3 3).degree v) univ.val ∧
      starDegree g49 = starDegree (balancedTree 3 3) ∧ starDegree (balancedTree 3 3) = 6 := by
  refine ⟨?_, ?_, by rw [starDegree_g49, starDegree_B33], starDegree_B33⟩
  · exact not_connected_of_closed (G := g49) {0, 1, 2, 3} (a := 0) (b := 4) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · have h1 : (fun v => g49.degree v) = fun v => (univ.filter (g49.Adj v)).card :=
      funext degree_eq_dg
    have h2 : (fun v => (balancedTree 3 3).degree v) =
        fun v => (univ.filter ((balancedTree 3 3).Adj v)).card := funext degree_eq_dg
    rw [h1, h2]
    decide +kernel

end Thm49

/-! ## Problem 5.2: copermanental trees with all non-leaf degrees equal to `d` -/

section Fill

variable {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

/-- `L_d(F)`: attach `d - deg v` new leaves to every vertex `v` of `F`. -/
def fill (d : ℕ) : SimpleGraph (Fin n ⊕ Σ v : Fin n, Fin (d - F.degree v)) where
  Adj
    | .inl i, .inl j => F.Adj i j
    | .inl i, .inr p => p.1 = i
    | .inr p, .inl i => p.1 = i
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | p) (j | q) h
    · exact F.adj_symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | p) h
    · exact F.irrefl h
    · exact h⟩

instance (d : ℕ) : DecidableRel (fill F d).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (F.Adj i j))
  | .inl i, .inr p => inferInstanceAs (Decidable (p.1 = i))
  | .inr p, .inl i => inferInstanceAs (Decidable (p.1 = i))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

variable {F}

lemma degree_eq_sum {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    G.degree v = ∑ w, if G.Adj v w then 1 else 0 := by
  classical
  rw [← dg_univ, dg, nb, Finset.card_filter]

lemma fill_degree_inl (d : ℕ) (i : Fin n) (hi : F.degree i ≤ d) :
    (fill F d).degree (.inl i) = d := by
  rw [degree_eq_sum, Fintype.sum_sum_type, Fintype.sum_sigma]
  have h1 : ∑ j : Fin n, (if (fill F d).Adj (.inl i) (.inl j) then 1 else 0) = F.degree i := by
    rw [degree_eq_sum]; rfl
  have h2 : ∑ v : Fin n, ∑ k : Fin (d - F.degree v),
      (if (fill F d).Adj (.inl i) (.inr ⟨v, k⟩) then 1 else 0) = d - F.degree i := by
    have : ∀ v : Fin n, ∑ k : Fin (d - F.degree v),
        (if (fill F d).Adj (.inl i) (.inr ⟨v, k⟩) then 1 else 0) =
          if v = i then d - F.degree v else 0 := by
      intro v
      show ∑ k : Fin (d - F.degree v), (if v = i then 1 else 0) = _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_ite_eq']
    simp
  rw [h1, h2]
  omega

lemma fill_degree_inr (d : ℕ) (p : Σ v : Fin n, Fin (d - F.degree v)) :
    (fill F d).degree (.inr p) = 1 := by
  rw [degree_eq_sum, Fintype.sum_sum_type]
  have h1 : ∑ j : Fin n, (if (fill F d).Adj (.inr p) (.inl j) then 1 else 0) = 1 := by
    show ∑ j : Fin n, (if p.1 = j then 1 else 0) = 1
    simp
  have h2 : ∑ q : Σ v : Fin n, Fin (d - F.degree v),
      (if (fill F d).Adj (.inr p) (.inr q) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun q _ => by simp [fill]
  rw [h1, h2]

lemma card_fill (d : ℕ) :
    Fintype.card (Fin n ⊕ Σ v : Fin n, Fin (d - F.degree v)) = n + ∑ v, (d - F.degree v) := by
  simp [Fintype.card_sum, Fintype.card_sigma]

lemma fill_connected (d : ℕ) (hF : F.Connected) : (fill F d).Connected := by
  obtain ⟨i0⟩ := hF.nonempty
  have : Nonempty (Fin n ⊕ Σ v : Fin n, Fin (d - F.degree v)) := ⟨.inl i0⟩
  have hinl : ∀ i, (fill F d).Reachable (.inl i0) (.inl i) := by
    intro i
    obtain ⟨p⟩ := hF.preconnected i0 i
    let φ : F →g fill F d := ⟨Sum.inl, fun h => h⟩
    exact ⟨p.map φ⟩
  have hall : ∀ x, (fill F d).Reachable (.inl i0) x := by
    rintro (i | p)
    · exact hinl i
    · exact (hinl p.1).trans (SimpleGraph.Adj.reachable (show p.1 = p.1 from rfl))
  exact SimpleGraph.Connected.mk fun x y => (hall x).symm.trans (hall y)

lemma fill_isTree (d : ℕ) (hF : F.IsTree) (hdeg : ∀ i, F.degree i ≤ d) :
    (fill F d).IsTree := by
  rw [isTree_iff_card']
  refine ⟨fill_connected d hF.connected, ?_⟩
  have hsum := (fill F d).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i _ => fill_degree_inl d i (hdeg i),
    Finset.sum_congr rfl fun p _ => fill_degree_inr d p, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_sigma, smul_eq_mul,
    smul_eq_mul, mul_one] at hsum
  simp only [Fintype.card_fin] at hsum
  have hF2 := F.sum_degrees_eq_twice_card_edges
  have hFt := ((isTree_iff_card' F).1 hF).2
  rw [Fintype.card_fin] at hFt
  have hsub : ∑ v, (d - F.degree v) + ∑ v, F.degree v = n * d := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hdeg v)]
    simp
  rw [card_fill]
  have : n ≥ 1 := Fintype.card_pos_iff.2 hF.connected.nonempty |>.trans_eq (Fintype.card_fin n)
  omega

/-- Relabelling a graph along an equivalence. -/
def relabel {W V' : Type*} (e : W ≃ V') (G : SimpleGraph W) : SimpleGraph V' where
  Adj a b := G.Adj (e.symm a) (e.symm b)
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.irrefl h⟩

instance {W V' : Type*} (e : W ≃ V') (G : SimpleGraph W) [DecidableRel G.Adj] :
    DecidableRel (relabel e G).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj (e.symm a) (e.symm b)))

/-- The relabelling isomorphism. -/
def relabelIso {W V' : Type*} (e : W ≃ V') (G : SimpleGraph W) : G ≃g relabel e G where
  toEquiv := e
  map_rel_iff' := by intro a b; simp [relabel]

lemma degree_iso {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G') (v : V) :
    G'.degree (φ v) = G.degree v := by
  rw [degree_eq_sum, degree_eq_sum]
  refine (Fintype.sum_equiv φ.toEquiv (fun w => if G.Adj v w then 1 else 0)
    (fun w => if G'.Adj (φ v) w then 1 else 0) (fun w => ?_)).symm
  show _ = if G'.Adj (φ v) (φ w) then 1 else 0
  simp only [SimpleGraph.Iso.map_adj_iff]

lemma Z_iso {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {R : Type*} [CommRing R] (φ : G ≃g G') (a b : V → R) :
    Z G univ a b = Z G' univ (fun w => a (φ.symm w)) (fun w => b (φ.symm w)) := by
  rw [Z_eq, Z_eq]
  refine Fintype.sum_equiv (Equiv.permCongr φ.toEquiv) _ _ (fun σ => ?_)
  refine Fintype.prod_equiv φ.toEquiv _ _ (fun v => ?_)
  have h1 : (Equiv.permCongr φ.toEquiv σ) (φ.toEquiv v) = φ (σ v) := by
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; rfl
  rw [h1]
  show zmat G univ a b (σ v) v =
    zmat G' univ (fun w => a (φ.symm w)) (fun w => b (φ.symm w)) (φ (σ v)) (φ v)
  simp only [zmat, mem_univ, and_self, if_true, SimpleGraph.Iso.map_adj_iff,
    EmbeddingLike.apply_eq_iff_eq, RelIso.symm_apply_apply]

lemma permPoly_iso {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (φ : G ≃g G') : permPoly G = permPoly G' := by
  rw [permPoly_eq_Z, permPoly_eq_Z, Z_iso φ]
  apply Z_congr
  · intro w _
    rw [← degree_iso φ (φ.symm w), RelIso.apply_symm_apply]
  · intro w _; rfl

/-- Transport of `Z` from an acyclic graph to an induced copy of it. -/
lemma Z_transport {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {R : Type*} [CommRing R] (ι : Fin n ↪ W)
    (hadj : ∀ i j, H.Adj (ι i) (ι j) ↔ F.Adj i j) (hF : F.IsAcyclic) (a b : W → R) :
    ∀ S : Finset (Fin n), Z H (S.map ι) a b = Z F S (fun i => a (ι i)) (fun i => b (ι i)) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst hS; simp [Z_empty]
    obtain ⟨v, hv, hdv⟩ := exists_low_dg hF hS
    have hvm : ι v ∈ S.map ι := Finset.mem_map_of_mem ι hv
    have hmap : (S.map ι).erase (ι v) = (S.erase v).map ι := (Finset.map_erase ι S v).symm
    have hd01 : dg F S v = 0 ∨ dg F S v = 1 := by omega
    rcases hd01 with hd | hd
    · have hnb : ∀ w ∈ S, ¬ F.Adj w v := fun w hw h => by
        have hm : w ∈ nb F S v := Finset.mem_filter.2 ⟨hw, h.symm⟩
        rw [dg, Finset.card_eq_zero] at hd
        rw [hd] at hm
        simp at hm
      rw [Z_erase_of_col hvm, Z_erase_of_col hv, hmap, ih _ (Finset.erase_ssubset hv)]
      · intro w hw _ h; exact absurd h (hnb w hw)
      · intro w hw _ h
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hw
        exact absurd ((hadj j v).1 h) (hnb j hj)
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hd
      have hu1 : u ∈ nb F S v := by rw [hu]; exact Finset.mem_singleton_self u
      have huS : u ∈ S := (Finset.mem_filter.1 hu1).1
      have hadjvu : F.Adj v u := (Finset.mem_filter.1 hu1).2
      have huniq : ∀ w ∈ S, F.Adj v w → w = u := fun w hw h => by
        have hw1 : w ∈ nb F S v := Finset.mem_filter.2 ⟨hw, h⟩
        rw [hu] at hw1
        exact Finset.mem_singleton.1 hw1
      have hum : ι u ∈ S.map ι := Finset.mem_map_of_mem ι huS
      have huniq' : ∀ w ∈ S.map ι, H.Adj (ι v) w → w = ι u := by
        intro w hw h
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hw
        rw [huniq j hj ((hadj v j).1 h)]
      have hmap2 : ((S.erase v).map ι).erase (ι u) = ((S.erase v).erase u).map ι :=
        (Finset.map_erase ι _ u).symm
      have hsub2 : (S.erase v).erase u ⊂ S :=
        (Finset.erase_subset u _).trans_ssubset (Finset.erase_ssubset hv)
      rw [Z_leaf hvm hum ((hadj v u).2 hadjvu) huniq', Z_leaf hv huS hadjvu huniq, hmap, hmap2,
        ih _ (Finset.erase_ssubset hv), ih _ hsub2]

end Fill

section Thm52

/-- The first 13-vertex tree. -/
abbrev A13 : SimpleGraph (Fin 13) :=
  edgeGraph 13 [(0, 1), (0, 8), (1, 2), (1, 6), (2, 3), (2, 5), (3, 4), (6, 7), (8, 9), (8, 12),
    (9, 10), (10, 11)] (by decide)

/-- The second 13-vertex tree. -/
abbrev B13 : SimpleGraph (Fin 13) :=
  edgeGraph 13 [(0, 1), (0, 6), (0, 12), (1, 2), (2, 3), (2, 5), (3, 4), (6, 7), (6, 10), (7, 8),
    (8, 9), (10, 11)] (by decide)

/-- Degree tables. -/
def degA13 : Fin 13 → ℕ := ![2, 3, 3, 2, 1, 1, 2, 1, 3, 2, 2, 1, 1]
def degB13 : Fin 13 → ℕ := ![3, 2, 3, 2, 1, 1, 3, 2, 2, 1, 2, 1, 1]

lemma A13_degree (i : Fin 13) : A13.degree i = degA13 i := by
  rw [degree_eq_dg]; revert i; decide

lemma B13_degree (i : Fin 13) : B13.degree i = degB13 i := by
  rw [degree_eq_dg]; revert i; decide

lemma connected_of_parent {m : ℕ} (F : SimpleGraph (Fin (m + 1)))
    (h : ∀ i : Fin (m + 1), i.val ≠ 0 → ∃ j : Fin (m + 1), j.val < i.val ∧ F.Adj i j) :
    F.Connected := by
  have key : ∀ k (i : Fin (m + 1)), i.val = k → F.Reachable 0 i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      by_cases h0 : i.val = 0
      · have : i = 0 := Fin.ext h0
        rw [this]
      · obtain ⟨j, hj, hadj⟩ := h i h0
        exact (ih j.val (hi ▸ hj) j rfl).trans hadj.symm.reachable
  exact SimpleGraph.Connected.mk fun u v => (key _ u rfl).symm.trans (key _ v rfl)

lemma A13_isTree : A13.IsTree := by
  rw [isTree_iff_card']
  refine ⟨connected_of_parent (m := 12) A13 (by decide), ?_⟩
  have h := A13.sum_degrees_eq_twice_card_edges
  simp only [A13_degree] at h
  have : ∑ i, degA13 i = 24 := by decide
  simp only [Fintype.card_fin]
  omega

lemma B13_isTree : B13.IsTree := by
  rw [isTree_iff_card']
  refine ⟨connected_of_parent (m := 12) B13 (by decide), ?_⟩
  have h := B13.sum_degrees_eq_twice_card_edges
  simp only [B13_degree] at h
  have : ∑ i, degB13 i = 24 := by decide
  simp only [Fintype.card_fin]
  omega

section ElimData

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R : Type*} [CommRing R]

/-- Leaf elimination with the resulting data given explicitly. -/
lemma Z_elim_leaf_data {S S' : Finset V} {a b : V → R} {ℓ u : V} (a' b' : V → R)
    (hℓ : ℓ ∈ S) (hu : u ∈ S) (hadj : G.Adj ℓ u) (huniq : ∀ w ∈ S, G.Adj ℓ w → w = u)
    (hS : S.erase ℓ = S') (hau : a' u = a u * a ℓ + b u * b ℓ) (hbu : b' u = b u * a ℓ)
    (hrest : ∀ v, v ≠ u → a' v = a v ∧ b' v = b v) : Z G S a b = Z G S' a' b' := by
  rw [Z_elim_leaf hℓ hu hadj huniq, ← hS]
  apply Z_congr
  · intro v _
    by_cases hv : v = u
    · subst hv; rw [Function.update_self, hau]
    · rw [Function.update_of_ne hv, (hrest v hv).1]
  · intro v _
    by_cases hv : v = u
    · subst hv; rw [Function.update_self, hbu]
    · rw [Function.update_of_ne hv, (hrest v hv).2]

lemma Z_singleton_of {S : Finset V} {v : V} {a b : V → R} (h : S = {v}) : Z G S a b = a v := by
  rw [h, Z_singleton]

end ElimData

/-- Leaf elimination with the new data written as `Function.update`. -/
lemma Z_elim_leaf_upd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Type*} [CommRing R] {S : Finset V} {a b : V → R} {ℓ u : V}
    (x y : R) (hℓ : ℓ ∈ S) (hu : u ∈ S) (hadj : G.Adj ℓ u) (huniq : ∀ w ∈ S, G.Adj ℓ w → w = u)
    (hx : x = a u * a ℓ + b u * b ℓ) (hy : y = b u * a ℓ) :
    Z G S a b = Z G (S.erase ℓ) (Function.update a u x) (Function.update b u y) := by
  rw [Z_elim_leaf hℓ hu hadj huniq, hx, hy]

/-- Value of the eliminated subtree at vertex `3` of `A13`. -/
@[irreducible] def kA133 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((α 2) * (α 1) + (β 2) * (β 1),
    (β 2) * (α 1))

/-- Value of the eliminated subtree at vertex `2` of `A13`. -/
@[irreducible] def kA132 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  (((α 3) * ((kA133 α β).1) + (β 3) * ((kA133 α β).2)) * (α 1) + ((β 3) * ((kA133 α β).1)) * (β 1),
    ((β 3) * ((kA133 α β).1)) * (α 1))

/-- Value of the eliminated subtree at vertex `6` of `A13`. -/
@[irreducible] def kA136 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((α 2) * (α 1) + (β 2) * (β 1),
    (β 2) * (α 1))

/-- Value of the eliminated subtree at vertex `1` of `A13`. -/
@[irreducible] def kA131 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  (((α 3) * ((kA132 α β).1) + (β 3) * ((kA132 α β).2)) * ((kA136 α β).1) + ((β 3) * ((kA132 α β).1)) * ((kA136 α β).2),
    ((β 3) * ((kA132 α β).1)) * ((kA136 α β).1))

/-- Value of the eliminated subtree at vertex `10` of `A13`. -/
@[irreducible] def kA1310 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((α 2) * (α 1) + (β 2) * (β 1),
    (β 2) * (α 1))

/-- Value of the eliminated subtree at vertex `9` of `A13`. -/
@[irreducible] def kA139 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((α 2) * ((kA1310 α β).1) + (β 2) * ((kA1310 α β).2),
    (β 2) * ((kA1310 α β).1))

/-- Value of the eliminated subtree at vertex `8` of `A13`. -/
@[irreducible] def kA138 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  (((α 3) * ((kA139 α β).1) + (β 3) * ((kA139 α β).2)) * (α 1) + ((β 3) * ((kA139 α β).1)) * (β 1),
    ((β 3) * ((kA139 α β).1)) * (α 1))

/-- Value of the eliminated subtree at vertex `0` of `A13`. -/
@[irreducible] def kA130 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  (((α 2) * ((kA131 α β).1) + (β 2) * ((kA131 α β).2)) * ((kA138 α β).1) + ((β 2) * ((kA131 α β).1)) * ((kA138 α β).2),
    ((β 2) * ((kA131 α β).1)) * ((kA138 α β).1))

lemma Z_A13_val {R : Type*} [CommRing R] (α β : ℕ → R) :
    Z A13 univ (fun i => α (degA13 i)) (fun i => β (degA13 i)) = (kA130 α β).1 := by
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 4) (u := 3) ((kA133 α β).1) ((kA133 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kA133; rfl) (by unfold kA133; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 3) (u := 2) ((α 3) * ((kA133 α β).1) + (β 3) * ((kA133 α β).2)) ((β 3) * ((kA133 α β).1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 5) (u := 2) ((kA132 α β).1) ((kA132 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kA132; rfl) (by unfold kA132; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 2) (u := 1) ((α 3) * ((kA132 α β).1) + (β 3) * ((kA132 α β).2)) ((β 3) * ((kA132 α β).1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 7) (u := 6) ((kA136 α β).1) ((kA136 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kA136; rfl) (by unfold kA136; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 6) (u := 1) ((kA131 α β).1) ((kA131 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kA131; rfl) (by unfold kA131; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 1) (u := 0) ((α 2) * ((kA131 α β).1) + (β 2) * ((kA131 α β).2)) ((β 2) * ((kA131 α β).1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 11) (u := 10) ((kA1310 α β).1) ((kA1310 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kA1310; rfl) (by unfold kA1310; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 10) (u := 9) ((kA139 α β).1) ((kA139 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kA139; rfl) (by unfold kA139; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 9) (u := 8) ((α 3) * ((kA139 α β).1) + (β 3) * ((kA139 α β).2)) ((β 3) * ((kA139 α β).1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 12) (u := 8) ((kA138 α β).1) ((kA138 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kA138; rfl) (by unfold kA138; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := A13) (ℓ := 8) (u := 0) ((kA130 α β).1) ((kA130 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kA130; rfl) (by unfold kA130; rfl)).trans ?_
  refine (Z_singleton_of (G := A13) (v := 0) ?_).trans rfl
  decide +kernel

/-- Value of the eliminated subtree at vertex `3` of `B13`. -/
@[irreducible] def kB133 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((α 2) * (α 1) + (β 2) * (β 1),
    (β 2) * (α 1))

/-- Value of the eliminated subtree at vertex `2` of `B13`. -/
@[irreducible] def kB132 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  (((α 3) * ((kB133 α β).1) + (β 3) * ((kB133 α β).2)) * (α 1) + ((β 3) * ((kB133 α β).1)) * (β 1),
    ((β 3) * ((kB133 α β).1)) * (α 1))

/-- Value of the eliminated subtree at vertex `1` of `B13`. -/
@[irreducible] def kB131 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((α 2) * ((kB132 α β).1) + (β 2) * ((kB132 α β).2),
    (β 2) * ((kB132 α β).1))

/-- Value of the eliminated subtree at vertex `8` of `B13`. -/
@[irreducible] def kB138 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((α 2) * (α 1) + (β 2) * (β 1),
    (β 2) * (α 1))

/-- Value of the eliminated subtree at vertex `7` of `B13`. -/
@[irreducible] def kB137 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((α 2) * ((kB138 α β).1) + (β 2) * ((kB138 α β).2),
    (β 2) * ((kB138 α β).1))

/-- Value of the eliminated subtree at vertex `10` of `B13`. -/
@[irreducible] def kB1310 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((α 2) * (α 1) + (β 2) * (β 1),
    (β 2) * (α 1))

/-- Value of the eliminated subtree at vertex `6` of `B13`. -/
@[irreducible] def kB136 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  (((α 3) * ((kB137 α β).1) + (β 3) * ((kB137 α β).2)) * ((kB1310 α β).1) + ((β 3) * ((kB137 α β).1)) * ((kB1310 α β).2),
    ((β 3) * ((kB137 α β).1)) * ((kB1310 α β).1))

/-- Value of the eliminated subtree at vertex `0` of `B13`. -/
@[irreducible] def kB130 {R : Type*} [CommRing R] (α β : ℕ → R) : R × R :=
  ((((α 3) * ((kB131 α β).1) + (β 3) * ((kB131 α β).2)) * ((kB136 α β).1) + ((β 3) * ((kB131 α β).1)) * ((kB136 α β).2)) * (α 1) + (((β 3) * ((kB131 α β).1)) * ((kB136 α β).1)) * (β 1),
    (((β 3) * ((kB131 α β).1)) * ((kB136 α β).1)) * (α 1))

lemma Z_B13_val {R : Type*} [CommRing R] (α β : ℕ → R) :
    Z B13 univ (fun i => α (degB13 i)) (fun i => β (degB13 i)) = (kB130 α β).1 := by
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 4) (u := 3) ((kB133 α β).1) ((kB133 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kB133; rfl) (by unfold kB133; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 3) (u := 2) ((α 3) * ((kB133 α β).1) + (β 3) * ((kB133 α β).2)) ((β 3) * ((kB133 α β).1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 5) (u := 2) ((kB132 α β).1) ((kB132 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kB132; rfl) (by unfold kB132; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 2) (u := 1) ((kB131 α β).1) ((kB131 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kB131; rfl) (by unfold kB131; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 1) (u := 0) ((α 3) * ((kB131 α β).1) + (β 3) * ((kB131 α β).2)) ((β 3) * ((kB131 α β).1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 9) (u := 8) ((kB138 α β).1) ((kB138 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kB138; rfl) (by unfold kB138; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 8) (u := 7) ((kB137 α β).1) ((kB137 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kB137; rfl) (by unfold kB137; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 7) (u := 6) ((α 3) * ((kB137 α β).1) + (β 3) * ((kB137 α β).2)) ((β 3) * ((kB137 α β).1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 11) (u := 10) ((kB1310 α β).1) ((kB1310 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kB1310; rfl) (by unfold kB1310; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 10) (u := 6) ((kB136 α β).1) ((kB136 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kB136; rfl) (by unfold kB136; rfl)).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 6) (u := 0) (((α 3) * ((kB131 α β).1) + (β 3) * ((kB131 α β).2)) * ((kB136 α β).1) + ((β 3) * ((kB131 α β).1)) * ((kB136 α β).2)) (((β 3) * ((kB131 α β).1)) * ((kB136 α β).1))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl).trans ?_
  refine (Z_elim_leaf_upd (G := B13) (ℓ := 12) (u := 0) ((kB130 α β).1) ((kB130 α β).2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold kB130; rfl) (by unfold kB130; rfl)).trans ?_
  refine (Z_singleton_of (G := B13) (v := 0) ?_).trans rfl
  decide +kernel

/-- `Z(A₁₃) = Z(B₁₃)` for every data depending only on the degree. -/
lemma Z_A13_eq_B13 {R : Type*} [CommRing R] (α β : ℕ → R) :
    Z A13 univ (fun i => α (degA13 i)) (fun i => β (degA13 i)) =
      Z B13 univ (fun i => α (degB13 i)) (fun i => β (degB13 i)) := by
  rw [Z_A13_val, Z_B13_val]
  simp only [kA133, kA132, kA136, kA131, kA1310, kA139, kA138, kA130, kB133, kB132, kB131, kB138, kB137, kB1310, kB136, kB130]
  ring

/-- Data of a core vertex of `L_d(F)` after its attached leaves are eliminated. -/
noncomputable def fillA (d k : ℕ) : ℤ[X] :=
  (X - C (d : ℤ)) * (X - 1) ^ (d - k) + ((d - k : ℕ) : ℤ[X]) * (-1) * (-1) * (X - 1) ^ (d - k - 1)

noncomputable def fillB (d k : ℕ) : ℤ[X] := (-1) * (X - 1) ^ (d - k)

lemma permPoly_fill {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (hF : F.IsAcyclic)
    (d : ℕ) (hdeg : ∀ i, F.degree i ≤ d) :
    permPoly (fill F d) = Z F univ (fun i => fillA d (F.degree i)) (fun i => fillB d (F.degree i)) := by
  rw [permPoly_eq_Z]
  set T : Finset (Fin n ⊕ Σ v : Fin n, Fin (d - F.degree v)) :=
    (univ : Finset (Σ v : Fin n, Fin (d - F.degree v))).map ⟨Sum.inr, Sum.inr_injective⟩ with hT
  have hTmem : ∀ x, x ∈ T ↔ x.isRight := by
    rintro (i | p) <;> simp [hT]
  have hcore : univ \ T = (univ : Finset (Fin n)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; rcases x with i | p <;> simp [hT]
  rw [Z_elim_leaves (A := X - 1) (B := -1) (subset_univ T)]
  · rw [hcore, Z_transport (F := F) ⟨Sum.inl, Sum.inl_injective⟩ (fun i j => Iff.rfl) hF]
    apply Z_congr
    · intro i _
      have ht : dg (fill F d) T (.inl i) = d - F.degree i := by
        rw [dg, nb, Finset.card_filter, hT, Finset.sum_map, Fintype.sum_sigma]
        have : ∀ v : Fin n, ∑ k : Fin (d - F.degree v),
            (if (fill F d).Adj (.inl i) (Sum.inr ⟨v, k⟩) then 1 else 0) =
              if v = i then d - F.degree v else 0 := by
          intro v
          show ∑ k : Fin (d - F.degree v), (if v = i then 1 else 0) = _
          split_ifs <;> simp
        simp only [Function.Embedding.coeFn_mk]
        rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_ite_eq']
        simp
      simp only [Function.Embedding.coeFn_mk, ht, fill_degree_inl d i (hdeg i), fillA]
    · intro i _
      have ht : dg (fill F d) T (.inl i) = d - F.degree i := by
        rw [dg, nb, Finset.card_filter, hT, Finset.sum_map, Fintype.sum_sigma]
        have : ∀ v : Fin n, ∑ k : Fin (d - F.degree v),
            (if (fill F d).Adj (.inl i) (Sum.inr ⟨v, k⟩) then 1 else 0) =
              if v = i then d - F.degree v else 0 := by
          intro v
          show ∑ k : Fin (d - F.degree v), (if v = i then 1 else 0) = _
          split_ifs <;> simp
        simp only [Function.Embedding.coeFn_mk]
        rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_ite_eq']
        simp
      simp only [Function.Embedding.coeFn_mk, ht, fillB]
  · intro ℓ hℓ
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ
    simp [fill_degree_inr]
  · intro ℓ hℓ
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ
    refine ⟨.inl p.1, by simp [hT], rfl, ?_⟩
    rintro (j | q) _ h
    · exact congrArg Sum.inl (show p.1 = j from h).symm
    · exact absurd h (by simp [fill])

/-- An invariant separating `A₁₃` from `B₁₃`: a degree-3 vertex carrying a pendant leaf and a
pendant path with three vertices. -/
def PendInv {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj] (deg : Fin m → ℕ) : Prop :=
  ∃ v, deg v = 3 ∧ (∃ z, adj v z ∧ deg z = 1) ∧
    ∃ w, adj v w ∧ deg w = 2 ∧ ∃ x, adj w x ∧ x ≠ v ∧ deg x = 2 ∧
      ∃ y, adj x y ∧ y ≠ w ∧ deg y = 1

instance {m : ℕ} (adj : Fin m → Fin m → Prop) [DecidableRel adj] (deg : Fin m → ℕ) :
    Decidable (PendInv adj deg) := by unfold PendInv; infer_instance

lemma A13_not_iso_B13 : IsEmpty (A13 ≃g B13) := by
  constructor
  intro φ
  have hA : PendInv A13.Adj (fun v => A13.degree v) := by
    have : PendInv A13.Adj degA13 := by decide
    simpa [PendInv, A13_degree] using this
  have hB : ¬ PendInv B13.Adj (fun v => B13.degree v) := by
    have : ¬ PendInv B13.Adj degB13 := by decide
    simpa [PendInv, B13_degree] using this
  apply hB
  have hd : ∀ u, B13.degree (φ u) = A13.degree u := degree_iso φ
  obtain ⟨v, hv, ⟨z, hz1, hz2⟩, w, hw1, hw2, x, hx1, hx2, hx3, y, hy1, hy2, hy3⟩ := hA
  refine ⟨φ v, (hd v).trans hv, ⟨φ z, φ.map_adj_iff.2 hz1, (hd z).trans hz2⟩,
    φ w, φ.map_adj_iff.2 hw1, (hd w).trans hw2, φ x, φ.map_adj_iff.2 hx1,
    fun h => hx2 (φ.injective h), (hd x).trans hx3, φ y, φ.map_adj_iff.2 hy1,
    fun h => hy2 (φ.injective h), (hd y).trans hy3⟩

lemma fill_not_iso (d : ℕ) (hd : 3 ≤ d) : IsEmpty (fill A13 d ≃g fill B13 d) := by
  constructor
  intro φ
  have hdegA : ∀ i, A13.degree i ≤ d := fun i => by
    have hle : ∀ i, degA13 i ≤ 3 := by decide
    rw [A13_degree]; have := hle i; omega
  have hdegB : ∀ i, B13.degree i ≤ d := fun i => by
    have hle : ∀ i, degB13 i ≤ 3 := by decide
    rw [B13_degree]; have := hle i; omega
  have hcore : ∀ i, ∃ j, φ (.inl i) = .inl j := by
    intro i
    rcases h : φ (.inl i) with j | p
    · exact ⟨j, rfl⟩
    · have e := degree_iso φ (.inl i)
      rw [h, fill_degree_inr, fill_degree_inl d i (hdegA i)] at e
      omega
  choose f hf using hcore
  have hadj : ∀ i j, A13.Adj i j ↔ B13.Adj (f i) (f j) := by
    intro i j
    have := φ.map_adj_iff (v := .inl i) (w := .inl j)
    rw [hf, hf] at this
    exact this.symm
  have hinj : Function.Injective f := fun i j h => by
    have : φ (.inl i) = φ (.inl j) := by rw [hf, hf, h]
    exact Sum.inl_injective (φ.injective this)
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.1 hinj
  exact A13_not_iso_B13.elim
    { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {a b} => (hadj a b).symm }

/-- Problem 5.2 of the paper has a negative answer for every `d ≥ 3`. -/
theorem problem_5_2_false (d : ℕ) (hd : 3 ≤ d) :
    ∃ G₁ G₂ : SimpleGraph (Fin (13 * d - 11)), ∃ (_ : DecidableRel G₁.Adj)
      (_ : DecidableRel G₂.Adj), G₁.IsTree ∧ G₂.IsTree ∧
      (∀ v, G₁.degree v ≠ 1 → G₁.degree v = d) ∧ (∀ v, G₂.degree v ≠ 1 → G₂.degree v = d) ∧
      permPoly G₁ = permPoly G₂ ∧ IsEmpty (G₁ ≃g G₂) := by
  have hdegA : ∀ i, A13.degree i ≤ d := fun i => by
    have hle : ∀ i, degA13 i ≤ 3 := by decide
    rw [A13_degree]; have := hle i; omega
  have hdegB : ∀ i, B13.degree i ≤ d := fun i => by
    have hle : ∀ i, degB13 i ≤ 3 := by decide
    rw [B13_degree]; have := hle i; omega
  have hsumA : ∑ i, A13.degree i = 24 := by simp only [A13_degree]; decide
  have hsumB : ∑ i, B13.degree i = 24 := by simp only [B13_degree]; decide
  have hcard : ∀ (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj], (∀ i, F.degree i ≤ d) →
      ∑ i, F.degree i = 24 →
      Fintype.card (Fin 13 ⊕ Σ v : Fin 13, Fin (d - F.degree v)) = 13 * d - 11 := by
    intro F _ hle hs
    rw [card_fill]
    have : ∑ v, (d - F.degree v) + ∑ v, F.degree v = 13 * d := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hle v)]
      simp
    omega
  let eA := Fintype.equivFinOfCardEq (hcard A13 hdegA hsumA)
  let eB := Fintype.equivFinOfCardEq (hcard B13 hdegB hsumB)
  have degfill : ∀ (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj], (∀ i, F.degree i ≤ d) →
      ∀ x, (fill F d).degree x ≠ 1 → (fill F d).degree x = d := by
    intro F _ hle x hx
    rcases x with i | p
    · exact fill_degree_inl d i (hle i)
    · exact absurd (fill_degree_inr d p) hx
  refine ⟨relabel eA (fill A13 d), relabel eB (fill B13 d), inferInstance, inferInstance,
    (relabelIso eA _).isTree_iff.1 (fill_isTree d A13_isTree hdegA),
    (relabelIso eB _).isTree_iff.1 (fill_isTree d B13_isTree hdegB), ?_, ?_, ?_, ?_⟩
  · intro v hv
    have e : (relabel eA (fill A13 d)).degree v = (fill A13 d).degree (eA.symm v) := by
      have := degree_iso (relabelIso eA (fill A13 d)) (eA.symm v)
      rwa [show (relabelIso eA (fill A13 d)) (eA.symm v) = v from
        eA.apply_symm_apply v] at this
    rw [e] at hv ⊢
    exact degfill A13 hdegA _ hv
  · intro v hv
    have e : (relabel eB (fill B13 d)).degree v = (fill B13 d).degree (eB.symm v) := by
      have := degree_iso (relabelIso eB (fill B13 d)) (eB.symm v)
      rwa [show (relabelIso eB (fill B13 d)) (eB.symm v) = v from
        eB.apply_symm_apply v] at this
    rw [e] at hv ⊢
    exact degfill B13 hdegB _ hv
  · rw [← permPoly_iso (relabelIso eA _), ← permPoly_iso (relabelIso eB _),
      permPoly_fill A13 A13_isTree.isAcyclic d hdegA,
      permPoly_fill B13 B13_isTree.isAcyclic d hdegB]
    have hA : Z A13 univ (fun i => fillA d (A13.degree i)) (fun i => fillB d (A13.degree i)) =
        Z A13 univ (fun i => fillA d (degA13 i)) (fun i => fillB d (degA13 i)) := by
      apply Z_congr <;> intro i _ <;> rw [A13_degree]
    have hB : Z B13 univ (fun i => fillA d (B13.degree i)) (fun i => fillB d (B13.degree i)) =
        Z B13 univ (fun i => fillA d (degB13 i)) (fun i => fillB d (degB13 i)) := by
      apply Z_congr <;> intro i _ <;> rw [B13_degree]
    rw [hA, hB]
    exact Z_A13_eq_B13 (fillA d) (fillB d)
  · constructor
    intro φ
    exact (fill_not_iso d hd).elim
      (((relabelIso eA _).trans φ).trans (relabelIso eB _).symm)

end Thm52

end KhanBalancedTreePermanental
