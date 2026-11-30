import Mathlib

/-!
# Thomas–Tung Conjecture 6.1 for `k ≥ 4`

R. Thomas and K. Tung, *Injectivity of Symmetric Polynomial Maps on Partitions*,
Enumer. Combin. Appl. 7:1 (2027), #S2R4 (arXiv:2606.19796), Conjecture 6.1: for each integer
`k ≥ 3` there is a constant `M_k` such that `pre_k` is not injective on `P_{>k}(n)` for all
`n ≥ M_k`. Here `P_{>k}(n)` is the set of partitions of `n` with more than `k` parts, and
`pre_k(λ)` is the multiset `{∏_{i ∈ A} λ_i : A ⊆ {1, …, ℓ(λ)}, |A| = k}`.

This file proves the conjecture for every `k ≥ 4`, with the explicit threshold `M k`, and
`M 4 = 22373`. The case `k = 3` is not covered.

Partitions are `Nat.Partition n`; `pre k` acts on the multiset of parts, and
`pre_eq_indexed` identifies it with the index-set definition of the paper.

The construction: `α = {18, 28, 28, 45}` and `γ = {20, 21, 36, 42}` have equal sum, equal
product and equal sum of `1260 / x`. For coprime sizes and `u, v ≥ 1` the length-`2k` partitions
`αu ∪ (κ/γ)v` and `γu ∪ (κ/α)v` collide under `pre k` (`pre_complement_eq`). For `k ≥ 5` both
base multisets are padded with `k - 5` ones and one extra part `wpad (k - 5)`.
-/

namespace ThomasTungPreKInjectivity

open Finset

/-- `pre k s`: the multiset of products of the `k`-element sub-multisets of `s`, where
sub-multisets are counted by index sets (`Multiset.powersetCard`). -/
def pre (k : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  (s.powersetCard k).map Multiset.prod

/-- `pre` agrees with the paper's definition by `k`-element index sets. -/
theorem pre_eq_indexed {n : ℕ} (k : ℕ) (f : Fin n → ℕ) :
    pre k (Finset.univ.val.map f) =
      (Finset.univ.powersetCard k).val.map (fun A => ∏ i ∈ A, f i) := by
  rw [pre, Multiset.powersetCard_map, Multiset.map_map, ← Finset.map_val_val_powersetCard,
    Multiset.map_map]
  rfl

/-- Reordering the parts does not change `pre`. -/
theorem pre_reindex {n : ℕ} (k : ℕ) (f : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    pre k (Finset.univ.val.map (f ∘ σ)) = pre k (Finset.univ.val.map f) := by
  have h : (Finset.univ.val.map σ : Multiset (Fin n)) = Finset.univ.val := by
    simp
  rw [← Multiset.map_map, h]

/-- Complementation permutes the `k`-subsets of a `2k`-element index set. -/
theorem powersetCard_map_compl {n : ℕ} (k : ℕ) (hn : n = 2 * k) :
    ((Finset.univ : Finset (Fin n)).powersetCard k).map ⟨compl, compl_injective⟩ =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
  ext A
  simp only [Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [Finset.card_compl, hB, Fintype.card_fin]
    omega
  · intro hA
    refine ⟨Aᶜ, ?_, compl_compl A⟩
    rw [Finset.card_compl, hA, Fintype.card_fin]
    omega

theorem prod_div_eq_prod_compl {n : ℕ} (k c : ℕ) (f : Fin n → ℕ)
    (hpos : ∀ i, 0 < f i) (hdiv : ∀ i, f i ∣ c) (hprod : ∏ i, f i = c ^ k)
    (A : Finset (Fin n)) (hA : A.card = k) :
    ∏ i ∈ A, c / f i = ∏ i ∈ Aᶜ, f i := by
  have h1 : (∏ i ∈ A, c / f i) * ∏ i ∈ A, f i = c ^ k := by
    rw [← Finset.prod_mul_distrib,
      Finset.prod_congr rfl (fun i _ => Nat.div_mul_cancel (hdiv i)), Finset.prod_const, hA]
  have h2 : (∏ i ∈ Aᶜ, f i) * ∏ i ∈ A, f i = c ^ k := by
    rw [Finset.prod_compl_mul_prod, hprod]
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos (fun i _ => hpos i)) (h1.trans h2.symm)

/-- Flip lemma: if `s` has `2k` positive parts dividing `c` with product `c ^ k`, then replacing
every part `x` by `c / x` does not change `pre k`. -/
theorem pre_flip (k c : ℕ) (s : Multiset ℕ) (hcard : Multiset.card s = 2 * k)
    (hpos : ∀ x ∈ s, 0 < x) (hdiv : ∀ x ∈ s, x ∣ c) (hprod : s.prod = c ^ k) :
    pre k (s.map (c / ·)) = pre k s := by
  obtain ⟨n, f, rfl⟩ : ∃ n, ∃ f : Fin n → ℕ, Finset.univ.val.map f = s :=
    ⟨_, s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  have hn : n = 2 * k := by simpa using hcard
  have hpos' : ∀ i, 0 < f i := fun i => hpos _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have hdiv' : ∀ i, f i ∣ c := fun i => hdiv _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have hprod' : ∏ i, f i = c ^ k := hprod
  rw [Multiset.map_map, pre_eq_indexed, pre_eq_indexed]
  have key : ∀ A ∈ (Finset.univ.powersetCard k).val,
      (∏ i ∈ A, ((fun x => c / x) ∘ f) i) = ∏ i ∈ Aᶜ, f i := by
    intro A hA
    rw [Finset.mem_val, Finset.mem_powersetCard] at hA
    exact prod_div_eq_prod_compl k c f hpos' hdiv' hprod' A hA.2
  refine (Multiset.map_congr rfl key).trans ?_
  have hc := congrArg (fun P : Finset (Finset (Fin n)) => P.val.map (fun A => ∏ i ∈ A, f i))
    (powersetCard_map_compl (n := n) k hn)
  simpa [Finset.map_val, Multiset.map_map, Function.comp_def] using hc

/-- The parts `α_i u` together with the parts `(κ / γ_j) v`. -/
def lamOf (α γ : Multiset ℕ) (κ u v : ℕ) : Multiset ℕ :=
  α.map (· * u) + γ.map (fun g => κ / g * v)

theorem div_helper {x κ : ℕ} (hx : x ∣ κ) (hκ : 0 < κ) (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    κ * u * v / (x * u) = κ / x * v ∧ κ * u * v / (κ / x * v) = x * u := by
  obtain ⟨q, rfl⟩ := hx
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hκ)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hκ)
  rw [Nat.mul_div_cancel_left q hx0]
  exact ⟨Nat.div_eq_of_eq_mul_left (Nat.mul_pos hx0 hu) (by ring),
    Nat.div_eq_of_eq_mul_left (Nat.mul_pos hq0 hv) (by ring)⟩

theorem lamOf_pos (α γ : Multiset ℕ) (κ u v : ℕ) (hdα : ∀ a ∈ α, a ∣ κ)
    (hdγ : ∀ g ∈ γ, g ∣ κ) (hκ : 0 < κ) (hu : 0 < u) (hv : 0 < v) :
    ∀ x ∈ lamOf α γ κ u v, 0 < x := by
  intro x hx
  simp only [lamOf, Multiset.mem_add, Multiset.mem_map] at hx
  rcases hx with ⟨a, ha, rfl⟩ | ⟨g, hg, rfl⟩
  · exact Nat.mul_pos (Nat.pos_of_dvd_of_pos (hdα a ha) hκ) hu
  · exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hκ (hdγ g hg))
      (Nat.pos_of_dvd_of_pos (hdγ g hg) hκ)) hv

theorem card_lamOf (k κ u v : ℕ) (α γ : Multiset ℕ) (hα : Multiset.card α = k)
    (hγ : Multiset.card γ = k) : Multiset.card (lamOf α γ κ u v) = 2 * k := by
  simp only [lamOf, Multiset.card_add, Multiset.card_map, hα, hγ]
  omega

theorem prod_map_mul_const (s : Multiset ℕ) (f : ℕ → ℕ) (u : ℕ) :
    (s.map fun x => f x * u).prod = (s.map f).prod * u ^ Multiset.card s := by
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

/-- Complement duality: if the base multisets `α` and `γ` have `k` parts each, equal products,
and all parts divide `κ`, then `pre k (αu ∪ (κ/γ)v) = pre k (γu ∪ (κ/α)v)`. -/
theorem pre_complement_eq (k κ u v : ℕ) (α γ : Multiset ℕ) (hα : Multiset.card α = k)
    (hγ : Multiset.card γ = k) (hprod : α.prod = γ.prod) (hdα : ∀ a ∈ α, a ∣ κ)
    (hdγ : ∀ g ∈ γ, g ∣ κ) (hκ : 0 < κ) (hu : 0 < u) (hv : 0 < v) :
    pre k (lamOf α γ κ u v) = pre k (lamOf γ α κ u v) := by
  have hmap : (lamOf α γ κ u v).map (κ * u * v / ·) = lamOf γ α κ u v := by
    rw [lamOf, lamOf, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    refine (add_comm _ _).trans ?_
    congr 1
    · exact Multiset.map_congr rfl fun g hg => (div_helper (hdγ g hg) hκ u v hu hv).2
    · exact Multiset.map_congr rfl fun a ha => (div_helper (hdα a ha) hκ u v hu hv).1
  have hγk : (γ.map (κ / ·)).prod * γ.prod = κ ^ k := by
    have h' : (γ.map fun g => κ / g * g).prod = (γ.map (κ / ·)).prod * γ.prod := by
      rw [Multiset.prod_map_mul, Multiset.map_id']
    rw [← h', Multiset.map_congr rfl (fun g hg => Nat.div_mul_cancel (hdγ g hg)),
      Multiset.map_const', Multiset.prod_replicate, hγ]
  have hprodL : (lamOf α γ κ u v).prod = (κ * u * v) ^ k := by
    have hγpos : 0 < γ.prod := Multiset.prod_pos fun g hg => Nat.pos_of_dvd_of_pos (hdγ g hg) hκ
    have hαu : (α.map (· * u)).prod = α.prod * u ^ k := by
      rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, hα]
    have hγv : (γ.map fun g => κ / g * v).prod = (γ.map (κ / ·)).prod * v ^ k := by
      rw [prod_map_mul_const, hγ]
    rw [lamOf, Multiset.prod_add, hαu, hγv]
    apply Nat.eq_of_mul_eq_mul_right hγpos
    calc α.prod * u ^ k * ((γ.map (κ / ·)).prod * v ^ k) * γ.prod
        = α.prod * u ^ k * v ^ k * ((γ.map (κ / ·)).prod * γ.prod) := by ring
      _ = (κ * u * v) ^ k * γ.prod := by rw [hγk, hprod]; ring
  rw [← hmap]
  refine (pre_flip k _ _ (card_lamOf k κ u v α γ hα hγ)
    (lamOf_pos α γ κ u v hdα hdγ hκ hu hv) ?_ hprodL).symm
  intro x hx
  simp only [lamOf, Multiset.mem_add, Multiset.mem_map] at hx
  rcases hx with ⟨a, ha, rfl⟩ | ⟨g, hg, rfl⟩
  · exact Dvd.dvd.mul_right (mul_dvd_mul_right (hdα a ha) u) v
  · exact (mul_dvd_mul (Nat.div_dvd_of_dvd (hdγ g hg)) (dvd_refl v)).trans ⟨u, by ring⟩

theorem sum_lamOf (α γ : Multiset ℕ) (κ u v : ℕ) :
    (lamOf α γ κ u v).sum = α.sum * u + (γ.map (κ / ·)).sum * v := by
  rw [lamOf, Multiset.sum_add, Multiset.sum_map_mul_right, Multiset.sum_map_mul_right,
    Multiset.map_id']

/-- Generic collision theorem: given base data with coprime size coefficients `S`, `T` and
distinct partitions for all `u, v ≥ 1`, every `n > S T` carries a `pre k` collision between two
distinct partitions of length `2k`. -/
theorem collision (k κ : ℕ) (α γ : Multiset ℕ) (hα : Multiset.card α = k)
    (hγ : Multiset.card γ = k) (hprod : α.prod = γ.prod) (hdα : ∀ a ∈ α, a ∣ κ)
    (hdγ : ∀ g ∈ γ, g ∣ κ) (hκ : 0 < κ) (hsum : α.sum = γ.sum)
    (hrec : (α.map (κ / ·)).sum = (γ.map (κ / ·)).sum)
    (hcop : Nat.Coprime α.sum (α.map (κ / ·)).sum) (hS : 1 < α.sum)
    (hT : 1 < (α.map (κ / ·)).sum)
    (hdist : ∀ u v, 0 < u → 0 < v → lamOf α γ κ u v ≠ lamOf γ α κ u v)
    (n : ℕ) (hn : α.sum * (α.map (κ / ·)).sum < n) :
    ∃ l m : Nat.Partition n, Multiset.card l.parts = 2 * k ∧
      Multiset.card m.parts = 2 * k ∧ l ≠ m ∧ pre k l.parts = pre k m.parts := by
  obtain ⟨S, hSdef⟩ : ∃ S, α.sum = S := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T, (α.map (κ / ·)).sum = T := ⟨_, rfl⟩
  rw [hSdef, hTdef] at hcop hn
  rw [hSdef] at hS
  rw [hTdef] at hT
  have hmn : S + T ≤ S * T := Nat.add_le_mul hS hT
  have hF := (frobeniusNumber_iff.1 (frobeniusNumber_pair hcop hS hT)).2 (n - S - T) (by
    generalize S * T = P at *
    omega)
  obtain ⟨a, b, hab⟩ := (AddSubmonoid.mem_closure_pair _ _ _).1 hF
  simp only [smul_eq_mul] at hab
  have hsize : S * (a + 1) + T * (b + 1) = n := by
    rw [mul_add, mul_add, mul_one, mul_one, mul_comm S a, mul_comm T b]
    omega
  have hl : (lamOf α γ κ (a + 1) (b + 1)).sum = n := by
    rw [sum_lamOf, ← hrec, hSdef, hTdef, hsize]
  have hm : (lamOf γ α κ (a + 1) (b + 1)).sum = n := by
    rw [sum_lamOf, ← hsum, hSdef, hTdef, hsize]
  refine ⟨⟨_, fun h => lamOf_pos α γ κ _ _ hdα hdγ hκ a.succ_pos b.succ_pos _ h, hl⟩,
    ⟨_, fun h => lamOf_pos γ α κ _ _ hdγ hdα hκ a.succ_pos b.succ_pos _ h, hm⟩,
    card_lamOf k κ _ _ α γ hα hγ, card_lamOf k κ _ _ γ α hγ hα, ?_,
    pre_complement_eq k κ _ _ α γ hα hγ hprod hdα hdγ hκ a.succ_pos b.succ_pos⟩
  intro h
  exact hdist _ _ a.succ_pos b.succ_pos (congrArg Nat.Partition.parts h)

/-! ## The base multisets -/

def α4 : Multiset ℕ := {18, 28, 28, 45}
def γ4 : Multiset ℕ := {20, 21, 36, 42}

theorem two_sq_ne_five_sq (a b : ℕ) (ha : 0 < a) : 2 * a ^ 2 ≠ 5 * b ^ 2 := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have h5 : (5 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have := congrArg (fun n => n.factorization 2) h
  simp [Nat.factorization_mul, Nat.factorization_pow, ha.ne', hb,
    Nat.Prime.factorization_self Nat.prime_two, h5] at this
  omega

/-- The two length-8 base partitions differ in their sums of squares, because `5/2` is not the
square of a rational number. -/
theorem base_distinct (w u v : ℕ) (hu : 0 < u) :
    lamOf α4 γ4 (1260 * w) u v ≠ lamOf γ4 α4 (1260 * w) u v := by
  intro h
  have hsq := congrArg (fun s : Multiset ℕ => (s.map (· ^ 2)).sum) h
  have e1 : 1260 * w / 18 = 70 * w := by omega
  have e2 : 1260 * w / 28 = 45 * w := by omega
  have e3 : 1260 * w / 45 = 28 * w := by omega
  have e4 : 1260 * w / 20 = 63 * w := by omega
  have e5 : 1260 * w / 21 = 60 * w := by omega
  have e6 : 1260 * w / 36 = 35 * w := by omega
  have e7 : 1260 * w / 42 = 30 * w := by omega
  simp only [lamOf, α4, γ4, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.map_add, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton,
    e1, e2, e3, e4, e5, e6, e7] at hsq
  exact two_sq_ne_five_sq u (w * v) hu (by nlinarith [hsq])

/-! ## `k = 4` -/

theorem not_injective_pre4_of_ge (n : ℕ) (hn : 22373 ≤ n) :
    ∃ l m : Nat.Partition n, Multiset.card l.parts = 8 ∧ Multiset.card m.parts = 8 ∧
      l ≠ m ∧ pre 4 l.parts = pre 4 m.parts := by
  have h1 : α4.sum = 119 := by decide
  have h2 : (α4.map (1260 * 1 / ·)).sum = 188 := by decide
  refine collision 4 (1260 * 1) α4 γ4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) ?_ (by rw [h1]; norm_num) (by rw [h2]; norm_num)
    (fun u v hu _ => base_distinct 1 u v hu) n (by rw [h1, h2]; omega)
  rw [h1, h2]
  norm_num

/-! ## `k ≥ 5`: padding -/

/-- The extra padding part for `k = j + 5`; it makes `S = 119 + j + wpad j` divide `T - 1`. -/
def wpad (j : ℕ) : ℕ := 1260 * j ^ 2 + 150127 * j + 20994

def Sk (j : ℕ) : ℕ := 119 + j + wpad j

def Tk (j : ℕ) : ℕ := 188 * wpad j + 1260 * wpad j * j + 1260

/-- Common padding: `j` ones and one part `wpad j`. -/
def pad (j : ℕ) : Multiset ℕ := wpad j ::ₘ Multiset.replicate j 1

theorem wpad_pos (j : ℕ) : 0 < wpad j := by unfold wpad; positivity

theorem Tk_eq (j : ℕ) : Tk j = 1 + (187 + 1260 * j) * Sk j := by
  unfold Tk Sk wpad; ring

theorem sum_pad (j : ℕ) : (α4 + pad j).sum = Sk j := by
  simp only [α4, pad, Multiset.insert_eq_cons, Multiset.sum_add, Multiset.sum_cons,
    Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul, mul_one, Sk]
  omega

theorem rec_pad_α (j : ℕ) : ((α4 + pad j).map (1260 * wpad j / ·)).sum = Tk j := by
  have hw := wpad_pos j
  have e1 : 1260 * wpad j / 18 = 70 * wpad j := by omega
  have e2 : 1260 * wpad j / 28 = 45 * wpad j := by omega
  have e3 : 1260 * wpad j / 45 = 28 * wpad j := by omega
  have e4 : 1260 * wpad j / wpad j = 1260 := Nat.mul_div_cancel _ hw
  simp only [α4, pad, Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_cons,
    Multiset.map_singleton, Multiset.map_replicate, Nat.div_one, Multiset.sum_add,
    Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul,
    e1, e2, e3, e4, Tk]
  ring

theorem rec_pad_γ (j : ℕ) : ((γ4 + pad j).map (1260 * wpad j / ·)).sum = Tk j := by
  have hw := wpad_pos j
  have e1 : 1260 * wpad j / 20 = 63 * wpad j := by omega
  have e2 : 1260 * wpad j / 21 = 60 * wpad j := by omega
  have e3 : 1260 * wpad j / 36 = 35 * wpad j := by omega
  have e5 : 1260 * wpad j / 42 = 30 * wpad j := by omega
  have e4 : 1260 * wpad j / wpad j = 1260 := Nat.mul_div_cancel _ hw
  simp only [γ4, pad, Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_cons,
    Multiset.map_singleton, Multiset.map_replicate, Nat.div_one, Multiset.sum_add,
    Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_replicate, smul_eq_mul,
    e1, e2, e3, e4, e5, Tk]
  ring

theorem dvd_pad (j : ℕ) (β : Multiset ℕ) (hβ : ∀ b ∈ β, b ∣ 1260) :
    ∀ x ∈ β + pad j, x ∣ 1260 * wpad j := by
  intro x hx
  simp only [pad, Multiset.mem_add, Multiset.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact Dvd.dvd.mul_right (hβ x hx) _
  · exact dvd_mul_left _ _
  · rw [Multiset.eq_of_mem_replicate hx]
    exact one_dvd _

theorem lamOf_pad (α γ : Multiset ℕ) (j κ u v : ℕ) :
    lamOf (α + pad j) (γ + pad j) κ u v =
      lamOf α γ κ u v + ((pad j).map (· * u) + (pad j).map (fun g => κ / g * v)) := by
  simp only [lamOf, Multiset.map_add]
  abel

theorem not_injective_pre_pad (j n : ℕ) (hn : Sk j * Tk j < n) :
    ∃ l m : Nat.Partition n, Multiset.card l.parts = 2 * (j + 5) ∧
      Multiset.card m.parts = 2 * (j + 5) ∧ l ≠ m ∧ pre (j + 5) l.parts = pre (j + 5) m.parts := by
  have hcard : ∀ β : Multiset ℕ, Multiset.card β = 4 → Multiset.card (β + pad j) = j + 5 := by
    intro β hβ
    simp only [pad, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate, hβ]
    omega
  have hprod : (α4 + pad j).prod = (γ4 + pad j).prod := by
    rw [Multiset.prod_add, Multiset.prod_add, show α4.prod = γ4.prod by decide]
  have hsum : (α4 + pad j).sum = (γ4 + pad j).sum := by
    rw [Multiset.sum_add, Multiset.sum_add, show α4.sum = γ4.sum by decide]
  refine collision (j + 5) (1260 * wpad j) (α4 + pad j) (γ4 + pad j)
    (hcard _ (by decide)) (hcard _ (by decide)) hprod (dvd_pad j _ (by decide))
    (dvd_pad j _ (by decide)) (by have := wpad_pos j; omega) hsum
    (by rw [rec_pad_α, rec_pad_γ]) ?_ ?_ ?_ ?_ n ?_
  · rw [sum_pad, rec_pad_α, Tk_eq]
    exact (Nat.coprime_add_mul_right_right _ _ _).2 (Nat.coprime_one_right _)
  · rw [sum_pad]; unfold Sk; omega
  · rw [rec_pad_α]; unfold Tk; omega
  · intro u v hu _ h
    rw [lamOf_pad, lamOf_pad] at h
    exact base_distinct (wpad j) u v hu (add_right_cancel h)
  · rw [sum_pad, rec_pad_α]; exact hn

/-! ## Main theorem -/

/-- Explicit threshold: `M 4 = 22373`, and `M (j + 5) = Sk j * Tk j + 1`. -/
def M (k : ℕ) : ℕ := if k = 4 then 22373 else Sk (k - 5) * Tk (k - 5) + 1

theorem M_four : M 4 = 22373 := rfl

/-- For `k ≥ 4` and `n ≥ M k` there are two distinct partitions of `n` of length `2k` with the
same `pre k`. -/
theorem not_injective_pre_of_ge (k : ℕ) (hk : 4 ≤ k) (n : ℕ) (hn : M k ≤ n) :
    ∃ l m : Nat.Partition n, Multiset.card l.parts = 2 * k ∧ Multiset.card m.parts = 2 * k ∧
      l ≠ m ∧ pre k l.parts = pre k m.parts := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk5
  · exact not_injective_pre4_of_ge n hn
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    have hM : M (j + 5) = Sk j * Tk j + 1 := by simp [M]
    exact not_injective_pre_pad j n (by omega)

/-- **Thomas–Tung Conjecture 6.1 for `k ≥ 4`.** For every `k ≥ 4` there is `M_k` such that for all
`n ≥ M_k` some two distinct partitions of `n` with more than `k` parts have the same `pre k`. -/
theorem thomas_tung_conjecture_6_1_ge_four (k : ℕ) (hk : 4 ≤ k) :
    ∃ Mk : ℕ, ∀ n ≥ Mk, ∃ l m : Nat.Partition n, k < Multiset.card l.parts ∧
      k < Multiset.card m.parts ∧ l ≠ m ∧ pre k l.parts = pre k m.parts := by
  refine ⟨M k, fun n hn => ?_⟩
  obtain ⟨l, m, hl, hm, hlm, h⟩ := not_injective_pre_of_ge k hk n hn
  exact ⟨l, m, by omega, by omega, hlm, h⟩

/-- The same statement phrased with `Set.InjOn` on `P_{>k}(n)`. -/
theorem pre_not_injOn (k : ℕ) (hk : 4 ≤ k) (n : ℕ) (hn : M k ≤ n) :
    ¬ Set.InjOn (fun l : Nat.Partition n => pre k l.parts)
      {l | k < Multiset.card l.parts} := by
  intro hinj
  obtain ⟨l, m, hl, hm, hlm, h⟩ := not_injective_pre_of_ge k hk n hn
  exact hlm (hinj (show k < Multiset.card l.parts by omega)
    (show k < Multiset.card m.parts by omega) h)

end ThomasTungPreKInjectivity
