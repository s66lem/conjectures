import Mathlib

/-!
# Multicolor connected Ramsey numbers for stars: Conjecture 4.1 is false

M. Budden, M. Moun, J. Jakhar, R. Prange, *Multicolor connected Ramsey numbers*,
Australas. J. Combin. 95(2) (2026), 364–380, Conjecture 4.1: for `t ≥ 2` and all `n_i ≥ 3`,
`(K_{1,n_1}, …, K_{1,n_t})` is Ramsey-connected, i.e. `rc = r`.

Contents:
* faithful definitions of edge colourings, colour classes, star avoidance, connected and
  strongly connected colourings, `r`, `rc` and Ramsey-connectedness;
* the Burr–Roberts theorem `starRamseyNumber_eq_burrRoberts`;
* the obstruction `obstruction_no_sc_avoiding`: if `p ≥ 2t + 2` and the number `s` of
  colours with `n_c = 3` satisfies `s ≥ δ + 2`, where `δ = Σ (n_c - 1) - (p - 1)`, then no
  strongly connected colouring of `K_p` avoids the stars;
* counterexample families for every `t ≥ 3`, and the exact value `rc(3,3,4) = 8 < 9 = r(3,3,4)`.
-/

namespace BuddenConnectedRamseyStars

open Finset SimpleGraph

/-- An edge `t`-colouring of `K_p` on `Fin p`. The values on diagonal pairs `s(v, v)` are
never used, since colour classes only contain pairs of distinct vertices. -/
abbrev Coloring (p t : ℕ) := Sym2 (Fin p) → Fin t

/-- The colour class of colour `c`, as a simple graph on `Fin p`. -/
def colorGraph {p t : ℕ} (col : Coloring p t) (c : Fin t) : SimpleGraph (Fin p) where
  Adj u v := u ≠ v ∧ col s(u, v) = c
  symm.symm u v h := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless.irrefl u h := h.1 rfl

instance {p t : ℕ} (col : Coloring p t) (c : Fin t) : DecidableRel (colorGraph col c).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ col s(u, v) = c))

theorem colorGraph_adj {p t : ℕ} (col : Coloring p t) (c : Fin t) (u v : Fin p) :
    (colorGraph col c).Adj u v ↔ u ≠ v ∧ col s(u, v) = c := Iff.rfl

/-- No vertex has `n c` or more incident edges of colour `c`. -/
def AvoidsStars {p t : ℕ} (col : Coloring p t) (n : Fin t → ℕ) : Prop :=
  ∀ (c : Fin t) (v : Fin p), (colorGraph col c).degree v < n c

/-- Some colour `c` contains a copy of `K_{1, n c}`: a centre `v` and `n c` distinct leaves. -/
def HasMonoStar {p t : ℕ} (col : Coloring p t) (n : Fin t → ℕ) : Prop :=
  ∃ (c : Fin t) (v : Fin p) (S : Finset (Fin p)), #S = n c ∧ ∀ u ∈ S, (colorGraph col c).Adj v u

theorem avoidsStars_iff_not_hasMonoStar {p t : ℕ} (col : Coloring p t) (n : Fin t → ℕ) :
    AvoidsStars col n ↔ ¬ HasMonoStar col n := by
  constructor
  · rintro hav ⟨c, v, S, hS, hadj⟩
    have hsub : S ⊆ (colorGraph col c).neighborFinset v := fun u hu => by
      simpa using hadj u hu
    have h1 := card_le_card hsub
    rw [card_neighborFinset_eq_degree] at h1
    have := hav c v
    omega
  · intro h c v
    by_contra hle
    push Not at hle
    rw [← card_neighborFinset_eq_degree] at hle
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hle
    exact h ⟨c, v, S, hcard, fun u hu => by simpa using hS hu⟩

/-- Every colour class is connected (spans all `p` vertices). -/
def IsConnectedColoring {p t : ℕ} (col : Coloring p t) : Prop :=
  ∀ c : Fin t, (colorGraph col c).Connected

/-- Section 1 of the paper: a connected colouring with vertices `x_1, …, x_{p-2t}` such that
deleting `x_1, …, x_ℓ` leaves every colour class connected, for every `ℓ ≤ p - 2t`.
For `p = 2t` this is just connectedness. -/
def IsStronglyConnected {p t : ℕ} (col : Coloring p t) : Prop :=
  IsConnectedColoring col ∧ ∃ x : Fin (p - 2 * t) ↪ Fin p, ∀ ℓ ≤ p - 2 * t, ∀ c : Fin t,
    ((colorGraph col c).induce {v | ∀ j : Fin (p - 2 * t), j.val < ℓ → v ≠ x j}).Connected

/-- Burr–Roberts value (paper eq. (2)): with `N = Σ n_i` and `k` the number of even `n_i`,
`N - t + 1` if `k ≥ 2` is even and `N - t + 2` otherwise. -/
def burrRoberts {t : ℕ} (n : Fin t → ℕ) : ℕ :=
  if 2 ≤ #{i | n i % 2 = 0} ∧ #{i | n i % 2 = 0} % 2 = 0 then (∑ i, n i) - t + 1
  else (∑ i, n i) - t + 2

/-- `r(K_{1,n_1}, …, K_{1,n_t})`: the least `p ≥ 1` such that every `t`-colouring of `K_p`
has a monochromatic `K_{1,n_c}` in some colour `c`. -/
noncomputable def starRamseyNumber {t : ℕ} (n : Fin t → ℕ) : ℕ :=
  sInf {p | 1 ≤ p ∧ ∀ col : Coloring p t, ¬ AvoidsStars col n}

/-- `rc(K_{1,n_1}, …, K_{1,n_t})`: the least `p ≥ 2t` such that every strongly connected
`t`-colouring of `K_p` has a monochromatic `K_{1,n_c}`. For `1 < p < 2t` no connected
`t`-colouring of `K_p` exists (`t` spanning connected classes need `t (p-1)` edges), which is
why the paper restricts to `p ≥ 2t`. -/
noncomputable def starConnectedRamseyNumber {t : ℕ} (n : Fin t → ℕ) : ℕ :=
  sInf {p | 2 * t ≤ p ∧ ∀ col : Coloring p t, IsStronglyConnected col → ¬ AvoidsStars col n}

/-- The tuple of stars is Ramsey-connected when `rc = r`. -/
def IsRamseyConnected {t : ℕ} (n : Fin t → ℕ) : Prop :=
  starConnectedRamseyNumber n = starRamseyNumber n

/-! ## Basic degree facts -/

theorem degree_eq_card_filter {p t : ℕ} (col : Coloring p t) (c : Fin t) (v : Fin p) :
    (colorGraph col c).degree v = #{u | (colorGraph col c).Adj v u} := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- Every vertex of `K_p` has `p - 1` incident edges, each of exactly one colour. -/
theorem sum_degree {p t : ℕ} (col : Coloring p t) (v : Fin p) :
    ∑ c, (colorGraph col c).degree v = p - 1 := by
  have h : ∀ c, (colorGraph col c).degree v = #{u ∈ univ.erase v | col s(v, u) = c} := by
    intro c
    rw [degree_eq_card_filter]
    congr 1
    ext u
    simp [colorGraph_adj, ne_comm]
  simp_rw [h]
  rw [← card_eq_sum_card_fiberwise (f := fun u => col s(v, u)) (t := univ)
    (fun _ _ => mem_univ _)]
  simp

/-! ## Arithmetic of the Burr–Roberts formula -/

theorem parity_count {t : ℕ} (n : Fin t → ℕ) :
    (∑ i, n i) % 2 = (∑ i, n i % 2) % 2 ∧ (∑ i, n i % 2) + #{i | n i % 2 = 0} = t := by
  refine ⟨sum_nat_mod _ _ _, ?_⟩
  rw [card_filter, ← sum_add_distrib]
  have : ∀ i, n i % 2 + (if n i % 2 = 0 then 1 else 0) = 1 := fun i => by split_ifs <;> omega
  simp [this]

theorem sum_ge_count {t : ℕ} (n : Fin t → ℕ) (hn : ∀ i, 1 ≤ n i) :
    t + #{i | n i % 2 = 0} ≤ ∑ i, n i := by
  rw [card_filter]
  have h : ∑ i, (1 + if n i % 2 = 0 then 1 else 0) ≤ ∑ i, n i :=
    sum_le_sum fun i _ => by have := hn i; split_ifs <;> omega
  simpa [sum_add_distrib] using h

theorem sum_sub_one {t : ℕ} (n : Fin t → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (∑ i, (n i - 1)) + t = ∑ i, n i := by
  have h : ∑ i, (n i - 1 + 1) = ∑ i, n i := sum_congr rfl fun i _ => by have := hn i; omega
  simpa [sum_add_distrib] using h

/-! ## Upper bound: every colouring of `K_{burrRoberts n}` contains a star -/

theorem no_avoiding_at_burrRoberts {t : ℕ} (n : Fin t → ℕ) (hn : ∀ i, 1 ≤ n i)
    (col : Coloring (burrRoberts n) t) : ¬ AvoidsStars col n := by
  intro hav
  obtain ⟨hpar, hcnt⟩ := parity_count n
  have hge := sum_ge_count n hn
  have hsub := sum_sub_one n hn
  have hle : ∀ v, ∑ c, (colorGraph col c).degree v ≤ ∑ c, (n c - 1) :=
    fun v => sum_le_sum fun c _ => by have := hav c v; omega
  have hpos : 0 < burrRoberts n := by unfold burrRoberts; split_ifs <;> omega
  have hdeg := fun v => sum_degree col v
  by_cases hB : 2 ≤ #{i | n i % 2 = 0} ∧ #{i | n i % 2 = 0} % 2 = 0
  · have hBR : burrRoberts n = (∑ i, n i) - t + 1 := by unfold burrRoberts; rw [if_pos hB]
    -- every vertex has exactly `n c - 1` edges of each colour
    have hexact : ∀ v c, (colorGraph col c).degree v = n c - 1 := by
      intro v c
      have heq : ∑ c, (colorGraph col c).degree v = ∑ c, (n c - 1) := by
        rw [hdeg v]; omega
      exact (sum_eq_sum_iff_of_le (fun c _ => by have := hav c v; omega)).1 heq c (mem_univ _)
    obtain ⟨c0, hc0⟩ : ∃ c0, c0 ∈ ({i | n i % 2 = 0} : Finset (Fin t)) :=
      card_pos.1 (by omega)
    rw [mem_filter] at hc0
    have hsum := (colorGraph col c0).sum_degrees_eq_twice_card_edges
    simp_rw [hexact _ c0] at hsum
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have h1 : burrRoberts n % 2 = 1 := by omega
    have h2 : (n c0 - 1) % 2 = 1 := by have := hn c0; omega
    have h3 : (burrRoberts n * (n c0 - 1)) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
    generalize burrRoberts n * (n c0 - 1) = X at hsum h3
    omega
  · have hBR : burrRoberts n = (∑ i, n i) - t + 2 := by unfold burrRoberts; rw [if_neg hB]
    have := hle ⟨0, hpos⟩
    rw [hdeg] at this
    omega

/-! ## Lower bound: explicit factorisations -/

/-- Assign `q` classes to colours so that colour `i` receives at most `c i` classes. -/
theorem exists_class_assignment {t : ℕ} (ht : 0 < t) (c : Fin t → ℕ) :
    ∀ q, q ≤ ∑ i, c i → ∃ g : ℕ → Fin t, ∀ i, #{j ∈ range q | g j = i} ≤ c i := by
  intro q
  induction q with
  | zero => intro _; exact ⟨fun _ => ⟨0, ht⟩, fun i => by simp⟩
  | succ q ih =>
    intro hq
    obtain ⟨g, hg⟩ := ih (by omega)
    obtain ⟨i0, hi0⟩ : ∃ i0, #{j ∈ range q | g j = i0} < c i0 := by
      by_contra hne
      push Not at hne
      have h1 : ∑ i, #{j ∈ range q | g j = i} = q := by
        rw [← card_eq_sum_card_fiberwise (t := univ) (fun _ _ => mem_univ _)]
        simp
      have h2 : ∑ i, c i ≤ ∑ i, #{j ∈ range q | g j = i} := sum_le_sum fun i _ => hne i
      omega
    refine ⟨fun j => if j = q then i0 else g j, fun i => ?_⟩
    by_cases hii : i = i0
    · subst hii
      have hsub : ({j ∈ range (q + 1) | (if j = q then i else g j) = i} : Finset ℕ) ⊆
          insert q {j ∈ range q | g j = i} := by
        intro j hj
        simp only [mem_filter, mem_range, mem_insert] at hj ⊢
        by_cases hjq : j = q
        · exact Or.inl hjq
        · exact Or.inr ⟨by omega, by simpa [hjq] using hj.2⟩
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    · have hsub : ({j ∈ range (q + 1) | (if j = q then i0 else g j) = i} : Finset ℕ) ⊆
          {j ∈ range q | g j = i} := by
        intro j hj
        simp only [mem_filter, mem_range] at hj ⊢
        by_cases hjq : j = q
        · simp only [hjq, if_true] at hj
          exact absurd hj.2.symm hii
        · exact ⟨by omega, by simpa [hjq] using hj.2⟩
      exact (card_le_card hsub).trans (hg i)

/-- Matching index of the round-robin 1-factorisation of `K_{q+1}` on `{0, …, q-1} ∪ {q}`
(`q` odd, `q` playing the role of `∞`): the edge `{u, v}` of finite vertices lies in
matching `j` with `2j ≡ u + v (mod q)`, and `{∞, v}` lies in matching `v`. -/
def rrIdx (q u v : ℕ) : ℕ :=
  if u = q then v else if v = q then u else
  if (u + v) % 2 = 0 then (u + v) / 2 else if q ≤ u + v then (u + v - q) / 2 else (u + v + q) / 2

theorem rrIdx_comm (q u v : ℕ) : rrIdx q u v = rrIdx q v u := by
  unfold rrIdx; split_ifs <;> omega

theorem rrIdx_lt {q u v : ℕ} (hu : u ≤ q) (hv : v ≤ q) (h : u ≠ v) : rrIdx q u v < q := by
  unfold rrIdx; split_ifs <;> omega

theorem rrIdx_inj {q u u' v : ℕ} (hq : q % 2 = 1) (hu : u ≤ q) (hu' : u' ≤ q) (hv : v ≤ q)
    (h1 : u ≠ v) (h2 : u' ≠ v) (h : rrIdx q u v = rrIdx q u' v) : u = u' := by
  unfold rrIdx at h; split_ifs at h <;> omega

/-- Colouring of `K_{2m}` from the round-robin 1-factorisation, matching `j` getting colour `g j`. -/
def rrColoring {t : ℕ} (m : ℕ) (g : ℕ → Fin t) : Coloring (2 * m) t :=
  Sym2.lift ⟨fun u v => g (rrIdx (2 * m - 1) u.val v.val), fun u v => by dsimp only; rw [rrIdx_comm]⟩

theorem rrColoring_degree {t m : ℕ} (hm : 1 ≤ m) (g : ℕ → Fin t) (c : Fin t) (v : Fin (2 * m)) :
    (colorGraph (rrColoring m g) c).degree v ≤ #{j ∈ range (2 * m - 1) | g j = c} := by
  rw [degree_eq_card_filter]
  apply card_le_card_of_injOn (fun u : Fin (2 * m) => rrIdx (2 * m - 1) u.val v.val)
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, colorGraph_adj, rrColoring,
      Sym2.lift_mk] at hu
    have hu1 := u.isLt
    have hv1 := v.isLt
    have hne : u.val ≠ v.val := fun h => hu.1 (Fin.ext h).symm
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    exact ⟨rrIdx_lt (by omega) (by omega) hne, by rw [rrIdx_comm]; exact hu.2⟩
  · intro u hu u' hu' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, colorGraph_adj] at hu hu'
    have := u.isLt
    have := u'.isLt
    have := v.isLt
    exact Fin.ext (rrIdx_inj (by omega) (by omega) (by omega) (by omega)
      (fun e => hu.1 (Fin.ext e).symm) (fun e => hu'.1 (Fin.ext e).symm) h)

/-- Forward distance from `v` to `u` on the cycle `ℤ/p`. -/
def cdist (p u v : ℕ) : ℕ := if v ≤ u then u - v else u + p - v

/-- Length class (minus one) of the pair `{u, v}` in the circulant decomposition of `K_p`. -/
def lenCls (p u v : ℕ) : ℕ := min (cdist p u v) (cdist p v u) - 1

/-- Colouring of `K_{2m+1}` by length classes, length class `j` getting colour `g j`. Each length
class is 2-regular. -/
def cycColoring {t : ℕ} (m : ℕ) (g : ℕ → Fin t) : Coloring (2 * m + 1) t :=
  Sym2.lift ⟨fun u v => g (lenCls (2 * m + 1) u.val v.val),
    fun u v => by dsimp only [lenCls]; rw [min_comm]⟩

theorem cycColoring_degree {t m : ℕ} (g : ℕ → Fin t) (c : Fin t) (v : Fin (2 * m + 1)) :
    (colorGraph (cycColoring m g) c).degree v ≤ 2 * #{j ∈ range m | g j = c} := by
  rw [degree_eq_card_filter]
  have hcard : #({j ∈ range m | g j = c} ×ˢ range 2) = 2 * #{j ∈ range m | g j = c} := by
    rw [card_product, card_range, mul_comm]
  rw [← hcard]
  apply card_le_card_of_injOn (fun u : Fin (2 * m + 1) =>
    (lenCls (2 * m + 1) u.val v.val, if cdist (2 * m + 1) u.val v.val ≤ m then 0 else 1))
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, colorGraph_adj, cycColoring,
      Sym2.lift_mk] at hu
    have := u.isLt
    have := v.isLt
    have hne : u.val ≠ v.val := fun h => hu.1 (Fin.ext h).symm
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold lenCls cdist; split_ifs <;> omega
    · unfold lenCls; rw [min_comm]; exact hu.2
    · split_ifs <;> simp
  · intro u hu u' hu' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, colorGraph_adj] at hu hu'
    have := u.isLt
    have := u'.isLt
    have := v.isLt
    have h1 : u.val ≠ v.val := fun e => hu.1 (Fin.ext e).symm
    have h2 : u'.val ≠ v.val := fun e => hu'.1 (Fin.ext e).symm
    simp only [Prod.mk.injEq] at h
    obtain ⟨ha, hb⟩ := h
    apply Fin.ext
    unfold lenCls cdist at ha
    unfold cdist at hb
    split_ifs at ha hb <;> omega

theorem exists_even_coloring {t : ℕ} (ht : 0 < t) (m : ℕ) (hm : 1 ≤ m) (a : Fin t → ℕ)
    (ha : 2 * m - 1 ≤ ∑ i, a i) :
    ∃ col : Coloring (2 * m) t, ∀ c v, (colorGraph col c).degree v ≤ a c := by
  obtain ⟨g, hg⟩ := exists_class_assignment ht a (2 * m - 1) ha
  exact ⟨rrColoring m g, fun c v => (rrColoring_degree hm g c v).trans (hg c)⟩

theorem exists_odd_coloring {t : ℕ} (ht : 0 < t) (m : ℕ) (a : Fin t → ℕ)
    (ha : m ≤ ∑ i, a i / 2) :
    ∃ col : Coloring (2 * m + 1) t, ∀ c v, (colorGraph col c).degree v ≤ a c := by
  obtain ⟨g, hg⟩ := exists_class_assignment ht (fun i => a i / 2) m ha
  refine ⟨cycColoring m g, fun c v => (cycColoring_degree g c v).trans ?_⟩
  have := hg c
  omega

/-- Restriction of a colouring of `K_q` to the first `p` vertices. -/
def restrictColoring {p q t : ℕ} (h : p ≤ q) (col : Coloring q t) : Coloring p t :=
  fun e => col (e.map (Fin.castLE h))

theorem degree_restrict_le {p q t : ℕ} (h : p ≤ q) (col : Coloring q t) (c : Fin t) (v : Fin p) :
    (colorGraph (restrictColoring h col) c).degree v ≤
      (colorGraph col c).degree (Fin.castLE h v) := by
  rw [degree_eq_card_filter, degree_eq_card_filter]
  apply card_le_card_of_injOn (Fin.castLE h)
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, colorGraph_adj,
      restrictColoring, Sym2.map_mk] at hu ⊢
    exact ⟨fun e => hu.1 (Fin.castLE_injective h e), hu.2⟩
  · intro u _ u' _ e
    exact Fin.castLE_injective h e

theorem exists_avoiding_burrRoberts {t : ℕ} (n : Fin t → ℕ) (ht : 1 ≤ t) (hn : ∀ i, 1 ≤ n i) :
    ∃ col : Coloring (burrRoberts n - 1) t, AvoidsStars col n := by
  obtain ⟨hpar, hcnt⟩ := parity_count n
  have hge := sum_ge_count n hn
  have hsub := sum_sub_one n hn
  -- caps `a c = n c - 1`; a colouring with these degree caps avoids the stars
  suffices H : ∃ col : Coloring (burrRoberts n - 1) t,
      ∀ c v, (colorGraph col c).degree v ≤ n c - 1 by
    obtain ⟨col, hcol⟩ := H
    exact ⟨col, fun c v => by have := hcol c v; have := hn c; omega⟩
  by_cases hB : 2 ≤ #{i | n i % 2 = 0} ∧ #{i | n i % 2 = 0} % 2 = 0
  · have hBR : burrRoberts n - 1 = 2 * ((∑ i, n i - t) / 2) := by
      unfold burrRoberts; rw [if_pos hB]; omega
    rw [hBR]
    exact exists_even_coloring (by omega) _ (by omega) _ (by omega)
  · by_cases hk : #{i | n i % 2 = 0} = 0
    · have hBR : burrRoberts n - 1 = 2 * ((∑ i, n i - t) / 2) + 1 := by
        unfold burrRoberts; rw [if_neg hB]; omega
      rw [hBR]
      apply exists_odd_coloring (by omega)
      have hodd : ∀ i, n i % 2 = 1 := by
        intro i
        by_contra hi
        have : i ∈ ({i | n i % 2 = 0} : Finset (Fin t)) := mem_filter.2 ⟨mem_univ _, by omega⟩
        rw [card_eq_zero.1 hk] at this
        exact absurd this (by simp)
      have h2 : ∑ i, (n i - 1) / 2 * 2 = ∑ i, (n i - 1) :=
        sum_congr rfl fun i _ => by have := hodd i; have := hn i; omega
      rw [← sum_mul] at h2
      omega
    · have hBR : burrRoberts n - 1 = 2 * ((∑ i, n i - t + 1) / 2) := by
        unfold burrRoberts; rw [if_neg hB]; omega
      rw [hBR]
      exact exists_even_coloring (by omega) _ (by omega) _ (by omega)

/-- **Burr–Roberts theorem**: `r(K_{1,n_1}, …, K_{1,n_t}) = burrRoberts n`. -/
theorem starRamseyNumber_eq_burrRoberts {t : ℕ} (n : Fin t → ℕ) (ht : 1 ≤ t)
    (hn : ∀ i, 1 ≤ n i) : starRamseyNumber n = burrRoberts n := by
  have hpos : 1 ≤ burrRoberts n := by unfold burrRoberts; split_ifs <;> omega
  have hmem : burrRoberts n ∈ {p | 1 ≤ p ∧ ∀ col : Coloring p t, ¬ AvoidsStars col n} :=
    ⟨hpos, no_avoiding_at_burrRoberts n hn⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro p ⟨hp1, hp⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨col, hcol⟩ := exists_avoiding_burrRoberts n ht hn
  have hle : p ≤ burrRoberts n - 1 := by omega
  exact hp (restrictColoring hle col) fun c v =>
    (degree_restrict_le hle col c v).trans_lt (hcol c _)

/-! ## The obstruction -/

/-- Key inequality for a graph of maximum degree 2 (a colour class of cap 2): if deleting
`x0, x1` leaves it connected, then `deg x0 + deg x1 ≤ 2 + 2 [x0 ~ x1]`. -/
theorem cap_two_key {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (x0 x1 : Fin p)
    (hne : x0 ≠ x1) (hdeg : ∀ v, G.degree v ≤ 2)
    (hconn : (G.induce {v | v ≠ x0 ∧ v ≠ x1}).Connected) :
    G.degree x0 + G.degree x1 ≤ 2 + 2 * (if G.Adj x0 x1 then 1 else 0) := by
  have hp2 : 2 ≤ p := by
    have := x0.isLt
    have := x1.isLt
    have : x0.val ≠ x1.val := fun h => hne (Fin.ext h)
    omega
  have hTset : ({v | v ≠ x0 ∧ v ≠ x1} : Set (Fin p)) = ↑(univ \ {x0, x1} : Finset (Fin p)) := by
    ext v; simp
  rw [hTset] at hconn
  have hcardT : #(univ \ {x0, x1} : Finset (Fin p)) = p - 2 := by
    rw [card_sdiff, card_univ, Fintype.card_fin, inter_univ, card_pair_eq_two_iff.2 hne]
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have hV : Nat.card ↥(↑(univ \ {x0, x1} : Finset (Fin p)) : Set (Fin p)) = p - 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hcardT]
  rw [hV] at h1
  let E' : Finset (Sym2 (Fin p)) := G.edgeFinset.filter (fun e => x0 ∉ e ∧ x1 ∉ e)
  have hmem : ∀ e : (G.induce (↑(univ \ {x0, x1} : Finset (Fin p)) : Set (Fin p))).edgeSet,
      Sym2.map Subtype.val e.1 ∈ E' := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a.1 b.1 := by simpa using he
      have ha := a.2
      have hb := b.2
      simp only [coe_sdiff, coe_univ, Set.mem_sdiff, Set.mem_univ, coe_insert, coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_and, not_or] at ha hb
      simp only [E', mem_filter, mem_edgeFinset, Sym2.map_mk, mem_edgeSet, Sym2.mem_iff,
        not_or]
      exact ⟨hab, ⟨fun h => ha.1 h.symm, fun h => hb.1 h.symm⟩,
        ⟨fun h => ha.2 h.symm, fun h => hb.2 h.symm⟩⟩
  have hEH : Nat.card (G.induce (↑(univ \ {x0, x1} : Finset (Fin p)) : Set (Fin p))).edgeSet
      ≤ #E' := by
    have := Nat.card_le_card_of_injective (fun e => (⟨Sym2.map Subtype.val e.1, hmem e⟩ : E'))
      (fun e1 e2 h => Subtype.ext (Sym2.map.injective Subtype.val_injective
        (congrArg Subtype.val h)))
    rwa [Nat.card_eq_finsetCard] at this
  have hdisj : Disjoint E' (G.incidenceFinset x0 ∪ G.incidenceFinset x1) := by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [E', mem_filter] at he
    rw [mem_union, incidenceFinset_eq_filter, incidenceFinset_eq_filter, mem_filter,
      mem_filter] at he'
    tauto
  have hsubE : E' ∪ (G.incidenceFinset x0 ∪ G.incidenceFinset x1) ⊆ G.edgeFinset :=
    union_subset (filter_subset _ _)
      (union_subset (incidenceFinset_subset _ _) (incidenceFinset_subset _ _))
  have hEG : #E' + #(G.incidenceFinset x0 ∪ G.incidenceFinset x1) ≤ #G.edgeFinset := by
    rw [← card_union_eq_card_add_card.2 hdisj]
    exact card_le_card hsubE
  have hUI := card_union_add_card_inter (G.incidenceFinset x0) (G.incidenceFinset x1)
  rw [card_incidenceFinset_eq_degree, card_incidenceFinset_eq_degree] at hUI
  have hI : #(G.incidenceFinset x0 ∩ G.incidenceFinset x1) ≤
      if G.Adj x0 x1 then 1 else 0 := by
    have hsub : G.incidenceFinset x0 ∩ G.incidenceFinset x1 ⊆ {s(x0, x1)} := by
      intro e he
      rw [mem_inter, incidenceFinset_eq_filter, incidenceFinset_eq_filter, mem_filter,
        mem_filter] at he
      rw [mem_singleton]
      exact (Sym2.mem_and_mem_iff hne).1 ⟨he.1.2, he.2.2⟩
    split_ifs with hc
    · exact (card_le_card hsub).trans (by simp)
    · have hempty : G.incidenceFinset x0 ∩ G.incidenceFinset x1 ⊆ ∅ := by
        intro e he
        have he2 := hsub he
        rw [mem_singleton] at he2
        subst he2
        rw [mem_inter, incidenceFinset_eq_filter, mem_filter, mem_edgeFinset, mem_edgeSet] at he
        exact (hc he.1.1).elim
      simpa using card_le_card hempty
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v, G.degree v =
      ∑ v ∈ univ \ {x0, x1}, G.degree v + (G.degree x0 + G.degree x1) := by
    rw [← sum_sdiff (subset_univ ({x0, x1} : Finset (Fin p))), sum_pair hne]
  have hST : ∑ v ∈ univ \ {x0, x1}, G.degree v ≤ 2 * (p - 2) := by
    calc ∑ v ∈ univ \ {x0, x1}, G.degree v ≤ ∑ _v ∈ univ \ {x0, x1}, 2 :=
          sum_le_sum fun v _ => hdeg v
      _ = 2 * (p - 2) := by rw [sum_const, smul_eq_mul, hcardT, mul_comm]
  generalize (if G.Adj x0 x1 then 1 else 0) = e at hI ⊢
  omega

/-- **Obstruction theorem.** Let `p ≥ 2t + 2`, `δ = Σ (n_c - 1) - (p - 1)` and
`s = #{c | n_c = 3}`. If `s ≥ δ + 2`, no strongly connected `t`-colouring of `K_p` avoids the
stars `K_{1,n_c}`. -/
theorem obstruction_no_sc_avoiding {p t : ℕ} (n : Fin t → ℕ) (hp : 2 * t + 2 ≤ p)
    (hs : (∑ i, ((n i : ℤ) - 1)) - ((p : ℤ) - 1) + 2 ≤ (#{i | n i = 3} : ℤ))
    (col : Coloring p t) (hsc : IsStronglyConnected col) : ¬ AvoidsStars col n := by
  intro hav
  obtain ⟨-, x, hx⟩ := hsc
  have hk : 2 ≤ p - 2 * t := by omega
  set x0 := x ⟨0, by omega⟩ with hx0
  set x1 := x ⟨1, by omega⟩ with hx1
  have hne : x0 ≠ x1 := fun h => by
    have := x.injective h
    simp [Fin.ext_iff] at this
  have hkey : ∀ c, n c = 3 → ((colorGraph col c).degree x0 : ℤ) + (colorGraph col c).degree x1
      ≤ 2 + 2 * (if col s(x0, x1) = c then 1 else 0) := by
    intro c hc
    have hconn := hx 2 hk c
    have hset : {v | ∀ j : Fin (p - 2 * t), j.val < 2 → v ≠ x j} = {v | v ≠ x0 ∧ v ≠ x1} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨h _ (by simp), h _ (by simp)⟩
      · rintro ⟨h0, h1⟩ ⟨jv, hjv⟩ hj
        simp only at hj
        interval_cases jv
        exacts [h0, h1]
    rw [hset] at hconn
    have h := cap_two_key (colorGraph col c) x0 x1 hne (fun v => by have := hav c v; omega) hconn
    have hiff : (colorGraph col c).Adj x0 x1 ↔ col s(x0, x1) = c := by simp [colorGraph_adj, hne]
    simp only [hiff] at h
    split_ifs at h ⊢ <;> push_cast <;> omega
  have hlow : ∀ v, (p : ℤ) - 1 - ((∑ i, ((n i : ℤ) - 1)) - 2 * #{i | n i = 3}) ≤
      ∑ c ∈ ({i | n i = 3} : Finset (Fin t)), ((colorGraph col c).degree v : ℤ) := by
    intro v
    have h1 : (∑ c, ((colorGraph col c).degree v : ℤ)) = p - 1 := by
      have := sum_degree col v
      have hp1 : 1 ≤ p := by omega
      rw [← Nat.cast_sum, this]
      push_cast [Nat.cast_sub hp1]
      ring
    have h2 := sum_filter_add_sum_filter_not univ (fun i => n i = 3)
      (fun c => ((colorGraph col c).degree v : ℤ))
    have h3 := sum_filter_add_sum_filter_not univ (fun i => n i = 3) (fun i => ((n i : ℤ) - 1))
    have h4 : ∑ c ∈ univ.filter (fun i => ¬ n i = 3), ((colorGraph col c).degree v : ℤ) ≤
        ∑ c ∈ univ.filter (fun i => ¬ n i = 3), ((n c : ℤ) - 1) :=
      sum_le_sum fun c _ => by have := hav c v; omega
    have h5 : ∑ c ∈ ({i | n i = 3} : Finset (Fin t)), ((n c : ℤ) - 1) = 2 * #{i | n i = 3} := by
      rw [sum_congr rfl (g := fun _ => (2 : ℤ)) (fun c hc => by
        rw [(mem_filter.1 hc).2]; norm_num)]
      simp [mul_comm]
    linarith
  have hup : ∑ c ∈ ({i | n i = 3} : Finset (Fin t)),
      (((colorGraph col c).degree x0 : ℤ) + (colorGraph col c).degree x1) ≤
      2 * #{i | n i = 3} + 2 := by
    calc _ ≤ ∑ c ∈ ({i | n i = 3} : Finset (Fin t)),
          ((2 : ℤ) + 2 * (if col s(x0, x1) = c then 1 else 0)) :=
          sum_le_sum fun c hc => hkey c (mem_filter.1 hc).2
      _ = 2 * #{i | n i = 3} + 2 * (if col s(x0, x1) ∈ ({i | n i = 3} : Finset (Fin t))
            then 1 else 0) := by
          rw [sum_add_distrib, ← mul_sum, sum_ite_eq]
          simp [mul_comm]
      _ ≤ 2 * #{i | n i = 3} + 2 := by split_ifs <;> norm_num
  rw [sum_add_distrib] at hup
  have := hlow x0
  have := hlow x1
  linarith

/-- Consequence for the Burr–Roberts order `p = r - 1`. -/
theorem not_ramseyConnected_of_obstruction {t : ℕ} (n : Fin t → ℕ) (ht : 1 ≤ t)
    (hn : ∀ i, 1 ≤ n i) (hp : 2 * t + 2 ≤ burrRoberts n - 1)
    (hs : (∑ i, (n i - 1)) - (burrRoberts n - 1 - 1) + 2 ≤ #{i | n i = 3}) :
    starConnectedRamseyNumber n < starRamseyNumber n ∧ ¬ IsRamseyConnected n := by
  have hbr := starRamseyNumber_eq_burrRoberts n ht hn
  have hmem : burrRoberts n - 1 ∈
      {p | 2 * t ≤ p ∧ ∀ col : Coloring p t, IsStronglyConnected col → ¬ AvoidsStars col n} := by
    refine ⟨by omega, fun col hsc => obstruction_no_sc_avoiding n hp ?_ col hsc⟩
    have hA : (∑ i, ((n i : ℤ) - 1)) = ((∑ i, (n i - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun i _ => by have := hn i; omega
    rw [hA]
    omega
  have hlt : starConnectedRamseyNumber n < starRamseyNumber n := by
    rw [hbr]
    exact lt_of_le_of_lt (Nat.sInf_le hmem) (by omega)
  exact ⟨hlt, fun h => by unfold IsRamseyConnected at h; omega⟩

/-! ## Counterexample families -/

/-- Case A family `(3, …, 3, m)` with `t' ≥ 2` threes and `m ≥ 4`. -/
theorem not_ramseyConnected_three_family (t' m : ℕ) (ht : 2 ≤ t') (hm : 4 ≤ m) :
    ¬ IsRamseyConnected (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin t' => 3) m) := by
  set n := Fin.snoc (α := fun _ => ℕ) (fun _ : Fin t' => 3) m with hn
  have hS : ∑ i, n i = 3 * t' + m := by
    rw [hn, Fin.sum_univ_castSucc]; simp [mul_comm]
  have hS1 : ∑ i, (n i - 1) = 2 * t' + (m - 1) := by
    rw [hn, Fin.sum_univ_castSucc]; simp [mul_comm]
  have hK : #{i | n i % 2 = 0} ≤ 1 := by
    rw [hn, card_filter, Fin.sum_univ_castSucc]; simp; split_ifs <;> omega
  have h3 : #{i | n i = 3} = t' := by
    rw [hn, card_filter, Fin.sum_univ_castSucc]; simp; omega
  have hBR : burrRoberts n = 2 * t' + m + 1 := by
    unfold burrRoberts; rw [hS]; split_ifs with h <;> omega
  have hpos : ∀ i, 1 ≤ n i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hn]; omega
  exact (not_ramseyConnected_of_obstruction n (by omega) hpos (by rw [hBR]; omega)
    (by rw [hS1, h3, hBR]; omega)).2

/-- Case B family `(3, …, 3, 4, 4)` with `t' ≥ 3` threes. -/
theorem not_ramseyConnected_caseB_family (t' : ℕ) (ht : 3 ≤ t') :
    ¬ IsRamseyConnected (Fin.snoc (α := fun _ => ℕ)
      (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin t' => 3) 4) 4) := by
  set n := Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin t' => 3) 4) 4
    with hn
  have hS : ∑ i, n i = 3 * t' + 8 := by
    rw [hn, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [mul_comm]
  have hS1 : ∑ i, (n i - 1) = 2 * t' + 6 := by
    rw [hn, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [mul_comm]
  have hK : #{i | n i % 2 = 0} = 2 := by
    rw [hn, card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp
  have h3 : #{i | n i = 3} = t' := by
    rw [hn, card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp
  have hBR : burrRoberts n = 2 * t' + 7 := by
    unfold burrRoberts; rw [hS, hK]; simp; omega
  have hpos : ∀ i, 1 ≤ n i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hn]
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [hn]
  exact (not_ramseyConnected_of_obstruction n (by omega) hpos (by rw [hBR]; omega)
    (by rw [hS1, h3, hBR]; omega)).2

/-- `(K_{1,3}, K_{1,3}, K_{1,m})` is not Ramsey-connected for every `m ≥ 4`. -/
theorem not_ramseyConnected_33m (m : ℕ) (hm : 4 ≤ m) : ¬ IsRamseyConnected ![3, 3, m] := by
  have h : (![3, 3, m] : Fin 3 → ℕ) = Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 2 => 3) m := by
    funext i; fin_cases i <;> rfl
  rw [h]
  exact not_ramseyConnected_three_family 2 m le_rfl hm

/-- `(K_{1,3}, K_{1,3}, K_{1,3}, K_{1,4}, K_{1,4})` is not Ramsey-connected. -/
theorem not_ramseyConnected_33344 : ¬ IsRamseyConnected ![3, 3, 3, 4, 4] := by
  have h : (![3, 3, 3, 4, 4] : Fin 5 → ℕ) = Fin.snoc (α := fun _ => ℕ)
      (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 3 => 3) 4) 4 := by
    funext i; fin_cases i <;> rfl
  rw [h]
  exact not_ramseyConnected_caseB_family 3 le_rfl

/-- **Conjecture 4.1 is false.** -/
theorem conjecture_4_1_false :
    ¬ (∀ t ≥ 2, ∀ n : Fin t → ℕ, (∀ i, 3 ≤ n i) → IsRamseyConnected n) := by
  intro h
  exact not_ramseyConnected_33m 4 le_rfl (h 3 (by norm_num) _ (by decide))

/-- For every `t ≥ 3` there is a counterexample with `t` colours. -/
theorem forall_t_ge_three_exists_counterexample (t : ℕ) (ht : 3 ≤ t) :
    ∃ n : Fin t → ℕ, (∀ i, 3 ≤ n i) ∧ ¬ IsRamseyConnected n := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  refine ⟨Fin.snoc (α := fun _ => ℕ) (fun _ : Fin t' => 3) 4, fun i => ?_,
    not_ramseyConnected_three_family t' 4 (by omega) le_rfl⟩
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-! ## Exact values for `(3, 3, 4)` -/

theorem burrRoberts_334 : burrRoberts ![3, 3, 4] = 9 := by decide

theorem r_334_eq_nine : starRamseyNumber ![3, 3, 4] = 9 := by
  rw [starRamseyNumber_eq_burrRoberts _ (by norm_num) (by decide), burrRoberts_334]

/-- A connected graph criterion: every non-root vertex has a neighbour of smaller rank. -/
theorem connected_of_parent {V : Type*} (G : SimpleGraph V) (r : V) (par : V → V) (rk : V → ℕ)
    (h : ∀ v, v ≠ r → G.Adj v (par v) ∧ rk (par v) < rk v) : G.Connected := by
  have key : ∀ k, ∀ v, rk v = k → G.Reachable v r := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hk
      by_cases hvr : v = r
      · subst hvr; rfl
      · obtain ⟨hadj, hlt⟩ := h v hvr
        exact hadj.reachable.trans (ih _ (hk ▸ hlt) _ rfl)
  have : Nonempty V := ⟨r⟩
  exact ⟨fun u w => (key _ u rfl).trans (key _ w rfl).symm⟩

theorem induce_connected_of_parent {V : Type*} (G : SimpleGraph V) (S : Set V) (r : V)
    (hr : r ∈ S) (par : V → V) (rk : V → ℕ)
    (h : ∀ v, v ∈ S → v ≠ r → par v ∈ S ∧ G.Adj v (par v) ∧ rk (par v) < rk v) :
    (G.induce S).Connected := by
  have key : ∀ k, ∀ v (hv : v ∈ S), rk v = k → (G.induce S).Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv hk
      by_cases hvr : v = r
      · subst hvr; rfl
      · obtain ⟨hpS, hadj, hlt⟩ := h v hv hvr
        exact (Adj.reachable (show (G.induce S).Adj ⟨v, hv⟩ ⟨par v, hpS⟩ from hadj)).trans
          (ih _ (hk ▸ hlt) _ hpS rfl)
  have : Nonempty S := ⟨⟨r, hr⟩⟩
  exact ⟨fun u w => (key _ u.1 u.2 rfl).trans (key _ w.1 w.2 rfl).symm⟩

/-- Colour table of `K_6`: three Walecki Hamiltonian paths. -/
def tbl6 : Fin 6 → Fin 6 → Fin 3 :=
  ![![0, 0, 1, 1, 2, 2], ![0, 0, 1, 2, 2, 0], ![1, 1, 0, 2, 0, 0], ![1, 2, 2, 0, 0, 1],
    ![2, 2, 0, 0, 0, 1], ![2, 0, 0, 1, 1, 0]]

def w6 : Coloring 6 3 := Sym2.lift ⟨fun u v => tbl6 u v, by decide⟩

def par6 : Fin 3 → Fin 6 → Fin 6 :=
  ![![0, 0, 5, 4, 2, 1], ![0, 2, 0, 0, 5, 3], ![0, 4, 3, 1, 0, 0]]

def rk6 : Fin 3 → Fin 6 → ℕ :=
  ![![0, 1, 3, 5, 4, 2], ![0, 2, 1, 1, 3, 2], ![0, 2, 4, 3, 1, 1]]

/-- Colour table of `K_7`: colours 0 and 1 are Hamiltonian cycles, colour 2 has degree ≤ 3. -/
def tbl7 : Fin 7 → Fin 7 → Fin 3 :=
  ![![0, 0, 1, 2, 2, 1, 0], ![0, 0, 0, 2, 1, 2, 1], ![1, 0, 0, 0, 1, 2, 2],
    ![2, 2, 0, 0, 0, 1, 1], ![2, 1, 1, 0, 0, 0, 2], ![1, 2, 2, 1, 0, 0, 0],
    ![0, 1, 2, 1, 2, 0, 0]]

def w7 : Coloring 7 3 := Sym2.lift ⟨fun u v => tbl7 u v, by decide⟩

/-- Spanning trees of the colour classes of `w7`, rooted at `1`; vertex `0` is a leaf. -/
def par7 : Fin 3 → Fin 7 → Fin 7 :=
  ![![1, 1, 1, 2, 3, 4, 5], ![2, 1, 4, 6, 1, 3, 1], ![3, 1, 5, 1, 6, 1, 2]]

def rk7 : Fin 3 → Fin 7 → ℕ :=
  ![![1, 0, 1, 2, 3, 4, 5], ![3, 0, 2, 2, 1, 3, 1], ![2, 0, 2, 1, 4, 1, 3]]

/-- Removal sequence of `w7` (`7 - 2·3 = 1` vertex): vertex `0`. -/
def x7 : Fin (7 - 2 * 3) ↪ Fin 7 :=
  ⟨fun _ => 0, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩

def x6 : Fin (6 - 2 * 3) ↪ Fin 6 :=
  ⟨fun _ => 0, fun a _ _ => absurd a.isLt (by omega)⟩

theorem w6_avoids : AvoidsStars w6 ![3, 3, 4] := by
  intro c v
  rw [degree_eq_card_filter]
  revert c v
  decide

theorem w7_avoids : AvoidsStars w7 ![3, 3, 4] := by
  intro c v
  rw [degree_eq_card_filter]
  revert c v
  decide

theorem w6_stronglyConnected : IsStronglyConnected w6 := by
  have htree : ∀ c : Fin 3, ∀ v : Fin 6, v ≠ 0 →
      (colorGraph w6 c).Adj v (par6 c v) ∧ rk6 c (par6 c v) < rk6 c v := by decide
  refine ⟨fun c => connected_of_parent _ 0 (par6 c) (rk6 c) (htree c), x6, fun ℓ hℓ c => ?_⟩
  have hS : {v | ∀ j : Fin (6 - 2 * 3), j.val < ℓ → v ≠ x6 j} = Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro j
    exact absurd j.isLt (by omega)
  rw [hS]
  exact induce_connected_of_parent _ _ 0 (Set.mem_univ _) (par6 c) (rk6 c)
    (fun v _ hv => ⟨Set.mem_univ _, htree c v hv⟩)

theorem w7_stronglyConnected : IsStronglyConnected w7 := by
  have htree : ∀ c : Fin 3, ∀ v : Fin 7, v ≠ 1 →
      (colorGraph w7 c).Adj v (par7 c v) ∧ rk7 c (par7 c v) < rk7 c v := by decide
  have hleaf : ∀ c : Fin 3, ∀ v : Fin 7, par7 c v ≠ 0 := by decide
  refine ⟨fun c => connected_of_parent _ 1 (par7 c) (rk7 c) (htree c), x7, fun ℓ _ c => ?_⟩
  apply induce_connected_of_parent _ _ 1 ?_ (par7 c) (rk7 c)
  · intro v _ hv
    refine ⟨?_, htree c v hv⟩
    intro j _
    exact hleaf c v
  · intro j _
    exact (by decide : (1 : Fin 7) ≠ 0)

/-- `rc(K_{1,3}, K_{1,3}, K_{1,4}) = 8`. -/
theorem rc_334_eq_eight : starConnectedRamseyNumber ![3, 3, 4] = 8 := by
  have hmem : 8 ∈ {p | 2 * 3 ≤ p ∧ ∀ col : Coloring p 3, IsStronglyConnected col →
      ¬ AvoidsStars col ![3, 3, 4]} := by
    refine ⟨by norm_num, fun col hsc => obstruction_no_sc_avoiding _ (by norm_num) ?_ col hsc⟩
    rw [show (#{i | (![3, 3, 4] : Fin 3 → ℕ) i = 3} : ℕ) = 2 by decide]
    simp [Fin.sum_univ_three]
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro p ⟨hp6, hp⟩
  by_contra hlt
  push Not at hlt
  interval_cases p
  · exact hp w6 w6_stronglyConnected w6_avoids
  · exact hp w7 w7_stronglyConnected w7_avoids

/-- The minimal counterexample: `rc(3,3,4) = 8 < 9 = r(3,3,4)`. -/
theorem rc_334_lt_r_334 :
    starConnectedRamseyNumber ![3, 3, 4] < starRamseyNumber ![3, 3, 4] := by
  rw [rc_334_eq_eight, r_334_eq_nine]
  norm_num

end BuddenConnectedRamseyStars
