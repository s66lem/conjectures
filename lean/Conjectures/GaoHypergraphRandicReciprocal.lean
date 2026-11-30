import Mathlib

/-!
# Gao's Conjecture 5.1(2) on `R + RR` of uniform hypergraphs is false

W. Gao, *On the Sum of the Randić Index and the Reciprocal Randić Index of Uniform Hypergraphs*,
Discrete Math. Lett. 17 (2026) 7–14, doi:10.47443/dml.2025.164.

For a `k`-uniform hypergraph `H` with `P_e = ∏_{v ∈ e} d_H(v)`, Gao's eq. (1)–(2) give
`(R + RR)(H) = ∑_{e ∈ E(H)} (√P_e + 1/√P_e)` (`UniformHypergraph.randicSum`).

Conjecture 5.1(2): if `C(n,k) < m < C(n+1,k)`, a connected `k`-uniform hypergraph with `m` edges
maximising `R + RR` has `n + 1` vertices and satisfies `|d(v₁) - d(v₂)| ≤ 1`.

Results.
* `gao_conjecture_5_1_part2_false_paw`: `k = 2`, `m = 4`, `n = 3`. The paw has value
  `5/2 + 14/√6 + 4/√3 > 21/2`, while every almost-regular graph on four vertices with four edges
  has value `10`.
* `gao_conjecture_5_1_part2_false_all_k_n`: for every `k ≥ 2` and `n ≥ k + 1`, `G* = K_n^(k)` plus
  the edge `{0, …, k-2, n}` is connected, has `C(n,k) + 1` edges, is not almost regular, and beats
  every almost-regular `k`-uniform hypergraph on `n + 1` vertices with `C(n,k) + 1` edges.
* `no_maximizer_satisfies_part2`, `conjecture51Part2_implies_no_maximizer`: no maximiser satisfies
  the conclusion of Part (2); so Part (2) can only hold vacuously. (A maximiser exists because there
  are finitely many isomorphism classes; this finiteness argument is not formalised.)

Proof outline (`PROOF.md` in the result package). Almost regularity and the degree sum
`k (C(n,k)+1)` pin all degrees to an interval of length one. For `k ≥ 3` each `√P_e` is bounded
by `(√u)^k` (`randicSum_le_of_deg_bounds`); for `k = 2` the AM–GM bound
`√(ab) + 1/√(ab) ≤ (a + 1/a + b + 1/b)/2` is used (`randicSum_le_two`). For `G*` the bound
`s ∏ (s + δ_v) ≥ s^{|e|+1} + s^{|e|} ∑ δ_v` with `s = √D`, `D = C(n-1,k-1)`, gives `Gstar_lower`.
The cases `k = 2`, `n = k + 1`, `(k,n) ∈ {(3,5), (4,6)}` and `C(n-1,k-1) ≥ n + k + 1` are
closed separately.
-/

namespace GaoHypergraphRandicReciprocal

open Finset

/-- A `k`-uniform hypergraph on `V`: a finite set of `k`-element vertex sets. -/
structure UniformHypergraph (V : Type*) (k : ℕ) where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = k

namespace UniformHypergraph

variable {V : Type*} [DecidableEq V] {k : ℕ}

omit [DecidableEq V] in
theorem ext_edges {H H' : UniformHypergraph V k} (h : H.edges = H'.edges) : H = H' := by
  cases H; cases H'; cases h; rfl

/-- Vertex degree `d_H(v)`. -/
def deg (H : UniformHypergraph V k) (v : V) : ℕ := (H.edges.filter (fun e => v ∈ e)).card

/-- `P_e = ∏_{v ∈ e} d_H(v)`. -/
def edgeProd (H : UniformHypergraph V k) (e : Finset V) : ℕ := ∏ v ∈ e, H.deg v

/-- The primal graph: distinct vertices are adjacent when some edge contains both. -/
def primal (H : UniformHypergraph V k) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ ⟨h, e, he, hu, hv⟩ => ⟨h.symm, e, he, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connectedness of `H` is connectedness of its primal graph. -/
def Connected (H : UniformHypergraph V k) : Prop := H.primal.Connected

/-- `|d(v₁) - d(v₂)| ≤ 1` for all vertices. -/
def AlmostRegular (H : UniformHypergraph V k) : Prop := ∀ u v : V, H.deg u ≤ H.deg v + 1

/-- `(R + RR)(H) = ∑_e (√P_e + 1/√P_e)` (Gao, eq. (1)–(2)). -/
noncomputable def randicSum (H : UniformHypergraph V k) : ℝ :=
  ∑ e ∈ H.edges, (Real.sqrt (H.edgeProd e : ℝ) + (Real.sqrt (H.edgeProd e : ℝ))⁻¹)

omit [DecidableEq V] in
theorem primal_adj (H : UniformHypergraph V k) {u v : V} :
    H.primal.Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e := Iff.rfl

theorem sqrt_edgeProd (H : UniformHypergraph V k) (e : Finset V) :
    Real.sqrt (H.edgeProd e : ℝ) = ∏ v ∈ e, Real.sqrt (H.deg v : ℝ) := by
  rw [edgeProd, Nat.cast_prod]
  exact Real.sqrt_prod e (fun _ _ => Nat.cast_nonneg _)

theorem randicSum_eq (H : UniformHypergraph V k) : H.randicSum = ∑ e ∈ H.edges,
    ((∏ v ∈ e, Real.sqrt (H.deg v : ℝ)) + (∏ v ∈ e, Real.sqrt (H.deg v : ℝ))⁻¹) := by
  unfold randicSum
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [sqrt_edgeProd]

/-- Double counting of vertex–edge incidences. -/
theorem sum_filter_card_mul [Fintype V] (E : Finset (Finset V)) (g : V → ℝ) :
    ∑ e ∈ E, ∑ v ∈ e, g v = ∑ v, ((E.filter (fun e => v ∈ e)).card : ℝ) * g v := by
  have h1 : ∀ e : Finset V, ∑ v ∈ e, g v = ∑ v, if v ∈ e then g v else 0 := by
    intro e
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem sum_edges_sum [Fintype V] (H : UniformHypergraph V k) (g : V → ℝ) :
    ∑ e ∈ H.edges, ∑ v ∈ e, g v = ∑ v, (H.deg v : ℝ) * g v :=
  sum_filter_card_mul H.edges g

theorem sum_deg [Fintype V] (H : UniformHypergraph V k) :
    ∑ v, H.deg v = H.edges.card * k := by
  have h := H.sum_edges_sum (fun _ => (1 : ℝ))
  have h2 : ∑ e ∈ H.edges, ∑ _v ∈ e, (1 : ℝ) = H.edges.card * k := by
    have hc : ∀ e ∈ H.edges, ∑ _v ∈ e, (1 : ℝ) = k := by
      intro e he
      rw [Finset.sum_const, H.uniform e he, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  simp only [mul_one] at h
  have h3 : ((∑ v, H.deg v : ℕ) : ℝ) = ((H.edges.card * k : ℕ) : ℝ) := by
    push_cast
    rw [← h]
    exact h2
  exact_mod_cast h3

/-- An almost-regular hypergraph has every degree within one of the average. -/
theorem deg_bounds [Fintype V] (H : UniformHypergraph V k) (hr : H.AlmostRegular) (v : V) :
    Fintype.card V * H.deg v < (∑ w, H.deg w) + Fintype.card V ∧
      ∑ w, H.deg w < Fintype.card V * (H.deg v + 1) := by
  constructor
  · have h : ∑ _w : V, H.deg v < ∑ w : V, (H.deg w + 1) :=
      Finset.sum_lt_sum (fun w _ => hr v w) ⟨v, Finset.mem_univ _, Nat.lt_succ_self _⟩
    simpa only [Finset.sum_const, Finset.sum_add_distrib, Finset.card_univ, smul_eq_mul,
      mul_one] using h
  · have h : ∑ w : V, H.deg w < ∑ _w : V, (H.deg v + 1) :=
      Finset.sum_lt_sum (fun w _ => hr w v) ⟨v, Finset.mem_univ _, Nat.lt_succ_self _⟩
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using h

theorem prod_sqrt_le (H : UniformHypergraph V k) (e : Finset V) (b : ℝ)
    (h : ∀ v ∈ e, Real.sqrt (H.deg v : ℝ) ≤ b) :
    ∏ v ∈ e, Real.sqrt (H.deg v : ℝ) ≤ b ^ e.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) h

theorem le_prod_sqrt (H : UniformHypergraph V k) (e : Finset V) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ v ∈ e, a ≤ Real.sqrt (H.deg v : ℝ)) :
    a ^ e.card ≤ ∏ v ∈ e, Real.sqrt (H.deg v : ℝ) := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => ha) h

/-- Lemma 1, product form: if `a ≤ √d(v) ≤ b` for all `v`, then
`(R + RR)(H) ≤ |E| (b^k + a^{-k})`. -/
theorem randicSum_le_of_bounds (H : UniformHypergraph V k) (a b : ℝ) (ha : 0 < a)
    (h : ∀ v, a ≤ Real.sqrt (H.deg v : ℝ) ∧ Real.sqrt (H.deg v : ℝ) ≤ b) :
    H.randicSum ≤ H.edges.card * (b ^ k + (a ^ k)⁻¹) := by
  rw [randicSum_eq, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun e he => ?_)
  have h1 := H.prod_sqrt_le e b (fun v _ => (h v).2)
  have h2 := H.le_prod_sqrt e a ha.le (fun v _ => (h v).1)
  rw [H.uniform e he] at h1 h2
  have h3 := inv_anti₀ (pow_pos ha k) h2
  linarith

/-- Lemma 1 with integer degree bounds `a ≤ d(v) ≤ b`. -/
theorem randicSum_le_of_deg_bounds (H : UniformHypergraph V k) (a b : ℕ) (ha : 1 ≤ a)
    (h : ∀ v, a ≤ H.deg v ∧ H.deg v ≤ b) :
    H.randicSum ≤ H.edges.card * (Real.sqrt (b : ℝ) ^ k + (Real.sqrt (a : ℝ) ^ k)⁻¹) := by
  refine H.randicSum_le_of_bounds _ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (fun v => ⟨?_, ?_⟩)
  · exact Real.sqrt_le_sqrt (by exact_mod_cast (h v).1)
  · exact Real.sqrt_le_sqrt (by exact_mod_cast (h v).2)

/-- Lemma 1, AM–GM form for graphs: `(R + RR)(H) ≤ ∑_v (d(v)^2 + 1) / 2`. -/
theorem randicSum_le_two [Fintype V] (H : UniformHypergraph V 2) (h1 : ∀ v, 1 ≤ H.deg v) :
    H.randicSum ≤ (∑ v, ((H.deg v : ℝ) ^ 2 + 1)) / 2 := by
  have key : ∀ e ∈ H.edges, (∏ v ∈ e, Real.sqrt (H.deg v : ℝ)) +
      (∏ v ∈ e, Real.sqrt (H.deg v : ℝ))⁻¹ ≤
      (∑ v ∈ e, ((H.deg v : ℝ) + (H.deg v : ℝ)⁻¹)) / 2 := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (H.uniform e he)
    rw [Finset.prod_pair hab, Finset.sum_pair hab]
    have hx := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (H.deg a))
    have hy := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (H.deg b))
    generalize Real.sqrt (H.deg a : ℝ) = x at hx ⊢
    generalize Real.sqrt (H.deg b : ℝ) = y at hy ⊢
    rw [← hx, ← hy, mul_inv, ← inv_pow, ← inv_pow]
    nlinarith [sq_nonneg (x - y), sq_nonneg (x⁻¹ - y⁻¹)]
  have hsum : ∑ e ∈ H.edges, (∑ v ∈ e, ((H.deg v : ℝ) + (H.deg v : ℝ)⁻¹)) / 2 =
      (∑ v, ((H.deg v : ℝ) ^ 2 + 1)) / 2 := by
    rw [← Finset.sum_div, H.sum_edges_sum]
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hne : (H.deg v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h1 v)).ne'
    rw [mul_add, mul_inv_cancel₀ hne]
    ring
  rw [randicSum_eq]
  exact (Finset.sum_le_sum key).trans hsum.le

end UniformHypergraph

open UniformHypergraph

/-! ### Binomial facts -/

theorem two_le_choose {m j : ℕ} (h1 : 1 ≤ j) (h2 : j < m) : 2 ≤ m.choose j := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have := Nat.choose_pos (show j ≤ m by omega)
  have := Nat.choose_pos (show j + 1 ≤ m by omega)
  omega

/-- `k C(n,k) = n C(n-1,k-1)`. -/
theorem choose_identity {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    k * n.choose k = n * (n - 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', k = j' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_one_mul_choose_eq]
  ring

theorem choose_step {m j : ℕ} (hj : 1 ≤ j) (h : j ≤ m + 1) :
    m.choose j + 1 ≤ (m + 1).choose j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have := Nat.choose_pos (show i ≤ m by omega)
  omega

/-- `C(m, j) ≥ m + j + 3` for `2 ≤ j`, `m ≥ j + 2`, except `(j,m) ∈ {(2,4), (3,5)}`. -/
theorem regime_one {j m : ℕ} (hj : 2 ≤ j) (hm : j + 2 ≤ m) (h2 : ¬ (j = 2 ∧ m = 4))
    (h3 : ¬ (j = 3 ∧ m = 5)) : m + j + 3 ≤ m.choose j := by
  have hbase : ∀ m0, j ≤ m0 → m0 + j + 3 ≤ m0.choose j → ∀ m, m0 ≤ m → m + j + 3 ≤ m.choose j := by
    intro m0 hjm hb m hm0
    induction m, hm0 using Nat.le_induction with
    | base => exact hb
    | succ m hm ih =>
      have := choose_step (m := m) (j := j) (by omega) (by omega)
      omega
  rcases (show j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | hj4
  · exact hbase 5 (by omega) (by decide) m (by omega)
  · exact hbase 6 (by omega) (by decide) m (by omega)
  · refine hbase (j + 2) (by omega) ?_ m hm
    rw [Nat.choose_symm_add, Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
    have e : j + 2 - 1 = j + 1 := by omega
    rw [e]
    nlinarith


/-! ### The hypergraph `G*` -/

/-- The vertices `0, …, n - 1` of `Fin (n + 1)`, which carry `K_n^(k)`. -/
def base (n : ℕ) : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)

/-- The vertices `0, …, k - 2`. -/
def xs (k n : ℕ) : Finset (Fin (n + 1)) := Finset.univ.filter (fun v => v.val < k - 1)

/-- The extra edge `{0, …, k - 2, n}`. -/
def extraEdge (k n : ℕ) : Finset (Fin (n + 1)) := insert (Fin.last n) (xs k n)

/-- The edges of `K_n^(k)` on `0, …, n - 1`. -/
def completeEdges (k n : ℕ) : Finset (Finset (Fin (n + 1))) := (base n).powersetCard k

/-- `G* = K_n^(k) + {0, …, k - 2, n}`. The filter only makes the definition total; for
`1 ≤ k ≤ n + 1` it removes nothing (`Gstar_edges`). -/
def Gstar (k n : ℕ) : UniformHypergraph (Fin (n + 1)) k where
  edges := (insert (extraEdge k n) (completeEdges k n)).filter (fun e => e.card = k)
  uniform := fun _ he => (Finset.mem_filter.mp he).2

theorem mem_base {n : ℕ} {v : Fin (n + 1)} : v ∈ base n ↔ v ≠ Fin.last n := by
  simp [base]

theorem card_base (n : ℕ) : (base n).card = n := by
  simp [base, Finset.card_erase_of_mem]

theorem last_notMem_base (n : ℕ) : Fin.last n ∉ base n := by
  simp [base]

theorem mem_xs {k n : ℕ} {v : Fin (n + 1)} : v ∈ xs k n ↔ v.val < k - 1 := by
  simp [xs]

theorem card_xs {k n : ℕ} (h : k ≤ n + 2) : (xs k n).card = k - 1 := by
  rw [xs, Fin.card_filter_val_lt]
  omega

theorem last_notMem_xs {k n : ℕ} (h : k ≤ n + 1) : Fin.last n ∉ xs k n := by
  rw [mem_xs, Fin.val_last]
  omega

theorem xs_subset_base {k n : ℕ} (h : k ≤ n + 1) : xs k n ⊆ base n := by
  intro v hv
  rw [mem_base]
  rintro rfl
  exact last_notMem_xs h hv

theorem card_extraEdge {k n : ℕ} (hk : 1 ≤ k) (h : k ≤ n + 1) : (extraEdge k n).card = k := by
  rw [extraEdge, Finset.card_insert_of_notMem (last_notMem_xs h), card_xs (by omega)]
  omega

theorem extraEdge_notMem {k n : ℕ} : extraEdge k n ∉ completeEdges k n := by
  intro h
  rw [completeEdges, Finset.mem_powersetCard] at h
  exact last_notMem_base n (h.1 (Finset.mem_insert_self _ _))

theorem Gstar_edges {k n : ℕ} (hk : 1 ≤ k) (h : k ≤ n + 1) :
    (Gstar k n).edges = insert (extraEdge k n) (completeEdges k n) := by
  show Finset.filter (fun e => e.card = k) (insert (extraEdge k n) (completeEdges k n)) = _
  refine Finset.filter_true_of_mem (fun e he => ?_)
  rcases Finset.mem_insert.mp he with rfl | he
  · exact card_extraEdge hk h
  · exact (Finset.mem_powersetCard.mp he).2

theorem card_filter_mem_powersetCard {α : Type*} [DecidableEq α] (B : Finset α) {v : α}
    (hv : v ∈ B) {k : ℕ} (hk : 1 ≤ k) :
    ((B.powersetCard k).filter (fun e => v ∈ e)).card = (B.card - 1).choose (k - 1) := by
  rw [← Finset.card_erase_of_mem hv, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun e => e.erase v) (fun e => insert v e) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at he
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset_erase v he.1.1, by rw [Finset.card_erase_of_mem he.2, he.1.2]⟩
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at he
    have hve : v ∉ e := fun h => Finset.notMem_erase v B (he.1 h)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hv (he.1.trans (Finset.erase_subset v B)), ?_⟩,
      Finset.mem_insert_self v e⟩
    rw [Finset.card_insert_of_notMem hve, he.2]
    omega
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he
    exact Finset.insert_erase he.2
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at he
    exact Finset.erase_insert (fun h => Finset.notMem_erase v B (he.1 h))

theorem deg_complete {k n : ℕ} (hk : 1 ≤ k) {v : Fin (n + 1)} (hv : v ∈ base n) :
    ((completeEdges k n).filter (fun e => v ∈ e)).card = (n - 1).choose (k - 1) := by
  rw [completeEdges, card_filter_mem_powersetCard _ hv hk, card_base]

theorem deg_complete_last {k n : ℕ} :
    ((completeEdges k n).filter (fun e => Fin.last n ∈ e)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hl
  exact last_notMem_base n ((Finset.mem_powersetCard.mp he).1 hl)

theorem Gstar_deg_base {k n : ℕ} (hk : 1 ≤ k) (h : k ≤ n + 1) {v : Fin (n + 1)}
    (hv : v ∈ base n) :
    (Gstar k n).deg v = (n - 1).choose (k - 1) + if v ∈ xs k n then 1 else 0 := by
  have hvl : v ≠ Fin.last n := mem_base.mp hv
  unfold UniformHypergraph.deg
  rw [Gstar_edges hk h, Finset.filter_insert]
  have hmem : v ∈ extraEdge k n ↔ v ∈ xs k n := by
    rw [extraEdge, Finset.mem_insert]
    simp [hvl]
  by_cases hx : v ∈ xs k n
  · rw [if_pos (hmem.mpr hx), if_pos hx, Finset.card_insert_of_notMem, deg_complete hk hv]
    intro hc
    exact extraEdge_notMem (Finset.mem_filter.mp hc).1
  · rw [if_neg (fun h' => hx (hmem.mp h')), if_neg hx, deg_complete hk hv, add_zero]

theorem Gstar_deg_last {k n : ℕ} (hk : 1 ≤ k) (h : k ≤ n + 1) :
    (Gstar k n).deg (Fin.last n) = 1 := by
  unfold UniformHypergraph.deg
  rw [Gstar_edges hk h, Finset.filter_insert,
    if_pos (show Fin.last n ∈ extraEdge k n from Finset.mem_insert_self _ _),
    Finset.card_insert_of_notMem, deg_complete_last]
  intro hc
  exact extraEdge_notMem (Finset.mem_filter.mp hc).1

theorem Gstar_card {k n : ℕ} (hk : 1 ≤ k) (h : k ≤ n + 1) :
    (Gstar k n).edges.card = n.choose k + 1 := by
  rw [Gstar_edges hk h, Finset.card_insert_of_notMem extraEdge_notMem, completeEdges,
    Finset.card_powersetCard, card_base]

theorem Gstar_card_bounds {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    n.choose k < (Gstar k n).edges.card ∧ (Gstar k n).edges.card < (n + 1).choose k := by
  rw [Gstar_card (by omega) (by omega)]
  refine ⟨Nat.lt_succ_self _, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ']
  have := two_le_choose (m := n) (j := j) (by omega) (by omega)
  omega

theorem Gstar_connected {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) : (Gstar k n).Connected := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n + 1 := by omega
  let z : Fin (n + 1) := ⟨0, by omega⟩
  have hzx : z ∈ xs k n := by
    rw [mem_xs]
    show 0 < k - 1
    omega
  have hzb : z ∈ base n := xs_subset_base hkn hzx
  unfold UniformHypergraph.Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨z, fun w => ?_⟩
  by_cases hw : w = z
  · subst hw
    exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    rw [primal_adj]
    refine ⟨Ne.symm hw, ?_⟩
    rw [Gstar_edges hk1 hkn]
    by_cases hl : w = Fin.last n
    · refine ⟨extraEdge k n, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hzx, ?_⟩
      rw [hl]
      exact Finset.mem_insert_self _ _
    · have hwb : w ∈ base n := mem_base.mpr hl
      have hsub : ({z, w} : Finset (Fin (n + 1))) ⊆ base n := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hzb
        · exact hwb
      obtain ⟨e, he1, he2, he3⟩ := Finset.exists_subsuperset_card_eq hsub
        (Finset.card_le_two.trans hk) (by rw [card_base]; exact hn)
      exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_powersetCard.mpr ⟨he2, he3⟩),
        he1 (Finset.mem_insert_self _ _),
        he1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem Gstar_not_almostRegular {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    ¬ (Gstar k n).AlmostRegular := by
  intro h
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n + 1 := by omega
  let z : Fin (n + 1) := ⟨0, by omega⟩
  have hzx : z ∈ xs k n := by
    rw [mem_xs]
    show 0 < k - 1
    omega
  have h1 := h z (Fin.last n)
  rw [Gstar_deg_base hk1 hkn (xs_subset_base hkn hzx), if_pos hzx,
    Gstar_deg_last hk1 hkn] at h1
  have := two_le_choose (m := n - 1) (j := k - 1) (by omega) (by omega)
  omega

/-! ### Lemma 2: lower bound for `G*` -/

theorem prod_add_lower {ι : Type*} [DecidableEq ι] (s : ℝ) (hs : 0 ≤ s) (δ : ι → ℝ)
    (hδ : ∀ i, 0 ≤ δ i) (e : Finset ι) :
    s ^ (e.card + 1) + s ^ e.card * ∑ i ∈ e, δ i ≤ s * ∏ i ∈ e, (s + δ i) := by
  induction e using Finset.induction_on with
  | empty => simp
  | @insert a e ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hS : 0 ≤ ∑ i ∈ e, δ i := Finset.sum_nonneg (fun i _ => hδ i)
    have hc : 0 ≤ s ^ e.card := pow_nonneg hs _
    have h1 := mul_le_mul_of_nonneg_left ih (add_nonneg hs (hδ a))
    have e1 : s ^ (e.card + 1 + 1) = s ^ e.card * s * s := by ring
    have e2 : s ^ (e.card + 1) = s ^ e.card * s := by ring
    rw [e1, e2]
    rw [e2] at h1
    nlinarith [mul_nonneg (mul_nonneg (hδ a) hc) hS]

/-- The lower bound for `√D · (R + RR)(G*)`, `D = C(n-1,k-1)`, `s = √D`, `t = √(D+1)`. -/
noncomputable def lbExpr (k M D : ℕ) (s t : ℝ) : ℝ :=
  M * s ^ (k + 1) + s ^ k * ((t - s) * ((D : ℝ) * ((k - 1 : ℕ) : ℝ))) +
    s * (t ^ (k - 1) + M * (t ^ k)⁻¹ + (t ^ (k - 1))⁻¹)

/-- Lemma 2: `s · (R + RR)(G*) ≥ C(n,k) s^{k+1} + (k-1) D s^k (t - s) + s (t^{k-1} + C(n,k) t^{-k}
+ t^{1-k})`. -/
theorem Gstar_lower {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (D : ℕ)
    (hD : D = (n - 1).choose (k - 1)) (s t : ℝ) (hs : s = Real.sqrt D)
    (ht : t = Real.sqrt ((D : ℝ) + 1)) :
    lbExpr k (n.choose k) D s t ≤ s * (Gstar k n).randicSum := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n + 1 := by omega
  have hD1 : 1 ≤ D := hD ▸ Nat.choose_pos (by omega)
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr (by linarith)
  have hst : s ≤ t := by rw [hs, ht]; exact Real.sqrt_le_sqrt (by linarith)
  have ht0 : 0 < t := by linarith
  set δ : Fin (n + 1) → ℝ := fun v => if v ∈ xs k n then t - s else 0 with hδ
  have hδ0 : ∀ v, 0 ≤ δ v := by
    intro v
    simp only [hδ]
    split_ifs <;> linarith
  have hsd : ∀ v ∈ base n, Real.sqrt ((Gstar k n).deg v : ℝ) = s + δ v := by
    intro v hv
    rw [Gstar_deg_base hk1 hkn hv, ← hD]
    simp only [hδ]
    split_ifs <;> simp [hs, ht]
  have hcomp : ∀ e ∈ completeEdges k n,
      ∏ v ∈ e, Real.sqrt ((Gstar k n).deg v : ℝ) = ∏ v ∈ e, (s + δ v) := by
    intro e he
    have hsub := (Finset.mem_powersetCard.mp he).1
    exact Finset.prod_congr rfl (fun v hv => hsd v (hsub hv))
  have hcard : ∀ e ∈ completeEdges k n, e.card = k :=
    fun e he => (Finset.mem_powersetCard.mp he).2
  have hRR : ∀ e ∈ completeEdges k n, s ^ (k + 1) + s ^ k * ∑ v ∈ e, δ v ≤
      s * ∏ v ∈ e, Real.sqrt ((Gstar k n).deg v : ℝ) := by
    intro e he
    rw [hcomp e he, ← hcard e he]
    exact prod_add_lower s hs0.le δ hδ0 e
  have hR : ∀ e ∈ completeEdges k n,
      (t ^ k)⁻¹ ≤ (∏ v ∈ e, Real.sqrt ((Gstar k n).deg v : ℝ))⁻¹ := by
    intro e he
    have hpos : 0 < ∏ v ∈ e, Real.sqrt ((Gstar k n).deg v : ℝ) := by
      rw [hcomp e he]
      exact Finset.prod_pos (fun v _ => by linarith [hδ0 v])
    apply inv_anti₀ hpos
    rw [hcomp e he, ← hcard e he, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun v _ => by linarith [hδ0 v]) (fun v _ => ?_)
    simp only [hδ]
    split_ifs <;> linarith
  have hsumδ : ∑ e ∈ completeEdges k n, ∑ v ∈ e, δ v =
      (D : ℝ) * ((k - 1 : ℕ) : ℝ) * (t - s) := by
    rw [sum_filter_card_mul]
    have hv : ∀ v : Fin (n + 1),
        (((completeEdges k n).filter (fun e => v ∈ e)).card : ℝ) * δ v =
          if v ∈ xs k n then (D : ℝ) * (t - s) else 0 := by
      intro v
      simp only [hδ]
      split_ifs with hx
      · rw [deg_complete hk1 (xs_subset_base hkn hx), ← hD]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl (fun v _ => hv v), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, card_xs (by omega), nsmul_eq_mul]
    ring
  have hextra : ∏ v ∈ extraEdge k n, Real.sqrt ((Gstar k n).deg v : ℝ) = t ^ (k - 1) := by
    rw [extraEdge, Finset.prod_insert (last_notMem_xs hkn), Gstar_deg_last hk1 hkn]
    have hx : ∀ v ∈ xs k n, Real.sqrt ((Gstar k n).deg v : ℝ) = t := by
      intro v hv
      rw [hsd v (xs_subset_base hkn hv)]
      simp only [hδ, hv, ↓reduceIte]
      ring
    rw [Finset.prod_congr rfl hx, Finset.prod_const, card_xs (by omega)]
    simp
  have hCcard : (completeEdges k n).card = n.choose k := by
    rw [completeEdges, Finset.card_powersetCard, card_base]
  have hA : (n.choose k : ℝ) * s ^ (k + 1) + s ^ k * ((D : ℝ) * ((k - 1 : ℕ) : ℝ) * (t - s)) ≤
      s * ∑ e ∈ completeEdges k n, ∏ v ∈ e, Real.sqrt ((Gstar k n).deg v : ℝ) := by
    have h := Finset.sum_le_sum hRR
    rw [Finset.sum_add_distrib, Finset.sum_const, hCcard, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, hsumδ] at h
    exact h
  have hB : (n.choose k : ℝ) * (t ^ k)⁻¹ ≤
      ∑ e ∈ completeEdges k n, (∏ v ∈ e, Real.sqrt ((Gstar k n).deg v : ℝ))⁻¹ := by
    have h := Finset.sum_le_sum hR
    rw [Finset.sum_const, hCcard, nsmul_eq_mul] at h
    exact h
  have hB' := mul_le_mul_of_nonneg_left hB hs0.le
  rw [randicSum_eq, Gstar_edges hk1 hkn, Finset.sum_insert extraEdge_notMem, hextra,
    Finset.sum_add_distrib]
  unfold lbExpr
  nlinarith [hA, hB']

/-! ### Real inequalities closing each case -/

theorem one_le_sqrt_of {x : ℝ} (h : 1 ≤ x) : 1 ≤ Real.sqrt x := by
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_one] at h'

/-- The `k = 3` core inequality of the last case. -/
theorem core_three {n M D : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ^ 2 = D) (hn6 : (6 : ℝ) ≤ n)
    (hD4 : (n : ℝ) + 4 ≤ D) (h3M : 3 * (M : ℝ) = n * D) : (M : ℝ) ≤ s * (M - D + 1) := by
  have hX0 : (0 : ℝ) ≤ s * (n - 3) := mul_nonneg hs0 (by linarith)
  have hsq : (n : ℝ) ^ 2 ≤ (s * (n - 3)) ^ 2 := by
    rw [mul_pow, hs2]
    have h6 : (0 : ℝ) ≤ n - 6 := by linarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ D - n - 4 by linarith) (sq_nonneg ((n : ℝ) - 3)),
      mul_nonneg h6 h6, mul_nonneg (mul_nonneg h6 h6) h6]
  have hsn : (n : ℝ) ≤ s * (n - 3) := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith), Real.sqrt_sq hX0] at h
  have hsM : s * (3 * M) = s * (n * D) := by rw [h3M]
  linarith [mul_le_mul_of_nonneg_left hsn (show (0 : ℝ) ≤ D by linarith)]

/-- The `k ≥ 4` core inequality of the last case. -/
theorem core_big {M D Y : ℝ} (hYD : D ≤ Y) (hMD : D ≤ M) (hD1 : 1 ≤ D) :
    M ≤ Y * (M - D + 1) := by
  linarith [mul_le_mul_of_nonneg_right hYD (show (0 : ℝ) ≤ M - D + 1 by linarith),
    mul_nonneg (show (0 : ℝ) ≤ D - 1 by linarith) (show (0 : ℝ) ≤ M - D by linarith)]

theorem sqrt_gap (x : ℝ) (hx : 0 ≤ x) :
    2 * Real.sqrt x ≤ (4 * x + 1) * (Real.sqrt (x + 1) - Real.sqrt x) := by
  have hs := Real.sq_sqrt hx
  have ht := Real.sq_sqrt (show 0 ≤ x + 1 by linarith)
  have hs0 := Real.sqrt_nonneg x
  have ht0 := Real.sqrt_nonneg (x + 1)
  generalize Real.sqrt x = s at hs hs0 ⊢
  generalize Real.sqrt (x + 1) = t at ht ht0 ⊢
  have hA : 0 ≤ (4 * x + 1) * t := by positivity
  have key : (4 * x + 3) * s ≤ (4 * x + 1) * t := by
    by_contra hlt
    rw [not_le] at hlt
    have h := mul_self_lt_mul_self hA hlt
    have e1 : ((4 * x + 1) * t) * ((4 * x + 1) * t) = (4 * x + 1) ^ 2 * (x + 1) := by
      linear_combination (4 * x + 1) ^ 2 * ht
    have e2 : ((4 * x + 3) * s) * ((4 * x + 3) * s) = (4 * x + 3) ^ 2 * x := by
      linear_combination (4 * x + 3) ^ 2 * hs
    nlinarith
  nlinarith

/-- Case `k = 2`. -/
theorem final_two {D M : ℕ} (hD : 2 ≤ D) (hM : 2 * M = (D + 1) * D) {s t RS : ℝ}
    (hs : s = Real.sqrt D) (ht : t = Real.sqrt ((D : ℝ) + 1))
    (hLB : lbExpr 2 M D s t ≤ s * RS) : ((D : ℝ) ^ 3 + 6 * D) / 2 < RS := by
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hMr : 2 * (M : ℝ) = (D + 1) * D := by exact_mod_cast hM
  have hs2 : s ^ 2 = D := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = D + 1 := by rw [ht]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr (by linarith)
  have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr (by linarith)
  have hP2 : (s * t) ^ 2 = D * (D + 1) := by rw [mul_pow, hs2, ht2]
  have hP0 : 0 ≤ s * t := by positivity
  have hc0 : (0 : ℝ) < D - 1 / 2 := by linarith
  have hPlow : (D : ℝ) - 1 / 2 ≤ s * t := by nlinarith
  have hPup : s * t ≤ D + 1 / 2 := by nlinarith
  have hDP : (D : ℝ) * (D + 1 / 2) - 1 / 8 ≤ D * (s * t) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ s * t + (D + 1 / 2) - 2 * D by linarith)
      (show (0 : ℝ) ≤ D + 1 / 2 - s * t by linarith)]
  have hinv : t⁻¹ = t / (D + 1) := by
    rw [eq_div_iff (by positivity), ← ht2, pow_two, ← mul_assoc, inv_mul_cancel₀ ht0.ne',
      one_mul]
  have htt : ((D : ℝ) = 2 ∧ 23 / 10 ≤ t + t⁻¹) ∨ ((3 : ℝ) ≤ D ∧ 2 ≤ t + t⁻¹) := by
    rcases (show D = 2 ∨ 3 ≤ D by omega) with h | h
    · left
      have hD2 : (D : ℝ) = 2 := by exact_mod_cast h
      refine ⟨hD2, ?_⟩
      rw [hinv, hD2]
      rw [hD2] at ht2
      nlinarith
    · right
      have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast h
      refine ⟨hD3, ?_⟩
      have : 2 ≤ t := by nlinarith
      have : 0 < t⁻¹ := inv_pos.mpr ht0
      linarith
  have hMt : (M : ℝ) * (t ^ 2)⁻¹ = D / 2 := by
    rw [ht2, show (M : ℝ) = (D + 1) * D / 2 by linarith]
    field_simp
  have key : lbExpr 2 M D s t = s * (M * D + D * (s * t) - D ^ 2 + t + D / 2 + t⁻¹) := by
    unfold lbExpr
    rw [hMt]
    simp only [show (2 : ℕ) + 1 = 3 from rfl, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
      Nat.cast_one, mul_one]
    linear_combination ((M : ℝ) - D) * s * hs2
  rw [key] at hLB
  have hMD : (M : ℝ) * D = (D + 1) * D / 2 * D := by
    rw [show (M : ℝ) = (D + 1) * D / 2 by linarith]
  have hQ : ((D : ℝ) ^ 3 + 6 * D) / 2 < M * D + D * (s * t) - D ^ 2 + t + D / 2 + t⁻¹ := by
    rcases htt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hMD hDP ⊢
      nlinarith
    · nlinarith [sq_nonneg ((D : ℝ) - 2)]
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le (mul_lt_mul_of_pos_left hQ hs0) hLB) hs0.le

/-- Case `k ≥ 3` with `C(n-1,k-1) ≥ n + k + 1`. -/
theorem final_regime_one {k n M D : ℕ} (hk : 3 ≤ k) (hkn : k + 1 ≤ n) (hkM : k * M = n * D)
    (hD : n + k + 1 ≤ D) (h3 : k = 3 → 6 ≤ n) {RS RH : ℝ}
    (hLB : lbExpr k M D (Real.sqrt D) (Real.sqrt ((D : ℝ) + 1)) ≤ Real.sqrt D * RS)
    (hUB : RH ≤ ((M + 1 : ℕ) : ℝ) *
      (Real.sqrt ((D - 1 : ℕ) : ℝ) ^ k + (Real.sqrt ((1 : ℕ) : ℝ) ^ k)⁻¹)) :
    RH < RS := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hDr : (n : ℝ) + (j + 2) + 1 ≤ D := by exact_mod_cast hD
  have hnr : (j : ℝ) + 2 + 1 ≤ n := by exact_mod_cast hkn
  have hkMr : ((j : ℝ) + 2) * M = n * D := by exact_mod_cast hkM
  have hD1 : ((D - 1 : ℕ) : ℝ) = D - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hs2 : Real.sqrt (D : ℝ) ^ 2 = D := Real.sq_sqrt (by positivity)
  have ha2 : Real.sqrt ((D - 1 : ℕ) : ℝ) ^ 2 = D - 1 := by
    rw [Real.sq_sqrt (by positivity), hD1]
  have hs1 : 1 ≤ Real.sqrt (D : ℝ) := one_le_sqrt_of (by linarith)
  have has : Real.sqrt ((D - 1 : ℕ) : ℝ) ≤ Real.sqrt D :=
    Real.sqrt_le_sqrt (by rw [hD1]; linarith)
  have ha0 := Real.sqrt_nonneg ((D - 1 : ℕ) : ℝ)
  have ht1 : 1 ≤ Real.sqrt ((D : ℝ) + 1) := one_le_sqrt_of (by linarith)
  have hst : Real.sqrt (D : ℝ) ≤ Real.sqrt ((D : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  simp only [Nat.cast_one, Real.sqrt_one, one_pow, inv_one, Nat.cast_add] at hUB
  unfold lbExpr at hLB
  generalize Real.sqrt ((D : ℝ) + 1) = t at hLB ht1 hst
  generalize Real.sqrt ((D - 1 : ℕ) : ℝ) = a at hUB ha2 has ha0
  generalize Real.sqrt (D : ℝ) = s at hLB hUB hs2 hs1 has hst
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hY1 : 1 ≤ s ^ j := one_le_pow₀ hs1
  have hak : a ^ (j + 2) ≤ (D - 1) * s ^ j := by
    have e : a ^ (j + 2) = a ^ 2 * a ^ j := by ring
    rw [e, ha2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 has j) (by linarith)
  have hsk : s ^ (j + 2) = D * s ^ j := by
    have e : s ^ (j + 2) = s ^ 2 * s ^ j := by ring
    rw [e, hs2]
  have hMD : (D : ℝ) ≤ M :=
    le_of_mul_le_mul_left
      (by linarith [mul_le_mul_of_nonneg_right hnr (show (0 : ℝ) ≤ D by positivity)])
      (show (0 : ℝ) < (j : ℝ) + 2 by positivity)
  have hcore : (M : ℝ) ≤ s ^ j * (M - D + 1) := by
    rcases (show j = 1 ∨ 2 ≤ j by omega) with hj1 | hj2
    · have hj1r : (j : ℝ) = 1 := by exact_mod_cast hj1
      rw [hj1, pow_one]
      rw [hj1r] at hkMr hDr
      exact core_three hs0.le hs2 (by exact_mod_cast h3 (by omega)) (by linarith)
        (by linarith)
    · exact core_big (by rw [← hs2]; exact pow_le_pow_right₀ hs1 hj2) hMD (by linarith)
  have hS1 : ((M : ℝ) + 1) * (a ^ (j + 2) + 1) ≤ M * D * s ^ j + 1 := by
    have h1 := mul_le_mul_of_nonneg_left hak (show (0 : ℝ) ≤ M + 1 by positivity)
    linarith [hcore]
  have hsk1 : s ^ (j + 2 + 1) = s * (D * s ^ j) := by rw [pow_succ s (j + 2), hsk]; ring
  rw [hsk1] at hLB
  have e1 : 1 ≤ t ^ (j + 2 - 1) := one_le_pow₀ ht1
  have e2 : 0 < (t ^ (j + 2 - 1))⁻¹ := inv_pos.mpr (pow_pos ht0 _)
  have e3 : 0 ≤ (M : ℝ) * (t ^ (j + 2))⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg ht0.le _))
  have e4 : 0 ≤ s ^ (j + 2) * ((t - s) * ((D : ℝ) * ((j + 2 - 1 : ℕ) : ℝ))) :=
    mul_nonneg (pow_nonneg hs0.le _) (mul_nonneg (by linarith) (by positivity))
  have hfin : s * RH < s * RS := by
    have h1 := mul_le_mul_of_nonneg_left hUB hs0.le
    have h2 := mul_le_mul_of_nonneg_left hS1 hs0.le
    linarith [mul_le_mul_of_nonneg_left e1 hs0.le, mul_pos hs0 e2, mul_nonneg hs0.le e3]
  exact lt_of_mul_lt_mul_left hfin hs0.le

/-- Case `n = k + 1`, `k ≥ 4`: `H` is `k`-regular. -/
theorem final_regular {k : ℕ} (hk : 4 ≤ k) {RS RH : ℝ}
    (hLB : lbExpr k (k + 1) k (Real.sqrt k) (Real.sqrt ((k : ℝ) + 1)) ≤ Real.sqrt k * RS)
    (hUB : RH ≤ ((k + 1 + 1 : ℕ) : ℝ) * (Real.sqrt k ^ k + (Real.sqrt k ^ k)⁻¹)) :
    RH < RS := by
  have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hgap := sqrt_gap (k : ℝ) (by positivity)
  have hs2 : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have ht1 : 1 ≤ Real.sqrt ((k : ℝ) + 1) := one_le_sqrt_of (by linarith)
  unfold lbExpr at hLB
  rw [show Real.sqrt (k : ℝ) ^ (k + 1) = Real.sqrt (k : ℝ) ^ k * Real.sqrt (k : ℝ) from
      pow_succ _ _,
    show ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]] at hLB
  simp only [Nat.cast_add, Nat.cast_one] at hLB hUB
  generalize Real.sqrt ((k : ℝ) + 1) = t at hLB hgap ht1
  generalize hX : Real.sqrt (k : ℝ) ^ k = X at hLB hUB
  generalize Real.sqrt (k : ℝ) = s at hLB hUB hgap hs2 hs0 hX
  have ht0 : 0 < t := by linarith
  have hX0 : 0 < X := hX ▸ pow_pos hs0 k
  have hX2 : X ^ 2 = (k : ℝ) ^ k := by rw [← hX, ← pow_mul, mul_comm, pow_mul, hs2]
  have hk4 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hXW : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0.ne'
  have hW0 : 0 < X⁻¹ := inv_pos.mpr hX0
  have hc1 : (1 : ℝ) ≤ 2 * k ^ 2 - 6 * k - 1 := by nlinarith
  have hA : (4 * (k : ℝ) + 1) * (k + 2) ≤ (k : ℝ) ^ 4 := by nlinarith
  have hB : (4 * (k : ℝ) + 1) * (k + 2) ≤ X ^ 2 * (2 * k ^ 2 - 6 * k - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hc1 (sq_nonneg X)]
  have hC : (4 * (k : ℝ) + 1) * (k + 2) * X⁻¹ ≤ X * (2 * k ^ 2 - 6 * k - 1) := by
    have h := mul_le_mul_of_nonneg_right hB hW0.le
    have e : X ^ 2 * (2 * (k : ℝ) ^ 2 - 6 * k - 1) * X⁻¹ = X * (2 * k ^ 2 - 6 * k - 1) := by
      calc _ = X * (2 * (k : ℝ) ^ 2 - 6 * k - 1) * (X * X⁻¹) := by ring
        _ = _ := by rw [hXW, mul_one]
    linarith
  have hDg : 2 * s * (X * (k * (k - 1))) ≤ (4 * k + 1) * (t - s) * (X * (k * (k - 1))) :=
    mul_le_mul_of_nonneg_right hgap
      (mul_nonneg hX0.le (mul_nonneg (by linarith) (by linarith)))
  have hE : s * ((4 * (k : ℝ) + 1) * (k + 2) * X⁻¹) ≤ s * (X * (2 * k ^ 2 - 6 * k - 1)) :=
    mul_le_mul_of_nonneg_left hC hs0.le
  have h41 : (0 : ℝ) < 4 * k + 1 := by linarith
  have hbr : s * X + (k + 2) * s * X⁻¹ ≤ X * ((t - s) * (k * (k - 1))) := by
    nlinarith [hDg, hE, h41]
  have hfin : s * RH < s * RS := by
    have h1 := mul_le_mul_of_nonneg_left hUB hs0.le
    have h2 : 1 ≤ t ^ (k - 1) := one_le_pow₀ ht1
    have h3 : 0 ≤ ((k : ℝ) + 1) * (t ^ k)⁻¹ :=
      mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg ht0.le _))
    have h4 : 0 ≤ (t ^ (k - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg ht0.le _)
    nlinarith [mul_le_mul_of_nonneg_left h2 hs0.le, mul_nonneg hs0.le h3,
      mul_nonneg hs0.le h4, hbr]
  exact lt_of_mul_lt_mul_left hfin hs0.le

/-- Case `(k, n) = (3, 4)`. -/
theorem final_3_4 {RS RH : ℝ}
    (hLB : lbExpr 3 (3 + 1) 3 (Real.sqrt ((3 : ℕ) : ℝ)) (Real.sqrt (((3 : ℕ) : ℝ) + 1)) ≤
      Real.sqrt ((3 : ℕ) : ℝ) * RS)
    (hUB : RH ≤ ((3 + 1 + 1 : ℕ) : ℝ) *
      (Real.sqrt ((3 : ℕ) : ℝ) ^ 3 + (Real.sqrt ((3 : ℕ) : ℝ) ^ 3)⁻¹)) : RH < RS := by
  have hs2 : Real.sqrt ((3 : ℕ) : ℝ) ^ 2 = 3 := by
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have ht : Real.sqrt (((3 : ℕ) : ℝ) + 1) = 2 := by
    rw [show (((3 : ℕ) : ℝ) + 1) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hs0 : 0 < Real.sqrt ((3 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [ht] at hLB
  rw [show ((3 + 1 + 1 : ℕ) : ℝ) = 5 by norm_num] at hUB
  generalize Real.sqrt ((3 : ℕ) : ℝ) = s at hs2 hs0 hLB hUB
  have hval : lbExpr 3 (3 + 1) 3 s 2 = 4 * s ^ 4 + 6 * (s ^ 3 * (2 - s)) + s * (19 / 4) := by
    unfold lbExpr
    norm_num
    ring
  rw [hval] at hLB
  have hs3 : s ^ 3 = 3 * s := by
    rw [show s ^ 3 = s ^ 2 * s by ring, hs2]
  have hs4 : s ^ 4 = 9 := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; norm_num
  have hs17 : (1.73 : ℝ) ≤ s := by nlinarith
  rw [hs3] at hUB
  have hW : (3 * s) * (3 * s)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hUB hs0.le
  have hfin : s * RH < s * RS := by nlinarith
  exact lt_of_mul_lt_mul_left hfin hs0.le

/-- Case `(k, n) = (3, 5)`. -/
theorem final_3_5 {RS RH : ℝ}
    (hLB : lbExpr 3 10 6 (Real.sqrt ((6 : ℕ) : ℝ)) (Real.sqrt (((6 : ℕ) : ℝ) + 1)) ≤
      Real.sqrt ((6 : ℕ) : ℝ) * RS)
    (hUB : RH ≤ ((10 + 1 : ℕ) : ℝ) *
      (Real.sqrt ((6 : ℕ) : ℝ) ^ 3 + (Real.sqrt ((5 : ℕ) : ℝ) ^ 3)⁻¹)) : RH < RS := by
  have hs2 : Real.sqrt ((6 : ℕ) : ℝ) ^ 2 = 6 := by rw [Real.sq_sqrt (by positivity)]; norm_num
  have ht2 : Real.sqrt (((6 : ℕ) : ℝ) + 1) ^ 2 = 7 := by
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have hu2 : Real.sqrt ((5 : ℕ) : ℝ) ^ 2 = 5 := by rw [Real.sq_sqrt (by positivity)]; norm_num
  have hs0 := Real.sqrt_nonneg ((6 : ℕ) : ℝ)
  have ht0 := Real.sqrt_nonneg (((6 : ℕ) : ℝ) + 1)
  have hu0 := Real.sqrt_nonneg ((5 : ℕ) : ℝ)
  rw [show ((10 + 1 : ℕ) : ℝ) = 11 by norm_num] at hUB
  generalize Real.sqrt (((6 : ℕ) : ℝ) + 1) = t at hLB ht2 ht0
  generalize Real.sqrt ((5 : ℕ) : ℝ) = u at hUB hu2 hu0
  generalize Real.sqrt ((6 : ℕ) : ℝ) = s at hLB hUB hs2 hs0
  have hval : lbExpr 3 10 6 s t =
      10 * s ^ 4 + 12 * (s ^ 3 * (t - s)) + s * (t ^ 2 + 10 * (t ^ 3)⁻¹ + (t ^ 2)⁻¹) := by
    unfold lbExpr
    norm_num
    ring
  rw [hval] at hLB
  have hs4 : s ^ 4 = 36 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; norm_num
  have hs3 : s ^ 3 = 6 * s := by rw [show s ^ 3 = s ^ 2 * s by ring, hs2]
  have hu3 : u ^ 3 = 5 * u := by rw [show u ^ 3 = u ^ 2 * u by ring, hu2]
  have hs3t : s ^ 3 * t = 6 * (s * t) := by rw [hs3]; ring
  have hst2 : s * t ^ 2 = 7 * s := by rw [ht2]; ring
  have hslo : (2.449 : ℝ) ≤ s := by nlinarith
  have hshi : s ≤ 2.45 := by nlinarith
  have hulo : (2.236 : ℝ) ≤ u := by nlinarith
  have hP2 : (s * t) ^ 2 = 42 := by rw [mul_pow, hs2, ht2]; norm_num
  have hP : (6.48 : ℝ) ≤ s * t := by nlinarith [mul_nonneg hs0 ht0]
  have hinvu : (u ^ 3)⁻¹ ≤ (11 : ℝ)⁻¹ := by
    rw [hu3]; exact inv_anti₀ (by norm_num) (by linarith)
  have hsu : s * (u ^ 3)⁻¹ ≤ 2.45 * (11 : ℝ)⁻¹ :=
    mul_le_mul hshi hinvu (inv_nonneg.mpr (by positivity)) (by norm_num)
  have ht3 : 0 ≤ s * (10 * (t ^ 3)⁻¹) := by positivity
  have ht4 : 0 ≤ s * (t ^ 2)⁻¹ := by positivity
  have hs0' : 0 < s := by linarith
  have h1 := mul_le_mul_of_nonneg_left hUB hs0
  have hfin : s * RH < s * RS := by nlinarith
  exact lt_of_mul_lt_mul_left hfin hs0

/-- Case `(k, n) = (4, 6)`. -/
theorem final_4_6 {RS RH : ℝ}
    (hLB : lbExpr 4 15 10 (Real.sqrt ((10 : ℕ) : ℝ)) (Real.sqrt (((10 : ℕ) : ℝ) + 1)) ≤
      Real.sqrt ((10 : ℕ) : ℝ) * RS)
    (hUB : RH ≤ ((15 + 1 : ℕ) : ℝ) *
      (Real.sqrt ((10 : ℕ) : ℝ) ^ 4 + (Real.sqrt ((9 : ℕ) : ℝ) ^ 4)⁻¹)) : RH < RS := by
  have hs2 : Real.sqrt ((10 : ℕ) : ℝ) ^ 2 = 10 := by
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have ht2 : Real.sqrt (((10 : ℕ) : ℝ) + 1) ^ 2 = 11 := by
    rw [Real.sq_sqrt (by positivity)]; norm_num
  have hw : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hs0 := Real.sqrt_nonneg ((10 : ℕ) : ℝ)
  have ht0 := Real.sqrt_nonneg (((10 : ℕ) : ℝ) + 1)
  rw [hw, show ((15 + 1 : ℕ) : ℝ) = 16 by norm_num] at hUB
  generalize Real.sqrt (((10 : ℕ) : ℝ) + 1) = t at hLB ht2 ht0
  generalize Real.sqrt ((10 : ℕ) : ℝ) = s at hLB hUB hs2 hs0
  have hval : lbExpr 4 15 10 s t =
      15 * s ^ 5 + 30 * (s ^ 4 * (t - s)) + s * (t ^ 3 + 15 * (t ^ 4)⁻¹ + (t ^ 3)⁻¹) := by
    unfold lbExpr
    norm_num
    ring
  rw [hval] at hLB
  have hs4 : s ^ 4 = 100 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; norm_num
  have hs5 : s ^ 5 = 100 * s := by rw [show s ^ 5 = s ^ 4 * s by ring, hs4]
  have hs4t : s ^ 4 * t = 100 * t := by rw [hs4]
  have hs4s : s ^ 4 * s = 100 * s := by rw [hs4]
  have hst3 : s * t ^ 3 = 11 * (s * t) := by rw [show t ^ 3 = t ^ 2 * t by ring, ht2]; ring
  have hshi : s ≤ 3.1623 := by nlinarith
  have htlo : (3.3166 : ℝ) ≤ t := by nlinarith
  have hP2 : (s * t) ^ 2 = 110 := by rw [mul_pow, hs2, ht2]; norm_num
  have hP : (10.488 : ℝ) ≤ s * t := by nlinarith [mul_nonneg hs0 ht0]
  have ht3 : 0 ≤ s * (15 * (t ^ 4)⁻¹) := by positivity
  have ht4 : 0 ≤ s * (t ^ 3)⁻¹ := by positivity
  have hs0' : 0 < s := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hUB hs0
  have hfin : s * RH < s * RS := by nlinarith
  exact lt_of_mul_lt_mul_left hfin hs0

/-! ### Main comparison -/

/-- Every almost-regular `k`-uniform hypergraph on `n + 1` vertices with `C(n,k) + 1` edges has
smaller `R + RR` than `G*`. -/
theorem randicSum_lt_Gstar {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) {V : Type*} [Fintype V]
    [DecidableEq V] (hV : Fintype.card V = n + 1) (H : UniformHypergraph V k)
    (hcard : H.edges.card = n.choose k + 1) (hr : H.AlmostRegular) :
    H.randicSum < (Gstar k n).randicSum := by
  obtain ⟨D, hD⟩ : ∃ D, D = (n - 1).choose (k - 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = n.choose k := ⟨_, rfl⟩
  have hkM : k * M = n * D := by rw [hM, hD]; exact choose_identity (by omega) (by omega)
  have hLB := Gstar_lower hk hn D hD _ _ rfl rfl
  rw [← hM] at hLB
  have hsum : ∑ v, H.deg v = (M + 1) * k := by
    have h := H.sum_deg
    rw [hcard, ← hM] at h
    exact h
  have hb : ∀ v, (n + 1) * H.deg v < (M + 1) * k + (n + 1) ∧
      (M + 1) * k < (n + 1) * (H.deg v + 1) := by
    intro v
    have h := H.deg_bounds hr v
    rw [hV, hsum] at h
    exact h
  have hcard' : H.edges.card = M + 1 := by rw [hcard, hM]
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
  · -- k = 2
    have hD' : D = n - 1 := by rw [hD]; simp
    have hnD : n = D + 1 := by omega
    have hD2 : 2 ≤ D := by omega
    have hM2 : 2 * M = (D + 1) * D := by rw [hkM, hnD]
    have hdeg : ∀ v, H.deg v + 1 = D ∨ H.deg v = D := by
      intro v
      obtain ⟨h1, h2⟩ := hb v
      rcases (show H.deg v + 2 ≤ D ∨ H.deg v + 1 = D ∨ H.deg v = D ∨ D + 1 ≤ H.deg v by
        omega) with h | h | h | h
      · exfalso
        nlinarith [Nat.mul_le_mul_left (n + 1) h]
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        nlinarith [Nat.mul_le_mul_left (n + 1) h]
    have hUB := randicSum_le_two H (fun v => by rcases hdeg v with h | h <;> omega)
    have hsq : ∀ v, ((H.deg v : ℝ)) ^ 2 + 1 =
        (2 * D - 1) * H.deg v - (D * (D - 1) - 1) := by
      intro v
      rcases hdeg v with h | h
      · have h' : (H.deg v : ℝ) = D - 1 := by
          have := congrArg (fun x : ℕ => (x : ℝ)) h
          push_cast at this
          linarith
        rw [h']
        ring
      · rw [h]
        ring
    have hsumR : (∑ v, (H.deg v : ℝ)) = 2 * (M + 1) := by
      have h : ((∑ v, H.deg v : ℕ) : ℝ) = (((M + 1) * 2 : ℕ) : ℝ) := by rw [hsum]
      push_cast at h
      linarith
    have hMr : (M : ℝ) = (D + 1) * D / 2 := by
      have h : ((2 * M : ℕ) : ℝ) = (((D + 1) * D : ℕ) : ℝ) := by rw [hM2]
      push_cast at h
      linarith
    have hval : (∑ v, ((H.deg v : ℝ) ^ 2 + 1)) / 2 = ((D : ℝ) ^ 3 + 6 * D) / 2 := by
      rw [Finset.sum_congr rfl (fun v _ => hsq v), Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsumR, Finset.sum_const, Finset.card_univ, hV, nsmul_eq_mul, hMr, hnD]
      push_cast
      ring
    have hfin := final_two hD2 hM2 rfl rfl hLB
    calc H.randicSum ≤ _ := hUB
      _ = _ := hval
      _ < _ := hfin
  · rcases (show n = k + 1 ∨ k + 2 ≤ n by omega) with rfl | hn2
    · -- n = k + 1: `H` is `k`-regular
      have hDk : D = k := by
        rw [hD]
        obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        simp
      have hMk : M = k + 1 := by rw [hM]; exact Nat.choose_succ_self_right k
      rw [hDk, hMk] at hLB
      have hdk : ∀ v, H.deg v = k := by
        intro v
        obtain ⟨h1, h2⟩ := hb v
        rw [hMk] at h1 h2
        rcases (show H.deg v + 1 ≤ k ∨ H.deg v = k ∨ k + 1 ≤ H.deg v by omega) with h | h | h
        · exfalso
          nlinarith [Nat.mul_le_mul_left (k + 1 + 1) h]
        · exact h
        · exfalso
          nlinarith [Nat.mul_le_mul_left (k + 1 + 1) h]
      have hUB := H.randicSum_le_of_deg_bounds k k (by omega)
        (fun v => ⟨(hdk v).ge, (hdk v).le⟩)
      rw [hcard', hMk] at hUB
      rcases (show k = 3 ∨ 4 ≤ k by omega) with rfl | hk4
      · exact final_3_4 hLB hUB
      · exact final_regular hk4 hLB hUB
    · by_cases h35 : k = 3 ∧ n = 5
      · obtain ⟨rfl, rfl⟩ := h35
        have hD6 : D = 6 := by rw [hD]; decide
        have hM10 : M = 10 := by rw [hM]; decide
        rw [hD6, hM10] at hLB
        have hdeg : ∀ v, 5 ≤ H.deg v ∧ H.deg v ≤ 6 := by
          intro v
          obtain ⟨h1, h2⟩ := hb v
          rw [hM10] at h1 h2
          omega
        have hUB := H.randicSum_le_of_deg_bounds 5 6 (by norm_num) hdeg
        rw [hcard', hM10] at hUB
        exact final_3_5 hLB hUB
      by_cases h46 : k = 4 ∧ n = 6
      · obtain ⟨rfl, rfl⟩ := h46
        have hD10 : D = 10 := by rw [hD]; decide
        have hM15 : M = 15 := by rw [hM]; decide
        rw [hD10, hM15] at hLB
        have hdeg : ∀ v, 9 ≤ H.deg v ∧ H.deg v ≤ 10 := by
          intro v
          obtain ⟨h1, h2⟩ := hb v
          rw [hM15] at h1 h2
          omega
        have hUB := H.randicSum_le_of_deg_bounds 9 10 (by norm_num) hdeg
        rw [hcard', hM15] at hUB
        exact final_4_6 hLB hUB
      · have hDbig : n + k + 1 ≤ D := by
          have := regime_one (j := k - 1) (m := n - 1) (by omega) (by omega) (by omega)
            (by omega)
          rw [hD]
          omega
        have hdeg : ∀ v, 1 ≤ H.deg v ∧ H.deg v ≤ D - 1 := by
          intro v
          obtain ⟨h1, h2⟩ := hb v
          constructor
          · by_contra hc
            have h0 : H.deg v = 0 := by omega
            rw [h0] at h2
            nlinarith [Nat.mul_le_mul_left n (show 1 ≤ D by omega)]
          · by_contra hc
            nlinarith [Nat.mul_le_mul_left (n + 1) (show D ≤ H.deg v by omega)]
        have hUB := H.randicSum_le_of_deg_bounds 1 (D - 1) le_rfl hdeg
        rw [hcard'] at hUB
        exact final_regime_one hk3 (by omega) hkM hDbig (fun h => by omega) hLB hUB

/-- Conjecture 5.1(2) fails for every `k ≥ 2` and `n ≥ k + 1`, with `m = C(n,k) + 1`. -/
theorem gao_conjecture_5_1_part2_false_all_k_n (k n : ℕ) (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (Gstar k n).Connected ∧
    (Gstar k n).edges.card = n.choose k + 1 ∧
    n.choose k < (Gstar k n).edges.card ∧
    (Gstar k n).edges.card < (n + 1).choose k ∧
    ¬ (Gstar k n).AlmostRegular ∧
    ∀ H : UniformHypergraph (Fin (n + 1)) k,
      H.edges.card = n.choose k + 1 → H.AlmostRegular →
      H.randicSum < (Gstar k n).randicSum :=
  ⟨Gstar_connected hk (by omega), Gstar_card (by omega) (by omega),
    (Gstar_card_bounds hk hn).1, (Gstar_card_bounds hk hn).2, Gstar_not_almostRegular hk hn,
    fun H hc hr => randicSum_lt_Gstar hk hn (Fintype.card_fin _) H hc hr⟩

/-! ### Conjecture 5.1(2) as a statement about maximisers -/

/-- `H` is connected, has `m` edges, and maximises `R + RR` among connected `k`-uniform
hypergraphs with `m` edges on any finite vertex type. -/
def IsMaximizer {V : Type} [DecidableEq V] {k : ℕ} (m : ℕ) (H : UniformHypergraph V k) :
    Prop :=
  H.Connected ∧ H.edges.card = m ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W] (G : UniformHypergraph W k),
      G.Connected → G.edges.card = m → G.randicSum ≤ H.randicSum

/-- Gao's Conjecture 5.1(2) for `k`-uniform hypergraphs. -/
def Conjecture51Part2 (k : ℕ) : Prop :=
  ∀ m n : ℕ, 3 ≤ m → n.choose k < m → m < (n + 1).choose k →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : UniformHypergraph V k), IsMaximizer m H →
      Fintype.card V = n + 1 ∧ H.AlmostRegular

theorem no_maximizer_satisfies_part2 {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) {V : Type}
    [Fintype V] [DecidableEq V] (H : UniformHypergraph V k)
    (hmax : IsMaximizer (n.choose k + 1) H) :
    ¬ (Fintype.card V = n + 1 ∧ H.AlmostRegular) := by
  rintro ⟨hV, hr⟩
  have h1 := randicSum_lt_Gstar hk hn hV H hmax.2.1 hr
  have h2 := hmax.2.2 (Fin (n + 1)) (Gstar k n) (Gstar_connected hk (by omega))
    (Gstar_card (by omega) (by omega))
  linarith

/-- If Part (2) held for `k`, there would be no maximiser with `C(n,k) + 1` edges. -/
theorem conjecture51Part2_implies_no_maximizer {k : ℕ} (hk : 2 ≤ k)
    (hconj : Conjecture51Part2 k) {n : ℕ} (hn : k + 1 ≤ n) {V : Type} [Fintype V]
    [DecidableEq V] (H : UniformHypergraph V k) : ¬ IsMaximizer (n.choose k + 1) H := by
  intro hmax
  have hb := Gstar_card_bounds hk hn
  rw [Gstar_card (by omega) (by omega)] at hb
  have h2 := two_le_choose (m := n) (j := k) (by omega) (by omega)
  exact no_maximizer_satisfies_part2 hk hn H hmax
    (hconj _ n (by omega) hb.1 hb.2 V H hmax)

/-! ### Simple graphs as 2-uniform hypergraphs -/

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem toFinset_injective : Function.Injective (Sym2.toFinset : Sym2 V → Finset V) := by
  intro z w h
  exact Sym2.ext (fun x => by rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h])

/-- A simple graph as a 2-uniform hypergraph. -/
def ofGraph (G : SimpleGraph V) [DecidableRel G.Adj] : UniformHypergraph V 2 where
  edges := G.edgeFinset.image Sym2.toFinset
  uniform := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
    exact Sym2.card_toFinset_of_not_isDiag z
      (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp hz))

/-- A 2-uniform hypergraph as a simple graph. -/
def toGraph (H : UniformHypergraph V 2) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ({a, b} : Finset V) ∈ H.edges
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (H : UniformHypergraph V 2) : DecidableRel (toGraph H).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ({a, b} : Finset V) ∈ H.edges))

omit [Fintype V] in
theorem toGraph_adj (H : UniformHypergraph V 2) {a b : V} :
    (toGraph H).Adj a b ↔ a ≠ b ∧ ({a, b} : Finset V) ∈ H.edges := Iff.rfl

theorem ofGraph_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofGraph G).edges.card = G.edgeFinset.card :=
  Finset.card_image_of_injective _ toFinset_injective

theorem ofGraph_deg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (ofGraph G).deg v = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]
  show ((G.edgeFinset.image Sym2.toFinset).filter (fun e => v ∈ e)).card = _
  rw [Finset.filter_image, Finset.card_image_of_injective _ toFinset_injective]
  congr 1
  ext z
  simp [Sym2.mem_toFinset]

theorem ofGraph_toGraph (H : UniformHypergraph V 2) : ofGraph (toGraph H) = H := by
  apply UniformHypergraph.ext_edges
  ext e
  show e ∈ (toGraph H).edgeFinset.image Sym2.toFinset ↔ e ∈ H.edges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at hz
    induction z using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, toGraph_adj] at hz
      rw [Sym2.toFinset_mk_eq]
      exact hz.2
  · intro he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (H.uniform _ he)
    refine ⟨s(a, b), ?_, Sym2.toFinset_mk_eq⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, toGraph_adj]
    exact ⟨hab, he⟩

theorem toGraph_ofGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    toGraph (ofGraph G) = G := by
  ext a b
  rw [toGraph_adj]
  show a ≠ b ∧ ({a, b} : Finset V) ∈ G.edgeFinset.image Sym2.toFinset ↔ G.Adj a b
  rw [Finset.mem_image]
  constructor
  · rintro ⟨_, z, hz, hze⟩
    have hz' : z = s(a, b) := toFinset_injective (by rw [hze, Sym2.toFinset_mk_eq])
    rw [hz', SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
    exact hz
  · intro h
    refine ⟨G.ne_of_adj h, s(a, b), ?_, Sym2.toFinset_mk_eq⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact h

/-- For graphs, `R + RR = ∑_{uv ∈ E} (√(d_u d_v) + 1/√(d_u d_v))`. -/
theorem ofGraph_randicSum (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofGraph G).randicSum = ∑ z ∈ G.edgeFinset,
      (Real.sqrt (Sym2.lift ⟨fun a b => (G.degree a * G.degree b : ℝ),
          fun _ _ => mul_comm _ _⟩ z) +
        (Real.sqrt (Sym2.lift ⟨fun a b => (G.degree a * G.degree b : ℝ),
          fun _ _ => mul_comm _ _⟩ z))⁻¹) := by
  unfold randicSum
  rw [show (ofGraph G).edges = G.edgeFinset.image Sym2.toFinset from rfl,
    Finset.sum_image (by intro x _ y _ h; exact toFinset_injective h)]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  induction z using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz
    rw [Sym2.toFinset_mk_eq, UniformHypergraph.edgeProd, Finset.prod_pair (G.ne_of_adj hz),
      ofGraph_deg, ofGraph_deg]
    simp [Sym2.lift_mk]

end Graphs

/-! ### The smallest counterexample: the paw (`k = 2`, `m = 4`, `n = 3`) -/

/-- The paw: a triangle `012` with a pendant edge `23`. -/
def paw : UniformHypergraph (Fin 4) 2 where
  edges := {{0, 1}, {0, 2}, {1, 2}, {2, 3}}
  uniform := by decide

/-- The paw as a simple graph; `ofGraph pawGraph = paw`. -/
abbrev pawGraph : SimpleGraph (Fin 4) := toGraph paw

theorem pawGraph_ofGraph : ofGraph pawGraph = paw := ofGraph_toGraph paw

theorem paw_deg : paw.deg 0 = 2 ∧ paw.deg 1 = 2 ∧ paw.deg 2 = 3 ∧ paw.deg 3 = 1 := by
  decide

theorem paw_edges_card : paw.edges.card = 4 := by decide

theorem paw_not_almostRegular : ¬ paw.AlmostRegular := by
  intro h
  have := h 2 3
  rw [paw_deg.2.2.1, paw_deg.2.2.2] at this
  omega

theorem paw_connected : paw.Connected := by
  unfold UniformHypergraph.Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨2, fun w => ?_⟩
  have h : ∀ w : Fin 4, w ≠ 2 → paw.primal.Adj 2 w := by
    intro w hw
    rw [primal_adj]
    refine ⟨hw.symm, ?_⟩
    fin_cases w
    · exact ⟨{0, 2}, by decide, by decide, by decide⟩
    · exact ⟨{1, 2}, by decide, by decide, by decide⟩
    · exact (hw (by decide)).elim
    · exact ⟨{2, 3}, by decide, by decide, by decide⟩
  by_cases hw : w = 2
  · subst hw
    exact SimpleGraph.Reachable.refl _
  · exact (h w hw).reachable

theorem paw_randicSum_eq :
    paw.randicSum = 5 / 2 + 14 / Real.sqrt 6 + 4 / Real.sqrt 3 := by
  have e01 : paw.edgeProd {0, 1} = 4 := by decide
  have e02 : paw.edgeProd {0, 2} = 6 := by decide
  have e12 : paw.edgeProd {1, 2} = 6 := by decide
  have e23 : paw.edgeProd {2, 3} = 3 := by decide
  have hE : paw.edges = {{0, 1}, {0, 2}, {1, 2}, {2, 3}} := rfl
  unfold randicSum
  rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, e01, e02, e12, e23]
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h6p : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have a6 : Real.sqrt 6 + (Real.sqrt 6)⁻¹ = 7 / Real.sqrt 6 := by
    rw [eq_div_iff h6p.ne', add_mul, inv_mul_cancel₀ h6p.ne',
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have a3 : Real.sqrt 3 + (Real.sqrt 3)⁻¹ = 4 / Real.sqrt 3 := by
    rw [eq_div_iff h3p.ne', add_mul, inv_mul_cancel₀ h3p.ne',
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h4]
  simp only [Nat.cast_ofNat]
  rw [a6, a3]
  ring

theorem paw_randicSum_gt : (21 : ℝ) / 2 < paw.randicSum := by
  rw [paw_randicSum_eq]
  have h6 : Real.sqrt 6 < 2.456 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : Real.sqrt 3 < 1.739 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h6p : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have a : (5.7 : ℝ) < 14 / Real.sqrt 6 := by rw [lt_div_iff₀ h6p]; linarith
  have b : (2.3 : ℝ) < 4 / Real.sqrt 3 := by rw [lt_div_iff₀ h3p]; linarith
  linarith

/-- Every almost-regular 2-uniform hypergraph on four vertices with four edges is 2-regular, so
its value is `4 · (2 + 1/2) = 10`. -/
theorem almostRegular_four_four_eq_ten {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 4) (H : UniformHypergraph V 2) (hm : H.edges.card = 4)
    (hr : H.AlmostRegular) : H.randicSum = 10 := by
  have hsum : ∑ v, H.deg v = 8 := by
    have h := H.sum_deg
    rw [hm] at h
    omega
  have hd : ∀ v, (H.deg v : ℝ) = 2 := by
    intro v
    have h := H.deg_bounds hr v
    rw [hV, hsum] at h
    have h2 : H.deg v = 2 := by omega
    rw [h2]
    norm_num
  rw [randicSum_eq]
  have he : ∀ e ∈ H.edges, (∏ v ∈ e, Real.sqrt (H.deg v : ℝ)) +
      (∏ v ∈ e, Real.sqrt (H.deg v : ℝ))⁻¹ = 5 / 2 := by
    intro e he
    have hp : ∏ v ∈ e, Real.sqrt (H.deg v : ℝ) = 2 := by
      rw [Finset.prod_congr rfl (fun v _ => congrArg Real.sqrt (hd v)), Finset.prod_const,
        H.uniform e he]
      exact Real.sq_sqrt (by norm_num)
    rw [hp]
    norm_num
  rw [Finset.sum_congr rfl he, Finset.sum_const, hm]
  norm_num

/-- The same for simple graphs on `Fin 4`. -/
theorem almostRegular_four_four_eq_ten_graph (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hm : G.edgeFinset.card = 4) (hr : ∀ u v, G.degree u ≤ G.degree v + 1) :
    (ofGraph G).randicSum = 10 :=
  almostRegular_four_four_eq_ten (by simp) (ofGraph G) (by rw [ofGraph_card, hm])
    (fun u v => by rw [ofGraph_deg, ofGraph_deg]; exact hr u v)

/-- Conjecture 5.1(2) fails at `k = 2`, `m = 4`, `n = 3`: `C(3,2) < 4 < C(4,2)`, the paw is
connected with four edges and not almost regular, it beats every almost-regular 4-vertex graph
with four edges, and hence no maximiser satisfies Part (2). -/
theorem gao_conjecture_5_1_part2_false_paw :
    (3 : ℕ).choose 2 < 4 ∧ 4 < (4 : ℕ).choose 2 ∧
    paw.Connected ∧ paw.edges.card = 4 ∧ ¬ paw.AlmostRegular ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (H : UniformHypergraph V 2),
      Fintype.card V = 3 + 1 → H.edges.card = 4 → H.AlmostRegular →
        H.randicSum < paw.randicSum) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (H : UniformHypergraph V 2),
      IsMaximizer 4 H → ¬ (Fintype.card V = 3 + 1 ∧ H.AlmostRegular)) := by
  refine ⟨by decide, by decide, paw_connected, paw_edges_card, paw_not_almostRegular, ?_, ?_⟩
  · intro V _ _ H hV hm hr
    rw [almostRegular_four_four_eq_ten hV H hm hr]
    linarith [paw_randicSum_gt]
  · intro V _ _ H hmax hc
    have h1 := almostRegular_four_four_eq_ten hc.1 H hmax.2.1 hc.2
    have h2 := hmax.2.2 (Fin 4) paw paw_connected paw_edges_card
    linarith [paw_randicSum_gt]

end GaoHypergraphRandicReciprocal
