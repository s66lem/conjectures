import Mathlib

/-!
# Super vertex total local antimagic chromatic number of paths

R. Pawar, T. Singh, J. Bagga, *Super total local antimagic coloring of graphs*,
Bull. Inst. Combin. Appl. 103 (2025) 82–113 (arXiv:2303.14019).

Definition 1.2 of the paper: a bijection `f : V ∪ E → {1, …, |V| + |E|}` is a *total local
antimagic labeling* if `w(u) ≠ w(v)` for every edge `uv`, where `w(v) = Σ_{x ∈ N_T(v)} f(x)` and
`N_T(v)` consists of the neighbours of `v` and the edges at `v` (the label of `v` itself is not
included). It is *super vertex* if `f(V) = {1, …, |V|}`. `svtla(G)` is the least number of
distinct weights over all such labelings.

**Problem 2.5.** Show that `svtla(P_n) = 3` for `n ≡ 1, 2 (mod 4)` and `svtla(P_n) = 4` for
`n ≥ 7`, `n ≡ 3 (mod 4)`.

This file proves `svtla(P_n) = 4` for `n = 7` and `svtla(P_n) = 3` for every other `n ≥ 3`
(`pawar_problem_2_5_complete`). The first claim of Problem 2.5 holds; the second holds only for
`n = 7`.

## Encoding

`P_n` is Mathlib's `pathGraph n` on `Fin n`. Edge `j : Fin (n - 1)` joins vertices `j` and
`j + 1`. A `Labeling n` gives vertex labels `vtx`, a bijection onto `{1, …, n}`, and edge labels
`edge`, a bijection onto `{n + 1, …, 2n - 1}` (`vtx_image`, `edge_image`). For the proofs the
labels are extended by `0` to functions `A, B : ℕ → ℕ`, and `natWeight` is the weight formula
on `ℕ`-indices; `weight_eq_sum` checks it against the neighbourhood sum of Definition 1.2.
-/

namespace PawarSuperTotalAntimagicPath

open SimpleGraph Finset

/-- A super vertex total labeling of `P_n`: vertex `i` gets `vtx i ∈ {1, …, n}` and edge `j`
(joining vertices `j` and `j + 1`) gets `edge j ∈ {n + 1, …, 2n - 1}`, both injectively. -/
structure Labeling (n : ℕ) where
  vtx : Fin n → ℕ
  edge : Fin (n - 1) → ℕ
  vtx_inj : Function.Injective vtx
  vtx_mem : ∀ v, vtx v ∈ Finset.Icc 1 n
  edge_inj : Function.Injective edge
  edge_mem : ∀ e, edge e ∈ Finset.Icc (n + 1) (2 * n - 1)

/-- The weight formula on `ℕ`-indices: vertex `k` sees its neighbours `k - 1`, `k + 1` and the
edges `k - 1`, `k` that exist in `P_n`. -/
def natWeight (n : ℕ) (a b : ℕ → ℕ) (k : ℕ) : ℕ :=
  (if 0 < k then a (k - 1) + b (k - 1) else 0) + (if k + 1 < n then a (k + 1) + b k else 0)

/-- Vertex labels extended by `0`. -/
def Labeling.A {n : ℕ} (L : Labeling n) (k : ℕ) : ℕ := if h : k < n then L.vtx ⟨k, h⟩ else 0

/-- Edge labels extended by `0`. -/
def Labeling.B {n : ℕ} (L : Labeling n) (k : ℕ) : ℕ :=
  if h : k < n - 1 then L.edge ⟨k, h⟩ else 0

/-- The weight `w(v)`: labels of the neighbours of `v` plus labels of the edges at `v`. -/
def Labeling.weight {n : ℕ} (L : Labeling n) (v : Fin n) : ℕ := natWeight n L.A L.B v

/-- Adjacent vertices of `P_n` get distinct weights. -/
def Labeling.IsLocalAntimagic {n : ℕ} (L : Labeling n) : Prop :=
  ∀ u v : Fin n, (pathGraph n).Adj u v → L.weight u ≠ L.weight v

/-- The number of colours (distinct weights) of the induced colouring. -/
def Labeling.numColors {n : ℕ} (L : Labeling n) : ℕ := (Finset.univ.image L.weight).card

/-- `svtla(P_n)`. -/
noncomputable def svtlaPath (n : ℕ) : ℕ :=
  sInf {k | ∃ L : Labeling n, L.IsLocalAntimagic ∧ L.numColors = k}

/-! ## The definitions match the paper -/

theorem Labeling.vtx_image {n : ℕ} (L : Labeling n) :
    Finset.univ.image L.vtx = Finset.Icc 1 n := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact L.vtx_mem v
  · rw [Finset.card_image_of_injective _ L.vtx_inj, Finset.card_univ, Fintype.card_fin,
      Nat.card_Icc]
    omega

theorem Labeling.edge_image {n : ℕ} (L : Labeling n) :
    Finset.univ.image L.edge = Finset.Icc (n + 1) (2 * n - 1) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    exact L.edge_mem e
  · rw [Finset.card_image_of_injective _ L.edge_inj, Finset.card_univ, Fintype.card_fin,
      Nat.card_Icc]
    omega

theorem sum_range_adj (m v : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, (if v + 1 = i ∨ i + 1 = v then g i else 0) =
      (if 0 < v ∧ v - 1 < m then g (v - 1) else 0) + (if v + 1 < m then g (v + 1) else 0) := by
  have hsplit : ∀ i, (if v + 1 = i ∨ i + 1 = v then g i else 0) =
      (if v - 1 = i ∧ 0 < v then g i else 0) + (if v + 1 = i then g i else 0) := by
    intro i
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
  by_cases hv : 0 < v <;> simp [hv]

theorem sum_range_inc (m v : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, (if i = v ∨ i + 1 = v then g i else 0) =
      (if 0 < v ∧ v - 1 < m then g (v - 1) else 0) + (if v < m then g v else 0) := by
  have hsplit : ∀ i, (if i = v ∨ i + 1 = v then g i else 0) =
      (if v - 1 = i ∧ 0 < v then g i else 0) + (if v = i then g i else 0) := by
    intro i
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
  by_cases hv : 0 < v <;> simp [hv]

/-- `weight` is the sum over `N_T(v)` of Definition 1.2: the labels of the neighbours of `v` in
`pathGraph n` plus the labels of the edges incident with `v`. -/
theorem Labeling.weight_eq_sum {n : ℕ} [DecidableRel (pathGraph n).Adj] (L : Labeling n)
    (v : Fin n) :
    L.weight v = (∑ u ∈ Finset.univ.filter (fun u => (pathGraph n).Adj v u), L.vtx u) +
      ∑ e ∈ Finset.univ.filter (fun e : Fin (n - 1) => e.val = v.val ∨ e.val + 1 = v.val),
        L.edge e := by
  have hV : (∑ u ∈ Finset.univ.filter (fun u => (pathGraph n).Adj v u), L.vtx u) =
      ∑ i ∈ Finset.range n, (if v.val + 1 = i ∨ i + 1 = v.val then L.A i else 0) := by
    rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range
      (fun i => if v.val + 1 = i ∨ i + 1 = v.val then L.A i else 0) n]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hu : L.A u.val = L.vtx u := by simp [Labeling.A]
    show (if (pathGraph n).Adj v u then L.vtx u else 0) =
      if v.val + 1 = u.val ∨ u.val + 1 = v.val then L.A u.val else 0
    by_cases h : (pathGraph n).Adj v u
    · rw [if_pos h, if_pos (pathGraph_adj.1 h), hu]
    · rw [if_neg h, if_neg (fun h' => h (pathGraph_adj.2 h'))]
  have hE : (∑ e ∈ Finset.univ.filter
      (fun e : Fin (n - 1) => e.val = v.val ∨ e.val + 1 = v.val), L.edge e) =
      ∑ i ∈ Finset.range (n - 1), (if i = v.val ∨ i + 1 = v.val then L.B i else 0) := by
    rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range
      (fun i => if i = v.val ∨ i + 1 = v.val then L.B i else 0) (n - 1)]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    have he : L.B e.val = L.edge e := by simp [Labeling.B]
    show (if e.val = v.val ∨ e.val + 1 = v.val then L.edge e else 0) =
      if e.val = v.val ∨ e.val + 1 = v.val then L.B e.val else 0
    rw [he]
  rw [hV, hE, sum_range_adj, sum_range_inc]
  have hv := v.isLt
  unfold Labeling.weight natWeight
  split_ifs <;> omega

/-! ## Basic facts about labelings -/

theorem Labeling.A_mem {n : ℕ} (L : Labeling n) {k : ℕ} (hk : k < n) :
    1 ≤ L.A k ∧ L.A k ≤ n := by
  have h := Finset.mem_Icc.1 (L.vtx_mem ⟨k, hk⟩)
  unfold Labeling.A
  rw [dif_pos hk]
  exact h

theorem Labeling.B_mem {n : ℕ} (L : Labeling n) {k : ℕ} (hk : k < n - 1) :
    n + 1 ≤ L.B k ∧ L.B k ≤ 2 * n - 1 := by
  have h := Finset.mem_Icc.1 (L.edge_mem ⟨k, hk⟩)
  unfold Labeling.B
  rw [dif_pos hk]
  exact h

theorem Labeling.A_inj {n : ℕ} (L : Labeling n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : L.A i = L.A j) : i = j := by
  unfold Labeling.A at h
  rw [dif_pos hi, dif_pos hj] at h
  exact congrArg Fin.val (L.vtx_inj h)

theorem Labeling.B_inj {n : ℕ} (L : Labeling n) {i j : ℕ} (hi : i < n - 1) (hj : j < n - 1)
    (h : L.B i = L.B j) : i = j := by
  unfold Labeling.B at h
  rw [dif_pos hi, dif_pos hj] at h
  exact congrArg Fin.val (L.edge_inj h)

theorem Labeling.A_pair {n : ℕ} (L : Labeling n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : 3 ≤ L.A i + L.A j := by
  have h1 := L.A_mem hi
  have h2 := L.A_mem hj
  have hne : L.A i ≠ L.A j := fun h => hij (L.A_inj hi hj h)
  omega

theorem Labeling.B_pair {n : ℕ} (L : Labeling n) {i j : ℕ} (hi : i < n - 1) (hj : j < n - 1)
    (hij : i ≠ j) : 2 * n + 3 ≤ L.B i + L.B j := by
  have h1 := L.B_mem hi
  have h2 := L.B_mem hj
  have hne : L.B i ≠ L.B j := fun h => hij (L.B_inj hi hj h)
  omega

/-- The edge labels sum to `(n + 1) + ⋯ + (2n - 1)`. -/
theorem Labeling.sum_B {n : ℕ} (L : Labeling n) :
    ∑ k ∈ Finset.range (n - 1), L.B k = ∑ x ∈ Finset.Icc (n + 1) (2 * n - 1), x := by
  rw [← L.edge_image, Finset.sum_image L.edge_inj.injOn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp [Labeling.B]

theorem natWeight_zero {n : ℕ} {a b : ℕ → ℕ} (h : 1 < n) : natWeight n a b 0 = a 1 + b 0 := by
  simp [natWeight, h]

theorem natWeight_mid {n : ℕ} {a b : ℕ → ℕ} (i j k : ℕ) (hi : i + 1 = j) (hk : j + 1 = k)
    (h : k < n) : natWeight n a b j = a i + a k + b i + b j := by
  subst hi hk
  unfold natWeight
  rw [if_pos (by omega : 0 < i + 1), if_pos h, Nat.add_sub_cancel]
  omega

theorem natWeight_last {n : ℕ} {a b : ℕ → ℕ} (i k : ℕ) (hi : i + 1 = k) (hk : k + 1 = n) :
    natWeight n a b k = a i + b i := by
  subst hi hk
  unfold natWeight
  rw [if_pos (by omega : 0 < i + 1), if_neg (by omega : ¬ (i + 1 + 1 < i + 1 + 1)),
    Nat.add_sub_cancel, Nat.add_zero]

theorem Labeling.adj_ne {n : ℕ} (L : Labeling n) (hL : L.IsLocalAntimagic) (k : ℕ)
    (hk : k + 1 < n) : natWeight n L.A L.B k ≠ natWeight n L.A L.B (k + 1) :=
  hL ⟨k, by omega⟩ ⟨k + 1, hk⟩ (pathGraph_adj.2 (Or.inl rfl))

/-! ## Lower bound 3 (Eq. (1) of the paper) -/

/-- The first three weights are pairwise distinct. -/
theorem Labeling.three_distinct {n : ℕ} (L : Labeling n) (hL : L.IsLocalAntimagic)
    (hn : 3 ≤ n) :
    natWeight n L.A L.B 0 ≠ natWeight n L.A L.B 1 ∧
      natWeight n L.A L.B 1 ≠ natWeight n L.A L.B 2 ∧
      natWeight n L.A L.B 0 ≠ natWeight n L.A L.B 2 := by
  refine ⟨L.adj_ne hL 0 (by omega), L.adj_ne hL 1 (by omega), ?_⟩
  rw [natWeight_zero (n := n) (a := L.A) (b := L.B) (by omega)]
  have hB0 := L.B_mem (k := 0) (by omega)
  have hB1 := L.B_mem (k := 1) (by omega)
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · rw [natWeight_last (n := n) (a := L.A) (b := L.B) 1 2 rfl (by omega)]
    have : L.B 0 ≠ L.B 1 := fun h => absurd (L.B_inj (by omega) (by omega) h) (by norm_num)
    omega
  · rw [natWeight_mid (n := n) (a := L.A) (b := L.B) 1 2 3 rfl rfl (by omega)]
    have hB2 := L.B_mem (k := 2) (by omega)
    have hA3 := L.A_mem (k := 3) (by omega)
    have : L.B 1 ≠ L.B 2 := fun h => absurd (L.B_inj (by omega) (by omega) h) (by norm_num)
    omega

/-- Eq. (1) of the paper: every super vertex total local antimagic labeling of `P_n`, `n ≥ 3`,
has at least three distinct weights. -/
theorem svtla_path_ge_three {n : ℕ} (hn : 3 ≤ n) (L : Labeling n)
    (hL : L.IsLocalAntimagic) : 3 ≤ L.numColors := by
  obtain ⟨d01, d12, d02⟩ := L.three_distinct hL hn
  unfold Labeling.numColors
  exact Finset.two_lt_card.2
    ⟨natWeight n L.A L.B 0, Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩,
      natWeight n L.A L.B 1, Finset.mem_image.2 ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩,
      natWeight n L.A L.B 2, Finset.mem_image.2 ⟨⟨2, by omega⟩, Finset.mem_univ _, rfl⟩,
      d01, d02, d12⟩

theorem mem_of_card_le_three {s : Finset ℕ} {x y z t : ℕ} (hs : s.card ≤ 3) (hx : x ∈ s)
    (hy : y ∈ s) (hz : z ∈ s) (ht : t ∈ s) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    t = x ∨ t = y ∨ t = z := by
  by_contra h
  simp only [not_or] at h
  have hsub : ({t, x, y, z} : Finset ℕ) ⊆ s := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [ht, hx, hy, hz]
  have h4 : ({t, x, y, z} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1, h.2.2]),
      Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have := Finset.card_le_card hsub
  omega

/-- With at most three colours and three distinct weights at `i, j, l`, every weight is one
of them. -/
theorem Labeling.mem_three {n : ℕ} (L : Labeling n) (hc : L.numColors ≤ 3) {i j l k : ℕ}
    (hi : i < n) (hj : j < n) (hl : l < n) (hk : k < n)
    (dij : natWeight n L.A L.B i ≠ natWeight n L.A L.B j)
    (djl : natWeight n L.A L.B j ≠ natWeight n L.A L.B l)
    (dil : natWeight n L.A L.B i ≠ natWeight n L.A L.B l) :
    natWeight n L.A L.B k = natWeight n L.A L.B i ∨ natWeight n L.A L.B k = natWeight n L.A L.B j ∨
      natWeight n L.A L.B k = natWeight n L.A L.B l := by
  have mem : ∀ m (hm : m < n), natWeight n L.A L.B m ∈ Finset.univ.image L.weight :=
    fun m hm => Finset.mem_image.2 ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
  exact mem_of_card_le_three hc (mem i hi) (mem j hj) (mem l hl) (mem k hk) dij dil djl

/-! ## `P_7` needs four colours

Write `wₖ = natWeight 7 L.A L.B k`. `p7_facts` collects the arithmetic facts about the weights;
`svtla_path_seven_ge_four` then argues on the weights alone. -/

theorem p7_interior {w x y u v : ℕ} (hw : w = x + y + u + v) (h1 : 3 ≤ x + y)
    (h2 : 2 * 7 + 3 ≤ u + v) : 20 ≤ w := by omega

theorem p7_end {w x u : ℕ} (hw : w = x + u) (hx : x ≤ 7) (hu : u ≤ 2 * 7 - 1) : w ≤ 20 := by
  omega

theorem p7_parity {w0 w2 w4 w6 a1 a3 a5 b0 b1 b2 b3 b4 b5 : ℕ} (h0 : w0 = a1 + b0)
    (h2 : w2 = a1 + a3 + b1 + b2) (h4 : w4 = a3 + a5 + b3 + b4) (h6 : w6 = a5 + b5)
    (hs : b0 + b1 + b2 + b3 + b4 + b5 = 63) : (w0 + w2 + w4 + w6) % 2 = 1 := by omega

theorem p7_left {w0 w1 w2 a0 a1 a2 a3 b0 b1 b2 : ℕ} (e0 : w0 = a1 + b0)
    (e1 : w1 = a0 + a2 + b0 + b1) (e2 : w2 = a1 + a3 + b1 + b2) (ha1 : a1 ≤ 7)
    (hb0 : b0 ≤ 2 * 7 - 1) (s1 : 3 ≤ a0 + a2) (hb1 : 7 + 1 ≤ b1) (ha3 : 1 ≤ a3)
    (t2 : 2 * 7 + 3 ≤ b1 + b2) : w0 < 20 ∨ (24 ≤ w1 ∧ 25 ≤ w2) := by omega

theorem p7_ends {w0 w6 a1 a5 b0 b5 : ℕ} (e0 : w0 = a1 + b0) (e6 : w6 = a5 + b5) (ha1 : a1 ≤ 7)
    (ha5 : a5 ≤ 7) (hb0 : b0 ≤ 2 * 7 - 1) (hb5 : b5 ≤ 2 * 7 - 1) (h : a1 ≠ a5) :
    w0 < 20 ∨ w6 < 20 := by omega

theorem p7_right {w4 w6 a3 a5 b3 b4 b5 : ℕ} (e4 : w4 = a3 + a5 + b3 + b4) (e6 : w6 = a5 + b5)
    (ha3 : 1 ≤ a3) (hb5 : b5 ≤ 2 * 7 - 1) (t4 : 2 * 7 + 3 ≤ b3 + b4) :
    w6 < 20 ∨ 25 ≤ w4 := by omega

theorem Labeling.p7_sumB (L : Labeling 7) :
    L.B 0 + L.B 1 + L.B 2 + L.B 3 + L.B 4 + L.B 5 = 63 := by
  have hI : ∑ x ∈ Finset.Icc (7 + 1) (2 * 7 - 1), x = 63 := by decide +kernel
  have h := L.sum_B
  rw [hI] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  omega

theorem Labeling.p7_facts (L : Labeling 7) :
    20 ≤ natWeight 7 L.A L.B 1 ∧ 20 ≤ natWeight 7 L.A L.B 2 ∧ 20 ≤ natWeight 7 L.A L.B 3 ∧
    20 ≤ natWeight 7 L.A L.B 4 ∧ 20 ≤ natWeight 7 L.A L.B 5 ∧
    natWeight 7 L.A L.B 0 ≤ 20 ∧ natWeight 7 L.A L.B 6 ≤ 20 ∧
    (natWeight 7 L.A L.B 0 + natWeight 7 L.A L.B 2 + natWeight 7 L.A L.B 4 +
      natWeight 7 L.A L.B 6) % 2 = 1 ∧
    (natWeight 7 L.A L.B 0 < 20 ∨
      (24 ≤ natWeight 7 L.A L.B 1 ∧ 25 ≤ natWeight 7 L.A L.B 2)) ∧
    (natWeight 7 L.A L.B 0 < 20 ∨ natWeight 7 L.A L.B 6 < 20) ∧
    (natWeight 7 L.A L.B 6 < 20 ∨ 25 ≤ natWeight 7 L.A L.B 4) := by
  have e0 : natWeight 7 L.A L.B 0 = L.A 1 + L.B 0 := natWeight_zero (by norm_num)
  have e1 : natWeight 7 L.A L.B 1 = L.A 0 + L.A 2 + L.B 0 + L.B 1 :=
    natWeight_mid 0 1 2 rfl rfl (by norm_num)
  have e2 : natWeight 7 L.A L.B 2 = L.A 1 + L.A 3 + L.B 1 + L.B 2 :=
    natWeight_mid 1 2 3 rfl rfl (by norm_num)
  have e3 : natWeight 7 L.A L.B 3 = L.A 2 + L.A 4 + L.B 2 + L.B 3 :=
    natWeight_mid 2 3 4 rfl rfl (by norm_num)
  have e4 : natWeight 7 L.A L.B 4 = L.A 3 + L.A 5 + L.B 3 + L.B 4 :=
    natWeight_mid 3 4 5 rfl rfl (by norm_num)
  have e5 : natWeight 7 L.A L.B 5 = L.A 4 + L.A 6 + L.B 4 + L.B 5 :=
    natWeight_mid 4 5 6 rfl rfl (by norm_num)
  have e6 : natWeight 7 L.A L.B 6 = L.A 5 + L.B 5 := natWeight_last 5 6 rfl rfl
  have hA1 := L.A_mem (k := 1) (by norm_num)
  have hA3 := L.A_mem (k := 3) (by norm_num)
  have hA5 := L.A_mem (k := 5) (by norm_num)
  have hB0 := L.B_mem (k := 0) (by norm_num)
  have hB1 := L.B_mem (k := 1) (by norm_num)
  have hB5 := L.B_mem (k := 5) (by norm_num)
  have s1 := L.A_pair (i := 0) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have s2 := L.A_pair (i := 1) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have s3 := L.A_pair (i := 2) (j := 4) (by norm_num) (by norm_num) (by norm_num)
  have s4 := L.A_pair (i := 3) (j := 5) (by norm_num) (by norm_num) (by norm_num)
  have s5 := L.A_pair (i := 4) (j := 6) (by norm_num) (by norm_num) (by norm_num)
  have t1 := L.B_pair (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  have t2 := L.B_pair (i := 1) (j := 2) (by norm_num) (by norm_num) (by norm_num)
  have t3 := L.B_pair (i := 2) (j := 3) (by norm_num) (by norm_num) (by norm_num)
  have t4 := L.B_pair (i := 3) (j := 4) (by norm_num) (by norm_num) (by norm_num)
  have t5 := L.B_pair (i := 4) (j := 5) (by norm_num) (by norm_num) (by norm_num)
  have a15 : L.A 1 ≠ L.A 5 := fun h => absurd (L.A_inj (by norm_num) (by norm_num) h) (by norm_num)
  exact ⟨p7_interior e1 s1 t1, p7_interior e2 s2 t2, p7_interior e3 s3 t3,
    p7_interior e4 s4 t4, p7_interior e5 s5 t5, p7_end e0 hA1.2 hB0.2, p7_end e6 hA5.2 hB5.2,
    p7_parity e0 e2 e4 e6 L.p7_sumB,
    p7_left e0 e1 e2 hA1.2 hB0.2 s1 hB1.1 hA3.1 t2,
    p7_ends e0 e6 hA1.2 hA5.2 hB0.2 hB5.2 a15,
    p7_right e4 e6 hA3.1 hB5.2 t4⟩

/-- The hand proof: interior weights are at least `20`, end weights at most `20`, and the
even-indexed (0-based) weights satisfy `w₀ + w₂ + w₄ + w₆ = 2(a₁ + a₃ + a₅) + 63`, which is
odd. -/
theorem svtla_path_seven_ge_four (L : Labeling 7) (hL : L.IsLocalAntimagic) :
    4 ≤ L.numColors := by
  by_contra hlt
  have hc : L.numColors ≤ 3 := by omega
  obtain ⟨d01, d12, d02⟩ := L.three_distinct hL (by norm_num)
  have mem : ∀ k < 7, natWeight 7 L.A L.B k = natWeight 7 L.A L.B 0 ∨
      natWeight 7 L.A L.B k = natWeight 7 L.A L.B 1 ∨
      natWeight 7 L.A L.B k = natWeight 7 L.A L.B 2 :=
    fun k hk => L.mem_three hc (by norm_num) (by norm_num) (by norm_num) hk d01 d12 d02
  have a23 : natWeight 7 L.A L.B 2 ≠ natWeight 7 L.A L.B 3 := L.adj_ne hL 2 (by norm_num)
  have a34 : natWeight 7 L.A L.B 3 ≠ natWeight 7 L.A L.B 4 := L.adj_ne hL 3 (by norm_num)
  have a45 : natWeight 7 L.A L.B 4 ≠ natWeight 7 L.A L.B 5 := L.adj_ne hL 4 (by norm_num)
  have a56 : natWeight 7 L.A L.B 5 ≠ natWeight 7 L.A L.B 6 := L.adj_ne hL 5 (by norm_num)
  obtain ⟨i1, i2, i3, i4, i5, f0, f6, par, hl, he, hr⟩ := L.p7_facts
  rcases mem 3 (by norm_num) with h3 | h3 | h3 <;>
  rcases mem 4 (by norm_num) with h4 | h4 | h4 <;>
  rcases mem 5 (by norm_num) with h5 | h5 | h5 <;>
  rcases mem 6 (by norm_num) with h6 | h6 | h6 <;>
  first
  | exact absurd h3.symm a23
  | exact absurd (h3.trans h4.symm) a34
  | exact absurd (h4.trans h5.symm) a45
  | exact absurd (h5.trans h6.symm) a56
  | (clear a23 a34 a45 a56 d01 d12 d02 mem hc hlt hL; omega)

/-! ## Upper bounds from explicit labelings -/

/-- Labels on `ℕ`-indices that define a super vertex total labeling of `P_n`. -/
structure Valid (n : ℕ) (a b : ℕ → ℕ) : Prop where
  a_mem : ∀ k < n, 1 ≤ a k ∧ a k ≤ n
  a_inj : ∀ i < n, ∀ j < n, a i = a j → i = j
  b_mem : ∀ k < n - 1, n + 1 ≤ b k ∧ b k ≤ 2 * n - 1
  b_inj : ∀ i < n - 1, ∀ j < n - 1, b i = b j → i = j

/-- The labeling of `P_n` given by valid `ℕ`-indexed labels. -/
def Labeling.ofValid {n : ℕ} {a b : ℕ → ℕ} (hv : Valid n a b) : Labeling n where
  vtx v := a v
  edge e := b e
  vtx_inj x y h := Fin.ext (hv.a_inj x x.isLt y y.isLt h)
  vtx_mem v := Finset.mem_Icc.2 (hv.a_mem v v.isLt)
  edge_inj x y h := Fin.ext (hv.b_inj x x.isLt y y.isLt h)
  edge_mem e := Finset.mem_Icc.2 (hv.b_mem e e.isLt)

theorem natWeight_congr {n : ℕ} {a b a' b' : ℕ → ℕ} {k : ℕ} (hk : k < n)
    (ha : ∀ i < n, a i = a' i) (hb : ∀ i < n - 1, b i = b' i) :
    natWeight n a b k = natWeight n a' b' k := by
  unfold natWeight
  split_ifs
  · rw [ha (k - 1) (by omega), hb (k - 1) (by omega), ha (k + 1) (by omega), hb k (by omega)]
  · rw [ha (k - 1) (by omega), hb (k - 1) (by omega)]
  · rw [ha (k + 1) (by omega), hb k (by omega)]
  · rfl

theorem weight_ofValid {n : ℕ} {a b : ℕ → ℕ} (hv : Valid n a b) (v : Fin n) :
    (Labeling.ofValid hv).weight v = natWeight n a b v := by
  unfold Labeling.weight
  apply natWeight_congr v.isLt
  · intro i hi
    simp [Labeling.A, Labeling.ofValid, hi]
  · intro i hi
    simp [Labeling.B, Labeling.ofValid, hi]

theorem exists_of_valid {n : ℕ} {a b : ℕ → ℕ} (hv : Valid n a b)
    (hp : ∀ k < n - 1, natWeight n a b k ≠ natWeight n a b (k + 1))
    (S : Finset ℕ) (hS : ∀ k < n, natWeight n a b k ∈ S) {m : ℕ} (hm : S.card ≤ m) :
    ∃ L : Labeling n, L.IsLocalAntimagic ∧ L.numColors ≤ m := by
  refine ⟨Labeling.ofValid hv, ?_, ?_⟩
  · intro u v huv
    rw [pathGraph_adj] at huv
    rw [weight_ofValid, weight_ofValid]
    have hu := u.isLt
    have hv' := v.isLt
    rcases huv with h | h
    · rw [← h]
      exact hp u (by omega)
    · rw [← h]
      exact (hp v (by omega)).symm
  · unfold Labeling.numColors
    refine le_trans (Finset.card_le_card ?_) hm
    intro x hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    rw [weight_ofValid]
    exact hS v v.isLt

/-- List-backed labels for the finitely many small cases. -/
def lst (l : List ℕ) (k : ℕ) : ℕ := l.getD k 0

theorem small_three_3 : ∃ L : Labeling 3, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := lst [1, 2, 3]) (b := lst [4, 5])
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) {6, 7, 13} (by decide +kernel) Finset.card_le_three

theorem small_three_5 : ∃ L : Labeling 5, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := lst [1, 4, 2, 5, 3]) (b := lst [7, 9, 8, 6])
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) {11, 19, 26} (by decide +kernel) Finset.card_le_three

theorem small_three_6 : ∃ L : Labeling 6, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := lst [1, 6, 2, 3, 4, 5]) (b := lst [8, 11, 7, 9, 10])
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) {14, 22, 27} (by decide +kernel) Finset.card_le_three

theorem small_three_9 : ∃ L : Labeling 9, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := lst [1, 6, 8, 2, 5, 7, 4, 3, 9]) (b := lst [12, 17, 11, 14, 13, 16, 10, 15])
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) {18, 36, 38} (by decide +kernel) Finset.card_le_three

theorem small_three_10 : ∃ L : Labeling 10, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := lst [6, 1, 10, 7, 3, 5, 9, 8, 2, 4])
    (b := lst [12, 16, 18, 13, 17, 15, 14, 19, 11])
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) {13, 42, 44} (by decide +kernel) Finset.card_le_three

theorem small_three_11 : ∃ L : Labeling 11, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := lst [1, 11, 9, 3, 5, 2, 8, 4, 6, 10, 7])
    (b := lst [19, 15, 18, 12, 13, 21, 17, 16, 14, 20])
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) {30, 44, 47} (by decide +kernel) Finset.card_le_three

theorem small_three_15 : ∃ L : Labeling 15, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := lst [5, 15, 9, 8, 13, 2, 6, 7, 12, 11, 3, 1, 10, 14, 4])
    (b := lst [28, 18, 21, 17, 16, 27, 24, 20, 22, 25, 23, 26, 19, 29])
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) {43, 60, 62} (by decide +kernel) Finset.card_le_three

/-- The labeling `a = (1,3,6,4,5,2,7)`, `b = (8,12,13,10,11,9)` of `P_7`, with weights
`(11,27,32,34,27,32,11)`. -/
theorem seven_four : ∃ L : Labeling 7, L.IsLocalAntimagic ∧ L.numColors ≤ 4 :=
  exists_of_valid (a := lst [1, 3, 6, 4, 5, 2, 7]) (b := lst [8, 12, 13, 10, 11, 9])
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) {11, 27, 32, 34} (by decide +kernel) (by decide +kernel)

/-! ## Four periodic families

Each family has a period-4 middle and fixed windows at both ends; see `PROOF.md`. `fra n k` and
`frb n k` are the labels of vertex `k` and edge `k` (0-based), and `frw n k` is the weight of
vertex `k`. -/

/-! ### Family F0: `n % 4 = 0`, `4 ≤ n` -/

/-- Family F0: label of vertex `k` (0-based). -/
def f0a (_n k : ℕ) : ℕ :=
  if k % 4 = 0 then k + 1 else if k % 4 = 1 then k + 1 else
  if k % 4 = 2 then k + 2 else k

theorem f0a_l0 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) :
    f0a n 0 = 0 + 1 := by
  unfold f0a
  rw [if_pos (show 0 % 4 = 0 by omega)]

theorem f0a_l1 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) :
    f0a n 1 = 1 + 1 := by
  unfold f0a
  rw [if_neg (show ¬ (1 % 4 = 0) by omega),
    if_pos (show 1 % 4 = 1 by omega)]

theorem f0a_r1 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_hk : k + 1 = n) :
    f0a n k = k := by
  unfold f0a
  rw [if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f0a_r2 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_hk : k + 2 = n) :
    f0a n k = k + 2 := by
  unfold f0a
  rw [if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f0a_m0 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_h1 : 0 ≤ k) (_h2 : k + 1 ≤ n)
    (_h3 : k % 4 = 0) :
    f0a n k = k + 1 := by
  unfold f0a
  rw [if_pos (show k % 4 = 0 by omega)]

theorem f0a_m1 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_h1 : 0 ≤ k) (_h2 : k + 1 ≤ n)
    (_h3 : k % 4 = 1) :
    f0a n k = k + 1 := by
  unfold f0a
  rw [if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f0a_m2 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_h1 : 0 ≤ k) (_h2 : k + 1 ≤ n)
    (_h3 : k % 4 = 2) :
    f0a n k = k + 2 := by
  unfold f0a
  rw [if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f0a_m3 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_h1 : 0 ≤ k) (_h2 : k + 1 ≤ n)
    (_h3 : k % 4 = 3) :
    f0a n k = k := by
  unfold f0a
  rw [if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f0a_spec {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) (k : ℕ) (hk : k < n) :
    (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 0 ∧ f0a n k = k + 1) ∨
    (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 1 ∧ f0a n k = k + 1) ∨
    (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 2 ∧ f0a n k = k + 2) ∨
    (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 3 ∧ f0a n k = k) := by
  have hc : (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 0) ∨
      (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 1) ∨
      (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 2) ∨
      (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 3) := by omega
  rcases hc with h | h | h | h
  · exact Or.inl ⟨h.1, h.2.1, h.2.2, f0a_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f0a_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f0a_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| ⟨h.1, h.2.1, h.2.2, f0a_m3 hn hr k h.1 h.2.1 h.2.2⟩

theorem f0a_inj {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) :
    ∀ i < n, ∀ j < n, f0a n i = f0a n j → i = j := by
  intro i hi j hj h
  rcases f0a_spec hn hr i hi with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
  rcases f0a_spec hn hr j hj with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ <;> omega

theorem f0a_mem {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) :
    ∀ k < n, 1 ≤ f0a n k ∧ f0a n k ≤ n := by
  intro k hk
  rcases f0a_spec hn hr k hk with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> constructor <;> omega

/-- Family F0: label of edge `k` (0-based). -/
def f0b (n k : ℕ) : ℕ :=
  if k % 4 = 0 then 2 * n - (k + 1) else if k % 4 = 1 then 2 * n - (k + 1) else
  if k % 4 = 2 then 2 * n - (k + 1) else 2 * n - (k + 1)

theorem f0b_l0 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) :
    f0b n 0 = 2 * n - (0 + 1) := by
  unfold f0b
  rw [if_pos (show 0 % 4 = 0 by omega)]

theorem f0b_r2 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_hk : k + 2 = n) :
    f0b n k = 2 * n - (k + 1) := by
  unfold f0b
  rw [if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f0b_m0 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_h1 : 0 ≤ k) (_h2 : k + 1 ≤ n)
    (_h3 : k % 4 = 0) :
    f0b n k = 2 * n - (k + 1) := by
  unfold f0b
  rw [if_pos (show k % 4 = 0 by omega)]

theorem f0b_m1 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_h1 : 0 ≤ k) (_h2 : k + 1 ≤ n)
    (_h3 : k % 4 = 1) :
    f0b n k = 2 * n - (k + 1) := by
  unfold f0b
  rw [if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f0b_m2 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_h1 : 0 ≤ k) (_h2 : k + 1 ≤ n)
    (_h3 : k % 4 = 2) :
    f0b n k = 2 * n - (k + 1) := by
  unfold f0b
  rw [if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f0b_m3 {n : ℕ} (_hn : 4 ≤ n) (_hr : n % 4 = 0) (k : ℕ) (_h1 : 0 ≤ k) (_h2 : k + 1 ≤ n)
    (_h3 : k % 4 = 3) :
    f0b n k = 2 * n - (k + 1) := by
  unfold f0b
  rw [if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f0b_spec {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) (k : ℕ) (hk : k < n - 1) :
    (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 0 ∧ f0b n k = 2 * n - (k + 1)) ∨
    (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 1 ∧ f0b n k = 2 * n - (k + 1)) ∨
    (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 2 ∧ f0b n k = 2 * n - (k + 1)) ∨
    (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 3 ∧ f0b n k = 2 * n - (k + 1)) := by
  have hc : (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 0) ∨
      (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 1) ∨
      (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 2) ∨
      (0 ≤ k ∧ k + 1 ≤ n ∧ k % 4 = 3) := by omega
  rcases hc with h | h | h | h
  · exact Or.inl ⟨h.1, h.2.1, h.2.2, f0b_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f0b_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f0b_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| ⟨h.1, h.2.1, h.2.2, f0b_m3 hn hr k h.1 h.2.1 h.2.2⟩

theorem f0b_inj {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) :
    ∀ i < n - 1, ∀ j < n - 1, f0b n i = f0b n j → i = j := by
  intro i hi j hj h
  rcases f0b_spec hn hr i hi with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
  rcases f0b_spec hn hr j hj with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ <;> omega

theorem f0b_mem {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) :
    ∀ k < n - 1, n + 1 ≤ f0b n k ∧ f0b n k ≤ 2 * n - 1 := by
  intro k hk
  rcases f0b_spec hn hr k hk with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> constructor <;> omega

theorem f0w_l0 {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) : natWeight n (f0a n) (f0b n) 0 = 2 * n + 1 := by
  rw [natWeight_zero (n := n) (a := f0a n) (b := f0b n) (by omega)]
  have := f0a_l1 hn hr
  have := f0b_l0 hn hr
  omega

theorem f0w_m0 {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) (k : ℕ) (h1 : 1 ≤ k) (h2 : k + 2 ≤ n)
    (h3 : k % 4 = 0) : natWeight n (f0a n) (f0b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f0a n) (b := f0b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f0a_m3 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f0a_m1 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f0b_m3 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f0b_m0 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f0w_m1 {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) (k : ℕ) (h1 : 1 ≤ k) (h2 : k + 2 ≤ n)
    (h3 : k % 4 = 1) : natWeight n (f0a n) (f0b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f0a n) (b := f0b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f0a_m0 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f0a_m2 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f0b_m0 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f0b_m1 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f0w_m2 {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) (k : ℕ) (h1 : 1 ≤ k) (h2 : k + 2 ≤ n)
    (h3 : k % 4 = 2) : natWeight n (f0a n) (f0b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f0a n) (b := f0b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f0a_m1 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f0a_m3 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f0b_m1 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f0b_m2 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f0w_m3 {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) (k : ℕ) (h1 : 1 ≤ k) (h2 : k + 2 ≤ n)
    (h3 : k % 4 = 3) : natWeight n (f0a n) (f0b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f0a n) (b := f0b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f0a_m2 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f0a_m0 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f0b_m2 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f0b_m3 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f0w_r1 {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) (k : ℕ) (hk : k + 1 = n) :
    natWeight n (f0a n) (f0b n) k = 2 * n + 1 := by
  rw [natWeight_last (n := n) (a := f0a n) (b := f0b n) (k - 1) k (by omega) hk]
  have := f0a_r2 hn hr (k - 1) (by omega)
  have := f0b_r2 hn hr (k - 1) (by omega)
  omega

theorem f0w_spec {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) (k : ℕ) (hk : k < n) :
    (k = 0 ∧ natWeight n (f0a n) (f0b n) k = 2 * n + 1) ∨
    (1 ≤ k ∧ k + 2 ≤ n ∧ k % 4 = 0 ∧ natWeight n (f0a n) (f0b n) k = 4 * n) ∨
    (1 ≤ k ∧ k + 2 ≤ n ∧ k % 4 = 1 ∧ natWeight n (f0a n) (f0b n) k = 4 * n + 2) ∨
    (1 ≤ k ∧ k + 2 ≤ n ∧ k % 4 = 2 ∧ natWeight n (f0a n) (f0b n) k = 4 * n) ∨
    (1 ≤ k ∧ k + 2 ≤ n ∧ k % 4 = 3 ∧ natWeight n (f0a n) (f0b n) k = 4 * n + 2) ∨
    (k + 1 = n ∧ natWeight n (f0a n) (f0b n) k = 2 * n + 1) := by
  have hc : k = 0 ∨
      (1 ≤ k ∧ k + 2 ≤ n ∧ k % 4 = 0) ∨
      (1 ≤ k ∧ k + 2 ≤ n ∧ k % 4 = 1) ∨
      (1 ≤ k ∧ k + 2 ≤ n ∧ k % 4 = 2) ∨
      (1 ≤ k ∧ k + 2 ≤ n ∧ k % 4 = 3) ∨
      k + 1 = n := by omega
  rcases hc with h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f0w_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f0w_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f0w_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f0w_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f0w_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f0w_r1 hn hr k h⟩

theorem f0_three {n : ℕ} (hn : 4 ≤ n) (hr : n % 4 = 0) :
    ∃ L : Labeling n, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := f0a n) (b := f0b n)
    ⟨f0a_mem hn hr, f0a_inj hn hr, f0b_mem hn hr, f0b_inj hn hr⟩
    (fun k hk => by
      rcases f0w_spec hn hr k (by omega) with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ <;>
      rcases f0w_spec hn hr (k + 1) (by omega) with ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ <;> omega)
    ({2 * n + 1, 4 * n, 4 * n + 2} : Finset ℕ)
    (fun k hk => by
      rcases f0w_spec hn hr k hk with ⟨-, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, hw⟩ <;> rw [hw] <;> simp)
    Finset.card_le_three

/-! ### Family F1: `n % 4 = 1`, `13 ≤ n` -/

/-- Family F1: label of vertex `k` (0-based). -/
def f1a (n k : ℕ) : ℕ :=
  if k = 0 then 1 else
  if k = 1 then n - 3 else
  if k = 2 then n - 1 else
  if k = 3 then 2 else
  if k + 1 = n then n else
  if k + 2 = n then 3 else
  if k + 3 = n then 4 else
  if k + 4 = n then n - 2 else
  if k % 4 = 0 then k + 1 else if k % 4 = 1 then k + 2 else
  if k % 4 = 2 then k + 2 else k - 1

theorem f1a_l0 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1a n 0 = 1 := by
  unfold f1a
  rw [if_pos (show 0 = 0 by omega)]

theorem f1a_l1 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1a n 1 = n - 3 := by
  unfold f1a
  rw [if_neg (show ¬ (1 = 0) by omega),
    if_pos (show 1 = 1 by omega)]

theorem f1a_l2 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1a n 2 = n - 1 := by
  unfold f1a
  rw [if_neg (show ¬ (2 = 0) by omega),
    if_neg (show ¬ (2 = 1) by omega),
    if_pos (show 2 = 2 by omega)]

theorem f1a_l3 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1a n 3 = 2 := by
  unfold f1a
  rw [if_neg (show ¬ (3 = 0) by omega),
    if_neg (show ¬ (3 = 1) by omega),
    if_neg (show ¬ (3 = 2) by omega),
    if_pos (show 3 = 3 by omega)]

theorem f1a_l4 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1a n 4 = 4 + 1 := by
  unfold f1a
  rw [if_neg (show ¬ (4 = 0) by omega),
    if_neg (show ¬ (4 = 1) by omega),
    if_neg (show ¬ (4 = 2) by omega),
    if_neg (show ¬ (4 = 3) by omega),
    if_neg (show ¬ (4 + 1 = n) by omega),
    if_neg (show ¬ (4 + 2 = n) by omega),
    if_neg (show ¬ (4 + 3 = n) by omega),
    if_neg (show ¬ (4 + 4 = n) by omega),
    if_pos (show 4 % 4 = 0 by omega)]

theorem f1a_l5 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1a n 5 = 5 + 2 := by
  unfold f1a
  rw [if_neg (show ¬ (5 = 0) by omega),
    if_neg (show ¬ (5 = 1) by omega),
    if_neg (show ¬ (5 = 2) by omega),
    if_neg (show ¬ (5 = 3) by omega),
    if_neg (show ¬ (5 + 1 = n) by omega),
    if_neg (show ¬ (5 + 2 = n) by omega),
    if_neg (show ¬ (5 + 3 = n) by omega),
    if_neg (show ¬ (5 + 4 = n) by omega),
    if_neg (show ¬ (5 % 4 = 0) by omega),
    if_pos (show 5 % 4 = 1 by omega)]

theorem f1a_r1 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 1 = n) :
    f1a n k = n := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_pos (show k + 1 = n by omega)]

theorem f1a_r2 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 2 = n) :
    f1a n k = 3 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_pos (show k + 2 = n by omega)]

theorem f1a_r3 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 3 = n) :
    f1a n k = 4 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_pos (show k + 3 = n by omega)]

theorem f1a_r4 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 4 = n) :
    f1a n k = n - 2 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_pos (show k + 4 = n by omega)]

theorem f1a_r5 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 5 = n) :
    f1a n k = k + 1 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_pos (show k % 4 = 0 by omega)]

theorem f1a_r6 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 6 = n) :
    f1a n k = k - 1 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f1a_r7 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 7 = n) :
    f1a n k = k + 2 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f1a_m0 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 0) :
    f1a n k = k + 1 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_pos (show k % 4 = 0 by omega)]

theorem f1a_m1 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 1) :
    f1a n k = k + 2 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f1a_m2 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 2) :
    f1a n k = k + 2 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f1a_m3 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 3) :
    f1a n k = k - 1 := by
  unfold f1a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f1a_spec {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (hk : k < n) :
    (k = 0 ∧ f1a n k = 1) ∨
    (k = 1 ∧ f1a n k = n - 3) ∨
    (k = 2 ∧ f1a n k = n - 1) ∨
    (k = 3 ∧ f1a n k = 2) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 0 ∧ f1a n k = k + 1) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 1 ∧ f1a n k = k + 2) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 2 ∧ f1a n k = k + 2) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 3 ∧ f1a n k = k - 1) ∨
    (k + 1 = n ∧ f1a n k = n) ∨
    (k + 2 = n ∧ f1a n k = 3) ∨
    (k + 3 = n ∧ f1a n k = 4) ∨
    (k + 4 = n ∧ f1a n k = n - 2) ∨
    (k + 5 = n ∧ f1a n k = k + 1) := by
  have hc : k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 0) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 1) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 2) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 3) ∨
      k + 1 = n ∨
      k + 2 = n ∨
      k + 3 = n ∨
      k + 4 = n ∨
      k + 5 = n := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f1a_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h, by subst h; exact f1a_l1 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f1a_l2 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f1a_l3 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1a_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1a_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1a_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1a_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1a_r1 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1a_r2 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1a_r3 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1a_r4 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f1a_r5 hn hr k h⟩

theorem f1a_inj {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) :
    ∀ i < n, ∀ j < n, f1a n i = f1a n j → i = j := by
  intro i hi j hj h
  rcases f1a_spec hn hr i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases f1a_spec hn hr j hj with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> omega

theorem f1a_mem {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) :
    ∀ k < n, 1 ≤ f1a n k ∧ f1a n k ≤ n := by
  intro k hk
  rcases f1a_spec hn hr k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega

/-- Family F1: label of edge `k` (0-based). -/
def f1b (n k : ℕ) : ℕ :=
  if k = 0 then n + 3 else
  if k = 1 then 2 * n - 1 else
  if k = 2 then n + 2 else
  if k = 3 then 2 * n - 4 else
  if k + 2 = n then 2 * n - 3 else
  if k + 3 = n then n + 1 else
  if k + 4 = n then 2 * n - 2 else
  if k + 5 = n then n + 4 else
  if k % 4 = 0 then 2 * n - (k + 1) else if k % 4 = 1 then 2 * n - (k + 1) else
  if k % 4 = 2 then 2 * n - (k + 1) else 2 * n - (k + 1)

theorem f1b_l0 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1b n 0 = n + 3 := by
  unfold f1b
  rw [if_pos (show 0 = 0 by omega)]

theorem f1b_l1 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1b n 1 = 2 * n - 1 := by
  unfold f1b
  rw [if_neg (show ¬ (1 = 0) by omega),
    if_pos (show 1 = 1 by omega)]

theorem f1b_l2 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1b n 2 = n + 2 := by
  unfold f1b
  rw [if_neg (show ¬ (2 = 0) by omega),
    if_neg (show ¬ (2 = 1) by omega),
    if_pos (show 2 = 2 by omega)]

theorem f1b_l3 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1b n 3 = 2 * n - 4 := by
  unfold f1b
  rw [if_neg (show ¬ (3 = 0) by omega),
    if_neg (show ¬ (3 = 1) by omega),
    if_neg (show ¬ (3 = 2) by omega),
    if_pos (show 3 = 3 by omega)]

theorem f1b_l4 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) :
    f1b n 4 = 2 * n - (4 + 1) := by
  unfold f1b
  rw [if_neg (show ¬ (4 = 0) by omega),
    if_neg (show ¬ (4 = 1) by omega),
    if_neg (show ¬ (4 = 2) by omega),
    if_neg (show ¬ (4 = 3) by omega),
    if_neg (show ¬ (4 + 2 = n) by omega),
    if_neg (show ¬ (4 + 3 = n) by omega),
    if_neg (show ¬ (4 + 4 = n) by omega),
    if_neg (show ¬ (4 + 5 = n) by omega),
    if_pos (show 4 % 4 = 0 by omega)]

theorem f1b_r2 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 2 = n) :
    f1b n k = 2 * n - 3 := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_pos (show k + 2 = n by omega)]

theorem f1b_r3 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 3 = n) :
    f1b n k = n + 1 := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_pos (show k + 3 = n by omega)]

theorem f1b_r4 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 4 = n) :
    f1b n k = 2 * n - 2 := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_pos (show k + 4 = n by omega)]

theorem f1b_r5 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 5 = n) :
    f1b n k = n + 4 := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_pos (show k + 5 = n by omega)]

theorem f1b_r6 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 6 = n) :
    f1b n k = 2 * n - (k + 1) := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f1b_r7 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_hk : k + 7 = n) :
    f1b n k = 2 * n - (k + 1) := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f1b_m0 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 0) :
    f1b n k = 2 * n - (k + 1) := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_pos (show k % 4 = 0 by omega)]

theorem f1b_m1 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 1) :
    f1b n k = 2 * n - (k + 1) := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f1b_m2 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 2) :
    f1b n k = 2 * n - (k + 1) := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f1b_m3 {n : ℕ} (_hn : 13 ≤ n) (_hr : n % 4 = 1) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 3) :
    f1b n k = 2 * n - (k + 1) := by
  unfold f1b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f1b_spec {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (hk : k < n - 1) :
    (k = 0 ∧ f1b n k = n + 3) ∨
    (k = 1 ∧ f1b n k = 2 * n - 1) ∨
    (k = 2 ∧ f1b n k = n + 2) ∨
    (k = 3 ∧ f1b n k = 2 * n - 4) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 0 ∧ f1b n k = 2 * n - (k + 1)) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 1 ∧ f1b n k = 2 * n - (k + 1)) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 2 ∧ f1b n k = 2 * n - (k + 1)) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 3 ∧ f1b n k = 2 * n - (k + 1)) ∨
    (k + 2 = n ∧ f1b n k = 2 * n - 3) ∨
    (k + 3 = n ∧ f1b n k = n + 1) ∨
    (k + 4 = n ∧ f1b n k = 2 * n - 2) ∨
    (k + 5 = n ∧ f1b n k = n + 4) := by
  have hc : k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 0) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 1) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 2) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 3) ∨
      k + 2 = n ∨
      k + 3 = n ∨
      k + 4 = n ∨
      k + 5 = n := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f1b_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h, by subst h; exact f1b_l1 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f1b_l2 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f1b_l3 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1b_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1b_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1b_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1b_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1b_r2 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1b_r3 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1b_r4 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f1b_r5 hn hr k h⟩

theorem f1b_inj {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) :
    ∀ i < n - 1, ∀ j < n - 1, f1b n i = f1b n j → i = j := by
  intro i hi j hj h
  rcases f1b_spec hn hr i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases f1b_spec hn hr j hj with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> omega

theorem f1b_mem {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) :
    ∀ k < n - 1, n + 1 ≤ f1b n k ∧ f1b n k ≤ 2 * n - 1 := by
  intro k hk
  rcases f1b_spec hn hr k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega

theorem f1w_l0 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) : natWeight n (f1a n) (f1b n) 0 = 2 * n := by
  rw [natWeight_zero (n := n) (a := f1a n) (b := f1b n) (by omega)]
  have := f1a_l1 hn hr
  have := f1b_l0 hn hr
  omega

theorem f1w_l1 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) : natWeight n (f1a n) (f1b n) 1 = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) 0 1 2 rfl rfl (by omega)]
  have := f1a_l0 hn hr
  have := f1a_l2 hn hr
  have := f1b_l0 hn hr
  have := f1b_l1 hn hr
  omega

theorem f1w_l2 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) : natWeight n (f1a n) (f1b n) 2 = 4 * n := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) 1 2 3 rfl rfl (by omega)]
  have := f1a_l1 hn hr
  have := f1a_l3 hn hr
  have := f1b_l1 hn hr
  have := f1b_l2 hn hr
  omega

theorem f1w_l3 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) : natWeight n (f1a n) (f1b n) 3 = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) 2 3 4 rfl rfl (by omega)]
  have := f1a_l2 hn hr
  have := f1a_l4 hn hr
  have := f1b_l2 hn hr
  have := f1b_l3 hn hr
  omega

theorem f1w_l4 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) : natWeight n (f1a n) (f1b n) 4 = 4 * n := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) 3 4 5 rfl rfl (by omega)]
  have := f1a_l3 hn hr
  have := f1a_l5 hn hr
  have := f1b_l3 hn hr
  have := f1b_l4 hn hr
  omega

theorem f1w_m0 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (h1 : 5 ≤ k) (h2 : k + 7 ≤ n)
    (h3 : k % 4 = 0) : natWeight n (f1a n) (f1b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f1a_m3 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f1a_m1 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f1b_m3 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f1b_m0 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f1w_m1 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (h1 : 5 ≤ k) (h2 : k + 7 ≤ n)
    (h3 : k % 4 = 1) : natWeight n (f1a n) (f1b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f1a_m0 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f1a_m2 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f1b_m0 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f1b_m1 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f1w_m2 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (h1 : 5 ≤ k) (h2 : k + 7 ≤ n)
    (h3 : k % 4 = 2) : natWeight n (f1a n) (f1b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f1a_m1 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f1a_m3 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f1b_m1 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f1b_m2 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f1w_m3 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (h1 : 5 ≤ k) (h2 : k + 7 ≤ n)
    (h3 : k % 4 = 3) : natWeight n (f1a n) (f1b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f1a_m2 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f1a_m0 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f1b_m2 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f1b_m3 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f1w_r1 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (hk : k + 1 = n) :
    natWeight n (f1a n) (f1b n) k = 2 * n := by
  rw [natWeight_last (n := n) (a := f1a n) (b := f1b n) (k - 1) k (by omega) hk]
  have := f1a_r2 hn hr (k - 1) (by omega)
  have := f1b_r2 hn hr (k - 1) (by omega)
  omega

theorem f1w_r2 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (hk : k + 2 = n) :
    natWeight n (f1a n) (f1b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f1a_r3 hn hr (k - 1) (by omega)
  have := f1a_r1 hn hr (k + 1) (by omega)
  have := f1b_r3 hn hr (k - 1) (by omega)
  have := f1b_r2 hn hr (k) (by omega)
  omega

theorem f1w_r3 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (hk : k + 3 = n) :
    natWeight n (f1a n) (f1b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f1a_r4 hn hr (k - 1) (by omega)
  have := f1a_r2 hn hr (k + 1) (by omega)
  have := f1b_r4 hn hr (k - 1) (by omega)
  have := f1b_r3 hn hr (k) (by omega)
  omega

theorem f1w_r4 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (hk : k + 4 = n) :
    natWeight n (f1a n) (f1b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f1a_r5 hn hr (k - 1) (by omega)
  have := f1a_r3 hn hr (k + 1) (by omega)
  have := f1b_r5 hn hr (k - 1) (by omega)
  have := f1b_r4 hn hr (k) (by omega)
  omega

theorem f1w_r5 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (hk : k + 5 = n) :
    natWeight n (f1a n) (f1b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f1a_r6 hn hr (k - 1) (by omega)
  have := f1a_r4 hn hr (k + 1) (by omega)
  have := f1b_r6 hn hr (k - 1) (by omega)
  have := f1b_r5 hn hr (k) (by omega)
  omega

theorem f1w_r6 {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (hk : k + 6 = n) :
    natWeight n (f1a n) (f1b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f1a n) (b := f1b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f1a_r7 hn hr (k - 1) (by omega)
  have := f1a_r5 hn hr (k + 1) (by omega)
  have := f1b_r7 hn hr (k - 1) (by omega)
  have := f1b_r6 hn hr (k) (by omega)
  omega

theorem f1w_spec {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) (k : ℕ) (hk : k < n) :
    (k = 0 ∧ natWeight n (f1a n) (f1b n) k = 2 * n) ∨
    (k = 1 ∧ natWeight n (f1a n) (f1b n) k = 4 * n + 2) ∨
    (k = 2 ∧ natWeight n (f1a n) (f1b n) k = 4 * n) ∨
    (k = 3 ∧ natWeight n (f1a n) (f1b n) k = 4 * n + 2) ∨
    (k = 4 ∧ natWeight n (f1a n) (f1b n) k = 4 * n) ∨
    (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 0 ∧ natWeight n (f1a n) (f1b n) k = 4 * n) ∨
    (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 1 ∧ natWeight n (f1a n) (f1b n) k = 4 * n + 2) ∨
    (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 2 ∧ natWeight n (f1a n) (f1b n) k = 4 * n) ∨
    (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 3 ∧ natWeight n (f1a n) (f1b n) k = 4 * n + 2) ∨
    (k + 1 = n ∧ natWeight n (f1a n) (f1b n) k = 2 * n) ∨
    (k + 2 = n ∧ natWeight n (f1a n) (f1b n) k = 4 * n + 2) ∨
    (k + 3 = n ∧ natWeight n (f1a n) (f1b n) k = 4 * n) ∨
    (k + 4 = n ∧ natWeight n (f1a n) (f1b n) k = 4 * n + 2) ∨
    (k + 5 = n ∧ natWeight n (f1a n) (f1b n) k = 4 * n) ∨
    (k + 6 = n ∧ natWeight n (f1a n) (f1b n) k = 4 * n + 2) := by
  have hc : k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      k = 4 ∨
      (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 0) ∨
      (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 1) ∨
      (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 2) ∨
      (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 3) ∨
      k + 1 = n ∨
      k + 2 = n ∨
      k + 3 = n ∨
      k + 4 = n ∨
      k + 5 = n ∨
      k + 6 = n := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f1w_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h, by subst h; exact f1w_l1 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f1w_l2 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f1w_l3 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f1w_l4 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1w_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1w_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1w_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f1w_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1w_r1 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1w_r2 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1w_r3 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1w_r4 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f1w_r5 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f1w_r6 hn hr k h⟩

theorem f1_three {n : ℕ} (hn : 13 ≤ n) (hr : n % 4 = 1) :
    ∃ L : Labeling n, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := f1a n) (b := f1b n)
    ⟨f1a_mem hn hr, f1a_inj hn hr, f1b_mem hn hr, f1b_inj hn hr⟩
    (fun k hk => by
      rcases f1w_spec hn hr k (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases f1w_spec hn hr (k + 1) (by omega) with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> omega)
    ({2 * n, 4 * n, 4 * n + 2} : Finset ℕ)
    (fun k hk => by
      rcases f1w_spec hn hr k hk with ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ <;> rw [hw] <;> simp)
    Finset.card_le_three

/-! ### Family F2: `n % 4 = 2`, `14 ≤ n` -/

/-- Family F2: label of vertex `k` (0-based). -/
def f2a (n k : ℕ) : ℕ :=
  if k = 0 then n - 4 else
  if k = 1 then 1 else
  if k = 2 then n else
  if k = 3 then n - 3 else
  if k + 1 = n then 4 else
  if k + 2 = n then 2 else
  if k + 3 = n then n - 2 else
  if k + 4 = n then n - 1 else
  if k % 4 = 0 then k - 1 else if k % 4 = 1 then k else
  if k % 4 = 2 then k + 2 else k - 1

theorem f2a_l0 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2a n 0 = n - 4 := by
  unfold f2a
  rw [if_pos (show 0 = 0 by omega)]

theorem f2a_l1 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2a n 1 = 1 := by
  unfold f2a
  rw [if_neg (show ¬ (1 = 0) by omega),
    if_pos (show 1 = 1 by omega)]

theorem f2a_l2 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2a n 2 = n := by
  unfold f2a
  rw [if_neg (show ¬ (2 = 0) by omega),
    if_neg (show ¬ (2 = 1) by omega),
    if_pos (show 2 = 2 by omega)]

theorem f2a_l3 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2a n 3 = n - 3 := by
  unfold f2a
  rw [if_neg (show ¬ (3 = 0) by omega),
    if_neg (show ¬ (3 = 1) by omega),
    if_neg (show ¬ (3 = 2) by omega),
    if_pos (show 3 = 3 by omega)]

theorem f2a_l4 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2a n 4 = 4 - 1 := by
  unfold f2a
  rw [if_neg (show ¬ (4 = 0) by omega),
    if_neg (show ¬ (4 = 1) by omega),
    if_neg (show ¬ (4 = 2) by omega),
    if_neg (show ¬ (4 = 3) by omega),
    if_neg (show ¬ (4 + 1 = n) by omega),
    if_neg (show ¬ (4 + 2 = n) by omega),
    if_neg (show ¬ (4 + 3 = n) by omega),
    if_neg (show ¬ (4 + 4 = n) by omega),
    if_pos (show 4 % 4 = 0 by omega)]

theorem f2a_l5 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2a n 5 = 5 := by
  unfold f2a
  rw [if_neg (show ¬ (5 = 0) by omega),
    if_neg (show ¬ (5 = 1) by omega),
    if_neg (show ¬ (5 = 2) by omega),
    if_neg (show ¬ (5 = 3) by omega),
    if_neg (show ¬ (5 + 1 = n) by omega),
    if_neg (show ¬ (5 + 2 = n) by omega),
    if_neg (show ¬ (5 + 3 = n) by omega),
    if_neg (show ¬ (5 + 4 = n) by omega),
    if_neg (show ¬ (5 % 4 = 0) by omega),
    if_pos (show 5 % 4 = 1 by omega)]

theorem f2a_r1 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 1 = n) :
    f2a n k = 4 := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_pos (show k + 1 = n by omega)]

theorem f2a_r2 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 2 = n) :
    f2a n k = 2 := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_pos (show k + 2 = n by omega)]

theorem f2a_r3 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 3 = n) :
    f2a n k = n - 2 := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_pos (show k + 3 = n by omega)]

theorem f2a_r4 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 4 = n) :
    f2a n k = n - 1 := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_pos (show k + 4 = n by omega)]

theorem f2a_r5 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 5 = n) :
    f2a n k = k := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f2a_r6 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 6 = n) :
    f2a n k = k - 1 := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_pos (show k % 4 = 0 by omega)]

theorem f2a_r7 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 7 = n) :
    f2a n k = k - 1 := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f2a_m0 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 0) :
    f2a n k = k - 1 := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_pos (show k % 4 = 0 by omega)]

theorem f2a_m1 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 1) :
    f2a n k = k := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f2a_m2 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 2) :
    f2a n k = k + 2 := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f2a_m3 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 3) :
    f2a n k = k - 1 := by
  unfold f2a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f2a_spec {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (hk : k < n) :
    (k = 0 ∧ f2a n k = n - 4) ∨
    (k = 1 ∧ f2a n k = 1) ∨
    (k = 2 ∧ f2a n k = n) ∨
    (k = 3 ∧ f2a n k = n - 3) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 0 ∧ f2a n k = k - 1) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 1 ∧ f2a n k = k) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 2 ∧ f2a n k = k + 2) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 3 ∧ f2a n k = k - 1) ∨
    (k + 1 = n ∧ f2a n k = 4) ∨
    (k + 2 = n ∧ f2a n k = 2) ∨
    (k + 3 = n ∧ f2a n k = n - 2) ∨
    (k + 4 = n ∧ f2a n k = n - 1) ∨
    (k + 5 = n ∧ f2a n k = k) := by
  have hc : k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 0) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 1) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 2) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 3) ∨
      k + 1 = n ∨
      k + 2 = n ∨
      k + 3 = n ∨
      k + 4 = n ∨
      k + 5 = n := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f2a_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h, by subst h; exact f2a_l1 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f2a_l2 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f2a_l3 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2a_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2a_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2a_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2a_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2a_r1 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2a_r2 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2a_r3 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2a_r4 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f2a_r5 hn hr k h⟩

theorem f2a_inj {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) :
    ∀ i < n, ∀ j < n, f2a n i = f2a n j → i = j := by
  intro i hi j hj h
  rcases f2a_spec hn hr i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases f2a_spec hn hr j hj with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> omega

theorem f2a_mem {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) :
    ∀ k < n, 1 ≤ f2a n k ∧ f2a n k ≤ n := by
  intro k hk
  rcases f2a_spec hn hr k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega

/-- Family F2: label of edge `k` (0-based). -/
def f2b (n k : ℕ) : ℕ :=
  if k = 0 then n + 2 else
  if k = 1 then n + 6 else
  if k = 2 then 2 * n - 2 else
  if k = 3 then n + 3 else
  if k + 2 = n then n + 1 else
  if k + 3 = n then 2 * n - 1 else
  if k + 4 = n then n + 4 else
  if k + 5 = n then n + 5 else
  if k % 4 = 0 then 2 * n + 1 - k else if k % 4 = 1 then 2 * n + 1 - k else
  if k % 4 = 2 then 2 * n + 1 - k else 2 * n + 1 - k

theorem f2b_l0 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2b n 0 = n + 2 := by
  unfold f2b
  rw [if_pos (show 0 = 0 by omega)]

theorem f2b_l1 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2b n 1 = n + 6 := by
  unfold f2b
  rw [if_neg (show ¬ (1 = 0) by omega),
    if_pos (show 1 = 1 by omega)]

theorem f2b_l2 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2b n 2 = 2 * n - 2 := by
  unfold f2b
  rw [if_neg (show ¬ (2 = 0) by omega),
    if_neg (show ¬ (2 = 1) by omega),
    if_pos (show 2 = 2 by omega)]

theorem f2b_l3 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2b n 3 = n + 3 := by
  unfold f2b
  rw [if_neg (show ¬ (3 = 0) by omega),
    if_neg (show ¬ (3 = 1) by omega),
    if_neg (show ¬ (3 = 2) by omega),
    if_pos (show 3 = 3 by omega)]

theorem f2b_l4 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) :
    f2b n 4 = 2 * n + 1 - 4 := by
  unfold f2b
  rw [if_neg (show ¬ (4 = 0) by omega),
    if_neg (show ¬ (4 = 1) by omega),
    if_neg (show ¬ (4 = 2) by omega),
    if_neg (show ¬ (4 = 3) by omega),
    if_neg (show ¬ (4 + 2 = n) by omega),
    if_neg (show ¬ (4 + 3 = n) by omega),
    if_neg (show ¬ (4 + 4 = n) by omega),
    if_neg (show ¬ (4 + 5 = n) by omega),
    if_pos (show 4 % 4 = 0 by omega)]

theorem f2b_r2 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 2 = n) :
    f2b n k = n + 1 := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_pos (show k + 2 = n by omega)]

theorem f2b_r3 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 3 = n) :
    f2b n k = 2 * n - 1 := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_pos (show k + 3 = n by omega)]

theorem f2b_r4 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 4 = n) :
    f2b n k = n + 4 := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_pos (show k + 4 = n by omega)]

theorem f2b_r5 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 5 = n) :
    f2b n k = n + 5 := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_pos (show k + 5 = n by omega)]

theorem f2b_r6 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 6 = n) :
    f2b n k = 2 * n + 1 - k := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_pos (show k % 4 = 0 by omega)]

theorem f2b_r7 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_hk : k + 7 = n) :
    f2b n k = 2 * n + 1 - k := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f2b_m0 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 0) :
    f2b n k = 2 * n + 1 - k := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_pos (show k % 4 = 0 by omega)]

theorem f2b_m1 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 1) :
    f2b n k = 2 * n + 1 - k := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f2b_m2 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 2) :
    f2b n k = 2 * n + 1 - k := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f2b_m3 {n : ℕ} (_hn : 14 ≤ n) (_hr : n % 4 = 2) (k : ℕ) (_h1 : 4 ≤ k) (_h2 : k + 6 ≤ n)
    (_h3 : k % 4 = 3) :
    f2b n k = 2 * n + 1 - k := by
  unfold f2b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f2b_spec {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (hk : k < n - 1) :
    (k = 0 ∧ f2b n k = n + 2) ∨
    (k = 1 ∧ f2b n k = n + 6) ∨
    (k = 2 ∧ f2b n k = 2 * n - 2) ∨
    (k = 3 ∧ f2b n k = n + 3) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 0 ∧ f2b n k = 2 * n + 1 - k) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 1 ∧ f2b n k = 2 * n + 1 - k) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 2 ∧ f2b n k = 2 * n + 1 - k) ∨
    (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 3 ∧ f2b n k = 2 * n + 1 - k) ∨
    (k + 2 = n ∧ f2b n k = n + 1) ∨
    (k + 3 = n ∧ f2b n k = 2 * n - 1) ∨
    (k + 4 = n ∧ f2b n k = n + 4) ∨
    (k + 5 = n ∧ f2b n k = n + 5) := by
  have hc : k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 0) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 1) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 2) ∨
      (4 ≤ k ∧ k + 6 ≤ n ∧ k % 4 = 3) ∨
      k + 2 = n ∨
      k + 3 = n ∨
      k + 4 = n ∨
      k + 5 = n := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f2b_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h, by subst h; exact f2b_l1 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f2b_l2 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f2b_l3 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2b_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2b_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2b_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2b_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2b_r2 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2b_r3 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2b_r4 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f2b_r5 hn hr k h⟩

theorem f2b_inj {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) :
    ∀ i < n - 1, ∀ j < n - 1, f2b n i = f2b n j → i = j := by
  intro i hi j hj h
  rcases f2b_spec hn hr i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases f2b_spec hn hr j hj with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> omega

theorem f2b_mem {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) :
    ∀ k < n - 1, n + 1 ≤ f2b n k ∧ f2b n k ≤ 2 * n - 1 := by
  intro k hk
  rcases f2b_spec hn hr k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega

theorem f2w_l0 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) : natWeight n (f2a n) (f2b n) 0 = n + 3 := by
  rw [natWeight_zero (n := n) (a := f2a n) (b := f2b n) (by omega)]
  have := f2a_l1 hn hr
  have := f2b_l0 hn hr
  omega

theorem f2w_l1 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) : natWeight n (f2a n) (f2b n) 1 = 4 * n + 4 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) 0 1 2 rfl rfl (by omega)]
  have := f2a_l0 hn hr
  have := f2a_l2 hn hr
  have := f2b_l0 hn hr
  have := f2b_l1 hn hr
  omega

theorem f2w_l2 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) : natWeight n (f2a n) (f2b n) 2 = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) 1 2 3 rfl rfl (by omega)]
  have := f2a_l1 hn hr
  have := f2a_l3 hn hr
  have := f2b_l1 hn hr
  have := f2b_l2 hn hr
  omega

theorem f2w_l3 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) : natWeight n (f2a n) (f2b n) 3 = 4 * n + 4 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) 2 3 4 rfl rfl (by omega)]
  have := f2a_l2 hn hr
  have := f2a_l4 hn hr
  have := f2b_l2 hn hr
  have := f2b_l3 hn hr
  omega

theorem f2w_l4 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) : natWeight n (f2a n) (f2b n) 4 = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) 3 4 5 rfl rfl (by omega)]
  have := f2a_l3 hn hr
  have := f2a_l5 hn hr
  have := f2b_l3 hn hr
  have := f2b_l4 hn hr
  omega

theorem f2w_m0 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (h1 : 5 ≤ k) (h2 : k + 7 ≤ n)
    (h3 : k % 4 = 0) : natWeight n (f2a n) (f2b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f2a_m3 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f2a_m1 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f2b_m3 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f2b_m0 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f2w_m1 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (h1 : 5 ≤ k) (h2 : k + 7 ≤ n)
    (h3 : k % 4 = 1) : natWeight n (f2a n) (f2b n) k = 4 * n + 4 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f2a_m0 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f2a_m2 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f2b_m0 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f2b_m1 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f2w_m2 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (h1 : 5 ≤ k) (h2 : k + 7 ≤ n)
    (h3 : k % 4 = 2) : natWeight n (f2a n) (f2b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f2a_m1 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f2a_m3 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f2b_m1 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f2b_m2 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f2w_m3 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (h1 : 5 ≤ k) (h2 : k + 7 ≤ n)
    (h3 : k % 4 = 3) : natWeight n (f2a n) (f2b n) k = 4 * n + 4 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f2a_m2 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f2a_m0 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f2b_m2 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f2b_m3 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f2w_r1 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (hk : k + 1 = n) :
    natWeight n (f2a n) (f2b n) k = n + 3 := by
  rw [natWeight_last (n := n) (a := f2a n) (b := f2b n) (k - 1) k (by omega) hk]
  have := f2a_r2 hn hr (k - 1) (by omega)
  have := f2b_r2 hn hr (k - 1) (by omega)
  omega

theorem f2w_r2 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (hk : k + 2 = n) :
    natWeight n (f2a n) (f2b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f2a_r3 hn hr (k - 1) (by omega)
  have := f2a_r1 hn hr (k + 1) (by omega)
  have := f2b_r3 hn hr (k - 1) (by omega)
  have := f2b_r2 hn hr (k) (by omega)
  omega

theorem f2w_r3 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (hk : k + 3 = n) :
    natWeight n (f2a n) (f2b n) k = 4 * n + 4 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f2a_r4 hn hr (k - 1) (by omega)
  have := f2a_r2 hn hr (k + 1) (by omega)
  have := f2b_r4 hn hr (k - 1) (by omega)
  have := f2b_r3 hn hr (k) (by omega)
  omega

theorem f2w_r4 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (hk : k + 4 = n) :
    natWeight n (f2a n) (f2b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f2a_r5 hn hr (k - 1) (by omega)
  have := f2a_r3 hn hr (k + 1) (by omega)
  have := f2b_r5 hn hr (k - 1) (by omega)
  have := f2b_r4 hn hr (k) (by omega)
  omega

theorem f2w_r5 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (hk : k + 5 = n) :
    natWeight n (f2a n) (f2b n) k = 4 * n + 4 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f2a_r6 hn hr (k - 1) (by omega)
  have := f2a_r4 hn hr (k + 1) (by omega)
  have := f2b_r6 hn hr (k - 1) (by omega)
  have := f2b_r5 hn hr (k) (by omega)
  omega

theorem f2w_r6 {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (hk : k + 6 = n) :
    natWeight n (f2a n) (f2b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f2a n) (b := f2b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f2a_r7 hn hr (k - 1) (by omega)
  have := f2a_r5 hn hr (k + 1) (by omega)
  have := f2b_r7 hn hr (k - 1) (by omega)
  have := f2b_r6 hn hr (k) (by omega)
  omega

theorem f2w_spec {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) (k : ℕ) (hk : k < n) :
    (k = 0 ∧ natWeight n (f2a n) (f2b n) k = n + 3) ∨
    (k = 1 ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 4) ∨
    (k = 2 ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 2) ∨
    (k = 3 ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 4) ∨
    (k = 4 ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 2) ∨
    (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 0 ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 2) ∨
    (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 1 ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 4) ∨
    (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 2 ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 2) ∨
    (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 3 ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 4) ∨
    (k + 1 = n ∧ natWeight n (f2a n) (f2b n) k = n + 3) ∨
    (k + 2 = n ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 2) ∨
    (k + 3 = n ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 4) ∨
    (k + 4 = n ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 2) ∨
    (k + 5 = n ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 4) ∨
    (k + 6 = n ∧ natWeight n (f2a n) (f2b n) k = 4 * n + 2) := by
  have hc : k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      k = 4 ∨
      (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 0) ∨
      (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 1) ∨
      (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 2) ∨
      (5 ≤ k ∧ k + 7 ≤ n ∧ k % 4 = 3) ∨
      k + 1 = n ∨
      k + 2 = n ∨
      k + 3 = n ∨
      k + 4 = n ∨
      k + 5 = n ∨
      k + 6 = n := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f2w_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h, by subst h; exact f2w_l1 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f2w_l2 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f2w_l3 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f2w_l4 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2w_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2w_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2w_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f2w_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2w_r1 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2w_r2 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2w_r3 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2w_r4 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f2w_r5 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f2w_r6 hn hr k h⟩

theorem f2_three {n : ℕ} (hn : 14 ≤ n) (hr : n % 4 = 2) :
    ∃ L : Labeling n, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := f2a n) (b := f2b n)
    ⟨f2a_mem hn hr, f2a_inj hn hr, f2b_mem hn hr, f2b_inj hn hr⟩
    (fun k hk => by
      rcases f2w_spec hn hr k (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases f2w_spec hn hr (k + 1) (by omega) with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> omega)
    ({n + 3, 4 * n + 2, 4 * n + 4} : Finset ℕ)
    (fun k hk => by
      rcases f2w_spec hn hr k hk with ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ <;> rw [hw] <;> simp)
    Finset.card_le_three

/-! ### Family F3: `n % 4 = 3`, `19 ≤ n` -/

/-- Family F3: label of vertex `k` (0-based). -/
def f3a (n k : ℕ) : ℕ :=
  if k = 0 then 5 else
  if k = 1 then n else
  if k = 2 then n - 6 else
  if k = 3 then n - 7 else
  if k = 4 then n - 2 else
  if k = 5 then 2 else
  if k + 1 = n then 4 else
  if k + 2 = n then n - 1 else
  if k + 3 = n then n - 5 else
  if k + 4 = n then 1 else
  if k + 5 = n then 3 else
  if k + 6 = n then n - 4 else
  if k + 7 = n then n - 3 else
  if k % 4 = 0 then k + 1 else if k % 4 = 1 then k - 1 else
  if k % 4 = 2 then k else k

theorem f3a_l0 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3a n 0 = 5 := by
  unfold f3a
  rw [if_pos (show 0 = 0 by omega)]

theorem f3a_l1 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3a n 1 = n := by
  unfold f3a
  rw [if_neg (show ¬ (1 = 0) by omega),
    if_pos (show 1 = 1 by omega)]

theorem f3a_l2 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3a n 2 = n - 6 := by
  unfold f3a
  rw [if_neg (show ¬ (2 = 0) by omega),
    if_neg (show ¬ (2 = 1) by omega),
    if_pos (show 2 = 2 by omega)]

theorem f3a_l3 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3a n 3 = n - 7 := by
  unfold f3a
  rw [if_neg (show ¬ (3 = 0) by omega),
    if_neg (show ¬ (3 = 1) by omega),
    if_neg (show ¬ (3 = 2) by omega),
    if_pos (show 3 = 3 by omega)]

theorem f3a_l4 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3a n 4 = n - 2 := by
  unfold f3a
  rw [if_neg (show ¬ (4 = 0) by omega),
    if_neg (show ¬ (4 = 1) by omega),
    if_neg (show ¬ (4 = 2) by omega),
    if_neg (show ¬ (4 = 3) by omega),
    if_pos (show 4 = 4 by omega)]

theorem f3a_l5 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3a n 5 = 2 := by
  unfold f3a
  rw [if_neg (show ¬ (5 = 0) by omega),
    if_neg (show ¬ (5 = 1) by omega),
    if_neg (show ¬ (5 = 2) by omega),
    if_neg (show ¬ (5 = 3) by omega),
    if_neg (show ¬ (5 = 4) by omega),
    if_pos (show 5 = 5 by omega)]

theorem f3a_l6 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3a n 6 = 6 := by
  unfold f3a
  rw [if_neg (show ¬ (6 = 0) by omega),
    if_neg (show ¬ (6 = 1) by omega),
    if_neg (show ¬ (6 = 2) by omega),
    if_neg (show ¬ (6 = 3) by omega),
    if_neg (show ¬ (6 = 4) by omega),
    if_neg (show ¬ (6 = 5) by omega),
    if_neg (show ¬ (6 + 1 = n) by omega),
    if_neg (show ¬ (6 + 2 = n) by omega),
    if_neg (show ¬ (6 + 3 = n) by omega),
    if_neg (show ¬ (6 + 4 = n) by omega),
    if_neg (show ¬ (6 + 5 = n) by omega),
    if_neg (show ¬ (6 + 6 = n) by omega),
    if_neg (show ¬ (6 + 7 = n) by omega),
    if_neg (show ¬ (6 % 4 = 0) by omega),
    if_neg (show ¬ (6 % 4 = 1) by omega),
    if_pos (show 6 % 4 = 2 by omega)]

theorem f3a_l7 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3a n 7 = 7 := by
  unfold f3a
  rw [if_neg (show ¬ (7 = 0) by omega),
    if_neg (show ¬ (7 = 1) by omega),
    if_neg (show ¬ (7 = 2) by omega),
    if_neg (show ¬ (7 = 3) by omega),
    if_neg (show ¬ (7 = 4) by omega),
    if_neg (show ¬ (7 = 5) by omega),
    if_neg (show ¬ (7 + 1 = n) by omega),
    if_neg (show ¬ (7 + 2 = n) by omega),
    if_neg (show ¬ (7 + 3 = n) by omega),
    if_neg (show ¬ (7 + 4 = n) by omega),
    if_neg (show ¬ (7 + 5 = n) by omega),
    if_neg (show ¬ (7 + 6 = n) by omega),
    if_neg (show ¬ (7 + 7 = n) by omega),
    if_neg (show ¬ (7 % 4 = 0) by omega),
    if_neg (show ¬ (7 % 4 = 1) by omega),
    if_neg (show ¬ (7 % 4 = 2) by omega)]

theorem f3a_r1 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 1 = n) :
    f3a n k = 4 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_pos (show k + 1 = n by omega)]

theorem f3a_r2 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 2 = n) :
    f3a n k = n - 1 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_pos (show k + 2 = n by omega)]

theorem f3a_r3 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 3 = n) :
    f3a n k = n - 5 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_pos (show k + 3 = n by omega)]

theorem f3a_r4 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 4 = n) :
    f3a n k = 1 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_pos (show k + 4 = n by omega)]

theorem f3a_r5 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 5 = n) :
    f3a n k = 3 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_pos (show k + 5 = n by omega)]

theorem f3a_r6 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 6 = n) :
    f3a n k = n - 4 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_pos (show k + 6 = n by omega)]

theorem f3a_r7 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 7 = n) :
    f3a n k = n - 3 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_pos (show k + 7 = n by omega)]

theorem f3a_r8 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 8 = n) :
    f3a n k = k := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f3a_r9 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 9 = n) :
    f3a n k = k := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f3a_r10 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 10 = n) :
    f3a n k = k - 1 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f3a_m0 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_h1 : 6 ≤ k) (_h2 : k + 9 ≤ n)
    (_h3 : k % 4 = 0) :
    f3a n k = k + 1 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_pos (show k % 4 = 0 by omega)]

theorem f3a_m1 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_h1 : 6 ≤ k) (_h2 : k + 9 ≤ n)
    (_h3 : k % 4 = 1) :
    f3a n k = k - 1 := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f3a_m2 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_h1 : 6 ≤ k) (_h2 : k + 9 ≤ n)
    (_h3 : k % 4 = 2) :
    f3a n k = k := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f3a_m3 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_h1 : 6 ≤ k) (_h2 : k + 9 ≤ n)
    (_h3 : k % 4 = 3) :
    f3a n k = k := by
  unfold f3a
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 1 = n) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f3a_spec {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k < n) :
    (k = 0 ∧ f3a n k = 5) ∨
    (k = 1 ∧ f3a n k = n) ∨
    (k = 2 ∧ f3a n k = n - 6) ∨
    (k = 3 ∧ f3a n k = n - 7) ∨
    (k = 4 ∧ f3a n k = n - 2) ∨
    (k = 5 ∧ f3a n k = 2) ∨
    (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 0 ∧ f3a n k = k + 1) ∨
    (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 1 ∧ f3a n k = k - 1) ∨
    (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 2 ∧ f3a n k = k) ∨
    (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 3 ∧ f3a n k = k) ∨
    (k + 1 = n ∧ f3a n k = 4) ∨
    (k + 2 = n ∧ f3a n k = n - 1) ∨
    (k + 3 = n ∧ f3a n k = n - 5) ∨
    (k + 4 = n ∧ f3a n k = 1) ∨
    (k + 5 = n ∧ f3a n k = 3) ∨
    (k + 6 = n ∧ f3a n k = n - 4) ∨
    (k + 7 = n ∧ f3a n k = n - 3) ∨
    (k + 8 = n ∧ f3a n k = k) := by
  have hc : k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      k = 4 ∨
      k = 5 ∨
      (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 0) ∨
      (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 1) ∨
      (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 2) ∨
      (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 3) ∨
      k + 1 = n ∨
      k + 2 = n ∨
      k + 3 = n ∨
      k + 4 = n ∨
      k + 5 = n ∨
      k + 6 = n ∨
      k + 7 = n ∨
      k + 8 = n := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f3a_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h, by subst h; exact f3a_l1 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3a_l2 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3a_l3 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3a_l4 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3a_l5 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3a_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3a_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3a_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3a_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3a_r1 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3a_r2 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3a_r3 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3a_r4 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3a_r5 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3a_r6 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3a_r7 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f3a_r8 hn hr k h⟩

theorem f3a_inj {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) :
    ∀ i < n, ∀ j < n, f3a n i = f3a n j → i = j := by
  intro i hi j hj h
  rcases f3a_spec hn hr i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases f3a_spec hn hr j hj with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> omega

theorem f3a_mem {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) :
    ∀ k < n, 1 ≤ f3a n k ∧ f3a n k ≤ n := by
  intro k hk
  rcases f3a_spec hn hr k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega

/-- Family F3: label of edge `k` (0-based). -/
def f3b (n k : ℕ) : ℕ :=
  if k = 0 then 2 * n - 2 else
  if k = 1 then n + 3 else
  if k = 2 then n + 6 else
  if k = 3 then n + 2 else
  if k = 4 then n + 1 else
  if k = 5 then 2 * n - 3 else
  if k + 2 = n then 2 * n - 1 else
  if k + 3 = n then n + 4 else
  if k + 4 = n then 2 * n - 4 else
  if k + 5 = n then n + 8 else
  if k + 6 = n then 2 * n - 5 else
  if k + 7 = n then n + 7 else
  if k + 8 = n then n + 5 else
  if k % 4 = 0 then 2 * n - k else if k % 4 = 1 then 2 * n - k else
  if k % 4 = 2 then 2 * n - k else 2 * n - k

theorem f3b_l0 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3b n 0 = 2 * n - 2 := by
  unfold f3b
  rw [if_pos (show 0 = 0 by omega)]

theorem f3b_l1 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3b n 1 = n + 3 := by
  unfold f3b
  rw [if_neg (show ¬ (1 = 0) by omega),
    if_pos (show 1 = 1 by omega)]

theorem f3b_l2 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3b n 2 = n + 6 := by
  unfold f3b
  rw [if_neg (show ¬ (2 = 0) by omega),
    if_neg (show ¬ (2 = 1) by omega),
    if_pos (show 2 = 2 by omega)]

theorem f3b_l3 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3b n 3 = n + 2 := by
  unfold f3b
  rw [if_neg (show ¬ (3 = 0) by omega),
    if_neg (show ¬ (3 = 1) by omega),
    if_neg (show ¬ (3 = 2) by omega),
    if_pos (show 3 = 3 by omega)]

theorem f3b_l4 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3b n 4 = n + 1 := by
  unfold f3b
  rw [if_neg (show ¬ (4 = 0) by omega),
    if_neg (show ¬ (4 = 1) by omega),
    if_neg (show ¬ (4 = 2) by omega),
    if_neg (show ¬ (4 = 3) by omega),
    if_pos (show 4 = 4 by omega)]

theorem f3b_l5 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3b n 5 = 2 * n - 3 := by
  unfold f3b
  rw [if_neg (show ¬ (5 = 0) by omega),
    if_neg (show ¬ (5 = 1) by omega),
    if_neg (show ¬ (5 = 2) by omega),
    if_neg (show ¬ (5 = 3) by omega),
    if_neg (show ¬ (5 = 4) by omega),
    if_pos (show 5 = 5 by omega)]

theorem f3b_l6 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) :
    f3b n 6 = 2 * n - 6 := by
  unfold f3b
  rw [if_neg (show ¬ (6 = 0) by omega),
    if_neg (show ¬ (6 = 1) by omega),
    if_neg (show ¬ (6 = 2) by omega),
    if_neg (show ¬ (6 = 3) by omega),
    if_neg (show ¬ (6 = 4) by omega),
    if_neg (show ¬ (6 = 5) by omega),
    if_neg (show ¬ (6 + 2 = n) by omega),
    if_neg (show ¬ (6 + 3 = n) by omega),
    if_neg (show ¬ (6 + 4 = n) by omega),
    if_neg (show ¬ (6 + 5 = n) by omega),
    if_neg (show ¬ (6 + 6 = n) by omega),
    if_neg (show ¬ (6 + 7 = n) by omega),
    if_neg (show ¬ (6 + 8 = n) by omega),
    if_neg (show ¬ (6 % 4 = 0) by omega),
    if_neg (show ¬ (6 % 4 = 1) by omega),
    if_pos (show 6 % 4 = 2 by omega)]

theorem f3b_r2 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 2 = n) :
    f3b n k = 2 * n - 1 := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_pos (show k + 2 = n by omega)]

theorem f3b_r3 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 3 = n) :
    f3b n k = n + 4 := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_pos (show k + 3 = n by omega)]

theorem f3b_r4 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 4 = n) :
    f3b n k = 2 * n - 4 := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_pos (show k + 4 = n by omega)]

theorem f3b_r5 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 5 = n) :
    f3b n k = n + 8 := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_pos (show k + 5 = n by omega)]

theorem f3b_r6 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 6 = n) :
    f3b n k = 2 * n - 5 := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_pos (show k + 6 = n by omega)]

theorem f3b_r7 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 7 = n) :
    f3b n k = n + 7 := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_pos (show k + 7 = n by omega)]

theorem f3b_r8 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 8 = n) :
    f3b n k = n + 5 := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_pos (show k + 8 = n by omega)]

theorem f3b_r9 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 9 = n) :
    f3b n k = 2 * n - k := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k + 8 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f3b_r10 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_hk : k + 10 = n) :
    f3b n k = 2 * n - k := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k + 8 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f3b_m0 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_h1 : 6 ≤ k) (_h2 : k + 9 ≤ n)
    (_h3 : k % 4 = 0) :
    f3b n k = 2 * n - k := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k + 8 = n) by omega),
    if_pos (show k % 4 = 0 by omega)]

theorem f3b_m1 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_h1 : 6 ≤ k) (_h2 : k + 9 ≤ n)
    (_h3 : k % 4 = 1) :
    f3b n k = 2 * n - k := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k + 8 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_pos (show k % 4 = 1 by omega)]

theorem f3b_m2 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_h1 : 6 ≤ k) (_h2 : k + 9 ≤ n)
    (_h3 : k % 4 = 2) :
    f3b n k = 2 * n - k := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k + 8 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_pos (show k % 4 = 2 by omega)]

theorem f3b_m3 {n : ℕ} (_hn : 19 ≤ n) (_hr : n % 4 = 3) (k : ℕ) (_h1 : 6 ≤ k) (_h2 : k + 9 ≤ n)
    (_h3 : k % 4 = 3) :
    f3b n k = 2 * n - k := by
  unfold f3b
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k = 1) by omega),
    if_neg (show ¬ (k = 2) by omega),
    if_neg (show ¬ (k = 3) by omega),
    if_neg (show ¬ (k = 4) by omega),
    if_neg (show ¬ (k = 5) by omega),
    if_neg (show ¬ (k + 2 = n) by omega),
    if_neg (show ¬ (k + 3 = n) by omega),
    if_neg (show ¬ (k + 4 = n) by omega),
    if_neg (show ¬ (k + 5 = n) by omega),
    if_neg (show ¬ (k + 6 = n) by omega),
    if_neg (show ¬ (k + 7 = n) by omega),
    if_neg (show ¬ (k + 8 = n) by omega),
    if_neg (show ¬ (k % 4 = 0) by omega),
    if_neg (show ¬ (k % 4 = 1) by omega),
    if_neg (show ¬ (k % 4 = 2) by omega)]

theorem f3b_spec {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k < n - 1) :
    (k = 0 ∧ f3b n k = 2 * n - 2) ∨
    (k = 1 ∧ f3b n k = n + 3) ∨
    (k = 2 ∧ f3b n k = n + 6) ∨
    (k = 3 ∧ f3b n k = n + 2) ∨
    (k = 4 ∧ f3b n k = n + 1) ∨
    (k = 5 ∧ f3b n k = 2 * n - 3) ∨
    (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 0 ∧ f3b n k = 2 * n - k) ∨
    (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 1 ∧ f3b n k = 2 * n - k) ∨
    (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 2 ∧ f3b n k = 2 * n - k) ∨
    (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 3 ∧ f3b n k = 2 * n - k) ∨
    (k + 2 = n ∧ f3b n k = 2 * n - 1) ∨
    (k + 3 = n ∧ f3b n k = n + 4) ∨
    (k + 4 = n ∧ f3b n k = 2 * n - 4) ∨
    (k + 5 = n ∧ f3b n k = n + 8) ∨
    (k + 6 = n ∧ f3b n k = 2 * n - 5) ∨
    (k + 7 = n ∧ f3b n k = n + 7) ∨
    (k + 8 = n ∧ f3b n k = n + 5) := by
  have hc : k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      k = 4 ∨
      k = 5 ∨
      (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 0) ∨
      (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 1) ∨
      (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 2) ∨
      (6 ≤ k ∧ k + 9 ≤ n ∧ k % 4 = 3) ∨
      k + 2 = n ∨
      k + 3 = n ∨
      k + 4 = n ∨
      k + 5 = n ∨
      k + 6 = n ∨
      k + 7 = n ∨
      k + 8 = n := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f3b_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h, by subst h; exact f3b_l1 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3b_l2 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3b_l3 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3b_l4 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3b_l5 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3b_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3b_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3b_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3b_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3b_r2 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3b_r3 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3b_r4 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3b_r5 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3b_r6 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3b_r7 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f3b_r8 hn hr k h⟩

theorem f3b_inj {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) :
    ∀ i < n - 1, ∀ j < n - 1, f3b n i = f3b n j → i = j := by
  intro i hi j hj h
  rcases f3b_spec hn hr i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases f3b_spec hn hr j hj with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> omega

theorem f3b_mem {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) :
    ∀ k < n - 1, n + 1 ≤ f3b n k ∧ f3b n k ≤ 2 * n - 1 := by
  intro k hk
  rcases f3b_spec hn hr k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega

theorem f3w_l0 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) : natWeight n (f3a n) (f3b n) 0 = 3 * n - 2 := by
  rw [natWeight_zero (n := n) (a := f3a n) (b := f3b n) (by omega)]
  have := f3a_l1 hn hr
  have := f3b_l0 hn hr
  omega

theorem f3w_l1 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) : natWeight n (f3a n) (f3b n) 1 = 4 * n := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) 0 1 2 rfl rfl (by omega)]
  have := f3a_l0 hn hr
  have := f3a_l2 hn hr
  have := f3b_l0 hn hr
  have := f3b_l1 hn hr
  omega

theorem f3w_l2 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) : natWeight n (f3a n) (f3b n) 2 = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) 1 2 3 rfl rfl (by omega)]
  have := f3a_l1 hn hr
  have := f3a_l3 hn hr
  have := f3b_l1 hn hr
  have := f3b_l2 hn hr
  omega

theorem f3w_l3 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) : natWeight n (f3a n) (f3b n) 3 = 4 * n := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) 2 3 4 rfl rfl (by omega)]
  have := f3a_l2 hn hr
  have := f3a_l4 hn hr
  have := f3b_l2 hn hr
  have := f3b_l3 hn hr
  omega

theorem f3w_l4 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) : natWeight n (f3a n) (f3b n) 4 = 3 * n - 2 := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) 3 4 5 rfl rfl (by omega)]
  have := f3a_l3 hn hr
  have := f3a_l5 hn hr
  have := f3b_l3 hn hr
  have := f3b_l4 hn hr
  omega

theorem f3w_l5 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) : natWeight n (f3a n) (f3b n) 5 = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) 4 5 6 rfl rfl (by omega)]
  have := f3a_l4 hn hr
  have := f3a_l6 hn hr
  have := f3b_l4 hn hr
  have := f3b_l5 hn hr
  omega

theorem f3w_l6 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) : natWeight n (f3a n) (f3b n) 6 = 4 * n := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) 5 6 7 rfl rfl (by omega)]
  have := f3a_l5 hn hr
  have := f3a_l7 hn hr
  have := f3b_l5 hn hr
  have := f3b_l6 hn hr
  omega

theorem f3w_m0 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (h1 : 7 ≤ k) (h2 : k + 10 ≤ n)
    (h3 : k % 4 = 0) : natWeight n (f3a n) (f3b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_m3 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f3a_m1 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f3b_m3 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f3b_m0 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f3w_m1 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (h1 : 7 ≤ k) (h2 : k + 10 ≤ n)
    (h3 : k % 4 = 1) : natWeight n (f3a n) (f3b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_m0 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f3a_m2 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f3b_m0 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f3b_m1 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f3w_m2 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (h1 : 7 ≤ k) (h2 : k + 10 ≤ n)
    (h3 : k % 4 = 2) : natWeight n (f3a n) (f3b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_m1 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f3a_m3 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f3b_m1 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f3b_m2 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f3w_m3 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (h1 : 7 ≤ k) (h2 : k + 10 ≤ n)
    (h3 : k % 4 = 3) : natWeight n (f3a n) (f3b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_m2 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f3a_m0 hn hr (k + 1) (by omega) (by omega) (by omega)
  have := f3b_m2 hn hr (k - 1) (by omega) (by omega) (by omega)
  have := f3b_m3 hn hr k (by omega) (by omega) (by omega)
  omega

theorem f3w_r1 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k + 1 = n) :
    natWeight n (f3a n) (f3b n) k = 3 * n - 2 := by
  rw [natWeight_last (n := n) (a := f3a n) (b := f3b n) (k - 1) k (by omega) hk]
  have := f3a_r2 hn hr (k - 1) (by omega)
  have := f3b_r2 hn hr (k - 1) (by omega)
  omega

theorem f3w_r2 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k + 2 = n) :
    natWeight n (f3a n) (f3b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_r3 hn hr (k - 1) (by omega)
  have := f3a_r1 hn hr (k + 1) (by omega)
  have := f3b_r3 hn hr (k - 1) (by omega)
  have := f3b_r2 hn hr (k) (by omega)
  omega

theorem f3w_r3 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k + 3 = n) :
    natWeight n (f3a n) (f3b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_r4 hn hr (k - 1) (by omega)
  have := f3a_r2 hn hr (k + 1) (by omega)
  have := f3b_r4 hn hr (k - 1) (by omega)
  have := f3b_r3 hn hr (k) (by omega)
  omega

theorem f3w_r4 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k + 4 = n) :
    natWeight n (f3a n) (f3b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_r5 hn hr (k - 1) (by omega)
  have := f3a_r3 hn hr (k + 1) (by omega)
  have := f3b_r5 hn hr (k - 1) (by omega)
  have := f3b_r4 hn hr (k) (by omega)
  omega

theorem f3w_r5 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k + 5 = n) :
    natWeight n (f3a n) (f3b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_r6 hn hr (k - 1) (by omega)
  have := f3a_r4 hn hr (k + 1) (by omega)
  have := f3b_r6 hn hr (k - 1) (by omega)
  have := f3b_r5 hn hr (k) (by omega)
  omega

theorem f3w_r6 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k + 6 = n) :
    natWeight n (f3a n) (f3b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_r7 hn hr (k - 1) (by omega)
  have := f3a_r5 hn hr (k + 1) (by omega)
  have := f3b_r7 hn hr (k - 1) (by omega)
  have := f3b_r6 hn hr (k) (by omega)
  omega

theorem f3w_r7 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k + 7 = n) :
    natWeight n (f3a n) (f3b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_r8 hn hr (k - 1) (by omega)
  have := f3a_r6 hn hr (k + 1) (by omega)
  have := f3b_r8 hn hr (k - 1) (by omega)
  have := f3b_r7 hn hr (k) (by omega)
  omega

theorem f3w_r8 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k + 8 = n) :
    natWeight n (f3a n) (f3b n) k = 4 * n + 2 := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_r9 hn hr (k - 1) (by omega)
  have := f3a_r7 hn hr (k + 1) (by omega)
  have := f3b_r9 hn hr (k - 1) (by omega)
  have := f3b_r8 hn hr (k) (by omega)
  omega

theorem f3w_r9 {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k + 9 = n) :
    natWeight n (f3a n) (f3b n) k = 4 * n := by
  rw [natWeight_mid (n := n) (a := f3a n) (b := f3b n) (k - 1) k (k + 1)
    (by omega) rfl (by omega)]
  have := f3a_r10 hn hr (k - 1) (by omega)
  have := f3a_r8 hn hr (k + 1) (by omega)
  have := f3b_r10 hn hr (k - 1) (by omega)
  have := f3b_r9 hn hr (k) (by omega)
  omega

theorem f3w_spec {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) (k : ℕ) (hk : k < n) :
    (k = 0 ∧ natWeight n (f3a n) (f3b n) k = 3 * n - 2) ∨
    (k = 1 ∧ natWeight n (f3a n) (f3b n) k = 4 * n) ∨
    (k = 2 ∧ natWeight n (f3a n) (f3b n) k = 4 * n + 2) ∨
    (k = 3 ∧ natWeight n (f3a n) (f3b n) k = 4 * n) ∨
    (k = 4 ∧ natWeight n (f3a n) (f3b n) k = 3 * n - 2) ∨
    (k = 5 ∧ natWeight n (f3a n) (f3b n) k = 4 * n + 2) ∨
    (k = 6 ∧ natWeight n (f3a n) (f3b n) k = 4 * n) ∨
    (7 ≤ k ∧ k + 10 ≤ n ∧ k % 4 = 0 ∧ natWeight n (f3a n) (f3b n) k = 4 * n) ∨
    (7 ≤ k ∧ k + 10 ≤ n ∧ k % 4 = 1 ∧ natWeight n (f3a n) (f3b n) k = 4 * n + 2) ∨
    (7 ≤ k ∧ k + 10 ≤ n ∧ k % 4 = 2 ∧ natWeight n (f3a n) (f3b n) k = 4 * n) ∨
    (7 ≤ k ∧ k + 10 ≤ n ∧ k % 4 = 3 ∧ natWeight n (f3a n) (f3b n) k = 4 * n + 2) ∨
    (k + 1 = n ∧ natWeight n (f3a n) (f3b n) k = 3 * n - 2) ∨
    (k + 2 = n ∧ natWeight n (f3a n) (f3b n) k = 4 * n + 2) ∨
    (k + 3 = n ∧ natWeight n (f3a n) (f3b n) k = 4 * n) ∨
    (k + 4 = n ∧ natWeight n (f3a n) (f3b n) k = 4 * n + 2) ∨
    (k + 5 = n ∧ natWeight n (f3a n) (f3b n) k = 4 * n) ∨
    (k + 6 = n ∧ natWeight n (f3a n) (f3b n) k = 4 * n + 2) ∨
    (k + 7 = n ∧ natWeight n (f3a n) (f3b n) k = 4 * n) ∨
    (k + 8 = n ∧ natWeight n (f3a n) (f3b n) k = 4 * n + 2) ∨
    (k + 9 = n ∧ natWeight n (f3a n) (f3b n) k = 4 * n) := by
  have hc : k = 0 ∨
      k = 1 ∨
      k = 2 ∨
      k = 3 ∨
      k = 4 ∨
      k = 5 ∨
      k = 6 ∨
      (7 ≤ k ∧ k + 10 ≤ n ∧ k % 4 = 0) ∨
      (7 ≤ k ∧ k + 10 ≤ n ∧ k % 4 = 1) ∨
      (7 ≤ k ∧ k + 10 ≤ n ∧ k % 4 = 2) ∨
      (7 ≤ k ∧ k + 10 ≤ n ∧ k % 4 = 3) ∨
      k + 1 = n ∨
      k + 2 = n ∨
      k + 3 = n ∨
      k + 4 = n ∨
      k + 5 = n ∨
      k + 6 = n ∨
      k + 7 = n ∨
      k + 8 = n ∨
      k + 9 = n := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by subst h; exact f3w_l0 hn hr⟩
  · exact Or.inr <| Or.inl ⟨h, by subst h; exact f3w_l1 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3w_l2 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3w_l3 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3w_l4 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3w_l5 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, by subst h; exact f3w_l6 hn hr⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3w_m0 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3w_m1 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3w_m2 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, h.2.1, h.2.2, f3w_m3 hn hr k h.1 h.2.1 h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3w_r1 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3w_r2 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3w_r3 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3w_r4 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3w_r5 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3w_r6 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3w_r7 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h, f3w_r8 hn hr k h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| ⟨h, f3w_r9 hn hr k h⟩

theorem f3_three {n : ℕ} (hn : 19 ≤ n) (hr : n % 4 = 3) :
    ∃ L : Labeling n, L.IsLocalAntimagic ∧ L.numColors ≤ 3 :=
  exists_of_valid (a := f3a n) (b := f3b n)
    ⟨f3a_mem hn hr, f3a_inj hn hr, f3b_mem hn hr, f3b_inj hn hr⟩
    (fun k hk => by
      rcases f3w_spec hn hr k (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases f3w_spec hn hr (k + 1) (by omega) with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> omega)
    ({3 * n - 2, 4 * n, 4 * n + 2} : Finset ℕ)
    (fun k hk => by
      rcases f3w_spec hn hr k hk with ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ <;> rw [hw] <;> simp)
    Finset.card_le_three

/-! ## Main results -/

theorem svtlaPath_le {n : ℕ} {L : Labeling n} (hL : L.IsLocalAntimagic) :
    svtlaPath n ≤ L.numColors :=
  Nat.sInf_le ⟨L, hL, rfl⟩

theorem le_svtlaPath {n m : ℕ} (hne : ∃ L : Labeling n, L.IsLocalAntimagic)
    (h : ∀ L : Labeling n, L.IsLocalAntimagic → m ≤ L.numColors) : m ≤ svtlaPath n := by
  obtain ⟨L, hL⟩ := hne
  refine le_csInf ⟨L.numColors, L, hL, rfl⟩ ?_
  rintro k ⟨L', hL', rfl⟩
  exact h L' hL'

/-- For every `n ≥ 3` with `n ≠ 7`, `P_n` has a super vertex total local antimagic labeling
with at most three distinct weights. -/
theorem svtla_path_le_three_of_ne_seven (n : ℕ) (hn : 3 ≤ n) (h7 : n ≠ 7) :
    ∃ L : Labeling n, L.IsLocalAntimagic ∧ L.numColors ≤ 3 := by
  rcases (show n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 15 ∨
      (4 ≤ n ∧ n % 4 = 0) ∨ (13 ≤ n ∧ n % 4 = 1) ∨ (14 ≤ n ∧ n % 4 = 2) ∨
      (19 ≤ n ∧ n % 4 = 3) by omega) with h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact small_three_3
  · subst h; exact small_three_5
  · subst h; exact small_three_6
  · subst h; exact small_three_9
  · subst h; exact small_three_10
  · subst h; exact small_three_11
  · subst h; exact small_three_15
  · exact f0_three h.1 h.2
  · exact f1_three h.1 h.2
  · exact f2_three h.1 h.2
  · exact f3_three h.1 h.2

/-- The set defining `svtlaPath n` is nonempty for `n ≥ 3`, so the infimum is attained. -/
theorem svtla_set_nonempty (n : ℕ) (hn : 3 ≤ n) :
    {k | ∃ L : Labeling n, L.IsLocalAntimagic ∧ L.numColors = k}.Nonempty := by
  by_cases h7 : n = 7
  · subst h7
    obtain ⟨L, hL, -⟩ := seven_four
    exact ⟨_, L, hL, rfl⟩
  · obtain ⟨L, hL, -⟩ := svtla_path_le_three_of_ne_seven n hn h7
    exact ⟨_, L, hL, rfl⟩

theorem svtla_path_seven_eq_four : svtlaPath 7 = 4 := by
  obtain ⟨L, hL, hc⟩ := seven_four
  exact le_antisymm ((svtlaPath_le hL).trans hc)
    (le_svtlaPath ⟨L, hL⟩ svtla_path_seven_ge_four)

theorem svtlaPath_eq_three {n : ℕ} (hn : 3 ≤ n) (h7 : n ≠ 7) : svtlaPath n = 3 := by
  obtain ⟨L, hL, hc⟩ := svtla_path_le_three_of_ne_seven n hn h7
  exact le_antisymm ((svtlaPath_le hL).trans hc)
    (le_svtlaPath ⟨L, hL⟩ (fun L' hL' => svtla_path_ge_three hn L' hL'))

/-- **Problem 2.5, complete answer.** `svtla(P_n) = 4` for `n = 7` and `3` for every other
`n ≥ 3`. -/
theorem pawar_problem_2_5_complete (n : ℕ) (hn : 3 ≤ n) :
    svtlaPath n = if n = 7 then 4 else 3 := by
  split_ifs with h
  · subst h
    exact svtla_path_seven_eq_four
  · exact svtlaPath_eq_three hn h

/-- First claim of Problem 2.5 (true): `svtla(P_n) = 3` for `n ≡ 1, 2 (mod 4)`. -/
theorem pawar_problem_2_5_part1_true (n : ℕ) (hn : 3 ≤ n) (h : n % 4 = 1 ∨ n % 4 = 2) :
    svtlaPath n = 3 :=
  svtlaPath_eq_three hn (by omega)

/-- Second claim of Problem 2.5 (false beyond `n = 7`): `svtla(P_n) = 3`, not `4`, for every
`n ≥ 11` with `n ≡ 3 (mod 4)`. -/
theorem pawar_problem_2_5_part2_false : ∀ n ≥ 11, n % 4 = 3 → svtlaPath n = 3 :=
  fun n hn _ => svtlaPath_eq_three (by omega) (by omega)

/-- The second claim of Problem 2.5, as stated, is false. -/
theorem pawar_problem_2_5_part2_not : ¬ ∀ n ≥ 7, n % 4 = 3 → svtlaPath n = 4 := by
  intro h
  have h11 := h 11 (by norm_num) (by norm_num)
  rw [pawar_problem_2_5_part2_false 11 (by norm_num) (by norm_num)] at h11
  exact absurd h11 (by norm_num)

end PawarSuperTotalAntimagicPath
