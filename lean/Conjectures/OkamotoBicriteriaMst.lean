import Mathlib

/-!
# Okamoto's bicriteria minimum spanning tree problem in time `O*(1.7765^|E|)`

Y. Okamoto (Dagstuhl Seminar 08431, *Open Problems — Moderately Exponential Time Algorithms*,
2008, p. 7) asks for an algorithm deciding whether a connected multigraph `G = (V, E)` with edge
costs `c₁, c₂` has a spanning tree `T` with `c₁(T) ≤ b₁` and `c₂(T) ≤ b₂`, in time `O*(c^|E|)`
for some `c < 2`.

The accompanying paper gives a branching algorithm (minimum-degree vertex branching with deferred
parallel bundles, balanced meet-in-the-middle leaves) whose running time is `O*(T₁ + T₂)`, where
`T₁ ≤ Π_v ω₁(deg v)` and `T₂ ≤ (Π_v ψ₂(deg v))^{1/2}` by a measure-and-conquer induction. This file
formalizes:

* the decision problem (`Multigraph`, `Multigraph.IsSpanningTree`, `BicriteriaMST`);
* exactness of the leaf solver: feasibility over a disjoint union of Minkowski sums of cost sets
  is decided by the two-dimensional dominance sweep (`bicriteria_iff_leaves`), and replacing each
  factor by its Pareto front preserves feasibility (`feasible_pareto_iff`,
  `paretoFront_add_subset`);
* the balancing inequality of the meet-in-the-middle split (`balanced_split_sq_lt`);
* the measure-and-conquer induction principle (`measure_and_conquer`);
* the weight tables `omega1`, `psi2` (scaled by `scale = 10⁵`), their monotonicity, tail form,
  Kirchhoff–Hadamard leaf dominance and the truncation inequalities of Lemma 4;
* the branching inequalities for every neighbourhood configuration of a vertex of minimum
  degree `2 ≤ d ≤ 6` (`branching_certified`, checked by kernel evaluation of an exact integer
  certificate, together with permutation invariance and completeness of the enumeration);
* the conversion to edge counts: `Π_v ω₁(deg v) ≤ 1.7437^|E|` and
  `(Π_v ψ₂(deg v))^{1/2} ≤ 1.7765^|E|` for every multigraph (`potential1_le`, `potential2_le`),
  with `1.7765 < √(27/8)` (`gamma2_lt_sqrt_27_8`).

The spanning-tree bijections (Lemma 2), the Kirchhoff–Hadamard bound `τ(G) ≤ Π_v deg v`
(Lemma 1), the running-time accounting of the recursion and the reduction from arbitrary
neighbour degrees to degree classes (Lemma 4, beyond the two inequalities proved here) are
proved in the paper only.
-/

open Finset

namespace OkamotoBicriteriaMst

/-! ## 1. The decision problem -/

/-- A finite multigraph: edge `e` joins `(ends e).1` and `(ends e).2`. Parallel edges and loops
are allowed in the data. -/
structure Multigraph (V ι : Type*) where
  /-- The two endpoints of each edge. -/
  ends : ι → V × V

variable {V ι : Type*}

/-- `u` and `v` are joined by a walk using only edges of `T`. -/
def Multigraph.Joined (G : Multigraph V ι) (T : Finset ι) : V → V → Prop :=
  Relation.EqvGen fun x y => ∃ e ∈ T, G.ends e = (x, y)

/-- `T` is a spanning tree: it connects all vertices and has `|V| - 1` edges. -/
def Multigraph.IsSpanningTree [Fintype V] (G : Multigraph V ι) (T : Finset ι) : Prop :=
  (∀ u v, G.Joined T u v) ∧ T.card + 1 = Fintype.card V

/-- Okamoto's bicriteria spanning tree problem with costs `c e = (c₁ e, c₂ e)` and budgets
`b = (b₁, b₂)`; the order on `ℝ × ℝ` is componentwise. -/
def BicriteriaMST [Fintype V] (G : Multigraph V ι) (c : ι → ℝ × ℝ) (b : ℝ × ℝ) : Prop :=
  ∃ T, G.IsSpanningTree T ∧ ∑ e ∈ T, c e ≤ b

/-! ## 2. Pareto fronts and the dominance sweep -/

open Pointwise

open Classical in
/-- Elements of `A` that are not dominated by another element of `A`. -/
noncomputable def paretoFront (A : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  A.filter fun x => ∀ y ∈ A, y ≤ x → y = x

theorem paretoFront_subset (A : Finset (ℝ × ℝ)) : paretoFront A ⊆ A :=
  filter_subset _ _

/-- Every element of a finite cost set is dominated by an element of its Pareto front. -/
theorem exists_paretoFront_le {A : Finset (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ A) :
    ∃ y ∈ paretoFront A, y ≤ x := by
  classical
  obtain ⟨y, hy, hmin⟩ :=
    (A.filter (· ≤ x)).exists_min_image (fun z => z.1 + z.2) ⟨x, mem_filter.2 ⟨hx, le_rfl⟩⟩
  rw [mem_filter] at hy
  refine ⟨y, mem_filter.2 ⟨hy.1, fun z hz hzy => ?_⟩, hy.2⟩
  have h := hmin z (mem_filter.2 ⟨hz, hzy.trans hy.2⟩)
  obtain ⟨h1, h2⟩ := Prod.le_def.1 hzy
  exact Prod.ext (by linarith) (by linarith)

theorem feasible_add_iff (A B : Finset (ℝ × ℝ)) (b : ℝ × ℝ) :
    (∃ z ∈ A + B, z ≤ b) ↔ ∃ x ∈ A, ∃ y ∈ B, x + y ≤ b := by
  constructor
  · rintro ⟨z, hz, hzb⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    exact ⟨x, hx, y, hy, hzb⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨x + y, add_mem_add hx hy, h⟩

/-- Pareto-front preservation: feasibility of a Minkowski sum is unchanged when both summands
are replaced by their Pareto fronts. -/
theorem feasible_pareto_iff (A B : Finset (ℝ × ℝ)) (b : ℝ × ℝ) :
    (∃ z ∈ A + B, z ≤ b) ↔ ∃ z ∈ paretoFront A + paretoFront B, z ≤ b := by
  rw [feasible_add_iff, feasible_add_iff]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨x', hx', hxx⟩ := exists_paretoFront_le hx
    obtain ⟨y', hy', hyy⟩ := exists_paretoFront_le hy
    exact ⟨x', hx', y', hy', (add_le_add hxx hyy).trans h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨x, paretoFront_subset A hx, y, paretoFront_subset B hy, h⟩

/-- Every Pareto-optimal point of a Minkowski sum is a sum of Pareto-optimal points. -/
theorem paretoFront_add_subset (A B : Finset (ℝ × ℝ)) :
    paretoFront (A + B) ⊆ paretoFront A + paretoFront B := by
  intro z hz
  rw [paretoFront, mem_filter] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz.1
  obtain ⟨x', hx', hxx⟩ := exists_paretoFront_le hx
  obtain ⟨y', hy', hyy⟩ := exists_paretoFront_le hy
  have heq := hz.2 (x' + y')
    (add_mem_add (paretoFront_subset A hx') (paretoFront_subset B hy')) (add_le_add hxx hyy)
  exact mem_add.2 ⟨x', hx', y', hy', heq⟩

/-- Correctness of the two-dimensional dominance sweep: a feasible pair exists iff for some
`y ∈ B` the least `c₂` among `x ∈ A` with `x.1 ≤ b.1 - y.1` fits the second budget. -/
theorem feasible_add_iff_sweep (A B : Finset (ℝ × ℝ)) (b : ℝ × ℝ) :
    (∃ x ∈ A, ∃ y ∈ B, x + y ≤ b) ↔
      ∃ y ∈ B, ∃ h : (A.filter fun x => x.1 ≤ b.1 - y.1).Nonempty,
        (A.filter fun x => x.1 ≤ b.1 - y.1).inf' h Prod.snd + y.2 ≤ b.2 := by
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨h1, h2⟩ := Prod.le_def.1 h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    have hxf : x ∈ A.filter fun x => x.1 ≤ b.1 - y.1 := mem_filter.2 ⟨hx, by linarith⟩
    refine ⟨y, hy, ⟨x, hxf⟩, ?_⟩
    have := inf'_le Prod.snd hxf
    linarith
  · rintro ⟨y, hy, h, hle⟩
    obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_inf' h Prod.snd
    rw [mem_filter] at hx
    rw [hxeq] at hle
    refine ⟨x, hx.1, y, hy, Prod.le_def.2 ⟨?_, ?_⟩⟩
    · simp only [Prod.fst_add]
      linarith [hx.2]
    · simp only [Prod.snd_add]
      linarith

/-- Exactness of the algorithm: if the cost vectors of the spanning trees are the union over the
leaves `ℓ` of Minkowski sums `A ℓ + B ℓ` (the decomposition produced by the branching), then the
problem is decided by the dominance sweep at the leaves. -/
theorem bicriteria_iff_leaves [Fintype V] {κ : Type*} [DecidableEq κ] (G : Multigraph V ι)
    (c : ι → ℝ × ℝ) (b : ℝ × ℝ) (trees : Finset (Finset ι))
    (htrees : ∀ T, T ∈ trees ↔ G.IsSpanningTree T) (leaves : Finset κ)
    (A B : κ → Finset (ℝ × ℝ))
    (hpart : trees.image (fun T => ∑ e ∈ T, c e) = leaves.biUnion fun ℓ => A ℓ + B ℓ) :
    BicriteriaMST G c b ↔
      ∃ ℓ ∈ leaves, ∃ y ∈ B ℓ, ∃ h : ((A ℓ).filter fun x => x.1 ≤ b.1 - y.1).Nonempty,
        ((A ℓ).filter fun x => x.1 ≤ b.1 - y.1).inf' h Prod.snd + y.2 ≤ b.2 := by
  have h1 : BicriteriaMST G c b ↔ ∃ z ∈ trees.image (fun T => ∑ e ∈ T, c e), z ≤ b := by
    constructor
    · rintro ⟨T, hT, hc⟩
      exact ⟨_, mem_image_of_mem _ ((htrees T).2 hT), hc⟩
    · rintro ⟨z, hz, hzb⟩
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hz
      exact ⟨T, (htrees T).1 hT, hzb⟩
  rw [h1, hpart]
  constructor
  · rintro ⟨z, hz, hzb⟩
    obtain ⟨ℓ, hℓ, hzℓ⟩ := mem_biUnion.1 hz
    exact ⟨ℓ, hℓ, (feasible_add_iff_sweep _ _ _).1 ((feasible_add_iff _ _ _).1 ⟨z, hzℓ, hzb⟩)⟩
  · rintro ⟨ℓ, hℓ, h⟩
    obtain ⟨z, hz, hzb⟩ := (feasible_add_iff _ _ _).2 ((feasible_add_iff_sweep _ _ _).2 h)
    exact ⟨z, mem_biUnion.2 ⟨ℓ, hℓ, hz⟩, hzb⟩

/-! ## 3. Balancing the meet-in-the-middle split -/

/-- If the left list `x` is at least the right list `y` and moving the last bundle (of size `k`)
was still needed, i.e. `x < k² y`, then `x² < k² (x y)`; with `x y = A · B` this is
`|𝒜| < k √(A B)`. -/
theorem balanced_split_sq_lt (x y k : ℕ) (hyx : y ≤ x) (hk : x < k * k * y) :
    x * x < k * k * (x * y) := by
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h
      have : y = 0 := by omega
      subst this
      simp at hk
    · exact h
  calc x * x < x * (k * k * y) := Nat.mul_lt_mul_of_pos_left hk hx
    _ = k * k * (x * y) := by ring

/-! ## 4. The measure-and-conquer induction principle -/

private theorem list_sum_map_le {β : Type*} (l : List β) (f g : β → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- If at every node either `T ≤ μ` (a leaf), or `T` is bounded by a nonnegative combination
`Σ λ_c T(child_c)` of strictly smaller children with `Σ λ_c μ(child_c) ≤ μ`, then `T ≤ μ`
everywhere. -/
theorem measure_and_conquer {α : Type*} (size : α → ℕ) (T μ : α → ℝ)
    (step : ∀ x, T x ≤ μ x ∨ ∃ cs : List (ℝ × α), (∀ c ∈ cs, 0 ≤ c.1 ∧ size c.2 < size x) ∧
      T x ≤ (cs.map fun c => c.1 * T c.2).sum ∧ (cs.map fun c => c.1 * μ c.2).sum ≤ μ x) :
    ∀ x, T x ≤ μ x := by
  intro x
  induction hn : size x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases step x with h | ⟨cs, hcs, hT, hμ⟩
    · exact h
    · refine hT.trans (le_trans (list_sum_map_le _ _ _ fun c hc => ?_) hμ)
      have hlt : size c.2 < n := by rw [← hn]; exact (hcs c hc).2
      exact mul_le_mul_of_nonneg_left (ih (size c.2) hlt c.2 rfl) (hcs c hc).1

/-! ## 5. The weight tables

`ω₁(d) = omega1 d / scale` and `ψ₂(d) = psi2 d / scale` with `scale = 10⁵`. In the notation of the
paper `W₁ = log₂ ω₁` and `W₂ = ½ log₂ ψ₂`; the tails are `ω₁(d) = d` and `ψ₂(d) = 7.85712 d`
for `d ≥ 7`. -/

/-- The common denominator of the weight tables. -/
def scale : ℕ := 100000

/-- `scale · ω₁(d)`, the weight for `T₁ = Σ_leaves τ(G')`. -/
def omega1 : ℕ → ℕ
  | 0 => 100000
  | 1 => 100000
  | 2 => 154007
  | 3 => 220916
  | 4 => 304048
  | 5 => 401194
  | 6 => 491639
  | d + 7 => 100000 * (d + 7)

/-- `scale · ψ₂(d)`, the squared weight for `T₂ = Σ_leaves √(τ(G') B(𝓛))`. -/
def psi2 : ℕ → ℕ
  | 0 => 100000
  | 1 => 100000
  | 2 => 247598
  | 3 => 528535
  | 4 => 995899
  | 5 => 1769169
  | 6 => 2864080
  | d + 7 => 785712 * (d + 7)

theorem omega1_tail (d : ℕ) (hd : 7 ≤ d) : omega1 d = scale * d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rfl

theorem psi2_tail (d : ℕ) (hd : 7 ≤ d) : psi2 d = 785712 * d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rfl

theorem omega1_mono : Monotone omega1 := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> decide
  · rw [omega1_tail n h, omega1_tail (n + 1) (by omega)]
    unfold scale
    omega

theorem psi2_mono : Monotone psi2 := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> decide
  · rw [psi2_tail n h, psi2_tail (n + 1) (by omega)]
    omega

/-- Kirchhoff–Hadamard leaf dominance: at a leaf every degree is `≥ 7`, and there
`ω₁(d) ≥ d` and `ψ₂(d) ≥ d`, so `τ ≤ Π deg ≤ Π ω₁` and `√τ ≤ (Π ψ₂)^{1/2}`. -/
theorem leaf_dominance (d : ℕ) (hd : 7 ≤ d) :
    scale * d ≤ omega1 d ∧ scale * d ≤ psi2 d := by
  rw [omega1_tail d hd, psi2_tail d hd]
  unfold scale
  omega

/-- A single neighbour (`t = 1`): the branching factors `λ₁ / ω₁(d) = 1 / ω₁(d)` and
`λ₂² / ψ₂(d) = d / ψ₂(d)` are `< 1` for `2 ≤ d ≤ 6`. -/
theorem single_neighbour_branch (d : ℕ) (hd2 : 2 ≤ d) (hd6 : d ≤ 6) :
    scale < omega1 d ∧ d * scale < psi2 d := by
  interval_cases d <;> decide

/-- Lemma 4, deletion drops: `ω(a - m) ≤ ω(a)`, so dropping the factor `ω(a - m) / ω(a)` for
a neighbour of large degree can only increase a branching term. -/
theorem drop_le (a m : ℕ) : omega1 (a - m) ≤ omega1 a ∧ psi2 (a - m) ≤ psi2 a :=
  ⟨omega1_mono (Nat.sub_le a m), psi2_mono (Nat.sub_le a m)⟩

/-- Lemma 4, contractions: for `a ≥ 10` and any `k`, `ω(a + k) / ω(a) ≤ ω(10 + k) / ω(10)`, so
lowering a neighbour degree `a ≥ 10` to the class `10` can only increase a contraction term. -/
theorem contract_trunc (a k : ℕ) (ha : 10 ≤ a) :
    omega1 (a + k) * omega1 10 ≤ omega1 (10 + k) * omega1 a ∧
      psi2 (a + k) * psi2 10 ≤ psi2 (10 + k) * psi2 a := by
  rw [omega1_tail (a + k) (by omega), omega1_tail 10 (by norm_num),
    omega1_tail (10 + k) (by omega), omega1_tail a (by omega), psi2_tail (a + k) (by omega),
    psi2_tail 10 (by norm_num), psi2_tail (10 + k) (by omega), psi2_tail a (by omega)]
  have key : (a + k) * 10 ≤ (10 + k) * a := by nlinarith [Nat.mul_le_mul_right k ha]
  unfold scale
  constructor
  · calc 100000 * (a + k) * (100000 * 10) = 100000 * 100000 * ((a + k) * 10) := by ring
      _ ≤ 100000 * 100000 * ((10 + k) * a) := Nat.mul_le_mul_left _ key
      _ = 100000 * (10 + k) * (100000 * a) := by ring
  · calc 785712 * (a + k) * (785712 * 10) = 785712 * 785712 * ((a + k) * 10) := by ring
      _ ≤ 785712 * 785712 * ((10 + k) * a) := Nat.mul_le_mul_left _ key
      _ = 785712 * (10 + k) * (785712 * a) := by ring

/-! ## 6. From weights to edge counts -/

private theorem tail1 (d : ℕ) (hd : 7 ≤ d) : d ^ 2 * 10000 ^ d ≤ 17437 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hstep : (d + 1) ^ 2 * 10000 ≤ 17437 * d ^ 2 := by nlinarith
    calc (d + 1) ^ 2 * 10000 ^ (d + 1) = ((d + 1) ^ 2 * 10000) * 10000 ^ d := by ring
      _ ≤ (17437 * d ^ 2) * 10000 ^ d := Nat.mul_le_mul_right _ hstep
      _ = 17437 * (d ^ 2 * 10000 ^ d) := by ring
      _ ≤ 17437 * 17437 ^ d := Nat.mul_le_mul_left _ ih
      _ = 17437 ^ (d + 1) := by ring

private theorem tail2 (d : ℕ) (hd : 7 ≤ d) : 785712 * d * 10000 ^ d ≤ 17765 ^ d * 100000 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hstep : (d + 1) * 10000 ≤ 17765 * d := by omega
    calc 785712 * (d + 1) * 10000 ^ (d + 1) = 785712 * ((d + 1) * 10000) * 10000 ^ d := by ring
      _ ≤ 785712 * (17765 * d) * 10000 ^ d := by gcongr
      _ = 17765 * (785712 * d * 10000 ^ d) := by ring
      _ ≤ 17765 * (17765 ^ d * 100000) := Nat.mul_le_mul_left _ ih
      _ = 17765 ^ (d + 1) * 100000 := by ring

/-- `ω₁(d)² ≤ 1.7437^d` for every `d`, in integer form. -/
theorem omega1_sq_le_nat (d : ℕ) : omega1 d ^ 2 * 10000 ^ d ≤ 17437 ^ d * scale ^ 2 := by
  rcases Nat.lt_or_ge d 7 with h | h
  · interval_cases d <;> norm_num [omega1, scale]
  · rw [omega1_tail d h]
    calc (scale * d) ^ 2 * 10000 ^ d = scale ^ 2 * (d ^ 2 * 10000 ^ d) := by ring
      _ ≤ scale ^ 2 * 17437 ^ d := Nat.mul_le_mul_left _ (tail1 d h)
      _ = 17437 ^ d * scale ^ 2 := by ring

/-- `ψ₂(d) ≤ 1.7765^d` for every `d`, in integer form. -/
theorem psi2_le_nat (d : ℕ) : psi2 d * 10000 ^ d ≤ 17765 ^ d * scale := by
  rcases Nat.lt_or_ge d 7 with h | h
  · interval_cases d <;> norm_num [psi2, scale]
  · rw [psi2_tail d h]
    exact tail2 d h

theorem omega1_le_gamma1 (d : ℕ) : ((omega1 d : ℝ) / scale) ^ 2 ≤ (17437 / 10000 : ℝ) ^ d := by
  have h := omega1_sq_le_nat d
  have hs : (0 : ℝ) < scale := by unfold scale; norm_num
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem psi2_le_gamma2 (d : ℕ) : (psi2 d : ℝ) / scale ≤ (17765 / 10000 : ℝ) ^ d := by
  have h := psi2_le_nat d
  have hs : (0 : ℝ) < scale := by unfold scale; norm_num
  rw [div_pow, div_le_div_iff₀ hs (by positivity)]
  exact_mod_cast h

/-- Degree of `v`, ignoring loops (which never lie on a spanning tree). -/
def Multigraph.deg [Fintype ι] [DecidableEq V] (G : Multigraph V ι) (v : V) : ℕ :=
  (univ.filter fun e => (G.ends e).1 ≠ (G.ends e).2 ∧ (G.ends e).1 = v).card +
    (univ.filter fun e => (G.ends e).1 ≠ (G.ends e).2 ∧ (G.ends e).2 = v).card

/-- The non-loop edges. -/
def Multigraph.nonLoops [Fintype ι] [DecidableEq V] (G : Multigraph V ι) : Finset ι :=
  univ.filter fun e => (G.ends e).1 ≠ (G.ends e).2

/-- Handshaking lemma for multigraphs: `Σ_v deg v = 2 |E|` (loops removed). -/
theorem sum_deg [Fintype V] [Fintype ι] [DecidableEq V] (G : Multigraph V ι) :
    ∑ v, G.deg v = 2 * G.nonLoops.card := by
  unfold Multigraph.deg
  rw [sum_add_distrib]
  have h1 : ∑ v, (univ.filter fun e => (G.ends e).1 ≠ (G.ends e).2 ∧ (G.ends e).1 = v).card =
      G.nonLoops.card := by
    rw [card_eq_sum_card_fiberwise (f := fun e => (G.ends e).1) (s := G.nonLoops) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    ext e
    simp [Multigraph.nonLoops]
  have h2 : ∑ v, (univ.filter fun e => (G.ends e).1 ≠ (G.ends e).2 ∧ (G.ends e).2 = v).card =
      G.nonLoops.card := by
    rw [card_eq_sum_card_fiberwise (f := fun e => (G.ends e).2) (s := G.nonLoops) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    ext e
    simp [Multigraph.nonLoops]
  rw [h1, h2]
  ring

/-- The `T₁` potential is at most `1.7437^|E|`. -/
theorem potential1_le [Fintype V] [Fintype ι] [DecidableEq V] (G : Multigraph V ι) :
    ∏ v, ((omega1 (G.deg v) : ℝ) / scale) ≤ (17437 / 10000 : ℝ) ^ G.nonLoops.card := by
  set P := ∏ v, ((omega1 (G.deg v) : ℝ) / scale)
  have hP : 0 ≤ P := prod_nonneg fun _ _ => by positivity
  have hQ : (0 : ℝ) ≤ (17437 / 10000 : ℝ) ^ G.nonLoops.card := by positivity
  have hsq : P ^ 2 ≤ ((17437 / 10000 : ℝ) ^ G.nonLoops.card) ^ 2 := by
    calc P ^ 2 = ∏ v, ((omega1 (G.deg v) : ℝ) / scale) ^ 2 := (prod_pow _ _ _).symm
      _ ≤ ∏ v, (17437 / 10000 : ℝ) ^ G.deg v :=
          prod_le_prod (fun _ _ => by positivity) (fun v _ => omega1_le_gamma1 _)
      _ = ((17437 / 10000 : ℝ) ^ G.nonLoops.card) ^ 2 := by
          rw [prod_pow_eq_pow_sum, sum_deg, ← pow_mul, mul_comm]
  nlinarith

/-- The `T₂` potential is at most `1.7765^|E|`. -/
theorem potential2_le [Fintype V] [Fintype ι] [DecidableEq V] (G : Multigraph V ι) :
    Real.sqrt (∏ v, ((psi2 (G.deg v) : ℝ) / scale)) ≤ (17765 / 10000 : ℝ) ^ G.nonLoops.card := by
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (17765 / 10000 : ℝ) ^ G.nonLoops.card)]
  apply Real.sqrt_le_sqrt
  calc ∏ v, ((psi2 (G.deg v) : ℝ) / scale) ≤ ∏ v, (17765 / 10000 : ℝ) ^ G.deg v :=
        prod_le_prod (fun _ _ => by positivity) (fun v _ => psi2_le_gamma2 _)
    _ = ((17765 / 10000 : ℝ) ^ G.nonLoops.card) ^ 2 := by
        rw [prod_pow_eq_pow_sum, sum_deg, ← pow_mul, mul_comm]

/-- The bases: `1.7437 < 1.7765 < √(27/8)`, the sharp per-edge spanning-tree growth rate. -/
theorem gamma2_lt_sqrt_27_8 :
    (17437 / 10000 : ℝ) < 17765 / 10000 ∧ (17765 / 10000 : ℝ) < Real.sqrt (27 / 8) := by
  refine ⟨by norm_num, ?_⟩
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

/-- `1.7765` is also below McKay's `5`-regular rate `(4⁴ / 15^{3/2})^{2/5}`, whose fifth power
is `65536 / 3375`. -/
theorem gamma2_pow5_lt_mckay5 : (17765 / 10000 : ℝ) ^ 5 < 65536 / 3375 := by
  norm_num

/-! ## 7. The branching inequalities

A configuration is a list of neighbours `(mᵢ, aᵢ)` of the branching vertex `v` of minimum degree
`d`: `mᵢ ≥ 1` parallel edges join `v` to `uᵢ`, and `aᵢ ∈ [d, 10]` is the degree class of `uᵢ`,
where `10` stands for every degree `≥ 10`. For a weight table `w`, `branchTerms` lists, over a
common denominator `branchDenom = w(d) Π w(aᵢ)`, the numerators of `λ · 2^{-Δ}` for the leaf
branch and for every contraction branch `I` with `|I| ≥ 2`:

* leaf: `λ_leaf · scale · Π_j drop_j`, with `drop_j = w(a_j - m_j)` (or `w(10)` for class `10`);
* contraction `I`: `λ_I · scale^{|I|} · w(Σ_{i∈I} (aᵢ - mᵢ)) · Π_{j∉I} drop_j`.

For `T₁` all `λ = 1`; for `T₂` the squares `λ_leaf² = d` and `λ_I² = Π_{i∈I} mᵢ` are used. -/

/-- `drop` factor of a neighbour outside the contracted set. -/
def dropW (w : ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.2 = 10 then w 10 else w (p.2 - p.1)

/-- Put neighbour `p` into the contracted set. -/
def extendIn (p : ℕ × ℕ) (e : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (e.1 + 1, e.2.1 * p.1, e.2.2.1 + (p.2 - p.1), e.2.2.2)

/-- Keep neighbour `p` outside the contracted set. -/
def extendOut (w : ℕ → ℕ) (p : ℕ × ℕ) (e : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (e.1, e.2.1, e.2.2.1, e.2.2.2 * dropW w p)

/-- For every subset `I` of the neighbours:
`(|I|, Π_{i∈I} mᵢ, Σ_{i∈I} (aᵢ - mᵢ), Π_{j∉I} drop_j)`. -/
def subsetData (w : ℕ → ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | [] => [(0, 1, 0, 1)]
  | p :: l => (subsetData w l).flatMap fun e => [extendIn p e, extendOut w p e]

/-- Numerators of the branching terms (leaf term with multiplier `leafMul`; contraction terms
weighted by `Π mᵢ` when `useM`). -/
def branchTerms (w : ℕ → ℕ) (leafMul : ℕ) (useM : Bool) (l : List (ℕ × ℕ)) : List ℕ :=
  (subsetData w l).filterMap fun e =>
    if e.1 = 0 then some (leafMul * scale * e.2.2.2)
    else if e.1 = 1 then none
    else some ((if useM then e.2.1 else 1) * scale ^ e.1 * w e.2.2.1 * e.2.2.2)

/-- Common denominator `w(d) Π w(aᵢ)`. -/
def branchDenom (w : ℕ → ℕ) (d : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  w d * (l.map fun p => w p.2).prod

/-- The `T₁` branching number `Σ 2^{-Δ}` of a configuration. -/
noncomputable def phi1 (d : ℕ) (l : List (ℕ × ℕ)) : ℝ :=
  ((branchTerms omega1 1 false l).map fun n : ℕ => (n : ℝ) / branchDenom omega1 d l).sum

/-- The `T₂` branching number `Σ λ 2^{-Δ}` of a configuration. -/
noncomputable def phi2 (d : ℕ) (l : List (ℕ × ℕ)) : ℝ :=
  ((branchTerms psi2 d true l).map fun n : ℕ => Real.sqrt ((n : ℝ) / branchDenom psi2 d l)).sum

/-- A configuration at a vertex of minimum degree `d` with at least two distinct neighbours. -/
def ValidConfig (d : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  2 ≤ l.length ∧ (l.map Prod.fst).sum = d ∧ ∀ p ∈ l, 1 ≤ p.1 ∧ d ≤ p.2 ∧ p.2 ≤ 10

/-! ### Permutation invariance -/

private theorem flatMap_perm_left {α β : Type*} (l : List α) {f g : α → List β}
    (h : ∀ a ∈ l, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (ih fun x hx => h x (by simp [hx]))

private theorem extendIn_comm (p q : ℕ × ℕ) (e : ℕ × ℕ × ℕ × ℕ) :
    extendIn q (extendIn p e) = extendIn p (extendIn q e) := by
  ext <;> simp only [extendIn] <;> ring

private theorem extendOut_comm (w : ℕ → ℕ) (p q : ℕ × ℕ) (e : ℕ × ℕ × ℕ × ℕ) :
    extendOut w q (extendOut w p e) = extendOut w p (extendOut w q e) := by
  show (e.1, e.2.1, e.2.2.1, e.2.2.2 * dropW w p * dropW w q) =
    (e.1, e.2.1, e.2.2.1, e.2.2.2 * dropW w q * dropW w p)
  rw [Nat.mul_right_comm]

private theorem extendIn_out (w : ℕ → ℕ) (p q : ℕ × ℕ) (e : ℕ × ℕ × ℕ × ℕ) :
    extendOut w q (extendIn p e) = extendIn p (extendOut w q e) := rfl

theorem subsetData_perm (w : ℕ → ℕ) {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) :
    (subsetData w l₁).Perm (subsetData w l₂) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons p _ ih =>
    simp only [subsetData]
    exact ih.flatMap_right _
  | swap p q l =>
    simp only [subsetData, List.flatMap_assoc]
    refine flatMap_perm_left _ fun e _ => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append]
    rw [extendIn_comm p q, extendIn_out w p q, ← extendIn_out w q p, extendOut_comm w p q]
    exact (List.Perm.swap _ _ _).cons _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem denom_perm (w : ℕ → ℕ) (d : ℕ) {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) :
    branchDenom w d l₁ = branchDenom w d l₂ := by
  unfold branchDenom
  rw [(h.map _).prod_eq]

theorem phi_perm (d : ℕ) {l₁ l₂ : List (ℕ × ℕ)} (h : l₁.Perm l₂) :
    phi1 d l₁ = phi1 d l₂ ∧ phi2 d l₁ = phi2 d l₂ := by
  constructor
  · unfold phi1 branchTerms
    rw [denom_perm omega1 d h]
    exact (((subsetData_perm omega1 h).filterMap _).map _).sum_eq
  · unfold phi2 branchTerms
    rw [denom_perm psi2 d h]
    exact (((subsetData_perm psi2 h).filterMap _).map _).sum_eq

/-! ### The integer certificate -/

/-- Multiply the guess `x` by `1024` until `x² ≥ n` (at most `f` steps). -/
def sqrtGrow : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, n, x => if x * x < n then sqrtGrow f n (1024 * x) else x

/-- Newton iteration for `⌊√n⌋` from an upper guess `x` (at most `f` steps). -/
def sqrtNewton : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, n, x => if (x + n / x) / 2 < x then sqrtNewton f n ((x + n / x) / 2) else x

/-- An upper bound `r ≥ √n`; the certificate checks `n ≤ r²` directly, so its correctness does
not depend on the convergence of the iteration. -/
def sqrtUp (n : ℕ) : ℕ :=
  let s := sqrtNewton 200 n (sqrtGrow 40 n 1)
  if n ≤ s * s then s else s + 1

/-- Exact check of `phi1 < 1`. -/
def check1 (d : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  decide ((branchTerms omega1 1 false l).sum < branchDenom omega1 d l)

/-- Exact check of `phi2 < 1` via `Σ √nᵢ ≤ Σ rᵢ < √P`. -/
def check2 (d : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  (branchTerms psi2 d true l).all (fun n => decide (n ≤ sqrtUp n * sqrtUp n)) &&
    decide (((branchTerms psi2 d true l).map sqrtUp).sum ^ 2 < branchDenom psi2 d l)

/-- Sort key of a neighbour. -/
def code (p : ℕ × ℕ) : ℕ := 16 * p.1 + p.2

/-- Admissible neighbours for minimum degree `d`. -/
def cands (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (d + 1)).flatMap fun m =>
    (List.range 11).filterMap fun a => if 1 ≤ m ∧ d ≤ a then some (m, a) else none

/-- All lists of admissible neighbours with non-increasing `code`, codes `≤ c`, total
multiplicity `≤ b` and length `≤ f`. -/
def gen (d : ℕ) : ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _, _ => [[]]
  | f + 1, c, b => [] :: ((cands d).filter fun p => code p ≤ c ∧ p.1 ≤ b).flatMap fun p =>
      (gen d f (code p) (b - p.1)).map (p :: ·)

/-- Every sorted configuration of minimum degree `d` passes both checks. -/
def certOK (d : ℕ) : Bool :=
  (gen d d 1000 d).all fun l =>
    !(decide (2 ≤ l.length ∧ (l.map Prod.fst).sum = d)) || (check1 d l && check2 d l)

theorem certOK_two : certOK 2 = true := by decide +kernel
theorem certOK_three : certOK 3 = true := by decide +kernel
theorem certOK_four : certOK 4 = true := by decide +kernel
theorem certOK_five : certOK 5 = true := by decide +kernel
theorem certOK_six : certOK 6 = true := by decide +kernel

private theorem mem_cands {d : ℕ} {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h2 : p.1 ≤ d) (h3 : d ≤ p.2)
    (h4 : p.2 ≤ 10) : p ∈ cands d := by
  obtain ⟨m, a⟩ := p
  dsimp only at h1 h2 h3 h4
  refine List.mem_flatMap.2 ⟨m, List.mem_range.2 (by omega), List.mem_filterMap.2
    ⟨a, List.mem_range.2 (by omega), ?_⟩⟩
  simp [h1, h3]

/-- Completeness of the enumeration. -/
theorem mem_gen (d : ℕ) (l : List (ℕ × ℕ)) :
    ∀ f c b, l.Pairwise (fun p q => code q ≤ code p) → (∀ p ∈ l, p ∈ cands d ∧ code p ≤ c) →
      (l.map Prod.fst).sum ≤ b → l.length ≤ f → l ∈ gen d f c b := by
  induction l with
  | nil =>
    intro f c b _ _ _ _
    cases f <;> simp [gen]
  | cons p l ih =>
    intro f c b hpw hc hs hlen
    cases f with
    | zero => simp at hlen
    | succ f =>
      simp only [List.map_cons, List.sum_cons] at hs
      simp only [List.length_cons] at hlen
      rw [List.pairwise_cons] at hpw
      have hp := hc p (by simp)
      simp only [gen]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, ?_, List.mem_map.2 ⟨l, ?_, rfl⟩⟩)
      · exact List.mem_filter.2 ⟨hp.1, by simp only [decide_eq_true_eq]; exact ⟨hp.2, by omega⟩⟩
      · exact ih f (code p) (b - p.1) hpw.2
          (fun q hq => ⟨(hc q (by simp [hq])).1, hpw.1 q hq⟩) (by omega) (by omega)

private theorem fst_le_sum (l : List (ℕ × ℕ)) (q : ℕ × ℕ) (hq : q ∈ l) :
    q.1 ≤ (l.map Prod.fst).sum := by
  induction l with
  | nil => simp at hq
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hq with rfl | h
    · omega
    · have := ih h
      omega

private theorem length_le_sum (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, 1 ≤ p.1) :
    l.length ≤ (l.map Prod.fst).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun p hp => h p (by simp [hp])
    omega

private theorem sum_map_cast_div (l : List ℕ) (f : ℕ → ℕ) (c : ℝ) :
    (l.map fun n : ℕ => (f n : ℝ) / c).sum = ((l.map f).sum : ℝ) / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

private theorem phi1_lt_of_check {d : ℕ} {l : List (ℕ × ℕ)} (h : check1 d l = true) :
    phi1 d l < 1 := by
  unfold check1 at h
  rw [decide_eq_true_eq] at h
  have hP : (0 : ℝ) < branchDenom omega1 d l := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h
  have e := sum_map_cast_div (branchTerms omega1 1 false l) id (branchDenom omega1 d l)
  simp only [id_eq, List.map_id] at e
  unfold phi1
  rw [e, div_lt_one hP]
  exact_mod_cast h

private theorem phi2_lt_of_check {d : ℕ} {l : List (ℕ × ℕ)} (h : check2 d l = true) :
    phi2 d l < 1 := by
  unfold check2 at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsq, hlt⟩ := h
  set P := branchDenom psi2 d l
  set ts := branchTerms psi2 d true l
  have hP : (0 : ℝ) < P := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hlt
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have key : ∀ n ∈ ts, Real.sqrt ((n : ℝ) / P) ≤ (sqrtUp n : ℝ) / Real.sqrt P := by
    intro n hn
    rw [Real.sqrt_div' _ hP.le]
    have hn' : (n : ℝ) ≤ (sqrtUp n : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast hsq n hn
    have : Real.sqrt n ≤ sqrtUp n := by
      calc Real.sqrt n ≤ Real.sqrt ((sqrtUp n : ℝ) ^ 2) := Real.sqrt_le_sqrt hn'
        _ = sqrtUp n := Real.sqrt_sq (by positivity)
    gcongr
  calc phi2 d l = (ts.map fun n : ℕ => Real.sqrt ((n : ℝ) / P)).sum := rfl
    _ ≤ (ts.map fun n : ℕ => (sqrtUp n : ℝ) / Real.sqrt P).sum := list_sum_map_le _ _ _ key
    _ = ((ts.map sqrtUp).sum : ℝ) / Real.sqrt P := sum_map_cast_div ts sqrtUp _
    _ < 1 := by
      rw [div_lt_one hs, Real.lt_sqrt (by positivity)]
      exact_mod_cast hlt

/-- The branching inequalities: for every configuration at a vertex of minimum degree
`2 ≤ d ≤ 6` with at least two distinct neighbours, both branching numbers are `< 1`. -/
theorem branching_certified {d : ℕ} (hd2 : 2 ≤ d) (hd6 : d ≤ 6) {l : List (ℕ × ℕ)}
    (hl : ValidConfig d l) : phi1 d l < 1 ∧ phi2 d l < 1 := by
  obtain ⟨hlen, hsum, hp⟩ := hl
  let le : ℕ × ℕ → ℕ × ℕ → Bool := fun p q => decide (code q ≤ code p)
  have hperm : (l.mergeSort le).Perm l := List.mergeSort_perm l le
  have hsorted : (l.mergeSort le).Pairwise fun p q => code q ≤ code p := by
    refine (List.pairwise_mergeSort (le := le) ?_ ?_ l).imp ?_
    · intro a b c hab hbc
      simp only [le, decide_eq_true_eq] at hab hbc ⊢
      omega
    · intro a b
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      omega
    · intro a b hab
      simpa [le] using hab
  set l' := l.mergeSort le
  have hp' : ∀ q ∈ l', 1 ≤ q.1 ∧ d ≤ q.2 ∧ q.2 ≤ 10 := fun q hq => hp q (hperm.subset hq)
  have hlen' : 2 ≤ l'.length := by rw [hperm.length_eq]; exact hlen
  have hsum' : (l'.map Prod.fst).sum = d := by rw [(hperm.map _).sum_eq]; exact hsum
  have hmem : l' ∈ gen d d 1000 d := by
    refine mem_gen d l' d 1000 d hsorted (fun q hq => ?_) hsum'.le ?_
    · have hq' := hp' q hq
      have hqd : q.1 ≤ d := hsum' ▸ fst_le_sum l' q hq
      refine ⟨mem_cands hq'.1 hqd hq'.2.1 hq'.2.2, ?_⟩
      unfold code
      omega
    · exact hsum' ▸ length_le_sum l' fun q hq => (hp' q hq).1
  have hcert : certOK d = true := by
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact certOK_two
    · exact certOK_three
    · exact certOK_four
    · exact certOK_five
    · exact certOK_six
  have hc : (!(decide (2 ≤ l'.length ∧ (l'.map Prod.fst).sum = d)) ||
      (check1 d l' && check2 d l')) = true := List.all_eq_true.1 hcert l' hmem
  have hd : decide (2 ≤ l'.length ∧ (l'.map Prod.fst).sum = d) = true :=
    decide_eq_true ⟨hlen', hsum'⟩
  rw [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
  rw [← (phi_perm d hperm).1, ← (phi_perm d hperm).2]
  exact ⟨phi1_lt_of_check hc.1, phi2_lt_of_check hc.2⟩

end OkamotoBicriteriaMst
