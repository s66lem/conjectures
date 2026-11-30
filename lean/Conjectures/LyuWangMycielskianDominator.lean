import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Lyu–Wang–Wang Problem 6.2 has a negative answer

Y. Lyu, C. Wang, C. Wang, *On dominator coloring in Mycielskian graphs*, Australas. J. Combin.
95(1) (2026), 172–189, Problem 6.2 (p. 188), asks whether
`χd(G) + 2k - 1 ≤ χd(μ^k(G)) ≤ χ(G) + 2k` for the iterated Mycielskian `μ^k`.

* `dominatorChromaticNumber_iterMyc_complete_eq`: `χd(μ^k(K_m)) = m + k` for `m ≥ 3`, so the lower
  bound fails for every `k ≥ 2` (`lower_bound_false`).
* `twoPacking_le_dominator`: a 2-packing of size `r` in `G` forces `χd(μ^k(G)) ≥ r`. Applied to
  paths this refutes the upper bound for every `k` with a connected bipartite graph
  (`upper_bound_false_connected`); `upper_bound_false_empty` gives an edgeless family.
-/

namespace LyuWangMycielskianDominator

universe u

variable {V : Type u}

/-- Adjacency of the Mycielskian on `V ⊕ V' ⊕ {u}`. -/
def mycAdj (G : SimpleGraph V) : V ⊕ V ⊕ Unit → V ⊕ V ⊕ Unit → Prop
  | .inl x, .inl y => G.Adj x y
  | .inl x, .inr (.inl y) => G.Adj x y
  | .inr (.inl x), .inl y => G.Adj x y
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | _, _ => False

/-- The Mycielskian `μ(G)`: vertices `V ⊕ V' ⊕ {u}`, edges `xy`, `xy'` for `xy ∈ E`, and `x'u`. -/
def mycielskian (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj := mycAdj G
  symm := ⟨by
    rintro (x | x | x) (y | y | y) h <;> simp_all [mycAdj, G.adj_comm]⟩
  loopless := ⟨by rintro (x | x | x) h <;> simp_all [mycAdj]⟩

section MycAdj

variable (G : SimpleGraph V) {x y : V}

@[simp] theorem myc_adj_inl_inl : (mycielskian G).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl
@[simp] theorem myc_adj_inl_inr_inl :
    (mycielskian G).Adj (.inl x) (.inr (.inl y)) ↔ G.Adj x y := Iff.rfl
@[simp] theorem myc_adj_inr_inl_inl :
    (mycielskian G).Adj (.inr (.inl x)) (.inl y) ↔ G.Adj x y := Iff.rfl
@[simp] theorem myc_adj_inl_inr_inr (z : Unit) :
    ¬ (mycielskian G).Adj (.inl x) (.inr (.inr z)) := id
@[simp] theorem myc_adj_inr_inr_inl (z : Unit) :
    ¬ (mycielskian G).Adj (.inr (.inr z)) (.inl x) := id
@[simp] theorem myc_adj_inr_inl_inr_inl :
    ¬ (mycielskian G).Adj (.inr (.inl x)) (.inr (.inl y)) := id
@[simp] theorem myc_adj_inr_inl_inr_inr (z : Unit) :
    (mycielskian G).Adj (.inr (.inl x)) (.inr (.inr z)) := trivial
@[simp] theorem myc_adj_inr_inr_inr_inl (z : Unit) :
    (mycielskian G).Adj (.inr (.inr z)) (.inr (.inl x)) := trivial
@[simp] theorem myc_adj_inr_inr_inr_inr (z w : Unit) :
    ¬ (mycielskian G).Adj (.inr (.inr z)) (.inr (.inr w)) := id

end MycAdj

/-- Vertex type of `μ^k(G)`. -/
def IterMycV : ℕ → Type u → Type u
  | 0, V => V
  | k + 1, V => IterMycV k V ⊕ IterMycV k V ⊕ Unit

/-- The iterated Mycielskian `μ^k(G)`, with `μ^(k+1)(G) = μ(μ^k(G))`. -/
def iterMycielskian : (k : ℕ) → SimpleGraph V → SimpleGraph (IterMycV k V)
  | 0, G => G
  | k + 1, G => mycielskian (iterMycielskian k G)

instance instFintypeIterMycV [Fintype V] : (k : ℕ) → Fintype (IterMycV k V)
  | 0 => (inferInstance : Fintype V)
  | k + 1 =>
    letI := instFintypeIterMycV k
    (inferInstance : Fintype (IterMycV k V ⊕ IterMycV k V ⊕ Unit))

/-! ### Colourings and the two chromatic numbers -/

/-- A proper `c`-colouring. -/
def IsProperColoring (G : SimpleGraph V) (c : ℕ) (f : V → Fin c) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → f v ≠ f w

/-- A dominator `c`-colouring: proper, and every vertex dominates some nonempty colour class. -/
def IsDominatorColoring (G : SimpleGraph V) (c : ℕ) (f : V → Fin c) : Prop :=
  IsProperColoring G c f ∧
    ∀ v, ∃ a : Fin c, (∃ w, f w = a) ∧ ∀ w, f w = a → w = v ∨ G.Adj v w

theorem exists_proper [Fintype V] (G : SimpleGraph V) :
    ∃ c, ∃ f : V → Fin c, IsProperColoring G c f :=
  ⟨Fintype.card V, Fintype.equivFin V, fun _ _ h e => G.loopless.irrefl _
    (((Fintype.equivFin V).injective e) ▸ h)⟩

theorem exists_dominator [Fintype V] (G : SimpleGraph V) :
    ∃ c, ∃ f : V → Fin c, IsDominatorColoring G c f :=
  ⟨Fintype.card V, Fintype.equivFin V,
    fun _ _ h e => G.loopless.irrefl _ (((Fintype.equivFin V).injective e) ▸ h),
    fun v => ⟨Fintype.equivFin V v, ⟨v, rfl⟩,
      fun _ h => Or.inl ((Fintype.equivFin V).injective h)⟩⟩

/-- The chromatic number `χ(G)`. -/
noncomputable def chromaticNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_proper G)

/-- The dominator chromatic number `χd(G)`. -/
noncomputable def dominatorChromaticNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_dominator G)

section Bounds

variable [Fintype V] {G : SimpleGraph V}

theorem chromaticNumber_le {c : ℕ} {f : V → Fin c} (hf : IsProperColoring G c f) :
    chromaticNumber G ≤ c := by
  classical
  exact Nat.find_min' (exists_proper G) ⟨f, hf⟩

theorem le_chromaticNumber {n : ℕ}
    (h : ∀ c (f : V → Fin c), IsProperColoring G c f → n ≤ c) : n ≤ chromaticNumber G := by
  classical
  obtain ⟨f, hf⟩ := Nat.find_spec (exists_proper G)
  exact h _ f hf

theorem dominatorChromaticNumber_le {c : ℕ} {f : V → Fin c} (hf : IsDominatorColoring G c f) :
    dominatorChromaticNumber G ≤ c := by
  classical
  exact Nat.find_min' (exists_dominator G) ⟨f, hf⟩

theorem le_dominatorChromaticNumber {n : ℕ}
    (h : ∀ c (f : V → Fin c), IsDominatorColoring G c f → n ≤ c) :
    n ≤ dominatorChromaticNumber G := by
  classical
  obtain ⟨f, hf⟩ := Nat.find_spec (exists_dominator G)
  exact h _ f hf

theorem chromaticNumber_le_dominator (G : SimpleGraph V) :
    chromaticNumber G ≤ dominatorChromaticNumber G :=
  le_dominatorChromaticNumber fun _ _ hf => chromaticNumber_le hf.1

end Bounds

/-! ### Theorem A: `χd(μ^k(K_m)) = m + k` -/

/-- Property `P2(a)`: every vertex `x` dominates a nonempty class `i ≠ a` with `x ∉ i`. -/
def IsP2 (G : SimpleGraph V) (c : ℕ) (f : V → Fin c) (a : Fin c) : Prop :=
  IsProperColoring G c f ∧
    ∀ x, ∃ i, i ≠ a ∧ f x ≠ i ∧ (∃ w, f w = i) ∧ ∀ w, f w = i → G.Adj x w

theorem IsP2.isDominatorColoring {G : SimpleGraph V} {c : ℕ} {f : V → Fin c} {a : Fin c}
    (h : IsP2 G c f a) : IsDominatorColoring G c f :=
  ⟨h.1, fun x => by
    obtain ⟨i, -, -, hne, hi⟩ := h.2 x
    exact ⟨i, hne, fun w hw => Or.inr (hi w hw)⟩⟩

/-- The lifted colouring of `μ(H)`: classes `V_i` (`i ≠ a`), `V_a ∪ {u}`, and the new class `V'`. -/
def liftColoring {c : ℕ} (f : V → Fin c) (a : Fin c) : V ⊕ V ⊕ Unit → Fin (c + 1)
  | .inl x => (f x).castSucc
  | .inr (.inl _) => Fin.last c
  | .inr (.inr _) => a.castSucc

/-- If `H` (with a vertex) has a `P2(a)` `c`-colouring, then `μ(H)` has a `P2(a)` `(c+1)`-colouring. -/
theorem p2_step {H : SimpleGraph V} (x₀ : V) {c : ℕ} {f : V → Fin c} {a : Fin c}
    (h : IsP2 H c f a) : IsP2 (mycielskian H) (c + 1) (liftColoring f a) a.castSucc := by
  obtain ⟨hp, hd⟩ := h
  refine ⟨?_, ?_⟩
  · rintro (x | x | x) (y | y | y) hxy <;>
      simp_all [liftColoring, Fin.castSucc_ne_last, Fin.castSucc_inj, (Fin.castSucc_ne_last _).symm]
    all_goals exact hp hxy
  · have ne : ∀ i : Fin c, Fin.last c ≠ i.castSucc := fun i => (Fin.castSucc_ne_last i).symm
    rintro (x | x | z)
    · obtain ⟨i, hia, hxi, ⟨w, hw⟩, hi⟩ := hd x
      refine ⟨i.castSucc, ?_, ?_, ⟨.inl w, by simp [liftColoring, hw]⟩, ?_⟩
      · simpa [Fin.castSucc_inj] using hia
      · simpa [liftColoring, Fin.castSucc_inj] using hxi
      · rintro (y | y | y) hy <;> simp_all [liftColoring, Fin.castSucc_inj]
    · obtain ⟨i, hia, -, ⟨w, hw⟩, hi⟩ := hd x
      refine ⟨i.castSucc, ?_, ne i, ⟨.inl w, by simp [liftColoring, hw]⟩, ?_⟩
      · simpa [Fin.castSucc_inj] using hia
      · rintro (y | y | y) hy <;> simp_all [liftColoring, Fin.castSucc_inj]
    · refine ⟨Fin.last c, ne a, Fin.castSucc_ne_last a, ⟨.inr (.inl x₀), rfl⟩, ?_⟩
      rintro (y | y | y) hy <;> simp_all [liftColoring, Fin.castSucc_ne_last]

/-- The `P2(0)` colouring of `K_m` by singletons, for `m ≥ 3`. -/
theorem complete_isP2 (n : ℕ) :
    IsP2 (SimpleGraph.completeGraph (Fin (n + 3))) (n + 3) id 0 := by
  refine ⟨fun v w h => (SimpleGraph.top_adj v w).1 h, fun x => ?_⟩
  by_cases hx : x.val = 1
  · refine ⟨⟨2, by omega⟩, Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by show x.val ≠ 2; omega),
      ⟨⟨2, by omega⟩, rfl⟩, fun w hw => (SimpleGraph.top_adj x w).2 (Fin.ne_of_val_ne ?_)⟩
    have : w.val = 2 := congrArg Fin.val hw
    omega
  · refine ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by show x.val ≠ 1; omega),
      ⟨⟨1, by omega⟩, rfl⟩, fun w hw => (SimpleGraph.top_adj x w).2 (Fin.ne_of_val_ne ?_)⟩
    have : w.val = 1 := congrArg Fin.val hw
    omega

/-- Embedding of `V` into `IterMycV k V` as the original vertices. -/
def origEmbed : (k : ℕ) → V → IterMycV k V
  | 0, x => x
  | k + 1, x => Sum.inl (origEmbed k x)

theorem iterMyc_complete_isP2 (n k : ℕ) :
    ∃ (f : IterMycV k (Fin (n + 3)) → Fin (n + 3 + k)) (a : Fin (n + 3 + k)),
      IsP2 (iterMycielskian k (SimpleGraph.completeGraph (Fin (n + 3)))) (n + 3 + k) f a := by
  induction k with
  | zero => exact ⟨id, 0, complete_isP2 n⟩
  | succ k ih =>
    obtain ⟨f, a, h⟩ := ih
    exact ⟨liftColoring f a, a.castSucc, p2_step (origEmbed k 0) h⟩

/-- `χd(μ^k(K_m)) ≤ m + k` for `m ≥ 3`. -/
theorem dominatorChromaticNumber_iterMyc_complete_le (m k : ℕ) (hm : 3 ≤ m) :
    dominatorChromaticNumber (iterMycielskian k (SimpleGraph.completeGraph (Fin m))) ≤ m + k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  obtain ⟨f, a, h⟩ := iterMyc_complete_isP2 n k
  exact dominatorChromaticNumber_le h.isDominatorColoring

/-- Recolour a proper `(n+1)`-colouring avoiding colour `b` into `n` colours. -/
theorem proper_of_avoid {G : SimpleGraph V} {n : ℕ} (g : V → Fin (n + 1)) (b : Fin (n + 1))
    (hg : IsProperColoring G (n + 1) g) (hb : ∀ v, g v ≠ b) :
    ∃ h : V → Fin n, IsProperColoring G n h := by
  have hb' : ∀ v, (g v).val ≠ b.val := fun v e => hb v (Fin.ext e)
  refine ⟨fun v => ⟨if (g v).val < b.val then (g v).val else (g v).val - 1, ?_⟩, ?_⟩
  · have := hb' v; have := (g v).isLt; have := b.isLt
    split <;> omega
  · intro v w hvw e
    have h1 : (g v).val ≠ (g w).val := fun e' => hg hvw (Fin.ext e')
    have h2 := hb' v; have h3 := hb' w
    simp only [Fin.mk.injEq] at e
    split at e <;> split at e <;> omega

/-- Mycielski: if `H` has a vertex, then `χ(μ(H)) ≥ χ(H) + 1`. -/
theorem chromaticNumber_mycielskian_ge [Fintype V] (H : SimpleGraph V) :
    chromaticNumber H + 1 ≤ chromaticNumber (mycielskian H) := by
  refine le_chromaticNumber fun c f hf => ?_
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 :=
    ⟨c - 1, by have := (f (.inr (.inr ()))).isLt; omega⟩
  let b := f (.inr (.inr ()))
  let g : V → Fin (n + 1) := fun v => if f (.inl v) = b then f (.inr (.inl v)) else f (.inl v)
  have hgb : ∀ v, g v ≠ b := by
    intro v
    simp only [g]
    split
    · exact hf (myc_adj_inr_inl_inr_inr H ())
    · assumption
  have hg : IsProperColoring H (n + 1) g := by
    intro v w hvw e
    simp only [g] at e
    split at e <;> split at e
    · exact hf (show (mycielskian H).Adj (.inl v) (.inl w) from hvw) (by simp_all)
    · exact hf (show (mycielskian H).Adj (.inr (.inl v)) (.inl w) from hvw) e
    · exact hf (show (mycielskian H).Adj (.inl v) (.inr (.inl w)) from hvw) e
    · exact hf (show (mycielskian H).Adj (.inl v) (.inl w) from hvw) e
  obtain ⟨h, hh⟩ := proper_of_avoid g b hg hgb
  have := chromaticNumber_le hh
  omega

theorem chromaticNumber_complete_ge (m : ℕ) : m ≤ chromaticNumber (SimpleGraph.completeGraph (Fin m)) := by
  refine le_chromaticNumber fun c f hf => ?_
  have hinj : Function.Injective f := fun v w e => by
    by_contra hvw
    exact hf ((SimpleGraph.top_adj v w).2 hvw) e
  simpa using Fintype.card_le_of_injective f hinj

theorem chromaticNumber_iterMyc_complete_ge (m k : ℕ) :
    m + k ≤ chromaticNumber (iterMycielskian k (SimpleGraph.completeGraph (Fin m))) := by
  induction k with
  | zero => exact chromaticNumber_complete_ge m
  | succ k ih =>
    exact le_trans (Nat.add_le_add_right ih 1)
      (chromaticNumber_mycielskian_ge (iterMycielskian k (SimpleGraph.completeGraph (Fin m))))

/-- **Theorem A.** `χd(μ^k(K_m)) = m + k` for all `m ≥ 3` and `k ≥ 0`. -/
theorem dominatorChromaticNumber_iterMyc_complete_eq (m k : ℕ) (hm : 3 ≤ m) :
    dominatorChromaticNumber (iterMycielskian k (SimpleGraph.completeGraph (Fin m))) = m + k :=
  le_antisymm (dominatorChromaticNumber_iterMyc_complete_le m k hm)
    ((chromaticNumber_iterMyc_complete_ge m k).trans
      (chromaticNumber_le_dominator _))

theorem dominatorChromaticNumber_complete (m : ℕ) (hm : 3 ≤ m) :
    dominatorChromaticNumber (SimpleGraph.completeGraph (Fin m)) = m := by
  apply le_antisymm
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    exact dominatorChromaticNumber_le (complete_isP2 n).isDominatorColoring
  · exact (chromaticNumber_complete_ge m).trans (chromaticNumber_le_dominator _)

/-- The lower bound of Problem 6.2 fails for every `k ≥ 2` and every `m ≥ 3`. -/
theorem lower_bound_false (m k : ℕ) (hm : 3 ≤ m) (hk : 2 ≤ k) :
    dominatorChromaticNumber (iterMycielskian k (SimpleGraph.completeGraph (Fin m))) <
      dominatorChromaticNumber (SimpleGraph.completeGraph (Fin m)) + 2 * k - 1 := by
  rw [dominatorChromaticNumber_iterMyc_complete_eq m k hm, dominatorChromaticNumber_complete m hm]
  omega

/-- Smallest instance: `χd(μ²(K₃)) = 5 < 6 = χd(K₃) + 2·2 - 1`. -/
theorem mu2_K3 :
    dominatorChromaticNumber (iterMycielskian 2 (SimpleGraph.completeGraph (Fin 3))) = 5 ∧
      dominatorChromaticNumber (SimpleGraph.completeGraph (Fin 3)) = 3 :=
  ⟨dominatorChromaticNumber_iterMyc_complete_eq 3 2 le_rfl, dominatorChromaticNumber_complete 3 le_rfl⟩

/-! ### Theorem B: the upper bound fails -/

/-- Projection of `IterMycV k V` to the original vertex (`none` for the added roots). -/
def proj : (k : ℕ) → IterMycV k V → Option V
  | 0, y => some y
  | k + 1, Sum.inl y => proj k y
  | k + 1, Sum.inr (Sum.inl y) => proj k y
  | _ + 1, Sum.inr (Sum.inr _) => none

theorem proj_origEmbed (k : ℕ) (x : V) : proj k (origEmbed k x) = some x := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem origEmbed_injective (k : ℕ) : Function.Injective (origEmbed (V := V) k) :=
  fun x y e => Option.some_injective _ <| by rw [← proj_origEmbed k x, e, proj_origEmbed]

/-- Neighbours of an original vertex in `μ^k(G)` project to neighbours in `G`. -/
theorem adj_origEmbed (G : SimpleGraph V) (k : ℕ) (x : V) (y : IterMycV k V)
    (h : (iterMycielskian k G).Adj (origEmbed k x) y) : ∃ w, G.Adj x w ∧ proj k y = some w := by
  induction k with
  | zero => exact ⟨y, h, rfl⟩
  | succ k ih =>
    rcases y with y | y | y
    · exact ih y h
    · exact ih y h
    · exact absurd h (myc_adj_inl_inr_inr _ _)

/-- **Projection lemma.** `N[x]` in `μ^k(G)` projects into `N_G[x]`. -/
theorem closedNbhd_proj (G : SimpleGraph V) (k : ℕ) (x : V) (y : IterMycV k V)
    (h : y = origEmbed k x ∨ (iterMycielskian k G).Adj (origEmbed k x) y) :
    ∃ w, (w = x ∨ G.Adj x w) ∧ proj k y = some w := by
  rcases h with rfl | h
  · exact ⟨x, Or.inl rfl, proj_origEmbed k x⟩
  · obtain ⟨w, hw, e⟩ := adj_origEmbed G k x y h
    exact ⟨w, Or.inr hw, e⟩

/-- A 2-packing of size `r`: an injection with pairwise disjoint closed neighbourhoods. -/
def IsTwoPacking (G : SimpleGraph V) (r : ℕ) (p : Fin r → V) : Prop :=
  Function.Injective p ∧
    ∀ i j, i ≠ j → ∀ w, ¬ ((w = p i ∨ G.Adj (p i) w) ∧ (w = p j ∨ G.Adj (p j) w))

/-- A 2-packing of size `r` in `G` gives `χd(μ^k(G)) ≥ r` for every `k`. -/
theorem twoPacking_le_dominator [Fintype V] {G : SimpleGraph V} {r : ℕ} {p : Fin r → V}
    (hp : IsTwoPacking G r p) (k : ℕ) :
    r ≤ dominatorChromaticNumber (iterMycielskian k G) := by
  refine le_dominatorChromaticNumber fun c f hf => ?_
  choose a ha using fun i => hf.2 (origEmbed k (p i))
  have hinj : Function.Injective a := by
    intro i j e
    by_contra hij
    obtain ⟨⟨y, hy⟩, hi⟩ := ha i
    obtain ⟨w₁, hw₁, e₁⟩ := closedNbhd_proj G k (p i) y (hi y hy)
    obtain ⟨w₂, hw₂, e₂⟩ := closedNbhd_proj G k (p j) y ((ha j).2 y (hy.trans e))
    obtain rfl : w₁ = w₂ := Option.some_injective _ (e₁.symm.trans e₂)
    exact hp.2 i j hij w₁ ⟨hw₁.imp_left id, hw₂⟩
  simpa using Fintype.card_le_of_injective a hinj

/-- The path `P_n` with `n ≥ 2` has `χ = 2`. -/
theorem chromaticNumber_pathGraph (n : ℕ) (hn : 2 ≤ n) :
    chromaticNumber (SimpleGraph.pathGraph n) = 2 := by
  apply le_antisymm
  · refine chromaticNumber_le (f := fun v => ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) ?_
    intro v w h e
    rw [SimpleGraph.pathGraph_adj] at h
    simp only [Fin.mk.injEq] at e
    omega
  · refine le_chromaticNumber fun c f hf => ?_
    have h01 : (SimpleGraph.pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [SimpleGraph.pathGraph_adj]; simp
    have hne := hf h01
    by_contra hc
    exact hne (Fin.ext (by have := (f ⟨0, by omega⟩).isLt; have := (f ⟨1, by omega⟩).isLt; omega))

/-- `j ↦ 3j` is a 2-packing of size `2k+3` in `P_{6k+9}`. -/
theorem pathGraph_twoPacking (k : ℕ) :
    IsTwoPacking (SimpleGraph.pathGraph (6 * k + 9)) (2 * k + 3)
      (fun j => ⟨3 * j.val, by omega⟩) := by
  refine ⟨fun i j e => Fin.ext (by simp only [Fin.mk.injEq] at e; omega), ?_⟩
  intro i j hij w ⟨hi, hj⟩
  have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
  simp only [SimpleGraph.pathGraph_adj, Fin.ext_iff] at hi hj
  omega

/-- **Theorem B (connected).** For every `k`, the connected bipartite path `P_{6k+9}` satisfies
`χd(μ^k(P_{6k+9})) ≥ 2k + 3 > χ(P_{6k+9}) + 2k`. -/
theorem upper_bound_false_connected (k : ℕ) :
    (SimpleGraph.pathGraph (6 * k + 9)).Connected ∧
      chromaticNumber (SimpleGraph.pathGraph (6 * k + 9)) = 2 ∧
      IsTwoPacking (SimpleGraph.pathGraph (6 * k + 9)) (2 * k + 3)
        (fun j => ⟨3 * j.val, by omega⟩) ∧
      2 * k + 3 ≤ dominatorChromaticNumber (iterMycielskian k (SimpleGraph.pathGraph (6 * k + 9))) ∧
      chromaticNumber (SimpleGraph.pathGraph (6 * k + 9)) + 2 * k <
        dominatorChromaticNumber (iterMycielskian k (SimpleGraph.pathGraph (6 * k + 9))) := by
  have hc := chromaticNumber_pathGraph (6 * k + 9) (by omega)
  have hd := twoPacking_le_dominator (pathGraph_twoPacking k) k
  exact ⟨SimpleGraph.pathGraph_connected _, hc, pathGraph_twoPacking k, hd, by omega⟩

theorem chromaticNumber_bot (n : ℕ) : chromaticNumber (⊥ : SimpleGraph (Fin (n + 1))) = 1 := by
  apply le_antisymm
  · exact chromaticNumber_le (f := fun _ => (0 : Fin 1)) fun _ _ h => absurd h id
  · refine le_chromaticNumber fun c f _ => ?_
    have := (f 0).isLt
    omega

/-- **Theorem B (edgeless).** For `k ≥ 1`, `χd(μ^k(\overline{K_{2k+1}})) ≥ 2k + 2 > χ + 2k`. -/
theorem upper_bound_false_empty (k : ℕ) (hk : 1 ≤ k) :
    chromaticNumber (⊥ : SimpleGraph (Fin (2 * k + 1))) = 1 ∧
      2 * k + 2 ≤ dominatorChromaticNumber (iterMycielskian k (⊥ : SimpleGraph (Fin (2 * k + 1)))) ∧
      chromaticNumber (⊥ : SimpleGraph (Fin (2 * k + 1))) + 2 * k <
        dominatorChromaticNumber (iterMycielskian k (⊥ : SimpleGraph (Fin (2 * k + 1)))) := by
  have hχ := chromaticNumber_bot (2 * k)
  suffices h : 2 * k + 2 ≤
      dominatorChromaticNumber (iterMycielskian k (⊥ : SimpleGraph (Fin (2 * k + 1)))) from
    ⟨hχ, h, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine le_dominatorChromaticNumber fun c f hf => ?_
  set G := iterMycielskian (k' + 1) (⊥ : SimpleGraph (Fin (2 * (k' + 1) + 1)))
  have iso : ∀ j y, ¬ G.Adj (origEmbed (k' + 1) j) y := fun j y h => by
    obtain ⟨w, hw, -⟩ := adj_origEmbed _ _ j y h
    exact hw
  -- The colour of an original vertex is used by that vertex alone.
  have single : ∀ j w, f w = f (origEmbed (k' + 1) j) → w = origEmbed (k' + 1) j := by
    intro j w hw
    obtain ⟨a, ⟨y, hy⟩, ha⟩ := hf.2 (origEmbed (k' + 1) j)
    have hya : y = origEmbed (k' + 1) j := (ha y hy).resolve_right (iso j y)
    subst hya
    exact (ha w (hw.trans hy)).resolve_right (iso j w)
  let root : IterMycV (k' + 1) (Fin (2 * (k' + 1) + 1)) := .inr (.inr ())
  obtain ⟨b, ⟨z, hz⟩, hb⟩ := hf.2 root
  let g : Option (Fin (2 * (k' + 1) + 1)) → Fin c := fun o =>
    match o with
    | none => b
    | some j => f (origEmbed (k' + 1) j)
  have hbj : ∀ j, f (origEmbed (k' + 1) j) ≠ b := by
    intro j e
    rcases hb _ e with h | h
    · exact Sum.inl_ne_inr h
    · exact iso j root h.symm
  have hinj : Function.Injective g := by
    rintro (_ | i) (_ | j) e
    · rfl
    · exact absurd e.symm (hbj j)
    · exact absurd e (hbj i)
    · exact congrArg some (origEmbed_injective _ (single j _ e))
  have := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_option, Fintype.card_fin] at this
  omega

/-- **Problem 6.2 has a negative answer**, already over graphs on `Fin n`. -/
theorem problem_6_2_false :
    ¬ ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ k →
      dominatorChromaticNumber G + 2 * k - 1 ≤ dominatorChromaticNumber (iterMycielskian k G) ∧
        dominatorChromaticNumber (iterMycielskian k G) ≤ chromaticNumber G + 2 * k := by
  intro h
  have := (h 3 2 (SimpleGraph.completeGraph (Fin 3)) (by omega)).1
  rw [mu2_K3.1, mu2_K3.2] at this
  omega

end LyuWangMycielskianDominator
