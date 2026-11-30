import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# A bounded-degree non-prunable infinite tree with locating chromatic number at most 5

Y. Hafidh, D. I. D. Primaskun and E. T. Baskoro, *On the locating chromatic number of infinite
trees*, Electron. J. Graph Theory Appl. 14(2) (2026) 291–302 (arXiv:2104.04914, Conjecture 2.1),
state Conjecture 1: an infinite tree has a finite locating chromatic number if and only if it has
bounded degree and is prunable. The paper proves the "if" direction (Theorem 3.1).

This file refutes the "only if" direction, and hence the conjecture. The tree `Tg` is the infinite
binary tree whose level-`j` edges are subdivided into paths of length `L j = 2 ^ (j + 3)`.

* `counterexampleTree_isTree`, `counterexampleTree_infinite`, `counterexampleTree_countable`.
* `counterexampleTree_bounded_degree`: every vertex has degree 2 or 3, so there are no leaves.
* `counterexampleTree_no_endPath`, `counterexampleTree_maxPrune`,
  `counterexampleTree_pruning_trivial`, `counterexampleTree_not_prunable`: there are no end-paths,
  the maximal pruning is the identity, every pruning step is trivial, and `Tg` is not prunable for
  arbitrary prunings, for iterated maximal pruning, and for the "prunes to a path" phrasing.
* `counterexample_coloring_proper`, `counterexample_coloring_surjective`,
  `counterexample_coloring_locating`: an explicit proper, surjective, locating 5-colouring. The
  distances to colours 3, 4, 5 of the paper (indices `2, 3, 4` of `Fin 5`) have closed forms
  (`colorDist_root`, `colorDist_marker`).
* `hafidh_conjecture_1_false`, `hafidh_conjecture_1_forward_false`.

Degrees of vertices of a possibly infinite graph are measured by `Set.encard` of the neighbour
set; on this tree all of them are finite.
-/

namespace HafidhInfiniteTreeLocatingChromatic

open SimpleGraph

universe u

/-! ## Definitions from the paper -/

section Definitions

variable {V : Type u} (G : SimpleGraph V)

/-- The degree of `v` in the subgraph induced on `S`. -/
noncomputable def degIn (S : Set V) (v : V) : ℕ∞ := (G.neighborSet v ∩ S).encard

/-- Bounded degree. -/
def BoundedDegree : Prop := ∃ D : ℕ, ∀ v, (G.neighborSet v).encard ≤ D

/-- A proper colouring. -/
def IsProperColoring {k : ℕ} (c : V → Fin k) : Prop := ∀ u v, G.Adj u v → c u ≠ c v

/-- `d(v, X_i)`: the distance from `v` to the colour class `X_i = c⁻¹(i)`. -/
noncomputable def colorDist {k : ℕ} (c : V → Fin k) (v : V) (i : Fin k) : ℕ :=
  sInf {d | ∃ u, c u = i ∧ G.dist v u = d}

/-- A locating `k`-colouring: a proper colouring with `k` nonempty classes such that distinct
vertices have distinct vectors of distances to the classes. -/
def IsLocatingColoring {k : ℕ} (c : V → Fin k) : Prop :=
  IsProperColoring G c ∧ Function.Surjective c ∧
    ∀ u v, u ≠ v → ∃ i, colorDist G c u i ≠ colorDist G c v i

/-- `χ_L(G) < ∞`. -/
def HasFiniteLocatingChromaticNumber : Prop := ∃ k, ∃ c : V → Fin k, IsLocatingColoring G c

/-- A leaf of the subtree on `S`. -/
def IsLeafIn (S : Set V) (v : V) : Prop := v ∈ S ∧ degIn G S v = 1

/-- A branch (a vertex of degree at least three) of the subtree on `S`. -/
def IsBranchIn (S : Set V) (v : V) : Prop := v ∈ S ∧ 3 ≤ degIn G S v

/-- A finite end-path of the subtree on `S`: a path in `S` from a leaf to its nearest branch. -/
def IsFiniteEndPath (S : Set V) {a b : V} (p : G.Walk a b) : Prop :=
  p.IsPath ∧ (∀ x ∈ p.support, x ∈ S) ∧ IsLeafIn G S a ∧ IsBranchIn G S b ∧
    ∀ x ∈ p.support, x ≠ b → ¬ IsBranchIn G S x

/-- An infinite end-path of the subtree on `S`: a ray in `S` whose only branch is its starting
vertex. -/
def IsRayEndPath (S : Set V) (r : ℕ → V) : Prop :=
  Function.Injective r ∧ (∀ i, r i ∈ S) ∧ (∀ i, G.Adj (r i) (r (i + 1))) ∧
    IsBranchIn G S (r 0) ∧ ∀ i, ¬ IsBranchIn G S (r (i + 1))

/-- The vertices deleted by a maximal pruning: the non-branch vertices of end-paths. -/
def endPathInterior (S : Set V) : Set V :=
  {v | ¬ IsBranchIn G S v ∧
    ((∃ a b, ∃ p : G.Walk a b, IsFiniteEndPath G S p ∧ v ∈ p.support) ∨
      ∃ r, IsRayEndPath G S r ∧ ∃ i, r i = v)}

/-- The maximal pruning `MP`. -/
def maxPrune (S : Set V) : Set V := S \ endPathInterior G S

/-- A pruning of the subtree on `S`: delete vertices of degree at most two so that a nonempty
connected subgraph remains. The paper only deletes end parts of end-paths; this relation allows
every such deletion and more. -/
def IsPruning (S S' : Set V) : Prop :=
  S' ⊆ S ∧ (G.induce S').Connected ∧ ∀ v ∈ S, v ∉ S' → degIn G S v ≤ 2

/-- Prunable: a finite sequence of prunings reaches a single vertex. -/
def IsPrunable : Prop :=
  ∃ S, Relation.ReflTransGen (IsPruning G) Set.univ S ∧ ∃ v, S = {v}

/-- Prunable via maximal prunings: `MP^n(T) = K_1` for some `n`. -/
def IsPrunableMP : Prop := ∃ n v, (maxPrune G)^[n] Set.univ = {v}

/-- The arXiv phrasing: some iterate of the maximal pruning is a path (here, more generally, has
maximum degree at most two). -/
def IsPrunableToPath : Prop :=
  ∃ n, ∀ v ∈ (maxPrune G)^[n] Set.univ, degIn G ((maxPrune G)^[n] Set.univ) v ≤ 2

end Definitions

/-- Conjecture 1 of Hafidh, Primaskun and Baskoro. -/
def Conjecture1 : Prop :=
  ∀ (V : Type) (T : SimpleGraph V), T.IsTree → Infinite V →
    (HasFiniteLocatingChromaticNumber T ↔ BoundedDegree T ∧ IsPrunable T)

/-- The "only if" direction of Conjecture 1. -/
def Conjecture1Forward : Prop :=
  ∀ (V : Type) (T : SimpleGraph V), T.IsTree → Infinite V →
    HasFiniteLocatingChromaticNumber T → BoundedDegree T ∧ IsPrunable T

/-! ## Distances to a class from a local certificate -/

section Distance

variable {V : Type u} {G : SimpleGraph V}

theorem le_add_length (F : V → ℕ) (hlip : ∀ u w, G.Adj u w → F u ≤ F w + 1) {a b : V}
    (p : G.Walk a b) : F a ≤ F b + p.length := by
  induction p with
  | nil => simp
  | cons h p ih => have := hlip _ _ h; rw [Walk.length_cons]; omega

theorem exists_walk_le (P : V → Prop) (F : V → ℕ) (h0 : ∀ u, F u = 0 → P u)
    (hdesc : ∀ u, 0 < F u → ∃ w, G.Adj u w ∧ F w + 1 = F u) :
    ∀ n u, F u = n → ∃ x, P x ∧ ∃ p : G.Walk u x, p.length ≤ n := by
  intro n
  induction n with
  | zero => intro u hu; exact ⟨u, h0 u hu, Walk.nil, by simp⟩
  | succ n ih =>
    intro u hu
    obtain ⟨w, hw, hFw⟩ := hdesc u (by omega)
    obtain ⟨x, hx, p, hp⟩ := ih w (by omega)
    exact ⟨x, hx, Walk.cons hw p, by rw [Walk.length_cons]; omega⟩

/-- If `F` vanishes exactly on `X_i`, is 1-Lipschitz along edges, and every vertex off `X_i`
has a neighbour where `F` drops by one, then `F = d(·, X_i)`. -/
theorem colorDist_eq_of {k : ℕ} (c : V → Fin k) (i : Fin k) (hG : G.Connected) (F : V → ℕ)
    (h0 : ∀ u, F u = 0 ↔ c u = i) (hlip : ∀ u w, G.Adj u w → F u ≤ F w + 1)
    (hdesc : ∀ u, 0 < F u → ∃ w, G.Adj u w ∧ F w + 1 = F u) (v : V) :
    colorDist G c v i = F v := by
  have lower : ∀ x, c x = i → F v ≤ G.dist v x := by
    intro x hx
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v x
    have h1 := le_add_length F hlip p
    have h2 := (h0 x).2 hx
    omega
  obtain ⟨x, hx, p, hp⟩ :=
    exists_walk_le (fun x => c x = i) F (fun u h => (h0 u).1 h) hdesc _ v rfl
  have hd : G.dist v x = F v := le_antisymm ((dist_le p).trans hp) (lower x hx)
  apply le_antisymm
  · exact Nat.sInf_le ⟨x, hx, hd⟩
  · exact le_csInf ⟨_, x, hx, hd⟩ (by rintro d ⟨y, hy, rfl⟩; exact lower y hy)

/-- The minimum defining `colorDist` is attained. -/
theorem colorDist_spec {k : ℕ} (c : V → Fin k) (hc : Function.Surjective c) (v : V)
    (i : Fin k) :
    (∃ u, c u = i ∧ G.dist v u = colorDist G c v i) ∧
      ∀ u, c u = i → colorDist G c v i ≤ G.dist v u := by
  have hne : {d | ∃ u, c u = i ∧ G.dist v u = d}.Nonempty := by
    obtain ⟨u, hu⟩ := hc i
    exact ⟨_, u, hu, rfl⟩
  exact ⟨Nat.sInf_mem hne, fun u hu => Nat.sInf_le ⟨u, hu, rfl⟩⟩

/-- A walk in an induced subgraph gives a walk avoiding every vertex outside the subset. -/
theorem walk_avoid {S : Set V} {v : V} (hv : v ∉ S) {a b : S} (q : (G.induce S).Walk a b) :
    ∃ q' : G.Walk a b, v ∉ q'.support := by
  induction q with
  | nil =>
    refine ⟨Walk.nil, fun hm => ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hm
    exact hv (hm ▸ Subtype.prop _)
  | @cons x y z h p ih =>
    obtain ⟨q', hq'⟩ := ih
    have h' : G.Adj x y := h
    refine ⟨Walk.cons h' q', fun hm => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hm
    rcases hm with hm | hm
    · exact hv (hm ▸ x.2)
    · exact hq' hm

end Distance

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

theorem rk_le_of_mem_desc {u y : V} (h : y ∈ desc par u) : rk u ≤ rk y := by
  obtain ⟨m, hm⟩ := h
  have := rk_of_anc rk hrk hm
  omega

/-- Two vertices of the same rank with a common descendant are equal. -/
theorem eq_of_mem_desc_rk {y w w' : V} (hw : y ∈ desc par w) (hw' : y ∈ desc par w')
    (h : rk w = rk w') : w = w' := by
  obtain ⟨m, hm⟩ := hw
  obtain ⟨m', hm'⟩ := hw'
  have h1 := rk_of_anc rk hrk hm
  have h2 := rk_of_anc rk hrk hm'
  have : m = m' := by omega
  subst this
  exact Option.some.inj (hm.symm.trans hm')

theorem par_not_mem_desc {u p : V} (h : par u = some p) : p ∉ desc par u := by
  rintro ⟨m, hm⟩
  have h1 := rk_of_anc rk hrk hm
  have h2 := hrk u p h
  omega

theorem adj_of_par {u p : V} (h : par u = some p) : (parentGraph par).Adj u p :=
  parentGraph_adj.2 ⟨fun e => by subst e; have := hrk _ _ h; omega, Or.inl h⟩

theorem adj_iff_par {u v : V} : (parentGraph par).Adj u v ↔ par u = some v ∨ par v = some u :=
  ⟨fun h => (parentGraph_adj.1 h).2, fun h => h.elim (adj_of_par rk hrk)
    (fun h => (adj_of_par rk hrk h).symm)⟩

theorem neighborSet_eq (v : V) :
    (parentGraph par).neighborSet v = {w | par v = some w} ∪ {w | par w = some v} := by
  ext w
  simp only [mem_neighborSet, adj_iff_par rk hrk, Set.mem_union, Set.mem_ofPred_eq]

theorem encard_neighborSet (v : V) :
    ((parentGraph par).neighborSet v).encard =
      {w | par v = some w}.encard + {w | par w = some v}.encard := by
  rw [neighborSet_eq rk hrk, Set.encard_union_eq]
  rw [Set.disjoint_left]
  intro w h1 h2
  simp only [Set.mem_ofPred_eq] at h1 h2
  have := hrk _ _ h1
  have := hrk _ _ h2
  omega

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
    Nonempty ((parentGraph par).Walk z v) := by
  induction m generalizing z with
  | zero =>
    simp [anc] at h
    subst h
    exact ⟨Walk.nil⟩
  | succ m ih =>
    cases hp : par z with
    | none => simp [anc, hp] at h
    | some p =>
      rw [anc_succ_of_par hp] at h
      obtain ⟨q⟩ := ih h
      exact ⟨Walk.cons (adj_of_par rk hrk hp) q⟩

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
    exact exists_walk_to_anc rk hrk m hm
  exact ⟨{ preconnected := fun a b => (hreach a).trans (hreach b).symm, nonempty := ⟨r⟩ },
    parentGraph_isAcyclic rk hrk⟩

end Parent

/-! ## The counterexample tree -/

/-- `L j = 2 ^ (j + 3)`: each level-`j` edge of the binary tree becomes a path of this length. -/
def L (j : ℕ) : ℕ := 8 * 2 ^ j

theorem L_eq (j : ℕ) : L j = 2 ^ (j + 3) := by
  unfold L; rw [pow_add]; ring

theorem L_pos (j : ℕ) : 0 < L j := by
  unfold L; have := Nat.two_pow_pos j; omega

theorem one_lt_L (j : ℕ) : 1 < L j := by
  unfold L; have := Nat.two_pow_pos j; omega

/-- Vertices: the branch vertices `β(j, n)` (`n < 2 ^ j`) and the interior vertices
`x(j, n, b, t)` of the path `P(j, n, b)` from `β(j, n)` to `β(j + 1, 2n + b)`, at distance `t`
from `β(j, n)`. -/
inductive TV : Type
  | br (j n : ℕ) (hn : n < 2 ^ j)
  | x (j n b t : ℕ) (hn : n < 2 ^ j) (hb : b < 2) (ht : 1 ≤ t) (ht' : t < L j)

open TV

/-- The lower end `β(j + 1, 2n + b)` of the path `P(j, n, b)`. -/
def brc (j n b : ℕ) (hn : n < 2 ^ j) (hb : b < 2) : TV :=
  .br (j + 1) (2 * n + b) (by rw [pow_succ]; omega)

/-- The parent of each vertex towards the root `β(0, 0)`. -/
def parT : TV → Option TV
  | .br 0 _ _ => none
  | .br (j + 1) m hm =>
    some (.x j (m / 2) (m % 2) (L j - 1) (by rw [pow_succ] at hm; omega) (by omega)
      (by have := one_lt_L j; omega) (by have := one_lt_L j; omega))
  | .x _ _ _ 0 _ _ ht _ => absurd ht (by omega)
  | .x j n _ 1 hn _ _ _ => some (.br j n hn)
  | .x j n b (t + 2) hn hb _ ht' => some (.x j n b (t + 1) hn hb (by omega) (by omega))

/-- `D j = L 0 + ⋯ + L (j - 1)`, the depth of the branch vertices of level `j`. -/
def D (j : ℕ) : ℕ := 8 * 2 ^ j - 8

/-- The depth of a vertex. -/
def rkT : TV → ℕ
  | .br j _ _ => D j
  | .x j _ _ t _ _ _ _ => D j + t

theorem rkT_par : ∀ u p, parT u = some p → rkT u = rkT p + 1
  | .br 0 _ _, _, h => by simp [parT] at h
  | .br (j + 1) _ _, _, h => by
    simp only [parT, Option.some.injEq] at h
    subst h
    simp only [rkT, D, L]
    rw [pow_succ]
    have := Nat.two_pow_pos j
    omega
  | .x _ _ _ 0 _ _ ht _, _, _ => absurd ht (by omega)
  | .x _ _ _ 1 _ _ _ _, _, h => by
    simp only [parT, Option.some.injEq] at h
    subst h
    rfl
  | .x _ _ _ (_ + 2) _ _ _ _, _, h => by
    simp only [parT, Option.some.injEq] at h
    subst h
    simp only [rkT]
    omega

/-- The root `β(0, 0)`. -/
def root : TV := .br 0 0 (by norm_num)

theorem parT_eq_none : ∀ v, parT v = none → v = root
  | .br 0 n hn, _ => by
    have : n = 0 := by simpa using hn
    subst this
    rfl
  | .br (_ + 1) _ _, h => by simp [parT] at h
  | .x _ _ _ 0 _ _ ht _, _ => absurd ht (by omega)
  | .x _ _ _ 1 _ _ _ _, h => by simp [parT] at h
  | .x _ _ _ (_ + 2) _ _ _ _, h => by simp [parT] at h

/-- The counterexample tree. -/
abbrev Tg : SimpleGraph TV := parentGraph parT

theorem counterexampleTree_isTree : Tg.IsTree :=
  parentGraph_isTree rkT rkT_par root parT_eq_none

theorem counterexampleTree_infinite : Infinite TV :=
  Infinite.of_injective (fun j => TV.br j 0 (Nat.two_pow_pos j)) (by
    intro a b h
    simpa using h)

instance : Infinite TV := counterexampleTree_infinite

/-- An injective code into `ℕ × ℕ × ℕ × ℕ × ℕ`. -/
def enc : TV → ℕ × ℕ × ℕ × ℕ × ℕ
  | .br j n _ => (0, j, n, 0, 0)
  | .x j n b t _ _ _ _ => (1, j, n, b, t)

theorem enc_injective : Function.Injective enc := by
  intro u v h
  rcases u with ⟨j, n, hn⟩ | ⟨j, n, b, t, hn, hb, ht, ht'⟩ <;>
    rcases v with ⟨j', n', hn'⟩ | ⟨j', n', b', t', hn', hb', ht'', ht'''⟩ <;>
    simp only [enc, Prod.mk.injEq] at h
  · obtain ⟨-, rfl, rfl, -⟩ := h
    rfl
  · omega
  · omega
  · obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h
    rfl

theorem counterexampleTree_countable : Countable TV := enc_injective.countable

/-! ### Parents and children -/

theorem x_congr {j n b t j' n' b' t' : ℕ} {hn : n < 2 ^ j} {hb : b < 2} {ht : 1 ≤ t}
    {ht' : t < L j} {hn' : n' < 2 ^ j'} {hb' : b' < 2} {hs : 1 ≤ t'} {hs' : t' < L j'}
    (h1 : j = j') (h2 : n = n') (h3 : b = b') (h4 : t = t') :
    TV.x j n b t hn hb ht ht' = TV.x j' n' b' t' hn' hb' hs hs' := by
  subst h1 h2 h3 h4
  rfl

theorem parT_brc (j n b : ℕ) (hn : n < 2 ^ j) (hb : b < 2) (h1 : 1 ≤ L j - 1)
    (h2 : L j - 1 < L j) : parT (brc j n b hn hb) = some (.x j n b (L j - 1) hn hb h1 h2) := by
  exact congrArg some (x_congr rfl (by omega) (by omega) rfl)

theorem parT_x_succ (j n b t : ℕ) (hn : n < 2 ^ j) (hb : b < 2) (h1 : 1 ≤ t + 1)
    (h2 : t + 1 < L j) (h1' : 1 ≤ t) (h2' : t < L j) :
    parT (.x j n b (t + 1) hn hb h1 h2) = some (.x j n b t hn hb h1' h2') := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rfl

theorem par_eq_br {w : TV} {j n : ℕ} {hn : n < 2 ^ j} (h : parT w = some (.br j n hn)) :
    ∃ b, ∃ hb : b < 2, ∃ ht' : 1 < L j, w = .x j n b 1 hn hb le_rfl ht' := by
  rcases w with ⟨_ | j', m, hm⟩ | ⟨j', n', b, _ | _ | t, hn', hb, ht, ht'⟩
  · simp [parT] at h
  · simp [parT] at h
  · omega
  · simp only [parT, Option.some.injEq, TV.br.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨b, hb, ht', rfl⟩
  · simp [parT] at h

theorem par_eq_x {w : TV} {j n b t : ℕ} {hn : n < 2 ^ j} {hb : b < 2} {ht : 1 ≤ t}
    {ht' : t < L j} (h : parT w = some (.x j n b t hn hb ht ht')) :
    (∃ h2 : t + 1 < L j, w = .x j n b (t + 1) hn hb (by omega) h2) ∨
      (t + 1 = L j ∧ w = brc j n b hn hb) := by
  rcases w with ⟨_ | j', m, hm⟩ | ⟨j', n', b', _ | _ | s, hn', hb', hs, hs'⟩
  · simp [parT] at h
  · simp only [parT, Option.some.injEq, TV.x.injEq] at h
    obtain ⟨rfl, h1, h2, h3⟩ := h
    have := L_pos j'
    right
    refine ⟨by omega, ?_⟩
    obtain rfl : m = 2 * n + b := by omega
    rfl
  · omega
  · simp [parT] at h
  · simp only [parT, Option.some.injEq, TV.x.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact Or.inl ⟨hs', rfl⟩

theorem x_mem_desc (j n b s : ℕ) (hn : n < 2 ^ j) (hb : b < 2) (hs1 : 1 ≤ s) (hs2 : s < L j) :
    ∀ k t (h1 : 1 ≤ t) (h2 : t < L j), t = s + k →
      TV.x j n b t hn hb h1 h2 ∈ desc parT (TV.x j n b s hn hb hs1 hs2) := by
  intro k
  induction k with
  | zero =>
    intro t h1 h2 ht
    subst ht
    exact mem_desc_self _
  | succ k ih =>
    intro t h1 h2 ht
    subst ht
    exact mem_desc_of_par (parT_x_succ j n b (s + k) hn hb h1 h2 (by omega) (by omega))
      (ih (s + k) _ _ rfl)

theorem brc_mem_desc (j n b s : ℕ) (hn : n < 2 ^ j) (hb : b < 2) (hs1 : 1 ≤ s)
    (hs2 : s < L j) : brc j n b hn hb ∈ desc parT (TV.x j n b s hn hb hs1 hs2) :=
  mem_desc_of_par (parT_brc j n b hn hb (by have := one_lt_L j; omega) (by have := L_pos j; omega))
    (x_mem_desc j n b s hn hb hs1 hs2 (L j - 1 - s) (L j - 1) _ _ (by omega))

/-! ### Distances to the marker classes -/

/-- Closed form of `d(·, X_{4+c})` (`c < 2`) along the path `P(j, n, b)`, at distance `t` from
`β(j, n)` (`0 ≤ t ≤ L j`). With `p = n + 1` and `q = 2n + b + 1`, it is `min(|t - p|, L j - t + q)`
when `b = c` and `min(t + p, L j - t + q)` otherwise. -/
def FmX (c j n b t : ℕ) : ℕ :=
  if b = c then min ((t - (n + 1)) + ((n + 1) - t)) (L j - t + (2 * n + b + 1))
  else min (t + (n + 1)) (L j - t + (2 * n + b + 1))

/-- `d(·, X_{4+c})`. -/
def Fm (c : ℕ) : TV → ℕ
  | .br _ n _ => n + 1
  | .x j n b t _ _ _ _ => FmX c j n b t

theorem FmX_lip (c j n b s : ℕ) (hn : n < 2 ^ j) (hs : s < L j) :
    FmX c j n b (s + 1) ≤ FmX c j n b s + 1 ∧ FmX c j n b s ≤ FmX c j n b (s + 1) + 1 := by
  unfold FmX L at *
  have := Nat.two_pow_pos j
  split_ifs <;> omega

theorem FmX_desc (c j n b t : ℕ) (hn : n < 2 ^ j) (hb : b < 2) (ht : 1 ≤ t) (ht' : t < L j)
    (hpos : 0 < FmX c j n b t) :
    FmX c j n b (t - 1) + 1 = FmX c j n b t ∨ FmX c j n b (t + 1) + 1 = FmX c j n b t := by
  unfold FmX L at *
  have := Nat.two_pow_pos j
  split_ifs at hpos ⊢ <;> omega

theorem FmX_inj {j n n' b b' t : ℕ} (hn : n < 2 ^ j) (hn' : n' < 2 ^ j) (hb : b < 2)
    (hb' : b' < 2) (ht : 1 ≤ t) (ht' : t < L j) (h0 : FmX 0 j n b t = FmX 0 j n' b' t)
    (h1 : FmX 1 j n b t = FmX 1 j n' b' t) : n = n' ∧ b = b' := by
  unfold FmX L at *
  have := Nat.two_pow_pos j
  split_ifs at h0 h1 <;> omega

theorem exists_par_x (j n b t : ℕ) (hn : n < 2 ^ j) (hb : b < 2) (ht : 1 ≤ t) (ht' : t < L j) :
    ∃ p, parT (.x j n b t hn hb ht ht') = some p ∧ ∀ c, Fm c p = FmX c j n b (t - 1) := by
  rcases t with _ | _ | t
  · omega
  · refine ⟨.br j n hn, rfl, fun c => ?_⟩
    simp only [Fm]
    unfold FmX
    split_ifs <;> omega
  · exact ⟨.x j n b (t + 1) hn hb (by omega) (by omega), rfl, fun c => by
      simp only [Fm, Nat.add_sub_cancel]⟩

theorem exists_child_x (j n b t : ℕ) (hn : n < 2 ^ j) (hb : b < 2) (ht : 1 ≤ t)
    (ht' : t < L j) :
    ∃ w, parT w = some (.x j n b t hn hb ht ht') ∧ (∀ c, Fm c w = FmX c j n b (t + 1)) ∧
      brc j n b hn hb ∈ desc parT w := by
  by_cases hlt : t + 1 < L j
  · exact ⟨.x j n b (t + 1) hn hb (by omega) hlt,
      parT_x_succ j n b t hn hb (by omega) hlt ht ht', fun c => rfl,
      brc_mem_desc j n b (t + 1) hn hb (by omega) hlt⟩
  · have ht1 : t = L j - 1 := by omega
    subst ht1
    refine ⟨brc j n b hn hb, parT_brc j n b hn hb ht ht', fun c => ?_, mem_desc_self _⟩
    simp only [brc, Fm]
    unfold FmX L
    have := Nat.two_pow_pos j
    split_ifs <;> omega

/-! ### Degrees -/

/-- `β(j, n)` with `j ≥ 1`: the vertices of degree 3. -/
def isBr : TV → Prop
  | .br (_ + 1) _ _ => True
  | _ => False

theorem children_br (j n : ℕ) (hn : n < 2 ^ j) : {w | parT w = some (.br j n hn)}.encard = 2 := by
  have : {w | parT w = some (.br j n hn)} =
      {TV.x j n 0 1 hn (by norm_num) le_rfl (one_lt_L j),
        TV.x j n 1 1 hn (by norm_num) le_rfl (one_lt_L j)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨b, hb, ht', rfl⟩ := par_eq_br h
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> rfl
  rw [this, Set.encard_pair (by simp)]

theorem child_x_unique {j n b t : ℕ} {hn : n < 2 ^ j} {hb : b < 2} {ht : 1 ≤ t}
    {ht' : t < L j} {w w' : TV} (h : parT w = some (.x j n b t hn hb ht ht'))
    (h' : parT w' = some (.x j n b t hn hb ht ht')) : w = w' := by
  rcases par_eq_x h with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
    rcases par_eq_x h' with ⟨h2', rfl⟩ | ⟨h2', rfl⟩
  · rfl
  · omega
  · omega
  · rfl

theorem children_x (j n b t : ℕ) (hn : n < 2 ^ j) (hb : b < 2) (ht : 1 ≤ t) (ht' : t < L j) :
    {w | parT w = some (.x j n b t hn hb ht ht')}.encard = 1 := by
  rw [Set.encard_eq_one]
  obtain ⟨w, hw, -, -⟩ := exists_child_x j n b t hn hb ht ht'
  refine ⟨w, Set.ext fun w' => ⟨fun h => child_x_unique h hw, fun h => ?_⟩⟩
  rw [Set.mem_singleton_iff] at h
  subst h
  exact hw

theorem parents_some {v p : TV} (h : parT v = some p) : {w | parT v = some w}.encard = 1 :=
  Set.encard_eq_one.2 ⟨p, Set.ext fun w => by
    simp only [Set.mem_ofPred_eq, h, Option.some.injEq, Set.mem_singleton_iff]
    exact eq_comm⟩

theorem deg_cases (v : TV) :
    (isBr v ∧ (Tg.neighborSet v).encard = 3) ∨ (¬ isBr v ∧ (Tg.neighborSet v).encard = 2) := by
  rw [encard_neighborSet rkT rkT_par]
  rcases v with ⟨_ | j, n, hn⟩ | ⟨j, n, b, t, hn, hb, ht, ht'⟩
  · right
    refine ⟨id, ?_⟩
    have h0 : {w | parT (TV.br 0 n hn) = some w} = ∅ := by
      ext w
      simp [parT]
    rw [h0, children_br, Set.encard_empty, zero_add]
  · left
    refine ⟨trivial, ?_⟩
    rw [parents_some (p := _) rfl, children_br]
    rfl
  · right
    refine ⟨id, ?_⟩
    obtain ⟨p, hp, -⟩ := exists_par_x j n b t hn hb ht ht'
    rw [parents_some hp, children_x]
    rfl

theorem counterexampleTree_bounded_degree (v : TV) :
    (Tg.neighborSet v).encard = 2 ∨ (Tg.neighborSet v).encard = 3 := by
  rcases deg_cases v with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inr h
  · exact Or.inl h

theorem counterexampleTree_boundedDegree : BoundedDegree Tg :=
  ⟨3, fun v => by
    rcases counterexampleTree_bounded_degree v with h | h <;> rw [h] <;> decide⟩

theorem counterexampleTree_min_degree (v : TV) : 2 ≤ (Tg.neighborSet v).encard := by
  rcases counterexampleTree_bounded_degree v with h | h
  · rw [h]
  · rw [h]
    decide

theorem degIn_univ (v : TV) : degIn Tg Set.univ v = (Tg.neighborSet v).encard := by
  simp [degIn]

theorem isBranch_iff (v : TV) : IsBranchIn Tg Set.univ v ↔ isBr v := by
  unfold IsBranchIn
  rw [degIn_univ]
  rcases deg_cases v with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h']
  · exact ⟨fun _ => h, fun _ => ⟨Set.mem_univ _, le_rfl⟩⟩
  · exact ⟨fun h2 => absurd h2.2 (by decide), fun h2 => absurd h2 h⟩

theorem no_leaf (v : TV) : ¬ IsLeafIn Tg Set.univ v := by
  rintro ⟨-, h⟩
  rw [degIn_univ] at h
  rcases counterexampleTree_bounded_degree v with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)

/-! ### No end-paths -/

/-- The segment of a non-branch vertex: the maximal path of degree-2 vertices containing it. -/
def seg : TV → ℕ × ℕ × ℕ
  | .br _ _ _ => (0, 0, 0)
  | .x 0 _ _ _ _ _ _ _ => (0, 0, 0)
  | .x (j + 1) n b _ _ _ _ _ => (j + 1, n, b)

/-- The position of a non-branch vertex inside its segment. -/
def pos : TV → ℕ
  | .br _ _ _ => 0
  | .x 0 _ b t _ _ _ _ => 8 * b + t
  | .x (_ + 1) _ _ t _ _ _ _ => t

theorem seg_par {u p : TV} (h : parT u = some p) (hu : ¬ isBr u) (hp : ¬ isBr p) :
    seg u = seg p := by
  rcases u with ⟨_ | j, m, hm⟩ | ⟨_ | j, n, b, _ | _ | t, hn, hb, ht, ht'⟩
  · simp [parT] at h
  · exact absurd trivial hu
  · omega
  · simp only [parT, Option.some.injEq] at h
    subst h
    rfl
  · simp only [parT, Option.some.injEq] at h
    subst h
    rfl
  · omega
  · simp only [parT, Option.some.injEq] at h
    subst h
    exact absurd trivial hp
  · simp only [parT, Option.some.injEq] at h
    subst h
    rfl

theorem seg_adj {u w : TV} (h : Tg.Adj u w) (hu : ¬ isBr u) (hw : ¬ isBr w) :
    seg u = seg w := by
  rcases (adj_iff_par rkT rkT_par).1 h with h | h
  · exact seg_par h hu hw
  · exact (seg_par h hw hu).symm

theorem pos_lt (v : TV) (hv : ¬ isBr v) : pos v < 16 * 2 ^ (seg v).1 := by
  rcases v with ⟨_ | j, m, hm⟩ | ⟨_ | j, n, b, t, hn, hb, ht, ht'⟩
  · simp [pos, seg]
  · exact absurd trivial hv
  · have hL : L 0 = 8 := rfl
    simp only [pos, seg] at *
    omega
  · have hL : L (j + 1) = 8 * 2 ^ (j + 1) := rfl
    simp only [pos, seg] at *
    have := Nat.two_pow_pos (j + 1)
    omega

theorem seg_pos_inj {u v : TV} (hu : ¬ isBr u) (hv : ¬ isBr v) (hs : seg u = seg v)
    (hp : pos u = pos v) : u = v := by
  rcases u with ⟨_ | j, m, hm⟩ | ⟨_ | j, n, b, t, hn, hb, ht, ht'⟩ <;>
    rcases v with ⟨_ | j', m', hm'⟩ | ⟨_ | j', n', b', t', hn', hb', ht'', ht'''⟩ <;>
    simp only [isBr, not_true_eq_false] at hu hv <;>
    simp only [seg, pos, Prod.mk.injEq] at hs hp
  · have : m = 0 := by simpa using hm
    have : m' = 0 := by simpa using hm'
    subst m m'
    rfl
  · omega
  · omega
  · omega
  · have : n = 0 := by simpa using hn
    have : n' = 0 := by simpa using hn'
    have hL : L 0 = 8 := rfl
    subst n n'
    obtain rfl : b = b' := by omega
    obtain rfl : t = t' := by omega
    rfl
  · omega
  · omega
  · omega
  · obtain ⟨⟨rfl⟩, rfl, rfl⟩ := hs
    subst hp
    rfl

theorem counterexampleTree_no_endPath :
    (∀ (a b : TV) (p : Tg.Walk a b), ¬ IsFiniteEndPath Tg Set.univ p) ∧
      ∀ r : ℕ → TV, ¬ IsRayEndPath Tg Set.univ r := by
  refine ⟨fun a b p h => no_leaf a h.2.2.1, ?_⟩
  rintro r ⟨hinj, -, hadj, -, hnb⟩
  have hnb' : ∀ i, ¬ isBr (r (i + 1)) := fun i h => hnb i ((isBranch_iff _).2 h)
  have hseg : ∀ i, seg (r (i + 1)) = seg (r 1) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      exact (seg_adj (hadj (i + 1)) (hnb' i) (hnb' (i + 1))).symm
  let f : ℕ → Fin (16 * 2 ^ (seg (r 1)).1) := fun i =>
    ⟨pos (r (i + 1)), by have := pos_lt (r (i + 1)) (hnb' i); rwa [hseg i] at this⟩
  obtain ⟨i, i', hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have := seg_pos_inj (hnb' i) (hnb' i') ((hseg i).trans (hseg i').symm) (congrArg Fin.val hf)
  exact hne (by have := hinj this; omega)

theorem counterexampleTree_maxPrune : maxPrune Tg Set.univ = Set.univ := by
  unfold maxPrune
  have : endPathInterior Tg Set.univ = ∅ := by
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, ⟨a, b, p, hp, -⟩ | ⟨r, hr, -⟩⟩
    · exact counterexampleTree_no_endPath.1 a b p hp
    · exact counterexampleTree_no_endPath.2 r hr
  rw [this, Set.sdiff_empty]

theorem iterate_maxPrune (n : ℕ) : (maxPrune Tg)^[n] Set.univ = Set.univ :=
  Function.iterate_fixed counterexampleTree_maxPrune n

/-! ### Every pruning step is trivial -/

theorem counterexampleTree_pruning_trivial {S : Set TV} (h : IsPruning Tg Set.univ S) :
    S = Set.univ := by
  obtain ⟨-, hconn, hdeg⟩ := h
  have hbr : ∀ w, isBr w → w ∈ S := by
    intro w hw
    by_contra hwS
    have h1 := hdeg w (Set.mem_univ w) hwS
    rw [degIn_univ] at h1
    rcases deg_cases w with ⟨-, h2⟩ | ⟨h2, -⟩
    · rw [h2] at h1
      exact absurd h1 (by decide)
    · exact h2 hw
  have hwalk : ∀ v, v ∉ S → ∀ a b, a ∈ S → b ∈ S → ∃ q : Tg.Walk a b, v ∉ q.support := by
    intro v hv a b ha hb
    obtain ⟨q⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    exact walk_avoid hv q
  apply Set.eq_univ_of_forall
  intro v
  by_contra hv
  have hnb : ¬ isBr v := fun h => hv (hbr v h)
  rcases v with ⟨_ | j, n, hn⟩ | ⟨j, n, b, t, hn, hb, ht, ht'⟩
  · have hw0 : parT (TV.x 0 n 0 1 hn (by norm_num) le_rfl (one_lt_L 0)) = some (TV.br 0 n hn) :=
      rfl
    have hw1 : parT (TV.x 0 n 1 1 hn (by norm_num) le_rfl (one_lt_L 0)) = some (TV.br 0 n hn) :=
      rfl
    have ha0 := brc_mem_desc 0 n 0 1 hn (by norm_num) le_rfl (one_lt_L 0)
    have ha1 := brc_mem_desc 0 n 1 1 hn (by norm_num) le_rfl (one_lt_L 0)
    obtain ⟨q, hq⟩ := hwalk _ hv (brc 0 n 0 hn (by norm_num)) (brc 0 n 1 hn (by norm_num))
      (hbr _ trivial) (hbr _ trivial)
    have h1 := walk_stays_desc hw0 q ha0 hq
    have := eq_of_mem_desc_rk rkT rkT_par h1 ha1 rfl
    simp at this
  · exact hnb trivial
  · obtain ⟨w, hw, -, ha⟩ := exists_child_x j n b t hn hb ht ht'
    have haS := hbr _ (show isBr (brc j n b hn hb) from trivial)
    rcases j with _ | j
    · have hb' : 1 - b < 2 := by omega
      obtain ⟨w', hw', -, ha'⟩ := exists_child_x 0 n (1 - b) t hn hb' ht ht'
      obtain ⟨q, hq⟩ := hwalk _ hv _ _ haS (hbr (brc 0 n (1 - b) hn hb') trivial)
      have h1 := walk_stays_desc hw q ha hq
      have hrkw : rkT w = rkT w' := by
        rw [rkT_par w _ hw, rkT_par w' _ hw']
        rfl
      have := eq_of_mem_desc_rk rkT rkT_par h1 ha' hrkw
      subst this
      rw [hw] at hw'
      simp only [Option.some.injEq, TV.x.injEq] at hw'
      omega
    · obtain ⟨q, hq⟩ := hwalk _ hv _ _ haS (hbr (TV.br (j + 1) n hn) trivial)
      have h1 := walk_stays_desc hw q ha hq
      have h2 := rk_le_of_mem_desc rkT rkT_par h1
      have h3 := rkT_par w _ hw
      simp only [rkT] at h2 h3
      omega

theorem counterexampleTree_not_prunable :
    ¬ IsPrunable Tg ∧ ¬ IsPrunableMP Tg ∧ ¬ IsPrunableToPath Tg := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨S, hS, v, rfl⟩
    have : ∀ S', Relation.ReflTransGen (IsPruning Tg) Set.univ S' → S' = Set.univ := by
      intro S' h
      induction h with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        exact counterexampleTree_pruning_trivial hstep
    have h1 := this _ hS
    exact Set.infinite_univ (α := TV) (h1 ▸ Set.finite_singleton v)
  · rintro ⟨n, v, h⟩
    rw [iterate_maxPrune] at h
    exact Set.infinite_univ (α := TV) (h ▸ Set.finite_singleton v)
  · rintro ⟨n, h⟩
    rw [iterate_maxPrune] at h
    have h1 := h (brc 0 0 0 (by norm_num) (by norm_num)) (Set.mem_univ _)
    rw [degIn_univ] at h1
    rcases deg_cases (brc 0 0 0 (by norm_num) (by norm_num)) with ⟨-, h2⟩ | ⟨h2, -⟩
    · rw [h2] at h1
      exact absurd h1 (by decide)
    · exact h2 trivial

/-! ## The colouring -/

/-- Colour indices `0, …, 4` stand for the paper's colours `1, …, 5`: the root gets 3, the
marker `x(j, n, b, n + 1)` gets `4 + b`, and every other vertex gets 1 or 2 by depth parity. -/
def colN : TV → ℕ
  | .br 0 _ _ => 2
  | .br (_ + 1) _ _ => 0
  | .x _ n b t _ _ _ _ => if t = n + 1 then 3 + b else t % 2

theorem colN_lt (v : TV) : colN v < 5 := by
  rcases v with ⟨_ | j, n, hn⟩ | ⟨j, n, b, t, hn, hb, ht, ht'⟩
  · simp [colN]
  · simp [colN]
  · simp only [colN]
    split_ifs <;> omega

/-- The locating 5-colouring. -/
def col (v : TV) : Fin 5 := ⟨colN v, colN_lt v⟩

theorem col_eq_iff (v : TV) (k : ℕ) (hk : k < 5) : col v = ⟨k, hk⟩ ↔ colN v = k := by
  simp [col]

theorem colN_par {u p : TV} (h : parT u = some p) : colN u ≠ colN p := by
  rcases u with ⟨_ | j, m, hm⟩ | ⟨j, n, b, _ | _ | t, hn, hb, ht, ht'⟩
  · simp [parT] at h
  · simp only [parT, Option.some.injEq] at h
    subst h
    simp only [colN]
    unfold L
    rw [pow_succ] at hm
    have := Nat.two_pow_pos j
    split_ifs <;> omega
  · omega
  · simp only [parT, Option.some.injEq] at h
    subst h
    rcases j with _ | j <;> simp only [colN] <;> split_ifs <;> omega
  · simp only [parT, Option.some.injEq] at h
    subst h
    simp only [colN]
    split_ifs <;> omega

theorem counterexample_coloring_proper : IsProperColoring Tg col := by
  intro u v h e
  have e' : colN u = colN v := congrArg Fin.val e
  rcases (adj_iff_par rkT rkT_par).1 h with h | h
  · exact colN_par h e'
  · exact colN_par h e'.symm

theorem counterexample_coloring_surjective : Function.Surjective col := by
  rintro ⟨i, hi⟩
  have h8 : 3 < L 0 := by decide
  interval_cases i
  · exact ⟨TV.br 1 0 (by norm_num), (col_eq_iff _ _ _).2 rfl⟩
  · exact ⟨TV.x 0 0 0 3 (by norm_num) (by norm_num) (by norm_num) h8,
      (col_eq_iff _ _ _).2 (by simp [colN])⟩
  · exact ⟨root, (col_eq_iff _ _ _).2 rfl⟩
  · exact ⟨TV.x 0 0 0 1 (by norm_num) (by norm_num) le_rfl (one_lt_L 0),
      (col_eq_iff _ _ _).2 (by simp [colN])⟩
  · exact ⟨TV.x 0 0 1 1 (by norm_num) (by norm_num) le_rfl (one_lt_L 0),
      (col_eq_iff _ _ _).2 (by simp [colN])⟩

/-! ### Closed-form distances -/

theorem rkT_eq_zero (u : TV) : rkT u = 0 ↔ colN u = 2 := by
  rcases u with ⟨_ | j, n, hn⟩ | ⟨j, n, b, t, hn, hb, ht, ht'⟩
  · simp [rkT, colN, D]
  · simp only [rkT, colN, D]
    rw [pow_succ]
    have := Nat.two_pow_pos j
    omega
  · simp only [rkT, colN, D]
    split_ifs <;> omega

/-- `d(v, X_3) = depth(v)` (colour 3 of the paper is index 2). -/
theorem colorDist_root (v : TV) : colorDist Tg col v ⟨2, by norm_num⟩ = rkT v := by
  refine colorDist_eq_of col _ counterexampleTree_isTree.connected rkT
    (fun u => (rkT_eq_zero u).trans (col_eq_iff u 2 _).symm) ?_ ?_ v
  · intro u w h
    rcases (adj_iff_par rkT rkT_par).1 h with h | h
    · have := rkT_par _ _ h; omega
    · have := rkT_par _ _ h; omega
  · intro u hu
    cases hp : parT u with
    | none => rw [parT_eq_none u hp] at hu; exact absurd hu (by decide)
    | some p => exact ⟨p, adj_of_par rkT rkT_par hp, (rkT_par u p hp).symm⟩

theorem Fm_eq_zero (c : ℕ) (hc : c < 2) (u : TV) : Fm c u = 0 ↔ colN u = 3 + c := by
  rcases u with ⟨_ | j, n, hn⟩ | ⟨j, n, b, t, hn, hb, ht, ht'⟩
  · simp only [Fm, colN]
    omega
  · simp only [Fm, colN]
    omega
  · simp only [Fm, colN]
    unfold FmX L
    have := Nat.two_pow_pos j
    split_ifs <;> omega

theorem Fm_edge (c : ℕ) {u p : TV} (h : parT u = some p) :
    Fm c u ≤ Fm c p + 1 ∧ Fm c p ≤ Fm c u + 1 := by
  rcases u with ⟨_ | j, m, hm⟩ | ⟨j, n, b, _ | _ | t, hn, hb, ht, ht'⟩
  · simp [parT] at h
  · simp only [parT, Option.some.injEq] at h
    subst h
    simp only [Fm]
    unfold FmX L
    rw [pow_succ] at hm
    have := Nat.two_pow_pos j
    split_ifs <;> omega
  · omega
  · simp only [parT, Option.some.injEq] at h
    subst h
    simp only [Fm]
    unfold FmX L
    have := Nat.two_pow_pos j
    split_ifs <;> omega
  · simp only [parT, Option.some.injEq] at h
    subst h
    exact FmX_lip c j n b (t + 1) hn (by omega)

theorem Fm_desc (c : ℕ) (hc : c < 2) (u : TV) (hpos : 0 < Fm c u) :
    ∃ w, Tg.Adj u w ∧ Fm c w + 1 = Fm c u := by
  rcases u with ⟨j, n, hn⟩ | ⟨j, n, b, t, hn, hb, ht, ht'⟩
  · refine ⟨.x j n c 1 hn hc le_rfl (one_lt_L j), (adj_of_par rkT rkT_par rfl).symm, ?_⟩
    simp only [Fm]
    unfold FmX L
    have := Nat.two_pow_pos j
    split_ifs <;> omega
  · obtain ⟨p, hp, hFp⟩ := exists_par_x j n b t hn hb ht ht'
    obtain ⟨w, hw, hFw, -⟩ := exists_child_x j n b t hn hb ht ht'
    rcases FmX_desc c j n b t hn hb ht ht' hpos with key | key
    · exact ⟨p, adj_of_par rkT rkT_par hp, by rw [hFp c]; exact key⟩
    · exact ⟨w, (adj_of_par rkT rkT_par hw).symm, by rw [hFw c]; exact key⟩

/-- `d(v, X_{4+c}) = Fm c v` (colours 4 and 5 of the paper are indices 3 and 4). -/
theorem colorDist_marker (c : ℕ) (hc : c < 2) (k : ℕ) (hk : k < 5) (hck : k = 3 + c) (v : TV) :
    colorDist Tg col v ⟨k, hk⟩ = Fm c v := by
  subst hck
  refine colorDist_eq_of col _ counterexampleTree_isTree.connected (Fm c)
    (fun u => (Fm_eq_zero c hc u).trans (col_eq_iff u _ _).symm) ?_ (Fm_desc c hc) v
  intro u w h
  rcases (adj_iff_par rkT rkT_par).1 h with h | h
  · exact (Fm_edge c h).1
  · exact (Fm_edge c h).2

/-! ### The colouring is locating -/

theorem level_eq {j j' s s' : ℕ} (hs : s < L j) (hs' : s' < L j') (h : D j + s = D j' + s') :
    j = j' ∧ s = s' := by
  unfold D L at *
  have hP := Nat.two_pow_pos j
  have hP' := Nat.two_pow_pos j'
  rcases lt_trichotomy j j' with hlt | rfl | hlt
  · have : 2 ^ (j + 1) ≤ 2 ^ j' := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at this
    omega
  · omega
  · have : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at this
    omega

theorem code_injective {u v : TV} (h2 : rkT u = rkT v) (h3 : Fm 0 u = Fm 0 v)
    (h4 : Fm 1 u = Fm 1 v) : u = v := by
  rcases u with ⟨j, n, hn⟩ | ⟨j, n, b, t, hn, hb, ht, ht'⟩ <;>
    rcases v with ⟨j', n', hn'⟩ | ⟨j', n', b', t', hn', hb', ht'', ht'''⟩ <;>
    simp only [rkT, Fm] at h2 h3 h4
  · obtain ⟨rfl, -⟩ := level_eq (L_pos j) (L_pos j') (by omega : D j + 0 = D j' + 0)
    obtain rfl : n = n' := by omega
    rfl
  · have := level_eq (L_pos j) ht''' (by omega : D j + 0 = D j' + t')
    omega
  · have := level_eq ht' (L_pos j') (by omega : D j + t = D j' + 0)
    omega
  · obtain ⟨rfl, rfl⟩ := level_eq ht' ht''' h2
    obtain ⟨rfl, rfl⟩ := FmX_inj hn hn' hb hb' ht ht' h3 h4
    rfl

theorem counterexample_coloring_locating :
    ∀ u v : TV, u ≠ v → ∃ i, colorDist Tg col u i ≠ colorDist Tg col v i := by
  intro u v huv
  by_contra hcon'
  have hcon : ∀ i, colorDist Tg col u i = colorDist Tg col v i :=
    fun i => not_not.1 (not_exists.1 hcon' i)
  apply huv
  have h2 := hcon ⟨2, by norm_num⟩
  have h3 := hcon ⟨3, by norm_num⟩
  have h4 := hcon ⟨4, by norm_num⟩
  rw [colorDist_root, colorDist_root] at h2
  rw [colorDist_marker 0 (by norm_num) 3 _ rfl, colorDist_marker 0 (by norm_num) 3 _ rfl] at h3
  rw [colorDist_marker 1 (by norm_num) 4 _ rfl, colorDist_marker 1 (by norm_num) 4 _ rfl] at h4
  exact code_injective h2 h3 h4

theorem counterexample_isLocatingColoring : IsLocatingColoring Tg col :=
  ⟨counterexample_coloring_proper, counterexample_coloring_surjective,
    counterexample_coloring_locating⟩

/-! ## The conjecture fails -/

/-- An infinite countable tree with all degrees in `{2, 3}`, a locating 5-colouring, and no
non-trivial pruning. -/
theorem counterexample :
    ∃ (V : Type) (T : SimpleGraph V), Infinite V ∧ Countable V ∧ T.IsTree ∧
      (∀ v, (T.neighborSet v).encard = 2 ∨ (T.neighborSet v).encard = 3) ∧
      (∃ c : V → Fin 5, IsLocatingColoring T c) ∧
      ¬ IsPrunable T ∧ ¬ IsPrunableMP T ∧ ¬ IsPrunableToPath T :=
  ⟨TV, Tg, counterexampleTree_infinite, counterexampleTree_countable, counterexampleTree_isTree,
    counterexampleTree_bounded_degree, ⟨col, counterexample_isLocatingColoring⟩,
    counterexampleTree_not_prunable⟩

theorem hafidh_conjecture_1_forward_false : ¬ Conjecture1Forward := fun h =>
  counterexampleTree_not_prunable.1
    (h TV Tg counterexampleTree_isTree counterexampleTree_infinite
      ⟨5, col, counterexample_isLocatingColoring⟩).2

theorem hafidh_conjecture_1_false : ¬ Conjecture1 := fun h =>
  hafidh_conjecture_1_forward_false fun V T hT hV hL => (h V T hT hV).1 hL

end HafidhInfiniteTreeLocatingChromatic
