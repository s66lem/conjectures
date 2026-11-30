import Mathlib

/-!
# Czap, Problem 2.1: odd facial total-coloring of connected outerplane graphs

J. Czap, *Odd facial total-coloring of maximal plane and outerplane graphs*, Contributions to
Mathematics 10 (2024) 20–24, doi:10.47443/cm.2024.045.

A facial total-coloring of a plane graph colors vertices and edges so that no facially adjacent
edges, no adjacent vertices, and no edge and its endvertices get the same color. It is odd if for
every face `f` and color `c`, either no element or an odd number of elements incident with `f` has
color `c`. Theorem 2.4 of the paper: every outerplane graph with only triangular internal faces
has an odd facial total-coloring with at most 12 colors, tight for two disjoint triangles.

> **Problem 2.1.** Is there a connected outerplane graph `G` with only triangular internal faces
> such that `χ''_o(G) = 12`?

Answer: no. Every connected outerplane graph with only triangular internal faces (any drawing)
has an odd facial total-coloring with at most 11 colors, and the bowtie and two triangles joined
by a bridge need 11.

## Model

An outerplane map on vertices `0, …, n-1` is recorded by the corners of its outer face and its
internal faces. A corner `(p, c, q)` says that the outer facial walk passes `p → c → q`; the edges
`pc` and `cq` are then consecutive around `c`. An internal face `(a, b, c)` is the triangle with
edges `ab`, `bc`, `ca`. Elements are vertices and edges (`El`). Facially adjacent edges are the
pairs of edges at a common corner of a face.

`Gen` generates the maps: `K₂`, then repeatedly a pendant vertex drawn in an outer corner, or an
ear (a new vertex joined to both ends of an outer edge, closing a new triangular face along that
edge); corners may be listed in any order. Every connected outerplane map with only triangular
internal faces and at least two vertices arises this way: such a map has a pendant vertex or a
degree-2 vertex on exactly one internal face (an ear vertex of a leaf block), and deleting it
leaves a map of the same kind. (The single-vertex graph has `χ''_o = 1`.)

## Proof

Czap's Lemma (`czap_lemma`, proved here by induction on `Gen`): there is a facial total-coloring
with colors `0..5` in which every internal triangle is rainbow. A color is *bad* if it occurs an
even, positive number of times on the outer face. Giving one outer element of each bad color a
fresh color gives an odd coloring (`step0`). If at most five colors are bad, this uses at most
11 colors. If all six are bad, one of three recolorings fixes at least two bad colors with at
most one extra color (`six_bad`): moving a pendant vertex to a free color, moving an ear vertex to
the color of its opposite edge when that edge is a chord (the chord gets a fresh color), or giving
one fresh color to three pairwise independent outer elements of distinct colors.
-/

namespace CzapOddFacialTotalColoring

/-- Elements of a plane graph: vertices and edges. -/
inductive El where
  | v : ℕ → El
  | e : Sym2 ℕ → El
  deriving DecidableEq

/-- An outerplane map on the vertices `0, …, n-1`: the corners `(p, c, q)` of the outer face
(the outer facial walk passes `p → c → q`) and the internal faces `(a, b, c)`, all triangles. -/
structure OMap where
  n : ℕ
  C : List (ℕ × ℕ × ℕ)
  T : List (ℕ × ℕ × ℕ)

/-- Edge leaving a corner. -/
def out (c : ℕ × ℕ × ℕ) : Sym2 ℕ := s(c.2.1, c.2.2)

/-- Edge entering a corner. -/
def inn (c : ℕ × ℕ × ℕ) : Sym2 ℕ := s(c.1, c.2.1)

def triSet (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2}

def triEdges (t : ℕ × ℕ × ℕ) : List (Sym2 ℕ) := [s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.2.2, t.1)]

/-- The six elements incident with a triangular face. -/
def triEls (t : ℕ × ℕ × ℕ) : Finset El :=
  {.v t.1, .v t.2.1, .v t.2.2, .e s(t.1, t.2.1), .e s(t.2.1, t.2.2), .e s(t.2.2, t.1)}

/-- Edges: the edges of the outer facial walk and of the internal triangles. -/
def IsEdge (M : OMap) (s : Sym2 ℕ) : Prop :=
  (∃ c ∈ M.C, out c = s) ∨ ∃ t ∈ M.T, s ∈ triEdges t

/-- Two distinct edges meeting at a corner of a face. -/
def FacAdj (M : OMap) (s s' : Sym2 ℕ) : Prop :=
  s ≠ s' ∧ ((∃ c ∈ M.C, (inn c = s ∧ out c = s') ∨ (out c = s ∧ inn c = s')) ∨
    ∃ t ∈ M.T, s ∈ triEdges t ∧ s' ∈ triEdges t)

/-- Elements incident with the outer face. -/
def outerEls (M : OMap) : Finset El :=
  M.C.toFinset.biUnion fun c => {El.v c.2.1, El.e (out c)}

/-- Every color occurs on `F` either not at all or an odd number of times. -/
def OddOn {α : Type*} [DecidableEq α] (F : Finset El) (φ : El → α) : Prop :=
  ∀ k, (F.filter fun x => φ x = k).card = 0 ∨ Odd (F.filter fun x => φ x = k).card

/-- Odd facial total-coloring. -/
structure IsOddFacial {α : Type*} [DecidableEq α] (M : OMap) (φ : El → α) : Prop where
  adj : ∀ a b, IsEdge M s(a, b) → φ (.v a) ≠ φ (.v b)
  inc : ∀ a b, IsEdge M s(a, b) → φ (.v a) ≠ φ (.e s(a, b))
  fac : ∀ s s', FacAdj M s s' → φ (.e s) ≠ φ (.e s')
  outer : OddOn (outerEls M) φ
  inner : ∀ t ∈ M.T, OddOn (triEls t) φ

/-- Connected outerplane maps with only triangular internal faces and at least two vertices. -/
inductive Gen : OMap → Prop
  | base : Gen ⟨2, [(1, 0, 1), (0, 1, 0)], []⟩
  | perm {n : ℕ} {C C' T : List (ℕ × ℕ × ℕ)} : Gen ⟨n, C, T⟩ → C.Perm C' → Gen ⟨n, C', T⟩
  | pendant {n p u q : ℕ} {rest T : List (ℕ × ℕ × ℕ)} :
      Gen ⟨n, (p, u, q) :: rest, T⟩ →
      Gen ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩
  | ear {n p a b q : ℕ} {rest T : List (ℕ × ℕ × ℕ)} :
      Gen ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ →
      Gen ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩

/-- `χ''_o`: the least number of colors of an odd facial total-coloring. -/
noncomputable def chi (M : OMap) : ℕ := sInf {k | ∃ φ : El → Fin k, IsOddFacial M φ}

/-! ## Basic lemmas -/

@[simp] lemma out_mk (a b c : ℕ) : out (a, b, c) = s(b, c) := rfl
@[simp] lemma inn_mk (a b c : ℕ) : inn (a, b, c) = s(a, b) := rfl

lemma mem_triEdges {s : Sym2 ℕ} {a b c : ℕ} :
    s ∈ triEdges (a, b, c) ↔ s = s(a, b) ∨ s = s(b, c) ∨ s = s(c, a) := by
  simp [triEdges]

lemma mem_triSet {x a b c : ℕ} : x ∈ triSet (a, b, c) ↔ x = a ∨ x = b ∨ x = c := by
  simp [triSet]

lemma mem_triEls {x : El} {a b c : ℕ} :
    x ∈ triEls (a, b, c) ↔ x = .v a ∨ x = .v b ∨ x = .v c ∨ x = .e s(a, b) ∨
      x = .e s(b, c) ∨ x = .e s(c, a) := by
  simp [triEls]

lemma mem_outerEls {M : OMap} {x : El} :
    x ∈ outerEls M ↔ ∃ c ∈ M.C, x = .v c.2.1 ∨ x = .e (out c) := by
  simp [outerEls]

def edges (M : OMap) : Finset (Sym2 ℕ) :=
  (M.C.map out).toFinset ∪ (M.T.flatMap triEdges).toFinset

lemma mem_edges {M : OMap} {s : Sym2 ℕ} : s ∈ edges M ↔ IsEdge M s := by
  simp [edges, IsEdge]

/-- Number of outer sides on the edge `s` (2 for a bridge, 1 for another outer edge). -/
def Wc (M : OMap) (s : Sym2 ℕ) : ℕ := M.C.countP fun c => out c = s

/-- Number of internal triangles containing the edge `s`. -/
def Tc (M : OMap) (s : Sym2 ℕ) : ℕ := M.T.countP fun t => s ∈ triEdges t

/-- Structural invariants of generated maps. -/
structure Inv (M : OMap) : Prop where
  bdC : ∀ c ∈ M.C, c.1 < M.n ∧ c.2.1 < M.n ∧ c.2.2 < M.n
  bdT : ∀ t ∈ M.T, t.1 < M.n ∧ t.2.1 < M.n ∧ t.2.2 < M.n
  lpC : ∀ c ∈ M.C, c.1 ≠ c.2.1 ∧ c.2.1 ≠ c.2.2
  lpT : ∀ t ∈ M.T, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1
  cover : ∀ i < M.n, ∃ c ∈ M.C, c.2.1 = i
  two : ∀ s, IsEdge M s → Wc M s + Tc M s = 2
  nodup : (M.T.map triSet).Nodup
  card : (edges M).card + 1 = M.n + M.T.length

lemma isEdge_lt {M : OMap} (hI : Inv M) {s : Sym2 ℕ} (hs : IsEdge M s) : ∀ a ∈ s, a < M.n := by
  intro a ha
  rcases hs with ⟨⟨p, c, q⟩, hc, rfl⟩ | ⟨⟨x, y, z⟩, ht, hs⟩
  · have := hI.bdC _ hc
    simp only [out_mk, Sym2.mem_iff] at ha
    rcases ha with rfl | rfl <;> simp_all
  · have := hI.bdT _ ht
    rw [mem_triEdges] at hs
    rcases hs with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at ha <;>
      rcases ha with rfl | rfl <;> simp_all

lemma Wc_pos {M : OMap} {s : Sym2 ℕ} (h : 0 < Wc M s) : IsEdge M s := by
  unfold Wc at h
  rw [List.countP_pos_iff] at h
  obtain ⟨c, hc, h⟩ := h
  exact Or.inl ⟨c, hc, by simpa using h⟩

lemma Tc_pos {M : OMap} {s : Sym2 ℕ} (h : 0 < Tc M s) : IsEdge M s := by
  unfold Tc at h
  rw [List.countP_pos_iff] at h
  obtain ⟨t, ht, h⟩ := h
  exact Or.inr ⟨t, ht, by simpa using h⟩

lemma mem_outer_e {M : OMap} {s : Sym2 ℕ} : El.e s ∈ outerEls M ↔ 0 < Wc M s := by
  rw [mem_outerEls]
  unfold Wc
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨c, hc, h | h⟩
    · cases h
    · exact ⟨c, hc, by simp only [El.e.injEq] at h; simp [h]⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, Or.inr (by simp only [decide_eq_true_eq] at h; rw [h])⟩

/-! ## Invariants along `Gen` -/

section Pendant

variable {n p u q : ℕ} {rest T : List (ℕ × ℕ × ℕ)}

lemma isEdge_pendant {s : Sym2 ℕ} :
    IsEdge ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩ s ↔
      IsEdge ⟨n, (p, u, q) :: rest, T⟩ s ∨ s = s(u, n) := by
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨t, ht, hs⟩)
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      · exact Or.inr rfl
      · exact Or.inr Sym2.eq_swap
      · exact Or.inl (Or.inl ⟨(p, u, q), by simp, rfl⟩)
      · exact Or.inl (Or.inl ⟨c, by simp [hc], rfl⟩)
    · exact Or.inl (Or.inr ⟨t, ht, hs⟩)
  · rintro ((⟨c, hc, rfl⟩ | ⟨t, ht, hs⟩) | rfl)
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact Or.inl ⟨(n, u, q), by simp, rfl⟩
      · exact Or.inl ⟨c, by simp [hc], rfl⟩
    · exact Or.inr ⟨t, ht, hs⟩
    · exact Or.inl ⟨(p, u, n), by simp, rfl⟩

lemma inv_pendant (hI : Inv ⟨n, (p, u, q) :: rest, T⟩) :
    Inv ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩ := by
  have h0 := hI.bdC (p, u, q) (by simp)
  have l0 := hI.lpC (p, u, q) (by simp)
  simp only at h0 l0
  have hnew : ¬ IsEdge ⟨n, (p, u, q) :: rest, T⟩ s(u, n) := fun h =>
    absurd (isEdge_lt hI h n (Sym2.mem_mk_right _ _)) (lt_irrefl _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · have := hI.bdC c (by simp [hc]); simp only at this ⊢; omega
  · intro t ht
    have := hI.bdT t ht; simp only at this ⊢; omega
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · exact hI.lpC c (by simp [hc])
  · exact hI.lpT
  · intro i hi
    simp only at hi
    by_cases hin : i = n
    · subst hin; exact ⟨(u, i, u), by simp, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := hI.cover i (by simp only; omega)
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨(p, u, n), by simp, rfl⟩
      · exact ⟨c, by simp [hc], rfl⟩
  · intro s hs
    have hW' : Wc ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩ s =
        (rest.countP fun c => out c = s) + (if s(u, q) = s then 1 else 0) +
          (if s(n, u) = s then 1 else 0) + (if s(u, n) = s then 1 else 0) := by
      by_cases h1 : s(u, q) = s <;> by_cases h2 : s(n, u) = s <;> by_cases h3 : s(u, n) = s <;>
        simp [Wc, h1, h2, h3]
    have hW : Wc ⟨n, (p, u, q) :: rest, T⟩ s =
        (rest.countP fun c => out c = s) + (if s(u, q) = s then 1 else 0) := by
      by_cases h1 : s(u, q) = s <;> simp [Wc, h1]
    have hT : Tc ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩ s =
        Tc ⟨n, (p, u, q) :: rest, T⟩ s := rfl
    rw [isEdge_pendant] at hs
    rw [hW', hT]
    rcases hs with hs | rfl
    · have e2 := hI.two s hs
      rw [hW] at e2
      have q1 : s(u, n) ≠ s := fun h => hnew (h ▸ hs)
      have q2 : s(n, u) ≠ s := fun h => q1 (Sym2.eq_swap.trans h)
      rw [if_neg q1, if_neg q2]; omega
    · have r1 : (rest.countP fun c => out c = s(u, n)) = 0 := by
        rw [List.countP_eq_zero]
        intro c hc h
        simp only [decide_eq_true_eq] at h
        exact hnew (Or.inl ⟨c, by simp [hc], h⟩)
      have r2 : Tc ⟨n, (p, u, q) :: rest, T⟩ s(u, n) = 0 :=
        Nat.eq_zero_of_not_pos fun h => hnew (Tc_pos h)
      have r3 : s(u, q) ≠ s(u, n) := by rw [Ne, Sym2.eq_iff]; omega
      rw [r1, r2, if_neg r3, if_pos Sym2.eq_swap, if_pos rfl]
  · exact hI.nodup
  · have he : edges ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩ =
        insert s(u, n) (edges ⟨n, (p, u, q) :: rest, T⟩) := by
      ext s; rw [Finset.mem_insert, mem_edges, mem_edges, isEdge_pendant, or_comm]
    rw [he, Finset.card_insert_of_notMem (fun h => hnew (mem_edges.1 h))]
    have := hI.card; simp only at this ⊢; omega

end Pendant

section Ear

variable {n p a b q : ℕ} {rest T : List (ℕ × ℕ × ℕ)}

lemma isEdge_ear {s : Sym2 ℕ} :
    IsEdge ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩ s ↔
      IsEdge ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s ∨ s = s(a, n) ∨ s = s(n, b) := by
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨t, ht, hs⟩)
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inl ⟨(a, b, q), by simp, rfl⟩)
      · exact Or.inl (Or.inl ⟨c, by simp [hc], rfl⟩)
    · simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · rw [mem_triEdges] at hs
        rcases hs with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨(p, a, b), by simp, rfl⟩)
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inr ⟨t, ht, hs⟩)
  · rintro ((⟨c, hc, rfl⟩ | ⟨t, ht, hs⟩) | rfl | rfl)
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact Or.inr ⟨(a, b, n), by simp, by simp [mem_triEdges]⟩
      · exact Or.inl ⟨(n, b, q), by simp, rfl⟩
      · exact Or.inl ⟨c, by simp [hc], rfl⟩
    · exact Or.inr ⟨t, by simp [ht], hs⟩
    · exact Or.inl ⟨(p, a, n), by simp, rfl⟩
    · exact Or.inl ⟨(a, n, b), by simp, rfl⟩

lemma inv_ear (hI : Inv ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩) :
    Inv ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩ := by
  have h0 := hI.bdC (p, a, b) (by simp)
  have h1 := hI.bdC (a, b, q) (by simp)
  have l0 := hI.lpC (p, a, b) (by simp)
  have l1 := hI.lpC (a, b, q) (by simp)
  simp only at h0 h1 l0 l1
  have fresh : ∀ s, IsEdge ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s → n ∉ s := fun s hs hn =>
    absurd (isEdge_lt hI hs n hn) (lt_irrefl _)
  have n1 : ¬ IsEdge ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s(a, n) := fun h =>
    fresh _ h (Sym2.mem_mk_right _ _)
  have n2 : ¬ IsEdge ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s(n, b) := fun h =>
    fresh _ h (Sym2.mem_mk_left _ _)
  have hTn : ∀ t ∈ T, n ∉ triSet t := by
    rintro ⟨x, y, z⟩ ht hn
    have := hI.bdT _ ht
    simp only [mem_triSet] at hn this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · have := hI.bdC c (by simp [hc]); simp only at this ⊢; omega
  · intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp only; omega
    · have := hI.bdT t ht; simp only at this ⊢; omega
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · exact hI.lpC c (by simp [hc])
  · intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp only; omega
    · exact hI.lpT t ht
  · intro i hi
    simp only at hi
    by_cases hin : i = n
    · subst hin; exact ⟨(a, i, b), by simp, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := hI.cover i (by simp only; omega)
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact ⟨(p, a, n), by simp, rfl⟩
      · exact ⟨(n, b, q), by simp, rfl⟩
      · exact ⟨c, by simp [hc], rfl⟩
  · intro s hs
    have hW' : Wc ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩ s =
        (rest.countP fun c => out c = s) + (if s(b, q) = s then 1 else 0) +
          (if s(n, b) = s then 1 else 0) + (if s(a, n) = s then 1 else 0) := by
      by_cases h1 : s(b, q) = s <;> by_cases h2 : s(n, b) = s <;> by_cases h3 : s(a, n) = s <;>
        simp [Wc, h1, h2, h3]
    have hW : Wc ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s =
        (rest.countP fun c => out c = s) + (if s(b, q) = s then 1 else 0) +
          (if s(a, b) = s then 1 else 0) := by
      by_cases h1 : s(b, q) = s <;> by_cases h2 : s(a, b) = s <;>
        simp [Wc, h1, h2]
    have hT : Tc ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩ s =
        Tc ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s +
          (if s = s(a, b) ∨ s = s(b, n) ∨ s = s(n, a) then 1 else 0) := by
      simp [Tc, List.countP_cons, mem_triEdges]
    rw [isEdge_ear] at hs
    rw [hW', hT]
    rcases hs with hs | rfl | rfl
    · have e2 := hI.two s hs
      rw [hW] at e2
      have hn : n ∉ s := fresh s hs
      have q1 : s(n, b) ≠ s := fun h => hn (h ▸ Sym2.mem_mk_left _ _)
      have q2 : s(a, n) ≠ s := fun h => hn (h ▸ Sym2.mem_mk_right _ _)
      have q3 : s ≠ s(b, n) := fun h => hn (h ▸ Sym2.mem_mk_right _ _)
      have q4 : s ≠ s(n, a) := fun h => hn (h ▸ Sym2.mem_mk_left _ _)
      rw [if_neg q1, if_neg q2]
      by_cases q5 : s = s(a, b)
      · have q6 : s = s(a, b) ∨ s = s(b, n) ∨ s = s(n, a) := Or.inl q5
        have q7 : s(a, b) = s := q5.symm
        rw [if_pos q6]; rw [if_pos q7] at e2; omega
      · have q6 : ¬ (s = s(a, b) ∨ s = s(b, n) ∨ s = s(n, a)) := fun h =>
          h.elim q5 (fun h => h.elim q3 q4)
        have q7 : ¬ s(a, b) = s := fun h => q5 h.symm
        rw [if_neg q6]; rw [if_neg q7] at e2; omega
    · have r1 : (rest.countP fun c => out c = s(a, n)) = 0 := by
        rw [List.countP_eq_zero]
        intro c hc h
        simp only [decide_eq_true_eq] at h
        exact n1 (Or.inl ⟨c, by simp [hc], h⟩)
      have r2 : Tc ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s(a, n) = 0 :=
        Nat.eq_zero_of_not_pos fun h => n1 (Tc_pos h)
      have r3 : s(n, b) ≠ s(a, n) := by rw [Ne, Sym2.eq_iff]; omega
      have r4 : s(b, q) ≠ s(a, n) := by rw [Ne, Sym2.eq_iff]; omega
      rw [r1, r2, if_neg r4, if_neg r3, if_pos rfl, if_pos (Or.inr (Or.inr Sym2.eq_swap))]
    · have r1 : (rest.countP fun c => out c = s(n, b)) = 0 := by
        rw [List.countP_eq_zero]
        intro c hc h
        simp only [decide_eq_true_eq] at h
        exact n2 (Or.inl ⟨c, by simp [hc], h⟩)
      have r2 : Tc ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s(n, b) = 0 :=
        Nat.eq_zero_of_not_pos fun h => n2 (Tc_pos h)
      have r3 : s(a, n) ≠ s(n, b) := by rw [Ne, Sym2.eq_iff]; omega
      have r4 : s(b, q) ≠ s(n, b) := by rw [Ne, Sym2.eq_iff]; omega
      rw [r1, r2, if_neg r4, if_neg r3, if_pos rfl, if_pos (Or.inr (Or.inl Sym2.eq_swap))]
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, hI.nodup⟩
    obtain ⟨t, ht, he⟩ := List.mem_map.1 h
    exact hTn t ht (he ▸ (by simp [triSet]))
  · have he : edges ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩ =
        insert s(a, n) (insert s(n, b) (edges ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩)) := by
      ext s
      rw [Finset.mem_insert, Finset.mem_insert, mem_edges, mem_edges, isEdge_ear]
      tauto
    have r3 : s(a, n) ≠ s(n, b) := by rw [Ne, Sym2.eq_iff]; omega
    rw [he, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (fun h => n2 (mem_edges.1 h))]
    · have := hI.card; simp only [List.length_cons] at this ⊢; omega
    · rw [Finset.mem_insert, not_or]; exact ⟨r3, fun h => n1 (mem_edges.1 h)⟩

end Ear

lemma isEdge_perm {n : ℕ} {C C' T : List (ℕ × ℕ × ℕ)} (h : C.Perm C') {s : Sym2 ℕ} :
    IsEdge ⟨n, C', T⟩ s ↔ IsEdge ⟨n, C, T⟩ s := by
  simp only [IsEdge, h.mem_iff]

lemma inv_perm {n : ℕ} {C C' T : List (ℕ × ℕ × ℕ)} (hI : Inv ⟨n, C, T⟩) (h : C.Perm C') :
    Inv ⟨n, C', T⟩ := by
  refine ⟨fun c hc => hI.bdC c (h.mem_iff.2 hc), hI.bdT, fun c hc => hI.lpC c (h.mem_iff.2 hc),
    hI.lpT, fun i hi => ?_, fun s hs => ?_, hI.nodup, ?_⟩
  · obtain ⟨c, hc, he⟩ := hI.cover i hi
    exact ⟨c, h.mem_iff.1 hc, he⟩
  · have := hI.two s ((isEdge_perm h).1 hs)
    unfold Wc at this ⊢
    rwa [← h.countP_eq]
  · have he : edges ⟨n, C', T⟩ = edges ⟨n, C, T⟩ := by
      ext s; rw [mem_edges, mem_edges, isEdge_perm h]
    rw [he]; exact hI.card

lemma isEdge_base {s : Sym2 ℕ} : IsEdge ⟨2, [(1, 0, 1), (0, 1, 0)], []⟩ s ↔ s = s(0, 1) := by
  constructor
  · rintro (⟨c, hc, rfl⟩ | ⟨t, ht, -⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rfl
      · exact Sym2.eq_swap
    · simp at ht
  · rintro rfl; exact Or.inl ⟨(1, 0, 1), by simp, rfl⟩

lemma inv_base : Inv ⟨2, [(1, 0, 1), (0, 1, 0)], []⟩ := by
  refine ⟨by decide, by simp, by decide, by simp, by decide, fun s hs => ?_, by simp, ?_⟩
  · rw [isEdge_base] at hs
    subst hs
    have : s(1, 0) = s(0, 1) := Sym2.eq_swap
    simp [Wc, Tc, this]
  · have he : edges ⟨2, [(1, 0, 1), (0, 1, 0)], []⟩ = {s(0, 1)} := by
      ext s; rw [mem_edges, isEdge_base, Finset.mem_singleton]
    rw [he]; rfl

theorem Gen.inv {M : OMap} (h : Gen M) : Inv M := by
  induction h with
  | base => exact inv_base
  | perm _ hp ih => exact inv_perm ih hp
  | pendant _ ih => exact inv_pendant ih
  | ear _ ih => exact inv_ear ih

/-! ## Dependent elements and nice colorings -/

/-- `x` and `y` must get different colors in a facial total-coloring that is rainbow on every
internal triangle: they are adjacent vertices, an edge and an endvertex, facially adjacent
edges, or two elements of one internal triangle. -/
def Dep (M : OMap) (x y : El) : Prop :=
  (∃ a b, IsEdge M s(a, b) ∧ ((x = .v a ∧ y = .v b) ∨ (x = .v a ∧ y = .e s(a, b)) ∨
      (x = .e s(a, b) ∧ y = .v a))) ∨
    (∃ s s', FacAdj M s s' ∧ x = .e s ∧ y = .e s') ∨
    ∃ t ∈ M.T, x ∈ triEls t ∧ y ∈ triEls t

/-- A facial total-coloring that is rainbow on every internal triangle. -/
def Nice (M : OMap) (φ : El → ℕ) : Prop := ∀ x y, Dep M x y → x ≠ y → φ x ≠ φ y

/-- Elements on the vertices `0, …, n-1`. -/
def Old (n : ℕ) : El → Prop
  | .v a => a < n
  | .e s => ∀ a ∈ s, a < n

lemma old_e_mk {n a b : ℕ} (ha : a < n) (hb : b < n) : Old n (.e s(a, b)) := by
  intro x hx
  rw [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> assumption

lemma triEls_old {M : OMap} (hI : Inv M) {t : ℕ × ℕ × ℕ} (ht : t ∈ M.T) {x : El}
    (hx : x ∈ triEls t) : Old M.n x := by
  obtain ⟨a, b, c⟩ := t
  have h := hI.bdT _ ht
  simp only at h
  rw [mem_triEls] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · exact old_e_mk h.1 h.2.1
  · exact old_e_mk h.2.1 h.2.2
  · exact old_e_mk h.2.2 h.1

lemma e_mem_triEls {s : Sym2 ℕ} {t : ℕ × ℕ × ℕ} (h : s ∈ triEdges t) : El.e s ∈ triEls t := by
  obtain ⟨a, b, c⟩ := t
  rw [mem_triEdges] at h
  rw [mem_triEls]
  rcases h with rfl | rfl | rfl <;> simp

lemma facAdj_old {M : OMap} (hI : Inv M) {s s' : Sym2 ℕ} (h : FacAdj M s s') :
    Old M.n (.e s) ∧ Old M.n (.e s') := by
  rcases h with ⟨-, ⟨⟨p, c, q⟩, hc, h⟩ | ⟨t, ht, hs, hs'⟩⟩
  · have b := hI.bdC _ hc
    simp only [inn_mk, out_mk] at b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨old_e_mk b.1 b.2.1, old_e_mk b.2.1 b.2.2⟩
    · exact ⟨old_e_mk b.2.1 b.2.2, old_e_mk b.1 b.2.1⟩
  · exact ⟨triEls_old hI ht (e_mem_triEls hs), triEls_old hI ht (e_mem_triEls hs')⟩

lemma dep_old {M : OMap} (hI : Inv M) {x y : El} (h : Dep M x y) : Old M.n x ∧ Old M.n y := by
  rcases h with ⟨a, b, hE, hp⟩ | ⟨s, s', hF, rfl, rfl⟩ | ⟨t, ht, hx, hy⟩
  · have ha := isEdge_lt hI hE a (Sym2.mem_mk_left _ _)
    have hb := isEdge_lt hI hE b (Sym2.mem_mk_right _ _)
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb⟩
    · exact ⟨ha, old_e_mk ha hb⟩
    · exact ⟨old_e_mk ha hb, ha⟩
  · exact facAdj_old hI hF
  · exact ⟨triEls_old hI ht hx, triEls_old hI ht hy⟩

lemma dep_perm {n : ℕ} {C C' T : List (ℕ × ℕ × ℕ)} (h : C.Perm C') {x y : El} :
    Dep ⟨n, C', T⟩ x y ↔ Dep ⟨n, C, T⟩ x y := by
  simp only [Dep, FacAdj, isEdge_perm h, h.mem_iff]


lemma avoid {k : ℕ} (l : List ℕ) (hl : l.length < k) : ∃ c, c < k ∧ c ∉ l := by
  by_contra h
  have hs : Finset.range k ⊆ l.toFinset := fun c hc => List.mem_toFinset.2 (by
    by_contra h'
    exact h ⟨c, Finset.mem_range.1 hc, h'⟩)
  have h1 := Finset.card_le_card hs
  have h2 := List.toFinset_card_le l
  simp only [Finset.card_range] at h1
  omega

lemma s_ne {a b c d : ℕ} (h : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) : s(a, b) ≠ s(c, d) := by
  rw [Ne, Sym2.eq_iff]; exact h

lemma upd_exists (φ : El → ℕ) (x₁ x₂ x₃ : El) (c₁ c₂ c₃ : ℕ) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃)
    (h₂₃ : x₂ ≠ x₃) : ∃ ψ : El → ℕ, ψ x₁ = c₁ ∧ ψ x₂ = c₂ ∧ ψ x₃ = c₃ ∧
      ∀ x, x ≠ x₁ → x ≠ x₂ → x ≠ x₃ → ψ x = φ x := by
  refine ⟨fun x => if x = x₁ then c₁ else if x = x₂ then c₂ else if x = x₃ then c₃ else φ x,
    by simp, by simp [h₁₂.symm], by simp [h₁₃.symm, h₂₃.symm], fun x h1 h2 h3 => by
      simp [h1, h2, h3]⟩

lemma upd2_exists (φ : El → ℕ) (x₁ x₂ : El) (c₁ c₂ : ℕ) (h₁₂ : x₁ ≠ x₂) :
    ∃ ψ : El → ℕ, ψ x₁ = c₁ ∧ ψ x₂ = c₂ ∧ ∀ x, x ≠ x₁ → x ≠ x₂ → ψ x = φ x := by
  refine ⟨fun x => if x = x₁ then c₁ else if x = x₂ then c₂ else φ x,
    by simp, by simp [h₁₂.symm], fun x h1 h2 => by simp [h1, h2]⟩

/-! ## Czap's Lemma -/

lemma czap_pendant {n p u q : ℕ} {rest T : List (ℕ × ℕ × ℕ)}
    (hI : Inv ⟨n, (p, u, q) :: rest, T⟩) {φ : El → ℕ} (h6 : ∀ x, φ x < 6)
    (hN : Nice ⟨n, (p, u, q) :: rest, T⟩ φ) :
    ∃ ψ : El → ℕ, (∀ x, ψ x < 6) ∧
      Nice ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩ ψ := by
  have h0 := hI.bdC (p, u, q) (by simp)
  simp only at h0
  obtain ⟨ce, hce, hce'⟩ := avoid (k := 6) [φ (.v u), φ (.e s(p, u)), φ (.e s(u, q))] (by simp)
  obtain ⟨cv, hcv, hcv'⟩ := avoid (k := 6) [φ (.v u), ce] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hce' hcv'
  obtain ⟨ψ, eun, vn, hrest⟩ := upd2_exists φ (.e s(u, n)) (.v n) ce cv (by simp)
  have hold : ∀ x, Old n x → ψ x = φ x := by
    intro x hx
    refine hrest x ?_ ?_
    · rintro rfl; exact absurd (hx n (Sym2.mem_mk_right _ _)) (lt_irrefl _)
    · rintro rfl; exact absurd hx (lt_irrefl _)
  refine ⟨ψ, fun x => ?_, ?_⟩
  · by_cases h1 : x = .e s(u, n)
    · rw [h1, eun]; exact hce
    by_cases h2 : x = .v n
    · rw [h2, vn]; exact hcv
    rw [hrest x h1 h2]; exact h6 x
  have vu : ψ (.v u) = φ (.v u) := hold _ (show u < n by omega)
  have enu : ψ (.e s(n, u)) = ce := by rw [Sym2.eq_swap]; exact eun
  have epu : ψ (.e s(p, u)) = φ (.e s(p, u)) := hold _ (old_e_mk h0.1 h0.2.1)
  have euq : ψ (.e s(u, q)) = φ (.e s(u, q)) := hold _ (old_e_mk h0.2.1 h0.2.2)
  intro x y hD hxy
  have oldD : Dep ⟨n, (p, u, q) :: rest, T⟩ x y → ψ x ≠ ψ y := fun hD' => by
    obtain ⟨hx, hy⟩ := dep_old hI hD'
    rw [hold x hx, hold y hy]; exact hN x y hD' hxy
  rcases hD with ⟨a, b, hE, hpat⟩ | ⟨s, s', ⟨hne, ⟨c, hc, h⟩ | ht⟩, rfl, rfl⟩ | ⟨t, ht, hx, hy⟩
  · rw [isEdge_pendant] at hE
    rcases hE with hE | hE
    · exact oldD (Or.inl ⟨a, b, hE, hpat⟩)
    · rw [Sym2.eq_iff] at hE
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hpat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [vu, vn, eun, enu] <;> omega
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · simp only [inn_mk, out_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [epu, eun]; omega
      · rw [epu, eun]; omega
    · simp only [inn_mk, out_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd Sym2.eq_swap hne
    · simp only [inn_mk, out_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [euq, enu]; omega
      · rw [euq, enu]; omega
    · exact oldD (Or.inr (Or.inl ⟨s, s', ⟨hne, Or.inl ⟨c, by simp [hc], h⟩⟩, rfl, rfl⟩))
  · exact oldD (Or.inr (Or.inl ⟨s, s', ⟨hne, Or.inr ht⟩, rfl, rfl⟩))
  · exact oldD (Or.inr (Or.inr ⟨t, ht, hx, hy⟩))

lemma czap_ear {n p a b q : ℕ} {rest T : List (ℕ × ℕ × ℕ)}
    (hI : Inv ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩) {φ : El → ℕ} (h6 : ∀ x, φ x < 6)
    (hN : Nice ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ φ) :
    ∃ ψ : El → ℕ, (∀ x, ψ x < 6) ∧
      Nice ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩ ψ := by
  have h0 := hI.bdC (p, a, b) (by simp)
  have h1 := hI.bdC (a, b, q) (by simp)
  have l0 := hI.lpC (p, a, b) (by simp)
  simp only at h0 h1 l0
  have hab : IsEdge ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s(a, b) :=
    Or.inl ⟨(p, a, b), by simp, rfl⟩
  have hba : IsEdge ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s(b, a) := Sym2.eq_swap ▸ hab
  have d1 : φ (.v a) ≠ φ (.v b) :=
    hN _ _ (Or.inl ⟨a, b, hab, Or.inl ⟨rfl, rfl⟩⟩) (by simp; omega)
  have d2 : φ (.v a) ≠ φ (.e s(a, b)) :=
    hN _ _ (Or.inl ⟨a, b, hab, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) (by simp)
  have d3 : φ (.v b) ≠ φ (.e s(b, a)) :=
    hN _ _ (Or.inl ⟨b, a, hba, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) (by simp)
  rw [Sym2.eq_swap] at d3
  have r1 : s(a, n) ≠ s(n, b) := s_ne (by omega)
  obtain ⟨α, hα, hα'⟩ :=
    avoid (k := 6) [φ (.v a), φ (.v b), φ (.e s(a, b)), φ (.e s(p, a))] (by simp)
  obtain ⟨β, hβ, hβ'⟩ :=
    avoid (k := 6) [φ (.v a), φ (.v b), φ (.e s(a, b)), φ (.e s(b, q)), α] (by simp)
  obtain ⟨γ, hγ, hγ'⟩ := avoid (k := 6) [φ (.v a), φ (.v b), φ (.e s(a, b)), α, β] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hα' hβ' hγ'
  obtain ⟨a1, a2, a3, a4⟩ := hα'
  obtain ⟨b1, b2, b3, b4, b5⟩ := hβ'
  obtain ⟨g1, g2, g3, g4, g5⟩ := hγ'
  have a1' := Ne.symm a1
  have a2' := Ne.symm a2
  have a3' := Ne.symm a3
  have a4' := Ne.symm a4
  have b1' := Ne.symm b1
  have b2' := Ne.symm b2
  have b3' := Ne.symm b3
  have b4' := Ne.symm b4
  have b5' := Ne.symm b5
  have g1' := Ne.symm g1
  have g2' := Ne.symm g2
  have g3' := Ne.symm g3
  have g4' := Ne.symm g4
  have g5' := Ne.symm g5
  have d1' := Ne.symm d1
  have d2' := Ne.symm d2
  have d3' := Ne.symm d3
  obtain ⟨ψ, ean, enb, vn, hrest⟩ := upd_exists φ (.e s(a, n)) (.e s(n, b)) (.v n) α β γ
    (fun h => r1 (El.e.inj h)) (by simp) (by simp)
  have hold : ∀ x, Old n x → ψ x = φ x := by
    intro x hx
    refine hrest x ?_ ?_ ?_
    · rintro rfl; exact absurd (hx n (Sym2.mem_mk_right _ _)) (lt_irrefl _)
    · rintro rfl; exact absurd (hx n (Sym2.mem_mk_left _ _)) (lt_irrefl _)
    · rintro rfl; exact absurd hx (lt_irrefl _)
  refine ⟨ψ, fun x => ?_, ?_⟩
  · by_cases e1 : x = .e s(a, n)
    · rw [e1, ean]; exact hα
    by_cases e2 : x = .e s(n, b)
    · rw [e2, enb]; exact hβ
    by_cases e3 : x = .v n
    · rw [e3, vn]; exact hγ
    rw [hrest x e1 e2 e3]; exact h6 x
  have va : ψ (.v a) = φ (.v a) := hold _ (show a < n by omega)
  have vb : ψ (.v b) = φ (.v b) := hold _ (show b < n by omega)
  have ena : ψ (.e s(n, a)) = α := by rw [Sym2.eq_swap]; exact ean
  have ebn : ψ (.e s(b, n)) = β := by rw [Sym2.eq_swap]; exact enb
  have eab : ψ (.e s(a, b)) = φ (.e s(a, b)) := hold _ (old_e_mk h0.2.1 h0.2.2)
  have epa : ψ (.e s(p, a)) = φ (.e s(p, a)) := hold _ (old_e_mk h0.1 h0.2.1)
  have ebq : ψ (.e s(b, q)) = φ (.e s(b, q)) := hold _ (old_e_mk h1.2.1 h1.2.2)
  have tri : ∀ x ∈ triEls (a, b, n), ∀ y ∈ triEls (a, b, n), x ≠ y → ψ x ≠ ψ y := by
    intro x hx y hy hxy
    rw [mem_triEls] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (simp only [va, vb, vn, eab, ebn, ena]; assumption)
        | exact absurd rfl hxy
  intro x y hD hxy
  have oldD : Dep ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ x y → ψ x ≠ ψ y := fun hD' => by
    obtain ⟨hx, hy⟩ := dep_old hI hD'
    rw [hold x hx, hold y hy]; exact hN x y hD' hxy
  rcases hD with ⟨a', b', hE, hpat⟩ | ⟨s, s', ⟨hne, ⟨c, hc, h⟩ | ⟨t, ht, hs, hs'⟩⟩, rfl, rfl⟩ |
      ⟨t, ht, hx, hy⟩
  · rw [isEdge_ear] at hE
    rcases hE with hE | hE | hE
    · exact oldD (Or.inl ⟨a', b', hE, hpat⟩)
    all_goals
      rw [Sym2.eq_iff] at hE
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hpat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [va, vb, vn, ean, ena, enb, ebn] <;> assumption
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · simp only [inn_mk, out_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [epa, ean] <;> assumption
    · simp only [inn_mk, out_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ean, enb] <;> assumption
    · simp only [inn_mk, out_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [enb, ebq] <;> assumption
    · exact oldD (Or.inr (Or.inl ⟨s, s', ⟨hne, Or.inl ⟨c, by simp [hc], h⟩⟩, rfl, rfl⟩))
  · simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact tri _ (e_mem_triEls hs) _ (e_mem_triEls hs') (by simpa using hne)
    · exact oldD (Or.inr (Or.inl ⟨s, s', ⟨hne, Or.inr ⟨t, ht, hs, hs'⟩⟩, rfl, rfl⟩))
  · simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact tri x hx y hy hxy
    · exact oldD (Or.inr (Or.inr ⟨t, ht, hx, hy⟩))

/-- The coloring of `K₂` used as the base of Czap's Lemma. -/
def baseCol : El → ℕ
  | .v 0 => 0
  | .v _ => 1
  | .e _ => 2

lemma nice_base : Nice ⟨2, [(1, 0, 1), (0, 1, 0)], []⟩ baseCol := by
  intro x y hD hxy
  rcases hD with ⟨a, b, hE, hpat⟩ | ⟨s, s', ⟨hne, ⟨c, hc, h⟩ | ⟨t, ht, -⟩⟩, -, -⟩ | ⟨t, ht, -⟩
  · rw [isEdge_base, Sym2.eq_iff] at hE
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpat with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [baseCol]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp only [inn_mk, out_mk] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd Sym2.eq_swap hne
  · simp at ht
  · simp at ht

/-- Czap's Lemma: a facial total-coloring with colors `0..5`, rainbow on every internal
triangle. -/
theorem czap_lemma {M : OMap} (h : Gen M) : ∃ φ : El → ℕ, (∀ x, φ x < 6) ∧ Nice M φ := by
  induction h with
  | base =>
    refine ⟨baseCol, fun x => ?_, nice_base⟩
    rcases x with (_ | _) | _ <;> simp [baseCol]
  | perm _ hp ih =>
    obtain ⟨φ, h6, hN⟩ := ih
    exact ⟨φ, h6, fun x y hD => hN x y ((dep_perm hp).1 hD)⟩
  | pendant hg ih =>
    obtain ⟨φ, h6, hN⟩ := ih
    exact czap_pendant hg.inv h6 hN
  | ear hg ih =>
    obtain ⟨φ, h6, hN⟩ := ih
    exact czap_ear hg.inv h6 hN

/-! ## Counting colors on the outer face -/

/-- Number of outer elements of color `k`. -/
def cnt (M : OMap) (φ : El → ℕ) (k : ℕ) : ℕ := ((outerEls M).filter fun x => φ x = k).card

/-- A bad color occurs an even, positive number of times on the outer face. -/
def Bad (M : OMap) (φ : El → ℕ) (k : ℕ) : Prop := cnt M φ k ≠ 0 ∧ cnt M φ k % 2 = 0

instance (M : OMap) (φ : El → ℕ) : DecidablePred (Bad M φ) := fun _ => by
  unfold Bad; infer_instance

lemma oddOn_of_noBad {M : OMap} {φ : El → ℕ} (h : ∀ k, ¬ Bad M φ k) : OddOn (outerEls M) φ := by
  intro k
  have := h k
  unfold Bad cnt at this
  by_cases h0 : ((outerEls M).filter fun x => φ x = k).card = 0
  · exact Or.inl h0
  · exact Or.inr (Nat.odd_iff.2 (by omega))

lemma cnt_ge {M : OMap} {φ : El → ℕ} {K k : ℕ} (hK : ∀ x, φ x < K) (hk : K ≤ k) :
    cnt M φ k = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have := hK x
  omega

lemma card_filter_split {F : Finset El} {y : El} (hy : y ∈ F) (ψ : El → ℕ) (k : ℕ) :
    (F.filter fun x => ψ x = k).card =
      ((F.erase y).filter fun x => ψ x = k).card + if ψ y = k then 1 else 0 := by
  conv_lhs => rw [← Finset.insert_erase hy]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma cnt_update_mem {M : OMap} {φ : El → ℕ} {y : El} (hy : y ∈ outerEls M) (d k : ℕ) :
    cnt M (Function.update φ y d) k + (if φ y = k then 1 else 0) =
      cnt M φ k + if d = k then 1 else 0 := by
  unfold cnt
  rw [card_filter_split hy, card_filter_split hy φ, Function.update_self]
  have : ((outerEls M).erase y).filter (fun x => Function.update φ y d x = k) =
      ((outerEls M).erase y).filter (fun x => φ x = k) := by
    refine Finset.filter_congr fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; omega

lemma cnt_update_not_mem {M : OMap} {φ : El → ℕ} {y : El} (hy : y ∉ outerEls M) (d k : ℕ) :
    cnt M (Function.update φ y d) k = cnt M φ k := by
  unfold cnt
  congr 1
  refine Finset.filter_congr fun x hx => ?_
  rw [Function.update_of_ne (by rintro rfl; exact hy hx)]

lemma nice_update {M : OMap} {φ : El → ℕ} (hN : Nice M φ) {y : El} {d : ℕ}
    (hfree : ∀ z, z ≠ y → (Dep M y z ∨ Dep M z y) → φ z ≠ d) :
    Nice M (Function.update φ y d) := by
  intro x z hD hxz
  by_cases hx : x = y
  · subst hx
    rw [Function.update_self, Function.update_of_ne (Ne.symm hxz)]
    exact (hfree z (Ne.symm hxz) (Or.inl hD)).symm
  · by_cases hz : z = y
    · subst hz
      rw [Function.update_of_ne hx, Function.update_self]
      exact hfree x hx (Or.inr hD)
    · rw [Function.update_of_ne hx, Function.update_of_ne hz]
      exact hN x z hD hxz

/-- Step 0 (from the proof of Czap's Theorem 2.4): one fresh color per bad color. -/
theorem step0 {M : OMap} : ∀ (m K : ℕ) (φ : El → ℕ), Nice M φ → (∀ x, φ x < K) →
    ((Finset.range K).filter (Bad M φ)).card ≤ m →
    ∃ ψ : El → ℕ, Nice M ψ ∧ OddOn (outerEls M) ψ ∧ ∀ x, ψ x < K + m := by
  intro m
  induction m with
  | zero =>
    intro K φ hN hK hB
    refine ⟨φ, hN, oddOn_of_noBad fun k hk => ?_, fun x => by simpa using hK x⟩
    by_cases hkK : k < K
    · have hm : k ∈ (Finset.range K).filter (Bad M φ) := by simp [hkK, hk]
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hB)] at hm
      simp at hm
    · exact hk.1 (cnt_ge hK (by omega))
  | succ m ih =>
    intro K φ hN hK hB
    by_cases hex : ∃ k < K, Bad M φ k
    · obtain ⟨k, hkK, hk⟩ := hex
      have hne : ((outerEls M).filter fun x => φ x = k).Nonempty :=
        Finset.card_pos.1 (Nat.pos_of_ne_zero hk.1)
      obtain ⟨y, hy⟩ := hne
      rw [Finset.mem_filter] at hy
      have hN' := nice_update (y := y) (d := K) hN fun z _ _ => by have := hK z; omega
      have hK' : ∀ x, Function.update φ y K x < K + 1 := by
        intro x
        by_cases hx : x = y
        · subst hx; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hx]; have := hK x; omega
      have hsub : (Finset.range (K + 1)).filter (Bad M (Function.update φ y K)) ⊆
          ((Finset.range K).filter (Bad M φ)).erase k := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨hjK, hb⟩ := hj
        have e := cnt_update_mem (φ := φ) hy.1 K j
        rw [hy.2] at e
        unfold Bad at hb hk
        by_cases hjk : j = K
        · exfalso
          subst hjk
          have := cnt_ge (M := M) hK (le_refl j)
          rw [if_neg (by omega), if_pos rfl] at e
          omega
        · by_cases hj2 : j = k
          · exfalso; subst hj2; rw [if_pos rfl, if_neg (by omega)] at e; omega
          · rw [if_neg (Ne.symm hj2), if_neg (Ne.symm hjk)] at e
            refine Finset.mem_erase.2 ⟨hj2, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
            unfold Bad
            constructor <;> omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp [hkK, hk])] at hcard
      obtain ⟨ψ, h1, h2, h3⟩ := ih (K + 1) _ hN' hK' (by omega)
      exact ⟨ψ, h1, h2, fun x => by have := h3 x; omega⟩
    · refine ⟨φ, hN, oddOn_of_noBad fun k hk => ?_, fun x => by have := hK x; omega⟩
      by_cases hkK : k < K
      · exact hex ⟨k, hkK, hk⟩
      · exact hk.1 (cnt_ge hK (by omega))

/-! ## From nice colorings to odd facial total-colorings -/

lemma isEdge_ne {M : OMap} (hI : Inv M) {a b : ℕ} (h : IsEdge M s(a, b)) : a ≠ b := by
  rintro rfl
  rcases h with ⟨⟨p, c, q⟩, hc, he⟩ | ⟨⟨x, y, z⟩, ht, hs⟩
  · have := hI.lpC _ hc
    simp only [out_mk, Sym2.eq_iff] at he this
    omega
  · have := hI.lpT _ ht
    simp only at this
    rw [mem_triEdges] at hs
    simp only [Sym2.eq_iff] at hs
    omega

lemma isOddFacial_of_nice {M : OMap} (hI : Inv M) {φ : El → ℕ} (hN : Nice M φ)
    (hO : OddOn (outerEls M) φ) : IsOddFacial M φ where
  adj a b h := hN _ _ (Or.inl ⟨a, b, h, Or.inl ⟨rfl, rfl⟩⟩) (by simpa using isEdge_ne hI h)
  inc a b h := hN _ _ (Or.inl ⟨a, b, h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) (by simp)
  fac s s' h := hN _ _ (Or.inr (Or.inl ⟨s, s', h, rfl, rfl⟩)) (by simpa using h.1)
  outer := hO
  inner t ht k := by
    have : ((triEls t).filter fun x => φ x = k).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      by_contra hxy
      exact hN x y (Or.inr (Or.inr ⟨t, ht, hx.1, hy.1⟩)) hxy (hx.2.trans hy.2.symm)
    interval_cases h : ((triEls t).filter fun x => φ x = k).card
    · exact Or.inl rfl
    · exact Or.inr odd_one

lemma oddOn_comp {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {F : Finset El} {φ : El → α} :
    OddOn F (f ∘ φ) ↔ OddOn F φ := by
  constructor
  · intro h k
    have e : (F.filter fun x => (f ∘ φ) x = f k) = F.filter fun x => φ x = k := by
      refine Finset.filter_congr fun x _ => ?_
      exact hf.eq_iff
    rw [← e]; exact h (f k)
  · intro h k'
    by_cases hk : ∃ k, f k = k'
    · obtain ⟨k, rfl⟩ := hk
      have e : (F.filter fun x => (f ∘ φ) x = f k) = F.filter fun x => φ x = k := by
        refine Finset.filter_congr fun x _ => ?_
        exact hf.eq_iff
      rw [e]; exact h k
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ hx => hk ⟨φ x, hx⟩

lemma isOddFacial_comp {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {M : OMap} {φ : El → α} :
    IsOddFacial M (f ∘ φ) ↔ IsOddFacial M φ := by
  constructor
  · intro h
    exact ⟨fun a b e he => h.adj a b e (congrArg f he), fun a b e he => h.inc a b e (congrArg f he),
      fun s s' e he => h.fac s s' e (congrArg f he), (oddOn_comp hf).1 h.outer,
      fun t ht => (oddOn_comp hf).1 (h.inner t ht)⟩
  · intro h
    exact ⟨fun a b e he => h.adj a b e (hf he), fun a b e he => h.inc a b e (hf he),
      fun s s' e he => h.fac s s' e (hf he), (oddOn_comp hf).2 h.outer,
      fun t ht => (oddOn_comp hf).2 (h.inner t ht)⟩

lemma exists_fin_of_nice {M : OMap} (hI : Inv M) {ψ : El → ℕ} {k : ℕ} (hN : Nice M ψ)
    (hO : OddOn (outerEls M) ψ) (hk : ∀ x, ψ x < k) : ∃ φ : El → Fin k, IsOddFacial M φ := by
  refine ⟨fun x => ⟨ψ x, hk x⟩, ?_⟩
  rw [← isOddFacial_comp (f := Fin.val) Fin.val_injective]
  exact isOddFacial_of_nice hI hN hO

/-! ## Ends: pendant vertices and ears -/

/-- `z` is a pendant vertex with neighbor `u`. -/
def IsPendant (M : OMap) (z u : ℕ) : Prop :=
  IsEdge M s(z, u) ∧ (∀ s, IsEdge M s → z ∈ s → s = s(z, u)) ∧ ∀ t ∈ M.T, z ∉ triSet t

/-- `z` is an ear vertex: its only edges are `z z₁`, `z z₂`, and its only face other than the
outer face is the triangle `z z₁ z₂`. -/
def IsEar (M : OMap) (z z₁ z₂ : ℕ) : Prop :=
  z ≠ z₁ ∧ z ≠ z₂ ∧ z₁ ≠ z₂ ∧ (∃ t ∈ M.T, triSet t = {z, z₁, z₂}) ∧
    (∀ s, IsEdge M s → z ∈ s → s = s(z, z₁) ∨ s = s(z, z₂)) ∧
    ∀ t ∈ M.T, z ∈ triSet t → triSet t = {z, z₁, z₂}

def IsEnd (M : OMap) (z : ℕ) : Prop := (∃ u, IsPendant M z u) ∨ ∃ z₁ z₂, IsEar M z z₁ z₂

/-- `K₂`, a triangle, or two non-adjacent ends. -/
def Ends (M : OMap) : Prop :=
  (M.n = 2 ∧ M.T = []) ∨
    (M.n = 3 ∧ ∃ a b c, M.T = [(a, b, c)] ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      ∀ s, IsEdge M s ↔ s ∈ triEdges (a, b, c)) ∨
    ∃ z w, z ≠ w ∧ IsEnd M z ∧ IsEnd M w ∧ ¬ IsEdge M s(z, w)

lemma isEnd_congr {M M' : OMap} (hT : M'.T = M.T) (hE : ∀ s, IsEdge M' s ↔ IsEdge M s)
    {z : ℕ} : IsEnd M' z ↔ IsEnd M z := by
  simp only [IsEnd, IsPendant, IsEar, hE, hT]

lemma ends_congr {M M' : OMap} (hn : M'.n = M.n) (hT : M'.T = M.T)
    (hE : ∀ s, IsEdge M' s ↔ IsEdge M s) (h : Ends M) : Ends M' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, a, b, c, h2, h3, h4, h5, h6⟩ | ⟨z, w, h1, h2, h3, h4⟩
  · exact Or.inl ⟨hn.trans h1, hT.trans h2⟩
  · exact Or.inr (Or.inl ⟨hn.trans h1, a, b, c, hT.trans h2, h3, h4, h5,
      fun s => (hE s).trans (h6 s)⟩)
  · exact Or.inr (Or.inr ⟨z, w, h1, (isEnd_congr hT hE).2 h2, (isEnd_congr hT hE).2 h3,
      fun h => h4 ((hE _).1 h)⟩)

lemma keep_end {M M' : OMap} {z : ℕ} (hE : ∀ s, IsEdge M s → IsEdge M' s)
    (hE' : ∀ s, IsEdge M' s → z ∈ s → IsEdge M s) (hT : ∀ t ∈ M.T, t ∈ M'.T)
    (hT' : ∀ t ∈ M'.T, z ∈ triSet t → t ∈ M.T) (h : IsEnd M z) : IsEnd M' z := by
  rcases h with ⟨u, h1, h2, h3⟩ | ⟨z₁, z₂, h1, h2, h3, ⟨t, ht, ht'⟩, h5, h6⟩
  · exact Or.inl ⟨u, hE _ h1, fun s hs hz => h2 s (hE' s hs hz) hz,
      fun t ht hz => h3 t (hT' t ht hz) hz⟩
  · exact Or.inr ⟨z₁, z₂, h1, h2, h3, ⟨t, hT t ht, ht'⟩, fun s hs hz => h5 s (hE' s hs hz) hz,
      fun t ht hz => h6 t (hT' t ht hz) hz⟩

lemma triSet_mem {t : ℕ × ℕ × ℕ} {s : Sym2 ℕ} (hs : s ∈ triEdges t) {a : ℕ} (ha : a ∈ s) :
    a ∈ triSet t := by
  obtain ⟨x, y, z⟩ := t
  rw [mem_triEdges] at hs
  rw [mem_triSet]
  rcases hs with rfl | rfl | rfl <;> rw [Sym2.mem_iff] at ha <;> omega

lemma pair_mem_triEdges {t : ℕ × ℕ × ℕ} {a b : ℕ} (ha : a ∈ triSet t) (hb : b ∈ triSet t)
    (hab : a ≠ b) : s(a, b) ∈ triEdges t := by
  obtain ⟨x, y, z⟩ := t
  rw [mem_triSet] at ha hb
  rw [mem_triEdges]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hab
      | (left; rfl)
      | (right; left; rfl)
      | (right; right; rfl)
      | (left; exact Sym2.eq_swap)
      | (right; left; exact Sym2.eq_swap)
      | (right; right; exact Sym2.eq_swap)

lemma end_lt {M : OMap} (hI : Inv M) {z : ℕ} (h : IsEnd M z) : z < M.n := by
  rcases h with ⟨u, h1, -⟩ | ⟨z₁, z₂, h1, -, -, ⟨t, ht, ht'⟩, -⟩
  · exact isEdge_lt hI h1 z (Sym2.mem_mk_left _ _)
  · have hz : z ∈ triSet t := by rw [ht']; simp
    have hz1 : z₁ ∈ triSet t := by rw [ht']; simp
    exact isEdge_lt hI (Or.inr ⟨t, ht, pair_mem_triEdges hz hz1 h1⟩) z (Sym2.mem_mk_left _ _)

lemma tri_ear {M : OMap} {a b c : ℕ} (hT : M.T = [(a, b, c)]) (h1 : a ≠ b) (h2 : b ≠ c)
    (h3 : c ≠ a) (hE : ∀ s, IsEdge M s ↔ s ∈ triEdges (a, b, c)) : IsEar M a b c := by
  refine ⟨h1, h3.symm, h2, ⟨(a, b, c), by simp [hT], rfl⟩, fun s hs hz => ?_, fun t ht _ => ?_⟩
  · rw [hE, mem_triEdges] at hs
    rcases hs with rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [Sym2.mem_iff] at hz; omega
    · exact Or.inr Sym2.eq_swap
  · rw [hT, List.mem_singleton] at ht
    subst ht; rfl

lemma triEdges_rot {a b c : ℕ} {s : Sym2 ℕ} : s ∈ triEdges (a, b, c) ↔ s ∈ triEdges (b, c, a) := by
  simp only [mem_triEdges]; tauto

lemma triSet_rot {a b c : ℕ} : ({a, b, c} : Finset ℕ) = {b, c, a} := by
  ext x; simp; tauto

/-- In a triangle, every vertex is an ear. -/
lemma tri_ears {M : OMap} {a b c : ℕ} (hT : M.T = [(a, b, c)]) (h1 : a ≠ b) (h2 : b ≠ c)
    (h3 : c ≠ a) (hE : ∀ s, IsEdge M s ↔ s ∈ triEdges (a, b, c)) {z : ℕ}
    (hz : z = a ∨ z = b ∨ z = c) : ∃ z₁ z₂, IsEar M z z₁ z₂ ∧ z ≠ z₁ ∧ z ≠ z₂ ∧
      ({z, z₁, z₂} : Finset ℕ) = {a, b, c} := by
  have e1 := tri_ear hT h1 h2 h3 hE
  rcases hz with rfl | rfl | rfl
  · exact ⟨b, c, e1, h1, h3.symm, rfl⟩
  · refine ⟨c, a, ?_, h2, h1.symm, triSet_rot.symm⟩
    obtain ⟨-, -, -, -, h5, h6⟩ := e1
    refine ⟨h2, h1.symm, h3, ⟨(a, z, c), by simp [hT], triSet_rot⟩, fun s hs hb => ?_,
      fun t ht _ => ?_⟩
    · rw [hE, mem_triEdges] at hs
      rcases hs with rfl | rfl | rfl
      · exact Or.inr Sym2.eq_swap
      · exact Or.inl rfl
      · rw [Sym2.mem_iff] at hb; omega
    · rw [hT, List.mem_singleton] at ht
      subst ht; exact triSet_rot
  · refine ⟨a, b, ?_, h3, h2.symm, (triSet_rot.trans triSet_rot).symm⟩
    refine ⟨h3, h2.symm, h1, ⟨(a, b, z), by simp [hT], triSet_rot.trans triSet_rot⟩,
      fun s hs hc => ?_, fun t ht _ => ?_⟩
    · rw [hE, mem_triEdges] at hs
      rcases hs with rfl | rfl | rfl
      · rw [Sym2.mem_iff] at hc; omega
      · exact Or.inr Sym2.eq_swap
      · exact Or.inl rfl
    · rw [hT, List.mem_singleton] at ht
      subst ht; exact triSet_rot.trans triSet_rot

lemma edges_card_one {M : OMap} (hI : Inv M) (hn : M.n = 2) (hT : M.T = []) {s₀ : Sym2 ℕ}
    (h0 : IsEdge M s₀) {s : Sym2 ℕ} (hs : IsEdge M s) : s = s₀ := by
  have hc := hI.card
  rw [hn, hT, List.length_nil] at hc
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (by omega : (edges M).card = 1)
  have a := mem_edges.2 h0
  have b := mem_edges.2 hs
  rw [he, Finset.mem_singleton] at a b
  rw [a, b]

lemma gen_ends {M : OMap} (h : Gen M) : Ends M := by
  induction h with
  | base => exact Or.inl ⟨rfl, rfl⟩
  | @perm n C C' T _ hp ih =>
    exact ends_congr (M := ⟨n, C, T⟩) rfl rfl (fun s => isEdge_perm hp) ih
  | @pendant n p u q rest T hg ih =>
    have hI := hg.inv
    have h0 := hI.bdC (p, u, q) (by simp)
    have l0 := hI.lpC (p, u, q) (by simp)
    simp only at h0 l0
    have hfresh : ∀ s, IsEdge ⟨n, (p, u, q) :: rest, T⟩ s → n ∉ s := fun s hs hn =>
      absurd (isEdge_lt hI hs n hn) (lt_irrefl _)
    have new : IsEnd ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩ n := by
      refine Or.inl ⟨u, isEdge_pendant.2 (Or.inr Sym2.eq_swap), fun s hs hn => ?_,
        fun t ht hn => ?_⟩
      · rcases isEdge_pendant.1 hs with hs | rfl
        · exact absurd hn (hfresh s hs)
        · exact Sym2.eq_swap
      · have := hI.bdT t ht
        obtain ⟨x, y, z⟩ := t
        simp only [mem_triSet] at hn this
        omega
    have keep : ∀ z, z ≠ u → z < n →
        IsEnd ⟨n, (p, u, q) :: rest, T⟩ z →
          IsEnd ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩ z ∧
          ¬ IsEdge ⟨n + 1, (p, u, n) :: (u, n, u) :: (n, u, q) :: rest, T⟩ s(n, z) := by
      intro z hzu hzn hz
      refine ⟨keep_end (fun s hs => isEdge_pendant.2 (Or.inl hs)) (fun s hs hz => ?_)
        (fun t ht => ht) (fun t ht _ => ht) hz, fun hs => ?_⟩
      · rcases isEdge_pendant.1 hs with hs | rfl
        · exact hs
        · rw [Sym2.mem_iff] at hz; omega
      · rcases isEdge_pendant.1 hs with hs | hs
        · exact hfresh _ hs (Sym2.mem_mk_left _ _)
        · rw [Sym2.eq_iff] at hs; omega
    rcases ih with ⟨hn, hT⟩ | ⟨hn, a, b, c, hT, h1, h2, h3, hE⟩ | ⟨z, w, hzw, hz, hw, -⟩
    · -- `K₂`: the other vertex `q` is pendant
      have huq : IsEdge ⟨n, (p, u, q) :: rest, T⟩ s(u, q) := Or.inl ⟨(p, u, q), by simp, rfl⟩
      have hq : IsEnd ⟨n, (p, u, q) :: rest, T⟩ q := by
        refine Or.inl ⟨u, Sym2.eq_swap ▸ huq, fun s hs _ => ?_, fun t ht => ?_⟩
        · rw [edges_card_one hI hn hT huq hs]; exact Sym2.eq_swap
        · simp only at hT; rw [hT] at ht; simp at ht
      obtain ⟨k1, k2⟩ := keep q (Ne.symm l0.2) h0.2.2 hq
      exact Or.inr (Or.inr ⟨n, q, by omega, new, k1, k2⟩)
    · -- a triangle: a vertex other than `u` is an ear
      have hz : ∃ z, (z = a ∨ z = b ∨ z = c) ∧ z ≠ u := by
        by_cases ha : a = u
        · exact ⟨b, by simp, by omega⟩
        · exact ⟨a, by simp, ha⟩
      obtain ⟨z, hz, hzu⟩ := hz
      obtain ⟨z₁, z₂, hear, -⟩ := tri_ears hT h1 h2 h3 hE hz
      have hzn : z < n := end_lt hI (Or.inr ⟨z₁, z₂, hear⟩)
      obtain ⟨k1, k2⟩ := keep z hzu hzn (Or.inr ⟨z₁, z₂, hear⟩)
      exact Or.inr (Or.inr ⟨n, z, by omega, new, k1, k2⟩)
    · have hz' : z < n := end_lt hI hz
      have hw' : w < n := end_lt hI hw
      by_cases hzu : z = u
      · obtain ⟨k1, k2⟩ := keep w (by omega) hw' hw
        exact Or.inr (Or.inr ⟨n, w, by omega, new, k1, k2⟩)
      · obtain ⟨k1, k2⟩ := keep z hzu hz' hz
        exact Or.inr (Or.inr ⟨n, z, by omega, new, k1, k2⟩)
  | @ear n p a b q rest T hg ih =>
    have hI := hg.inv
    have h0 := hI.bdC (p, a, b) (by simp)
    have h1 := hI.bdC (a, b, q) (by simp)
    have l0 := hI.lpC (p, a, b) (by simp)
    simp only at h0 h1 l0
    have hfresh : ∀ s, IsEdge ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s → n ∉ s :=
      fun s hs hn => absurd (isEdge_lt hI hs n hn) (lt_irrefl _)
    have hab : IsEdge ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ s(a, b) :=
      Or.inl ⟨(p, a, b), by simp, rfl⟩
    have new : IsEnd ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩ n := by
      refine Or.inr ⟨a, b, by omega, by omega, l0.2, ⟨(a, b, n), by simp, ?_⟩,
        fun s hs hn => ?_, fun t ht hn => ?_⟩
      · ext x; simp [triSet]; tauto
      · rcases isEdge_ear.1 hs with hs | rfl | rfl
        · exact absurd hn (hfresh s hs)
        · exact Or.inl Sym2.eq_swap
        · exact Or.inr rfl
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · ext x; simp [triSet]; tauto
        · have := hI.bdT t ht
          obtain ⟨x, y, z⟩ := t
          simp only [mem_triSet] at hn this
          omega
    have keep : ∀ z, z ≠ a → z ≠ b → z < n →
        IsEnd ⟨n, (p, a, b) :: (a, b, q) :: rest, T⟩ z →
          IsEnd ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩ z ∧
          ¬ IsEdge ⟨n + 1, (p, a, n) :: (a, n, b) :: (n, b, q) :: rest, (a, b, n) :: T⟩
            s(n, z) := by
      intro z hza hzb hzn hz
      refine ⟨keep_end (fun s hs => isEdge_ear.2 (Or.inl hs)) (fun s hs hz => ?_)
        (fun t ht => List.mem_cons_of_mem _ ht) (fun t ht hz => ?_) hz, fun hs => ?_⟩
      · rcases isEdge_ear.1 hs with hs | rfl | rfl
        · exact hs
        · rw [Sym2.mem_iff] at hz; omega
        · rw [Sym2.mem_iff] at hz; omega
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · simp only [mem_triSet] at hz; omega
        · exact ht
      · rcases isEdge_ear.1 hs with hs | hs | hs
        · exact hfresh _ hs (Sym2.mem_mk_left _ _)
        · rw [Sym2.eq_iff] at hs; omega
        · rw [Sym2.eq_iff] at hs; omega
    rcases ih with ⟨hn, hT⟩ | ⟨hn, x, y, z, hT, e1, e2, e3, hE⟩ | ⟨z, w, hzw, hz, hw, hnzw⟩
    · -- `K₂` becomes a triangle
      simp only at hn hT
      subst hT
      refine Or.inr (Or.inl ⟨by simp only; omega, a, b, n, rfl, l0.2, by omega, by omega,
        fun s => ?_⟩)
      rw [isEdge_ear, mem_triEdges]
      constructor
      · rintro (hs | rfl | rfl)
        · exact Or.inl (edges_card_one hI hn rfl hab hs)
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inr (Or.inl Sym2.eq_swap)
      · rintro (rfl | rfl | rfl)
        · exact Or.inl hab
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inr (Or.inl Sym2.eq_swap)
    · -- a triangle: the vertex opposite the dart `a b` is an ear
      have hs := (hE _).1 hab
      rw [mem_triEdges, Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff] at hs
      have hz : ∃ v, (v = x ∨ v = y ∨ v = z) ∧ v ≠ a ∧ v ≠ b := by
        rcases hs with h | h | h
        · exact ⟨z, by simp, by omega, by omega⟩
        · exact ⟨x, by simp, by omega, by omega⟩
        · exact ⟨y, by simp, by omega, by omega⟩
      obtain ⟨v, hv, hva, hvb⟩ := hz
      obtain ⟨v₁, v₂, hear, -⟩ := tri_ears hT e1 e2 e3 hE hv
      have hvn : v < n := end_lt hI (Or.inr ⟨v₁, v₂, hear⟩)
      obtain ⟨k1, k2⟩ := keep v hva hvb hvn (Or.inr ⟨v₁, v₂, hear⟩)
      exact Or.inr (Or.inr ⟨n, v, by omega, new, k1, k2⟩)
    · have hz' : z < n := end_lt hI hz
      have hw' : w < n := end_lt hI hw
      by_cases hz2 : z ≠ a ∧ z ≠ b
      · obtain ⟨k1, k2⟩ := keep z hz2.1 hz2.2 hz' hz
        exact Or.inr (Or.inr ⟨n, z, by omega, new, k1, k2⟩)
      · by_cases hw2 : w ≠ a ∧ w ≠ b
        · obtain ⟨k1, k2⟩ := keep w hw2.1 hw2.2 hw' hw
          exact Or.inr (Or.inr ⟨n, w, by omega, new, k1, k2⟩)
        · exfalso
          apply hnzw
          have : s(z, w) = s(a, b) := by
            rw [Sym2.eq_iff]; omega
          rw [this]; exact hab

/-! ## Triangles as vertex sets -/

/-- Elements of the triangle with vertex set `S`. -/
def InS (S : Finset ℕ) (x : El) : Prop :=
  (∃ a ∈ S, x = .v a) ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ x = .e s(a, b)

lemma mem_triEls_iff {t : ℕ × ℕ × ℕ} (hd : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
    {x : El} : x ∈ triEls t ↔ InS (triSet t) x := by
  obtain ⟨a, b, c⟩ := t
  simp only at hd
  constructor
  · intro hx
    rw [mem_triEls] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨a, by simp [triSet], rfl⟩
    · exact Or.inl ⟨b, by simp [triSet], rfl⟩
    · exact Or.inl ⟨c, by simp [triSet], rfl⟩
    · exact Or.inr ⟨a, by simp [triSet], b, by simp [triSet], hd.1, rfl⟩
    · exact Or.inr ⟨b, by simp [triSet], c, by simp [triSet], hd.2.1, rfl⟩
    · exact Or.inr ⟨c, by simp [triSet], a, by simp [triSet], hd.2.2, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hxy, rfl⟩)
    · rw [mem_triSet] at hx
      rw [mem_triEls]
      rcases hx with rfl | rfl | rfl <;> simp
    · exact e_mem_triEls (pair_mem_triEdges hx hy hxy)

lemma inS_v {S : Finset ℕ} {a : ℕ} : InS S (.v a) ↔ a ∈ S := by
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨x, -, y, -, -, h⟩)
    · cases h; exact hx
    · cases h
  · intro h; exact Or.inl ⟨a, h, rfl⟩

lemma inS_e {S : Finset ℕ} {a b : ℕ} (h : InS S (.e s(a, b))) : a ∈ S ∧ b ∈ S := by
  rcases h with ⟨x, -, h⟩ | ⟨x, hx, y, hy, -, h⟩
  · cases h
  · simp only [El.e.injEq, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hy, hx⟩

lemma tri_distinct {M : OMap} (hI : Inv M) {t : ℕ × ℕ × ℕ} (ht : t ∈ M.T) :
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := hI.lpT t ht

lemma v_mem_outer {M : OMap} (hI : Inv M) {a : ℕ} (ha : a < M.n) : El.v a ∈ outerEls M := by
  obtain ⟨c, hc, rfl⟩ := hI.cover a ha
  exact mem_outerEls.2 ⟨c, hc, Or.inl rfl⟩

lemma length_two_of_mem {α : Type*} [DecidableEq α] {l : List α} {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  have h1 : ({a, b} : Finset α) ⊆ l.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa
  have h2 := Finset.card_le_card h1
  rw [Finset.card_pair hab] at h2
  exact h2.trans (List.toFinset_card_le l)

lemma tc_le_one {M : OMap} (hI : Inv M) {s : Sym2 ℕ} {S : Finset ℕ}
    (h : ∀ t ∈ M.T, s ∈ triEdges t → triSet t = S) : Tc M s ≤ 1 := by
  unfold Tc
  rw [List.countP_eq_length_filter]
  have hnd : ((M.T.filter fun t => s ∈ triEdges t).map triSet).Nodup :=
    hI.nodup.sublist ((List.filter_sublist).map _)
  have hall : ∀ x ∈ (M.T.filter fun t => s ∈ triEdges t).map triSet, x = S := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_filter] at ht
    exact h t ht.1 (by simpa using ht.2)
  rw [← List.length_map (f := triSet)]
  rw [List.eq_replicate_iff.2 ⟨rfl, hall⟩] at hnd
  by_contra hlt
  rw [List.nodup_replicate] at hnd
  omega

lemma tc_ge_two {M : OMap} {s : Sym2 ℕ} {t₁ t₂ : ℕ × ℕ × ℕ} (h₁ : t₁ ∈ M.T) (h₂ : t₂ ∈ M.T)
    (hs₁ : s ∈ triEdges t₁) (hs₂ : s ∈ triEdges t₂) (hne : triSet t₁ ≠ triSet t₂) :
    2 ≤ Tc M s := by
  unfold Tc
  rw [List.countP_eq_length_filter]
  exact length_two_of_mem (List.mem_filter.2 ⟨h₁, by simpa using hs₁⟩)
    (List.mem_filter.2 ⟨h₂, by simpa using hs₂⟩) (fun h => hne (by rw [h]))

lemma not_outer_of_tc {M : OMap} (hI : Inv M) {s : Sym2 ℕ} (hs : IsEdge M s)
    (h : 2 ≤ Tc M s) : El.e s ∉ outerEls M := by
  rw [mem_outer_e]
  have := hI.two s hs
  omega

lemma outer_of_tc {M : OMap} (hI : Inv M) {s : Sym2 ℕ} (hs : IsEdge M s) (h : Tc M s ≤ 1) :
    El.e s ∈ outerEls M := by
  rw [mem_outer_e]
  have := hI.two s hs
  omega

/-! ## Ears -/

section EarFacts

variable {M : OMap} (hI : Inv M) {z z₁ z₂ : ℕ} (hz : IsEar M z z₁ z₂)
include hI hz

lemma ear_tri : ∃ t ∈ M.T, triSet t = {z, z₁, z₂} ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
  obtain ⟨t, ht, ht'⟩ := hz.2.2.2.1
  exact ⟨t, ht, ht', tri_distinct hI ht⟩

lemma ear_dep_of_inS {x y : El} (hx : InS {z, z₁, z₂} x) (hy : InS {z, z₁, z₂} y)
    (_hxy : x ≠ y) : Dep M x y := by
  obtain ⟨t, ht, hS, hd⟩ := ear_tri hI hz
  refine Or.inr (Or.inr ⟨t, ht, ?_, ?_⟩) <;> rw [mem_triEls_iff hd, hS] <;> assumption

lemma ear_edge {a b : ℕ} (ha : a ∈ ({z, z₁, z₂} : Finset ℕ)) (hb : b ∈ ({z, z₁, z₂} : Finset ℕ))
    (hab : a ≠ b) : IsEdge M s(a, b) := by
  obtain ⟨t, ht, hS, -⟩ := ear_tri hI hz
  exact Or.inr ⟨t, ht, pair_mem_triEdges (hS ▸ ha) (hS ▸ hb) hab⟩

lemma ear_inS_of_dep {y : El} (h : Dep M (.v z) y ∨ Dep M y (.v z)) : InS {z, z₁, z₂} y := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := hz
  have hS1 : z₁ ∈ ({z, z₁, z₂} : Finset ℕ) := by simp
  have hS2 : z₂ ∈ ({z, z₁, z₂} : Finset ℕ) := by simp
  have hS0 : z ∈ ({z, z₁, z₂} : Finset ℕ) := by simp
  have edge : ∀ b, IsEdge M s(z, b) → InS {z, z₁, z₂} (.v b) ∧ InS {z, z₁, z₂} (.e s(z, b)) := by
    intro b hb
    rcases h5 _ hb (Sym2.mem_mk_left _ _) with e | e <;> rw [Sym2.eq_iff] at e
    · have : b = z₁ := by omega
      subst this; exact ⟨Or.inl ⟨_, hS1, rfl⟩, Or.inr ⟨z, hS0, b, hS1, h1, rfl⟩⟩
    · have : b = z₂ := by omega
      subst this; exact ⟨Or.inl ⟨_, hS2, rfl⟩, Or.inr ⟨z, hS0, b, hS2, h2, rfl⟩⟩
  have tri : ∀ t ∈ M.T, El.v z ∈ triEls t → y ∈ triEls t → InS {z, z₁, z₂} y := by
    intro t ht hzt hyt
    rw [mem_triEls_iff (tri_distinct hI ht)] at hzt hyt
    rw [← h6 t ht (inS_v.1 hzt)]; exact hyt
  rcases h with (⟨a, b, hE, hp⟩ | ⟨s, s', -, h, -⟩ | ⟨t, ht, hx, hy⟩) |
      (⟨a, b, hE, hp⟩ | ⟨s, s', -, -, h⟩ | ⟨t, ht, hx, hy⟩)
  · rcases hp with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, -⟩
    · cases h; exact (edge b hE).1
    · cases h; exact (edge b hE).2
    · cases h
  · cases h
  · exact tri t ht hx hy
  · rcases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · cases h; exact (edge a (Sym2.eq_swap ▸ hE)).1
    · cases h
    · cases h; exact (edge b hE).2
  · cases h
  · exact tri t ht hy hx

end EarFacts

/-! ## The three recolorings -/

lemma bad_card_le {M : OMap} {φ : El → ℕ} {K : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range K)
    (h : ∀ c ∈ S, ¬ Bad M φ c) : ((Finset.range K).filter (Bad M φ)).card ≤ K - S.card := by
  have h1 : (Finset.range K).filter (Bad M φ) ⊆ Finset.range K \ S := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_sdiff]
    exact ⟨hc.1, fun hcS => h c hcS hc.2⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_sdiff_of_subset hS, Finset.card_range] at h2
  exact h2

lemma update_lt {φ : El → ℕ} {K : ℕ} (h : ∀ x, φ x < K) (y : El) {d : ℕ} (hd : d < K) :
    ∀ x, Function.update φ y d x < K := by
  intro x
  by_cases hx : x = y
  · subst hx; rw [Function.update_self]; exact hd
  · rw [Function.update_of_ne hx]; exact h x

lemma dep_pendant_v {M : OMap} {z u : ℕ} (hp : IsPendant M z u) {y : El}
    (h : Dep M (.v z) y ∨ Dep M y (.v z)) : y = .v z ∨ y = .v u ∨ y = .e s(z, u) := by
  obtain ⟨-, h2, h3⟩ := hp
  have edge : ∀ b, IsEdge M s(z, b) → s(z, b) = s(z, u) := fun b hb =>
    h2 _ hb (Sym2.mem_mk_left _ _)
  have notri : ∀ t ∈ M.T, El.v z ∉ triEls t := by
    rintro ⟨a, b, c⟩ ht hz
    apply h3 _ ht
    rw [mem_triEls] at hz
    rw [mem_triSet]
    rcases hz with h | h | h | h | h | h <;> cases h <;> simp
  rcases h with (⟨a, b, hE, hp⟩ | ⟨s, s', -, h, -⟩ | ⟨t, ht, hx, -⟩) |
      (⟨a, b, hE, hp⟩ | ⟨s, s', -, -, h⟩ | ⟨t, ht, -, hx⟩)
  · rcases hp with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, -⟩
    · cases h
      have := edge b hE
      rw [Sym2.eq_iff] at this
      rcases this with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · cases h; rw [edge b hE]; exact Or.inr (Or.inr rfl)
    · cases h
  · cases h
  · exact absurd hx (notri t ht)
  · rcases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · cases h
      have := edge a (Sym2.eq_swap ▸ hE)
      rw [Sym2.eq_iff] at this
      rcases this with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · cases h
    · cases h; rw [edge b hE]; exact Or.inr (Or.inr rfl)
  · cases h
  · exact absurd hx (notri t ht)

/-- Six bad colors and a pendant vertex: move the pendant vertex to a free color. -/
lemma trick_pendant {M : OMap} (hI : Inv M) {φ : El → ℕ} (h6 : ∀ x, φ x < 6) (hN : Nice M φ)
    (hB : ∀ k < 6, Bad M φ k) {z u : ℕ} (hp : IsPendant M z u) :
    ∃ ψ : El → ℕ, Nice M ψ ∧ OddOn (outerEls M) ψ ∧ ∀ x, ψ x < 11 := by
  obtain ⟨β, hβ, hβ'⟩ := avoid (k := 6) [φ (.v z), φ (.v u), φ (.e s(z, u))] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hβ'
  have hzO : El.v z ∈ outerEls M :=
    v_mem_outer hI (isEdge_lt hI hp.1 z (Sym2.mem_mk_left _ _))
  have hN' : Nice M (Function.update φ (.v z) β) := nice_update hN fun y hy hD => by
    rcases dep_pendant_v hp hD with rfl | rfl | rfl
    · exact absurd rfl hy
    · exact fun h => hβ'.2.1 h.symm
    · exact fun h => hβ'.2.2 h.symm
  have hc : ((Finset.range 6).filter (Bad M (Function.update φ (.v z) β))).card ≤ 4 := by
    have h1 := h6 (.v z)
    have := bad_card_le (K := 6) (M := M) (φ := Function.update φ (.v z) β) {φ (.v z), β}
      (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rw [Finset.mem_range]; omega)
      (by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        have e := cnt_update_mem (φ := φ) hzO β c
        have hb := hB c (by omega)
        unfold Bad at hb ⊢
        rcases hc with rfl | rfl
        · rw [if_pos rfl, if_neg hβ'.1] at e; omega
        · rw [if_neg (fun h => hβ'.1 h.symm), if_pos rfl] at e; omega)
    rw [Finset.card_pair (fun h => hβ'.1 h.symm)] at this
    omega
  obtain ⟨ψ, h1, h2, h3⟩ := step0 4 6 _ hN' (update_lt h6 _ hβ) hc
  exact ⟨ψ, h1, h2, fun x => by have := h3 x; omega⟩

/-- Six bad colors and an ear whose opposite edge is a chord: the chord gets a fresh color and
the ear vertex takes the old color of the chord. -/
lemma trick_chord {M : OMap} (hI : Inv M) {φ : El → ℕ} (h6 : ∀ x, φ x < 6) (hN : Nice M φ)
    (hB : ∀ k < 6, Bad M φ k) {z z₁ z₂ : ℕ} (hz : IsEar M z z₁ z₂)
    (hc : El.e s(z₁, z₂) ∉ outerEls M) :
    ∃ ψ : El → ℕ, Nice M ψ ∧ OddOn (outerEls M) ψ ∧ ∀ x, ψ x < 11 := by
  have ⟨h1, h2, h3, _⟩ := hz
  have hS : ∀ {a}, a = z ∨ a = z₁ ∨ a = z₂ → a ∈ ({z, z₁, z₂} : Finset ℕ) := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ha
  have ich : InS {z, z₁, z₂} (.e s(z₁, z₂)) :=
    Or.inr ⟨z₁, hS (by simp), z₂, hS (by simp), h3, rfl⟩
  have ivz : InS {z, z₁, z₂} (.v z) := Or.inl ⟨z, hS (by simp), rfl⟩
  have hzn : z < M.n := isEdge_lt hI (ear_edge hI hz (hS (by simp)) (hS (by simp)) h1) z
    (Sym2.mem_mk_left _ _)
  set κ := φ (.e s(z₁, z₂)) with hκ
  have hκ6 : κ < 6 := h6 _
  have hvκ : φ (.v z) ≠ κ := hN _ _ (ear_dep_of_inS hI hz ivz ich (by simp)) (by simp)
  set φ₁ := Function.update φ (.e s(z₁, z₂)) 6 with hφ₁
  have hN1 : Nice M φ₁ := nice_update hN fun y _ _ => by have := h6 y; omega
  have hv1 : φ₁ (.v z) = φ (.v z) := Function.update_of_ne (by simp) _ _
  have hN2 : Nice M (Function.update φ₁ (.v z) κ) := nice_update hN1 fun y hy hD => by
    have hyS := ear_inS_of_dep hI hz hD
    by_cases hye : y = .e s(z₁, z₂)
    · subst hye; rw [hφ₁, Function.update_self]; omega
    · rw [hφ₁, Function.update_of_ne hye]
      exact hN _ _ (ear_dep_of_inS hI hz hyS ich hye) hye
  have hzO : El.v z ∈ outerEls M := v_mem_outer hI hzn
  have hK : ∀ x, Function.update φ₁ (.v z) κ x < 7 :=
    update_lt (update_lt (fun x => by have := h6 x; omega) _ (by norm_num)) _ (by omega)
  have hcnt1 : ∀ k, cnt M φ₁ k = cnt M φ k := fun k => cnt_update_not_mem hc 6 k
  have hc7 : ((Finset.range 7).filter (Bad M (Function.update φ₁ (.v z) κ))).card ≤ 4 := by
    have h7 := h6 (.v z)
    have := bad_card_le (K := 7) (M := M) (φ := Function.update φ₁ (.v z) κ) {φ (.v z), κ, 6}
      (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rw [Finset.mem_range]; omega)
      (by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        have e := cnt_update_mem (φ := φ₁) hzO κ c
        rw [hv1, hcnt1] at e
        unfold Bad
        rcases hc with rfl | rfl | rfl
        · have hb := hB _ h7
          unfold Bad at hb
          rw [if_pos rfl, if_neg (Ne.symm hvκ)] at e; omega
        · have hb := hB _ hκ6
          unfold Bad at hb
          rw [if_neg hvκ, if_pos rfl] at e; omega
        · have := cnt_ge (M := M) h6 (le_refl 6)
          rw [if_neg (by omega), if_neg (by omega)] at e; omega)
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)] at this
    omega
  obtain ⟨ψ, r1, r2, r3⟩ := step0 4 7 _ hN2 hK hc7
  exact ⟨ψ, r1, r2, fun x => by have := r3 x; omega⟩

/-- Independent elements. -/
def Indep (M : OMap) (x y : El) : Prop := ¬ Dep M x y ∧ ¬ Dep M y x

/-- Six bad colors and three pairwise independent outer elements of distinct colors: give all
three one fresh color. -/
lemma trick_triple {M : OMap} {φ : El → ℕ} (h6 : ∀ x, φ x < 6) (hN : Nice M φ)
    (hB : ∀ k < 6, Bad M φ k) {x₁ x₂ x₃ : El} (o₁ : x₁ ∈ outerEls M) (o₂ : x₂ ∈ outerEls M)
    (o₃ : x₃ ∈ outerEls M) (i₁₂ : Indep M x₁ x₂) (i₁₃ : Indep M x₁ x₃) (i₂₃ : Indep M x₂ x₃)
    (c₁₂ : φ x₁ ≠ φ x₂) (c₁₃ : φ x₁ ≠ φ x₃) (c₂₃ : φ x₂ ≠ φ x₃) :
    ∃ ψ : El → ℕ, Nice M ψ ∧ OddOn (outerEls M) ψ ∧ ∀ x, ψ x < 11 := by
  have n₁₂ : x₁ ≠ x₂ := fun h => c₁₂ (h ▸ rfl)
  have n₁₃ : x₁ ≠ x₃ := fun h => c₁₃ (h ▸ rfl)
  have n₂₃ : x₂ ≠ x₃ := fun h => c₂₃ (h ▸ rfl)
  set φ₁ := Function.update φ x₁ 6 with hφ₁
  set φ₂ := Function.update φ₁ x₂ 6 with hφ₂
  set φ₃ := Function.update φ₂ x₃ 6 with hφ₃
  have hN1 : Nice M φ₁ := nice_update hN fun y _ _ => by have := h6 y; omega
  have hN2 : Nice M φ₂ := nice_update hN1 fun y hy hD => by
    have hy1 : y ≠ x₁ := by
      rintro rfl; rcases hD with h | h; exact i₁₂.2 h; exact i₁₂.1 h
    rw [hφ₁, Function.update_of_ne hy1]; have := h6 y; omega
  have hN3 : Nice M φ₃ := nice_update hN2 fun y hy hD => by
    have hy1 : y ≠ x₁ := by
      rintro rfl; rcases hD with h | h; exact i₁₃.2 h; exact i₁₃.1 h
    have hy2 : y ≠ x₂ := by
      rintro rfl; rcases hD with h | h; exact i₂₃.2 h; exact i₂₃.1 h
    rw [hφ₂, Function.update_of_ne hy2, hφ₁, Function.update_of_ne hy1]; have := h6 y; omega
  have v2 : φ₁ x₂ = φ x₂ := Function.update_of_ne (Ne.symm n₁₂) _ _
  have v3 : φ₂ x₃ = φ x₃ := by
    rw [hφ₂, Function.update_of_ne (Ne.symm n₂₃), hφ₁, Function.update_of_ne (Ne.symm n₁₃)]
  have hK : ∀ x, φ₃ x < 7 :=
    update_lt (update_lt (update_lt (fun x => by have := h6 x; omega) _ (by norm_num)) _
      (by norm_num)) _ (by norm_num)
  have a₁ := h6 x₁
  have a₂ := h6 x₂
  have a₃ := h6 x₃
  have hc7 : ((Finset.range 7).filter (Bad M φ₃)).card ≤ 3 := by
    have := bad_card_le (K := 7) (M := M) (φ := φ₃) {φ x₁, φ x₂, φ x₃, 6}
      (by intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rw [Finset.mem_range]; omega)
      (by
        intro c hc
        have e1 := cnt_update_mem (φ := φ) o₁ 6 c
        have e2 := cnt_update_mem (φ := φ₁) o₂ 6 c
        have e3 := cnt_update_mem (φ := φ₂) o₃ 6 c
        rw [v2] at e2
        rw [v3] at e3
        rw [← hφ₁] at e1
        rw [← hφ₂] at e2
        rw [← hφ₃] at e3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        unfold Bad
        have h0 := cnt_ge (M := M) h6 (le_refl 6)
        rcases hc with rfl | rfl | rfl | rfl
        · have hb := hB _ a₁; unfold Bad at hb
          split_ifs at e1 e2 e3 <;> omega
        · have hb := hB _ a₂; unfold Bad at hb
          split_ifs at e1 e2 e3 <;> omega
        · have hb := hB _ a₃; unfold Bad at hb
          split_ifs at e1 e2 e3 <;> omega
        · split_ifs at e1 e2 e3 <;> omega)
    have hcard : ({φ x₁, φ x₂, φ x₃, 6} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega)]
    omega
  obtain ⟨ψ, r1, r2, r3⟩ := step0 3 7 _ hN3 hK hc7
  exact ⟨ψ, r1, r2, fun x => by have := r3 x; omega⟩

/-! ## Six bad colors -/

lemma outer_card {M : OMap} (hI : Inv M) :
    (outerEls M).card = M.n + ((edges M).filter fun s => El.e s ∈ outerEls M).card := by
  have he : outerEls M = (Finset.range M.n).image El.v ∪
      ((edges M).filter fun s => El.e s ∈ outerEls M).image El.e := by
    ext x
    constructor
    · intro hx
      have hx' := hx
      rw [mem_outerEls] at hx'
      obtain ⟨c, hc, rfl | rfl⟩ := hx'
      · exact Finset.mem_union_left _
          (Finset.mem_image.2 ⟨c.2.1, Finset.mem_range.2 (hI.bdC c hc).2.1, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2
          ⟨out c, Finset.mem_filter.2 ⟨mem_edges.2 (Or.inl ⟨c, hc, rfl⟩), hx⟩, rfl⟩)
    · intro hx
      rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        exact v_mem_outer hI (Finset.mem_range.1 ha)
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hs).2
  conv_lhs => rw [he]
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => El.v.inj h),
    Finset.card_image_of_injective _ (fun a b h => El.e.inj h), Finset.card_range]
  rw [Finset.disjoint_left]
  intro x h1 h2
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨s, -, h⟩ := Finset.mem_image.1 h2
  cases h

lemma six_bad_card {M : OMap} {φ : El → ℕ} (h6 : ∀ x, φ x < 6) (hB : ∀ k < 6, Bad M φ k) :
    12 ≤ (outerEls M).card ∧ (outerEls M).card % 2 = 0 := by
  have hs : (outerEls M).card = ∑ k ∈ Finset.range 6, cnt M φ k :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_range.2 (h6 x))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have b0 := hB 0 (by norm_num)
  have b1 := hB 1 (by norm_num)
  have b2 := hB 2 (by norm_num)
  have b3 := hB 3 (by norm_num)
  have b4 := hB 4 (by norm_num)
  have b5 := hB 5 (by norm_num)
  unfold Bad at b0 b1 b2 b3 b4 b5
  omega

lemma facAdj_share {M : OMap} {s s' : Sym2 ℕ} (h : FacAdj M s s') : ∃ c, c ∈ s ∧ c ∈ s' := by
  rcases h with ⟨-, ⟨⟨p, c, q⟩, -, h⟩ | ⟨⟨a, b, c⟩, -, hs, hs'⟩⟩
  · simp only [inn_mk, out_mk] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨c, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
    · exact ⟨c, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  · rw [mem_triEdges] at hs hs'
    rcases hs with rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl <;> simp

section Triple

variable {M : OMap} (hI : Inv M) {z z₁ z₂ : ℕ} (hz : IsEar M z z₁ z₂)
include hI hz

lemma ear_e_mem (hb : b = z₁ ∨ b = z₂) : El.e s(z, b) ∈ outerEls M := by
  have hS0 : z ∈ ({z, z₁, z₂} : Finset ℕ) := by simp
  have hSb : b ∈ ({z, z₁, z₂} : Finset ℕ) := by rcases hb with rfl | rfl <;> simp
  have hzb : z ≠ b := by rcases hb with rfl | rfl; exact hz.1; exact hz.2.1
  refine outer_of_tc hI (ear_edge hI hz hS0 hSb hzb) (tc_le_one (S := {z, z₁, z₂}) hI
    fun t ht hs => ?_)
  exact hz.2.2.2.2.2 t ht (triSet_mem hs (Sym2.mem_mk_left _ _))

lemma ear_e_v {b y : ℕ} (h : Dep M (.e s(z, b)) (.v y) ∨ Dep M (.v y) (.e s(z, b))) :
    y = z ∨ y = b ∨ y ∈ ({z, z₁, z₂} : Finset ℕ) := by
  have tri : ∀ t ∈ M.T, El.e s(z, b) ∈ triEls t → El.v y ∈ triEls t →
      y ∈ ({z, z₁, z₂} : Finset ℕ) := by
    intro t ht he hv
    rw [mem_triEls_iff (tri_distinct hI ht)] at he hv
    rw [← hz.2.2.2.2.2 t ht (inS_e he).1]
    exact inS_v.1 hv
  rcases h with (⟨a, c, -, hp⟩ | ⟨s, s', -, -, h⟩ | ⟨t, ht, hx, hy⟩) |
      (⟨a, c, -, hp⟩ | ⟨s, s', -, h, -⟩ | ⟨t, ht, hx, hy⟩)
  · rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h'⟩
    · cases h
    · cases h
    · cases h'
      simp only [El.e.injEq, Sym2.eq_iff] at h
      omega
  · cases h
  · exact Or.inr (Or.inr (tri t ht hx hy))
  · rcases hp with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, -⟩
    · cases h'
    · cases h
      simp only [El.e.injEq, Sym2.eq_iff] at h'
      omega
    · cases h
  · cases h
  · exact Or.inr (Or.inr (tri t ht hy hx))

end Triple

lemma dep_e_e {M : OMap} (hI : Inv M) {z z₁ z₂ w w₁ w₂ b d : ℕ} (hz : IsEar M z z₁ z₂)
    (_hw : IsEar M w w₁ w₂) (hwS : w ∉ ({z, z₁, z₂} : Finset ℕ))
    (hzS : z ∉ ({w, w₁, w₂} : Finset ℕ)) (hb : b = z₁ ∨ b = z₂) (hd : d = w₁ ∨ d = w₂)
    (h : Dep M (.e s(z, b)) (.e s(w, d)) ∨ Dep M (.e s(w, d)) (.e s(z, b))) : b = d := by
  have hwS' := hwS
  have hzS' := hzS
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwS' hzS'
  have fac : ∀ s s', FacAdj M s s' → (s = s(z, b) ∧ s' = s(w, d)) ∨ (s = s(w, d) ∧ s' = s(z, b)) →
      b = d := by
    intro s s' hF hss
    obtain ⟨c, hc, hc'⟩ := facAdj_share hF
    rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [Sym2.mem_iff] at hc hc' <;> omega
  have tri : ∀ t ∈ M.T, El.e s(z, b) ∈ triEls t → El.e s(w, d) ∈ triEls t → False := by
    intro t ht h1 h2
    rw [mem_triEls_iff (tri_distinct hI ht)] at h1 h2
    have := hz.2.2.2.2.2 t ht (inS_e h1).1
    exact hwS (this ▸ (inS_e h2).1)
  rcases h with (⟨a, c, -, hp⟩ | ⟨s, s', hF, h1, h2⟩ | ⟨t, ht, hx, hy⟩) |
      (⟨a, c, -, hp⟩ | ⟨s, s', hF, h1, h2⟩ | ⟨t, ht, hx, hy⟩)
  · rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> cases h
  · simp only [El.e.injEq] at h1 h2
    exact fac s s' hF (Or.inl ⟨h1.symm, h2.symm⟩)
  · exact (tri t ht hx hy).elim
  · rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;> cases h
  · simp only [El.e.injEq] at h1 h2
    exact fac s s' hF (Or.inr ⟨h1.symm, h2.symm⟩)
  · exact (tri t ht hy hx).elim

/-- The triple when the ear vertex `z` and the outside vertex `y` have different colors. -/
lemma triple_caseA {M : OMap} (hI : Inv M) {φ : El → ℕ} (h6 : ∀ x, φ x < 6) (hN : Nice M φ)
    (hB : ∀ k < 6, Bad M φ k) {z z₁ z₂ w w₁ w₂ y : ℕ} (hz : IsEar M z z₁ z₂)
    (hw : IsEar M w w₁ w₂) (hwS : w ∉ ({z, z₁, z₂} : Finset ℕ))
    (hyn : y < M.n) (hyz : y ∉ ({z, z₁, z₂} : Finset ℕ)) (hyw : y ∉ ({w, w₁, w₂} : Finset ℕ))
    (hγ : φ (.v z) ≠ φ (.v y)) :
    ∃ ψ : El → ℕ, Nice M ψ ∧ OddOn (outerEls M) ψ ∧ ∀ x, ψ x < 11 := by
  have ivz : ∀ x, ¬ InS {z, z₁, z₂} x → Indep M (.v z) x := fun x hx =>
    ⟨fun h => hx (ear_inS_of_dep hI hz (Or.inl h)), fun h => hx (ear_inS_of_dep hI hz (Or.inr h))⟩
  have ivw : ∀ x, ¬ InS {w, w₁, w₂} x → Indep M (.v w) x := fun x hx =>
    ⟨fun h => hx (ear_inS_of_dep hI hw (Or.inl h)), fun h => hx (ear_inS_of_dep hI hw (Or.inr h))⟩
  have nz : ∀ d, ¬ InS {z, z₁, z₂} (.e s(w, d)) := fun d h => hwS (inS_e h).1
  have ey : ∀ d, d = w₁ ∨ d = w₂ → Indep M (.e s(w, d)) (.v y) := by
    intro d hd
    have hdS : d ∈ ({w, w₁, w₂} : Finset ℕ) := by rcases hd with rfl | rfl <;> simp
    have hwS0 : w ∈ ({w, w₁, w₂} : Finset ℕ) := by simp
    constructor <;> intro h
    · rcases ear_e_v hI hw (Or.inl h) with rfl | rfl | h <;> contradiction
    · rcases ear_e_v hI hw (Or.inr h) with rfl | rfl | h <;> contradiction
  have oy : El.v y ∈ outerEls M := v_mem_outer hI hyn
  have hzn : z < M.n := end_lt hI (Or.inr ⟨z₁, z₂, hz⟩)
  have hwn : w < M.n := end_lt hI (Or.inr ⟨w₁, w₂, hw⟩)
  have oz : El.v z ∈ outerEls M := v_mem_outer hI hzn
  have ow : El.v w ∈ outerEls M := v_mem_outer hI hwn
  have iy : Indep M (.v z) (.v y) := ivz _ (fun h => hyz (inS_v.1 h))
  have hW0 : InS {w, w₁, w₂} (.v w) := Or.inl ⟨w, by simp, rfl⟩
  have hW1 : InS {w, w₁, w₂} (.e s(w, w₁)) := Or.inr ⟨w, by simp, w₁, by simp, hw.1, rfl⟩
  have hW2 : InS {w, w₁, w₂} (.e s(w, w₂)) := Or.inr ⟨w, by simp, w₂, by simp, hw.2.1, rfl⟩
  have c01 : φ (.v w) ≠ φ (.e s(w, w₁)) := hN _ _ (ear_dep_of_inS hI hw hW0 hW1 (by simp)) (by simp)
  have c02 : φ (.v w) ≠ φ (.e s(w, w₂)) := hN _ _ (ear_dep_of_inS hI hw hW0 hW2 (by simp)) (by simp)
  have c12 : φ (.e s(w, w₁)) ≠ φ (.e s(w, w₂)) := by
    have : s(w, w₁) ≠ s(w, w₂) := s_ne (by have := hw.2.2.1; omega)
    exact hN _ _ (ear_dep_of_inS hI hw hW1 hW2 (by simpa using this)) (by simpa using this)
  by_cases h0 : φ (.v w) ≠ φ (.v y) ∧ φ (.v w) ≠ φ (.v z)
  · exact trick_triple h6 hN hB oz ow oy (ivz _ (fun h => hwS (inS_v.1 h)))
      iy (ivw _ (fun h => hyw (inS_v.1 h))) (Ne.symm h0.2) hγ h0.1
  by_cases h1 : φ (.e s(w, w₁)) ≠ φ (.v y) ∧ φ (.e s(w, w₁)) ≠ φ (.v z)
  · exact trick_triple h6 hN hB oz (ear_e_mem hI hw (Or.inl rfl)) oy (ivz _ (nz _)) iy
      (ey _ (Or.inl rfl)) (Ne.symm h1.2) hγ h1.1
  by_cases h2 : φ (.e s(w, w₂)) ≠ φ (.v y) ∧ φ (.e s(w, w₂)) ≠ φ (.v z)
  · exact trick_triple h6 hN hB oz (ear_e_mem hI hw (Or.inr rfl)) oy (ivz _ (nz _)) iy
      (ey _ (Or.inr rfl)) (Ne.symm h2.2) hγ h2.1
  exfalso
  simp only [not_and_or, not_not] at h0 h1 h2
  omega

lemma triple_exists {M : OMap} (hI : Inv M) {φ : El → ℕ} (h6 : ∀ x, φ x < 6) (hN : Nice M φ)
    (hB : ∀ k < 6, Bad M φ k) {z z₁ z₂ w w₁ w₂ y : ℕ} (hz : IsEar M z z₁ z₂)
    (hw : IsEar M w w₁ w₂) (hwS : w ∉ ({z, z₁, z₂} : Finset ℕ))
    (hzS : z ∉ ({w, w₁, w₂} : Finset ℕ)) (oz : El.e s(z₁, z₂) ∈ outerEls M)
    (hyn : y < M.n) (hyz : y ∉ ({z, z₁, z₂} : Finset ℕ)) (hyw : y ∉ ({w, w₁, w₂} : Finset ℕ)) :
    ∃ ψ : El → ℕ, Nice M ψ ∧ OddOn (outerEls M) ψ ∧ ∀ x, ψ x < 11 := by
  by_cases hA : φ (.v z) ≠ φ (.v y)
  · exact triple_caseA hI h6 hN hB hz hw hwS hyn hyz hyw hA
  by_cases hA' : φ (.v w) ≠ φ (.v y)
  · exact triple_caseA hI h6 hN hB hw hz hzS hyn hyw hyz hA'
  rw [not_not] at hA hA'
  have ey : ∀ {v v₁ v₂ : ℕ}, IsEar M v v₁ v₂ → y ∉ ({v, v₁, v₂} : Finset ℕ) →
      ∀ d, d = v₁ ∨ d = v₂ → Indep M (.e s(v, d)) (.v y) := by
    intro v v₁ v₂ hv hyv d hd
    have hdS : d ∈ ({v, v₁, v₂} : Finset ℕ) := by rcases hd with rfl | rfl <;> simp
    have hv0 : v ∈ ({v, v₁, v₂} : Finset ℕ) := by simp
    constructor <;> intro h
    · rcases ear_e_v hI hv (Or.inl h) with rfl | rfl | h <;> contradiction
    · rcases ear_e_v hI hv (Or.inr h) with rfl | rfl | h <;> contradiction
  have col : ∀ {v v₁ v₂ : ℕ}, IsEar M v v₁ v₂ → ∀ d, d = v₁ ∨ d = v₂ →
      φ (.e s(v, d)) ≠ φ (.v v) := by
    intro v v₁ v₂ hv d hd
    have hvd : v ≠ d := by rcases hd with rfl | rfl; exact hv.1; exact hv.2.1
    have hdS : d ∈ ({v, v₁, v₂} : Finset ℕ) := by rcases hd with rfl | rfl <;> simp
    exact hN _ _ (ear_dep_of_inS hI hv (Or.inr ⟨v, by simp, d, hdS, hvd, rfl⟩)
      (Or.inl ⟨v, by simp, rfl⟩) (by simp)) (by simp)
  have oy : El.v y ∈ outerEls M := v_mem_outer hI hyn
  have pair : ∀ b d, (b = z₁ ∨ b = z₂) → (d = w₁ ∨ d = w₂) → b ≠ d →
      φ (.e s(z, b)) ≠ φ (.e s(w, d)) →
      ∃ ψ : El → ℕ, Nice M ψ ∧ OddOn (outerEls M) ψ ∧ ∀ x, ψ x < 11 := by
    intro b d hb hd hbd hc
    refine trick_triple h6 hN hB (ear_e_mem hI hz hb) (ear_e_mem hI hw hd) oy
      ⟨fun h => hbd (dep_e_e hI hz hw hwS hzS hb hd (Or.inl h)),
        fun h => hbd (dep_e_e hI hz hw hwS hzS hb hd (Or.inr h))⟩
      (ey hz hyz b hb) (ey hw hyw d hd) hc ?_ ?_
    · rw [← hA]; exact col hz b hb
    · rw [← hA']; exact col hw d hd
  by_cases p11 : z₁ ≠ w₁ ∧ φ (.e s(z, z₁)) ≠ φ (.e s(w, w₁))
  · exact pair _ _ (Or.inl rfl) (Or.inl rfl) p11.1 p11.2
  by_cases p12 : z₁ ≠ w₂ ∧ φ (.e s(z, z₁)) ≠ φ (.e s(w, w₂))
  · exact pair _ _ (Or.inl rfl) (Or.inr rfl) p12.1 p12.2
  by_cases p21 : z₂ ≠ w₁ ∧ φ (.e s(z, z₂)) ≠ φ (.e s(w, w₁))
  · exact pair _ _ (Or.inr rfl) (Or.inl rfl) p21.1 p21.2
  by_cases p22 : z₂ ≠ w₂ ∧ φ (.e s(z, z₂)) ≠ φ (.e s(w, w₂))
  · exact pair _ _ (Or.inr rfl) (Or.inr rfl) p22.1 p22.2
  -- otherwise the opposite edges coincide, so `z₁ z₂` lies on two internal triangles
  exfalso
  simp only [not_and_or, not_not] at p11 p12 p21 p22
  have dz : φ (.e s(z, z₁)) ≠ φ (.e s(z, z₂)) := by
    have hS1 : z₁ ∈ ({z, z₁, z₂} : Finset ℕ) := by simp
    have hS2 : z₂ ∈ ({z, z₁, z₂} : Finset ℕ) := by simp
    have : s(z, z₁) ≠ s(z, z₂) := s_ne (by have := hz.2.2.1; omega)
    exact hN _ _ (ear_dep_of_inS hI hz (Or.inr ⟨z, by simp, z₁, hS1, hz.1, rfl⟩)
      (Or.inr ⟨z, by simp, z₂, hS2, hz.2.1, rfl⟩) (by simpa using this)) (by simpa using this)
  have dw : φ (.e s(w, w₁)) ≠ φ (.e s(w, w₂)) := by
    have hS1 : w₁ ∈ ({w, w₁, w₂} : Finset ℕ) := by simp
    have hS2 : w₂ ∈ ({w, w₁, w₂} : Finset ℕ) := by simp
    have : s(w, w₁) ≠ s(w, w₂) := s_ne (by have := hw.2.2.1; omega)
    exact hN _ _ (ear_dep_of_inS hI hw (Or.inr ⟨w, by simp, w₁, hS1, hw.1, rfl⟩)
      (Or.inr ⟨w, by simp, w₂, hS2, hw.2.1, rfl⟩) (by simpa using this)) (by simpa using this)
  have e1 := hz.2.2.1
  have e2 := hw.2.2.1
  have same : s(z₁, z₂) = s(w₁, w₂) := by rw [Sym2.eq_iff]; omega
  obtain ⟨tz, htz, hSz, -⟩ := ear_tri hI hz
  obtain ⟨tw, htw, hSw, -⟩ := ear_tri hI hw
  have m1 : s(z₁, z₂) ∈ triEdges tz := pair_mem_triEdges (by rw [hSz]; simp) (by rw [hSz]; simp) e1
  have m2 : s(z₁, z₂) ∈ triEdges tw := by
    rw [same]; exact pair_mem_triEdges (by rw [hSw]; simp) (by rw [hSw]; simp) e2
  have hne : triSet tz ≠ triSet tw := by
    rw [hSz, hSw]; intro h; exact hzS (h ▸ (by simp))
  exact not_outer_of_tc hI (Or.inr ⟨tz, htz, m1⟩) (tc_ge_two htz htw m1 m2 hne) oz

lemma pigeon {a b c x₁ x₂ y₁ y₂ : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : a = x₁ ∨ a = x₂ ∨ a = y₁ ∨ a = y₂) (hb : b = x₁ ∨ b = x₂ ∨ b = y₁ ∨ b = y₂)
    (hc : c = x₁ ∨ c = x₂ ∨ c = y₁ ∨ c = y₂) :
    (x₁ ∈ triSet (a, b, c) ∧ x₂ ∈ triSet (a, b, c)) ∨
      (y₁ ∈ triSet (a, b, c) ∧ y₂ ∈ triSet (a, b, c)) := by
  simp only [mem_triSet]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> simp_all

lemma no_outside {M : OMap} (hI : Inv M) {z z₁ z₂ w w₁ w₂ : ℕ} (hz : IsEar M z z₁ z₂)
    (hw : IsEar M w w₁ w₂) (hwS : w ∉ ({z, z₁, z₂} : Finset ℕ))
    (hzS : z ∉ ({w, w₁, w₂} : Finset ℕ)) (oz : El.e s(z₁, z₂) ∈ outerEls M)
    (ow : El.e s(w₁, w₂) ∈ outerEls M)
    (hall : ∀ y < M.n, y ∈ ({z, z₁, z₂} : Finset ℕ) ∪ {w, w₁, w₂})
    (h12 : 12 ≤ (outerEls M).card) (hev : (outerEls M).card % 2 = 0) : False := by
  obtain ⟨tz, htz, hSz, -⟩ := ear_tri hI hz
  obtain ⟨tw, htw, hSw, -⟩ := ear_tri hI hw
  have hz' := hz
  have hw' := hw
  have ⟨d1, d2, d3, _⟩ := hz
  have ⟨d4, d5, d6, _⟩ := hw
  have hwS' := hwS
  have hzS' := hzS
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwS' hzS'
  have hne : triSet tz ≠ triSet tw := by
    rw [hSz, hSw]; intro h; exact hzS (h ▸ (by simp))
  have oppz : s(z₁, z₂) ∈ triEdges tz := pair_mem_triEdges (by rw [hSz]; simp) (by rw [hSz]; simp) d3
  have oppw : s(w₁, w₂) ∈ triEdges tw := pair_mem_triEdges (by rw [hSw]; simp) (by rw [hSw]; simp) d6
  -- every internal triangle is one of the two ear triangles
  have hTall : ∀ t ∈ M.T, triSet t = {z, z₁, z₂} ∨ triSet t = {w, w₁, w₂} := by
    intro t ht
    by_cases h1 : z ∈ triSet t
    · exact Or.inl (hz'.2.2.2.2.2 t ht h1)
    by_cases h2 : w ∈ triSet t
    · exact Or.inr (hw'.2.2.2.2.2 t ht h2)
    exfalso
    obtain ⟨a, b, c⟩ := t
    have hd := tri_distinct hI ht
    have hb := hI.bdT _ ht
    simp only at hd hb
    have ha := hall a hb.1
    have hb' := hall b hb.2.1
    have hc := hall c hb.2.2
    have four : ∀ x, x ∈ triSet (a, b, c) → x = z₁ ∨ x = z₂ ∨ x = w₁ ∨ x = w₂ := by
      intro x hx
      have hxn : x < M.n := by
        rw [mem_triSet] at hx
        rcases hx with rfl | rfl | rfl
        · exact hb.1
        · exact hb.2.1
        · exact hb.2.2
      have hz0 : x ≠ z := by rintro rfl; exact h1 hx
      have hw0 : x ≠ w := by rintro rfl; exact h2 hx
      have := hall x hxn
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with ((h | h | h) | (h | h | h))
      · exact absurd h hz0
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h hw0
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have key := pigeon hd.1 hd.2.1 hd.2.2 (four a (by simp [triSet])) (four b (by simp [triSet]))
      (four c (by simp [triSet]))
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have hne' : triSet (a, b, c) ≠ triSet tz := by
        rw [hSz]; intro h; exact h1 (by rw [h]; simp)
      exact not_outer_of_tc hI (Or.inr ⟨tz, htz, oppz⟩)
        (tc_ge_two ht htz (pair_mem_triEdges k1 k2 d3) oppz hne') oz
    · have hne' : triSet (a, b, c) ≠ triSet tw := by
        rw [hSw]; intro h; exact h2 (by rw [h]; simp)
      exact not_outer_of_tc hI (Or.inr ⟨tw, htw, oppw⟩)
        (tc_ge_two ht htw (pair_mem_triEdges k1 k2 d6) oppw hne') ow
  -- so there are exactly two internal triangles
  have hsub : (M.T.map triSet).toFinset ⊆ {{z, z₁, z₂}, {w, w₁, w₂}} := by
    intro S hS
    rw [List.mem_toFinset, List.mem_map] at hS
    obtain ⟨t, ht, rfl⟩ := hS
    rcases hTall t ht with h | h <;> simp [h]
  have hlen : M.T.length ≤ 2 := by
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hI.nodup, List.length_map] at this
    exact this.trans (Finset.card_le_two)
  have hlen2 : 2 ≤ M.T.length := by
    rw [← List.length_map (f := triSet)]
    exact length_two_of_mem (List.mem_map_of_mem htz) (List.mem_map_of_mem htw) hne
  have hcard := hI.card
  -- the vertices
  have hS3 : ∀ {x x₁ x₂ : ℕ}, x ≠ x₁ → x ≠ x₂ → x₁ ≠ x₂ → ({x, x₁, x₂} : Finset ℕ).card = 3 := by
    intro x x₁ x₂ h1 h2 h3
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair h3]
  have hn : M.n ≤ (({z, z₁, z₂} : Finset ℕ) ∪ {w, w₁, w₂}).card := by
    have := Finset.card_le_card (show Finset.range M.n ⊆ ({z, z₁, z₂} : Finset ℕ) ∪ {w, w₁, w₂} from
      fun y hy => hall y (Finset.mem_range.1 hy))
    rwa [Finset.card_range] at this
  have hui := Finset.card_union_add_card_inter ({z, z₁, z₂} : Finset ℕ) {w, w₁, w₂}
  rw [hS3 d1 d2 d3, hS3 d4 d5 d6] at hui
  have hO := outer_card hI
  have hOE := Finset.card_le_card (Finset.filter_subset (fun s => El.e s ∈ outerEls M) (edges M))
  by_cases hch : ∃ s ∈ edges M, El.e s ∉ outerEls M
  · -- a chord: it lies on both triangles, so they share two vertices
    obtain ⟨s, hs, hso⟩ := hch
    have hsE := mem_edges.1 hs
    have hW : Wc M s = 0 := by
      by_contra h; exact hso (mem_outer_e.2 (Nat.pos_of_ne_zero h))
    have hTc : Tc M s = 2 := by have := hI.two s hsE; omega
    unfold Tc at hTc
    rw [List.countP_eq_length_filter] at hTc
    set F := M.T.filter fun t => s ∈ triEdges t with hF
    have hnd : (F.map triSet).Nodup := hI.nodup.sublist ((List.filter_sublist).map _)
    have hsub' : (F.map triSet).toFinset ⊆ {{z, z₁, z₂}, {w, w₁, w₂}} := by
      intro S hS
      rw [List.mem_toFinset, List.mem_map] at hS
      obtain ⟨t, ht, rfl⟩ := hS
      rcases hTall t (List.mem_filter.1 ht).1 with h | h <;> simp [h]
    have heq : (F.map triSet).toFinset = {{z, z₁, z₂}, {w, w₁, w₂}} := by
      refine Finset.eq_of_subset_of_card_le hsub' ?_
      rw [List.toFinset_card_of_nodup hnd, List.length_map, hTc]
      exact Finset.card_le_two
    have g1 : ({z, z₁, z₂} : Finset ℕ) ∈ (F.map triSet).toFinset := by rw [heq]; simp
    have g2 : ({w, w₁, w₂} : Finset ℕ) ∈ (F.map triSet).toFinset := by rw [heq]; simp
    rw [List.mem_toFinset, List.mem_map] at g1 g2
    obtain ⟨t1, ht1, e1⟩ := g1
    obtain ⟨t2, ht2, e2⟩ := g2
    rw [hF, List.mem_filter, decide_eq_true_eq] at ht1 ht2
    induction s using Sym2.ind with
    | h x y =>
      have hxy := isEdge_ne hI hsE
      have x1 := triSet_mem ht1.2 (Sym2.mem_mk_left x y)
      have y1 := triSet_mem ht1.2 (Sym2.mem_mk_right x y)
      have x2 := triSet_mem ht2.2 (Sym2.mem_mk_left x y)
      have y2 := triSet_mem ht2.2 (Sym2.mem_mk_right x y)
      rw [e1] at x1 y1
      rw [e2] at x2 y2
      have hint : 2 ≤ (({z, z₁, z₂} : Finset ℕ) ∩ {w, w₁, w₂}).card := by
        have := Finset.card_le_card (show ({x, y} : Finset ℕ) ⊆ ({z, z₁, z₂} : Finset ℕ) ∩ {w, w₁, w₂} by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact Finset.mem_inter.2 ⟨x1, x2⟩
          · exact Finset.mem_inter.2 ⟨y1, y2⟩)
        rwa [Finset.card_pair hxy] at this
      omega
  · -- no chord: the outer face has `2n + 1` elements
    push Not at hch
    have : (edges M).filter (fun s => El.e s ∈ outerEls M) = edges M :=
      Finset.filter_true_of_mem hch
    rw [this] at hO
    omega

/-- All six colors bad: one of the three recolorings gives at most 11 colors. -/
theorem six_bad {M : OMap} (hG : Gen M) {φ : El → ℕ} (h6 : ∀ x, φ x < 6) (hN : Nice M φ)
    (hB : ∀ k < 6, Bad M φ k) :
    ∃ ψ : El → ℕ, Nice M ψ ∧ OddOn (outerEls M) ψ ∧ ∀ x, ψ x < 11 := by
  have hI := hG.inv
  obtain ⟨h12, hev⟩ := six_bad_card h6 hB
  have hle : (outerEls M).card ≤ M.n + (edges M).card := by
    rw [outer_card hI]
    have := Finset.card_le_card (Finset.filter_subset (fun s => El.e s ∈ outerEls M) (edges M))
    omega
  have hc := hI.card
  rcases gen_ends hG with ⟨hn, hT⟩ | ⟨hn, a, b, c, hT, -⟩ | ⟨z, w, hzw, hz, hw, hnzw⟩
  · rw [hT, hn] at hc; simp only [List.length_nil] at hc; omega
  · rw [hT, hn] at hc; simp only [List.length_singleton] at hc; omega
  rcases hz with ⟨u, hp⟩ | ⟨z₁, z₂, hz⟩
  · exact trick_pendant hI h6 hN hB hp
  rcases hw with ⟨u, hp⟩ | ⟨w₁, w₂, hw⟩
  · exact trick_pendant hI h6 hN hB hp
  by_cases oz : El.e s(z₁, z₂) ∈ outerEls M
  swap
  · exact trick_chord hI h6 hN hB hz oz
  by_cases ow : El.e s(w₁, w₂) ∈ outerEls M
  swap
  · exact trick_chord hI h6 hN hB hw ow
  have hwS : w ∉ ({z, z₁, z₂} : Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hzw rfl
    · exact hnzw (ear_edge hI hz (by simp) (by simp) hz.1)
    · exact hnzw (ear_edge hI hz (by simp) (by simp) hz.2.1)
  have hzS : z ∉ ({w, w₁, w₂} : Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hzw rfl
    · exact hnzw (Sym2.eq_swap ▸ ear_edge hI hw (by simp) (by simp) hw.1)
    · exact hnzw (Sym2.eq_swap ▸ ear_edge hI hw (by simp) (by simp) hw.2.1)
  by_cases hy : ∃ y < M.n, y ∉ ({z, z₁, z₂} : Finset ℕ) ∪ {w, w₁, w₂}
  · obtain ⟨y, hyn, hy⟩ := hy
    rw [Finset.mem_union, not_or] at hy
    exact triple_exists hI h6 hN hB hz hw hwS hzS oz hyn hy.1 hy.2
  · exact (no_outside hI hz hw hwS hzS oz ow (fun y hy' => by
      by_contra h; exact hy ⟨y, hy', h⟩) h12 hev).elim

/-! ## Main theorem -/

/-- Every connected outerplane graph with only triangular internal faces (any drawing, at least
two vertices) has an odd facial total-coloring with at most 11 colors. -/
theorem upper_bound {M : OMap} (hG : Gen M) : ∃ φ : El → Fin 11, IsOddFacial M φ := by
  have hI := hG.inv
  obtain ⟨φ, h6, hN⟩ := czap_lemma hG
  suffices ∃ ψ : El → ℕ, Nice M ψ ∧ OddOn (outerEls M) ψ ∧ ∀ x, ψ x < 11 by
    obtain ⟨ψ, h1, h2, h3⟩ := this
    exact exists_fin_of_nice hI h1 h2 h3
  by_cases hB : ∀ k < 6, Bad M φ k
  · exact six_bad hG h6 hN hB
  · simp only [not_forall] at hB
    obtain ⟨k, hk, hb⟩ := hB
    have := bad_card_le (K := 6) (M := M) (φ := φ) {k}
      (by intro c hc; rw [Finset.mem_singleton] at hc; rw [hc, Finset.mem_range]; exact hk)
      (by intro c hc; rw [Finset.mem_singleton] at hc; rw [hc]; exact hb)
    rw [Finset.card_singleton] at this
    obtain ⟨ψ, h1, h2, h3⟩ := step0 5 6 φ hN h6 this
    exact ⟨ψ, h1, h2, h3⟩

theorem chi_le {M : OMap} (hG : Gen M) : chi M ≤ 11 := Nat.sInf_le (upper_bound hG)

/-! ## Sharpness -/

lemma third {F : Finset El} {x y : El} (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≠ y)
    (h : F.card = 0 ∨ Odd F.card) : ∃ w ∈ F, w ≠ x ∧ w ≠ y := by
  have h2 : 2 ≤ F.card := by
    have := Finset.card_le_card (show ({x, y} : Finset El) ⊆ F by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    rwa [Finset.card_pair hxy] at this
  have h3 : 3 ≤ F.card := by
    rcases h with h | ⟨m, hm⟩ <;> omega
  have hpos : 0 < ((F.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩),
      Finset.card_erase_of_mem hx]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_erase] at hw
  exact ⟨w, hw.2.2, hw.2.1, hw.1⟩

/-- In an odd facial total-coloring every internal triangle is rainbow. -/
lemma tri_rainbow {α : Type*} [DecidableEq α] {M : OMap} {φ : El → α} (h : IsOddFacial M φ)
    {a b c : ℕ} (ht : (a, b, c) ∈ M.T) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∀ x ∈ triEls (a, b, c), ∀ y ∈ triEls (a, b, c), φ x = φ y → x = y := by
  have E1 : IsEdge M s(a, b) := Or.inr ⟨_, ht, by simp [mem_triEdges]⟩
  have E2 : IsEdge M s(b, c) := Or.inr ⟨_, ht, by simp [mem_triEdges]⟩
  have E3 : IsEdge M s(c, a) := Or.inr ⟨_, ht, by simp [mem_triEdges]⟩
  have sw : ∀ {x y : ℕ}, IsEdge M s(x, y) → IsEdge M s(y, x) := fun h => Sym2.eq_swap ▸ h
  have v12 := h.adj a b E1
  have v23 := h.adj b c E2
  have v31 := h.adj c a E3
  have i1 := h.inc a b E1
  have i2 : φ (.v b) ≠ φ (.e s(a, b)) := Sym2.eq_swap (a := b) (b := a) ▸ h.inc b a (sw E1)
  have i3 := h.inc b c E2
  have i4 : φ (.v c) ≠ φ (.e s(b, c)) := Sym2.eq_swap (a := c) (b := b) ▸ h.inc c b (sw E2)
  have i5 := h.inc c a E3
  have i6 : φ (.v a) ≠ φ (.e s(c, a)) := Sym2.eq_swap (a := a) (b := c) ▸ h.inc a c (sw E3)
  have f12 := h.fac s(a, b) s(b, c) ⟨s_ne (by omega), Or.inr ⟨_, ht, by simp [mem_triEdges],
    by simp [mem_triEdges]⟩⟩
  have f23 := h.fac s(b, c) s(c, a) ⟨s_ne (by omega), Or.inr ⟨_, ht, by simp [mem_triEdges],
    by simp [mem_triEdges]⟩⟩
  have f31 := h.fac s(c, a) s(a, b) ⟨s_ne (by omega), Or.inr ⟨_, ht, by simp [mem_triEdges],
    by simp [mem_triEdges]⟩⟩
  have opp : ∀ (x y : El), x ∈ triEls (a, b, c) → y ∈ triEls (a, b, c) → x ≠ y →
      φ x = φ y → (∀ w ∈ triEls (a, b, c), w ≠ x → w ≠ y → φ w ≠ φ x) → False := by
    intro x y hx hy hxy hφ hw
    obtain ⟨w, hwF, h1, h2⟩ := third (F := (triEls (a, b, c)).filter fun u => φ u = φ x)
      (Finset.mem_filter.2 ⟨hx, rfl⟩) (Finset.mem_filter.2 ⟨hy, hφ.symm⟩) hxy (h.inner _ ht _)
    rw [Finset.mem_filter] at hwF
    exact hw w hwF.1 h1 h2 hwF.2
  have o1 : φ (.v a) ≠ φ (.e s(b, c)) := fun hφ => opp _ _ (by simp [triEls])
    (by simp [triEls]) (by simp) hφ (by
      intro w hw h1 h2
      rw [mem_triEls] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact Ne.symm v12
      · exact v31
      · exact Ne.symm i1
      · exact absurd rfl h2
      · exact Ne.symm i6)
  have o2 : φ (.v b) ≠ φ (.e s(c, a)) := fun hφ => opp _ _ (by simp [triEls])
    (by simp [triEls]) (by simp) hφ (by
      intro w hw h1 h2
      rw [mem_triEls] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact v12
      · exact absurd rfl h1
      · exact Ne.symm v23
      · exact Ne.symm i2
      · exact Ne.symm i3
      · exact absurd rfl h2)
  have o3 : φ (.v c) ≠ φ (.e s(a, b)) := fun hφ => opp _ _ (by simp [triEls])
    (by simp [triEls]) (by simp) hφ (by
      intro w hw h1 h2
      rw [mem_triEls] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Ne.symm v31
      · exact v23
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact Ne.symm i4
      · exact Ne.symm i5)
  intro x hx y hy hφ
  rw [mem_triEls] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd hφ (by assumption)
      | exact absurd hφ.symm (by assumption)

/-- The bowtie: two triangles sharing the vertex `0`. -/
def bowtie : OMap :=
  ⟨5, [(1, 0, 4), (0, 4, 3), (4, 3, 0), (3, 0, 2), (0, 2, 1), (2, 1, 0)], [(0, 3, 4), (0, 1, 2)]⟩

/-- Two triangles joined by the bridge `03`. -/
def bridged : OMap :=
  ⟨6, [(0, 3, 5), (3, 5, 4), (5, 4, 3), (4, 3, 0), (1, 0, 3), (3, 0, 2), (0, 2, 1), (2, 1, 0)],
    [(3, 4, 5), (0, 1, 2)]⟩

theorem gen_bowtie : Gen bowtie :=
  Gen.ear (n := 4) (p := 1) (a := 0) (b := 3) (q := 0) (rest := [(3, 0, 2), (0, 2, 1), (2, 1, 0)])
    (Gen.pendant (n := 3) (p := 1) (u := 0) (q := 2) (rest := [(0, 2, 1), (2, 1, 0)])
      (Gen.ear (n := 2) (p := 1) (a := 0) (b := 1) (q := 0) (rest := []) Gen.base))

theorem gen_bridged : Gen bridged :=
  Gen.ear (n := 5) (p := 0) (a := 3) (b := 4) (q := 3)
    (rest := [(4, 3, 0), (1, 0, 3), (3, 0, 2), (0, 2, 1), (2, 1, 0)])
    (Gen.pendant (n := 4) (p := 0) (u := 3) (q := 0)
      (rest := [(1, 0, 3), (3, 0, 2), (0, 2, 1), (2, 1, 0)])
      (Gen.perm (C := [(1, 0, 3), (0, 3, 0), (3, 0, 2), (0, 2, 1), (2, 1, 0)])
        (Gen.pendant (n := 3) (p := 1) (u := 0) (q := 2) (rest := [(0, 2, 1), (2, 1, 0)])
          (Gen.ear (n := 2) (p := 1) (a := 0) (b := 1) (q := 0) (rest := []) Gen.base))
        (List.Perm.swap _ _ _)))

lemma bowtie_outer : outerEls bowtie = triEls (0, 3, 4) ∪ triEls (0, 1, 2) := by
  have e1 : s(0, 4) = s(4, 0) := Sym2.eq_swap
  have e2 : s(4, 3) = s(3, 4) := Sym2.eq_swap
  have e3 : s(3, 0) = s(0, 3) := Sym2.eq_swap
  have e4 : s(0, 2) = s(2, 0) := Sym2.eq_swap
  have e5 : s(2, 1) = s(1, 2) := Sym2.eq_swap
  have e6 : s(1, 0) = s(0, 1) := Sym2.eq_swap
  ext x
  simp only [mem_outerEls, bowtie, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, out_mk, e1, e2, e3, e4, e5, e6, Finset.mem_union, mem_triEls]
  tauto

lemma bowtie_inter : triEls (0, 3, 4) ∩ triEls (0, 1, 2) = {El.v 0} := by decide

lemma bridged_outer :
    outerEls bridged = triEls (3, 4, 5) ∪ triEls (0, 1, 2) ∪ {El.e s(0, 3)} := by
  have e1 : s(3, 5) = s(5, 3) := Sym2.eq_swap
  have e2 : s(5, 4) = s(4, 5) := Sym2.eq_swap
  have e3 : s(4, 3) = s(3, 4) := Sym2.eq_swap
  have e4 : s(3, 0) = s(0, 3) := Sym2.eq_swap
  have e5 : s(0, 2) = s(2, 0) := Sym2.eq_swap
  have e6 : s(2, 1) = s(1, 2) := Sym2.eq_swap
  have e7 : s(1, 0) = s(0, 1) := Sym2.eq_swap
  ext x
  simp only [mem_outerEls, bridged, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, out_mk, e1, e2, e3, e4, e5, e6, e7, Finset.mem_union,
    mem_triEls, Finset.mem_singleton]
  tauto

lemma bridged_inter : triEls (3, 4, 5) ∩ triEls (0, 1, 2) = ∅ := by decide

lemma card_triEls {a b c : ℕ} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) :
    (triEls (a, b, c)).card = 6 := by
  have e1 : s(a, b) ≠ s(b, c) := s_ne (by omega)
  have e2 : s(a, b) ≠ s(c, a) := s_ne (by omega)
  have e3 : s(b, c) ≠ s(c, a) := s_ne (by omega)
  simp only [triEls]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp [e1, e2]),
    Finset.card_pair (by simpa using e3)]

/-- Two triangles of an odd facial total-coloring with at most 10 colors share two colors. -/
lemma two_shared {φ : El → Fin 10} {t t' : ℕ × ℕ × ℕ}
    (r : ∀ x ∈ triEls t, ∀ y ∈ triEls t, φ x = φ y → x = y)
    (r' : ∀ x ∈ triEls t', ∀ y ∈ triEls t', φ x = φ y → x = y)
    (c : (triEls t).card = 6) (c' : (triEls t').card = 6) :
    1 < ((triEls t).image φ ∩ (triEls t').image φ).card := by
  have hA : ((triEls t).image φ).card = 6 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy e => r x hx y hy e), c]
  have hB : ((triEls t').image φ).card = 6 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy e => r' x hx y hy e), c']
  have hU : ((triEls t).image φ ∪ (triEls t').image φ).card ≤ 10 := by
    have := Finset.card_le_card (Finset.subset_univ ((triEls t).image φ ∪ (triEls t').image φ))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have := Finset.card_union_add_card_inter ((triEls t).image φ) ((triEls t').image φ)
  omega

theorem bowtie_lower (φ : El → Fin 10) : ¬ IsOddFacial bowtie φ := by
  intro h
  have r1 := tri_rainbow h (a := 0) (b := 3) (c := 4) (by simp [bowtie]) (by norm_num)
    (by norm_num) (by norm_num)
  have r2 := tri_rainbow h (a := 0) (b := 1) (c := 2) (by simp [bowtie]) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := two_shared r1 r2 (card_triEls (by norm_num) (by norm_num) (by norm_num))
    (card_triEls (by norm_num) (by norm_num) (by norm_num))
  have hpos : 0 < (((triEls (0, 3, 4)).image φ ∩ (triEls (0, 1, 2)).image φ).erase
      (φ (.v 0))).card := by
    have := Finset.pred_card_le_card_erase (s := (triEls (0, 3, 4)).image φ ∩
      (triEls (0, 1, 2)).image φ) (a := φ (.v 0))
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_erase, Finset.mem_inter] at hk
  obtain ⟨hk0, hkA, hkB⟩ := hk
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hkA
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hkB
  have hyz : y ≠ z := by
    rintro rfl
    have : y ∈ triEls (0, 3, 4) ∩ triEls (0, 1, 2) := Finset.mem_inter.2 ⟨hy, hz⟩
    rw [bowtie_inter, Finset.mem_singleton] at this
    exact hk0 (by rw [this])
  have hF : (outerEls bowtie).filter (fun x => φ x = φ y) = {y, z} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, bowtie_outer,
      Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hxk⟩
      · exact Or.inl (r1 x hx y hy hxk)
      · exact Or.inr (r2 x hx z hz (hxk.trans hzy.symm))
    · rintro (rfl | rfl)
      · exact ⟨Or.inl hy, rfl⟩
      · exact ⟨Or.inr hz, hzy⟩
  have := h.outer (φ y)
  rw [hF, Finset.card_pair hyz] at this
  rcases this with h | h
  · omega
  · exact absurd h (by decide)

theorem bridged_lower (φ : El → Fin 10) : ¬ IsOddFacial bridged φ := by
  intro h
  have r1 := tri_rainbow h (a := 3) (b := 4) (c := 5) (by simp [bridged]) (by norm_num)
    (by norm_num) (by norm_num)
  have r2 := tri_rainbow h (a := 0) (b := 1) (c := 2) (by simp [bridged]) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := two_shared r1 r2 (card_triEls (by norm_num) (by norm_num) (by norm_num))
    (card_triEls (by norm_num) (by norm_num) (by norm_num))
  have bridge : ∀ k ∈ (triEls (3, 4, 5)).image φ ∩ (triEls (0, 1, 2)).image φ,
      φ (.e s(0, 3)) = k := by
    intro k hk
    rw [Finset.mem_inter] at hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hk.1
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hk.2
    by_contra hne
    have hyz : y ≠ z := by
      rintro rfl
      have : y ∈ triEls (3, 4, 5) ∩ triEls (0, 1, 2) := Finset.mem_inter.2 ⟨hy, hz⟩
      rw [bridged_inter] at this
      simp at this
    have hF : (outerEls bridged).filter (fun x => φ x = φ y) = {y, z} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, bridged_outer,
        Finset.mem_union]
      constructor
      · rintro ⟨(hx | hx) | rfl, hxk⟩
        · exact Or.inl (r1 x hx y hy hxk)
        · exact Or.inr (r2 x hx z hz (hxk.trans hzy.symm))
        · exact absurd hxk hne
      · rintro (rfl | rfl)
        · exact ⟨Or.inl (Or.inl hy), rfl⟩
        · exact ⟨Or.inl (Or.inr hz), hzy⟩
    have := h.outer (φ y)
    rw [hF, Finset.card_pair hyz] at this
    rcases this with h | h
    · omega
    · exact absurd h (by decide)
  obtain ⟨k₁, h₁, k₂, h₂, h12⟩ := Finset.one_lt_card.1 h2
  exact h12 ((bridge k₁ h₁).symm.trans (bridge k₂ h₂))

lemma chi_eq_11 {M : OMap} (hG : Gen M) (hlow : ∀ φ : El → Fin 10, ¬ IsOddFacial M φ) :
    chi M = 11 := by
  refine le_antisymm (chi_le hG) ?_
  by_contra hlt
  push Not at hlt
  have hmem : chi M ∈ {k | ∃ φ : El → Fin k, IsOddFacial M φ} :=
    Nat.sInf_mem ⟨11, upper_bound hG⟩
  obtain ⟨φ, hφ⟩ := hmem
  exact hlow (Fin.castLE (by omega) ∘ φ) ((isOddFacial_comp (Fin.castLE_injective _)).2 hφ)

theorem chi_bowtie : chi bowtie = 11 := chi_eq_11 gen_bowtie bowtie_lower

theorem chi_bridged : chi bridged = 11 := chi_eq_11 gen_bridged bridged_lower

/-- **Czap, Problem 2.1, answered in the negative.** No connected outerplane graph with only
triangular internal faces has `χ''_o = 12`: every one has `χ''_o ≤ 11`, and the bowtie and two
triangles joined by a bridge attain 11. -/
theorem problem_2_1 :
    (¬ ∃ M, Gen M ∧ chi M = 12) ∧ (∀ M, Gen M → chi M ≤ 11) ∧ chi bowtie = 11 ∧
      chi bridged = 11 :=
  ⟨fun ⟨_, hG, h⟩ => by have := chi_le hG; omega, fun _ hG => chi_le hG, chi_bowtie,
    chi_bridged⟩

end CzapOddFacialTotalColoring
