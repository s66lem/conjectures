import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Identification index of non-symmetric caterpillars

R. Wang, *Graph identification index*, Utilitas Math. 125 (2025) 109–119, Problem 2.8
(Problem 2.9 in arXiv:2410.07019v1): determine `IDI(G)` for a non-symmetric caterpillar.

Answer: `IDI(G) = L = max_i L_i`, attained by ranking every spine vertex `1` and the leaves on
spine vertex `i` as `1, …, L_i`. Spine vertices are indexed `0, …, n - 1` here.
-/

namespace WangCaterpillarIDIndex


/-! ## Paper definitions -/

section Defs
variable {V : Type*} [Fintype V]

/-- Diameter: the largest graph distance between two vertices. -/
noncomputable def diam (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun p : V × V => G.dist p.1 p.2)

/-- The string of `v` under `f`: coordinate `d` is the rank sum of vertices at distance `d + 1`,
for distances `1, …, diam G`. -/
noncomputable def rankString (G : SimpleGraph V) (f : V → ℤ) (v : V) (d : Fin (diam G)) : ℤ :=
  ∑ w ∈ Finset.univ.filter (fun w => G.dist v w = d.1 + 1), f w

/-- `f` gives every vertex a distinct string. -/
def IsIDAssignment (G : SimpleGraph V) (f : V → ℤ) : Prop :=
  Function.Injective (rankString G f)

/-- The ID-index: the least number of distinct ranks of an ID assignment. -/
noncomputable def IDI (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : V → ℤ, (Finset.univ.image f).card = k ∧ IsIDAssignment G f}

/-- Rank sum at distance exactly `e` (any `e`, including `0`). -/
noncomputable def str (G : SimpleGraph V) (f : V → ℤ) (v : V) (e : ℕ) : ℤ :=
  ∑ w ∈ Finset.univ.filter (fun w => G.dist v w = e), f w

end Defs

/-! ## Caterpillars -/

variable {n : ℕ} {L : Fin n → ℕ}

/-- Spine vertex `i`, or leaf `r` on spine vertex `i`. -/
abbrev Vtx (n : ℕ) (L : Fin n → ℕ) := Fin n ⊕ Σ i : Fin n, Fin (L i)

/-- Spine edges `i ~ i + 1` and leaf edges `(i, r) ~ i`. -/
def R : Vtx n L → Vtx n L → Prop
  | .inl i, .inl j => j.val = i.val + 1
  | .inl i, .inr ⟨j, _⟩ => j.val = i.val
  | .inr _, .inl _ => False
  | .inr _, .inr _ => False

/-- The caterpillar with spine `0, …, n - 1` and `L i` leaves on spine vertex `i`. -/
def caterpillar (n : ℕ) (L : Fin n → ℕ) : SimpleGraph (Fin n ⊕ Σ i : Fin n, Fin (L i)) :=
  SimpleGraph.fromRel (R (n := n) (L := L))

/-- Wang's "symmetric": `L_j = L_{n+1-j}` for all `j` (1-indexed). -/
def IsPalindromic (L : Fin n → ℕ) : Prop := ∀ i : Fin n, L i = L i.rev

/-- Absolute difference on `ℕ`. -/
def ad (a b : ℕ) : ℕ := a - b + (b - a)

lemma ad_cast (a b : ℕ) : ((ad a b : ℕ) : ℤ) = |(a : ℤ) - b| := by
  unfold ad
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (show (a : ℤ) - b ≤ 0 by omega)]; omega
  · rw [abs_of_nonneg (show (0 : ℤ) ≤ (a : ℤ) - b by omega)]; omega

/-- Closed-form distance. -/
def D : Vtx n L → Vtx n L → ℕ
  | .inl i, .inl j => ad i.val j.val
  | .inl i, .inr ⟨j, _⟩ => ad i.val j.val + 1
  | .inr ⟨i, _⟩, .inl j => ad i.val j.val + 1
  | .inr ⟨i, r⟩, .inr ⟨j, s⟩ => if i.val = j.val ∧ r.val = s.val then 0 else ad i.val j.val + 2

lemma D_ss (a b : Fin n) :
    D (Sum.inl a : Vtx n L) (Sum.inl b) = a.val - b.val + (b.val - a.val) := rfl

lemma D_sl (a j : Fin n) (s : Fin (L j)) :
    D (Sum.inl a : Vtx n L) (Sum.inr ⟨j, s⟩) = a.val - j.val + (j.val - a.val) + 1 := rfl

lemma D_ls (k : Fin n) (r : Fin (L k)) (j : Fin n) :
    D (Sum.inr ⟨k, r⟩ : Vtx n L) (Sum.inl j) = k.val - j.val + (j.val - k.val) + 1 := rfl

lemma D_ll_spec (k j : Fin n) (r : Fin (L k)) (s : Fin (L j)) :
    (k.val = j.val ∧ r.val = s.val ∧ D (Sum.inr ⟨k, r⟩ : Vtx n L) (Sum.inr ⟨j, s⟩) = 0) ∨
      (¬(k.val = j.val ∧ r.val = s.val) ∧
        D (Sum.inr ⟨k, r⟩ : Vtx n L) (Sum.inr ⟨j, s⟩) = k.val - j.val + (j.val - k.val) + 2) := by
  by_cases h : k.val = j.val ∧ r.val = s.val
  · exact Or.inl ⟨h.1, h.2, if_pos h⟩
  · exact Or.inr ⟨h, if_neg h⟩

/-- One edge changes `D v ·` by at most one. -/
lemma lip_R (v x y : Vtx n L) (h : R x y) : D v y ≤ D v x + 1 ∧ D v x ≤ D v y + 1 := by
  rcases x with b | ⟨b, s⟩ <;> rcases y with c | ⟨c, w⟩
  · have h' : c.val = b.val + 1 := h
    rcases v with a | ⟨a, t⟩
    · have := D_ss (L := L) a b; have := D_ss (L := L) a c; omega
    · have := D_ls a t b; have := D_ls a t c; omega
  · have h' : c.val = b.val := h
    rcases v with a | ⟨a, t⟩
    · have := D_ss (L := L) a b; have := D_sl a c w; omega
    · have := D_ls a t b; have := D_ll_spec a c t w; omega
  · exact (show False from h).elim
  · exact (show False from h).elim

lemma leaf_ext {p q : Fin n} {t : Fin (L p)} {s : Fin (L q)} (h1 : p.val = q.val)
    (h2 : t.val = s.val) : (Sum.inr ⟨p, t⟩ : Vtx n L) = Sum.inr ⟨q, s⟩ := by
  obtain rfl : p = q := Fin.ext h1
  obtain rfl : t = s := Fin.ext h2
  rfl

lemma R_irrefl (u : Vtx n L) : ¬ R u u := by
  rcases u with a | ⟨p, t⟩ <;> simp [R]

lemma adj_of_R {w u : Vtx n L} (h : R w u) : (caterpillar n L).Adj w u :=
  ⟨by rintro rfl; exact R_irrefl _ h, Or.inl h⟩

lemma adj_of_R' {w u : Vtx n L} (h : R u w) : (caterpillar n L).Adj w u :=
  ⟨by rintro rfl; exact R_irrefl _ h, Or.inr h⟩

lemma spine_step (a x : Fin n) (h : a.val ≠ x.val) :
    ∃ y : Fin n, (caterpillar n L).Adj (.inl y) (.inl x) ∧ ad a.val y.val + 1 = ad a.val x.val := by
  have := a.isLt
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact ⟨⟨x - 1, by omega⟩, adj_of_R (show x.val = x.val - 1 + 1 by omega),
      by show ad a.val (x.val - 1) + 1 = ad a.val x.val; unfold ad; omega⟩
  · exact ⟨⟨x + 1, by omega⟩, adj_of_R' (show x.val + 1 = x.val + 1 from rfl),
      by show ad a.val (x.val + 1) + 1 = ad a.val x.val; unfold ad; omega⟩

/-- Exact distances from a potential: `F v = 0`, `F` is 1-Lipschitz on edges, and every `u ≠ v`
has a neighbour one step closer. -/
theorem reach_dist_of_potential {V : Type*} (G : SimpleGraph V) (v : V) (F : V → ℕ)
    (h0 : F v = 0) (hlip : ∀ x y, G.Adj x y → F y ≤ F x + 1)
    (hdesc : ∀ u, u ≠ v → ∃ w, G.Adj w u ∧ F w + 1 = F u) (u : V) :
    G.Reachable v u ∧ G.dist v u = F u := by
  have walk : ∀ m u, F u = m → ∃ p : G.Walk v u, p.length = m := by
    intro m
    induction m with
    | zero =>
      intro u hu
      by_cases h : u = v
      · subst h; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc u h; omega
    | succ m ih =>
      intro u hu
      have hne : u ≠ v := by rintro rfl; omega
      obtain ⟨w, hwu, hw⟩ := hdesc u hne
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hwu, by simp [hp]⟩
  have lower : ∀ a b (p : G.Walk a b), F b ≤ F a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih => simp only [SimpleGraph.Walk.length_cons]; have := hlip _ _ h; omega
  obtain ⟨p, hp⟩ := walk _ u rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have := lower _ _ q
  have := SimpleGraph.dist_le p
  exact ⟨p.reachable, by omega⟩

theorem cat_reach_dist (v u : Vtx n L) :
    (caterpillar n L).Reachable v u ∧ (caterpillar n L).dist v u = D v u := by
  apply reach_dist_of_potential _ v (D v)
  · rcases v with a | ⟨p, t⟩
    · have := D_ss (L := L) a a; omega
    · have := D_ll_spec p p t t; omega
  · intro x y hxy
    simp only [caterpillar, SimpleGraph.fromRel_adj] at hxy
    rcases hxy.2 with h | h
    · exact (lip_R v x y h).1
    · exact (lip_R v y x h).2
  · intro u huv
    rcases v with a | ⟨q, s⟩ <;> rcases u with x | ⟨p, t⟩
    · obtain ⟨y, hy, he⟩ := spine_step (L := L) a x (fun h => huv (by rw [Fin.ext h]))
      exact ⟨.inl y, hy, he⟩
    · exact ⟨.inl p, adj_of_R (show p.val = p.val from rfl), rfl⟩
    · by_cases hx : x.val = q.val
      · refine ⟨.inr ⟨q, s⟩, adj_of_R' (show q.val = x.val by omega), ?_⟩
        have := D_ll_spec q q s s; have := D_ls q s x; omega
      · obtain ⟨y, hy, he⟩ := spine_step (L := L) q x (fun h => hx h.symm)
        exact ⟨.inl y, hy, by simp only [D]; omega⟩
    · have hne : ¬ (q.val = p.val ∧ s.val = t.val) := fun h => huv (leaf_ext h.1.symm h.2.symm)
      refine ⟨.inl p, adj_of_R (show p.val = p.val from rfl), ?_⟩
      have := D_ll_spec q p s t; have := D_ls q s p; omega

theorem caterpillar_connected (hn : 0 < n) : (caterpillar n L).Connected := by
  have : Nonempty (Vtx n L) := ⟨.inl ⟨0, hn⟩⟩
  exact SimpleGraph.Connected.mk fun v u => (cat_reach_dist v u).1

/-- The graph distance is the closed form `D`. -/
theorem caterpillar_dist (v u : Vtx n L) : (caterpillar n L).dist v u = D v u :=
  (cat_reach_dist v u).2

theorem caterpillar_dist_self (v : Vtx n L) : (caterpillar n L).dist v v = 0 :=
  SimpleGraph.dist_self

theorem caterpillar_dist_spine (i j : Fin n) :
    ((caterpillar n L).dist (.inl i) (.inl j) : ℤ) = |(i.val : ℤ) - j.val| := by
  rw [caterpillar_dist]; exact ad_cast _ _

theorem caterpillar_dist_spine_leaf (i j : Fin n) (s : Fin (L j)) :
    ((caterpillar n L).dist (.inl i) (.inr ⟨j, s⟩) : ℤ) = |(i.val : ℤ) - j.val| + 1 := by
  rw [caterpillar_dist]
  show ((ad i.val j.val + 1 : ℕ) : ℤ) = _
  rw [Nat.cast_add, ad_cast, Nat.cast_one]

theorem caterpillar_dist_leaf_leaf (i j : Fin n) (r : Fin (L i)) (s : Fin (L j))
    (h : (⟨i, r⟩ : Σ i : Fin n, Fin (L i)) ≠ ⟨j, s⟩) :
    ((caterpillar n L).dist (.inr ⟨i, r⟩) (.inr ⟨j, s⟩) : ℤ) = |(i.val : ℤ) - j.val| + 2 := by
  rw [caterpillar_dist]
  show (((if i.val = j.val ∧ r.val = s.val then 0 else ad i.val j.val + 2 : ℕ)) : ℤ) = _
  rw [if_neg (show ¬(i.val = j.val ∧ r.val = s.val) from
      fun hc => h (Sum.inr_injective (leaf_ext (L := L) hc.1 hc.2))), Nat.cast_add,
    ad_cast, Nat.cast_ofNat]

lemma D_le (v w : Vtx n L) : D v w ≤ n + 1 := by
  rcases v with a | ⟨a, r⟩ <;> rcases w with b | ⟨b, s⟩ <;>
    (have := a.isLt; have := b.isLt; simp only [D, ad]; (try split_ifs) <;> omega)

theorem caterpillar_diam (hn2 : 2 ≤ n) (h0 : 0 < L ⟨0, by omega⟩)
    (hlast : 0 < L ⟨n - 1, by omega⟩) : diam (caterpillar n L) = n + 1 := by
  unfold diam
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [caterpillar_dist]
    exact D_le p.1 p.2
  · have hd : (caterpillar n L).dist (Sum.inr ⟨⟨0, by omega⟩, ⟨0, h0⟩⟩)
        (Sum.inr ⟨⟨n - 1, by omega⟩, ⟨0, hlast⟩⟩) = n + 1 := by
      rw [caterpillar_dist]
      show (if (0 = n - 1 ∧ 0 = 0) then 0 else ad 0 (n - 1) + 2) = n + 1
      split_ifs with h
      · omega
      · unfold ad; omega
    rw [← hd]
    exact Finset.le_sup (f := fun p : Vtx n L × Vtx n L => (caterpillar n L).dist p.1 p.2)
      (b := (Sum.inr ⟨⟨0, by omega⟩, ⟨0, h0⟩⟩, Sum.inr ⟨⟨n - 1, by omega⟩, ⟨0, hlast⟩⟩))
      (Finset.mem_univ _)

/-! ## Strings in a caterpillar -/

lemma str_eq (f : Vtx n L → ℤ) (v : Vtx n L) (e : ℕ) :
    str (caterpillar n L) f v e = ∑ w, if D v w = e then f w else 0 := by
  unfold str
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun w _ => by rw [caterpillar_dist]

lemma str_cat_zero (f : Vtx n L → ℤ) (v : Vtx n L) : str (caterpillar n L) f v 0 = f v := by
  unfold str
  refine Finset.sum_eq_single_of_mem v (by simp) fun w hw hne => ?_
  rw [Finset.mem_filter, (cat_reach_dist v w).1.dist_eq_zero_iff] at hw
  exact absurd hw.2.symm hne

/-- Two leaves on the same spine vertex agree at every distance other than `0` and `2`. -/
lemma twin_str (f : Vtx n L → ℤ) (k : Fin n) (r r' : Fin (L k)) (e : ℕ) (he0 : e ≠ 0)
    (he2 : e ≠ 2) :
    str (caterpillar n L) f (.inr ⟨k, r⟩) e = str (caterpillar n L) f (.inr ⟨k, r'⟩) e := by
  rw [str_eq, str_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases w with j | ⟨j, s⟩ <;> simp only [D, ad] <;> (try split_ifs) <;> first | rfl | omega

lemma twin_str2 (f : Vtx n L → ℤ) (k : Fin n) (r r' : Fin (L k)) :
    str (caterpillar n L) f (.inr ⟨k, r⟩) 2 + f (.inr ⟨k, r⟩) =
      str (caterpillar n L) f (.inr ⟨k, r'⟩) 2 + f (.inr ⟨k, r'⟩) := by
  rw [← str_cat_zero f (.inr ⟨k, r⟩), ← str_cat_zero f (.inr ⟨k, r'⟩), str_eq, str_eq, str_eq,
    str_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases w with j | ⟨j, s⟩ <;> simp only [D, ad] <;> (try split_ifs) <;> first | rfl | omega

/-- For `e ≥ 3`, a leaf's coordinate `e` equals its spine vertex's coordinate `e - 1`. -/
lemma str_leaf_shift (f : Vtx n L → ℤ) (k : Fin n) (r : Fin (L k)) (t : ℕ) (ht : 1 ≤ t) :
    str (caterpillar n L) f (.inr ⟨k, r⟩) (t + 2) = str (caterpillar n L) f (.inl k) (t + 1) := by
  rw [str_eq, str_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases w with j | ⟨j, s⟩
  · exact if_congr (by have := D_ls k r j; have := D_ss (L := L) k j; omega) rfl rfl
  · exact if_congr (by have := D_ll_spec k j r s; have := D_sl k j s; omega) rfl rfl

lemma str_leaf_one (f : Vtx n L → ℤ) (k : Fin n) (r : Fin (L k)) :
    str (caterpillar n L) f (.inr ⟨k, r⟩) 1 = f (.inl k) := by
  rw [str_eq, Finset.sum_eq_single (Sum.inl k)]
  · exact if_pos (by show ad k.val k.val + 1 = 1; unfold ad; omega)
  · intro w _ hw
    rcases w with j | ⟨j, s⟩
    · have : k.val ≠ j.val := fun h => hw (by rw [Fin.ext h])
      exact if_neg (by have := D_ls k r j; omega)
    · exact if_neg (by have := D_ll_spec k j r s; omega)
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Lower bound -/

lemma twin_rank_ne (f : Vtx n L → ℤ) (hf : IsIDAssignment (caterpillar n L) f) (k : Fin n)
    (r r' : Fin (L k)) (hrr : r ≠ r') : f (.inr ⟨k, r⟩) ≠ f (.inr ⟨k, r'⟩) := by
  intro hfeq
  apply hrr
  have heq : rankString (caterpillar n L) f (.inr ⟨k, r⟩) =
      rankString (caterpillar n L) f (.inr ⟨k, r'⟩) := by
    funext d
    show str (caterpillar n L) f _ (d.1 + 1) = str (caterpillar n L) f _ (d.1 + 1)
    by_cases hd : d.1 + 1 = 2
    · rw [hd]; have := twin_str2 f k r r'; linarith
    · exact twin_str f k r r' _ (by omega) hd
  exact eq_of_heq (Sigma.mk.inj (Sum.inr_injective (hf heq))).2

lemma sup_le_card (f : Vtx n L → ℤ) (hf : IsIDAssignment (caterpillar n L) f) :
    Finset.univ.sup L ≤ (Finset.univ.image f).card := by
  refine Finset.sup_le fun i _ => ?_
  have hinj : Function.Injective (fun r : Fin (L i) => f (.inr ⟨i, r⟩)) := fun r r' h => by
    by_contra hne
    exact twin_rank_ne f hf i r r' hne h
  calc L i = (Finset.univ.image fun r : Fin (L i) => f (.inr ⟨i, r⟩)).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card (by
        intro z hz
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)

/-- Leaves on one spine vertex need distinct ranks, so `IDI ≥ max L_i` (and `IDI ≥ 1`). -/
theorem idi_lower_bound (hn : 0 < n) (hex : ∃ f, IsIDAssignment (caterpillar n L) f) :
    1 ≤ IDI (caterpillar n L) ∧ Finset.univ.sup L ≤ IDI (caterpillar n L) := by
  obtain ⟨f, hf⟩ := hex
  have hmem : IDI (caterpillar n L) ∈ {k : ℕ | ∃ g : Vtx n L → ℤ,
      (Finset.univ.image g).card = k ∧ IsIDAssignment (caterpillar n L) g} :=
    Nat.sInf_mem ⟨_, f, rfl, hf⟩
  obtain ⟨g, hg, hgid⟩ := hmem
  rw [← hg]
  exact ⟨Finset.card_pos.mpr ⟨g (.inl ⟨0, hn⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    sup_le_card g hgid⟩

/-! ## Spine strings of the canonical assignment -/

/-- Spine vertices rank `1`; leaf `r` on any spine vertex ranks `r + 1`. -/
def canonicalAssignment (L : Fin n → ℕ) : Vtx n L → ℤ
  | .inl _ => 1
  | .inr ⟨_, r⟩ => (r.val : ℤ) + 1

/-- Rank sum `1 + ⋯ + m` of `m` leaves. -/
def lamOf (m : ℕ) : ℤ := ∑ r : Fin m, ((r.val : ℤ) + 1)

def lam (L : Fin n → ℕ) (j : Fin n) : ℤ := lamOf (L j)

def oneFn (n : ℕ) : Fin n → ℤ := fun _ => 1

/-- Extension of `g` by zero from `{0, …, n - 1}` to `ℤ`. -/
def ext0 (g : Fin n → ℤ) (z : ℤ) : ℤ := ∑ j : Fin n, if (j.val : ℤ) = z then g j else 0

/-- Sum of `g j` over spine vertices `j` at spine distance `t` from `k`. -/
def cnt (g : Fin n → ℤ) (k : Fin n) (t : ℕ) : ℤ :=
  ∑ j : Fin n, if ad k.val j.val = t then g j else 0

lemma lamOf_succ (m : ℕ) : lamOf (m + 1) = lamOf m + ((m : ℤ) + 1) := by
  unfold lamOf
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

lemma lamOf_nonneg (m : ℕ) : 0 ≤ lamOf m :=
  Finset.sum_nonneg fun r _ => by positivity

lemma lamOf_pos {m : ℕ} (h : 0 < m) : 0 < lamOf m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [lamOf_succ]
  have := lamOf_nonneg m'
  have := (Nat.cast_nonneg m' : (0 : ℤ) ≤ m')
  linarith

lemma lamOf_injective : Function.Injective lamOf :=
  (strictMono_nat_of_lt_succ fun m => by
    rw [lamOf_succ]; have := (Nat.cast_nonneg m : (0 : ℤ) ≤ m); linarith).injective

lemma ext0_of (g : Fin n → ℤ) (j : Fin n) {z : ℤ} (h : (j.val : ℤ) = z) : ext0 g z = g j := by
  unfold ext0
  rw [Finset.sum_eq_single j]
  · exact if_pos h
  · intro i _ hi
    exact if_neg (fun h' => hi (Fin.ext (by omega)))
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma ext0_out (g : Fin n → ℤ) (z : ℤ) (h : z < 0 ∨ (n : ℤ) ≤ z) : ext0 g z = 0 :=
  Finset.sum_eq_zero fun j _ => if_neg (by have := j.isLt; omega)

lemma ext0_nonneg (g : Fin n → ℤ) (hg : ∀ j, 0 ≤ g j) (z : ℤ) : 0 ≤ ext0 g z :=
  Finset.sum_nonneg fun j _ => by split_ifs; exacts [hg j, le_rfl]

lemma ext0_one_of (z : ℤ) (h : 0 ≤ z ∧ z < n) : ext0 (oneFn n) z = 1 :=
  ext0_of (oneFn n) ⟨z.toNat, by omega⟩ (by show ((z.toNat : ℕ) : ℤ) = z; omega)

lemma ext0_one_rev (z : ℤ) : ext0 (oneFn n) ((n : ℤ) - 1 - z) = ext0 (oneFn n) z := by
  by_cases h : 0 ≤ z ∧ z < n
  · rw [ext0_one_of ((n : ℤ) - 1 - z) (by omega), ext0_one_of z h]
  · rw [ext0_out (oneFn n) z (by omega), ext0_out (oneFn n) ((n : ℤ) - 1 - z) (by omega)]

lemma cnt_zero (g : Fin n → ℤ) (k : Fin n) : cnt g k 0 = g k := by
  rw [← ext0_of g k rfl]
  unfold cnt ext0
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ad
  split_ifs <;> first | rfl | omega

lemma cnt_pos (g : Fin n → ℤ) (k : Fin n) (t : ℕ) (ht : 1 ≤ t) :
    cnt g k t = ext0 g ((k.val : ℤ) - (t : ℤ)) + ext0 g ((k.val : ℤ) + (t : ℤ)) := by
  unfold cnt ext0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ad
  split_ifs <;> omega

lemma str_spine (k : Fin n) (t : ℕ) :
    str (caterpillar n L) (canonicalAssignment L) (.inl k) (t + 1) =
      cnt (oneFn n) k (t + 1) + cnt (lam L) k t := by
  rw [str_eq, Fintype.sum_sum_type, Fintype.sum_sigma]
  refine congrArg₂ (· + ·) rfl ?_
  unfold cnt
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ad k.val j.val = t
  · rw [if_pos h]
    exact Finset.sum_congr rfl fun r _ => if_pos (show ad k.val j.val + 1 = t + 1 by omega)
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun r _ => if_neg (show ¬ ad k.val j.val + 1 = t + 1 by omega)

/-- `S_{t+1}(s_k) = σ_{t+1}(k) + λ_{k-t} + λ_{k+t}` for `t ≥ 1`. -/
lemma str_spine_closed (k : Fin n) (t : ℕ) (ht : 1 ≤ t) :
    str (caterpillar n L) (canonicalAssignment L) (.inl k) (t + 1) =
      ext0 (oneFn n) ((k.val : ℤ) - ((t + 1 : ℕ) : ℤ)) +
        ext0 (oneFn n) ((k.val : ℤ) + ((t + 1 : ℕ) : ℤ)) +
        ext0 (lam L) ((k.val : ℤ) - (t : ℤ)) + ext0 (lam L) ((k.val : ℤ) + (t : ℤ)) := by
  rw [str_spine, cnt_pos _ _ (t + 1) (by omega), cnt_pos _ _ t ht]
  ring

lemma spine_one_ge (hn2 : 2 ≤ n) (h0 : 0 < L ⟨0, by omega⟩) (hlast : 0 < L ⟨n - 1, by omega⟩)
    (k : Fin n) : 2 ≤ str (caterpillar n L) (canonicalAssignment L) (.inl k) 1 := by
  have h : str (caterpillar n L) (canonicalAssignment L) (.inl k) 1 =
      cnt (oneFn n) k 1 + cnt (lam L) k 0 := str_spine k 0
  rw [h, cnt_pos _ _ 1 le_rfl, cnt_zero]
  have := k.isLt
  have a1 := ext0_nonneg (oneFn n) (fun _ => zero_le_one) ((k.val : ℤ) - ((1 : ℕ) : ℤ))
  have a2 := ext0_nonneg (oneFn n) (fun _ => zero_le_one) ((k.val : ℤ) + ((1 : ℕ) : ℤ))
  have a3 : 0 ≤ lam L k := lamOf_nonneg _
  rcases (by omega : k.val = 0 ∨ k.val = n - 1 ∨ (1 ≤ k.val ∧ k.val + 1 < n)) with hk | hk | hk
  · have b1 : ext0 (oneFn n) ((k.val : ℤ) + ((1 : ℕ) : ℤ)) = 1 := ext0_one_of _ (by omega)
    have b2 : 0 < lam L k := by
      rw [show k = ⟨0, by omega⟩ from Fin.ext hk]; exact lamOf_pos h0
    omega
  · have b1 : ext0 (oneFn n) ((k.val : ℤ) - ((1 : ℕ) : ℤ)) = 1 := ext0_one_of _ (by omega)
    have b2 : 0 < lam L k := by
      rw [show k = ⟨n - 1, by omega⟩ from Fin.ext hk]; exact lamOf_pos hlast
    omega
  · have b1 : ext0 (oneFn n) ((k.val : ℤ) - ((1 : ℕ) : ℤ)) = 1 := ext0_one_of _ (by omega)
    have b2 : ext0 (oneFn n) ((k.val : ℤ) + ((1 : ℕ) : ℤ)) = 1 := ext0_one_of _ (by omega)
    omega

/-- Coordinate `t + 1` of `s_k` is positive when `t` is the spine eccentricity of `k`. -/
lemma spine_pos (hn2 : 2 ≤ n) (h0 : 0 < L ⟨0, by omega⟩) (hlast : 0 < L ⟨n - 1, by omega⟩)
    (k : Fin n) (t : ℕ) (ht : 1 ≤ t) (hk : t = k.val ∨ k.val + t = n - 1) :
    0 < str (caterpillar n L) (canonicalAssignment L) (.inl k) (t + 1) := by
  rw [str_spine_closed k t ht]
  have a1 := ext0_nonneg (oneFn n) (fun _ => zero_le_one) ((k.val : ℤ) - ((t + 1 : ℕ) : ℤ))
  have a2 := ext0_nonneg (oneFn n) (fun _ => zero_le_one) ((k.val : ℤ) + ((t + 1 : ℕ) : ℤ))
  have a3 := ext0_nonneg (lam L) (fun _ => lamOf_nonneg _) ((k.val : ℤ) - (t : ℤ))
  have a4 := ext0_nonneg (lam L) (fun _ => lamOf_nonneg _) ((k.val : ℤ) + (t : ℤ))
  rcases hk with hk | hk
  · have b : ext0 (lam L) ((k.val : ℤ) - (t : ℤ)) = lam L ⟨0, by omega⟩ :=
      ext0_of _ _ (by show ((0 : ℕ) : ℤ) = _; omega)
    have hp : 0 < lam L ⟨0, by omega⟩ := lamOf_pos h0
    omega
  · have b : ext0 (lam L) ((k.val : ℤ) + (t : ℤ)) = lam L ⟨n - 1, by omega⟩ :=
      ext0_of _ _ (by show ((n - 1 : ℕ) : ℤ) = _; omega)
    have hp : 0 < lam L ⟨n - 1, by omega⟩ := lamOf_pos hlast
    omega

/-- Coordinate `t + 1` of `s_k` vanishes beyond the eccentricity of `s_k`. -/
lemma spine_zero (k : Fin n) (t : ℕ) (h1 : k.val < t) (h2 : n ≤ k.val + t) :
    str (caterpillar n L) (canonicalAssignment L) (.inl k) (t + 1) = 0 := by
  have a1 : ext0 (oneFn n) ((k.val : ℤ) - ((t + 1 : ℕ) : ℤ)) = 0 := ext0_out _ _ (by omega)
  have a2 : ext0 (oneFn n) ((k.val : ℤ) + ((t + 1 : ℕ) : ℤ)) = 0 := ext0_out _ _ (by omega)
  have a3 : ext0 (lam L) ((k.val : ℤ) - (t : ℤ)) = 0 := ext0_out _ _ (by omega)
  have a4 : ext0 (lam L) ((k.val : ℤ) + (t : ℤ)) = 0 := ext0_out _ _ (by omega)
  rw [str_spine_closed k t (by omega)]
  omega

/-! ## The two-reflection lemma -/

/-- A finitely supported `c : ℤ → ℤ`, antisymmetric about `N / 2` and about `k` (away from `k`)
with `2k < N`, vanishes. -/
theorem two_reflection_lemma (c : ℤ → ℤ) (N k lo hi : ℤ) (hk : 2 * k < N)
    (hsupp : ∀ j, j < lo ∨ hi < j → c j = 0) (h1 : ∀ j, c (N - j) = -c j)
    (h2 : ∀ j, j ≠ k → c (2 * k - j) = -c j) : ∀ j, c j = 0 := by
  have step : ∀ j, j ≠ k → c (j + (N - 2 * k)) = c j := by
    intro j hj
    rw [show j + (N - 2 * k) = N - (2 * k - j) by ring, h1, h2 j hj, neg_neg]
  have up : ∀ m : ℕ, ∀ j, k < j → c (j + (m : ℤ) * (N - 2 * k)) = c j := by
    intro m
    induction m with
    | zero => intro j _; simp
    | succ m ih =>
      intro j hj
      have hm : (0 : ℤ) ≤ (m : ℤ) * (N - 2 * k) := mul_nonneg (Nat.cast_nonneg m) (by omega)
      rw [show j + ((m + 1 : ℕ) : ℤ) * (N - 2 * k) = (j + (m : ℤ) * (N - 2 * k)) + (N - 2 * k) by
        push_cast; ring, step (j + (m : ℤ) * (N - 2 * k)) (by intro h; linarith), ih j hj]
  have down : ∀ m : ℕ, ∀ j, j ≤ k → c (j - (m : ℤ) * (N - 2 * k)) = c j := by
    intro m
    induction m with
    | zero => intro j _; simp
    | succ m ih =>
      intro j hj
      have hm : (0 : ℤ) ≤ (m : ℤ) * (N - 2 * k) := mul_nonneg (Nat.cast_nonneg m) (by omega)
      have := step (j - ((m + 1 : ℕ) : ℤ) * (N - 2 * k)) (by push_cast; intro h; linarith)
      rw [show j - ((m + 1 : ℕ) : ℤ) * (N - 2 * k) + (N - 2 * k) = j - (m : ℤ) * (N - 2 * k) by
        push_cast; ring, ih j hj] at this
      exact this.symm
  intro j
  rcases le_or_gt j k with hj | hj
  · have hmp : (((j - lo).toNat + 1 : ℕ) : ℤ) ≤ (((j - lo).toNat + 1 : ℕ) : ℤ) * (N - 2 * k) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)
    have hT : j - lo < (((j - lo).toNat + 1 : ℕ) : ℤ) := by omega
    rw [← down ((j - lo).toNat + 1) j hj]
    exact hsupp _ (Or.inl (by linarith))
  · have hmp : (((hi - j).toNat + 1 : ℕ) : ℤ) ≤ (((hi - j).toNat + 1 : ℕ) : ℤ) * (N - 2 * k) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)
    have hT : hi - j < (((hi - j).toNat + 1 : ℕ) : ℤ) := by omega
    rw [← up ((hi - j).toNat + 1) j hj]
    exact hsupp _ (Or.inr (by linarith))

/-! ## Separating spine vertices -/

/-- `λ_z - λ_{n-1-z}` on `ℤ`, with `λ` extended by zero. -/
def cdiff (L : Fin n → ℕ) (z : ℤ) : ℤ := ext0 (lam L) z - ext0 (lam L) ((n : ℤ) - 1 - z)

/-- Mirror spine vertices with equal strings force a palindromic leaf sequence. -/
lemma mirror (k k' : Fin n) (hsum : k.val + k'.val = n - 1) (hlt : k.val < k'.val)
    (h : ∀ t, 1 ≤ t → t + 1 ≤ n →
      str (caterpillar n L) (canonicalAssignment L) (.inl k) (t + 1) =
        str (caterpillar n L) (canonicalAssignment L) (.inl k') (t + 1)) :
    IsPalindromic L := by
  have hk' := k'.isLt
  have key : ∀ t : ℕ, 1 ≤ t → cdiff L ((k.val : ℤ) - (t : ℤ)) + cdiff L ((k.val : ℤ) + (t : ℤ)) = 0 := by
    intro t ht
    unfold cdiff
    by_cases htn : t + 1 ≤ n
    · have e := h t ht htn
      rw [str_spine_closed k t ht, str_spine_closed k' t ht] at e
      have e1 : ext0 (oneFn n) ((k'.val : ℤ) - ((t + 1 : ℕ) : ℤ)) =
          ext0 (oneFn n) ((k.val : ℤ) + ((t + 1 : ℕ) : ℤ)) := by
        rw [← ext0_one_rev ((k.val : ℤ) + ((t + 1 : ℕ) : ℤ))]
        exact congrArg (ext0 (oneFn n)) (by omega)
      have e2 : ext0 (oneFn n) ((k'.val : ℤ) + ((t + 1 : ℕ) : ℤ)) =
          ext0 (oneFn n) ((k.val : ℤ) - ((t + 1 : ℕ) : ℤ)) := by
        rw [← ext0_one_rev ((k.val : ℤ) - ((t + 1 : ℕ) : ℤ))]
        exact congrArg (ext0 (oneFn n)) (by omega)
      have e3 : ext0 (lam L) ((k'.val : ℤ) - (t : ℤ)) =
          ext0 (lam L) ((n : ℤ) - 1 - ((k.val : ℤ) + (t : ℤ))) :=
        congrArg (ext0 (lam L)) (by omega)
      have e4 : ext0 (lam L) ((k'.val : ℤ) + (t : ℤ)) =
          ext0 (lam L) ((n : ℤ) - 1 - ((k.val : ℤ) - (t : ℤ))) :=
        congrArg (ext0 (lam L)) (by omega)
      linarith
    · have a1 : ext0 (lam L) ((k.val : ℤ) - (t : ℤ)) = 0 := ext0_out _ _ (by omega)
      have a2 : ext0 (lam L) ((n : ℤ) - 1 - ((k.val : ℤ) - (t : ℤ))) = 0 :=
        ext0_out _ _ (by omega)
      have a3 : ext0 (lam L) ((k.val : ℤ) + (t : ℤ)) = 0 := ext0_out _ _ (by omega)
      have a4 : ext0 (lam L) ((n : ℤ) - 1 - ((k.val : ℤ) + (t : ℤ))) = 0 :=
        ext0_out _ _ (by omega)
      linarith
  have supp : ∀ j, j < 0 ∨ (n : ℤ) - 1 < j → cdiff L j = 0 := by
    intro j hj
    unfold cdiff
    have := ext0_out (lam L) j (by omega)
    have := ext0_out (lam L) ((n : ℤ) - 1 - j) (by omega)
    linarith
  have h1 : ∀ j, cdiff L ((n : ℤ) - 1 - j) = -cdiff L j := by
    intro j
    unfold cdiff
    rw [show (n : ℤ) - 1 - ((n : ℤ) - 1 - j) = j by ring]
    ring
  have h2 : ∀ j, j ≠ (k.val : ℤ) → cdiff L (2 * (k.val : ℤ) - j) = -cdiff L j := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hlt' | hgt
    · have := key ((k.val : ℤ) - j).toNat (by omega)
      rw [show (k.val : ℤ) - (((k.val : ℤ) - j).toNat : ℤ) = j by omega,
        show (k.val : ℤ) + (((k.val : ℤ) - j).toNat : ℤ) = 2 * (k.val : ℤ) - j by omega] at this
      linarith
    · have := key (j - (k.val : ℤ)).toNat (by omega)
      rw [show (k.val : ℤ) - ((j - (k.val : ℤ)).toNat : ℤ) = 2 * (k.val : ℤ) - j by omega,
        show (k.val : ℤ) + ((j - (k.val : ℤ)).toNat : ℤ) = j by omega] at this
      linarith
  have hc := two_reflection_lemma (cdiff L) ((n : ℤ) - 1) k.val 0 ((n : ℤ) - 1) (by omega)
    supp h1 h2
  intro i
  have hi := hc i.val
  have hi' := i.isLt
  unfold cdiff at hi
  have a1 : ext0 (lam L) (i.val : ℤ) = lam L i := ext0_of _ i rfl
  have a2 : ext0 (lam L) ((n : ℤ) - 1 - (i.val : ℤ)) = lam L i.rev :=
    ext0_of _ i.rev (by rw [Fin.val_rev]; omega)
  have h3 : lam L i = lam L i.rev := by linarith
  exact lamOf_injective h3

/-- Spine vertices with equal coordinates `2, …, n` coincide. -/
lemma spine_eq (hn2 : 2 ≤ n) (h0 : 0 < L ⟨0, by omega⟩) (hlast : 0 < L ⟨n - 1, by omega⟩)
    (hns : ¬ IsPalindromic L) (k k' : Fin n)
    (h : ∀ t, 1 ≤ t → t + 1 ≤ n →
      str (caterpillar n L) (canonicalAssignment L) (.inl k) (t + 1) =
        str (caterpillar n L) (canonicalAssignment L) (.inl k') (t + 1)) : k = k' := by
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, k.val ≤ m ∧ n - 1 - k.val ≤ m ∧
      (m = k.val ∨ m = n - 1 - k.val) :=
    ⟨max k.val (n - 1 - k.val), le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  obtain ⟨m', hm1', hm2', hm3'⟩ : ∃ m, k'.val ≤ m ∧ n - 1 - k'.val ≤ m ∧
      (m = k'.val ∨ m = n - 1 - k'.val) :=
    ⟨max k'.val (n - 1 - k'.val), le_max_left _ _, le_max_right _ _, max_choice _ _⟩
  have hk := k.isLt
  have hk' := k'.isLt
  have hmm : m = m' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have e := h m' (by omega) (by omega)
      rw [spine_zero k m' (by omega) (by omega)] at e
      have := spine_pos hn2 h0 hlast k' m' (by omega) (by omega)
      omega
    · have e := h m (by omega) (by omega)
      rw [spine_zero k' m (by omega) (by omega)] at e
      have := spine_pos hn2 h0 hlast k m (by omega) (by omega)
      omega
  by_contra hne
  have hne' : k.val ≠ k'.val := fun h' => hne (Fin.ext h')
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · exact hns (mirror k k' (by omega) hlt h)
  · exact hns (mirror k' k (by omega) hlt fun t h1 h2 => (h t h1 h2).symm)

/-! ## Upper bound and main theorem -/

lemma two_le_of_not_palindromic (hns : ¬ IsPalindromic L) : 2 ≤ n := by
  by_contra h
  apply hns
  intro i
  have := i.isLt
  congr 1
  apply Fin.ext
  rw [Fin.val_rev]
  omega

/-- The canonical assignment uses exactly `max L_i` ranks. -/
lemma canonicalAssignment_card (hn : 0 < n) (h0 : 0 < L ⟨0, hn⟩) :
    (Finset.univ.image (canonicalAssignment L)).card = Finset.univ.sup L := by
  have hm : L ⟨0, hn⟩ ≤ Finset.univ.sup L := Finset.le_sup (Finset.mem_univ _)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ L
  have himg : Finset.univ.image (canonicalAssignment L) =
      (Finset.range (Finset.univ.sup L)).image (fun q : ℕ => (q : ℤ) + 1) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      rcases w with j | ⟨j, r⟩
      · exact ⟨0, by omega, by norm_num [canonicalAssignment]⟩
      · have := Finset.le_sup (f := L) (Finset.mem_univ j)
        have := r.isLt
        exact ⟨r.val, by omega, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨.inr ⟨i0, ⟨q, by omega⟩⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective _ (fun a b hab => by
    have h' : (a : ℤ) + 1 = (b : ℤ) + 1 := hab
    omega), Finset.card_range]

/-- For a non-symmetric caterpillar the canonical assignment separates all vertices. -/
theorem canonicalAssignment_isID (hn2 : 2 ≤ n) (h0 : 0 < L ⟨0, by omega⟩)
    (hlast : 0 < L ⟨n - 1, by omega⟩) (hns : ¬ IsPalindromic L) :
    IsIDAssignment (caterpillar n L) (canonicalAssignment L) := by
  have hS : ∀ x y, rankString (caterpillar n L) (canonicalAssignment L) x =
      rankString (caterpillar n L) (canonicalAssignment L) y → ∀ e, 1 ≤ e → e ≤ n + 1 →
        str (caterpillar n L) (canonicalAssignment L) x e =
          str (caterpillar n L) (canonicalAssignment L) y e := by
    intro x y hxy e h1 h2
    have h' : str (caterpillar n L) (canonicalAssignment L) x (e - 1 + 1) =
        str (caterpillar n L) (canonicalAssignment L) y (e - 1 + 1) :=
      congrFun hxy ⟨e - 1, by rw [caterpillar_diam hn2 h0 hlast]; omega⟩
    rwa [Nat.sub_add_cancel h1] at h'
  intro x y hxy
  have hs := hS x y hxy
  rcases x with k | ⟨k, r⟩ <;> rcases y with k' | ⟨k', r'⟩
  · exact congrArg Sum.inl
      (spine_eq hn2 h0 hlast hns k k' fun t _ h2 => hs (t + 1) (by omega) (by omega))
  · have h := hs 1 le_rfl (by omega)
    rw [str_leaf_one] at h
    have := spine_one_ge hn2 h0 hlast k
    have hc : canonicalAssignment L (.inl k') = 1 := rfl
    exfalso; omega
  · have h := hs 1 le_rfl (by omega)
    rw [str_leaf_one] at h
    have := spine_one_ge hn2 h0 hlast k'
    have hc : canonicalAssignment L (.inl k) = 1 := rfl
    exfalso; omega
  · have hk : k = k' := spine_eq hn2 h0 hlast hns k k' fun t h1 h2 => by
      rw [← str_leaf_shift _ k r t h1, ← str_leaf_shift _ k' r' t h1]
      exact hs (t + 2) (by omega) (by omega)
    subst hk
    have h2 := hs 2 (by omega) (by omega)
    have tw := twin_str2 (canonicalAssignment L) k r r'
    have h3 : canonicalAssignment L (.inr ⟨k, r⟩) = canonicalAssignment L (.inr ⟨k, r'⟩) := by
      linarith
    have h4 : (r.val : ℤ) + 1 = (r'.val : ℤ) + 1 := h3
    have hr : r = r' := Fin.ext (by omega)
    rw [hr]

/-- **Wang, Problem 2.8.** Every non-symmetric caterpillar has `IDI(G) = max_i L_i`. -/
theorem wang_problem_2_8 (n : ℕ) (hn : 0 < n) (L : Fin n → ℕ) (h0 : 0 < L ⟨0, hn⟩)
    (hlast : 0 < L ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (hns : ¬ IsPalindromic L) :
    IDI (caterpillar n L) = Finset.univ.sup L := by
  have hn2 := two_le_of_not_palindromic hns
  have hid := canonicalAssignment_isID hn2 h0 hlast hns
  apply le_antisymm
  · exact Nat.sInf_le (show ∃ f : Vtx n L → ℤ, (Finset.univ.image f).card = Finset.univ.sup L ∧
      IsIDAssignment (caterpillar n L) f from ⟨_, canonicalAssignment_card hn h0, hid⟩)
  · exact (idi_lower_bound hn ⟨_, hid⟩).2

/-- With at most one leaf per spine vertex, the all-ones assignment separates the vertices of a
non-symmetric caterpillar (it is distance-degree injective), and `IDI = 1`. -/
theorem nonsymmetric_caterpillar_ddi (n : ℕ) (hn : 0 < n) (L : Fin n → ℕ) (h0 : 0 < L ⟨0, hn⟩)
    (hlast : 0 < L ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (hns : ¬ IsPalindromic L)
    (hsup : Finset.univ.sup L = 1) :
    IsIDAssignment (caterpillar n L) (fun _ => 1) ∧ IDI (caterpillar n L) = 1 := by
  have hc : canonicalAssignment L = fun _ => 1 := by
    funext w
    rcases w with j | ⟨j, r⟩
    · rfl
    · have := r.isLt
      have := Finset.le_sup (f := L) (Finset.mem_univ j)
      show (r.val : ℤ) + 1 = 1
      omega
  refine ⟨?_, by rw [wang_problem_2_8 n hn L h0 hlast hns, hsup]⟩
  have h := canonicalAssignment_isID (two_le_of_not_palindromic hns) h0 hlast hns
  rwa [hc] at h

end WangCaterpillarIDIndex
