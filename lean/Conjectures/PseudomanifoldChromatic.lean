import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Data.Set.Card

namespace PseudomanifoldChromatic

open SimpleGraph

variable {V W : Type}

/-- The unit link is the induced graph on the open neighborhood. -/
abbrev link (G : SimpleGraph V) (x : V) := G.induce (G.neighborSet x)

/-- The one-dimensional base case is a finite connected 2-regular graph of order at least four. -/
def Polygon (G : SimpleGraph V) : Prop :=
  G.Connected ∧ 4 ≤ Nat.card V ∧ ∀ x, Nat.card (G.neighborSet x) = 2

def IsDiscretePseudomanifold : (d : ℕ) → {V : Type} → SimpleGraph V → Prop
  | 0, V, G => Finite V ∧ G = ⊥
  | 1, V, G => Finite V ∧ Polygon G
  | n + 2, V, G => Finite V ∧ ∀ x, IsDiscretePseudomanifold (n + 1) (link G x)

def TriangleFree (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → False

def TwoNeighbors (G : SimpleGraph V) : Prop :=
  ∀ x, ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z

inductive Layer (V : Type)
  | old (v : V)
  | shadow (v : V)
  | apex
  deriving Fintype

open Layer

private def mycAdj (G : SimpleGraph V) : Layer V → Layer V → Prop
  | old x, old y | old x, shadow y | shadow x, old y => G.Adj x y
  | apex, shadow _ | shadow _, apex => True
  | _, _ => False

def mycielskian (G : SimpleGraph V) : SimpleGraph (Layer V) where
  Adj := mycAdj G
  symm := ⟨by rintro (x|x|⟨⟩) (y|y|⟨⟩) h <;> first | exact G.adj_symm h | exact h⟩
  loopless := ⟨by rintro (x|x|⟨⟩) <;> first | exact G.loopless.irrefl _ | exact id⟩

theorem mycielskian_triangleFree {G : SimpleGraph V} (h : TriangleFree G) :
    TriangleFree (mycielskian G) := by
  rintro (x|x|⟨⟩) (y|y|⟨⟩) (z|z|⟨⟩) hxy hyz hzx <;> first
    | exact h hxy hyz hzx
    | exact hxy
    | exact hyz
    | exact hzx

theorem mycielskian_twoNeighbors [Nonempty V] {G : SimpleGraph V} (h : TwoNeighbors G) :
    TwoNeighbors (mycielskian G) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rintro (x|x|⟨⟩)
  · obtain ⟨y,z,hy,hz,hn⟩ := h x
    exact ⟨old y, old z, hy, hz, fun e => hn (old.inj e)⟩
  · obtain ⟨y,z,hy,hz,hn⟩ := h x
    exact ⟨old y, old z, hy, hz, fun e => hn (old.inj e)⟩
  · obtain ⟨y,z,_,_,hn⟩ := h v
    exact ⟨shadow y, shadow z, trivial, trivial, fun e => hn (shadow.inj e)⟩

private def reduceColor {G : SimpleGraph V} {k : ℕ}
    (c : (mycielskian G).Coloring (Fin (k+1))) : G.Coloring (Fin k) := by
  let a := c apex
  let f (x : V) := if c (old x) = a then c (shadow x) else c (old x)
  have omits (x : V) : f x ≠ a := by
    dsimp [f]
    split
    · exact c.valid (show (mycielskian G).Adj (shadow x) apex from trivial)
    · assumption
  refine Coloring.mk (fun x => (finSuccAboveEquiv a).symm ⟨f x, omits x⟩) ?_
  intro x y h e
  have eq := congrArg Subtype.val ((finSuccAboveEquiv a).symm.injective e)
  have ho := c.valid (show (mycielskian G).Adj (old x) (old y) from h)
  have hs := c.valid (show (mycielskian G).Adj (shadow x) (old y) from h)
  have ht := c.valid (show (mycielskian G).Adj (old x) (shadow y) from h)
  change f x = f y at eq
  by_cases hx : c (old x) = a <;> by_cases hy : c (old y) = a <;>
    simp_all [f]

theorem mycielskian_not_colorable (G : SimpleGraph V) (k : ℕ)
    (h : ¬ G.Colorable (k-1)) : ¬ (mycielskian G).Colorable k := by
  rintro ⟨c⟩
  cases k with
  | zero => exact (c apex).elim0
  | succ k => exact h ⟨reduceColor c⟩

theorem triangleFree_unbounded (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      TriangleFree G ∧ TwoNeighbors G ∧ ¬ G.Colorable M := by
  induction M with
  | zero =>
    refine ⟨Fin 4, inferInstance, inferInstance, cycleGraph 4, ?_, ?_, ?_⟩
    · unfold TriangleFree
      decide
    · unfold TwoNeighbors
      decide
    · simp
  | succ k ih =>
    obtain ⟨V,_,_,G,ht,hd,hc⟩ := ih
    exact ⟨Layer V, inferInstance, ⟨apex⟩, mycielskian G, mycielskian_triangleFree ht,
      mycielskian_twoNeighbors hd, mycielskian_not_colorable G (k+1) hc⟩



/-- Induction by forward steps from any starting point of a single orbit. -/
def Traverses {A : Type} (p : A → A) : Prop :=
  ∀ (P : A → Prop), (∀ a, P a → P (p a)) → ∀ a, P a → ∀ b, P b

private theorem forward_pow {A : Type} (p : Equiv.Perm A) (P : A → Prop)
    (s : ∀ a, P a → P (p a)) {a : A} (ha : P a) (n : ℕ) : P ((p^n) a) := by
  induction n with
  | zero => simpa using ha
  | succ n ih => simpa [pow_succ', Equiv.Perm.mul_apply] using s _ ih

structure RotationSystem (G : SimpleGraph V) where
  turn : ∀ v, Equiv.Perm (G.neighborSet v)
  moves : ∀ v u, turn v u ≠ u
  cyclic : ∀ v, Traverses (turn v)

private theorem rotationAt {A : Type} [Fintype A] (h : 2 ≤ Fintype.card A) :
    ∃ p : Equiv.Perm A, (∀ x, p x ≠ x) ∧ Traverses p := by
  let e := Fintype.equivFin A
  let q := finRotate (Fintype.card A)
  have move (x) : q x ≠ x := Equiv.Perm.mem_support.mp (by
    change x ∈ (finRotate _).support
    rw [support_finRotate_of_le h]; exact Finset.mem_univ _)
  let p := (e.trans q).trans e.symm
  have step (x) : e (p x) = q (e x) := e.apply_symm_apply _
  refine ⟨p, fun x hx => move (e x) ((step x).symm.trans (congrArg e hx)), ?_⟩
  intro P hs a ha b
  obtain ⟨n,hn⟩ := ((isCycle_finRotate_of_le h).sameCycle
    (move (e a)) (move (e b))).exists_nat_pow_eq
  have lift (i) : e ((p^i) a) = (q^i) (e a) := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [pow_succ', Equiv.Perm.mul_apply, step, ih]
  exact (e.injective ((lift n).trans hn)) ▸ forward_pow p P hs ha n

theorem rotationSystem_exists [Finite V] {G : SimpleGraph V} (hd : TwoNeighbors G) :
    Nonempty (RotationSystem G) := by
  classical
  let := Fintype.ofFinite V
  have h (v : V) : 2 ≤ Fintype.card (G.neighborSet v) := by
    obtain ⟨a,b,ha,hb,hn⟩ := hd v
    have : Nontrivial (G.neighborSet v) := ⟨⟨⟨a,ha⟩, ⟨b,hb⟩, fun e => hn (congrArg Subtype.val e)⟩⟩
    exact Fintype.one_lt_card
  choose p hm hc using fun v => rotationAt (h v)
  exact ⟨⟨p,hm,hc⟩⟩

namespace RotationSystem

variable {G : SimpleGraph V} (R : RotationSystem G)

def next (d : G.Dart) : G.Dart :=
  let u := R.turn d.snd ⟨d.fst,d.adj.symm⟩
  ⟨(d.snd,u.val),u.property⟩

def prev (d : G.Dart) : G.Dart :=
  let u := (R.turn d.fst).symm ⟨d.snd,d.adj⟩
  ⟨(u.val,d.fst),u.property.symm⟩

@[simp] private theorem next_prev (d : G.Dart) : R.next (R.prev d) = d := by
  apply Dart.ext; refine Prod.ext ?_ ?_
  · rfl
  exact congrArg Subtype.val ((R.turn d.fst).apply_symm_apply ⟨d.snd,d.adj⟩)
@[simp] private theorem prev_next (d : G.Dart) : R.prev (R.next d) = d := by
  apply Dart.ext; refine Prod.ext ?_ ?_
  · exact congrArg Subtype.val ((R.turn d.snd).symm_apply_apply ⟨d.fst,d.adj.symm⟩)
  · rfl

def facePerm : Equiv.Perm G.Dart := ⟨R.next,R.prev,R.prev_next,R.next_prev⟩

abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid R.facePerm)

def face (d : G.Dart) : R.Face := Quotient.mk _ d

private theorem face_next (d : G.Dart) : R.face (R.next d) = R.face d :=
  Quotient.sound ((Equiv.Perm.sameCycle_apply_left (f := R.facePerm)).2 (Equiv.Perm.SameCycle.refl R.facePerm d))

private theorem no_backtrack (d : G.Dart) : (R.next d).snd ≠ d.fst :=
  fun e => R.moves d.snd ⟨d.fst,d.adj.symm⟩ (Subtype.ext e)

end RotationSystem

inductive ThickVertex {G : SimpleGraph V} (R : RotationSystem G)
  | base (v : V)
  | ring (d : G.Dart)
  | center (f : R.Face)

open ThickVertex

private def thickAdj {G : SimpleGraph V} (R : RotationSystem G) :
    ThickVertex R → ThickVertex R → Prop
  | base x, base y => G.Adj x y
  | base x, ring d | ring d, base x => x = d.fst ∨ x = d.snd
  | ring a, ring b => R.next a = b ∨ R.next b = a
  | ring d, center f | center f, ring d => R.face d = f
  | _, _ => False

def thickening (G : SimpleGraph V) (R : RotationSystem G) : SimpleGraph (ThickVertex R) where
  Adj := thickAdj R
  symm := ⟨by
    rintro (x|x|x) (y|y|y) h <;> first | exact G.adj_symm h | exact h | exact Or.symm h⟩
  loopless := ⟨by
    rintro (v|d|f)
    · exact G.loopless.irrefl _
    · have hn : R.next d ≠ d := fun h => d.snd_ne_fst (congrArg (·.fst) h)
      exact fun h => h.elim hn hn
    · exact id⟩

def thickeningEmbedding (G : SimpleGraph V) (R : RotationSystem G) : G ↪g thickening G R where
  toFun := base
  inj' := fun _ _ h => base.inj h
  map_rel_iff' := Iff.rfl

private instance {G : SimpleGraph V} [Finite V] (R : RotationSystem G) : Finite (ThickVertex R) := by
  classical
  let := Fintype.ofFinite V
  let f : V ⊕ G.Dart ⊕ R.Face → ThickVertex R := Sum.elim base (Sum.elim ring center)
  exact Finite.of_surjective f (by
    rintro (v|d|c)
    · exact ⟨.inl v,rfl⟩
    · exact ⟨.inr (.inl d),rfl⟩
    · exact ⟨.inr (.inr c),rfl⟩)


private theorem four_of_distinct {A : Type} [Finite A] {a b c d : A}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ Nat.card A := by
  classical
  let := Fintype.ofFinite A
  have h := Finset.card_le_univ ({a,b,c,d} : Finset A)
  simpa [Nat.card_eq_fintype_card, hab, hac, had, hbc, hbd, hcd] using h

/-- A cyclic enumeration tests adjacency in the induced link, including possible chords. -/
private theorem polygon_from_chart {A : Type} [Finite V] (G : SimpleGraph V) (v : V)
    (f : A → V) (p : Equiv.Perm A) (hf : Function.Injective f)
    (cover : ∀ y, G.Adj v y ↔ ∃ a, f a = y)
    (edges : ∀ a b, G.Adj (f a) (f b) ↔ p a = b ∨ p b = a)
    (cyclic : Traverses p) (distinct : ∀ a, p (p a) ≠ a) (size : 4 ≤ Nat.card A) :
    Polygon (link G v) := by
  classical
  let g (a : A) : G.neighborSet v := ⟨f a,(cover _).2 ⟨a,rfl⟩⟩
  have inj : Function.Injective g := fun _ _ e => hf (congrArg Subtype.val e)
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨a,ha⟩ := (cover _).1 y.property
    exact ⟨a,Subtype.ext ha⟩
  have step (a) : (link G v).Adj (g a) (g (p a)) := (edges _ _).2 (Or.inl rfl)
  have : Nonempty A := Nat.card_pos_iff.mp (by omega : 0 < Nat.card A) |>.1
  have : Nonempty (G.neighborSet v) := ‹Nonempty A›.map g
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · intro x y
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨b,rfl⟩ := sur y
    exact cyclic (fun i => (link G v).Reachable (g a) (g i))
      (fun i hi => hi.trans (step i).reachable) a .rfl b
  · rwa [← Nat.card_congr (Equiv.ofBijective g ⟨inj,sur⟩)]
  · intro x
    obtain ⟨a,rfl⟩ := sur x
    apply Set.ncard_eq_two.2
    refine ⟨g (p a), g (p.symm a), ?_, ?_⟩
    · intro h
      exact distinct a ((congrArg p (inj h)).trans (p.apply_symm_apply _))
    · ext y
      obtain ⟨b,rfl⟩ := sur y
      change G.Adj (f a) (f b) ↔ g b = g (p a) ∨ g b = g (p.symm a)
      rw [edges]
      simp only [inj.eq_iff, Equiv.eq_symm_apply]
      tauto

namespace RotationSystem

variable {G : SimpleGraph V} (R : RotationSystem G)

private theorem next_head (d : G.Dart) : (R.next d).fst = d.snd := rfl
private theorem prev_tail (d : G.Dart) : (R.prev d).snd = d.fst := rfl
private theorem face_prev (d : G.Dart) : R.face (R.prev d) = R.face d := by
  simpa using (R.face_next (R.prev d)).symm

private theorem next_one (a : G.Dart) : R.next a ≠ a :=
  fun h => a.snd_ne_fst (congrArg (·.fst) h)
private theorem next_two (a : G.Dart) : R.next (R.next a) ≠ a :=
  fun h => R.no_backtrack a (congrArg (·.fst) h)
private theorem next_three (ht : TriangleFree G) (a : G.Dart) :
    R.next (R.next (R.next a)) ≠ a := by
  intro h
  have eq : (R.next (R.next a)).snd = a.fst := congrArg (·.fst) h
  exact ht a.adj (R.next a).adj (eq ▸ (R.next (R.next a)).adj)

private theorem center_polygon [Finite V] (ht : TriangleFree G) (d : G.Dart) :
    Polygon (link (thickening G R) (center (R.face d))) := by
  classical
  let := Fintype.ofFinite V
  let A := {a : G.Dart // R.face a = R.face d}
  let p : Equiv.Perm A :=
    ⟨fun a => ⟨R.next a.val, (R.face_next _).trans a.property⟩,
     fun a => ⟨R.prev a.val, (R.face_prev _).trans a.property⟩,
     fun a => Subtype.ext (R.prev_next _), fun a => Subtype.ext (R.next_prev _)⟩
  let f (a : A) : ThickVertex R := ring a.val
  have one (a : A) : p a ≠ a := fun e => R.next_one _ (congrArg Subtype.val e)
  have two (a : A) : p (p a) ≠ a := fun e => R.next_two _ (congrArg Subtype.val e)
  have three (a : A) : p (p (p a)) ≠ a := fun e => R.next_three ht _ (congrArg Subtype.val e)
  let a : A := ⟨d,rfl⟩
  refine polygon_from_chart _ _ f p (fun i j e => Subtype.ext (ring.inj e)) ?_ ?_ ?_ two
    (four_of_distinct (one a).symm (two a).symm (three a).symm
      (one (p a)).symm (two (p a)).symm (one (p (p a))).symm)
  · rintro (v|b|c)
    · exact ⟨False.elim, by rintro ⟨_,⟨⟩⟩⟩
    · exact ⟨fun h => ⟨⟨b,h⟩,rfl⟩, by rintro ⟨x,eq⟩; exact ring.inj eq ▸ x.property⟩
    · exact ⟨False.elim, by rintro ⟨_,⟨⟩⟩⟩
  · intro i j
    change R.next i.val = j.val ∨ R.next j.val = i.val ↔ _
    exact or_congr (show (p i).val = j.val ↔ p i = j from Subtype.ext_iff.symm)
      (show (p j).val = i.val ↔ p j = i from Subtype.ext_iff.symm)
  · intro P hs a ha b
    have sc : R.facePerm.SameCycle a.val b.val := Quotient.exact (a.property.trans b.property.symm)
    obtain ⟨n,hn⟩ := sc.exists_nat_pow_eq
    have lift (i : ℕ) : ((p^i) a).val = (R.facePerm^i) a.val := by
      induction i with
      | zero => rfl
      | succ i ih => simp only [pow_succ', Equiv.Perm.mul_apply]
                     exact congrArg R.next ih
    exact (Subtype.ext ((lift n).trans hn) : (p^n) a = b) ▸ forward_pow p P hs ha n

end RotationSystem

private theorem fin_traverses (n : ℕ) (h : 2 ≤ n) : Traverses (finRotate n) := by
  have mv (i : Fin n) : finRotate n i ≠ i := Equiv.Perm.mem_support.mp (by
    rw [support_finRotate_of_le h]; exact Finset.mem_univ _)
  intro P hs a ha b
  obtain ⟨k,hk⟩ := ((isCycle_finRotate_of_le h).sameCycle (mv a) (mv b)).exists_nat_pow_eq
  exact hk ▸ forward_pow _ P hs ha k

namespace RotationSystem

variable {G : SimpleGraph V} (R : RotationSystem G)

private theorem ring_polygon [Finite V] (ht : TriangleFree G) (d : G.Dart) :
    Polygon (link (thickening G R) (ring d)) := by
  classical
  let f : Fin 5 → ThickVertex R := ![base d.fst, base d.snd, ring (R.next d),
    center (R.face d), ring (R.prev d)]
  have hp : R.prev d ≠ R.next d := by
    intro h
    exact R.next_two d ((congrArg R.next h.symm).trans (R.next_prev d))
  have hpp : R.next (R.next d) ≠ R.prev d := by
    intro h
    exact R.next_three ht d ((congrArg R.next h).trans (R.next_prev d))
  have ha := d.fst_ne_snd
  have hb := R.no_backtrack d
  have hc := R.no_backtrack (R.prev d)
  rw [R.next_prev] at hc
  have hd := (R.prev d).fst_ne_snd
  rw [R.prev_tail] at hd
  have he := (R.next d).fst_ne_snd
  rw [R.next_head] at he
  refine polygon_from_chart _ _ f (finRotate 5) ?_ ?_ ?_ (fin_traverses 5 (by decide))
    (by decide) (by simp)
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm hp, Ne.symm ha]
  · rintro (v|b|c) <;> simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    · change (v = d.fst ∨ v = d.snd) ↔ _
      simp [f, eq_comm]
    · change (R.next d = b ∨ R.next b = d) ↔ _
      have h : R.next b = d ↔ R.prev d = b :=
        ⟨fun e => (congrArg R.prev e).symm.trans (R.prev_next b),
         fun e => e ▸ R.next_prev d⟩
      simp [f,h]
    · change R.face d = c ↔ _
      simp [f]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [f, thickening, thickAdj, next_head, prev_tail, face_next, face_prev,
        (R.next_one d).symm, hpp, ha, ha.symm, hb.symm, hc, hd.symm, he, d.adj, d.adj.symm]

end RotationSystem

private inductive Slot (A : Type)
  | neighbor (a : A)
  | incoming (a : A)
  | outgoing (a : A)
  deriving Fintype

open Slot

private def cornerPerm {A : Type} (t : Equiv.Perm A) : Equiv.Perm (Slot A) where
  toFun
    | neighbor a => incoming a
    | incoming a => outgoing (t a)
    | outgoing a => neighbor a
  invFun
    | neighbor a => outgoing a
    | incoming a => neighbor a
    | outgoing a => incoming (t.symm a)
  left_inv := by rintro (a|a|a) <;> simp
  right_inv := by rintro (a|a|a) <;> simp

private theorem corner_traverses {A : Type} (t : Equiv.Perm A) (h : Traverses t) :
    Traverses (cornerPerm t) := by
  intro P hs i hi
  have seed : ∃ a, P (neighbor a) := by
    cases i with
    | neighbor a => exact ⟨a,hi⟩
    | incoming a => exact ⟨t a,hs _ (hs _ hi)⟩
    | outgoing a => exact ⟨a,hs _ hi⟩
  obtain ⟨a,ha⟩ := seed
  have all := h (fun x => P (neighbor x)) (fun x hx => hs _ (hs _ (hs _ hx))) a ha
  rintro (b|b|b)
  · exact all b
  · exact hs _ (all b)
  · have hb : P (outgoing (t (t.symm b))) := hs _ (hs _ (all (t.symm b)))
    simpa using hb

namespace RotationSystem

variable {G : SimpleGraph V} (R : RotationSystem G)

private theorem base_polygon [Finite V] (ht : TriangleFree G) (hd : TwoNeighbors G) (v : V) :
    Polygon (link (thickening G R) (base v)) := by
  classical
  let := Fintype.ofFinite V
  let A := G.neighborSet v
  let inc (u : A) : G.Dart := ⟨(u.val,v),u.property.symm⟩
  let out (u : A) : G.Dart := ⟨(v,u.val),u.property⟩
  let t := R.turn v
  let f : Slot A → ThickVertex R
    | neighbor u => base u.val
    | incoming u => ring (inc u)
    | outgoing u => ring (out u)
  have ni (u : A) : R.next (inc u) = out (t u) := rfl
  have iinj : Function.Injective inc := fun _ _ e => Subtype.ext (congrArg (·.fst) e)
  have oinj : Function.Injective out := fun _ _ e => Subtype.ext (congrArg (·.snd) e)
  have nv (u : A) : v ≠ u.val := u.property.ne
  have io (u w : A) : inc u ≠ out w := fun e => nv u (congrArg (·.fst) e).symm
  have noi (u w : A) : R.next (out u) ≠ inc w :=
    fun e => R.no_backtrack (out u) (congrArg (·.snd) e)
  have noo (u w : A) : R.next (out u) ≠ out w :=
    fun e => nv u (congrArg (·.fst) e).symm
  have nold (u w : A) : ¬ G.Adj u.val w.val := fun e => ht u.property e w.property.symm
  obtain ⟨y,z,hy,hz,hn⟩ := hd v
  let a : A := ⟨y,hy⟩
  let b : A := ⟨z,hz⟩
  have nab : (neighbor a : Slot A) ≠ neighbor b := fun e =>
    hn (congrArg Subtype.val (neighbor.inj e))
  refine polygon_from_chart _ _ f (cornerPerm t) ?_ ?_ ?_ (corner_traverses t (R.cyclic v))
    (by rintro (u|u|u) <;> intro e <;> cases e)
    (four_of_distinct nab (by simp) (by simp) (by simp) (by simp)
      (show (incoming a : Slot A) ≠ outgoing a by simp))
  · rintro (u|u|u) (w|w|w) h <;>
      simp_all [f, iinj.eq_iff, oinj.eq_iff, Ne.symm (io _ _), Subtype.val_inj]
  · rintro (x|d|c)
    · constructor
      · intro hx; exact ⟨neighbor ⟨x,hx⟩,rfl⟩
      · rintro ⟨(u|u|u),eq⟩
        · exact base.inj eq ▸ u.property
        all_goals cases eq
    · constructor
      · rintro (hv|hv)
        · subst v
          exact ⟨outgoing ⟨d.snd,d.adj⟩,rfl⟩
        · subst v
          exact ⟨incoming ⟨d.fst,d.adj.symm⟩,rfl⟩
      · rintro ⟨(u|u|u),e⟩
        · cases e
        · exact ring.inj e ▸ Or.inr rfl
        · exact ring.inj e ▸ Or.inl rfl
    · exact ⟨False.elim, by rintro ⟨(u|u|u),e⟩ <;> cases e⟩
  · rintro (u|u|u) (w|w|w) <;>
      simp [f, thickening, thickAdj, cornerPerm, ni, noi, noo, nold,
        Ne.symm (io _ _), oinj.eq_iff, inc, out,
        Ne.symm (nv _), eq_comm] <;> exact Subtype.ext_iff.symm

end RotationSystem

theorem thickening_isDiscretePseudomanifold [Finite V] (G : SimpleGraph V) (R : RotationSystem G)
    (ht : TriangleFree G) (hd : TwoNeighbors G) : IsDiscretePseudomanifold 2 (thickening G R) := by
  refine ⟨inferInstance, ?_⟩
  rintro (v|d|q)
  · exact ⟨inferInstance,R.base_polygon ht hd v⟩
  · exact ⟨inferInstance,R.ring_polygon ht d⟩
  · induction q using Quotient.inductionOn with
    | _ d => exact ⟨inferInstance,R.center_polygon ht d⟩

private def suspAdj (G : SimpleGraph V) : V ⊕ Bool → V ⊕ Bool → Prop
  | .inl a, .inl b => G.Adj a b
  | .inr _, .inr _ => False
  | _, _ => True

/-- Zykov join with the two isolated vertices of the zero-sphere. -/
def suspension (G : SimpleGraph V) : SimpleGraph (V ⊕ Bool) where
  Adj := suspAdj G
  symm := ⟨by rintro (a|a) (b|b) h <;> first | exact G.adj_symm h | exact h⟩
  loopless := ⟨by rintro (a|b) <;> first | exact G.loopless.irrefl _ | exact id⟩

private def linkIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    link G v ≃g link H (e v) where
  toEquiv := e.mapNeighborSet v
  map_rel_iff' := e.map_rel_iff

private theorem pm_iso (n : ℕ) {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : IsDiscretePseudomanifold (n+1) G) : IsDiscretePseudomanifold (n+1) H := by
  induction n generalizing V W with
  | zero =>
    obtain ⟨hf,hc,hs,hd⟩ := h
    refine ⟨Finite.of_equiv _ e.toEquiv, e.connected_iff.mp hc,
      (Nat.card_congr e.toEquiv) ▸ hs, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (Nat.card_congr (e.mapNeighborSet x)).symm.trans (hd x)
  | succ n ih =>
    obtain ⟨hf,hl⟩ := h
    refine ⟨Finite.of_equiv _ e.toEquiv, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ih (linkIso e x) (hl x)

private def poleLinkIso (G : SimpleGraph V) (b : Bool) :
    G ≃g link (suspension G) (.inr b) where
  toFun x := ⟨.inl x,trivial⟩
  invFun x := match x with
    | ⟨.inl y,_⟩ => y
    | ⟨.inr _,h⟩ => False.elim h
  left_inv _ := rfl
  right_inv := by rintro ⟨x|y,h⟩ <;> first | rfl | exact False.elim h
  map_rel_iff' := Iff.rfl

private def equatorLinkIso (G : SimpleGraph V) (v : V) :
    suspension (link G v) ≃g link (suspension G) (.inl v) where
  toFun
    | .inl u => ⟨.inl u.val,u.property⟩
    | .inr b => ⟨.inr b,trivial⟩
  invFun
    | ⟨.inl u,h⟩ => .inl ⟨u,h⟩
    | ⟨.inr b,_⟩ => .inr b
  left_inv := by rintro (u|b) <;> rfl
  right_inv := by rintro ⟨u|b,h⟩ <;> rfl
  map_rel_iff' := by rintro (u|b) (w|c) <;> rfl

private theorem polygon_triangleFree [Finite V] {G : SimpleGraph V} (h : Polygon G) :
    TriangleFree G := by
  intro a b c hab hbc hca
  have pair {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hn : y ≠ z) :
      G.neighborSet x = {y,z} := by
    symm
    apply Set.eq_of_subset_of_ncard_le
    · exact Set.insert_subset hxy (Set.singleton_subset_iff.mpr hxz)
    · change Nat.card (G.neighborSet x) ≤ _
      simp [h.2.2 x, hn]
    · exact Set.toFinite _
  have na := pair hab hca.symm hbc.ne
  have nb := pair hab.symm hbc hca.ne.symm
  have nc := pair hca hbc.symm hab.ne
  let s : Set V := {a,b,c}
  have closed {x y} (hx : x ∈ s) (hy : G.Adj x y) : y ∈ s := by
    change y ∈ G.neighborSet x at hy
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp_all <;> tauto
  have visit {x y} (p : G.Walk x y) (hx : x ∈ s) : y ∈ s := by
    induction p with
    | nil => exact hx
    | cons h _ ih => exact ih (closed hx h)
  have eq : s = Set.univ := Set.eq_univ_of_forall (fun x =>
    (h.1 a x).elim (fun p => visit p (by simp [s])))
  have sz : s.ncard = 3 := by simp [s, hab.ne, hbc.ne, hca.ne.symm]
  rw [eq, Set.ncard_univ] at sz
  exact (by have := h.2.1; omega)

private theorem suspension_polygon_link [Finite V] {G : SimpleGraph V} (h : Polygon G) (v : V) :
    Polygon (link (suspension G) (.inl v)) := by
  obtain ⟨a,b,hab,eq⟩ := Set.ncard_eq_two.1 (h.2.2 v)
  have ha : G.Adj v a := by change a ∈ G.neighborSet v; simp [eq]
  have hb : G.Adj v b := by change b ∈ G.neighborSet v; simp [eq]
  have hn : ¬ G.Adj a b := fun e => polygon_triangleFree h ha e hb.symm
  have hm : ¬ G.Adj b a := fun e => hn e.symm
  let f : Fin 4 → V ⊕ Bool := ![.inl a, .inr false, .inl b, .inr true]
  refine polygon_from_chart _ _ f (finRotate 4) ?_ ?_ ?_ (fin_traverses 4 (by decide))
    (by decide) (by simp)
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [f,hab.symm]
  · rintro (u|c) <;> simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    · change u ∈ G.neighborSet v ↔ _
      simp [eq,f,eq_comm]
    · cases c <;> simp [f,suspension,suspAdj]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [f,suspension,suspAdj,hn,hm]

theorem suspension_isDiscretePseudomanifold (n : ℕ) {G : SimpleGraph V}
    (h : IsDiscretePseudomanifold (n+1) G) : IsDiscretePseudomanifold (n+2) (suspension G) := by
  induction n generalizing V with
  | zero =>
    have hf := h.1
    refine ⟨inferInstance,?_⟩
    rintro (v|b)
    · exact ⟨inferInstance,suspension_polygon_link h.2 v⟩
    · exact pm_iso 0 (poleLinkIso G b) h
  | succ n ih =>
    have hf := h.1
    refine ⟨inferInstance,?_⟩
    rintro (v|b)
    · exact pm_iso (n+1) (equatorLinkIso G v) (ih (h.2 v))
    · exact pm_iso (n+1) (poleLinkIso G b) h

/-- The two poles use the same fresh color. -/
theorem suspension_colorable_iff (G : SimpleGraph V) (k : ℕ) :
    (suspension G).Colorable (k+1) ↔ G.Colorable k := by
  constructor
  · rintro ⟨c⟩
    let a := c (.inr false)
    have hn (x : V) : c (.inl x) ≠ a := c.valid
      (show (suspension G).Adj (.inl x) (.inr false) from trivial)
    refine ⟨Coloring.mk (fun x => (finSuccAboveEquiv a).symm ⟨c (.inl x),hn x⟩) ?_⟩
    intro x y h e
    exact c.valid (show (suspension G).Adj (.inl x) (.inl y) from h)
      (congrArg Subtype.val ((finSuccAboveEquiv a).symm.injective e))
  · rintro ⟨c⟩
    refine ⟨Coloring.mk (Sum.elim (fun x => (c x).succ) (fun _ => 0)) ?_⟩
    rintro (x|a) (y|b) h
    · exact fun e => c.valid h (Fin.succ_injective _ e)
    · exact Fin.succ_ne_zero _
    · exact (Fin.succ_ne_zero _).symm
    · exact False.elim h

theorem suspension_chromaticNumber [Finite V] (G : SimpleGraph V) :
    (suspension G).chromaticNumber = G.chromaticNumber + 1 := by
  let k := G.chromaticNumber.toNat
  have hc : G.Colorable k := G.colorable_chromaticNumber_of_fintype
  have eq : (k : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.mpr ⟨k,hc⟩)
  rw [← eq, chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨(suspension_colorable_iff _ _).2 hc,?_⟩
  generalize hk : k = m at eq ⊢
  cases m with
  | zero => rintro ⟨c⟩; exact (c (.inr true)).elim0
  | succ n =>
    intro h
    have le := ((suspension_colorable_iff _ n).1 h).chromaticNumber_le
    rw [← eq] at le
    exact (by exact_mod_cast Nat.not_succ_le_self n : ¬ ((n+1 : ℕ) : ℕ∞) ≤ n) le

theorem pseudomanifold_unbounded (d : ℕ) (hd : 2 ≤ d) (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), IsDiscretePseudomanifold d G ∧
      ∀ k < M, IsEmpty (G.Coloring (Fin k)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  rw [Nat.add_comm]
  induction n with
  | zero =>
    obtain ⟨V,_,_,G,ht,hn,hc⟩ := triangleFree_unbounded M
    obtain ⟨R⟩ := rotationSystem_exists hn
    refine ⟨ThickVertex R,Fintype.ofFinite _,thickening G R,
      thickening_isDiscretePseudomanifold G R ht hn,?_⟩
    intro k hk
    exact ⟨fun c => hc (Colorable.mono hk.le ⟨c.comap (thickeningEmbedding G R).toHom⟩)⟩
  | succ n ih =>
    obtain ⟨V,_,G,hp,hc⟩ := ih
    refine ⟨V ⊕ Bool,inferInstance,suspension G,suspension_isDiscretePseudomanifold (n+1) hp,?_⟩
    intro k hk
    exact ⟨fun c => (hc k hk).false (Coloring.mk (fun v => c (.inl v))
      (fun {x y} h => c.valid (show (suspension G).Adj (.inl x) (.inl y) from h)))⟩

end PseudomanifoldChromatic
