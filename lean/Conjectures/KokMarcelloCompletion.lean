import Mathlib

/-!
# Marcello's completion of graphs: Kok's Conjecture 1

J. Kok, *Marcello's completion of graphs*, Open J. Discrete Appl. Math. 8(3) (2025) 48–58,
doi:10.30538/psrp-odam2025.0122 (arXiv:2507.02015, Conjecture 5.1).

**Definition 1 (one global iteration).** Let `X = {v : 0 < deg_G v < n - 1}`. The vertices of `X`
are processed one at a time, in any order. When `v` is processed it adds at most `deg_G v` edges
from `v` to its current non-neighbours. The Marcello number `μ(G)` is the least number of global
iterations that turns `G` into `K_n`. Put `S(G) = ∑_{0 < deg v < n-1} deg v + |E(G)|`.

**Conjecture 1.** Let `G` be non-complete and connected with at most one pendant vertex.
(a) If `S(G) > C(n,2)` then `μ(G) = 1`. (b) If `S(G) = C(n,2)` then `μ(G) ∈ {1, 2}`.

## Encoding

A graph on `Fin n` is handled through its edge finset `E : Finset (Sym2 (Fin n))`; `Kn n` is the
edge set of `K_n`. `Turn E` is one step of Definition 1 on the state (current edge set, processed
vertices), and `LiteralRound E E'` says that `E'` is reachable from `(E, ∅)` by such steps; the
early exits of Definition 1 only stop a run that can add nothing more. `OneRound E E'` is the
assignment model: `E' = E ∪ F` for some set `F` of missing edges with an owner map `φ`, `φ e ∈ e`,
in which each `v` owns at most `cap E v` edges (`cap E v = deg E v` on `X`, `0` elsewhere).
`literalRound_iff_oneRound` proves that the two relations coincide. `CompletesIn k E` says that `k`
literal global iterations can reach `K_n`, and `marcelloNum E = sInf {k | CompletesIn k E}`.
For `G : SimpleGraph (Fin n)`, `marcelloNumber G` and `kokS G` are these quantities for
`G.edgeFinset`. Since `sInf ∅ = 0`, a value `1` or `2` of `marcelloNumber` implies that `G` can be
completed.

## Results

* `literalRound_iff_oneRound`: the literal rule and the assignment model agree.
* `marcello_one_iff_hakimi`: for `G ≠ ⊤`, `μ(G) = 1` iff `e(Ḡ[A]) ≤ ∑_{v ∈ A} deg v` for every
  `A`. The hard direction uses Hall's theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`)
  with `d` extra slots, which gives the deficiency form (`exists_feasible`).
* `kok_conjecture_1a_false`: the 7-vertex graph `G7` (edges 04 06 15 16 25 26 36 46) is connected,
  has one pendant vertex, `S = 24 > 21`, and `μ(G7) = 2`.
* `kok_conjecture_1a_infinite_pendant_free`: for every `n ≥ 10`, `famGraph n` is connected,
  non-complete, has no pendant vertex, `S > C(n,2)` and `μ = 2`.
* `kok_conjecture_1b_strong`: every non-complete `G` with `S(G) ≥ C(n,2)` has `μ(G) ∈ {1, 2}`;
  `kok_conjecture_1b` is Conjecture 1(b).
* `kok_sharpness`: `C7` (`S = 21`) has `μ = 1` and `G9` (`S = 36`, one pendant) has `μ = 2`.
-/

namespace KokMarcelloCompletion

open Finset

section Core

variable {n : ℕ}

/-- The edge set of `K_n`. -/
def Kn (n : ℕ) : Finset (Sym2 (Fin n)) := univ.filter fun e => ¬ e.IsDiag

theorem mem_Kn {e : Sym2 (Fin n)} : e ∈ Kn n ↔ ¬ e.IsDiag := by simp [Kn]

/-- Degree of `v` in the edge set `E`. -/
def deg (E : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ := #(E.filter (v ∈ ·))

/-- The number of edges `v` may add in one global iteration of Definition 1. -/
def cap (E : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ :=
  if 0 < deg E v ∧ deg E v < n - 1 then deg E v else 0

/-- Kok's quantity `S = ∑_{0 < deg v < n-1} deg v + |E|`. -/
def kokSum (E : Finset (Sym2 (Fin n))) : ℕ := ∑ v, cap E v + #E

/-- Edges of `R` with both ends in `A`. -/
def eIn (R : Finset (Sym2 (Fin n))) (A : Finset (Fin n)) : ℕ := #(R.filter (· ∈ A.sym2))

/-- Edges of `R` with at least one end in `A`. -/
def eTouch (R : Finset (Sym2 (Fin n))) (A : Finset (Fin n)) : ℕ :=
  #(R.filter fun e => ∃ v ∈ A, v ∈ e)

/-- One step of Definition 1 in a global iteration on `E`. The state is the current edge set and
the set of processed vertices. An unprocessed `v` with `0 < deg_E v < n - 1` joins itself to a set
`T` of at most `deg_E v` current non-neighbours. -/
inductive Turn (E : Finset (Sym2 (Fin n))) :
    Finset (Sym2 (Fin n)) × Finset (Fin n) → Finset (Sym2 (Fin n)) × Finset (Fin n) → Prop
  | mk (H : Finset (Sym2 (Fin n))) (D : Finset (Fin n)) (v : Fin n) (T : Finset (Fin n))
      (hpos : 0 < deg E v) (hlt : deg E v < n - 1) (hv : v ∉ D)
      (hT : ∀ t ∈ T, t ≠ v ∧ s(v, t) ∉ H) (hcard : #T ≤ deg E v) :
      Turn E (H, D) (H ∪ T.image fun t => s(v, t), insert v D)

/-- `E'` is the outcome of one global iteration of Definition 1 on `E`. -/
def LiteralRound (E E' : Finset (Sym2 (Fin n))) : Prop :=
  ∃ D, Relation.ReflTransGen (Turn E) (E, ∅) (E', D)

/-- `F` is a set of missing edges with an owner map respecting the capacities. -/
def Feasible (E F : Finset (Sym2 (Fin n))) : Prop :=
  F ⊆ Kn n \ E ∧ ∃ φ : Sym2 (Fin n) → Fin n,
    (∀ e ∈ F, φ e ∈ e) ∧ ∀ v, #(F.filter (φ · = v)) ≤ cap E v

/-- The assignment model of one global iteration. -/
def OneRound (E E' : Finset (Sym2 (Fin n))) : Prop := ∃ F, Feasible E F ∧ E' = E ∪ F

/-- `k` global iterations of Definition 1 can turn `E` into `K_n`. -/
def CompletesIn : ℕ → Finset (Sym2 (Fin n)) → Prop
  | 0, E => Kn n ⊆ E
  | k + 1, E => ∃ E', LiteralRound E E' ∧ CompletesIn k E'

/-- The Marcello number. -/
noncomputable def marcelloNum (E : Finset (Sym2 (Fin n))) : ℕ := sInf {k | CompletesIn k E}

theorem completesIn_zero {E : Finset (Sym2 (Fin n))} : CompletesIn 0 E ↔ Kn n ⊆ E := Iff.rfl

theorem completesIn_succ {k : ℕ} {E : Finset (Sym2 (Fin n))} :
    CompletesIn (k + 1) E ↔ ∃ E', LiteralRound E E' ∧ CompletesIn k E' := Iff.rfl

/-- A default owner. -/
noncomputable def pick (e : Sym2 (Fin n)) : Fin n := e.out.1

/-! ### Elementary facts -/

theorem cap_eq_deg_of {E : Finset (Sym2 (Fin n))} {v : Fin n} (h : 0 < deg E v ∧ deg E v < n - 1) :
    cap E v = deg E v := by
  unfold cap; rw [if_pos h]

theorem cap_eq_of_lt {E : Finset (Sym2 (Fin n))} {v : Fin n} (h : deg E v < n - 1) :
    cap E v = deg E v := by
  unfold cap; split_ifs with h' <;> omega

theorem cap_le_deg {E : Finset (Sym2 (Fin n))} {v : Fin n} : cap E v ≤ deg E v := by
  unfold cap; split_ifs <;> omega

theorem deg_pos_of_mem {R : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} (he : e ∈ R) {v : Fin n}
    (hv : v ∈ e) : 0 < deg R v :=
  card_pos.2 ⟨e, mem_filter.2 ⟨he, hv⟩⟩

theorem Kn_eq_top : Kn n = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | h a b => simp [Kn]

theorem deg_edgeFinset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    deg G.edgeFinset v = G.degree v := by
  rw [deg, ← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]

theorem deg_Kn (v : Fin n) : deg (Kn n) v = n - 1 := by
  have h : (Kn n).filter (v ∈ ·) = (univ.erase v).image fun u => s(v, u) := by
    ext e
    simp only [mem_filter, mem_Kn, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨hd, hv⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hv
      exact ⟨u, fun h => hd (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨fun hd => hu (Sym2.mk_isDiag_iff.1 hd).symm, Sym2.mem_mk_left v u⟩
  rw [deg, h, card_image_of_injective _ fun a b h => Sym2.congr_right.1 h,
    card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

theorem deg_add (E : Finset (Sym2 (Fin n))) (hE : E ⊆ Kn n) (v : Fin n) :
    deg E v + deg (Kn n \ E) v = n - 1 := by
  rw [deg, deg, ← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
    union_sdiff_of_subset hE]
  exact deg_Kn v

theorem lt_of_mem_missing {E : Finset (Sym2 (Fin n))} (hE : E ⊆ Kn n) {e : Sym2 (Fin n)}
    (he : e ∈ Kn n \ E) {v : Fin n} (hv : v ∈ e) : deg E v < n - 1 := by
  have h1 := deg_add E hE v
  have h2 := deg_pos_of_mem he hv
  omega

theorem eIn_le_eTouch (R : Finset (Sym2 (Fin n))) (A : Finset (Fin n)) : eIn R A ≤ eTouch R A := by
  unfold eIn eTouch
  refine card_le_card fun e he => ?_
  rw [mem_filter] at he ⊢
  exact ⟨he.1, e.out.1, mem_sym2_iff.1 he.2 _ (Sym2.out_fst_mem e), Sym2.out_fst_mem e⟩

theorem edge_count (a b : Fin n) (hab : a ≠ b) (A : Finset (Fin n)) :
    #(A.filter fun v => v ∈ s(a, b)) =
      (if s(a, b) ∈ A.sym2 then 1 else 0) + if ∃ v ∈ A, v ∈ s(a, b) then 1 else 0 := by
  have h1 : A.filter (fun v => v ∈ s(a, b)) = A.filter (· = a) ∪ A.filter (· = b) := by
    ext v; simp only [mem_filter, mem_union, Sym2.mem_iff]; tauto
  have h2 : Disjoint (A.filter (· = a)) (A.filter (· = b)) := by
    rw [disjoint_filter]; intro x _ hxa hxb; exact hab (hxa.symm.trans hxb)
  rw [h1, card_union_of_disjoint h2, filter_eq', filter_eq']
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · rw [if_pos ha, if_pos hb, if_pos (mk_mem_sym2_iff.2 ⟨ha, hb⟩),
      if_pos ⟨a, ha, Sym2.mem_mk_left a b⟩]
    simp
  · rw [if_pos ha, if_neg hb, if_neg (fun h => hb (mk_mem_sym2_iff.1 h).2),
      if_pos ⟨a, ha, Sym2.mem_mk_left a b⟩]
    simp
  · rw [if_neg ha, if_pos hb, if_neg (fun h => ha (mk_mem_sym2_iff.1 h).1),
      if_pos ⟨b, hb, Sym2.mem_mk_right a b⟩]
    simp
  · have hno : ¬ ∃ v ∈ A, v ∈ s(a, b) := by
      rintro ⟨v, hv, hve⟩
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · exact ha hv
      · exact hb hv
    rw [if_neg ha, if_neg hb, if_neg (fun h => ha (mk_mem_sym2_iff.1 h).1), if_neg hno]
    simp

/-- Local handshake: `∑_{v ∈ A} deg_R v` counts inner edges twice and crossing edges once. -/
theorem sum_deg (R : Finset (Sym2 (Fin n))) (hR : R ⊆ Kn n) (A : Finset (Fin n)) :
    ∑ v ∈ A, deg R v = eIn R A + eTouch R A := by
  simp only [deg, eIn, eTouch, card_filter]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hnd := mem_Kn.1 (hR he)
  clear he
  induction e using Sym2.ind with
  | h a b =>
    rw [← card_filter]
    exact edge_count a b (fun h => hnd (Sym2.mk_isDiag_iff.2 h)) A

theorem filter_Kn_sym2 (A : Finset (Fin n)) :
    (Kn n).filter (· ∈ A.sym2) = A.offDiag.image Sym2.mk.uncurry := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [mem_filter, mem_Kn, Sym2.mk_isDiag_iff, mk_mem_sym2_iff, mem_image, mem_offDiag,
      Prod.exists, Function.uncurry_apply_pair]
    constructor
    · rintro ⟨hab, ha, hb⟩
      exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy, hxy⟩, h⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hxy, hx, hy⟩
      · exact ⟨fun h => hxy h.symm, hy, hx⟩

theorem eIn_Kn (A : Finset (Fin n)) : eIn (Kn n) A = (#A).choose 2 := by
  rw [eIn, filter_Kn_sym2, Sym2.card_image_offDiag]

theorem two_mul_eIn_le {R : Finset (Sym2 (Fin n))} (hR : R ⊆ Kn n) (A : Finset (Fin n)) :
    2 * eIn R A ≤ #A * (#A - 1) := by
  have h1 : eIn R A ≤ eIn (Kn n) A := card_le_card (filter_subset_filter _ hR)
  rw [eIn_Kn, Nat.choose_two_right] at h1
  have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self #A)
  generalize #A * (#A - 1) = P at h1 h2 ⊢
  omega

theorem eIn_sdiff_eq (E : Finset (Sym2 (Fin n))) (A : Finset (Fin n)) :
    eIn (Kn n \ E) A = #((A.offDiag.image Sym2.mk.uncurry).filter (· ∉ E)) := by
  rw [← filter_Kn_sym2]
  unfold eIn
  congr 1
  ext e
  simp only [mem_filter, mem_sdiff]
  tauto

theorem eTouch_le (R : Finset (Sym2 (Fin n))) (W Y : Finset (Fin n))
    (hRW : ∀ e ∈ R, e ∈ W.sym2) : eTouch R Y ≤ eIn R Y + #Y * #(W \ Y) := by
  unfold eTouch eIn
  have hsub : R.filter (fun e => ∃ v ∈ Y, v ∈ e) ⊆
      R.filter (· ∈ Y.sym2) ∪ (Y ×ˢ (W \ Y)).image Sym2.mk.uncurry := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨heR, v, hvY, hve⟩ := he
    by_cases hin : e ∈ Y.sym2
    · exact mem_union_left _ (mem_filter.2 ⟨heR, hin⟩)
    · refine mem_union_right _ ?_
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hve
      have huW : u ∈ W := mem_sym2_iff.1 (hRW _ heR) u (Sym2.mem_mk_right v u)
      have huY : u ∉ Y := fun h => hin (mk_mem_sym2_iff.2 ⟨hvY, h⟩)
      exact mem_image.2 ⟨(v, u), mem_product.2 ⟨hvY, mem_sdiff.2 ⟨huW, huY⟩⟩, rfl⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left (card_image_le.trans (card_product _ _).le) _

theorem eIn_filter_pos (R : Finset (Sym2 (Fin n))) (A : Finset (Fin n)) :
    eIn R A = eIn R (A.filter fun v => 0 < deg R v) := by
  unfold eIn
  congr 1
  refine filter_congr fun e he => ?_
  simp only [mem_sym2_iff, mem_filter]
  exact ⟨fun h v hv => ⟨h v hv, deg_pos_of_mem he hv⟩, fun h v hv => (h v hv).1⟩

theorem eIn_filter_nonfull {E : Finset (Sym2 (Fin n))} (hE : E ⊆ Kn n) (A : Finset (Fin n)) :
    eIn (Kn n \ E) A = eIn (Kn n \ E) (A.filter fun v => deg E v < n - 1) := by
  unfold eIn
  congr 1
  refine filter_congr fun e he => ?_
  simp only [mem_sym2_iff, mem_filter]
  exact ⟨fun h v hv => ⟨h v hv, lt_of_mem_missing hE he hv⟩, fun h v hv => (h v hv).1⟩

/-! ### The literal rule and the assignment model agree -/

theorem oneRound_of_literalRound {E E' : Finset (Sym2 (Fin n))} (h : LiteralRound E E') :
    OneRound E E' := by
  obtain ⟨D, hD⟩ := h
  suffices key : ∀ p : Finset (Sym2 (Fin n)) × Finset (Fin n),
      Relation.ReflTransGen (Turn E) (E, ∅) p → ∃ F, ∃ φ : Sym2 (Fin n) → Fin n,
        p.1 = E ∪ F ∧ F ⊆ Kn n \ E ∧ (∀ e ∈ F, φ e ∈ e ∧ φ e ∈ p.2) ∧
          ∀ v, #(F.filter (φ · = v)) ≤ cap E v by
    obtain ⟨F, φ, h1, h2, h3, h4⟩ := key _ hD
    exact ⟨F, ⟨h2, φ, fun e he => (h3 e he).1, h4⟩, h1⟩
  intro p hp
  induction hp with
  | refl => exact ⟨∅, pick, by simp, empty_subset _, by simp, by simp⟩
  | tail _ hstep ih =>
    cases hstep with
    | mk H D v T hpos hlt hv hT hcard =>
      obtain ⟨F, φ, h1, h2, h3, h4⟩ := ih
      simp only at h1 h3
      have hcapv : cap E v = deg E v := cap_eq_deg_of ⟨hpos, hlt⟩
      obtain ⟨φ', hφ'F, hφ'v⟩ : ∃ φ' : Sym2 (Fin n) → Fin n,
          (∀ e ∈ F, φ' e = φ e) ∧ ∀ e ∉ F, φ' e = v :=
        ⟨fun e => if e ∈ F then φ e else v, fun e he => if_pos he, fun e he => if_neg he⟩
      refine ⟨F ∪ T.image (fun t => s(v, t)), φ', ?_, ?_, ?_, ?_⟩
      · simp only [h1, union_assoc]
      · refine union_subset h2 fun e he => ?_
        obtain ⟨t, ht, rfl⟩ := mem_image.1 he
        obtain ⟨htv, htH⟩ := hT t ht
        refine mem_sdiff.2 ⟨mem_Kn.2 fun hd => htv (Sym2.mk_isDiag_iff.1 hd).symm, fun hE => htH ?_⟩
        rw [h1]
        exact mem_union_left _ hE
      · show ∀ e ∈ F ∪ T.image (fun t => s(v, t)), φ' e ∈ e ∧ φ' e ∈ insert v D
        intro e he
        by_cases heF : e ∈ F
        · rw [hφ'F e heF]
          exact ⟨(h3 e heF).1, mem_insert_of_mem (h3 e heF).2⟩
        · rw [hφ'v e heF]
          rcases mem_union.1 he with h | h
          · exact absurd h heF
          · obtain ⟨t, -, rfl⟩ := mem_image.1 h
            exact ⟨Sym2.mem_mk_left v t, mem_insert_self v D⟩
      · intro u
        by_cases huv : u = v
        · rw [huv]
          have hsub : (F ∪ T.image fun t => s(v, t)).filter (φ' · = v) ⊆ T.image fun t => s(v, t) := by
            intro e he
            rw [mem_filter] at he
            obtain ⟨he1, he2⟩ := he
            by_cases heF : e ∈ F
            · rw [hφ'F e heF] at he2
              exact absurd (he2 ▸ (h3 e heF).2) hv
            · exact (mem_union.1 he1).resolve_left heF
          have h5 := card_le_card hsub
          have h6 : #(T.image fun t => s(v, t)) ≤ #T := card_image_le
          omega
        · refine le_trans (card_le_card fun e he => ?_) (h4 u)
          rw [mem_filter] at he ⊢
          obtain ⟨he1, he2⟩ := he
          by_cases heF : e ∈ F
          · rw [hφ'F e heF] at he2
            exact ⟨heF, he2⟩
          · rw [hφ'v e heF] at he2
            exact absurd he2.symm huv

theorem literalRound_of_oneRound {E E' : Finset (Sym2 (Fin n))} (h : OneRound E E') :
    LiteralRound E E' := by
  obtain ⟨F, ⟨hF, φ, hφ, hcnt⟩, rfl⟩ := h
  have key : ∀ D : Finset (Fin n), (∀ v ∈ D, 0 < deg E v ∧ deg E v < n - 1) →
      Relation.ReflTransGen (Turn E) (E, ∅) (E ∪ F.filter (φ · ∈ D), D) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      have h0 : E ∪ F.filter (φ · ∈ (∅ : Finset (Fin n))) = E := by simp
      rw [h0]
    | insert v D hvD ih =>
      intro hX
      have hv := hX v (mem_insert_self v D)
      have hTcard : #(univ.filter fun t => s(v, t) ∈ F ∧ φ s(v, t) = v) ≤ deg E v := by
        have hinj : Function.Injective fun t : Fin n => s(v, t) := fun a b h => Sym2.congr_right.1 h
        have h1 := card_image_of_injective (univ.filter fun t => s(v, t) ∈ F ∧ φ s(v, t) = v) hinj
        have h2 : (univ.filter fun t => s(v, t) ∈ F ∧ φ s(v, t) = v).image (fun t => s(v, t)) ⊆
            F.filter (φ · = v) := by
          intro e he
          obtain ⟨t, ht, rfl⟩ := mem_image.1 he
          rw [mem_filter] at ht ⊢
          exact ⟨ht.2.1, ht.2.2⟩
        have h3 := card_le_card h2
        have h4 := hcnt v
        rw [cap_eq_deg_of hv] at h4
        omega
      have hstep : Turn E (E ∪ F.filter (φ · ∈ D), D)
          (E ∪ F.filter (φ · ∈ D) ∪
            (univ.filter fun t => s(v, t) ∈ F ∧ φ s(v, t) = v).image (fun t => s(v, t)),
            insert v D) := by
        refine Turn.mk _ _ v _ hv.1 hv.2 hvD (fun t ht => ?_) hTcard
        rw [mem_filter] at ht
        obtain ⟨-, htF, htv⟩ := ht
        have hK := mem_sdiff.1 (hF htF)
        refine ⟨fun h => mem_Kn.1 hK.1 (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl), ?_⟩
        rw [mem_union, mem_filter, not_or, not_and]
        exact ⟨hK.2, fun _ h => hvD (htv ▸ h)⟩
      have heq : E ∪ F.filter (φ · ∈ D) ∪
          (univ.filter fun t => s(v, t) ∈ F ∧ φ s(v, t) = v).image (fun t => s(v, t)) =
            E ∪ F.filter (φ · ∈ insert v D) := by
        rw [union_assoc]
        congr 1
        ext e
        simp only [mem_union, mem_filter, mem_image, mem_univ, true_and, mem_insert]
        constructor
        · rintro (⟨he, hD⟩ | ⟨t, ⟨htF, htv⟩, rfl⟩)
          · exact ⟨he, Or.inr hD⟩
          · exact ⟨htF, Or.inl htv⟩
        · rintro ⟨he, hv' | hD⟩
          · have hve : v ∈ e := hv' ▸ hφ e he
            obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.1 hve
            exact Or.inr ⟨t, ⟨he, hv'⟩, rfl⟩
          · exact Or.inl ⟨he, hD⟩
      rw [heq] at hstep
      exact (ih fun w hw => hX w (mem_insert_of_mem hw)).tail hstep
  have hX : F.filter (φ · ∈ univ.filter fun v => 0 < deg E v ∧ deg E v < n - 1) = F := by
    refine filter_true_of_mem fun e he => mem_filter.2 ⟨mem_univ _, ?_⟩
    have h0 : 0 < #(F.filter (φ · = φ e)) := card_pos.2 ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
    have h1 : 0 < cap E (φ e) := lt_of_lt_of_le h0 (hcnt (φ e))
    unfold cap at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd h1 (lt_irrefl 0)
  have h := key (univ.filter fun v => 0 < deg E v ∧ deg E v < n - 1)
    fun v hv => (mem_filter.1 hv).2
  rw [hX] at h
  exact ⟨_, h⟩

/-- Definition 1 run step by step and the bounded-ownership model give the same outcomes. -/
theorem literalRound_iff_oneRound (E E' : Finset (Sym2 (Fin n))) :
    LiteralRound E E' ↔ OneRound E E' :=
  ⟨oneRound_of_literalRound, literalRound_of_oneRound⟩

/-! ### Hakimi's criterion, deficiency form -/

theorem eIn_le_of_feasible {E F : Finset (Sym2 (Fin n))} (hF : Feasible E F) (A : Finset (Fin n)) :
    eIn F A ≤ ∑ v ∈ A, cap E v := by
  obtain ⟨-, φ, hφ, hcnt⟩ := hF
  have hmap : ∀ e ∈ F.filter (· ∈ A.sym2), φ e ∈ A := fun e he =>
    mem_sym2_iff.1 (mem_filter.1 he).2 _ (hφ e (mem_filter.1 he).1)
  rw [eIn, card_eq_sum_card_fiberwise (f := φ) (s := F.filter (· ∈ A.sym2)) (t := A) hmap]
  refine sum_le_sum fun v _ => le_trans (card_le_card fun e he => ?_) (hcnt v)
  rw [mem_filter] at he ⊢
  exact ⟨(mem_filter.1 he.1).1, he.2⟩

theorem card_le_of_inj {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β) (g : α → β)
    (hmaps : ∀ x ∈ s, g x ∈ t) (hinj : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) : #s ≤ #t :=
  card_le_card_of_injOn g (fun x hx => hmaps x hx) (fun x hx y hy h => hinj x hx y hy h)

/-- Owners of slots: `none` is a dummy owner, `some v` is an endpoint `v`. -/
def slotOwners (e : Sym2 (Fin n)) : Finset (Option (Fin n)) :=
  insert none ((univ.filter (· ∈ e)).map Function.Embedding.some)

/-- `d` dummy slots and `cap E v` slots at each vertex `v`. -/
def slotCap (E : Finset (Sym2 (Fin n))) (d : ℕ) : Option (Fin n) → ℕ
  | none => d
  | some v => cap E v

/-- The slots an edge may be matched to in the Hall argument. -/
def slots (E : Finset (Sym2 (Fin n))) (d : ℕ) (e : Sym2 (Fin n)) :
    Finset (Σ _ : Option (Fin n), ℕ) :=
  (slotOwners e).sigma fun o => range (slotCap E d o)

theorem none_mem_slotOwners (e : Sym2 (Fin n)) : none ∈ slotOwners e := mem_insert_self _ _

theorem some_mem_slotOwners (e : Sym2 (Fin n)) (v : Fin n) : some v ∈ slotOwners e ↔ v ∈ e := by
  simp [slotOwners]

theorem mem_slots {E : Finset (Sym2 (Fin n))} {d : ℕ} {e : Sym2 (Fin n)}
    {p : Σ _ : Option (Fin n), ℕ} : p ∈ slots E d e ↔ p.1 ∈ slotOwners e ∧ p.2 < slotCap E d p.1 := by
  simp [slots]

/-- Deficiency form of Hakimi's theorem, from Hall's theorem: if every `A` spans at most
`∑_{A} cap + d` missing edges, then one global iteration leaves at most `d` edges missing. -/
theorem exists_feasible (E : Finset (Sym2 (Fin n))) (d : ℕ)
    (h : ∀ A : Finset (Fin n), eIn (Kn n \ E) A ≤ ∑ v ∈ A, cap E v + d) :
    ∃ F, Feasible E F ∧ #((Kn n \ E) \ F) ≤ d := by
  classical
  have hall : ∀ s : Finset {e // e ∈ Kn n \ E},
      #s ≤ #(s.biUnion fun x => slots E d x.1) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
    · simp
    have hsub : (insert none ((univ.filter fun v => ∃ x ∈ s, v ∈ x.1).map
        Function.Embedding.some)).sigma (fun o => range (slotCap E d o)) ⊆
          s.biUnion fun x => slots E d x.1 := by
      rintro ⟨o, j⟩ hoj
      simp only [mem_sigma, mem_range] at hoj
      rw [mem_biUnion]
      rcases mem_insert.1 hoj.1 with rfl | hoV
      · exact ⟨x0, hx0, mem_slots.2 ⟨none_mem_slotOwners _, hoj.2⟩⟩
      · obtain ⟨v, hv, rfl⟩ := mem_map.1 hoV
        obtain ⟨x, hx, hvx⟩ := (mem_filter.1 hv).2
        exact ⟨x, hx, mem_slots.2 ⟨(some_mem_slotOwners _ _).2 hvx, hoj.2⟩⟩
    have hcard : #((insert none ((univ.filter fun v => ∃ x ∈ s, v ∈ x.1).map
        Function.Embedding.some)).sigma fun o => range (slotCap E d o)) =
          d + ∑ v ∈ univ.filter (fun v => ∃ x ∈ s, v ∈ x.1), cap E v := by
      rw [card_sigma, sum_insert (by simp), sum_map]
      simp [slotCap]
    have hs : #s ≤ eIn (Kn n \ E) (univ.filter fun v => ∃ x ∈ s, v ∈ x.1) := by
      calc #s = #(s.map (Function.Embedding.subtype _)) := (card_map _).symm
        _ ≤ _ := by
          refine card_le_card fun e he => ?_
          obtain ⟨x, hx, rfl⟩ := mem_map.1 he
          exact mem_filter.2 ⟨x.2, mem_sym2_iff.2 fun v hv => mem_filter.2 ⟨mem_univ v, x, hx, hv⟩⟩
    have h1 := h (univ.filter fun v => ∃ x ∈ s, v ∈ x.1)
    have h2 := card_le_card hsub
    omega
  obtain ⟨f, hfinj, hft⟩ :=
    (all_card_le_biUnion_card_iff_exists_injective fun x : {e // e ∈ Kn n \ E} =>
      slots E d x.1).1 hall
  obtain ⟨φ, hφ⟩ : ∃ φ : Sym2 (Fin n) → Fin n,
      ∀ x : {e // e ∈ Kn n \ E}, ∀ w, (f x).1 = some w → φ x.1 = w := by
    refine ⟨fun e => if h : e ∈ Kn n \ E then ((f ⟨e, h⟩).1).getD (pick e) else pick e,
      fun x w hw => ?_⟩
    show (if h : x.1 ∈ Kn n \ E then ((f ⟨x.1, h⟩).1).getD (pick x.1) else pick x.1) = w
    rw [dif_pos x.2]
    have h1 : (f ⟨x.1, x.2⟩).1 = some w := hw
    rw [h1]
    rfl
  have hown : ∀ x : {e // e ∈ Kn n \ E}, (f x).1 ≠ none → (f x).1 = some (φ x.1) := by
    intro x hx
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hx
    rw [hw, hφ x w hw]
  refine ⟨(univ.filter fun x : {e // e ∈ Kn n \ E} => (f x).1 ≠ none).map
    (Function.Embedding.subtype _), ⟨?_, φ, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨x, -, rfl⟩ := mem_map.1 he
    exact x.2
  · intro e he
    obtain ⟨x, hx, rfl⟩ := mem_map.1 he
    have hmem := (mem_slots.1 (hft x)).1
    rw [hown x (mem_filter.1 hx).2] at hmem
    exact (some_mem_slotOwners _ _).1 hmem
  · intro v
    have hS : #((univ.filter fun x : {e // e ∈ Kn n \ E} => (f x).1 ≠ none).filter
        fun x => φ x.1 = v) ≤ cap E v := by
      refine (card_le_of_inj ((univ.filter fun x : {e // e ∈ Kn n \ E} => (f x).1 ≠ none).filter
        fun x => φ x.1 = v) (range (cap E v)) (fun x : {e // e ∈ Kn n \ E} => (f x).2)
        (fun x hx => ?_) (fun x hx y hy hxy => ?_)).trans (card_range _).le
      · simp only [mem_filter, mem_univ, true_and] at hx
        have h1 := hown x hx.1
        rw [hx.2] at h1
        have h2 := (mem_slots.1 (hft x)).2
        rw [h1] at h2
        simpa [slotCap] using h2
      · simp only [mem_filter, mem_univ, true_and] at hx hy
        have h1 := hown x hx.1
        have h2 := hown y hy.1
        rw [hx.2] at h1
        rw [hy.2] at h2
        exact hfinj (Sigma.ext (h1.trans h2.symm) (heq_of_eq hxy))
    refine le_trans (card_le_card fun e he => ?_) ((card_map (Function.Embedding.subtype _)).le.trans hS)
    rw [mem_filter, mem_map] at he
    obtain ⟨⟨x, hx, rfl⟩, he2⟩ := he
    exact mem_map.2 ⟨x, mem_filter.2 ⟨hx, he2⟩, rfl⟩
  · have hsub : (Kn n \ E) \ (univ.filter fun x : {e // e ∈ Kn n \ E} => (f x).1 ≠ none).map
        (Function.Embedding.subtype _) ⊆
          (univ.filter fun x : {e // e ∈ Kn n \ E} => (f x).1 = none).map
            (Function.Embedding.subtype _) := by
      intro e he
      rw [mem_sdiff] at he
      refine mem_map.2 ⟨⟨e, he.1⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      by_contra hne
      exact he.2 (mem_map.2 ⟨⟨e, he.1⟩, mem_filter.2 ⟨mem_univ _, hne⟩, rfl⟩)
    refine (card_le_card hsub).trans ?_
    rw [card_map]
    refine (card_le_of_inj _ (range d) (fun x : {e // e ∈ Kn n \ E} => (f x).2)
      (fun x hx => ?_) (fun x hx y hy hxy => ?_)).trans (card_range _).le
    · simp only [mem_filter, mem_univ, true_and] at hx
      have h2 := (mem_slots.1 (hft x)).2
      rw [hx] at h2
      simpa [slotCap] using h2
    · simp only [mem_filter, mem_univ, true_and] at hx hy
      exact hfinj (Sigma.ext (hx.trans hy.symm) (heq_of_eq hxy))

/-- Exact criterion for one global iteration to complete `E`. -/
theorem complete_in_one_iff (E : Finset (Sym2 (Fin n))) :
    (∃ F, Feasible E F ∧ Kn n ⊆ E ∪ F) ↔ ∀ A, eIn (Kn n \ E) A ≤ ∑ v ∈ A, cap E v := by
  constructor
  · rintro ⟨F, hF, hK⟩ A
    refine le_trans (card_le_card fun e he => ?_) (eIn_le_of_feasible hF A)
    rw [mem_filter] at he ⊢
    obtain ⟨he1, he2⟩ := he
    rw [mem_sdiff] at he1
    exact ⟨(mem_union.1 (hK he1.1)).resolve_left he1.2, he2⟩
  · intro h
    obtain ⟨F, hF, hR⟩ := exists_feasible E 0 fun A => by simpa using h A
    have h0 : (Kn n \ E) \ F = ∅ := card_eq_zero.1 (Nat.le_zero.1 hR)
    refine ⟨F, hF, fun e he => ?_⟩
    by_cases heE : e ∈ E
    · exact mem_union_left _ heE
    · refine mem_union_right _ ?_
      by_contra hc
      have : e ∈ (Kn n \ E) \ F := mem_sdiff.2 ⟨mem_sdiff.2 ⟨he, heE⟩, hc⟩
      rw [h0] at this
      simp at this

theorem completesIn_one_iff (E : Finset (Sym2 (Fin n))) :
    CompletesIn 1 E ↔ ∀ A, eIn (Kn n \ E) A ≤ ∑ v ∈ A, cap E v := by
  rw [← complete_in_one_iff]
  constructor
  · intro h
    obtain ⟨E', hE', hK⟩ := completesIn_succ.1 h
    obtain ⟨F, hF, rfl⟩ := oneRound_of_literalRound hE'
    exact ⟨F, hF, hK⟩
  · rintro ⟨F, hF, hK⟩
    exact completesIn_succ.2 ⟨E ∪ F, literalRound_of_oneRound ⟨F, hF, rfl⟩, hK⟩

/-! ### Theorem 3: `S ≥ C(n,2)` implies two global iterations suffice -/

theorem split_cases (w k y : ℤ) (hk : 0 ≤ k) (hy : 2 * k + 2 ≤ y) (hyw : y ≤ w) :
    3 * k ≤ y ∨ k * (w + k - 1) ≤ y * (w + k - y) ∨
      w ^ 2 - w * k + k ^ 2 - w - k ≤ 3 * y * (w + k - y) := by
  rcases le_or_gt (3 * k) y with h | h
  · exact Or.inl h
  right
  have h' : y ≤ 3 * k - 1 := by omega
  rcases le_or_gt (5 * k) (w + k) with h5 | h5
  · left
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ y - 2 * k) (by linarith : (0:ℤ) ≤ 3 * k - y),
      mul_nonneg (by linarith : (0:ℤ) ≤ y - 2 * k) (by linarith : (0:ℤ) ≤ w + k - 5 * k),
      mul_nonneg hk (by linarith : (0:ℤ) ≤ w + k - 4 * k + 1)]
  · right
    have hw : w ≤ 4 * k - 1 := by omega
    have hk3 : 3 ≤ k := by omega
    nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ y - 2 * k - 2) (by linarith : (0:ℤ) ≤ w - y),
      mul_nonneg (by linarith : (0:ℤ) ≤ y - 2 * k - 2) (by linarith : (0:ℤ) ≤ 4 * k - 1 - w),
      mul_nonneg (by linarith : (0:ℤ) ≤ 3 * k - 1 - y) (by linarith : (0:ℤ) ≤ k - 3),
      mul_nonneg (by linarith : (0:ℤ) ≤ w - y) (by linarith : (0:ℤ) ≤ w - y),
      mul_nonneg (by linarith : (0:ℤ) ≤ w - y) (by linarith : (0:ℤ) ≤ 4 * k - 1 - w),
      mul_nonneg (by linarith : (0:ℤ) ≤ 4 * k - 1 - w) (by linarith : (0:ℤ) ≤ 4 * k - 1 - w)]

theorem numeric_round (N w k y a b r δ : ℤ) (hN : N = w + k) (hk : 0 ≤ k) (hy : 1 ≤ y)
    (hyw : y ≤ w) (D1 : δ ≤ k * (N - 1)) (D2 : 3 * δ ≤ w ^ 2 - w * k + k ^ 2 - w - k)
    (hA : 2 * a ≤ y * (y - 1)) (hB : b ≤ a + y * (w - y)) (hab : a ≤ b) (hbr : b ≤ r)
    (hr : r ≤ δ) : 2 * a + b + y ≤ y * N := by
  subst hN
  rcases le_or_gt y (2 * k + 1) with h | h
  · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ y) (by linarith : (0:ℤ) ≤ 2 * k + 1 - y)]
  · rcases split_cases w k y hk (by linarith) hyw with h3 | h3 | h3
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ y - 3 * k) (by linarith : (0:ℤ) ≤ w + k - 1)]
    · nlinarith
    · nlinarith

theorem numeric_delta (N w k iW tW iC tC cW cC Mc : ℤ) (hN : N = w + k) (hiC : 0 ≤ iC)
    (F1 : cW + (iW + tW) + w = w * N) (F2 : cC + (iC + tC) + k ≤ k * N) (F3 : Mc ≤ cW + cC)
    (F4 : iW + tC = Mc) (F4' : iC + tW = Mc) (F5 : 2 * iW ≤ w * (w - 1)) (F6 : iW ≤ tW) :
    iW - cW ≤ k * (N - 1) ∧ 3 * (iW - cW) ≤ w ^ 2 - w * k + k ^ 2 - w - k := by
  subst hN
  constructor <;> nlinarith

/-- The two bounds on the deficiency `δ = e_Ḡ(W) - c(W)` used in round two. -/
theorem delta_bounds (E : Finset (Sym2 (Fin n))) (hE : E ⊆ Kn n) (hS : #(Kn n) ≤ kokSum E)
    (W : Finset (Fin n)) (hW : ∀ v ∈ W, deg E v < n - 1) :
    (eIn (Kn n \ E) W : ℤ) - ∑ v ∈ W, (cap E v : ℤ) ≤ (#Wᶜ : ℤ) * ((n : ℤ) - 1) ∧
    3 * ((eIn (Kn n \ E) W : ℤ) - ∑ v ∈ W, (cap E v : ℤ)) ≤
      (#W : ℤ) ^ 2 - #W * #Wᶜ + (#Wᶜ : ℤ) ^ 2 - #W - #Wᶜ := by
  have hMK : Kn n \ E ⊆ Kn n := sdiff_subset
  have hv1 : ∀ v : Fin n, deg E v + deg (Kn n \ E) v + 1 = n := fun v => by
    have := deg_add E hE v
    have := v.isLt
    omega
  have F1 : ∑ v ∈ W, cap E v + (eIn (Kn n \ E) W + eTouch (Kn n \ E) W) + #W = #W * n := by
    have h : ∑ v ∈ W, (cap E v + deg (Kn n \ E) v + 1) = ∑ v ∈ W, n :=
      sum_congr rfl fun v hv => by rw [cap_eq_of_lt (hW v hv)]; exact hv1 v
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
    rw [sum_deg _ hMK W] at h
    omega
  have F2 : ∑ v ∈ Wᶜ, cap E v + (eIn (Kn n \ E) Wᶜ + eTouch (Kn n \ E) Wᶜ) + #Wᶜ ≤ #Wᶜ * n := by
    have h : ∑ v ∈ Wᶜ, (cap E v + deg (Kn n \ E) v + 1) ≤ ∑ v ∈ Wᶜ, n :=
      sum_le_sum fun v _ => by
        have := hv1 v
        have := cap_le_deg (E := E) (v := v)
        omega
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
    rw [sum_deg _ hMK Wᶜ] at h
    omega
  have F3 : #(Kn n \ E) ≤ ∑ v ∈ W, cap E v + ∑ v ∈ Wᶜ, cap E v := by
    rw [sum_add_sum_compl]
    have := card_sdiff_add_card_eq_card hE
    unfold kokSum at hS
    omega
  have F4 : eIn (Kn n \ E) W + eTouch (Kn n \ E) Wᶜ = #(Kn n \ E) := by
    have h : (Kn n \ E).filter (fun e => ∃ v ∈ Wᶜ, v ∈ e) =
        (Kn n \ E).filter (fun e => ¬ e ∈ W.sym2) := by
      refine filter_congr fun e _ => ?_
      simp only [mem_sym2_iff, mem_compl, not_forall]
      constructor <;> rintro ⟨v, h1, h2⟩ <;> exact ⟨v, h2, h1⟩
    unfold eTouch eIn
    rw [h]
    exact card_filter_add_card_filter_not _
  have F4' : eIn (Kn n \ E) Wᶜ + eTouch (Kn n \ E) W = #(Kn n \ E) := by
    have h : (Kn n \ E).filter (fun e => ∃ v ∈ W, v ∈ e) =
        (Kn n \ E).filter (fun e => ¬ e ∈ Wᶜ.sym2) := by
      refine filter_congr fun e _ => ?_
      simp only [mem_sym2_iff, mem_compl, not_forall, not_not]
      constructor <;> rintro ⟨v, h1, h2⟩ <;> exact ⟨v, h2, h1⟩
    unfold eTouch eIn
    rw [h]
    exact card_filter_add_card_filter_not _
  have F5 := two_mul_eIn_le hMK W
  have F6 := eIn_le_eTouch (Kn n \ E) W
  have hwk := card_add_card_compl W
  rw [Fintype.card_fin] at hwk
  have hN : (n : ℤ) = #W + #Wᶜ := by exact_mod_cast hwk.symm
  have F5' : 2 * (eIn (Kn n \ E) W : ℤ) ≤ #W * ((#W : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos #W with h | h
    · have h0 : eIn (Kn n \ E) W = 0 := by rw [h] at F5; omega
      simp [h0, h]
    · have h1 : ((#W - 1 : ℕ) : ℤ) = #W - 1 := by omega
      have h2 := (Nat.cast_le (α := ℤ)).2 F5
      push_cast at h2
      rw [h1] at h2
      exact h2
  exact numeric_delta (n : ℤ) #W #Wᶜ (eIn (Kn n \ E) W) (eTouch (Kn n \ E) W)
    (eIn (Kn n \ E) Wᶜ) (eTouch (Kn n \ E) Wᶜ) (∑ v ∈ W, (cap E v : ℤ)) (∑ v ∈ Wᶜ, (cap E v : ℤ))
    #(Kn n \ E) hN (by positivity) (by exact_mod_cast F1) (by exact_mod_cast F2)
    (by exact_mod_cast F3) (by exact_mod_cast F4) (by exact_mod_cast F4') F5'
    (by exact_mod_cast F6)

/-- Round two: the missing edges lie inside `W` and are few enough, so one more iteration
completes the graph. -/
theorem round_two (E₁ : Finset (Sym2 (Fin n))) (hE₁ : E₁ ⊆ Kn n) (W : Finset (Fin n))
    (hRW : ∀ e ∈ Kn n \ E₁, e ∈ W.sym2) (k δ : ℤ) (hk : 0 ≤ k) (hnk : (n : ℤ) = #W + k)
    (hRδ : (#(Kn n \ E₁) : ℤ) ≤ δ) (D1 : δ ≤ k * ((n : ℤ) - 1))
    (D2 : 3 * δ ≤ (#W : ℤ) ^ 2 - #W * k + k ^ 2 - #W - k) (Y : Finset (Fin n)) :
    eIn (Kn n \ E₁) Y ≤ ∑ v ∈ Y, cap E₁ v := by
  have hRK : Kn n \ E₁ ⊆ Kn n := sdiff_subset
  rw [eIn_filter_pos]
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = Y.filter fun v => 0 < deg (Kn n \ E₁) v := ⟨_, rfl⟩
  rw [← hY']
  have hY'Y : Y' ⊆ Y := by rw [hY']; exact filter_subset _ _
  have hpos : ∀ v ∈ Y', 0 < deg (Kn n \ E₁) v := fun v hv => by
    rw [hY'] at hv
    exact (mem_filter.1 hv).2
  have hY'W : Y' ⊆ W := fun v hv => by
    obtain ⟨e, he⟩ := card_pos.1 (hpos v hv)
    rw [mem_filter] at he
    exact mem_sym2_iff.1 (hRW e he.1) v he.2
  refine le_trans ?_ (sum_le_sum_of_subset hY'Y)
  have hcap : ∀ v ∈ Y', cap E₁ v + deg (Kn n \ E₁) v + 1 = n := fun v hv => by
    have h1 := deg_add E₁ hE₁ v
    have h2 := hpos v hv
    have h3 := v.isLt
    rw [cap_eq_of_lt (by omega)]
    omega
  have hsum := sum_congr rfl hcap
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
  rw [sum_deg _ hRK Y'] at hsum
  have hA := two_mul_eIn_le hRK Y'
  have hB := eTouch_le _ W Y' hRW
  have hWY := card_sdiff_add_card_eq_card hY'W
  have hab := eIn_le_eTouch (Kn n \ E₁) Y'
  have hbr : eTouch (Kn n \ E₁) Y' ≤ #(Kn n \ E₁) := by unfold eTouch; exact card_filter_le _ _
  rcases Nat.eq_zero_or_pos #Y' with hy | hy
  · rw [hy] at hA
    omega
  have hyw : #Y' ≤ #W := card_le_card hY'W
  have hA' : 2 * (eIn (Kn n \ E₁) Y' : ℤ) ≤ #Y' * ((#Y' : ℤ) - 1) := by
    have h1 : ((#Y' - 1 : ℕ) : ℤ) = #Y' - 1 := by omega
    have h := (Nat.cast_le (α := ℤ)).2 hA
    push_cast at h
    rw [h1] at h
    exact h
  have hB' : (eTouch (Kn n \ E₁) Y' : ℤ) ≤ eIn (Kn n \ E₁) Y' + #Y' * ((#W : ℤ) - #Y') := by
    have h1 : ((#(W \ Y') : ℕ) : ℤ) = #W - #Y' := by omega
    have h := (Nat.cast_le (α := ℤ)).2 hB
    push_cast at h
    rw [h1] at h
    exact h
  have key := numeric_round (n : ℤ) #W k #Y' (eIn (Kn n \ E₁) Y') (eTouch (Kn n \ E₁) Y')
    #(Kn n \ E₁) δ hnk hk (by omega) (by exact_mod_cast hyw) D1 D2 hA' hB'
    (by exact_mod_cast hab) (by exact_mod_cast hbr) hRδ
  have key' : 2 * eIn (Kn n \ E₁) Y' + eTouch (Kn n \ E₁) Y' + #Y' ≤ #Y' * n := by
    exact_mod_cast key
  omega

/-- Theorem 3: if `S(E) ≥ C(n,2)` then two global iterations complete `E`. -/
theorem two_rounds (E : Finset (Sym2 (Fin n))) (hE : E ⊆ Kn n) (hS : #(Kn n) ≤ kokSum E) :
    ∃ F₁, Feasible E F₁ ∧ ∃ F₂, Feasible (E ∪ F₁) F₂ ∧ Kn n ⊆ E ∪ F₁ ∪ F₂ := by
  classical
  have hMK : Kn n \ E ⊆ Kn n := sdiff_subset
  obtain ⟨W, hWP, hWmax⟩ : ∃ W ∈ (univ.filter fun v => deg E v < n - 1).powerset,
      ∀ A ∈ (univ.filter fun v => deg E v < n - 1).powerset,
        eIn (Kn n \ E) A - ∑ v ∈ A, cap E v ≤ eIn (Kn n \ E) W - ∑ v ∈ W, cap E v :=
    exists_max_image _ (fun A => eIn (Kn n \ E) A - ∑ v ∈ A, cap E v) ⟨∅, empty_mem_powerset _⟩
  have hWn : ∀ v ∈ W, deg E v < n - 1 := fun v hv => (mem_filter.1 (mem_powerset.1 hWP hv)).2
  obtain ⟨d, hd⟩ : ∃ d, d = eIn (Kn n \ E) W - ∑ v ∈ W, cap E v := ⟨_, rfl⟩
  have hall : ∀ A, eIn (Kn n \ E) A ≤ ∑ v ∈ A, cap E v + d := by
    intro A
    have h1 := eIn_filter_nonfull hE A
    have h2 : ∑ v ∈ A.filter (fun v => deg E v < n - 1), cap E v ≤ ∑ v ∈ A, cap E v :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := hWmax (A.filter fun v => deg E v < n - 1)
      (mem_powerset.2 fun v hv => mem_filter.2 ⟨mem_univ v, (mem_filter.1 hv).2⟩)
    omega
  obtain ⟨F, hF, hRd⟩ := exists_feasible E d hall
  have hFM : F ⊆ Kn n \ E := hF.1
  have hsplit : eIn (Kn n \ E) W ≤ eIn F W + eIn ((Kn n \ E) \ F) W := by
    unfold eIn
    refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
    rw [mem_filter] at he
    by_cases heF : e ∈ F
    · exact mem_union_left _ (mem_filter.2 ⟨heF, he.2⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨he.1, heF⟩, he.2⟩)
  have hFW := eIn_le_of_feasible hF W
  have hRWle : eIn ((Kn n \ E) \ F) W ≤ #((Kn n \ E) \ F) := by
    unfold eIn; exact card_filter_le _ _
  have hRin : eIn ((Kn n \ E) \ F) W = #((Kn n \ E) \ F) := by omega
  have hRW : ∀ e ∈ (Kn n \ E) \ F, e ∈ W.sym2 := by
    unfold eIn at hRin
    exact card_filter_eq_iff.1 hRin
  have hE₁K : E ∪ F ⊆ Kn n := union_subset hE (hFM.trans hMK)
  have hmiss₁ : Kn n \ (E ∪ F) = (Kn n \ E) \ F := by
    ext e
    simp only [mem_sdiff, mem_union, not_or, and_assoc]
  by_cases hR0 : (Kn n \ E) \ F = ∅
  · refine ⟨F, hF, ∅, ⟨empty_subset _, pick, by simp, by simp⟩, fun e he => ?_⟩
    by_contra hc
    have : e ∈ Kn n \ (E ∪ F) := mem_sdiff.2 ⟨he, fun h => hc (mem_union_left _ h)⟩
    rw [hmiss₁, hR0] at this
    simp at this
  have hRpos : 0 < #((Kn n \ E) \ F) := card_pos.2 (nonempty_iff_ne_empty.2 hR0)
  obtain ⟨D1, D2⟩ := delta_bounds E hE hS W hWn
  have hk0 : (0 : ℤ) ≤ #Wᶜ := by positivity
  have hnZ : (n : ℤ) = #W + #Wᶜ := by
    have := card_add_card_compl W
    rw [Fintype.card_fin] at this
    exact_mod_cast this.symm
  have hδ : (#((Kn n \ E) \ F) : ℤ) ≤ (eIn (Kn n \ E) W : ℤ) - ∑ v ∈ W, (cap E v : ℤ) := by
    have h1 : ∑ v ∈ W, cap E v + #((Kn n \ E) \ F) ≤ eIn (Kn n \ E) W := by omega
    have h2 := (Nat.cast_le (α := ℤ)).2 h1
    push_cast at h2
    linarith
  refine ⟨F, hF, (complete_in_one_iff (E ∪ F)).2 ?_⟩
  exact round_two (E ∪ F) hE₁K W (by rw [hmiss₁]; exact hRW) _ _ hk0 hnZ
    (by rw [hmiss₁]; exact hδ) D1 D2

theorem completesIn_two (E : Finset (Sym2 (Fin n))) (hE : E ⊆ Kn n) (hS : #(Kn n) ≤ kokSum E) :
    CompletesIn 2 E := by
  obtain ⟨F₁, hF₁, F₂, hF₂, hK⟩ := two_rounds E hE hS
  exact completesIn_succ.2 ⟨E ∪ F₁, literalRound_of_oneRound ⟨F₁, hF₁, rfl⟩,
    completesIn_succ.2 ⟨E ∪ F₁ ∪ F₂, literalRound_of_oneRound ⟨F₂, hF₂, rfl⟩, hK⟩⟩

/-! ### Values of the Marcello number -/

theorem marcelloNum_eq_one_iff {E : Finset (Sym2 (Fin n))} (h0 : ¬ Kn n ⊆ E) :
    marcelloNum E = 1 ↔ CompletesIn 1 E := by
  unfold marcelloNum
  constructor
  · intro h
    have hm := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ h)
    rw [h] at hm
    exact hm
  · intro h1
    have hle : sInf {k | CompletesIn k E} ≤ 1 := Nat.sInf_le h1
    have hne : sInf {k | CompletesIn k E} ≠ 0 := by
      intro h
      rcases Nat.sInf_eq_zero.1 h with h | h
      · exact h0 h
      · have : (1 : ℕ) ∈ ({k | CompletesIn k E} : Set ℕ) := h1
        rw [h] at this
        simp at this
    omega

theorem marcelloNum_mem {E : Finset (Sym2 (Fin n))} (h0 : ¬ CompletesIn 0 E) (h2 : CompletesIn 2 E) :
    marcelloNum E ≠ 0 ∧ marcelloNum E ≤ 2 ∧ CompletesIn (marcelloNum E) E := by
  unfold marcelloNum
  have hm := Nat.sInf_mem (⟨2, h2⟩ : ({k | CompletesIn k E} : Set ℕ).Nonempty)
  refine ⟨fun h => h0 ?_, Nat.sInf_le h2, hm⟩
  rw [h] at hm
  exact hm

theorem marcelloNum_one_or_two {E : Finset (Sym2 (Fin n))} (h0 : ¬ CompletesIn 0 E)
    (h2 : CompletesIn 2 E) : marcelloNum E = 1 ∨ marcelloNum E = 2 := by
  obtain ⟨h1, h3, -⟩ := marcelloNum_mem h0 h2
  omega

theorem marcelloNum_eq_two {E : Finset (Sym2 (Fin n))} (h0 : ¬ CompletesIn 0 E)
    (h1 : ¬ CompletesIn 1 E) (h2 : CompletesIn 2 E) : marcelloNum E = 2 := by
  obtain ⟨h4, h3, hm⟩ := marcelloNum_mem h0 h2
  rcases marcelloNum_one_or_two h0 h2 with h | h
  · rw [h] at hm
    exact absurd hm h1
  · exact h

end Core

/-! ## Simple graphs -/

section Graph

variable {n : ℕ}

/-- `μ(G)`, the Marcello number of `G`. -/
noncomputable def marcelloNumber (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  marcelloNum G.edgeFinset

/-- `S(G) = ∑_{0 < deg v < n-1} deg v + |E(G)|`. -/
def kokS (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ∑ v, (if 0 < G.degree v ∧ G.degree v < n - 1 then G.degree v else 0) + #G.edgeFinset

theorem kokS_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    kokS G = kokSum G.edgeFinset := by
  simp only [kokS, kokSum, cap, deg_edgeFinset]

theorem card_Kn : #(Kn n) = n.choose 2 := by
  have h := eIn_Kn (n := n) univ
  rw [eIn, filter_true_of_mem fun e _ => mem_sym2_iff.2 fun v _ => mem_univ v, card_univ,
    Fintype.card_fin] at h
  exact h

theorem edgeFinset_subset_Kn (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeFinset ⊆ Kn n := fun _ he =>
  mem_Kn.2 (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he))

theorem not_Kn_subset (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G ≠ ⊤) :
    ¬ Kn n ⊆ G.edgeFinset := by
  rw [Kn_eq_top, SimpleGraph.edgeFinset_subset_edgeFinset]
  exact fun h => hG (top_le_iff.1 h)

theorem compl_edgeFinset_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Kn n \ G.edgeFinset = Gᶜ.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | h a b => simp [Kn]

theorem hakimi_iff_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ A : Finset (Fin n), eIn (Kn n \ G.edgeFinset) A ≤ ∑ v ∈ A, cap G.edgeFinset v) ↔
      ∀ A : Finset (Fin n), #(Gᶜ.edgeFinset.filter (· ∈ A.sym2)) ≤ ∑ v ∈ A, G.degree v := by
  rw [← compl_edgeFinset_eq G]
  constructor
  · intro h A
    refine (h A).trans (sum_le_sum fun v _ => ?_)
    rw [← deg_edgeFinset]
    exact cap_le_deg
  · intro h A
    rw [eIn_filter_nonfull (edgeFinset_subset_Kn G)]
    refine le_trans (h _) ?_
    refine le_trans (le_of_eq (sum_congr rfl fun v hv => ?_))
      (sum_le_sum_of_subset (filter_subset _ _))
    rw [← deg_edgeFinset, cap_eq_of_lt (mem_filter.1 hv).2]

/-- **Exact criterion.** For non-complete `G`, `μ(G) = 1` iff every vertex set `A` spans at most
`∑_{v ∈ A} deg v` edges of the complement. -/
theorem marcello_one_iff_hakimi (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G ≠ ⊤) :
    marcelloNumber G = 1 ↔
      ∀ A : Finset (Fin n), #(Gᶜ.edgeFinset.filter (· ∈ A.sym2)) ≤ ∑ v ∈ A, G.degree v := by
  rw [marcelloNumber, marcelloNum_eq_one_iff (not_Kn_subset G hG), completesIn_one_iff,
    hakimi_iff_degree]

/-- **Conjecture 1(b), stronger form.** Every non-complete `G` with `S(G) ≥ C(n,2)` has
`μ(G) ∈ {1, 2}`; no connectivity or pendant condition is needed. -/
theorem kok_conjecture_1b_strong (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G ≠ ⊤)
    (hS : n.choose 2 ≤ kokS G) : marcelloNumber G = 1 ∨ marcelloNumber G = 2 :=
  marcelloNum_one_or_two (not_Kn_subset G hG)
    (completesIn_two _ (edgeFinset_subset_Kn G) (by rw [card_Kn, ← kokS_eq]; exact hS))

theorem kok_mu_le_two (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G ≠ ⊤)
    (hS : n.choose 2 ≤ kokS G) : 1 ≤ marcelloNumber G ∧ marcelloNumber G ≤ 2 := by
  rcases kok_conjecture_1b_strong G hG hS with h | h <;> omega

/-- Conjecture 1(a) of Kok. -/
def KokConjecture1a : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G ≠ ⊤ → G.Connected →
    #(univ.filter fun v => G.degree v = 1) ≤ 1 → n.choose 2 < kokS G → marcelloNumber G = 1

/-- Conjecture 1(b) of Kok. -/
def KokConjecture1b : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G ≠ ⊤ → G.Connected →
    #(univ.filter fun v => G.degree v = 1) ≤ 1 → kokS G = n.choose 2 →
      marcelloNumber G = 1 ∨ marcelloNumber G = 2

theorem kok_conjecture_1b : KokConjecture1b := by
  intro n G _ hG _ _ hS
  exact kok_conjecture_1b_strong G hG hS.ge

/-! ### Graphs from explicit edge lists -/

/-- The simple graph with edge set `E`. -/
def ofEdges (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) : SimpleGraph (Fin n) where
  Adj a b := s(a, b) ∈ E
  symm := ⟨fun a b h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun a h => hE _ h (Sym2.mk_isDiag_iff.2 rfl)⟩

instance (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    DecidableRel (ofEdges E hE).Adj :=
  fun a b => inferInstanceAs (Decidable (s(a, b) ∈ E))

theorem edgeFinset_ofEdges (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    (ofEdges E hE).edgeFinset = E := by
  ext e
  induction e using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Iff.rfl

theorem degree_ofEdges (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : Fin n) :
    (ofEdges E hE).degree v = deg E v := by
  rw [← deg_edgeFinset, edgeFinset_ofEdges]

theorem kokS_ofEdges (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    kokS (ofEdges E hE) = kokSum E := by
  rw [kokS_eq, edgeFinset_ofEdges]

theorem connected_of_reach {G : SimpleGraph (Fin n)} (r : Fin n) (h : ∀ u, G.Reachable r u) :
    G.Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨r, h⟩

/-- `μ = 2` from an explicit violating set `U` and `S ≥ C(n,2)`. -/
theorem marcelloNumber_ofEdges_eq_two (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (U : Finset (Fin n))
    (hU : ∑ v ∈ U, cap E v < #((U.offDiag.image Sym2.mk.uncurry).filter (· ∉ E)))
    (hS : n.choose 2 ≤ kokSum E) : marcelloNumber (ofEdges E hE) = 2 := by
  unfold marcelloNumber
  rw [edgeFinset_ofEdges]
  have hEK : E ⊆ Kn n := fun e he => mem_Kn.2 (hE e he)
  refine marcelloNum_eq_two ?_ ?_ (completesIn_two E hEK (by rw [card_Kn]; exact hS))
  · intro h
    have h1 : eIn (Kn n \ E) U = 0 := by
      rw [sdiff_eq_empty_iff_subset.2 (completesIn_zero.1 h)]
      simp [eIn]
    rw [eIn_sdiff_eq] at h1
    omega
  · rw [completesIn_one_iff]
    intro h
    have h1 := h U
    rw [eIn_sdiff_eq] at h1
    omega

/-- `μ = 1` from the Hakimi condition checked in the `offDiag` form. -/
theorem marcelloNumber_ofEdges_eq_one (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hK : ¬ Kn n ⊆ E)
    (h : ∀ A : Finset (Fin n), #((A.offDiag.image Sym2.mk.uncurry).filter (· ∉ E)) ≤
      ∑ v ∈ A, cap E v) : marcelloNumber (ofEdges E hE) = 1 := by
  unfold marcelloNumber
  rw [edgeFinset_ofEdges, marcelloNum_eq_one_iff hK, completesIn_one_iff]
  intro A
  rw [eIn_sdiff_eq]
  exact h A

/-! ### Part (a): the 7-vertex counterexample -/

/-- `G7`: hub `6` joined to `0,…,4`, plus `04`, `15`, `25`. -/
def E7 : Finset (Sym2 (Fin 7)) :=
  {s(0, 4), s(0, 6), s(1, 5), s(1, 6), s(2, 5), s(2, 6), s(3, 6), s(4, 6)}

theorem E7_nodiag : ∀ e ∈ E7, ¬ e.IsDiag := by decide +kernel

abbrev G7 : SimpleGraph (Fin 7) := ofEdges E7 E7_nodiag

theorem G7_ne_top : G7 ≠ ⊤ := by
  intro h
  have h01 : G7.Adj 0 1 := by rw [h, SimpleGraph.top_adj]; decide
  exact absurd h01 (by decide +kernel)

theorem G7_connected : G7.Connected := by
  have r : ∀ a b : Fin 7, s(a, b) ∈ E7 → G7.Reachable a b := fun a b h =>
    SimpleGraph.Adj.reachable h
  refine connected_of_reach 6 fun u => ?_
  fin_cases u
  · exact r 6 _ (by decide +kernel)
  · exact r 6 _ (by decide +kernel)
  · exact r 6 _ (by decide +kernel)
  · exact r 6 _ (by decide +kernel)
  · exact r 6 _ (by decide +kernel)
  · exact (r 6 1 (by decide +kernel)).trans (r 1 _ (by decide +kernel))
  · exact SimpleGraph.Reachable.refl _

theorem G7_pendants : #(univ.filter fun v => G7.degree v = 1) = 1 := by
  simp only [degree_ofEdges]
  decide +kernel

theorem G7_S : kokS G7 = 24 := by
  rw [kokS_ofEdges]
  decide +kernel

/-- `U = {0,…,5}` spans `12` missing edges but has capacity `11`; `S = 24 ≥ 21` gives `μ ≤ 2`. -/
theorem G7_marcello : marcelloNumber G7 = 2 :=
  marcelloNumber_ofEdges_eq_two E7 E7_nodiag {0, 1, 2, 3, 4, 5} (by decide +kernel)
    (by decide +kernel)

/-- **Conjecture 1(a) is false.** -/
theorem kok_conjecture_1a_false : ¬ KokConjecture1a := by
  intro h
  have h1 := h 7 G7 G7_ne_top G7_connected G7_pendants.le (by rw [G7_S]; decide)
  rw [G7_marcello] at h1
  exact absurd h1 (by decide)

/-! ### Part (a): a pendant-free family for every `n ≥ 10` -/

/-- Adjacency of `famGraph`: `I = {0,…,5}` is independent, `Q = {6,…,n-1}` is a clique,
`0, 1, 2` are joined to `6, 7` and `3, 4, 5` to `8, 9`. -/
abbrev famRel (a b : ℕ) : Prop :=
  a ≠ b ∧ ((6 ≤ a ∧ 6 ≤ b) ∨ (a < 3 ∧ (b = 6 ∨ b = 7)) ∨ (b < 3 ∧ (a = 6 ∨ a = 7)) ∨
    (3 ≤ a ∧ a < 6 ∧ (b = 8 ∨ b = 9)) ∨ (3 ≤ b ∧ b < 6 ∧ (a = 8 ∨ a = 9)))

def famGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := famRel u.val v.val
  symm := ⟨fun u v h => by simp only [famRel] at h ⊢; omega⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (famGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable (famRel u.val v.val))

theorem fam_adj {u v : Fin n} : (famGraph n).Adj u v ↔ famRel u.val v.val := Iff.rfl

theorem fam_adj_of {u v : Fin n} {a b : ℕ} (hu : u.val = a) (hv : v.val = b) (h : famRel a b) :
    (famGraph n).Adj u v := by
  subst hu hv
  exact h

theorem degree_ge {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v : Fin n} {S : Finset (Fin n)}
    (h : ∀ w ∈ S, G.Adj v w) : #S ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card fun w hw => by simpa using h w hw

theorem degree_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v : Fin n} {S : Finset (Fin n)}
    (h : ∀ w, G.Adj v w → w ∈ S) : G.degree v ≤ #S := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card fun w hw => h w (by simpa using hw)

theorem degree_lt {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v u : Fin n} (hne : u ≠ v)
    (hna : ¬ G.Adj v u) : G.degree v < n - 1 := by
  have h := degree_le (G := G) (v := v) (S := (univ.erase v).erase u) fun w hw =>
    mem_erase.2 ⟨fun h => hna (h ▸ hw), mem_erase.2 ⟨(G.ne_of_adj hw).symm, mem_univ w⟩⟩
  rw [card_erase_of_mem (mem_erase.2 ⟨hne, mem_univ u⟩), card_erase_of_mem (mem_univ v), card_univ,
    Fintype.card_fin] at h
  have := u.isLt
  have := v.isLt
  have : u.val ≠ v.val := fun h => hne (Fin.ext h)
  omega

theorem fam_ne_top (hn : 10 ≤ n) : famGraph n ≠ ⊤ := by
  intro h
  have h01 : (famGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [h]
    simp
  have h' : famRel 0 1 := h01
  unfold famRel at h'
  omega

theorem fam_connected (hn : 10 ≤ n) : (famGraph n).Connected := by
  have h6n : 6 < n := by omega
  have h8n : 8 < n := by omega
  refine connected_of_reach ⟨6, h6n⟩ fun u => ?_
  by_cases h6 : u.val = 6
  · obtain rfl : u = ⟨6, h6n⟩ := Fin.ext h6
    exact SimpleGraph.Reachable.refl _
  by_cases hI : 3 ≤ u.val ∧ u.val < 6
  · have h8 : (famGraph n).Adj ⟨6, h6n⟩ ⟨8, h8n⟩ :=
      fam_adj_of (a := 6) (b := 8) rfl rfl (by unfold famRel; omega)
    have h8u : (famGraph n).Adj ⟨8, h8n⟩ u :=
      fam_adj_of (a := 8) (b := u.val) rfl rfl (by unfold famRel; omega)
    exact h8.reachable.trans h8u.reachable
  · have h6u : (famGraph n).Adj ⟨6, h6n⟩ u :=
      fam_adj_of (a := 6) (b := u.val) rfl rfl (by unfold famRel; omega)
    exact h6u.reachable

theorem fam_deg_lb (hn : 10 ≤ n) (v : Fin n) :
    (if v.val < 6 then 2 else if v.val < 10 then n - 4 else n - 7) ≤ (famGraph n).degree v := by
  have h6n : 6 < n := by omega
  have hQ : 6 ≤ v.val → n - 7 ≤ #((Ici (⟨6, h6n⟩ : Fin n)).erase v) := fun hv => by
    rw [card_erase_of_mem (s := Ici (⟨6, h6n⟩ : Fin n)) (a := v)
      (mem_Ici.2 (Fin.le_iff_val_le_val.2 hv))]
    have : #(Ici (⟨6, h6n⟩ : Fin n)) = n - 6 := Fin.card_Ici _
    omega
  have hQadj : ∀ w ∈ (Ici (⟨6, h6n⟩ : Fin n)).erase v, 6 ≤ v.val → (famGraph n).Adj v w := by
    intro w hw hv
    rw [mem_erase, mem_Ici] at hw
    have h1 : 6 ≤ w.val := Fin.le_iff_val_le_val.1 hw.2
    have h2 : w.val ≠ v.val := fun h => hw.1 (Fin.ext h)
    exact fam_adj.2 (by unfold famRel; omega)
  have hQdisj : ∀ T : Finset (Fin n), (∀ w ∈ T, w.val < 6) →
      Disjoint ((Ici (⟨6, h6n⟩ : Fin n)).erase v) T := by
    intro T hT
    rw [disjoint_left]
    intro w h1 h2
    have h3 : 6 ≤ w.val := Fin.le_iff_val_le_val.1 (mem_Ici.1 (mem_erase.1 h1).2)
    have h4 := hT w h2
    omega
  split_ifs with h6 h10
  · by_cases h3 : v.val < 3
    · have hS := degree_ge (G := famGraph n) (v := v)
        (S := {⟨6, h6n⟩, ⟨7, by omega⟩}) fun w hw => by
          rw [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact fam_adj_of (a := v.val) (b := 6) rfl rfl (by unfold famRel; omega)
          · exact fam_adj_of (a := v.val) (b := 7) rfl rfl (by unfold famRel; omega)
      rwa [card_pair_eq_two_iff.2 (show (⟨6, h6n⟩ : Fin n) ≠ ⟨7, by omega⟩ by simp)] at hS
    · have hS := degree_ge (G := famGraph n) (v := v)
        (S := {⟨8, by omega⟩, ⟨9, by omega⟩}) fun w hw => by
          rw [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact fam_adj_of (a := v.val) (b := 8) rfl rfl (by unfold famRel; omega)
          · exact fam_adj_of (a := v.val) (b := 9) rfl rfl (by unfold famRel; omega)
      rwa [card_pair_eq_two_iff.2 (show (⟨8, by omega⟩ : Fin n) ≠ ⟨9, by omega⟩ by simp)] at hS
  · have hv6 : 6 ≤ v.val := by omega
    by_cases h8 : v.val < 8
    · have hS := degree_ge (G := famGraph n) (v := v)
        (S := (Ici (⟨6, h6n⟩ : Fin n)).erase v ∪ Iio (⟨3, by omega⟩ : Fin n)) fun w hw => by
          rcases mem_union.1 hw with hw | hw
          · exact hQadj w hw hv6
          · have : w.val < 3 := Fin.lt_def.1 (mem_Iio.1 hw)
            exact fam_adj.2 (by unfold famRel; omega)
      rw [card_union_of_disjoint (hQdisj _ fun w hw => by
        have : w.val < 3 := Fin.lt_def.1 (mem_Iio.1 hw)
        omega)] at hS
      have h1 : #(Iio (⟨3, by omega⟩ : Fin n)) = 3 := Fin.card_Iio _
      have h2 := hQ hv6
      omega
    · have hS := degree_ge (G := famGraph n) (v := v)
        (S := (Ici (⟨6, h6n⟩ : Fin n)).erase v ∪ Ico (⟨3, by omega⟩ : Fin n) ⟨6, h6n⟩) fun w hw => by
          rcases mem_union.1 hw with hw | hw
          · exact hQadj w hw hv6
          · rw [mem_Ico] at hw
            have h1 : 3 ≤ w.val := Fin.le_iff_val_le_val.1 hw.1
            have h2 : w.val < 6 := Fin.lt_def.1 hw.2
            exact fam_adj.2 (by unfold famRel; omega)
      rw [card_union_of_disjoint (hQdisj _ fun w hw => by
        have : w.val < 6 := Fin.lt_def.1 (mem_Ico.1 hw).2
        omega)] at hS
      have h1 : #(Ico (⟨3, by omega⟩ : Fin n) ⟨6, h6n⟩) = 6 - 3 := Fin.card_Ico _ _
      have h2 := hQ hv6
      omega
  · have hv6 : 6 ≤ v.val := by omega
    have hS := degree_ge (G := famGraph n) (v := v)
      (S := (Ici (⟨6, h6n⟩ : Fin n)).erase v) fun w hw => hQadj w hw hv6
    have h2 := hQ hv6
    omega

theorem fam_deg_I (hn : 10 ≤ n) (v : Fin n) (hv : v.val < 6) : (famGraph n).degree v ≤ 2 := by
  by_cases h3 : v.val < 3
  · refine (degree_le (G := famGraph n) (v := v) (S := {⟨6, by omega⟩, ⟨7, by omega⟩})
      fun w hw => ?_).trans
      ((card_insert_le _ _).trans (by simp))
    have h : famRel v.val w.val := fam_adj.1 hw
    unfold famRel at h
    have : w.val = 6 ∨ w.val = 7 := by omega
    rcases this with h' | h'
    · exact mem_insert.2 (Or.inl (Fin.ext h'))
    · exact mem_insert.2 (Or.inr (mem_singleton.2 (Fin.ext h')))
  · refine (degree_le (G := famGraph n) (v := v) (S := {⟨8, by omega⟩, ⟨9, by omega⟩})
      fun w hw => ?_).trans
      ((card_insert_le _ _).trans (by simp))
    have h : famRel v.val w.val := fam_adj.1 hw
    unfold famRel at h
    have : w.val = 8 ∨ w.val = 9 := by omega
    rcases this with h' | h'
    · exact mem_insert.2 (Or.inl (Fin.ext h'))
    · exact mem_insert.2 (Or.inr (mem_singleton.2 (Fin.ext h')))

theorem fam_nonadj (hn : 10 ≤ n) (v : Fin n) : ∃ u : Fin n, u ≠ v ∧ ¬ (famGraph n).Adj v u := by
  by_cases h0 : v.val = 0
  · refine ⟨⟨1, by omega⟩, fun h => ?_, fun h => ?_⟩
    · have h' : 1 = v.val := congrArg Fin.val h
      omega
    · have h' : famRel v.val 1 := h
      unfold famRel at h'
      omega
  by_cases h67 : v.val = 6 ∨ v.val = 7
  · refine ⟨⟨3, by omega⟩, fun h => ?_, fun h => ?_⟩
    · have h' : 3 = v.val := congrArg Fin.val h
      omega
    · have h' : famRel v.val 3 := h
      unfold famRel at h'
      omega
  · refine ⟨⟨0, by omega⟩, fun h => ?_, fun h => ?_⟩
    · have h' : 0 = v.val := congrArg Fin.val h
      omega
    · have h' : famRel v.val 0 := h
      unfold famRel at h'
      omega

theorem fam_deg_lt (hn : 10 ≤ n) (v : Fin n) : (famGraph n).degree v < n - 1 := by
  obtain ⟨u, hu, hna⟩ := fam_nonadj hn v
  exact degree_lt hu hna

theorem fam_deg_two (hn : 10 ≤ n) (v : Fin n) : 2 ≤ (famGraph n).degree v := by
  have h := fam_deg_lb hn v
  split_ifs at h <;> omega

theorem fam_numeric (hn : 10 ≤ n) :
    n * (n - 1) < 3 * (12 + 4 * (n - 4) + (n - 10) * (n - 7)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have e1 : m + 10 - 1 = m + 9 := by omega
  have e2 : m + 10 - 4 = m + 6 := by omega
  have e3 : m + 10 - 10 = m := by omega
  have e4 : m + 10 - 7 = m + 3 := by omega
  rw [e1, e2, e3, e4]
  nlinarith

theorem fam_S (hn : 10 ≤ n) : n.choose 2 < kokS (famGraph n) := by
  have hcap : ∀ v, (if 0 < (famGraph n).degree v ∧ (famGraph n).degree v < n - 1 then
      (famGraph n).degree v else 0) = (famGraph n).degree v := fun v =>
    if_pos ⟨by have := fam_deg_two hn v; omega, fam_deg_lt hn v⟩
  have hsum := (famGraph n).sum_degrees_eq_twice_card_edges
  have hlb : ∑ v : Fin n, (if v.val < 6 then 2 else if v.val < 10 then n - 4 else n - 7) ≤
      ∑ v, (famGraph n).degree v := sum_le_sum fun v _ => fam_deg_lb hn v
  have hA : ∑ i ∈ range 10, (if i < 6 then 2 else if i < 10 then n - 4 else n - 7) =
      12 + 4 * (n - 4) := by
    simp [sum_range_succ]
    omega
  have hB : ∑ i ∈ Ico 10 n, (if i < 6 then 2 else if i < 10 then n - 4 else n - 7) =
      (n - 10) * (n - 7) := by
    rw [sum_congr rfl (g := fun _ => n - 7) fun i hi => by
      rw [mem_Ico] at hi
      rw [if_neg (show ¬ i < 6 by omega), if_neg (show ¬ i < 10 by omega)]]
    rw [sum_const, Nat.card_Ico, smul_eq_mul]
  have hval : ∑ v : Fin n, (if v.val < 6 then 2 else if v.val < 10 then n - 4 else n - 7) =
      12 + 4 * (n - 4) + (n - 10) * (n - 7) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < 6 then 2 else if i < 10 then n - 4 else n - 7) n,
      ← sum_range_add_sum_Ico _ hn, hA, hB]
  have h2N : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have hnum := fam_numeric hn
  unfold kokS
  simp only [hcap]
  generalize n * (n - 1) = P at h2N hnum
  generalize (n - 10) * (n - 7) = B at hval hnum
  omega

/-- `I = {0,…,5}` is independent in `famGraph n`. -/
theorem fam_indep (hn : 10 ≤ n) :
    ∀ e ∈ (famGraph n).edgeFinset, e ∉ (Iio (⟨6, by omega⟩ : Fin n)).sym2 := by
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [mk_mem_sym2_iff, mem_Iio, mem_Iio]
    rintro ⟨ha, hb⟩
    have ha' : a.val < 6 := Fin.lt_def.1 ha
    have hb' : b.val < 6 := Fin.lt_def.1 hb
    have h : famRel a.val b.val := he
    unfold famRel at h
    omega

/-- **Conjecture 1(a) fails for every `n ≥ 10` without pendant vertices.** -/
theorem kok_conjecture_1a_infinite_pendant_free (n : ℕ) (hn : 10 ≤ n) :
    famGraph n ≠ ⊤ ∧ (famGraph n).Connected ∧ (∀ v, (famGraph n).degree v ≠ 1) ∧
      n.choose 2 < kokS (famGraph n) ∧ marcelloNumber (famGraph n) = 2 := by
  refine ⟨fam_ne_top hn, fam_connected hn, fun v => by have := fam_deg_two hn v; omega,
    fam_S hn, ?_⟩
  unfold marcelloNumber
  refine marcelloNum_eq_two (not_Kn_subset _ (fam_ne_top hn)) ?_
    (completesIn_two _ (edgeFinset_subset_Kn _) (by rw [card_Kn, ← kokS_eq]; exact (fam_S hn).le))
  rw [completesIn_one_iff]
  intro h
  have h1 := h (Iio (⟨6, by omega⟩ : Fin n))
  have h2 : eIn (Kn n \ (famGraph n).edgeFinset) (Iio (⟨6, by omega⟩ : Fin n)) = 15 := by
    have h3 : eIn (Kn n \ (famGraph n).edgeFinset) (Iio (⟨6, by omega⟩ : Fin n)) =
        eIn (Kn n) (Iio (⟨6, by omega⟩ : Fin n)) := by
      unfold eIn
      congr 1
      ext e
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun he => fam_indep hn e he h2⟩, h2⟩
    rw [h3, eIn_Kn]
    have : #(Iio (⟨6, by omega⟩ : Fin n)) = 6 := Fin.card_Iio _
    rw [this]
    rfl
  have h4 : ∑ v ∈ Iio (⟨6, by omega⟩ : Fin n), cap (famGraph n).edgeFinset v ≤ 12 := by
    have h5 : ∑ v ∈ Iio (⟨6, by omega⟩ : Fin n), cap (famGraph n).edgeFinset v ≤
        ∑ v ∈ Iio (⟨6, by omega⟩ : Fin n), 2 := sum_le_sum fun v hv => by
      have h6 := cap_le_deg (E := (famGraph n).edgeFinset) (v := v)
      rw [deg_edgeFinset] at h6
      exact h6.trans (fam_deg_I hn v (Fin.lt_def.1 (mem_Iio.1 hv)))
    rw [sum_const, smul_eq_mul, (Fin.card_Iio _ : #(Iio (⟨6, by omega⟩ : Fin n)) = 6)] at h5
    exact h5
  omega

/-! ### Sharpness of part (b) -/

/-- The 7-cycle. -/
def EC7 : Finset (Sym2 (Fin 7)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 0)}

theorem EC7_nodiag : ∀ e ∈ EC7, ¬ e.IsDiag := by decide +kernel

abbrev C7 : SimpleGraph (Fin 7) := ofEdges EC7 EC7_nodiag

/-- `G9`: edges `06`, `08` and `i7`, `i8` for `i = 1,…,5`. -/
def E9 : Finset (Sym2 (Fin 9)) :=
  {s(0, 6), s(0, 8), s(1, 7), s(1, 8), s(2, 7), s(2, 8), s(3, 7), s(3, 8), s(4, 7), s(4, 8),
    s(5, 7), s(5, 8)}

theorem E9_nodiag : ∀ e ∈ E9, ¬ e.IsDiag := by decide +kernel

abbrev G9 : SimpleGraph (Fin 9) := ofEdges E9 E9_nodiag

theorem C7_connected : C7.Connected := by
  have r : ∀ a b : Fin 7, s(a, b) ∈ EC7 → C7.Reachable a b := fun a b h =>
    SimpleGraph.Adj.reachable h
  refine connected_of_reach 0 fun u => ?_
  fin_cases u
  · exact SimpleGraph.Reachable.refl _
  · exact r 0 _ (by decide +kernel)
  · exact (r 0 1 (by decide +kernel)).trans (r 1 _ (by decide +kernel))
  · exact ((r 0 1 (by decide +kernel)).trans (r 1 2 (by decide +kernel))).trans
      (r 2 _ (by decide +kernel))
  · exact ((r 0 6 (by decide +kernel)).trans (r 6 5 (by decide +kernel))).trans
      (r 5 _ (by decide +kernel))
  · exact (r 0 6 (by decide +kernel)).trans (r 6 _ (by decide +kernel))
  · exact r 0 _ (by decide +kernel)

theorem G9_connected : G9.Connected := by
  have r : ∀ a b : Fin 9, s(a, b) ∈ E9 → G9.Reachable a b := fun a b h =>
    SimpleGraph.Adj.reachable h
  refine connected_of_reach 8 fun u => ?_
  fin_cases u
  · exact r 8 _ (by decide +kernel)
  · exact r 8 _ (by decide +kernel)
  · exact r 8 _ (by decide +kernel)
  · exact r 8 _ (by decide +kernel)
  · exact r 8 _ (by decide +kernel)
  · exact r 8 _ (by decide +kernel)
  · exact (r 8 0 (by decide +kernel)).trans (r 0 _ (by decide +kernel))
  · exact (r 8 1 (by decide +kernel)).trans (r 1 _ (by decide +kernel))
  · exact SimpleGraph.Reachable.refl _

theorem C7_marcello : marcelloNumber C7 = 1 :=
  marcelloNumber_ofEdges_eq_one EC7 EC7_nodiag
    (fun h => absurd (h (mem_Kn.2 (by decide +kernel : ¬ (s(0, 2) : Sym2 (Fin 7)).IsDiag)))
      (by decide +kernel))
    (by decide +kernel)

theorem G9_marcello : marcelloNumber G9 = 2 :=
  marcelloNumber_ofEdges_eq_two E9 E9_nodiag {0, 1, 2, 3, 4, 5, 6} (by decide +kernel)
    (by decide +kernel)

/-- **Both values in part (b) occur.** `C7` and `G9` are connected, have at most one pendant
vertex and `S = C(n,2)`; `μ(C7) = 1` and `μ(G9) = 2`. -/
theorem kok_sharpness :
    (C7.Connected ∧ #(univ.filter fun v => C7.degree v = 1) = 0 ∧ kokS C7 = Nat.choose 7 2 ∧
      marcelloNumber C7 = 1) ∧
    (G9.Connected ∧ #(univ.filter fun v => G9.degree v = 1) = 1 ∧ kokS G9 = Nat.choose 9 2 ∧
      marcelloNumber G9 = 2) := by
  refine ⟨⟨C7_connected, ?_, ?_, C7_marcello⟩, ⟨G9_connected, ?_, ?_, G9_marcello⟩⟩
  · simp only [degree_ofEdges]
    decide +kernel
  · rw [kokS_ofEdges]
    decide +kernel
  · simp only [degree_ofEdges]
    decide +kernel
  · rw [kokS_ofEdges]
    decide +kernel

end Graph

end KokMarcelloCompletion
