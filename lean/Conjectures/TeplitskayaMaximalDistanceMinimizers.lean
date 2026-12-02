import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic

/-!
# Maximal distance minimizers with equal energetic sets

For a compact `M` and `r > 0`, an `r`-minimizer is a shortest continuum `Σ` with
`M ⊆ \overline{B_r(Σ)}`. For the unit square `p₁p₂p₃p₄` and its two Steiner trees
`St₁` (horizontal bar) and `St₂` (vertical bar), the eight-point set
`M₈(r) = {pᵢ - r uᵢ, pᵢ - r vᵢ}` (with `uᵢ`, `vᵢ` the outgoing unit edge directions of the
two trees) has both trees as its `r`-minimizers for small `r`, and both have energetic set
`{p₁, p₂, p₃, p₄}`.

This file proves the metric and algebraic ingredients of that argument in an arbitrary real
inner product space containing an orthonormal pair (so in every `ℝ^d`, `d ≥ 2`):

* the ball-support inequalities (Lemma 1);
* a closed connected subset of equal finite `𝓗¹`-measure is the whole continuum (Lemma 2);
* coverage of `M₈(r)` and the exact energetic sets of `St₁`, `St₂` under both definitions;
* `St₁ ≠ St₂` and their polygonal length `1 + √3`;
* the calibration bounds of all cases of the minimality proof;
* the local ingredients of the bound `|M| ≥ 8` and of the general inverse-Steiner rigidity step;
* the calibration and numerical margins for the five-terminal example.

The reduction of an arbitrary competitor continuum to a finite tree, the four-point
splitting of finite trees and the compactness arguments are proved in the accompanying paper.
-/

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace

namespace TeplitskayaMaximalDistanceMinimizers

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Generic inner-product inequalities -/

/-- `⟪a, y - x⟫ ≤ |xy|` whenever `‖a‖ ≤ 1`. -/
theorem inner_le_dist {a : E} (ha : ‖a‖ ≤ 1) (x y : E) : ⟪a, y - x⟫_ℝ ≤ dist x y := by
  calc ⟪a, y - x⟫_ℝ ≤ ‖a‖ * ‖y - x‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ = dist x y := by rw [one_mul, dist_comm, dist_eq_norm]

theorem sq_dist_foot {p w : E} (hw : ‖w‖ = 1) (r : ℝ) (z : E) :
    dist z (p - r • w) ^ 2 = ‖z - p‖ ^ 2 + 2 * r * ⟪w, z - p⟫_ℝ + r ^ 2 := by
  rw [dist_eq_norm, show z - (p - r • w) = (z - p) + r • w by abel, norm_add_sq_real,
    real_inner_smul_right, norm_smul, hw, Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm]
  ring

theorem dist_foot (p w : E) (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) : dist p (p - r • w) = r := by
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]

/-- Lemma 1, first part: for `z ∈ \overline{B_r(p - r w)}`, `|z - p|² ≤ -2r⟪w, z - p⟫`. -/
theorem ball_support {p w z : E} {r : ℝ} (hw : ‖w‖ = 1) (hr : 0 < r)
    (hz : dist z (p - r • w) ≤ r) : ‖z - p‖ ^ 2 ≤ -(2 * r * ⟪w, z - p⟫_ℝ) := by
  have key := sq_dist_foot (p := p) hw r z
  have hD := dist_nonneg (x := z) (y := p - r • w)
  nlinarith

/-- Lemma 1, second part: `⟪e, z - p⟫ ≤ r (1 - ⟪e, w⟫)` for `‖e‖ ≤ 1`. -/
theorem ball_support_dir {p w z e : E} {r : ℝ} (he : ‖e‖ ≤ 1)
    (hz : dist z (p - r • w) ≤ r) : ⟪e, z - p⟫_ℝ ≤ r * (1 - ⟪e, w⟫_ℝ) := by
  have h1 : ⟪e, z - (p - r • w)⟫_ℝ ≤ r :=
    (inner_le_dist he _ _).trans (by rw [dist_comm]; exact hz)
  have h2 : z - p = (z - (p - r • w)) - r • w := by abel
  rw [h2, inner_sub_right, real_inner_smul_right]
  linarith

/-- If `⟪w, z - p⟫ ≥ 0` then `z` lies outside the open ball `B_r(p - r w)` and touches its
closure only at `p`. -/
theorem contact {p w z : E} {r : ℝ} (hw : ‖w‖ = 1) (hr : 0 < r) (hpos : 0 ≤ ⟪w, z - p⟫_ℝ) :
    r ≤ dist z (p - r • w) ∧ (dist z (p - r • w) ≤ r → z = p) := by
  have key := sq_dist_foot (p := p) hw r z
  have hD := dist_nonneg (x := z) (y := p - r • w)
  have hn := sq_nonneg ‖z - p‖
  have hm := mul_nonneg hr.le hpos
  constructor
  · nlinarith
  · intro hle
    have h0 : ‖z - p‖ ^ 2 ≤ 0 := by nlinarith
    have : ‖z - p‖ = 0 := by nlinarith [norm_nonneg (z - p)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- Calibration of a two-hub tree with split `(z₁ z₄ | z₂ z₃)`. -/
theorem five_path_calibration {a1 a2 a3 a4 : E} (h1 : ‖a1‖ ≤ 1) (h2 : ‖a2‖ ≤ 1)
    (h3 : ‖a3‖ ≤ 1) (h4 : ‖a4‖ ≤ 1) (h14 : ‖a1 + a4‖ ≤ 1) (hsum : a1 + a4 + a2 + a3 = 0)
    (z1 z2 z3 z4 s t : E) :
    -(⟪a1, z1⟫_ℝ + ⟪a2, z2⟫_ℝ + ⟪a3, z3⟫_ℝ + ⟪a4, z4⟫_ℝ) ≤
      dist z1 s + dist z4 s + dist s t + dist z2 t + dist z3 t := by
  have e1 := inner_le_dist h1 z1 s
  have e4 := inner_le_dist h4 z4 s
  have e14 := inner_le_dist h14 s t
  have e2 := inner_le_dist h2 z2 t
  have e3 := inner_le_dist h3 z3 t
  have hz : ⟪a1 + a4 + a2 + a3, t⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
  simp only [inner_sub_right, inner_add_left] at e1 e4 e14 e2 e3 hz
  linarith

/-- Calibration of a tripod. -/
theorem tripod_calibration {a b c : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (habc : a + b + c = 0) (x y z s : E) :
    -(⟪a, x⟫_ℝ + ⟪b, y⟫_ℝ + ⟪c, z⟫_ℝ) ≤ dist x s + dist y s + dist z s := by
  have e1 := inner_le_dist ha x s
  have e2 := inner_le_dist hb y s
  have e3 := inner_le_dist hc z s
  have hz : ⟪a + b + c, s⟫_ℝ = 0 := by rw [habc, inner_zero_left]
  simp only [inner_sub_right, inner_add_left] at e1 e2 e3 hz
  linarith

theorem inner_nonpos_of_ball {z q a : E} {r : ℝ} (hr : 0 < r)
    (hb : ‖z - q‖ ^ 2 ≤ -(2 * r * ⟪a, z - q⟫_ℝ)) : ⟪a, z - q⟫_ℝ ≤ 0 := by
  have hn := sq_nonneg ‖z - q‖
  by_contra h
  have := mul_pos hr (lt_of_not_ge h)
  linarith

theorem eq_of_ball_inner_zero {z q a : E} {r : ℝ}
    (hb : ‖z - q‖ ^ 2 ≤ -(2 * r * ⟪a, z - q⟫_ℝ)) (hy : ⟪a, z - q⟫_ℝ = 0) : z = q := by
  rw [hy, mul_zero, neg_zero] at hb
  have hn := norm_nonneg (z - q)
  have : ‖z - q‖ = 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- Five-path calibration with contact balls: the length is at least `L`, with equality only
when every terminal is the tangency point `qᵢ`. -/
theorem calibrated_split {a1 a2 a3 a4 q1 q2 q3 q4 : E} {L r : ℝ} (hr : 0 < r)
    (h1 : ‖a1‖ = 1) (h2 : ‖a2‖ = 1) (h3 : ‖a3‖ = 1) (h4 : ‖a4‖ = 1) (h14 : ‖a1 + a4‖ ≤ 1)
    (hsum : a1 + a4 + a2 + a3 = 0)
    (hL : -(⟪a1, q1⟫_ℝ + ⟪a2, q2⟫_ℝ + ⟪a3, q3⟫_ℝ + ⟪a4, q4⟫_ℝ) = L)
    {z1 z2 z3 z4 : E} (hz1 : dist z1 (q1 - r • a1) ≤ r) (hz2 : dist z2 (q2 - r • a2) ≤ r)
    (hz3 : dist z3 (q3 - r • a3) ≤ r) (hz4 : dist z4 (q4 - r • a4) ≤ r) (s t : E) :
    L ≤ dist z1 s + dist z4 s + dist s t + dist z2 t + dist z3 t ∧
      (dist z1 s + dist z4 s + dist s t + dist z2 t + dist z3 t ≤ L →
        z1 = q1 ∧ z2 = q2 ∧ z3 = q3 ∧ z4 = q4) := by
  have hc := five_path_calibration h1.le h2.le h3.le h4.le h14 hsum z1 z2 z3 z4 s t
  have b1 := ball_support h1 hr hz1
  have b2 := ball_support h2 hr hz2
  have b3 := ball_support h3 hr hz3
  have b4 := ball_support h4 hr hz4
  have i1 : ⟪a1, z1⟫_ℝ = ⟪a1, q1⟫_ℝ + ⟪a1, z1 - q1⟫_ℝ := by rw [inner_sub_right]; ring
  have i2 : ⟪a2, z2⟫_ℝ = ⟪a2, q2⟫_ℝ + ⟪a2, z2 - q2⟫_ℝ := by rw [inner_sub_right]; ring
  have i3 : ⟪a3, z3⟫_ℝ = ⟪a3, q3⟫_ℝ + ⟪a3, z3 - q3⟫_ℝ := by rw [inner_sub_right]; ring
  have i4 : ⟪a4, z4⟫_ℝ = ⟪a4, q4⟫_ℝ + ⟪a4, z4 - q4⟫_ℝ := by rw [inner_sub_right]; ring
  have x1 := inner_nonpos_of_ball hr b1
  have x2 := inner_nonpos_of_ball hr b2
  have x3 := inner_nonpos_of_ball hr b3
  have x4 := inner_nonpos_of_ball hr b4
  refine ⟨by linarith, fun hle => ?_⟩
  have y1 : ⟪a1, z1 - q1⟫_ℝ = 0 := by linarith
  have y2 : ⟪a2, z2 - q2⟫_ℝ = 0 := by linarith
  have y3 : ⟪a3, z3 - q3⟫_ℝ = 0 := by linarith
  have y4 : ⟪a4, z4 - q4⟫_ℝ = 0 := by linarith
  exact ⟨eq_of_ball_inner_zero b1 y1, eq_of_ball_inner_zero b2 y2, eq_of_ball_inner_zero b3 y3,
    eq_of_ball_inner_zero b4 y4⟩

/-! ### Closed connected subsets of equal length (Lemma 2) -/

/-- If `T ⊆ S` with `T` closed and nonempty, `S` connected, `𝓗¹(T) < ∞` and
`𝓗¹(S) ≤ 𝓗¹(T)`, then `S = T`. -/
theorem eq_of_subset_of_hausdorff_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {S T : Set X} (hTS : T ⊆ S) (hT : IsClosed T) (hTne : T.Nonempty)
    (hS : IsPreconnected S) (hfin : μH[1] T ≠ ∞) (hle : μH[1] S ≤ μH[1] T) : S = T := by
  refine Set.Subset.antisymm ?_ hTS
  intro q hq
  by_contra hqT
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl q hqT
  obtain ⟨t, ht⟩ := hTne
  have hf : LipschitzWith 1 (fun x => dist x q) := LipschitzWith.dist_left q
  have himg : IsPreconnected ((fun x => dist x q) '' S) :=
    hS.image _ hf.continuous.continuousOn
  have hρt : ρ ≤ dist t q := by
    by_contra h
    exact hball (Metric.mem_ball.2 (not_le.1 h)) ht
  have hIco : Set.Ico 0 ρ ⊆ (fun x => dist x q) '' (S ∩ ball q ρ) := by
    intro s hs
    have hsI : s ∈ Set.Icc (dist q q) (dist t q) := ⟨by rw [dist_self]; exact hs.1,
      hs.2.le.trans hρt⟩
    obtain ⟨x, hxS, hx⟩ := himg.Icc_subset (Set.mem_image_of_mem _ hq)
      (Set.mem_image_of_mem _ (hTS ht)) hsI
    refine ⟨x, ⟨hxS, Metric.mem_ball.2 ?_⟩, hx⟩
    rw [show dist x q = s from hx]
    exact hs.2
  have hlow : ENNReal.ofReal ρ ≤ μH[1] (S ∩ ball q ρ) := by
    calc ENNReal.ofReal ρ = volume (Set.Ico (0 : ℝ) ρ) := by rw [Real.volume_Ico, sub_zero]
      _ = μH[1] (Set.Ico (0 : ℝ) ρ) := by rw [hausdorffMeasure_real]
      _ ≤ μH[1] ((fun x => dist x q) '' (S ∩ ball q ρ)) := measure_mono hIco
      _ ≤ μH[1] (S ∩ ball q ρ) := by
        simpa using hf.hausdorffMeasure_image_le zero_le_one (S ∩ ball q ρ)
  have hdisj : Disjoint T (S ∩ ball q ρ) :=
    Set.disjoint_left.2 fun x hxT hx => hball hx.2 hxT
  have hsum : μH[1] T + μH[1] (S ∩ ball q ρ) ≤ μH[1] S := by
    rw [← measure_union' hdisj hT.measurableSet]
    exact measure_mono (Set.union_subset hTS Set.inter_subset_left)
  have hcon : μH[1] T + ENNReal.ofReal ρ ≤ μH[1] T :=
    (add_le_add le_rfl hlow).trans (hsum.trans hle)
  exact absurd hcon (not_le.2 (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 hρ).ne'))

/-! ### Coordinates in a plane -/

/-- An orthonormal pair in `E`; the square lies in its span. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  e1 : E
  e2 : E
  norm_e1 : ⟪e1, e1⟫_ℝ = 1
  norm_e2 : ⟪e2, e2⟫_ℝ = 1
  orth : ⟪e1, e2⟫_ℝ = 0

/-- The coordinate plane of `ℝ^(d+2)`. -/
def stdFrame (d : ℕ) : Frame (EuclideanSpace ℝ (Fin (d + 2))) where
  e1 := EuclideanSpace.single 0 1
  e2 := EuclideanSpace.single 1 1
  norm_e1 := by simp
  norm_e2 := by simp
  orth := by simp [EuclideanSpace.inner_single_left]

def pt (F : Frame E) (a b : ℝ) : E := a • F.e1 + b • F.e2

theorem inner_pt (F : Frame E) (a b c d : ℝ) :
    ⟪pt F a b, pt F c d⟫_ℝ = a * c + b * d := by
  have h21 : ⟪F.e2, F.e1⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.orth
  simp only [pt, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    F.norm_e1, F.norm_e2, F.orth, h21]
  ring

theorem pt_sub (F : Frame E) (a b c d : ℝ) : pt F a b - pt F c d = pt F (a - c) (b - d) := by
  simp only [pt, sub_smul]; abel

theorem pt_add (F : Frame E) (a b c d : ℝ) : pt F a b + pt F c d = pt F (a + c) (b + d) := by
  simp only [pt, add_smul]; abel

theorem pt_smul (F : Frame E) (r a b : ℝ) : r • pt F a b = pt F (r * a) (r * b) := by
  simp only [pt, smul_add, smul_smul]

theorem pt_zero (F : Frame E) : pt F 0 0 = 0 := by simp [pt]

theorem norm_pt (F : Frame E) (a b : ℝ) : ‖pt F a b‖ = √(a ^ 2 + b ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner_pt]; congr 1; ring

theorem dist_pt (F : Frame E) (a b c d : ℝ) :
    dist (pt F a b) (pt F c d) = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [dist_eq_norm, pt_sub, norm_pt]

theorem pt_inj (F : Frame E) {a b c d : ℝ} (h : pt F a b = pt F c d) : a = c ∧ b = d := by
  have h1 := congrArg (fun x => ⟪pt F 1 0, x⟫_ℝ) h
  have h2 := congrArg (fun x => ⟪pt F 0 1, x⟫_ℝ) h
  simp only [inner_pt] at h1 h2
  constructor <;> linarith

theorem segment_pt (F : Frame E) {a b c d : ℝ} {z : E}
    (hz : z ∈ segment ℝ (pt F a b) (pt F c d)) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ z = pt F (s * a + t * c) (s * b + t * d) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  exact ⟨s, t, hs, ht, hst, by rw [pt_smul, pt_smul, pt_add]⟩

theorem sqrt_eq_of_sq {x y : ℝ} (h : x = y ^ 2) (hy : 0 ≤ y) : √x = y := by
  rw [h, Real.sqrt_sq hy]

theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sqrt2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt3_bounds : 1732 / 1000 < √3 ∧ √3 < 17321 / 10000 := by
  have h := sqrt3_sq
  have h0 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

theorem sqrt2_bounds : 14142 / 10000 < √2 ∧ √2 < 14143 / 10000 := by
  have h := sqrt2_sq
  have h0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- Points of the closed unit square spanned by the frame. -/
def InSq (F : Frame E) (z : E) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ z = pt F x y

theorem seg_sq (F : Frame E) {a b c d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {z : E}
    (hz : z ∈ segment ℝ (pt F a b) (pt F c d)) : InSq F z := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := segment_pt F hz
  exact ⟨_, _, by nlinarith [mul_nonneg hs ha0, mul_nonneg ht hc0],
    by nlinarith [mul_nonneg hs (sub_nonneg.2 ha1), mul_nonneg ht (sub_nonneg.2 hc1)],
    by nlinarith [mul_nonneg hs hb0, mul_nonneg ht hd0],
    by nlinarith [mul_nonneg hs (sub_nonneg.2 hb1), mul_nonneg ht (sub_nonneg.2 hd1)], rfl⟩

/-- `w` is a unit vector pointing from the corner `p` into the square. -/
def CornerDir (F : Frame E) (p w : E) : Prop :=
  ‖w‖ = 1 ∧ ∀ z, InSq F z → 0 ≤ ⟪w, z - p⟫_ℝ

theorem cornerDir_of (F : Frame E) {a b c d : ℝ} (hn : a ^ 2 + b ^ 2 = 1)
    (hpos : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ a * (x - c) + b * (y - d)) :
    CornerDir F (pt F c d) (pt F a b) := by
  refine ⟨by rw [norm_pt, hn, Real.sqrt_one], ?_⟩
  rintro z ⟨x, y, hx0, hx1, hy0, hy1, rfl⟩
  rw [pt_sub, inner_pt]
  exact hpos x y hx0 hx1 hy0 hy1

/-! ### The square and its two Steiner trees -/

def L0 : ℝ := 1 + √3

def p1 (F : Frame E) : E := pt F 0 0
def p2 (F : Frame E) : E := pt F 1 0
def p3 (F : Frame E) : E := pt F 1 1
def p4 (F : Frame E) : E := pt F 0 1

/-- Outgoing unit directions of `St₁` at the corners. -/
def u1 (F : Frame E) : E := pt F (1 / 2) (√3 / 2)
def u2 (F : Frame E) : E := pt F (-1 / 2) (√3 / 2)
def u3 (F : Frame E) : E := pt F (-1 / 2) (-(√3 / 2))
def u4 (F : Frame E) : E := pt F (1 / 2) (-(√3 / 2))

/-- Outgoing unit directions of `St₂` at the corners. -/
def v1 (F : Frame E) : E := pt F (√3 / 2) (1 / 2)
def v2 (F : Frame E) : E := pt F (-(√3 / 2)) (1 / 2)
def v3 (F : Frame E) : E := pt F (-(√3 / 2)) (-1 / 2)
def v4 (F : Frame E) : E := pt F (√3 / 2) (-1 / 2)

def sL (F : Frame E) : E := pt F (√3 / 6) (1 / 2)
def sR (F : Frame E) : E := pt F (1 - √3 / 6) (1 / 2)
def sB (F : Frame E) : E := pt F (1 / 2) (√3 / 6)
def sT (F : Frame E) : E := pt F (1 / 2) (1 - √3 / 6)

def St1 (F : Frame E) : Set E :=
  segment ℝ (p1 F) (sL F) ∪ segment ℝ (p4 F) (sL F) ∪ segment ℝ (sL F) (sR F) ∪
    segment ℝ (sR F) (p2 F) ∪ segment ℝ (sR F) (p3 F)

def St2 (F : Frame E) : Set E :=
  segment ℝ (p1 F) (sB F) ∪ segment ℝ (p2 F) (sB F) ∪ segment ℝ (sB F) (sT F) ∪
    segment ℝ (sT F) (p3 F) ∪ segment ℝ (sT F) (p4 F)

def corners (F : Frame E) : Set E := {p1 F, p2 F, p3 F, p4 F}

/-- The eight-point set `M₈(r)`. -/
def M8 (F : Frame E) (r : ℝ) : Set E :=
  {p1 F - r • u1 F, p2 F - r • u2 F, p3 F - r • u3 F, p4 F - r • u4 F,
    p1 F - r • v1 F, p2 F - r • v2 F, p3 F - r • v3 F, p4 F - r • v4 F}

theorem cornerDir_u1 (F : Frame E) : CornerDir F (p1 F) (u1 F) := by
  refine cornerDir_of F (by nlinarith [sqrt3_sq]) ?_
  intro x y _ _ hy0 _; nlinarith [mul_nonneg (Real.sqrt_nonneg 3) hy0]

theorem cornerDir_u2 (F : Frame E) : CornerDir F (p2 F) (u2 F) := by
  refine cornerDir_of F (by nlinarith [sqrt3_sq]) ?_
  intro x y _ _ hy0 _; nlinarith [mul_nonneg (Real.sqrt_nonneg 3) hy0]

theorem cornerDir_u3 (F : Frame E) : CornerDir F (p3 F) (u3 F) := by
  refine cornerDir_of F (by nlinarith [sqrt3_sq]) ?_
  intro x y _ _ _ hy1; nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.2 hy1)]

theorem cornerDir_u4 (F : Frame E) : CornerDir F (p4 F) (u4 F) := by
  refine cornerDir_of F (by nlinarith [sqrt3_sq]) ?_
  intro x y _ _ _ hy1; nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.2 hy1)]

theorem cornerDir_v1 (F : Frame E) : CornerDir F (p1 F) (v1 F) := by
  refine cornerDir_of F (by nlinarith [sqrt3_sq]) ?_
  intro x y hx0 _ _ _; nlinarith [mul_nonneg (Real.sqrt_nonneg 3) hx0]

theorem cornerDir_v2 (F : Frame E) : CornerDir F (p2 F) (v2 F) := by
  refine cornerDir_of F (by nlinarith [sqrt3_sq]) ?_
  intro x y _ hx1 _ _; nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.2 hx1)]

theorem cornerDir_v3 (F : Frame E) : CornerDir F (p3 F) (v3 F) := by
  refine cornerDir_of F (by nlinarith [sqrt3_sq]) ?_
  intro x y _ hx1 _ _; nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (sub_nonneg.2 hx1)]

theorem cornerDir_v4 (F : Frame E) : CornerDir F (p4 F) (v4 F) := by
  refine cornerDir_of F (by nlinarith [sqrt3_sq]) ?_
  intro x y hx0 _ _ _; nlinarith [mul_nonneg (Real.sqrt_nonneg 3) hx0]

theorem St1_sq (F : Frame E) : ∀ z ∈ St1 F, InSq F z := by
  have hb := sqrt3_bounds
  have a0 : 0 ≤ √3 / 6 := by positivity
  have a1 : √3 / 6 ≤ 1 := by linarith
  have b0 : 0 ≤ 1 - √3 / 6 := by linarith
  have b1 : 1 - √3 / 6 ≤ 1 := by linarith
  intro z hz
  rcases hz with (((h | h) | h) | h) | h
  · exact seg_sq F (by norm_num) (by norm_num) (by norm_num) (by norm_num) a0 a1
      (by norm_num) (by norm_num) h
  · exact seg_sq F (by norm_num) (by norm_num) (by norm_num) (by norm_num) a0 a1
      (by norm_num) (by norm_num) h
  · exact seg_sq F a0 a1 (by norm_num) (by norm_num) b0 b1 (by norm_num) (by norm_num) h
  · exact seg_sq F b0 b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h
  · exact seg_sq F b0 b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h

theorem St2_sq (F : Frame E) : ∀ z ∈ St2 F, InSq F z := by
  have hb := sqrt3_bounds
  have a0 : 0 ≤ √3 / 6 := by positivity
  have a1 : √3 / 6 ≤ 1 := by linarith
  have b0 : 0 ≤ 1 - √3 / 6 := by linarith
  have b1 : 1 - √3 / 6 ≤ 1 := by linarith
  intro z hz
  rcases hz with (((h | h) | h) | h) | h
  · exact seg_sq F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) a0 a1 h
  · exact seg_sq F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) a0 a1 h
  · exact seg_sq F (by norm_num) (by norm_num) a0 a1 (by norm_num) (by norm_num) b0 b1 h
  · exact seg_sq F (by norm_num) (by norm_num) b0 b1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h
  · exact seg_sq F (by norm_num) (by norm_num) b0 b1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h

theorem corners_sub_St1 (F : Frame E) : corners F ⊆ St1 F := by
  intro x hx
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inl (left_mem_segment ℝ _ _))))
  · exact Or.inl (Or.inr (right_mem_segment ℝ _ _))
  · exact Or.inr (right_mem_segment ℝ _ _)
  · exact Or.inl (Or.inl (Or.inl (Or.inr (left_mem_segment ℝ _ _))))

theorem corners_sub_St2 (F : Frame E) : corners F ⊆ St2 F := by
  intro x hx
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inl (Or.inl (left_mem_segment ℝ _ _))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (left_mem_segment ℝ _ _))))
  · exact Or.inl (Or.inr (right_mem_segment ℝ _ _))
  · exact Or.inr (right_mem_segment ℝ _ _)

theorem sB_mem_St2 (F : Frame E) : sB F ∈ St2 F :=
  Or.inl (Or.inl (Or.inl (Or.inl (right_mem_segment ℝ _ _))))

theorem sB_not_mem_St1 (F : Frame E) : sB F ∉ St1 F := by
  have h3 := sqrt3_sq
  have hb := sqrt3_bounds
  intro h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨s, t, _, _, hst, he⟩ := segment_pt F h
    obtain ⟨hx, hy⟩ := pt_inj F he
    obtain rfl : t = √3 / 3 := by linarith
    nlinarith
  · obtain ⟨s, t, _, _, hst, he⟩ := segment_pt F h
    obtain ⟨hx, hy⟩ := pt_inj F he
    obtain rfl : s = 1 - t := by linarith
    obtain rfl : t = 2 - √3 / 3 := by linarith
    nlinarith
  · obtain ⟨s, t, _, _, hst, he⟩ := segment_pt F h
    obtain ⟨_, hy⟩ := pt_inj F he
    linarith
  · obtain ⟨s, t, _, _, hst, he⟩ := segment_pt F h
    obtain ⟨hx, hy⟩ := pt_inj F he
    obtain rfl : s = √3 / 3 := by linarith
    obtain rfl : t = 1 - √3 / 3 := by linarith
    nlinarith
  · obtain ⟨s, t, _, _, hst, he⟩ := segment_pt F h
    obtain ⟨hx, hy⟩ := pt_inj F he
    obtain rfl : t = 1 - s := by linarith
    obtain rfl : s = 2 - √3 / 3 := by linarith
    nlinarith

theorem St1_ne_St2 (F : Frame E) : St1 F ≠ St2 F := by
  intro h
  exact sB_not_mem_St1 F (by rw [h]; exact sB_mem_St2 F)

/-- Both trees have polygonal length `1 + √3`. -/
theorem St_polygon_lengths (F : Frame E) :
    dist (p1 F) (sL F) + dist (p4 F) (sL F) + dist (sL F) (sR F) + dist (sR F) (p2 F) +
        dist (sR F) (p3 F) = L0 ∧
      dist (p1 F) (sB F) + dist (p2 F) (sB F) + dist (sB F) (sT F) + dist (sT F) (p3 F) +
        dist (sT F) (p4 F) = L0 := by
  have h3 := sqrt3_sq
  have hb := sqrt3_bounds
  have l0 : 0 ≤ √3 / 3 := by positivity
  have m0 : 0 ≤ 1 - √3 / 3 := by linarith
  have e1 : dist (p1 F) (sL F) = √3 / 3 := by
    rw [p1, sL, dist_pt]; exact sqrt_eq_of_sq (by nlinarith) l0
  have e2 : dist (p4 F) (sL F) = √3 / 3 := by
    rw [p4, sL, dist_pt]; exact sqrt_eq_of_sq (by nlinarith) l0
  have e3 : dist (sL F) (sR F) = 1 - √3 / 3 := by
    rw [sL, sR, dist_pt]; exact sqrt_eq_of_sq (by ring) m0
  have e4 : dist (sR F) (p2 F) = √3 / 3 := by
    rw [sR, p2, dist_pt]; exact sqrt_eq_of_sq (by nlinarith) l0
  have e5 : dist (sR F) (p3 F) = √3 / 3 := by
    rw [sR, p3, dist_pt]; exact sqrt_eq_of_sq (by nlinarith) l0
  have f1 : dist (p1 F) (sB F) = √3 / 3 := by
    rw [p1, sB, dist_pt]; exact sqrt_eq_of_sq (by nlinarith) l0
  have f2 : dist (p2 F) (sB F) = √3 / 3 := by
    rw [p2, sB, dist_pt]; exact sqrt_eq_of_sq (by nlinarith) l0
  have f3 : dist (sB F) (sT F) = 1 - √3 / 3 := by
    rw [sB, sT, dist_pt]; exact sqrt_eq_of_sq (by ring) m0
  have f4 : dist (sT F) (p3 F) = √3 / 3 := by
    rw [sT, p3, dist_pt]; exact sqrt_eq_of_sq (by nlinarith) l0
  have f5 : dist (sT F) (p4 F) = √3 / 3 := by
    rw [sT, p4, dist_pt]; exact sqrt_eq_of_sq (by nlinarith) l0
  rw [e1, e2, e3, e4, e5, f1, f2, f3, f4, f5, L0]
  constructor <;> ring

/-! ### Coverage and energetic sets -/

/-- Teplitskaya's energetic points: `x ∈ Σ` with some `y ∈ M`, `|xy| = r`, `B_r(y) ∩ Σ = ∅`. -/
def energeticBall (S M : Set E) (r : ℝ) : Set E :=
  {x | x ∈ S ∧ ∃ y ∈ M, dist x y = r ∧ ball y r ∩ S = ∅}

/-- Local-removal energetic points, in the form valid for finite `M` and compact `Σ`:
for every `ε > 0` some `y ∈ M` is at distance `> r` from all of `Σ \ B_ε(x)`. -/
def energeticLoc (S M : Set E) (r : ℝ) : Set E :=
  {x | x ∈ S ∧ ∀ ε > 0, ∃ y ∈ M, ∀ z ∈ S, ε ≤ dist z x → r < dist z y}

theorem foot_covered {S : Set E} {p w : E} (hp : p ∈ S) (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    p - r • w ∈ ⋃ x ∈ S, closedBall x r :=
  Set.mem_biUnion hp (mem_closedBall.2 (le_of_eq (by rw [dist_comm]; exact dist_foot p w hw hr)))

theorem M8_covered (F : Frame E) {r : ℝ} (hr : 0 ≤ r) {S : Set E} (hc : corners F ⊆ S) :
    M8 F r ⊆ ⋃ x ∈ S, closedBall x r := by
  intro y hy
  simp only [M8, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact foot_covered (hc (by simp [corners])) (cornerDir_u1 F).1 hr
  · exact foot_covered (hc (by simp [corners])) (cornerDir_u2 F).1 hr
  · exact foot_covered (hc (by simp [corners])) (cornerDir_u3 F).1 hr
  · exact foot_covered (hc (by simp [corners])) (cornerDir_u4 F).1 hr
  · exact foot_covered (hc (by simp [corners])) (cornerDir_v1 F).1 hr
  · exact foot_covered (hc (by simp [corners])) (cornerDir_v2 F).1 hr
  · exact foot_covered (hc (by simp [corners])) (cornerDir_v3 F).1 hr
  · exact foot_covered (hc (by simp [corners])) (cornerDir_v4 F).1 hr

theorem energeticBall_eq (F : Frame E) {r : ℝ} (hr : 0 < r) {S : Set E}
    (hsq : ∀ z ∈ S, InSq F z) (hc : corners F ⊆ S) :
    energeticBall S (M8 F r) r = corners F := by
  ext x
  constructor
  · rintro ⟨hx, y, hy, hxy, -⟩
    have key : ∀ p w, CornerDir F p w → p ∈ corners F → y = p - r • w → x ∈ corners F := by
      rintro p w hpw hp rfl
      rwa [(contact hpw.1 hr (hpw.2 x (hsq x hx))).2 hxy.le]
    simp only [M8, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with h | h | h | h | h | h | h | h
    · exact key _ _ (cornerDir_u1 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_u2 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_u3 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_u4 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_v1 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_v2 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_v3 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_v4 F) (by simp [corners]) h
  · intro hx
    refine ⟨hc hx, ?_⟩
    have key : ∀ p w, CornerDir F p w → x = p → p - r • w ∈ M8 F r →
        ∃ y ∈ M8 F r, dist x y = r ∧ ball y r ∩ S = ∅ := by
      rintro p w hpw rfl hy
      refine ⟨_, hy, dist_foot x w hpw.1 hr.le, Set.subset_empty_iff.1 ?_⟩
      rintro z ⟨hzb, hzS⟩
      exact absurd (contact hpw.1 hr (hpw.2 z (hsq z hzS))).1 (not_le.2 (mem_ball.1 hzb))
    simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h
    · exact key _ _ (cornerDir_u1 F) h (by simp [M8])
    · exact key _ _ (cornerDir_u2 F) h (by simp [M8])
    · exact key _ _ (cornerDir_u3 F) h (by simp [M8])
    · exact key _ _ (cornerDir_u4 F) h (by simp [M8])

theorem energeticLoc_eq (F : Frame E) {r : ℝ} (hr : 0 < r) {S : Set E}
    (hsq : ∀ z ∈ S, InSq F z) (hc : corners F ⊆ S) :
    energeticLoc S (M8 F r) r = corners F := by
  ext x
  constructor
  · rintro ⟨hx, hloc⟩
    by_contra hxc
    have hne : ∀ q ∈ corners F, 0 < dist q x :=
      fun q hq => dist_pos.2 (fun h => hxc (by rw [← h]; exact hq))
    obtain ⟨ε, hε0, hε⟩ : ∃ ε > 0, ∀ q ∈ corners F, ε ≤ dist q x := by
      refine ⟨min (min (dist (p1 F) x) (dist (p2 F) x)) (min (dist (p3 F) x) (dist (p4 F) x)),
        lt_min (lt_min (hne _ ?_) (hne _ ?_)) (lt_min (hne _ ?_) (hne _ ?_)), ?_⟩
      · simp [corners]
      · simp [corners]
      · simp [corners]
      · simp [corners]
      · intro q hq
        simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact (min_le_left _ _).trans (min_le_left _ _)
        · exact (min_le_left _ _).trans (min_le_right _ _)
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨y, hy, hyz⟩ := hloc ε hε0
    have key : ∀ p w, CornerDir F p w → p ∈ corners F → y = p - r • w → False := by
      rintro p w hpw hp rfl
      have h := hyz p (hc hp) (hε p hp)
      rw [dist_foot p w hpw.1 hr.le] at h
      exact lt_irrefl r h
    simp only [M8, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with h | h | h | h | h | h | h | h
    · exact key _ _ (cornerDir_u1 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_u2 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_u3 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_u4 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_v1 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_v2 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_v3 F) (by simp [corners]) h
    · exact key _ _ (cornerDir_v4 F) (by simp [corners]) h
  · intro hx
    refine ⟨hc hx, fun ε hε => ?_⟩
    have key : ∀ p w, CornerDir F p w → x = p → p - r • w ∈ M8 F r →
        ∃ y ∈ M8 F r, ∀ z ∈ S, ε ≤ dist z x → r < dist z y := by
      rintro p w hpw rfl hy
      refine ⟨_, hy, fun z hz hzx => ?_⟩
      have hc' := contact hpw.1 hr (hpw.2 z (hsq z hz))
      rcases hc'.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hzx' := hc'.2 h.ge
        rw [hzx', dist_self] at hzx
        linarith
    simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h
    · exact key _ _ (cornerDir_u1 F) h (by simp [M8])
    · exact key _ _ (cornerDir_u2 F) h (by simp [M8])
    · exact key _ _ (cornerDir_u3 F) h (by simp [M8])
    · exact key _ _ (cornerDir_u4 F) h (by simp [M8])

/-- Two distinct admissible trees for `M₈(r)` with identical energetic sets under both
definitions. -/
theorem equal_energetic_sets (F : Frame E) {r : ℝ} (hr : 0 < r) :
    St1 F ≠ St2 F ∧ M8 F r ⊆ (⋃ x ∈ St1 F, closedBall x r) ∧
      M8 F r ⊆ (⋃ x ∈ St2 F, closedBall x r) ∧
      energeticBall (St1 F) (M8 F r) r = corners F ∧
      energeticBall (St2 F) (M8 F r) r = corners F ∧
      energeticLoc (St1 F) (M8 F r) r = corners F ∧
      energeticLoc (St2 F) (M8 F r) r = corners F :=
  ⟨St1_ne_St2 F, M8_covered F hr.le (corners_sub_St1 F), M8_covered F hr.le (corners_sub_St2 F),
    energeticBall_eq F hr (St1_sq F) (corners_sub_St1 F),
    energeticBall_eq F hr (St2_sq F) (corners_sub_St2 F),
    energeticLoc_eq F hr (St1_sq F) (corners_sub_St1 F),
    energeticLoc_eq F hr (St2_sq F) (corners_sub_St2 F)⟩

/-! ### Calibration bounds of the minimality proof -/

theorem u14_norm (F : Frame E) : ‖u1 F + u4 F‖ = 1 := by
  rw [u1, u4, pt_add, norm_pt]; exact sqrt_eq_of_sq (by ring) (by norm_num)

theorem v12_norm (F : Frame E) : ‖v1 F + v2 F‖ = 1 := by
  rw [v1, v2, pt_add, norm_pt]; exact sqrt_eq_of_sq (by ring) (by norm_num)

theorem u_sum (F : Frame E) : u1 F + u4 F + u2 F + u3 F = 0 := by
  rw [u1, u4, u2, u3, pt_add, pt_add, pt_add, ← pt_zero F]; congr 1 <;> ring

theorem v_sum (F : Frame E) : v1 F + v2 F + v3 F + v4 F = 0 := by
  rw [v1, v2, v3, v4, pt_add, pt_add, pt_add, ← pt_zero F]; congr 1 <;> ring

theorem u_value (F : Frame E) :
    -(⟪u1 F, p1 F⟫_ℝ + ⟪u2 F, p2 F⟫_ℝ + ⟪u3 F, p3 F⟫_ℝ + ⟪u4 F, p4 F⟫_ℝ) = L0 := by
  simp only [u1, u2, u3, u4, p1, p2, p3, p4, inner_pt, L0]; ring

theorem v_value (F : Frame E) :
    -(⟪v1 F, p1 F⟫_ℝ + ⟪v3 F, p3 F⟫_ℝ + ⟪v4 F, p4 F⟫_ℝ + ⟪v2 F, p2 F⟫_ℝ) = L0 := by
  simp only [v1, v2, v3, v4, p1, p2, p3, p4, inner_pt, L0]; ring

/-- Case 1: a tree of split type `(14)|(23)` through the `u`-contact balls has length
`≥ 1 + √3`, with equality only if it passes through the corners. -/
theorem split_bound_u (F : Frame E) {r : ℝ} (hr : 0 < r) {z1 z2 z3 z4 : E}
    (hz1 : dist z1 (p1 F - r • u1 F) ≤ r) (hz2 : dist z2 (p2 F - r • u2 F) ≤ r)
    (hz3 : dist z3 (p3 F - r • u3 F) ≤ r) (hz4 : dist z4 (p4 F - r • u4 F) ≤ r) (s t : E) :
    L0 ≤ dist z1 s + dist z4 s + dist s t + dist z2 t + dist z3 t ∧
      (dist z1 s + dist z4 s + dist s t + dist z2 t + dist z3 t ≤ L0 →
        z1 = p1 F ∧ z2 = p2 F ∧ z3 = p3 F ∧ z4 = p4 F) :=
  calibrated_split hr (cornerDir_u1 F).1 (cornerDir_u2 F).1 (cornerDir_u3 F).1
    (cornerDir_u4 F).1 (u14_norm F).le (u_sum F) (u_value F) hz1 hz2 hz3 hz4 s t

/-- Case 2: the same for split type `(12)|(34)` through the `v`-contact balls. -/
theorem split_bound_v (F : Frame E) {r : ℝ} (hr : 0 < r) {w1 w2 w3 w4 : E}
    (hw1 : dist w1 (p1 F - r • v1 F) ≤ r) (hw2 : dist w2 (p2 F - r • v2 F) ≤ r)
    (hw3 : dist w3 (p3 F - r • v3 F) ≤ r) (hw4 : dist w4 (p4 F - r • v4 F) ≤ r) (s t : E) :
    L0 ≤ dist w1 s + dist w2 s + dist s t + dist w3 t + dist w4 t ∧
      (dist w1 s + dist w2 s + dist s t + dist w3 t + dist w4 t ≤ L0 →
        w1 = p1 F ∧ w2 = p2 F ∧ w3 = p3 F ∧ w4 = p4 F) := by
  obtain ⟨h1, h2⟩ := calibrated_split hr (cornerDir_v1 F).1 (cornerDir_v3 F).1
    (cornerDir_v4 F).1 (cornerDir_v2 F).1 (v12_norm F).le (v_sum F) (v_value F)
    hw1 hw3 hw4 hw2 s t
  exact ⟨h1, fun h => by obtain ⟨e1, e3, e4, e2⟩ := h2 h; exact ⟨e1, e2, e3, e4⟩⟩

theorem corner_dists (F : Frame E) :
    dist (p1 F) (p2 F) = 1 ∧ dist (p1 F) (p4 F) = 1 ∧ dist (p1 F) (p3 F) = √2 ∧
      dist (p2 F) (p4 F) = √2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [p1, p2, p3, p4, dist_pt] <;> norm_num

/-- Case 3: split type `(13)|(24)` is too long. -/
theorem cross_bound (F : Frame E) {r : ℝ} (hr : r < (2 - √3) / 24) {z1 z2 z3 z4 : E}
    (hz1 : dist z1 (p1 F) ≤ 2 * r) (hz2 : dist z2 (p2 F) ≤ 2 * r)
    (hz3 : dist z3 (p3 F) ≤ 2 * r) (hz4 : dist z4 (p4 F) ≤ 2 * r) :
    L0 < dist z1 z3 + dist z2 z4 := by
  obtain ⟨-, -, d13, d24⟩ := corner_dists F
  have t1 := dist_triangle4 (p1 F) z1 z3 (p3 F)
  have t2 := dist_triangle4 (p2 F) z2 z4 (p4 F)
  have c1 := dist_comm (p1 F) z1
  have c2 := dist_comm (p2 F) z2
  have := sqrt3_bounds
  have := sqrt2_bounds
  unfold L0
  linarith

/-- Case 4a: `(12)|(34)` calibration of the `u`-contact tree plus a detour of length `≥ r`. -/
theorem detour_bound (F : Frame E) {r : ℝ} (hr : 0 < r) {z1 z2 z3 z4 : E}
    (hz1 : dist z1 (p1 F - r • u1 F) ≤ r) (hz2 : dist z2 (p2 F - r • u2 F) ≤ r)
    (hz3 : dist z3 (p3 F - r • u3 F) ≤ r) (hz4 : dist z4 (p4 F - r • u4 F) ≤ r) (s t : E)
    {ℓ : ℝ} (hℓ : r ≤ ℓ) :
    L0 < dist z1 s + dist z2 s + dist s t + dist z3 t + dist z4 t + ℓ := by
  have hc := five_path_calibration (cornerDir_v1 F).1.le (cornerDir_v3 F).1.le
    (cornerDir_v4 F).1.le (cornerDir_v2 F).1.le (v12_norm F).le (v_sum F) z1 z3 z4 z2 s t
  have b1 := ball_support_dir (cornerDir_v1 F).1.le hz1
  have b2 := ball_support_dir (cornerDir_v2 F).1.le hz2
  have b3 := ball_support_dir (cornerDir_v3 F).1.le hz3
  have b4 := ball_support_dir (cornerDir_v4 F).1.le hz4
  have c1 : ⟪v1 F, u1 F⟫_ℝ = √3 / 2 := by rw [v1, u1, inner_pt]; ring
  have c2 : ⟪v2 F, u2 F⟫_ℝ = √3 / 2 := by rw [v2, u2, inner_pt]; ring
  have c3 : ⟪v3 F, u3 F⟫_ℝ = √3 / 2 := by rw [v3, u3, inner_pt]; ring
  have c4 : ⟪v4 F, u4 F⟫_ℝ = √3 / 2 := by rw [v4, u4, inner_pt]; ring
  rw [c1] at b1
  rw [c2] at b2
  rw [c3] at b3
  rw [c4] at b4
  rw [inner_sub_right] at b1 b2 b3 b4
  have hv := v_value F
  have hpos := mul_pos hr (show (0 : ℝ) < 2 * √3 - 3 by linarith [sqrt3_bounds.1])
  linarith

/-- Case 4b, branch point on a leg. -/
theorem leg_bound (F : Frame E) {r : ℝ} (hr : r < (2 - √3) / 24) {z1 z2 z3 z4 q : E}
    (hz1 : dist z1 (p1 F) ≤ 2 * r) (hz2 : dist z2 (p2 F) ≤ 2 * r)
    (hz3 : dist z3 (p3 F) ≤ 2 * r) (hz4 : dist z4 (p4 F) ≤ 2 * r)
    (hq : dist q (p1 F) < 3 * r) : L0 < dist z1 z2 + dist q z3 + dist q z4 := by
  obtain ⟨d12, d14, d13, -⟩ := corner_dists F
  have t1 := dist_triangle4 (p1 F) z1 z2 (p2 F)
  have t2 := dist_triangle4 (p1 F) q z3 (p3 F)
  have t3 := dist_triangle4 (p1 F) q z4 (p4 F)
  have c1 := dist_comm (p1 F) z1
  have c2 := dist_comm (p1 F) q
  have := sqrt3_bounds
  have := sqrt2_bounds
  unfold L0
  linarith

/-- Case 4b, branch point on the central bar: tripod calibration at the upper hub. -/
theorem hub_bound (F : Frame E) {r : ℝ} (hr : r < (2 - √3) / 24) {z2 z3 z4 q s : E}
    (hz2 : dist z2 (p2 F) ≤ 2 * r) (hz3 : dist z3 (p3 F) ≤ 2 * r)
    (hz4 : dist z4 (p4 F) ≤ 2 * r) (hq : dist q (p1 F) < 3 * r) :
    L0 < dist z2 q + (dist q s + dist z3 s + dist z4 s) := by
  have ht := tripod_calibration (v12_norm F).le (cornerDir_v3 F).1.le (cornerDir_v4 F).1.le
    (v_sum F) q z3 z4 s
  have iq := inner_le_dist (v12_norm F).le (p1 F) q
  have i3 := inner_le_dist (cornerDir_v3 F).1.le (p3 F) z3
  have i4 := inner_le_dist (cornerDir_v4 F).1.le (p4 F) z4
  rw [inner_sub_right] at iq i3 i4
  have k1 : ⟪v1 F + v2 F, p1 F⟫_ℝ = 0 := by rw [v1, v2, pt_add, p1, inner_pt]; ring
  have k3 : ⟪v3 F, p3 F⟫_ℝ = -(√3 / 2) - 1 / 2 := by rw [v3, p3, inner_pt]; ring
  have k4 : ⟪v4 F, p4 F⟫_ℝ = -1 / 2 := by rw [v4, p4, inner_pt]; ring
  obtain ⟨d12, -, -, -⟩ := corner_dists F
  have t := dist_triangle4 (p2 F) z2 q (p1 F)
  have c1 := dist_comm (p1 F) q
  have c2 := dist_comm (p1 F) (p2 F)
  have c3 := dist_comm (p2 F) z2
  have c4 := dist_comm (p3 F) z3
  have c5 := dist_comm (p4 F) z4
  unfold L0
  linarith

/-! ### Ingredients of the bound `|M| ≥ 8` -/

/-- For distinct unit vectors, `w = u - ν` has `⟪w, u⟫ > 0 > ⟪w, ν⟫`. -/
theorem separating_direction {u ν : E} (hu : ‖u‖ = 1) (hν : ‖ν‖ = 1) (hne : ν ≠ u) :
    0 < ⟪u - ν, u⟫_ℝ ∧ ⟪u - ν, ν⟫_ℝ < 0 := by
  have h1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h2 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hpos : 0 < ‖u - ν‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))) 2
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right] at hpos
  rw [inner_sub_left, inner_sub_left]
  have hc := real_inner_comm u ν
  constructor <;> linarith

/-- Moving the endpoint of a straight piece `[p, p + δu]` to `p + εw` shortens it. -/
theorem shortening {u w : E} (hu : ‖u‖ = 1) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hsmall : ε * ‖w‖ ^ 2 < 2 * δ * ⟪w, u⟫_ℝ) : ‖δ • u - ε • w‖ < δ := by
  have key : ‖δ • u - ε • w‖ ^ 2 = δ ^ 2 - 2 * δ * ε * ⟪w, u⟫_ℝ + ε ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hu,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ, abs_of_pos hε, real_inner_comm]
    ring
  have h0 := norm_nonneg (δ • u - ε • w)
  nlinarith [mul_lt_mul_of_pos_left hsmall hε]

/-- The moved endpoint `p + εw` still covers `p - rν` when `⟪w, ν⟫ < 0`. -/
theorem perturbed_cover {ν w p : E} (hν : ‖ν‖ = 1) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hsmall : ε * ‖w‖ ^ 2 < -(2 * r * ⟪w, ν⟫_ℝ)) : dist (p + ε • w) (p - r • ν) < r := by
  have key : dist (p + ε • w) (p - r • ν) ^ 2 = r ^ 2 + 2 * r * ε * ⟪w, ν⟫_ℝ + ε ^ 2 * ‖w‖ ^ 2 := by
    rw [dist_eq_norm, show p + ε • w - (p - r • ν) = r • ν + ε • w by abel, norm_add_sq_real,
      norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hν, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hε, real_inner_comm]
    ring
  have h0 := dist_nonneg (x := p + ε • w) (y := p - r • ν)
  nlinarith [mul_lt_mul_of_pos_left hsmall hε]

/-- Points of `M` whose closed `r`-ball meets `Σ` exactly in `{p}`. -/
def contactSet (S M : Set E) (r : ℝ) (p : E) : Set E :=
  {y | y ∈ M ∧ closedBall y r ∩ S = {p}}

omit [InnerProductSpace ℝ E] in
theorem contactSet_disjoint {S S' M : Set E} {r : ℝ} {p q : E} (hpq : p ≠ q) (hq : q ∈ S) :
    Disjoint (contactSet S M r p) (contactSet S' M r q) := by
  rw [Set.disjoint_left]
  rintro y ⟨-, hy⟩ ⟨-, hy'⟩
  have h' : q ∈ closedBall y r ∩ S' := by rw [hy']; exact Set.mem_singleton q
  have h : q ∈ closedBall y r ∩ S := ⟨h'.1, hq⟩
  rw [hy] at h
  exact hpq (Set.mem_singleton_iff.1 h).symm

theorem u_ne_v (F : Frame E) : u1 F ≠ v1 F ∧ u2 F ≠ v2 F ∧ u3 F ≠ v3 F ∧ u4 F ≠ v4 F := by
  have hb := sqrt3_bounds
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · obtain ⟨h1, _⟩ := pt_inj F h
      linarith

theorem eight_le_card {α : Type*} [DecidableEq α] {M : Finset α} (K : Fin 4 → Finset α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hcard : ∀ i, 2 ≤ (K i).card)
    (hsub : ∀ i, K i ⊆ M) : 8 ≤ M.card := by
  have hU : (Finset.univ.biUnion K).card = ∑ i, (K i).card :=
    Finset.card_biUnion (by intro i _ j _ hij; exact hdisj i j hij)
  have hsum : 8 ≤ ∑ i, (K i).card := by
    rw [Fin.sum_univ_four]
    have := hcard 0; have := hcard 1; have := hcard 2; have := hcard 3
    omega
  have hle : (Finset.univ.biUnion K).card ≤ M.card :=
    Finset.card_le_card (fun y hy => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hy
      exact hsub i hi)
  calc 8 ≤ ∑ i, (K i).card := hsum
    _ = (Finset.univ.biUnion K).card := hU.symm
    _ ≤ M.card := hle

/-! ### Rigidity step of the inverse Steiner theorem -/

/-- Two unit vectors with `|⟪a, b⟫| < 1` are linearly independent. -/
theorem rigidity {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : |⟪a, b⟫_ℝ| < 1) {α β : ℝ}
    (h : α • a = β • b) : α = 0 ∧ β = 0 := by
  have h1 := congrArg (fun x => ⟪a, x⟫_ℝ) h
  have h2 := congrArg (fun x => ⟪b, x⟫_ℝ) h
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, ha, hb, one_pow,
    mul_one] at h1 h2
  rw [real_inner_comm] at h2
  have hc : ⟪a, b⟫_ℝ ^ 2 < 1 := by nlinarith [abs_nonneg ⟪a, b⟫_ℝ, sq_abs ⟪a, b⟫_ℝ]
  have hα' : α * (1 - ⟪a, b⟫_ℝ ^ 2) = 0 := by linear_combination h1 - ⟪a, b⟫_ℝ * h2
  have hα : α = 0 := by
    rcases mul_eq_zero.1 hα' with h | h
    · exact h
    · exfalso; linarith
  refine ⟨hα, ?_⟩
  rw [← h2, hα, zero_mul]

/-- At a terminal of degree two with angle `≥ 2π/3` the outgoing sum has norm `≤ 1`. -/
theorem bent_norm_le_one {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ ≤ -1 / 2) :
    ‖a + b‖ ≤ 1 := by
  have key := norm_add_sq_real a b
  rw [ha, hb] at key
  nlinarith [norm_nonneg (a + b)]

/-! ### The five-terminal example -/

def q0 (F : Frame E) : E := pt F (-1 / 100) (-1 / 100)
def d1 (F : Frame E) : E := pt F (√2 / 2) (√2 / 2)
def L5 : ℝ := 1 + √3 + √2 / 100

theorem tail_facts (F : Frame E) :
    dist (q0 F) (p1 F) = √2 / 100 ∧ -⟪d1 F, q0 F⟫_ℝ = √2 / 100 ∧ ‖d1 F‖ = 1 ∧
      ‖u1 F - d1 F‖ < 1 ∧ ‖v1 F - d1 F‖ < 1 := by
  have h2 := sqrt2_sq
  have h3 := sqrt3_sq
  have b2 := sqrt2_bounds
  have b3 := sqrt3_bounds
  have hp := mul_pos (sub_pos.2 b3.1) (sub_pos.2 b2.1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [q0, p1, dist_pt]; exact sqrt_eq_of_sq (by nlinarith) (by positivity)
  · rw [d1, q0, inner_pt]; ring
  · rw [d1, norm_pt]; exact sqrt_eq_of_sq (by nlinarith) (by norm_num)
  · rw [u1, d1, pt_sub, norm_pt, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  · rw [v1, d1, pt_sub, norm_pt, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

/-- Calibration of `St₁ ∪ [q₀, p₁]` when the tail attaches at `x` on the leg `[p₁, s_L]`;
strict unless `x = p₁`. -/
theorem tail_calibration (F : Frame E) (x s t : E) :
    L5 ≤ dist (q0 F) x + dist (p1 F) x + dist x s + dist (p4 F) s + dist s t +
        dist (p2 F) t + dist (p3 F) t ∧
      (x ≠ p1 F → L5 < dist (q0 F) x + dist (p1 F) x + dist x s + dist (p4 F) s + dist s t +
        dist (p2 F) t + dist (p3 F) t) := by
  obtain ⟨-, hq, hd, hud, -⟩ := tail_facts F
  have hc := five_path_calibration (cornerDir_u1 F).1.le (cornerDir_u2 F).1.le
    (cornerDir_u3 F).1.le (cornerDir_u4 F).1.le (u14_norm F).le (u_sum F) x (p2 F) (p3 F)
    (p4 F) s t
  have hval := u_value F
  unfold L0 at hval
  have hp1 : ⟪u1 F, p1 F⟫_ℝ = 0 := by rw [u1, p1, inner_pt]; ring
  have hp1' : ⟪u1 F - d1 F, p1 F⟫_ℝ = 0 := by rw [p1, pt_zero, inner_zero_right]
  have e0 := inner_le_dist hd.le (q0 F) x
  rw [inner_sub_right] at e0
  have hX : ⟪u1 F - d1 F, x - p1 F⟫_ℝ = ⟪u1 F, x⟫_ℝ - ⟪d1 F, x⟫_ℝ := by
    rw [inner_sub_right, hp1', inner_sub_left]; ring
  have key : ⟪u1 F - d1 F, x - p1 F⟫_ℝ ≤ ‖u1 F - d1 F‖ * dist (p1 F) x := by
    rw [dist_comm, dist_eq_norm]; exact real_inner_le_norm _ _
  have hdist := dist_nonneg (x := p1 F) (y := x)
  have hm : ‖u1 F - d1 F‖ * dist (p1 F) x ≤ dist (p1 F) x := mul_le_of_le_one_left hdist hud.le
  unfold L5
  refine ⟨by linarith, fun hx => ?_⟩
  have hpos : 0 < dist (p1 F) x := dist_pos.2 (Ne.symm hx)
  have hm' : ‖u1 F - d1 F‖ * dist (p1 F) x < dist (p1 F) x := mul_lt_of_lt_one_left hpos hud
  linarith

theorem tail_margins :
    L5 < 2 * √2 ∧ L5 < 2 + √3 / 2 - 4 * (√2 / 100) ∧ L5 < 2 + √2 - 4 * (√2 / 100) := by
  have := sqrt3_bounds
  have := sqrt2_bounds
  unfold L5
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end

end TeplitskayaMaximalDistanceMinimizers
