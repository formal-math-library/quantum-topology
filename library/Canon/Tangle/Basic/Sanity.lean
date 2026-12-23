import Canon.Tangle.Basic
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.Tangle.ClosedLink
import Canon.Lemmas.Tangle.Curves
import Canon.Lemmas.Tangle.HelixCurves
import Canon.Lemmas.Tangle.RoughCircle
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Canon.Lemmas.ComplementaryLemmas.SkeletonTangle.Image

/-!
# Tests for tangles in a box

The box and its end lines; examples of tangles (the empty tangle, a straight strand, any number of
vertical strands, a cap, a round circle, any number of round circles, a crossing of two strands, a
strand tangent to the bottom face, a smooth strand that is not analytic); curves that are not
tangles (an end point beside the plane `y = 0`, an arc that stops inside the box, an arch touching
the top face, two strands meeting each other, a strand at rest at one of its points, strands and
circles that are differentiable only finitely often, be it at one end only, a constant circle, a
circle run through twice, a circle at rest at one of its points, a strand through a circle); and
consequences of the definition. The components of a tangle together are one
topological embedding of a disjoint union of intervals and circles, whose image, the carrier, is a
compact subset of the closed box that meets the top and the bottom of the box exactly in the `2a`
end points of the `a` arcs. The end points are finitely many, each lies on one face, and those on
one face are ordered from left to right. Each circle component is injective modulo its period. Only
the restrictions of the arcs to `[0, 1]` matter. Tangles are closed under reversal of the
orientation, under orientation-preserving changes of parameter and under placing two tangles of the
same height side by side, with the expected carriers. Tangles without arcs are the links of
`Canon.Knot.Basic` that lie in the open box, and tangles are the tangles with a skeleton of
`Canon.Topology.Knot.Tangle.Basic` without the list of their end points.
-/

namespace TangleB.BasicSanity

open Set
open scoped ContDiff Topology

/-! ### The box and the end lines -/

/-- The centre of the box of width `2` and height `2` is a point of the open box. -/
theorem centre_mem_openBox : ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ TangleB.openBox 2 2 := by
  norm_num [TangleB.openBox]

/-- A point of the bottom face is not a point of the open box. -/
theorem bottom_not_mem_openBox : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ TangleB.openBox 2 2 := by
  norm_num [TangleB.openBox]

/-- A point of the front face `y = -1` is not a point of the open box. -/
theorem front_not_mem_openBox : ((1 : ℝ), (-1 : ℝ), (1 : ℝ)) ∉ TangleB.openBox 2 2 := by
  norm_num [TangleB.openBox]

/-- The open box is the product of the open intervals `(0, w)`, `(-1, 1)` and `(0, h)`. -/
theorem openBox_eq_prod (w h : ℝ) :
    TangleB.openBox w h = Ioo 0 w ×ˢ Ioo (-1) 1 ×ˢ Ioo 0 h := by
  ext ⟨x, y, z⟩
  simp [TangleB.openBox, and_assoc]

/-- The open box is an open subset of space. -/
theorem isOpen_openBox (w h : ℝ) : IsOpen (TangleB.openBox w h) := by
  rw [openBox_eq_prod]
  exact isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The closure of the open box is the closed box `0 ≤ x ≤ w`, `-1 ≤ y ≤ 1`, `0 ≤ z ≤ h`. -/
theorem closure_openBox {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    closure (TangleB.openBox w h) = Icc 0 w ×ˢ Icc (-1) 1 ×ˢ Icc 0 h := by
  rw [openBox_eq_prod, closure_prod_eq, closure_prod_eq, closure_Ioo hw.ne, closure_Ioo hh.ne,
    closure_Ioo (by norm_num)]

/-- A point of the bottom line. -/
theorem bottom_mem_endLines : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ TangleB.endLines 2 1 := by
  norm_num [TangleB.endLines]

/-- A point of the top line. -/
theorem top_mem_endLines : ((1 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ TangleB.endLines 2 1 := by
  norm_num [TangleB.endLines]

/-- A point at half height is on neither end line. -/
theorem middle_not_mem_endLines : ((1 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∉ TangleB.endLines 2 1 := by
  norm_num [TangleB.endLines]

/-- The faces are open: a corner of the box is on neither end line. -/
theorem corner_not_mem_endLines : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ TangleB.endLines 2 1 := by
  norm_num [TangleB.endLines]

/-- A point of the bottom face beside the plane `y = 0` is on neither end line. -/
theorem off_plane_not_mem_endLines :
    ((1 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∉ TangleB.endLines 2 1 := by
  norm_num [TangleB.endLines]

/-- The end lines are the open segment from `(0, 0, 0)` to `(w, 0, 0)` and the open segment from
`(0, 0, h)` to `(w, 0, h)`. -/
theorem endLines_eq_openSegments {w : ℝ} (hw : 0 < w) (h : ℝ) :
    TangleB.endLines w h =
      openSegment ℝ ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (w, 0, 0) ∪
        openSegment ℝ ((0 : ℝ), (0 : ℝ), h) (w, 0, h) := by
  ext ⟨x, y, z⟩
  simp only [TangleB.endLines, mem_ofPred_eq, mem_union, openSegment_eq_image, mem_image, mem_Ioo,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨hx0, hxw, rfl, rfl | rfl⟩
    · exact Or.inl ⟨x / w, ⟨div_pos hx0 hw, (div_lt_one hw).2 hxw⟩,
        div_mul_cancel₀ x hw.ne', rfl, rfl⟩
    · exact Or.inr ⟨x / w, ⟨div_pos hx0 hw, (div_lt_one hw).2 hxw⟩,
        div_mul_cancel₀ x hw.ne', rfl, by ring⟩
  · rintro (⟨θ, ⟨h0, h1⟩, rfl, rfl, rfl⟩ | ⟨θ, ⟨h0, h1⟩, rfl, rfl, rfl⟩)
    · exact ⟨by positivity, by nlinarith, rfl, Or.inl rfl⟩
    · exact ⟨by positivity, by nlinarith, rfl, Or.inr (by ring)⟩

/-- The end lines lie on the boundary of the box. -/
theorem endLines_subset_frontier {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    TangleB.endLines w h ⊆ frontier (TangleB.openBox w h) := by
  rw [(isOpen_openBox w h).frontier_eq, closure_openBox hw hh]
  rintro ⟨x, y, z⟩ ⟨hx0, hxw, hy, hz⟩
  simp only at hx0 hxw hy hz
  refine ⟨⟨⟨hx0.le, hxw.le⟩, ⟨by rw [hy]; norm_num, by rw [hy]; norm_num⟩, ?_⟩, ?_⟩
  · rcases hz with hz | hz <;> simp [hz, hh.le]
  · rintro ⟨-, -, -, -, h1, h2⟩
    simp only at h1 h2
    rcases hz with hz | hz <;> simp [hz] at h1 h2

/-! ### Recognising tangles -/

/-- Curves with the properties listed in the definition are the components of a tangle with the
given box. -/
theorem exists_of_curves {a c : ℕ} {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (γ : Fin a → ℝ → ℝ × ℝ × ℝ) (δ : Fin c → ℝ → ℝ × ℝ × ℝ)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hδ : ∀ j, ContDiff ℝ ∞ (δ j))
    (hper : ∀ j, Function.Periodic (δ j) 1)
    (hγd : ∀ i, ∀ t ∈ unitInterval, deriv (γ i) t ≠ 0) (hδd : ∀ j t, deriv (δ j) t ≠ 0)
    (hγi : ∀ i i', ∀ t ∈ unitInterval, ∀ t' ∈ unitInterval, γ i t = γ i' t' → i = i' ∧ t = t')
    (hδi : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, δ j t = δ j' t' → j = j' ∧ t = t')
    (hγδ : ∀ i j, ∀ t ∈ unitInterval, ∀ t', γ i t ≠ δ j t')
    (hγb : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ TangleB.openBox w h)
    (hδb : ∀ j t, δ j t ∈ TangleB.openBox w h)
    (h0 : ∀ i, γ i 0 ∈ TangleB.endLines w h) (h1 : ∀ i, γ i 1 ∈ TangleB.endLines w h) :
    ∃ T : TangleB a c, T.width = w ∧ T.height = h ∧ T.arc = γ ∧ T.circle = δ :=
  ⟨⟨w, h, hw, hh, γ, δ, hγ, hδ, hper, hγd, hδd, hγi, hδi, hγδ, hγb, hδb, h0, h1⟩,
    rfl, rfl, rfl, rfl⟩

/-- The carrier of a tangle with one arc and no circle is the image of `[0, 1]` under the arc. -/
theorem carrier_one_arc (T : TangleB 1 0) : T.carrier = T.arc 0 '' Icc (0 : ℝ) 1 := by
  ext p
  simp only [TangleB.carrier, mem_union, mem_iUnion, Fin.exists_fin_one, IsEmpty.exists_iff,
    or_false]

/-- The carrier of a tangle with one circle and no arc is the range of the circle. -/
theorem carrier_one_circle (T : TangleB 0 1) : T.carrier = range (T.circle 0) := by
  ext p
  simp only [TangleB.carrier, mem_union, mem_iUnion, Fin.exists_fin_one, IsEmpty.exists_iff,
    false_or]

/-! ### Examples -/

/-- The empty tangle in any box: no arc, no circle, empty carrier. -/
theorem exists_empty {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    ∃ T : TangleB 0 0, T.width = w ∧ T.height = h ∧ T.carrier = ∅ := by
  obtain ⟨T, h1, h2, -, -⟩ := exists_of_curves (a := 0) (c := 0) hw hh (fun i => i.elim0)
    (fun j => j.elim0) (fun i => i.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (fun i => i.elim0) (fun j => j.elim0) (fun i => i.elim0) (fun j => j.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun j => j.elim0) (fun i => i.elim0)
    (fun i => i.elim0)
  exact ⟨T, h1, h2, by simp [TangleB.carrier]⟩

/-- The straight vertical strand in the box of width `2` and height `1`, directed downwards, is
a tangle; its carrier is the closed segment between its end points. -/
theorem exists_strand :
    ∃ T : TangleB 1 0, T.width = 2 ∧ T.height = 1 ∧ (∀ t, T.arc 0 t = (1, 0, 1 - t)) ∧
      T.carrier = segment ℝ ((1 : ℝ), (0 : ℝ), (1 : ℝ)) (1, 0, 0) := by
  obtain ⟨T, h1, h2, h3, -⟩ := exists_of_curves (a := 1) (c := 0) (w := 2) (h := 1) two_pos
    one_pos (fun _ => Curve.strand 1 1 true) (fun j => j.elim0)
    (fun _ => Curve.contDiff_strand 1 1 true) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ t _ => Curve.deriv_strand_ne_zero 1 one_ne_zero true t) (fun j => j.elim0)
    (fun i i' t _ t' _ e =>
      ⟨Subsingleton.elim _ _, ((Curve.strand_eq_iff one_ne_zero true).1 e).2⟩)
    (fun j => j.elim0) (fun _ j => j.elim0)
    (fun _ t ht => by
      obtain ⟨ht0, ht1⟩ := ht
      simp only [TangleB.openBox, Curve.strand, mem_ofPred_eq]
      norm_num
      exact ⟨by linarith, by linarith⟩)
    (fun j => j.elim0) (fun _ => by norm_num [TangleB.endLines, Curve.strand])
    (fun _ => by norm_num [TangleB.endLines, Curve.strand])
  have harc : ∀ t, T.arc 0 t = (1, 0, 1 - t) := fun t => by
    rw [h3]
    simp [Curve.strand]
  refine ⟨T, h1, h2, harc, ?_⟩
  rw [carrier_one_arc, segment_eq_image]
  refine image_congr fun t _ => ?_
  rw [harc]
  ext <;> simp

/-- Any number `n` of vertical strands, directed downwards, side by side in the plane `y = 0`,
form a tangle without circles: the `i`-th strand joins the point `(i + 1, 0, 1)` of the top to
the point `(i + 1, 0, 0)` below it, and its tangent vector is never horizontal. -/
theorem exists_vertical_strands (n : ℕ) :
    ∃ T : TangleB n 0, T.width = n + 1 ∧ T.height = 1 ∧
      (∀ (i : Fin n) (t : ℝ), T.arc i t = ((i : ℝ) + 1, 0, 1 - t)) ∧
      ∀ (i : Fin n) (t : ℝ), (deriv (T.arc i) t).2.2 = -1 := by
  have hinj : Function.Injective fun i : Fin n => ((i : ℕ) : ℝ) + 1 := by
    intro i i' e
    have h : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := by simpa using e
    exact Fin.ext (by exact_mod_cast h)
  have hlt : ∀ i : Fin n, ((i : ℕ) : ℝ) + 1 < (n : ℝ) + 1 := fun i => by
    have : ((i : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast i.2
    linarith
  have hpos : ∀ i : Fin n, (0 : ℝ) < ((i : ℕ) : ℝ) + 1 := fun i => by positivity
  refine ⟨
    { width := n + 1
      height := 1
      width_pos := by positivity
      height_pos := one_pos
      arc := fun i => Curve.strand ((i : ℝ) + 1) 1 true
      circle := fun j => j.elim0
      arc_contDiff := fun i => Curve.contDiff_strand _ 1 true
      circle_contDiff := fun j => j.elim0
      circle_periodic := fun j => j.elim0
      arc_deriv_ne_zero := fun i t _ => Curve.deriv_strand_ne_zero _ one_ne_zero true t
      circle_deriv_ne_zero := fun j => j.elim0
      arc_injective := fun i i' t _ t' _ e =>
        Curve.strand_family_injective hinj one_ne_zero (fun _ => true) e
      circle_injective := fun j => j.elim0
      arc_ne_circle := fun _ j => j.elim0
      arc_mem_openBox := fun i t ht => by
        obtain ⟨ht0, ht1⟩ := ht
        refine ⟨hpos i, hlt i, ?_, ?_, ?_, ?_⟩ <;> simp [Curve.strand] <;> linarith
      circle_mem_openBox := fun j => j.elim0
      arc_zero_mem := fun i => by
        rw [Curve.strand_zero]
        exact ⟨hpos i, hlt i, rfl, Or.inr rfl⟩
      arc_one_mem := fun i => by
        rw [Curve.strand_one]
        exact ⟨hpos i, hlt i, rfl, Or.inl rfl⟩ }, rfl, rfl, fun i t => ?_, fun i t => ?_⟩
  · simp [Curve.strand]
  · show (deriv (Curve.strand ((i : ℝ) + 1) 1 true) t).2.2 = -1
    rw [Curve.deriv_strand]
    simp

/-- A cap: a half circle in the plane `y = 0` both of whose ends are on the bottom line. -/
theorem exists_cap :
    ∃ T : TangleB 1 0, T.width = 3 ∧ T.height = 2 ∧
      ∀ t, T.arc 0 t = (3 / 2 - Real.cos (Real.pi * t), 0, Real.sin (Real.pi * t)) := by
  obtain ⟨T, h1, h2, h3, -⟩ := exists_of_curves (a := 1) (c := 0) (w := 3) (h := 2) three_pos
    two_pos (fun _ => Curve.arch (3 / 2) 0 1 1) (fun j => j.elim0)
    (fun _ => Curve.contDiff_arch (3 / 2) 0 1 1) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ t _ => Curve.deriv_arch_ne_zero (3 / 2) 0 one_ne_zero one_ne_zero t)
    (fun j => j.elim0)
    (fun i i' t ht t' ht' e =>
      ⟨Subsingleton.elim _ _, Curve.arch_injOn (3 / 2) 0 one_ne_zero 1 ht ht' e⟩)
    (fun j => j.elim0) (fun _ j => j.elim0)
    (fun _ t ht => by
      have hx := Curve.arch_fst_mem_Ioo (3 / 2) 0 one_pos 1 ht
      have hz := Curve.arch_snd_snd_mem_Ioc (3 / 2) 0 1 one_pos ht
      simp only [TangleB.openBox, mem_ofPred_eq, Curve.arch_snd_fst]
      refine ⟨by linarith [hx.1], by linarith [hx.2], by norm_num, by norm_num, ?_, ?_⟩
      · linarith [hz.1]
      · linarith [hz.2])
    (fun j => j.elim0) (fun _ => by norm_num [TangleB.endLines, Curve.arch_zero])
    (fun _ => by norm_num [TangleB.endLines, Curve.arch_one])
  refine ⟨T, h1, h2, fun t => ?_⟩
  rw [h3]
  simp [Curve.arch]

/-- The round circle of radius `1 / 2` around the centre of the square `[0, 2] × [0, 2]` of the
plane `y = 0` is a tangle without end points; its carrier is that circle. -/
theorem exists_circle :
    ∃ T : TangleB 0 1, T.width = 2 ∧ T.height = 2 ∧
      (∀ t, T.circle 0 t =
        (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0, 1 + 1 / 2 * Real.sin (2 * Real.pi * t))) ∧
      T.carrier = {p | p.2.1 = 0 ∧ (p.1 - 1) ^ 2 + (p.2.2 - 1) ^ 2 = (1 / 2) ^ 2} := by
  have hr : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  obtain ⟨T, h1, h2, -, h4⟩ := exists_of_curves (a := 0) (c := 1) (w := 2) (h := 2) two_pos
    two_pos (fun i => i.elim0) (fun _ => Curve.circle 1 1 (1 / 2)) (fun i => i.elim0)
    (fun _ => Curve.contDiff_circle 1 1 (1 / 2)) (fun _ => Curve.circle_periodic 1 1 (1 / 2))
    (fun i => i.elim0) (fun _ t => Curve.deriv_circle_ne_zero 1 1 hr t) (fun i => i.elim0)
    (fun j j' t ht t' ht' e => ⟨Subsingleton.elim _ _, Curve.circle_injOn 1 1 hr ht ht' e⟩)
    (fun i => i.elim0) (fun i => i.elim0)
    (fun _ t => by
      have hx := Curve.circle_fst_mem_Icc 1 1 (1 / 2) t
      have hz := Curve.circle_snd_snd_mem_Icc 1 1 (1 / 2) t
      rw [habs] at hx hz
      simp only [TangleB.openBox, mem_ofPred_eq, Curve.circle_snd_fst]
      refine ⟨by linarith [hx.1], by linarith [hx.2], by norm_num, by norm_num, ?_, ?_⟩
      · linarith [hz.1]
      · linarith [hz.2])
    (fun i => i.elim0) (fun i => i.elim0)
  have hcirc : ∀ t, T.circle 0 t =
      (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0, 1 + 1 / 2 * Real.sin (2 * Real.pi * t)) :=
    fun t => by rw [h4]; rfl
  refine ⟨T, h1, h2, hcirc, ?_⟩
  rw [carrier_one_circle]
  ext ⟨x, y, z⟩
  simp only [mem_range, hcirc, Prod.mk.injEq, mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    nlinarith
  · rintro ⟨rfl, hxz⟩
    have hu : (2 * (x - 1)) ^ 2 + (2 * (z - 1)) ^ 2 = 1 := by nlinarith
    have hu1 : -1 ≤ 2 * (x - 1) := by nlinarith [sq_nonneg (2 * (z - 1))]
    have hu2 : 2 * (x - 1) ≤ 1 := by nlinarith [sq_nonneg (2 * (z - 1))]
    have hsin : Real.sin (Real.arccos (2 * (x - 1))) = |2 * (z - 1)| := by
      rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    have h2pi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rcases le_total 0 (2 * (z - 1)) with hz | hz
    · refine ⟨Real.arccos (2 * (x - 1)) / (2 * Real.pi), ?_, rfl, ?_⟩
      · rw [mul_div_cancel₀ _ h2pi, Real.cos_arccos hu1 hu2]
        ring
      · rw [mul_div_cancel₀ _ h2pi, hsin, abs_of_nonneg hz]
        ring
    · refine ⟨-Real.arccos (2 * (x - 1)) / (2 * Real.pi), ?_, rfl, ?_⟩
      · rw [mul_div_cancel₀ _ h2pi, Real.cos_neg, Real.cos_arccos hu1 hu2]
        ring
      · rw [mul_div_cancel₀ _ h2pi, Real.sin_neg, hsin, abs_of_nonpos hz]
        ring

/-- Any number `n` of round circles side by side in the plane `y = 0` form a tangle without end
points: a link with `n` components in a box. -/
theorem exists_circles (n : ℕ) :
    ∃ T : TangleB 0 n, T.width = 2 * n + 1 ∧ T.height = 2 ∧
      ∀ (j : Fin n) (t : ℝ), T.circle j t =
        (2 * (j : ℝ) + 1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0,
          1 + 1 / 2 * Real.sin (2 * Real.pi * t)) := by
  have hr : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have hlt : ∀ j : Fin n, ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := fun j => by
    exact_mod_cast j.2
  have hpos : ∀ j : Fin n, (0 : ℝ) ≤ ((j : ℕ) : ℝ) := fun j => by positivity
  refine ⟨
    { width := 2 * n + 1
      height := 2
      width_pos := by positivity
      height_pos := two_pos
      arc := fun i => i.elim0
      circle := fun j => Curve.circle (2 * (j : ℝ) + 1) 1 (1 / 2)
      arc_contDiff := fun i => i.elim0
      circle_contDiff := fun j => Curve.contDiff_circle _ 1 (1 / 2)
      circle_periodic := fun j => Curve.circle_periodic _ 1 (1 / 2)
      arc_deriv_ne_zero := fun i => i.elim0
      circle_deriv_ne_zero := fun j t => Curve.deriv_circle_ne_zero _ 1 hr t
      arc_injective := fun i => i.elim0
      circle_injective := fun j j' t ht t' ht' e => by
        have hjj : j = j' := by
          by_contra hne
          refine Curve.circle_ne_circle (cx := 2 * ((j : ℕ) : ℝ) + 1)
            (cx' := 2 * ((j' : ℕ) : ℝ) + 1) 1 1 (r := 1 / 2) (r' := 1 / 2) ?_ t t' e
          rw [habs]
          have hne' : (j : ℕ) ≠ (j' : ℕ) := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne' with h | h
          · have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
            rw [abs_of_neg (by linarith)]
            linarith
          · have h1 : ((j' : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
            rw [abs_of_pos (by linarith)]
            linarith
        subst hjj
        exact ⟨rfl, Curve.circle_injOn _ 1 hr ht ht' e⟩
      arc_ne_circle := fun i => i.elim0
      arc_mem_openBox := fun i => i.elim0
      circle_mem_openBox := fun j t => by
        have hx := Curve.circle_fst_mem_Icc (2 * ((j : ℕ) : ℝ) + 1) 1 (1 / 2) t
        have hz := Curve.circle_snd_snd_mem_Icc (2 * ((j : ℕ) : ℝ) + 1) 1 (1 / 2) t
        rw [habs] at hx hz
        refine ⟨by linarith [hx.1, hpos j], by linarith [hx.2, hlt j], ?_, ?_,
          by linarith [hz.1], by linarith [hz.2]⟩
        · rw [Curve.circle_snd_fst]
          norm_num
        · rw [Curve.circle_snd_fst]
          norm_num
      arc_zero_mem := fun i => i.elim0
      arc_one_mem := fun i => i.elim0 }, rfl, rfl, fun j t => rfl⟩

/-- A crossing: two strands that exchange their places by a half turn around a vertical axis
form a tangle which leaves the plane `y = 0`. Their tangent vectors are never horizontal. -/
theorem exists_crossing :
    ∃ T : TangleB 2 0, T.width = 2 ∧ T.height = 1 ∧
      (∀ t, T.arc 0 t =
        (1 + 1 / 2 * Real.cos (Real.pi * t), 1 / 2 * Real.sin (Real.pi * t), 1 - t)) ∧
      (∀ t, T.arc 1 t =
        (1 - 1 / 2 * Real.cos (Real.pi * t), -(1 / 2 * Real.sin (Real.pi * t)), 1 - t)) ∧
      ∀ i t, (deriv (T.arc i) t).2.2 = -1 := by
  have habs : ∀ i : Fin 2, |(if i = 0 then (1 / 2 : ℝ) else -(1 / 2))| = 1 / 2 := by
    intro i
    split_ifs <;> norm_num [abs_of_pos]
  obtain ⟨T, h1, h2, h3, -⟩ := exists_of_curves (a := 2) (c := 0) (w := 2) (h := 1) two_pos
    one_pos (fun i => helixStrand 1 (if i = 0 then 1 / 2 else -(1 / 2)) 1 Real.pi)
    (fun j => j.elim0) (fun _ => helixStrand_contDiff _ _ _ _) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ t _ => deriv_helixStrand_ne_zero _ _ _ t one_ne_zero)
    (fun j => j.elim0)
    (fun i i' t _ t' _ e => by
      refine ⟨?_, helixStrand_eq_param one_ne_zero e⟩
      by_contra hii
      refine helixStrand_ne (c := 1) (a := Real.pi) one_ne_zero ?_ t t' e
      fin_cases i <;> fin_cases i' <;> first | exact absurd rfl hii | norm_num)
    (fun j => j.elim0) (fun _ j => j.elim0)
    (fun i t ht => by
      have := helixStrand_mem_box (c := 1) (r := if i = 0 then 1 / 2 else -(1 / 2)) (w := 2)
        (h := 1) (a := Real.pi) one_pos (by rw [habs]; norm_num) (by rw [habs]; norm_num)
        (by rw [habs]; norm_num) ht
      exact this)
    (fun j => j.elim0)
    (fun i => by
      rw [helixStrand_zero]
      fin_cases i <;> norm_num [TangleB.endLines])
    (fun i => by
      rw [helixStrand_one]
      fin_cases i <;> norm_num [TangleB.endLines])
  refine ⟨T, h1, h2, fun t => ?_, fun t => ?_, fun i t => ?_⟩
  · rw [h3]
    simp [helixStrand]
  · rw [h3]
    simp [helixStrand]
    ring
  · rw [h3, deriv_helixStrand]

/-- A strand that may leave the bottom face in a horizontal direction is a tangle: the components
need not be transverse to the faces. -/
theorem exists_strand_tangent_to_bottom :
    ∃ T : TangleB 1 0, T.width = 3 ∧ T.height = 1 ∧ ∀ t, T.arc 0 t = (1 + t, 0, t ^ 2) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((1 + t, 0, t ^ 2) : ℝ × ℝ × ℝ)) (1, 0, 2 * t) t :=
    fun t => ((hasDerivAt_id' t).const_add 1).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      (by simpa using hasDerivAt_pow 2 t))
  obtain ⟨T, h1, h2, h3, -⟩ := exists_of_curves (a := 1) (c := 0) (w := 3) (h := 1) three_pos
    one_pos (fun _ t => (1 + t, 0, t ^ 2)) (fun j => j.elim0)
    (fun _ => by fun_prop) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ t _ h => by simp [(hd t).deriv] at h) (fun j => j.elim0)
    (fun i i' t _ t' _ e => ⟨Subsingleton.elim _ _, by simpa using congrArg Prod.fst e⟩)
    (fun j => j.elim0) (fun _ j => j.elim0)
    (fun _ t ht => ⟨by linarith [ht.1], by linarith [ht.2], by norm_num, by norm_num,
      pow_pos ht.1 2, pow_lt_one₀ ht.1.le ht.2 two_ne_zero⟩)
    (fun j => j.elim0) (fun _ => by norm_num [TangleB.endLines])
    (fun _ => by norm_num [TangleB.endLines])
  exact ⟨T, h1, h2, fun t => by rw [h3]⟩

/-- A strand that is smooth but not analytic is a tangle: the bump `exp (-1 / (t - 1/2))`,
continued by zero for `t ≤ 1/2`, is added to the `x`-coordinate of a vertical strand. -/
theorem exists_nonanalytic_strand :
    ∃ T : TangleB 1 0, T.width = 2 ∧ T.height = 1 ∧
      (∀ t, T.arc 0 t =
        (1 + (if t ≤ 1 / 2 then 0 else Real.exp (-(t - 1 / 2)⁻¹)), 0, 1 - t)) ∧
      ¬ AnalyticAt ℝ (T.arc 0) (1 / 2) := by
  have hglue : ∀ t : ℝ, expNegInvGlue (t - 1 / 2) =
      if t ≤ 1 / 2 then 0 else Real.exp (-(t - 1 / 2)⁻¹) := by
    intro t
    by_cases h : t ≤ 1 / 2
    · rw [if_pos h, expNegInvGlue.zero_of_nonpos (by linarith)]
    · rw [if_neg h]
      unfold expNegInvGlue
      rw [if_neg (by linarith)]
  have hlt : ∀ t : ℝ, expNegInvGlue (t - 1 / 2) < 1 := by
    intro t
    rw [hglue]
    split_ifs with h
    · exact zero_lt_one
    · rw [Real.exp_lt_one_iff, neg_lt_zero, inv_pos]
      linarith
  have hnn : ∀ t : ℝ, 0 ≤ expNegInvGlue (t - 1 / 2) := fun t => expNegInvGlue.nonneg _
  let γ : ℝ → ℝ × ℝ × ℝ := fun t => (1 + expNegInvGlue (t - 1 / 2), 0, 1 - t)
  have hγ : ContDiff ℝ ∞ γ :=
    (contDiff_const.add (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))).prodMk
      (contDiff_const.prodMk (contDiff_const.sub contDiff_id))
  have hγd : ∀ t, deriv γ t ≠ 0 := by
    intro t
    have hc : ContDiff ℝ ∞ (fun t : ℝ => 1 + expNegInvGlue (t - 1 / 2)) :=
      contDiff_const.add (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
    have h1 : HasDerivAt (fun t : ℝ => 1 + expNegInvGlue (t - 1 / 2))
        (deriv (fun t : ℝ => 1 + expNegInvGlue (t - 1 / 2)) t) t :=
      ((hc.differentiable (by simp)) t).hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h := (h1.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h3)).deriv
    intro h0
    have h4 : deriv γ t = (deriv (fun t : ℝ => 1 + expNegInvGlue (t - 1 / 2)) t, 0, -1) := h
    rw [h4] at h0
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
    norm_num at this
  refine ⟨⟨2, 1, two_pos, one_pos, fun _ => γ, fun j => j.elim0, fun _ => hγ, fun j => j.elim0,
    fun j => j.elim0, fun _ t _ => hγd t, fun j => j.elim0, ?_, fun j => j.elim0,
    fun _ j => j.elim0, ?_, fun j => j.elim0, ?_, ?_⟩, rfl, rfl, ?_, ?_⟩
  · intro i i' t _ t' _ e
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    exact ⟨Subsingleton.elim _ _, by simpa [γ] using this⟩
  · intro _ t ht
    have h1 := hlt t
    have h2 := hnn t
    exact ⟨by dsimp only [γ]; linarith, by dsimp only [γ]; linarith, by norm_num, by norm_num,
      by dsimp only [γ]; linarith [ht.2], by dsimp only [γ]; linarith [ht.1]⟩
  · intro _
    have h1 := hlt 0
    have h2 := hnn 0
    exact ⟨by dsimp only [γ]; linarith, by dsimp only [γ]; linarith, rfl, Or.inr (by simp [γ])⟩
  · intro _
    have h1 := hlt 1
    have h2 := hnn 1
    exact ⟨by dsimp only [γ]; linarith, by dsimp only [γ]; linarith, rfl, Or.inl (by simp [γ])⟩
  · intro t
    show γ t = _
    simp only [γ, hglue]
  · intro han
    have han : AnalyticAt ℝ γ (1 / 2) := han
    have h1 : AnalyticAt ℝ (fun t : ℝ => expNegInvGlue (t - 1 / 2)) (1 / 2) := by
      have h := (analyticAt_fst.comp han).sub (analyticAt_const (v := (1 : ℝ)))
      have he : (Prod.fst ∘ γ - fun _ : ℝ => (1 : ℝ)) = fun t : ℝ => expNegInvGlue (t - 1 / 2) := by
        funext t
        simp [γ]
      rwa [he] at h
    rcases h1.eventually_eq_zero_or_eventually_ne_zero with h | h
    · have h' : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), expNegInvGlue (t - 1 / 2) = 0 :=
        h.filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ht0, ht⟩ := (h'.and self_mem_nhdsWithin).exists
      exact absurd ht0 (expNegInvGlue.pos_of_pos (sub_pos.2 ht)).ne'
    · have h' : ∀ᶠ t in 𝓝[<] (1 / 2 : ℝ), expNegInvGlue (t - 1 / 2) ≠ 0 :=
        h.filter_mono (nhdsWithin_mono _ fun t (ht : t < 1 / 2) => ne_of_lt ht)
      obtain ⟨t, ht0, ht⟩ := (h'.and self_mem_nhdsWithin).exists
      exact ht0 (expNegInvGlue.zero_of_nonpos (by linarith [show t < 1 / 2 from ht]))

/-! ### Curves that are not tangles -/

/-- A straight strand beside the plane `y = 0` is not a tangle: end points lie in that plane. -/
theorem not_exists_strand_off_plane :
    ¬ ∃ T : TangleB 1 0, ∀ t, T.arc 0 t = (1, 1 / 2, 1 - t) := by
  rintro ⟨T, hT⟩
  have h := T.arc_zero_mem 0
  rw [hT] at h
  norm_num [TangleB.endLines] at h

/-- A strand that stops inside the box is not a tangle: end points go to the boundary. -/
theorem not_exists_strand_ending_inside :
    ¬ ∃ T : TangleB 1 0, T.height = 2 ∧ ∀ t, T.arc 0 t = (1, 0, 2 - t) := by
  rintro ⟨T, hh, hT⟩
  have h := T.arc_one_mem 0
  rw [hT, hh] at h
  norm_num [TangleB.endLines] at h

/-- An arch that touches the top face is not a tangle: interior points go to the interior. -/
theorem not_exists_arch_touching_top :
    ¬ ∃ T : TangleB 1 0, T.height = 1 ∧
      ∀ t, T.arc 0 t = (3 / 2 - Real.cos (Real.pi * t), 0, Real.sin (Real.pi * t)) := by
  rintro ⟨T, hh, hT⟩
  have h := T.arc_mem_openBox 0 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hT, hh] at h
  have h2 : Real.sin (Real.pi * (1 / 2)) < 1 := h.2.2.2.2.2
  rw [mul_one_div, Real.sin_pi_div_two] at h2
  exact lt_irrefl _ h2

/-- Two straight strands that cross each other in the plane `y = 0` are not a tangle. -/
theorem not_exists_planar_cross :
    ¬ ∃ T : TangleB 2 0, (∀ t, T.arc 0 t = (1 + t, 0, 1 - t)) ∧
      ∀ t, T.arc 1 t = (2 - t, 0, 1 - t) := by
  rintro ⟨T, h0, h1⟩
  have h := T.arc_injective 0 1 (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)
    ⟨by norm_num, by norm_num⟩ (by rw [h0, h1]; norm_num)
  exact absurd h.1 (by decide)

/-- A strand that starts at rest is not a tangle: the velocity vanishes nowhere, the end points
included. -/
theorem not_exists_strand_from_rest :
    ¬ ∃ T : TangleB 1 0, ∀ t, T.arc 0 t = (1, 0, 1 - t ^ 2) := by
  rintro ⟨T, hT⟩
  refine T.arc_deriv_ne_zero 0 0 ⟨le_rfl, zero_le_one⟩ ?_
  have harc : T.arc 0 = fun t : ℝ => ((1 : ℝ), (0 : ℝ), 1 - t ^ 2) := funext hT
  have h3 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_sub 1
  rw [harc]
  exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h3)).deriv

/-- A strand that comes to rest anywhere, at an end point or inside, is not a tangle. -/
theorem not_exists_strand_at_rest {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ¬ ∃ T : TangleB 1 0, ∀ t, T.arc 0 t =
      (1, 0, ((1 - u) ^ 3 - (t - u) ^ 3) / ((1 - u) ^ 3 + u ^ 3)) := by
  rintro ⟨T, hT⟩
  have h3 : HasDerivAt (fun t : ℝ => (t - u) ^ 3) 0 u :=
    (((hasDerivAt_id' u).sub_const u).fun_pow 3).congr_deriv (by simp)
  have hd : HasDerivAt (T.arc 0) (0, 0, 0) u := by
    rw [funext hT]
    exact (hasDerivAt_const u (1 : ℝ)).prodMk ((hasDerivAt_const u (0 : ℝ)).prodMk
      (((h3.const_sub _).div_const _).congr_deriv (by simp)))
  exact T.arc_deriv_ne_zero 0 u hu hd.deriv

/-- The function `s ↦ s ^ n * |s|` is not smooth at `0`: its derivative of order `n` is
`(n + 1)! * |s|`. -/
private theorem not_contDiffAt_pow_mul_abs (n : ℕ) :
    ¬ ContDiffAt ℝ ∞ (fun s : ℝ => s ^ n * |s|) 0 := by
  induction n with
  | zero =>
    intro h
    simp only [pow_zero, one_mul] at h
    exact not_differentiableAt_abs_zero (h.differentiableAt (by simp))
  | succ n ih =>
    intro h
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ (n + 1) * |s|) ((n + 2) * (s ^ n * |s|)) s := by
      intro s
      have h := (hasDerivAt_pow n s).mul (Real.hasDerivAt_mul_abs s)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      · rcases n with _ | n
        · simp
        · push_cast
          ring
      · show x ^ (n + 1) * |x| = x ^ n * (x * |x|)
        ring
    have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => fderiv ℝ (fun s : ℝ => s ^ (n + 1) * |s|) s 1) 0 :=
      (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    refine ih (((contDiffAt_const (c := ((n : ℝ) + 2)⁻¹)).mul h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_))
    have : (n : ℝ) + 2 ≠ 0 := by positivity
    simp only [fderiv_apply_one_eq_deriv, (hd s).deriv]
    field_simp

/-- A strand that is `n` times, but not `n + 1` times, continuously differentiable is not a tangle,
whatever the number `n`: the components are smooth. -/
theorem not_exists_strand_of_finite_class (n : ℕ) :
    ¬ ∃ T : TangleB 1 0, ∀ t, T.arc 0 t = (1 + (t - 1 / 2) ^ n * |t - 1 / 2|, 0, 1 - t) := by
  rintro ⟨T, hT⟩
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => (T.arc 0 (s + 1 / 2)).1 - 1) :=
    (((T.arc_contDiff 0).comp (contDiff_id.add contDiff_const)).fst).sub contDiff_const
  have he : (fun s : ℝ => (T.arc 0 (s + 1 / 2)).1 - 1) = fun s : ℝ => s ^ n * |s| := by
    funext s
    rw [hT]
    simp
  exact not_contDiffAt_pow_mul_abs n (he ▸ h1).contDiffAt

/-- A strand that is smooth inside, but only `n` times differentiable at its first point, is not a
tangle: the components are smooth up to their end points. -/
theorem not_exists_strand_rough_at_end (n : ℕ) :
    ¬ ∃ T : TangleB 1 0, ∀ t ∈ Icc (0 : ℝ) 1, T.arc 0 t = (1 + t ^ n * √t, 0, 1 - t) := by
  rintro ⟨T, hT⟩
  have h : ContDiff ℝ ∞ fun s : ℝ => (T.arc 0 (s ^ 2)).1 - 1 :=
    (((T.arc_contDiff 0).comp (contDiff_id.pow 2)).fst).sub contDiff_const
  refine not_contDiffAt_pow_mul_abs (2 * n) (h.contDiffAt.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with s hs
  rw [hT (s ^ 2) ⟨sq_nonneg s, (sq_le_one_iff_abs_le_one s).2 (abs_lt.2 hs).le⟩,
    Real.sqrt_sq_eq_abs, pow_mul]
  ring

/-- A strand with a corner is not a tangle: the components are smooth. -/
theorem not_exists_strand_with_corner :
    ¬ ∃ T : TangleB 1 0, ∀ t, T.arc 0 t = (1 + |t - 1 / 2|, 0, 1 - t) := by
  simpa using not_exists_strand_of_finite_class 0

/-- A strand that is continuously differentiable, but not twice differentiable, is not a tangle:
the components are smooth. -/
theorem not_exists_strand_of_class_C1 :
    ¬ ∃ T : TangleB 1 0, ∀ t, T.arc 0 t = (1 + (t - 1 / 2) * |t - 1 / 2|, 0, 1 - t) := by
  simpa using not_exists_strand_of_finite_class 1

/-- A circle that is continuously differentiable but not twice differentiable is not a tangle:
the closed components are smooth too. -/
theorem not_exists_circle_of_class_C1 :
    ¬ ∃ T : TangleB 0 1, ∀ t, T.circle 0 t = TangleB.roughCircle t := by
  rintro ⟨T, hT⟩
  exact TangleB.not_contDiff_roughCircle (funext hT ▸ T.circle_contDiff 0)

/-- A closed curve that is `n` times, but not `n + 1` times, continuously differentiable is not a
tangle, whatever the number `n`: the closed components are smooth too. -/
theorem not_exists_circle_of_finite_class (n : ℕ) :
    ¬ ∃ T : TangleB 0 1, ∀ t, T.circle 0 t =
      (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0, 1 + 1 / 4 * (Real.sin (2 * Real.pi * t) +
        Real.sin (2 * Real.pi * t) ^ n * |Real.sin (2 * Real.pi * t)|)) := by
  rintro ⟨T, hT⟩
  have h1 : ContDiffAt ℝ ∞
      (fun s : ℝ => 4 * ((T.circle 0 (Real.arcsin s / (2 * Real.pi))).2.2 - 1) - s) 0 :=
    (contDiffAt_const.mul (((T.circle_contDiff 0).snd.snd.contDiffAt.comp 0
      ((Real.contDiffAt_arcsin (by norm_num) (by norm_num)).div_const _)).sub
        contDiffAt_const)).sub contDiffAt_id
  refine not_contDiffAt_pow_mul_abs n (h1.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with s hs
  rw [hT, mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.sin_arcsin hs.1 hs.2]
  ring

/-- A constant map is not a circle component of a tangle. -/
theorem not_exists_constant_circle :
    ¬ ∃ T : TangleB 0 1, ∀ t, T.circle 0 t = (1, 0, 1) := by
  rintro ⟨T, hT⟩
  have h := T.circle_injective 0 0 0 ⟨le_rfl, one_pos⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    (by rw [hT, hT])
  norm_num at h

/-- A circle that is run through twice in one period is not a tangle. -/
theorem not_exists_double_circle :
    ¬ ∃ T : TangleB 0 1, ∀ t, T.circle 0 t =
      (1 + 1 / 2 * Real.cos (4 * Real.pi * t), 0, 1 + 1 / 2 * Real.sin (4 * Real.pi * t)) := by
  rintro ⟨T, hT⟩
  have h4 : 4 * Real.pi * (1 / 2) = 2 * Real.pi := by ring
  have h := T.circle_injective 0 0 0 ⟨le_rfl, one_pos⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    (by rw [hT, hT, h4]; simp)
  norm_num at h

/-- A round circle run with velocity zero at one of its points is not a tangle, although it is
smooth and injective modulo its period: the velocity of a circle component vanishes nowhere. -/
theorem not_exists_circle_at_rest :
    ¬ ∃ T : TangleB 0 1, ∀ t, T.circle 0 t =
      (1 + 1 / 2 * Real.cos (2 * Real.pi * t - Real.sin (2 * Real.pi * t)), 0,
        1 + 1 / 2 * Real.sin (2 * Real.pi * t - Real.sin (2 * Real.pi * t))) := by
  rintro ⟨T, hT⟩
  refine T.circle_deriv_ne_zero 0 0 ?_
  rw [funext hT]
  have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
  have hang : HasDerivAt (fun t : ℝ => 2 * Real.pi * t - Real.sin (2 * Real.pi * t)) 0 0 :=
    (hlin.sub hlin.sin).congr_deriv (by simp)
  have hx := (hang.cos.const_mul (1 / 2 : ℝ)).const_add (1 : ℝ)
  have hz := (hang.sin.const_mul (1 / 2 : ℝ)).const_add (1 : ℝ)
  have h := hx.prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hz)
  rw [h.deriv]
  simp

/-- A straight strand through a point of a circle is not a tangle. -/
theorem not_exists_strand_through_circle :
    ¬ ∃ T : TangleB 1 1, (∀ t, T.arc 0 t = (1, 0, 2 - 2 * t)) ∧ ∀ t, T.circle 0 t =
      (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0, 1 + 1 / 2 * Real.sin (2 * Real.pi * t)) := by
  rintro ⟨T, h0, h1⟩
  have h4 : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  refine T.arc_ne_circle 0 0 (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 4) ?_
  rw [h0, h1, h4]
  norm_num

/-! ### Consequences of the definition -/

/-- The arcs and the circles of a tangle together form one topological embedding of the disjoint
union of `a` intervals `[0, 1]` and `c` circles `ℝ / ℤ`, and the image of this embedding is the
carrier. -/
theorem isEmbedding_components (a c : ℕ) (T : TangleB a c) :
    Topology.IsEmbedding (Sum.elim (fun p : Fin a × Icc (0 : ℝ) 1 => T.arc p.1 p.2)
      (fun q : Fin c × AddCircle (1 : ℝ) => (T.circle_periodic q.1).lift q.2)) ∧
    range (Sum.elim (fun p : Fin a × Icc (0 : ℝ) 1 => T.arc p.1 p.2)
      (fun q : Fin c × AddCircle (1 : ℝ) => (T.circle_periodic q.1).lift q.2)) = T.carrier := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hrep : ∀ x : AddCircle (1 : ℝ), ∃ u ∈ Ico (0 : ℝ) 1, (u : AddCircle (1 : ℝ)) = x := by
    intro x
    have hx : x ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico 0 (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      exact mem_univ x
    rw [zero_add] at hx
    exact hx
  constructor
  · refine (Continuous.isClosedEmbedding (Continuous.sumElim ?_ ?_) ?_).isEmbedding
    · exact continuous_prod_of_discrete_left.2 fun i =>
        (T.arc_contDiff i).continuous.comp continuous_subtype_val
    · refine continuous_prod_of_discrete_left.2 fun j => ?_
      show Continuous fun x : AddCircle (1 : ℝ) => (T.circle_periodic j).lift x
      exact (T.circle_contDiff j).continuous.quotient_liftOn' _
    · rintro (⟨i, t⟩ | ⟨j, x⟩) (⟨i', t'⟩ | ⟨j', x'⟩) e
      · obtain ⟨hi, ht⟩ := T.arc_injective i i' t t.2 t' t'.2 e
        subst hi
        rw [Subtype.ext ht]
      · obtain ⟨u, -, rfl⟩ := hrep x'
        exact absurd e (T.arc_ne_circle i j' t t.2 u)
      · obtain ⟨u, -, rfl⟩ := hrep x
        exact absurd e.symm (T.arc_ne_circle i' j t' t'.2 u)
      · obtain ⟨u, hu, rfl⟩ := hrep x
        obtain ⟨u', hu', rfl⟩ := hrep x'
        obtain ⟨hj, huu⟩ := T.circle_injective j j' u hu u' hu' e
        subst hj
        rw [huu]
  · rw [Sum.elim_range]
    ext p
    simp only [TangleB.carrier, mem_union, mem_range, mem_iUnion, mem_image, Prod.exists,
      Subtype.exists, exists_prop]
    constructor
    · rintro (⟨i, t, ht, rfl⟩ | ⟨j, x, rfl⟩)
      · exact Or.inl ⟨i, t, ht, rfl⟩
      · obtain ⟨u, -, rfl⟩ := hrep x
        exact Or.inr ⟨j, u, rfl⟩
    · rintro (⟨i, t, ht, rfl⟩ | ⟨j, u, rfl⟩)
      · exact Or.inl ⟨i, t, ht, rfl⟩
      · exact Or.inr ⟨j, (u : AddCircle (1 : ℝ)), rfl⟩

/-- The box of a tangle has interior points. -/
theorem openBox_nonempty (a c : ℕ) (T : TangleB a c) :
    (TangleB.openBox T.width T.height).Nonempty :=
  ⟨(T.width / 2, 0, T.height / 2), by
    have hw := T.width_pos
    have hh := T.height_pos
    simp only [TangleB.openBox, mem_ofPred_eq]
    refine ⟨by linarith, by linarith, by norm_num, by norm_num, by linarith, by linarith⟩⟩

/-- A tangle lies in the closed box `0 ≤ x ≤ w`, `-1 ≤ y ≤ 1`, `0 ≤ z ≤ h` of its width `w` and
its height `h`. -/
theorem carrier_subset_closedBox (a c : ℕ) (T : TangleB a c) :
    T.carrier ⊆ Icc 0 T.width ×ˢ Icc (-1) 1 ×ˢ Icc 0 T.height := by
  have hsub : TangleB.openBox T.width T.height ⊆ Icc 0 T.width ×ˢ Icc (-1) 1 ×ˢ Icc 0 T.height := by
    rw [openBox_eq_prod]
    exact prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hend : TangleB.endLines T.width T.height ⊆
      Icc 0 T.width ×ˢ Icc (-1) 1 ×ˢ Icc 0 T.height := by
    rw [← closure_openBox T.width_pos T.height_pos]
    exact (endLines_subset_frontier T.width_pos T.height_pos).trans frontier_subset_closure
  rintro p (hp | hp)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      exact hend (T.arc_zero_mem i)
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      exact hend (T.arc_one_mem i)
    exact hsub (T.arc_mem_openBox i t ⟨h0, h1⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨t, rfl⟩ := hj
    exact hsub (T.circle_mem_openBox j t)

/-- Interior points go to the interior of the box and boundary points to its boundary: the
points of a tangle outside the open box are the end points of its arcs. -/
theorem carrier_diff_openBox (a c : ℕ) (T : TangleB a c) :
    T.carrier \ TangleB.openBox T.width T.height = {p | ∃ i, p = T.arc i 0 ∨ p = T.arc i 1} := by
  have hend : ∀ p ∈ TangleB.endLines T.width T.height, p ∉ TangleB.openBox T.width T.height :=
    fun p hp hbox => (endLines_subset_frontier T.width_pos T.height_pos hp).2 (by
      rwa [(isOpen_openBox _ _).interior_eq])
  ext p
  constructor
  · rintro ⟨hp | hp, hbox⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨t, ht, rfl⟩ := hi
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact ⟨i, Or.inl (by rw [h0])⟩
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · exact ⟨i, Or.inr (by rw [h1])⟩
      exact absurd (T.arc_mem_openBox i t ⟨h0, h1⟩) hbox
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨t, rfl⟩ := hj
      exact absurd (T.circle_mem_openBox j t) hbox
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨Or.inl (mem_iUnion.2 ⟨i, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩), hend _ (T.arc_zero_mem i)⟩
    · exact ⟨Or.inl (mem_iUnion.2 ⟨i, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩), hend _ (T.arc_one_mem i)⟩

/-- The inputs and the outputs: the points of a tangle on the bottom `z = 0` or on the top
`z = h` of its box are the end points of its arcs, and they lie in the plane `y = 0`. -/
theorem inputs_outputs (a c : ℕ) (T : TangleB a c) (p : ℝ × ℝ × ℝ) :
    (p ∈ T.carrier ∧ (p.2.2 = 0 ∨ p.2.2 = T.height)) ↔
      (∃ i, p = T.arc i 0 ∨ p = T.arc i 1) ∧ p.2.1 = 0 := by
  have hend : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (t = 0 ∨ t = 1) ∨ T.arc i t ∈ TangleB.openBox T.width T.height := by
    intro i t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact Or.inl (Or.inl h0.symm)
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact Or.inl (Or.inr h1)
    exact Or.inr (T.arc_mem_openBox i t ⟨h0, h1⟩)
  have hbox : ∀ q ∈ TangleB.openBox T.width T.height, ¬ (q.2.2 = 0 ∨ q.2.2 = T.height) := by
    rintro q ⟨-, -, -, -, h1, h2⟩ (h | h)
    · exact absurd h h1.ne'
    · exact absurd h h2.ne
  constructor
  · rintro ⟨hp | hp, hz⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨t, ht, rfl⟩ := hi
      rcases hend i t ht with (rfl | rfl) | h
      · exact ⟨⟨i, Or.inl rfl⟩, (T.arc_zero_mem i).2.2.1⟩
      · exact ⟨⟨i, Or.inr rfl⟩, (T.arc_one_mem i).2.2.1⟩
      · exact absurd hz (hbox _ h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨t, rfl⟩ := hj
      exact absurd hz (hbox _ (T.circle_mem_openBox j t))
  · rintro ⟨⟨i, rfl | rfl⟩, -⟩
    · exact ⟨Or.inl (mem_iUnion.2 ⟨i, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩), (T.arc_zero_mem i).2.2.2⟩
    · exact ⟨Or.inl (mem_iUnion.2 ⟨i, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩), (T.arc_one_mem i).2.2.2⟩

/-- The end points of the arcs of a tangle with `a` arcs are `2a` different points. -/
theorem ncard_ends (a c : ℕ) (T : TangleB a c) :
    {p | ∃ i, p = T.arc i 0 ∨ p = T.arc i 1}.ncard = 2 * a := by
  have hinj : Function.Injective
      (fun e : Fin a × Bool => T.arc e.1 (if e.2 then (1 : ℝ) else 0)) := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ e
    have hmem : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
      intro b
      cases b <;> simp
    obtain ⟨hi, ht⟩ := T.arc_injective i i' _ (hmem b) _ (hmem b') e
    subst hi
    cases b <;> cases b' <;> simp_all
  have hset : {p | ∃ i, p = T.arc i 0 ∨ p = T.arc i 1} =
      range (fun e : Fin a × Bool => T.arc e.1 (if e.2 then (1 : ℝ) else 0)) := by
    ext p
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨(i, false), by simp⟩
      · exact ⟨(i, true), by simp⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b
      · exact ⟨i, Or.inl (by simp)⟩
      · exact ⟨i, Or.inr (by simp)⟩
  rw [hset, ncard_range_of_injective hinj]
  simp [mul_comm]

/-- The end points of the arcs of a tangle are finitely many. -/
theorem finite_ends (a c : ℕ) (T : TangleB a c) :
    {p | ∃ i, p = T.arc i 0 ∨ p = T.arc i 1}.Finite := by
  refine (finite_range fun e : Fin a × Bool => T.arc e.1 (if e.2 then (1 : ℝ) else 0)).subset ?_
  rintro p ⟨i, rfl | rfl⟩
  · exact ⟨(i, false), by simp⟩
  · exact ⟨(i, true), by simp⟩

/-- Every end point of an arc lies on exactly one of the two faces `z = 0` and `z = h`. -/
theorem end_on_one_face (a c : ℕ) (T : TangleB a c) (p : ℝ × ℝ × ℝ)
    (hp : ∃ i, p = T.arc i 0 ∨ p = T.arc i 1) : Xor (p.2.2 = 0) (p.2.2 = T.height) := by
  have hh := T.height_pos
  have hz : p.2.2 = 0 ∨ p.2.2 = T.height := by
    obtain ⟨i, rfl | rfl⟩ := hp
    · exact (T.arc_zero_mem i).2.2.2
    · exact (T.arc_one_mem i).2.2.2
  rcases hz with h | h
  · exact Or.inl ⟨h, by rw [h]; exact hh.ne⟩
  · exact Or.inr ⟨h, by rw [h]; exact hh.ne'⟩

/-- The end points on one face of the box are told apart by their `x`-coordinates, so that the
end points on the bottom, and those on the top, are ordered from left to right. -/
theorem end_eq_of_fst_eq (a c : ℕ) (T : TangleB a c) (p q : ℝ × ℝ × ℝ)
    (hp : ∃ i, p = T.arc i 0 ∨ p = T.arc i 1) (hq : ∃ i, q = T.arc i 0 ∨ q = T.arc i 1)
    (hz : p.2.2 = q.2.2) (hx : p.1 = q.1) : p = q := by
  have hy : ∀ r : ℝ × ℝ × ℝ, (∃ i, r = T.arc i 0 ∨ r = T.arc i 1) → r.2.1 = 0 := by
    rintro r ⟨i, rfl | rfl⟩
    · exact (T.arc_zero_mem i).2.2.1
    · exact (T.arc_one_mem i).2.2.1
  exact Prod.ext hx (Prod.ext ((hy p hp).trans (hy q hq).symm) hz)

/-- The carrier of a tangle is compact. -/
theorem isCompact_carrier (a c : ℕ) (T : TangleB a c) : IsCompact T.carrier := by
  refine IsCompact.union (isCompact_iUnion fun i => ?_) (isCompact_iUnion fun j => ?_)
  · exact isCompact_Icc.image (T.arc_contDiff i).continuous
  · rw [← (T.circle_periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image (T.circle_contDiff j).continuous

/-- A circle component takes the same value at two parameters exactly when they differ by an
integer: it is an injective map of the circle `ℝ / ℤ`. -/
theorem circle_eq_iff (a c : ℕ) (T : TangleB a c) (j : Fin c) (s t : ℝ) :
    T.circle j s = T.circle j t ↔ ∃ k : ℤ, s - t = k := by
  have hper := T.circle_periodic j
  have hfract : ∀ u : ℝ, T.circle j (Int.fract u) = T.circle j u := by
    intro u
    have := (hper.int_mul ⌊u⌋).sub_eq u
    rwa [mul_one] at this
  constructor
  · intro e
    rw [← hfract s, ← hfract t] at e
    have h := (T.circle_injective j j _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ _
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ e).2
    refine ⟨⌊s⌋ - ⌊t⌋, ?_⟩
    have hs := Int.fract_add_floor s
    have ht := Int.fract_add_floor t
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    have hs : s = t + k * 1 := by linarith
    rw [hs]
    exact hper.int_mul k t

/-- Different arcs of a tangle are disjoint. -/
theorem disjoint_arcs (a c : ℕ) (T : TangleB a c) (i i' : Fin a) (hii : i ≠ i') :
    Disjoint (T.arc i '' Icc (0 : ℝ) 1) (T.arc i' '' Icc (0 : ℝ) 1) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  exact hii (T.arc_injective i i' t ht t' ht' e.symm).1

/-- Different circles of a tangle are disjoint. -/
theorem disjoint_circles (a c : ℕ) (T : TangleB a c) (j j' : Fin c) (hjj : j ≠ j') :
    Disjoint (range (T.circle j)) (range (T.circle j')) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, rfl⟩ ⟨t', e⟩
  obtain ⟨u, hu, hu'⟩ := (T.circle_periodic j).exists_mem_Ico₀ one_pos t
  obtain ⟨v, hv, hv'⟩ := (T.circle_periodic j').exists_mem_Ico₀ one_pos t'
  exact hjj (T.circle_injective j j' u hu v hv (by rw [← hu', ← hv', e])).1

/-- An arc and a circle of a tangle are disjoint. -/
theorem disjoint_arc_circle (a c : ℕ) (T : TangleB a c) (i : Fin a) (j : Fin c) :
    Disjoint (T.arc i '' Icc (0 : ℝ) 1) (range (T.circle j)) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht, rfl⟩ ⟨t', e⟩
  exact T.arc_ne_circle i j t ht t' e.symm

/-- The carrier depends only on the restrictions of the arcs to `[0, 1]`. -/
theorem carrier_congr (a c : ℕ) (T T' : TangleB a c)
    (harc : ∀ i, EqOn (T.arc i) (T'.arc i) (Icc (0 : ℝ) 1)) (hcirc : T.circle = T'.circle) :
    T.carrier = T'.carrier := by
  have h1 : ∀ i, T.arc i '' Icc (0 : ℝ) 1 = T'.arc i '' Icc (0 : ℝ) 1 :=
    fun i => image_congr (harc i)
  simp only [TangleB.carrier, h1, hcirc]

/-- Only the restrictions of the arcs to `[0, 1]` enter the definition: the arcs of a tangle may
be replaced by any smooth maps with the same restrictions to `[0, 1]`, and the result is a tangle
in the same box with the same carrier. -/
theorem exists_of_eqOn (a c : ℕ) (T : TangleB a c) (γ : Fin a → ℝ → ℝ × ℝ × ℝ)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (heq : ∀ i, EqOn (γ i) (T.arc i) (Icc (0 : ℝ) 1)) :
    ∃ T' : TangleB a c, T'.width = T.width ∧ T'.height = T.height ∧ T'.arc = γ ∧
      T'.circle = T.circle ∧ T'.carrier = T.carrier := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hderiv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ i) t = deriv (T.arc i) t := by
    intro i t ht
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
    have d1 : DifferentiableAt ℝ (γ i) t :=
      ((hγ i).differentiable (by simp)).differentiableAt
    have d2 : DifferentiableAt ℝ (T.arc i) t :=
      ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
    rw [← d1.derivWithin hu, ← d2.derivWithin hu]
    exact derivWithin_congr (heq i) (heq i ht)
  refine ⟨{ T with
    arc := γ
    arc_contDiff := hγ
    arc_deriv_ne_zero := fun i t ht => by
      rw [hderiv i t ht]
      exact T.arc_deriv_ne_zero i t ht
    arc_injective := fun i i' t ht t' ht' e => by
      rw [heq i ht, heq i' ht'] at e
      exact T.arc_injective i i' t ht t' ht' e
    arc_ne_circle := fun i j t ht t' => by
      rw [heq i ht]
      exact T.arc_ne_circle i j t ht t'
    arc_mem_openBox := fun i t ht => by
      rw [heq i (Ioo_subset_Icc_self ht)]
      exact T.arc_mem_openBox i t ht
    arc_zero_mem := fun i => by
      rw [heq i h0]
      exact T.arc_zero_mem i
    arc_one_mem := fun i => by
      rw [heq i h1]
      exact T.arc_one_mem i }, rfl, rfl, rfl, rfl, ?_⟩
  have h2 : ∀ i, γ i '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 := fun i => image_congr (heq i)
  simp only [TangleB.carrier, h2]

/-- The carrier does not see the orientation: running through every component backwards does
not change it. -/
theorem carrier_eq_of_reversed (a c : ℕ) (T T' : TangleB a c)
    (harc : ∀ i t, T'.arc i t = T.arc i (1 - t)) (hcirc : ∀ j t, T'.circle j t = T.circle j (-t)) :
    T'.carrier = T.carrier := by
  have h1 : ∀ i, T'.arc i '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 := by
    intro i
    have he : T'.arc i = T.arc i ∘ fun t : ℝ => 1 - t := funext (harc i)
    rw [he, image_comp, image_const_sub_Icc]
    simp
  have h2 : ∀ j, range (T'.circle j) = range (T.circle j) := by
    intro j
    have he : T'.circle j = T.circle j ∘ fun t : ℝ => -t := funext (hcirc j)
    rw [he, neg_surjective.range_comp]
  simp only [TangleB.carrier, h1, h2]

/-- Running through every component of a tangle backwards gives a tangle in the same box, with
the same carrier: the tangle with the opposite orientation. -/
theorem exists_reversed (a c : ℕ) (T : TangleB a c) :
    ∃ T' : TangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc i t = T.arc i (1 - t)) ∧ (∀ j t, T'.circle j t = T.circle j (-t)) ∧
      T'.carrier = T.carrier := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfract : ∀ j (u : ℝ), T.circle j (Int.fract u) = T.circle j u := by
    intro j u
    have := ((T.circle_periodic j).int_mul ⌊u⌋).sub_eq u
    rwa [mul_one] at this
  let T' : TangleB a c :=
    { width := T.width
      height := T.height
      width_pos := T.width_pos
      height_pos := T.height_pos
      arc := fun i t => T.arc i (1 - t)
      circle := fun j t => T.circle j (-t)
      arc_contDiff := fun i => (T.arc_contDiff i).comp (contDiff_const.sub contDiff_id)
      circle_contDiff := fun j => (T.circle_contDiff j).comp contDiff_neg
      circle_periodic := fun j t => by
        show T.circle j (-(t + 1)) = T.circle j (-t)
        rw [neg_add]
        exact (T.circle_periodic j).sub_eq (-t)
      arc_deriv_ne_zero := fun i t ht => by
        rw [deriv_comp_const_sub]
        exact neg_ne_zero.2 (T.arc_deriv_ne_zero i (1 - t) (hmem t ht))
      circle_deriv_ne_zero := fun j t => by
        rw [deriv_comp_neg]
        exact neg_ne_zero.2 (T.circle_deriv_ne_zero j (-t))
      arc_injective := fun i i' t ht t' ht' e => by
        obtain ⟨hi, h⟩ := T.arc_injective i i' (1 - t) (hmem t ht) (1 - t') (hmem t' ht') e
        exact ⟨hi, by linarith⟩
      circle_injective := fun j j' t ht t' ht' e => by
        have e' : T.circle j (Int.fract (-t)) = T.circle j' (Int.fract (-t')) := by
          rw [hfract, hfract]
          exact e
        obtain ⟨hj, h⟩ := T.circle_injective j j' _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ e'
        refine ⟨hj, ?_⟩
        have h1 := Int.fract_add_floor (-t)
        have h2 := Int.fract_add_floor (-t')
        have h3 : t - t' = ((⌊-t'⌋ - ⌊-t⌋ : ℤ) : ℝ) := by
          push_cast
          linarith
        have h4 : |((⌊-t'⌋ - ⌊-t⌋ : ℤ) : ℝ)| < 1 := by
          rw [← h3, abs_lt]
          exact ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
        have h5 : (⌊-t'⌋ - ⌊-t⌋ : ℤ) = 0 := by
          have : |(⌊-t'⌋ - ⌊-t⌋ : ℤ)| < 1 := by exact_mod_cast h4
          exact Int.abs_lt_one_iff.1 this
        rw [h5] at h3
        simpa [sub_eq_zero] using h3
      arc_ne_circle := fun i j t ht t' => T.arc_ne_circle i j (1 - t) (hmem t ht) (-t')
      arc_mem_openBox := fun i t ht =>
        T.arc_mem_openBox i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      circle_mem_openBox := fun j t => T.circle_mem_openBox j (-t)
      arc_zero_mem := fun i => by
        show T.arc i (1 - 0) ∈ _
        rw [sub_zero]
        exact T.arc_one_mem i
      arc_one_mem := fun i => by
        show T.arc i (1 - 1) ∈ _
        rw [sub_self]
        exact T.arc_zero_mem i }
  exact ⟨T', rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    carrier_eq_of_reversed a c T T' (fun _ _ => rfl) (fun _ _ => rfl)⟩

/-- An orientation-preserving change of parameter on every component of a tangle gives a tangle
in the same box, with the same carrier: the arcs are composed with increasing maps of `[0, 1]`
onto itself, and the circles with increasing maps of `ℝ` that commute with `t ↦ t + 1`. -/
theorem exists_reparametrised (a c : ℕ) (T : TangleB a c) (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ0 : ∀ i, φ i 0 = 0) (hφ1 : ∀ i, φ i 1 = 1)
    (hφ' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (φ i) t)
    (hψ : ∀ j, ContDiff ℝ ∞ (ψ j)) (hψ1 : ∀ j t, ψ j (t + 1) = ψ j t + 1)
    (hψ' : ∀ j t, 0 < deriv (ψ j) t) :
    ∃ T' : TangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc i t = T.arc i (φ i t)) ∧ (∀ j t, T'.circle j t = T.circle j (ψ j t)) ∧
      T'.carrier = T.carrier := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφd : ∀ i t, DifferentiableAt ℝ (φ i) t := fun i t =>
    ((hφ i).differentiable (by simp)).differentiableAt
  have hψd : ∀ j t, DifferentiableAt ℝ (ψ j) t := fun j t =>
    ((hψ j).differentiable (by simp)).differentiableAt
  have harcd : ∀ i t, DifferentiableAt ℝ (T.arc i) t := fun i t =>
    ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
  have hcircd : ∀ j t, DifferentiableAt ℝ (T.circle j) t := fun j t =>
    ((T.circle_contDiff j).differentiable (by simp)).differentiableAt
  -- the changes of parameter of the arcs are increasing bijections of `[0, 1]`
  have hmono : ∀ i, StrictMonoOn (φ i) (Icc (0 : ℝ) 1) := fun i =>
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hφ i).continuous.continuousOn
      fun t ht => hφ' i t (interior_subset ht)
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, φ i t ∈ Icc (0 : ℝ) 1 := by
    intro i t ht
    constructor
    · rw [← hφ0 i]
      exact (hmono i).monotoneOn h0 ht ht.1
    · rw [← hφ1 i]
      exact (hmono i).monotoneOn ht h1 ht.2
  have hmem' : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, φ i t ∈ Ioo (0 : ℝ) 1 := by
    intro i t ht
    constructor
    · rw [← hφ0 i]
      exact hmono i h0 (Ioo_subset_Icc_self ht) ht.1
    · rw [← hφ1 i]
      exact hmono i (Ioo_subset_Icc_self ht) h1 ht.2
  have himage : ∀ i, φ i '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    intro i
    refine Subset.antisymm (image_subset_iff.2 (hmem i)) ?_
    have := intermediate_value_Icc zero_le_one (hφ i).continuous.continuousOn
    rwa [hφ0 i, hφ1 i] at this
  -- the changes of parameter of the circles are increasing and move `[0, 1)` by less than `1`
  have hψmono : ∀ j, StrictMono (ψ j) := fun j => strictMono_of_deriv_pos (hψ' j)
  have hfract : ∀ j (u : ℝ), T.circle j (Int.fract u) = T.circle j u := by
    intro j u
    have := ((T.circle_periodic j).int_mul ⌊u⌋).sub_eq u
    rwa [mul_one] at this
  have hlt : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, t' < t →
      (∀ k : ℤ, ψ j t - ψ j t' ≠ k) := by
    intro j t ht t' ht' htt k hk
    have hpos : 0 < ψ j t - ψ j t' := sub_pos.2 (hψmono j htt)
    have hlt1 : ψ j t - ψ j t' < 1 := by
      have : ψ j t < ψ j (t' + 1) := hψmono j (by linarith [ht.2, ht'.1])
      rw [hψ1 j t'] at this
      linarith
    rw [hk] at hpos hlt1
    have h3 : (0 : ℤ) < k := by exact_mod_cast hpos
    have h4 : k < (1 : ℤ) := by exact_mod_cast hlt1
    omega
  let T' : TangleB a c :=
    { width := T.width
      height := T.height
      width_pos := T.width_pos
      height_pos := T.height_pos
      arc := fun i t => T.arc i (φ i t)
      circle := fun j t => T.circle j (ψ j t)
      arc_contDiff := fun i => (T.arc_contDiff i).comp (hφ i)
      circle_contDiff := fun j => (T.circle_contDiff j).comp (hψ j)
      circle_periodic := fun j t => by
        show T.circle j (ψ j (t + 1)) = T.circle j (ψ j t)
        rw [hψ1 j t]
        exact T.circle_periodic j (ψ j t)
      arc_deriv_ne_zero := fun i t ht => by
        have := deriv.scomp t (harcd i (φ i t)) (hφd i t)
        rw [Function.comp_def] at this
        rw [this]
        exact smul_ne_zero (hφ' i t ht).ne' (T.arc_deriv_ne_zero i (φ i t) (hmem i t ht))
      circle_deriv_ne_zero := fun j t => by
        have := deriv.scomp t (hcircd j (ψ j t)) (hψd j t)
        rw [Function.comp_def] at this
        rw [this]
        exact smul_ne_zero (hψ' j t).ne' (T.circle_deriv_ne_zero j (ψ j t))
      arc_injective := fun i i' t ht t' ht' e => by
        obtain ⟨hi, h⟩ := T.arc_injective i i' (φ i t) (hmem i t ht) (φ i' t') (hmem i' t' ht') e
        subst hi
        exact ⟨rfl, (hmono i).injOn ht ht' h⟩
      circle_injective := fun j j' t ht t' ht' e => by
        have e' : T.circle j (Int.fract (ψ j t)) = T.circle j' (Int.fract (ψ j' t')) := by
          rw [hfract, hfract]
          exact e
        obtain ⟨hj, h⟩ := T.circle_injective j j' _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ e'
        subst hj
        refine ⟨rfl, ?_⟩
        have h2 := Int.fract_add_floor (ψ j t)
        have h3 := Int.fract_add_floor (ψ j t')
        rcases lt_trichotomy t t' with hlt' | heq | hgt
        · exact absurd (show ψ j t' - ψ j t = ((⌊ψ j t'⌋ - ⌊ψ j t⌋ : ℤ) : ℝ) by
            push_cast; linarith) (hlt j t' ht' t ht hlt' _)
        · exact heq
        · exact absurd (show ψ j t - ψ j t' = ((⌊ψ j t⌋ - ⌊ψ j t'⌋ : ℤ) : ℝ) by
            push_cast; linarith) (hlt j t ht t' ht' hgt _)
      arc_ne_circle := fun i j t ht t' => T.arc_ne_circle i j (φ i t) (hmem i t ht) (ψ j t')
      arc_mem_openBox := fun i t ht => T.arc_mem_openBox i (φ i t) (hmem' i t ht)
      circle_mem_openBox := fun j t => T.circle_mem_openBox j (ψ j t)
      arc_zero_mem := fun i => by
        show T.arc i (φ i 0) ∈ _
        rw [hφ0 i]
        exact T.arc_zero_mem i
      arc_one_mem := fun i => by
        show T.arc i (φ i 1) ∈ _
        rw [hφ1 i]
        exact T.arc_one_mem i }
  refine ⟨T', rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  have h2 : ∀ i, (fun t => T.arc i (φ i t)) '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 := by
    intro i
    have : (fun t => T.arc i (φ i t)) = T.arc i ∘ φ i := rfl
    rw [this, image_comp, himage i]
  have h3 : ∀ j, range (fun t => T.circle j (ψ j t)) = range (T.circle j) := by
    intro j
    refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact ⟨ψ j t, rfl⟩) ?_
    rintro _ ⟨u, rfl⟩
    -- `u - k` lies in `[ψ 0, ψ 1]` for a suitable integer `k`
    have hk1 : ψ j 0 ≤ u - ⌊u - ψ j 0⌋ := by linarith [Int.floor_le (u - ψ j 0)]
    have hk2 : u - ⌊u - ψ j 0⌋ ≤ ψ j 1 := by
      have := hψ1 j 0
      rw [zero_add] at this
      linarith [Int.lt_floor_add_one (u - ψ j 0)]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one (hψ j).continuous.continuousOn
      ⟨hk1, hk2⟩
    refine ⟨s, ?_⟩
    show T.circle j (ψ j s) = T.circle j u
    rw [hs]
    have := ((T.circle_periodic j).int_mul ⌊u - ψ j 0⌋).sub_eq u
    rwa [mul_one] at this
  show (⋃ i, (fun t => T.arc i (φ i t)) '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (fun t => T.circle j (ψ j t))
    = T.carrier
  simp only [TangleB.carrier, h2, h3]

/-- Two tangles of the same height side by side: the first tangle, and the second translated to
the right by the width of the first, together form a tangle in the box whose width is the sum of
the two widths, and its carrier is the union of the two pieces. -/
theorem exists_side_by_side (a₁ c₁ a₂ c₂ : ℕ) (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : T₁.height = T₂.height) :
    ∃ T : TangleB (a₁ + a₂) (c₁ + c₂), T.width = T₁.width + T₂.width ∧ T.height = T₁.height ∧
      (∀ i, T.arc (Fin.castAdd a₂ i) = T₁.arc i) ∧
      (∀ i t, T.arc (Fin.natAdd a₁ i) t = T₂.arc i t + (T₁.width, 0, 0)) ∧
      (∀ j, T.circle (Fin.castAdd c₂ j) = T₁.circle j) ∧
      (∀ j t, T.circle (Fin.natAdd c₁ j) t = T₂.circle j t + (T₁.width, 0, 0)) ∧
      T.carrier = T₁.carrier ∪ (fun p : ℝ × ℝ × ℝ => p + (T₁.width, 0, 0)) '' T₂.carrier := by
  have hw₁ := T₁.width_pos
  have hw₂ := T₂.width_pos
  -- the first coordinate of a point of a tangle lies strictly between `0` and the width
  have hx : ∀ {a c : ℕ} (T : TangleB a c) (i : Fin a), ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (T.arc i t).1 ∧ (T.arc i t).1 < T.width := by
    intro a c T i t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      exact ⟨(T.arc_zero_mem i).1, (T.arc_zero_mem i).2.1⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      exact ⟨(T.arc_one_mem i).1, (T.arc_one_mem i).2.1⟩
    exact ⟨(T.arc_mem_openBox i t ⟨h0, h1⟩).1, (T.arc_mem_openBox i t ⟨h0, h1⟩).2.1⟩
  have hxc : ∀ {a c : ℕ} (T : TangleB a c) (j : Fin c) (t : ℝ),
      0 < (T.circle j t).1 ∧ (T.circle j t).1 < T.width := fun T j t =>
    ⟨(T.circle_mem_openBox j t).1, (T.circle_mem_openBox j t).2.1⟩
  -- a point on the left of the wall `x = T₁.width` is not a translated point of the second box
  have hsep : ∀ p q : ℝ × ℝ × ℝ, p.1 < T₁.width → 0 < q.1 → p ≠ q + (T₁.width, 0, 0) := by
    intro p q hp hq e
    rw [e] at hp
    simp only [Prod.fst_add] at hp
    linarith
  let v : ℝ × ℝ × ℝ := (T₁.width, 0, 0)
  let T : TangleB (a₁ + a₂) (c₁ + c₂) :=
    { width := T₁.width + T₂.width
      height := T₁.height
      width_pos := add_pos hw₁ hw₂
      height_pos := T₁.height_pos
      arc := Fin.append T₁.arc fun i t => T₂.arc i t + v
      circle := Fin.append T₁.circle fun j t => T₂.circle j t + v
      arc_contDiff := fun i => by
        induction i using Fin.addCases with
        | left i => simpa using T₁.arc_contDiff i
        | right i => simpa using (T₂.arc_contDiff i).add contDiff_const
      circle_contDiff := fun j => by
        induction j using Fin.addCases with
        | left j => simpa using T₁.circle_contDiff j
        | right j => simpa using (T₂.circle_contDiff j).add contDiff_const
      circle_periodic := fun j => by
        induction j using Fin.addCases with
        | left j => simpa using T₁.circle_periodic j
        | right j =>
          intro t
          simp [T₂.circle_periodic j t]
      arc_deriv_ne_zero := fun i t ht => by
        induction i using Fin.addCases with
        | left i => simpa using T₁.arc_deriv_ne_zero i t ht
        | right i =>
          simp only [Fin.append_right]
          rw [deriv_add_const]
          exact T₂.arc_deriv_ne_zero i t ht
      circle_deriv_ne_zero := fun j t => by
        induction j using Fin.addCases with
        | left j => simpa using T₁.circle_deriv_ne_zero j t
        | right j =>
          simp only [Fin.append_right]
          rw [deriv_add_const]
          exact T₂.circle_deriv_ne_zero j t
      arc_injective := fun i i' t ht t' ht' e => by
        induction i using Fin.addCases with
        | left i =>
          induction i' using Fin.addCases with
          | left i' =>
            simp only [Fin.append_left] at e
            obtain ⟨h1, h2⟩ := T₁.arc_injective i i' t ht t' ht' e
            exact ⟨by rw [h1], h2⟩
          | right i' =>
            simp only [Fin.append_left, Fin.append_right] at e
            exact absurd e (hsep _ _ (hx T₁ i t ht).2 (hx T₂ i' t' ht').1)
        | right i =>
          induction i' using Fin.addCases with
          | left i' =>
            simp only [Fin.append_left, Fin.append_right] at e
            exact absurd e.symm (hsep _ _ (hx T₁ i' t' ht').2 (hx T₂ i t ht).1)
          | right i' =>
            simp only [Fin.append_right] at e
            obtain ⟨h1, h2⟩ := T₂.arc_injective i i' t ht t' ht' (add_right_cancel e)
            exact ⟨by rw [h1], h2⟩
      circle_injective := fun j j' t ht t' ht' e => by
        induction j using Fin.addCases with
        | left j =>
          induction j' using Fin.addCases with
          | left j' =>
            simp only [Fin.append_left] at e
            obtain ⟨h1, h2⟩ := T₁.circle_injective j j' t ht t' ht' e
            exact ⟨by rw [h1], h2⟩
          | right j' =>
            simp only [Fin.append_left, Fin.append_right] at e
            exact absurd e (hsep _ _ (hxc T₁ j t).2 (hxc T₂ j' t').1)
        | right j =>
          induction j' using Fin.addCases with
          | left j' =>
            simp only [Fin.append_left, Fin.append_right] at e
            exact absurd e.symm (hsep _ _ (hxc T₁ j' t').2 (hxc T₂ j t).1)
          | right j' =>
            simp only [Fin.append_right] at e
            obtain ⟨h1, h2⟩ := T₂.circle_injective j j' t ht t' ht' (add_right_cancel e)
            exact ⟨by rw [h1], h2⟩
      arc_ne_circle := fun i j t ht t' e => by
        induction i using Fin.addCases with
        | left i =>
          induction j using Fin.addCases with
          | left j =>
            simp only [Fin.append_left] at e
            exact T₁.arc_ne_circle i j t ht t' e
          | right j =>
            simp only [Fin.append_left, Fin.append_right] at e
            exact absurd e (hsep _ _ (hx T₁ i t ht).2 (hxc T₂ j t').1)
        | right i =>
          induction j using Fin.addCases with
          | left j =>
            simp only [Fin.append_left, Fin.append_right] at e
            exact absurd e.symm (hsep _ _ (hxc T₁ j t').2 (hx T₂ i t ht).1)
          | right j =>
            simp only [Fin.append_right] at e
            exact T₂.arc_ne_circle i j t ht t' (add_right_cancel e)
      arc_mem_openBox := fun i t ht => by
        induction i using Fin.addCases with
        | left i =>
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T₁.arc_mem_openBox i t ht
          simp only [Fin.append_left]
          exact ⟨h1, by linarith, h3, h4, h5, h6⟩
        | right i =>
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T₂.arc_mem_openBox i t ht
          simp only [Fin.append_right]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [v, Prod.fst_add, Prod.snd_add, add_zero] <;> linarith
      circle_mem_openBox := fun j t => by
        induction j using Fin.addCases with
        | left j =>
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T₁.circle_mem_openBox j t
          simp only [Fin.append_left]
          exact ⟨h1, by linarith, h3, h4, h5, h6⟩
        | right j =>
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := T₂.circle_mem_openBox j t
          simp only [Fin.append_right]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp only [v, Prod.fst_add, Prod.snd_add, add_zero] <;> linarith
      arc_zero_mem := fun i => by
        induction i using Fin.addCases with
        | left i =>
          obtain ⟨h1, h2, h3, h4⟩ := T₁.arc_zero_mem i
          simp only [Fin.append_left]
          exact ⟨h1, by linarith, h3, h4⟩
        | right i =>
          obtain ⟨h1, h2, h3, h4⟩ := T₂.arc_zero_mem i
          simp only [Fin.append_right]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [v, Prod.fst_add, Prod.snd_add, add_zero]
          · linarith
          · linarith
          · exact h3
          · rw [h]
            exact h4
      arc_one_mem := fun i => by
        induction i using Fin.addCases with
        | left i =>
          obtain ⟨h1, h2, h3, h4⟩ := T₁.arc_one_mem i
          simp only [Fin.append_left]
          exact ⟨h1, by linarith, h3, h4⟩
        | right i =>
          obtain ⟨h1, h2, h3, h4⟩ := T₂.arc_one_mem i
          simp only [Fin.append_right]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [v, Prod.fst_add, Prod.snd_add, add_zero]
          · linarith
          · linarith
          · exact h3
          · rw [h]
            exact h4 }
  have hA1 : ∀ i, T.arc (Fin.castAdd a₂ i) = T₁.arc i := fun i => by
    show Fin.append T₁.arc (fun i t => T₂.arc i t + v) (Fin.castAdd a₂ i) = _
    rw [Fin.append_left]
  have hA2 : ∀ i t, T.arc (Fin.natAdd a₁ i) t = T₂.arc i t + v := fun i t => by
    show Fin.append T₁.arc (fun i t => T₂.arc i t + v) (Fin.natAdd a₁ i) t = _
    rw [Fin.append_right]
  have hC1 : ∀ j, T.circle (Fin.castAdd c₂ j) = T₁.circle j := fun j => by
    show Fin.append T₁.circle (fun j t => T₂.circle j t + v) (Fin.castAdd c₂ j) = _
    rw [Fin.append_left]
  have hC2 : ∀ j t, T.circle (Fin.natAdd c₁ j) t = T₂.circle j t + v := fun j t => by
    show Fin.append T₁.circle (fun j t => T₂.circle j t + v) (Fin.natAdd c₁ j) t = _
    rw [Fin.append_right]
  refine ⟨T, rfl, rfl, hA1, hA2, hC1, hC2, ?_⟩
  ext p
  simp only [TangleB.carrier, mem_union, mem_iUnion, mem_image, mem_range]
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · induction i using Fin.addCases with
      | left i => exact Or.inl (Or.inl ⟨i, t, ht, by rw [hA1]⟩)
      | right i => exact Or.inr ⟨T₂.arc i t, Or.inl ⟨i, t, ht, rfl⟩, (hA2 i t).symm⟩
    · induction j using Fin.addCases with
      | left j => exact Or.inl (Or.inr ⟨j, t, by rw [hC1]⟩)
      | right j => exact Or.inr ⟨T₂.circle j t, Or.inr ⟨j, t, rfl⟩, (hC2 j t).symm⟩
  · rintro ((⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩) | ⟨q, (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩), rfl⟩)
    · exact Or.inl ⟨Fin.castAdd a₂ i, t, ht, by rw [hA1]⟩
    · exact Or.inr ⟨Fin.castAdd c₂ j, t, by rw [hC1]⟩
    · exact Or.inl ⟨Fin.natAdd a₁ i, t, ht, hA2 i t⟩
    · exact Or.inr ⟨Fin.natAdd c₁ j, t, hC2 j t⟩

/-! ### Tangles without arcs are links in the open box -/

/-- The closed components of a tangle form a link of `Canon.Knot.Basic`, `TangleB.circleLink`: its
`j`-th component is the `j`-th closed curve of the tangle, run with period `2π` instead of
period `1`. -/
theorem circleLink_eq {a c : ℕ} (T : TangleB a c) (j : Fin c) (t : ℝ) :
    T.circleLink j t = T.circle j (t / (2 * Real.pi)) :=
  rfl

open scoped Manifold in
/-- The closed components of every tangle are a link of `Canon.Knot.Basic`, run with period `1`
instead of `2π`. In particular they are smooth and immersed at every point, the point `t = 0`
included. -/
theorem exists_link_eq_circle (a c : ℕ) (T : TangleB a c) :
    ∃ L : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c, ∀ j t, L j (2 * Real.pi * t) = T.circle j t :=
  ⟨T.circleLink, fun j t => by
    rw [circleLink_eq]
    congr 1
    field_simp⟩

open scoped Manifold in
/-- **Tangles without arcs are the links in the open box.** Every link `L` with `c` components
that lies in the open box of width `w` and height `h` is, up to the period of the
parametrisation, exactly one tangle without arcs in that box: its `j`-th closed curve is
`t ↦ L j (2π t)`. So the notion of a tangle, restricted to tangles without arcs, gives back the
links of `Canon.Knot.Basic`. -/
theorem existsUnique_tangle_circle_eq_link {c : ℕ} {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (L : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c) (hL : ∀ j t, L j t ∈ openBox w h) :
    ∃! T : TangleB 0 c, T.width = w ∧ T.height = h ∧
      ∀ j t, T.circle j t = L j (2 * Real.pi * t) := by
  refine ⟨ofLink w h hw hh L hL, ⟨rfl, rfl, fun _ _ => rfl⟩, ?_⟩
  rintro T ⟨hw', hh', hc⟩
  exact ext_of hw' hh' (fun i => i.elim0) hc

open scoped Manifold in
/-- A link that leaves the open box is not a tangle without arcs in that box. -/
theorem not_exists_tangle_circle_eq_link {c : ℕ} {w h : ℝ}
    (L : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c) {j : Fin c} {t : ℝ}
    (hL : L j t ∉ openBox w h) :
    ¬ ∃ T : TangleB 0 c, T.width = w ∧ T.height = h ∧
      ∀ j t, T.circle j t = L j (2 * Real.pi * t) := by
  rintro ⟨T, rfl, rfl, hc⟩
  have h1 := T.circle_mem_openBox j (t / (2 * Real.pi))
  rw [hc, show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp] at h1
  exact hL h1

open scoped Manifold in
/-- A tangle without arcs and the link that it is have the same image. -/
theorem carrier_eq_link_carrier {c : ℕ} (T : TangleB 0 c)
    (L : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) c)
    (hc : ∀ j t, T.circle j t = L j (2 * Real.pi * t)) : T.carrier = L.carrier := by
  have hL : T.circleLink = L := by
    apply Knot.Link.ext
    intro j t
    rw [circleLink_eq, hc]
    congr 1
    field_simp
  rw [← hL, T.carrier_circleLink_of_no_arcs]

/-! ### Tangles with a list of their end points -/

/-- **A tangle with a skeleton is a tangle in a box.** For every tangle `L` with a skeleton
(`Canon.Topology.Knot.Tangle.Basic`), which lists its end points from left to right and
runs its circles by angle, there is exactly one tangle in the same box with the same arcs and
circles, where the circles are run with period `1`. -/
theorem existsUnique_eq_tangle {X : TangleSkeleton} (L : Tangle X) :
    ∃! T : TangleB X.arcs X.circles, T.width = L.width ∧ T.height = L.height ∧
      (∀ i t, T.arc i t = (L.arc i t 0, L.arc i t 1, L.arc i t 2)) ∧
      ∀ j t, T.circle j t = (L.circ j (Circle.exp (2 * Real.pi * t)) 0,
        L.circ j (Circle.exp (2 * Real.pi * t)) 1, L.circ j (Circle.exp (2 * Real.pi * t)) 2) :=
  ⟨L.toTangleB, ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ h => ext_of h.1 h.2.1 h.2.2.1 h.2.2.2⟩

/-- The carrier of that tangle is the set of points that `L` covers. -/
theorem carrier_eq_tangle_image {X : TangleSkeleton} (L : Tangle X)
    (T : TangleB X.arcs X.circles) (ha : ∀ i t, T.arc i t = (L.arc i t 0, L.arc i t 1, L.arc i t 2))
    (hc : ∀ j t, T.circle j t = (L.circ j (Circle.exp (2 * Real.pi * t)) 0,
      L.circ j (Circle.exp (2 * Real.pi * t)) 1, L.circ j (Circle.exp (2 * Real.pi * t)) 2)) :
    T.carrier = (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1, p 2)) '' L.image :=
  (carrier_congr _ _ T L.toTangleB (fun i t _ => ha i t) (funext fun j => funext (hc j))).trans
    (ComplementaryLemmas.SkeletonTangle.carrier_toTangleB L)

/-- **Every tangle in a box arises in this way**: its end points can be listed, which gives a
tangle with a skeleton that has the same box, arcs and circles. -/
theorem exists_tangle_eq {a c : ℕ} (T : TangleB a c) :
    ∃ (X : TangleSkeleton) (L : Tangle X) (ha : X.arcs = a) (hc : X.circles = c),
      L.width = T.width ∧ L.height = T.height ∧
      (∀ i t, (L.arc i t 0, L.arc i t 1, L.arc i t 2) = T.arc (i.cast ha) t) ∧
      ∀ j t, (L.circ j (Circle.exp (2 * Real.pi * t)) 0,
        L.circ j (Circle.exp (2 * Real.pi * t)) 1, L.circ j (Circle.exp (2 * Real.pi * t)) 2) =
          T.circle (j.cast hc) t :=
  ⟨_, T.toSkeletonTangle, rfl, rfl, rfl, rfl, fun i t => T.toTangleB_toSkeletonTangle_arc i t,
    fun j t => T.toTangleB_toSkeletonTangle_circle j t⟩

end TangleB.BasicSanity
