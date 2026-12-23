/-
The arcs between the marked points of the disc with four marked points.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Skein.Muller.Witnesses.MarkedDisc
import Canon.Surface.IdealTriangulation.Vertex
import Canon.Surface.IdealTriangulation.Witnesses.DiscSquare

/-!
# The five arcs of the triangulated disc with four marked points

The closed disc with the four marked points `(0, -1)`, `(1, 0)`, `(0, 1)`, `(-1, 0)` on its
boundary circle is cut into two ideal triangles by `Surface.MarkedSquare.triangulation`.  Its
edges `1, 2, 3, 4` are the arcs of the boundary circle between consecutive marked points, and its
edge `0` is the vertical diameter.  Pushed into a face, an arc of the circle becomes the chord
between its ends, and the diameter becomes the curve `t ↦ (t (1 - t), 1 - 2 t)`.  The vertical
band over each of these five curves is a tangle of the marked disc.  This file constructs the
five bands and reads the curves in the triangles, which is what the class of an edge in the
skein algebra of a marked surface asks for.

## Main definitions and statements

* `Skein.MarkedSquare.arc e`: the curve of the closed disc along the edge `e`, from the start of
  the side `edgeSide e` of the face `edgeFace e` to its end.
* `Skein.MarkedSquare.isTangleParam_arc`, `Skein.MarkedSquare.arcTangleOpens`: the vertical band
  over the curve is a boundary tangle with its two ends over marked points.
* `Skein.MarkedSquare.lift e`: the curve read in the ideal triangle of its face; `lift_pos`,
  `injOn_lift`, `tendsto_lift_zero`, `tendsto_lift_one`, `verticalBand_arc_fst`: it runs through
  the interior of the triangle from one vertex of the side to the next, under the band.
* `Skein.MarkedSquare.not_transGen_cornerGlued`: the two ends of every edge are at different
  marked points.
* `Skein.MarkedSquare.flipArc`, `isTangleParam_flipArc`, `flipArcTangleOpens`, `flipLift`,
  `not_transGen_cornerGlued_flip`: the same for the disc cut by the horizontal diameter,
  `Surface.MarkedSquare.flipTriangulation`.  The four boundary edges keep their chords
  (`flipArcTangleOpens_of_ne_zero`), and the new diameter has the curve
  `t ↦ (2 t - 1, t (1 - t))`.
-/

open scoped Manifold ContDiff Topology
open Manifold Set

noncomputable section

namespace Skein

namespace MarkedSquare

open Surface Surface.MarkedSquare Surface.IdealTriangulation
open Surface.MarkedDisc (norm_sq_eq basePoint disc_ext)
open Skein.MarkedDisc (clamp clamp_mem clamp_of_mem)

/-! ### The five curves of the plane -/

/-- The face into which the arc along the edge `e` is pushed. -/
def edgeFace : Fin 5 → Fin 2 := ![0, 0, 0, 1, 1]

/-- The side of the face `edgeFace e` that lies on the edge `e`. -/
def edgeSide : Fin 5 → Fin 3 := ![2, 0, 1, 1, 2]

/-- The edge `e` is the side `edgeSide e` of the face `edgeFace e`. -/
theorem side_edgeFace (e : Fin 5) : triangulation.side (edgeFace e) (edgeSide e) = e := by
  rw [triangulation_side]
  revert e
  decide

/-- The constant coefficients of the five curves: their starting points. -/
def coeff0 : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 1], !₂[0, -1], !₂[1, 0], !₂[0, 1], !₂[-1, 0]]

/-- The linear coefficients of the five curves. -/
def coeff1 : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, -2], !₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]]

/-- The quadratic coefficients of the five curves: only the curve along the diagonal bends. -/
def coeff2 : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[-1, 0], !₂[0, 0], !₂[0, 0], !₂[0, 0], !₂[0, 0]]

/-- The curve of the plane with the quadratic parametrisation `c₀ + t c₁ + t ^ 2 c₂`. -/
def quadCurve (c₀ c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c₀ + t • c₁ + t ^ 2 • c₂

/-- The coordinates of a point of a quadratic curve. -/
theorem quadCurve_apply (c₀ c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    quadCurve c₀ c₁ c₂ t i = c₀ i + t * c₁ i + t ^ 2 * c₂ i := by
  simp [quadCurve]

/-- A quadratic curve is smooth. -/
theorem contDiff_quadCurve (c₀ c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (quadCurve c₀ c₁ c₂) :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    ((contDiff_id.pow 2).smul contDiff_const)

/-- The velocity of a quadratic curve. -/
theorem hasDerivAt_quadCurve (c₀ c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (quadCurve c₀ c₁ c₂) (c₁ + (2 * t) • c₂) t := by
  have h1 : HasDerivAt (fun s : ℝ => s • c₁) ((1 : ℝ) • c₁) t := (hasDerivAt_id t).smul_const c₁
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 • c₂) ((2 * t ^ (2 - 1) * 1) • c₂) t :=
    ((hasDerivAt_id t).pow 2).smul_const c₂
  have h := (h1.const_add c₀).add h2
  have h3 : c₁ + (2 * t) • c₂ = (1 : ℝ) • c₁ + (2 * t ^ (2 - 1) * 1) • c₂ := by
    rw [one_smul]
    norm_num
  rw [h3]
  exact h

/-- The velocity of a quadratic curve which is affine with nonzero slope in one coordinate is
not zero. -/
theorem quadCurve_velocity_ne_zero {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    (h1 : c₁ i ≠ 0) (h2 : c₂ i = 0) (t : ℝ) : c₁ + (2 * t) • c₂ ≠ 0 := by
  intro h
  have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w i) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2, mul_zero, add_zero,
    PiLp.zero_apply] at h3
  exact h1 h3

/-- A quadratic curve which is affine with nonzero slope in one coordinate does not cross
itself. -/
theorem quadCurve_injective (c₀ : EuclideanSpace ℝ (Fin 2)) {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    {i : Fin 2} (h1 : c₁ i ≠ 0) (h2 : c₂ i = 0) : Function.Injective (quadCurve c₀ c₁ c₂) := by
  intro t t' h
  have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w i) h
  simp only [quadCurve_apply, h2, mul_zero, add_zero] at h3
  have h4 : (t - t') * c₁ i = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · linarith
  · exact absurd h5 h1

/-- The curve of the plane along the edge `e`: the curve `t ↦ (t (1 - t), 1 - 2 t)` next to the
vertical diameter for `e = 0`, and the chords from `(0, -1)` to `(1, 0)`, from `(1, 0)` to
`(0, 1)`, from `(0, 1)` to `(-1, 0)` and from `(-1, 0)` to `(0, -1)` for `e = 1, 2, 3, 4`. -/
def curve (e : Fin 5) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  quadCurve (coeff0 e) (coeff1 e) (coeff2 e)

/-- The coordinates of a point of a curve. -/
theorem curve_apply (e : Fin 5) (t : ℝ) (i : Fin 2) :
    curve e t i = coeff0 e i + t * coeff1 e i + t ^ 2 * coeff2 e i :=
  quadCurve_apply _ _ _ t i

/-- The factor by which the square of the norm along a curve falls below one. -/
def gap (e : Fin 5) (t : ℝ) : ℝ := ![4 - t * (1 - t), 2, 2, 2, 2] e

/-- The factor `gap` is positive on `[0, 1]`. -/
theorem gap_pos (e : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < gap e t := by
  have h : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
  fin_cases e <;> simp [gap]
  linarith

/-- The square of the norm of a point of a curve. -/
theorem norm_curve_sq (e : Fin 5) (t : ℝ) : ‖curve e t‖ ^ 2 = 1 - t * (1 - t) * gap e t := by
  rw [norm_sq_eq, curve_apply, curve_apply]
  fin_cases e <;> simp [coeff0, coeff1, coeff2, gap] <;> ring

/-- The curves are smooth. -/
theorem contDiff_curve (e : Fin 5) : ContDiff ℝ ∞ (curve e) :=
  contDiff_quadCurve _ _ _

/-- The velocity of a curve. -/
theorem hasDerivAt_curve (e : Fin 5) (t : ℝ) :
    HasDerivAt (curve e) (coeff1 e + (2 * t) • coeff2 e) t :=
  hasDerivAt_quadCurve _ _ _ t

/-- The second coordinate of the velocity of a curve is not zero. -/
theorem coeff1_one_ne_zero (e : Fin 5) : coeff1 e 1 ≠ 0 := by
  fin_cases e <;> simp [coeff1]

/-- The curves do not bend in the second coordinate. -/
theorem coeff2_one (e : Fin 5) : coeff2 e 1 = 0 := by
  fin_cases e <;> simp [coeff2]

/-- The velocity of a curve is not zero. -/
theorem velocity_ne_zero (e : Fin 5) (t : ℝ) : coeff1 e + (2 * t) • coeff2 e ≠ 0 :=
  quadCurve_velocity_ne_zero (coeff1_one_ne_zero e) (coeff2_one e) t

/-- A curve does not cross itself. -/
theorem curve_injective (e : Fin 5) : Function.Injective (curve e) :=
  quadCurve_injective _ (coeff1_one_ne_zero e) (coeff2_one e)

/-- A point of the plane whose squared norm falls below one by a nonnegative amount lies in the
closed disc. -/
theorem norm_le_one_of_sq_eq {w : EuclideanSpace ℝ (Fin 2)} {t g : ℝ}
    (hn : ‖w‖ ^ 2 = 1 - t * (1 - t) * g) (hg : 0 < g) (ht : t ∈ Icc (0 : ℝ) 1) : ‖w‖ ≤ 1 := by
  have h0 := norm_nonneg w
  have h1 : 0 ≤ t * (1 - t) * g := mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) hg.le
  nlinarith

/-- The points of a curve at the parameters of `[0, 1]` lie in the closed disc. -/
theorem norm_curve_le {e : Fin 5} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖curve e t‖ ≤ 1 :=
  norm_le_one_of_sq_eq (norm_curve_sq e t) (gap_pos e ht) ht

/-! ### Arcs of the closed disc along curves of the plane -/

/-- The arc of the closed disc along a curve of the plane which stays in the closed disc for the
parameters of `[0, 1]`; the arc is constant before `0` and after `1`. -/
def discArc (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1) (t : ℝ) :
    ClosedBall 2 :=
  ClosedBall.mk (γ (clamp t)) (hγ _ (clamp_mem t))

section DiscArc

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1)

/-- The point of the plane under a point of the arc along a curve. -/
theorem discArc_val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (discArc γ hγ t).val = γ t := by
  rw [discArc, ClosedBall.val_mk, clamp_of_mem ht]

/-- The arc along a continuous curve is continuous. -/
theorem continuous_discArc (hc : Continuous γ) : Continuous (discArc γ hγ) := by
  have h : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  exact Continuous.subtype_mk (hc.comp h) _

/-- The arc along a smooth curve is smooth on `[0, 1]`. -/
theorem contMDiffOn_discArc (hc : ContDiff ℝ ∞ γ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (discArc γ hγ) (Icc 0 1) := by
  refine ClosedBall.contMDiffOn_of_val ?_
  exact hc.contMDiff.contMDiffOn.congr fun t ht => discArc_val hγ ht

/-- The arc along a smooth curve has nonzero velocity where the curve has. -/
theorem mfderivWithin_discArc_ne_zero (hc : ContDiff ℝ ∞ γ) {w : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (hd : HasDerivAt γ w t) (hw : w ≠ 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (discArc γ hγ) (Icc 0 1) t ≠ 0 := by
  intro h0
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ClosedBall.val
      (discArc γ hγ t) :=
    (ClosedBall.contMDiff_val (discArc γ hγ t)).mdifferentiableAt (by simp)
  have harc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (discArc γ hγ) (Icc 0 1) t :=
    (contMDiffOn_discArc hγ hc t ht).mdifferentiableWithinAt (by simp)
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hud
  have hchain := mfderiv_comp_mfderivWithin t hval harc huniq
  rw [h0, ContinuousLinearMap.comp_zero] at hchain
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ClosedBall.val ∘ discArc γ hγ)
      (Icc 0 1) t = fderiv ℝ γ t := by
    rw [mfderivWithin_eq_fderivWithin, ← hd.differentiableAt.fderivWithin hud]
    exact fderivWithin_congr (fun s hs => discArc_val hγ hs) (discArc_val hγ ht)
  rw [h1, hd.hasFDerivAt.fderiv] at hchain
  have h2 : (1 : ℝ) • w = 0 := DFunLike.congr_fun hchain (1 : ℝ)
  rw [one_smul] at h2
  exact hw h2

/-- The arc along a curve which does not cross itself does not cross itself. -/
theorem injOn_discArc (hinj : Function.Injective γ) : InjOn (discArc γ hγ) (Icc 0 1) := by
  intro t ht t' ht' h
  apply hinj
  rw [← discArc_val hγ ht, ← discArc_val hγ ht', h]

/-- The arc along a curve whose squared norm falls below one by a positive multiple of
`t (1 - t)` meets the boundary circle exactly at its two ends. -/
theorem discArc_mem_boundary_iff {t g : ℝ} (hn : ‖γ t‖ ^ 2 = 1 - t * (1 - t) * g) (hg : 0 < g)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    discArc γ hγ t ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔ t = 0 ∨ t = 1 := by
  rw [ClosedBall.boundary_eq]
  change ‖(discArc γ hγ t).val‖ = 1 ↔ _
  rw [discArc_val hγ ht]
  have h0 := norm_nonneg (γ t)
  constructor
  · intro h1
    rw [h1] at hn
    have h2 : t * (1 - t) * g = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (by linarith)
    · exact absurd h3 hg.ne'
  · rintro (rfl | rfl)
    · have : ‖γ 0‖ ^ 2 = 1 := by rw [hn]; ring
      nlinarith
    · have : ‖γ 1‖ ^ 2 = 1 := by rw [hn]; ring
      nlinarith

/-- The points other than its two ends of the arc along a curve whose squared norm falls below
one by a positive multiple of `t (1 - t)` lie in the open disc. -/
theorem norm_discArc_lt {t g : ℝ} (hn : ‖γ t‖ ^ 2 = 1 - t * (1 - t) * g) (hg : 0 < g)
    (ht : t ∈ Ioo (0 : ℝ) 1) : ‖(discArc γ hγ t).val‖ < 1 := by
  rw [discArc_val hγ ⟨ht.1.le, ht.2.le⟩]
  have h0 := norm_nonneg (γ t)
  have h1 : 0 < t * (1 - t) * g := mul_pos (mul_pos ht.1 (by linarith [ht.2])) hg
  nlinarith

end DiscArc

/-! ### The arcs of the disc along the edges -/

/-- The arc of the closed disc along the edge `e`: the curve `curve e`, for the parameters of
`[0, 1]`. -/
def arc (e : Fin 5) : ℝ → ClosedBall 2 :=
  discArc (curve e) fun _ ht => norm_curve_le ht

/-- The point of the plane under a point of an arc. -/
theorem arc_val (e : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (arc e t).val = curve e t :=
  discArc_val _ ht

/-- The arcs are continuous. -/
theorem continuous_arc (e : Fin 5) : Continuous (arc e) :=
  continuous_discArc _ (contDiff_curve e).continuous

/-- The arcs are smooth on `[0, 1]`. -/
theorem contMDiffOn_arc (e : Fin 5) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arc e) (Icc 0 1) :=
  contMDiffOn_discArc _ (contDiff_curve e)

/-- The arcs have nonzero velocity on `[0, 1]`. -/
theorem mfderivWithin_arc_ne_zero (e : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arc e) (Icc 0 1) t ≠ 0 :=
  mfderivWithin_discArc_ne_zero _ (contDiff_curve e) (hasDerivAt_curve e t)
    (velocity_ne_zero e t) ht

/-- The arcs do not cross themselves. -/
theorem injOn_arc (e : Fin 5) : InjOn (arc e) (Icc 0 1) :=
  injOn_discArc _ (curve_injective e)

/-- An arc meets the boundary circle exactly at its two ends. -/
theorem arc_mem_boundary_iff (e : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arc e t ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔ t = 0 ∨ t = 1 :=
  discArc_mem_boundary_iff _ (norm_curve_sq e t) (gap_pos e ht) ht

/-- The points of an arc other than its two ends lie in the open disc. -/
theorem norm_arc_lt {e : Fin 5} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖(arc e t).val‖ < 1 :=
  norm_discArc_lt _ (norm_curve_sq e t) (gap_pos e ⟨ht.1.le, ht.2.le⟩) ht

/-- The corner of the unit square at which the arc along the edge `e` starts. -/
def startCorner : Fin 5 → unitInterval × unitInterval := ![(1, 1), (0, 0), (1, 0), (1, 1), (0, 1)]

/-- The corner of the unit square at which the arc along the edge `e` ends. -/
def endCorner : Fin 5 → unitInterval × unitInterval := ![(0, 0), (1, 0), (1, 1), (0, 1), (0, 0)]

/-- The start and the end of an arc are corners of the unit square. -/
theorem corner_mem (e : Fin 5) : startCorner e ∈ squareCorners ∧ endCorner e ∈ squareCorners := by
  fin_cases e <;> simp [startCorner, endCorner, squareCorners]

/-- The start of an arc is the image of a corner of the unit square. -/
theorem toDisc_startCorner (e : Fin 5) : toDisc (startCorner e) = arc e 0 := by
  refine ClosedBall.ext ?_
  rw [arc_val e ⟨le_rfl, zero_le_one⟩]
  ext i
  rw [curve_apply]
  fin_cases e <;> fin_cases i <;>
    simp [toDisc, startCorner, sqA, sqB, DiscSquare.discX, DiscSquare.discY, DiscSquare.den,
      coeff0]

/-- The end of an arc is the image of a corner of the unit square. -/
theorem toDisc_endCorner (e : Fin 5) : toDisc (endCorner e) = arc e 1 := by
  refine ClosedBall.ext ?_
  rw [arc_val e ⟨zero_le_one, le_rfl⟩]
  ext i
  rw [curve_apply]
  fin_cases e <;> fin_cases i <;>
    simp [toDisc, endCorner, sqA, sqB, DiscSquare.discX, DiscSquare.discY, DiscSquare.den,
      coeff0, coeff1, coeff2]
  norm_num

/-- The vertical band of half-width `1` over the arc along the edge `e`, rising from the height
`0` to the height `3`, is a boundary tangle with ends over the marked points. -/
theorem isTangleParam_arc (e : Fin 5) :
    IsTangleParam (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arc e) (fun t => 3 * t) 1) := by
  rw [compl_opens]
  refine isTangleParam_verticalArc _ (contMDiffOn_arc e)
    (fun t ht => mfderivWithin_arc_ne_zero e ht) (contDiff_const.mul contDiff_id).contDiffOn
    zero_lt_one (injOn_arc e) (fun t ht => arc_mem_boundary_iff e ht)
    ?_ ?_ fun _ => ?_
  · rw [← toDisc_startCorner]
    exact (toDisc_mem_marks_iff _).2 (corner_mem e).1
  · rw [← toDisc_endCorner]
    exact (toDisc_mem_marks_iff _).2 (corner_mem e).2
  · norm_num

/-- The arc along the edge `e`, as a tangle of the marked disc. -/
def arcTangleOpens (e : Fin 5) :
    MarkedTangle (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) :=
  arcTangle (isTangleParam_arc e) () ()

/-! ### The arcs read in the triangles -/

/-- The barycentric coordinates, in the face `f`, of the point `q` of the unit square. -/
def faceCoords (f : Fin 2) (q : unitInterval × unitInterval) : Fin 3 → ℝ :=
  if f = 0 then ![1 - (q.1 : ℝ), (q.1 : ℝ) - q.2, (q.2 : ℝ)]
  else ![1 - (q.2 : ℝ), (q.1 : ℝ), (q.2 : ℝ) - q.1]

/-- The barycentric coordinates of a point of the unit square in the face `0`. -/
theorem faceCoords_zero (q : unitInterval × unitInterval) :
    faceCoords 0 q = ![1 - (q.1 : ℝ), (q.1 : ℝ) - q.2, (q.2 : ℝ)] :=
  rfl

/-- The barycentric coordinates of a point of the unit square in the face `1`. -/
theorem faceCoords_one (q : unitInterval × unitInterval) :
    faceCoords 1 q = ![1 - (q.2 : ℝ), (q.1 : ℝ), (q.2 : ℝ) - q.1] :=
  rfl

/-- The barycentric coordinates of a point of the unit square add up to one. -/
theorem faceCoords_sum (f : Fin 2) (q : unitInterval × unitInterval) :
    faceCoords f q 0 + faceCoords f q 1 + faceCoords f q 2 = 1 := by
  rcases Fin.exists_fin_two.1 ⟨f, rfl⟩ with rfl | rfl
  · rw [faceCoords_zero]
    simp
  · rw [faceCoords_one]
    simp

/-- A point with positive barycentric coordinates of sum one lies in the ideal triangle. -/
theorem mem_idealTriangle_of_pos {x : Fin 3 → ℝ} (h : ∀ i, 0 < x i)
    (hs : x 0 + x 1 + x 2 = 1) : x ∈ idealTriangle := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  refine mem_idealTriangle_iff.2 ⟨fun i => (h i).le, hs, fun i hi => ?_⟩
  fin_cases i
  · have : x 0 = 1 := hi
    linarith
  · have : x 1 = 1 := hi
    linarith
  · have : x 2 = 1 := hi
    linarith

/-- The face map of the unit square at the point with the barycentric coordinates of `q`. -/
theorem square_faceMap_faceCoords (f : Fin 2) (q : unitInterval × unitInterval)
    (hx : faceCoords f q ∈ idealTriangle) :
    (square.faceMap f ⟨faceCoords f q, hx⟩ : unitInterval × unitInterval) = q := by
  obtain ⟨h1, h2, h3, h4⟩ := square_faceMap_coords ⟨faceCoords f q, hx⟩
  rcases Fin.exists_fin_two.1 ⟨f, rfl⟩ with rfl | rfl
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [h1]
      simp [faceCoords_zero]
    · rw [h2]
      simp [faceCoords_zero]
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [h3]
      simp [faceCoords_one]
    · rw [h4]
      simp [faceCoords_one]

/-- The point of the unit square over the point of an arc at the parameter `t`. -/
def squarePoint (e : Fin 5) (t : ℝ) : unitInterval × unitInterval :=
  squareHomeomorph.symm (arc e t)

/-- The point of the unit square over a point of an arc goes to that point. -/
theorem toDisc_squarePoint (e : Fin 5) (t : ℝ) : toDisc (squarePoint e t) = arc e t :=
  squareHomeomorph.apply_symm_apply (arc e t)

/-- The point of the unit square depends continuously on the parameter of the arc. -/
theorem continuous_squarePoint (e : Fin 5) : Continuous (squarePoint e) :=
  squareHomeomorph.symm.continuous.comp (continuous_arc e)

/-- The arc along an edge of the face `0` runs through the right half of the disc, and the arc
along an edge of the face `1` through the left half. -/
theorem arc_val_zero_sign (e : Fin 5) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (edgeFace e = 0 → 0 < (arc e t).val 0) ∧ (edgeFace e = 1 → (arc e t).val 0 < 0) := by
  rw [arc_val e ⟨ht.1.le, ht.2.le⟩, curve_apply]
  have h1 := ht.1
  have h2 := ht.2
  have h3 : 0 < t * (1 - t) := mul_pos h1 (by linarith)
  fin_cases e <;> simp [edgeFace, coeff0, coeff1, coeff2] <;> nlinarith

/-- The barycentric coordinates of the point of the unit square over a point of an arc other
than its ends are positive. -/
theorem faceCoords_squarePoint_pos (e : Fin 5) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin 3) :
    0 < faceCoords (edgeFace e) (squarePoint e t) i := by
  set q := squarePoint e t with hq
  have hy : toDisc q = arc e t := toDisc_squarePoint e t
  have hN := DiscSquare.den_pos (add_sq_le q) (sub_sq_le q)
  have hs : 0 < √(DiscSquare.den (sqA q) (sqB q)) := Real.sqrt_pos.2 hN
  have hne : ¬ ((sqA q + sqB q) ^ 2 = 1 ∨ (sqA q - sqB q) ^ 2 = 1) := by
    rw [← norm_toDisc_eq_one_iff, hy]
    exact (norm_arc_lt ht).ne
  have hx : (arc e t).val 0 * √(DiscSquare.den (sqA q) (sqB q)) = sqA q := by
    rw [← hy, toDisc_val_zero, DiscSquare.discX]
    exact div_mul_cancel₀ _ hs.ne'
  have hu0 := q.1.2.1
  have hu1 := q.1.2.2
  have hv0 := q.2.2.1
  have hv1 := q.2.2.2
  have hu : (q.1 : ℝ) ≠ 0 ∧ (q.1 : ℝ) ≠ 1 := by
    constructor
    · intro h
      exact hne (Or.inl (by rw [sqA, sqB, h]; ring))
    · intro h
      exact hne (Or.inl (by rw [sqA, sqB, h]; ring))
  have hv : (q.2 : ℝ) ≠ 0 ∧ (q.2 : ℝ) ≠ 1 := by
    constructor
    · intro h
      exact hne (Or.inr (by rw [sqA, sqB, h]; ring))
    · intro h
      exact hne (Or.inr (by rw [sqA, sqB, h]; ring))
  have hu0' : 0 < (q.1 : ℝ) := lt_of_le_of_ne hu0 (Ne.symm hu.1)
  have hu1' : (q.1 : ℝ) < 1 := lt_of_le_of_ne hu1 hu.2
  have hv0' : 0 < (q.2 : ℝ) := lt_of_le_of_ne hv0 (Ne.symm hv.1)
  have hv1' : (q.2 : ℝ) < 1 := lt_of_le_of_ne hv1 hv.2
  obtain ⟨hpos, hneg⟩ := arc_val_zero_sign e ht
  rcases Fin.exists_fin_two.1 ⟨edgeFace e, rfl⟩ with hf | hf
  · have hA : 0 < sqA q := by
      rw [← hx]
      exact mul_pos (hpos hf) hs
    rw [sqA] at hA
    rw [hf, faceCoords_zero]
    fin_cases i
    · change 0 < 1 - (q.1 : ℝ)
      linarith
    · change 0 < (q.1 : ℝ) - q.2
      linarith
    · exact hv0'
  · have hA : sqA q < 0 := by
      rw [← hx]
      exact mul_neg_of_neg_of_pos (hneg hf) hs
    rw [sqA] at hA
    rw [hf, faceCoords_one]
    fin_cases i
    · change 0 < 1 - (q.2 : ℝ)
      linarith
    · exact hu0'
    · change 0 < (q.2 : ℝ) - q.1
      linarith

/-- An arc read in the ideal triangle of its face: the point of the triangle over the point of
the arc at the parameter `t`, for `0 < t < 1`. -/
def lift (e : Fin 5) (t : ℝ) : idealTriangle :=
  if h : t ∈ Ioo (0 : ℝ) 1 then
    ⟨faceCoords (edgeFace e) (squarePoint e t),
      mem_idealTriangle_of_pos (faceCoords_squarePoint_pos e h) (faceCoords_sum _ _)⟩
  else basePoint

/-- The barycentric coordinates of the lifted arc. -/
theorem lift_coe (e : Fin 5) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (lift e t : Fin 3 → ℝ) = faceCoords (edgeFace e) (squarePoint e t) := by
  unfold lift
  rw [dif_pos ht]

/-- The face map carries the lifted arc to the arc. -/
theorem faceMap_lift (e : Fin 5) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (triangulation.faceMap (edgeFace e) (lift e t) : ClosedBall 2) = arc e t := by
  rw [triangulation_faceMap]
  unfold lift
  rw [dif_pos ht, square_faceMap_faceCoords]
  exact toDisc_squarePoint e t

/-- The lifted arc runs through the interior of the triangle. -/
theorem lift_pos (e : Fin 5) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin 3) :
    0 < (lift e t : Fin 3 → ℝ) i := by
  rw [lift_coe e ht]
  exact faceCoords_squarePoint_pos e ht i

/-- The lifted arc does not cross itself. -/
theorem injOn_lift (e : Fin 5) : InjOn (lift e) (Ioo 0 1) := by
  intro t ht t' ht' h
  have h1 : arc e t = arc e t' := by
    rw [← faceMap_lift e ht, ← faceMap_lift e ht', h]
  exact injOn_arc e ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ h1

/-- The barycentric coordinates of the point of the unit square over a point of an arc depend
continuously on the parameter. -/
theorem continuous_faceCoords_squarePoint (e : Fin 5) (i : Fin 3) :
    Continuous fun t : ℝ => faceCoords (edgeFace e) (squarePoint e t) i := by
  have hu : Continuous fun t : ℝ => ((squarePoint e t).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_squarePoint e))
  have hv : Continuous fun t : ℝ => ((squarePoint e t).2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_squarePoint e))
  rcases Fin.exists_fin_two.1 ⟨edgeFace e, rfl⟩ with hf | hf
  · simp only [hf, faceCoords_zero]
    fin_cases i
    · exact continuous_const.sub hu
    · exact hu.sub hv
    · exact hv
  · simp only [hf, faceCoords_one]
    fin_cases i
    · exact continuous_const.sub hv
    · exact hu
    · exact hv.sub hu

/-- The point of the unit square over the start of an arc. -/
theorem squarePoint_zero (e : Fin 5) : squarePoint e 0 = startCorner e := by
  rw [squarePoint, Homeomorph.symm_apply_eq, squareHomeomorph_apply, toDisc_startCorner]

/-- The point of the unit square over the end of an arc. -/
theorem squarePoint_one (e : Fin 5) : squarePoint e 1 = endCorner e := by
  rw [squarePoint, Homeomorph.symm_apply_eq, squareHomeomorph_apply, toDisc_endCorner]

/-- The lifted arc leaves the vertex `edgeSide e` of the triangle. -/
theorem tendsto_lift_zero (e : Fin 5) :
    Filter.Tendsto (fun t => (lift e t : Fin 3 → ℝ) (edgeSide e)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : faceCoords (edgeFace e) (squarePoint e 0) (edgeSide e) = 1 := by
    rw [squarePoint_zero]
    fin_cases e <;> simp [faceCoords, edgeFace, edgeSide, startCorner]
  have h2 := (continuous_faceCoords_squarePoint e (edgeSide e)).tendsto 0
  rw [h1] at h2
  refine (tendsto_nhdsWithin_of_tendsto_nhds h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [lift_coe e ht]

/-- The lifted arc arrives at the vertex `edgeSide e + 1` of the triangle. -/
theorem tendsto_lift_one (e : Fin 5) :
    Filter.Tendsto (fun t => (lift e t : Fin 3 → ℝ) (edgeSide e + 1)) (𝓝[<] 1) (𝓝 1) := by
  have h1 : faceCoords (edgeFace e) (squarePoint e 1) (edgeSide e + 1) = 1 := by
    rw [squarePoint_one]
    fin_cases e <;> simp [faceCoords, edgeFace, edgeSide, endCorner]
  have h2 := (continuous_faceCoords_squarePoint e (edgeSide e + 1)).tendsto 1
  rw [h1] at h2
  refine (tendsto_nhdsWithin_of_tendsto_nhds h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  rw [lift_coe e ht]

/-- The vertical band over an arc lies over the image of the lifted arc under the face map. -/
theorem verticalBand_arc_fst (e : Fin 5) (η : ℝ → ℝ) (r : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (s : ℝ) :
    (verticalBand (arc e) η r (t, s)).1 =
      (triangulation.faceMap (edgeFace e) (lift e t) : ClosedBall 2) :=
  (faceMap_lift e ht).symm

/-! ### The corners of the two triangles -/

/-- A labelling of the corners of the faces which is constant on glued corners is constant along
chains of glued corners. -/
theorem label_eq_of_transGen {side : Fin 2 → Fin 3 → Fin 5} {label : Fin 2 × Fin 3 → Fin 4}
    (hl : ∀ p q : Fin 2 × Fin 3, Surface.CornerGlued side p q → label p = label q)
    {p q : Fin 2 × Fin 3}
    (h : Relation.TransGen (fun p q => Surface.CornerGlued side q p) p q) : label p = label q := by
  induction h with
  | single h => exact (hl _ _ h).symm
  | tail _ h ih => exact ih.trans (hl _ _ h).symm

/-- The marked point at a corner of a face: the corners `0` of the two faces are at the same
marked point, and so are the corner `2` of the face `0` and the corner `1` of the face `1`. -/
def cornerLabel (c : Fin 2 × Fin 3) : Fin 4 :=
  (![![0, 1, 2], ![0, 2, 3]] : Fin 2 → Fin 3 → Fin 4) c.1 c.2

/-- The three corners of each face of the triangulated disc are at different marked points: no
chain of glued corners joins the two ends of a side. -/
theorem not_transGen_cornerGlued (f : Fin 2) (k : Fin 3) :
    ¬ Relation.TransGen (fun p q => Surface.CornerGlued triangulation.side q p)
        (f, k) (f, k + 1) ∧
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued triangulation.side q p)
        (f, k + 1) (f, k) := by
  have hl : ∀ p q : Fin 2 × Fin 3, Surface.CornerGlued triangulation.side p q →
      cornerLabel p = cornerLabel q := by
    rw [triangulation_side]
    unfold Surface.CornerGlued
    decide
  have key : ∀ (f : Fin 2) (k : Fin 3), cornerLabel (f, k) ≠ cornerLabel (f, k + 1) := by
    decide
  exact ⟨fun h => key f k (label_eq_of_transGen hl h),
    fun h => key f k (label_eq_of_transGen hl h).symm⟩

/-! ### The disc cut by the horizontal diameter -/

/-- The curve of the plane next to the horizontal diameter, `t ↦ (2 t - 1, t (1 - t))`, from
`(-1, 0)` to `(1, 0)` through the upper half of the disc: the quarter turn of `curve 0`. -/
def flipCurve : ℝ → EuclideanSpace ℝ (Fin 2) :=
  quadCurve !₂[-1, 0] !₂[2, 1] !₂[0, -1]

/-- The coordinates of a point of the curve next to the horizontal diameter. -/
theorem flipCurve_apply (t : ℝ) : flipCurve t 0 = 2 * t - 1 ∧ flipCurve t 1 = t * (1 - t) := by
  constructor
  · rw [flipCurve, quadCurve_apply]
    simp
    ring
  · rw [flipCurve, quadCurve_apply]
    simp
    ring

/-- The square of the norm of a point of the curve next to the horizontal diameter. -/
theorem norm_flipCurve_sq (t : ℝ) : ‖flipCurve t‖ ^ 2 = 1 - t * (1 - t) * gap 0 t := by
  rw [norm_sq_eq, (flipCurve_apply t).1, (flipCurve_apply t).2]
  simp [gap]
  ring

/-- The points of the curve next to the horizontal diameter at the parameters of `[0, 1]` lie in
the closed disc. -/
theorem norm_flipCurve_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖flipCurve t‖ ≤ 1 :=
  norm_le_one_of_sq_eq (norm_flipCurve_sq t) (gap_pos 0 ht) ht

/-- The arc of the closed disc along the edge `e` of the disc cut by the horizontal diameter:
the chord `arc e` for a boundary edge `e = 1, 2, 3, 4`, and the curve next to the horizontal
diameter for `e = 0`. -/
def flipArc (e : Fin 5) : ℝ → ClosedBall 2 :=
  if e = 0 then discArc flipCurve fun _ ht => norm_flipCurve_le ht else arc e

/-- The arc along the horizontal diameter. -/
theorem flipArc_zero : flipArc 0 = discArc flipCurve fun _ ht => norm_flipCurve_le ht :=
  if_pos rfl

/-- The arcs along the boundary edges are the same for the two triangulations. -/
theorem flipArc_of_ne_zero {e : Fin 5} (he : e ≠ 0) : flipArc e = arc e :=
  if_neg he

/-- The arc along the edge `e` of the disc cut by the horizontal diameter is the quarter turn
`(x, y) ↦ (-y, x)` of the arc along the edge which the quarter turn sends to `e`. -/
theorem flipArc_val (e : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (flipArc e t).val 0 = -(arc (squareFlipLabel.symm e) t).val 1 ∧
      (flipArc e t).val 1 = (arc (squareFlipLabel.symm e) t).val 0 := by
  rw [arc_val _ ht, curve_apply, curve_apply]
  by_cases he : e = 0
  · subst he
    rw [flipArc_zero, discArc_val _ ht, (flipCurve_apply t).1, (flipCurve_apply t).2]
    constructor <;> simp [squareFlipLabel, coeff0, coeff1, coeff2] <;> ring
  · rw [flipArc_of_ne_zero he, arc_val _ ht, curve_apply, curve_apply]
    fin_cases e
    · exact absurd rfl he
    all_goals constructor <;> simp [squareFlipLabel, coeff0, coeff1, coeff2] <;> ring

/-- The vertical band of half-width `1` over the arc along the edge `e` of the disc cut by the
horizontal diameter, rising from the height `0` to the height `3`, is a boundary tangle with
ends over the marked points. -/
theorem isTangleParam_flipArc (e : Fin 5) :
    IsTangleParam (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (flipArc e) (fun t => 3 * t) 1) := by
  by_cases he : e = 0
  · subst he
    rw [flipArc_zero, compl_opens]
    refine isTangleParam_verticalArc _ (contMDiffOn_discArc _ (contDiff_quadCurve _ _ _))
      (fun t ht => mfderivWithin_discArc_ne_zero _ (contDiff_quadCurve _ _ _)
        (hasDerivAt_quadCurve _ _ _ t)
        (quadCurve_velocity_ne_zero (i := 0) (by simp) (by simp) t) ht)
      (contDiff_const.mul contDiff_id).contDiffOn zero_lt_one
      (injOn_discArc _ (quadCurve_injective _ (i := 0) (by simp) (by simp)))
      (fun t ht => discArc_mem_boundary_iff _ (norm_flipCurve_sq t) (gap_pos 0 ht) ht)
      ?_ ?_ fun _ => ?_
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · rw [discArc_val _ ⟨le_rfl, zero_le_one⟩, (flipCurve_apply 0).1]
        norm_num
      · rw [discArc_val _ ⟨le_rfl, zero_le_one⟩, (flipCurve_apply 0).2]
        norm_num
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [discArc_val _ ⟨zero_le_one, le_rfl⟩, (flipCurve_apply 1).1]
        norm_num
      · rw [discArc_val _ ⟨zero_le_one, le_rfl⟩, (flipCurve_apply 1).2]
        norm_num
    · norm_num
  · rw [flipArc_of_ne_zero he]
    exact isTangleParam_arc e

/-- The arc along the edge `e` of the disc cut by the horizontal diameter, as a tangle of the
marked disc. -/
def flipArcTangleOpens (e : Fin 5) :
    MarkedTangle (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) :=
  arcTangle (isTangleParam_flipArc e) () ()

/-- The tangles along the boundary edges are the same for the two triangulations. -/
theorem flipArcTangleOpens_of_ne_zero {e : Fin 5} (he : e ≠ 0) :
    flipArcTangleOpens e = arcTangleOpens e := by
  simp only [flipArcTangleOpens, arcTangleOpens, flipArc_of_ne_zero he]

/-- The face of the disc cut by the horizontal diameter into which the arc along the edge `e`
is pushed: the quarter turn of the face of the edge which the quarter turn sends to `e`. -/
def flipEdgeFace (e : Fin 5) : Fin 2 := edgeFace (squareFlipLabel.symm e)

/-- The side of the face `flipEdgeFace e` that lies on the edge `e`. -/
def flipEdgeSide (e : Fin 5) : Fin 3 := edgeSide (squareFlipLabel.symm e)

/-- The edge `e` is the side `flipEdgeSide e` of the face `flipEdgeFace e` of the disc cut by
the horizontal diameter. -/
theorem side_flipEdgeFace (e : Fin 5) :
    flipTriangulation.side (flipEdgeFace e) (flipEdgeSide e) = e := by
  rw [flipTriangulation_side]
  revert e
  decide

/-- An arc of the disc cut by the horizontal diameter, read in the ideal triangle of its face:
the lift of the arc which the quarter turn sends to it. -/
def flipLift (e : Fin 5) : ℝ → idealTriangle := lift (squareFlipLabel.symm e)

/-- The face map of the disc cut by the horizontal diameter carries the lifted arc to the
arc. -/
theorem faceMap_flipLift (e : Fin 5) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (flipTriangulation.faceMap (flipEdgeFace e) (flipLift e t) : ClosedBall 2) = flipArc e t := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  rw [flipTriangulation_faceMap]
  unfold flipLift lift flipEdgeFace
  rw [dif_pos ht, square_faceMap_faceCoords]
  refine disc_ext ?_ ?_
  · rw [toDisc_squareTurn_val_zero, toDisc_squarePoint, (flipArc_val e ht').1]
  · rw [toDisc_squareTurn_val_one, toDisc_squarePoint, (flipArc_val e ht').2]

/-- The lifted arc runs through the interior of the triangle. -/
theorem flipLift_pos (e : Fin 5) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin 3) :
    0 < (flipLift e t : Fin 3 → ℝ) i :=
  lift_pos _ ht i

/-- The lifted arc does not cross itself. -/
theorem injOn_flipLift (e : Fin 5) : InjOn (flipLift e) (Ioo 0 1) :=
  injOn_lift _

/-- The lifted arc leaves the vertex `flipEdgeSide e` of the triangle. -/
theorem tendsto_flipLift_zero (e : Fin 5) :
    Filter.Tendsto (fun t => (flipLift e t : Fin 3 → ℝ) (flipEdgeSide e)) (𝓝[>] 0) (𝓝 1) :=
  tendsto_lift_zero _

/-- The lifted arc arrives at the vertex `flipEdgeSide e + 1` of the triangle. -/
theorem tendsto_flipLift_one (e : Fin 5) :
    Filter.Tendsto (fun t => (flipLift e t : Fin 3 → ℝ) (flipEdgeSide e + 1)) (𝓝[<] 1) (𝓝 1) :=
  tendsto_lift_one _

/-- The vertical band over an arc lies over the image of the lifted arc under the face map of
the disc cut by the horizontal diameter. -/
theorem verticalBand_flipArc_fst (e : Fin 5) (η : ℝ → ℝ) (r : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    (verticalBand (flipArc e) η r (t, s)).1 =
      (flipTriangulation.faceMap (flipEdgeFace e) (flipLift e t) : ClosedBall 2) :=
  (faceMap_flipLift e ht).symm

/-- The marked point at a corner of a face of the disc cut by the horizontal diameter: the
corners `0` of the two faces are at the same marked point, and so are the corner `2` of the
face `0` and the corner `1` of the face `1`. -/
def flipCornerLabel (c : Fin 2 × Fin 3) : Fin 4 :=
  (![![1, 2, 3], ![1, 3, 0]] : Fin 2 → Fin 3 → Fin 4) c.1 c.2

/-- The three corners of each face of the disc cut by the horizontal diameter are at different
marked points: no chain of glued corners joins the two ends of a side. -/
theorem not_transGen_cornerGlued_flip (f : Fin 2) (k : Fin 3) :
    ¬ Relation.TransGen (fun p q => Surface.CornerGlued flipTriangulation.side q p)
        (f, k) (f, k + 1) ∧
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued flipTriangulation.side q p)
        (f, k + 1) (f, k) := by
  have hl : ∀ p q : Fin 2 × Fin 3, Surface.CornerGlued flipTriangulation.side p q →
      flipCornerLabel p = flipCornerLabel q := by
    rw [flipTriangulation_side]
    unfold Surface.CornerGlued
    decide
  have key : ∀ (f : Fin 2) (k : Fin 3),
      flipCornerLabel (f, k) ≠ flipCornerLabel (f, k + 1) := by
    decide
  exact ⟨fun h => key f k (label_eq_of_transGen hl h),
    fun h => key f k (label_eq_of_transGen hl h).symm⟩

end MarkedSquare

end Skein
