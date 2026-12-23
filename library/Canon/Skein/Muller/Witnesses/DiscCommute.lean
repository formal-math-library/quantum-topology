/-
Two edges of the triangulated disc quasi-commute in the skein algebra of the marked disc.
-/
import Canon.Skein.BoundaryEdgeSurface.Witnesses.DiscCharts
import Canon.Lemmas.Skein.HalfPlaneCircleArcs
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Skein.Muller.Witnesses.MarkedDisc

/-!
# Two edges of the triangulated disc quasi-commute

The closed disc with three marked points on its boundary circle is triangulated by one ideal
triangle, whose edges are the chords between consecutive marked points.  The chords `0` and `1`
meet at the marked point `1`.  This file shows that their classes `x₀` and `x₁` in the skein
algebra of the marked disc satisfy `x₁ * x₀ = q • (x₀ * x₁)`, with no hypothesis on the skein
algebra.

In the closed half-plane two arcs that end at one marked point quasi-commute:
`Skein.HalfPlaneCrossing.mk_nearArc_mul_mk_farArc`.  A Möbius map carries the half-plane into
the disc, the three end points of the two arcs to the three marked points of the disc, and it is
an embedding of marked surfaces, so it induces a homomorphism of skein algebras.  Each of the
two arcs of the half-plane is isotopic to a circular arc with the same ends, and the Möbius map
carries the two circular arcs to the two chords.

## Main definitions and statements

* `Skein.MarkedDisc.isMarkedEmbedding_moebius`: the Möbius map `Skein.MarkedDisc.moebius` is an
  embedding of the half-plane with three marked points into the disc with three marked points.
* `Skein.MarkedDisc.moebius_pt_circ_far`, `Skein.MarkedDisc.moebius_pt_circ_near`: the Möbius
  map carries two circular arcs of the half-plane to the chords `0` and `1`.
* `Skein.MarkedDisc.mk_mapEmbedding_farArc`, `Skein.MarkedDisc.mk_mapEmbedding_nearArc`: the
  images of the classes of the two arcs of the half-plane are the classes of the two chords.
* `Skein.MarkedDisc.mk_arc_one_mul_mk_arc_zero`: the quasi-commutation relation.
-/

open scoped Manifold ContDiff Topology
open Manifold Set

noncomputable section

namespace Skein

namespace MarkedDisc

open Surface Surface.MarkedDisc Surface.DiscTriangle HalfPlaneBand HalfPlaneCrossing
  HalfPlaneMoebius

/-! ### The embedding of the marked half-plane -/

/-- The three marked points `(0, -10)`, `(0, 9)` and `(0, -8)` of the boundary line of the
half-plane. -/
def markedThree : Set (EuclideanHalfSpace 2) :=
  {pt 0 (-10), pt 0 9, pt 0 (-8)}

/-- The three marked points of the half-plane go to the three marked points of the disc. -/
theorem moebius_mem_marks {x : EuclideanHalfSpace 2} (hx : x ∈ markedThree) :
    moebius x ∈ marks := by
  rcases hx with rfl | rfl | rfl
  · exact Or.inl ⟨by rw [moebius_val, moebiusPlane_pt_neg_ten]; rfl,
      by rw [moebius_val, moebiusPlane_pt_neg_ten]; rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [moebius_val, moebiusPlane_pt_nine]; rfl,
      by rw [moebius_val, moebiusPlane_pt_nine]; rfl⟩)
  · exact Or.inr (Or.inr ⟨by rw [moebius_val, moebiusPlane_pt_neg_eight]; rfl,
      by rw [moebius_val, moebiusPlane_pt_neg_eight]; rfl⟩)

/-- The points of the plane under the marked points of the disc form a countable set. -/
theorem countable_val_image_marks : (ClosedBall.val '' marks).Countable := by
  refine Set.Countable.mono ?_
    (Set.to_countable ({!₂[1, 0], !₂[-(3 / 5), 4 / 5], !₂[-(3 / 5), -(4 / 5)]} :
      Set (EuclideanSpace ℝ (Fin 2))))
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · right; left
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · right; right
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- Two marked points of the disc in one connected component of the set of marked points are
equal. -/
theorem eq_of_connectedComponentIn_marks_eq {y z : ClosedBall 2} (hy : y ∈ marks)
    (hz : z ∈ marks) (h : connectedComponentIn marks y = connectedComponentIn marks z) :
    y = z := by
  have h1 : z ∈ connectedComponentIn marks y := by
    rw [h]
    exact mem_connectedComponentIn hz
  have hpre : IsPreconnected (ClosedBall.val '' connectedComponentIn marks y) :=
    isPreconnected_connectedComponentIn.image _ ClosedBall.continuous_val.continuousOn
  exact ClosedBall.ext (countable_val_image_marks.isTotallyDisconnected _
    (image_mono (connectedComponentIn_subset marks y)) hpre
    (mem_image_of_mem _ (mem_connectedComponentIn hy)) (mem_image_of_mem _ h1))

/-- The Möbius map is an embedding of the half-plane with its three marked points into the disc
with its three marked points. -/
theorem isMarkedEmbedding_moebius :
    IsMarkedEmbedding HalfPlaneBand.halfPlaneOrientation (ClosedBall.orientation 2) markedThree
      ((opens : Set (ClosedBall 2))ᶜ) moebius where
  contMDiff := contMDiff_moebius
  injective := injective_moebius
  preserves := preserves_moebius
  boundary := fun x hx => (moebius_mem_boundary_iff x).2 hx
  mapsTo := fun x hx => by
    rw [compl_opens]
    exact moebius_mem_marks hx
  component := fun x hx y hy h => by
    rw [compl_opens] at h
    rw [injective_moebius
      (eq_of_connectedComponentIn_marks_eq (moebius_mem_marks hx) (moebius_mem_marks hy) h)]

/-- The three marked points of the half-plane contain the ends of the near arc and of the far
arc. -/
theorem markedThree_ends : pt 0 (-8) ∈ markedThree ∧ pt 0 9 ∈ markedThree ∧
    pt 0 (-10) ∈ markedThree ∧ pt 0 9 ∈ markedThree := by
  simp [markedThree]

/-- The second coordinates of the three marked points of the half-plane form a countable
set. -/
theorem countable_markedThree :
    ((fun y : EuclideanHalfSpace 2 => y.val 1) '' markedThree).Countable := by
  unfold markedThree
  exact ((Set.toFinite _).image _).countable

/-! ### The chords are the images of circular arcs -/

/-- The points of the chord from the marked point `0` to the marked point `1`. -/
theorem chord_zero (t : ℝ) : chord 0 t = !₂[1 - 8 / 5 * t, 4 / 5 * t] := by
  ext i
  fin_cases i
  · change 1 + t * (-(3 / 5) - 1) = 1 - 8 / 5 * t
    ring
  · change 0 + t * (4 / 5 - 0) = 4 / 5 * t
    ring

/-- The points of the chord from the marked point `1` to the marked point `2`, run through in
the reverse direction. -/
theorem chord_one_sub (t : ℝ) : chord 1 (1 - t) = !₂[-(3 / 5), -(4 / 5) + 8 / 5 * t] := by
  ext i
  fin_cases i
  · change -(3 / 5) + (1 - t) * (-(3 / 5) - -(3 / 5)) = -(3 / 5)
    ring
  · change 4 / 5 + (1 - t) * (-(4 / 5) - 4 / 5) = -(4 / 5) + 8 / 5 * t
    ring

/-- The Möbius map carries the circular arc from `(0, -10)` to `(0, 9)` with the parameter
`-(4 + 8 i) / 85` to the chord from the marked point `0` to the marked point `1` of the disc. -/
theorem moebiusPlane_circ_far {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    moebiusPlane !₂[circX (-(4 / 85)) (-(8 / 85)) (-10) 9 t,
      circY (-(4 / 85)) (-(8 / 85)) (-10) 9 t] = chord 0 t := by
  have hN := (circDen_pos (e₂ := -(8 / 85)) (by norm_num) (-(4 / 85)) t).ne'
  rw [chord_zero]
  refine moebiusPlane_eq_of (den_pos (circX_nonneg (by norm_num) (by norm_num) _ ht) _).ne' ?_ ?_
  · simp only [HalfPlaneMoebius.numX, HalfPlaneMoebius.den, circX, circY]
    field_simp
    simp only [circDen]
    ring
  · simp only [HalfPlaneMoebius.numY, HalfPlaneMoebius.den, circX, circY]
    field_simp
    simp only [circDen]
    ring

/-- The Möbius map carries the circular arc from `(0, -8)` to `(0, 9)` with the parameter
`(6 - 8 i) / 95` to the chord from the marked point `1` to the marked point `2` of the disc, run
through in the reverse direction. -/
theorem moebiusPlane_circ_near {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    moebiusPlane !₂[circX (6 / 95) (-(8 / 95)) (-8) 9 t,
      circY (6 / 95) (-(8 / 95)) (-8) 9 t] = chord 1 (1 - t) := by
  have hN := (circDen_pos (e₂ := -(8 / 95)) (by norm_num) (6 / 95) t).ne'
  rw [chord_one_sub]
  refine moebiusPlane_eq_of (den_pos (circX_nonneg (by norm_num) (by norm_num) _ ht) _).ne' ?_ ?_
  · simp only [HalfPlaneMoebius.numX, HalfPlaneMoebius.den, circX, circY]
    field_simp
    simp only [circDen]
    ring
  · simp only [HalfPlaneMoebius.numY, HalfPlaneMoebius.den, circX, circY]
    field_simp
    simp only [circDen]
    ring

/-- The Möbius map carries the points of the circular arc from `(0, -10)` to `(0, 9)` to the
points of the arc of the disc from the marked point `0` to the marked point `1`. -/
theorem moebius_pt_circ_far {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    moebius (pt (circX (-(4 / 85)) (-(8 / 85)) (-10) 9 t)
      (circY (-(4 / 85)) (-(8 / 85)) (-10) 9 t)) = arc 0 t := by
  refine ClosedBall.ext ?_
  rw [moebius_val, arc_val 0 ht, pt_val,
    max_eq_left (circX_nonneg (by norm_num) (by norm_num) _ ht)]
  exact moebiusPlane_circ_far ht

/-- The Möbius map carries the points of the circular arc from `(0, -8)` to `(0, 9)` to the
points of the arc of the disc from the marked point `1` to the marked point `2`, run through in
the reverse direction. -/
theorem moebius_pt_circ_near {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    moebius (pt (circX (6 / 95) (-(8 / 95)) (-8) 9 t)
      (circY (6 / 95) (-(8 / 95)) (-8) 9 t)) = arc 1 (1 - t) := by
  refine ClosedBall.ext ?_
  rw [moebius_val, arc_val 1 ⟨by linarith [ht.2], by linarith [ht.1]⟩, pt_val,
    max_eq_left (circX_nonneg (by norm_num) (by norm_num) _ ht)]
  exact moebiusPlane_circ_near ht

/-! ### Bands over the chords -/

/-- The vertical band over an arc of the disc between two marked points, with any smooth height
function and any positive half-width, is a boundary tangle: the two ends of the arc are
different marked points. -/
theorem isTangleParam_arc_height (k : Fin 3) {η : ℝ → ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1))
    {r : ℝ} (hr : 0 < r) :
    IsTangleParam (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arc k) η r) := by
  rw [compl_opens]
  refine isTangleParam_verticalArc _ (contMDiffOn_arc k)
    (fun t ht => mfderivWithin_arc_ne_zero k ht) hη hr (injOn_arc k)
    (fun t ht => arc_mem_boundary_iff k ht) (mem_marks_of_val_eq_vert k (arc_zero_val k))
    (mem_marks_of_val_eq_vert (k + 1) (arc_one_val k)) fun h => ?_
  exact absurd (injOn_arc k ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (eq_of_connectedComponentIn_marks_eq (mem_marks_of_val_eq_vert k (arc_zero_val k))
      (mem_marks_of_val_eq_vert (k + 1) (arc_one_val k)) h)) zero_ne_one

/-- Every vertical band over an arc of the disc between two marked points has the class of the
arc in the skein algebra of the marked disc. -/
theorem mk_arcTangle_arc (R : Type*) [CommRing R] (q : Rˣ) (k : Fin 3) {η : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r)
    (h : IsTangleParam (𝓡∂ 2) ((opens : Set (ClosedBall 2))ᶜ) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arc k) η r)) :
    MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
        (arcTangle h () ()) =
      MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
        (arcTangleOpens k) := by
  have hcomp : connectedComponentIn ((opens : Set (ClosedBall 2))ᶜ) (arc k 0) ≠
      connectedComponentIn ((opens : Set (ClosedBall 2))ᶜ) (arc k 1) := by
    rw [compl_opens]
    exact fun e => zero_ne_one (injOn_arc k ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (eq_of_connectedComponentIn_marks_eq (mem_marks_of_val_eq_vert k (arc_zero_val k))
        (mem_marks_of_val_eq_vert (k + 1) (arc_one_val k)) e))
  unfold MullerSkein.mk
  rw [class_arcTangle_verticalBand_eq hr zero_lt_one h (isTangleParam_arc k) (injOn_arc k) hcomp
    () ()]
  rfl

/-! ### The classes of the two chords -/

/-- The homomorphism of skein algebras given by the Möbius map carries the class of the far arc
of the half-plane to the class of the arc of the disc from the marked point `0` to the marked
point `1`. -/
theorem mk_mapEmbedding_farArc (R : Type*) [CommRing R] (q : Rˣ) :
    MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
        ((farArc markedThree_ends).mapEmbedding isMarkedEmbedding_moebius) =
      MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
        (arcTangleOpens 0) := by
  obtain ⟨F, hF⟩ := MullerSkein.exists_algHom_mapEmbedding isMarkedEmbedding_moebius R q
  have hη : ContDiffOn ℝ ∞ (fun t => -smoothAbs (param (-10) 9 t)) (Icc 0 1) :=
    (contDiff_smoothAbs.neg.comp (contDiff_param _ _)).contDiffOn
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hZ : pt 0 (-10) ∈ markedThree ∧ pt 0 9 ∈ markedThree :=
    ⟨markedThree_ends.2.2.1, markedThree_ends.2.2.2⟩
  have hht : 2 * (1 / 4 : ℝ) < |-smoothAbs (param (-10) 9 0) - -smoothAbs (param (-10) 9 1)| := by
    rw [param_zero, param_one]
    linarith [half_lt_abs_far]
  have hcirc := isTangleParam_circArc (Z := markedThree) (e₁ := -(4 / 85)) (e₂ := -(8 / 85))
    (p := -10) (q := 9) (by norm_num) (by norm_num) hη hr hZ hht
  have hcls := class_arcTangle_graphRibbon_eq_circArc (Z := markedThree)
    (X := fun w => Real.exp (smoothAbs w)) (H := fun w => -smoothAbs w) (p := -10) (q := 9)
    (Real.contDiff_exp.comp contDiff_smoothAbs) (fun _ => Real.exp_pos _)
    contDiff_smoothAbs.neg (by norm_num) half_lt_abs_far hZ (e₁ := -(4 / 85))
    (e₂ := -(8 / 85)) (by norm_num) hcirc () ()
  have h1 : MullerSkein.mk HalfPlaneBand.halfPlaneOrientation markedThree R q
        (farArc markedThree_ends) =
      MullerSkein.mk HalfPlaneBand.halfPlaneOrientation markedThree R q
        (arcTangle hcirc () ()) := by
    unfold MullerSkein.mk
    rw [← hcls]
    rfl
  rw [← hF, h1, hF, StatedTangle.mapEmbedding_arcTangle isMarkedEmbedding_moebius hcirc
    (isTangleParam_arc_height 0 hη hr) (fun p hp => ?_) () ()]
  · exact mk_arcTangle_arc R q 0 hr _
  · exact Prod.ext (moebius_pt_circ_far hp.1) rfl

/-- The homomorphism of skein algebras given by the Möbius map carries the class of the near arc
of the half-plane to the class of the arc of the disc from the marked point `1` to the marked
point `2`. -/
theorem mk_mapEmbedding_nearArc (R : Type*) [CommRing R] (q : Rˣ) :
    MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
        ((nearArc markedThree_ends).mapEmbedding isMarkedEmbedding_moebius) =
      MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
        (arcTangleOpens 1) := by
  obtain ⟨F, hF⟩ := MullerSkein.exists_algHom_mapEmbedding isMarkedEmbedding_moebius R q
  have hη : ContDiffOn ℝ ∞ (fun t => smoothAbs (param (-8) 9 t)) (Icc 0 1) :=
    (contDiff_smoothAbs.comp (contDiff_param _ _)).contDiffOn
  have hη' : ContDiffOn ℝ ∞ (fun t => smoothAbs (param (-8) 9 (1 - t))) (Icc 0 1) :=
    (contDiff_smoothAbs.comp
      ((contDiff_param _ _).comp (contDiff_const.sub contDiff_id))).contDiffOn
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hZ : pt 0 (-8) ∈ markedThree ∧ pt 0 9 ∈ markedThree :=
    ⟨markedThree_ends.1, markedThree_ends.2.1⟩
  have hht : 2 * (1 / 4 : ℝ) < |smoothAbs (param (-8) 9 0) - smoothAbs (param (-8) 9 1)| := by
    rw [param_zero, param_one]
    linarith [half_lt_abs_near]
  have hcirc := isTangleParam_circArc (Z := markedThree) (e₁ := 6 / 95) (e₂ := -(8 / 95))
    (p := -8) (q := 9) (by norm_num) (by norm_num) hη hr hZ hht
  have hcls := class_arcTangle_graphRibbon_eq_circArc (Z := markedThree)
    (X := fun w => Real.exp (-smoothAbs w)) (H := fun w => smoothAbs w) (p := -8) (q := 9)
    (Real.contDiff_exp.comp contDiff_smoothAbs.neg) (fun _ => Real.exp_pos _)
    contDiff_smoothAbs (by norm_num) half_lt_abs_near hZ (e₁ := 6 / 95)
    (e₂ := -(8 / 95)) (by norm_num) hcirc () ()
  have h1 : MullerSkein.mk HalfPlaneBand.halfPlaneOrientation markedThree R q
        (nearArc markedThree_ends) =
      MullerSkein.mk HalfPlaneBand.halfPlaneOrientation markedThree R q
        (arcTangle (isTangleParam_reverse hcirc) () ()) := by
    unfold MullerSkein.mk
    rw [arcTangle_reverse hcirc () (), ← hcls]
    rfl
  rw [← hF, h1, hF, StatedTangle.mapEmbedding_arcTangle isMarkedEmbedding_moebius
    (isTangleParam_reverse hcirc) (isTangleParam_arc_height 1 hη' hr) (fun p hp => ?_) () ()]
  · exact mk_arcTangle_arc R q 1 hr _
  · refine Prod.ext ?_ rfl
    have h2 := moebius_pt_circ_near (t := 1 - p.1) ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    rw [sub_sub_cancel] at h2
    exact h2

/-- **The two chords of the disc that end at the marked point `1` quasi-commute.**  In the skein
algebra of the disc with three marked points, the class of the arc from the marked point `1` to
the marked point `2` times the class of the arc from the marked point `0` to the marked point
`1` is `q` times their product in the other order. -/
theorem mk_arc_one_mul_mk_arc_zero (R : Type*) [CommRing R] (q : Rˣ) :
    MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
          (arcTangleOpens 1) *
        MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
          (arcTangleOpens 0) =
      (q : R) • (MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
          (arcTangleOpens 0) *
        MullerSkein.mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) R q
          (arcTangleOpens 1)) := by
  obtain ⟨F, hF⟩ := MullerSkein.exists_algHom_mapEmbedding isMarkedEmbedding_moebius R q
  have h := congrArg F (mk_nearArc_mul_mk_farArc markedThree_ends countable_markedThree R q)
  rw [map_mul, map_smul, map_mul, hF, hF, mk_mapEmbedding_nearArc, mk_mapEmbedding_farArc] at h
  exact h

end MarkedDisc

end Skein
