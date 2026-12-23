/-
Tests for the unknot with one curl.
-/
import Canon.Published2.FramedUnlink.Basic.Sanity
import Canon.Published2.FramedUnlink.Curl
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.SelfCrossings

/-!
# Tests for the unknot with one curl

The knot is the unknot and its diagram has one crossing; the framing number is the sign of the
curl, so the two curls and the zero-framed unknot are three different framed knots.
-/

noncomputable section

namespace Published2.FramedUnlink.CurlSanity

open scoped Manifold ContDiff

/-- The points of the knot, and the vectors of its framing. -/
theorem curledUnknot_apply (ε : ℤˣ) (t : ℝ) :
    (curledUnknot ε).toFun 0 t = !₂[Real.cos t, Real.sin (2 * t), ((ε : ℤ) : ℝ) * Real.sin t] ∧
      (curledUnknot ε).framing 0 t = EuclideanSpace.single 2 1 := ⟨rfl, rfl⟩

/-- The unknot with one curl carries the blackboard framing. -/
theorem isBlackboard_curledUnknot (ε : ℤˣ) : (curledUnknot ε).IsBlackboard := fun _ _ => rfl

/-- The positive curl is `t ↦ (cos t, sin 2t, sin t)` and the negative curl is its mirror image. -/
theorem curledUnknot_toLink :
    (curledUnknot 1).toLink = Knot.curl ∧ (curledUnknot (-1)).toLink = Knot.curl.mirror := by
  constructor
  · refine Knot.Link.ext fun i t => ?_
    show (!₂[Real.cos t, Real.sin (2 * t), (((1 : ℤˣ) : ℤ) : ℝ) * Real.sin t] :
      EuclideanSpace ℝ (Fin 3)) = !₂[Real.cos t, Real.sin (2 * t), Real.sin t]
    simp
  · refine Knot.Link.ext fun i t => ?_
    show (!₂[Real.cos t, Real.sin (2 * t), (((-1 : ℤˣ) : ℤ) : ℝ) * Real.sin t] :
      EuclideanSpace ℝ (Fin 3)) = Knot.mirrorMap !₂[Real.cos t, Real.sin (2 * t), Real.sin t]
    rw [Knot.mirrorMap_apply]
    simp

/-- **The diagram has exactly one crossing, of sign `ε`.** -/
theorem exists_isProjectionOf (ε : ℤˣ) : ∃ D : Diagram.PlaneDiagram 1,
    D.IsProjectionOf (curledUnknot ε).toLink ∧ D.crossingNumber = 1 ∧ D.writhe = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [curledUnknot_toLink.1]
    exact ⟨_, Diagram.curlDiagram_isProjectionOf_curl, Knot.crossingNumber_curlDiagram,
      Knot.writhe_curlDiagram⟩
  · rw [curledUnknot_toLink.2]
    refine ⟨_, Diagram.curlDiagram_isProjectionOf_curl.mirror, ?_, ?_⟩
    · rw [Diagram.PlaneDiagram.crossingNumber_mirror, Knot.crossingNumber_curlDiagram]
    · rw [Diagram.PlaneDiagram.writhe_mirror, Knot.writhe_curlDiagram]
      rfl

/-- **The knot is the unknot.** -/
theorem isUnknot_curledUnknot (ε : ℤˣ) : (curledUnknot ε).toLink.IsUnknot := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [curledUnknot_toLink.1]
    exact Knot.curl_isotopic_unknot
  · rw [curledUnknot_toLink.2]
    exact (Knot.Standard.Sanity.isUnknot_mirror_iff _).2 Knot.curl_isotopic_unknot

/-- **The framing number is the sign of the curl.** -/
theorem isSelfLinkingNumber_curledUnknot (ε : ℤˣ) : (curledUnknot ε).IsSelfLinkingNumber ε := by
  obtain ⟨D, hD, -, h⟩ := exists_isProjectionOf ε
  rw [← h]
  exact Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_writhe (isBlackboard_curledUnknot ε) hD

/-- **A framed knot is isotopic to the unknot with one curl exactly when it is an unknot with
framing number `ε`.** -/
theorem isotopic_curledUnknot_iff {ε : ℤˣ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} :
    K.IsotopicB (curledUnknot ε) ↔ K.toLink.IsUnknot ∧ K.IsSelfLinkingNumber ε := by
  rw [Knot.FramedLink.SelfLinkingSanity.isotopic_iff_isSelfLinkingNumber]
  constructor
  · rintro ⟨h, z, hz, hz'⟩
    refine ⟨h.trans (isUnknot_curledUnknot ε), ?_⟩
    rwa [Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique hz'
      (isSelfLinkingNumber_curledUnknot ε)] at hz
  · rintro ⟨h, hz⟩
    exact ⟨h.trans (isUnknot_curledUnknot ε).symm, ε, hz, isSelfLinkingNumber_curledUnknot ε⟩

/-- **A curl changes the framing**: the unknot with one curl is no zero-framed unknot. -/
theorem not_isZeroFramedUnlink_curledUnknot (ε : ℤˣ) : ¬ IsZeroFramedUnlink (curledUnknot ε) :=
  fun h => ε.ne_zero <| Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique
    (isSelfLinkingNumber_curledUnknot ε) (BasicSanity.isZeroFramedUnlink_knot_iff.1 h).2

/-- The positive and the negative curl are different framed knots. -/
theorem not_isotopic_curledUnknot : ¬ (curledUnknot 1).IsotopicB (curledUnknot (-1)) := fun h => by
  have := Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique
    (isSelfLinkingNumber_curledUnknot 1) (isotopic_curledUnknot_iff.1 h).2
  exact absurd this (by decide)

end Published2.FramedUnlink.CurlSanity

end
