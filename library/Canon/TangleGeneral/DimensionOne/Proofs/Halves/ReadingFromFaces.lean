import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ReadingOverTurns
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShiftedLower

/-!
# The reading of births from the configurations of the faces

When the faces of the halves move in configurations with two colours, which are their drawing and
on the boundaries of the extrema the ends, and agree with the outer part on the overlap, the
values on the faces with the minimum are read from capped configurations.  So the boundary of a
birth is read as soon as a family on the cut shape agrees with its attaching map up to homotopy.

## Main results

* `TangleGeneral.DimensionOne.exists_reading_of_faces`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)
open CartesianMonoidalCategory (lift fst)
open TangleGeneral.Local (Diagram Sub toPairs)
open TangleGeneral.Generation (isAttached_minimumFamily isAttached_maximumFamily forgetSign
  minimaCurves maximaCurves regularCurves_le_minimaCurves minimaCurves_le_maximaCurves)
open TangleGeneral.Values (configurationFiller)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {Z : Diagram (k + 1)}

/-- **The boundary of a birth is read from capped configurations**, given the configurations `y`
of the faces of the halves and the family `z` on the cut shape. -/
theorem exists_reading_of_faces (hZ : Local.IsTarget Z)
    (y : ((halfFaces k).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})) ⋙
      tensorRight (signedTurns k) ⟶ timedLabelled (basePlanes k Bool))
    (hy : ∀ up, Functor.whiskerRight (facesBoundary k up) (tensorRight (signedTurns k)) ≫ y =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (forgetSign 0 k)) ≫ endsShape k up)
    (hg : Functor.whiskerRight (facesShifted (halfLower k).ι) (tensorRight (signedTurns k)) ≫
        lowerReading k =
      overParameter y ≫ Functor.whiskerLeft (timedLabelled (basePlanes k Bool))
        ((tensoringRight SSet.{0}).map (forgetSign 0 k)) ≫ endsLabelled k ≫ markedSlices k ≫
          Sub.homOfLE (regularCurves_le_minimaCurves k))
    (he : Functor.whiskerRight (Sub.lift ((halfOverlap k).ι ≫ halfPiecesMap k)
        (birthShapeOuter k) fun z ↦ z.2) (tensorRight (signedTurns k)) ≫ outerConfigurations k =
      overParameter (overlapFaces k) ≫ y)
    {z : (birthShape k).toDiagram ⋙ tensorRight (signedTurns k) ⟶ (maximaCurves k).toDiagram}
    (hz₀ : Functor.whiskerRight
      (Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k)))
        (tensorRight (signedTurns k)) ≫ z =
      (outerCurves k ≫ Sub.homOfLE (regularCurves_le_minimaCurves k)) ≫
        Sub.homOfLE (minimaCurves_le_maximaCurves k))
    (hz₁ : Functor.whiskerRight (Sub.lift (halfPiecesMap k) (birthShape k)
      fun w ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces w))
        (tensorRight (signedTurns k)) ≫ z = overParameter (halfConfigurations k) ≫ halfReading k)
    (hρ : Canon.IsHomotopic
      (mapSpace.precomp (Functor.whiskerRight (boundaryToShape k)
        (tensorRight (signedTurns k)) ≫ z) Z)
      (mapSpace.precomp (birthAttaching k) Z)) :
    ∃ (γ : pullback (forgetSign 0 k) (cappedTurn k Z) ⟶ mapSpace (lowerFaces k).toDiagram Z),
      γ ≫ mapSpace.precomp (facesShifted (halfLower k).ι) Z =
        shapeReading (forgetSign 0 k) Z y ∧
      γ ≫ mapSpace.precomp (lowerFacesBoundary k) Z = signedEnds k Z ∧
      γ ≫ mapSpace.precomp (lowerMinimum k) Z = pullback.snd _ _ ≫ pullback.snd _ _ ∧
    ∃ φ : pullback (signedEnds k Z) (mapSpace.precomp (cellEdgeι k) Z) ⟶
        mapSpace (birthBoundary k).toDiagram Z,
      Canon.IsHomotopic
        ((mapSpace.tensorEquiv _ Z (signedTurns k) _).symm
          (configurationFiller (isAttached_maximumFamily k).comm _
            (signedFamily_minimaSection (configSection_minimumFamily k Z)
              (toPairs Z (isAttached_minimumFamily k).comm) (pullback.lift_fst _ _ _)) ≫ φ))
        (mapSpace.precomp (birthAttaching k) Z) ∧
      ∀ {L : SSet.{0}} (ψ : L ⟶ pullback (signedEnds k Z) (mapSpace.precomp (cellEdgeι k) Z))
        (θ : L ⟶ mapSpace (halfSource k ⋙ tensorRight (Δ[1] : SSet.{0})) Z)
        (q : L ⟶ mapSpace (birthShape k).toDiagram Z),
        θ ≫ mapSpace.precomp (lowerFaces k).ι Z = ψ ≫ pullback.fst _ _ ≫ γ →
        θ ≫ mapSpace.precomp (halfCell k false ≫ shiftStart _) Z = ψ ≫ pullback.snd _ _ →
        q ≫ mapSpace.precomp
            (Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k))) Z =
          ψ ≫ pullback.fst _ _ ≫ outerReading k Z →
        q ≫ mapSpace.precomp (Sub.lift (halfPiecesMap k) (birthShape k)
            fun w ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces w)) Z =
          lift (ψ ≫ pullback.fst _ _ ≫ pullback.fst (forgetSign 0 k) (cappedTurn k Z)) θ ≫
            valueAt (halfConfigurations k) →
        Canon.IsHomotopic (ψ ≫ φ) (q ≫ mapSpace.precomp (boundaryToShape k) Z) := by
  obtain ⟨γ, hγ₁, hγa, hγm, hγ⟩ := exists_lowerReading (Z := Z) y hy hg
  have hαy : outerReading k Z ≫
        mapSpace.precomp (Sub.lift ((halfOverlap k).ι ≫ halfPiecesMap k)
          (birthShapeOuter k) fun z ↦ z.2) Z =
      turnsWith k γ ≫ valueAt (overlapShifted k (halfLower k).ι) := by
    rw [← overlapFaces_facesShifted]
    exact shapeReading_precomp_eq _ he _ hγ₁
  exact ⟨γ, hγ₁, hγa, hγm, exists_reading_over_cappedTurn hZ γ hγa hγ hαy hz₀ hz₁ hρ⟩

end TangleGeneral.DimensionOne
