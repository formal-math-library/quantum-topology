import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceCurves
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceEndsBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.InnerCurves
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OverlapEnds
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ReadingFromFaces
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.BirthHomotopy
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.ShapeOuter

/-!
# The reading of births from the ends of the faces

The faces of the halves move in their ends, coloured by the sides.  These are their drawing, on
the boundaries of the extrema the ends and on the overlap the outer part.  The zigzag is vertical
in the outer part, the drawing of the halves on them and up to homotopy the attaching map of
births.  So the boundary of a birth is read from capped configurations.

## Main results

* `TangleGeneral.DimensionOne.exists_reading_of_faceEnds`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)
open CartesianMonoidalCategory (lift fst)
open TangleGeneral.Local (Diagram Sub toPairs)
open TangleGeneral.Generation (isAttached_minimumFamily isAttached_maximumFamily forgetSign
  minimaCurves maximaCurves)
open TangleGeneral.Values (configurationFiller)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {Z : Diagram (k + 1)}

/-- **The boundary of a birth is read from capped configurations** through the ends of the faces
of the halves and the zigzag. -/
theorem exists_reading_of_faceEnds (hZ : Local.IsTarget Z) :
    ∃ (γ : pullback (forgetSign 0 k) (cappedTurn k Z) ⟶ mapSpace (lowerFaces k).toDiagram Z),
      γ ≫ mapSpace.precomp (facesShifted (halfLower k).ι) Z =
        shapeReading (forgetSign 0 k) Z (faceEnds k) ∧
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
        Canon.IsHomotopic (ψ ≫ φ) (q ≫ mapSpace.precomp (boundaryToShape k) Z) :=
  exists_reading_of_faces hZ (faceEnds k) facesBoundary_faceEnds facesShifted_lowerReading
    (whiskerRight_outerConfigurations k) (whiskerRight_zigzagShape_outer k)
    (whiskerRight_zigzagShape_halves k)
    (isHomotopic_zigzag_birth k Z)

end TangleGeneral.DimensionOne
