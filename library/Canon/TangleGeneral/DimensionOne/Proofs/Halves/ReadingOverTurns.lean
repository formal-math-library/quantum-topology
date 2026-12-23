import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.MaximumBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.HalfConfigurations
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerReading
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OuterValues
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Overlap
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Reading
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.StandardCells

/-!
# The reading of births over capped configurations

At the concrete cells of dimension one the reading of the boundary of a birth from its halves is
over capped configurations on the signed turns.  Its outer part is read from the configurations
as the vertical curves, and the halves move in their source at the ends of an edge, so only the
values on the faces with the minimum and the family on the cut shape remain to be given.

## Main results

* `TangleGeneral.DimensionOne.exists_reading_over_cappedTurn`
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

variable (k) in
/-- The faces of the halves with the minimum, moved along the edge. -/
abbrev lowerFaces : Sub (halfSource k ⋙ tensorRight (Δ[1] : SSet.{0})) :=
  shiftedHalves (halfLower k).ι

variable (k) in
/-- The boundary of the maximum among these faces. -/
abbrev lowerFacesBoundary : cellEdge k ⟶ (lowerFaces k).toDiagram :=
  halfLowerBoundary k ≫ toShiftedPart (halfFaces k) (halfLower k).ι

variable (k) in
/-- The values at the signed turns next to the values on the faces. -/
abbrev turnsWith {Q : SSet.{0}} (γ : pullback (forgetSign 0 k) (cappedTurn k Z) ⟶ Q) :
    pullback (forgetSign 0 k) (cappedTurn k Z) ⟶ signedTurns k ⊗ Q :=
  lift (pullback.fst (forgetSign 0 k) (cappedTurn k Z)) γ

/-- **The boundary of a birth is read from capped configurations over the signed turns**, given
the values `γ` on the faces with the minimum and the family `z` on the cut shape. -/
theorem exists_reading_over_cappedTurn (hZ : Local.IsTarget Z)
    (γ : pullback (forgetSign 0 k) (cappedTurn k Z) ⟶ mapSpace (lowerFaces k).toDiagram Z)
    (hγa : γ ≫ mapSpace.precomp (lowerFacesBoundary k) Z = signedEnds k Z)
    (hγ : signedFamily (forgetSign 0 k) (minimaSection (configSection_minimumFamily k Z))
        (toPairs Z (isAttached_minimumFamily k).comm) ≫ γ =
      mapSpace.tensorEquiv _ Z (signedTurns k) _ (mapSpace.precomp (lowerReading k) Z))
    (hαy : outerReading k Z ≫
        mapSpace.precomp (Sub.lift ((halfOverlap k).ι ≫ halfPiecesMap k)
          (birthShapeOuter k) fun z ↦ z.2) Z =
      turnsWith k γ ≫ valueAt (overlapShifted k (halfLower k).ι))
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
  have hV : ∀ {d l} (z : ((halfSource k).obj d).obj l), (halfFaces k).Mem z →
      ∃ p, ((halfLower k).ι.app d).app l p = z :=
    fun z hz ↦ ⟨⟨z, halfFaces_le_halfLower k z hz⟩, rfl⟩
  have := mono_halfLower_desc k
  have := mono_shifted (halfLowerBoundary_ι k) hV
  exact exists_reading_of_halves hZ (isAttached_maximumFamily k).comm _
    (signedFamily_minimaSection (configSection_minimumFamily k Z)
      (toPairs Z (isAttached_minimumFamily k).comm) (pullback.lift_fst _ _ _))
    (shifted_comm (halfLowerBoundary_ι k))
    (isLocal_shifted (halfLowerBoundary_ι k) hV (isLocal_halfLower_desc k)) (lowerReading_comp k)
    halfCell_halfReading_maximum γ hγa hγ (pullback.fst _ _) (pullback.lift_fst _ _ _)
    (halfConfigurations_overlap k (halfLower k).ι)
    (outerReading k Z) (signedFamily_outerReading (isAttached_minimumFamily k).comm _) hαy
    hz₀ hz₁ hρ

end TangleGeneral.DimensionOne
