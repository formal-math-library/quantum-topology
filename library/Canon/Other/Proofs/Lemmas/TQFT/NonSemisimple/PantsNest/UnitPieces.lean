import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Bands

/-!
# Round pants with a ball in the right hole

In the right hole of the round pants lies a ball with one arc that leaves the two marked points
along their radii and has one lowest point; in the left hole lies the identity cylinder of a
sphere as the shell between the radii `1/4` and `1`.

## Main definitions

* `Canon.RoundPants.holeArc`, `Canon.RoundPants.holeArcField`: the arc of the ball with its field.
* `Canon.RoundPants.unitPicture`: the pants with the shell and the ball.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.RoundPants

open Skein (RibbonPicture RibbonPoint SpacePicture)
open Skein.RibbonExamples (framedPoint)
open DecoratedSurface (gradingSphere gradingColour)

/-- The arc of the ball in the right hole: across from the left to the right marked point, down
along their radii. -/
def holeArc (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planePoint (2 + 4 / 5 * (t + step t - 1)) (3 / 5 * (1 - bend t))

/-- The field of the arc: to its left, near the ends the distance from the centre times the vector
of the marked point. -/
def holeArcField (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (8 / 5 * (1 - bend t)) • planeFraming (deriv holeArc t)

variable (r : ℕ) [r.AtLeastTwo]

/-- The picture of the ball in the right hole. -/
def holeArcPicture :
    SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  ({d | ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧ d = (framedPoint (holeArc t) (holeArcField t),
    framedPoint (holeArc t) (a • deriv holeArc t), gradingColour r 0 0)}, ∅)

/-- The round pants with the shell of degree `l` in the left hole and the ball in the right one. -/
def unitPicture (l : ℤ) :
    SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  (((RibbonPicture.ofGraph (gradingSphere r l).identityCylinder.graph).map
      (fun q : (gradingSphere r l).identityCylinder.Carrier ↦ shellMap (-2) q)).union
    (holeArcPicture r)).union ((RibbonPicture.ofGraph (graph l 0 r)).map domain.val)

end Canon.RoundPants

end
