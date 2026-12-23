import Canon.Other.Proofs.Lemmas.TQFT.Extended.CircleAlgebra
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.CircleConnected
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Slab
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.OrientedModel
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.UnorientedModel

/-!
# The circles of the two models

In the models of the two presentations the circle made of the coevaluation and the evaluation is
one closed curve.

## Main results

* `Bord2.Oriented.connectedSpace_circle_pointCellData`, for the oriented model.
* `Bord2.Unoriented.connectedSpace_circle_pointModel`, for the unoriented model.
-/

noncomputable section

namespace Canon.Bord2

open CategoryTheory SymmetricMonoidalBicategoryData

/-- The circle made of the elbows of a signed point is connected. -/
theorem Oriented.connectedSpace_circle_pointCellData (a : ℤˣ) :
    ConnectedSpace (MooreBordism.closedManifold (Oriented.pointCellData a).circle).carrier :=
  MooreBordism.connectedSpace_comp_of_isArcs (isArcs_coevaluation a) (isArcs_evaluation a)
    (BordismPoints.carrier_disjUnion_of_diffeo_point (BordismPoints.DiffeoRep.refl _)
      (BordismPoints.DiffeoRep.refl _))

/-- The circle made of the elbows of the point without orientation is connected. -/
theorem Unoriented.connectedSpace_circle_pointModel :
    ConnectedSpace (MooreBordism.curve (Unoriented.coevPoint ≫ Unoriented.evPoint)).carrier :=
  MooreBordism.connectedSpace_comp_of_isArcs (isArcs_coevaluation _) (isArcs_evaluation _)
    (BordismPoints.carrier_disjUnion_of_diffeo_point (BordismPoints.DiffeoRep.refl _)
      (BordismPoints.DiffeoRep.refl _))

end Canon.Bord2
