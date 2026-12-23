import Canon.PrTensor.Presentation.Proofs.Model.TwoExchange
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.OfPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram
import Canon.PrTensor.Presentation.Proofs.Model4.Product.GridTwoLevels

/-!
# Faces of the grid of a product of planes

Read along the two projections and along the product of a pair, the grid of a product of planes
is the grid of each of the three planes, and read along the exchange of the two points it is the
grid of the product with the factors exchanged, on the nose.

## Main results

* `BraidedDualizability.BrTensModel.GridData.pullback_fst_ofProduct`,
  `GridData.pullback_snd_ofProduct`, `GridData.pullback_mul_ofProduct`;
* `BraidedDualizability.BrTensModel.GridData.pullback_swap_ofProduct`.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B C : Plane k P Q}
  (Φ : PlaneProduct A B C)

/-- The plane of an exchanged colour is that of the colour for the exchanged factors. -/
theorem twoPlane_exchange (c : Option TwoPart) :
    twoPlane A B C (TwoPart.exchange c) = twoPlane B A C c := by
  obtain _ | _ | _ | _ := c <;> rfl

namespace GridData

/-- Along a map of subsets that exchanges the two points, the grid of a product is that of the
exchanged product. -/
theorem pullback_ofProduct_of_exchange {φ : ColourMap 2 2}
    (e : ∀ S, twoColour (φ.toFun S) = TwoPart.exchange (twoColour S)) :
    (ofProduct Φ).pullback φ OrderHom.id OrderHom.id = ofProduct Φ.flip :=
  ext_of_levels
    (fun S ↦ (Plane.restrict_id _).trans
      ((congrArg (twoPlane A B C) (e S)).trans (twoPlane_exchange _)))
    (fun p q g ↦ by
      rw [level_pullback, level_ofProduct, level_ofProduct]
      exact LevelData.pullback_ofProduct_of_exchange (Φ.row p q g) e)
    fun i j h ↦ by
      rw [colLevel_pullback, colLevel_ofProduct, colLevel_ofProduct]
      exact LevelData.pullback_ofProduct_of_exchange (Φ.col i j h) e

/-- Along the exchange of the two points the grid of a product is that of the exchanged product. -/
theorem pullback_swap_ofProduct :
    (ofProduct Φ).pullback (colourMap GridDiagram.swapMap) OrderHom.id OrderHom.id =
      ofProduct Φ.flip :=
  pullback_ofProduct_of_exchange Φ fun S ↦ by
    change twoValue (S 1) (S 0) = TwoPart.exchange (twoValue (S 0) (S 1))
    cases S 0 <;> cases S 1 <;> rfl

/-- Read along the first projection the grid of a product is the grid of the first factor. -/
theorem pullback_fst_ofProduct :
    (ofProduct Φ).pullback (colourMap GridDiagram.fstMap) OrderHom.id OrderHom.id = ofPlane A :=
  ((hasCanonicalUnits_ofProduct Φ).pullback _ _ _).eq_ofPlane.trans
    (congrArg ofPlane (show (twoPlane A B C (twoColour ((colourMap GridDiagram.fstMap).toFun
      (fullColour 1)))).restrict OrderHom.id OrderHom.id = A from Plane.restrict_id _))

/-- Read along the second projection the grid of a product is the grid of the second factor. -/
theorem pullback_snd_ofProduct :
    (ofProduct Φ).pullback (colourMap GridDiagram.sndMap) OrderHom.id OrderHom.id = ofPlane B :=
  ((hasCanonicalUnits_ofProduct Φ).pullback _ _ _).eq_ofPlane.trans
    (congrArg ofPlane (show (twoPlane A B C (twoColour ((colourMap GridDiagram.sndMap).toFun
      (fullColour 1)))).restrict OrderHom.id OrderHom.id = B from Plane.restrict_id _))

/-- Read along the product of the pair the grid of a product is the grid of the product. -/
theorem pullback_mul_ofProduct :
    (ofProduct Φ).pullback (colourMap GridDiagram.mulMap) OrderHom.id OrderHom.id = ofPlane C :=
  ((hasCanonicalUnits_ofProduct Φ).pullback _ _ _).eq_ofPlane.trans
    (congrArg ofPlane (show (twoPlane A B C (twoColour ((colourMap GridDiagram.mulMap).toFun
      (fullColour 1)))).restrict OrderHom.id OrderHom.id = C from Plane.restrict_id _))

end GridData

end BraidedDualizability.BrTensModel

end
