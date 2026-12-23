import Canon.TangleGeneral.DimensionOne.Proofs.Curves
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.OuterSlices
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Shape
import Canon.TangleGeneral.Generation.Proofs.BirthPath.Export

/-!
# The zigzag on the outer part of the shape

With the signed turns as parameters, the zigzag on the shape of a birth is on the outer part the
outer part as vertical curves.

## Main results

* `TangleGeneral.DimensionOne.whiskerRight_zigzagShape_outer`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (regularCurves_le_minimaCurves minimaCurves_le_maximaCurves
  smoothSignedTurnSet)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (k : ℕ)

/-- **On the outer part of the shape the zigzag is the outer curves.** -/
theorem whiskerRight_zigzagShape_outer :
    Functor.whiskerRight
        (Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k)))
        (tensorRight (signedTurns k)) ≫
      zigzagShape (smoothSignedTurnSet 0 k).ι
        (Generation.BirthPath.hasSmoothStarts_smoothSignedTurnSet k) =
      (outerCurves k ≫ Sub.homOfLE (regularCurves_le_minimaCurves k)) ≫
        Sub.homOfLE (minimaCurves_le_maximaCurves k) := by
  refine NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun L ↦ ?_))
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact Subtype.ext (marked_eq_outerCurves z _ (fun _ ↦ le_rfl) rfl (fun _ ↦ rfl) _)

end TangleGeneral.DimensionOne
