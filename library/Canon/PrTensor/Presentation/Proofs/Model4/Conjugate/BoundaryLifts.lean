import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.InvertibleSides
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.SidesLift
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.BoundaryLifts

/-!
# Boundary lifts in the diagram of strings of Morita grids

In the diagram of strings of Morita grids with canonical units, isomorphisms and strings given on
the boundary of a square over one point lift, keeping the rest of the boundary.

## Main results

* `BraidedDualizability.BrTensModel.moritaGridCondition.hasBoundaryLifts`
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

universe u

namespace moritaGridCondition

/-- The diagram of strings of Morita grids has boundary lifts. -/
theorem hasBoundaryLifts (k : Type u) [Field k] :
    (moritaGridCondition k).stringDiagram.HasBoundaryLifts where
  exists_lift_sides := (moritaGridCondition k).exists_lift_sides_stringDiagram
  exists_lift_ends := (moritaGridCondition k).exists_lift_ends_stringDiagram
  exists_lift_invertible_sides := exists_lift_invertible_sides

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
