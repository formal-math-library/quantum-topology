import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectCells
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TrivialPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneLemmas

/-!
# The trivial plane is the plane of vector spaces

On one point the trivial plane, which a grid has over no colour, is the plane of the braided
tensor category of vector spaces, so that vector spaces label the unit.

## Main results

* `BraidedDualizability.BrTensModel.trivialPlane_eq_objPlane`
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable (k : Type u) [Field k]

/-- On one point the trivial plane is the plane of vector spaces. -/
theorem trivialPlane_eq_objPlane (Q : Type) [Preorder Q] :
    trivialPlane k (Fin 1) Q = objPlane (PrTensor.BrTensCat.vect k) Q := by
  refine Plane.ext_of_heq (fun _ _ _ ↦ rfl) (fun g g' ↦ heq_of_eq ?_) (fun p ↦ HEq.rfl)
    (fun {p q r s} g g' g'' {i j} h => HEq.rfl) (fun {p q} g {i j} h => HEq.rfl)
    (fun {p q} g {i j} h => HEq.rfl)
  refine CollageProduct.ext_of_heq rfl (fun {i j l} h h' X Y X' Y' ↦ heq_of_eq (Iso.ext ?_))
    fun i ↦ heq_of_eq (Iso.ext ?_)
  · exact copowerInterchange_trivial h h' X Y X' Y'
  · exact congrArg Iso.inv (Iso.ext (unitIso_tensorCopower (𝟙_ (code k).Obj)))

end BraidedDualizability.BrTensModel

end
