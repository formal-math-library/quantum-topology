import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CentralCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectCells
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneSides

/-!
# The planes of central algebras

A central algebra is an edge of the model: the plane of its centred collage, between the planes of
its two braided tensor categories.

## Main definitions

* `BraidedDualizability.BrTensModel.onePlane`: the plane of a central algebra.

## Main results

* `BraidedDualizability.BrTensModel.isMorita_onePlane`: it is Morita.
* `BraidedDualizability.BrTensModel.onePlane_source`,
  `BraidedDualizability.BrTensModel.onePlane_target`: its two ends.
-/

noncomputable section

open CategoryTheory Simplicial Canon.Bridge.PrTensorCells

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {X Y : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg X Y)

/-- The plane on an edge and a point of a central algebra. -/
def onePlane : Plane k (Fin 2) (Fin 1) :=
  (centralCollage C).toPlane

/-- The plane of a central algebra is Morita. -/
theorem isMorita_onePlane : (onePlane C).IsMorita :=
  CentredCollage.isMorita_toPlane _ (TensorCat.isMoritaDiagram_collage (tens C.toTensCat))

/-- The plane of a central algebra begins at that of its first category. -/
theorem onePlane_source :
    (onePlane C).restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id =
      objPlane X (Fin 1) := by
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The plane of a central algebra ends at that of its second category. -/
theorem onePlane_target :
    (onePlane C).restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id =
      objPlane Y (Fin 1) := by
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

end BraidedDualizability.BrTensModel

end
