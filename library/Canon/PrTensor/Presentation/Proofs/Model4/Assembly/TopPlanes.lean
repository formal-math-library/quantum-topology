import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.CenteredTriangle
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.InducedPlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.Product.CodedPlaneProducts

/-!
# The sides of the planes of cells

The plane of a centered bimodule category has the planes of its two central algebras on one pair
of opposite sides and those of the two braided tensor categories on the other; the morphism of
planes of a centered functor is the identity on all four sides.

## Main results

* `BraidedDualizability.BrTensModel.bimodPlane_left`, `bimodPlane_right`, `bimodPlane_source`,
  `bimodPlane_target`: the sides of the plane.
* `BraidedDualizability.BrTensModel.centeredPlaneHomFunctor_left`,
  `centeredPlaneHomFunctor_source` and their analogues: the sides of the morphism.
-/

noncomputable section

open CategoryTheory Simplicial Canon.Bridge.PrTensorCells

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

/-- The plane of a centered bimodule category begins at that of its first braided category. -/
theorem bimodPlane_left (M : PrTensor.CenteredBimod C D) :
    (bimodPlane M).restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id =
      objPlane A (Fin 2) := by
  rw [SimplexCategory.δ_one_eq_const]
  exact (centeredCollage M).toPlane_source

/-- The plane of a centered bimodule category ends at that of its second braided category. -/
theorem bimodPlane_right (M : PrTensor.CenteredBimod C D) :
    (bimodPlane M).restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id =
      objPlane B (Fin 2) := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact (centeredCollage M).toPlane_target

/-- Along the second direction the plane of a centered bimodule category begins at that of its
source. -/
theorem bimodPlane_source (M : PrTensor.CenteredBimod C D) :
    (bimodPlane M).restrict OrderHom.id (SimplexCategory.δ (1 : Fin 2)).toOrderHom =
      onePlane C := by
  rw [SimplexCategory.δ_one_eq_const]
  exact ((centeredCollage M).toPlane_restrict _).symm.trans
    (congrArg CentredCollage.toPlane (centeredCollage_source M))

/-- Along the second direction the plane of a centered bimodule category ends at that of its
target. -/
theorem bimodPlane_target (M : PrTensor.CenteredBimod C D) :
    (bimodPlane M).restrict OrderHom.id (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
      onePlane D := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact ((centeredCollage M).toPlane_restrict _).symm.trans
    (congrArg CentredCollage.toPlane (centeredCollage_target M))

variable {M N : PrTensor.CenteredBimod C D}

/-- The morphism of planes of a centered functor is the identity at the first braided category. -/
theorem centeredPlaneHomFunctor_left (f : M ⟶ N) :
    HEq (((centeredPlaneHomFunctor M N).obj f).restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom
        OrderHom.id) (PlaneHom.id (objPlane A (Fin 2))) := by
  rw [SimplexCategory.δ_one_eq_const]
  exact CentredCollage.Hom.toPlaneHom_source _

/-- The morphism of planes of a centered functor is the identity at the second braided
category. -/
theorem centeredPlaneHomFunctor_right (f : M ⟶ N) :
    HEq (((centeredPlaneHomFunctor M N).obj f).restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom
        OrderHom.id) (PlaneHom.id (objPlane B (Fin 2))) := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact CentredCollage.Hom.toPlaneHom_target _

/-- The morphism of planes of a centered functor is the identity at the first central algebra. -/
theorem centeredPlaneHomFunctor_source (f : M ⟶ N) :
    HEq (((centeredPlaneHomFunctor M N).obj f).restrict OrderHom.id
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom) (PlaneHom.id (onePlane C)) := by
  rw [SimplexCategory.δ_one_eq_const]
  exact centeredPlaneHom_source f

/-- The morphism of planes of a centered functor is the identity at the second central algebra. -/
theorem centeredPlaneHomFunctor_target (f : M ⟶ N) :
    HEq (((centeredPlaneHomFunctor M N).obj f).restrict OrderHom.id
        (SimplexCategory.δ (0 : Fin 2)).toOrderHom) (PlaneHom.id (onePlane D)) := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact centeredPlaneHom_target f

end BraidedDualizability.BrTensModel

end
