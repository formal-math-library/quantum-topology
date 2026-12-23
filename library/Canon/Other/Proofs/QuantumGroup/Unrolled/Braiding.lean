import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Braiding
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of the weight modules of the unrolled quantum group of `sl₂`

The flip after Ohtsuki's R-matrix is a braiding of the category of weight modules.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The braiding `x ⊗ y ↦ τ (R (x ⊗ y))` of two weight modules. -/
def braiding (X Y : UnrolledWeightModule r) : X ⊗ Y ≅ Y ⊗ X :=
  ObjectProperty.isoMk _ <| FinDimModule.isoMk
    (((LinearEquiv.ofBijective (rMatrixAction X.obj Y.obj)
      ((Module.End.isUnit_iff _).1 (isUnit_rMatrixAction X.property Y.property))).trans
      (TensorProduct.comm ℂ X.obj Y.obj)).toFGModuleCatIso)
    fun u => rMatrixBraiding_comm X.property Y.property u

/-- The braiding by the R-matrix satisfies the axioms of a braided category. It is registered as
an instance with the twist in `Canon.QuantumGroup.Unrolled.Ribbon`. -/
@[instance_reducible]
def rMatrixBraidedCategory : BraidedCategory (UnrolledWeightModule r) where
  braiding := braiding
  braiding_naturality_right X {Y Z} f := by
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext ?_))
    exact LinearMap.ext fun t => rMatrixBraiding_natural (𝟙 X.obj) f.hom X.property Y.property t
  braiding_naturality_left {X Y} f Z := by
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext ?_))
    exact LinearMap.ext fun t => rMatrixBraiding_natural f.hom (𝟙 Z.obj) X.property Z.property t
  hexagon_forward X Y Z := by
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext ?_))
    refine TensorProduct.ext (TensorProduct.ext ?_)
    exact linearMap_ext_of_iSup X.property.1 fun μ x hx =>
      linearMap_ext_of_iSup Y.property.1 fun ν y hy =>
        linearMap_ext_of_iSup Z.property.1 fun ρ z hz =>
          rMatrixBraiding_forward Y.property hx hy hz
  hexagon_reverse X Y Z := by
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext ?_))
    exact TensorProduct.ext <| linearMap_ext_of_iSup X.property.1 fun μ x hx =>
      TensorProduct.ext <| linearMap_ext_of_iSup Y.property.1 fun ν y hy =>
        linearMap_ext_of_iSup Z.property.1 fun ρ z hz =>
          rMatrixBraiding_reverse Y.property hx hy hz

end Canon.UnrolledWeightModule
