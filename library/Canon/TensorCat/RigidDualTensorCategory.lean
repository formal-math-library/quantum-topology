/-
The dual tensor category of a module category, with the adjoints of its objects as duals.
-/
import Canon.TensorCat.DualTensorCategory
import Canon.Lemmas.TensorCat.ModuleEndDuals

/-!
# The dual tensor category `C*_M` as a rigid monoidal category

Let `C` be a rigid linear monoidal category over a field `k` that acts bilinearly on a
`k`-linear category `M`. The right exact `C`-module endofunctors of `M` form the linear
monoidal category `Fun_C(M, M)` of `Canon.TensorCat.DualTensorCategory`, with composition as
tensor product. When each of them has a left adjoint and a right exact right adjoint, these
adjoints are module endofunctors and are its duals, with the unit and the counit of the
adjunction as coevaluation and evaluation: `Fun_C(M, M)` is rigid. The dual tensor category is
this linear monoidal category together with these duals.

## Main definitions

* `TensorCat.rigidDualTensorCat k C M`: the dual tensor category `C*_M`, the linear monoidal
  category `Fun_C(M, M)` together with the rigid structure in which duals are adjoints.
* `TensorCat.rigidDualTensorCat.toModuleEnd k C M`: the functor that reads its objects and
  morphisms as module endofunctors and their morphisms.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

namespace ModuleEnd

variable {k C M} [RigidCategory C] [∀ F : ModuleEnd k C M, F.toFunctor.IsRightAdjoint]
  [∀ F : ModuleEnd k C M, F.toFunctor.IsLeftAdjoint]
  [∀ F : ModuleEnd k C M, PreservesFiniteColimits F.toFunctor.rightAdjoint]

/-- The left adjoint of the functor under a module endofunctor `F`, with the module structure
that the adjunction gives it, as a right dual of `F`: the coevaluation `𝟙 ⟶ F ⊗ L` is the unit
of the adjunction and the evaluation `L ⊗ F ⟶ 𝟙` is its counit. -/
@[instance_reducible]
noncomputable def hasRightDualOfIsRightAdjoint (F : ModuleEnd k C M) : HasRightDual F where
  rightDual := F.leftAdjoint (Adjunction.ofIsRightAdjoint F.toFunctor)
  exact := F.exactPairingLeftAdjoint (Adjunction.ofIsRightAdjoint F.toFunctor)

/-- The right adjoint of the functor under a module endofunctor `F`, with the module structure
that the adjunction gives it, as a left dual of `F`: the coevaluation `𝟙 ⟶ G ⊗ F` is the unit
of the adjunction and the evaluation `F ⊗ G ⟶ 𝟙` is its counit. -/
@[instance_reducible]
noncomputable def hasLeftDualOfIsLeftAdjoint (F : ModuleEnd k C M) : HasLeftDual F where
  leftDual := F.rightAdjoint (Adjunction.ofIsLeftAdjoint F.toFunctor)
  exact := F.exactPairingRightAdjoint (Adjunction.ofIsLeftAdjoint F.toFunctor)

variable (k C M) in
/-- The rigid structure of the category of module endofunctors of `M` when the functors under
them have left adjoints and right exact right adjoints: the duals of a module endofunctor are
its adjoints. -/
@[instance_reducible]
noncomputable def rigidCategoryOfAdjoints : RigidCategory (ModuleEnd k C M) where
  rightDual := hasRightDualOfIsRightAdjoint
  leftDual := hasLeftDualOfIsLeftAdjoint

end ModuleEnd

variable [ActionLinear k C M] [RigidCategory C]
  [∀ F : ModuleEnd k C M, F.toFunctor.IsRightAdjoint]
  [∀ F : ModuleEnd k C M, F.toFunctor.IsLeftAdjoint]
  [∀ F : ModuleEnd k C M, PreservesFiniteColimits F.toFunctor.rightAdjoint]

/-- The dual tensor category `C*_M` with its duals. The first component is the linear monoidal
category `Fun_C(M, M)` of right exact `C`-module endofunctors of `M` under composition,
`F ⊗ G = F ∘ G`. The second is the rigid structure given by adjoints: the functor under the
right dual `Fᘁ` is the left adjoint `L` of the functor under `F`, with the unit `𝟭 ⟶ F ∘ L` as
coevaluation and the counit `L ∘ F ⟶ 𝟭` as evaluation, and the functor under the left dual `ᘁF`
is the right adjoint `G`, with `𝟭 ⟶ G ∘ F` and `F ∘ G ⟶ 𝟭`; both adjoints carry the module
structures that the adjunctions give them.

See more: egno-tensor-categories p.172
See more: egno-tensor-categories p.171
Convention: the source's left dual is Mathlib's right dual `Fᘁ`; `C` is any rigid linear monoidal category and `M` any module category whose right exact module endofunctors have left adjoints and right exact right adjoints, as they do for a finite exact `M` with `C` having enough projectives. -/
noncomputable def rigidDualTensorCat : Σ A : LinearMonoidalCat k, RigidCategory A :=
  ⟨dualTensorCat k C M, ModuleEnd.rigidCategoryOfAdjoints k C M⟩

/-- The duals of `C*_M`: the second component of `rigidDualTensorCat k C M`. -/
noncomputable instance rigidDualTensorCat.instRigidCategory :
    RigidCategory (rigidDualTensorCat k C M).1 :=
  (rigidDualTensorCat k C M).2

/-- The functor that reads `C*_M` as the category of module endofunctors: an object goes to the
right exact module endofunctor of `M` that it is, a morphism to the morphism of module
endofunctors that it is. -/
def rigidDualTensorCat.toModuleEnd : (rigidDualTensorCat k C M).1 ⥤ ModuleEnd k C M where
  obj F := F
  map f := f

end TensorCat
