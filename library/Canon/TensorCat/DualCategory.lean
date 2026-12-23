/-
The dual category of a finite semisimple module category, with adjoints as duals.
-/
import Canon.TensorCat.DualTensorCategory
import Canon.Lemmas.TensorCat.ModuleEndRigidData

/-!
# The dual category `C*_M` of a finite semisimple module category

Let `C` be a rigid linear monoidal category over a field `k` that acts bilinearly on a finite
semisimple `k`-linear abelian category `M`. The dual tensor category `Fun_C(M, M)` of
`Canon.TensorCat.DualTensorCategory`, whose objects are the module endofunctors of `M` and whose
tensor product is composition, is then rigid: every module endofunctor has a left and a right
adjoint, these are module endofunctors, and they are its duals, with the unit and the counit of
the adjunction as coevaluation and evaluation. The dual category is this linear monoidal
category together with these duals.

## Main definitions

* `TensorCat.dualCategory k C M`: the dual category `C*_M`, a linear monoidal category together
  with a rigid structure on it.
* `TensorCat.dualCategory.toModuleEnd k C M`: the functor that reads its objects and morphisms
  as module endofunctors and their morphisms.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v u

variable (k : Type v) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] (M : Type u) [Category.{v} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsFiniteAbelian k M]
  [IsSemisimple M]

/-- The dual category `C*_M` of a rigid linear monoidal category `C` with respect to a finite
semisimple linear abelian category `M` on which it acts bilinearly: the linear monoidal
category `Fun_C(M, M)` together with its duals. The first component is `dualTensorCat k C M`:
the objects are the linear `C`-module functors `M ⥤ M`, the morphisms are the natural
transformations of module functors, the tensor product is composition, `F ⊗ G = F ∘ G`, and the
unit object is the identity functor. The second component is the rigid structure in which
duals are adjoints (`ModuleEnd.rigidCategoryOfIsSemisimple`): the right dual `Fᘁ` is the left
adjoint of the functor under `F`, with the module structure that the adjunction gives it, the
evaluation `Fᘁ ⊗ F ⟶ 𝟙` is the counit and the coevaluation `𝟙 ⟶ F ⊗ Fᘁ` is the unit; the left
dual `ᘁF` is the right adjoint, with the counit as evaluation `F ⊗ ᘁF ⟶ 𝟙` and the unit as
coevaluation `𝟙 ⟶ ᘁF ⊗ F`.

See more: standard textbooks
Convention: the source's left dual `F*`, with `F* ⊗ F ⟶ 𝟙`, is Mathlib's right dual `Fᘁ`; `C` is any rigid linear monoidal category, and `M` need not be indecomposable; the adjoints are Mathlib's chosen ones, and any dual of an object is isomorphic to the chosen one. -/
noncomputable def dualCategory : Σ A : LinearMonoidalCat k, RigidCategory A :=
  ⟨dualTensorCat k C M, ModuleEnd.rigidCategoryOfIsSemisimple k C M⟩

/-- The duals of the dual category `C*_M`: the second component of `dualCategory k C M`. -/
noncomputable instance dualCategory.instRigidCategory : RigidCategory (dualCategory k C M).1 :=
  (dualCategory k C M).2

/-- The functor that reads the dual category `C*_M` as the category of module endofunctors: an
object goes to the linear module endofunctor of `M` that it is, a morphism to the morphism of
module endofunctors that it is. -/
def dualCategory.toModuleEnd : (dualCategory k C M).1 ⥤ ModuleEnd k C M where
  obj F := F
  map f := f

end TensorCat
