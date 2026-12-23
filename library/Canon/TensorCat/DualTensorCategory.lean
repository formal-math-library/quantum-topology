/-
The dual tensor category of a module category, as a linear monoidal category.
-/
import Canon.TensorCat.LinearMonoidalCat
import Canon.TensorCat.ModuleEnd
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The dual tensor category `C*_M`

Let `C` be a linear monoidal category over a field `k` that acts bilinearly on a `k`-linear
category `M`. The right exact `C`-module endofunctors of `M`, with the natural transformations
of module functors between them, form the category `Fun_C(M, M)`; composition of functors
makes it a linear monoidal category, the dual tensor category `C*_M` of `C` relative to `M`.
Dual objects in `C*_M` are adjoint functors, with the coevaluation as unit and the evaluation
as counit of the adjunction.

## Main definitions

* `TensorCat.dualTensorCat k C M`: the linear monoidal category `C*_M`. Its objects are the
  module endofunctors `TensorCat.ModuleEnd k C M`, and `F ⊗ G` is the composite `F ∘ G`.
* `TensorCat.dualTensorCat.toModuleEnd k C M`: the functor that reads the objects and the
  morphisms of `C*_M` as module endofunctors and their morphisms.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The dual tensor category `C*_M` of a `k`-linear monoidal category `C` relative to a
`k`-linear category `M` on which `C` acts bilinearly: the monoidal category `Fun_C(M, M)` of
right exact `C`-module endofunctors of `M` with composition of functors as tensor product,
`F ⊗ G = F ∘ G`, and the identity functor as unit object. Its morphisms are the natural
transformations that commute with the module structures, added and scaled objectwise.

Convention: `C` is any linear monoidal category and `M` any linear category with a bilinear action, where the source takes an exact module category over a multitensor category; there every object has adjoints as duals, so rigidity is a property of this monoidal category and is no part of its data.

See more: egno-tensor-categories p.171
See more: egno-tensor-categories p.172
See more: egno-tensor-categories p.171 -/
def dualTensorCat : LinearMonoidalCat k where
  carrier := ModuleEnd k C M

/-- The functor that reads the dual tensor category `C*_M` as the category of module
endofunctors: an object goes to the right exact module endofunctor of `M` that it is, a morphism
to the morphism of module endofunctors that it is. -/
def dualTensorCat.toModuleEnd : dualTensorCat k C M ⥤ ModuleEnd k C M where
  obj F := F
  map f := f

end TensorCat
