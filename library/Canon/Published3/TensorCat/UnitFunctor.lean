/-
The unit functor from vector spaces to a linear monoidal category.
-/
import Canon.Lemmas.Links3.TensorCat.Copower
import Canon.Lemmas.PrTensor.UnitFunctor
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The unit functor of a tensor category

Every `k`-linear tensor category `A` with small coproducts receives a canonical monoidal functor
from the category of all vector spaces over `k`. It sends `V` to the sum `V ⊗ 𝟙` of copies of the
unit object indexed by a basis of `V`.

## Main definitions

* `Published3.TensorCat.unitFunctor k A`: the unit functor, with its monoidal structure.
-/

universe u

namespace Published3.TensorCat

open CategoryTheory Limits MonoidalCategory Opposite

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [HasCoproducts.{u} A]

/-- The **unit functor** `V ↦ V ⊗ 𝟙` from the vector spaces over `k` to a `k`-linear monoidal
category `A` with small coproducts: the left adjoint of the functor `Hom(𝟙, -)`. So the morphisms
from `V ⊗ 𝟙` to `X` are the linear maps from `V` to the space of morphisms `𝟙 ⟶ X`.

See more: standard textbooks -/
noncomputable def unitFunctor : ModuleCat.{u} k ⥤ A :=
  ((linearCoyoneda k A).obj (op (𝟙_ A))).leftAdjoint

/-- The unit functor is monoidal, `(V ⊗ W) ⊗ 𝟙 ≅ (V ⊗ 𝟙) ⊗ (W ⊗ 𝟙)`, when the tensor product of `A`
is linear in each variable and preserves small colimits in the first one. -/
noncomputable instance unitFunctor.monoidal [MonoidalPreadditive A] [MonoidalLinear k A]
    [∀ X : A, PreservesColimitsOfSize.{u, u} (tensorRight X)] : (unitFunctor k A).Monoidal :=
  Functor.Monoidal.transport ((PrTensorLemmas.unitAdjunction k A).leftAdjointUniq
    (Adjunction.ofIsRightAdjoint ((linearCoyoneda k A).obj (op (𝟙_ A)))))

end Published3.TensorCat
