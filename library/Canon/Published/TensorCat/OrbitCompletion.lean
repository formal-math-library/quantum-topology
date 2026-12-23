/-
The idempotent completion of the orbit category of a category with a group action.
-/
import Canon.Published.TensorCat.OrbitCategory
import Mathlib.CategoryTheory.Idempotents.Karoubi

/-!
# The completed orbit category

Let a group `A` act on a preadditive category `C`, for example the group of characters of a finite
abelian group `G`, by tensoring with the objects of a subcategory of `C` equivalent to that of the
representations of `G`. The idempotent completion of the orbit category of `C` is then the
de-equivariantization of `C` by `G`: an object of `C` that is fixed by a subgroup of `A` can split
in it into smaller objects.

## Main definitions

* `Published.TensorCat.OrbitCategory.completedFunctor C A`: the canonical functor from `C` to the
  idempotent completion of its orbit category.
-/

namespace Published.TensorCat.OrbitCategory

open CategoryTheory

universe w v u

variable (C : Type u) [Category.{v} C] [Preadditive C] (A : Type w) [AddGroup A] [HasShift C A]
  [∀ a : A, (shiftFunctor C a).Additive]

/-- The canonical functor from a category `C` with an action of a group `A` to the idempotent
completion of its orbit category. It sends an object to itself, with the identity as idempotent,
and a morphism to the same morphism in the orbit category.

See more: standard notion (Müger, Galois theory for braided tensor categories and the modular closure)
See more: dgno-braided-fusion-i p.37 -/
noncomputable def completedFunctor : C ⥤ Idempotents.Karoubi (OrbitCategory C A) :=
  functor C A ⋙ Idempotents.toKaroubi _

end Published.TensorCat.OrbitCategory
