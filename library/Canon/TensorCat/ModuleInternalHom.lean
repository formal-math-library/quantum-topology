/-
The internal Hom of two objects of a module category over a fusion category.
-/
import Canon.TensorCat.InternalHom

/-!
# The internal Hom of two objects of a module category

Let `M` be a module category over a fusion category `C`, with the action written `Z ⊙ₗ X`.  For
two objects `X` and `Y` of `M`, the morphisms `Z ⊙ₗ X ⟶ Y` of `M` form a contravariant functor of
the object `Z` of `C`.  The internal Hom of `X` and `Y` is an object of `C` that represents this
functor; it is unique up to a unique isomorphism.

## Main definition

* `TensorCat.ModuleInternalHom C X Y`: an internal Hom of the objects `X` and `Y` of a category
  on which `C` acts.  It is `TensorCat.InternalHom C X Y`, the notion used for the internal
  endomorphism algebras, under the name and in the setting of module categories over fusion
  categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

/-- An *internal Hom* of two objects `X` and `Y` of a module category `M` over `C`: an object
`obj` of `C` that represents the functor sending an object `Z` of `C` to the set of morphisms
`Z ⊙ₗ X ⟶ Y` of `M`.  It comes with the bijections `homEquiv Z` between the morphisms
`Z ⊙ₗ X ⟶ Y` of `M` and the morphisms `Z ⟶ obj` of `C`, which are natural in `Z`.

See more: standard textbooks
See more: egno-tensor-categories p.164
Convention: a term is one representation (unique up to a unique isomorphism; existence not asserted). Wider than the source: `C` is any monoidal category with a left action on a category `M`, as representability needs nothing else; a fusion category with a module category is the source's case. -/
abbrev ModuleInternalHom (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂}
    [Category.{v₂} M] [MonoidalLeftAction C M] (X Y : M) : Type (max u₁ v₁ v₂) :=
  InternalHom C X Y

end TensorCat
