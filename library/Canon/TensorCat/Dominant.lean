/-
Dominant (surjective) functors: every simple object of the target is contained in a value.
-/
import Mathlib.CategoryTheory.Simple

/-!
# Dominant functors

A tensor functor `F` between multi-fusion categories is called surjective, or dominant, when
every simple object of the target is contained in `F T` for some object `T` of the source,
that is, is isomorphic to a subobject of `F T`.

`TensorCat.IsDominant F` says this of a functor `F` to a category with zero morphisms.  In a
category that is not semisimple the condition is stronger than `TensorCat.IsSurjective`, which
asks for subquotients of the values instead of subobjects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

/-- A functor `F : C ⥤ D` is dominant, or surjective, when every simple object `X` of `D` is
contained in `F T` for some object `T` of `C`: there is a monomorphism from `X` to `F T`, so
that `X` is isomorphic to a subobject of `F T`.

Convention: the functor may be any functor to a category with zero morphisms; in the source it is a tensor functor between multi-fusion categories that sends the unit object to the unit object.

See more: standard textbooks -/
def IsDominant {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasZeroMorphisms D] (F : C ⥤ D) : Prop :=
  ∀ X : D, Simple X → ∃ (T : C) (i : X ⟶ F.obj T), Mono i

end TensorCat
