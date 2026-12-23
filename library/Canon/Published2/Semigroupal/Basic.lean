import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup

/-!
# Semigroup categories

A semigroup category is a category with a tensor product and an associativity constraint that
satisfies the pentagon axiom, but without a unit: it is to a monoidal category as a semigroup is to
a monoid.

## Main definitions

* `Published2.Semigroupal.SemigroupCategory C`: the structure of a semigroup category on `C`.
-/

universe v u

open CategoryTheory

namespace Published2.Semigroupal

/-- The structure of a **semigroup category** on a category `C`: a bifunctor `⊗ : C × C ⥤ C` and a
natural isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` that satisfies the pentagon axiom. No unit object
and no unit constraint is given.

See more: egno-tensor-categories p.42 -/
abbrev SemigroupCategory (C : Type u) [Category.{v} C] : Type (max u v) :=
  CategoryTheory.SemigroupCategory C

end Published2.Semigroupal
