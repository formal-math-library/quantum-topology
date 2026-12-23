/-
The group of isomorphism classes of invertible objects of a monoidal category.
-/
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The group of invertible objects

The isomorphism classes of invertible objects of a monoidal category form a group under the
tensor product. It is the group of units of Mathlib's monoid `Skeleton C` of isomorphism classes
of objects; in a braided category it is abelian, and in a fusion category finite.

* `TensorCat.InvertibleClasses C`: this group.
-/

namespace TensorCat

open CategoryTheory

universe v u

/-- The **group of invertible objects** of a monoidal category `C`: the isomorphism classes of
the objects that have an inverse for the tensor product, with `[X] [Y] = [X ⊗ Y]` and `[𝟙_ C]` as
unit, namely the units of the monoid of isomorphism classes of objects.

See more: bbc-spin-modular-categories p.3
Convention: stated for every monoidal category, where an inverse is asked on both sides; for a braided category, as in the source, one side suffices and the group is abelian. -/
abbrev InvertibleClasses (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type u :=
  (Skeleton C)ˣ

end TensorCat
