/-
Trivial monoidal categories.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Simple

/-!
# Trivial fusion categories

Every fusion category contains the multiples of its unit object, that is the finite direct sums
of copies of it.  They form a fusion subcategory, a copy of the category of finite-dimensional
vector spaces.  A fusion category is trivial when it has no other objects.

## Main definition

* `Published3.IsTrivialFusion C`: the unit object of `C` is simple and every object of `C` is a
  multiple of the unit object.
-/

namespace Published3

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

/-- A monoidal category is a trivial fusion category when its unit object is simple and every
object is a multiple of the unit object: it is isomorphic to the direct sum of `n` copies of the
unit object for some `n`, which may be `0`.

The definition asks nothing else of the category. For a semisimple category it says that the unit
object is simple and that every simple object is isomorphic to it. For a fusion category over a
field it says that the category is tensor equivalent to the category of finite-dimensional vector
spaces.

See more: dno-structure-witt-group p.4 -/
class IsTrivialFusion (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C] :
    Prop where
  /-- The unit object is simple. -/
  simple_unit : Simple (𝟙_ C)
  /-- Every object is a direct sum of copies of the unit object. -/
  exists_iso (X : C) : ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ C),
    Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

end Published3
