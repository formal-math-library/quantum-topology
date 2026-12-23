/-
Tensor products of a family of objects along words.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Ordered tensor products along words

An assignment of an object of a monoidal category to every letter gives an object to every word.

## Main definitions

* `Skein.tensorWord f s`: the ordered tensor product of the `f c`, `c` in `s`.
* `Skein.isTensorWord f`: the objects isomorphic to such a product.
-/

universe u v w

open CategoryTheory MonoidalCategory

namespace Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w}

/-- The ordered tensor product of the objects `f c`, `c` running through the word, bracketed to
the right; the empty word gives the unit object.

See more: kuperberg-spiders p.19
Convention: any family of objects of any monoidal category; bracketed to the right, ending in the unit object. -/
def tensorWord (f : α → C) : List α → C
  | [] => 𝟙_ C
  | c :: s => f c ⊗ tensorWord f s

/-- The full subcategory on the tensor products of the objects `f c`: the objects isomorphic to
one of them.

See more: kuperberg-spiders p.11
Convention: any family of objects of any monoidal category; closed under isomorphism. -/
def isTensorWord (f : α → C) : ObjectProperty C := fun X =>
  ∃ s, Nonempty (X ≅ tensorWord f s)

end Skein
