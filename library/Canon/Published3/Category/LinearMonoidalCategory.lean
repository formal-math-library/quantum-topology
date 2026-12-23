/-
Linear monoidal categories over a commutative ring.
-/
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Linear monoidal categories over a commutative ring

A monoidal category is linear over a commutative ring `R` when its sets of morphisms are `R`-modules
and composition and the tensor product of morphisms are `R`-bilinear.

## Main definitions

* `Published3.LinearMonoidalCategory R`: a monoidal category linear over `R`, with its objects.
-/

namespace Published3

open CategoryTheory

universe w v u

-- the universes of the objects and of the morphisms occur together, as for `CategoryTheory.Cat`
set_option linter.checkUnivs false in
/-- A **monoidal category that is linear over a commutative ring** `R`: a type of objects with a
category structure whose sets of morphisms are `R`-modules, composition being `R`-bilinear, and with
a monoidal structure whose tensor product of morphisms is `R`-bilinear.

See more: standard textbooks -/
structure LinearMonoidalCategory (R : Type w) [CommRing R] where
  /-- The type of objects. -/
  carrier : Type u
  /-- The morphisms, the identities and the composition. -/
  [category : Category.{v} carrier]
  /-- The addition of morphisms, for which composition is additive in each variable. -/
  [preadditive : Preadditive carrier]
  /-- The multiplication of morphisms by elements of `R`, for which composition is bilinear. -/
  [linear : Linear R carrier]
  /-- The tensor product, the unit object and their structure isomorphisms. -/
  [monoidalCategory : MonoidalCategory carrier]
  /-- The tensor product of morphisms is additive in each variable. -/
  [monoidalPreadditive : MonoidalPreadditive carrier]
  /-- The tensor product of morphisms is linear over `R` in each variable. -/
  [monoidalLinear : MonoidalLinear R carrier]

namespace LinearMonoidalCategory

variable {R : Type w} [CommRing R] (A : LinearMonoidalCategory.{w, v, u} R)

instance : CoeSort (LinearMonoidalCategory.{w, v, u} R) (Type u) := ⟨carrier⟩

instance : Category.{v} A := A.category

instance : Preadditive A := A.preadditive

instance : Linear R A := A.linear

instance : MonoidalCategory A := A.monoidalCategory

instance : MonoidalPreadditive A := A.monoidalPreadditive

instance : MonoidalLinear R A := A.monoidalLinear

end LinearMonoidalCategory

end Published3
