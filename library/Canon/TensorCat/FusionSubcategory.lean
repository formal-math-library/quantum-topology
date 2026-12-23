/-
The fusion subcategories of a fusion category.
-/
import Canon.TensorCat.Subcategory

/-!
# Fusion subcategories as objects

`TensorCat.IsFusionSubcategory k P` says of a class `P` of objects of a fusion category that
the full subcategory on `P` is a fusion subcategory. This file bundles the class with that
property, so that the fusion subcategories of `C` form a type.

* `TensorCat.FusionSubcategory k C`: a fusion subcategory of `C`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- A fusion subcategory of a fusion category `C` over a field `k`: a full subcategory, given
by the class `obj` of its objects, that is a tensor subcategory of `C` and contains every
object of `C` that is isomorphic to a direct summand of one of its objects. The conditions on
`obj` are those of `TensorCat.IsFusionSubcategory`.

See more: dgno-braided-fusion-i p.7 -/
structure FusionSubcategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] where
  /-- The class of objects of the subcategory. -/
  obj : ObjectProperty C
  /-- The full subcategory on `obj` is a fusion subcategory. -/
  isFusionSubcategory : IsFusionSubcategory k obj

end TensorCat
