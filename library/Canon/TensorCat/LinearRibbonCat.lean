import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Linear ribbon categories, as objects

A ribbon category that is linear over a commutative ring `k` is a `k`-linear monoidal category
with a `k`-bilinear tensor product, in which every object has a dual, together with a braiding
`c` and a ribbon structure: a natural automorphism `θ` of the identity functor with
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` and `(θ_X)^* = θ_{X^*}`.

The structure `TensorCat.LinearRibbonCat k` collects a type of objects with all of these data,
so that a construction can return a ribbon category: the category with its linear structure,
tensor product and duals is given by Mathlib's classes, the conditions on the twist are those
of `TensorCat.IsRibbon`.

## Main definitions

* `TensorCat.LinearRibbonCat k`: a ribbon category that is linear over `k`, as one object.
-/

universe v w u

namespace TensorCat

open CategoryTheory MonoidalCategory

-- intended to be used with explicit universe parameters
set_option linter.checkUnivs false in
/-- A **ribbon category that is linear over a commutative ring `k`**, as one object: a type of
objects with the structure of a category whose morphisms between two objects form a
`k`-module, composition being `k`-bilinear, with a tensor product that is `k`-bilinear on
morphisms, in which every object has a dual, with a braiding `c` and a ribbon structure `θ`: a
natural automorphism of the identity functor, with components `θ_X : X ⟶ X`, such that
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` and `(θ_X)^* = θ_{X^*}`.

Convention: linear means `k`-modules of morphisms with bilinear composition, direct sums are not asked; a right dual `Xᘁ`, with `Xᘁ ⊗ X ⟶ 𝟙` and `𝟙 ⟶ X ⊗ Xᘁ`, is recorded for each object, the condition on the twist being the same for every choice; the braiding supplies the left duals.

See more: standard textbooks -/
structure LinearRibbonCat (k : Type u) [CommRing k] where
  /-- The type of the objects. -/
  Obj : Type v
  /-- The morphisms and their composition. -/
  [category : Category.{w} Obj]
  /-- The morphisms between two objects form an abelian group, composition being biadditive. -/
  [preadditive : Preadditive Obj]
  /-- The morphisms between two objects form a `k`-module, composition being `k`-bilinear. -/
  [linear : Linear k Obj]
  /-- The tensor product, with its unit object and its associativity and unit constraints. -/
  [monoidal : MonoidalCategory Obj]
  /-- The tensor product of morphisms is additive in each variable. -/
  [monoidalPreadditive : MonoidalPreadditive Obj]
  /-- The tensor product of morphisms is `k`-linear in each variable. -/
  [monoidalLinear : MonoidalLinear k Obj]
  /-- Every object has a right dual. -/
  [rightRigid : RightRigidCategory Obj]
  /-- The braiding `c`. -/
  [braided : BraidedCategory Obj]
  /-- The twist `θ`: a natural automorphism of the identity functor. -/
  twist : 𝟭 Obj ≅ 𝟭 Obj
  /-- The twist is a ribbon structure: it is a balancing transformation and commutes with
  duals. -/
  isRibbon : IsRibbon twist

namespace LinearRibbonCat

variable {k : Type u} [CommRing k] (C : LinearRibbonCat.{v, w} k)

/-- The category structure on the objects of a linear ribbon category. -/
instance : Category.{w} C.Obj := C.category

/-- The additive structure on the morphisms of a linear ribbon category. -/
instance : Preadditive C.Obj := C.preadditive

/-- The `k`-linear structure on the morphisms of a linear ribbon category. -/
instance : Linear k C.Obj := C.linear

/-- The tensor product of a linear ribbon category. -/
instance : MonoidalCategory C.Obj := C.monoidal

/-- The tensor product of a linear ribbon category is additive on morphisms. -/
instance : MonoidalPreadditive C.Obj := C.monoidalPreadditive

/-- The tensor product of a linear ribbon category is `k`-linear on morphisms. -/
instance : MonoidalLinear k C.Obj := C.monoidalLinear

/-- The right duals of a linear ribbon category. -/
instance : RightRigidCategory C.Obj := C.rightRigid

/-- The braiding of a linear ribbon category. -/
instance : BraidedCategory C.Obj := C.braided

end LinearRibbonCat

end TensorCat
