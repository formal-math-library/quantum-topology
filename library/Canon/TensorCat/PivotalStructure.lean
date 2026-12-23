import Canon.TensorCat.Pivotal

/-!
# Pivotal structures

A pivotal structure on a rigid monoidal category is an isomorphism of monoidal functors from the
identity functor to the double dual functor: a family of isomorphisms `a_X : X ≅ X**`, natural
in `X`, with `a_{X ⊗ Y} = a_X ⊗ a_Y` once `(X ⊗ Y)**` is identified with `X** ⊗ Y**`. A category
may have several pivotal structures, or none. A rigid monoidal category with a chosen pivotal
structure is a pivotal category, `CategoryTheory.PivotalCategoryB`.

## Main definitions

* `CategoryTheory.doubleDualFunctor C`: the double dual functor of `C`.
* `CategoryTheory.PivotalStructure C`: the pivotal structures on `C`.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The double dual functor of a right rigid monoidal category: it sends an object `X` to its
double dual `Xᘁᘁ` and a morphism `f` to the mate `fᘁᘁ` of its mate. -/
def doubleDualFunctor : C ⥤ C where
  obj X := ((Xᘁ : C)ᘁ : C)
  map f := rightAdjointMate (rightAdjointMate f)
  map_id X := by rw [rightAdjointMate_id, rightAdjointMate_id]
  map_comp f g := by rw [comp_rightAdjointMate, comp_rightAdjointMate]

/-- A pivotal structure on a rigid monoidal category `C`: a natural isomorphism `a` from the
identity functor of `C` to the double dual functor that is monoidal, which means that
`a_{X ⊗ Y}` is `a_X ⊗ a_Y` when the double dual of `X ⊗ Y` is identified with the tensor product
of the double duals of `X` and `Y` by the canonical comparison morphism.

See more: egno-tensor-categories p.91
See more: bdsv-modular-categories-bordism p.34
See more: dgno-braided-fusion-i p.10
Convention: duals are Mathlib's right duals `Xᘁ`, and only these are required of `C`; the source takes a rigid category, with duals on both sides, and a right rigid category with a pivotal structure has left duals as well. -/
structure PivotalStructure where
  /-- The natural isomorphism `a` from the identity functor to the double dual functor. -/
  iso : 𝟭 C ≅ doubleDualFunctor C
  /-- The isomorphism `a` is compatible with the tensor product. -/
  tensor : ∀ X Y : C,
    iso.hom.app (X ⊗ Y) ≫ doubleDualTensorHom X Y = iso.hom.app X ⊗ₘ iso.hom.app Y

end CategoryTheory
