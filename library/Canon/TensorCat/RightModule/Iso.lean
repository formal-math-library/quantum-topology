import Canon.TensorCat.RightModule

/-!
# Isomorphisms of right modules

An isomorphism of the underlying objects of two right modules over an algebra in a monoidal
category that commutes with the actions is an isomorphism of right modules.

## Main definitions

* `TensorCat.RightMod.isoMk`: isomorphisms of right modules from isomorphisms in `C`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace RightMod

variable {A : C} [MonObj A]

/-- An isomorphism of right modules from an isomorphism of the underlying objects that commutes
with the actions. -/
def isoMk {M N : RightMod A} (e : M.X ≅ N.X) (h : M.act ≫ e.hom = e.hom ▷ A ≫ N.act) :
    M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

end RightMod

end TensorCat
