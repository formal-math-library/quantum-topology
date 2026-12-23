/-
The restriction of an automorphism of the identity functor to a full subcategory.
-/
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.NatIso

/-!
# Restricting a twist to a full subcategory

A full subcategory of a braided monoidal category inherits the braiding; a twist `θ` of the
ambient category is inherited as well, as the automorphism of the identity functor of the
subcategory with the same components: `TensorCat.restrictTwist P θ`.
-/

open CategoryTheory

universe v u

namespace TensorCat

variable {C : Type u} [Category.{v} C]

/-- The restriction of an automorphism `θ` of the identity functor of `C` to the full
subcategory of the objects with the property `P`: the automorphism of the identity functor of
the subcategory whose component at an object is the component of `θ` at that object of `C`.
For a twist or a ribbon structure `θ` this is the twist or ribbon structure that the
subcategory inherits.

See more: muger-structure-modular-categories p.1 -/
def restrictTwist (P : ObjectProperty C) (θ : 𝟭 C ≅ 𝟭 C) :
    𝟭 P.FullSubcategory ≅ 𝟭 P.FullSubcategory :=
  NatIso.ofComponents (fun X => P.isoMk (θ.app X.obj))
    (fun {X Y} f => by
      ext
      exact θ.hom.naturality f.hom)

end TensorCat
