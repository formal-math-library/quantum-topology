import Canon.Published.TensorCat.OrbitCategory
import Mathlib.Data.ZMod.Defs

/-!
# Odd morphisms of the orbit category of an involution

An involution of a preadditive category `C`, such as `X ↦ X ⊗ Z` for an object `Z` of a tensor
category with `Z ⊗ Z ≅ 𝟙`, is an action of the group with two elements. A morphism from `X` to `Y`
in its orbit category is a pair of a morphism `X ⟶ Y` and a morphism `X ⟶ Y⟦1⟧` of `C`. The pairs
whose first morphism is zero are the odd morphisms. They make the orbit category a category
enriched in `ℤ/2`-graded groups, the quotient by a fermion when `Z` is one.

* `Published.TensorCat.OrbitHom.IsOdd f`: the morphism `f` of the orbit category is odd.
-/

namespace Published.TensorCat.OrbitHom

open CategoryTheory

universe v u

/-- A morphism of the orbit category of `C` by an action of the group with two elements is **odd**
when its untwisted component, a morphism `X ⟶ Y⟦0⟧` of `C`, is zero. It is then given by a morphism
`X ⟶ Y⟦1⟧`. The zero morphism is odd.

See more: standard textbooks -/
def IsOdd {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C (ZMod 2)] {X Y : C}
    (f : OrbitHom (ZMod 2) X Y) : Prop :=
  f 0 = 0

end Published.TensorCat.OrbitHom
