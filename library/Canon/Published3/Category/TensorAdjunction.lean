/-
The tensor product of two adjunctions in a monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Tensor products of adjunctions

In a monoidal bicategory the tensor product of two 1-morphisms with right adjoints has a right
adjoint, the tensor product of the right adjoints.

## Main definition

* `Published3.tensorAdjunction M h h'`: the tensor product of the adjunctions `h` and `h'`.
-/

open CategoryTheory Bicategory

namespace Published3

universe w v u

/-- The **tensor product of two adjunctions** `f ⊣ g` and `f' ⊣ g'` in a monoidal bicategory `M` is
the adjunction `f ⊗ f' ⊣ g ⊗ g'` whose unit and counit are the tensor products of the two units and
of the two counits, up to the constraint cells of `⊗` for composites and identities.

See more: pstragowski-dualizable-objects-bicategories p.28 -/
def tensorAdjunction {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B) {X X' Y Y' : B}
    {f : X ⟶ X'} {g : X' ⟶ X} {f' : Y ⟶ Y'} {g' : Y' ⟶ Y} (h : f ⊣ g) (h' : f' ⊣ g') :
    M.tensorHom f f' ⊣ M.tensorHom g g' :=
  M.tensorAdjunction h h'

end Published3
