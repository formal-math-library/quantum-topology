/-
The biadjunction of a 1-morphism and its chosen adjoint.
-/
import Canon.CategoryTheory.Bicategory.Biadjunction
import Canon.Published2.PlanarPivotal.LeftAdjunction

/-!
# The biadjunction of a 1-morphism and its adjoint in a planar pivotal 2-category

The chosen adjoint `f*` of a 1-morphism `f` of a planar pivotal 2-category is adjoint to `f` on both
sides.

## Main definitions

* `Published2.PlanarPivotal.biadjunction P f`: the biadjunction of `f` and `f*`.
-/

namespace Published2.PlanarPivotal

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] (P : PlanarPivotal B)

/-- The biadjunction of a 1-morphism `f` of a planar pivotal 2-category and its chosen adjoint `f*`.
The adjunction `f ⊣ f*` is the chosen one, and `f* ⊣ f` is the chosen adjunction of `f*`, since
`f** = f`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.48 -/
def biadjunction {a b : B} (f : a ⟶ b) : Biadjunction f (P.dual f) where
  leftAdj := leftAdj P f
  rightAdj := P.adj f

end Published2.PlanarPivotal
