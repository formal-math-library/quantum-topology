import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The diagonal of a bisimplicial object

A bisimplicial object of a category `C`, for instance a bisimplicial set or a bisimplicial space, is
a simplicial object in the simplicial objects of `C`.

## Main definitions

* `Published2.BisimplicialObject.diagonal C`: the diagonal, as a functor.
-/

universe v u

open CategoryTheory

namespace Published2.BisimplicialObject

/-- The *diagonal* of a bisimplicial object `X` of `C`, as a functor of `X`: the simplicial object
with `X_{n, n}` in degree `n`, on which a map of the simplex category acts in both directions at
once.

See more: schwede-global-homotopy-theory p.740
Convention: `C` is any category, where the source has the category of compactly generated spaces. -/
def diagonal (C : Type u) [Category.{v} C] :
    SimplicialObject (SimplicialObject C) ⥤ SimplicialObject C :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

end Published2.BisimplicialObject
