import Mathlib.Data.Set.Card

/-!
# Fat wedges in products of pointed spaces

The skeleta of a torus, the wedge sum of finitely many pointed spaces and the fat wedge are cut out
of a product by one condition: how many coordinates are away from the base point.

## Main definitions

* `Published2.PointedSpace.fatWedge b d`: the points of the product with at most `d` coordinates
  different from the base points `b`.
-/

open Set

namespace Published2.PointedSpace

/-- The **generalized fat wedge** of finitely many pointed spaces: the subspace of the product of
the spaces `X i` that consists of the points with at most `d` coordinates different from the base
points `b i`.  For `d = 1` it is the wedge sum of the `X i`, and for one less than the number of
spaces it is the fat wedge.  In the torus, a product of circles, it is the `d`-skeleton of the
product cell structure whose only vertex is the base point.

See more: standard textbooks
Convention: `d` counts the coordinates off the base point, not those at the base point -/
def fatWedge {ι : Type*} [Finite ι] {X : ι → Type*} (b : ∀ i, X i) (d : ℕ) : Set (∀ i, X i) :=
  {x | {i | x i ≠ b i}.ncard ≤ d}

end Published2.PointedSpace
