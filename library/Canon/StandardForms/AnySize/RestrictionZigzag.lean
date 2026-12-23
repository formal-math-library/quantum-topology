import Canon.CobordismLurie.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# The natural map of the universal property of the functor category

The natural map from the coherent transformations `A × E → C` to the coherent maps
`E → Fun⊗(A, C)` restricts a transformation along the cells of `E`. A point of `E_k` gives a map
`Δ(k) → E`, which need not factor through the walking cell `Θ(k)`, so the natural map is a zigzag
with one backward map.

## Main definitions

* `StandardForms.AnySize.restrictionZigzag A C E`: the zigzag, as a cospan.
-/

universe u

open CategoryTheory Limits HigherCat CobordismLurie

namespace StandardForms.AnySize

/-- The natural map from the space of homotopy coherent transformations `A × E → C` of
`Γ`-objects, with `E` constant in `Γ`, to the space of homotopy coherent maps from `E` to the
functor category `Fun⊗(A, C)`, as a zigzag. The first map restricts a transformation along the
maps `Δ(k) → E` that classify the points of the levels `E_k`. The second map points backwards: it
reads a transformation `A × Θ(k) → C` on `Δ(k)`, along the quotient map `Δ(k) → Θ(k)`.

See more: standard textbooks
Convention: the zigzag is a cospan of simplicial sets, with the transformations on the left and the maps into the functor category on the right. -/
def restrictionZigzag {n : ℕ} (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) : WalkingCospan ⥤ SSet.{u} :=
  cospan (restrictAlongSimplices A C E) (toUncollapsedMaps A C E)

end StandardForms.AnySize
