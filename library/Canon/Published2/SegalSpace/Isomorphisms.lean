import Canon.HigherCat.HomotopyFiberProduct
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The space of isomorphisms of a Segal space

Three composable arrows `f`, `g`, `h` with `g f` and `h g` homotopic to identity arrows are an
isomorphism `f` with its inverse `g`. In a simplicial space they are the tetrahedra with two
contracted edges.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat

namespace Published2

variable (X : SimplicialObject SSet.{u})

/-- The homotopy fibre product of `X₃` and `X₀ × X₀` over `X₁ × X₁`, along the edges `{0, 2}` and
`{1, 3}` of a tetrahedron and the degenerate edges at two points. For a Segal space `X` it is the
derived space of maps to `X` from the nerve of the category with two objects and an isomorphism
between them.

See more: calaque-scheimbauer-infinity-n-cobordisms p.7 -/
noncomputable def isoSpace : SSet.{u} :=
  hoPullback
    (lift (X.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
      (X.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op))
    (X.σ 0 ⊗ₘ X.σ 0)

/-- The isomorphism itself, as an arrow: the edge `{0, 1}` of the tetrahedron. -/
noncomputable def isoSpace.arrow : isoSpace X ⟶ X _⦋1⦌ :=
  hoPullback.fst _ _ ≫ X.map (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)).op

end Published2
