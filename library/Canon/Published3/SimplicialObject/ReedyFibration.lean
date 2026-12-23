/-
Reedy fibrations of simplicial spaces.
-/
import Canon.Published3.SimplicialObject.RelativeMatchingMap
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Reedy fibrations of simplicial spaces

The Reedy model structure on simplicial spaces, that is, simplicial objects in simplicial sets, has
the levelwise weak equivalences as weak equivalences and the inclusions as cofibrations. Its
fibrations are the maps whose relative matching maps are Kan fibrations.

## Main definition

* `Published3.IsReedyFibration f`: the map `f` of simplicial spaces is a Reedy fibration.
-/

universe u

open CategoryTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Published3

/-- A map `f : X ⟶ Y` of simplicial spaces is a **Reedy fibration** if for every `n` the map from
`X_n` to the pullback `M_n X ×_{M_n Y} Y_n` is a Kan fibration. Here `M_n X` is the matching object,
the space of maps from the boundary of the `n`-simplex to `X`.

See more: rezk-model-homotopy-theory p.6
Convention: the formula in the source, as we read and formalise it, holds in Lean with `X` and `Y` interchanged; its description of the fibrant objects agrees with the form here. -/
def IsReedyFibration {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n, Fibration (relativeMatchingMap n f)

end Published3
