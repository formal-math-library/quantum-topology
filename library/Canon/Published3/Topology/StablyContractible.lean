/-
Stably contractible pointed spaces.
-/
import Canon.Topology.StableSpace

/-!
# Stably contractible spaces

A pointed space is stably contractible if the stable homotopy category does not distinguish it from
a point.  Such a space need not be contractible: its fundamental group may be perfect.

## Main definitions

* `Published3.IsStablyContractible X`: the pointed space `X` is stably contractible.
-/

universe u

open Topology

namespace Published3

/-- A pointed space is **stably contractible** if it is stably homotopy equivalent to a point, which
means that some iterated reduced suspension of it is contractible.

See more: standard textbooks
Convention: the contraction of the suspension keeps the base point fixed. -/
def IsStablyContractible (X : PointedTopCat.{u}) : Prop :=
  FormalSuspension.StablyEquivalent ⟨X, 0⟩ ⟨PointedTopCat.of PUnit.{u + 1} PUnit.unit, 0⟩

end Published3
