/-
Locally path-connected spaces.
-/
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Locally path-connected spaces

A topological space is locally path-connected when each of its points has arbitrarily small open
path-connected neighbourhoods.

## Main definitions

* `Topology.IsLocallyPathConnected Y`: every neighbourhood of every point of `Y` contains an open
  path-connected set around that point.

The tests compare it with Mathlib's class `LocallyPathConnectedSpace`.
-/

namespace Topology

/-- A topological space `Y` is *locally path-connected* if for every point `y` of `Y` and every
neighbourhood `U` of `y` there is an open set `V` with `y ∈ V ⊆ U` that is path-connected: any
two points of `V` are joined by a path lying in `V`.

See more: standard textbooks -/
def IsLocallyPathConnected (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ (y : Y) (U : Set Y), U ∈ nhds y → ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ IsPathConnected V

end Topology
