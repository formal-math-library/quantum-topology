/-
The compact-open topology on the group of isometries of a metric space.
-/
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Isometry

/-!
# The compact-open topology on isometries

The isometries of one metric space onto another are continuous maps, so they carry the topology
induced from the compact-open topology of continuous maps.

## Main definition

* `IsometryEquiv.compactOpenTopology X Y`
-/

namespace IsometryEquiv

/-- The compact-open topology on the bijective isometries from `X` to `Y`: the topology induced by
their inclusion in the space of continuous maps with its compact-open topology.

See more: standard textbooks
Convention: only the topology of the maps is used, not that of their inverses. -/
@[reducible]
def compactOpenTopology (X Y : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y] :
    TopologicalSpace (X ≃ᵢ Y) :=
  TopologicalSpace.induced (fun g => (⟨g, g.continuous⟩ : C(X, Y))) inferInstance

end IsometryEquiv
