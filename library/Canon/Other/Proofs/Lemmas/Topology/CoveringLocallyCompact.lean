import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Covering.Basic

/-!
# Coverings of locally compact spaces

A covering is a local homeomorphism, so the total space is locally compact when the base is.
-/

open Set Topology

namespace Canon

/-- The total space of a covering of a locally compact space is locally compact. -/
theorem locallyCompactSpace_of_isCoveringMap {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [LocallyCompactSpace M] {p : X → M} (hp : IsCoveringMap p) : LocallyCompactSpace X :=
  letI : ChartedSpace M X :=
    { atlas := range fun z ↦ (hp.isLocalHomeomorph z).choose
      chartAt := fun z ↦ (hp.isLocalHomeomorph z).choose
      mem_chart_source := fun z ↦ (hp.isLocalHomeomorph z).choose_spec.1
      chart_mem_atlas := fun z ↦ mem_range_self z }
  ChartedSpace.locallyCompactSpace M X

end Canon
