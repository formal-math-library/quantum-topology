import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Sets.Opens

/-!
# The interval of heights of a thickened surface
-/

namespace Canon

/-- The open interval `(0, 1)` of heights, by which a surface is thickened.

-/
abbrev openUnitInterval : TopologicalSpace.Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩

end Canon
