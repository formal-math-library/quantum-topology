/-
An essential loop: the round circle about a puncture of the half-plane is a multicurve.
-/
import Canon.Skein.DiagramSkein
import Canon.Lemmas.SurfaceDiagram.PuncturedPlane

/-!
# A loop around a puncture is a multicurve

On the half-plane without the point `(2, 0)` the round circle of radius `1` about the puncture
is an essential loop.  So its diagram is a multicurve, whereas the same circle in the whole
half-plane is a trivial loop.

## Main results

* `Skein.SurfaceDiagram.PuncturedPlane.isMulticurve_core`: the diagram of the circle about the
  puncture is a multicurve.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.SurfaceDiagram.PuncturedPlane

/-- The circle about the puncture is a multicurve of the punctured half-plane: it has no
crossing, and it is an essential loop. -/
theorem isMulticurve_core : core.IsMulticurve := by
  refine ⟨crossings_core, ?_⟩
  rintro p hp ⟨γ, hγ, hrange, hnull⟩
  have hconn : IsPreconnected core.carrier := by
    rw [core_carrier, ← range_loop]
    exact isPreconnected_range loop.continuous
  rw [hconn.connectedComponentIn hp, core_carrier, ← range_loop] at hrange
  exact not_nullhomotopic_loop (Circle.nullhomotopic_of_range_eq hγ isEmbedding_loop hrange hnull)

end Skein.SurfaceDiagram.PuncturedPlane
