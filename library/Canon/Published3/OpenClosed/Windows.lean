/-
The windows of an open-closed surface.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Connected.Clopen

/-!
# Windows

The free boundary of an open-closed surface is a compact one-manifold.  Its components are arcs,
which join end points of the intervals of the remaining boundary, and circles.  The circles are the
windows of the surface.

## Main definition

* `Published3.windows F`: the windows of a surface with free boundary `F`.
-/

namespace Published3

/-- The **windows** of an open-closed surface with free boundary `F`: the connected components of
`F` which are homeomorphic to the circle.

See more: lauda-pfeiffer-open-closed-strings p.17
Convention: the set of the windows, which the source counts; a single boundary colour. As `F` is a compact one-manifold, these components are also diffeomorphic to the circle. -/
def windows (F : Type*) [TopologicalSpace F] : Set (ConnectedComponents F) :=
  {c | ∃ x, ConnectedComponents.mk x = c ∧ Nonempty (connectedComponent x ≃ₜ Circle)}

end Published3
