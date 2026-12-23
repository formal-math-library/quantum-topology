/-
Threaded diagrams of a punctured surface without peripheral components.
-/
import Canon.Skein.ThreadedDiagram
import Canon.Surface.Peripheral

/-!
# Diagrams without peripheral components

The skein of a loop round a puncture is central in the skein algebra of a punctured surface.  So the
loops round the punctures are split off from a diagram, and what is left has no such component.

## Main definitions

* `Published2.IsPeripheralFree w`: no component of the diagram `w` is a loop round a puncture.
-/

open scoped Manifold ContDiff

namespace Published2

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The threaded diagram `w` is *without peripheral components*: none of its curves is a loop round
a puncture of the surface.

See more: fkl-unicity p.25
See more: fkl-dimension-trace p.3
Convention: the surface is a bare space, whose punctures are seen from the loops round them (`Surface.IsPeripheralLoop`); a component with the integer `0` counts as well. -/
def IsPeripheralFree (w : Skein.ThreadedDiagram F) : Prop :=
  ∀ i, ¬ Surface.IsPeripheralLoop (Set.range (w.curves i))

end Published2
