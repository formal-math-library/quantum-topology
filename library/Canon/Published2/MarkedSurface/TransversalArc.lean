/-
Arcs of a surface with marked points that are transversal to the boundary.
-/
import Canon.Manifold.PointsInward
import Canon.Published2.MarkedSurface.Crossingless

/-!
# Transversal arcs

An arc of a surface with marked points on its boundary is a smooth immersed curve that joins two
marked points, possibly one and the same.  It is transversal if it is not tangent to the boundary
at its ends.

## Main definitions

* `Published2.MarkedSurface.IsTransversalArc c`: the curve `c` is an arc that is transversal to the
  boundary.
-/

open Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The curve `c` of the surface `S` with the set `M` of marked points is a **transversal arc**: an
immersed arc whose two ends are marked points on the boundary of `S`, and which is transversal to
the boundary at its ends.  The arc may meet itself.

See more: costantino-le-stated-skein p.66
See more: muller-skein-cluster-marked-surfaces p.8
Convention: the arc is transversal to the boundary as in the first source; as in the second its ends are marked points, and it meets no marked point between them. -/
structure IsTransversalArc (c : MarkedCurve I S M) : Prop where
  /-- The ends are marked points on the boundary.  So the curve is an arc, as a loop meets no marked
  point. -/
  mem_inter : ∀ t ∈ ({0, 1} : Set ℝ), c.toFun t ∈ M ∩ I.boundary S
  /-- At its ends the arc is not tangent to the boundary. -/
  outward_notMem : ∀ t ∈ ({0, 1} : Set ℝ),
    c.outward t ∉ Manifold.boundaryTangentSpace I (c.toFun t)

end Published2.MarkedSurface
