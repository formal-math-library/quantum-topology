/-
Simple arcs, as links in a marked surface.
-/
import Canon.Skein.MulticurveLink

/-!
# Simple arcs

A simple arc of a marked surface is a simple multicurve that consists of one arc.  Like every
simple multicurve it is a link: its two ends, when they lie at one marked point, are
simultaneous.

## Main definitions

* `Published3.IsSimpleArc X`: the link `X` is a simple arc.
-/

open Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published3

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The link `X` in the surface with the set `M` of marked points is a **simple arc**: it is the
link of a simple multicurve whose only curve is an arc.  So this arc joins marked points, does not
cross itself and cuts out no disc, and if both its ends are at one marked point, then neither of
them is above the other.

See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.9
Convention: the surface is any smooth two-dimensional manifold with corners and `M` any set of points, as for `Skein.MulticurveLink`. -/
def IsSimpleArc (X : MulticurveLink I M) : Prop :=
  ∃ (x : MarkedCurve I S M) (hx : IsSimpleMulticurve {x}),
    x.loop = false ∧ X = MulticurveLink.ofSimple {x} hx

end Published3
