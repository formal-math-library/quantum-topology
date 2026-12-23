import Canon.Skein.SimpleMulticurveClass

/-!
# Multicurves without crossings

A multicurve in a surface with marked points is crossingless when no two of its strands meet
outside the marked points.  A transverse multicurve is simple when it is crossingless and has no
contractible curve.

## Main definitions

* `Published2.MarkedSurface.IsCrossingless X`: the multicurve `X` has no crossing.
-/

open Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The multicurve `X` in the surface `S` with the set `M` of marked points is **crossingless**:
no point outside `M` lies on two different strands of `X`.  So two curves of `X` meet at marked
points only, and a curve of `X` meets itself at most at a marked point.

See more: muller-skein-cluster-marked-surfaces p.8
Convention: curves are those of `Skein.HomotopicMulticurves.MarkedCurve`, on any smooth surface with corners and any marked set; the source counts the crossings of a transverse multicurve, here `X` need not be transverse: a tangency outside `M` is a crossing, and a curve occurring twice crosses its copy. -/
def IsCrossingless (X : Multiset (MarkedCurve I S M)) : Prop :=
  ∀ p ∉ M, (multicurveStrands X p).Subsingleton

end Published2.MarkedSurface
