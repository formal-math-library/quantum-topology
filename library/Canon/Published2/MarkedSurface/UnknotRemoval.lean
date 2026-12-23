import Canon.Published2.MarkedSurface.LoopRemoval
import Canon.Skein.MulticurveLinkRelations

/-!
# Removing an unknot from a link in a marked surface

One of the skein relations of a marked surface compares a link with the same link without one
small circle.  The circle bounds a disc of the surface with nothing in it, and the rest of the link
keeps its strands and the data which of them is on top.

## Main definitions

* `Published2.MarkedSurface.IsUnknotRemoval L L'`: the link `L'` is `L` without one unknot.
-/

open Skein
open scoped Manifold ContDiff

namespace Published2.MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The link `L'` is the link `L` with an **unknot removed**: a loop of `L` that crosses neither
itself nor another curve is taken away, which bounds a disc without marked points and without
points of `L'`; the other strands are those of `L`, and at every point the same ones lie on top.
In the skein algebra the class of `L` is then `-(q ^ 2 + q ^ (-2))` times that of `L'`.

See more: muller-skein-cluster-marked-surfaces p.10
Convention: a link is a transverse multicurve with crossing data, on any smooth surface with corners and with any set `M` of marked points; the small disc of the picture, which holds the unknot and nothing else, is taken to be the disc that the unknot bounds. -/
def IsUnknotRemoval (L L' : MulticurveLink I M) : Prop :=
  L.IsUnknotRemoval L' ∧ IsLoopRemoval M L.carrier L'.carrier 0

end Published2.MarkedSurface
