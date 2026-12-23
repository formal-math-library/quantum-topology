/-
Isotopy of the tangles of a marked surface.
-/
import Canon.Skein.BoundaryTangle

/-!
# Isotopy of the tangles of a marked surface

Let `S` be a surface with a set `P` of marked points on its boundary.  A `P`-tangle is a framed
tangle in `S × ℝ` whose end points lie on the vertical lines over marked points, where the framing
is vertical (`Skein.MarkedTangle`).  It may be moved through `P`-tangles.  An end point then slides
along its line; it cannot leave the line or pass another end point on it.

## Main definition

* `Published2.MarkedTangle.IsIsotopic`: isotopy of `P`-tangles.
-/

open scoped Manifold ContDiff

namespace Published2.MarkedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {P : Set S}

/-- Two `P`-tangles are **isotopic** when one can be moved to the other through `P`-tangles:
finitely many smooth families of `P`-tangles lead from `T` to `T'`, each run through forwards or
backwards.

See more: le-triangular p.28
Convention: the motions are smooth families of bands; as `P`-tangles carry neither an orientation nor a numbering, an isotopy may reverse and permute components. -/
def IsIsotopic (T T' : Skein.MarkedTangle I P) : Prop :=
  Relation.EqvGen Skein.StatedTangle.IsotopicB T T'

end Published2.MarkedTangle
