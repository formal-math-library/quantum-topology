/-
The order of the ends of a tangle by their heights.
-/
import Canon.Published2.SurfaceTangle

/-!
# The height order

The end points of a tangle of a surface that lie over one boundary edge have distinct heights, and
so they are ordered.  Ends over different boundary edges are not compared.

## Main definitions

* `Published2.SurfaceTangle.IsAbove T e f`: the end `e` of the tangle `T` is above the end `f`.
-/

open scoped Manifold ContDiff

namespace Published2.SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*}

/-- The *height order* on the ends of the tangle `T`: the end `e` is above the end `f` if both lie
over the same boundary edge and `e` has the greater height.  An end is a vertical segment, a
connected component of the set of points of `T` over the boundary of the surface, and every point
of `e` is higher than every point of `f`.

See more: le-triangular p.5
See more: costantino-le-stated-skein p.11 -/
def IsAbove (T : SurfaceTangle I S L)
    (e f : ConnectedComponents ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S)) : Prop :=
  ∀ p q : ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S), ConnectedComponents.mk p = e →
    ConnectedComponents.mk q = f →
      q.1.1 ∈ connectedComponentIn (I.boundary S) p.1.1 ∧ q.1.2 < p.1.2

end Published2.SurfaceTangle
