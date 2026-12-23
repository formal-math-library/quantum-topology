/-
States that increase in the order of the heights of the ends.
-/
import Canon.Skein.BoundaryTangle

/-!
# Increasing states of boundary ordered diagrams

The points of a boundary ordered tangle diagram on each boundary edge are ordered, and such a
diagram is given by a tangle over it whose ends have their heights in this order.  A state is
increasing when it does not decrease in this order, `-` being smaller than `+`: on each edge all
ends with the state `+` are above all ends with the state `-`.

For the state to increase along the direction of the boundary, whatever the heights, see
`Skein.StatedTangle.IsIncreasinglyStated`; for a positively ordered diagram the two agree.

## Main definition

* `Skein.StatedTangle.HasIncreasingState T`: the state of `T` increases with the height on every
  boundary edge.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The state of the stated tangle `T` is *increasing* in the boundary order given by the
heights of its ends: if the end `q` of `T` is at least as high as the end `p` on the same
boundary edge, a connected component of the boundary, then the state at `q` is at least the
state at `p`.  The states `+` and `-` are the units `1` and `-1` of `ℤ`, compared as integers.

See more: le-triangular p.9
See more: costantino-le-stated-skein p.15
See more: le-triangular p.9
See more: costantino-le-stated-skein p.15
Convention: a diagram is given by a tangle over it, higher end = greater point. An end is a vertical segment; over one edge two ends have disjoint height intervals, distinct end points there having distinct heights, so any points of two ends compare as the ends do. States: 1, -1 in ℤ. S: any manifold with boundary. -/
def StatedTangle.HasIncreasingState (T : StatedSurfaceTangle I S) : Prop :=
  ∀ l l' : ℤˣ, ∀ p ∈ T.1.2 l, ∀ q ∈ T.1.2 l',
    connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 →
      p.2 ≤ q.2 → (l : ℤ) ≤ l'

end Skein
