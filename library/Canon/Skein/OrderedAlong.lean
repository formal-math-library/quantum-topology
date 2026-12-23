/-
Stated tangles whose boundary order follows an orientation of the boundary.
-/
import Canon.Skein.MullerBasis
import Canon.Skein.TangleDiagram

/-!
# Tangle diagrams ordered along an orientation of the boundary

The diagram of a tangle in a thickened oriented surface `S × ℝ` inherits an order of its points
on each boundary edge from the heights of the ends of the tangle.  An orientation of the boundary
of `S` gives every edge a direction, and the diagram is ordered along the orientation when this
order follows the directions.  The orientation induced by `S` gives the positive order.

On each edge an orientation of the boundary either is the induced one or is its opposite, so it
is given by a sign for each edge: `1` for the induced direction, `-1` for the opposite one.

## Main definition

* `Skein.StatedTangle.IsOrderedAlong o d T`: `T` is the tangle of an ordered diagram, that is,
  it stands in diagram position and the heights of its ends increase along every boundary edge in
  the direction given by the signs `d`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The stated tangle `T` of the oriented surface `S` is *ordered along* the orientation of the
boundary of `S` with the signs `d`: it is the tangle of a diagram that is ordered for this
orientation, with the order that the heights of `T` induce on the boundary points of the diagram.

Here `d b` is `1` when the orientation agrees on the boundary edge `b` with the direction induced
by the orientation `o` of `S`, and `-1` when it is opposite to it.

* `T` stands in diagram position (`Skein.StatedTangle.IsInDiagramPosition`), so its projection
  is a diagram and no two ends of `T` lie over one boundary point.
* Let `p` and `q` be points of `T` with `p` over a boundary point of the edge `b`.  If `d b = 1`
  and `p.1` comes before `q.1` in the induced direction (`Skein.BoundaryPrecedes`), or `d b = -1`
  and `q.1` comes before `p.1` in this direction, then `p` is lower than `q`.

With all signs `1` this is the positive order.

See more: standard textbooks
See more: costantino-le-stated-skein p.11
See more: le-triangular p.6
Convention: an orientation of the boundary is its sign on each edge against the induced one (outward normal first); a diagram is given by a tangle in diagram position over it, its order by the heights of the ends, as in Costantino–Lê; a punctured bordered surface has no closed boundary circle, so its edges are the components of the boundary and carry orders without cycles; outside that domain, on a closed boundary circle, any two points precede each other and no diagram with two ends there is ordered. -/
def StatedTangle.IsOrderedAlong (o : Manifold.Orientation I S)
    (d : ConnectedComponents (I.boundary S) → ℤˣ) (T : StatedSurfaceTangle I S) : Prop :=
  T.IsInDiagramPosition ∧
  ∀ p ∈ T.1.1, ∀ q ∈ T.1.1, ∀ hp : p.1 ∈ I.boundary S,
    (d (ConnectedComponents.mk ⟨p.1, hp⟩) = 1 → BoundaryPrecedes o p.1 q.1 → p.2 < q.2) ∧
    (d (ConnectedComponents.mk ⟨p.1, hp⟩) = -1 → BoundaryPrecedes o q.1 p.1 → p.2 < q.2)

end Skein
