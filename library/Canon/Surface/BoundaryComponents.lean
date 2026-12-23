/-
The number of boundary components of a surface.
-/
import Canon.TopManifold.Boundary
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen

/-!
# Boundary components of a surface

The boundary `∂S` of a compact surface `S` is a finite disjoint union of circles, the boundary
components of `S`, and their number is written `|∂S|`.  A disc has one, an annulus two, a Möbius
band one, a closed surface none.

The boundary is the intrinsic one, `TopManifold.boundary 2 S`: the points of `S` at which `S`
looks like a closed half-plane around a point of its edge.  Nothing refers to a space containing
the surface.  For a surface properly embedded in a 3-manifold `M`, the boundary of the surface is
its intersection with the boundary of `M`.

## Main definitions

* `Surface.numBoundaryComponents S`: the number of connected components of the boundary of `S`.
-/

namespace Surface

/-- The number `|∂S|` of boundary components of a surface `S`: the number of connected components
of the boundary `∂S` of `S`, with its subspace topology.  Here `∂S = TopManifold.boundary 2 S` is
the set of the points of `S` that a chart onto an open subset of the closed half-plane sends to
the bounding line.

For a compact surface the boundary is a finite disjoint union of circles and this is the number
of those circles; it is `0` for a closed surface.

See more: kalfagianni-tran-knot-cabling p.3
Convention: the surface is any topological space, its boundary being the set of its points with a half-plane chart around them that sends them to the edge; the value is `0` when the boundary has infinitely many components. -/
noncomputable def numBoundaryComponents (S : Type*) [TopologicalSpace S] : ℕ :=
  Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 S))

end Surface
