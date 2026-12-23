/-
The local clockwise sign of two half-edges at a vertex of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.HalfEdge
import Mathlib.Logic.Relation

/-!
# The clockwise sign of two half-edges at a vertex

In a triangulation of a marked surface whose marked points lie on the boundary, the half-edges
incident to a marked point are linearly ordered: going around the marked point inside the
surface, from the boundary to the boundary.  The local clockwise sign compares the positions of
two half-edges in this order.  Summed over the marked points and over the half-edges of two
edges, the local signs give the entry of the vertex matrix of the triangulation at these edges.

## Main definitions

* `Surface.IdealTriangulation.IsClockwiseTo`: a half-edge is clockwise to another one at a
  common vertex.
* `Surface.IdealTriangulation.clockwiseSign`: the local clockwise sign of two half-edges at a
  vertex.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The half-edge `a` is *clockwise to* the half-edge `b` at a common vertex.  The corners of
the faces at a vertex on the boundary form a chain, each corner `(g, m)` being followed
counterclockwise by the corner `(f, k)` whose side `k`, which starts at the vertex, is glued to
the side `m + 2` of `g`, which ends there.  The half-edges at the vertex are, in
counterclockwise order, the starting halves of the sides that start at the corners of the
chain, followed by the ending half of the side that ends at the last corner.  So `a` is
clockwise to `b` when `a` is the starting half of the side that starts at a corner `c` and `b`
is the ending half of the side that ends at a corner `c'` reached from `c` by going
counterclockwise through zero or more corners. -/
def IsClockwiseTo (a b : T.HalfEdge) : Prop :=
  ∃ c c' : F × Fin 3, Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c c' ∧
    T.halfEdge c.1 c.2 false = a ∧ T.halfEdge c'.1 (c'.2 + 2) true = b

open Classical in
/-- The *local clockwise sign* `P_p(a', b')` of two half-edges `a'`, `b'` at a vertex `p` of an
ideal triangulation all of whose vertices lie on the boundary of the surface.  When `a'` and
`b'` are both incident to `p`, it is `1` if `a'` is clockwise to `b'` at `p` and `-1` if `a'`
is counterclockwise to `b'`, that is if `b'` is clockwise to `a'`; here the surface is seen
from the side from which the sides `0, 1, 2` of every face follow each other counterclockwise.
When `a'` or `b'` is not incident to `p`, it is `0`.

See more: le-quantum-teichmuller-trace-map p.9
See more: le-quantum-teichmuller-trace-map p.10; le-quantum-teichmuller-trace-map p.9 ; le-quantum-teichmuller-trace-map p.10
Convention: the sides `0, 1, 2` of a face are listed counterclockwise, as in `Surface.IdealTriangulation`; outside the source's setting, two half-edges of one edge are compared as any others, a half-edge and itself have the sign `0`, and at a vertex in the interior every sign is `0`. -/
noncomputable def clockwiseSign (p : T.Vertex) (a b : T.HalfEdge) : ℤ :=
  if a.vertex = p ∧ b.vertex = p then
    (if T.IsClockwiseTo a b then 1 else 0) - (if T.IsClockwiseTo b a then 1 else 0)
  else 0

end Surface.IdealTriangulation
