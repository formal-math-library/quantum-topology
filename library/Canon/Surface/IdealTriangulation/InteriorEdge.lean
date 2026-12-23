/-
Interior edges of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation

/-!
# Interior edges of an ideal triangulation

The edges of an ideal triangulation of a punctured surface with boundary are of two kinds: the
boundary edges, which lie in the boundary of the surface, and the others, the interior edges.
In the combinatorial form of `Surface.IdealTriangulation` a boundary edge is a side of a face
that is glued to no other side, and an interior edge is made of two sides glued to each other.

## Main definitions

* `Surface.IdealTriangulation.IsInteriorEdge T e`: the edge `e` is not a boundary edge.
* `Surface.IdealTriangulation.interiorEdgeSet T`: the union of the interior edges.
-/

namespace Surface

namespace IdealTriangulation

/-- The edge `e` of an ideal triangulation is an *interior edge*: it is not one of the boundary
edges.

See more: le-triangular p.29
See more: fock-goncharov-moduli-local-systems p.11
Convention: the surface is the space `S` that carries the triangulation, and the boundary edges are those of `Surface.IdealTriangulation.IsBoundaryEdge`, the edges that are a side only once; they are the edges that lie in the boundary of `S`. -/
def IsInteriorEdge {S : Type*} [TopologicalSpace S] {F E : Type*}
    (T : IdealTriangulation S F E) (e : E) : Prop :=
  ¬ T.IsBoundaryEdge e

/-- The union `E̊` of the interior edges of an ideal triangulation, as a subset of the surface.

See more: le-triangular p.29
See more: fock-goncharov-moduli-local-systems p.11
Convention: the edge of a side is the open arc between its two ideal vertices, as in `Surface.IdealTriangulation.edgeSet`. -/
def interiorEdgeSet {S : Type*} [TopologicalSpace S] {F E : Type*}
    (T : IdealTriangulation S F E) : Set S :=
  ⋃ e : {e : E // T.IsInteriorEdge e}, T.edgeSet e.1

end IdealTriangulation

end Surface
