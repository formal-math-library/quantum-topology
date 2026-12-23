import Canon.Published3.PolyhedralGluing.Vertex
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Boundary patterns on gluings of polyhedra

When a 3-manifold is cut along one surface after the other, the boundary curves of the surfaces
leave a graph in the boundary. It is kept as a boundary pattern.

## Main definitions

* `Published3.PolyhedralGluing.IsBoundaryEdge`: an edge lies in the boundary.
* `Published3.PatternedGluing`: polyhedra glued along faces, with a boundary pattern.
-/

namespace Published3

variable {D : Type*} [Finite D]

/-- The edge of the dart `d` lies in the **boundary** of the manifold: it is an edge of a face that
is not glued. The darts on one edge of the manifold come from each other by passing to the other
face of a polyhedron at the edge and by passing to the polyhedron on the other side of a face.

Original citation: Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds.
See more: standard notion (Purcell, Hyperbolic Knot Theory, arXiv:2002.12652 (after Lienhardt, 1994)) -/
def PolyhedralGluing.IsBoundaryEdge (G : PolyhedralGluing D) (d : D) : Prop :=
  ∃ s ∈ Subgroup.closure {G.flip, G.glue}, G.glue (s d) = s d

/-- A gluing of polyhedra with a **boundary pattern** that is a subcomplex: a graph made of edges
and vertices in the boundary of the manifold. It is given by the set `pattern` of the darts on its
edges and by the set of its vertices, some of which may be isolated.

See more: coward-lackenby-upper-bound p.36
See more: coward-lackenby-upper-bound p.26
Convention: a vertex of the graph may have any valence. -/
structure PatternedGluing (D : Type*) [Finite D] extends PolyhedralGluing D where
  /-- The darts on the edges of the boundary pattern. -/
  pattern : Set D
  /-- The vertices of the boundary pattern. -/
  patternVertices : Set toPolyhedralGluing.Vertex
  flip_mem_pattern {d : D} : d ∈ pattern → flip d ∈ pattern
  glue_mem_pattern {d : D} : d ∈ pattern → glue d ∈ pattern
  isBoundaryEdge {d : D} : d ∈ pattern → toPolyhedralGluing.IsBoundaryEdge d
  vertexOf_mem {d : D} : d ∈ pattern → toPolyhedralGluing.vertexOf d ∈ patternVertices
  /-- The vertices lie in the boundary: each is a corner of a face that is not glued. -/
  exists_glue_eq {v : toPolyhedralGluing.Vertex} :
    v ∈ patternVertices → ∃ d, glue d = d ∧ toPolyhedralGluing.vertexOf d = v

end Published3
