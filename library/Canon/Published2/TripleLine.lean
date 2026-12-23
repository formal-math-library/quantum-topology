import Canon.Published2.SimpleLink.Basic
import Canon.Published2.SimplicialRealization
import Canon.SimplicialComplex.SingularManifold
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Triple lines of a simple polyhedron

The singular points of a simple polyhedron form a graph: its nodes are the true vertices and its
edges are the triple lines.  In a triangulation of the polyhedron a triple line is a path of edges.

## Main definitions

* `Published2.TripleLine.singularGraph K`: the graph of the triple edges of a complex `K`.
* `Published2.TripleLine.IsTrueVertex K v`: the vertex `v` is a true vertex.
* `Published2.TripleLine.IsTripleLine p`: the path `p` of triple edges is a triple line.
-/

namespace Published2.TripleLine

variable {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V)

/-- The *singular graph* of a triangulated simple polyhedron `K`, in its subdivided form: two
vertices are neighbours if the edge between them lies in exactly three triangles.

See more: standard textbooks
Convention: the vertices outside the singular set are isolated nodes. -/
def singularGraph : SimpleGraph V where
  Adj v w := SimpleLink.IsTripleEdge K {v, w}
  symm := ⟨fun v w h => Finset.pair_comm v w ▸ h⟩
  loopless := ⟨fun v h => by simpa using h.1.2⟩

/-- A vertex `v` of a triangulated simple polyhedron `K` is a *true vertex* if its link is
homeomorphic to the complete graph with four vertices.

See more: cmmn-complexity-non-orientable p.3 -/
def IsTrueVertex (v : V) : Prop :=
  Nonempty (SimplicialRealization (K.link {v}) ≃ₜ SimpleLink.tetrahedralGraph)

variable {K}

/-- A path `p` of triple edges of a triangulated simple polyhedron is a *triple line* if it leads
from a true vertex to a true vertex, possibly the same, uses no edge twice and passes no other true
vertex on its way.

See more: standard textbooks
Convention: the line has a direction; a closed triple line without a true vertex is left out. -/
structure IsTripleLine {v w : V} (p : (singularGraph K).Walk v w) : Prop where
  /-- The path has an edge. -/
  length_pos : 0 < p.length
  /-- No edge is used twice. -/
  isTrail : p.IsTrail
  /-- The true vertices are the two ends. -/
  isTrueVertex_iff : ∀ i ≤ p.length, IsTrueVertex K (p.getVert i) ↔ i = 0 ∨ i = p.length

end Published2.TripleLine
