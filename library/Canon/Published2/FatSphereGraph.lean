/-
The point set of a graph in the sphere with fat vertices.
-/
import Canon.Surface.EmbeddedSphereGraph

/-!
# Graphs in the sphere with fat vertices

When a graph comes from the arcs in which two punctured surfaces meet, its vertices are the discs
that fill the holes of one of the surfaces. Such a graph is drawn with fat vertices: each vertex is
a closed disc, and the edges are arcs that join the discs.

* `Published2.FatSphereGraph.carrier G r`: the points of the graph `G` with vertices of radius `r`.
-/

open Set Metric

namespace Published2.FatSphereGraph

variable {V D : Type*}

/-- The point set of a graph in the sphere with *fat vertices*: the union of closed discs about the
vertices and of the edges. The disc of a vertex is the disc of radius `r` in the coordinates about
it, in which the edges are radii.

See more: Gordon and Luecke, Knots are determined by their complements (1989), Section 2
Convention: radii `0 ≤ r < 1` are meant, as the coordinates about a vertex cover the open unit disc; an edge is drawn from centre to centre, so its ends lie in the discs; radius `0` leaves the graph with points as vertices. -/
def carrier (G : Surface.EmbeddedSphereGraph V D) (r : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (⋃ v, G.chart v '' closedBall 0 r) ∪ ⋃ d, G.arc d '' Icc 0 1

end Published2.FatSphereGraph
