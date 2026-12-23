/-
The depth of a vertex of a pointed graph, and its even and odd vertices.
-/
import Canon.PrincipalGraph.Pointed
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Depth in a pointed graph

A principal graph of a subfactor is a pointed graph.  The distance from the distinguished vertex
sorts its vertices into levels, and the parity of the level tells bimodules over one factor from
bimodules over two.

## Main definitions

* `Published2.PointedGraph.depth G v`: the distance from the base vertex of `G` to `v`.
* `Published2.PointedGraph.evenVertices G`, `Published2.PointedGraph.oddVertices G`: the vertices
  of even and of odd depth.
-/

namespace Published2.PointedGraph

universe u

variable {V : Type u}

/-- The *depth* of the vertex `v` of the pointed graph `G`: the distance from the distinguished
vertex of `G` to `v`, that is, the least number of edges of a walk between the two.

See more: jones-morrison-snyder-index-5 p.7
Convention: the depth is `∞` if no walk joins the two vertices, which does not happen in a principal graph, as it is connected. -/
noncomputable def depth (G : PointedGraph V) (v : V) : ℕ∞ :=
  (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).edist G.base v

/-- The *even vertices* of a pointed graph, those of even depth.

See more: jones-morrison-snyder-index-5 p.7 -/
def evenVertices (G : PointedGraph V) : Set V :=
  {v | ∃ n : ℕ, Even n ∧ depth G v = n}

/-- The *odd vertices* of a pointed graph, those of odd depth.

See more: jones-morrison-snyder-index-5 p.7 -/
def oddVertices (G : PointedGraph V) : Set V :=
  {v | ∃ n : ℕ, Odd n ∧ depth G v = n}

end Published2.PointedGraph
