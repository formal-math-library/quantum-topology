import Canon.Published3.Tangle.BundleCrossing

/-!
# The tetrahedral tangle

The tetrahedral graph has four vertices, any two of which are joined by an edge.  Cut open at its
vertices, it is a tangle of six arcs, whose ends are grouped in four triples.  With vectors of the
multiplicity spaces at the vertices, its value is the `6j`-symbol.  In the chain-mail link of a
triangulated three-manifold one such tangle stands for each tetrahedron: its arcs belong to the
edges of the tetrahedron and its triples to the faces.

## Main definitions

* `SlicedTangle.tetrahedral`: the tetrahedral tangle.
-/

universe u v

namespace Published3.SlicedTangle

open Diagram.Layered

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The simple tangles of the tetrahedral tangle: six minima, and the arc `t`, which passes over the
three strands of one vertex. -/
def tetrahedralWord (p q r s t u : TangleEnd I) : List (SimpleTangle I K) :=
  [([], .cup p, []), ([p], .cup q, [p.flip]), ([p, q], .cup r, [q.flip, p.flip]),
    ([p, q, r, r.flip], .cup s, [q.flip, p.flip]),
    ([p, q, r, r.flip, s, s.flip, q.flip], .cup u, [p.flip]),
    ([p, q, r, r.flip, s], .cup t, [s.flip, q.flip, u, u.flip, p.flip])] ++
  (crossingWord true [t.flip] [s.flip, q.flip, u]).map
    (Layer.whisker [p, q, r, r.flip, s, t] [u.flip, p.flip])

/-- The **tetrahedral tangle**: the tetrahedral graph, cut open at its four vertices.  The cut ends
of its arcs stand on a horizontal line above, the three ends of a vertex side by side, and any two
vertices are joined by one arc.  The left ends `p`, `q`, `r`, `s`, `t`, `u` of the six arcs have the
given colours and directions.

See more: standard textbooks
Convention: the graph is planar; with its vertices on one line, one arc has to cross the strands of a vertex, and it passes over them. -/
def tetrahedral (p q r s t u : TangleEnd I) : SlicedTangle bot top []
    ([p, q, r] ++ [r.flip, s, t] ++ [s.flip, q.flip, u] ++ [t.flip, u.flip, p.flip]) :=
  ⟨tetrahedralWord p q r s t u, by
    simp [tetrahedralWord, crossingWord, IsPath, Layer.dom, Layer.cod, Layer.whisker, Layer.pass,
      Piece.dom, Piece.cod, Piece.cup, Piece.cross]⟩

end Published3.SlicedTangle
