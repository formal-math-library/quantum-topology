/-
The Kauffman state of a subgraph of the Tait graph.
-/
import Canon.Published3.LinkDiagram.TaitGraph

/-!
# The Kauffman state of a subgraph of the Tait graph

The edges of the Tait graph of a checkerboard coloured link diagram are the crossings.  At every
crossing one of the two smoothings merges the two black corners and the other one separates them, so
that the states of the diagram correspond to the sets of edges: the state of a set of edges merges
the black regions along these edges and along no others.

## Main definitions

* `Published3.LinkDiagram.subgraphState`: the state that belongs to a set of edges.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The **Kauffman state of a set `S` of edges** of the Tait graph of the link diagram `D` with the
checkerboard colouring `χ`: the smoothing merges the two black corners at the crossings that belong
to `S`, and separates them at the others.  So the state has the `A`-smoothing (`false`) at the
positive edges in `S` and at the negative edges outside `S`, and the `B`-smoothing (`true`) at the
other crossings.  The state of a spanning tree has one circle.

See more: bloom-odd-khovanov-homology p.3
Convention: the source merges the black regions along a spanning tree; here `S` is any set of edges, that is, any subgraph with all vertices, and every state belongs to exactly one `S`. -/
def subgraphState (D : PD) (χ : D.Dart → Bool) (S : Finset D.Crossing) : D.State :=
  fun c => decide (IsPositiveEdge D χ c ↔ c ∉ S)

end Published3.LinkDiagram
