/-
The face permutation of a ribbon graph.
-/
import Canon.Combinatorics.RibbonGraph

/-!
# The face permutation of a ribbon graph

A ribbon graph has a surface with boundary: a disc for each vertex and a band for each edge.  To
walk round one of its boundary circles one turns from a half-edge to the neighbouring one at the
same vertex, goes along its edge to the other end, and goes on in this way.  The step is a
permutation of the half-edges, and its cycles are the boundary circles, that is, the faces of the
graph on the closed surface.

For the ribbon graph of a virtual link diagram, `GaussDiagramB.ribbonGraph`, the surface is the
abstract link diagram, and the closed surface carries the diagram without virtual crossings.

## Main definitions

* `Published3.RibbonGraph.facePerm`: the face permutation of a ribbon graph.
-/

namespace Published3.RibbonGraph

open Combinatorics

variable {V H : Type*} [Finite V] [Finite H]

/-- The **face permutation** `σ₂` of a ribbon graph, which is given by `σ₀ * σ₁ * σ₂ = 1`, where
`σ₀` turns every half-edge to the next one at the same vertex and `σ₁` exchanges the two ends of
every edge.  A half-edge `h` stands for the side of its edge that is on the right when one leaves
the vertex of `h`, if the cyclic orders are counterclockwise, and `σ₂ h` stands for the next side on
the boundary of the same face. So the cycles of `σ₂` are the faces of the ribbon graph on its closed
surface, or the boundary circles of its surface of discs and bands.

See more: dfkls-jones-polynomial-graphs p.3
Convention: a vertex without half-edges has a face that is no cycle. -/
def facePerm (G : RibbonGraph V H) : Equiv.Perm H :=
  (G.next * Function.Involutive.toPerm G.flip G.flip_flip)⁻¹

end Published3.RibbonGraph
