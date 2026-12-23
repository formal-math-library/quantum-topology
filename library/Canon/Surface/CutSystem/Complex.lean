/-
The complex of cut systems: the graph of simple moves together with its two-cells.
-/
import Canon.Surface.CutSystem.MoveGraph
import Canon.Surface.CutSystem.TwoComplex

/-!
# The complex of cut systems

The cut systems of a closed surface and the simple moves between them make a graph,
`Surface.CutSystem.moveGraph`.  The complex of Hatcher and Thurston has this graph for its
one-skeleton and a two-cell along each closed edge path of `Surface.CutSystem.cells`.

## Main definitions

* `FurtherNotions.CutSystem.complex X g`: the complex of cut systems of a surface `X` of genus `g`.
-/

namespace FurtherNotions.CutSystem

open Surface

variable (X : Type*) [TopologicalSpace X] (g : ℕ)

/-- The **complex of cut systems** of Hatcher and Thurston, in the form of Wajnryb.  Its vertices are
the cut systems of the closed surface `X` of genus `g`, its edges the simple moves, and two-cells
are attached along the triangles, squares and pentagons of simple moves.

See more: standard textbooks
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
See more: Wajnryb, An elementary approach to the mapping class group of a surface, arXiv:math/9912248,
Section 2, (C3)–(C5) (after Wajnryb, 1983); Massuyeau, Lectures on mapping class groups, braid
groups and formality
Convention: Wajnryb's two-cells, where Harer's equivalent complex has hexagons in place of pentagons on the same graph; closed surfaces only. -/
def complex : TwoComplex (CutSystem X g) where
  toSimpleGraph := CutSystem.moveGraph X g
  cells := CutSystem.cells X g

end FurtherNotions.CutSystem
