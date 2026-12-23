/-
The polygonal link in three-space of a planar grid diagram.
-/
import Canon.Grid.Diagram
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The lifted link of a grid diagram

A planar grid diagram is the picture of a link: the decorations in a row are joined by a horizontal
segment, those in a column by a vertical segment, and the vertical segments pass over the horizontal
ones.  When the vertical segments are lifted off the plane, this is a polygonal link in three-space.

## Main definitions

* `Published2.GridLink.liftedLink G`: the link in three-space of the grid diagram `G`.
-/

namespace Published2.GridLink

/-- The **lifted link** of the grid diagram `G`, a subset of three-space.  The grid is in standard
position, with its lower left corner in the origin and with squares of edge length one, and the
decorations are in the centres of their squares.  The horizontal segments, which join the `O` and
the `X` of each row, lie in the plane of the grid.  The vertical segments, which join the `X` and
the `O` of each column, lie at height one above it.  Over each decoration an upright segment joins
the two segments that end there.

See more: standard textbooks
See more: manolescu-ozsvath-sarkar-combinatorial p.2 -/
def liftedLink {n : ℕ} (G : Grid.Diagram n) : Set (EuclideanSpace ℝ (Fin 3)) :=
  let p (i j : Fin n) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
    !₂[(i : ℕ) + 1 / 2, (j : ℕ) + 1 / 2, z]
  ⋃ k, segment ℝ (p (G.O.symm k) k 0) (p (G.X.symm k) k 0) ∪
    segment ℝ (p k (G.X k) 1) (p k (G.O k) 1) ∪
    segment ℝ (p k (G.O k) 0) (p k (G.O k) 1) ∪
    segment ℝ (p k (G.X k) 0) (p k (G.X k) 1)

end Published2.GridLink
