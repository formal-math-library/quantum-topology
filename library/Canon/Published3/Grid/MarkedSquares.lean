/-
The squares of a grid diagram that carry a decoration, and the rectangles that avoid them.
-/
import Canon.Grid.Diagram
import Canon.Grid.Rect

/-!
# Marked squares and the rectangles that avoid them

The simplest of the complexes of a grid diagram has the grid states as its generators, and its
differential counts the empty rectangles that contain no decoration of either kind.

## Main definitions

* `Published3.Grid.markedSquares G`: the squares of the grid diagram `G` with an `O` or an `X`.
* `Published3.Grid.Avoids r Q`: the rectangle `r` contains no square of the set `Q`.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The squares of the grid diagram `G` that carry a decoration, an `O` or an `X`.

See more: most-combinatorial-link-floer p.1
Convention: the square in column `i` and row `j` is the pair `(i, j)`, columns being counted from the left and rows from the bottom, both from 0. -/
def markedSquares (G : Grid.Diagram n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun s => s.2 = G.O s.1 ∨ s.2 = G.X s.1

/-- The rectangle `r` on the torus **avoids** the set `Q` of squares: no square of `Q` lies in `r`,
so that each of them has multiplicity zero in the two-chain of `r`.  For the set of the marked
squares of a grid diagram this says that `r` contains neither an `O` nor an `X`, the condition under
which an empty rectangle counts in the differential of the associated graded complex with all its
variables set to zero.

See more: most-combinatorial-link-floer p.10
Convention: the source has the condition for the squares with a decoration, here the set `Q` is arbitrary; a square is the pair of its column and its row. -/
def Avoids (r : Grid.RectB n) (Q : Finset (Fin n × Fin n)) : Prop :=
  ∀ s ∈ Q, r.chain s = 0

instance (r : Grid.RectB n) (Q : Finset (Fin n × Fin n)) : Decidable (Avoids r Q) :=
  inferInstanceAs (Decidable (∀ s ∈ Q, r.chain s = 0))

end Published3.Grid
