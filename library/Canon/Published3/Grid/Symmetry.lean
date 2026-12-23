/-
The symmetries of grid diagrams: the transpose, the exchange of the decorations and the reflection.
-/
import Canon.Grid.Diagram
import Mathlib.Data.Fin.Rev

/-!
# Symmetries of grid diagrams

A planar grid diagram can be flipped along its diagonal, its two kinds of decorations can be
exchanged, and it can be reflected in a vertical line.  The results are grid diagrams again, of
links that arise from the link of the first diagram by reversing all orientations (the first two
operations) and by taking the mirror image (the third).

## Main definitions

* `Published3.Grid.transpose`: the diagram flipped along its diagonal.
* `Published3.Grid.exchange`: the diagram with the roles of `O` and `X` exchanged.
* `Published3.Grid.reflect`: the diagram reflected in a vertical line.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The transpose of a grid diagram: the diagram flipped along the diagonal from its lower left to
its upper right corner.  Rows and columns change places and every decoration keeps its kind: the
square in column `i` and row `j` of the transpose is decorated like the square in column `j` and
row `i` of `G`.

See more: most-combinatorial-link-floer p.48
Convention: the decorations are recorded by the permutations that take a column to the row of its O and to the row of its X, so those of the transpose are recorded by the inverse permutations. -/
def transpose (G : Grid.Diagram n) : Grid.Diagram n where
  O := G.O.symm
  X := G.X.symm
  O_ne_X j h := G.O_ne_X (G.O.symm j) (by
    rw [Equiv.apply_symm_apply]
    exact (G.X.symm_apply_eq.1 h.symm))

/-- The grid diagram with the roles of `O` and `X` exchanged: every `O` of `G` is replaced by an
`X` and every `X` by an `O`.

See more: most-combinatorial-link-floer p.48 -/
def exchange (G : Grid.Diagram n) : Grid.Diagram n where
  O := G.X
  X := G.O
  O_ne_X i := (G.O_ne_X i).symm

/-- The reflection of a grid diagram in a vertical line: the columns are put in the reverse order,
and every decoration keeps its row and its kind.

See more: standard textbooks -/
def reflect (G : Grid.Diagram n) : Grid.Diagram n where
  O := Fin.revPerm.trans G.O
  X := Fin.revPerm.trans G.X
  O_ne_X i := G.O_ne_X i.rev

end Published3.Grid
