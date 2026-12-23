/-
The grid state at the upper left corners of the squares with an `O`.
-/
import Canon.Grid.Diagram
import Canon.Grid.State
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The grid state `x^NWO`

A grid diagram has a grid state for every corner of its squares with an `O`: the one that consists
of these corners.  The state at the upper left corners normalises the Maslov grading, which is zero
there.

## Main definitions

* `Published3.Grid.northwestState G`: the grid state `x^NWO` of the grid diagram `G`.
-/

namespace Published3

namespace Grid

variable {n : ℕ}

/-- The grid state **`x^NWO`** of a grid diagram: its points are the upper left (north-west) corners
of the squares with an `O`.  The `O` of the column `i` lies in the row `G.O i`, and the upper left
corner of its square is the point in which the vertical circle `i` crosses the horizontal circle
after the circle `G.O i`; on the torus the circle after the last one is the circle `0`.

Original citation: Ozsváth, Stipsicz, Szabó, Grid Homology for Knots and Links.
See more: Kendall, Crossing change maps in filtered grid homology, arXiv:2303.04227, Section 2, (M-1)
Convention: the square in the column i and the row j has the vertical circle i on its left and the horizontal circle j at its bottom, all circles being numbered modulo n. -/
def northwestState (G : Grid.Diagram n) : Grid.State n := finRotate n * G.O

end Grid

end Published3
