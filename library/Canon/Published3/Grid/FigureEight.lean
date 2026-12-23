/-
A grid diagram of the figure-eight knot.
-/
import Canon.Grid.Diagram
import Mathlib.Data.Fin.VecNotation

/-!
# A grid diagram of the figure-eight knot

The figure-eight knot has grid diagrams of grid number six.  One of them, whose picture is the
alternating knot diagram with four crossings, is given here explicitly.

## Main definition

* `Published3.Grid.figureEight`: a grid diagram of the figure-eight knot.
-/

namespace Published3.Grid

/-- A **grid diagram of the figure-eight knot**, of grid number six: from the first column to the
last, the `O`s lie in the rows `0, 3, 4, 2, 1, 5` and the `X`s in the rows `4, 5, 1, 0, 3, 2`.

See more: most-combinatorial-link-floer p.2
Convention: the source draws its diagram; a knot has more than one grid diagram of a given grid number, and this is one whose picture has four crossings; rows are numbered from 0, from the bottom. -/
def figureEight : Grid.Diagram 6 where
  O := ⟨![0, 3, 4, 2, 1, 5], ![0, 4, 3, 1, 2, 5], by decide, by decide⟩
  X := ⟨![4, 5, 1, 0, 3, 2], ![3, 2, 5, 4, 0, 1], by decide, by decide⟩
  O_ne_X := by decide

end Published3.Grid
