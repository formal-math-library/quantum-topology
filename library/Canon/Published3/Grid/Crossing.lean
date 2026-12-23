/-
The crossings of the link projection drawn by a planar grid diagram.
-/
import Canon.Grid.Diagram
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Crossings of a grid diagram

A planar grid diagram draws a link projection with one vertical segment in each column and one
horizontal segment in each row, each from one decoration to the other.

* `Published3.Grid.IsCrossing G i j`: the vertical segment of the column `i` crosses the horizontal
  segment of the row `j`.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The vertical segment in the column `i` of the planar grid diagram `G` **crosses** the horizontal
segment in the row `j`: the square in this column and this row lies strictly between the two
decorations of its column and strictly between the two decorations of its row. These are the
crossings of the link projection that `G` draws, the vertical segment passing over the horizontal
one; where two segments meet in a decoration, the link turns and there is no crossing.

See more: most-combinatorial-link-floer p.1 -/
def IsCrossing (G : Grid.Diagram n) (i j : Fin n) : Prop :=
  j ∈ Set.uIoo (G.O i) (G.X i) ∧ i ∈ Set.uIoo (G.O.symm j) (G.X.symm j)

instance (G : Grid.Diagram n) (i j : Fin n) : Decidable (IsCrossing G i j) :=
  inferInstanceAs (Decidable ((_ < _ ∧ _ < _) ∧ _ < _ ∧ _ < _))

end Published3.Grid
