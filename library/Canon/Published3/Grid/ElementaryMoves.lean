/-
One-step moves on grid diagrams: the shift of an outer row or column, and the commutation of two
neighbouring columns of the torus.
-/
import Canon.Grid.Moves

/-!
# One-step moves on grid diagrams

A cyclic permutation of the rows and columns of a grid diagram is done one row or one column at a
time, and the commutations of two columns are those moves in which the two exchanged columns are
neighbours on the torus of the diagram.

## Main definitions

* `Published3.Grid.IsElementaryShift G G'`: `G'` arises from `G` by moving one outer column or one
  outer row to the opposite side.
* `Published3.Grid.swapColumns G i j`: the diagram `G` with two columns exchanged.
* `Published3.Grid.IsColumnCommutation G G'`: `G'` arises from `G` by exchanging two neighbouring
  columns whose decorations are not interleaved.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The grid diagram `G'` arises from `G` by an elementary cyclic permutation: an outer column of
`G`, the first or the last, is moved across the diagram to the opposite side, or an outer row, the
lowest or the highest, is moved to the opposite side.  The other columns and rows keep their order,
and the moved column or row keeps its decorations.

See more: lackenby-polynomial-reidemeister p.9
See more: lackenby-polynomial-reidemeister p.7
Convention: the columns are numbered 0 to n - 1 from the left and the rows from the bottom, and `finRotate n` takes i to i + 1 and n - 1 to 0; a shift may go either way, to the left or to the right, up or down. -/
def IsElementaryShift (G G' : Grid.Diagram n) : Prop :=
  ∃ τ : Equiv.Perm (Fin n), (τ = finRotate n ∨ τ = (finRotate n).symm) ∧
    (G'.O = G.O * τ ∧ G'.X = G.X * τ ∨ G'.O = τ * G.O ∧ G'.X = τ * G.X)

instance (G G' : Grid.Diagram n) : Decidable (IsElementaryShift G G') := by
  unfold IsElementaryShift; infer_instance

/-- The grid diagram `G` with the columns `i` and `j` exchanged: the two columns exchange their
decorations, which stay in their rows, and all other columns stay as they are.  This is the change
that a commutation move makes; for arbitrary columns it may change the link.

See more: most-combinatorial-link-floer p.12 -/
def swapColumns (G : Grid.Diagram n) (i j : Fin n) : Grid.Diagram n where
  O := G.O * Equiv.swap i j
  X := G.X * Equiv.swap i j
  O_ne_X _ := G.O_ne_X _

/-- The grid diagram `G'` arises from `G` by a column commutation: two columns of `G` that are
neighbours on its torus exchange their decorations.  This is allowed if the decorations of the two
columns do not interleave: the `O` and the `X` of one column cut the vertical circle, which arises
from a column by identifying its two ends, into two arcs, and the `O` and the `X` of the other
column both lie on one of them.

See more: most-combinatorial-link-floer p.12
Convention: the column to the right of the last column is the first one, since the diagram is read on the torus; the arcs are open, so the four decorations lie in four different rows. -/
def IsColumnCommutation (G G' : Grid.Diagram n) : Prop :=
  ∃ i j : Fin n, finRotate n i = j ∧
    Grid.Diagram.OnOneArc (G.O i) (G.X i) (G.O j) (G.X j) ∧
      G'.O = G.O * Equiv.swap i j ∧ G'.X = G.X * Equiv.swap i j

instance (G G' : Grid.Diagram n) : Decidable (IsColumnCommutation G G') := by
  unfold IsColumnCommutation; infer_instance

end Published3.Grid
