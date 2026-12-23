/-
The planar grid diagram of grid number two of the unknot.
-/
import Canon.Grid.Diagram

/-!
# The grid diagram of the unknot

Every column of a planar grid diagram carries two decorations in different squares, so that a
diagram with a decoration has at least two columns. The square of edge length two with its `O`s on
one diagonal and its `X`s on the other is the smallest grid diagram of the unknot. It is the
starting point of computations of grid homology, and the end of every chain of destabilizations of
a diagram of the unknot that cannot be continued.

## Main definitions

* `Published.Grid.unknotTwo`: the grid diagram of grid number two of the unknot.
-/

namespace Published.Grid

/-- The grid diagram of grid number two of the unknot: of the four squares, the lower left and the
upper right one carry an `O` and the two others carry an `X`.

See more: most-combinatorial-link-floer p.47
Convention: the O's lie on the rising diagonal; the only other grid diagram of grid number two, with the O's on the falling diagonal, arises from this one by a cyclic permutation of the columns and presents the unknot too. -/
def unknotTwo : Grid.Diagram 2 where
  O := Equiv.refl (Fin 2)
  X := Equiv.swap 0 1
  O_ne_X := by decide

end Published.Grid
