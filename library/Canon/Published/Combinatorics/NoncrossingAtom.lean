/-
The atoms of the lattice of noncrossing partitions.
-/
import Canon.Published.Combinatorics.NoncrossingPartition
import Canon.Published.Combinatorics.NoncrossingRestriction

/-!
# The noncrossing partitions with a single edge

Two corners of a polygon give the noncrossing partition whose blocks are the pair of these corners
and the other corners, one by one.  These partitions are the atoms of the lattice of noncrossing
partitions, its elements of rank one.

## Main definition

* `Published.Combinatorics.NoncrossingPartition.atom i j`: the noncrossing partition whose only
  block with more than one point is the pair `i`, `j`.
-/

namespace Published.Combinatorics.NoncrossingPartition

/-- The noncrossing partition of `n` points that contains a single edge, the one from `i` to `j`,
for two different points `i` and `j`: the pair of `i` and `j` is a block, and every other point is a
block by itself.  In other words it is the restriction to this pair of the partition with one block.
For `i = j` there is no edge, and all blocks are single points.

See more: brady-mccammond-braids-posets-orthoschemes p.29
Convention: for `i = j` the value is the partition into single points. -/
def atom {n : ℕ} (i j : Fin n) : NoncrossingPartition n :=
  restrict (oneBlock n) {i, j}

end Published.Combinatorics.NoncrossingPartition
