import Mathlib.Algebra.Notation.Defs
import Mathlib.Data.Set.Defs

/-!
# Movable beads of an abacus

A partition can be recorded by the positions of beads on an abacus, the beta-numbers of the
partition. A box is added to a row of the partition by moving the bead of that row one position
forward, which is possible when no bead is there. The positions are integers, or residues modulo
`l` when the abacus is closed up to a circle with `l` positions.

## Main definitions

* `Published.Young.IsMovableBead B a`: the bead at the position `a` can move one position forward.
-/

namespace Published.Young

/-- The bead at the position `a` of an abacus can move one position forward. Here `B` is the set of
the positions that carry a bead. The condition is that `a` carries a bead and that the next position
`a + 1` is empty.

See more: standard textbooks
Convention: the positions may be integers or residues modulo `l`; beads move towards greater beta-numbers, which adds a box to the partition. -/
def IsMovableBead {R : Type*} [Add R] [One R] (B : Set R) (a : R) : Prop :=
  a ∈ B ∧ a + 1 ∉ B

end Published.Young
