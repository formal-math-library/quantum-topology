/-
The labels at the upper ends of a braid.
-/
import Canon.Braid.Perm

/-!
# The labels at the upper ends of a braid

A braid whose lower ends are labelled, for instance by colours, carries the labels along its strands
to the upper ends, where they stand in the order given by the permutation of the braid.

## Main definition

* `Published3.braidEnds`: the labels at the upper ends of a braid whose lower ends are labelled.
-/

namespace Published3

open Braid

variable {n : ℕ}

/-- The labels at the upper ends of a braid on `n` strands whose lower ends carry the labels `s`,
both listed from left to right.  Each strand has one label, so that the labels are permuted by the
permutation of the braid.

See more: garoufalidis-le-q-holonomic p.11
See more: garoufalidis-le-q-holonomic p.12
See more: bar-natan-dancso-w-knotted-i p.7
Convention: the braid is read from the bottom to the top, its first letter lowest; its permutation then sends the place of the upper end of each strand to that of its lower end. -/
def braidEnds {X : Type*} (β : BraidGroup n) (s : Fin n → X) : Fin n → X :=
  s ∘ BraidGroup.toPerm n β

end Published3
