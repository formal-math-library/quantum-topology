/-
The dual of a row of ends of a coloured tangle.
-/
import Canon.Published3.Tangle.SlicedTangle

/-!
# Dual rows of ends

The rows of ends, from left to right, are the objects of the category of coloured tangles.  The dual
of a row has its ends in the opposite order, with the opposite directions.  It is the row that one
sees when the plane is turned by half a turn.

## Main definitions

* `Published3.dualEnds`: the dual of a row of ends.
-/

universe u

namespace Published3

variable {I : Type u}

/-- The dual of a row of ends: the ends with the same colours and the opposite directions, in the
opposite order.

See more: habiro-bottom-tangles p.16
See more: geer-patureau-virelizier-traces-ideals p.11 -/
def dualEnds (s : List (TangleEnd I)) : List (TangleEnd I) :=
  (s.map TangleEnd.flip).reverse

/-- An end whose direction is reversed twice is the same end. -/
@[simp] theorem TangleEnd.flip_flip (a : TangleEnd I) : a.flip.flip = a := by
  simp [TangleEnd.flip]

/-- The dual of the dual of a row of ends is the row itself. -/
@[simp] theorem dualEnds_dualEnds (s : List (TangleEnd I)) : dualEnds (dualEnds s) = s := by
  simp [dualEnds, Function.comp_def]

end Published3
