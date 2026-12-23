import Canon.Diagram.Circle
import Canon.Diagram.RecordCode

/-!
# The record of a crossing

A planar-diagram code lists the crossings of an oriented link diagram.  Each crossing is written
as a record: the labels of the four edges that meet there, and the sign of the crossing.

## Main definitions

* `Published3.crossingRecord D o ℓ c`: the record of the crossing `c` of the oriented diagram
  `(D, o)` with the edge labels `ℓ`, as a list of five numbers.
-/

namespace Published3

open Diagram

/-- The record of the crossing `c` of the oriented link diagram `(D, o)` whose edges are labelled by
the numbers `ℓ`.  Its first four entries are the labels of the edges at the four ends of `c`:
first the edge along which the under strand arrives, then the others, counterclockwise.  The last
entry is the sign of the crossing, written `1` for a positive and `0` for a negative crossing.

See more: cdm-vassiliev-book p.21
See more: standard textbooks
Convention: the record (a, b, c, d; ε) is the list [a, b, c, d, e] with e = 1 for ε = +1 and e = 0 for ε = −1; any labels ℓ are allowed, also repeated ones. -/
def crossingRecord (D : PD) (o : D.Orientation) (ℓ : D.Edge → ℕ) (c : D.Crossing) : List ℕ :=
  [ℓ (D.edgeOf (D.underIn o c)), ℓ (D.edgeOf (D.rot (D.underIn o c))),
    ℓ (D.edgeOf (D.opp (D.underIn o c))), ℓ (D.edgeOf (D.rot (D.opp (D.underIn o c)))),
    if D.sign o c = 1 then 1 else 0]

end Published3
