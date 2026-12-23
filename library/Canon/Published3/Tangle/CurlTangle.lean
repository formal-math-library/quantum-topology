import Canon.Lemmas.Tangle.MoveExamples

/-!
# The strand with a curl

The first Reidemeister move replaces a strand without crossings by a strand with the same ends that
crosses itself once.  This file gives that strand a name, as a tangle in a box with one end point on
the bottom and one on the top.

## Main definition

* `Published3.curlTangle positive`: the strand with one curl, with a crossing of either sign.
-/

namespace Published3

/-- The **strand with a curl**, or kink: the tangle with one end point at the bottom and one at the
top of its box that consists of a single strand, directed upwards, whose diagram crosses itself
exactly once.  For `positive = true` the crossing is positive, and for `positive = false` the other
branch passes over and it is negative.

See more: khovanov-functor-valued-tangles p.28
Convention: the two curls are told apart by the sign of the crossing, which does not depend on the direction of the strand; the loop lies to the left of the strand for either sign. -/
noncomputable def curlTangle (positive : Bool) : TangleB 1 0 :=
  TangleB.curlTangle true positive

end Published3
