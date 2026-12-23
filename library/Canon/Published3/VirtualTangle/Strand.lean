/-
The tangle diagrams that consist of a single strand, without crossings or with one.
-/
import Canon.Published3.VirtualTangle.Oriented

/-!
# The strand and the kinks

## Main definitions

* `Published3.OrientedVirtualTangleDiagram.strand`: a strand without crossings.
* `Published3.OrientedVirtualTangleDiagram.kink`: the four kinks, strands that cross themselves
  once.
-/

namespace Published3.OrientedVirtualTangleDiagram

/-- The **trivial tangle with a single strand**: a string without crossings from the end `0` at the
bottom to the end `1` at the top.  It is directed upwards if `up` is true, and downwards otherwise.

See more: cdm-vassiliev-book p.53 -/
def strand (up : Bool) : OrientedVirtualTangleDiagram 2 where
  numCrossings := 0
  arcs := { pair := Sum.map Fin.rev id, loops := 0 }
  oddOver := Fin.elim0
  start := Sum.elim ![up, !up] fun x => x.1.elim0
  start_pair := by decide +revert
  start_opp := by decide +revert

/-- The four **kinks**: a strand that is directed upwards, from the end `0` at the bottom to the end
`1` at the top, and that crosses itself exactly once. The crossing is positive if `positive` is true
and negative otherwise. The strand first passes over and then under itself if `overFirst` is true,
and first under and then over otherwise.

The strand arrives at the dart `0` of the crossing and leaves it at the dart `2`. A kink that is
positive and over-then-under, or negative and under-then-over, turns right and comes back at the
dart `1`; the other two turn left and come back at the dart `3`.

See more: bar-natan-dancso-w-knotted-i p.23 -/
def kink (positive overFirst : Bool) : OrientedVirtualTangleDiagram 2 where
  numCrossings := 1
  arcs :=
    { pair := if positive = overFirst then
          Sum.elim ![.inr ⟨0, 0⟩, .inr ⟨0, 3⟩] fun x => ![.inl 0, .inr ⟨0, 2⟩, .inr ⟨0, 1⟩, .inl 1] x.2
        else
          Sum.elim ![.inr ⟨0, 0⟩, .inr ⟨0, 1⟩] fun x => ![.inl 0, .inl 1, .inr ⟨0, 3⟩, .inr ⟨0, 2⟩] x.2
      pair_pair := by decide +revert
      pair_ne := by decide +revert
      loops := 0 }
  oddOver _ := !overFirst
  start := Sum.elim ![true, false] fun x =>
    if positive = overFirst then ![false, false, true, true] x.2 else ![false, true, true, false] x.2
  start_pair := by decide +revert
  start_opp := by decide +revert

end Published3.OrientedVirtualTangleDiagram
