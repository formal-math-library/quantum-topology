/-
The tangle diagrams with a single crossing.
-/
import Canon.Published3.VirtualTangle.Oriented

/-!
# The positive and the negative crossing

## Main definition

* `Published3.OrientedVirtualTangleDiagram.crossing`: the positive and the negative crossing, as
  tangle diagrams with four ends.
-/

namespace Published3.OrientedVirtualTangleDiagram

open BarNatan

/-- The **positive crossing**, if `positive` is true, and otherwise the **negative crossing**, as an
oriented tangle diagram in a disk: two strands that cross once, with four ends numbered
counterclockwise.  The under strand comes in at the end `r` and goes out at the opposite end
`r + 2`.  The over strand comes in at `r + 3` and goes out at `r + 1` if the crossing is positive,
and the other way round if it is negative.

See more: bar-natan-dancso-w-knotted-ii p.14
Convention: ends are numbered from `0`, and `r` says where the numbering begins; in the source both strands come in at the first two ends, which is `r = 1` for the positive crossing and `r = 0` for the negative one. -/
def crossing (positive : Bool) (r : Fin 4) : OrientedVirtualTangleDiagram 4 where
  numCrossings := 1
  arcs := ArcDiagram.radial 4
  oddOver _ := r = 0 ∨ r = 2
  start := Sum.elim (fun q => q = r ∨ q = r + if positive then 3 else 1)
    fun x => ¬(x.2 = r ∨ x.2 = r + if positive then 3 else 1)
  start_pair := by decide +revert
  start_opp := by decide +revert

end Published3.OrientedVirtualTangleDiagram
