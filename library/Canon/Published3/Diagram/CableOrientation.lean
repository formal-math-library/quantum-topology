/-
The parallel orientation of a blackboard cable of an oriented link diagram.
-/
import Canon.Diagram.Cable
import Canon.Lemmas.Diagram.CableFamilyDarts

/-!
# Cables of oriented link diagrams

The blackboard cable of a link diagram replaces every component by parallel copies of itself.  When
the diagram is oriented, the copies can be directed like the component beside which they run.

## Main definitions

* `Published3.cableOrientation`: the orientation of a cable by parallel copies.
-/

namespace Published3

open Diagram

/-- The **parallel orientation** of a blackboard cable of an oriented link diagram: every copy of a
component runs in the direction of the component beside which it is drawn.  So at each crossing of
the grid that replaces a crossing `c` of the diagram the two strands are directed as at `c`.

See more: bpw-quantum-link-homology p.77
Convention: the number of copies is prescribed for each component. The copies of a circle without crossings keep its direction, those directed by `false` first; a component that loses all its crossings, because the components that it crosses are removed, gives circles directed by `true`. -/
def cableOrientation {P : PD} (o : P.Orientation) (m : P.Component → ℕ) :
    (P.cable m).Orientation where
  out x := o.out ((P.cableTriple m x.1).1, x.2)
  out_edge := P.out_cableCoord_edge m o
  out_opp x := o.out_opp ((P.cableTriple m x.1).1, x.2)
  loopDir l := decide ((∑ k, if o.loopDir k then 0 else m (P.loopComponent k)) ≤ (l : ℕ))

end Published3
