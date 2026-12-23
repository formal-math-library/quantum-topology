/-
The resolutions of a virtual tangle diagram.
-/
import Canon.BarNatan.PlanarSmoothing
import Canon.Published3.VirtualTangle.Diagram

/-!
# The resolutions of a virtual tangle diagram

A state of a virtual tangle diagram chooses one of the two smoothings of every crossing.  When all
crossings are replaced by these smoothings, the diagram falls into arcs that join the ends in pairs
and closed curves, without crossings.

## Main definitions

* `Published3.VirtualTangleDiagram.resolution`: the arcs and closed curves given by a state.
* `Published3.VirtualTangleDiagram.stateMatching`: how a state joins the ends in pairs.
-/

namespace Published3.VirtualTangleDiagram

open BarNatan

variable {k : ℕ}

/-- The **resolution** of a virtual tangle diagram given by a state `s`: every crossing `c` is
replaced by its `0`-smoothing if `s c` is false, and by its `1`-smoothing if `s c` is true.  The
result is a wiring diagram without inputs: its arcs join the `k` ends in pairs, and `loops` is the
number of its closed curves.

See more: standard textbooks
Convention: the numbering of the smoothings is that of Khovanov homology: the `0`-smoothing turns right on entering the crossing along the under strand; at virtual crossings the strands of the resolution may pass each other. -/
def resolution (D : VirtualTangleDiagram k) (s : Fin D.numCrossings → Bool) :
    ArcDiagram (Σ _ : Fin D.numCrossings, Fin 0) (fun x => x.2.elim0) k :=
  D.arcs.subst fun c => (crossingSmoothing (D.oddOver c) (s c)).toArcDiagram

/-- The matching of the ends of a virtual tangle diagram that a state `s` induces: the end `q` is
joined to the end `stateMatching D s q` by an arc of the resolution of `D` given by `s`.

See more: standard textbooks
Convention: the matching is given by the map that exchanges the two ends of every arc; for a diagram in the plane it is crossingless. -/
def stateMatching (D : VirtualTangleDiagram k) (s : Fin D.numCrossings → Bool) (q : Fin k) :
    Fin k :=
  haveI : IsEmpty (Σ _ : Fin D.numCrossings, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  (D.resolution s).outerPair q

end Published3.VirtualTangleDiagram
