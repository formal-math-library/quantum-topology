/-
Changing and smoothing one crossing of an oriented link diagram.
-/
import Canon.Diagram.Skein
import Canon.Lemmas.Diagram.ResolveInduced

/-!
# Changing and smoothing a crossing of an oriented link diagram

A skein relation compares an oriented link diagram with the diagram in which one crossing is
changed and with the diagram in which this crossing is smoothed along the orientation.

## Main definitions

* `Published3.switchCrossing`: an oriented diagram with one crossing changed.
* `Published3.smoothCrossing`: an oriented diagram with one crossing smoothed in the way that
  respects the orientation.
-/

namespace Published3

open Diagram

/-- The oriented link diagram `X` with the crossing `c` **changed**: at `c` the strand that passed
over passes under the other one.  All arcs keep their directions, and all other crossings stay as
they are.

See more: cdm-vassiliev-book p.45
See more: ohtsuki-problems-invariants p.8 -/
def switchCrossing (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) : Σ D : PD, D.Orientation :=
  ⟨X.1.crossingChange c, X.2.crossingChange c⟩

/-- The directions that the strands of the oriented diagram `X` have after the crossing `c` has been
smoothed along the orientation.  The strands keep their directions at the other crossings, and so do
the circles without crossings; a new circle without crossings, which the smoothing closes up at `c`,
runs as the strands of `X` of which it consists. -/
def smoothingOrientation (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    (X.1.resolve c (X.1.orientedState X.2 c)).Orientation where
  out x := X.2.out (X.1.resolveDart c (X.1.orientedState X.2 c) x)
  out_edge x := by
    rw [X.1.resolveDart_edge c (X.1.orientedState X.2 c) x]
    exact X.1.out_resolveEdge_orientedState X.2 c _
  out_opp x := X.2.out_opp (X.1.resolveDart c (X.1.orientedState X.2 c) x)
  loopDir i := if h : i.1 < X.1.loops then X.2.loopDir ⟨i.1, h⟩
    else X.2.out (X.1.resolveLoopDart c (X.1.orientedState X.2 c) (i.1 - X.1.loops))

/-- The oriented link diagram `X` with the crossing `c` **smoothed** in the way that respects the
orientation, the diagram `L₀` of a skein relation: the crossing is removed, and each of the two
strands that arrive there leaves along the way out of the other one.  Everything else is kept.

See more: kindred-simple-proof-crowell p.3
See more: cdm-vassiliev-book p.45
See more: ohtsuki-problems-invariants p.8
Convention: a diagram's code does not place its circles without crossings in the plane; a circle that the smoothing closes up comes after those of `X`, its direction recorded by whether the strand of `X` leaves `c` at a dart on it, `(c, 0)` or `(c, 2)`, as for the diagram `Z` in `Diagram.PD.IsSkeinTriple`. -/
def smoothCrossing (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) : Σ D : PD, D.Orientation :=
  ⟨X.1.resolve c (X.1.orientedState X.2 c), smoothingOrientation X c⟩

end Published3
