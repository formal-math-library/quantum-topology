/-
Switching several crossings of an oriented link diagram.
-/
import Canon.Lemmas.Diagram.CrossingChanges

/-!
# Switching several crossings of an oriented link diagram

A knot invariant of finite type is tested on the diagrams obtained from one diagram by switching
some of a number of chosen crossings.

## Main definitions

* `Published3.switchCrossings`: an oriented diagram with the crossings of a set switched.
-/

namespace Published3

open Diagram

/-- The oriented link diagram `X` with all crossings in the set `T` **switched**: at each of them
the strand that passed over passes under the other one.  All arcs keep their directions, and the
crossings outside `T` stay as they are.

See more: goussarov-polyak-viro-virtual p.8 -/
def switchCrossings (X : Σ D : PD, D.Orientation) (T : Finset X.1.Crossing) :
    Σ D : PD, D.Orientation :=
  ⟨X.1.crossingChanges T, X.2.crossingChanges T⟩

end Published3
