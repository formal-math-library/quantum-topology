import Canon.Published3.Diagram.Ascending

/-!
# The bad crossings of a link diagram

Put an order on the components of a link diagram and choose a base point on each. A crossing is bad
when it is met for the first time on its lower strand. If the bad crossings are changed one after
the other, the diagram becomes descending, and it then draws an unlink. The number of bad crossings
therefore measures how far a diagram is from an unlink in the inductive construction of the skein
polynomials.

## Main definition

* `Published3.badCrossings D l`: the set of the bad crossings of `D` for the base points `l`.
-/

namespace Published3

open Diagram

/-- The **bad crossings** of a link diagram with ordered base points `l`: on running through the
components in turn, each from its base point, they are met for the first time on the strand that
passes below. The diagram is descending when it has no bad crossing.

See more: standard notion (W. B. R. Lickorish and K. C. Millett, A polynomial invariant of oriented links, 1987)
Convention: the base points and the order of the components are given as in `IsBasePoints`. -/
def badCrossings (D : PD) (l : List D.Dart) : Finset D.Crossing :=
  Finset.univ.filter fun c => ∃ a ∈ firstPassage D l c, D.isOver a = false

end Published3
