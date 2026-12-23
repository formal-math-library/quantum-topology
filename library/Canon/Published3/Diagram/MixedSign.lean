/-
The contribution of a crossing to the linking numbers of a link diagram.
-/
import Canon.Diagram.MixedCrossing

/-!
# Mixed signs of the crossings of a link diagram

The linking number of two components of an oriented link diagram is half the sum of the signs of
the crossings between them; the crossings of a component with itself play no part.  Giving these
the value `0` makes the linking numbers sums over all crossings.

## Main definition

* `Published3.mixedSign D o c`: the sign of the crossing `c` if two different components cross
  there, and `0` otherwise.
-/

namespace Published3

/-- The **mixed sign** of the crossing `c` of the link diagram `D` with the orientation `o`: the
sign `1` or `-1` of `c` when two different components of the link cross there, and `0` when `c` is
a crossing of one component with itself.  Half the sum of the mixed signs is the total linking
number, the sum of the linking numbers of all pairs of components.

See more: cdm-vassiliev-book p.43
Convention: the source sums over the crossings of two components only; a crossing at which one component meets itself is given the value 0 instead of being left out. -/
def mixedSign (D : Diagram.PD) (o : D.Orientation) (c : D.Crossing) : ℤ :=
  if D.IsMixedCrossing c then D.sign o c else 0

end Published3
