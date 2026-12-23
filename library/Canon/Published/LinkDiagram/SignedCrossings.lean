/-
The numbers of positive and of negative crossings of an oriented link diagram.
-/
import Canon.Diagram.Basic

/-!
# The numbers of positive and of negative crossings

The crossings of an oriented link diagram are of two kinds, positive or right-handed ones and
negative or left-handed ones.  Their numbers `n₊` and `n₋` enter the normalisation of the Jones
polynomial and of Khovanov homology.

## Main definitions

* `Published.LinkDiagram.numPositive D o`: the number `n₊` of positive crossings.
* `Published.LinkDiagram.numNegative D o`: the number `n₋` of negative crossings.
-/

namespace Published.LinkDiagram

open Diagram

/-- The number `n₊` of positive, or right-handed, crossings of an oriented link diagram.

See more: bar-natan-khovanov-2002 p.2 -/
def numPositive (D : PD) (o : D.Orientation) : ℕ :=
  (Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card

/-- The number `n₋` of negative, or left-handed, crossings of an oriented link diagram.

See more: bar-natan-khovanov-2002 p.2 -/
def numNegative (D : PD) (o : D.Orientation) : ℕ :=
  (Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card

end Published.LinkDiagram
