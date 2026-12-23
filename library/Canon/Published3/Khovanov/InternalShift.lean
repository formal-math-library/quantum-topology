/-
The shift of the internal grading in the complex of an oriented tangle diagram.
-/
import Canon.Tangle.KauffmanBracket

/-!
# The internal shift of the complex of a tangle diagram

The cube of resolutions of a tangle diagram does not depend on the orientation.  For an oriented
diagram Khovanov shifts the internal grading by a number made of the two signed crossing numbers,
which makes the complex independent of the diagram.

## Main definitions

* `Published3.Khovanov.internalShift D o`: the number `2 x - y`.
-/

namespace Published3.Khovanov

open TangleB

variable {a b : ℕ}

/-- The number `2 x(D) - y(D)` by which the internal grading of the complex of the resolutions of
an oriented tangle diagram `D` is shifted upwards to get the complex `F(D)`; here `x(D)` counts the
crossings whose 1-resolution respects the orientation and `y(D)` those whose 0-resolution does.

See more: khovanov-functor-valued-tangles p.34
See more: khovanov-functor-valued-tangles p.30
Convention: the source has even numbers of end points; here any numbers are allowed. -/
def internalShift (D : PD a b) (o : D.Orientation) : ℤ :=
  2 * (D.xCount o : ℤ) - D.yCount o

end Published3.Khovanov
