/-
The Kauffman bracket of a tangle diagram with four ends, as a pair of coefficients.
-/
import Canon.Diagram.RationalTangle
import Canon.Tangle.KauffmanBracket

/-!
# The Kauffman bracket of a tangle diagram with four ends

Resolving all crossings of a tangle diagram with four ends, at the corners SW, SE, NE and NW of a
square, leaves closed curves and two arcs.  The two arcs join either the left ends and the right
ends, as in the tangle `∞`, or the top ends and the bottom ends, as in the tangle `0`.  So the skein
relations write the diagram as a combination of these two tangles.

## Main definitions

* `Published2.ConwayTangle.bracketPair A T`: the two coefficients, for a unit `A` of a commutative
  ring.
-/

namespace Published2.ConwayTangle

open Diagram

variable {R : Type*} [CommRing R]

/-- The coefficient that the skein relations give to the resolution `s` of the tangle diagram `T`:
a factor `A` for every crossing with the `A`-smoothing, a factor `A⁻¹` for every other crossing, and
a factor `-A ^ 2 - A⁻¹ ^ 2` for every closed curve. -/
private def resolutionWeight (A : Rˣ) (T : TangleB.PD 2 2) (s : T.State) : R :=
  (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
    ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ T.numCircles s

/-- The **Kauffman bracket of a tangle diagram** `T` with four ends, at the unit `A` of the
commutative ring `R`: the pair `(a, b)` of elements of `R` for which the skein relations give
`⟨T⟩ = a ⟨∞⟩ + b ⟨0⟩`, where the two arcs of the tangle `∞` join the left ends and the right ends,
and those of the tangle `0` join the top ends and the bottom ends.  Every resolution of the
crossings contributes to `a` if its curves join the end NW to the end SW, and to `b` if they join
the end NW to the end NE.

See more: tuzun-sikora-jones-unknot p.4
Convention: the variable `A` of the source is replaced by a unit of any commutative ring, the source's case being the variable itself in `ℤ[A, A⁻¹]`; the first entry is the coefficient of the tangle `∞`, as in the source's formula for the sum of two tangles. -/
def bracketPair (A : Rˣ) (T : TangleB.PD 2 2) : R × R :=
  (∑ s : T.State with T.partner s endNW = endSW, resolutionWeight A T s,
    ∑ s : T.State with T.partner s endNW = endNE, resolutionWeight A T s)

end Published2.ConwayTangle
