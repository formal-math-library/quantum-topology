/-
The normalised Kauffman bracket of a diagram of an oriented `(m, n)`-tangle.
-/
import Canon.Tangle.KauffmanBracket

/-!
# The normalised Kauffman bracket of an oriented `(m, n)`-tangle diagram

An oriented `(m, n)`-tangle has `2 n` end points on the bottom line and `2 m` on the top line.
The Kauffman bracket `⟨D⟩` of a plane diagram `D` of it is a combination of crossingless pairings
of these end points with coefficients in `ℤ[q, q⁻¹]`, a morphism of the linear Temperley–Lieb
category; the normalised bracket `K(D)` multiplies it by the sign `(-1) ^ x(D)` and the power
`q ^ (2 x(D) - y(D))` of `q`, where `x(D)` and `y(D)` are the numbers of negative and of positive
crossings of `D`.

## Main definitions

* `TangleB.PD.normalizedKauffmanBracket m n D o`: the normalised bracket `K(D)` of the diagram `D`
  of an oriented `(m, n)`-tangle.
-/

namespace TangleB

namespace PD

variable {a b : ℕ}

/-- Whether the strand is directed away from the crossing at the end `x` of the crossing. -/
def normalizedKauffmanBracket.leavesAt (D : PD a b) (o : D.Orientation)
    (x : D.Crossing × ZMod 4) : Bool :=
  o.out (Sum.inl x)

/-- The number `y(D)` of positive crossings of an oriented diagram.  The four ends of the strands
at a crossing are numbered counterclockwise.  A crossing is positive when the strand behind
leaves it at the end that comes next, counterclockwise, after the end at which the strand in
front leaves it: the direction of the strand in front, turned counterclockwise by less than half
a turn, is the direction of the strand behind. -/
def normalizedKauffmanBracket.positiveCrossings (D : PD a b) (o : D.Orientation) : ℕ :=
  (Finset.univ.filter fun c : D.Crossing => ∃ i : ZMod 4, D.isOver (c, i) = true ∧
    normalizedKauffmanBracket.leavesAt D o (c, i) = true ∧
      normalizedKauffmanBracket.leavesAt D o (c, i + 1) = true).card

/-- The number `x(D)` of negative crossings of an oriented diagram: the crossings at which the
strand behind leaves at the end that comes next, clockwise, after the end at which the strand in
front leaves. -/
def normalizedKauffmanBracket.negativeCrossings (D : PD a b) (o : D.Orientation) : ℕ :=
  (Finset.univ.filter fun c : D.Crossing => ∃ i : ZMod 4, D.isOver (c, i) = true ∧
    normalizedKauffmanBracket.leavesAt D o (c, i) = true ∧
      normalizedKauffmanBracket.leavesAt D o (c, i - 1) = true).card

/-- The normalised Kauffman bracket `K(D) = (-1) ^ x(D) * q ^ (2 * x(D) - y(D)) * ⟨D⟩` of a plane
diagram `D` of an oriented `(m, n)`-tangle, with its orientation `o`.  Here `⟨D⟩` is the Kauffman
bracket `TangleB.PD.bracket` of `D`, the sum over all resolutions `s` of the crossings of
`(-q⁻¹)` to the number of `1`-resolutions in `s` times the flat tangle `s`, read in the linear
Temperley–Lieb category: a combination of crossingless pairings of the `2 n` bottom and `2 m` top
end points with coefficients in `ℤ[q, q⁻¹]`, a closed curve counting `q + q⁻¹`.  The number `x(D)`
counts the negative crossings of `D` and `y(D)` the positive ones, a crossing being positive or
negative according to how the directions of the strand in front and of the strand behind meet.

See more: khovanov-functor-valued-tangles p.30
See more: khovanov-functor-valued-tangles p.29
See more: khovanov-functor-valued-tangles p.31
See more: khovanov-functor-valued-tangles p.30
Convention: `q` is `LaurentPolynomial.T 1`; the `0`-resolution is Kauffman's `A`-smoothing; a crossing is positive when the direction of the strand in front, turned counterclockwise by less than half a turn, is the direction of the strand behind (the right-handed crossing), and then its `0`-resolution respects the orientation. -/
noncomputable def normalizedKauffmanBracket (m n : ℕ) (D : PD (2 * n) (2 * m))
    (o : D.Orientation) : TemperleyLiebB.Diagram (2 * n) (2 * m) →₀ LaurentPolynomial ℤ :=
  ((-1 : LaurentPolynomial ℤ) ^ normalizedKauffmanBracket.negativeCrossings D o *
      LaurentPolynomial.T (2 * (normalizedKauffmanBracket.negativeCrossings D o : ℤ) -
        normalizedKauffmanBracket.positiveCrossings D o)) •
    D.bracket

end PD

end TangleB
