/-
The Kauffman bracket of a coloured unknot.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The value of a coloured unknot

In Kauffman bracket skein theory a circle without crossings that bounds a disc away from the rest
of the link may be removed at the cost of a factor.  If the circle carries the colour `k`, that is
the combination `S_k` of its parallel copies, the factor is the value of the Chebyshev polynomial
`S_k` at the factor of a single circle.  Up to the sign `(-1) ^ k` it is the quantum integer
`[k + 1]` in `A ^ 2`, the quantum dimension of the colour.

## Main definitions

* `Published2.KauffmanBracket.unknotValue A`: the value `-A ^ 2 - A ^ (-2)` of a circle.
* `Published2.KauffmanBracket.colouredUnknotValue A k`: the value of a circle of colour `k`.
-/

namespace Published2.KauffmanBracket

variable {R : Type*} [CommRing R]

/-- The value `-A ^ 2 - A ^ (-2)` of the unknot with framing zero in the Kauffman bracket with
parameter `A`, the empty link having the value `1`.

See more: le-roots-of-unity p.3
Convention: the parameter is a unit `A` of any commutative ring, the source's being the variable `t` of complex Laurent polynomials. -/
def unknotValue (A : Rˣ) : R := -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2

/-- The value in the Kauffman bracket with parameter `A` of the unknot with framing zero coloured by
the Chebyshev polynomial `S_k` of the second kind, where `S_0 = 1`, `S_1 = z` and
`S_(k + 2) = z * S_(k + 1) - S_k`, and `z ^ m` stands for `m` parallel copies: the value of `S_k` at
that of a single circle.

See more: le-roots-of-unity p.9
See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: the parameter is a unit `A` of any commutative ring, and `S_k` is evaluated instead of dividing by `A ^ 2 - A ^ (-2)`; the source has `k ≥ 0`, and the recurrence gives the values at negative `k`, such as `0` at `k = -1`. -/
noncomputable def colouredUnknotValue (A : Rˣ) (k : ℤ) : R :=
  (Polynomial.Chebyshev.S R k).eval (unknotValue A)

end Published2.KauffmanBracket
