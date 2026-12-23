/-
The Kauffman bracket of a coloured unknot with any framing.
-/
import Canon.Published2.KauffmanBracket.UnknotValue

/-!
# The value of a coloured unknot with a framing

A full twist of a band of colour `k`, that is with the Chebyshev polynomial `S_k` of its parallel
copies, multiplies the Kauffman bracket by `(-1) ^ k * A ^ (k ^ 2 + 2 * k)`.  So the unknot of
colour `k` with the framing `f` has the value of the one with framing zero, multiplied by the `f`-th
power of that factor.  For the framing `1` this is the quantum integer `[k + 1]` in `A ^ 2` times
`A ^ (k ^ 2 + 2 * k)`.

## Main definitions

* `Published2.KauffmanBracket.framedUnknotValue A f k`: the value of the unknot with the framing
  `f` and the colour `k`.
-/

namespace Published2.KauffmanBracket

variable {R : Type*} [CommRing R]

/-- The value in the Kauffman bracket with parameter `A` of the unknot with framing `f` coloured by
the Chebyshev polynomial `S_k` of the second kind.  It is the value of the unknot with framing zero
and the same colour, times the `f`-th power of the factor `(-1) ^ k * A ^ (k ^ 2 + 2 * k)` of one
positive full twist.

See more: wong-quantum-invariants-can p.4
See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: the parameter is a unit `A` of any commutative ring and the framing any integer; a positive curl of a diagram with its blackboard framing adds one and multiplies the bracket of a plain strand by `-A ^ 3`, while the second page cited has the opposite exponent. -/
noncomputable def framedUnknotValue (A : Rˣ) (f : ℤ) (k : ℕ) : R :=
  ((((-1) ^ k * A ^ (k ^ 2 + 2 * k)) ^ f : Rˣ) : R) * colouredUnknotValue A k

end Published2.KauffmanBracket
