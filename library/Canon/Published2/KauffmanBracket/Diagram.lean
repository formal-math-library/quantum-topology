/-
The Kauffman bracket of a link diagram at a unit of a commutative ring, and the factor of a curl.
-/
import Canon.LinkPoly.KauffmanBracket

/-!
# The Kauffman bracket at a unit of a ring

The Kauffman bracket `⟨D⟩` of an unoriented link diagram `D` is a Laurent polynomial in a variable
`A` (`LinkPoly.kauffmanBracket`).  Skein theory over a commutative ring uses its values at the
units of the ring.  They are not invariants of links: a curl in the diagram multiplies the bracket
by the unit `-A ^ 3` or by its inverse, according to its sign, and so does a full twist of the
framing of a framed link.

## Main definitions

* `Published2.KauffmanBracket.diagramValue A D`: the Kauffman bracket of `D` at the unit `A`.
* `Published2.KauffmanBracket.curlFactor A`: the factor `-A ^ 3` of a positive curl.
-/

namespace Published2

namespace KauffmanBracket

variable {R : Type*} [CommRing R]

/-- The **Kauffman bracket of the link diagram `D` at the unit `A`** of the commutative ring `R`:
the element of `R` obtained from the Laurent polynomial `⟨D⟩` by putting `A` for its variable.  It
is `1` on the empty diagram, a further disjoint circle multiplies it by `-A ^ 2 - A⁻¹ ^ 2`, and at
every crossing it is `A` times its value on one smoothing plus `A⁻¹` times its value on the other.
The diagram is unoriented.

See more: ohtsuki-problems-invariants p.8
Convention: the variable `A` of the source's bracket is replaced by a unit of any commutative ring, the source's case being the variable itself in `ℤ[A, A⁻¹]`; the empty diagram has value 1, so one circle has value `-A ^ 2 - A⁻¹ ^ 2`; the `A`-smoothing is that of `LinkPoly.kauffmanBracket`. -/
noncomputable def diagramValue (A : Rˣ) (D : Diagram.PD) : R :=
  LaurentPolynomial.eval₂ (Int.castRingHom R) A (LinkPoly.kauffmanBracket D)

/-- The **curl factor** `-A ^ 3` of the Kauffman bracket at the unit `A` of the commutative ring
`R`, itself a unit of `R`.  A positive twist of the framing of a framed link multiplies its Kauffman
bracket by this factor, and so does a positive curl in a diagram; a negative one multiplies it by
the inverse.

See more: przytycki-search-different-links p.3
See more: przytycki-fundamentals-kbsm p.5 -/
def curlFactor (A : Rˣ) : Rˣ :=
  -A ^ 3

end KauffmanBracket

end Published2
