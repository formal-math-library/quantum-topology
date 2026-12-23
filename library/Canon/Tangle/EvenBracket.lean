/-
The Kauffman bracket of a plane diagram of an `(m, n)`-tangle as a morphism of the linear
Temperley–Lieb category, after Khovanov, A functor-valued invariant of tangles, §3.2.
-/
import Canon.Tangle.KauffmanBracket

/-!
# The bracket of a diagram of an `(m, n)`-tangle

A plane diagram of an `(m, n)`-tangle has `2 * n` end points on its bottom line and `2 * m` end
points on its top line.  Each of its resolutions is a flat tangle, and the bracket of the diagram
is the sum of these flat tangles, weighted by powers of `-q⁻¹`, in the linear Temperley–Lieb
category, where it is a morphism from the object `n` to the object `m`.

## Main definition

* `TangleB.PD.kauffmanBracket m n D`: the bracket `⟨D⟩` of a diagram `D` of an `(m, n)`-tangle.
-/

namespace TangleB

namespace PD

/-- The Kauffman bracket `⟨D⟩` of a diagram `D` of an unoriented `(m, n)`-tangle, which has
`2 * n` end points on the bottom line and `2 * m` end points on the top line: the sum over all
resolutions `s` of `D` of `(-q⁻¹) ^ #(s)` times the flat tangle `s`, where a resolution takes the
`0`-resolution or the `1`-resolution at every crossing and `#(s)` is the number of crossings at
which `s` takes the `1`-resolution.  The sum is formed in the linear Temperley–Lieb category,
where it is a morphism from `n` to `m`: a combination, with coefficients in `ℤ[q, q⁻¹]`, of the
crossingless pairings of the `2 * n` bottom and `2 * m` top end points, in which a flat tangle is
the pairing of the end points by its arcs times `q + q⁻¹` for each of its closed curves.  The
bracket `TangleB.PD.bracket` of the code `D` is the same sum.

See more: khovanov-functor-valued-tangles p.30
See more: khovanov-functor-valued-tangles p.29
Convention: the diagram is given by its code, and `q` is `LaurentPolynomial.T 1`; the `0`-resolution is the `A`-smoothing; a code that is not the code of a diagram in the plane may have resolutions whose curves cross each other, and these contribute zero.
-/
noncomputable def kauffmanBracket (m n : ℕ) (D : PD (2 * n) (2 * m)) :
    TemperleyLiebB.Diagram (2 * n) (2 * m) →₀ LaurentPolynomial ℤ :=
  ∑ s : D.State,
    if h : TemperleyLiebB.IsDiagram (D.partner s) then
      Finsupp.single (D.pairing s h)
        ((-LaurentPolynomial.T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ D.numCircles s)
    else 0

end PD

end TangleB
