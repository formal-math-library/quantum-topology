import Canon.LinkPoly.ColoredJones
import Canon.RingTheory.PowerSeries.ExpExpansion

/-!
# The coloured Jones polynomial as a power series in `h`

The coloured Jones polynomial `J^N` of a knot is a Laurent polynomial in a root of `q`.  After the
substitution `q = e^h` it is a power series `J^N = ∑ J^N_n hⁿ` in `h`, whose coefficients are
Vassiliev invariants of the knot.

## Main definition

* `Published3.coloredJonesSeries D o N`: this power series, for an oriented link diagram and a
  colour `N`.
-/

namespace Published3

open Diagram

/-- The **coloured Jones polynomial written as a power series in `h`**: the series
`J^N = ∑ J^N_n hⁿ` with rational coefficients that the unframed coloured Jones polynomial `J^N` of
an oriented link diagram becomes for `q = e^h`.  The colour `N` is the dimension of the
representation of `sl₂`, and the polynomial has the value
`[N] = q^{(N-1)/2} + q^{(N-3)/2} + ⋯ + q^{-(N-1)/2}` on the unknot, so that the series of the unknot
is `(e^{Nh/2} - e^{-Nh/2}) / (e^{h/2} - e^{-h/2})`.  The polynomial is
`LinkPoly.coloredJones`, which is written in the variable `A` of the Kauffman bracket with
`q = A⁴`, and the substitution is `A = e^{h/4}`.

See more: cdm-vassiliev-book p.324
Convention: `q` is the book's, the inverse of the variable `t` of the Jones polynomial, so that `q = A⁴`; the knot is given by an oriented diagram; a link with several components carries one colour, with the framing corrected by the total writhe, as in `LinkPoly.coloredJones`. -/
noncomputable def coloredJonesSeries (D : PD) (o : D.Orientation) (N : ℕ) : PowerSeries ℚ :=
  LaurentPolynomial.expExpansion (1 / 4) (LinkPoly.coloredJones D o N)

end Published3
