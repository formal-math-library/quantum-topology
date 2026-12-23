/-
The terms of the sum in the surgery formula of Reshetikhin and Turaev.
-/
import Canon.LinkPoly.MultiBracket
import Canon.QuantumGroup.QNumber
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The terms of the Kirby sum

In the surgery formula of Reshetikhin and Turaev every component of a framed link carries the
colour `∑ₙ [n] Vₙ`, where `Vₙ` is the irreducible representation of quantum `sl₂` of dimension `n`.
Expanded linearly, the coloured Jones polynomial of the link so coloured is a sum over the families
`(n_c)` of dimensions, one for each component `c`. This file has the term of one family.

## Main definition

* `Published3.WRT.kirbyTerm a D n`: the number `∏_c [n_c] · J_D(n)` at `A = a`.
-/

open Polynomial

namespace Published3.WRT

/-- The **term of the Kirby sum** of the link diagram `D` at the family `n = (n_c)` of dimensions:
the product `∏_c [n_c]` over the components `c` of `D`, times the framed coloured Jones polynomial
`J_D(n)` of `D` with the `n_c`-dimensional irreducible representation of quantum `sl₂` on the
component `c`, both evaluated at `A = a`. Here `A` is the variable of the Kauffman bracket,
`[n] = (A^{2n} - A^{-2n}) / (A² - A⁻²)`, and `J_D(n)` is the bracket of `D`, with its blackboard
framing, in which the component `c` carries the colour `(-1)^{n_c - 1} e_{n_c - 1}`, for the
polynomials with `e_0 = 1`, `e_1 = z` and `z e_j = e_{j+1} + e_{j-1}`.

See more: habiro-unified-wrt p.37
See more: ohtsuki-problems-invariants p.99
Convention: the framed link is given by a diagram with its blackboard framing; the sources' `q^{1/4}` is `-A`, so a positive curl multiplies `J(n)` by `q^{(n²-1)/4}`; `a` is any unit of a commutative ring; a dimension `0` gives `0`. -/
noncomputable def kirbyTerm {R : Type*} [CommRing R] (a : Rˣ) (D : Diagram.PD)
    (n : D.Component → ℕ) : R :=
  (∏ c, QuantumGroup.qInt (a ^ 2) (n c)) *
    LinkPoly.multiBracketAt a D fun c => (-1) ^ (n c - 1) * Chebyshev.S R ((n c : ℤ) - 1)

end Published3.WRT
