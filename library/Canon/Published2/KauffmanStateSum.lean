/-
Kauffman's state sum of a knot diagram.
-/
import Canon.BorderedKnot.KauffmanState
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Kauffman's state sum

Kauffman's state sum computes the Alexander polynomial of a knot from a decorated diagram.  Every
Kauffman state contributes a monomial, which its Maslov and Alexander gradings determine.

## Main definitions

* `Published2.kauffmanStateSum`: the state sum of a decorated diagram.
-/

noncomputable section

namespace Published2

open BorderedKnot LaurentPolynomial

/-- **Kauffman's state sum** of a decorated diagram `D` of a knot: the sum of the monomials
`(-1) ^ M(q) * t ^ A(q)` over all Kauffman states `q` of `D`, where `M(q)` and `A(q)` are the Maslov
and the Alexander grading of `q`.  By a theorem of Kauffman it is the Alexander polynomial of the
knot.

See more: ozsvath-szabo-kauffman-states-bordered p.6
See more: ozsvath-szabo-kauffman-states-bordered p.5
Convention: the variable `LaurentPolynomial.T 1` is the square root of `t`, since the contributions of the corners to `A(q)` are half-integers. -/
def kauffmanStateSum (D : MarkedSlicedDiagram) : LaurentPolynomial ℤ :=
  ∑ᶠ q ∈ {q | D.IsKauffmanState q},
    (D.stateMaslov q).negOnePow • T (2 * D.stateAlexander q).num

end Published2
