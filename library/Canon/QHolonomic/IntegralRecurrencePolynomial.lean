import Canon.QHolonomic.RecurrencePolynomial
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Recurrence polynomials with integer Laurent coefficients

Let `f : ℤ → R` be a discrete function with values in a domain `R` with a unit `t`. The
recurrence polynomial of the literature on the AJ conjecture is a generator `α = ∑ α_j(M) L^j` of
the extension of the recurrence ideal of `f` to the localised quantum torus `R(M)[L^±1]` that is
a polynomial in `L` of least possible degree whose coefficients are polynomials in `M` over the
integer Laurent polynomials `ℤ[t, t⁻¹]` without a common factor. Here the coefficients are
integer Laurent polynomials in a formal variable, which is read as the unit `t` of `R`.

## Main definitions

* `QHolonomic.IsIntegralRecurrencePolynomial t f α`: `α` is a recurrence polynomial of `f` with
  coefficients in `ℤ[t, t⁻¹][M]`.
-/

open Polynomial

namespace QHolonomic

variable {R : Type*} [CommRing R] [IsDomain R]

open LaurentPolynomial in
/-- `α` is a recurrence polynomial of the discrete function `f : ℤ → R`: `α = ∑ α_j(M) L^j` is a
polynomial in `L` whose coefficients `α_j` are polynomials in `M` over the integer Laurent
polynomials `ℤ[t, t⁻¹]`; read in `R[M][L]`, it generates the extension of the recurrence ideal of
`f` to the localised quantum torus `R(M)[L^±1]`; its coefficients have no common divisor in
`ℤ[t, t⁻¹][M]` other than units; and its degree in `L` is the least possible for a generator.
For `f` the coloured Jones function of a knot, with `R = ℂ[t, t⁻¹]`, this is the recurrence
polynomial (the noncommutative `A`-polynomial) of the knot, determined up to a sign and a power
of `t`.

See more: le-colored-jones-a-polynomial p.3; le-tran-aj-conjecture p.2; garoufalidis-characteristic-deformation p.6
Convention: the coefficients are integer Laurent polynomials in a formal variable, read in `R` by sending that variable to the unit `t`; in the sources `R` is the ring of complex Laurent polynomials and `t` its variable, so that this is the inclusion, and `α` is fixed up to a factor `±t^a`. -/
def IsIntegralRecurrencePolynomial (t : Rˣ) (f : ℤ → R) (α : ℤ[T;T⁻¹][X][X]) : Prop :=
  GeneratesRecurrence t f (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t))) ∧
    α.IsPrimitive ∧
    ∀ β : R[X][X], GeneratesRecurrence t f β →
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) t))).natDegree ≤
        β.natDegree

end QHolonomic
