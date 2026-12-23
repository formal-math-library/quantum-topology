/-
Vogel's polynomial, which vanishes at the parameters of all simple Lie algebras.
-/
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Vogel's polynomial

The characters of Vogel's algebra `Λ` for the simple Lie algebras depend on three parameters, which
are determined up to their order and a common factor.  Vogel's polynomial in the three parameters
vanishes for every simple Lie algebra, but not for the Lie superalgebras `D(2,1;α)`.

## Main definitions

* `Published3.Jacobi.vogelPolynomial`: the polynomial.
-/

noncomputable section

namespace Published3.Jacobi

open MvPolynomial

/-- **Vogel's polynomial** in three variables.  With `t` for the sum of the variables it is the
product of the factors `t + a`, `t - a` and `3 a - 2 t` for each of the variables `a`, and of the
factors `a + 2 b` for each pair of distinct variables `a`, `b` in either order.  So it is symmetric
and homogeneous of degree `15`.

See more: lieberum-vassiliev-not-from-semisimple p.7
Convention: over any commutative ring, where the source has `ℂ`. -/
def vogelPolynomial (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  (∏ i, (∑ j, X j + X i)) * (∏ i, (∑ j, X j - X i)) *
    (∏ p ∈ Finset.univ.offDiag, (X p.1 + 2 * X p.2)) * ∏ i, (3 * X i - 2 * ∑ j, X j)

end Published3.Jacobi

end
