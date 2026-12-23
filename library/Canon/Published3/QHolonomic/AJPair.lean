/-
The relation of the AJ conjecture between a discrete function and a polynomial.
-/
import Canon.APolynomial
import Canon.ColoredJones.KnotFunction
import Canon.QHolonomic.MEssentialEquality
import Canon.QHolonomic.RecurrencePolynomial
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The relation of the AJ conjecture

The AJ conjecture compares two polynomials in the variables `M` and `L` that belong to a knot: the
value at `t = -1` of the recurrence polynomial of its coloured Jones function, and its A-polynomial.
The two sides are computed from different data of the knot, so the relation is stated here for a
function and a polynomial, and then for a knot with a given A-polynomial.

## Main definitions

* `Published3.IsAJPair J A`: the function `J` and the polynomial `A` satisfy the relation.
* `Published3.HasAJPropertyWith K A`: the polynomial `A` is an A-polynomial of the knot `K`, and the
  coloured Jones function of `K` and `A` satisfy the relation.
-/

open Polynomial
open scoped LaurentPolynomial Manifold

namespace Published3

/-- The function `J : ℤ → ℤ[t, t⁻¹]` and the polynomial `A` in `L` and `M` form an **AJ pair**: `J`
has a recurrence polynomial `α(t, M, L)`, and `α(-1, M, L)` is equal to `A` up to a factor that
depends on `M` only.

See more: le-tran-aj-conjecture p.2
See more: le-colored-jones-a-polynomial p.3
Convention: `L` is the outer variable of `A` and of `α`, and `M` the inner one; the factor is a nonzero rational function of `M`. -/
def IsAJPair (J : ℤ → ℤ[T;T⁻¹]) (A : ℂ[X][X]) : Prop :=
  ∃ α : ℤ[T;T⁻¹][X][X],
    QHolonomic.IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α ∧
    QHolonomic.IsMEssentiallyEqual
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-1)))) A

/-- The knot `K` of the 3-sphere satisfies the **AJ conjecture with the A-polynomial `A`**: the
polynomial `A` is an A-polynomial of `K`, and it forms an AJ pair with the coloured Jones function
of `K`.

See more: le-tran-aj-conjecture p.2
Convention: in `A` the variable `L` is `X 0` and `M` is `X 1`; the A-polynomial keeps the factor `L - 1` of the abelian representations. -/
def HasAJPropertyWith (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (A : MvPolynomial (Fin 2) ℤ) : Prop :=
  Knot.IsAPolynomial K A ∧
    ∃ J : ℤ → ℤ[T;T⁻¹], ColoredJones.IsJonesFunction K J ∧
      IsAJPair J (MvPolynomial.aeval ![X, C X] A)

end Published3
