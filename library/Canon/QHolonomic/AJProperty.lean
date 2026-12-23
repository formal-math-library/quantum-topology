/-
The AJ property of a knot of the 3-sphere.
-/
import Canon.APolynomial
import Canon.ColoredJones.KnotFunction
import Canon.QHolonomic.RecurrencePolynomial
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The AJ property of a knot

The coloured Jones function `J : ℤ → ℤ[t, t⁻¹]` of a knot of the 3-sphere is annihilated by
operators of the quantum torus over `ℤ[t, t⁻¹]`, in which `L M = t² M L`; the generator of least
degree in `L` of the ideal that they span in the localised torus `ℚ(t, M)[L^±1]`, with coprime
coefficients in `ℤ[t, t⁻¹][M]`, is the recurrence polynomial of the knot.  The knot has the AJ
property when the recurrence polynomial at `t = -1` is the A-polynomial of the knot, with its
factor `L - 1`, times a nonzero polynomial in `M`.

## Main definitions

* `QHolonomic.HasAJProperty K`: the knot `K` of the 3-sphere has the AJ property.
-/

open scoped Manifold

namespace QHolonomic

open Polynomial

open scoped LaurentPolynomial

/-- The knot `K` of the 3-sphere has the AJ property.  Let `J : ℤ → ℤ[t, t⁻¹]` be the coloured
Jones function of `K`, and `α = ∑ α_j(t, M) L^j` a recurrence polynomial of `J`: a generator of
the extension of the recurrence ideal of `J`, in the quantum torus over `ℤ[t, t⁻¹]` with
`L M = t² M L`, to the localised torus `ℚ(t, M)[L^±1]`, of least degree in `L`, whose coefficients
`α_j` lie in `ℤ[t, t⁻¹][M]` and have no common divisor other than units.  Let `A₀` be a polynomial
in `L` and `M` with integer coefficients such that `(L - 1) * A₀` is an A-polynomial of `K`.  The
property asks for a nonzero polynomial `f` in `M` with rational coefficients such that `α`, with
`t` put equal to `-1`, is `f(M) * (L - 1) * A₀(L, M)`.

The function `J` is determined by `K`, the polynomial `α` up to a factor `± t ^ a` and `A₀` up
to sign, so the property does not depend on them.

See more: standard textbooks
Convention: `t` is the variable for which the unknot has `(t ^ (2 * n) - t ^ (-2 * n)) / (t ^ 2 - t ^ (-2))`; `J 0 = 0` and `J (-n) = -J n`; `L` is the outer variable of `α` and `X 0` in `A₀`, `M` the inner one and `X 1`; the library's A-polynomial keeps its factor `L - 1`, so `A₀` is the source's `A_K`. -/
def HasAJProperty (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Prop :=
  ∃ (J : ℤ → ℤ[T;T⁻¹]) (α : ℤ[T;T⁻¹][X][X]) (A₀ : MvPolynomial (Fin 2) ℤ) (f : ℚ[X]),
    ColoredJones.IsJonesFunction K J ∧
    IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α ∧
    Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀) ∧
    f ≠ 0 ∧
    α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
      C f * (X - 1) * (MvPolynomial.aeval ![X, C X] A₀ : ℚ[X][X])

end QHolonomic
