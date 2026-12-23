import Canon.GroupTheory.MagnusExpansion
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Coefficients of the Magnus expansion

The Magnus expansion turns an element of a free group into a formal power series in variables that
do not commute. Its coefficients are the coefficients of the Taylor formula of the free group.

## Main definitions

* `Published2.magnusCoefficient R w v`: the coefficient of the monomial `v` in the Magnus expansion
  of `w`.
-/

namespace Published2

/-- The **coefficient** of the monomial `X_{i₁} ⋯ X_{iₙ}` in the Magnus expansion of an element `w`
of a free group, the power series obtained by replacing each generator `x_i` by `1 + X_i`. The
monomial is given by the list `v = [i₁, …, iₙ]` of its variables, in their order.

Convention: coefficients lie in any commutative ring `R`, such as the integers or the rationals, and generators are indexed by any type `X`.

See more: cdm-vassiliev-book p.355 -/
noncomputable def magnusCoefficient (R : Type*) [CommRing R] {X : Type*} (w : FreeGroup X)
    (v : List X) : R :=
  (FreeAlgebra.basisFreeMonoid R X).repr
    (GradedCompletion.component (FreeAlgebra.gradedPart R X) v.length (FreeGroup.magnus R X w))
    (FreeMonoid.ofList v)

end Published2
