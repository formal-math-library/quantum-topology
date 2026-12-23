import Canon.AlgebraicSet.Curve
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-!
# The places of the field of rational functions at the points of the line

## Main definitions

* `Published2.AffineLine.place a`: the place of the field of rational functions `k(X)` at `a`.
-/

namespace Published2.AffineLine

open Polynomial IsDedekindDomain
open scoped RatFunc

/-- The **place of the field of rational functions `k(X)` at a point `a`** of the affine line over
the field `k`: its valuation is the order of vanishing at `a`, given by the prime ideal of the
polynomials `f` with `f(a) = 0`, and its valuation ring consists of the fractions `f / g` of
polynomials with `g(a) ≠ 0`, the functions without a pole at `a`.

See more: standard textbooks -/
noncomputable def place {k : Type*} [Field k] (a : k) : AlgebraicSet.Place k k⟮X⟯ where
  ring := (HeightOneSpectrum.valuation k⟮X⟯ {
    asIdeal := .span {X - C a}
    isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).2 (prime_X_sub_C a)
    ne_bot := by simpa using X_sub_C_ne_zero a }).valuationSubring
  algebraMap_mem c := by
    rw [IsScalarTower.algebraMap_apply k k[X] k⟮X⟯]
    exact HeightOneSpectrum.valuation_le_one _ _
  isDiscreteValuationRing := inferInstance

end Published2.AffineLine
