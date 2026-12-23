import Canon.PlaneCurve.Germ
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Convergent series in two variables, as series in one of them

The Weierstrass preparation theorem writes a convergent power series in `x` and `y` as the product
of a unit and a polynomial in `y`, whose coefficients are convergent power series in `x`.

## Main definitions

* `Published2.ConvergentSeries.seriesInX`: the algebra `ℂ{x}`, inside `ℂ{x, y}`.
* `Published2.ConvergentSeries.polynomialInY`: the inclusion of `ℂ{x}[y]` in `ℂ{x, y}`.
-/

namespace Published2.ConvergentSeries

open MvPowerSeries

/-- The algebra **`ℂ{x}`** of convergent power series in the first variable, as a subalgebra of
`ℂ{x, y}`: it consists of the series in which `y` does not occur.

See more: standard textbooks -/
def seriesInX : Subalgebra ℂ PlaneCurve.convergentSeries where
  carrier := {f | ∀ d : Fin 2 →₀ ℕ, d 1 ≠ 0 → coeff d f.1 = 0}
  mul_mem' := fun {f g} hf hg d hd => by
    classical
    refine (coeff_mul d f.1 g.1).trans (Finset.sum_eq_zero fun p hp => ?_)
    rcases eq_or_ne (p.1 1) 0 with h | h
    · rw [hg p.2 fun h' => hd (by
        rw [← Finset.mem_antidiagonal.1 hp, Finsupp.add_apply, h, h']), mul_zero]
    · rw [hf p.1 h, zero_mul]
  add_mem' := fun {f g} hf hg d hd =>
    (map_add (coeff d) f.1 g.1).trans (by rw [hf d hd, hg d hd, add_zero])
  algebraMap_mem' := fun c d hd => by
    classical
    refine (coeff_C d c).trans (if_neg fun h => hd ?_)
    rw [h, Finsupp.zero_apply]

/-- The **inclusion of `ℂ{x}[y]` in `ℂ{x, y}`**: a polynomial in `y` whose coefficients are
convergent power series in `x` is a convergent power series in `x` and `y`.

See more: standard textbooks -/
noncomputable def polynomialInY :
    Polynomial seriesInX →ₐ[seriesInX] PlaneCurve.convergentSeries :=
  Polynomial.aeval (PlaneCurve.X 1)

end Published2.ConvergentSeries
