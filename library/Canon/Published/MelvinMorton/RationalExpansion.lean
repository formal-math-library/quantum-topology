/-
The rational form of Rozansky's integral Melvin–Morton expansion.
-/
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Rational expansions

Rozansky proved that the coefficient of `(q - 1) ^ n` in the integral Melvin–Morton expansion of a
knot is a polynomial in `α² = t + t⁻¹ - 2` divided by the power `2 n + 1` of the Alexander polynomial.
This file defines the series of this form.

## Main definitions

* `Published.MelvinMorton.rationalExpansion Δ P`: the series `∑ₙ Pₙ / Δ ^ (2 n + 1) * (q - 1) ^ n`.
-/

namespace Published.MelvinMorton

/-- The *rational expansion* with denominator `Δ` and numerators `P₀, P₁, P₂, …`, all of them
polynomials in `α²` with integer coefficients: the series

`∑ₙ Pₙ / Δ ^ (2 n + 1) * (q - 1) ^ n`

in `q - 1` and `α²`. Here `Δ` has the constant coefficient `1`, as the Alexander polynomial of a knot
has, and `1 / Δ` is its inverse among the power series in `α²`. By a theorem of Rozansky the integral
Melvin–Morton expansion of a knot is of this form with the Alexander polynomial as `Δ`.

See more: habiro-unified-wrt p.26
Convention: the polynomials in `t + t⁻¹` of the source are written in the variable `α² = t + t⁻¹ - 2`, which is zero at `t = 1`; a series in `q - 1` and `α²` is a power series in `q - 1` whose coefficients are power series in `α²`; for a `Δ` without an inverse `1 / Δ` is read as zero. -/
noncomputable def rationalExpansion (Δ : Polynomial ℤ) (P : ℕ → Polynomial ℤ) :
    PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun n => (P n : PowerSeries ℤ) * Ring.inverse (Δ : PowerSeries ℤ) ^ (2 * n + 1)

end Published.MelvinMorton
