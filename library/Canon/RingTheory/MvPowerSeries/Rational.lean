import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Rational power series in finitely many variables and their maximal ideal

For a natural number `k`, the ring `ℚ[[x₁, …, x_k]]` of formal power series in `k` variables with
rational coefficients is Mathlib's `MvPowerSeries (Fin k) ℚ`. It is a local ring, since `ℚ` is a
field, and its maximal ideal consists of the series without constant term.

## Main definitions

* `RationalPowerSeries k`: the `ℚ`-algebra `ℚ[[x₁, …, x_k]]`.
* `RationalPowerSeries.maximalIdeal k`: the maximal ideal of `ℚ[[x₁, …, x_k]]`.
-/

/-- The `ℚ`-algebra `ℚ[[x₁, …, x_k]]` of formal power series in `k` variables with rational
coefficients. The variables are indexed by `Fin k`, and the `i`-th one is `MvPowerSeries.X i`. -/
abbrev RationalPowerSeries (k : ℕ) : Type :=
  MvPowerSeries (Fin k) ℚ

namespace RationalPowerSeries

/-- The maximal ideal `𝔪` of the local ring `ℚ[[x₁, …, x_k]]`: the ideal of its non-units, which
is the only maximal ideal of this ring.

See more: khovanov-rozansky-matrix-factorizations-i p.18
See more: khovanov-rozansky-matrix-factorizations-i p.18 -/
noncomputable def maximalIdeal (k : ℕ) : Ideal (RationalPowerSeries k) :=
  IsLocalRing.maximalIdeal (RationalPowerSeries k)

end RationalPowerSeries
