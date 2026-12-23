import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Field.Rat

/-!
# The formal logarithm of a power series

For a rational power series `f` with constant coefficient `1`, the logarithm
`log f = (f - 1) - (f - 1) ^ 2 / 2 + (f - 1) ^ 3 / 3 - ⋯` is again a power series: `f - 1` has
no constant term, so only the powers `(f - 1) ^ k` with `k ≤ m` have a term in `X ^ m`. This
file defines the logarithm by these finite sums. It is the logarithm that Bar-Natan and Dancso
apply to the Alexander polynomial at `e ^ x` in formula (22) of *Finite type invariants of
w-knotted objects I*.

## Main definitions

* `PowerSeries.formalLog`: the formal logarithm of a rational power series.
-/

namespace PowerSeries

/-- The **formal logarithm** of a rational power series `f` with constant coefficient `1`:
the series `log f = ∑ (-1) ^ j (f - 1) ^ (j + 1) / (j + 1)`, summed over all `j ≥ 0`. It is
given coefficient by coefficient: the coefficient of `X ^ m` in `log f` is the sum, over
`j = 0, …, m - 1`, of `(-1) ^ j / (j + 1)` times the coefficient of `X ^ m` in
`(f - 1) ^ (j + 1)`; the higher powers of `f - 1` have no term in `X ^ m`.

See more: bar-natan-dancso-w-knotted-i p.37
See more: cdm-vassiliev-book p.484
Convention: the logarithm is meant for a series with constant coefficient `1`; for any other series the same finite sums are taken, which give `0` on every constant series. -/
noncomputable def formalLog (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ∑ j ∈ Finset.range m,
    ((-1) ^ j / (j + 1) : ℚ) * PowerSeries.coeff m ((f - 1) ^ (j + 1))

end PowerSeries
