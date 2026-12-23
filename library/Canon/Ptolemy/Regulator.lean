/-
The regulator on flattenings with values modulo 4π².
-/
import Canon.RingTheory.KTheory.ExtendedBloch

/-!
# The regulator modulo `4π²`

`ExtendedBloch.rogers` is the extended Rogers dilogarithm modulo `π²`. On flattenings with
`exp w₀ + exp w₁ = 1`, both logarithms being shifted by even multiples of `πi` only, the same
expression is well defined modulo `4π²`; this is the regulator of the extended Bloch group.

## Main definitions

* `ExtendedBloch.regulator`: the regulator of a flattening.
-/

noncomputable section

open scoped Real

namespace ExtendedBloch

/-- The regulator of a flattening, modulo `4π²`: with `z = exp w₀`, `Log` the principal
logarithm, `w₀ = Log z + pπi` and `w₁ = Log (1 - z) + qπi` for even integers `p`, `q`, it is
`Li₂ z + (Log z + pπi) (Log (1 - z) - qπi) / 2 - π²/6`, written as
`Li₂ z + w₀ Log (1 - z) - w₀ w₁ / 2 - π²/6`.

See more: gtz-complex-volume-sl p.14
Convention: over the cut `(1, ∞)` both the dilogarithm and the logarithm are their limits from the lower half-plane, which leaves the class unchanged. -/
def regulator (w : Cover) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) :=
  QuotientAddGroup.mk (Complex.dilog w.proj + w.1.1 * Complex.log (1 - w.proj) -
    w.1.1 * w.1.2 / 2 - (π : ℂ) ^ 2 / 6)

end ExtendedBloch

end
