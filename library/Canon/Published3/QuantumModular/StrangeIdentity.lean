import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Published3.QuantumModular.PartialTheta
import Canon.QuantumModular.PeriodicSign

/-!
# The two sides of Zagier's strange identity

The Eichler integral of the Dedekind eta function is a series on the upper half-plane, and the
series `q ^ (1 / 24) ∑ (q; q)_n` of Kontsevich makes sense at the roots of unity only, where it
breaks off. The strange identity of Zagier equates the two: the second is the limit of the first at
each rational number.

## Main definitions

* `Published3.etaEichlerIntegral`: the Eichler integral of the Dedekind eta function.
* `Published3.kontsevichFunction`: Kontsevich's series, as a function of the rational numbers.
-/

noncomputable section

namespace Published3

open Complex
open scoped Real UpperHalfPlane

/-- The **Eichler integral of the Dedekind eta function**: the function
`- (1 / 2) ∑ n χ(n) q ^ (n² / 24)` on the upper half-plane, where `q = exp (2πiτ)`, the sum is over
the integers `n ≥ 0`, and `χ` is the sign of period `12` with value `1` at `± 1`, value `-1` at
`± 5`, and value `0` elsewhere.

See more: hikami-kirillov-torus-knot-minimal p.6 -/
def etaEichlerIntegral (τ : ℍ) : ℂ :=
  -(1 / 2) * partialTheta
    (fun r : ZMod 12 => (QuantumModular.minimalModelSign 2 3 1 1 r.val : ℂ)) 1 τ

/-- **Kontsevich's function** on the rational numbers: at `x`, with the root of unity
`q = exp (2πix)`, the number `q ^ (1 / 24) ∑ (q; q)_n`, where `q ^ (1 / 24)` is `exp (2πix / 24)`
and `(q; q)_n = (1 - q) (1 - q²) ⋯ (1 - q ^ n)`. The sum over `n ≥ 0` breaks off before the
denominator of `x`, which is the order of `q`, since the later terms vanish.

See more: hikami-kirillov-torus-knot-minimal p.6 -/
def kontsevichFunction (x : ℚ) : ℂ :=
  exp (2 * π * I * x / 24) *
    ∑ n ∈ Finset.range x.den, Ring.qPochhammer (exp (2 * π * I * x)) (exp (2 * π * I * x)) n

end Published3
