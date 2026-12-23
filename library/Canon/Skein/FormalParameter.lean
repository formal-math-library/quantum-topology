/-
The parameter of the formal-deformation Kauffman bracket skein module.
-/
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.Complex.Basic

/-!
# The formal Kauffman parameter `-exp(iħ/4)`

Charles and Marché deform the skein module at `A = -1` over the ring `ℂ[[ħ]]` of formal power
series, with the Kauffman variable specialised to the power series `-exp(iħ/4)`.  Skein modules
take an invertible parameter, so this file packages that series as a unit of `PowerSeries ℂ`.

## Main definitions

* `Skein.formalParameter`: the unit `-exp(iħ/4)` of `ℂ[[ħ]]`, where `ħ = PowerSeries.X`.
-/

open PowerSeries

noncomputable section

namespace Skein

/-- The formal Kauffman parameter `A = -exp(iħ/4)`, a unit of the ring `ℂ[[ħ]]` of formal power
series in `ħ = PowerSeries.X`.  Its `n`-th coefficient is `-(i/4)^n / n!`, and its inverse is the
series `-exp(-iħ/4)`.

See more: charles-marche-multicurves p.5
Convention: `ħ` is the variable `PowerSeries.X`; the module `K(M, -exp(iħ/4))` of the source is the skein module `Skein.SkeinModule` of `M` over `PowerSeries ℂ` at this unit. -/
def formalParameter : (PowerSeries ℂ)ˣ where
  val := -rescale (Complex.I / 4) (exp ℂ)
  inv := -rescale (-(Complex.I / 4)) (exp ℂ)
  val_inv := by
    rw [neg_mul_neg, exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_apply,
      constantCoeff_exp, map_one]
  inv_val := by
    rw [neg_mul_neg, exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero_apply,
      constantCoeff_exp, map_one]

end Skein
