/-
The parameter A = -exp(h/4) of the quantised Kauffman bracket.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The quantum parameter

Over `ℂ⟦h⟧` the Kauffman bracket is taken at `A = -e^(h/4)`, a unit which is `-1` modulo `h`.

## Main definitions

* `Skein.quantumParameter`: this unit.
-/

open PowerSeries

noncomputable section

namespace Skein

/-- The unit `A = -e^(h/4)` of `ℂ⟦h⟧`, the parameter of the quantised Kauffman bracket.

See more: bullock-frohman-kania-bartoszynska-understanding p.3
Convention: `A = -t` for the source's `t = e^(h/4)`: its relation `L + t L₀ + t⁻¹ L∞ = 0` reads `L = A L₀ + A⁻¹ L∞` in the form used for the bracket, so the sign comes from moving the terms across; `s = t² = A²`. -/
def quantumParameter : (PowerSeries ℂ)ˣ where
  val := -rescale (1 / 4 : ℂ) (exp ℂ)
  inv := -rescale (-(1 / 4) : ℂ) (exp ℂ)
  val_inv := by
    rw [neg_mul_neg, exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_apply,
      constantCoeff_exp, map_one]
  inv_val := by
    rw [neg_mul_neg, exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero_apply,
      constantCoeff_exp, map_one]

end Skein
