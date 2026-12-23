/-
The Fourier multiplier of the Beurling–Ahlfors transform.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The Fourier multiplier of the Beurling–Ahlfors transform

The Beurling–Ahlfors transform `S = ∂ ∂̄⁻¹` turns the derivative `∂̄ u` of a function `u` of a
complex variable into the derivative `∂ u`.  It commutes with translations, so it multiplies the
exponential functions by numbers.

## Main definition

* `Published2.BeurlingTransform.multiplier ξ η`: the factor at the frequency `(ξ, η)`.
-/

namespace Published2.BeurlingTransform

/-- The **Fourier multiplier of the Beurling–Ahlfors transform** `S`, which sends `∂̄ u` to `∂ u`:
the number `(ξ - i η) / (ξ + i η)` by which `S` multiplies the function `exp (i (ξ x + η y))` of the
complex variable `x + i y`.  For periodic functions the frequencies `ξ` and `η` are multiples of a
fixed number, which cancels, so they may be taken as integers.

Original citation: Ahlfors, Lectures on Quasiconformal Mappings.
See more: standard notion (Clop, Cruz, Weighted estimates for Beltrami equations, arXiv:1112.5573, Section 3)
Convention: the value at the frequency zero is zero: constants are no derivatives of periodic functions, and `S` sends them to zero. -/
noncomputable def multiplier (ξ η : ℝ) : ℂ :=
  (ξ - Complex.I * η) / (ξ + Complex.I * η)

end Published2.BeurlingTransform
