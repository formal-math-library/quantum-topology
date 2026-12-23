import Canon.StateIntegral.Dilogarithm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The quantum gamma function at a root of unity

Let `r > 1` and `q = exp (πi / r)`. The quantum number of `z` is
`[z] = (q ^ z - q ^ (-z)) / (q - q⁻¹) = sin (πz / r) / sin (π / r)`. The quantum gamma function
`Γ_r` of the level `r` is the meromorphic function with `Γ_r(1) = 1` and `Γ_r(z + 1) = [z] Γ_r(z)`
that is given by the double sine function with the periods `1` and `r`. At the positive integers its
values are the quantum factorials, `Γ_r(n + 1) = [n]!`.

The infinite product that defines the `q`-gamma function for `|q| < 1` does not converge on the unit
circle. Here `Γ_r` is written with Faddeev's quantum dilogarithm, from which the double sine
function differs by the exponential of a quadratic polynomial.

## Main definition

* `Published.QuantumGroup.quantumGamma`: the quantum gamma function of level `r`.
-/

noncomputable section

namespace Published.QuantumGroup

open Complex

/-- The **`q`-gamma function for `q` on the unit circle**, at `q = exp (πi / r)`: the gamma function
`Γ_r` of the quantum numbers `[z] = sin (πz / r) / sin (π / r)`, for a real number `r > 1`. With
`w = z - (r + 1) / 2` and `b = r ^ (-1 / 2)` it is `√r (2 sin (π / r)) ^ (1 - z) S(z)`, where
`S(z) = exp (-πi w ^ 2 / (2r)) Φ_b(0) / Φ_b(ibw)` is the double sine function with
`S(z + 1) = 2 sin (πz / r) S(z)` and `S(z + r) = 2 sin (πz) S(z)`.

See more: standard notion (M. Nishizawa and K. Ueno, Integral solutions of q-difference equations of the
hypergeometric type with |q| = 1)
Convention: the gamma function for `q = exp (πi / r)` on the unit circle, normalised by the value `1` at `1`; real `r > 1`; the value at a pole is `0`. -/
def quantumGamma (r : ℝ) (z : ℂ) : ℂ :=
  let w := z - (r + 1) / 2
  √r * (2 * Real.sin (Real.pi / r)) ^ (1 - z) * exp (-Real.pi * I * w ^ 2 / (2 * r)) *
    faddeevPhi (√r)⁻¹ 0 / faddeevPhi (√r)⁻¹ (I * w / √r)

end Published.QuantumGroup
