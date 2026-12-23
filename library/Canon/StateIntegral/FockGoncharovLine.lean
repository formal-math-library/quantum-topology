/-
The quantum dilogarithm in the normalisation of Fock and Goncharov, and its restriction to the line.
-/
import Canon.StateIntegral.UnitaryLine

/-!
# The quantum dilogarithm `Φ^ħ`

Fock and Goncharov use Faddeev's quantum dilogarithm with the parameter `ħ = b ^ 2` and the
variable `z = 2 π b x`; their function is the inverse of `Φ_b (x)`.

It is meromorphic on the plane; on the real line it has modulus one.

## Main definitions

* `FurtherTheory.fockGoncharovPhi ħ`: the function `Φ^ħ` on the complex plane.
* `Complex.fockGoncharovPhiLine ħ`: its restriction to the real line, a bounded function.
-/

open scoped BoundedContinuousFunction

noncomputable section

namespace FurtherTheory

/-- The quantum dilogarithm `Φ^ħ` of Fock and Goncharov for real `ħ > 0`, a meromorphic function
of `z` on the complex plane: it is `1 / Φ_b (z / 2πb)` with `b = √ħ`. For `|Im z| < π (1 + ħ)` it
is `exp (-1/4 ∫ e^(-ipz) / (sinh (πp) sinh (πħp)) dp/p)` along a contour passing above the
origin, and beyond that strip it is the continuation.

See more: fock-goncharov-quantum-dilogarithm p.31
Convention: ħ is real; for ħ ≤ 0, outside the domain, it is 1, and at a pole the default value is 0. -/
def fockGoncharovPhi (ħ : ℝ) (z : ℂ) : ℂ :=
  (Complex.faddeevPhi (Real.sqrt ħ) (z / (2 * Real.pi * Real.sqrt ħ)))⁻¹

end FurtherTheory

namespace Complex

/-- The quantum dilogarithm `Φ^ħ(z) = exp (-1/4 ∫ e^(-ipz) / (sinh (πp) sinh (πħp)) dp/p)` of
Fock and Goncharov on the real line, the contour passing above the origin, for `ħ > 0`: it is
`1 / Φ_b (z / 2πb)` with `b = √ħ`, and as it has modulus one this is the conjugate of
`Φ_b (z / 2πb)`. It is the restriction to real `z` of the meromorphic function
`FurtherTheory.fockGoncharovPhi ħ`, which it determines.

See more: fock-goncharov-quantum-dilogarithm p.31
See more: fock-goncharov-quantum-dilogarithm p.33
Convention: real arguments only, the values applied to self-adjoint operators; at a complex argument it is `FurtherTheory.fockGoncharovPhi`, of which this is the restriction (recovered by meromorphic continuation); for ħ ≤ 0, outside the domain, it is the constant 1. -/
def fockGoncharovPhiLine (ħ : ℝ) : ℝ →ᵇ ℂ :=
  (star (faddeevPhiLine (Real.sqrt ħ))).compContinuous
    ⟨fun z => z / (2 * Real.pi * Real.sqrt ħ), by fun_prop⟩

end Complex
