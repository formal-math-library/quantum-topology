import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Partial theta series

A periodic function `ψ` on the integers gives series on the upper half-plane that sum over half of
the integers only. For an even `ψ` the series without a factor `n` is half a theta series and the
one with a factor `n` is its Eichler integral; for an odd `ψ` it is the other way round. The limits
of the Eichler integrals at rational numbers are quantum invariants of knots and of homology
spheres.

## Main definition

* `Published3.partialTheta ψ j`: the series `∑ n ^ j ψ(n) q ^ (n² / 2M)` of a function `ψ` of
  period `M`.
-/

noncomputable section

namespace Published3

open Complex
open scoped Real UpperHalfPlane

/-- The **partial theta series** of a function `ψ` of period `M`, with a factor `n ^ j`, at a point
`τ` of the upper half-plane: the sum over the integers `n ≥ 0` of `n ^ j ψ(n) q ^ (n² / 2M)`, where
`q ^ a` stands for `exp (2πiaτ)`.

Convention: `ψ` is any function of period `M > 0` and `j` any exponent, where the sources have the exponents `0` and `1` and the signs of a minimal model, of period `M = 2st`, and of a Brieskorn sphere, of period `M = 2P`; for `M = 0` the value has no meaning, as the exponent is divided by zero.

See more: hikami-kirillov-torus-knot-minimal p.3, hikami-quantum-invariant-brieskorn p.7 -/
def partialTheta {M : ℕ} (ψ : ZMod M → ℂ) (j : ℕ) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, (n : ℂ) ^ j * ψ n * exp (π * I * n ^ 2 * τ / M)

end Published3
