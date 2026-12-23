import Canon.Analysis.UnitaryGroup.Schrodinger
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Weyl operators in the Schrödinger representation

The Heisenberg group acts on `L²(ℝ^I)` by translations and by multiplications with characters.
The operator of a point `(p, q)` of the phase space `ℝ^I × ℝ^I` is the exponential of
`2πi (p · D + q · X)`, where `X i` is the multiplication by `x i` and `D i = (2πi)⁻¹ ∂/∂x i`.

## Main definitions

* `Published.Heisenberg.weylOperator p q`: this operator.
-/

noncomputable section

open Real

namespace Published.Heisenberg

variable {I : Type*} [Fintype I]

/-- The *Weyl operator* of the point `(p, q)` of the phase space in the *Schrödinger representation*
of the Heisenberg group on `L²(ℝ^I)`: the translation by `p` followed by a multiplication with a
function of modulus one. It sends `f` to `x ↦ exp (2πi q · x + πi p · q) f (x + p)`.

See more: standard textbooks
Convention: the normalisation is that of Folland's book on harmonic analysis in phase space, at Planck's constant one: the operator is `exp (2πi (p · D + q · X))`, with `[D i, X i] = 1 / (2πi)`. -/
def weylOperator (p q : I → ℝ) : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  Schrodinger.phase ⟨fun x => 2 * π * (q ⬝ᵥ x) + π * (p ⬝ᵥ q), by fun_prop⟩ *
    Schrodinger.translation p

end Published.Heisenberg

end
