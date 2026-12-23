/-
The formal connection form with simple poles on the punctured plane.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The formal connection form of the punctured plane

On the complex plane without the points `p_l` the form `ω = (2πi)⁻¹ ∑_l r_l dz / (z - p_l)` has a
simple pole at each puncture, with residues `r_l` in an algebra of formal series in noncommuting
variables. Its iterated integrals along loops give Chen's expansion of the free group.

## Main definitions

* `Published2.FormalConnection.fuchsianForm p r`: the form with the poles `p_l` and the residues
  `r_l`.
-/

namespace Published2.FormalConnection

/-- The **connection form of the punctured plane** with the poles `p_l` and the residues `r_l`:
`ω = (2πi)⁻¹ ∑_l r_l dz / (z - p_l)`. Its value at the point `z` on the tangent vector `v` is
`(2πi)⁻¹ ∑_l v / (z - p_l) r_l`.

See more: cdm-vassiliev-book p.361
Convention: in the source `r_l` is the variable `X_l` of an algebra of series in noncommuting variables; here the residues lie in any complex vector space, such as the series given by the coefficients of all words. At a pole, outside the domain of the form, its term is zero. -/
noncomputable def fuchsianForm {L A : Type*} [Fintype L] [AddCommGroup A] [Module ℂ A] (p : L → ℂ)
    (r : L → A) (z : ℂ) : ℂ →ₗ[ℂ] A :=
  LinearMap.toSpanSingleton ℂ A
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∑ l, (z - p l)⁻¹ • r l)

end Published2.FormalConnection
