/-
The isotropic vector of a spinor of three-dimensional space.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The isotropic vector of a spinor

A vector `x` of `ℂ³` is isotropic if `x₀² + x₁² + x₂² = 0`.  Cartan defines the spinors of
three-dimensional space by parametrising these vectors by two complex numbers: the pair `(ξ₀, ξ₁)`
and its negative give the same isotropic vector, and every isotropic vector arises in this way.

## Main definition

* `Published2.Spinor.isotropicVector ξ`: the isotropic vector of the spinor `ξ`.
-/

namespace Published2.Spinor

/-- The *isotropic vector* of the spinor `ξ = (ξ₀, ξ₁)` of three-dimensional space: the vector
`(ξ₀² - ξ₁², i (ξ₀² + ξ₁²), -2 ξ₀ ξ₁)` of `ℂ³`.

See more: Mathews, Spinors and horospheres, arXiv:2308.09233 -/
def isotropicVector (ξ : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![ξ 0 ^ 2 - ξ 1 ^ 2, Complex.I * (ξ 0 ^ 2 + ξ 1 ^ 2), -2 * ξ 0 * ξ 1]

end Published2.Spinor
