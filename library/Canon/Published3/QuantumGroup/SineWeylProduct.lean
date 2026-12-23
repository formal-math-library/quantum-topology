import Canon.RootSystem.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The product of sines over the positive roots

Let `C` be the Cartan datum of a semisimple Lie algebra. Weyl's denominator is the product of
`e^{β/2} - e^{-β/2}` over the positive roots `β`. Its value at the weight `y` and the parameter
`q = exp (π i / ℓ)`, where `e^{β/2}` becomes `q ^ (β, y)`, is `(2i) ^ N` times the product of the
numbers `sin (π (β, y) / ℓ)`, where `N` is the number of positive roots.

## Main definitions

* `Published3.QuantumGroup.sineWeylProduct`: the product of the numbers `sin (π (β, y) / ℓ)`.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I]

/-- The product of the numbers `sin (π (β, y) / ℓ)` over the positive roots `β` of a Cartan datum
of finite type, for a weight `y`. Here `( , )` is the invariant form, with `(α_i, α_i) = 2 d_i`
for the simple roots and `(α_i, ω_j) = d_i δ_ij` for the simple roots and the fundamental weights,
so that `(β, y) = ∑ i, β i * d i * y i` for `β = ∑ i, β i • α_i` and `y = ∑ i, y i • ω_i`; and `ℓ`
is a nonzero real number.

Up to the factor `(2i) ^ N`, where `N` is the number of positive roots, this is Weyl's denominator
at `y` and `q = exp (π i / ℓ)`: the product of the numbers `q ^ (β, y) - q ^ (-(β, y))`.

See more: standard textbooks
Convention: the weight `y` is given by its coordinates `y i = ⟨y, α_i^∨⟩` in the fundamental weights; the product is `1` if it has infinitely many factors other than `1`, which does not happen in finite type. -/
noncomputable def sineWeylProduct (C : CartanDatum I) (ℓ : ℝ) (y : I → ℤ) : ℝ :=
  ∏ᶠ β ∈ C.positiveRoots, Real.sin (Real.pi * C.form β y / ℓ)

end Published3.QuantumGroup
