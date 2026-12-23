/-
Leg notation for elements of a completed tensor square.
-/
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Leg notation `R₂₁`, `R₁₂`, `R₂₃`

Let `A` be an algebra over a commutative ring `k` and let `I` be an ideal of `k`. The linear maps
`a ⊗ b ↦ b ⊗ a`, `a ⊗ b ↦ a ⊗ b ⊗ 1` and `a ⊗ b ↦ 1 ⊗ a ⊗ b` out of `A ⊗ A` induce maps between
the `I`-adic completions of `A ⊗ A` and `A ⊗ A ⊗ A`. Their values at an element `R` of the
completed tensor square are written `R₂₁`, `R₁₂` and `R₂₃`.

For `I = ⊥` a module is its own completion, and these are the three maps on `A ⊗ A` themselves.
For a power series ring `k = K⟦ℏ⟧` and `I = (ℏ)` they are the maps on the `ℏ`-adically completed
tensor square, where `R` may be a convergent infinite sum of pure tensors.

## Main definitions

* `AdicTensor.leg21 I A`: the map `R ↦ R₂₁`.
* `AdicTensor.leg12 I A`: the map `R ↦ R₁₂`.
* `AdicTensor.leg23 I A`: the map `R ↦ R₂₃`.
-/

open TensorProduct

namespace AdicTensor

variable {k : Type*} [CommRing k] (I : Ideal k) (A : Type*) [Ring A] [Algebra k A]

/-- The map `R ↦ R₂₁` on the `I`-adically completed tensor square of a `k`-algebra `A`: the
extension to the completion of the exchange `a ⊗ b ↦ b ⊗ a` of the two tensor factors. So
`R₂₁ = ∑ bᵢ ⊗ aᵢ` for `R = ∑ aᵢ ⊗ bᵢ`, also for a sum that only converges `I`-adically. For
`I = ⊥` the completion is `A ⊗ A` itself; for `k = K⟦ℏ⟧` and `I = (ℏ)` it is the `ℏ`-adically
completed tensor square.

See more: standard textbooks -/
noncomputable def leg21 : AdicCompletion I (A ⊗[k] A) →ₗ[k] AdicCompletion I (A ⊗[k] A) :=
  (AdicCompletion.map I (TensorProduct.comm k A A).toLinearMap).restrictScalars k

/-- The map `R ↦ R₁₂` from the `I`-adically completed tensor square of a `k`-algebra `A` to its
completed tensor cube: the extension to the completions of `a ⊗ b ↦ a ⊗ b ⊗ 1`, which keeps `R`
in the first two factors and puts `1` in the third. So `R₁₂ = ∑ aᵢ ⊗ bᵢ ⊗ 1` for
`R = ∑ aᵢ ⊗ bᵢ`, also for a sum that only converges `I`-adically.

See more: standard textbooks -/
noncomputable def leg12 :
    AdicCompletion I (A ⊗[k] A) →ₗ[k] AdicCompletion I (A ⊗[k] A ⊗[k] A) :=
  (AdicCompletion.map I ((TensorProduct.mk k (A ⊗[k] A) A).flip 1)).restrictScalars k

/-- The map `R ↦ R₂₃` from the `I`-adically completed tensor square of a `k`-algebra `A` to its
completed tensor cube: the extension to the completions of `a ⊗ b ↦ 1 ⊗ a ⊗ b`, which puts `1`
in the first factor and `R` in the last two. So `R₂₃ = ∑ 1 ⊗ aᵢ ⊗ bᵢ` for `R = ∑ aᵢ ⊗ bᵢ`, also
for a sum that only converges `I`-adically.

See more: standard textbooks -/
noncomputable def leg23 :
    AdicCompletion I (A ⊗[k] A) →ₗ[k] AdicCompletion I (A ⊗[k] A ⊗[k] A) :=
  (AdicCompletion.map I ((TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ
    TensorProduct.mk k A (A ⊗[k] A) 1)).restrictScalars k

end AdicTensor
