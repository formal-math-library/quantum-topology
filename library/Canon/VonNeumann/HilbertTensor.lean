/-
The Hilbert tensor product of two complex inner product spaces.
-/
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The Hilbert tensor product

The tensor product of two Hilbert spaces is the completion of their algebraic tensor product for
the inner product with `⟪ξ ⊗ η, ξ' ⊗ η'⟫ = ⟪ξ, ξ'⟫ ⟪η, η'⟫`.

## Main definitions

* `VonNeumannAlgebra.HilbertTensor`: the Hilbert space `H ⊗ K`.
* `VonNeumannAlgebra.tensorVector`: the vector `ξ ⊗ η`.
-/

open scoped InnerProductSpace TensorProduct

noncomputable section

namespace VonNeumannAlgebra

variable (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The Hilbert tensor product: the completion of the algebraic tensor product with the inner
product that is the product of the inner products on pure tensors. The factors may be any complex
inner product spaces; for Hilbert spaces this is their tensor product as Hilbert spaces.

Original citation: Reed, Simon, Methods of Modern Mathematical Physics I.
See more: standard notion (Hiai, Concise lectures on selected topics of von Neumann algebras, arXiv:2004.02383,
Section 1.2)
Convention: the completion is for Mathlib's inner product on the algebraic tensor product, the one with `⟪ξ ⊗ η, ξ' ⊗ η'⟫ = ⟪ξ, ξ'⟫ ⟪η, η'⟫`, and is a Hilbert space by the inner product that Mathlib puts on a completion; the factors need not be complete. -/
abbrev HilbertTensor :=
  letI N : NormedAddCommGroup (H ⊗[ℂ] K) := TensorProduct.instNormedAddCommGroup
  letI I : InnerProductSpace ℂ (H ⊗[ℂ] K) := TensorProduct.instInnerProductSpace
  haveI : ∀ (ξ ξ' : H) (η η' : K),
      I.inner (ξ ⊗ₜ[ℂ] η) (ξ' ⊗ₜ[ℂ] η') = ⟪ξ, ξ'⟫_ℂ * ⟪η, η'⟫_ℂ := TensorProduct.inner_tmul ℂ
  @UniformSpace.Completion (H ⊗[ℂ] K) N.toSeminormedAddCommGroup.toUniformSpace

variable {H K}

/-- The vector `ξ ⊗ η`. -/
def tensorVector (ξ : H) (η : K) : HilbertTensor H K :=
  ((ξ ⊗ₜ[ℂ] η : H ⊗[ℂ] K) : HilbertTensor H K)

end VonNeumannAlgebra
