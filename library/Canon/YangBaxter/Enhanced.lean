import Canon.YangBaxter.PartialTrace
import Canon.YangBaxter.SiteOperator
import Mathlib.Analysis.Complex.Basic

/-!
# Enhanced Yang–Baxter operators

An enhanced Yang–Baxter operator on a finite-dimensional complex vector space `V` is a
quadruple `(R, μ, a, b)`: a solution `R` of the Yang–Baxter equation on `V ⊗ V`, an automorphism
`μ` of `V` such that `μ ⊗ μ` commutes with `R`, and two non-zero scalars `a`, `b` that record the
partial traces of `R^{±1} ∘ (id ⊗ μ)`.

## Main definitions

* `YangBaxter.EnhancedYangBaxterOperator`: the structure.
-/

open TensorProduct

namespace YangBaxter

/-- An enhanced Yang–Baxter operator `(R, μ, a, b)` on a finite-dimensional complex vector
space `V`: linear automorphisms `R` of `V ⊗ V` and `μ` of `V` and invertible complex numbers
`a`, `b` such that

1. `(R ⊗ id) (id ⊗ R) (R ⊗ id) = (id ⊗ R) (R ⊗ id) (id ⊗ R)` on `V ⊗ V ⊗ V` (the Yang–Baxter
   equation; `id ⊗ R` is `lTensorAssoc ℂ V R`);
2. `R (μ ⊗ μ) = (μ ⊗ μ) R`;
3. `Tr₂ (R (id ⊗ μ)) = a b • id` and `Tr₂ (R⁻¹ (id ⊗ μ)) = a⁻¹ b • id`, where `Tr₂` is the
   partial trace over the second tensor factor.

See more: murakami-intro-volume-conjecture p.4
Convention: Id ⊗ R acts on (V ⊗ V) ⊗ V through the associativity isomorphism of the tensor product; the non-zero scalars a, b are units of ℂ; R and μ are linear equivalences. -/
structure EnhancedYangBaxterOperator (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] where
  /-- The `R`-matrix, a linear automorphism of `V ⊗ V`. -/
  R : (V ⊗[ℂ] V) ≃ₗ[ℂ] (V ⊗[ℂ] V)
  /-- The enhancement, a linear automorphism of `V`. -/
  μ : V ≃ₗ[ℂ] V
  /-- The first scalar, a non-zero complex number. -/
  a : ℂˣ
  /-- The second scalar, a non-zero complex number. -/
  b : ℂˣ
  yang_baxter : LinearMap.rTensor V R.toLinearMap ∘ₗ lTensorAssoc ℂ V R.toLinearMap ∘ₗ
      LinearMap.rTensor V R.toLinearMap =
    lTensorAssoc ℂ V R.toLinearMap ∘ₗ LinearMap.rTensor V R.toLinearMap ∘ₗ
      lTensorAssoc ℂ V R.toLinearMap
  comm : R.toLinearMap ∘ₗ TensorProduct.map μ.toLinearMap μ.toLinearMap =
    TensorProduct.map μ.toLinearMap μ.toLinearMap ∘ₗ R.toLinearMap
  trace_R : partialTraceRight ℂ V V (R.toLinearMap ∘ₗ LinearMap.lTensor V μ.toLinearMap) =
    ((a : ℂ) * (b : ℂ)) • LinearMap.id
  trace_R_symm : partialTraceRight ℂ V V
      (R.symm.toLinearMap ∘ₗ LinearMap.lTensor V μ.toLinearMap) =
    ((a : ℂ)⁻¹ * (b : ℂ)) • LinearMap.id

end YangBaxter
