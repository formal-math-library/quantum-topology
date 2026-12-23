import Canon.RepresentationTheory.Soergel.GradedRing

universe u v

namespace GradedRingFurtherChecks

open scoped TensorProduct GradedBimodule

section BimodModule

variable {k : Type*} {R : Type u} [CommRing k] [Ring R] [Algebra k R]

theorem bimodModule_smul_eq (B : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) (c : k) (b : B) :
    c • b = (algebraMap k R c ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • b ∧
      c • b = ((1 : R) ⊗ₜ[k] MulOpposite.op (algebraMap k R c)) • b := by
  have h : c • b = algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • b := rfl
  refine ⟨?_, ?_⟩
  · rw [h, Algebra.TensorProduct.algebraMap_apply]
  · rw [h, Algebra.TensorProduct.algebraMap_apply', MulOpposite.algebraMap_apply]

end BimodModule

end GradedRingFurtherChecks
