import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Int.Field

namespace NondegenerateWidening

open TensorProduct

/-- Under the source's standing hypotheses (`k` a field, `V`, `W` `k`-vector spaces), the library's
nondegeneracy is the printed one: some copairing `γ : k → W ⊗ V` makes the composite
`V ≅ V ⊗ k → V ⊗ (W ⊗ V) ≅ (V ⊗ W) ⊗ V → k ⊗ V ≅ V` the identity, and some copairing
`γ' : k → W ⊗ V` makes the composite `W ≅ k ⊗ W → (W ⊗ V) ⊗ W ≅ W ⊗ (V ⊗ W) → W ⊗ k ≅ W` the
identity.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.4. -/
theorem isNondegenerate_iff_printed (k : Type*) [Field k] (V : Type*) [AddCommGroup V]
    [Module k V] (W : Type*) [AddCommGroup W] [Module k W] (β : V →ₗ[k] W →ₗ[k] k) :
    LinearMap.IsNondegenerate β ↔
      (∃ γ : k →ₗ[k] W ⊗[k] V,
        (TensorProduct.lid k V).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.lift β) LinearMap.id ∘ₗ
              (TensorProduct.assoc k V W V).symm.toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id γ ∘ₗ (TensorProduct.rid k V).symm.toLinearMap =
          LinearMap.id) ∧
      ∃ γ' : k →ₗ[k] W ⊗[k] V,
        (TensorProduct.rid k W).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.lift β) ∘ₗ
              (TensorProduct.assoc k W V W).toLinearMap ∘ₗ
                TensorProduct.map γ' LinearMap.id ∘ₗ (TensorProduct.lid k W).symm.toLinearMap =
          LinearMap.id :=
  Iff.rfl

/-- An instance outside the source's case: over the ring of integers, which is not a field,
multiplication `ℤ ⊗ ℤ → ℤ` is nondegenerate, with copairing `1 ↦ 1 ⊗ 1` in both variables.
Regime: the field hypothesis on `k` fails here.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.4. -/
theorem isNondegenerate_mul_int_outside :
    ¬ IsField ℤ ∧ LinearMap.IsNondegenerate (LinearMap.mul ℤ ℤ) := by
  refine ⟨Int.not_isField, ⟨LinearMap.toSpanSingleton ℤ _ (1 ⊗ₜ 1), ?_⟩,
    ⟨LinearMap.toSpanSingleton ℤ _ (1 ⊗ₜ 1), ?_⟩⟩
  · apply LinearMap.ext
    intro x
    simp [LinearMap.leftSnake]
  · apply LinearMap.ext
    intro x
    simp [LinearMap.rightSnake]

end NondegenerateWidening
