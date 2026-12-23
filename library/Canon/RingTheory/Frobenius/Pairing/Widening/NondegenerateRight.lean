import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Int.Field

namespace NondegenerateRightWidening

open TensorProduct

/-- Under the source's standing hypotheses (`k` a field, `V`, `W` `k`-vector spaces), the library's
nondegeneracy in `W` is the printed one: some linear `γ : k → W ⊗ V` makes the composite of
`W ≅ k ⊗ W`, `γ ⊗ id_W`, the associator `(W ⊗ V) ⊗ W ≅ W ⊗ (V ⊗ W)`, `id_W ⊗ β` and
`W ⊗ k ≅ W` the identity of `W`.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.4. -/
theorem isNondegenerateRight_iff_printed (k : Type*) [Field k] (V : Type*) [AddCommGroup V]
    [Module k V] (W : Type*) [AddCommGroup W] [Module k W] (β : V →ₗ[k] W →ₗ[k] k) :
    LinearMap.IsNondegenerateRight β ↔
      ∃ γ : k →ₗ[k] W ⊗[k] V,
        (TensorProduct.rid k W).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (TensorProduct.lift β) ∘ₗ
              (TensorProduct.assoc k W V W).toLinearMap ∘ₗ
                TensorProduct.map γ LinearMap.id ∘ₗ (TensorProduct.lid k W).symm.toLinearMap =
          LinearMap.id :=
  Iff.rfl

/-- An instance outside the source's case: over the ring of integers, which is not a field,
multiplication `ℤ ⊗ ℤ → ℤ` is nondegenerate in the second variable, with copairing `1 ↦ 1 ⊗ 1`.
Regime: the field hypothesis on `k` fails here.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.4. -/
theorem isNondegenerateRight_mul_int_outside :
    ¬ IsField ℤ ∧ LinearMap.IsNondegenerateRight (LinearMap.mul ℤ ℤ) := by
  refine ⟨Int.not_isField, LinearMap.toSpanSingleton ℤ _ (1 ⊗ₜ 1), ?_⟩
  apply LinearMap.ext
  intro x
  simp [LinearMap.rightSnake]

end NondegenerateRightWidening
