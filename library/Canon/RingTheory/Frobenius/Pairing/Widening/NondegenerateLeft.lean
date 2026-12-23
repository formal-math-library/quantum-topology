import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Int.Field

namespace NondegenerateLeftWidening

open TensorProduct

/-- Under the source's standing hypotheses (`k` a field, `V`, `W` `k`-vector spaces), the library's
nondegeneracy in `V` is the printed one: some linear `γ : k → W ⊗ V` makes the composite of
`V ≅ V ⊗ k`, `id_V ⊗ γ`, the associator `V ⊗ (W ⊗ V) ≅ (V ⊗ W) ⊗ V`, `β ⊗ id_V` and
`k ⊗ V ≅ V` the identity of `V`.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.4. -/
theorem isNondegenerateLeft_iff_printed (k : Type*) [Field k] (V : Type*) [AddCommGroup V]
    [Module k V] (W : Type*) [AddCommGroup W] [Module k W] (β : V →ₗ[k] W →ₗ[k] k) :
    LinearMap.IsNondegenerateLeft β ↔
      ∃ γ : k →ₗ[k] W ⊗[k] V,
        (TensorProduct.lid k V).toLinearMap ∘ₗ
            TensorProduct.map (TensorProduct.lift β) LinearMap.id ∘ₗ
              (TensorProduct.assoc k V W V).symm.toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id γ ∘ₗ (TensorProduct.rid k V).symm.toLinearMap =
          LinearMap.id :=
  Iff.rfl

/-- An instance outside the source's case: over the ring of integers, which is not a field,
multiplication `ℤ ⊗ ℤ → ℤ` is nondegenerate in the first variable, with copairing `1 ↦ 1 ⊗ 1`.
Regime: the field hypothesis on `k` fails here.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.4. -/
theorem isNondegenerateLeft_mul_int_outside :
    ¬ IsField ℤ ∧ LinearMap.IsNondegenerateLeft (LinearMap.mul ℤ ℤ) := by
  refine ⟨Int.not_isField, LinearMap.toSpanSingleton ℤ _ (1 ⊗ₜ 1), ?_⟩
  apply LinearMap.ext
  intro x
  simp [LinearMap.leftSnake]

end NondegenerateLeftWidening
