import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Ring.Int.Field

namespace FlipMapWidening

open TensorProduct

/-- Under the source's standing hypotheses (`k` a field, `A` a `k`-vector space), a linear map
`τ : A ⊗ A → A ⊗ A` is the printed twist map, `v ⊗ w ↦ w ⊗ v`, exactly when it is the
underlying linear map of `TensorProduct.comm k A A`.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.2. -/
theorem comm_iff_printed_twist (k : Type*) [Field k] (A : Type*) [AddCommGroup A] [Module k A]
    (τ : A ⊗[k] A →ₗ[k] A ⊗[k] A) :
    τ = (TensorProduct.comm k A A).toLinearMap ↔ ∀ v w : A, τ (v ⊗ₜ w) = w ⊗ₜ v := by
  constructor
  · rintro rfl v w
    simp
  · intro h
    exact TensorProduct.ext' fun v w => by simp [h]

/-- An instance outside the source's case: over the ring of integers, which is not a field, the
flip of `ℤ ⊗ ℤ` sends `1 ⊗ 2` to `2 ⊗ 1`. Regime: the field hypothesis on `k` fails here.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.2. -/
theorem comm_int_outside :
    ¬ IsField ℤ ∧ TensorProduct.comm ℤ ℤ ℤ ((1 : ℤ) ⊗ₜ (2 : ℤ)) = (2 : ℤ) ⊗ₜ (1 : ℤ) :=
  ⟨Int.not_isField, TensorProduct.comm_tmul ℤ ℤ ℤ 1 2⟩

end FlipMapWidening
