import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Int.Field

namespace BilinearPairingWidening

open TensorProduct

/-- Under the source's standing hypotheses (`k` a field, `V`, `W` `k`-vector spaces), every
printed pairing, a linear map `B : V ⊗ W → k`, is `TensorProduct.lift β` for exactly one library
pairing `β : V →ₗ[k] W →ₗ[k] k`, namely the one with `⟨v | w⟩ = β v w`.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.3. -/
theorem printed_pairing_iff_lift (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    (W : Type*) [AddCommGroup W] [Module k W] (B : V ⊗[k] W →ₗ[k] k)
    (β : V →ₗ[k] W →ₗ[k] k) :
    B = TensorProduct.lift β ↔ ∀ v w, B (v ⊗ₜ w) = β v w := by
  constructor
  · rintro rfl v w
    exact TensorProduct.lift.tmul _ _
  · intro h
    exact TensorProduct.ext' fun v w => by simp [h]

/-- An instance outside the source's case: over the ring of integers, which is not a field,
multiplication `ℤ ⊗ ℤ → ℤ` is a pairing, with `⟨2 | 3⟩ = 6`. Regime: the field hypothesis on
`k` fails here.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.3. -/
theorem mul_int_outside :
    ¬ IsField ℤ ∧ TensorProduct.lift (LinearMap.mul ℤ ℤ) ((2 : ℤ) ⊗ₜ (3 : ℤ)) = 6 := by
  refine ⟨Int.not_isField, ?_⟩
  simp only [TensorProduct.lift.tmul, LinearMap.mul_apply']
  norm_num

end BilinearPairingWidening
