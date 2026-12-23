import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Ring.Int.Field

namespace KernelFunctionalWidening

/-- Under the source's standing hypotheses (`k` a field, `A` a `k`-vector space), the kernel of a
functional `Λ : A → k` is the printed nullspace `{x ∈ A | xΛ = 0}`, `xΛ` being `Λ x`.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.2. -/
theorem ker_eq_printed_nullspace (k : Type*) [Field k] (A : Type*) [AddCommGroup A] [Module k A]
    (Λ : A →ₗ[k] k) :
    (LinearMap.ker Λ : Set A) = {x : A | Λ x = 0} := by
  ext x
  simp

/-- An instance outside the source's case: over the ring of integers, which is not a field, the
kernel of the functional `2 · (-) : ℤ → ℤ` is zero. Regime: the field hypothesis on `k` fails
here.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.2. -/
theorem ker_two_mul_int_outside :
    ¬ IsField ℤ ∧ LinearMap.ker ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ) = ⊥ := by
  refine ⟨Int.not_isField, ?_⟩
  rw [LinearMap.ker_eq_bot']
  intro x hx
  simpa using hx

end KernelFunctionalWidening
