import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Int.Field

namespace AssociativePairingWidening

open TensorProduct

/-- Under the source's standing hypotheses (`k` a field, `A` a `k`-algebra, `M` and `N`
`k`-vector spaces with `k`-linear right and left `A`-actions), the library's associativity is
the printed law `⟨x a | y⟩ = ⟨x | a y⟩` for every `x ∈ M`, `a ∈ A`, `y ∈ N`, the right action
`x a` being `op a • x`.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.7. -/
theorem isAssociativePairing_iff_printed (k : Type*) [Field k] (A : Type*) [Ring A]
    [Algebra k A] (M : Type*) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] (N : Type*) [AddCommGroup N]
    [Module k N] [Module A N] [IsScalarTower k A N] [SMulCommClass k A N]
    (β : M →ₗ[k] N →ₗ[k] k) :
    LinearMap.IsAssociativePairing A β ↔
      ∀ (x : M) (a : A) (y : N),
        TensorProduct.lift β ((MulOpposite.op a • x) ⊗ₜ y) =
          TensorProduct.lift β (x ⊗ₜ (a • y)) := by
  simp only [TensorProduct.lift.tmul]
  rfl

/-- An instance outside the source's case: over the ring of integers, which is not a field,
multiplication `ℤ ⊗ ℤ → ℤ` is associative for the right and left regular actions of `A = ℤ`.
Regime: the field hypothesis on `k` fails here.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.7. -/
theorem isAssociativePairing_mul_int_outside :
    ¬ IsField ℤ ∧ LinearMap.IsAssociativePairing ℤ (LinearMap.mul ℤ ℤ) := by
  refine ⟨Int.not_isField, ?_⟩
  intro x a y
  simp [mul_assoc]

end AssociativePairingWidening
