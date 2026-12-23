import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.ZMod.Basic

namespace AlgebraWidening

open TensorProduct

/-- Under the source's standing hypotheses (`k` a field, `A` a `k`-vector space), for a ring `A`
carrying a `k`-algebra structure, a pair of linear maps `μ : A ⊗ A → A`, `η : k → A` is the
library's pair `(LinearMap.mul' k A, Algebra.linearMap k A)` exactly when `μ` computes the
product and `η` the scalars; that pair satisfies the printed laws
`(μ ⊗ id) μ = (id ⊗ μ) μ` (through the associator) and `(η ⊗ id) μ = id = (id ⊗ η) μ` (through
the unit isomorphisms), the composites written in the source's diagrammatic order.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.1. -/
theorem algebra_iff_printed_laws (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
    (μ : A ⊗[k] A →ₗ[k] A) (η : k →ₗ[k] A) :
    (μ = LinearMap.mul' k A ∧ η = Algebra.linearMap k A ↔
      (∀ x y : A, μ (x ⊗ₜ y) = x * y) ∧ ∀ r : k, η r = algebraMap k A r) ∧
    (μ = LinearMap.mul' k A → η = Algebra.linearMap k A →
      μ ∘ₗ TensorProduct.map μ LinearMap.id =
          μ ∘ₗ TensorProduct.map LinearMap.id μ ∘ₗ (TensorProduct.assoc k A A A).toLinearMap ∧
        μ ∘ₗ TensorProduct.map η LinearMap.id = (TensorProduct.lid k A).toLinearMap ∧
        μ ∘ₗ TensorProduct.map LinearMap.id η = (TensorProduct.rid k A).toLinearMap) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun x y => LinearMap.mul'_apply, fun r => rfl⟩
  · rintro ⟨hμ, hη⟩
    exact ⟨TensorProduct.ext' fun x y => by simp [hμ], LinearMap.ext fun r => hη r⟩
  · rintro rfl rfl
    refine ⟨TensorProduct.ext_threefold fun x y z => ?_, TensorProduct.ext' fun r a => ?_,
      TensorProduct.ext' fun a r => ?_⟩
    · simp [mul_assoc]
    · simp [Algebra.smul_def]
    · simp [Algebra.smul_def]
      exact (Algebra.commutes r a).symm

/-- An instance outside the source's case: `ZMod 4` is a `ℤ`-algebra, and over the ring of
integers, which is not a field, its multiplication and unit satisfy the associativity law.
Regime: the field hypothesis on `k` fails here, and `ZMod 4` is not a vector space over a field
`k` in this reading.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.1. -/
theorem algebra_int_zmod_outside :
    ¬ IsField ℤ ∧
      LinearMap.mul' ℤ (ZMod 4) ∘ₗ TensorProduct.map (LinearMap.mul' ℤ (ZMod 4)) LinearMap.id =
        LinearMap.mul' ℤ (ZMod 4) ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' ℤ (ZMod 4)) ∘ₗ
          (TensorProduct.assoc ℤ (ZMod 4) (ZMod 4) (ZMod 4)).toLinearMap ∧
      LinearMap.mul' ℤ (ZMod 4) ∘ₗ TensorProduct.map (Algebra.linearMap ℤ (ZMod 4)) LinearMap.id =
        (TensorProduct.lid ℤ (ZMod 4)).toLinearMap := by
  refine ⟨Int.not_isField, TensorProduct.ext_threefold fun x y z => ?_,
    TensorProduct.ext' fun r a => ?_⟩
  · simp [mul_assoc]
  · simp [Algebra.smul_def]

end AlgebraWidening
