import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Ring.Int.Field

namespace StringDiagramWidening

open TensorProduct

/-- Under the source's standing hypotheses (`k` a field, `A` a `k`-vector space), a map
`χ : A^⊗(m+p) → A^⊗(n+q)` is the printed tensor product of `φ : A^⊗m → A^⊗n` and
`ψ : A^⊗p → A^⊗q`, that is `φ ⊗ ψ` read through the identifications
`A^⊗m ⊗ A^⊗p ≅ A^⊗(m+p)` and `A^⊗n ⊗ A^⊗q ≅ A^⊗(n+q)`, exactly when it is `juxtapose φ ψ`.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.2. -/
theorem juxtapose_iff_printed_tensor (k : Type*) [Field k] (A : Type*) [AddCommGroup A]
    [Module k A] {m n p q : ℕ} (φ : ⨂[k]^m A →ₗ[k] ⨂[k]^n A) (ψ : ⨂[k]^p A →ₗ[k] ⨂[k]^q A)
    (χ : ⨂[k]^(m + p) A →ₗ[k] ⨂[k]^(n + q) A) :
    χ = TensorPower.juxtapose φ ψ ↔
      χ ∘ₗ (TensorPower.mulEquiv : ⨂[k]^m A ⊗[k] ⨂[k]^p A ≃ₗ[k] ⨂[k]^(m + p) A).toLinearMap =
        (TensorPower.mulEquiv : ⨂[k]^n A ⊗[k] ⨂[k]^q A ≃ₗ[k] ⨂[k]^(n + q) A).toLinearMap ∘ₗ
          TensorProduct.map φ ψ := by
  constructor
  · rintro rfl
    apply LinearMap.ext
    intro x
    simp [TensorPower.juxtapose]
  · intro h
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun h
      ((TensorPower.mulEquiv : ⨂[k]^m A ⊗[k] ⨂[k]^p A ≃ₗ[k] ⨂[k]^(m + p) A).symm x)
    simpa [TensorPower.juxtapose] using hx

/-- An instance outside the source's case: over the ring of integers, which is not a field,
juxtaposing two identity boxes on `ℤ^⊗1` gives the identity of `ℤ^⊗2`. Regime: the field
hypothesis on `k` fails here.
See more: kock-frobenius-algebras-2d-tqft-notes, §2.1.2. -/
theorem juxtapose_int_outside :
    ¬ IsField ℤ ∧
      TensorPower.juxtapose (LinearMap.id : ⨂[ℤ]^1 ℤ →ₗ[ℤ] ⨂[ℤ]^1 ℤ)
        (LinearMap.id : ⨂[ℤ]^1 ℤ →ₗ[ℤ] ⨂[ℤ]^1 ℤ) = LinearMap.id := by
  refine ⟨Int.not_isField, ?_⟩
  apply LinearMap.ext
  intro x
  simp [TensorPower.juxtapose]

end StringDiagramWidening
