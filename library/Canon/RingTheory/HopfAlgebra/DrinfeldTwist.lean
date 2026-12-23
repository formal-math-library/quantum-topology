import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Twisting a cocommutative Hopf algebra by a cocycle

For a cocommutative Hopf algebra `A` over a commutative ring `k`, with coproduct `Δ₀`, and an
invertible `φ` in `A ⊗ A`, `HopfAlgebra.IsDrinfeldTwist φ Δ R` says that `φ` satisfies the
cocycle condition and that `Δ` and `R` are the coproduct and the element of `A ⊗ A` obtained by
twisting with `φ`.

The triple tensor product is bracketed as `(A ⊗ A) ⊗ A`.
-/

open TensorProduct

namespace HopfAlgebra

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [HopfAlgebra k A]

/-- Twisting the cocommutative Hopf algebra `A`, with coproduct `Δ₀`, by the invertible element
`φ` of `A ⊗ A`: `φ` satisfies the cocycle condition `φ₁₂ (Δ₀ ⊗ id)(φ) = φ₂₃ (id ⊗ Δ₀)(φ)`, the
new coproduct is `Δ a = φ Δ₀(a) φ⁻¹`, and `R = φ₂₁ φ⁻¹`.

See more: standard textbooks -/
structure IsDrinfeldTwist [Coalgebra.IsCocomm k A] (φ : (A ⊗[k] A)ˣ)
    (Δ : A →ₗ[k] A ⊗[k] A) (R : A ⊗[k] A) : Prop where
  /-- The cocycle condition, an equation in `(A ⊗ A) ⊗ A`. -/
  cocycle : (φ : A ⊗[k] A) ⊗ₜ[k] (1 : A) *
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A) (φ : A ⊗[k] A) =
    (Algebra.TensorProduct.assoc k k k A A A).symm
      ((1 : A) ⊗ₜ[k] (φ : A ⊗[k] A) *
        Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A) (φ : A ⊗[k] A))
  /-- The twisted coproduct is the conjugate of `Δ₀` by `φ`. -/
  comul_apply (a : A) :
    Δ a = (φ : A ⊗[k] A) * Coalgebra.comul a * ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)
  /-- The element `R` is `φ` with its legs exchanged, times the inverse of `φ`. -/
  rMatrix_eq :
    R = TensorProduct.comm k A A (φ : A ⊗[k] A) * ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)

end HopfAlgebra
