import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Module.Opposite

open TensorProduct

namespace TensorPower

variable {k : Type*} [CommSemiring k] {A : Type*} [AddCommMonoid A] [Module k A]

noncomputable def juxtapose {m n p q : ℕ} (φ : ⨂[k]^m A →ₗ[k] ⨂[k]^n A)
    (ψ : ⨂[k]^p A →ₗ[k] ⨂[k]^q A) : ⨂[k]^(m + p) A →ₗ[k] ⨂[k]^(n + q) A :=
  (mulEquiv : ⨂[k]^n A ⊗[k] ⨂[k]^q A ≃ₗ[k] ⨂[k]^(n + q) A).toLinearMap ∘ₗ
    TensorProduct.map φ ψ ∘ₗ
      (mulEquiv : ⨂[k]^m A ⊗[k] ⨂[k]^p A ≃ₗ[k] ⨂[k]^(m + p) A).symm.toLinearMap

end TensorPower

namespace LinearMap

variable {k : Type*} [CommSemiring k]
variable {V : Type*} [AddCommMonoid V] [Module k V] {W : Type*} [AddCommMonoid W] [Module k W]

noncomputable def leftSnake (β : V →ₗ[k] W →ₗ[k] k) (γ : k →ₗ[k] W ⊗[k] V) : V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ TensorProduct.map (TensorProduct.lift β) LinearMap.id ∘ₗ
    (TensorProduct.assoc k V W V).symm.toLinearMap ∘ₗ TensorProduct.map LinearMap.id γ ∘ₗ
      (TensorProduct.rid k V).symm.toLinearMap

noncomputable def rightSnake (β : V →ₗ[k] W →ₗ[k] k) (γ : k →ₗ[k] W ⊗[k] V) : W →ₗ[k] W :=
  (TensorProduct.rid k W).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (TensorProduct.lift β) ∘ₗ
    (TensorProduct.assoc k W V W).toLinearMap ∘ₗ TensorProduct.map γ LinearMap.id ∘ₗ
      (TensorProduct.lid k W).symm.toLinearMap

def IsNondegenerateLeft (β : V →ₗ[k] W →ₗ[k] k) : Prop :=
  ∃ γ : k →ₗ[k] W ⊗[k] V, leftSnake β γ = LinearMap.id

def IsNondegenerateRight (β : V →ₗ[k] W →ₗ[k] k) : Prop :=
  ∃ γ : k →ₗ[k] W ⊗[k] V, rightSnake β γ = LinearMap.id

def IsNondegenerate (β : V →ₗ[k] W →ₗ[k] k) : Prop :=
  IsNondegenerateLeft β ∧ IsNondegenerateRight β

def IsAssociativePairing (A : Type*) [Semiring A] {M : Type*} [AddCommMonoid M] [Module k M]
    [Module Aᵐᵒᵖ M] {N : Type*} [AddCommMonoid N] [Module k N] [Module A N]
    (β : M →ₗ[k] N →ₗ[k] k) : Prop :=
  ∀ (x : M) (a : A) (y : N), β (MulOpposite.op a • x) y = β x (a • y)
end LinearMap
