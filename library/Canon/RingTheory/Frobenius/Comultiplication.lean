import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs

open TensorProduct

namespace LinearMap

section Comultiplication

variable {k : Type*} [CommSemiring k] {A : Type*} [Semiring A] [Algebra k A]

noncomputable def frobeniusCopairing (ε : A →ₗ[k] k) : k →ₗ[k] A ⊗[k] A :=
  open scoped Classical in
  if h : ((LinearMap.mul k A).compr₂ ε).IsNondegenerate then h.1.choose else 0

noncomputable def frobeniusComul (ε : A →ₗ[k] k) : A →ₗ[k] A ⊗[k] A :=
  TensorProduct.map (LinearMap.mul' k A) LinearMap.id ∘ₗ
    (TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (frobeniusCopairing ε) ∘ₗ
        (TensorProduct.rid k A).symm.toLinearMap

noncomputable def threePointFunction (ε : A →ₗ[k] k) : A ⊗[k] A ⊗[k] A →ₗ[k] k :=
  TensorProduct.lift ((LinearMap.mul k A).compr₂ ε) ∘ₗ
    TensorProduct.map (LinearMap.mul' k A) LinearMap.id

end Comultiplication

def oneDimFrobeniusCounit {R : Type*} [CommSemiring R] (l : Rˣ) : R →ₗ[R] R :=
  ((l⁻¹ : Rˣ) : R) • LinearMap.id

structure IsNilpotentFrobenius (K : Type*) [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (τ : A →ₗ[K] K) : Prop where
  finite : Module.Finite K A
  exists_isNilpotent_sub_algebraMap (a : A) : ∃ c : K, _root_.IsNilpotent (a - algebraMap K A c)
  exists_isNilpotent_ne_zero : ∃ a : A, _root_.IsNilpotent a ∧ a ≠ 0
  finrank_socle : Module.finrank K
    ↥(⨅ (x : A) (_ : _root_.IsNilpotent x), LinearMap.ker (LinearMap.mulLeft K x)) = 1
  exists_mem_socle_ne_zero :
    ∃ s ∈ ⨅ (x : A) (_ : _root_.IsNilpotent x), LinearMap.ker (LinearMap.mulLeft K x), τ s ≠ 0

end LinearMap
