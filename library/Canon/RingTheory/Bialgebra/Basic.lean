import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

open Coalgebra TensorProduct WithConv

universe u v

namespace Bialgebra

variable (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [Bialgebra R A]

def IsAntipode (s : A →ₗ[R] A) : Prop :=
  toConv LinearMap.id * toConv s = 1 ∧ toConv s * toConv LinearMap.id = 1

variable (A)

def primitives : Submodule R A :=
  LinearMap.eqLocus (comul : A →ₗ[R] A ⊗[R] A)
    ((TensorProduct.mk R A A).flip 1 + TensorProduct.mk R A A 1)

end Bialgebra

section Primitive

variable (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [Bialgebra R A]

def IsPrimitiveElem (x : A) : Prop :=
  comul (R := R) x = x ⊗ₜ[R] (1 : A) + (1 : A) ⊗ₜ[R] x

end Primitive
