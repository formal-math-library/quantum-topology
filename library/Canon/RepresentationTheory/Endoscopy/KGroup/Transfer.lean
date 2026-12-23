import Canon.RepresentationTheory.Endoscopy.KGroup
import Canon.RepresentationTheory.Endoscopy.Kappa
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic


noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AffineGroupScheme
open scoped TensorProduct

namespace AlgebraicGroup

variable (F : Type u) [Field F] [PerfectField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
  [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]

variable {F Ω}

variable {V : Type*} {I : V → Type*} [∀ v, AddCommGroup (I v)] [∀ v, Module ℂ (I v)]

def productTransfer {SI : V → Type*} [∀ v, AddCommGroup (SI v)] [∀ v, Module ℂ (SI v)]
    (t : ∀ v, I v →ₗ[ℂ] SI v) : (⨂[ℂ] v, I v) →ₗ[ℂ] ⨂[ℂ] v, SI v :=
  PiTensorProduct.map t

def collectiveTransfer {D : Type*} {SI : D → V → Type*} [∀ E v, AddCommGroup (SI E v)]
    [∀ E v, Module ℂ (SI E v)] (t : ∀ E v, I v →ₗ[ℂ] SI E v) :
    (⨂[ℂ] v, I v) →ₗ[ℂ] ∀ E, ⨂[ℂ] v, SI E v :=
  LinearMap.pi fun E => productTransfer (t E)

end AlgebraicGroup
