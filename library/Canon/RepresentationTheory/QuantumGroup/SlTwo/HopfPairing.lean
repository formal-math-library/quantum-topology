import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic.HopfStructure
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo
import Canon.RingTheory.HopfAlgebra.Pairing
import Canon.RepresentationTheory.QuantumGroup.Forms
import Mathlib.LinearAlgebra.Matrix.Notation


noncomputable section

open TensorProduct

universe u

namespace QuantumSl2

namespace DrinfeldJimbo

section Lusztig
variable {k : Type u} [Field k] (q : kˣ)

def dividedPower {B : Type*} [Ring B] [Algebra k B] (x : B) (n : ℕ) : B :=
  (balancedFactorial (q ^ 2) n)⁻¹ • x ^ n

variable (k) in
abbrev lusztigFormAt : Type u :=
  QuantumGroup.specialize k (.of fun _ _ => 2 : Matrix Unit Unit ℤ) (fun _ => 2)
    (QuantumGroup.lusztigForm k (.of fun _ _ => 2 : Matrix Unit Unit ℤ) fun _ => 2) q

end Lusztig
end DrinfeldJimbo
end QuantumSl2

variable {k : Type u} [CommRing k] {U C V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup C]
  [Module k C] [Coalgebra k C] [AddCommGroup V] [Module k V]

def RightComodule.pairingAction (β : U →ₗ[k] C →ₗ[k] k) (ρ : RightComodule k C V) :
    U →ₗ[k] Module.End k V :=
  LinearMap.lcomp k V ρ.coact ∘ₗ
    LinearMap.llcomp k (V ⊗[k] C) (V ⊗[k] k) V (TensorProduct.rid k V).toLinearMap ∘ₗ
    LinearMap.lTensorHom (M := V) ∘ₗ β

def LeftComodule.pairingAction (β : U →ₗ[k] C →ₗ[k] k) (ρ : LeftComodule k C V) :
    U →ₗ[k] Module.End k V :=
  LinearMap.lcomp k V ρ.coact ∘ₗ
    LinearMap.llcomp k (C ⊗[k] V) (k ⊗[k] V) V (TensorProduct.lid k V).toLinearMap ∘ₗ
    LinearMap.rTensorHom (M := V) ∘ₗ β

end
