/-
The tensor product of weight representations of the h-adic quantum group.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite
import Canon.Lemmas.QuantumGroup.HadicWeightRep

/-!
# The tensor product of weight representations of the h-adic quantum group

The quantum group `U_ħ(𝔤)` is a Hopf algebra, with coproduct

`Δ x = x ⊗ 1 + 1 ⊗ x` for `x` in `𝔥`, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, and hence `Δ K_μ = K_μ ⊗ K_μ`.

It makes the tensor product over `ℂ⟦X⟧` of two weight representations a weight representation.

## Main definitions

* `QuantumGroup.HadicWeightRep.tensorObj M N`: the tensor product of two weight representations.
-/

open PowerSeries TensorProduct

noncomputable section

namespace QuantumGroup

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The **tensor product** of two weight representations `M`, `N` of the h-adic quantum group: the
tensor product of the modules over `ℂ⟦X⟧`, on which the generators act through the coproduct

`Δ x = x ⊗ 1 + 1 ⊗ x` for `x` in `𝔥`, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `Δ K_μ = K_μ ⊗ K_μ`.

See more: egno-tensor-categories p.109 ; egno-tensor-categories p.120
Convention: the tensor product of modules over a bialgebra, for the coproduct of Theorem 5.7.2 of the cited book; `K_i` is `K (α i)`, `K_i⁻¹` is `K (-α i)`, and `x` in `𝔥` acts by `x ⊗ 1 + 1 ⊗ x`, whence `K μ` acts by `K μ ⊗ K μ`. -/
def tensorObj (M N : HadicWeightRep Λ B α) : HadicWeightRep Λ B α where
  M := M.M ⊗[ℂ⟦X⟧] N.M
  H := tensorH M N
  E i := TensorProduct.map (M.E i) (N.K (α i)) + TensorProduct.map 1 (N.E i)
  F i := TensorProduct.map (M.F i) 1 + TensorProduct.map (M.K (-α i)) (N.F i)
  K μ := TensorProduct.map (M.K μ) (N.K μ)
  iSup_weightSpace := iSup_weightSpace_tensorH M N
  mem_of_weightSpace_ne_bot := mem_of_weightSpace_tensorH_ne_bot M N
  K_apply := tensorK_apply M N
  lie_H_E := tensorH_mul_tensorE M N
  lie_H_F := tensorH_mul_tensorF M N
  lie_E_F := tensorE_mul_tensorF M N
  serre_E := qSerre_tensorE M N
  serre_F := qSerre_tensorF M N

end HadicWeightRep

end QuantumGroup
