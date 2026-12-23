/-
The dual of a weight representation of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.HadicDual

/-!
# The dual of a weight representation of the h-adic quantum group

The dual module of a weight representation `M` of `U_ħ(𝔤)` is a weight representation through the
antipode, `(x φ) v = φ (S x v)`. It is the left dual of `M` for the tensor product
`QuantumGroup.HadicWeightRep.tensorObj`: the evaluation `φ ⊗ v ↦ φ v` commutes with the action.

## Main definitions

* `QuantumGroup.HadicWeightRep.dual M`: the dual representation.
-/

open PowerSeries

noncomputable section

namespace QuantumGroup.HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The **dual** of the weight representation `M` of the h-adic quantum group: the module of
linear forms on `M` over `ℂ⟦X⟧`, on which an element `a` of the quantum group sends `φ` to
`φ ∘ S a` for the antipode `S x = -x` for `x` in `𝔥`, `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i`,
`S K_μ = K_μ⁻¹` of the coproduct of the tensor product of weight representations. Its weights are
the negatives of those of `M`.

See more: standard textbooks
Convention: the left dual, through `S` and not `S⁻¹`: the evaluation `φ ⊗ v ↦ φ v` is equivariant for `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
def dual (M : HadicWeightRep Λ B α) : HadicWeightRep Λ B α where
  M := Module.Dual ℂ⟦X⟧ M.M
  H := dualH M
  E := dualE M
  F := dualF M
  K := dualK M
  iSup_weightSpace := iSup_weightSpace_dualH M
  mem_of_weightSpace_ne_bot := mem_of_weightSpace_dualH_ne_bot M
  K_apply := dualK_apply M
  lie_H_E := dualH_mul_dualE M
  lie_H_F := dualH_mul_dualF M
  lie_E_F := dualE_mul_dualF M
  serre_E := qSerre_dualE M
  serre_F := qSerre_dualF M

end QuantumGroup.HadicWeightRep
