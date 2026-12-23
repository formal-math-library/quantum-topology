import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

noncomputable section

open PowerSeries

namespace QuantumSl2

structure HopfStructure where
  iterComul (n : ℕ) : Uh →ₐ[ℚ⟦X⟧] TensorPower n
  antipode : Uh →ₐ[ℚ⟦X⟧] Uhᵐᵒᵖ
  bimod : TensorPower 2 →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ Uh
  iterComul_H (n : ℕ) : iterComul n (gen 0 .H) = ∑ i, gen i .H
  iterComul_E (n : ℕ) : iterComul n (gen 0 .E) =
    ∑ i, (List.ofFn fun j : Fin n => if j < i then K j else 1).prod * gen i .E
  iterComul_F (n : ℕ) : iterComul n (gen 0 .F) =
    ∑ i, gen i .F * (List.ofFn fun j : Fin n => if i < j then Kinv j else 1).prod
  antipode_H : antipode (gen 0 .H) = .op (-gen 0 .H)
  antipode_E : antipode (gen 0 .E) = .op (-(Kinv 0 * gen 0 .E))
  antipode_F : antipode (gen 0 .F) = .op (-(gen 0 .F * K 0))
  bimod_left (g : Generator) : bimod (gen 0 g) = LinearMap.mulLeft ℚ⟦X⟧ (gen 0 g : Uh)
  bimod_right (g : Generator) :
    bimod (gen 1 g) = LinearMap.mulRight ℚ⟦X⟧ (antipode (gen 0 g : Uh)).unop

def HopfStructure.adjointAction (S : HopfStructure) (x y : Uh) : Uh := S.bimod (S.iterComul 2 x) y

end QuantumSl2

end
