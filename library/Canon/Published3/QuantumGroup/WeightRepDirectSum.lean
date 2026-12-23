/-
Direct sums of weight representations of a quantum group.
-/
import Canon.Published3.QuantumGroup.WeightRepSum

/-!
# Summands of direct sums of weight representations

A summand of a direct sum of weight representations is included in it, and the direct sum is
projected to the summand.  With the inclusions the direct sum is the coproduct in the category of
weight representations, and for finite families it is the product with the projections.

## Main definitions

* `Published3.QuantumGroup.WeightRep.directSumIncl M j`: the inclusion of a summand.
* `Published3.QuantumGroup.WeightRep.directSumProj M j`: the projection to a summand.
-/

universe u

open CategoryTheory DirectSum

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

namespace WeightRep

variable {ι : Type} (M : ι → WeightRep D k q)

/-- The **inclusion of a summand** into a direct sum of weight representations, as a morphism.

See more: standard textbooks -/
def directSumIncl [DecidableEq ι] (j : ι) : M j ⟶ directSum M :=
  ⟨lof k ι (fun j => (M j).V) j,
    fun i => LinearMap.ext fun v => (lmap_lof (fun j => (M j).E i) j v).symm,
    fun i => LinearMap.ext fun v => (lmap_lof (fun j => (M j).F i) j v).symm,
    fun x _ hv => (mem_weight_directSum M x _).2 (component_lof_mem M hv)⟩

/-- The **projection to a summand** of a direct sum of weight representations, as a morphism.

See more: standard textbooks -/
def directSumProj (j : ι) : directSum M ⟶ M j :=
  ⟨component k ι (fun j => (M j).V) j, fun _ => rfl, fun _ => rfl,
    fun x v hv => (mem_weight_directSum M x v).1 hv j⟩

end WeightRep

end Published3.QuantumGroup

end
