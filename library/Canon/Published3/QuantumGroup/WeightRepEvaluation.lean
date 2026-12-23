/-
The evaluations of functionals on a weight representation of a quantum group.
-/
import Canon.Lemmas.Links3.LinearAlgebra.DualTensor
import Canon.Published3.QuantumGroup.WeightRepDual
import Canon.Published3.QuantumGroup.WeightRepTensor

/-!
# The evaluations of functionals on a weight representation

The evaluation of functionals is a morphism `V^* ⊗ V ⟶ 𝟙` of weight representations for the dual
`V^*`, on which the quantum group acts through its antipode, and a morphism `V ⊗ *V ⟶ 𝟙` for the
dual `*V` on the other side.

## Main definitions

* `Published3.QuantumGroup.WeightRep.evaluation M : M.dual ⊗ M ⟶ 𝟙_`.
* `Published3.QuantumGroup.WeightRep.leftEvaluation M : M ⊗ M.leftDual ⟶ 𝟙_`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

namespace WeightRep

variable {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- The **evaluation** `V^* ⊗ V ⟶ 𝟙` of the dual of a finitely generated weight representation, the
morphism `f ⊗ v ↦ f v`.

See more: egno-tensor-categories p.112 -/
def evaluation (M : WeightRep D k q) [Module.Finite k M.V] : M.dual ⊗ M ⟶ 𝟙_ (WeightRep D k q) :=
  ⟨contractLeft k M.V,
    fun i => (contractLeft_comp_eq_zero (A := M.dualE i) (A' := 1) fun f v => by
      rw [dualE, LinearMap.dualMap_apply, LinearMap.neg_apply, Module.End.mul_apply, K_neg_K_apply,
        map_neg, Module.End.one_apply, neg_add_cancel]).trans (LinearMap.zero_comp _).symm,
    fun i => (contractLeft_comp_eq_zero (A := M.dualF i) (A' := M.dual.K (-(C.d i • h i)))
      fun f v => by
        rw [dual_K, neg_neg, dualF, LinearMap.dualMap_apply, LinearMap.neg_apply,
          Module.End.mul_apply, map_neg, LinearMap.dualMap_apply, Module.End.one_apply,
          neg_add_cancel]).trans (LinearMap.zero_comp _).symm,
    fun x t ht => Submodule.tensorGrading_induction
      (p := fun t => contractLeft k M.V t ∈ singleDegree k k (0 : X) x)
      (by rw [map_zero]; exact zero_mem _)
      (fun a b hab f hf v hv => mem_singleDegree_zero fun hx =>
        mem_dualWeight.1 hf b (fun hb => hx (by rw [← hab, hb, add_neg_cancel])) v hv)
      (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
      (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht⟩

/-- The **evaluation on the other side** `V ⊗ *V ⟶ 𝟙` of a finitely generated weight representation,
the morphism `v ⊗ f ↦ f v`.

See more: egno-tensor-categories p.112
Convention: the dual `*V` with this evaluation is the right dual of the cited book and the left dual of Mathlib, whose name it bears. -/
def leftEvaluation (M : WeightRep D k q) [Module.Finite k M.V] :
    M ⊗ M.leftDual ⟶ 𝟙_ (WeightRep D k q) :=
  ⟨contractRight k M.V,
    fun i => (contractRight_comp_eq_zero (A := M.leftDual.K (C.d i • h i)) (A' := M.leftDual.E i)
      fun f v => by
        rw [leftDual_K]
        change f (M.K (-(C.d i • h i)) (M.E i v)) + f (-(M.K (-(C.d i • h i)) (M.E i v))) = 0
        rw [map_neg, add_neg_cancel]).trans (LinearMap.zero_comp _).symm,
    fun i => (contractRight_comp_eq_zero (A := 1) (A' := M.leftDual.F i) fun f v => by
        change f (M.F i v) + f (-(M.F i (M.K (C.d i • h i) (M.K (-(C.d i • h i)) v)))) = 0
        rw [K_K_neg_apply, map_neg, add_neg_cancel]).trans (LinearMap.zero_comp _).symm,
    fun x t ht => Submodule.tensorGrading_induction
      (p := fun t => contractRight k M.V t ∈ singleDegree k k (0 : X) x)
      (by rw [map_zero]; exact zero_mem _)
      (fun a b hab v hv f hf => mem_singleDegree_zero fun hx =>
        mem_dualWeight.1 hf a (fun ha => hx (by rw [← hab, ha, neg_add_cancel])) v hv)
      (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
      (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht⟩

end WeightRep

end Published3.QuantumGroup

end
