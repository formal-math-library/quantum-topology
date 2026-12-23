/-
The dualities of weight representations of a quantum group.
-/
import Canon.Published3.QuantumGroup.WeightRepEvaluation
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The dualities of weight representations

The evaluation and the coevaluation of a finitely generated projective module are morphisms of
weight representations. They make the two duals of a weight representation dual objects of the
monoidal category.

## Main definitions

* `Published3.QuantumGroup.WeightRep.exactPairing M`,
  `Published3.QuantumGroup.WeightRep.leftExactPairing M`: the two dualities.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

namespace WeightRep

variable {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- The coevaluation `𝟙 ⟶ V ⊗ V^*` of a finitely generated projective weight representation: the
morphism with value `∑ v_i ⊗ f_i` at `1`, where `∑ f_i(w) v_i = w` for every vector `w`. -/
def coevaluation (M : WeightRep D k q) [Module.Finite k M.V] [Module.Projective k M.V] :
    𝟙_ (WeightRep D k q) ⟶ M ⊗ M.dual :=
  ⟨LinearMap.toSpanSingleton k _ (TensorProduct.comm k _ _ (canonicalTensor k M.V)),
    fun i => (LinearMap.comp_zero _).trans (map_comp_comm_canonicalTensor (M.dual_K _)
      (rfl : M.dualE i = _) (by rw [one_mul, add_neg_cancel])).symm,
    fun i => (LinearMap.comp_zero _).trans (map_comp_comm_canonicalTensor (A := 1) (P := 1) rfl
      (rfl : M.dualF i = _) (by ext v; simp [K_neg_K_apply])).symm,
    fun _ _ hz => toSpanSingleton_mem (Submodule.comm_mem_tensorGrading
      (canonicalTensor_mem M.iSupIndep_weight M.iSup_weight)) hz⟩

/-- The coevaluation `𝟙 ⟶ *V ⊗ V` of a finitely generated projective weight representation: the
morphism with value `∑ f_i ⊗ v_i` at `1`, where `∑ f_i(w) v_i = w` for every vector `w`. -/
def leftCoevaluation (M : WeightRep D k q) [Module.Finite k M.V] [Module.Projective k M.V] :
    𝟙_ (WeightRep D k q) ⟶ M.leftDual ⊗ M :=
  ⟨LinearMap.toSpanSingleton k _ (canonicalTensor k M.V),
    fun i => (LinearMap.comp_zero _).trans (map_comp_canonicalTensor (A' := 1) (P' := 1)
      (rfl : M.leftDual.E i = (-(M.K (-(C.d i • h i)) * M.E i)).dualMap) rfl
      (by ext v; simp [K_K_neg_apply])).symm,
    fun i => (LinearMap.comp_zero _).trans (map_comp_canonicalTensor
      (rfl : M.leftDual.F i = (-(M.F i * M.K (C.d i • h i))).dualMap) (M.leftDual_K _)
      (by rw [one_mul, neg_neg, neg_add_cancel])).symm,
    fun _ _ hz => toSpanSingleton_mem
      (canonicalTensor_mem M.iSupIndep_weight M.iSup_weight) hz⟩

/-- The **duality** of a finitely generated projective weight representation `V` and its dual `V^*`,
with the evaluation `V^* ⊗ V ⟶ 𝟙` and the coevaluation `𝟙 ⟶ V ⊗ V^*` of the underlying module.

See more: egno-tensor-categories p.112 -/
@[reducible]
def exactPairing (M : WeightRep D k q) [Module.Finite k M.V] [Module.Projective k M.V] :
    ExactPairing M M.dual where
  coevaluation' := coevaluation M
  evaluation' := evaluation M
  coevaluation_evaluation' := hom_ext <| TensorProduct.ext <|
    LinearMap.ext fun f : Module.Dual k M.V => LinearMap.ext_ring (by
      change (contractLeft k M.V).rTensor (Module.Dual k M.V) ((TensorProduct.assoc k _ _ _).symm
        (f ⊗ₜ ((1 : k) • TensorProduct.comm k _ _ (canonicalTensor k M.V)))) = 1 ⊗ₜ ((1 : k) • f)
      rw [one_smul, one_smul, contractLeft_assoc_symm, dualTensorHom_canonicalTensor,
        LinearMap.comp_id])
  evaluation_coevaluation' := hom_ext <| TensorProduct.ext <| LinearMap.ext_ring <|
    LinearMap.ext fun v : M.V => by
      change (contractLeft k M.V).lTensor M.V (TensorProduct.assoc k _ _ _
        (((1 : k) • TensorProduct.comm k _ _ (canonicalTensor k M.V)) ⊗ₜ v)) = ((1 : k) • v) ⊗ₜ 1
      rw [one_smul, one_smul, contractLeft_assoc, dualTensorHom_canonicalTensor, LinearMap.id_apply]

/-- The **duality on the other side** of a finitely generated projective weight representation `V`
and its dual `*V`, with the evaluation `V ⊗ *V ⟶ 𝟙` and the coevaluation `𝟙 ⟶ *V ⊗ V` of the
underlying module.

See more: egno-tensor-categories p.112
Convention: the dual `*V` with this evaluation is the right dual of the cited book and the left dual of Mathlib, whose name it bears. -/
@[reducible]
def leftExactPairing (M : WeightRep D k q) [Module.Finite k M.V] [Module.Projective k M.V] :
    ExactPairing M.leftDual M where
  coevaluation' := leftCoevaluation M
  evaluation' := leftEvaluation M
  coevaluation_evaluation' := hom_ext <| TensorProduct.ext <|
    LinearMap.ext fun v : M.V => LinearMap.ext_ring (by
      change (contractRight k M.V).rTensor M.V ((TensorProduct.assoc k _ _ _).symm
        (v ⊗ₜ ((1 : k) • canonicalTensor k M.V))) = 1 ⊗ₜ ((1 : k) • v)
      rw [one_smul, one_smul, contractRight_assoc_symm, dualTensorHom_canonicalTensor,
        LinearMap.id_apply])
  evaluation_coevaluation' := hom_ext <| TensorProduct.ext <| LinearMap.ext_ring <|
    LinearMap.ext fun f : Module.Dual k M.V => by
      change (contractRight k M.V).lTensor (Module.Dual k M.V) (TensorProduct.assoc k _ _ _
        (((1 : k) • canonicalTensor k M.V) ⊗ₜ f)) = ((1 : k) • f) ⊗ₜ 1
      rw [one_smul, one_smul, contractRight_assoc, dualTensorHom_canonicalTensor, LinearMap.comp_id]

end WeightRep

end Published3.QuantumGroup

end
