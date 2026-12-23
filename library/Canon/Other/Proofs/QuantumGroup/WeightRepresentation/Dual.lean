import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.DualRepresentation
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Contraction

/-!
# Rigidity of weight representations

Evaluation and coevaluation pair a weight representation with its dual through the antipode and
with the one through its inverse, so weight representations form a rigid monoidal category.

## Main definitions

* `Canon.WeightRepresentation.rightRigidCategory`, `leftRigidCategory`: the rigid structure.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X]

namespace WeightRepresentation

variable {R : RootDatum D X} {S : Type u} [CommRing S] {q : Sˣ} (V : WeightRepresentation R q)

theorem dual_K (i : I) : V.dual.K i = (V.Kinv i).dualMap := by
  refine V.dual.ext_weight fun μ φ hφ => V.ext_weight fun ν v hv => ?_
  rw [V.dual.K_apply i hφ]
  rcases eq_or_ne ν (-μ) with rfl | h
  · simp [LinearMap.dualMap_apply, V.Kinv_apply i hv, KValue_neg]
  · simp [LinearMap.dualMap_apply, V.Kinv_apply i hv, V.mem_dualWeightSpace.1 hφ ν h v hv]

theorem dual_Kinv (i : I) : V.dual.Kinv i = (V.K i).dualMap := by
  refine V.dual.ext_weight fun μ φ hφ => V.ext_weight fun ν v hv => ?_
  rw [V.dual.Kinv_apply i hφ]
  rcases eq_or_ne ν (-μ) with rfl | h
  · simp [LinearMap.dualMap_apply, V.K_apply i hv, KValue_neg]
  · simp [LinearMap.dualMap_apply, V.K_apply i hv, V.mem_dualWeightSpace.1 hφ ν h v hv]

theorem contractLeft_mem (l : X) :
    ∀ x ∈ V.dual.tensorWeightSpace V l,
      contractLeft S V.space x ∈ (unit R q).weightSpace l :=
  V.dual.tensorWeightSpace_le V
    (N := ((unit R q).weightSpace l).comap (contractLeft S V.space)) fun μ ν h φ hφ v hv => by
      rw [Submodule.mem_comap, contractLeft_apply]
      rcases eq_or_ne ν (-μ) with rfl | hν
      · rw [← h, add_neg_cancel]
        exact mem_unit_weightSpace_zero R q _
      · rw [V.mem_dualWeightSpace.1 hφ ν hν v hv]
        exact zero_mem _

theorem contractLeft_tensorE (i : I) (x : Module.Dual S V.space ⊗[S] V.space) :
    contractLeft S V.space (V.dual.tensorE V i x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul φ v =>
    rw [tensorE_tmul]
    simp [dualE, LinearMap.dualMap_apply, LinearMap.congr_fun (V.Kinv_mul_K i) v,
      ← Module.End.mul_apply (V.Kinv i) (V.K i)]

theorem contractLeft_tensorF (i : I) (x : Module.Dual S V.space ⊗[S] V.space) :
    contractLeft S V.space (V.dual.tensorF V i x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul φ v =>
    rw [tensorF_tmul, V.dual_Kinv]
    simp [dualF, LinearMap.dualMap_apply]

/-- The evaluation `V* ⊗ V ⟶ 1`, a morphism of weight representations. -/
def evaluation : V.dual ⊗ V ⟶ 𝟙_ (WeightRepresentation R q) where
  toLinearMap := contractLeft S V.space
  map_mem := V.contractLeft_mem
  comm_E := V.contractLeft_tensorE
  comm_F := V.contractLeft_tensorF

/-- `V ⊗ V*` as the endomorphisms of the space of `V`. -/
def tensorDualEquiv : V.space ⊗[S] Module.Dual S V.space ≃ₗ[S] Module.End S V.space :=
  TensorProduct.comm S V.space (Module.Dual S V.space) ≪≫ₗ
    dualTensorHomEquiv S V.space V.space

theorem tensorDualEquiv_map (A B : Module.End S V.space)
    (t : V.space ⊗[S] Module.Dual S V.space) :
    V.tensorDualEquiv (TensorProduct.map A B.dualMap t) = A * V.tensorDualEquiv t * B := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add, add_mul]
  | tmul v φ =>
    ext x
    simp [tensorDualEquiv, dualTensorHomEquiv, Module.End.mul_apply, dualTensorHom_apply]

/-- The element of `V ⊗ V*` of the identity map. -/
def coevaluationTensor : V.space ⊗[S] Module.Dual S V.space := V.tensorDualEquiv.symm 1

theorem tensorDualEquiv_map_coevaluationTensor (A B : Module.End S V.space) :
    V.tensorDualEquiv (TensorProduct.map A B.dualMap V.coevaluationTensor) = A * B := by
  rw [tensorDualEquiv_map, coevaluationTensor, LinearEquiv.apply_symm_apply, mul_one]

theorem tensorE_coevaluationTensor (i : I) :
    V.tensorE V.dual i V.coevaluationTensor = 0 := by
  have e : V.tensorE V.dual i = TensorProduct.map (V.E i) (V.Kinv i).dualMap +
      TensorProduct.map (1 : Module.End S V.space) (-(V.E i * V.Kinv i)).dualMap :=
    TensorProduct.ext' fun v φ => (V.tensorE_tmul V.dual i v φ).trans (by simp [dual_K, dualE])
  apply V.tensorDualEquiv.injective
  rw [e, LinearMap.add_apply, map_add, V.tensorDualEquiv_map_coevaluationTensor,
    V.tensorDualEquiv_map_coevaluationTensor, one_mul, add_neg_cancel, map_zero]

theorem tensorF_coevaluationTensor (i : I) :
    V.tensorF V.dual i V.coevaluationTensor = 0 := by
  have e : V.tensorF V.dual i =
      TensorProduct.map (V.F i) (1 : Module.End S V.space).dualMap +
        TensorProduct.map (V.Kinv i) (-(V.K i * V.F i)).dualMap :=
    TensorProduct.ext' fun v φ => (V.tensorF_tmul V.dual i v φ).trans (by
      simp [dualF, Module.End.one_eq_id])
  apply V.tensorDualEquiv.injective
  rw [e, LinearMap.add_apply, map_add, V.tensorDualEquiv_map_coevaluationTensor,
    V.tensorDualEquiv_map_coevaluationTensor, mul_one, mul_neg, ← mul_assoc, V.Kinv_mul_K,
    one_mul, add_neg_cancel, map_zero]

theorem coevaluationTensor_mem : V.coevaluationTensor ∈ V.tensorWeightSpace V.dual 0 := by
  obtain ⟨s, hs⟩ := V.exists_weights
  have e : V.coevaluationTensor = ∑ μ ∈ s,
      TensorProduct.map (V.weightProj μ) (V.weightProj μ).dualMap V.coevaluationTensor := by
    apply V.tensorDualEquiv.injective
    simp only [map_sum, V.tensorDualEquiv_map_coevaluationTensor]
    rw [Finset.sum_congr rfl fun μ _ => show V.weightProj μ * V.weightProj μ = V.weightProj μ from
      LinearMap.ext fun v => V.weightProj_self (V.weightProj_mem μ v), V.sum_weightProj hs]
    simp [coevaluationTensor]
  rw [e]
  refine Submodule.sum_mem _ fun μ _ => ?_
  induction V.coevaluationTensor using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul v φ =>
    rw [TensorProduct.map_tmul]
    simpa using V.tmul_mem_tensorWeightSpace V.dual (V.weightProj_mem μ v)
      (V.dualMap_weightProj_mem φ μ)

/-- The coevaluation `1 ⟶ V ⊗ V*`, a morphism of weight representations. -/
def coevaluation : 𝟙_ (WeightRepresentation R q) ⟶ V ⊗ V.dual where
  toLinearMap := LinearMap.toSpanSingleton S _ V.coevaluationTensor
  map_mem μ r hr := by
    rcases eq_or_ne μ 0 with rfl | h
    · exact Submodule.smul_mem _ r V.coevaluationTensor_mem
    · change r ∈ (unit R q).weightSpace μ at hr
      rw [unit_weightSpace_eq_bot R q h, Submodule.mem_bot] at hr
      subst hr
      change (0 : S) • V.coevaluationTensor ∈ V.tensorWeightSpace V.dual μ
      rw [zero_smul]
      exact zero_mem _
  comm_E i r := by
    change (0 : S) • V.coevaluationTensor = V.tensorE V.dual i (r • V.coevaluationTensor)
    rw [zero_smul, map_smul, V.tensorE_coevaluationTensor, smul_zero]
  comm_F i r := by
    change (0 : S) • V.coevaluationTensor = V.tensorF V.dual i (r • V.coevaluationTensor)
    rw [zero_smul, map_smul, V.tensorF_coevaluationTensor, smul_zero]

/-- The tensor product is additive in each morphism. -/
instance : MonoidalPreadditive (WeightRepresentation R q) where
  whiskerLeft_zero := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_zero _ _)
  zero_whiskerRight := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.zero_tmul _ _)
  whiskerLeft_add _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_add _ _ _)
  add_whiskerRight _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.add_tmul _ _ _)

/-- The tensor product is linear in each morphism. -/
instance : MonoidalLinear S (WeightRepresentation R q) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ := hom_ext (TensorProduct.ext' fun _ _ => (TensorProduct.smul_tmul' _ _ _).symm)

/-- `V` and `V*` are paired by evaluation and coevaluation. -/
@[implicit_reducible]
def exactPairing : ExactPairing V V.dual where
  coevaluation' := V.coevaluation
  evaluation' := V.evaluation
  evaluation_coevaluation' := by
    have key : ∀ (t : V.space ⊗[S] Module.Dual S V.space) (v : V.space),
        TensorProduct.rid S V.space ((contractLeft S V.space).lTensor V.space
          (TensorProduct.assoc S V.space (Module.Dual S V.space) V.space (t ⊗ₜ v))) =
          V.tensorDualEquiv t v := fun t v => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]
      | tmul w φ => simp [tensorDualEquiv, dualTensorHomEquiv, dualTensorHom_apply]
    refine hom_ext (TensorProduct.ext' fun r v => (TensorProduct.rid S V.space).injective ?_)
    change TensorProduct.rid S V.space ((contractLeft S V.space).lTensor V.space
      (TensorProduct.assoc S V.space (Module.Dual S V.space) V.space
        ((r • V.coevaluationTensor) ⊗ₜ v))) = TensorProduct.rid S V.space
          ((TensorProduct.rid S V.space).symm (TensorProduct.lid S V.space (r ⊗ₜ v)))
    rw [key, map_smul, coevaluationTensor, LinearEquiv.apply_symm_apply]
    simp
  coevaluation_evaluation' := by
    have key : ∀ (t : V.space ⊗[S] Module.Dual S V.space) (φ : Module.Dual S V.space),
        TensorProduct.lid S _ ((contractLeft S V.space).rTensor (Module.Dual S V.space)
          ((TensorProduct.assoc S (Module.Dual S V.space) V.space (Module.Dual S V.space)).symm
            (φ ⊗ₜ t))) = φ ∘ₗ V.tensorDualEquiv t := fun t φ => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy, LinearMap.comp_add]
      | tmul w ψ =>
        ext x
        simp [tensorDualEquiv, dualTensorHomEquiv, dualTensorHom_apply, mul_comm]
    refine hom_ext (TensorProduct.ext' fun φ r =>
      (TensorProduct.lid S (Module.Dual S V.space)).injective ?_)
    change TensorProduct.lid S _ ((contractLeft S V.space).rTensor (Module.Dual S V.space)
      ((TensorProduct.assoc S (Module.Dual S V.space) V.space (Module.Dual S V.space)).symm
        (φ ⊗ₜ (r • V.coevaluationTensor)))) = TensorProduct.lid S (Module.Dual S V.space)
          ((TensorProduct.lid S (Module.Dual S V.space)).symm
            (TensorProduct.rid S (Module.Dual S V.space) (φ ⊗ₜ r)))
    rw [key, map_smul, coevaluationTensor, LinearEquiv.apply_symm_apply]
    ext x
    simp

/-- Every weight representation has a right dual, namely `dual`, with the evaluation of functionals.


-/
instance rightRigidCategory : RightRigidCategory (WeightRepresentation R q) where
  rightDual V :=
    letI := V.exactPairing
    ⟨V.dual⟩

theorem leftDual_E (i : I) : V.leftDual.E i = (-(V.Kinv i * V.E i)).dualMap := by
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  simp [dualE, LinearMap.dualMap_apply, V.Kinv_mul_E i i]

theorem leftDual_F (i : I) : V.leftDual.F i = (-(V.F i * V.K i)).dualMap := by
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  simp [dualF, LinearMap.dualMap_apply, V.K_mul_F i i]

theorem leftDual_K (i : I) : V.leftDual.K i = (V.Kinv i).dualMap := V.dual_K i

theorem leftDual_Kinv (i : I) : V.leftDual.Kinv i = (V.K i).dualMap := V.dual_Kinv i

/-- The evaluation `V ⊗ *V ⟶ 1`. -/
def leftEvaluation : V ⊗ V.leftDual ⟶ 𝟙_ (WeightRepresentation R q) where
  toLinearMap := contractRight S V.space
  map_mem l := V.tensorWeightSpace_le V.leftDual
    (N := ((unit R q).weightSpace l).comap (contractRight S V.space)) fun μ ν h v hv φ hφ => by
      rw [Submodule.mem_comap, contractRight_apply]
      rcases eq_or_ne μ (-ν) with rfl | hμ
      · rw [← h, neg_add_cancel]
        exact mem_unit_weightSpace_zero R q _
      · rw [V.mem_dualWeightSpace.1 hφ μ hμ v hv]
        exact zero_mem _
  comm_E i x := by
    change contractRight S V.space (V.tensorE V.leftDual i x) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul v φ =>
      rw [tensorE_tmul, V.leftDual_E, V.leftDual_K]
      simp [LinearMap.dualMap_apply]
  comm_F i x := by
    change contractRight S V.space (V.tensorF V.leftDual i x) = 0
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul v φ =>
      rw [tensorF_tmul, V.leftDual_F]
      simp [LinearMap.dualMap_apply, ← Module.End.mul_apply (V.K i), V.K_mul_Kinv]

theorem tensorDualEquiv_comm_map (A B : Module.End S V.space) :
    V.tensorDualEquiv ((TensorProduct.comm S V.space (Module.Dual S V.space)).symm
        (TensorProduct.map A.dualMap B
          (TensorProduct.comm S V.space (Module.Dual S V.space) V.coevaluationTensor))) = B * A := by
  rw [← V.tensorDualEquiv_map_coevaluationTensor B A]
  congr 1
  induction V.coevaluationTensor using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v φ => simp

/-- The element of `*V ⊗ V` of the identity map. -/
def leftCoevaluationTensor : Module.Dual S V.space ⊗[S] V.space :=
  TensorProduct.comm S V.space (Module.Dual S V.space) V.coevaluationTensor

theorem leftCoevaluationTensor_mem :
    V.leftCoevaluationTensor ∈ V.leftDual.tensorWeightSpace V 0 := by
  refine V.tensorWeightSpace_le V.dual
    (N := (V.leftDual.tensorWeightSpace V 0).comap
      (TensorProduct.comm S V.space (Module.Dual S V.space)).toLinearMap)
    (fun μ ν h v hv φ hφ => ?_) V.coevaluationTensor_mem
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, TensorProduct.comm_tmul, ← h, add_comm]
  exact V.leftDual.tmul_mem_tensorWeightSpace V hφ hv

theorem tensorE_leftCoevaluationTensor (i : I) :
    V.leftDual.tensorE V i V.leftCoevaluationTensor = 0 := by
  have e : V.leftDual.tensorE V i =
      TensorProduct.map (-(V.Kinv i * V.E i)).dualMap (V.K i) +
        TensorProduct.map (1 : Module.End S V.space).dualMap (V.E i) :=
    TensorProduct.ext' fun φ v => (V.leftDual.tensorE_tmul V i φ v).trans (by
      rw [V.leftDual_E i]
      simp [Module.End.one_eq_id])
  apply (TensorProduct.comm S V.space (Module.Dual S V.space)).symm.injective
  apply V.tensorDualEquiv.injective
  rw [e, LinearMap.add_apply, map_add, map_add, leftCoevaluationTensor,
    V.tensorDualEquiv_comm_map, V.tensorDualEquiv_comm_map, mul_one, mul_neg, ← mul_assoc,
    V.K_mul_Kinv, one_mul, neg_add_cancel, map_zero, map_zero]

theorem tensorF_leftCoevaluationTensor (i : I) :
    V.leftDual.tensorF V i V.leftCoevaluationTensor = 0 := by
  have e : V.leftDual.tensorF V i =
      TensorProduct.map (-(V.F i * V.K i)).dualMap (1 : Module.End S V.space) +
        TensorProduct.map (V.K i).dualMap (V.F i) :=
    TensorProduct.ext' fun φ v => (V.leftDual.tensorF_tmul V i φ v).trans (by
      rw [V.leftDual_F i, V.leftDual_Kinv i]
      simp [Module.End.one_eq_id])
  apply (TensorProduct.comm S V.space (Module.Dual S V.space)).symm.injective
  apply V.tensorDualEquiv.injective
  rw [e, LinearMap.add_apply, map_add, map_add, leftCoevaluationTensor,
    V.tensorDualEquiv_comm_map, V.tensorDualEquiv_comm_map, one_mul, neg_add_cancel, map_zero,
    map_zero]

/-- The coevaluation `1 ⟶ *V ⊗ V`. -/
def leftCoevaluation : 𝟙_ (WeightRepresentation R q) ⟶ V.leftDual ⊗ V where
  toLinearMap := LinearMap.toSpanSingleton S _ V.leftCoevaluationTensor
  map_mem μ r hr := by
    rcases eq_or_ne μ 0 with rfl | h
    · exact Submodule.smul_mem _ r V.leftCoevaluationTensor_mem
    · change r ∈ (unit R q).weightSpace μ at hr
      rw [unit_weightSpace_eq_bot R q h, Submodule.mem_bot] at hr
      subst hr
      change (0 : S) • V.leftCoevaluationTensor ∈ V.leftDual.tensorWeightSpace V μ
      rw [zero_smul]
      exact zero_mem _
  comm_E i r := by
    change (0 : S) • V.leftCoevaluationTensor =
      V.leftDual.tensorE V i (r • V.leftCoevaluationTensor)
    rw [zero_smul, map_smul, V.tensorE_leftCoevaluationTensor, smul_zero]
  comm_F i r := by
    change (0 : S) • V.leftCoevaluationTensor =
      V.leftDual.tensorF V i (r • V.leftCoevaluationTensor)
    rw [zero_smul, map_smul, V.tensorF_leftCoevaluationTensor, smul_zero]

/-- `*V` and `V` are paired by evaluation and coevaluation. -/
@[implicit_reducible]
def leftExactPairing : ExactPairing V.leftDual V where
  coevaluation' := V.leftCoevaluation
  evaluation' := V.leftEvaluation
  evaluation_coevaluation' := by
    have key : ∀ (t : V.space ⊗[S] Module.Dual S V.space) (φ : Module.Dual S V.space),
        TensorProduct.rid S _ ((contractRight S V.space).lTensor (Module.Dual S V.space)
          (TensorProduct.assoc S (Module.Dual S V.space) V.space (Module.Dual S V.space)
            (TensorProduct.comm S _ _ t ⊗ₜ φ))) = φ ∘ₗ V.tensorDualEquiv t := fun t φ => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy, LinearMap.comp_add]
      | tmul w ψ =>
        ext x
        simp [tensorDualEquiv, dualTensorHomEquiv, dualTensorHom_apply, mul_comm]
    refine hom_ext (TensorProduct.ext' fun r φ =>
      (TensorProduct.rid S (Module.Dual S V.space)).injective ?_)
    change TensorProduct.rid S _ ((contractRight S V.space).lTensor (Module.Dual S V.space)
      (TensorProduct.assoc S (Module.Dual S V.space) V.space (Module.Dual S V.space)
        ((r • V.leftCoevaluationTensor) ⊗ₜ φ))) = TensorProduct.rid S (Module.Dual S V.space)
          ((TensorProduct.rid S (Module.Dual S V.space)).symm
            (TensorProduct.lid S (Module.Dual S V.space) (r ⊗ₜ φ)))
    rw [leftCoevaluationTensor, ← map_smul, key, map_smul, coevaluationTensor,
      LinearEquiv.apply_symm_apply]
    ext x
    simp
  coevaluation_evaluation' := by
    have key : ∀ (t : V.space ⊗[S] Module.Dual S V.space) (v : V.space),
        TensorProduct.lid S V.space ((contractRight S V.space).rTensor V.space
          ((TensorProduct.assoc S V.space (Module.Dual S V.space) V.space).symm
            (v ⊗ₜ TensorProduct.comm S _ _ t))) = V.tensorDualEquiv t v := fun t v => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
      | tmul w φ => simp [tensorDualEquiv, dualTensorHomEquiv, dualTensorHom_apply]
    refine hom_ext (TensorProduct.ext' fun v r => (TensorProduct.lid S V.space).injective ?_)
    change TensorProduct.lid S V.space ((contractRight S V.space).rTensor V.space
      ((TensorProduct.assoc S V.space (Module.Dual S V.space) V.space).symm
        (v ⊗ₜ (r • V.leftCoevaluationTensor)))) = TensorProduct.lid S V.space
          ((TensorProduct.lid S V.space).symm (TensorProduct.rid S V.space (v ⊗ₜ r)))
    rw [leftCoevaluationTensor, ← map_smul, key, map_smul, coevaluationTensor,
      LinearEquiv.apply_symm_apply]
    simp

/-- Every weight representation has a left dual, namely `leftDual`; with `rightRigidCategory` the
category is rigid.


-/
instance leftRigidCategory : LeftRigidCategory (WeightRepresentation R q) where
  leftDual V :=
    letI := V.leftExactPairing
    ⟨V.leftDual⟩

end WeightRepresentation

end Canon

end
