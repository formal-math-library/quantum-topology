import Canon.Topology.Knot.BottomTangle.Hopf


noncomputable section

namespace UniversalRMatrixInhabitant

open TensorProduct CompletedTensorProduct

local notation "𝔥ℚ" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

theorem map_of {M N : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M] [AddCommGroup N]
    [Module (PowerSeries ℚ) N] (f : M →ₗ[PowerSeries ℚ] N) (x : M) :
    CompletedTensorProduct.map (k := ℚ) f (AdicCompletion.of 𝔥ℚ M x) =
      AdicCompletion.of 𝔥ℚ N (f x) := rfl

theorem extend_of {M N : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M] [AddCommGroup N]
    [Module (PowerSeries ℚ) N] (f : M →ₗ[PowerSeries ℚ] AdicCompletion 𝔥ℚ N) (x : M) :
    extend f (AdicCompletion.of 𝔥ℚ M x) = f x := by
  have := AdicCompletion.isAdicComplete (M := N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  exact AdicCompletion.ofLinearEquiv_symm_of _ (f x)

theorem tensor_of {M N : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M] [AddCommGroup N]
    [Module (PowerSeries ℚ) N] (x : M) (y : N) :
    tensor (k := ℚ) M N (AdicCompletion.of 𝔥ℚ M x ⊗ₜ AdicCompletion.of 𝔥ℚ N y) =
      AdicCompletion.of 𝔥ℚ _ (x ⊗ₜ y) := by
  simp only [tensor, LinearMap.comp_apply]
  exact extend_of _ _

theorem tensorMap_of {M N P Q : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M]
    [AddCommGroup N] [Module (PowerSeries ℚ) N] [AddCommGroup P] [Module (PowerSeries ℚ) P]
    [AddCommGroup Q] [Module (PowerSeries ℚ) Q]
    (f : M →ₗ[PowerSeries ℚ] AdicCompletion 𝔥ℚ P) (g : N →ₗ[PowerSeries ℚ] AdicCompletion 𝔥ℚ Q)
    (x : M) (y : N) :
    tensorMap f g (AdicCompletion.of 𝔥ℚ _ (x ⊗ₜ y)) = tensor (k := ℚ) P Q (f x ⊗ₜ g y) := by
  simp only [tensorMap]
  rw [extend_of]
  rfl

theorem completedMul_of {A : Type} [Ring A] [Algebra (PowerSeries ℚ) A] (x y : A) :
    completedMul (k := ℚ) A (AdicCompletion.of 𝔥ℚ _ x) (AdicCompletion.of 𝔥ℚ _ y) =
      AdicCompletion.of 𝔥ℚ _ (x * y) := by
  simp only [completedMul, TensorProduct.curry_apply, LinearMap.comp_apply, tensor_of, map_of,
    LinearMap.mul'_apply]

def selfEquiv : PowerSeriesModule ℚ ℚ ≃ₗ[PowerSeries ℚ] PowerSeries ℚ :=
  { toFun := fun x => HahnSeries.toPowerSeries ((HahnModule.of ℚ).symm x)
    invFun := fun p => HahnModule.of ℚ (HahnSeries.toPowerSeries.symm p)
    left_inv := fun x => by
      change HahnModule.of ℚ (HahnSeries.toPowerSeries.symm
        (HahnSeries.toPowerSeries ((HahnModule.of ℚ).symm x))) = x
      rw [RingEquiv.symm_apply_apply]
      rfl
    right_inv := fun p => by simp only [Equiv.symm_apply_apply, RingEquiv.apply_symm_apply]
    map_add' := fun x y => map_add HahnSeries.toPowerSeries ((HahnModule.of ℚ).symm x) _
    map_smul' := fun c x => by
      have hc : HahnSeries.toPowerSeries (HahnSeries.ofPowerSeries ℕ ℚ c) = c := by
        ext n
        rw [HahnSeries.coeff_toPowerSeries]
        simpa only [Nat.cast_id] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) c n
      change HahnSeries.toPowerSeries
          (HahnSeries.ofPowerSeries ℕ ℚ c * (HahnModule.of ℚ).symm x) = _
      rw [map_mul, hc]
      rfl }

theorem basis_one : Module.IsTopologicalBasis (k := ℚ)
    (fun _ : PUnit.{1} => (1 : PowerSeries ℚ)) := by
  refine ⟨ℚ, inferInstance, inferInstance, Module.Basis.singleton PUnit ℚ, selfEquiv,
    fun i => ?_⟩
  change HahnSeries.toPowerSeries ((HahnModule.of ℚ).symm (HahnModule.of ℚ
    (HahnSeries.single 0 (Module.Basis.singleton PUnit ℚ i)))) = 1
  rw [Equiv.symm_apply_apply, Module.Basis.singleton_apply, HahnSeries.single_zero_one, map_one]

def comul : PowerSeries ℚ →ₗ[PowerSeries ℚ] PowerSeries ℚ ⊗̂[ℚ] PowerSeries ℚ :=
  AdicCompletion.of 𝔥ℚ _ ∘ₗ (TensorProduct.lid _ _).symm.toLinearMap

theorem comul_apply (x : PowerSeries ℚ) : comul x = AdicCompletion.of 𝔥ℚ _ (1 ⊗ₜ x) := by
  simp only [comul, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply]

def trivialHopf : TopologicalHopfAlgebra ℚ (PowerSeries ℚ) :=
  { topologicallyFree := ⟨ℚ, inferInstance, inferInstance, ⟨selfEquiv⟩⟩
    topologicalRank_le :=
      (csInf_le' (s := {c | ∃ (J : Type) (e : J → PowerSeries ℚ),
        Module.IsTopologicalBasis (k := ℚ) e ∧ Cardinal.mk J = c})
        ⟨PUnit, _, basis_one, rfl⟩).trans Cardinal.mk_le_aleph0
    isAdicComplete := inferInstance
    comul := comul
    counit := AlgHom.id _ _
    antipode := LinearMap.id
    coassoc := fun x => by
      simp only [comul_apply, tensorMap_of, tensor_of, map_of,
        LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    comul_one := comul_apply 1
    comul_mul := fun x y => by
      simp only [comul_apply, tensor_of, map_of, LinearMap.mul'_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    counit_left := fun x => by
      simp only [comul_apply, tensorMap_of, tensor_of, map_of,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.id_apply, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, one_smul]
    counit_right := fun x => by
      simp only [comul_apply, tensorMap_of, tensor_of, map_of,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.id_apply, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, smul_eq_mul, mul_one]
    antipode_left := fun x => by
      simp only [comul_apply, tensorMap_of, tensor_of, map_of,
        LinearMap.comp_apply, LinearMap.id_apply, LinearMap.mul'_apply, AlgHom.id_apply,
        Algebra.algebraMap_self, RingHom.id_apply, one_mul]
    antipode_right := fun x => by
      simp only [comul_apply, tensorMap_of, tensor_of, map_of,
        LinearMap.comp_apply, LinearMap.id_apply, LinearMap.mul'_apply, AlgHom.id_apply,
        Algebra.algebraMap_self, RingHom.id_apply, one_mul]
    antipode_bijective := Function.bijective_id }

def oneR : PowerSeries ℚ ⊗̂[ℚ] PowerSeries ℚ := AdicCompletion.of 𝔥ℚ _ (1 ⊗ₜ 1)

def negR : PowerSeries ℚ ⊗̂[ℚ] PowerSeries ℚ := AdicCompletion.of 𝔥ℚ _ (1 ⊗ₜ (-1))

theorem tmul_one_eq (x : PowerSeries ℚ) :
    x ⊗ₜ[PowerSeries ℚ] (1 : PowerSeries ℚ) = (1 : PowerSeries ℚ) ⊗ₜ x := by
  rw [← mul_one x, ← smul_eq_mul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

theorem isUniversalRMatrix_oneR : trivialHopf.IsQuasitriangularElement oneR where
  isUnit := ⟨oneR, by
    simp only [oneR, completedMul_of, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl, by
    simp only [oneR, completedMul_of, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl⟩
  comul_op := fun x => by
    change completedMul (k := ℚ) _ (CompletedTensorProduct.map (k := ℚ)
      (TensorProduct.comm _ _ _).toLinearMap (comul x)) oneR = completedMul (k := ℚ) _ oneR
      (comul x)
    simp only [oneR, comul_apply, map_of, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      completedMul_of, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, tmul_one_eq]
  comul_left := by
    change tensorMap comul _ oneR = _
    simp only [oneR, tensorMap_of, comul_apply, tensor_of, map_of, TensorProduct.map_tmul,
      LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.id_apply, completedMul_of,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  comul_right := by
    change CompletedTensorProduct.map (k := ℚ) _ (tensorMap _ comul oneR) = _
    simp only [oneR, tensorMap_of, comul_apply, tensor_of, map_of, LinearEquiv.coe_coe,
      TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, LinearMap.id_apply, completedMul_of,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem not_isUniversalRMatrix_negR : ¬ trivialHopf.IsQuasitriangularElement negR := by
  intro hR
  have h := hR.comul_left
  change tensorMap comul _ negR = _ at h
  simp only [negR, tensorMap_of, comul_apply, tensor_of, map_of, TensorProduct.map_tmul,
    LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.id_apply, completedMul_of,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_neg, neg_neg] at h
  have hc := AdicCompletion.isAdicComplete (M := PowerSeries ℚ)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  have h2 := congrArg (fun z => (AdicCompletion.ofLinearEquiv 𝔥ℚ (PowerSeries ℚ)).symm
    (CompletedTensorProduct.map (k := ℚ) (LinearMap.mul' (PowerSeries ℚ) (PowerSeries ℚ) ∘ₗ
      TensorProduct.map (LinearMap.mul' (PowerSeries ℚ) (PowerSeries ℚ)) LinearMap.id) z)) h
  simp only [map_of, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    LinearMap.id_apply, AdicCompletion.ofLinearEquiv_symm_of] at h2
  have h3 := congrArg (PowerSeries.constantCoeff (R := ℚ)) h2
  simp at h3
  norm_num at h3

theorem drinfeldElement_oneR : trivialHopf.drinfeldElement oneR = 1 := by
  have h := AdicCompletion.isAdicComplete (M := PowerSeries ℚ)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  simp only [TopologicalHopfAlgebra.drinfeldElement, oneR, map_of, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, tensorMap_of, LinearMap.comp_apply, tensor_of,
    TopologicalHopfAlgebra.mul, LinearMap.mul'_apply]
  change (AdicCompletion.ofLinearEquiv 𝔥ℚ (PowerSeries ℚ)).symm
    (AdicCompletion.of 𝔥ℚ _ (LinearMap.id (R := PowerSeries ℚ) (1 : PowerSeries ℚ) * 1)) = 1
  rw [AdicCompletion.ofLinearEquiv_symm_of]
  simp

theorem isRibbonElement_one : trivialHopf.IsRibbonElement oneR 1 where
  central := fun x => by simp
  sq_eq := by rw [drinfeldElement_oneR]; rfl
  antipode_eq := rfl
  counit_eq := by
    change (AlgHom.id (PowerSeries ℚ) (PowerSeries ℚ)) 1 = 1
    exact map_one _
  comul_eq := by
    change completedMul (k := ℚ) _ (comul 1) (completedMul (k := ℚ) _
      (CompletedTensorProduct.map (k := ℚ) (TensorProduct.comm _ _ _).toLinearMap oneR) oneR) = _
    simp only [oneR, comul_apply, map_of, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      completedMul_of, Algebra.TensorProduct.tmul_mul_tmul, mul_one, Units.val_one]

def emptyDiagram : BottomTangleDiagram 0 where
  rows := []
  widths := by decide
  ends := by decide
  covers := by decide

section Heir

variable {k : Type} [Field k] {H : Type} [Ring H] [Algebra (PowerSeries k) H]
  (𝓗 : TopologicalHopfAlgebra k H) (a b : H) (r : Hˣ)

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥

theorem isUniversalInvariant_empty (hR : 𝓗.IsQuasitriangularElement (ι _ (a ⊗ₜ b)))
    (hr : 𝓗.IsRibbonElement (ι _ (a ⊗ₜ b)) r) :
    𝓗.IsUniversalInvariant (ι _ (a ⊗ₜ b)) r emptyDiagram
    (ι _ (PiTensorProduct.tprod (PowerSeries k) fun _ => 1)) := by
  refine ⟨hR, hr, fun m => ?_⟩
  refine ⟨1, fun _ => a, fun _ => b, by simp only [AdicCompletion.coe_eval,
    AdicCompletion.of_apply, Submodule.mkQ_apply, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_const, Finset.card_singleton, one_smul], ?_⟩
  congr 2

end Heir

theorem isUniversalInvariant_empty_trivialHopf :
    trivialHopf.IsUniversalInvariant oneR 1 emptyDiagram
      (AdicCompletion.of 𝔥ℚ _ (PiTensorProduct.tprod (PowerSeries ℚ) fun _ => 1)) :=
  isUniversalInvariant_empty trivialHopf 1 1 1 isUniversalRMatrix_oneR isRibbonElement_one

end UniversalRMatrixInhabitant

end
