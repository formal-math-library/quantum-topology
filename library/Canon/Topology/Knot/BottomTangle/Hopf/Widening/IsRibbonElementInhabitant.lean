import Canon.Topology.Knot.BottomTangle.Hopf


noncomputable section

namespace RibbonElementInhabitant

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

theorem completedMul_of (x y : PowerSeries ℚ ⊗[PowerSeries ℚ] PowerSeries ℚ) :
    completedMul (k := ℚ) _ (AdicCompletion.of 𝔥ℚ _ x) (AdicCompletion.of 𝔥ℚ _ y) =
      AdicCompletion.of 𝔥ℚ _ (x * y) := by
  simp only [completedMul, TensorProduct.curry_apply, LinearMap.comp_apply, tensor_of, map_of,
    LinearMap.mul'_apply]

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

theorem not_isRibbonElement_neg_one : ¬ trivialHopf.IsRibbonElement oneR (-1) := by
  intro hr
  have h := congrArg (PowerSeries.constantCoeff (R := ℚ)) hr.counit_eq
  simp at h
  norm_num at h

def negR : PowerSeries ℚ ⊗̂[ℚ] PowerSeries ℚ := AdicCompletion.of 𝔥ℚ _ (1 ⊗ₜ (-1))

theorem drinfeldElement_negR : trivialHopf.drinfeldElement negR = -1 := by
  have h := AdicCompletion.isAdicComplete (M := PowerSeries ℚ)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  simp only [TopologicalHopfAlgebra.drinfeldElement, negR, map_of, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, tensorMap_of, LinearMap.comp_apply, tensor_of,
    TopologicalHopfAlgebra.mul, LinearMap.mul'_apply]
  change (AdicCompletion.ofLinearEquiv 𝔥ℚ (PowerSeries ℚ)).symm
    (AdicCompletion.of 𝔥ℚ _ (LinearMap.id (R := PowerSeries ℚ) (-1 : PowerSeries ℚ) * 1)) = -1
  rw [AdicCompletion.ofLinearEquiv_symm_of]
  simp

theorem isRibbonElement_one_negR : trivialHopf.IsRibbonElement negR 1 where
  central := fun x => by simp
  sq_eq := by
    rw [drinfeldElement_negR]
    change (1 : PowerSeries ℚ) * 1 = -1 * LinearMap.id (R := PowerSeries ℚ) (-1)
    simp
  antipode_eq := rfl
  counit_eq := by
    change (AlgHom.id (PowerSeries ℚ) (PowerSeries ℚ)) 1 = 1
    exact map_one _
  comul_eq := by
    change completedMul (k := ℚ) _ (comul 1) (completedMul (k := ℚ) _
      (CompletedTensorProduct.map (k := ℚ) (TensorProduct.comm _ _ _).toLinearMap negR) negR) = _
    simp only [negR, comul_apply, map_of, LinearEquiv.coe_coe, Units.val_one]
    rw [TensorProduct.comm_tmul]
    simp only [completedMul_of, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [one_mul, one_mul, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

theorem negR_ne_oneR : negR ≠ oneR := by
  intro h
  have hc := AdicCompletion.isAdicComplete (M := PowerSeries ℚ)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  have h2 := congrArg (fun z => (AdicCompletion.ofLinearEquiv 𝔥ℚ (PowerSeries ℚ)).symm
    (CompletedTensorProduct.map (k := ℚ) (LinearMap.mul' (PowerSeries ℚ) (PowerSeries ℚ)) z)) h
  simp only [negR, oneR, map_of, LinearMap.mul'_apply, AdicCompletion.ofLinearEquiv_symm_of]
    at h2
  have h3 := congrArg (PowerSeries.constantCoeff (R := ℚ)) h2
  simp at h3
  norm_num at h3


end RibbonElementInhabitant

end
