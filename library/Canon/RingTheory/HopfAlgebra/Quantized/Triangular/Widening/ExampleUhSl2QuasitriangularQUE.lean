import Canon.RingTheory.HopfAlgebra.Quantized.Triangular
import Canon.Models.QuantumSl2H.Separation
import Mathlib.Algebra.Algebra.Hom.Rat

noncomputable section

namespace UhSl2QUEExample

open TensorProduct PowerSeries CompletedTensorProduct UniversalEnvelopingAlgebra
open UhSl2 UhSl2.FirstOrder

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

theorem X_smul_UU (b : UU) : (X : ℚ⟦X⟧) • b = X * b := by
  rw [Algebra.smul_def]
  change PowerSeries.map (algebraMap ℚ U) X * b = _
  rw [map_X]

theorem eq_C_add_X_smul (a : UU) : ∃ b : UU, a = C (constantCoeff a) + (X : ℚ⟦X⟧) • b := by
  obtain ⟨b, hb⟩ := X_dvd_iff.mpr (show constantCoeff (a - C (constantCoeff a)) = 0 by simp)
  exact ⟨b, by rw [X_smul_UU, ← hb, add_sub_cancel]⟩

theorem c0_comul_C (u : U) : c0 (UhSl2.hopf.comul (C u)) = Coalgebra.comul (R := ℚ) u := by
  have key : (constantCoeff.comp (HopfAux.comulU : U →ₐ[ℚ] UU2).toRingHom).toRatAlgHom =
      UniversalEnvelopingAlgebra.comulAlgHom ℚ L := by
    refine UniversalEnvelopingAlgebra.hom_ext ℚ (LieHom.ext fun x => ?_)
    have h := eval_one_eq_iff.mp (UhSl2.comul_classical x)
    rw [map_add, c0_add, c0_of, c0_of] at h
    change coeff 0 (tensorEquiv (comul (C (ι ℚ x)))) = _ at h
    rw [HopfAux.tensorEquiv_comul, liftU2_C] at h
    simp only [coeff_zero_C, coeff_zero_one] at h
    change constantCoeff (HopfAux.comulU (ι ℚ x)) =
      UniversalEnvelopingAlgebra.comulAlgHom ℚ L (ι ℚ x)
    rw [← coeff_zero_eq_constantCoeff_apply, h, UniversalEnvelopingAlgebra.comulAlgHom,
      lift_ι_apply]
    rfl
  change coeff 0 (tensorEquiv (comul (C u))) = _
  rw [HopfAux.tensorEquiv_comul, liftU2_C, coeff_zero_eq_constantCoeff_apply]
  exact DFunLike.congr_fun key u

theorem constantCoeff_counit_C (u : U) :
    constantCoeff (UhSl2.hopf.counit (C u)) = Coalgebra.counit (R := ℚ) u := by
  have key : (constantCoeff.comp (HopfAux.counitU : U →ₐ[ℚ] ℚ⟦X⟧).toRingHom).toRatAlgHom =
      UniversalEnvelopingAlgebra.counitAlgHom ℚ L := by
    refine UniversalEnvelopingAlgebra.hom_ext ℚ (LieHom.ext fun x => ?_)
    change constantCoeff (HopfAux.counitU (ι ℚ x)) =
      UniversalEnvelopingAlgebra.counitAlgHom ℚ L (ι ℚ x)
    rw [UniversalEnvelopingAlgebra.counitAlgHom, lift_ι_apply, HopfAux.counitU,
      HopfAux.Triple.toAlg_ι]
    simp [HopfAux.Triple.lin]
  change constantCoeff (counit (C u)) = _
  rw [counit, liftUQ_C]
  exact DFunLike.congr_fun key u

theorem c0_list (l : List (U × U)) :
    c0 (ιc _ (l.map fun p => C p.1 ⊗ₜ[ℚ⟦X⟧] (C p.2 : UU)).sum) =
      (l.map fun p => p.1 ⊗ₜ[ℚ] p.2).sum := by
  induction l with
  | nil => simp [c0]
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, map_add, c0_add, ih, c0_of, coeff_zero_C, coeff_zero_C,
      List.map_cons, List.sum_cons]

theorem isQuantizationOf_sl2 : UhSl2.hopf.IsQuantizationOf L := by
  refine ⟨constantCoeff, fun x => ⟨C x, constantCoeff_C x⟩, fun a => ⟨fun h => ?_, ?_⟩,
    fun c a => ?_, fun a => ?_, fun a => ?_⟩
  · obtain ⟨b', hb⟩ := X_dvd_iff.mpr h
    exact ⟨b', by rw [X_smul_UU, hb]⟩
  · rintro ⟨b', rfl⟩
    rw [X_smul_UU, map_mul, constantCoeff_X, zero_mul]
  · simp only [map_mul, ← coeff_zero_eq_constantCoeff_apply, Algebra.smul_def]
    change coeff 0 (PowerSeries.map (algebraMap ℚ _) c) * _ = _
    rw [coeff_map]
  · obtain ⟨b, hb⟩ := eq_C_add_X_smul a
    conv_rhs => rw [hb]
    rw [map_add, map_smul, map_add, smul_eq_mul, map_mul, constantCoeff_X, zero_mul, add_zero,
      constantCoeff_counit_C]
  · obtain ⟨b, hb⟩ := eq_C_add_X_smul a
    have hl : ∃ l : List (U × U), Coalgebra.comul (R := ℚ) (constantCoeff a) =
        (l.map fun p => p.1 ⊗ₜ[ℚ] p.2).sum := by
      induction Coalgebra.comul (R := ℚ) (constantCoeff a) using TensorProduct.induction_on with
      | zero => exact ⟨[], rfl⟩
      | tmul x y => exact ⟨[(x, y)], by simp⟩
      | add v w hv hw =>
        obtain ⟨l, rfl⟩ := hv
        obtain ⟨l', rfl⟩ := hw
        exact ⟨l ++ l', by simp⟩
    obtain ⟨l, hl⟩ := hl
    refine ⟨l.map fun p => (C p.1, C p.2), ?_, ?_⟩
    · refine (eval_one_eq_iff.mpr ?_).trans (AdicCompletion.eval_of _ _ _ _)
      simp only [List.map_map, Function.comp_def]
      rw [c0_list, ← hl]
      conv_lhs => rw [hb]
      rw [map_add, map_smul, c0_add, c0_smul, constantCoeff_X, zero_smul, add_zero, c0_comul_C]
    · simp only [List.map_map, Function.comp_def, constantCoeff_C, hl]

theorem rMat_sub_one_mem :
    UhSl2.rMat - ιc _ 1 ∈ (𝔥 • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗̂[ℚ] UU)) := by
  have h : c0 UhSl2.rMat = c0 (ιc _ r1) := (eval_eq_iff_coeff.mp eval_two_rMat) 0 (by norm_num)
  have h0 : c0 (UhSl2.rMat - ιc _ 1) = 0 := by
    rw [c0_sub, h, r1, map_add, map_smul, c0_add, c0_smul, constantCoeff_X, zero_smul, add_zero,
      sub_self]
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr (show constantCoeff (tensorEquiv (UhSl2.rMat - ιc _ 1)) = 0 by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact h0)
  have e : UhSl2.rMat - ιc _ 1 = (X : ℚ⟦X⟧) • tensorEquiv.symm q := by
    apply tensorEquiv.injective
    rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, hq, Algebra.smul_def]
    change _ = PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) X * q
    rw [map_X]
  rw [e]
  exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top

theorem rMat_ne_one : UhSl2.rMat ≠ ιc _ 1 := fun h => UhSl2.separation.2 (by
  rw [rr, h, map_comm_of, Completed.completedMul_of, Algebra.TensorProduct.one_def,
    TensorProduct.comm_tmul, ← Algebra.TensorProduct.one_def, mul_one])

theorem tensorEquiv_one : tensorEquiv (ιc _ (1 : UU ⊗[ℚ⟦X⟧] UU)) = 1 := by
  rw [Algebra.TensorProduct.one_def, tensorEquiv_of, ← map_one (C (R := U)), Completed.conv_C,
    ← Algebra.TensorProduct.one_def, map_one]

end UhSl2QUEExample
