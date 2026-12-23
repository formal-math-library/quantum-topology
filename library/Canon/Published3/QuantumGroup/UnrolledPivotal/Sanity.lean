/-
Tests for the pivotal structure of the weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Published3.QuantumGroup.UnrolledPivotal
import Canon.QuantumGroup.UnrolledTwist
import Canon.QuantumGroup.UnrolledSimple
import Canon.ModifiedTrace
import Canon.Lemmas.QuantumGroup.UnrolledHexagon
import Canon.Lemmas.QuantumGroup.UnrolledDimension

/-!
# Tests for `Published3.UnrolledSl2.pivotalStructure`
-/

namespace Published3

namespace UnrolledSl2

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2
open scoped TensorProduct

variable {r : ℕ} [NeZero r]

/-- The element `K ^ (1 - r)` acts on a vector of weight `μ` as `q ^ ((1 - r) μ)`. -/
theorem pivotalElement_apply (V : WeightModuleB r) {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) :
    V.obj.ρ (pivotalElement r) v = CGP.qPow r ((1 - r) * μ) • v := by
  rw [pivotalElement, map_pow, WeightModuleB.Kinv_pow_apply hv, Nat.cast_sub NeZero.one_le]
  congr 2
  push_cast
  ring

/-- On a vector `v` of weight `μ` the isomorphism `V ≅ V**` is `q ^ ((1 - r) μ)` times the
canonical map. -/
theorem pivotalStructure_hom_app_apply (V : WeightModuleB r) {μ : ℂ} {v : V.obj.V}
    (hv : V.obj.ρ H v = μ • v) (φ : Module.Dual ℂ V.obj.V) :
    (show Module.Dual ℂ (Module.Dual ℂ V.obj.V) from
      ((pivotalStructure r).iso.hom.app V).hom.1 v) φ = CGP.qPow r ((1 - r) * μ) * φ v :=
  (congrArg φ (pivotalElement_apply V hv)).trans (map_smul φ _ _)

/-- The pivotal structure is that of the ribbon category of weight modules: it turns the
evaluation `V** ⊗ V* ⟶ 𝟙` into the evaluation `V ⊗ V* ⟶ 𝟙` that the braiding and the twist
define. -/
theorem pivotalStructure_whiskerRight_evaluation (V : WeightModuleB r) :
    (pivotalStructure r).iso.hom.app V ▷ (Vᘁ : WeightModuleB r) ≫
        ε_ (Vᘁ : WeightModuleB r) ((Vᘁ : WeightModuleB r)ᘁ : WeightModuleB r) =
      ModifiedTrace.twistedEvaluation (WeightModuleB.twist r) V := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext' fun v φ => ?_
  have h := WeightModuleB.twistedEvaluation_apply_of_ribbonSum V (WeightModuleB.twist r)
    (fun V v => (WeightModuleB.ribbonOperatorEquiv V).apply_symm_apply v) v φ
  rw [← map_pow] at h
  exact h.symm

/-- The quantum dimension of a weight module: the coevaluation, the pivotal isomorphism and the
evaluation of the dual give the trace of `K ^ (1 - r)`. -/
theorem quantumTraceB_pivotalStructure (V : WeightModuleB r) :
    quantumTraceB ((pivotalStructure r).iso.hom.app V) =
      LinearMap.trace ℂ V.obj.V (V.obj.ρ (pivotalElement r)) • 𝟙 (𝟙_ (WeightModuleB r)) := by
  classical
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine LinearMap.ext_ring ?_
  have h₁ : (quantumTraceB ((pivotalStructure r).iso.hom.app V)).hom.1 (1 : ℂ) =
      (ModifiedTrace.twistedEvaluation (WeightModuleB.twist r) V).hom.1
        (_root_.coevaluation ℂ V.obj.V 1) :=
    congrArg (fun f : V ⊗ (Vᘁ : WeightModuleB r) ⟶ 𝟙_ (WeightModuleB r) =>
      f.hom.1 (_root_.coevaluation ℂ V.obj.V 1)) (pivotalStructure_whiskerRight_evaluation V)
  have h₂ : LinearMap.trace ℂ V.obj.V (V.obj.ρ (pivotalElement r)) =
      ∑ i, (Module.Basis.ofVectorSpace ℂ V.obj.V).coord i
        (V.obj.ρ (pivotalElement r) (Module.Basis.ofVectorSpace ℂ V.obj.V i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofVectorSpace ℂ V.obj.V), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
  have h₃ : ∀ c : ℂ, (c • 𝟙 (𝟙_ (WeightModuleB r))).hom.1 (1 : ℂ) = c := fun c => mul_one c
  refine h₁.trans (Eq.trans ?_ (h₃ _).symm)
  rw [h₂, coevaluation_apply_one, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pivotalStructure_whiskerRight_evaluation]
  rfl

/-- The trace of `K ^ (1 - r)` on a highest weight module: the sum of its eigenvalues. -/
theorem trace_pivotalElement {n : ℕ} {lam : ℂ} (h : hwCoeff r lam n = 0) (hn : n ≤ r) :
    LinearMap.trace ℂ (Fin n → ℂ) ((highestWeightRep r n lam h).ρ (pivotalElement r)) =
      ∑ j : Fin n, CGP.qPow r ((1 - r) * (lam - 2 * (j : ℕ))) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ := pivotalElement_apply
    (⟨highestWeightRep r n lam h, isWeightModule_highestWeightRep h hn⟩ : WeightModuleB r)
    (highestWeightRep_H_single h j)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  refine (congrFun h₁ j).trans ?_
  simp

/-- For `r ≥ 2` the quantum dimension of every module `V_α` is zero. -/
theorem quantumTraceB_typicalModule (hr : 2 ≤ r) (α : ℂ) :
    quantumTraceB ((pivotalStructure r).iso.hom.app (typicalModule r α)) = 0 := by
  have h := trace_pivotalElement (r := r) (hwCoeff_cast_self r (α + r - 1)) le_rfl
  have h₀ : ∑ j : Fin r, CGP.qPow r ((1 - r) * (α + r - 1 - 2 * (j : ℕ))) = 0 := by
    rw [← WeightModuleB.sum_qPow_neg_mul_pred_eq_zero hr α]
    refine Finset.sum_congr rfl fun j _ => CGP.QPow.congr r ?_
    rw [Nat.cast_sub NeZero.one_le]
    push_cast
    ring
  rw [quantumTraceB_pivotalStructure]
  exact (congrArg (· • 𝟙 (𝟙_ (WeightModuleB r))) (h.trans h₀)).trans (zero_smul ℂ _)

/-- For `r ≥ 2` the quantum dimension of the two-dimensional simple module `S_1` is
`-(q + q⁻¹)`. -/
theorem quantumTraceB_standardModule_one (hr : 1 < r) :
    quantumTraceB ((pivotalStructure r).iso.hom.app (standardModule r ⟨1, hr⟩)) =
      (-((rootQ r : ℂ) + (rootQ r : ℂ)⁻¹)) • 𝟙 (𝟙_ (WeightModuleB r)) := by
  have h := trace_pivotalElement (r := r) (hwCoeff_natCast_succ r 1) hr
  have h₀ : ∑ j : Fin 2, CGP.qPow r ((1 - r) * ((1 : ℕ) - 2 * (j : ℕ))) =
      -((rootQ r : ℂ) + (rootQ r : ℂ)⁻¹) := by
    have h₁ : CGP.qPow r (1 - r) = -CGP.qPow r 1 := by
      rw [← neg_neg (CGP.qPow r (1 - r)), ← CGP.qPow_add_cast_self _ (NeZero.ne r),
        sub_add_cancel]
    have h₂ : CGP.qPow r (-(1 - r)) = -(CGP.qPow r 1)⁻¹ := by
      rw [CGP.qPow_neg_eq_inv, h₁, inv_neg]
    have h₃ : (1 - (r : ℂ)) * ((1 : ℕ) - 2 * ((0 : Fin 2) : ℕ)) = 1 - r := by simp
    have h₄ : (1 - (r : ℂ)) * ((1 : ℕ) - 2 * ((1 : Fin 2) : ℕ)) = -(1 - r) := by
      simp
      ring
    rw [Fin.sum_univ_two, h₃, h₄, h₁, h₂, val_rootQ, neg_add]
  rw [quantumTraceB_pivotalStructure]
  exact congrArg (· • 𝟙 (𝟙_ (WeightModuleB r))) (h.trans h₀)

/-- At `r = 3` the element `K ^ (1 - r) = K⁻²` acts as the identity on the one-dimensional module
of weight `3`, on which `K` acts as `-1`. -/
theorem pivotalStructure_oneDimModule_three :
    (show Module.Dual ℂ (Module.Dual ℂ (Fin 1 → ℂ)) from
      ((pivotalStructure 3).iso.hom.app (oneDimModule 3 1)).hom.1 (Pi.single 0 1))
        (LinearMap.proj 0) = 1 := by
  have h := pivotalStructure_hom_app_apply (r := 3) (oneDimModule 3 1)
    (highestWeightRep_H_single _ 0) (LinearMap.proj 0)
  refine h.trans ?_
  have h₁ : (1 - ((3 : ℕ) : ℂ)) * (((1 : ℤ) : ℂ) * (3 : ℕ) - 2 * ((0 : Fin 1) : ℕ)) =
      2 * (3 : ℕ) * ((-1 : ℤ) : ℂ) := by norm_num
  rw [h₁, (WeightModuleB.qPow_eq_one_iff (by norm_num) _).2 ⟨-1, rfl⟩]
  simp

end UnrolledSl2

end Published3
