import Canon.TangleGeneral.Higher.Proofs.Classes.Slope

/-!
# The class of the births of finitely many slope classes

The data of the step of the pairs of indices `j` and `j + 1` for finitely many matrices are those
allowed at its end which have the slope of each matrix.  They form an open class which lies in
each of the slope classes and does not see positive factors of the height.

## Main definitions

* `TangleGeneral.Higher.IsPairClass g j`: the class of finitely many matrices.

## Main results

* `TangleGeneral.Higher.isOpenCondition_isPairClass`: openness.
* `TangleGeneral.Higher.IsPairClass.of_smul`: positive factors of the height.
-/

open Matrix Set Filter CobordismGeneral
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {ι : Type*}

/-- The data of the pairs of indices `j` and `j + 1` with the slopes of all the matrices. -/
def IsPairClass (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ)
    (J : CriticalData (n + 1) (FramedLabel (k + n) n)) : Prop :=
  (slopeData 1 J).IsAllowed (j + 1) ∧ ∀ a, HasSlope (j + 1) (slopeData (g a) J)

variable {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {J J' : CriticalData (n + 1) (FramedLabel (k + n) n)}

/-- The data of the class are allowed with the slopes of every matrix. -/
theorem IsPairClass.isAllowed (h : IsPairClass g j J)
    (g' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) : (slopeData g' J).IsAllowed (j + 1) :=
  CriticalData.IsAllowed.congr (J := slopeData 1 J) rfl rfl (fun _ _ ↦ rfl) h.1

/-- The class lies in each of the slope classes. -/
theorem IsPairClass.isSlopeStep (h : IsPairClass g j J) (a : ι) : IsSlopeStep (g a) (j + 1) J :=
  Or.inr ⟨h.isAllowed _, h.2 a⟩

/-- **The class is an open condition.** -/
theorem isOpenCondition_isPairClass [Finite ι] (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (j : ℕ) : IsOpenCondition (IsPairClass g j) := by
  let sj : Matrix (Fin (k + n)) (Fin (k + n)) ℝ →
      SymmetricJet (n + 1) (FramedLabel (k + n) n) → SymmetricJet (n + 1) :=
    fun g z ↦ ⟨slopeJet g z.1, z.2⟩
  have hsj : ∀ g, Continuous (sj g) := fun g ↦
    (continuous_slopeJet continuous_const continuous_subtype_val).subtype_mk _
  refine ⟨?_, fun z z' hs h₁ h₂ hc h ↦ ?_⟩
  · refine ((Generation.isOpenCondition_isAllowed (j + 1)).isOpen.preimage (hsj 1)).inter ?_
    show IsOpen {z : SymmetricJet (n + 1) (FramedLabel (k + n) n) |
      ∀ a, HasSlope (j + 1) (slopeData (g a) (ofJet z.1))}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a ↦
      (isOpen_setOf_hasSlope (j + 1)).preimage (continuous_subtype_val.comp (hsj (g a)))
  · have key : ∀ (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) {Q : CriticalData (n + 1) → Prop},
        IsKernelDetermined Q → Q (slopeData g (ofJet z)) → Q (slopeData g (ofJet z')) :=
      fun g _ hQ ↦ hQ (slopeJet g z) (slopeJet g z') hs h₁ (by simp only [slopeJet, h₂]) hc
    exact ⟨key 1 (Generation.isOpenCondition_isAllowed _).isKernelDetermined h.1, fun a ↦
      ⟨key _ (Generation.isKernelDetermined_isMorseSlope _) (h.2 a).1,
        fun i hi ↦ key _ (CriticalData.isKernelDetermined_isFoldSlope i) ((h.2 a).2 i hi)⟩⟩

/-- **The class does not see positive factors** of the height. -/
theorem IsPairClass.of_smul {c : ℝ} (hc : 0 < c)
    (hH : ∀ u v, J'.hessian u v = c * J.hessian u v) (hC : ∀ u, J'.cubic u = c * J.cubic u)
    (hl : J'.label = J.label) (h : IsPairClass g j J) : IsPairClass g j J' := by
  have hl' : ∀ g', (slopeData g' J').label = (slopeData g' J).label := fun _ ↦
    congrArg Prod.fst hl
  refine ⟨(CriticalData.isInFiltration_succ _).1 (isScaleInvariant_isInFiltration (j + 2)
    (slopeData 1 J) (slopeData 1 J') c hc hH hC (hl' 1)
      ((CriticalData.isInFiltration_succ _).2 h.1)), fun a ↦ ?_⟩
  have hS : ∀ u, (slopeData (g a) J').slope u = (slopeData (g a) J).slope u := fun u ↦ by
    simp only [slopeData, hl]
  obtain ⟨hm, hb⟩ := h.2 a
  refine ⟨fun hj P hP u hu hneg ↦ ?_, fun i hi hle hn P hP ↦ ?_⟩
  · refine (hm hj P (CriticalData.isNegativeProjection_of_smul_hessian (J := slopeData (g a) J)
      (J' := slopeData (g a) J') hc hH hP) u hu ?_).trans_eq ?_
    · exact nonpos_of_mul_nonpos_right (hH u u ▸ hneg : c * J.hessian u u ≤ 0) hc
    · simp only [CriticalData.morsePairing, hS, hl']
  · obtain ⟨hb₁, hb₂⟩ := hb i hi hle hn P (CriticalData.isNegativeProjection_of_smul_hessian
      (J := slopeData (g a) J) (J' := slopeData (g a) J') hc hH hP)
    refine ⟨fun u hu hneg ht ↦ (hb₁ u hu ?_ ?_).trans_eq ?_, fun v hv h₁ hker ↦ ?_⟩
    · exact nonpos_of_mul_nonpos_right (hH u u ▸ hneg : c * J.hessian u u ≤ 0) hc
    · simpa only [CriticalData.IsTimed, hl'] using ht
    · simp only [CriticalData.morsePairing, hS, hl']
    · have hker' : ∀ w, J.hessian v w = 0 := fun w ↦
        (mul_eq_zero.1 ((hH v w).symm.trans (hker w))).resolve_left hc.ne'
      rw [hS, show (slopeData (g a) J').cubic v = c * (slopeData (g a) J).cubic v from hC v,
        mul_left_comm]
      exact mul_pos hc (hb₂ v hv h₁ hker')

end TangleGeneral.Higher
