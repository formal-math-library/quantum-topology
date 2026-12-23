import Canon.Lemmas.Analysis.CStarAlgebra.StateSlice
import Canon.Lemmas.QuantumGroup.FinitePoints
import Canon.QuantumGroup.Woronowicz
import Canon.StandardForms.CompactQuantumGroup.Slice

/-!
# Tests of slice maps

States have slice maps, a functional has at most one pair, the order of the legs matters, and the
invariance of a Haar state is that of its slice maps.
-/

noncomputable section

open scoped CStarAlgebra
open CStarMinTensor CStarAlgebra

universe u

namespace StandardForms.CompactQuantumGroupSliceSanity

open StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A]

/-- Example: every continuous state has slice maps. -/
theorem isSlicePair_state {φ : StrongDual ℂ A} (hφ : IsState φ.toLinearMap) :
    IsSlicePair φ.toLinearMap (rightSlice φ) (leftSlice φ) :=
  ⟨rightSlice_tmul hφ, leftSlice_tmul hφ⟩

/-- A functional has at most one pair of slice maps. -/
theorem isSlicePair_unique {φ : A →ₗ[ℂ] ℂ} {L R L' R' : CStarMinTensor A A →L[ℂ] A}
    (h : IsSlicePair φ L R) (h' : IsSlicePair φ L' R') : L = L' ∧ R = R' :=
  ⟨clm_ext fun a b => (h.applyRight a b).trans (h'.applyRight a b).symm,
    clm_ext fun a b => (h.applyLeft a b).trans (h'.applyLeft a b).symm⟩

/-- A Haar state is a state invariant under the comultiplication for its slice maps. -/
theorem isHaarState_iff (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (h : A →ₗ[ℂ] ℂ) :
    CompactMatrixQuantumGroup.IsHaarState Δ h ↔
      IsState h ∧ ∃ L R, IsSlicePair h L R ∧ ∀ a, L (Δ a) = h a • 1 ∧ R (Δ a) = h a • 1 :=
  ⟨fun ⟨hs, L, R, hL, hR, hi⟩ => ⟨hs, L, R, ⟨hL, hR⟩, hi⟩,
    fun ⟨hs, L, R, hp, hi⟩ => ⟨hs, L, R, hp.applyRight, hp.applyLeft, hi⟩⟩

/-- On `ℂ ⊗ ℂ` both slice maps of the identity send `a ⊗ b` to `a b`. -/
theorem exists_isSlicePair_complex :
    ∃ L R : CStarMinTensor ℂ ℂ →L[ℂ] ℂ, IsSlicePair LinearMap.id L R ∧
      L (tmul 2 3) = 6 ∧ R (tmul 2 3) = 6 := by
  have hid : IsState (ContinuousLinearMap.id ℂ ℂ).toLinearMap :=
    .of_norm_le ContinuousLinearMap.norm_id_le rfl
  refine ⟨_, _, isSlicePair_state hid, ?_, ?_⟩
  · rw [rightSlice_tmul hid]; norm_num
  · rw [leftSlice_tmul hid]; norm_num

/-- Evaluation at the first of two points. -/
def firstPoint : StrongDual ℂ (Fin 2 → ℂ) := ContinuousLinearMap.proj 0

/-- The evaluation is a state. -/
theorem isState_firstPoint : IsState firstPoint.toLinearMap :=
  .of_norm_le (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; exact norm_le_pi_norm f 0) rfl

/-- For evaluation at the first of two points the map `id ⊗ φ` kills `e₀ ⊗ e₁` and `φ ⊗ id` sends
it to `e₁`, whichever pair of slice maps is taken. -/
theorem isSlicePair_firstPoint_values {L R : CStarMinTensor _ _ →L[ℂ] Fin 2 → ℂ}
    (h : IsSlicePair firstPoint.toLinearMap L R) :
    L (tmul (FinitePoints.e 0) (FinitePoints.e 1)) = 0 ∧
      R (tmul (FinitePoints.e 0) (FinitePoints.e 1)) = FinitePoints.e 1 := by
  rw [h.applyRight, h.applyLeft]
  simp [firstPoint, FinitePoints.e]

/-- Non-example: with the legs exchanged the pair of an evaluation is no slice pair. -/
theorem not_isSlicePair_swap :
    ¬IsSlicePair firstPoint.toLinearMap (leftSlice firstPoint) (rightSlice firstPoint) :=
  fun h => by
  have h' := h.applyRight (FinitePoints.e 0) (FinitePoints.e 1)
  rw [leftSlice_tmul isState_firstPoint] at h'
  have h1 := congrFun h' 1
  simp [firstPoint, FinitePoints.e] at h1

/-- Non-example: the zero map is not `id ⊗ φ` for a state, whatever stands on the other side. -/
theorem not_isSlicePair_zero_first :
    ¬IsSlicePair firstPoint.toLinearMap (0 : CStarMinTensor _ _ →L[ℂ] Fin 2 → ℂ)
      (leftSlice firstPoint) := fun h => by
  have h' := congrFun (h.applyRight 1 1) 0
  simp [firstPoint] at h'

/-- Non-example: the zero map is not `φ ⊗ id` for a state, whatever stands on the other side. -/
theorem not_isSlicePair_zero_second :
    ¬IsSlicePair firstPoint.toLinearMap (rightSlice firstPoint)
      (0 : CStarMinTensor _ _ →L[ℂ] Fin 2 → ℂ) := fun h => by
  have h' := congrFun (h.applyLeft 1 1) 0
  simp [firstPoint] at h'

/-- For a state both slice maps give back `a` from `a` paired with the unit in the leg that the
state reads. -/
theorem isSlicePair_unit_leg {φ : A →ₗ[ℂ] ℂ} (hφ : φ 1 = 1) {L R : CStarMinTensor A A →L[ℂ] A}
    (h : IsSlicePair φ L R) (a : A) : L (tmul a 1) = a ∧ R (tmul 1 a) = a := by
  rw [h.applyRight, h.applyLeft, hφ]
  simp

end StandardForms.CompactQuantumGroupSliceSanity

end
