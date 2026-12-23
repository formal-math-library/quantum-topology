import Canon.TangleGeneral.Higher.Proofs.Members.MovingMarks
import Canon.TangleGeneral.Higher.Proofs.Meets.TopSignValue
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopMarks

/-!
# The signs of the models at the top axis

At a new point of a member with a moving mark the determinant of the covectors on the start of
the turn has the sign of that on the frame with which the member was built, as both frames end at
the same coordinates.  The top covectors of a frame through the axes of the rows have on it the
sign of their chirality.

## Main results

* `TangleGeneral.Higher.CapFrames.det_change_pos`: changes to the lift keep the orientation.
* `TangleGeneral.Higher.CapFrames.covectorDet_plane_mul_pos_iff`: frames of one turn give one sign.
* `TangleGeneral.Higher.chirality_mul_det_topCovectors_pos`: the sign of the top covectors.
* `TangleGeneral.Higher.Member.signedTurnValue_movingValue_snd`: the value at a member.
-/

open CategoryTheory Opposite HigherBord HigherTangle HigherCat Matrix
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap ofTang)
open TangleGeneral.Generation (chirality)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **Changes of basis to the lift keep the orientation**, as at the end they are the identity. -/
theorem CapFrames.det_change_pos (f : CapFrames k n) (t : unitInterval) :
    0 < LinearMap.det (f.change t).toLinearMap := by
  have hne : ∀ u, LinearMap.det (f.change u).toLinearMap ≠ 0 := fun u h ↦
    (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
      (LinearMap.ker_eq_bot.2 (f.injective_change u))
  have hf : Continuous fun u : unitInterval ↦ f.change u :=
    Continuous.comp (g := fun q : CapFrames k n × unitInterval ↦ q.1.change q.2)
      (f := fun u : unitInterval ↦ (f, u)) CapFrames.continuous_change (Continuous.prodMk_right f)
  have hc : Continuous fun u : unitInterval ↦ (f.change u).det :=
    Continuous.comp (g := fun C : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) ↦ C.det)
      ContinuousLinearMap.continuous_det hf
  have h1 : LinearMap.det (f.change 1).toLinearMap = 1 := by
    rw [show (f.change 1).toLinearMap = LinearMap.id from LinearMap.ext fun v ↦ f.change_one v,
      LinearMap.det_id]
  refine (hne t).lt_or_gt.resolve_left fun hlt ↦ ?_
  have h0 : (0 : ℝ) ≤ LinearMap.det (f.change 1).toLinearMap := le_of_le_of_eq zero_le_one h1.symm
  obtain ⟨u, hu⟩ := (intermediate_value_univ t 1 hc) ⟨hlt.le, h0⟩
  exact hne u hu

/-- **Frames of one turn give one sign.** -/
theorem CapFrames.covectorDet_plane_mul_pos_iff (w : Mark k n) (f : CapFrames k n) (c : ℝ) :
    0 < c * covectorDet (w, CapFrames.plane f) ↔
      0 < c * (Matrix.of fun a i ↦ w.1 a ⬝ᵥ f.1 0 (Pi.single i 1)).det := by
  have e : (Matrix.of fun a i ↦ w.1 a ⬝ᵥ f.1 0 (Pi.single i 1)) =
      startCovectors w (CapFrames.plane f) * LinearMap.toMatrix' (f.change 0).toLinearMap := by
    ext a i
    rw [Matrix.of_apply, ← f.lift_change]
    simp only [Matrix.mul_apply, startCovectors, Matrix.of_apply, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe]
    conv_lhs => rw [pi_eq_sum_univ' (f.change 0 (Pi.single i 1))]
    simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [e, Matrix.det_mul, LinearMap.det_toMatrix', ← mul_assoc,
    mul_pos_iff_of_pos_right (f.det_change_pos 0)]
  rfl

/-- **On its frame the determinant of the top covectors has their sign.** -/
theorem chirality_mul_det_topCovectors_pos {b : Bool}
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hD : Function.Injective D)
    (hax : HasRowAxes (Fin.last (n + 1)) D) {v : Mark k (n + 1)} (hv : v.1 = topCovectors b D) :
    0 < chirality b *
      (Matrix.of fun a i ↦ v.1 a ⬝ᵥ (horizontalIncl k (n + 1)).comp D (Pi.single i 1)).det := by
  have e : ∀ (x : Fin (k + (n + 1)) → ℝ) r, horizontalIncl k (n + 1) x r.castSucc = x r :=
    fun x r ↦ by simp [horizontalIncl]
  let c : Fin (n + 2) → ℝ := fun i ↦
    chirality b * lineScale D * ∑ r, lineVector D r * D (Pi.single i 1) r
  have hM : (Matrix.of fun a i ↦ v.1 a ⬝ᵥ (horizontalIncl k (n + 1)).comp D (Pi.single i 1)) =
      Matrix.of (Matrix.vecCons c (rowMatrix D)) := by
    ext a i
    rw [Matrix.of_apply, hv]
    cases a using Fin.cases with
    | zero =>
      rw [topCovectors, if_pos rfl]
      show ∑ r : Fin (k + (n + 1) + 1), _ * _ = c i
      rw [Fin.sum_univ_castSucc]
      simp only [horizontalIncl_last, zero_mul, add_zero, ContinuousLinearMap.comp_apply, e,
        Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, c]
    | succ a =>
      rw [topCovectors, if_neg (Fin.succ_ne_zero a)]
      refine ((readsRows_rowCovectors (Fin.last (n + 1)) v.2.1 v.2.2) a.succ (Fin.le_last _)
        ⟨k + a, by omega⟩ (by simp; omega) (D (Pi.single i 1))).trans ?_
      exact (readRows_apply (hasRow_last_succ a) _ ⟨k + a, by omega⟩ (by simp; omega)).symm
  obtain ⟨A, hrow, -⟩ := exists_basis_of_hasRowAxes hD hax
  obtain ⟨t, ht, hk⟩ := exists_rowCofactors_eq_smul hrow
  have hne : lineVector D ≠ 0 := fun h ↦ by
    have h' : rowCofactors D = 0 := hD (h.trans (map_zero D).symm)
    rw [hk, smul_eq_zero, or_iff_right ht] at h'
    simpa using A.injective (h'.trans (map_zero A).symm)
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
  have hpos : 0 < ∑ r, lineVector D r ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_ne_zero hr⟩
  have hdet : (Matrix.of (Matrix.vecCons c (rowMatrix D))).det =
      chirality b * lineScale D * ∑ r, lineVector D r ^ 2 := by
    rw [← sum_mul_rowCofactors]
    simp only [c, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_))
    rw [sq, ← Finset.mul_sum]
    refine congrArg _ ?_
    conv_rhs => rw [lineVector, pi_eq_sum_univ' (rowCofactors D)]
    simp [mul_comm]
  rw [hM, hdet, ← mul_assoc, ← mul_assoc,
    show chirality b * chirality b = 1 by cases b <;> simp [chirality], one_mul]
  refine mul_pos (div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hpos)) hpos

/-- At a new point of a member with a moving mark the determinant is that on the start of the
turn of its frames. -/
theorem Member.signedTurnValue_movingValue_snd {G₀ : MarkCondition k (n + 1) (Mark k n)}
    {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (M : Member k n L.unop.len) {J : ∀ i, IntSimplex (K.unop i).len L.unop.len}
    (hI : M.sheet.IsPlaced J) (g : C(ExtSimplex L.unop.len, Mark k n))
    (x : (newMarking (baseMap 0 k (n + 1)) G₀).Point
      (movingValue g (((ofTang 0 k (n + 1)).app K).app L (M.sheet.tangle hI)))) :
    ((signedTurnValue G₀).value _ x).2 =
      covectorDet (g x.1.2, CapFrames.plane (M.turnFrames x.1.2)) :=
  congrArg (fun γ ↦ covectorDet (g x.1.2, γ))
    ((Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)).trans
      (M.capTurnAt_sheet hI (horizontalPointOf (M.sheet.tangle hI) x.1.1 x.1.2 x.2.1)))

end TangleGeneral.Higher
