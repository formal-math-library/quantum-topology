import Canon.TangleGeneral.Higher.Proofs.Meets.MeetMark
import Canon.TangleGeneral.Higher.Proofs.Meets.OldBirths
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMemberReading

/-!
# The signs of the moved marks at the top axis

At the top axis every coordinate off the rows is without a row, so a map to squeeze shears the
coordinate of the axis by multiples of the other coordinates of rows.  The mark of a moved member
reads on moved vectors the sheared covectors on the vectors: its axis covector gets multiples of
the other covectors of the rows, so the determinant does not change, and with top covectors its
sign is their chirality.

## Main results

* `TangleGeneral.Higher.axisShift_top_eq`: the sheared coordinate of the axis at the top.
* `TangleGeneral.Higher.chirality_mul_det_squeezeMark_pos`: **moving keeps the sign.**
* `TangleGeneral.Higher.chirality_mul_covectorDets_movedPairFamily_pos`: **the sign of the moved
  configurations.**
-/

open CategoryTheory Opposite Matrix HigherBord HigherTangle
open HigherCat (extSimplexTop)
open TangleGeneral.Generation (chirality)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {δ : ℝ}

/-- The coefficient of a row in the sheared coordinate of the axis at the top. -/
def topShiftCoeff (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Fin (n + 2) → ℝ :=
  Fin.cases 0 fun a ↦ axisShift A (Pi.single (Fin.natAdd k a) 1) (Fin.last (k + n))

/-- **At the top axis the shear reads the coordinate of the axis and those of the other rows.** -/
theorem axisShift_top_eq (h : IsRowPositive (Fin.last (n + 1)) A δ)
    (y : Fin (k + (n + 1)) → ℝ) :
    axisShift A y (Fin.last (k + n)) =
      ∑ a, topShiftCoeff A a * readRows (Fin.last (n + 1)) y a := by
  have hoff : ∀ i : Fin k,
      axisShift A (Pi.single (Fin.castAdd (n + 1) i) 1) (Fin.last (k + n)) = 0 := fun i ↦ by
    have hne : ∀ r, IsRow (Fin.last (n + 1)) r →
        (Pi.single (Fin.castAdd (n + 1) i) 1 : Fin (k + (n + 1)) → ℝ) r = 0 := fun r hr ↦
      Pi.single_eq_of_ne (fun e ↦ by
        have := hr.1
        have := congrArg Fin.val e
        have := i.isLt
        simp at *
        omega) _
    simp [axisShift, h.apply_of_rows _ hne, hne _ (isRow_last _)]
  have hread : ∀ a : Fin (n + 1),
      readRows (Fin.last (n + 1)) y a.succ = y (Fin.natAdd k a) := fun a ↦
    readRows_apply (hasRow_last_succ a) _ _ (by simp; omega)
  conv_lhs => rw [pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (fun i _ ↦ by rw [hoff i, mul_zero]), zero_add,
    Fin.sum_univ_succ (f := fun a ↦ topShiftCoeff A a * readRows (Fin.last (n + 1)) y a)]
  simp [topShiftCoeff, hread, mul_comm]

/-- The coefficient of the axis itself is one. -/
theorem topShiftCoeff_last (h : IsRowPositive (Fin.last (n + 1)) A δ) :
    topShiftCoeff A (Fin.last (n + 1)) = 1 := by
  rw [← Fin.succ_last, topShiftCoeff, Fin.cases_succ]
  have e := apply_axisShift_last h.axisEntry_pos.ne'
    (A := A) (Pi.single (Fin.last (k + n)) 1)
  rw [show (Fin.natAdd k (Fin.last n) : Fin (k + (n + 1))) = Fin.last (k + n) from rfl]
  set U := axisShift A with hU
  have e₁ : U (Pi.single (Fin.last (k + n)) 1) =
      (U (Pi.single (Fin.last (k + n)) 1) (Fin.last (k + n))) •
        Pi.single (Fin.last (k + n)) 1 := by
    funext r
    by_cases hr : r = Fin.last (k + n)
    · subst hr; simp
    · rw [hU, axisShift_apply_of_ne _ hr]; simp [hr]
  rw [e₁, map_smul, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at e
  exact mul_right_cancel₀ h.axisEntry_pos.ne' (e.trans (mul_comm _ _))

/-- The lift of a map of the horizontal coordinates acts on them by the map. -/
theorem horizontalLift_horizontalIncl
    (B : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) (y : Fin (k + (n + 1)) → ℝ) :
    horizontalLift B (horizontalIncl k (n + 1) y) = horizontalIncl k (n + 1) (B y) := by
  refine funext (Fin.lastCases ?_ fun r ↦ ?_)
  · exact (horizontalLift_last _ _).trans (by simp [horizontalIncl])
  · refine (horizontalLift_castSucc _ _ _).trans ?_
    rw [horizontal_horizontalIncl]
    simp [horizontalIncl]

/-- **Moving keeps the sign of top covectors.** -/
theorem chirality_mul_det_squeezeMark_pos (h : IsRowPositive (Fin.last (n + 1)) A δ) {b : Bool}
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hD : Function.Injective D)
    (hax : HasRowAxes (Fin.last (n + 1)) D) {v : Mark k (n + 1)} (hv : v.1 = topCovectors b D) :
    0 < chirality b * (Matrix.of fun a i ↦ (squeezeMark (Fin.last (n + 1)) A v).1 a ⬝ᵥ
      (horizontalIncl k (n + 1)).comp ((squeezeLinear (Fin.last (n + 1)) A).comp D)
        (Pi.single i 1)).det := by
  set p : Fin (n + 2) := Fin.last (n + 1)
  let M₀ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun a i ↦ v.1 a ⬝ᵥ (horizontalIncl k (n + 1)).comp D (Pi.single i 1)
  have hrows : ∀ (a : Fin (n + 2)) (y : Fin (k + (n + 1)) → ℝ), a ≠ 0 →
      v.1 a ⬝ᵥ horizontalIncl k (n + 1) y = readRows p y a := fun a y ha ↦ by
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 ha
    rw [hv, topCovectors, if_neg (Fin.succ_ne_zero a), readRows_apply (hasRow_last_succ a) _
      (⟨k + a, by omega⟩ : Fin (k + (n + 1))) (by simp; omega)]
    exact readsRows_rowCovectors p v.2.1 v.2.2 a.succ (Fin.le_last _) _ (by simp [p]; omega) _
  have hp0 : p ≠ 0 := fun e ↦ by simpa [p] using congrArg Fin.val e
  have e : (Matrix.of fun a i ↦ (squeezeMark p A v).1 a ⬝ᵥ
      (horizontalIncl k (n + 1)).comp ((squeezeLinear p A).comp D) (Pi.single i 1)) =
      M₀.updateRow p (∑ a, topShiftCoeff A a • M₀ a) := by
    ext a i
    rw [Matrix.of_apply]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← horizontalLift_horizontalIncl, squeezeMark_covector h]
    rcases eq_or_ne a p with rfl | ha
    · rw [updateRow_self]
      show Function.update v.1 p _ p ⬝ᵥ _ = _
      rw [Function.update_self, vecMul_horizontalLift_dotProduct, hrows p _ hp0,
        readRows_apply (show HasRow p p from hasRow_last_succ (Fin.last n)) _ (Fin.last (k + n))
          (by simp [p]; omega), axisShift_top_eq h, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases eq_or_ne a 0 with rfl | ha
      · simp [topShiftCoeff]
      · rw [Pi.smul_apply, smul_eq_mul]
        exact congrArg _ (hrows a _ ha).symm
    · rw [updateRow_ne ha, shearRowMark_of_ne ha]
      rfl
  rw [e, det_updateRow_sum, topShiftCoeff_last h, one_smul]
  exact chirality_mul_det_topCovectors_pos hD hax hv

/-- **At a member moved by the squeezed map the determinant on its turn has that sign.** -/
theorem Member.chirality_mul_covectorDet_squeezeMark_pos (M : Member k (n + 1) l)
    (s : ExtSimplex l) (h : IsRowPositive (Fin.last (n + 1)) A δ) {b : Bool}
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hD : Function.Injective D)
    (hax : HasRowAxes (Fin.last (n + 1)) D) {v : Mark k (n + 1)} (hv : v.1 = topCovectors b D)
    (hdir : M.dir s.1 = (squeezeLinear (Fin.last (n + 1)) A).comp D) :
    0 < chirality b *
      covectorDet (squeezeMark (Fin.last (n + 1)) A v, CapFrames.plane (M.turnFrames s)) := by
  rw [CapFrames.covectorDet_plane_mul_pos_iff,
    show (M.turnFrames s).1 0 = (horizontalIncl k (n + 1)).comp (M.dir s.1) from M.turn_zero s,
    hdir]
  exact chirality_mul_det_squeezeMark_pos h hD hax hv

/-- **The moved configurations with squeezed top marks have the sign of these.** -/
theorem chirality_mul_covectorDets_movedPairFamily_pos {S : SSet.{0}}
    (ι : S ⟶ (rowFrameSet k (n + 1) (Fin.last (n + 1)) : SSet.{0}))
    (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) →
      (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
    (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y,
      ∃ δ, IsRowPositive (Fin.last (n + 1)) (A z y) δ)
    (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
      (s : ExtSimplex L'.unop.len),
      A (S.map φ z) s.1 = A z (ExtSimplex.map φ.unop.toOrderHom s).1)
    (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))
    {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len) {b : Bool}
    {v : Mark k (n + 1)} (hv : v.1 = topCovectors b (((pairFamily ι true).member z).dir s.1))
    (hμ : (show C(ExtSimplex L.unop.len, Mark k (n + 1)) from μ.app L z) s =
      squeezeMark (Fin.last (n + 1)) (A z s.1) v) :
    0 < chirality b * (movedPairFamily ι A hA hpos hAmap).covectorDets μ z s := by
  let M₀ := (pairFamily ι true).member z
  show 0 < chirality b * covectorDet ((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from
    μ.app L z) s, CapFrames.plane (((movedPairFamily ι A hA hpos hAmap).member z).turnFrames s))
  rw [hμ]
  refine Member.chirality_mul_covectorDet_squeezeMark_pos _ s (hpos z s.1).choose_spec
    (injective_of_horizontalIncl (M₀.turn_zero s ▸ M₀.injective_turn (s, 0)))
    ((isFlatBirth_pairFamily ι true z).hasRowAxes s) hv ?_
  show (squeezePath (Fin.last (n + 1)) (A z s.1) 1).comp (M₀.dir s.1) = _
  rw [squeezePath_one]

end TangleGeneral.Higher

end
