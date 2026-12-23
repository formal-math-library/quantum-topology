import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthData
import Canon.TangleGeneral.Higher.Proofs.Birth.TopClass
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndMove

/-!
# The marks at the top axis with any second derivative

A mark of a birth at the top axis whose product makes the axis close to the last dual vector of its
covectors gives data in the class with every second derivative, and every mark gives them with the
nonpositive ones.  On a path of marks which starts with this dual vector along the axis the
vectors stay close when they are so at the end, as they are at the mark at the end.

## Main results

* `TangleGeneral.Higher.IsTopBirthMark.hasAxisValueAt_of_close`: **every second derivative.**
* `TangleGeneral.Higher.IsTopBirthMark.isAxisClose_topMarkPath`: **the vectors stay close.**
* `TangleGeneral.Higher.IsTopEndFields.hasAxisValueAt_topEndMove`: **every second derivative along
  the move to the end.**
-/

open Set Matrix Function CobordismGeneral
open CobordismGeneral.Generation (Coord axisJet axisJet_hessian)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {V : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} {w w' : Mark k (n + 1)}

/-- **The marks give the class at a point of the axis with any second derivative**: a positive one
where the product makes the axis close to the last dual vector. -/
theorem IsTopBirthMark.hasAxisValueAt_of_close (h : IsTopBirthMark g V w)
    {f : Coord (n + 2) → ℝ} (hf : ContDiff ℝ 2 f) (hfold : IsAxisFunction f (Fin.last (n + 1)))
    (X : ℝ) (hcoord : ∀ τ, V τ (axisDir k (n + 1)) = τ (Fin.last (n + 1))) {c : ℝ}
    (hclose : 0 < c → IsAxisClose w.2.1.1 (V (Pi.single (Fin.last (n + 1)) 1))
      (V ((covectorValues w V)⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1)) (axisDir k (n + 1))) :
    HasAxisValueAt (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) w V f X c := by
  set p := Fin.last (n + 1) with hp
  intro M hM
  have h₀ := h.hasAxisValueAt hf hfold (X := X) M hM
  rcases eq_or_ne c 0 with rfl | hc0
  · exact h₀
  set L := slopeLabels w (velocityFrame V M)
  set J₀ : CriticalData (n + 1 + 1) (FramedLabel (k + (n + 1)) (n + 1)) :=
    ofJet (axisJet f p X (velocityTimes V) M L 0)
  set J : CriticalData (n + 1 + 1) (FramedLabel (k + (n + 1)) (n + 1)) :=
    ofJet (axisJet f p X (velocityTimes V) M L c)
  have key : ∀ u u', weightedDot w.2.1 (V (frameMap M u)) (V (frameMap M u')) = u ⬝ᵥ u' :=
    fun u u' ↦ by
      rw [← Member.weightedDot_combination hM u u']
      simp [frameMap_apply, coordVector_velocityFrame, map_sum]
  have hinj : Injective (frameMap M : Coord (n + 2) →ₗ[ℝ] Coord (n + 2)) :=
    (injective_iff_map_eq_zero _).2 fun u hu ↦ dotProduct_self_eq_zero.1 <| by
      rw [← key, show frameMap M u = 0 from hu]
      simp [weightedDot]
  have hsurj : Surjective (frameMap M) := LinearMap.injective_iff_surjective.1 hinj
  set D := fderiv ℝ (fderiv ℝ f) (Pi.single p X)
  have hJc : ∀ u u', J.hessian u u' = J₀.hessian u u' + c * (frameMap M u p * frameMap M u' p) :=
    fun u u' ↦ by
      show (axisJet f p X (velocityTimes V) M L c).1 u u' =
        (axisJet f p X (velocityTimes V) M L 0).1 u u' + _
      rw [axisJet_hessian, axisJet_hessian]
      ring
  have hJ₀ : ∀ u u', J₀.hessian u u' =
      D (update (frameMap M u) p 0) (update (frameMap M u') p 0) := fun u u' ↦ by
    show (axisJet f p X (velocityTimes V) M L 0).1 u u' = _
    rw [axisJet_hessian, hfold.hessian_eq hf]
    simp only [D]
    ring
  have hsymm : ∀ a b, D a b = D b a := fun a b ↦
    ((hf.contDiffAt (x := Pi.single p X)).isSymmSndFDerivAt (by simp)).eq a b
  have hreg := Generation.isRegular_ofJet (⟨slopeJet 1 (axisJet f p X (velocityTimes V) M L 0),
    fun u u' ↦ show J₀.hessian u u' = J₀.hessian u' u by rw [hJ₀, hJ₀, hsymm]⟩ :
      SymmetricJet (n + 1 + 1))
  set H := (slopeData 1 J₀).hessianMatrix
  have hH : ∀ u u', J₀.hessian u u' = u ⬝ᵥ H *ᵥ u' := hreg.hessian_eq
  set r : Coord (n + 2) := fun b ↦ M b p
  have hr : ∀ u, r ⬝ᵥ u = frameMap M u p := fun u ↦ by
    simp [r, frameMap_apply, dotProduct, Finset.sum_apply, mul_comm]
  obtain ⟨v, hv⟩ := hsurj (Pi.single p 1)
  obtain ⟨z, hz⟩ := hsurj ((covectorValues w V)⁻¹ *ᵥ Pi.single p 1)
  have hv0 : update (frameMap M v) p 0 = 0 := by
    rw [hv]
    funext i
    rcases eq_or_ne i p with hi | hi
    · rw [hi, update_self, Pi.zero_apply]
    · rw [update_of_ne hi, Pi.single_eq_of_ne hi, Pi.zero_apply]
  have hlab : ∀ a u, J.label.1 a ⬝ᵥ u = (covectorValues w V *ᵥ frameMap M u) a := fun a u ↦ by
    rw [covectorValues_mulVec, frameMap_apply, map_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    show (w.1 a ⬝ᵥ coordVector (velocityFrame V M b)) * u b = _
    rw [coordVector_velocityFrame, map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  have hΓ := mul_nonsing_inv _ h.isUnit_det
  refine h₀.top_add_square (J₀ := J₀) rfl (H := H) (r := r) (x := v) hreg.transpose_eq ?_
    (fun u hu hu0 ↦ ?_) (by rw [hr, hv, Pi.single_eq_same]; exact one_pos) hc0 hH
    (fun u u' ↦ ?_) (fun s u ↦ ?_) ?_ (z := z) (fun a ↦ ?_) fun hc y hy ↦ ?_
  · refine dotProduct_eq _ _ fun u ↦ ?_
    rw [zero_dotProduct, dotProduct_comm, ← hH, hJ₀, hv0, map_zero]
  · rw [← hH, hJ₀]
    refine hfold.neg _ _ (fun e ↦ hu0 ?_) fun i hi ↦ by
      obtain rfl : i = p := le_antisymm (Fin.le_last i) hi
      simp
    have hline : u = frameMap M u p • v := hinj <| funext fun i ↦ by
      rcases eq_or_ne i p with rfl | hi
      · simp [hv]
      · simpa [hv, hi] using congrFun e i
    have hvv : v ⬝ᵥ v ≠ 0 := fun e' ↦ by
      rw [dotProduct_self_eq_zero.1 e', map_zero] at hv
      simpa using congrFun hv p
    rw [hline, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_left hvv] at hu
    rw [hline, hu, zero_smul]
  · rw [hJc, hH, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_comm u r, hr, hr, smul_eq_mul, smul_eq_mul]
    ring
  · show (ofJet (axisJet f p X (velocityTimes V) M L c)).cubic (s • u) = _
    simp [J, ofJet]
    ring
  · refine Fintype.linearIndependent_iff.2 fun q hq b ↦ ?_
    obtain ⟨u, hu⟩ := hsurj ((covectorValues w V)⁻¹ *ᵥ Pi.single b 1)
    have e := congrArg (· ⬝ᵥ u) hq
    simp only [sum_dotProduct, smul_dotProduct, hlab, hu, zero_dotProduct, mulVec_mulVec, hΓ,
      one_mulVec, smul_eq_mul] at e
    simpa [Pi.single_apply] using e
  · rw [hlab, hz, mulVec_mulVec, hΓ, one_mulVec,
      Pi.single_eq_of_ne (Fin.castSucc_lt_last a).ne]
  · intro d
    rw [hr] at hy
    have e := hclose hc (V (frameMap M y)) (by rwa [hcoord])
    rw [← hz, ← hv] at e
    simp only [hcoord] at e
    have hd : V (frameMap M d) =
        frameMap M v p • V (frameMap M z) - frameMap M z p • V (frameMap M v) := by
      simp [d, hr, map_sub, map_smul]
    rw [← hd] at e
    rw [← key d d, ← key y y, hr, hr, hr]
    exact e

/-- **The vectors stay close along the path of marks**, where at the start the last dual vector
is along the axis and at the end they are close. -/
theorem IsTopBirthMark.isAxisClose_topMarkPath {ξ : Coord (n + 2)} (h : IsTopBirthMark g V w)
    (h' : IsTopBirthMark g V w') (ht : w'.2.2 = w.2.2) {i : ι} (hξ : ξ ≠ 0)
    (hker : ∀ a : Fin (n + 1), (g i *ᵥ markFrame w V ξ) (Fin.natAdd k a) = 0)
    (hone : ∃ i, g i = 1) (hax : V (Pi.single (Fin.last (n + 1)) 1) (axisDir k (n + 1)) = 1)
    (hsign : 0 < (covectorValues w V).det * (covectorValues w' V).det)
    (hstart : ∃ r : ℝ, V ((covectorValues w V)⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1) =
      r • V (Pi.single (Fin.last (n + 1)) 1))
    (hend : IsAxisClose w'.2.1.1 (V (Pi.single (Fin.last (n + 1)) 1))
      (V ((covectorValues w' V)⁻¹ *ᵥ Pi.single (Fin.last (n + 1)) 1)) (axisDir k (n + 1)))
    (t : ℝ) :
    IsAxisClose (TangleGeneral.Higher.topMarkPath V ξ w w' t).2.1.1
      (V (Pi.single (Fin.last (n + 1)) 1))
      (V ((covectorValues (TangleGeneral.Higher.topMarkPath V ξ w w' t) V)⁻¹ *ᵥ
        Pi.single (Fin.last (n + 1)) 1)) (axisDir k (n + 1)) := by
  obtain ⟨r, hr⟩ := hstart
  set x : Coord (n + 2) := Pi.single (Fin.last (n + 1)) 1 with hx
  set c := clampUnit (3 * t - 1) with hc
  have hcI := clampUnit_mem (3 * t - 1)
  have hr0 : 0 < r := by
    have e := axisCoord_dual_pos hone h.isTopMark
    rw [hr, Pi.smul_apply, hax, smul_eq_mul, mul_one] at e
    exact e
  have hu' := axisCoord_dual_pos hone h'.isTopMark
  have hx0 : x 0 = 0 := Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _
  have hdual : V ((covectorValues (TangleGeneral.Higher.topMarkPath V ξ w w' t) V)⁻¹ *ᵥ x) =
      ((1 - c) * r) • V x + c • V ((covectorValues w' V)⁻¹ *ᵥ x) := by
    rw [covectorValues_topMarkPath h, nonsing_inv_nonsing_inv _
      (isUnit_det_topFramingPath hξ hker h.isUnit_det h.isTopMark.pairing_pos h'.isUnit_det
        (by simpa only [markFrame, ht] using h'.isTopMark.pairing_pos) hsign hcI),
      topFramingPath_mulVec hξ hker h.isUnit_det h.isTopMark.pairing_pos h'.isUnit_det
        (by simpa only [markFrame, ht] using h'.isTopMark.pairing_pos) hsign hcI hx0,
      map_add, map_smul, map_smul, hr, smul_smul]
  rw [hdual]
  have hlift := isAxisClose_liftProduct w.2.1 hax hu'
  have hcomb : IsAxisClose (topLiftMark V w w').2.1.1 (V x)
      (((1 - c) * r) • V x + c • V ((covectorValues w' V)⁻¹ *ᵥ x)) (axisDir k (n + 1)) := by
    rw [add_comm (((1 - c) * r) • V x)]
    refine (hlift.symm.combination (liftProduct (V x) _ (axisDir k (n + 1)) w.2.1).2 hu'
      (by rw [hax]; exact one_pos) hcI.1 (mul_nonneg (sub_nonneg.2 hcI.2) hr0.le) ?_).symm
    rcases hcI.1.eq_or_lt with e | e
    · rw [← e, sub_zero, one_mul, zero_add]
      exact hr0
    · exact add_pos_of_pos_of_nonneg e (mul_nonneg (sub_nonneg.2 hcI.2) hr0.le)
  rcases le_total (3 * t) 1 with hu | hu
  · rw [show c = 0 from clampUnit_of_nonpos (sub_nonpos.2 hu), sub_zero, one_mul, zero_smul,
      add_zero]
    exact isAxisClose_smul (TangleGeneral.Higher.topMarkPath V ξ w w' t).2.1.2
      (by rw [hax]; exact one_ne_zero) hr0.ne'
  have hmid : lineMark w (topLiftMark V w w') (3 * t) = topLiftMark V w w' :=
    lineMark_of_one_le _ _ hu
  show IsAxisClose
    (lineMark (lineMark w (topLiftMark V w w') (3 * t)) w' (3 * t - 2)).2.1.1 _ _ _
  rw [hmid]
  rcases le_total (3 * t) 2 with hu' | hu'
  · rw [lineMark_of_nonpos _ _ (sub_nonpos.2 hu')]
    exact hcomb
  · rw [show c = 1 from clampUnit_of_one_le (by linarith), sub_self, zero_mul, zero_smul,
      one_smul, zero_add]
    exact hlift.convex hend (sub_nonneg.2 (clampUnit_mem _).2) (clampUnit_mem _).1
      (sub_add_cancel 1 _)

/-- **The coordinate along the axis of the velocities over the chart** is the last one. -/
theorem topEndVelocity_axisDir {b : Bool} {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ : ℝ}
    {v : Fin (k + (n + 1)) → ℝ} (hD : Function.Injective D)
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z) (hδ : 0 < δ)
    (hunit : v (Fin.last (k + n)) = 1) (a : ℝ) (τ : Coord (n + 2)) :
    topEndVelocity b D L δ v a τ (axisDir k (n + 1)) = τ (Fin.last (n + 1)) := by
  have hrow : ∀ y, (topEndRead b D *ᵥ y) (Fin.last (n + 1)) = y (Fin.last (k + n)) := fun y ↦ by
    rw [topEndRead, updateRow_mulVec, Function.update_of_ne (by simp [Fin.ext_iff]),
      show Fin.last (n + 1) = (Fin.last n).succ from (Fin.succ_last n).symm,
      topSlopeMatrix_mulVec_succ, one_mulVec]
    exact congrArg y (Fin.ext (by simp))
  refine (apply_axisDir_eq_horizontal_last _).trans ?_
  rw [horizontal_topEndVelocity, ← hrow (topEndChart b D L δ v *ᵥ τ), mulVec_mulVec,
    topEndChart, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_det_topEndRead_mul b hD h1 hδ), Matrix.one_mul,
    mulVec, dotProduct, Finset.sum_eq_single (Fin.last (n + 1)) (fun j _ hj ↦ ?_) (by simp)]
  · rw [updateCol_self, hrow, hunit, one_mul]
  · rw [updateCol_ne hj, one_apply_ne hj.symm, zero_mul]

namespace IsTopEndFields

variable {l : ℕ} [Fintype ι] {F : TopFields k (n + 1) n l}
  {D : (Fin (l + 1) → ℝ) → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {L : (Fin (l + 1) → ℝ) →
    (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
  {δ : (Fin (l + 1) → ℝ) → ℝ} (h : IsTopEndFields g F D L δ) (hone : ∃ i, g i = 1) (b : Bool)
  (u : Fin (l + 1) → ℝ) (a : ℝ) (hw : w.2.2 = 0)
  (hmark : IsTopBirthMark g (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a) w)
include h hone hw hmark

/-- **Every second derivative along the move to the end**, from a mark whose last dual vector is
along the axis, for covectors with determinants of one sign. -/
theorem hasAxisValueAt_topEndMove
    (hsign : 0 < (covectorValues w (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)).det *
      (covectorValues (topEndMark (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)
        ((F.withEndFraming b D L δ).rows u) w)
          (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a)).det)
    (hstart : ∃ r : ℝ, topEndVelocity b (D u) (L u) (δ u) (F.axis u) a
        ((covectorValues w (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a))⁻¹ *ᵥ
          Pi.single (Fin.last (n + 1)) 1) =
      r • topEndVelocity b (D u) (L u) (δ u) (F.axis u) a (Pi.single (Fin.last (n + 1)) 1))
    {f : Coord (n + 2) → ℝ} (hf : ContDiff ℝ 2 f) (hfold : IsAxisFunction f (Fin.last (n + 1)))
    (X c t : ℝ) :
    HasAxisValueAt (Fin.last (n + 1))
      (IsPairClass g ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) (topEndMove F b D L δ u a w t)
      (topEndVelocity b (D u) (L u) (δ u) (F.axis u) a) f X c := by
  obtain ⟨i, hi⟩ := id hone
  obtain ⟨-, -, haxis, hξ, hker⟩ := h.topEndVelocity_spec hone b u a hw
  have hax : topEndVelocity b (D u) (L u) (δ u) (F.axis u) a (Pi.single (Fin.last (n + 1)) 1)
      (axisDir k (n + 1)) = 1 := by
    refine (apply_axisDir_eq_horizontal_last _).trans ?_
    rw [haxis, h.axis_unit]
  have hend := h.isTopBirthMark_end hone b u a hw
  refine (h.isTopBirthMark_topEndMove hone b u a hw hmark hsign t).hasAxisValueAt_of_close hf hfold
    X (topEndVelocity_axisDir (h.injective u) (fun z hz ↦ hi ▸ h.isMeetDual u i z hz)
      (h.factor_pos u) (h.axis_unit u) a) fun _ ↦ ?_
  have hu := axisCoord_dual_pos hone hend.isTopMark
  exact hmark.isAxisClose_topMarkPath hend rfl hξ (hker i hi) hone hax hsign hstart
    (isAxisClose_liftProduct w.2.1 hax hu) t

end IsTopEndFields

end TangleGeneral.Higher

end
