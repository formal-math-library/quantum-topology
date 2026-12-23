import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.SignedVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.SurgeryPath
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Volume.Value

/-!
# The volumes of the two deformed tetrahedra

An ideal tetrahedron whose cross ratio lies in the upper half plane has the Bloch–Wigner function
of it as volume, whatever its angles.  For the shapes of the filling the two tetrahedra of the
figure-eight complement have cross ratios with the values of `shape (-v)` and `shape v`.

## Main results

* `WRT.FigureEightAsymptotics.hyperbolicMeasure_cell_of_im_pos`
* `WRT.FigureEightAsymptotics.hyperbolicMeasure_cells_ofStrip`
-/

noncomputable section

open Matrix MeasureTheory
open scoped MatrixGroups
open Canon Canon.UpperHalfSpace3 Canon.IdealTetrahedron

namespace WRT.FigureEightAsymptotics

variable {v : Fin 4 → Fin 2 → ℂ} {z : ℂ}

/-- The coordinates of four independent null forms have a non-zero determinant. -/
theorem det_formCoords_ne_zero (hv : IsIndependent v) :
    (Matrix.of fun k => formCoords (nullForm (v k))).det ≠ 0 := by
  have hsum : ∀ c : Fin 4 → ℝ,
      formCoords (nullSum v c) = ∑ k, c k • formCoords (nullForm (v k)) := fun c => by
    funext q
    fin_cases q <;>
      simp [formCoords, nullSum_apply, nullForm_apply, Finset.sum_apply, Complex.re_sum,
        Complex.im_sum]
  refine ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero
  refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
  have h0 : formCoords (nullSum v c) = formCoords 0 := by
    rw [hsum, show formCoords (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 from funext fun q => by
      fin_cases q <;> simp [formCoords]]
    exact hc
  have h := congrArg coordForm h0
  rw [coordForm_formCoords (isHermitian_nullSum _ _), coordForm_formCoords isHermitian_zero] at h
  have hc0 := congrArg (coord v) h
  rw [coord_nullSum hv, map_zero] at hc0
  exact congrFun hc0 k

/-- The signed volume of independent vectors is their measure up to sign. -/
theorem abs_idealVolume_eq (hv : IsIndependent v) :
    |idealVolume v| = (hyperbolicMeasure (cell v)).toReal ∧ hyperbolicMeasure (cell v) ≠ ⊤ := by
  have hdet := det_formCoords_ne_zero hv
  have h01 : v 0 0 * v 1 1 ≠ v 0 1 * v 1 0 := sub_ne_zero.1
    (vecDet_ne_zero hv (k := 0) (l := 1) (by decide))
  have hne : ∀ k, v k ≠ 0 := fun k e => hv.ne_zero k (by simp [e, nullForm])
  refine ⟨?_, ?_⟩
  · rw [idealVolume_eq_straightVolume]
    have h := straightVolume_nullForms (v := v) (Equiv.refl _) h01 hdet
    simp only [Equiv.refl_apply] at h
    rw [h, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    rcases lt_or_gt_of_ne hdet with hs | hs
    · simp [sign_neg hs]
    · simp [sign_pos hs]
  · rw [← counted_nullForms_eq_cell (Equiv.refl _) h01 hdet]
    exact measure_coneSign_ne_zero fun k => isConeForm_idealForm (hne k)

/-- An ideal tetrahedron with cross ratio in the upper half plane has the Bloch–Wigner function of
it as measure. -/
theorem hyperbolicMeasure_cell_of_im_pos (hv : IsIndependent v)
    (hz : crossRatio (v 0) (v 1) (v 2) (v 3) = z) (him : 0 < z.im) :
    0 ≤ blochWigner z ∧ hyperbolicMeasure (cell v) = ENNReal.ofReal (blochWigner z) := by
  have hz0 : z ≠ 0 := fun e => by simp [e] at him
  have hz1 : z ≠ 1 := fun e => by simp [e] at him
  obtain ⟨habs, htop⟩ := abs_idealVolume_eq hv
  rw [idealVolume, hz] at habs
  have hpos : 0 ≤ blochWigner z := by
    rw [← shapeVolume_eq_blochWigner hz0 hz1, shapeVolume]
    have hd : 0 < (Matrix.of fun k => formCoords (nullForm (standardVertices z k))).det :=
      (det_standardVertices z).symm ▸ him
    have h := straightVolume_nullForms (v := standardVertices z) (Equiv.refl _)
      (by simp [standardVertices]) hd.ne'
    simp only [Equiv.refl_apply] at h
    show 0 ≤ straightVolume fun k => formCoords (nullForm (standardVertices z k))
    rw [h, sign_pos hd]
    simp
  exact ⟨hpos, by rw [← ENNReal.ofReal_toReal htop, ← habs, abs_of_nonneg hpos]⟩

open Canon.UpperHalfSpace3.FigureEight in
/-- The cross ratios of the two deformed tetrahedra. -/
theorem crossRatio_cusp {P : Parameters} (hP : P.IsRiley) :
    crossRatio (P.cusp 0 0) (P.cusp 0 1) (P.cusp 0 2) (P.cusp 0 3) = 1 - P.firstShape⁻¹ ∧
      crossRatio (P.cusp 1 0) (P.cusp 1 1) (P.cusp 1 2) (P.cusp 1 3) = P.secondShape := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_ne_zero
  have hr := hP.root_sq
  have h2 := hP.secondShape_ne_zero
  have h12 := hP.cusp_independent 0 (k := 1) (l := 2) (by decide)
  simp only [Parameters.coefficient] at hr
  simp only [Parameters.cusp, Parameters.originImage, crossRatio, vecDet,
    Parameters.firstShape, Parameters.secondShape] at h2 h12 ⊢
  simp at h12 ⊢
  refine ⟨?_, ?_⟩
  · field_simp at hr h12 ⊢
    grind
  · field_simp at hr ⊢
    grind

open Canon.UpperHalfSpace3.FigureEight Canon.UpperHalfSpace3.FigureEight.Parameters in
open Canon.UpperHalfSpace3.FigureEight.Surgery (strip shape meridian) in
/-- The two tetrahedra of the shapes of the filling have the Bloch–Wigner values of the shapes as
measures. -/
theorem hyperbolicMeasure_cells_ofStrip {s : ℂ} (hs : s ∈ strip) :
    0 ≤ blochWigner (shape s) + blochWigner (shape (-s)) ∧
      hyperbolicMeasure (cell ((ofStrip s).cusp 0)) +
          hyperbolicMeasure (cell ((ofStrip s).cusp 1)) =
        ENNReal.ofReal (blochWigner (shape s) + blochWigner (shape (-s))) := by
  have hP := isPositive_ofStrip hs
  obtain ⟨hc0, hc1⟩ := crossRatio_cusp hP.toIsRiley
  have hfirst : (ofStrip s).firstShape = shape (-s) := by
    obtain ⟨h1, h2⟩ := eigen_ofStrip_sq hs
    rw [firstShape, secondShape_ofStrip, h1, h2]
    refine mul_div_cancel_right₀ _ (sub_ne_zero.2 fun h => ?_)
    exact (Surgery.shape_im_pos hs).ne' (by rw [← h]; simp)
  rw [hfirst] at hc0
  rw [secondShape_ofStrip] at hc1
  have hi : 0 < (shape (-s)).im := Surgery.shape_im_pos (Surgery.neg_mem_strip hs)
  have hi0 : 0 < (1 - (shape (-s))⁻¹).im := by
    simpa [Complex.inv_im, neg_div] using div_pos hi (Complex.normSq_pos.2
      fun e => by simp [e] at hi)
  have hind : ∀ (i : Fin 2) {z : ℂ},
      crossRatio ((ofStrip s).cusp i 0) ((ofStrip s).cusp i 1) ((ofStrip s).cusp i 2)
        ((ofStrip s).cusp i 3) = z → z.im ≠ 0 → IsIndependent ((ofStrip s).cusp i) := by
    intro i z hz hzi
    have hne : ∀ {k l : Fin 4}, k ≠ l →
        vecDet ((ofStrip s).cusp i k) ((ofStrip s).cusp i l) ≠ 0 := fun hkl =>
      sub_ne_zero.2 (hP.toIsRiley.cusp_independent i hkl)
    exact isIndependent_of_crossRatio (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (by rw [hz]; exact hzi)
  obtain ⟨p0, m0⟩ := hyperbolicMeasure_cell_of_im_pos (hind 0 hc0 hi0.ne') hc0 hi0
  obtain ⟨p1, m1⟩ := hyperbolicMeasure_cell_of_im_pos
    (hind 1 hc1 (Surgery.shape_im_pos hs).ne') hc1 (Surgery.shape_im_pos hs)
  rw [blochWigner_one_sub_inv hi] at p0 m0
  exact ⟨add_nonneg p1 p0, by rw [m0, m1, ← ENNReal.ofReal_add p0 p1, add_comm]⟩

end WRT.FigureEightAsymptotics

end
