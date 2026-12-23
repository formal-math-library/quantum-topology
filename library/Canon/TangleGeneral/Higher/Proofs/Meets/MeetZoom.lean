import Canon.TangleGeneral.Higher.Proofs.Meets.MatchedMarkPath
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetEnd
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedMark

/-!
# Straightening a saddle in a meet

A saddle whose tilt at the centre vanishes where the rows do is straightened in a meet by
shrinking the coordinates off the rows and multiplying the form by a large factor: the tilt shrinks
and the form is read in the shrunk coordinates.  With the weights following, marks matched in the
meet stay matched, and at an end the saddle is narrow off the rows.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.zoomCoords`: changes of scale off the rows.
* `TangleGeneral.Higher.SaddleGraph.zoomPath`: **the path of straightening in a meet.**

## Main results

* `TangleGeneral.Higher.SaddleGraph.hessianMatrix_zoomPath`, `diagonal_mul_tangent_zoomPath`:
  Hessian and tangent plane of a stage, in the changed coordinates.
* `TangleGeneral.Higher.SaddleGraph.isMeetMark_zoomPath`: marks stay matched at every stage.
-/

open Matrix Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j l m : ℕ}

variable (k n j) in
/-- The scales of the times: one at the rows and a given one off them. -/
def offRowScale (a : ℝ) (i : Fin (k + (n + 1))) : ℝ :=
  if IsRowCoord k n j i then 1 else a

/-- They are positive with it. -/
theorem offRowScale_pos {a : ℝ} (ha : 0 < a) (i : Fin (k + (n + 1))) :
    0 < offRowScale k n j a i := by
  unfold offRowScale
  split_ifs
  exacts [one_pos, ha]

/-- The scale one changes nothing. -/
theorem offRowScale_one : offRowScale k n j 1 = fun _ ↦ 1 :=
  funext fun i ↦ by simp [offRowScale]

namespace SaddleGraph

variable (Γ : SaddleGraph k n j l) (hj : j ≤ n)

/-- **The change of scale off the rows**, in coordinates of the plane. -/
def zoomCoords (s : ExtSimplex l) (a : ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  a • 1 + (1 - a) • Γ.rowCoords s

/-- Its values. -/
theorem zoomCoords_apply (s : ExtSimplex l) (a : ℝ) (v : Fin (n + 1) → ℝ) :
    Γ.zoomCoords s a v = a • v + (1 - a) • Γ.rowCoords s v := by
  simp [zoomCoords]

/-- The scale one changes nothing. -/
theorem zoomCoords_one (s : ExtSimplex l) : Γ.zoomCoords s 1 = 1 := by
  simp [zoomCoords]

/-- The changes compose. -/
theorem zoomCoords_zoomCoords (s : ExtSimplex l) (a b : ℝ) (v : Fin (n + 1) → ℝ) :
    Γ.zoomCoords s a (Γ.zoomCoords s b v) = Γ.zoomCoords s (a * b) v := by
  simp only [zoomCoords_apply, map_add, map_smul, Γ.rowCoords_rowCoords]
  module

/-- They undo each other. -/
theorem zoomCoords_inv (s : ExtSimplex l) {a : ℝ} (ha : a ≠ 0) (v : Fin (n + 1) → ℝ) :
    Γ.zoomCoords s a (Γ.zoomCoords s a⁻¹ v) = v := by
  rw [zoomCoords_zoomCoords, mul_inv_cancel₀ ha, zoomCoords_one]
  rfl

/-- On the plane they scale the times off the rows. -/
theorem frame_zoomCoords (s : ExtSimplex l) (a : ℝ) (v : Fin (n + 1) → ℝ) (i : Fin (k + (n + 1))) :
    Γ.frame s (Γ.zoomCoords s a v) i = offRowScale k n j a i * Γ.frame s v i := by
  rw [zoomCoords_apply, map_add, map_smul, map_smul, frame_rowCoords]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowProj_apply, offRowScale]
  split_ifs <;> ring

include hj

/-- The rows are kept. -/
theorem frame_zoomCoords_row (s : ExtSimplex l) (a : ℝ) (v : Fin (n + 1) → ℝ) {r : Fin (k + n)}
    (hr : k + n ≤ (r : ℕ) + j) :
    Γ.frame s (Γ.zoomCoords s a v) r.castSucc = Γ.frame s v r.castSucc := by
  rw [frame_zoomCoords, offRowScale, if_pos ⟨hj, by simpa using hr, by simp⟩, one_mul]

/-- The vectors with vanishing rows are scaled. -/
theorem zoomCoords_of_mem_others (s : ExtSimplex l) (a : ℝ) {z : Fin (n + 1) → ℝ}
    (hz : z ∈ Γ.others s) : Γ.zoomCoords s a z = a • z := by
  rw [zoomCoords_apply, (Γ.rowCoords_eq_zero_iff hj s z).2 hz, smul_zero, add_zero]

omit hj

/-- The changes move smoothly. -/
theorem contDiff_zoomCoords {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : Y → ℝ} {y : Y → Fin (l + 1) → ℝ} (ha : ContDiff ℝ ∞ a) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ fun p ↦ Γ.zoomCoords (toSimplex (y p)) (a p) :=
  (ha.smul contDiff_const).add ((contDiff_const.sub ha).smul (Γ.contDiff_rowCoords.comp hy))

variable (c ε : ExtSimplex l → ℝ)

/-- The scale along the path. -/
def zoomScale (u : ℝ) (s : ExtSimplex l) : ℝ :=
  (1 - Real.smoothTransition u) + Real.smoothTransition u * ε s

/-- The factor along the path. -/
def zoomFactor (u : ℝ) (s : ExtSimplex l) : ℝ :=
  (1 - Real.smoothTransition u) + Real.smoothTransition u * c s

variable {c ε}

/-- The line from one to a positive number is positive. -/
theorem zoomScale_pos (hε : ∀ s, 0 < ε s) (u : ℝ) (s : ExtSimplex l) : 0 < zoomScale ε u s := by
  have h := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 one_pos) (mem_Ioi.2 (hε s))
    (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u)
    (sub_add_cancel 1 _)
  simpa [zoomScale] using h

/-- The scale at the start is one. -/
theorem zoomScale_zero (s : ExtSimplex l) : zoomScale ε 0 s = 1 := by
  simp [zoomScale, Real.smoothTransition.zero_of_nonpos]

/-- The scale at the end is the given one. -/
theorem zoomScale_one (s : ExtSimplex l) : zoomScale ε 1 s = ε s := by
  simp [zoomScale, Real.smoothTransition.one_of_one_le]

/-- The matrix of the change of scale which a form is read after. -/
def zoomMatrix (s : ExtSimplex l) (a : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (Γ.zoomCoords s a⁻¹).toLinearMap.toMatrix'

/-- The form along the path, on vectors in the shrunk coordinates. -/
def zoomForm (c ε : ExtSimplex l → ℝ) (u : ℝ) (s : ExtSimplex l) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  zoomFactor c u s • ((ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) ℝ).flip
    (Γ.zoomCoords s (zoomScale ε u s)⁻¹)).comp
      ((Γ.hessian s 0).comp (Γ.zoomCoords s (zoomScale ε u s)⁻¹))

/-- Its values. -/
theorem zoomForm_apply (u : ℝ) (s : ExtSimplex l) (v w : Fin (n + 1) → ℝ) :
    Γ.zoomForm c ε u s v w = zoomFactor c u s * Γ.hessian s 0
      (Γ.zoomCoords s (zoomScale ε u s)⁻¹ v) (Γ.zoomCoords s (zoomScale ε u s)⁻¹ w) := by
  simp [zoomForm]

variable (hT : ∀ s z, z ∈ Γ.others s → Γ.restSlope 0 s z = 0)
include hj hT

/-- The tilt reads the rows alone. -/
theorem restSlope_zoomCoords (s : ExtSimplex l) (a : ℝ) (v : Fin (n + 1) → ℝ) :
    Γ.restSlope 0 s (Γ.zoomCoords s a v) = Γ.restSlope 0 s v := by
  have h := hT s _ (Γ.sub_rowCoords_mem_others hj s v)
  rw [map_sub, sub_eq_zero] at h
  rw [zoomCoords_apply, map_add, map_smul, map_smul, ← h]
  module

variable (hc : ExtSimplex.IsSmooth c) (hε : ExtSimplex.IsSmooth ε)
  (hend : ∀ s, Γ.IsMeetEnd s (c s, ε s))

/-- **The path of straightening in a meet.** -/
def zoomPath : Γ.StraightPath where
  tilt u s := zoomScale ε u s • Γ.restSlope 0 s
  form u s := Γ.zoomForm c ε u s
  contDiff_tilt := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) ↦ Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hs).add
      (hs.mul ((contDiff_toSimplex_of_isSmooth hε).comp contDiff_snd))).smul
      (Γ.contDiff_restSlope_zero.comp contDiff_snd)
  contDiff_form := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) ↦ Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hZ := Γ.contDiff_zoomCoords
      (((contDiff_const.sub hs).add
          (hs.mul ((contDiff_toSimplex_of_isSmooth hε).comp contDiff_snd))).inv
        fun p ↦ (zoomScale_pos (fun s ↦ (hend s).pos) p.1 (toSimplex p.2)).ne')
      (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := ℝ) (F := Fin (l + 1) → ℝ))
    exact ((contDiff_const.sub hs).add
      (hs.mul ((contDiff_toSimplex_of_isSmooth hc).comp contDiff_snd))).smul
      (((ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) ℝ).flip.contDiff.comp
        hZ).clm_comp ((Γ.contDiff_hessian_zero.comp contDiff_snd).clm_comp hZ))
  leftInverse_tilt u s z := by
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, Γ.leftInverse_restSlope, smul_zero]
  tilt_last u s z := by
    simp only [FunLike.coe_smul, Pi.smul_apply, Γ.restSlope_last, Γ.fderiv_height_zero,
      _root_.zero_apply, smul_zero]
  form_symm u s a b := by
    rw [zoomForm_apply, zoomForm_apply, Γ.hessian_symm]
  form_pos u s z hz hrow := by
    have ha := zoomScale_pos (fun s ↦ (hend s).pos) u s
    rw [zoomForm_apply, Γ.zoomCoords_of_mem_others hj s _ hrow]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hcpos : 0 < zoomFactor c u s :=
      zoomScale_pos (ε := c) (fun s ↦ one_pos.trans (hend s).one_lt) u s
    have := Γ.hessian_pos s 0 z hz hrow
    positivity
  form_neg u s z hz horth := by
    have ha := (zoomScale_pos (fun s ↦ (hend s).pos) u s).ne'
    have hcpos : 0 < zoomFactor c u s :=
      zoomScale_pos (ε := c) (fun s ↦ one_pos.trans (hend s).one_lt) u s
    rw [zoomForm_apply]
    refine mul_neg_of_pos_of_neg hcpos (Γ.hessian_neg s 0 _ (fun e ↦ hz ?_) fun y hy ↦ ?_)
    · rw [← Γ.zoomCoords_inv s ha z, e, map_zero]
    · have := horth y hy
      rw [zoomForm_apply, Γ.zoomCoords_of_mem_others hj s _ hy, map_smul, smul_eq_mul, mul_eq_zero,
        mul_eq_zero] at this
      exact ((this.resolve_left hcpos.ne').resolve_left (inv_ne_zero ha))
  tilt_zero s := by rw [zoomScale_zero, one_smul]
  form_zero s := ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
    simp [zoomForm_apply, zoomFactor, zoomScale_zero, zoomCoords_one,
      Real.smoothTransition.zero_of_nonpos]
  end_other _ s v Y hY hrows hh r hr := by
    obtain ⟨hc₁, hε₁, -, hother⟩ := hend s
    set w := Γ.zoomCoords s (ε s)⁻¹ v
    have hv : Γ.zoomCoords s (ε s) w = v := Γ.zoomCoords_inv s hε₁.ne' v
    have hH : Γ.hessian s 0 w w ≤ 6 * Y ^ 2 := by
      rw [zoomForm_apply, zoomScale_one,
        show zoomFactor c 1 s = c s from zoomScale_one (ε := c) s] at hh
      rcases le_total (Γ.hessian s 0 w w) 0 with h | h
      · exact h.trans (by positivity)
      · nlinarith
    have key := hother w Y (fun e ↦ hY.ne' (congrArg Prod.snd e)) hY.le (fun r hr ↦ by
      rw [Γ.frame_zoomCoords_row hj s _ v hr]
      exact hrows r hr) hH r hr
    have hoff : ¬ IsRowCoord k n j r.castSucc := fun h ↦ hr (by simpa using h.2.1)
    have e₁ : Γ.frame s v r.castSucc = ε s * Γ.frame s w r.castSucc := by
      conv_lhs => rw [← hv]
      rw [frame_zoomCoords, offRowScale, if_neg hoff]
    rw [mul_add, ← e₁, show Γ.restSlope 0 s w = Γ.restSlope 0 s v from
      Γ.restSlope_zoomCoords hj hT s _ v] at key
    rw [zoomScale_one]
    simpa using key
  end_fold _ s v hv i hi := by
    obtain ⟨hc₁, hε₁, hfold, -⟩ := hend s
    have hc' : zoomFactor c 1 s = c s := zoomScale_one (ε := c) s
    set w := Γ.zoomCoords s (ε s)⁻¹ v
    rw [zoomForm_apply, zoomScale_one, hc']
    rcases eq_or_ne w 0 with h0 | h0
    · rw [show Γ.frame s v i.castSucc = Γ.frame s w i.castSucc from
        (Γ.frame_zoomCoords_row hj s _ v hi).symm, h0,
        show Γ.zoomCoords s (ε s)⁻¹ v = 0 from h0]
      simp
    have hw : w ∈ Γ.negatives s := fun y hy ↦ by
      have := hv y hy
      rw [zoomForm_apply, zoomScale_one, hc', Γ.zoomCoords_of_mem_others hj s _ hy, map_smul,
        smul_eq_mul, mul_eq_zero, mul_eq_zero] at this
      exact (this.resolve_left (one_pos.trans hc₁).ne').resolve_left (inv_ne_zero hε₁.ne')
    have := hfold w h0 hw i hi
    rw [Γ.frame_zoomCoords_row hj s _ v hi] at this
    linarith

/-- The tilt of a stage. -/
theorem zoomPath_tilt (u : ℝ) (s : ExtSimplex l) :
    (Γ.zoomPath hj hT hc hε hend).tilt u s = zoomScale ε u s • Γ.restSlope 0 s :=
  rfl

omit hj hT in
/-- The changes of scales are invertible. -/
theorem isUnit_det_zoomMatrix (s : ExtSimplex l) {a : ℝ} (ha : a ≠ 0) :
    IsUnit (Γ.zoomMatrix s a).det := by
  refine Matrix.isUnit_det_of_left_inverse (B := (Γ.zoomCoords s a).toLinearMap.toMatrix') ?_
  rw [zoomMatrix, ← LinearMap.toMatrix'_comp,
    show (Γ.zoomCoords s a).toLinearMap.comp (Γ.zoomCoords s a⁻¹).toLinearMap = LinearMap.id from
      LinearMap.ext (Γ.zoomCoords_inv s ha), LinearMap.toMatrix'_id]

/-- **The Hessian at the centre of a stage**, in the shrunk coordinates. -/
theorem hessianMatrix_zoomPath (ξ : Progress l) (s : ExtSimplex l) :
    ((Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).hessianMatrix s) =
      zoomFactor c (ξ.step 3 s) s • ((Γ.zoomMatrix s (zoomScale ε (ξ.step 3 s) s))ᵀ *
        Γ.hessianMatrix s * Γ.zoomMatrix s (zoomScale ε (ξ.step 3 s) s)) := by
  set u := ξ.step 3 s
  set a := zoomScale ε u s
  set B := Γ.zoomMatrix s a
  ext p q
  rw [hessianMatrix, Matrix.of_apply, hessian_staged, Matrix.smul_apply, smul_eq_mul]
  show Γ.zoomForm c ε u s _ _ = _
  rw [zoomForm_apply, ← Γ.matrixForm_hessianMatrix s, matrixForm_apply]
  congr 1
  rw [show ∀ v, Γ.zoomCoords s a⁻¹ v = B *ᵥ v from fun v ↦
    (LinearMap.toMatrix'_mulVec _ v).symm, show ∀ v, Γ.zoomCoords s a⁻¹ v = B *ᵥ v from fun v ↦
    (LinearMap.toMatrix'_mulVec _ v).symm, mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec, dotProduct_single, mul_one, mulVec_single_one]
  simp [Matrix.mul_assoc, Matrix.mul_apply, mul_comm]

/-- **The tangent plane at the centre of a stage**, with the scales undone. -/
theorem diagonal_mul_tangent_zoomPath (ξ : Progress l) (s : ExtSimplex l) :
    diagonal (fun i ↦ (offRowScale k n j (zoomScale ε (ξ.step 3 s) s) i)⁻¹) *
      ((Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).planeMatrix s +
        (Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).tiltMatrix s) =
      (Γ.planeMatrix s + Γ.tiltMatrix s) * Γ.zoomMatrix s (zoomScale ε (ξ.step 3 s) s) := by
  set u := ξ.step 3 s
  set a := zoomScale ε u s
  have ha : 0 < a := zoomScale_pos (fun s ↦ (hend s).pos) u s
  refine ext_of_mulVec_single fun p ↦ funext fun i ↦ ?_
  have hmul : ∀ v, ((Γ.planeMatrix s + Γ.tiltMatrix s) * Γ.zoomMatrix s a) *ᵥ v =
      Γ.frame s (Γ.zoomCoords s a⁻¹ v) + Γ.restSlope 0 s (Γ.zoomCoords s a⁻¹ v) := fun v ↦ by
    simp [← mulVec_mulVec, zoomMatrix, planeMatrix, tiltMatrix, add_mulVec]
  have hst : ∀ v, ((Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).planeMatrix s +
      (Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).tiltMatrix s) *ᵥ v =
      Γ.frame s v + a • Γ.restSlope 0 s v := fun v ↦ by
    rw [tiltMatrix, restSlope_staged, zoomPath_tilt]
    simp [planeMatrix, add_mulVec, smul_mulVec, staged, a, u]
  rw [← mulVec_mulVec, mulVec_diagonal, hmul, hst, Γ.restSlope_zoomCoords hj hT]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, frame_zoomCoords]
  by_cases hi : IsRowCoord k n j i
  · obtain ⟨i', rfl⟩ : ∃ i' : Fin (k + n), i'.castSucc = i := ⟨⟨i, hi.2.2⟩, rfl⟩
    have h0 : Γ.restSlope 0 s (Pi.single p 1) i'.castSucc = 0 :=
      Γ.restSlope_eq_zero_of_neg hj 0 _ s hi.2.1
    simp [offRowScale, hi, h0]
  · simp only [offRowScale, if_neg hi]
    field_simp

variable {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {β : Matrix (Fin j) (Fin (n + 1)) ℝ} {w : Mark k n}

/-- **Marks matched at the centre stay matched at every stage**, after the change of scales. -/
theorem isMeetMark_zoomPath {s : ExtSimplex l}
    (hw : IsMeetMark hj g β (Γ.hessianMatrix s) (Γ.planeMatrix s + Γ.tiltMatrix s) w)
    (ξ : Progress l) :
    ∃ β', IsMeetMark hj g β' ((Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).hessianMatrix s)
      ((Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).planeMatrix s +
        (Γ.staged (Γ.zoomPath hj hT hc hε hend) ξ).tiltMatrix s)
      (w.scale (offRowScale k n j (zoomScale ε (ξ.step 3 s) s))) := by
  have ha : 0 < zoomScale ε (ξ.step 3 s) s := zoomScale_pos (fun s ↦ (hend s).pos) _ s
  have hcu : 0 < zoomFactor c (ξ.step 3 s) s :=
    zoomScale_pos (ε := c) (fun s ↦ one_pos.trans (hend s).one_lt) _ s
  rw [hessianMatrix_zoomPath]
  exact ⟨β * Γ.zoomMatrix s (zoomScale ε (ξ.step 3 s) s), hw.scale (fun i ↦ offRowScale_pos ha i)
    (Γ.isUnit_det_zoomMatrix s ha.ne') (Γ.diagonal_mul_tangent_zoomPath hj hT hc hε hend ξ s)
    hcu⟩

end SaddleGraph

end TangleGeneral.Higher

end
