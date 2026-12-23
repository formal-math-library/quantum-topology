import Canon.TangleGeneral.Higher.Proofs.Meets.JetSaddle
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetZoom
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotWeights

/-!
# The jets at the ends of straightening in a meet

At the end of straightening in a meet the tangent plane of a saddle is that of the plane with the
tilt shrunk and the height is the form read in the shrunk coordinates.  With positive scales of the
coordinates this is a jet: the frame is the plane over the factors of shrinking divided by the
scales, and the form is that of the end.

## Main definitions

* `TangleGeneral.Higher.endFactors j ε u`: the factors of shrinking over scales.
* `TangleGeneral.Higher.SaddleGraph.endJet`: **the jets of the end.**
* `TangleGeneral.Higher.SaddleGraph.endFamily`: their family.

## Main results

* `TangleGeneral.Higher.SaddleGraph.jetTangent_endJet`: their planes are those of the end.
* `TangleGeneral.Higher.SaddleGraph.isMatchedForm_endJet`: their forms stay matched with the rows.
* `TangleGeneral.Higher.SaddleGraph.isMeetJet_endJet`: **they are jets of the meet.**
* `TangleGeneral.Higher.SaddleGraph.saddle_endFamily`: **their saddle is the end of the path.**
-/

open Matrix Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- **The factors of shrinking over scales** of the horizontal coordinates. -/
def endFactors (j : ℕ) (ε : ExtSimplex l → ℝ) (u : ExtSimplex l → Fin (k + (n + 1)) → ℝ)
    (s : ExtSimplex l) (r : Fin (k + n)) : ℝ :=
  offRowScale k n j (ε s) r.castSucc / u s r.castSucc

/-- They are positive. -/
theorem endFactors_pos (j : ℕ) {ε : ExtSimplex l → ℝ} {u : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
    {s : ExtSimplex l} (hε : 0 < ε s) (hu : ∀ b, 0 < u s b) (r : Fin (k + n)) :
    0 < endFactors j ε u s r :=
  div_pos (offRowScale_pos hε _) (hu _)

namespace SaddleGraph

variable {j : ℕ} (Γ : SaddleGraph k n j l) (c ε : ExtSimplex l → ℝ)
  (u : ExtSimplex l → Fin (k + (n + 1)) → ℝ)

/-- **The jet of the end of straightening** over scales. -/
def endJet (s : ExtSimplex l) : JetData k n :=
  ((ContinuousLinearMap.mul ℝ (Fin (k + n) → ℝ) (endFactors j ε u s)⁻¹).comp
      ((horizontal k n).comp (Γ.frame s + ε s • Γ.restSlope 0 s)),
    endFactors j ε u s, Γ.zoomForm c ε 1 s)

variable {c ε u}

/-- **Its plane is that of the end.** -/
theorem jetTangent_endJet {s : ExtSimplex l} (hε : 0 < ε s) (hu : ∀ b, 0 < u s b) :
    jetTangent (Γ.endJet c ε u s) = Γ.frame s + ε s • Γ.restSlope 0 s := by
  refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp [jetTangent_last, Γ.frame_last, Γ.restSlope_last, Γ.fderiv_height_zero]
  | cast r =>
    rw [jetTangent_castSucc]
    have h := (endFactors_pos j hε hu r).ne'
    simp [endJet, horizontal]
    field_simp

/-- The frames with the factors put back are the planes of the end. -/
theorem endFactors_mul_endJet {s : ExtSimplex l} (hε : 0 < ε s) (hu : ∀ b, 0 < u s b)
    (v : Fin (n + 1) → ℝ) (r : Fin (k + n)) :
    endFactors j ε u s r * (Γ.endJet c ε u s).1 v r =
      Γ.frame s v r.castSucc + ε s * Γ.restSlope 0 s v r.castSucc := by
  have h := congrFun (DFunLike.congr_fun (Γ.jetTangent_endJet (c := c) hε hu) v) r.castSucc
  rw [jetTangent_castSucc] at h
  exact h.trans (by simp)

/-- **The form of a jet of the end** reads the Hessian in the shrunk coordinates. -/
theorem dotProduct_formMatrixOf_endJet (s : ExtSimplex l) (v z : Fin (n + 1) → ℝ) :
    v ⬝ᵥ formMatrixOf (Γ.endJet c ε u s).2.2 *ᵥ z = c s * Γ.hessian s 0
      (Γ.zoomCoords s (ε s)⁻¹ v) (Γ.zoomCoords s (ε s)⁻¹ z) := by
  have h : formMatrixOf (Γ.endJet c ε u s).2.2 = Matrix.of fun a b ↦
      Γ.zoomForm c ε 1 s (Pi.single a 1) (Pi.single b 1) := Matrix.ext fun a b ↦ by
    simp only [formMatrixOf, endJet, Matrix.of_apply, zoomForm_apply]
    rw [Γ.hessian_symm s 0 (Γ.zoomCoords s _ (Pi.single b 1))]
    ring
  rw [← matrixForm_apply, h, matrixForm_of_apply_single, zoomForm_apply, zoomScale_one,
    show zoomFactor c 1 s = c s from zoomScale_one (ε := c) s]

/-- **The matrix of the form** is the Hessian in the shrunk coordinates, times the factor. -/
theorem formMatrixOf_endJet (s : ExtSimplex l) :
    formMatrixOf (Γ.endJet c ε u s).2.2 =
      c s • ((Γ.zoomMatrix s (ε s))ᵀ * Γ.hessianMatrix s * Γ.zoomMatrix s (ε s)) := by
  ext a b
  have h := Γ.dotProduct_formMatrixOf_endJet (c := c) (ε := ε) (u := u) s (Pi.single a 1)
    (Pi.single b 1)
  rw [mulVec_single_one, single_one_dotProduct, Matrix.col_apply] at h
  have hZ : ∀ v, Γ.zoomCoords s (ε s)⁻¹ v = Γ.zoomMatrix s (ε s) *ᵥ v := fun v ↦
    (LinearMap.toMatrix'_mulVec _ v).symm
  rw [h, ← Γ.matrixForm_hessianMatrix s, matrixForm_apply, Matrix.smul_apply, smul_eq_mul, hZ, hZ,
    mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_single,
    mul_one, mulVec_single_one]
  congr 1
  simp [Matrix.mul_assoc, Matrix.mul_apply, mul_comm]

variable {hj : j ≤ n} (hT : ∀ s z, z ∈ Γ.others s → Γ.restSlope 0 s z = 0)
  (hc : ExtSimplex.IsSmooth c) (hε : ExtSimplex.IsSmooth ε)
  (hend : ∀ s, Γ.IsMeetEnd s (c s, ε s)) {ι : Type*}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

include hj hT hc hε hend

omit hT hc hε in
/-- Their rows are those of the saddle. -/
theorem endFactors_mul_endJet_row {s : ExtSimplex l} (hu : ∀ b, 0 < u s b)
    (v : Fin (n + 1) → ℝ) {r : Fin (k + n)} (hr : k + n ≤ (r : ℕ) + j) :
    endFactors j ε u s r * (Γ.endJet c ε u s).1 v r = Γ.frame s v r.castSucc := by
  rw [Γ.endFactors_mul_endJet (hend s).pos hu, Γ.restSlope_eq_zero_of_neg hj 0 v s hr, mul_zero,
    add_zero]

omit hc hε in
/-- **The rows of a jet of the end** are those over the scales, in the shrunk coordinates. -/
theorem jetRows_endJet {s : ExtSimplex l} (hu : ∀ b, 0 < u s b)
    (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    jetRows hj G (Γ.endJet c ε u s).1 = scaledMeetRows hj G (fun b ↦ 2 * Real.log (u s b))
      (Γ.planeMatrix s + Γ.tiltMatrix s) * Γ.zoomMatrix s (ε s) := by
  have hD : (Γ.endJet c ε u s).1.toLinearMap.toMatrix' =
      diagonal (fun r : Fin (k + n) ↦ u s r.castSucc) *
        ((Γ.planeMatrix s + Γ.tiltMatrix s) * Γ.zoomMatrix s (ε s)).submatrix Fin.castSucc id := by
    refine ext_of_mulVec_single fun b ↦ funext fun r ↦ ?_
    rw [← mulVec_mulVec, mulVec_diagonal, LinearMap.toMatrix'_mulVec,
      show ∀ v, ((Γ.planeMatrix s + Γ.tiltMatrix s) * Γ.zoomMatrix s (ε s)).submatrix
          Fin.castSucc id *ᵥ v = fun r ↦ Γ.frame s (Γ.zoomCoords s (ε s)⁻¹ v) r.castSucc +
            Γ.restSlope 0 s (Γ.zoomCoords s (ε s)⁻¹ v) r.castSucc from fun v ↦ funext fun r ↦ by
        show (((Γ.planeMatrix s + Γ.tiltMatrix s) * Γ.zoomMatrix s (ε s)) *ᵥ v) r.castSucc = _
        simp [← mulVec_mulVec, zoomMatrix, planeMatrix, tiltMatrix, add_mulVec],
      Γ.restSlope_zoomCoords hj hT]
    simp only [frame_zoomCoords, ContinuousLinearMap.coe_coe]
    refine mul_left_cancel₀ (endFactors_pos j (hend s).pos hu r).ne' ?_
    rw [Γ.endFactors_mul_endJet (hend s).pos hu]
    have := (hend s).pos.ne'
    have := (hu r.castSucc).ne'
    by_cases hr : k + n ≤ (r : ℕ) + j
    · rw [Γ.restSlope_eq_zero_of_neg hj 0 _ s hr, mul_zero, add_zero, add_zero]
      simp only [endFactors, offRowScale,
        if_pos (show IsRowCoord k n j r.castSucc from ⟨hj, by simpa using hr, by simp⟩)]
      field_simp
    · simp only [endFactors, offRowScale,
        if_neg (show ¬ IsRowCoord k n j r.castSucc from fun h ↦ hr (by simpa using h.2.1))]
      field_simp
  rw [scaledMeetRows_two_log hj _ hu, jetRows, hD]
  simp only [lastRows, ← Matrix.mul_assoc, Matrix.submatrix_mul _ _ _ _ _ bijective_id,
    submatrix_id_id]

omit hc hε in
/-- **Forms matched with the scaled rows stay matched** at the end. -/
theorem isMatchedForm_endJet {s : ExtSimplex l} (hu : ∀ b, 0 < u s b)
    {G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {β : Matrix (Fin j) (Fin (n + 1)) ℝ}
    (h : IsMatchedForm (scaledMeetRows hj G (fun b ↦ 2 * Real.log (u s b))
      (Γ.planeMatrix s + Γ.tiltMatrix s)) β (Γ.hessianMatrix s)) :
    IsMatchedForm (jetRows hj G (Γ.endJet c ε u s).1) (β * Γ.zoomMatrix s (ε s))
      (formMatrixOf (Γ.endJet c ε u s).2.2) := by
  rw [Γ.jetRows_endJet hT hend hu, Γ.formMatrixOf_endJet]
  exact h.smul_congr (Γ.isUnit_det_zoomMatrix s (hend s).pos.ne')
    (one_pos.trans (hend s).one_lt)

omit hc hε in
/-- **With scales matched at the centre they are jets of the meet.** -/
theorem isMeetJet_endJet {s : ExtSimplex l} (hu : ∀ b, 0 < u s b)
    (hm : ∃ β, ∀ i, IsMatchedForm (scaledMeetRows hj (g i) (fun b ↦ 2 * Real.log (u s b))
      (Γ.planeMatrix s + Γ.tiltMatrix s)) β (Γ.hessianMatrix s)) :
    IsMeetJet hj g (Γ.endJet c ε u s) := by
  obtain ⟨hc₁, hε₁, hfold, hother⟩ := hend s
  have hc₀ : 0 < c s := one_pos.trans hc₁
  refine ⟨endFactors_pos j hε₁ hu, ?_, fun v hv hn r hr ↦ ?_, fun v Y hne hY hrows hle r hr ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := hm
    exact ⟨β * Γ.zoomMatrix s (ε s), fun i ↦ Γ.isMatchedForm_endJet hT hend hu (hβ i)⟩
  · set w := Γ.zoomCoords s (ε s)⁻¹ v with hw
    have hw0 : w ≠ 0 := fun e ↦ hv (by rw [← Γ.zoomCoords_inv s hε₁.ne' v, ← hw, e, map_zero])
    have hwn : w ∈ Γ.negatives s := fun y hy ↦ by
      have h := hn y fun i hi ↦ by
        refine (mul_eq_zero.1 ?_).resolve_left (endFactors_pos j hε₁ hu i).ne'
        rw [Γ.endFactors_mul_endJet_row (hj := hj) hend hu y hi]
        exact hy i (by rw [morseWeight_row hj hi]; norm_num)
      rw [Γ.dotProduct_formMatrixOf_endJet, Γ.zoomCoords_of_mem_others hj s _ hy, map_smul,
        smul_eq_mul, mul_eq_zero, mul_eq_zero] at h
      exact (h.resolve_left hc₀.ne').resolve_left (inv_ne_zero hε₁.ne')
    have h := hfold w hw0 hwn r hr
    rw [Γ.frame_zoomCoords_row hj s _ v hr] at h
    rw [Γ.dotProduct_formMatrixOf_endJet, show (Γ.endJet c ε u s).2.1 r *
      (Γ.endJet c ε u s).1 v r = _ from Γ.endFactors_mul_endJet_row (hj := hj) hend hu v hr]
    exact h
  · set w := Γ.zoomCoords s (ε s)⁻¹ v with hw
    have hv : Γ.zoomCoords s (ε s) w = v := Γ.zoomCoords_inv s hε₁.ne' v
    rw [Γ.dotProduct_formMatrixOf_endJet] at hle
    have hH : Γ.hessian s 0 w w ≤ 6 * Y ^ 2 :=
      (le_total (Γ.hessian s 0 w w) 0).elim (fun h ↦ h.trans (by positivity))
        fun h ↦ (le_mul_of_one_le_left h hc₁.le).trans hle
    have hne' : (w, Y) ≠ 0 := fun e ↦ hne <| by
      obtain ⟨hw0, hY0⟩ := Prod.mk_eq_zero.1 e
      exact Prod.mk_eq_zero.2 ⟨by rw [← hv, hw0, map_zero], hY0⟩
    have key := hother w Y hne' hY (fun i hi ↦ by
      rw [Γ.frame_zoomCoords_row hj s _ v hi, ← Γ.endFactors_mul_endJet_row (hj := hj) hend hu v hi]
      exact hrows i hi) hH r hr
    have hoff : ¬ IsRowCoord k n j r.castSucc := fun h ↦ hr (by simpa using h.2.1)
    have e : ε s * Γ.frame s w r.castSucc = Γ.frame s v r.castSucc := by
      conv_rhs => rw [← hv, frame_zoomCoords, offRowScale, if_neg hoff]
    simp only [] at key
    rw [mul_add, e, show Γ.restSlope 0 s w = Γ.restSlope 0 s v from
      Γ.restSlope_zoomCoords hj hT s _ v] at key
    show |endFactors j ε u s r * (Γ.endJet c ε u s).1 v r| < Y
    rwa [Γ.endFactors_mul_endJet hε₁ hu]

omit hj hT in
/-- **The jets of the end move smoothly.** -/
theorem contDiff_endJet (hu : ∀ s b, 0 < u s b) (hus : ExtSimplex.IsSmooth u) :
    ContDiff ℝ ∞ fun y ↦ Γ.endJet c ε u (toSimplex y) := by
  have hf : ContDiff ℝ ∞ fun y ↦ endFactors j ε u (toSimplex y) := contDiff_pi.2 fun r ↦ by
    refine ContDiff.div ?_ (contDiff_pi.1 (contDiff_toSimplex_of_isSmooth hus) _) fun y ↦
      (hu _ _).ne'
    unfold offRowScale
    split_ifs
    exacts [contDiff_const, (contDiff_toSimplex_of_isSmooth hε)]
  have hi : ContDiff ℝ ∞ fun y ↦ (endFactors j ε u (toSimplex y))⁻¹ :=
    contDiff_pi.2 fun r ↦ (contDiff_pi.1 hf r).inv fun y ↦
      (endFactors_pos j (hend _).pos (hu _) r).ne'
  have hZ := Γ.contDiff_zoomCoords (Y := Fin (l + 1) → ℝ)
    ((contDiff_const.add (contDiff_const.mul (contDiff_toSimplex_of_isSmooth hε))).inv
      fun y ↦ (zoomScale_pos (fun s ↦ (hend s).pos) 1 (toSimplex y)).ne') contDiff_id
  exact (((ContinuousLinearMap.mul ℝ (Fin (k + n) → ℝ)).contDiff.comp hi).clm_comp
    ((contDiff_const (c := horizontal k n)).clm_comp (Γ.contDiff_frame.add
      ((contDiff_toSimplex_of_isSmooth hε).smul Γ.contDiff_restSlope_zero)))).prodMk
    (hf.prodMk (((contDiff_const.add (contDiff_const.mul (contDiff_toSimplex_of_isSmooth hc)))).smul
      (((ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) ℝ).flip.contDiff.comp
        hZ).clm_comp (Γ.contDiff_hessian_zero.clm_comp hZ))))

variable (hu : ∀ s b, 0 < u s b) (hus : ExtSimplex.IsSmooth u)
  (hm : ∀ s, ∃ β, ∀ i, IsMatchedForm (scaledMeetRows hj (g i) (fun b ↦ 2 * Real.log (u s b))
    (Γ.planeMatrix s + Γ.tiltMatrix s)) β (Γ.hessianMatrix s))

/-- **The family of jets of the end.** -/
def endFamily : JetFamily hj g l where
  jet := Γ.endJet c ε u
  smooth := ⟨fun y ↦ Γ.endJet c ε u (toSimplex y), Γ.contDiff_endJet hc hε hend hu hus,
    fun s ↦ by simp only [toSimplex_val]⟩
  isMeetJet s := Γ.isMeetJet_endJet hT hend (hu s) (hm s)
  injective s v w e := by
    have h : jetTangent (Γ.endJet c ε u s) v = jetTangent (Γ.endJet c ε u s) w := by
      rw [jetTangent, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e]
    rw [Γ.jetTangent_endJet (hend s).pos (hu s)] at h
    simpa [leftInverse_apply (Γ.injective_frame s), Γ.leftInverse_restSlope] using
      congrArg (leftInverse (Γ.frame s)) h

/-- Its planes. -/
theorem tangent_endFamily (s : ExtSimplex l) :
    (Γ.endFamily hT hc hε hend hu hus hm).tangent s = Γ.frame s + ε s • Γ.restSlope 0 s :=
  Γ.jetTangent_endJet (hend s).pos (hu s)

variable (hone : ∃ i, g i = 1)

include hone in
/-- **The companions of its planes are the planes of the saddle.** -/
theorem frame_endFamily (s : ExtSimplex l) :
    (Γ.endFamily hT hc hε hend hu hus hm).frame s = Γ.frame s := by
  set F := Γ.endFamily hT hc hε hend hu hus hm
  have hP := F.isRowPlane_planeOf hone s
  have htan : ∀ v, F.tangent s v = Γ.frame s v + ε s • Γ.restSlope 0 s v := fun v ↦ by
    rw [tangent_endFamily]
    rfl
  have hrow : ∀ v, rowProj k n j (F.tangent s v) = rowProj k n j (Γ.frame s v) := fun v ↦
    funext fun i ↦ by
      rw [rowProj_apply, rowProj_apply]
      split_ifs with hi
      · obtain ⟨r, rfl⟩ : ∃ r : Fin (k + n), r.castSucc = i := ⟨⟨i, hi.2.2⟩, rfl⟩
        simp [htan, Γ.restSlope_eq_zero_of_neg hj 0 v s (by simpa using hi.2.1)]
      · rfl
  refine ContinuousLinearMap.ext fun v ↦ ?_
  set y := v - Γ.rowCoords s v
  have hy : y ∈ Γ.others s := Γ.sub_rowCoords_mem_others hj s v
  set x := zeroRowProj j (F.planeOf s) (F.tangent s v)
  show rowProj k n j (F.tangent s v) + x = Γ.frame s v
  set z := Γ.frame s y with hz
  have htz : F.tangent s y = z := by rw [htan, hT s y hy, smul_zero, add_zero]
  have hz' : z = Γ.frame s v - rowProj k n j (Γ.frame s v) := by
    rw [hz, map_sub, frame_rowCoords]
  have hd : F.planeOf s (x - z) = x - z := by
    rw [map_sub, hP.apply_zeroRowProj, ← htz, F.planeOf_tangent]
  have hd0 : rowProj k n j (x - z) = 0 := by
    rw [map_sub, hP.rowProj_zeroRowProj, hz', map_sub, rowProj_rowProj, sub_self, sub_self]
  set y' := leftInverse (F.tangent s) (x - z)
  have hy' : Γ.frame s y' = x - z := by
    have hyo : y' ∈ Γ.others s := fun r hr ↦ by
      by_cases hrow' : k + n ≤ (r : ℕ) + j
      · have h := congrFun (hrow y') r.castSucc
        rw [show F.tangent s y' = x - z from hd, hd0, rowProj_apply,
          if_pos ⟨hj, by simpa using hrow', by simp⟩] at h
        exact h.symm
      · rw [morseWeight_other hj hrow'] at hr
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have h : F.tangent s y' = x - z := hd
    rwa [htan, hT s y' hyo, smul_zero, add_zero] at h
  have h1 := hP.sum_rowPlaneProj_mul_sub (F.planeOf_tangent s v) (x - z)
  rw [IsRowPlane.rowPlaneProj_of_mem hd hd0] at h1
  have h2 := sum_mul_eq_zero_of_leftInverse_eq_zero (Γ.injective_frame s)
    (w := ε s • Γ.restSlope 0 s v)
    (by rw [map_smul, Γ.leftInverse_restSlope, smul_zero]) y'
  rw [hy'] at h2
  have hsq : ∑ i, (x - z) i * (x - z) i = 0 := by
    have e : x - z = ε s • Γ.restSlope 0 s v -
        (F.tangent s v - rowPlaneProj j (F.planeOf s) (F.tangent s v)) := by
      show x - z = _ - (_ - (rowProj k n j (F.tangent s v) + x))
      rw [hrow, htan, hz']
      abel
    conv_lhs => enter [2, i, 2]; rw [e]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h1 h2 ⊢
    linarith
  have h0 : x - z = 0 := funext fun i ↦ mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).1 hsq i (Finset.mem_univ i))
  rw [hrow, sub_eq_zero.1 h0, hz']
  abel

/-- **The saddle of the jets of the end is the end of straightening.** -/
theorem saddle_endFamily :
    (Γ.endFamily hT hc hε hend hu hus hm).saddle hone =
      Γ.staged (Γ.zoomPath hj hT hc hε hend) (Progress.upTo l 5) := by
  have hf := Γ.frame_endFamily hT hc hε hend hu hus hm hone
  refine SaddleGraph.eq_of_data (funext fun s ↦ (Γ.centre_staged_upTo_five _ s).symm)
    (funext hf) (funext fun v ↦ funext fun s ↦ ?_)
  rw [rest_staged_upTo_five]
  show (Γ.endFamily hT hc hε hend hu hus hm).rest v s = _
  rw [JetFamily.rest, JetFamily.tilt, hf, tangent_endFamily, add_sub_cancel_left,
    JetFamily.form_apply, zoomPath_tilt, zoomScale_one]
  show _ = _ + (2⁻¹ * Γ.zoomForm c ε 1 s v v) • _
  rw [zoomForm_apply, zoomScale_one, show zoomFactor c 1 s = c s from zoomScale_one (ε := c) s,
    ← Γ.dotProduct_formMatrixOf_endJet (u := u)]
  rfl

end SaddleGraph

end TangleGeneral.Higher

end
