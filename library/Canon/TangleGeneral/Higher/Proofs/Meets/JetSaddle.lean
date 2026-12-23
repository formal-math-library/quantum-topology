import Canon.TangleGeneral.Higher.Proofs.Meets.JetMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.RowFrameTilt
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotSides
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.ThinPlaced

/-!
# The saddles of the jets of a meet

A smooth family of jets gives planes with the factors undone, so a saddle at the origin over the
companions of these planes through the axes of the rows, tilted onto them, whose height is half
the form.  By the conditions of an end it is thin in selected standard intervals.

## Main definitions

* `TangleGeneral.Higher.JetFamily hj g l`: smooth families of jets.
* `TangleGeneral.Higher.JetFamily.tangent`: the planes with the factors undone.
* `TangleGeneral.Higher.JetFamily.saddle`: **their saddles.**

## Main results

* `TangleGeneral.Higher.JetFamily.isThin_saddle`: **they are thin in standard intervals.**
* `TangleGeneral.Higher.JetFamily.saddle_spatial`: naturality.
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle
open TangleGeneral.Generation (OffBoundary two_eq_len)
open scoped ContDiff

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j l m : ℕ} {ι : Type*}

/-- **Smooth families of jets of a meet**, over injective frames. -/
structure JetFamily (hj : j ≤ n) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (l : ℕ) where
  /-- The jets. -/
  jet : ExtSimplex l → JetData k n
  /-- They move smoothly. -/
  smooth : ExtSimplex.IsSmooth jet
  /-- They are jets of the meet. -/
  isMeetJet : ∀ s, IsMeetJet hj g (jet s)
  /-- The frames are injective. -/
  injective : ∀ s, Injective (jet s).1

namespace JetFamily

variable {hj : j ≤ n} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (z : JetFamily hj g l)

/-- The family over a map of vertices. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) : JetFamily hj g m where
  jet := z.jet ∘ ExtSimplex.map f
  smooth := z.smooth.comp_map f
  isMeetJet _ := z.isMeetJet _
  injective _ := z.injective _

/-- **The frames with the factors undone.** -/
def tangent (s : ExtSimplex l) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  jetTangent (z.jet s)

/-- Their horizontal values. -/
theorem tangent_castSucc (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) (r : Fin (k + n)) :
    z.tangent s v r.castSucc = (z.jet s).2.1 r * (z.jet s).1 v r :=
  jetTangent_castSucc _ v r

/-- They are horizontal. -/
theorem tangent_last (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    z.tangent s v (Fin.last (k + n)) = 0 :=
  jetTangent_last _ v

/-- They are frames. -/
theorem injective_tangent (s : ExtSimplex l) : Injective (z.tangent s) := fun v w e ↦
  z.injective s <| funext fun r ↦ mul_left_cancel₀ ((z.isMeetJet s).pos r).ne' <| by
    rw [← tangent_castSucc, ← tangent_castSucc, e]

/-- The projection onto their planes. -/
def planeOf (s : ExtSimplex l) : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (z.tangent s).comp (leftInverse (z.tangent s))

/-- It fixes the frame. -/
theorem planeOf_tangent (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    z.planeOf s (z.tangent s v) = z.tangent s v := by
  simp [planeOf, leftInverse_apply (z.injective_tangent s)]

variable (hone : ∃ i, g i = 1)

include hone in
/-- **The rows take all values on the planes.** -/
theorem isRowPlane_planeOf (s : ExtSimplex l) : IsRowPlane j (z.planeOf s) where
  idempotent w := z.planeOf_tangent s _
  symmetric u w := by
    have key : ∀ a b, ∑ i, z.planeOf s a i * (b - z.planeOf s b) i = 0 := fun a b ↦
      sum_mul_eq_zero_of_leftInverse_eq_zero (z.injective_tangent s)
        (by simp [planeOf, leftInverse_apply (z.injective_tangent s)]) _
    have h₁ := key u w
    have h₂ := key w u
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h₁ h₂
    rw [h₁, Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (z.planeOf s w i), h₂]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  last w := z.tangent_last s _
  exists_row w := by
    obtain ⟨v, hv⟩ := (z.isMeetJet s).exists_apply_row hone
      fun r ↦ w r.castSucc / (z.jet s).2.1 r
    refine ⟨z.tangent s v, z.planeOf_tangent s v, funext fun i ↦ ?_⟩
    simp only [rowProj_apply]
    split_ifs with hi
    · obtain ⟨r, rfl⟩ : ∃ r : Fin (k + n), r.castSucc = i := ⟨⟨i, hi.2.2⟩, rfl⟩
      rw [tangent_castSucc, hv r (by simpa using hi.2.1),
        mul_div_cancel₀ _ ((z.isMeetJet s).pos r).ne']
    · rfl

/-- The frames of the companions. -/
def frame (s : ExtSimplex l) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (rowPlaneProj j (z.planeOf s)).comp (z.tangent s)

/-- The tilts from them. -/
def tilt (s : ExtSimplex l) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  z.tangent s - z.frame s

section Companion

include hone

/-- The companions have the rows of the planes. -/
theorem frame_row (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) {r : Fin (k + n)}
    (hr : k + n ≤ (r : ℕ) + j) :
    z.frame s v r.castSucc = z.tangent s v r.castSucc := by
  have h := congrFun ((z.isRowPlane_planeOf hone s).rowProj_rowPlaneProj (z.tangent s v)) r.castSucc
  rwa [rowProj_apply, rowProj_apply, if_pos ⟨hj, by simpa using hr, by simp⟩,
    if_pos ⟨hj, by simpa using hr, by simp⟩] at h

/-- They are frames. -/
theorem injective_frame (s : ExtSimplex l) : Injective (z.frame s) :=
  (z.isRowPlane_planeOf hone s).injective_rowPlaneProj_comp (z.injective_tangent s)
    (z.planeOf_tangent s)

/-- The tilts have no coordinates in the companions. -/
theorem leftInverse_tilt (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    leftInverse (z.frame s) (z.tilt s v) = 0 := by
  rw [tilt, _root_.sub_apply, map_sub, sub_eq_zero]
  exact ((z.isRowPlane_planeOf hone s).leftInverse_rowPlaneProj (z.tangent s)
    (z.planeOf_tangent s v)).symm

/-- The tilts are horizontal. -/
theorem tilt_last (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    z.tilt s v (Fin.last (k + n)) = 0 := by
  simp [tilt, frame, z.tangent_last, (z.isRowPlane_planeOf hone s).rowPlaneProj_last]

end Companion

/-- The form of the height. -/
def form (s : ExtSimplex l) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • ((z.jet s).2.2 + (z.jet s).2.2.flip)

/-- It is that of its matrix. -/
theorem form_apply (s : ExtSimplex l) (u v : Fin (n + 1) → ℝ) :
    z.form s u v = u ⬝ᵥ formMatrixOf (z.jet s).2.2 *ᵥ v := by
  rw [← matrixForm_apply, show formMatrixOf (z.jet s).2.2 = Matrix.of fun a b ↦
      z.form s (Pi.single a 1) (Pi.single b 1) from Matrix.ext fun a b ↦ by
    simp [formMatrixOf, form, mul_add], matrixForm_of_apply_single]

/-- It is symmetric. -/
theorem form_symm (s : ExtSimplex l) (u v : Fin (n + 1) → ℝ) : z.form s u v = z.form s v u := by
  simp [form, add_comm]

/-- The frames move smoothly. -/
theorem contDiff_tangent : ContDiff ℝ ∞ fun y ↦ z.tangent (toSimplex y) :=
  contDiff_const.clm_comp
    (((ContinuousLinearMap.mul ℝ (Fin (k + n) → ℝ)).contDiff.comp
      (contDiff_toSimplex_of_isSmooth z.smooth).snd.fst).clm_comp
        (contDiff_toSimplex_of_isSmooth z.smooth).fst)

include hone in
/-- So do those of the companions. -/
theorem contDiff_frame : ContDiff ℝ ∞ fun y ↦ z.frame (toSimplex y) :=
  contDiff_iff_contDiffAt.2 fun y ↦ by
    have hG := z.contDiff_tangent.contDiffAt (x := y)
    have hP : ContDiffAt ℝ ∞ (fun y ↦ z.planeOf (toSimplex y)) y :=
      hG.clm_comp (ContDiffAt.comp (g := leftInverse) (f := fun y ↦ z.tangent (toSimplex y)) y
        (contDiffAt_leftInverse (z.injective_tangent _)) hG)
    exact (ContDiffAt.comp (g := rowPlaneProj j) (f := fun y ↦ z.planeOf (toSimplex y)) y
      ((z.isRowPlane_planeOf hone _).contDiffAt_rowPlaneProj) hP).clm_comp hG

/-- The forms move smoothly. -/
theorem contDiff_form : ContDiff ℝ ∞ fun y ↦ z.form (toSimplex y) :=
  ((contDiff_toSimplex_of_isSmooth z.smooth).snd.snd.add
    ((ContinuousLinearMap.flipₗᵢ ℝ (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ) ℝ
      ).toContinuousLinearEquiv.contDiff.comp
        (contDiff_toSimplex_of_isSmooth z.smooth).snd.snd)).const_smul _

/-- The displacements. -/
def rest (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  z.tilt s v + (2⁻¹ * z.form s v v) • lastUnit k n

section Height

include hone

/-- The height. -/
theorem rest_last (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    z.rest v s (Fin.last (k + n)) = 2⁻¹ * z.form s v v := by
  simp [rest, z.tilt_last hone, lastUnit]

/-- The differential of the height. -/
theorem fderiv_rest_last (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    fderiv ℝ (fun w ↦ z.rest w s (Fin.last (k + n))) v = z.form s v := by
  simp only [z.rest_last hone]
  have h := ((z.form s).hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) v)
  refine ((h.const_mul (2⁻¹ : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)).fderiv
  have := z.form_symm s w v
  simp [this]
  ring

/-- The vectors with vanishing rows. -/
theorem rows_eq_zero (s : ExtSimplex l) {v : Fin (n + 1) → ℝ}
    (hv : ∀ r, morseWeight k n j r < 0 → z.frame s v r.castSucc = 0) {r : Fin (k + n)}
    (hr : k + n ≤ (r : ℕ) + j) : (z.jet s).1 v r = 0 := by
  have h := hv r (by rw [morseWeight_row hj hr]; norm_num)
  rw [z.frame_row hone s v hr, z.tangent_castSucc] at h
  exact (mul_eq_zero.1 h).resolve_left ((z.isMeetJet s).pos r).ne'

/-- The form is negative on their orthogonal. -/
theorem form_neg (s : ExtSimplex l) {v : Fin (n + 1) → ℝ} (hv : v ≠ 0)
    (horth : ∀ y, (∀ r, morseWeight k n j r < 0 → z.frame s y r.castSucc = 0) →
      z.form s v y = 0) : z.form s v v < 0 := by
  rw [form_apply]
  refine (z.isMeetJet s).form_neg hone hv fun y hy ↦ ?_
  rw [← form_apply]
  refine horth y fun r hr ↦ ?_
  by_cases hrow : k + n ≤ (r : ℕ) + j
  · rw [z.frame_row hone s y hrow, z.tangent_castSucc, hy r hrow, mul_zero]
  · rw [morseWeight_other hj hrow] at hr
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

end Height

/-- **The saddle of the jets.** -/
def saddle : SaddleGraph k n j l where
  centre _ := 0
  frame := z.frame
  rest := z.rest
  smooth_centre _ := ExtSimplex.isSmooth_const 0
  smooth_frame := ⟨fun y ↦ z.frame (toSimplex y), z.contDiff_frame hone,
    fun s ↦ by simp only [toSimplex_val]⟩
  injective_frame := z.injective_frame hone
  frame_last s v := (z.isRowPlane_planeOf hone s).rowPlaneProj_last _
  exists_row_axis s _ r hr := by
    obtain ⟨u, hu, hax⟩ := (z.isRowPlane_planeOf hone s).exists_axis (i := r.castSucc)
      ⟨hj, by simpa using hr, by simp⟩
    refine ⟨leftInverse (z.tangent s) u, Eq.trans ?_ hax⟩
    exact congrArg (rowPlaneProj j (z.planeOf s)) hu
  contDiff_rest := (((z.contDiff_tangent.sub (z.contDiff_frame hone)).comp contDiff_snd).clm_apply
    contDiff_fst).add ((contDiff_const.mul ((((z.contDiff_form).comp contDiff_snd).clm_apply
      contDiff_fst).clm_apply contDiff_fst)).smul contDiff_const)
  leftInverse_rest s v := by
    simp [rest, z.leftInverse_tilt hone, leftInverse_lastUnit_of_last
      (show ∀ w, z.frame s w (Fin.last (k + n)) = 0 from fun w ↦
        (z.isRowPlane_planeOf hone s).rowPlaneProj_last _)]
  rest_zero s := by simp [rest]
  fderiv_last_zero s := by rw [z.fderiv_rest_last hone, map_zero]
  hessian_pos s v y hy hrow := by
    rw [show (fderiv ℝ fun w ↦ z.rest w s (Fin.last (k + n))) = z.form s from
      funext fun w ↦ z.fderiv_rest_last hone w s, (z.form s).fderiv, form_apply]
    exact (z.isMeetJet s).form_pos hone hy fun r hr ↦ z.rows_eq_zero hone s hrow hr
  hessian_neg s v y hy horth := by
    simp only [show (fderiv ℝ fun w ↦ z.rest w s (Fin.last (k + n))) = z.form s from
      funext fun w ↦ z.fderiv_rest_last hone w s, (z.form s).fderiv] at horth ⊢
    exact z.form_neg hone s hy horth

/-- Its frame and tilt give the plane. -/
theorem frame_add_tilt (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    (z.saddle hone).frame s v + z.tilt s v = z.tangent s v := by
  show z.frame s v + _ = _
  simp [tilt]

/-- The differential of its displacements. -/
theorem restSlope_saddle (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    (z.saddle hone).restSlope v s = z.tilt s + (z.form s v).smulRight (lastUnit k n) := by
  have h := ((z.form s).hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id (𝕜 := ℝ) v)
  refine ((z.tilt s).hasFDerivAt.add ((h.const_mul (2⁻¹ : ℝ)).smul_const _)).fderiv.trans ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have := z.form_symm s w v
  simp [this]
  rw [← add_mul]
  norm_num

/-- At the centre it is the tilt. -/
theorem restSlope_zero_saddle (s : ExtSimplex l) : (z.saddle hone).restSlope 0 s = z.tilt s := by
  rw [restSlope_saddle]
  simp

/-- Its Hessian is the form. -/
theorem hessian_saddle (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    (z.saddle hone).hessian s v = z.form s := by
  show fderiv ℝ (fderiv ℝ fun w ↦ z.rest w s (Fin.last (k + n))) v = _
  rw [show (fderiv ℝ fun w ↦ z.rest w s (Fin.last (k + n))) = z.form s from
    funext fun w ↦ z.fderiv_rest_last hone w s, (z.form s).fderiv]

/-- The matrix of its Hessian. -/
theorem hessianMatrix_saddle (s : ExtSimplex l) :
    (z.saddle hone).hessianMatrix s = formMatrixOf (z.jet s).2.2 := by
  ext a b
  rw [SaddleGraph.hessianMatrix, Matrix.of_apply, hessian_saddle]
  simp [formMatrixOf, form, mul_add]

/-- The matrix of its tangent plane at the centre. -/
theorem planeMatrix_add_tiltMatrix_saddle (s : ExtSimplex l) :
    (z.saddle hone).planeMatrix s + (z.saddle hone).tiltMatrix s =
      (z.tangent s).toLinearMap.toMatrix' := by
  rw [SaddleGraph.planeMatrix, SaddleGraph.tiltMatrix, restSlope_zero_saddle, ← map_add]
  exact congrArg _ (LinearMap.ext (z.frame_add_tilt hone s))

/-- The saddle is the end of its constant path. -/
def constPath : (z.saddle hone).StraightPath where
  tilt _ := z.tilt
  form _ := z.form
  contDiff_tilt := (z.contDiff_tangent.sub (z.contDiff_frame hone)).comp contDiff_snd
  contDiff_form := z.contDiff_form.comp contDiff_snd
  leftInverse_tilt _ := z.leftInverse_tilt hone
  tilt_last _ := z.tilt_last hone
  form_symm _ := z.form_symm
  form_pos _ s y hy hrow := by
    rw [form_apply]
    exact (z.isMeetJet s).form_pos hone hy fun r hr ↦ z.rows_eq_zero hone s hrow hr
  form_neg _ s _ hy horth := z.form_neg hone s hy horth
  tilt_zero s := (z.restSlope_zero_saddle hone s).symm
  form_zero s := (z.hessian_saddle hone s 0).symm
  end_other _ s v Y hY hrows hh r hr := by
    rw [form_apply] at hh
    have := (z.isMeetJet s).other v Y (fun e ↦ hY.ne' (congrArg Prod.snd e)) hY.le
      (fun i hi ↦ by
        rw [← z.tangent_castSucc, ← z.frame_row hone s v hi]
        exact hrows i hi) (by linarith) r hr
    rwa [← z.tangent_castSucc, ← z.frame_add_tilt hone s v] at this
  end_fold _ s v hv i hi := by
    rw [show (z.saddle hone).frame s v i.castSucc = z.tangent s v i.castSucc from
      z.frame_row hone s v hi, z.tangent_castSucc, form_apply]
    rcases eq_or_ne v 0 with rfl | h0
    · simp
    have := (z.isMeetJet s).fold v h0 (fun y hy ↦ by
      rw [← form_apply]
      refine hv y fun r hr ↦ ?_
      by_cases hrow : k + n ≤ (r : ℕ) + j
      · show z.frame s y r.castSucc = 0
        rw [z.frame_row hone s y hrow, z.tangent_castSucc, hy r hrow, mul_zero]
      · rw [morseWeight_other hj hrow] at hr
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) i hi
    linarith

/-- It is the last stage of this path. -/
theorem staged_constPath :
    (z.saddle hone).staged (z.constPath hone) (Progress.upTo l 5) = z.saddle hone :=
  SaddleGraph.eq_of_data
    (funext fun s ↦ (z.saddle hone).centre_staged_upTo_five (z.constPath hone) s) rfl
    (funext fun v ↦ funext fun s ↦
      (z.saddle hone).rest_staged_upTo_five (z.constPath hone) v s)

variable {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : K.unop ⟶ HigherCat.cellIndex (k + (n + 1)) (k + (n + 1)))

/-- The selected standard intervals. -/
abbrev slotIntervals (t : K.unop ⟶ HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) (l : ℕ) :
    ∀ i : Fin (k + (n + 1)), IntSimplex (K.unop i).len l :=
  fun i ↦ (standardIntervals (capLengths k n i) l).reindex (t i).toOrderHom

/-- They are on their sides of the origin. -/
theorem isStandardSide_slotIntervals (s : ExtSimplex l) :
    IsStandardSide (d := k + n) (slotIntervals t l) (slotIntervals t l) 0 s := by
  have hv : ∀ i a, (((t i).toOrderHom a : ℕ) : ℝ) = 0 ∨ (((t i).toOrderHom a : ℕ) : ℝ) = 1 :=
    fun i a ↦ by
      have := ((t i).toOrderHom a).isLt
      have := two_eq_len (N := k + (n + 1)) i
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1
        (show ((t i).toOrderHom a : ℕ) ≤ 1 by omega) with h | h <;> simp [h]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i a ↦ ?_⟩
  · show -3 ≤ 4 * (((t i).toOrderHom 0 : ℕ) : ℝ) - 3
    rcases hv i 0 with h | h <;> rw [h] <;> norm_num
  · show 4 * (((t i).toOrderHom (Fin.last _) : ℕ) : ℝ) - 1 ≤ 3
    rcases hv i (Fin.last _) with h | h <;> rw [h] <;> norm_num
  · show (4 * (((t i).toOrderHom a : ℕ) : ℝ) - 1 < 0 ∧ 4 * (((t i).toOrderHom a : ℕ) : ℝ) - 1 ≤ -1)
      ∨ (0 < 4 * (((t i).toOrderHom a : ℕ) : ℝ) - 3 ∧ 1 ≤ 4 * (((t i).toOrderHom a : ℕ) : ℝ) - 3)
    rcases hv i a with h | h <;> rw [h]
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)

/-- **The saddle is thin in the selected standard intervals** where the origin is in their box. -/
theorem isThin_saddle (hbox : ∀ s, ((0 : Fin (k + (n + 1)) → ℝ), s) ∈
    boxFamily (slotIntervals t l)) :
    (z.saddle hone).IsThin (slotIntervals t l) := by
  have hJ := fun s : ExtSimplex l ↦ isStandardSide_slotIntervals (k := k) (n := n) t s
  have h := SaddleGraph.isThin_staged (Γ := z.saddle hone) (P := z.constPath hone)
    (ξ := Progress.upTo l 5) (I := slotIntervals t l) (J := slotIntervals t l)
    (ρ := fun _ ↦ 1) hj (fun s ↦ ⟨3, 1, 1, 3, ?_⟩) hJ
  · have e : movedIntervals (Progress.upTo l 5) (slotIntervals t l) (slotIntervals t l) =
        slotIntervals t l := funext fun i ↦ by
      simp only [movedIntervals]
      split_ifs <;> exact IntSimplex.ext
        (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])
        (funext fun a ↦ funext fun s ↦ by simp [blendIntervals, Progress.upTo])
    rwa [z.staged_constPath hone, e] at h
  have hθ : (Progress.upTo l 5).step 4 s ≠ 0 := by simp [Progress.upTo]
  refine ⟨⟨hbox s, fun r _ ↦ ?_, ?_, fun r _ a ↦ ?_, fun r _ a ↦ ?_, fun a ↦ ?_⟩,
    ⟨one_pos, one_pos⟩, by norm_num, ⟨by norm_num, by norm_num⟩, fun h ↦ absurd h hθ,
    fun h ↦ absurd h hθ⟩
  · obtain ⟨h₁, h₂⟩ := (hJ s).le_three r.castSucc
    exact ⟨by simpa [saddle] using h₁, by simpa [saddle] using h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hJ s).le_three (Fin.last (k + n))
    exact ⟨by simpa [saddle] using h₁, by simpa [saddle] using h₂⟩
  · exact ((hJ s).side r.castSucc a).imp (fun h ↦ by simpa [saddle] using h.2)
      fun h ↦ by simpa [saddle] using h.2
  · exact ((hJ s).side r.castSucc a).imp (fun h ↦ by simpa [saddle] using h.2)
      fun h ↦ by simpa [saddle] using h.2
  · exact ((hJ s).side (Fin.last (k + n)) a).imp And.left And.left

/-- **The saddles are natural.** -/
theorem saddle_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (z.saddle hone).spatial f = (z.spatial f).saddle hone :=
  rfl

end JetFamily

end TangleGeneral.Higher

end
