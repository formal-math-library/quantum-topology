import Canon.TangleGeneral.Higher.Proofs.Birth.CoordinateZoomGraph
import Canon.TangleGeneral.Higher.Proofs.Meets.EndStart
import Canon.TangleGeneral.Higher.Proofs.Meets.ReadEquivalence

/-!
# Frames between the turns after the zoom and those of the starts

A waiting turn carried along the factors of the squeeze left to run, as the zoom by the factors
leaves it, and the turn of a start of a long box of a meet, back along the squeezing path and then
along the sheared path, differ by the detour of the scaled squeezing path, which contracts.  Times
the factors which interpolate the two, the contracted detour is a homotopy of frames with fixed
ends.  Sheared by a differential after the moved projection it joins the two sheared turns.

## Main definitions

* `TangleGeneral.Higher.endFrame`: **the frames of the homotopy of sheared turns.**

## Main results

* `TangleGeneral.Higher.range_endFrame_zero`: it starts at the waiting turn with the factors.
* `TangleGeneral.Higher.endFrame_one`: it ends at the sheared turn of the start.
* `TangleGeneral.Higher.range_endFrame_start`, `endFrame_end`: the ends of the paths stay.
* `TangleGeneral.Higher.continuous_endFrame`: it moves continuously.
-/

open Function Set HigherBord
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

open StartChange (backTime onwardTime)

variable {k n : ℕ}

/-- **The factor left to run** of a factor. -/
def backStep (c : ℝ) (τ : I) : ℝ :=
  (1 + Real.smoothTransition (1 - (τ : ℝ)) * (c⁻¹ - 1))⁻¹

/-- It starts at the factor. -/
theorem backStep_zero (c : ℝ) : backStep c 0 = c := by
  simp [backStep, Real.smoothTransition.one]

/-- It ends at one. -/
theorem backStep_one (c : ℝ) : backStep c 1 = 1 := by
  simp [backStep, Real.smoothTransition.zero]

/-- It is that of a zoom. -/
theorem backFactor_eq_backStep {l : ℕ} (c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (w : Fin (l + 1) → ℝ) (τ : I) (i : Fin (k + (n + 1))) :
    backFactor c w τ i = backStep (c w i) τ :=
  rfl

/-- It is positive. -/
theorem backStep_pos {c : ℝ} (hc : 0 < c) (τ : I) : 0 < backStep c τ := by
  have h₀ := Real.smoothTransition.nonneg (1 - (τ : ℝ))
  have h₁ := Real.smoothTransition.le_one (1 - (τ : ℝ))
  refine inv_pos.2 ?_
  rcases h₀.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · nlinarith [mul_pos h (inv_pos.2 hc)]

variable {ι : Type*} [Finite ι] {p : Fin (n + 2)}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  (hone : ∃ a, g a = 1) (f : MeetStarts p g)

/-- The factors of the squeeze at a path. -/
def startScale (r : Fin (k + (n + 1))) : ℝ :=
  squeezeScale p (meetMap p hone (startDir f.1)) r

/-- They are positive. -/
theorem startScale_pos (r : Fin (k + (n + 1))) : 0 < startScale hone f r :=
  (exists_isRowPositive_meetMap hone f.2).choose_spec.squeezeScale_pos r

/-- **The factors of a stage**, between those left to run of the zoom and those of the detour. -/
def turnFactor (a τ : I) : Fin (k + (n + 1 + 1)) → ℝ :=
  Fin.snoc (fun r ↦ (1 - (a : ℝ)) * backStep (startScale hone f r) τ +
    (a : ℝ) * Real.exp ((backTime 1 τ : ℝ) * Real.log (startScale hone f r))) 1

/-- They are positive. -/
theorem turnFactor_pos (a τ : I) (i : Fin (k + (n + 1 + 1))) :
    0 < turnFactor hone f a τ i := by
  induction i using Fin.lastCases with
  | last => simp [turnFactor]
  | cast r =>
    have h₁ := backStep_pos (startScale_pos hone f r) τ
    have h₂ := Real.exp_pos ((backTime 1 τ : ℝ) * Real.log (startScale hone f r))
    simp only [turnFactor, Fin.snoc_castSucc]
    rcases a.2.1.eq_or_lt with h | h
    · simp [← h, h₁]
    · have := sub_nonneg.2 a.2.2
      nlinarith [mul_pos h h₂, mul_nonneg this h₁.le]

/-- **The factors before the projection of the differential.** -/
def slopeFactor (a τ : I) (r : Fin (k + (n + 1))) : ℝ :=
  (1 - (a : ℝ)) * (startScale hone f r / backStep (startScale hone f r) τ) + (a : ℝ)

/-- **The frames of the homotopy of sheared turns.** -/
def endFrame (φ : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) (a τ : I) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1 + 1)) → ℝ) :=
  (lineShear φ ((meetStartProjection p hone (startDir f.1)).comp
      (scaleCoords (slopeFactor hone f a τ))) τ).comp
    ((scaleCoords (turnFactor hone f a τ)).comp
      ((scaledMove hone).contractedDetour meetFrames_subset_rows ((unitInterval.symm a, f), τ)))

omit hone f in
/-- Shears of lines are injective. -/
theorem injective_lineShear (φ : (Fin (k + n) → ℝ) →L[ℝ] ℝ)
    (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (τ : I) :
    Injective (lineShear φ P τ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have h : horizontal k n v = 0 := funext fun i ↦ by
    simpa [lineShear, horizontal, lastUnit, Fin.castSucc_ne_last] using congrFun hv i.castSucc
  simpa [lineShear, h] using hv

omit hone f in
/-- Frames sheared after a diagonal map of nonzero factors are injective. -/
theorem injective_lineShear_comp {d : ℕ} {φ : (Fin (k + n) → ℝ) →L[ℝ] ℝ}
    {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} {τ : I} {e : Fin (k + (n + 1)) → ℝ}
    {A : (Fin d → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (he : ∀ i, e i ≠ 0) (hA : Injective A) :
    Injective ((lineShear φ P τ).comp ((scaleCoords e).comp A)) := fun _ _ h ↦
  hA (funext fun i ↦ mul_left_cancel₀ (he i)
    (by simpa using congrFun (injective_lineShear φ P τ h) i))

set_option maxRecDepth 1000 in
-- The paths with starts in a meet are subtypes nested deeper than the default.
/-- **The frames are injective.** -/
theorem injective_endFrame (φ : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) (a τ : I) :
    Injective (endFrame hone f φ a τ) := by
  unfold endFrame
  refine injective_lineShear_comp (fun i ↦ (turnFactor_pos hone f a τ i).ne') ?_
  exact ((scaledMove hone).contractedDetour_spec meetFrames_subset_rows f _).1 τ

/-- **The homotopy ends at the sheared turn of the start.** -/
theorem endFrame_one (φ : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) (τ : I) :
    endFrame hone f φ 1 τ =
      (lineShear φ (meetStartProjection p hone (startDir f.1)) τ).comp
        (meetStartTurn hone f τ) := by
  have h1 : scaleCoords (slopeFactor hone f 1 τ) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v ↦ funext fun r ↦ by simp [slopeFactor]
  have hP : (meetStartProjection p hone (startDir f.1)).comp
      (scaleCoords (slopeFactor hone f 1 τ)) =
        meetStartProjection p hone (startDir f.1) := by
    rw [h1, ContinuousLinearMap.comp_id]
  rw [endFrame, hP, unitInterval.symm_one, DetourMove.contractedDetour_eq, meetStartTurn]
  refine congrArg _ ?_
  split_ifs with h
  · refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simp [horizontalIncl]
    | cast r =>
      simp only [ContinuousLinearMap.comp_apply, scaleCoords_apply, Pi.mul_apply,
        DetourMove.contractedMove, DetourMove.sheared, Icc.coe_zero, sub_zero, one_smul,
        zero_smul, add_zero]
      have hi : ∀ y : Fin (k + (n + 1)) → ℝ, horizontalIncl k (n + 1) y r.castSucc = y r :=
        fun y ↦ by simp [horizontalIncl]
      rw [hi, hi]
      show turnFactor hone f 1 τ r.castSucc * horizontalScale hone f (backTime 1 τ : ℝ)
        (squeezePath p (meetMap p hone (startDir f.1)) (backTime 1 τ : ℝ) _) r = _
      rw [horizontalScale_apply, ← mul_assoc, turnFactor, Fin.snoc_castSucc, Icc.coe_one, sub_self,
        zero_mul, zero_add, one_mul, ← Real.exp_add, squeezeWeights, Fin.snoc_castSucc,
        startScale, show ∀ b x : ℝ, b * x + b * (-2 * x / 2) = 0 from fun b x ↦ by ring,
        Real.exp_zero, one_mul]
  · refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
    have hb : (backTime 1 τ : I) = 0 :=
      projIcc_of_le_left _ (by simp only [Icc.coe_one]; linarith [not_le.1 h])
    rw [ContinuousLinearMap.comp_apply, scaleCoords_apply, Pi.mul_apply, unitInterval.symm_zero]
    refine (congrArg (· * _) ?_).trans (one_mul _)
    induction i using Fin.lastCases with
    | last => simp [turnFactor]
    | cast r => simp [turnFactor, hb]

/-- The range of a composite with the same first map. -/
theorem range_comp_congr {a b c : ℕ} {L : (Fin b → ℝ) →L[ℝ] (Fin c → ℝ)}
    {A A' : (Fin a → ℝ) →L[ℝ] (Fin b → ℝ)}
    (h : LinearMap.range A.toLinearMap = LinearMap.range A'.toLinearMap) :
    LinearMap.range (L.comp A).toLinearMap = LinearMap.range (L.comp A').toLinearMap := by
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, LinearMap.range_comp, h]

omit [Finite ι] hone in
/-- The range of a change of basis of a start, horizontally. -/
theorem range_horizontalIncl_comp {C : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    (hC : Injective C) :
    LinearMap.range ((horizontalIncl k (n + 1)).comp ((startDir f.1).comp C)).toLinearMap =
      LinearMap.range (f.1.1 0).toLinearMap := by
  rw [← ContinuousLinearMap.comp_assoc, horizontalIncl_comp_startDir,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, LinearMap.range_eq_top.2
      (LinearMap.injective_iff_surjective (f := C.toLinearMap).1 hC), Submodule.map_top]

/-- The contracted detour spans the planes of the waiting path. -/
theorem range_contractedDetour_one (τ : I) :
    LinearMap.range ((scaledMove hone).contractedDetour meetFrames_subset_rows
        ((1, f), τ)).toLinearMap =
      LinearMap.range (f.1.1 (onwardTime 1 τ)).toLinearMap := by
  rw [DetourMove.contractedDetour_eq]
  split_ifs with h
  · obtain ⟨C, hC, hCe⟩ := exists_eq_comp_of_forall_mem_range
      (E := (scaledMove hone).contractedMove f ((1 : I) : ℝ) (backTime 1 τ))
      ((scaledMove hone).injective_contractedMove meetFrames_subset_rows f _ _)
      (injective_of_horizontalIncl (horizontalIncl_comp_startDir f.1 ▸ f.1.2.1 0)) fun v ↦ by
        obtain ⟨w, hw⟩ :=
          (scaledMove hone).exists_planarMove_eq meetFrames_subset_rows f (backTime 1 τ) v
        exact ⟨w, by simp [DetourMove.contractedMove, hw]⟩
    rw [hCe, range_horizontalIncl_comp f hC, show onwardTime 1 τ = 0 from
      projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
        (by simp only [Icc.coe_one]; linarith) (by norm_num))]
  · rw [unitInterval.symm_one, (rowShear p).restarted_zero]
    rfl

/-- **The homotopy starts at the waiting turn with the factors left to run**, after its shear. -/
theorem range_endFrame_zero (φ : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) (τ : I) :
    LinearMap.range (endFrame hone f φ 0 τ).toLinearMap =
      LinearMap.range ((lineShear φ ((meetStartProjection p hone (startDir f.1)).comp
          (scaleCoords fun r ↦ startScale hone f r /
            backStep (startScale hone f r) τ)) τ).comp
        ((scaleCoords (Fin.snoc (fun r ↦ backStep (startScale hone f r) τ) 1)).comp
          (f.1.1 (onwardTime 1 τ)))).toLinearMap := by
  have e₁ : slopeFactor hone f 0 τ =
      fun r ↦ startScale hone f r / backStep (startScale hone f r) τ :=
    funext fun r ↦ by simp [slopeFactor]
  have e₂ : turnFactor hone f 0 τ =
      Fin.snoc (fun r ↦ backStep (startScale hone f r) τ) 1 := by
    unfold turnFactor
    congr 1
    exact funext fun r ↦ by simp
  rw [endFrame, e₁, e₂, unitInterval.symm_zero]
  exact range_comp_congr (range_comp_congr (range_contractedDetour_one hone f τ))

/-- **At the start the planes stay.** -/
theorem range_endFrame_start (φ : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) (a : I) :
    LinearMap.range (endFrame hone f φ a 0).toLinearMap =
      LinearMap.range ((lineShear φ (meetStartProjection p hone (startDir f.1)) 0).comp
        ((scaleCoords (Fin.snoc (startScale hone f) 1)).comp (f.1.1 0))).toLinearMap := by
  have h1 : scaleCoords (slopeFactor hone f a 0) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v ↦ funext fun r ↦ by
      simp [slopeFactor, backStep_zero, div_self (startScale_pos hone f r).ne']
  have e₁ : (meetStartProjection p hone (startDir f.1)).comp
      (scaleCoords (slopeFactor hone f a 0)) =
        meetStartProjection p hone (startDir f.1) := by
    rw [h1, ContinuousLinearMap.comp_id]
  have e₂ : turnFactor hone f a 0 = Fin.snoc (startScale hone f) 1 := by
    unfold turnFactor
    congr 1
    funext r
    rw [backStep_zero, show (backTime 1 0 : I) = 1 by simp [backTime], Icc.coe_one, one_mul,
      Real.exp_log (startScale_pos hone f r)]
    ring
  rw [endFrame, e₁, e₂]
  refine range_comp_congr (range_comp_congr ?_)
  rw [DetourMove.contractedDetour_eq, if_pos (by simp), show (backTime 1 0 : I) = 1 by
    simp [backTime]]
  obtain ⟨C, hC, hCe⟩ := (scaledMove hone).exists_eq_comp_contractedMove meetFrames_subset_rows
    f (scaledMove_returns hone) (unitInterval.symm a : ℝ)
  rw [hCe, range_horizontalIncl_comp f hC]

/-- **At the end they are the frame of the last coordinates.** -/
theorem endFrame_end (φ : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) (a : I) :
    endFrame hone f φ a 1 = lastFrame k (n + 1) := by
  rw [endFrame, ((scaledMove hone).contractedDetour_spec meetFrames_subset_rows f _).2.2]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have e : scaleCoords (turnFactor hone f a 1) (lastFrame k (n + 1) v) =
      lastFrame k (n + 1) v := funext fun i ↦ by
    rw [scaleCoords_apply, Pi.mul_apply]
    induction i using Fin.lastCases with
    | last => simp [turnFactor]
    | cast r =>
      simp only [turnFactor, Fin.snoc_castSucc, backStep_one]
      rw [show (backTime 1 1 : I) = 0 from
        projIcc_of_le_left _ (by simp only [Icc.coe_one]; norm_num), Icc.coe_zero, zero_mul,
        Real.exp_zero]
      ring
  simp [lineShear, e]

omit f

/-- The moved projections depend continuously on the paths. -/
theorem continuous_meetStartProjection :
    Continuous fun f : MeetStarts p g ↦ meetStartProjection p hone (startDir f.1) := by
  have hS : Continuous fun f : MeetStarts p g ↦
      squeezeLinear p (meetMap p hone (startDir f.1)) :=
    continuous_iff_continuousAt.2 fun f ↦ ContinuousAt.comp (g := squeezeLinear p)
      (contDiffAt_squeezeLinear
        (exists_isRowPositive_meetMap hone f.2).choose_spec).continuousAt
      (continuous_meetMap_startDir hone).continuousAt
  have hD : Continuous fun f : MeetStarts p g ↦
      startDir f.1 + (1 : ℝ) • shearOf p (startDir f.1) :=
    (DetourMove.continuous_sheared (p := p) meetFrames_subset_rows).congr fun f ↦ by
      simp [DetourMove.sheared]
  have hL : Continuous fun f : MeetStarts p g ↦
      leftInverse (startDir f.1 + (1 : ℝ) • shearOf p (startDir f.1)) :=
    continuous_iff_continuousAt.2 fun f ↦ ContinuousAt.comp (g := leftInverse)
      (continuousAt_leftInverse (injective_add_smul_shearOf
        (injective_of_horizontalIncl (horizontalIncl_comp_startDir f.1 ▸ f.1.2.1 0)) 1))
      hD.continuousAt
  have hI : Continuous fun f : MeetStarts p g ↦
      Ring.inverse (squeezeLinear p (meetMap p hone (startDir f.1))) :=
    continuous_iff_continuousAt.2 fun f ↦ by
      refine ContinuousAt.comp (g := Ring.inverse) ?_ hS.continuousAt
      have hu := isUnit_squeezePath (exists_isRowPositive_meetMap hone f.2).choose_spec 1
      rw [squeezePath_one] at hu
      rw [← hu.unit_spec]
      exact NormedRing.inverse_continuousAt _
  exact (hS.clm_comp hD).clm_comp (hL.clm_comp hI)

set_option maxRecDepth 1000 in
-- The paths with starts in a meet are subtypes nested deeper than the default.
/-- **The frames move continuously.** -/
theorem continuous_endFrame :
    Continuous fun q : (MeetStarts p g × ((Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ)) × (I × I) ↦
      endFrame hone q.1.1 q.1.2 q.2.1 q.2.2 := by
  set Y := (MeetStarts p g × ((Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ)) × (I × I)
  have hc : ∀ r, Continuous fun q : Y ↦ startScale hone q.1.1 r := fun r ↦
    continuous_iff_continuousAt.2 fun q ↦ ContinuousAt.comp (g := fun A ↦ squeezeScale p A r)
      (f := fun q : Y ↦ meetMap p hone (startDir q.1.1.1))
      (contDiffAt_squeezeScale
        (exists_isRowPositive_meetMap hone q.1.1.2).choose_spec r).continuousAt
      ((continuous_meetMap_startDir hone).comp continuous_fst.fst).continuousAt
  have ha : Continuous fun q : Y ↦ (q.2.1 : ℝ) := continuous_subtype_val.comp continuous_snd.fst
  have hτ : Continuous fun q : Y ↦ (q.2.2 : ℝ) := continuous_subtype_val.comp continuous_snd.snd
  have hb : Continuous fun q : Y ↦ (backTime 1 q.2.2 : ℝ) :=
    continuous_subtype_val.comp ((continuous_projIcc.comp (by fun_prop :
      Continuous fun t : I ↦ ((1 : I) : ℝ) - 2 * (t : ℝ))).comp continuous_snd.snd)
  have hstep : ∀ r, Continuous fun q : Y ↦ backStep (startScale hone q.1.1 r) q.2.2 := fun r ↦ by
    simp only [backStep]
    refine (continuous_const.add ((Real.smoothTransition.continuous.comp
      (continuous_const.sub hτ)).mul (((hc r).inv₀ fun q ↦
        (startScale_pos hone q.1.1 r).ne').sub continuous_const))).inv₀ fun q ↦ ?_
    exact (inv_pos.1 (backStep_pos (startScale_pos hone q.1.1 r) q.2.2)).ne'
  have hS : Continuous fun q : Y ↦ scaleCoords (slopeFactor hone q.1.1 q.2.1 q.2.2) := by
    refine continuous_clm_apply.2 fun v ↦ continuous_pi fun r ↦ ?_
    simp only [scaleCoords_apply, Pi.mul_apply, slopeFactor]
    exact (((continuous_const.sub ha).mul ((hc r).div (hstep r) fun q ↦
      (backStep_pos (startScale_pos hone q.1.1 r) q.2.2).ne')).add ha).mul continuous_const
  have hT : Continuous fun q : Y ↦ scaleCoords (turnFactor hone q.1.1 q.2.1 q.2.2) := by
    refine continuous_clm_apply.2 fun v ↦ continuous_pi fun i ↦ ?_
    induction i using Fin.lastCases with
    | last => simpa [turnFactor] using continuous_const
    | cast r =>
      simp only [scaleCoords_apply, Pi.mul_apply, turnFactor, Fin.snoc_castSucc]
      exact (((continuous_const.sub ha).mul (hstep r)).add (ha.mul (Real.continuous_exp.comp
        (hb.mul ((hc r).log fun q ↦ (startScale_pos hone q.1.1 r).ne'))))).mul continuous_const
  have hG : Continuous fun q : Y ↦ (scaledMove hone).contractedDetour meetFrames_subset_rows
      ((unitInterval.symm q.2.1, q.1.1), q.2.2) :=
    Continuous.comp (g := fun x : (I × MeetStarts p g) × I ↦
        (scaledMove hone).contractedDetour meetFrames_subset_rows x)
      (f := fun q : Y ↦ ((unitInterval.symm q.2.1, q.1.1), q.2.2))
      ((scaledMove hone).continuous_contractedDetour meetFrames_subset_rows)
      (((unitInterval.continuous_symm.comp continuous_snd.fst).prodMk continuous_fst.fst).prodMk
        continuous_snd.snd)
  have hP : Continuous fun q : Y ↦ (meetStartProjection p hone (startDir q.1.1.1)).comp
      (scaleCoords (slopeFactor hone q.1.1 q.2.1 q.2.2)) :=
    ((continuous_meetStartProjection hone).comp continuous_fst.fst).clm_comp hS
  unfold endFrame lineShear
  exact (continuous_const.add (((ContinuousLinearMap.smulRightL ℝ (Fin (k + (n + 1 + 1)) → ℝ)
    (Fin (k + (n + 1 + 1)) → ℝ)).continuous.comp ((continuous_const.sub hτ).smul
      (continuous_fst.snd.clm_comp (hP.clm_comp continuous_const)))).clm_apply
        continuous_const)).clm_comp (hT.clm_comp hG)

end TangleGeneral.Higher

end
