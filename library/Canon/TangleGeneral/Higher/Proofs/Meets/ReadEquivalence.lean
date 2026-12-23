import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPath
import Canon.TangleGeneral.Higher.Proofs.Meets.MemberReading
import Canon.TangleGeneral.Higher.Proofs.Meets.RowContraction

/-!
# The moved models of a meet read all its turns

Over the parameters of a meet the moved configurations turn as detours: out to the sheared plane,
back along the squeezing path and then along the parameter.  Scaled by the weights of their marks
the detours return to the planes of the parameters, so they contract, and the scaled turns are
homotopic to the planes of the parameters, which model all turns from the frames of the meet.

## Main definitions

* `TangleGeneral.Higher.squeezeMove`, `scaledMove`: the squeezing paths and those scaled.
* `TangleGeneral.Higher.fadedPath`: the detours of the squeezing paths, the scales fading.

## Main results

* `TangleGeneral.Higher.scaledMove_returns`: **the scaled squeeze returns to the plane.**
* `TangleGeneral.Higher.homotopic_scaledRead`: the scaled turns are homotopic to the planes.
* `TangleGeneral.Higher.isWeakEquivalence_scaledReadIn_meet`: **they read all turns of the meet.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle HigherCat
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- Scaling a horizontal vector scales its coordinates. -/
theorem weightScale_horizontalIncl (u : ℝ) (w : Fin (k + (n + 1)) → ℝ) (y : Fin (k + n) → ℝ) :
    weightScale u w (horizontalIncl k n y) =
      horizontalIncl k n (fun r ↦ Real.exp (u * (w r.castSucc / 2)) * y r) := by
  refine funext (Fin.lastCases ?_ fun r ↦ ?_) <;> simp [horizontalIncl]

/-- No scaling changes nothing. -/
theorem weightScale_zero (w : Fin (k + (n + 1)) → ℝ) :
    weightScale 0 w = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v ↦ funext fun a ↦ ?_
  simp

/-- **Scaling the turn of frames is taking the turn of the scaled frames.** -/
theorem normalTurn_plane (w : Fin (k + (n + 1)) → ℝ) (f : CapFrames k n) :
    normalTurn (w, CapFrames.plane f) = CapFrames.plane (scaledFrames (w, f)) := by
  refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
  show normalPlaneOf ((scaledFrames (w, f.lift)).2.1 t) =
    normalPlaneOf ((scaledFrames (w, f)).2.1 t)
  have hC := f.injective_change t
  have e : (scaledFrames (w, f)).1 t = ((scaledFrames (w, f.lift)).1 t).comp (f.change t) :=
    ContinuousLinearMap.ext fun v ↦ by
      show weightScale (1 - (t : ℝ)) w (f.1 t v) =
        weightScale (1 - (t : ℝ)) w (f.lift.1 t (f.change t v))
      rw [f.lift_change]
  exact ((normalPlaneOf_congr e).trans (normalPlaneOf_comp_eq ((scaledFrames (w, f.lift)).2.1 t) hC
    (((scaledFrames (w, f.lift)).2.1 t).comp hC))).symm

open StartChange (backTime onwardTime) in
/-- The frames of a member moved to the last stage: the path back, then those of the member. -/
theorem Member.turnFrames_linearImage_one {l : ℕ} (M : Member k n l)
    (A : (Fin (l + 1) → ℝ) × ℝ → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hu : ∀ w, IsUnit (A w)) (h₀ : ∀ y, A (y, 0) = 1)
    (s : ExtSimplex l) (t : I) :
    ((M.linearImage A (u := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) hA hu h₀
        contDiff_const).turnFrames s).1 t =
      (M.turnFrames s).1 (onwardTime 1 t) + (horizontalIncl k n).comp
        ((A (s.1, (backTime 1 t : ℝ)) - 1).comp (M.dir s.1)) :=
  rfl

variable {ι : Type*} [Finite ι] {p : Fin (n + 2)}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

omit [Finite ι] in
/-- The frames of a meet are onto the rows. -/
theorem meetFrames_subset_rows : meetFrames p g ⊆ {L | IsOntoRows p L} :=
  fun _ h ↦ h.1

variable (hone : ∃ a, g a = 1)

/-- The paths of frames from the starts of a meet. -/
abbrev MeetStarts (p : Fin (n + 2))
    (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) :=
  {f : CapFrames k (n + 1) // startDir f ∈ meetFrames p g}

/-- The chosen map depends continuously on the paths. -/
theorem continuous_meetMap_startDir :
    Continuous fun f : MeetStarts p g ↦ meetMap p hone (startDir f.1) :=
  (contDiffOn_meetMap hone).continuousOn.comp_continuous
    (startDir.continuous.comp continuous_subtype_val) fun f ↦ f.2

/-- So do its weights. -/
theorem continuous_squeezeWeights_startDir :
    Continuous fun f : MeetStarts p g ↦ squeezeWeights p (meetMap p hone (startDir f.1)) :=
  (continuousOn_squeezeWeights_meetMap hone).comp_continuous
    (startDir.continuous.comp continuous_subtype_val) fun f ↦ f.2

/-- Vectors without rows stay so under the squeezing path. -/
theorem exists_squeezePath_eq_smul {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {δ : ℝ} (h : IsRowPositive p A δ) {z : Fin (k + (n + 1)) → ℝ} (hz : readRows p z = 0) (t : ℝ) :
    ∃ c : ℝ, squeezePath p A t z = c • z := by
  have hrow : ∀ r, IsRow p r → z r = 0 := fun r hr ↦ by
    rw [← readRows_rowCoord hr z, hz]
    rfl
  refine ⟨(1 - Real.smoothTransition (2 * t)) + Real.smoothTransition (2 * t) *
    ((1 + shiftBound (segmentStage A t) * preimageBound p (segmentStage A t))⁻¹ *
      ((1 - Real.smoothTransition (2 * t - 1)) + Real.smoothTransition (2 * t - 1) * δ)),
    funext fun r ↦ ?_⟩
  show (1 - Real.smoothTransition (2 * t)) * z r +
    Real.smoothTransition (2 * t) * squeezeLinear p (segmentStage A t) z r = _
  rw [squeezeLinear_of_rows (h.segmentStage t) hrow r]
  by_cases hr : IsRow p r
  · simp [hrow r hr]
  · simp only [squeezeScale, if_neg hr, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The squeezing paths of the chosen maps**, along the paths of frames of the meet. -/
def squeezeMove : DetourMove p (meetFrames p g) where
  map := ⟨fun q : MeetStarts p g × I ↦
      squeezePath p (meetMap p hone (startDir q.1.1)) (q.2 : ℝ), by
    have hA : Continuous fun q : MeetStarts p g × I ↦ meetMap p hone (startDir q.1.1) :=
      (continuous_meetMap_startDir hone).comp continuous_fst
    have ht : Continuous fun q : MeetStarts p g × I ↦ (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hs : Continuous fun q : MeetStarts p g × I ↦ Real.smoothTransition (2 * (q.2 : ℝ)) :=
      Real.smoothTransition.continuous.comp (continuous_const.mul ht)
    have hs' : Continuous fun q : MeetStarts p g × I ↦ Real.smoothTransition (2 * (q.2 : ℝ) - 1) :=
      Real.smoothTransition.continuous.comp ((continuous_const.mul ht).sub continuous_const)
    have hB : Continuous fun q : MeetStarts p g × I ↦
        segmentStage (meetMap p hone (startDir q.1.1)) (q.2 : ℝ) := by
      unfold segmentStage
      exact (Continuous.smul (continuous_const.sub hs') continuous_const).add
        (Continuous.smul hs' hA)
    have hL : Continuous fun q : MeetStarts p g × I ↦
        squeezeLinear p (segmentStage (meetMap p hone (startDir q.1.1)) (q.2 : ℝ)) :=
      continuous_iff_continuousAt.2 fun q ↦ ContinuousAt.comp (g := squeezeLinear p)
        (f := fun q : MeetStarts p g × I ↦
          segmentStage (meetMap p hone (startDir q.1.1)) (q.2 : ℝ))
        (contDiffAt_squeezeLinear ((exists_isRowPositive_meetMap hone
          q.1.2).choose_spec.segmentStage _)).continuousAt hB.continuousAt
    unfold squeezePath
    exact (Continuous.smul (continuous_const.sub hs) continuous_const).add
      (Continuous.smul hs hL)⟩
  apply_zero f := squeezePath_zero _
  injective q := (ContinuousLinearMap.isUnit_iff_bijective.1
    (isUnit_squeezePath (exists_isRowPositive_meetMap hone q.1.2).choose_spec _)).1
  map_of_rows q z hz :=
    exists_squeezePath_eq_smul (exists_isRowPositive_meetMap hone q.1.2).choose_spec hz _

/-- Their values. -/
theorem squeezeMove_map (f : MeetStarts p g) (τ : I) :
    (squeezeMove hone).map (f, τ) = squeezePath p (meetMap p hone (startDir f.1)) (τ : ℝ) :=
  rfl

/-- The scales of the horizontal coordinates. -/
def horizontalScale (f : MeetStarts p g) (τ : ℝ) :
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ Real.exp
    (τ * (squeezeWeights p (meetMap p hone (startDir f.1)) r.castSucc / 2)) •
      ContinuousLinearMap.proj r

/-- Their values. -/
theorem horizontalScale_apply (f : MeetStarts p g) (τ : ℝ) (y : Fin (k + (n + 1)) → ℝ)
    (r : Fin (k + (n + 1))) :
    horizontalScale hone f τ y r =
      Real.exp (τ * (squeezeWeights p (meetMap p hone (startDir f.1)) r.castSucc / 2)) * y r := by
  simp [horizontalScale]

/-- **The squeezing paths scaled by their weights.** -/
def scaledMove : DetourMove p (meetFrames p g) where
  map := ⟨fun q : MeetStarts p g × I ↦
      (horizontalScale hone q.1 q.2).comp ((squeezeMove hone).map q), by
    refine Continuous.clm_comp (continuous_clm_apply.2 fun y ↦ continuous_pi fun r ↦ ?_)
      (squeezeMove hone).map.continuous
    simp only [horizontalScale_apply]
    exact (Real.continuous_exp.comp ((continuous_subtype_val.comp continuous_snd).mul
      (((continuous_apply _).comp ((continuous_squeezeWeights_startDir hone).comp
        continuous_fst)).div_const 2))).mul continuous_const⟩
  apply_zero f := ContinuousLinearMap.ext fun y ↦ funext fun r ↦ by
    simp [horizontalScale_apply, (squeezeMove hone).apply_zero f]
  injective q y y' h := (squeezeMove hone).injective q (funext fun r ↦
    mul_left_cancel₀ (Real.exp_pos (q.2 * (squeezeWeights p (meetMap p hone (startDir q.1.1))
      r.castSucc / 2))).ne' (by simpa [horizontalScale_apply] using congrFun h r))
  map_of_rows q z hz := by
    obtain ⟨c, hc⟩ := (squeezeMove hone).map_of_rows q z hz
    refine ⟨Real.exp ((q.2 : ℝ) * (-2 * Real.log (1 + shiftBound (meetMap p hone (startDir q.1.1))
      * preimageBound p (meetMap p hone (startDir q.1.1)))⁻¹ / 2)) * c, funext fun r ↦ ?_⟩
    show horizontalScale hone q.1 q.2 ((squeezeMove hone).map q z) r = _
    rw [hc, horizontalScale_apply, squeezeWeights, Fin.snoc_castSucc]
    by_cases hr : IsRow p r
    · have : z r = 0 := by rw [← readRows_rowCoord hr z, hz]; rfl
      simp [this]
    · simp only [squeezeScale, if_neg hr, Pi.smul_apply, smul_eq_mul]
      ring

/-- **The scaled squeeze returns to the plane of the start.** -/
theorem scaledMove_returns : (scaledMove (p := p) (g := g) hone).Returns := by
  intro f v
  obtain ⟨δ, h⟩ := exists_isRowPositive_meetMap hone f.2
  obtain ⟨a, ha⟩ := id hone
  set D := startDir f.1
  set y := D v + shearOf p D v with hy
  obtain ⟨w, -, hw, -⟩ := DetourMove.exists_offRowPart_sheared (V := meetFrames p g)
    meetFrames_subset_rows f v
  refine ⟨meetFraming hone D (slopeCoords p (axisShift (meetMap p hone D) y)) +
    meetMapFactor p hone D • w, ?_⟩
  have e : (scaledMove hone).map (f, 1) y =
      meetMap p hone D (axisShift (meetMap p hone D) y) := funext fun r ↦ by
    show horizontalScale hone f ((1 : I) : ℝ)
      (squeezePath p (meetMap p hone D) ((1 : I) : ℝ) y) r = _
    rw [Icc.coe_one, squeezePath_one, horizontalScale_apply, squeezeLinear_apply, one_mul,
      squeezeWeights, Fin.snoc_castSucc, show -2 * Real.log (squeezeScale p (meetMap p hone D) r)
        / 2 = -Real.log (squeezeScale p (meetMap p hone D) r) by ring, Real.exp_neg,
      Real.exp_log (h.squeezeScale_pos r), inv_mul_cancel_left₀ (h.squeezeScale_pos r).ne']
  have hw' : offRowPart p (axisShift (meetMap p hone D) y) = D w := Eq.trans (funext fun r ↦ by
    rw [offRowPart_apply, offRowPart_apply]
    split_ifs with hr
    · rfl
    · exact axisShift_apply_of_ne y fun e ↦ hr (e ▸ isRow_last p)) hw
  rw [e, meetMap, meetLinear, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← meetLinear, ← meetMap, hw']
  simp only [map_add, map_smul]

open StartChange (backTime onwardTime)

/-- The exponents between fading along the whole path and fading along the detour. -/
def fadeTime (a t : I) : ℝ :=
  (1 - (a : ℝ)) * (1 - (t : ℝ)) + (a : ℝ) * (backTime 1 t : ℝ)

/-- The detour of the squeezing paths, as a path of frames of a cap. -/
abbrev movedPath (f : MeetStarts p g) : CapFrames k (n + 1) :=
  (squeezeMove hone).contractedPath meetFrames_subset_rows (0, f)

/-- Its values. -/
theorem movedPath_apply (f : MeetStarts p g) (t : I) :
    (movedPath hone f).1 t =
      (squeezeMove hone).contractedDetour meetFrames_subset_rows ((0, f), t) :=
  (squeezeMove hone).contractedPath_apply meetFrames_subset_rows (0, f) t

/-- The frames of the detour of the squeezing paths, the scales fading. -/
def fadedFrame (q : (I × MeetStarts p g) × I) :
    (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1 + 1)) → ℝ) :=
  (weightScale (fadeTime q.1.1 q.2)
    (squeezeWeights p (meetMap p hone (startDir q.1.2.1)))).comp
      ((movedPath hone q.1.2).1 q.2)

/-- They move continuously. -/
theorem continuous_fadedFrame : Continuous (fadedFrame (p := p) (g := g) hone) := by
  have hM : Continuous fun f : MeetStarts p g ↦ (movedPath hone f).1 :=
    continuous_subtype_val.comp (((squeezeMove hone).contractedPath _).continuous.comp
      (continuous_const.prodMk continuous_id))
  refine Continuous.clm_comp (continuous_clm_apply.2 fun v ↦ continuous_pi fun r ↦ ?_)
    ((hM.comp continuous_fst.snd).eval continuous_snd)
  simp only [weightScale_apply, fadeTime, backTime]
  have hw := (continuous_apply r).comp ((continuous_squeezeWeights_startDir hone).comp
    (continuous_fst.snd : Continuous fun q : (I × MeetStarts p g) × I ↦ q.1.2))
  have hb : Continuous fun q : (I × MeetStarts p g) × I ↦
      ((projIcc 0 1 zero_le_one (((1 : I) : ℝ) - 2 * (q.2 : ℝ)) : I) : ℝ) :=
    continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  have ha : Continuous fun q : (I × MeetStarts p g) × I ↦ (q.1.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst.fst
  have ht : Continuous fun q : (I × MeetStarts p g) × I ↦ (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact (Real.continuous_exp.comp ((((continuous_const.sub ha).mul (continuous_const.sub ht)).add
    (ha.mul hb)).mul (hw.div_const 2))).mul continuous_const

/-- Their coordinates. -/
theorem fadedFrame_apply (q : I × MeetStarts p g) (t : I) (v : Fin (n + 2) → ℝ)
    (r : Fin (k + (n + 1 + 1))) :
    fadedFrame hone (q, t) v r = Real.exp (fadeTime q.1 t *
      (squeezeWeights p (meetMap p hone (startDir q.2.1)) r / 2)) *
        (movedPath hone q.2).1 t v r := by
  set w := squeezeWeights p (meetMap p hone (startDir q.2.1)) with hw
  have e : fadedFrame hone (q, t) = (weightScale (fadeTime q.1 t) w).comp
      ((movedPath hone q.2).1 t) := by unfold fadedFrame; rfl
  rw [e, ContinuousLinearMap.comp_apply]
  simp only [weightScale_apply]

/-- They are paths of frames of a cap. -/
theorem fadedFrame_spec (q : I × MeetStarts p g) :
    (∀ t, Function.Injective (fadedFrame hone (q, t))) ∧
      (∀ v, fadedFrame hone (q, 0) v (Fin.last (k + (n + 1))) = 0) ∧
      fadedFrame hone (q, 1) = lastFrame k (n + 1) := by
  refine ⟨fun t v v' h ↦ (movedPath hone q.2).2.1 t (funext fun r ↦ ?_), fun v ↦ ?_, ?_⟩
  · have e := congrFun h r
    rw [fadedFrame_apply, fadedFrame_apply] at e
    exact mul_left_cancel₀ (Real.exp_pos _).ne' e
  · rw [fadedFrame_apply, (movedPath hone q.2).2.2.1 v, mul_zero]
  · refine ContinuousLinearMap.ext fun v ↦ funext fun r ↦ ?_
    have h0 : fadeTime q.1 1 = 0 := by
      rw [fadeTime, show (backTime 1 1 : I) = 0 from
        projIcc_of_le_left _ (by simp only [Icc.coe_one]; norm_num)]
      simp
    rw [fadedFrame_apply, h0, zero_mul, Real.exp_zero, one_mul, (movedPath hone q.2).2.2.2]

/-- **The detours of the squeezing paths, the scales fading.** -/
def fadedPath : C(I × MeetStarts p g, CapFrames k (n + 1)) :=
  ⟨fun q ↦ ⟨ContinuousMap.curry ⟨fadedFrame (p := p) (g := g) hone, continuous_fadedFrame hone⟩ q,
      fadedFrame_spec hone q⟩,
    (map_continuous (ContinuousMap.curry
      ⟨fadedFrame (p := p) (g := g) hone, continuous_fadedFrame hone⟩)).subtype_mk _⟩

/-- Their values. -/
theorem fadedPath_apply (q : I × MeetStarts p g) (t : I) :
    (fadedPath hone q).1 t = fadedFrame hone (q, t) :=
  ContinuousMap.curry_apply _ q t

/-- Fading along the detour gives the detour of the scaled squeeze. -/
theorem fadedPath_one (f : MeetStarts p g) :
    fadedPath hone (1, f) =
      (scaledMove hone).contractedPath meetFrames_subset_rows (0, f) := by
  refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
  have hR : ((scaledMove hone).contractedPath meetFrames_subset_rows (0, f)).1 t =
      (scaledMove hone).contractedDetour meetFrames_subset_rows ((0, f), t) :=
    (scaledMove hone).contractedPath_apply meetFrames_subset_rows (0, f) t
  rw [fadedPath_apply, hR, fadedFrame, movedPath_apply, DetourMove.contractedDetour_eq,
    DetourMove.contractedDetour_eq,
    show fadeTime 1 t = (backTime 1 t : ℝ) by simp only [fadeTime, Icc.coe_one]; ring]
  split_ifs with h
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      weightScale_horizontalIncl, ContinuousLinearMap.comp_apply]
    refine congrArg _ (funext fun r ↦ ?_)
    simp [DetourMove.contractedMove, scaledMove, horizontalScale_apply]
  · rw [show (backTime 1 t : I) = 0 from projIcc_of_le_left _
      (by simp only [Icc.coe_one]; linarith [not_le.1 h]), Icc.coe_zero, weightScale_zero,
      ContinuousLinearMap.id_comp]

/-- Every stage starts at the scaled end of the squeezing path. -/
theorem startDir_fadedPath (q : I × MeetStarts p g) :
    startDir (fadedPath hone q) ∈ meetFrames p g := by
  have h1 : startDir (fadedPath hone q) = startDir (fadedPath hone ((1 : I), q.2)) := by
    show (horizontal k (n + 1)).comp (fadedFrame hone (q, 0)) =
      (horizontal k (n + 1)).comp (fadedFrame hone ((1, q.2), 0))
    rw [fadedFrame, fadedFrame]
    simp [fadeTime, backTime]
  rw [h1, fadedPath_one]
  exact (scaledMove hone).startDir_contractedPath meetFrames_subset_rows
    (fun _ _ hC ↦ mem_meetFrames_comp_iff hC) (scaledMove_returns hone) (0, q.2)

/-- **The scaled turns of the detours**, with the scales fading along the whole path. -/
def scaledRead : C(MeetStarts p g,
    {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p g}) :=
  (meetPlaneEquiv p g).toFun.comp ⟨fun f ↦ ⟨fadedPath hone (0, f),
      startDir_fadedPath hone (0, f)⟩,
    ((fadedPath hone).continuous.comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- **The scaled turns are homotopic to the planes.** -/
theorem homotopic_scaledRead :
    (scaledRead (p := p) (g := g) hone).Homotopic (meetPlaneEquiv p g).toFun := by
  refine ContinuousMap.Homotopic.trans ⟨{
    toContinuousMap := (meetPlaneEquiv p g).toFun.comp
      ⟨fun q ↦ ⟨fadedPath hone q, startDir_fadedPath hone q⟩,
        (fadedPath hone).continuous.subtype_mk _⟩
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun f ↦ ?_ }⟩ ((scaledMove hone).homotopic_plane_detourPath
      meetFrames_subset_rows (fun _ _ hC ↦ mem_meetFrames_comp_iff hC) (scaledMove_returns hone))
  exact congrArg (meetPlaneEquiv p g).toFun (Subtype.ext (fadedPath_one hone f))

/-- **The values of the scaled turns on the parameters are a weak equivalence.** -/
theorem isWeakEquivalence_scaledRead :
    Canon.IsWeakEquivalence ((meetFrameSet p g).ι ≫ extSing.map (scaledRead hone)) :=
  let e : ContinuousMap.HomotopyEquiv (MeetStarts p g)
      {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames p g} :=
    { toFun := scaledRead hone
      invFun := (meetPlaneEquiv p g).invFun
      left_inv := ((ContinuousMap.Homotopic.refl _).comp (homotopic_scaledRead hone)).trans
        (meetPlaneEquiv p g).left_inv
      right_inv := ((homotopic_scaledRead hone).comp (ContinuousMap.Homotopic.refl _)).trans
        (meetPlaneEquiv p g).right_inv }
  (hasSmoothing_startDirOn (isOpen_meetFrames p g)).isWeakEquivalence_smoothPart_ι.comp
    ((Bridge.isWeakEquivalence_iff _).2 (CobordismLow.isWeakEquivalence_extSing_map e))

/-- **The turns of a moved member scaled by the weights of its map** are those of the detour. -/
theorem normalTurn_meetPairFamily {L : SimplexCategoryᵒᵖ}
    (u : (meetFrameSet p g : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) :
    normalTurn (squeezeWeights p (meetMap p hone (startDir (smoothPoint u s).1)),
        CapFrames.plane (((meetPairFamily p hone).member u).turnFrames s)) =
      (scaledRead hone (smoothPoint u s)).1 := by
  show _ = CapFrames.plane (fadedPath hone (0, smoothPoint u s))
  rw [normalTurn_plane]
  refine congrArg CapFrames.plane (Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
  rw [fadedPath_apply, fadedFrame,
    show fadeTime 0 t = 1 - (t : ℝ) by simp only [fadeTime, Icc.coe_zero]; ring]
  refine Eq.trans (b := (weightScale (1 - (t : ℝ))
    (squeezeWeights p (meetMap p hone (startDir (smoothPoint u s).1)))).comp
      (((meetPairFamily p hone).member u).turnFrames s |>.1 t)) rfl (congrArg _ ?_)
  rw [movedPath_apply]
  let f := smoothPoint u s
  let R := (rowShear p).restarted ((1 : I), overRows meetFrames_subset_rows f)
  have hl : (((meetPairFamily p hone).member u).turnFrames s).1 t =
      (((pairFamily (meetInclusion p g) true).member u).turnFrames s).1 (onwardTime 1 t) +
        (horizontalIncl k (n + 1)).comp
          ((squeezePath p (meetValue hone u s.1) (backTime 1 t : ℝ) - 1).comp
            (((pairFamily (meetInclusion p g) true).member u).dir s.1)) :=
    Member.turnFrames_linearImage_one ((pairFamily (meetInclusion p g) true).member u)
      (squeezeMoves (p := p) (fun z ↦ meetValue hone z) u)
      (contDiff_squeezePath (contDiff_meetValue hone u)
        (exists_isRowPositive_meetValue hone u))
      (fun w ↦ isUnit_squeezePath (exists_isRowPositive_meetValue hone u w.1).choose_spec w.2)
      (fun _ ↦ squeezePath_zero _) s t
  have hR : (((pairFamily (meetInclusion p g) true).member u).turnFrames s).1 (onwardTime 1 t) =
      R.1.1 (onwardTime 1 t) := rfl
  rw [hl, hR]
  rw [meetValue_eq]
  have hdir : ((pairFamily (meetInclusion p g) true).member u).dir s.1 =
      DetourMove.sheared (p := p) f := by
    show startDir (smoothPoint ((rowShear p).map.app L ((meetInclusion p g).app L u))
      (toSimplex s.1)).1 = _
    rw [(rowShear p).startDir_map, toSimplex_val]
    show startDir f.1 + ((1 : I) : ℝ) • shearOf p (startDir f.1) = _
    rw [Icc.coe_one, one_smul]
    rfl
  rw [hdir, DetourMove.contractedDetour_zero, squeezeMove_map]

/-- **The moved configurations with their marks read all turns of the meet.** -/
theorem isWeakEquivalence_scaledReadIn_meet {v : Mark k (n + 1)} (hv : v.2.2 = 0)
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : (meetFrameSet p g : SSet.{0}).obj L)
      (s : ExtSimplex L.unop.len),
      (meetPairFamily p hone).scaledTurns (meetMarks hone v) u s ∈
        {γ : CapTurn k (n + 1) | startDir (CapTurn.frames γ) ∈ meetFrames p g}) :
    Canon.IsWeakEquivalence ((meetPairFamily p hone).scaledReadIn (meetMarks hone v) hmem) := by
  suffices e : (meetPairFamily p hone).scaledReadIn (meetMarks hone v) hmem =
      (meetFrameSet p g).ι ≫ extSing.map (scaledRead hone) from
    (congrArg (fun f ↦ Canon.IsWeakEquivalence f) e).mpr (isWeakEquivalence_scaledRead hone)
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_
  show (show C(ExtSimplex L.unop.len, {γ : CapTurn k (n + 1) //
      startDir (CapTurn.frames γ) ∈ meetFrames p g}) from
      ((meetPairFamily p hone).scaledReadIn (meetMarks hone v) hmem).app L u) =
    (show C(ExtSimplex L.unop.len, _) from
      ((meetFrameSet p g).ι ≫ extSing.map (scaledRead hone)).app L u)
  refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  show normalTurn (((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from
      (meetMarks hone v).app L u) s).2.2,
      CapFrames.plane (((meetPairFamily p hone).member u).turnFrames s)) =
    (scaledRead hone (smoothPoint u s)).1
  rw [meetMarks_apply]
  have hw : (squeezeMark p (meetMap p hone (startDir (smoothPoint u s).1)) v).2.2 =
      squeezeWeights p (meetMap p hone (startDir (smoothPoint u s).1)) := by
    simp [squeezeMark, markTwistAction, Mark.pushMatrix, shearRowMark, hv]
  rw [hw]
  exact normalTurn_meetPairFamily hone u s

end TangleGeneral.Higher

end
