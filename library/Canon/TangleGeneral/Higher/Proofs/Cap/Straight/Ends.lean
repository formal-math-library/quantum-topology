import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Planes

/-!
# The ends of a straightening

A straightening starts at the small bowl itself and ends, with all stages over, at the bowl of the
cell over the frames of its turn, cut to the selected intervals.

## Main results

* `TangleGeneral.Higher.StraightBowl.straighten_upTo_zero`: it starts at the small bowl.
* `TangleGeneral.Higher.StraightBowl.straighten_upTo_five`: it ends at the bowl of the cell.
-/

open Set Filter Function HigherBord HigherTangle Module
open TangleGeneral.Continuous (Plane)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- A map of vectors carrying the image of one frame onto that of another carries the normal
planes. -/
theorem pushPlane_normalPlaneOf
    {T : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    {L L' : (Fin n → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hL : Injective L) (hL' : Injective L')
    (hT : ∀ v, (normalPlaneOf hL).1 v = 0 → T v = 0 → v = 0)
    (h : ∀ w, T (euclidVectorL _ (L w)) = euclidVectorL _ (L' w)) :
    pushPlane T (normalPlaneOf hL) hT = normalPlaneOf hL' := by
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    (pushPlane T (normalPlaneOf hL) hT).2.1 (normalPlaneOf hL').2.1).2 ?_)
  change (pushPlane T (normalPlaneOf hL) hT).toSubmodule = (normalPlaneOf hL').toSubmodule
  rw [toSubmodule_pushPlane, toSubmodule_normalPlaneOf, toSubmodule_normalPlaneOf,
    Submodule.orthogonal_orthogonal]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (h w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, h w⟩

/-- Opposite shears of a plane cancel. -/
theorem pushPlane_shear_cancel
    {N : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    (hN : N * N = 0) (a : ℝ) {P : Plane k n}
    (h : ∀ v, P.1 v = 0 → (1 + (-a) • N) v = 0 → v = 0)
    (h' : ∀ v, (pushPlane (1 + (-a) • N) P h).1 v = 0 → (1 + a • N) v = 0 → v = 0) :
    pushPlane (1 + a • N) (pushPlane (1 + (-a) • N) P h) h' = P := by
  have hmul := shear_mul_shear_neg hN a
  exact (pushPlane_pushPlane P h (injective_shear hN a)
    fun v _ hv ↦ (DFunLike.congr_fun hmul v).symm.trans hv).trans
      (pushPlane_of_fixed P _ fun v _ ↦ DFunLike.congr_fun hmul v)

/-- The left inverse of a horizontal frame reads the horizontal coordinates. -/
theorem leftInverse_horizontalIncl_comp {D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (w : Fin (k + (n + 1)) → ℝ) :
    leftInverse ((horizontalIncl k n).comp D) w = leftInverse D (horizontal k n w) := by
  have hp : ∀ u, pairing ((horizontalIncl k n).comp D) u = pairing D (horizontal k n u) :=
    fun u ↦ funext fun j ↦ by
      simp only [pairing, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply]
      refine (Fin.sum_univ_castSucc (n := k + n) _).trans ?_
      simp [horizontal, horizontalIncl]
  have hc : (pairing ((horizontalIncl k n).comp D)).comp ((horizontalIncl k n).comp D) =
      (pairing D).comp D := ContinuousLinearMap.ext fun v ↦ by simp [hp]
  simp [leftInverse, hc, hp]

namespace StraightBowl

variable {K : Fin (k + (n + 1)) → ℕ} {g : ∀ i, Fin (K i + 1) →o Fin (capLengths k n i + 1)}
  {l : ℕ} (B : StraightBowl g l)

/-- **A straightening starts at the small bowl.** -/
theorem straighten_upTo_zero : B.straighten (Progress.upTo l 0) = B.tangle := by
  have hI : B.intervalsAt (Progress.upTo l 0) = B.tangle.I := funext fun i ↦
    IntSimplex.ext (funext fun j ↦ funext fun s ↦ by simp [intervalsAt, blendIntervals,
      Progress.upTo]) (funext fun j ↦ funext fun s ↦ by simp [intervalsAt, blendIntervals,
      Progress.upTo])
  have hcoord : ∀ x : Total 0 (k + (n + 1)) l,
      B.coord (Progress.upTo l 0) x.2.1 x.2.2 = planeFoot B.centre B.frame x := fun x ↦ by
    simp [coord, centreAt, planeFoot, Progress.upTo]
  have hpoint : ∀ v s, B.point (Progress.upTo l 0) v s =
      footLift B.tangle.toPBordSimplex B.centre B.frame (v, s.1) := fun v s ↦ by
    simp [point, centreAt, disp, rest, Progress.upTo]
  have hdom : ∀ v s, B.InDom (Progress.upTo l 0) v s ↔
      (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame := fun v s ↦ by
    simp [InDom, Progress.upTo]
  have hM : (B.graph (Progress.upTo l 0)).carrierIn (B.intervalsAt (Progress.upTo l 0)) =
      B.tangle.M := Set.ext fun x ↦ by
    rw [B.mem_carrierIn_iff, hI, hcoord, hdom, hpoint, B.framed.mem_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨B.tangle.subset_box x ((B.framed.mem_iff x).2 h), h⟩⟩
  refine TangSimplex.ext_framing (PBordSimplex.ext hI hM) fun s w hw hw' t ↦ ?_
  let p : (B.graph (Progress.upTo l 0)).Points (B.intervalsAt (Progress.upTo l 0)) := ⟨(w, s), hw⟩
  show B.planeAt (Progress.upTo l 0) p t = _
  have hc : (1 - (Progress.upTo l 0).step 2 s) • B.coordsOf (Progress.upTo l 0) p =
      B.coordsOf (Progress.upTo l 0) p := by
    simp [Progress.upTo]
  have key : ∀ v' h', v' = B.coordsOf (Progress.upTo l 0) p →
      pushPlane (1 + (1 - (t : ℝ)) • B.shift (Progress.upTo l 0) (B.coordsOf _ p) s)
        (B.oldPlane v' s h' t) (B.shear_ne_zero _ (B.coordsOf_spec _ p).1 _ _) =
      (B.tangle.framing s).toFun ⟨w, hw'⟩ t := by
    rintro v' h' rfl
    have hsq := B.shift_mul_shift _ (B.coordsOf_spec (Progress.upTo l 0) p).1
    refine (pushPlane_shear_cancel hsq _ (B.shear_ne_zero _ (B.coordsOf_spec _ p).1 _ _)
      (B.shear_ne_zero _ (B.coordsOf_spec _ p).1 _ _)).trans ?_
    refine B.tangle.framing_congr_point s ?_ _ _ t
    refine (congrArg (euclidVectorL _) ?_).trans (euclidVectorL_eq w)
    exact (hpoint _ _).symm.trans (B.coordsOf_spec (Progress.upTo l 0) p).2.symm
  exact key _ _ hc

/-- At the end a point is given by its coordinates as on the bowl of the cell. -/
theorem point_upTo_five (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    B.point (Progress.upTo l 5) v s = horizontalIncl k n (frameDir B.frames.1 s.1 v) +
      bowlHeight (frameDir B.frames.1) (v, s.1) • lastUnit k n := by
  have he : B.frame s v = horizontalIncl k n (frameDir B.frames.1 s.1 v) :=
    DFunLike.congr_fun (frameTurn_zero B.frames.1 s) v
  have hsq : sqLength (B.frame s v) = ∑ i, frameDir B.frames.1 s.1 v i ^ 2 := by
    rw [he, sqLength]
    refine (Fin.sum_univ_castSucc (n := k + n) _).trans ?_
    simp [horizontalIncl]
  simp only [bowlHeight]
  rw [← hsq, ← he]
  simp [point, centreAt, disp, sizeAt, Progress.upTo]

/-- The bowl of the cell over the frames of the turn. -/
abbrev endBowl : Member k n l :=
  Member.bowl (contDiff_frameDir B.frames) (frameTurn B.frames.1)
    (injective_frameTurn B.frames.1) (frameTurn_zero B.frames.1) (frameTurn_one B.frames.1)

/-- At the end all coordinates occur. -/
theorem inDom_upTo_five (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    B.InDom (Progress.upTo l 5) v s :=
  Or.inr (by simp [Progress.upTo])

/-- **At the end the framing sheared back is the turn.** -/
theorem oldPlane_zero (s : ExtSimplex l)
    (h : ((0 : Fin (n + 1) → ℝ), s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame)
    (t : unitInterval) :
    B.oldPlane 0 s h t = normalPlaneOf (injective_frameTurn B.frames.1 (s, t)) := by
  have hN : B.shift (Progress.upTo l 0) 0 s = 0 := ContinuousLinearMap.ext fun x ↦ by
    simp [shift, B.dispSlope_upTo_zero, B.framed.fderiv_footLift_zero]
  have hpt : euclidVectorL (k + (n + 1))
      (footLift B.tangle.toPBordSimplex B.centre B.frame (0, s.1)) =
        euclidVectorL _ (B.centre s) := by
    rw [B.framed.footLift_zero, toSimplex_val]
  have hmem : euclidVectorL _ (B.centre s) ∈ fibre B.tangle.M s := by
    have h' := (B.footPoint 0 s h).2
    simpa [footPoint, B.framed.footLift_zero] using h'
  rw [oldPlane, pushPlane_of_fixed _ _ fun x _ ↦ by simp [hN]]
  exact (B.tangle.framing_congr_point s hpt _ hmem t).trans (B.framing_centre s hmem t)

/-- At the end the offsets have the slope of the bowl of the cell. -/
theorem dispSlope_upTo_five (τ b : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    B.dispSlope (Progress.upTo l 5) τ s b = B.endBowl.slope (τ, s.1) b • lastUnit k n := by
  have h₁ : HasFDerivAt (fun v ↦ B.point (Progress.upTo l 5) v s)
      (B.frame s + B.dispSlope (Progress.upTo l 5) τ s) τ :=
    ((B.frame s).hasFDerivAt.const_add (B.centreAt _ s)).add
      (B.hasFDerivAt_disp _ (B.inDom_upTo_five τ s))
  simp only [B.point_upTo_five] at h₁
  have h₂ : HasFDerivAt (fun v ↦ B.endBowl.point (v, s.1))
      ((fderiv ℝ B.endBowl.point (τ, s.1)).comp (ContinuousLinearMap.inl ℝ _ _)) τ :=
    HasFDerivAt.comp (g := B.endBowl.point) τ
      ((B.endBowl.smooth_point.differentiable (by simp) _).hasFDerivAt :
        HasFDerivAt B.endBowl.point (fderiv ℝ B.endBowl.point (τ, s.1)) (τ, s.1))
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))
  have h := DFunLike.congr_fun ((h₁.unique h₂).trans (B.endBowl.fderiv_point_inl (τ, s.1))) b
  have he : B.frame s b = horizontalIncl k n (frameDir B.frames.1 s.1 b) :=
    DFunLike.congr_fun (frameTurn_zero B.frames.1 s) b
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, he]
    at h
  exact add_left_cancel h

/-- At the end the shear carries the turn to the lines of the bowl of the cell. -/
theorem shift_upTo_five (v u : Fin (n + 1) → ℝ) (s : ExtSimplex l) (t : unitInterval) :
    (1 + (1 - (t : ℝ)) • B.shift (Progress.upTo l 5) v s)
        (euclidVectorL _ (frameTurn B.frames.1 (s, t) u)) =
      euclidVectorL _ (B.endBowl.lineAt (v, s, t) u) := by
  have hdir : leftInverse (B.frame s) (frameTurn B.frames.1 (s, t) u) =
      leftInverse (frameDir B.frames.1 s.1) (horizontal k n (frameTurn B.frames.1 (s, t) u)) := by
    rw [show B.frame s = (horizontalIncl k n).comp (frameDir B.frames.1 s.1) from
      frameTurn_zero B.frames.1 s, leftInverse_horizontalIncl_comp]
  simp [B.shift_euclidVectorL, hdir, B.dispSlope_upTo_five, Member.lineAt, Member.bowl,
    Member.ofFrame, smul_smul]

/-- **A straightening ends at the bowl of the cell**, cut to the selected intervals. -/
theorem straighten_upTo_five : B.straighten (Progress.upTo l 5) =
    (capMember B.frames).reindex g := by
  rw [capMember, Member.bowlTangle, Higher.Sheet.tangle_reindex]
  have hI : B.intervalsAt (Progress.upTo l 5) =
      fun i ↦ (standardIntervals (capLengths k n i) l).reindex (g i) := funext fun i ↦
    IntSimplex.ext (funext fun j ↦ funext fun s ↦ by simp [intervalsAt, blendIntervals,
      Progress.upTo]) (funext fun j ↦ funext fun s ↦ by simp [intervalsAt, blendIntervals,
      Progress.upTo])
  have hpath : ∀ v s, B.point (Progress.upTo l 5) v s = B.endBowl.sheet.path (v, s.1) :=
    B.point_upTo_five
  have hM : (B.graph (Progress.upTo l 5)).carrierIn (B.intervalsAt (Progress.upTo l 5)) =
      B.endBowl.sheet.carrier
        fun i ↦ (standardIntervals (capLengths k n i) l).reindex (g i) :=
    Set.ext fun x ↦ by
      rw [B.mem_carrierIn_iff, hI, Higher.Sheet.mem_carrier_iff]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, h.2.trans (hpath _ _)⟩, ?_⟩
      rintro ⟨τ, hτ⟩
      rw [← hpath] at hτ
      exact ⟨B.inDom_upTo_five _ _, by rw [hτ, B.coord_point _ (B.inDom_upTo_five _ _)]⟩
  refine TangSimplex.ext_framing (PBordSimplex.ext hI hM) fun s w hw hw' t ↦ ?_
  let p : (B.graph (Progress.upTo l 5)).Points (B.intervalsAt (Progress.upTo l 5)) := ⟨(w, s), hw⟩
  show B.planeAt (Progress.upTo l 5) p t = normalPlaneOf (B.endBowl.sheet.frame_injective
    ((B.endBowl.sheet.coord (fun i ↦ w (Sum.inr i), s.1), s), t))
  have hv : B.coordsOf (Progress.upTo l 5) p =
      B.endBowl.sheet.coord (fun i ↦ w (Sum.inr i), s.1) := by
    have h := (B.coordsOf_spec (Progress.upTo l 5) p).2
    rw [hpath] at h
    exact ((congrArg (fun x ↦ B.endBowl.sheet.coord (x, s.1)) h).trans
      (B.endBowl.sheet.coord_path _ _)).symm
  have hc : (1 - (Progress.upTo l 5).step 2 s) • B.coordsOf (Progress.upTo l 5) p = 0 := by
    simp [Progress.upTo]
  have key : ∀ v' h', v' = 0 →
      pushPlane (1 + (1 - (t : ℝ)) • B.shift (Progress.upTo l 5) (B.coordsOf _ p) s)
        (B.oldPlane v' s h' t) (B.shear_ne_zero _ (B.coordsOf_spec _ p).1 _ _) =
      normalPlaneOf (B.endBowl.sheet.frame_injective
        ((B.endBowl.sheet.coord (fun i ↦ w (Sum.inr i), s.1), s), t)) := by
    rintro v' h' rfl
    simp only [B.oldPlane_zero s h' t]
    refine pushPlane_normalPlaneOf _ _ _ fun u ↦ ?_
    rw [B.shift_upTo_five, hv]
    rfl
  exact key _ _ hc

end StraightBowl

end TangleGeneral.Higher
