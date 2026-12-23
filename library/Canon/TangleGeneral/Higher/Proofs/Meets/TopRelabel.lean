import Canon.TangleGeneral.Higher.Proofs.Meets.TailEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndWalls
import Canon.TangleGeneral.Higher.Proofs.Meets.TopTurnEnd

/-!
# The released ends at the top axis

At the top axis the height of a frame is that of the start on the plane alone.  A shear after an
idempotent map onto the plane sees the differential of the height only along the plane, so graphs
which have waited over such frames still have, on scaling by the factors of the squeeze, the
waiting turns of the meet, and then the turns lead them to the starts of the long boxes with moving
marks.

## Main results

* `TangleGeneral.Higher.IsTopFields.timedHeight_frame_one_eq_meetStartHeight`: **the height of the
  end is that of the start on the plane.**
* `TangleGeneral.Higher.GraphChoice.hasWaitingTurns_coordinateZoom_relabelled`: **the waiting turns
  from a height known on the planes.**
* `TangleGeneral.Higher.GraphChoice.exists_movedTurnEnd`: **scaling and turning the waited graphs
  ends at the starts with moving marks.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix HigherBord HigherTangle
open HigherCat (cellIndex extSimplexTop)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart points)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

/-- **A shear after an idempotent map sees a differential only along its fixed vectors**: heights
which agree there have one shear. -/
theorem lineShear_fderiv_congr {k n : ℕ} {h h' : (Fin (k + n) → ℝ) → ℝ}
    {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hidem : ∀ u, P (P u) = P u)
    {y₀ : Fin (k + n) → ℝ} (hy₀ : P y₀ = y₀) (hh : ∀ y, P y = y → h y = h' y)
    (hd : DifferentiableAt ℝ h y₀) (hd' : DifferentiableAt ℝ h' y₀) (t : I) :
    lineShear (fderiv ℝ h y₀) P t = lineShear (fderiv ℝ h' y₀) P t := by
  have e : (fderiv ℝ h y₀).comp P = (fderiv ℝ h' y₀).comp P := by
    have e₀ : h ∘ P = h' ∘ P := funext fun u ↦ hh _ (hidem u)
    have e₁ : fderiv ℝ (h ∘ P) y₀ = (fderiv ℝ h y₀).comp P := by
      rw [fderiv_comp _ (hy₀.symm ▸ hd) P.differentiableAt, P.fderiv, hy₀]
    have e₂ : fderiv ℝ (h' ∘ P) y₀ = (fderiv ℝ h' y₀).comp P := by
      rw [fderiv_comp _ (hy₀.symm ▸ hd') P.differentiableAt, P.fderiv, hy₀]
    rw [← e₁, e₀, e₂]
  simp only [lineShear, ← ContinuousLinearMap.comp_assoc, e]

namespace IsTopFields

variable {k m : ℕ} {ι : Type*} [Finite ι] {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {hone : ∃ a, g a = 1} {L : SimplexCategoryᵒᵖ}
  {z : (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}).obj L}
  {κ : Type*} [Fintype κ] {R₀ : κ → Matrix (Fin (m + 2)) (Fin (k + (m + 1))) ℝ}
  {F : TopFields k (m + 1) m L.unop.len}

/-- **The height of the end is that of the start on the plane**, at the coordinates times the
factors. -/
theorem timedHeight_frame_one_eq_meetStartHeight (h : IsTopFields R₀ F) {s : ExtSimplex L.unop.len}
    (b : Bool) (hcentre : F.centre s.1 = 0)
    (hframing : F.framing s.1 = topEndFraming b (startDir (smoothPoint z s).1)
      (meetFraming (p := Fin.last (m + 1)) hone (startDir (smoothPoint z s).1))
      (meetMapFactor (Fin.last (m + 1)) hone (startDir (smoothPoint z s).1)))
    (hmodel : ∀ X, F.model (X, s.1) = pairAxisProfile true (fun _ ↦ 0)
      (X / axisEntry (meetMap (Fin.last (m + 1)) hone (startDir (smoothPoint z s).1)), s.1))
    {y : Fin (k + (m + 1)) → ℝ} (hy : F.plane s.1 y = y) :
    StraightFrame.timedHeight (k := k) (n := m + 1) (Fin.last (k + m)) (F.frame R₀) (fun _ ↦ 1)
        (y, s.1) =
      meetStartHeight hone z ((fun r ↦ squeezeScale (Fin.last (m + 1))
        (meetMap (Fin.last (m + 1)) hone (startDir (smoothPoint z s).1)) r * y r), s.1) := by
  obtain ⟨hdual, hδ, -⟩ := meetMap_spec hone (smoothPoint z s).2
  obtain ⟨a, ha⟩ := id hone
  have h1 := ha ▸ hdual a
  have hA := isRowPositive_meetLinear h1 hδ
  set D := startDir (smoothPoint z s).1
  have hD : Function.Injective D := injective_of_horizontalIncl
    (horizontalIncl_comp_startDir (smoothPoint z s).1 ▸ (smoothPoint z s).1.2.1 0)
  obtain ⟨v, hv⟩ := h.exists_framing_eq s hy
  rw [hframing] at hv
  have hrange : y ∈ LinearMap.range D.toLinearMap :=
    hv ▸ (range_topEndFraming b hD h1 hδ).le ⟨v, rfl⟩
  have hS : ∀ r, squeezeScale (Fin.last (m + 1)) (meetMap (Fin.last (m + 1)) hone D) r ≠ 0 :=
    fun r ↦ (hA.squeezeScale_pos r).ne'
  have e : (fun r ↦ squeezeScale (Fin.last (m + 1)) (meetMap (Fin.last (m + 1)) hone D) r * y r /
      squeezeScale (Fin.last (m + 1)) (meetMap (Fin.last (m + 1)) hone D) r) = y :=
    funext fun r ↦ mul_div_cancel_left₀ _ (hS r)
  have hflat := flatHeight_inverse_squeezeLinear_top b hD h1 hδ (pairAxisProfile true fun _ ↦ 0)
    (x := fun r ↦ squeezeScale (Fin.last (m + 1)) (meetMap (Fin.last (m + 1)) hone D) r * y r)
    (mem_of_eq_of_mem e hrange) s.1
  have hB : dualRows (topEndRead b D) (topEndFraming b D
      (meetFraming (p := Fin.last (m + 1)) hone D)
      (meetMapFactor (Fin.last (m + 1)) hone D)) *ᵥ y = v := by
    rw [← hv, mulVec_mulVec, dualRows_mul (isUnit_det_topEndRead_mul b hD h1 hδ), one_mulVec]
  simp only [show meetLinear (Fin.last (m + 1)) D (meetFraming hone D)
    (meetMapFactor (Fin.last (m + 1)) hone D) = meetMap (Fin.last (m + 1)) hone D from rfl, e, hB,
    rest_topEndFraming b hD h1 hδ hrange, mulVec_zero, dotProduct_zero] at hflat
  rw [meetStartHeight, meetValue_eq, hflat,
    h.timedHeight_frame_one (Fin.last (k + m)) s
      (show y - F.centre s.1 = F.framing s.1 *ᵥ v by rw [hcentre, sub_zero, hframing, hv]),
    hmodel, squeezeScale, if_pos (isRow_last _), if_pos rfl, ← div_eq_inv_mul]
  have : (3 : ℝ) * ((m : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

end IsTopFields

namespace GraphChoice

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1)
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {r : Fin (k + (m + 1))} {S : SimplexData (Z : SSet.{0})}
  (C : GraphChoice S r) (hmem : C.RelabelMem) (hmeet : C.EndsInMeet p fun i : s ↦ g i)

/-- **The waiting turns from a height known on the planes.** -/
theorem hasWaitingTurns_coordinateZoom_relabelled {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (hcentre : ∀ x : ExtSimplex L.unop.len, C.centre (fun _ ↦ 1) D x.1 = 0)
    (hsymm : ∀ (x : ExtSimplex L.unop.len) (u u' : Fin (k + (m + 1)) → ℝ),
      let F := startDir (smoothPoint (C.tailFrames hmeet D) x).1
      let G := meetEndProduct F (meetFraming (p := p) hone F) (meetMapFactor p hone F)
      C.plane (fun _ ↦ 1) D x.1 u ⬝ᵥ G *ᵥ u' = u ⬝ᵥ G *ᵥ C.plane (fun _ ↦ 1) D x.1 u')
    (hheight : ∀ (x : ExtSimplex L.unop.len) y, C.plane (fun _ ↦ 1) D x.1 y = y →
      C.height (fun _ ↦ 1) D (y, x.1) = meetStartHeight hone (C.tailFrames hmeet D)
        ((fun i ↦ squeezeScale p (meetMap p hone
          (startDir (smoothPoint (C.tailFrames hmeet D) x).1)) i * y i), x.1)) :
    HasWaitingTurns hone (C.tailFrames hmeet D)
      (coordinateZoom (contDiff_meetEndSizes hone (C.tailFrames hmeet D))
        (meetEndSizes_pos hone (C.tailFrames hmeet D))
        (C.relabelled D 1 (timeShare fun _ ↦ (1 : ℝ))
          fun x ↦ (stepTime_mem _ x).1)) := by
  set z := C.tailFrames hmeet D
  refine hasWaitingTurns_coordinateZoom hone z _ (P := C.plane (fun _ ↦ 1) D)
    (h := fun q ↦ meetStartHeight hone z
      ((fun i ↦ meetEndSizes hone z q.2 i.castSucc * q.1 i), q.2))
    (fun x u ↦ (C.isPlaneField _ D).idem x u) (C.plane_eq_self_iff_tailFrames hmeet D)
    hsymm (fun x y ↦ ?_) fun q τ ↦ ?_
  · simp only [meetEndSizes, Fin.snoc_castSucc, meetValue_eq hone z x]
  · refine (C.toSubmodule_label_waitStage hmeet D q τ).trans ?_
    set y₀ := horizontal k (m + 1) fun i ↦ q.1.1 (Sum.inr i)
    have hq : C.plane (fun _ ↦ 1) D q.1.2.1 y₀ = y₀ := by
      have hp : C.plane (fun _ ↦ 1) D q.1.2.1 (_ - C.centre (fun _ ↦ 1) D q.1.2.1) = _ :=
        q.2.2.1
      rwa [hcentre, sub_zero] at hp
    have hd : DifferentiableAt ℝ (fun y ↦ C.height (fun _ ↦ 1) D (y, q.1.2.1)) y₀ :=
      ((C.contDiff_height _ D).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    have hd' : DifferentiableAt ℝ (fun y : Fin (k + (m + 1)) → ℝ ↦ meetStartHeight hone z
        ((fun i ↦ meetEndSizes hone z q.1.2.1 i.castSucc * y i), q.1.2.1)) y₀ :=
      ((contDiff_meetStartHeight hone z).comp
        ((contDiff_pi.2 fun i ↦ contDiff_const.mul (contDiff_apply ℝ ℝ i)).prodMk
          contDiff_const)).differentiable (by simp) _
    rw [lineShear_fderiv_congr (fun u ↦ (C.isPlaneField _ D).idem q.1.2 u) hq (fun y hy ↦ ?_)
      hd hd' τ]
    rw [hheight q.1.2 y hy]
    simp only [meetEndSizes, Fin.snoc_castSucc, meetValue_eq hone z q.1.2]

set_option maxRecDepth 1000 in
-- The deformations over parameters with signs are nested deeper than the default.
/-- **Scaling and turning the waited graphs ends at the starts with moving marks**, when they end
at the centre over the intervals of the starts, over planes symmetric for the products, with the
height of the starts on these planes and with the marks carried by the map. -/
theorem exists_movedTurnEnd {T : SSet.{0}} (θ : T ⟶ meetParameters p g s)
    (μ : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1))) {f₀ : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ (C.waitStage hmem))
    (u : (Z : SSet.{0}) ⟶ T)
    (hu : u ≫ θ = C.endFrames hmeet)
    (slot : ∀ {L}, S.Data L → (d.unop ⟶ cellIndex (k + (m + 2)) (k + (m + 2))))
    (hscaled : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      (C.tailFactors hone hmeet).scaled ((C.waitStage hmem).map 1 ≫
        Z.ι) w D ∈ Z.obj L)
    (hchange : ∀ {L} (D : S.Data L)
      (γ : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2))) × ExtSimplex L.unop.len,
        PlanePath k (m + 2)))
      (hγ : HasEndsOf (endFamily
        ((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem) hscaled) D) γ),
      changePaths (endFamily ((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem)
        hscaled) D) γ hγ ∈ Z.obj L)
    (hcentre : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      C.centre (fun _ ↦ 1) D x.1 = 0)
    (hI : ∀ {L} (D : S.Data L), C.intervals (fun _ ↦ 1) D =
      meetEndIntervals hone (C.tailFrames hmeet D) (slot D))
    (hsymm : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) (a a' : Fin (k + (m + 1)) → ℝ),
      let F := startDir (smoothPoint (C.tailFrames hmeet D) x).1
      let G := meetEndProduct F (meetFraming (p := p) hone F) (meetMapFactor p hone F)
      C.plane (fun _ ↦ 1) D x.1 a ⬝ᵥ G *ᵥ a' = a ⬝ᵥ G *ᵥ C.plane (fun _ ↦ 1) D x.1 a')
    (hheight : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) y,
      C.plane (fun _ ↦ 1) D x.1 y = y →
      C.height (fun _ ↦ 1) D (y, x.1) = meetStartHeight hone (C.tailFrames hmeet D)
        ((fun i ↦ squeezeScale p (meetMap p hone
          (startDir (smoothPoint (C.tailFrames hmeet D) x).1)) i * y i), x.1))
    (hmark : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      let A := meetValue hone (C.tailFrames hmeet D) x.1
      (sourceLabel (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem (fun _ ↦ 1) D) x).1.1.2 =
        (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift (A.comp (axisShift A))))
          (shearRowMark p A ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from
            μ.app L (u.app L (S.toSimplex D))) x))) :
    ∃ e : S.Stage, SimplexData.Stage.IsReached f₀ e ∧
      ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
        (S.toSimplex (e.deform (fun _ ↦ 1) D)).1 =
          ((boxStart (movedBend (fun z ↦ meetValue hone (θ.app _ z))
            (fun z ↦ contDiff_meetValue hone (θ.app _ z))
            (fun z ↦ exists_isRowPositive_meetValue hone (θ.app _ z))
            (fun φ z ↦ meetValue_comp_map hone θ φ z) (θ ≫ meetInclusion p _) μ
            (θ ≫ meetWeights hone))).app d).app L
              (ULift.up (slot D), u.app L (S.toSimplex D)) := by
  have key := hreach.exists_turnEnd hone θ μ u slot
  rw [hu] at key
  have e : ∀ {L} (D : S.Data L), endFamily (C.waitStage hmem) D =
      C.relabelled D 1 (timeShare fun _ ↦ (1 : ℝ)) fun x ↦ (stepTime_mem _ x).1 :=
    fun D ↦ C.toSimplex_waitStage hmem _ D
  refine key hscaled (fun D ↦ ?_) hchange (fun D ↦ C.plane (fun _ ↦ 1) D)
    (fun D ↦ C.height (fun _ ↦ 1) D) (fun D ↦ (congrArg (·.I) (e D)).trans (hI D)) (fun D ↦ ?_)
    (fun D x ↦ C.plane_eq_self_iff_tailFrames hmeet D x) (fun D ↦ hheight D) fun D ↦ ?_
  · rw [show endFamily ((C.tailFactors hone hmeet).stageAfter (C.waitStage hmem) hscaled) D =
      coordinateZoom (contDiff_meetEndSizes hone (C.tailFrames hmeet D))
        (meetEndSizes_pos hone (C.tailFrames hmeet D))
        (C.relabelled D 1 (timeShare fun _ ↦ (1 : ℝ))
          fun x ↦ (stepTime_mem _ x).1) from
      ((C.tailFactors hone hmeet).toSimplex_stageAfter_one _ hscaled D).trans
        (congrArg (coordinateZoom _ _) (e D))]
    exact C.hasWaitingTurns_coordinateZoom_relabelled hone hmeet D (hcentre D) (hsymm D)
      (hheight D)
  · rw [e D]
    ext x
    show _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
    rw [hcentre D x.2.2]
    exact Iff.rfl
  · rw [e D]
    exact fun q ↦ hmark D q.1.2

end GraphChoice

end TangleGeneral.Higher

end
