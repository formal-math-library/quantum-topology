import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelReading
import Canon.TangleGeneral.Higher.Proofs.Birth.Restart

/-!
# The end of the relabelled graphs of a new leg

When the planes at the end of a deformation through graphs are those of frames of a meet, the turns
of the sources start smoothly at these planes, whatever idempotents give them, so they lift
naturally to parameters of the meet.  When relabelled turns have waited, the label at a point is
the waiting path of these frames after the shear by the differential of the height along the plane,
as the labels of moved long boxes are.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.EndsInMeet`: the planes at the end are those of a meet.
* `TangleGeneral.Higher.GraphChoice.endFrames`: **the parameters of the families.**

## Main results

* `TangleGeneral.Higher.GraphChoice.range_startDir_endFrames`: they start at the planes.
* `TangleGeneral.Higher.GraphChoice.plane_endFrames`: their planes are the turns of the sources.
* `TangleGeneral.Higher.GraphChoice.endFrames_congr`: they depend on these turns alone.
* `TangleGeneral.Higher.GraphChoice.toSubmodule_label_waitStage_of_plane`: **the labels at the
  end.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle HigherCat
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart points)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (waitTime)
open TangleGeneral.Continuous
open scoped ContDiff InnerProductSpace unitInterval Matrix

noncomputable section

namespace TangleGeneral.Higher

/-- Waiting at the share one is restarting at the share one. -/
theorem waitTime_one_eq_onwardTime (t : I) :
    Generation.waitTime 1 t = StartChange.onwardTime 1 t := by
  simp only [Generation.waitTime, StartChange.onwardTime, Set.Icc.coe_one]
  congr 1
  ring

variable {k n : ℕ}

/-- The shift by a differential along a plane is the shear of the lines. -/
theorem shift_euclidVectorL (φ : (Fin (k + n) → ℝ) →L[ℝ] ℝ)
    {ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (hℓ : ∀ a, ℓ (euclidVectorL (k + (n + 1)) a) = φ (P (horizontal k n a))) (τ : I) :
    (1 + ((1 - (τ : ℝ)) • ℓ).smulRight (verticalVector k n)).comp (euclidVectorL (k + (n + 1))) =
      (euclidVectorL (k + (n + 1))).comp (lineShear φ P τ) :=
  ContinuousLinearMap.ext fun a ↦ by simp [lineShear, hℓ, verticalVector]

/-- The planes of parameters which are those of sources over fields of planes are the turns.  The
parameters are a variable, so that the point of a family is never unfolded. -/
theorem PlaneSources.plane_smoothPoint_of_eq {X : SSet.{0}} {S : SimplexData X} {k m : ℕ}
    {ι : Type*} {r : Fin (k + (m + 1))} {p : Fin (m + 2)}
    {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (P : PlaneSources S r)
    (hmeet : P.InMeet p g) {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    {F : (meetFrameSet p g : SSet.{0}).obj L}
    (hF : (P.frames hmeet).app L (S.toSimplex D) = F) (s : ExtSimplex L.unop.len) (τ : I) :
    (CapFrames.plane (smoothPoint F s).1).1 τ = P.turn D s τ := by
  subst hF
  exact P.plane_frames hmeet D s τ

variable {m : ℕ} {ι : Type*} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {r : Fin (k + (m + 1))}

namespace GraphChoice

/-- **The planes at the end are those of frames of a meet.** -/
def EndsInMeet {S : SimplexData (Z : SSet.{0})} (C : GraphChoice S r) (p : Fin (m + 2))
    (g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ) : Prop :=
  C.planeSources.InMeet p g

variable {p : Fin (m + 2)} {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {S : SimplexData (Z : SSet.{0})} (C : GraphChoice S r) (hmeet : C.EndsInMeet p g)
  {L : SimplexCategoryᵒᵖ}

/-- **The parameters of the families**: the natural lifts of the turns of the sources. -/
def endFrames : (Z : SSet.{0}) ⟶ (meetFrameSet p g : SSet.{0}) :=
  C.planeSources.frames hmeet

variable (D : S.Data L) (s : ExtSimplex L.unop.len)

/-- The frames of data at a parameter. -/
abbrev endFrame : CapFrames k (m + 1) :=
  (smoothPoint ((C.endFrames hmeet).app L (S.toSimplex D)) s).1

/-- **Their planes are the turns of the sources.** -/
theorem plane_endFrames (τ : I) :
    (CapFrames.plane (C.endFrame hmeet D s)).1 τ = C.sourceTurn D s τ :=
  C.planeSources.plane_smoothPoint_of_eq hmeet D
    (F := (C.endFrames hmeet).app L (S.toSimplex D)) rfl s τ

/-- **They start at the planes.** -/
theorem range_startDir_endFrames :
    LinearMap.range (startDir (C.endFrame hmeet D s)).toLinearMap =
      LinearMap.range (C.plane (fun _ ↦ 1) D s.1).toLinearMap :=
  C.planeSources.range_startDir_frames hmeet D s

/-- **The labels when the turns have waited**, for frames along the turn of the source: the
waiting path of the frames after the shear by the differential of the height along the plane. -/
theorem toSubmodule_label_waitStage_of_plane
    (q : points (C.relabelled D 1 (timeShare fun _ ↦ (1 : ℝ))
      fun s ↦ (stepTime_mem _ s).1).M) (f : CapFrames k (m + 1))
    (hf : ∀ τ, (CapFrames.plane f).1 τ = C.sourceTurn D q.1.2 τ) (τ : I) :
    (((C.relabelled D 1 (timeShare fun _ ↦ (1 : ℝ))
        fun s ↦ (stepTime_mem _ s).1).label q).1.2 τ).toSubmodule =
      (LinearMap.range ((euclidVectorL (k + (m + 2))).comp
        ((lineShear (fderiv ℝ (fun y ↦ C.height (fun _ ↦ 1) D (y, q.1.2.1))
          (horizontal k (m + 1) fun i ↦ q.1.1 (Sum.inr i)))
          (C.plane (fun _ ↦ 1) D q.1.2.1) τ).comp
            (f.1 (StartChange.onwardTime 1 τ)))).toLinearMap)ᗮ := by
  set φ := fderiv ℝ (fun y ↦ C.height (fun _ ↦ 1) D (y, q.1.2.1))
    (horizontal k (m + 1) fun i ↦ q.1.1 (Sum.inr i))
  have hφ : φ = (fderiv ℝ (C.height (fun _ ↦ 1) D)
      (horizontal k (m + 1) (fun i ↦ q.1.1 (Sum.inr i)), q.1.2.1)).comp
        (ContinuousLinearMap.inl ℝ _ _) :=
    (HasFDerivAt.comp (g := C.height (fun _ ↦ 1) D) _
      (((C.contDiff_height _ D).differentiable (by simp) _).hasFDerivAt)
      (hasFDerivAt_prodMk_left _ q.1.2.1)).fderiv
  refine (congrArg RealGrassmannian.toSubmodule (path_relabelledGraph_one
    (n := m + 1) r _ _ _ (C.placed (fun _ ↦ 1) D) (C.source (fun _ ↦ 1) D) (C.point D)
    (C.point_mem (fun _ ↦ 1) D) (C.isSource (fun _ ↦ 1) D) 1 _ _ (q := q) rfl τ)).trans ?_
  rw [toSubmodule_pushPlane, show (timeShare fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) q.1.2 = 1
    from ExtSimplex.stepTime_one _, waitTime_one_eq_onwardTime]
  have e : (C.sourceTurn D q.1.2 (StartChange.onwardTime 1 τ)).toSubmoduleᗮ =
      LinearMap.range ((euclidVectorL (k + (m + 2))).comp
        (f.1 (StartChange.onwardTime 1 τ))).toLinearMap := by
    rw [← hf, CapFrames.plane_apply, toSubmodule_normalPlaneOf, Submodule.orthogonal_orthogonal]
  rw [sourceTurn, PlaneSources.turn] at e
  simp only [planeSources] at e
  rw [e]
  refine congrArg Submodule.orthogonal ((LinearMap.range_comp _ _).symm.trans (congrArg
    (fun T ↦ LinearMap.range (T.comp (f.1 (StartChange.onwardTime 1 τ))).toLinearMap)
    (shift_euclidVectorL φ (P := C.plane (fun _ ↦ 1) D q.1.2.1) (fun a ↦ ?_) τ)))
  rw [hφ]
  exact congrArg (fun u ↦ fderiv ℝ (C.height (fun _ ↦ 1) D)
    (horizontal k (m + 1) (fun i ↦ q.1.1 (Sum.inr i)), q.1.2.1)
    (ContinuousLinearMap.inl ℝ _ _ (C.plane (fun _ ↦ 1) D q.1.2.1 u)))
    (horizontal_boxCoords_euclidVectorL a)

/-- **The labels at the end** along the parameters of the families. -/
theorem toSubmodule_label_waitStage
    (q : points (C.relabelled D 1 (timeShare fun _ ↦ (1 : ℝ))
      fun s ↦ (stepTime_mem _ s).1).M) (τ : I) :
    (((C.relabelled D 1 (timeShare fun _ ↦ (1 : ℝ))
        fun s ↦ (stepTime_mem _ s).1).label q).1.2 τ).toSubmodule =
      (LinearMap.range ((euclidVectorL (k + (m + 2))).comp
        ((lineShear (fderiv ℝ (fun y ↦ C.height (fun _ ↦ 1) D (y, q.1.2.1))
          (horizontal k (m + 1) fun i ↦ q.1.1 (Sum.inr i)))
          (C.plane (fun _ ↦ 1) D q.1.2.1) τ).comp
            ((C.endFrame hmeet D q.1.2).1
              (StartChange.onwardTime 1 τ)))).toLinearMap)ᗮ :=
  C.toSubmodule_label_waitStage_of_plane D q _ (C.plane_endFrames hmeet D q.1.2) τ

/-- **The parameters depend on the turns of the sources alone.** -/
theorem endFrames_congr {r' : Fin (k + (m + 1))} (C' : GraphChoice S r')
    (hmeet' : C'.EndsInMeet p g)
    (e : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C.sourceTurn D s = C'.sourceTurn D s) :
    C.endFrames hmeet = C'.endFrames hmeet' :=
  C.planeSources.frames_congr hmeet C'.planeSources hmeet' e

end GraphChoice

end TangleGeneral.Higher

end
