import Canon.TangleGeneral.Higher.Proofs.Meets.MovedEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.SqueezeEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.TurnEnd

/-!
# The turns at the end over parameters mapped to those of a meet

Parameters may lie over those of a meet, as those with a sign do at the top axis, and carry
varying marks.  A deformation into them ends, after the scaling by the factors of the squeeze and
the turns, at the starts of the long boxes with these moving marks, when its end is the graph over
the planes of the frames with the height of the start and the marks carried by the map.

## Main results

* `TangleGeneral.Higher.turnEndStage_eq_boxStart_movedBend`: **the turns end at these starts.**
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.exists_turnEnd`: **scaling and turning.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open HigherCat (extSimplexTop)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hone : ∃ i : s, g i = 1)
  {T : SSet.{0}} (θ : T ⟶ meetParameters p g s)
  (μ : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)}

section Turns

variable (last : S.Stage) (u : ∀ {L : SimplexCategoryᵒᵖ}, S.Data L → (meetParameters p g s).obj L)
  (hcongr : ∀ {L : SimplexCategoryᵒᵖ} {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → u D = u D')
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (D : S.Data L),
    u (S.comap f D) = (meetParameters p g s).map f (u D))
  (hlast : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L),
    HasWaitingTurns hone (u D) (endFamily last D))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (γ : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2))) × ExtSimplex L.unop.len,
      PlanePath k (m + 2))) (h : HasEndsOf (endFamily last D) γ),
    changePaths (endFamily last D) γ h ∈ Z.obj L)

/-- **The turns end at the starts of the long boxes with moving marks** where the end of the last
deformation has their intervals, points and marks. -/
theorem turnEndStage_eq_boxStart_movedBend {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (c : d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) (z : T.obj L)
    (hu : u D = θ.app L z)
    (hI : (endFamily last D).I = startIntervals c)
    (hM : ∀ x : Total 0 (k + (m + 2)) L.unop.len, x ∈ (endFamily last D).M ↔
      x.2 ∈ boxFamily (endFamily last D).I ∧
      (fun r ↦ horizontal k (m + 1) x.2.1 r /
          squeezeScale p (meetMap p hone (startDir (smoothPoint (u D) x.2.2).1)) r) ∈
        LinearMap.range (startDir (smoothPoint (u D) x.2.2).1).toLinearMap ∧
      x.2.1 (Fin.last (k + (m + 1))) =
        meetStartHeight hone (u D) (horizontal k (m + 1) x.2.1, x.2.2.1))
    (hmark : ∀ q, ((endFamily last D).label q).1.1.2 =
      squeezeMark p (meetMap p hone (startDir (smoothPoint (u D) q.1.2).1))
        ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) q.1.2)) :
    (S.toSimplex
        ((turnEndStage hone last u hcongr hnat hlast hmem).deform (fun _ ↦ 1) D)).1 =
      ((boxStart (movedBend (fun z ↦ meetValue hone (θ.app _ z))
        (fun z ↦ contDiff_meetValue hone (θ.app _ z))
        (fun z ↦ exists_isRowPositive_meetValue hone (θ.app _ z))
        (fun φ z ↦ meetValue_comp_map hone θ φ z) (θ ≫ meetInclusion p _) μ
        (θ ≫ meetWeights hone))).app d).app L (ULift.up c, z) := by
  rw [hu] at hM hmark
  rw [turnEndStage, PathChoice.toSimplex_stage]
  refine eq_boxStart_movedBend_app hone θ μ (ULift.up c, z) _ hI hM (fun q ↦ hmark q)
    fun q t ↦ ?_
  refine (toSubmodule_endPaths hone (u D) _ q.1 t).trans ?_
  rw [show stepShare (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) q.1.2 = 1 from
    Subtype.ext (ExtSimplex.stepTime_one _), endFrame_one, hu]
  rfl

end Turns

/-- **Scaling by the factors of the squeeze and turning**: a reached deformation whose end is the
graph over the planes of the frames with the height of the start and the marks carried by the map
leads to the starts of the long boxes with moving marks. -/
theorem SimplexData.Stage.IsReached.exists_turnEnd {f₀ last : S.Stage}
    (hreach : SimplexData.Stage.IsReached f₀ last) (u : (Z : SSet) ⟶ T)
    (c : ∀ {L : SimplexCategoryᵒᵖ}, S.Data L →
      (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)))) :
    let v := fun {L : SimplexCategoryᵒᵖ} (D : S.Data L) ↦ (u ≫ θ).app L (S.toSimplex D)
    let Φ := CoordinateFactors.ofFrames hone v (fun h ↦ congrArg ((u ≫ θ).app _) h)
      (fun f D ↦
      (congrArg ((u ≫ θ).app _) (S.toSimplex_comap f D)).trans
        (NatTrans.naturality_apply (u ≫ θ) f _))
    ∀ (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
        Φ.scaled (last.map 1 ≫ Z.ι) w D ∈ Z.obj L)
      (_ : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L),
        HasWaitingTurns hone (v D) (endFamily (Φ.stageAfter last hzoom) D))
      (_ : ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L)
        (γ : C(EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2))) × ExtSimplex L.unop.len,
          PlanePath k (m + 2))) (h : HasEndsOf (endFamily (Φ.stageAfter last hzoom) D) γ),
        changePaths (endFamily (Φ.stageAfter last hzoom) D) γ h ∈ Z.obj L)
      (P : ∀ {L : SimplexCategoryᵒᵖ}, S.Data L → (Fin (L.unop.len + 1) → ℝ) →
        (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ))
      (h : ∀ {L : SimplexCategoryᵒᵖ}, S.Data L →
        (Fin (k + (m + 1)) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ)
      (_ : ∀ {L} (D : S.Data L), (endFamily last D).I = meetEndIntervals hone (v D) (c D))
      (_ : ∀ {L} (D : S.Data L),
        (endFamily last D).M = planeGraphSet (fun _ ↦ 0) (P D) (h D) (endFamily last D).I)
      (_ : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) y,
        P D x.1 y = y ↔ y ∈ LinearMap.range (startDir (smoothPoint (v D) x).1).toLinearMap)
      (_ : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) y, P D x.1 y = y →
        h D (y, x.1) = meetStartHeight hone (v D) ((fun r ↦
          squeezeScale p (meetMap p hone (startDir (smoothPoint (v D) x).1)) r * y r), x.1))
      (_ : ∀ {L} (D : S.Data L) q, ((endFamily last D).label q).1.1.2 =
        (markTwistAction k (m + 1)).act (timesEuclid (horizontalLift
            ((meetValue hone (v D) q.1.2.1).comp
              (axisShift (meetValue hone (v D) q.1.2.1)))))
          (shearRowMark p (meetValue hone (v D) q.1.2.1)
            ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from
              μ.app L (u.app L (S.toSimplex D))) q.1.2))),
      ∃ e : S.Stage, SimplexData.Stage.IsReached f₀ e ∧
        ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
          (S.toSimplex (e.deform (fun _ ↦ 1) D)).1 =
            ((boxStart (movedBend (fun z ↦ meetValue hone (θ.app _ z))
              (fun z ↦ contDiff_meetValue hone (θ.app _ z))
              (fun z ↦ exists_isRowPositive_meetValue hone (θ.app _ z))
              (fun φ z ↦ meetValue_comp_map hone θ φ z) (θ ≫ meetInclusion p _) μ
              (θ ≫ meetWeights hone))).app d).app L
                (ULift.up (c D), u.app L (S.toSimplex D)) := by
  intro v Φ hzoom hwait hpaths P h hI hM hP hh hmark
  have hcongr : ∀ {L : SimplexCategoryᵒᵖ} {D D' : S.Data L},
      S.toSimplex D = S.toSimplex D' → v D = v D' := fun h ↦
    congrArg ((u ≫ θ).app _) h
  have hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (D : S.Data L),
      v (S.comap f D) = (meetParameters p g s).map f (v D) :=
    fun f D ↦ (congrArg ((u ≫ θ).app _) (S.toSimplex_comap f D)).trans
      (NatTrans.naturality_apply (u ≫ θ) f _)
  refine ⟨_, isReached_turnEndStage hone _ v hcongr hnat hwait hpaths
    (hreach.stageAfter Φ hzoom), fun L D ↦ ?_⟩
  have e : endFamily (Φ.stageAfter last hzoom) D =
      coordinateZoom (contDiff_meetEndSizes hone (v D)) (meetEndSizes_pos hone (v D))
        (endFamily last D) := Φ.toSimplex_stageAfter_one last hzoom D
  obtain ⟨hI', hM', hmark'⟩ := coordinateZoom_isStart hone (v D) (c D) _ (endFamily last D)
    (hI D) (hM D) (hP D) (hh D) (hmark D)
  refine turnEndStage_eq_boxStart_movedBend hone θ μ _ v hcongr hnat hwait hpaths D (c D)
    (u.app L (S.toSimplex D)) rfl ?_ ?_ ?_ <;> rw [e]
  exacts [hI', hM', hmark']

end TangleGeneral.Higher

end
