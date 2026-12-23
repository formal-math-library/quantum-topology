import Canon.TangleGeneral.Assembly.Proofs.StepCutMembers
import Canon.TangleGeneral.Assembly.Proofs.StepPairCorners
import Canon.TangleGeneral.Higher.Proofs.Pairs.CutMarks

/-!
# The corners of pairs at the frames of caps are read

The members with the middle cut in the band, their straightening and the caps with the middle cut
and zero marks are such as give readings of corners.  So in every step the configurations over the
parameters of pairs with paths read the corners of the old data, and at constant paths glue them
from these members and the caps.

## Main results

* `TangleGeneral.Higher.exists_reading_pairLabel_capFrames`: **the corners of a step.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open CobordismLow.Local (pairCorner cornerBoundary)
open Canon (mapSpace)
open TangleGeneral.Local (Sub insertAt toPairs)
open TangleGeneral.Glued (singOverLabel prismedOver graphOver)
open TangleGeneral.DimensionOne (pairsSection signedFamily)
open TangleGeneral.Values (shape plane cubeReading cubeFaces_pairOld_le)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))}

/-- The members of the cube over the boundary of the corner of a step. -/
abbrev stepCutMembers (k m : ℕ) :=
  cutBandMembers (k := k) (n := m) (p := 0)
    (𝟙 (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0}))

/-- The caps with the middle cut of a step, with zero marks. -/
abbrev stepCutCorner (k m : ℕ) :
    (Values.cube (k + m)).obj (shape pairCorner).toDiagram ⋙
        tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0}) ⟶
      (markedPart k (m + 1) 1).toDiagram :=
  Functor.whiskerRight (Values.cubeShapeIso (k + m) pairCorner).hom (tensorRight _) ≫
    cutCorner (𝟙 _) (zeroMark k (m + 1))

/-- The straightened boundary of the corner of a step, at the bottom. -/
abbrev stepCutStraightening (k m : ℕ) :=
  cutStraightening (k := k) (n := m) (p := 0)
      (𝟙 (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})) ≫
    regularToBottom (zeroMark k (m + 1))

/-- On the sides of the square it is the straightening of the caps. -/
theorem stepCutStraightening_sides :
    Functor.whiskerRight (Functor.whiskerRight ((Values.cube (k + m)).map
          (Values.faceTraceMap cornerBoundary Values.squareFace Values.squareFace_mem))
            (tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})))
            (tensorRight (Δ[1] : SSet.{0})) ≫ stepCutStraightening k m =
        Functor.whiskerRight (Functor.whiskerRight (Values.sidesInBoundary (k + m))
            (tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})) ≫
          Functor.whiskerLeft _
            ((tensoringRight SSet.{0}).map (shearedFrames (k := k) (0 : Fin (m + 2)))))
            (tensorRight (Δ[1] : SSet.{0})) ≫
          (straightBoundary k (m + 1) ≫ regularToBottom (zeroMark k (m + 1))) :=
  congrArg (· ≫ regularToBottom (zeroMark k (m + 1)))
    (cutStraightening_sides (𝟙 (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})))

/-- It ends at the boundary of the caps with the middle cut. -/
theorem ι₁_stepCutStraightening (i : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ) :
    SSet.ι₁ ≫ (stepCutStraightening k m).app i =
      (cutCube (𝟙 (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})) ≫
        regularToBottom (zeroMark k (m + 1))).app i :=
  congrArg (· ≫ (regularToBottom (zeroMark k (m + 1))).app i)
    (Slices.ι₁_straighten (r := 0) (e := k) (n := m + 1) (cutCube (𝟙 _)) i
      (keepsMiddles_cutCube (𝟙 _)))

/-- A reading of a step glues the corners of constant paths from the cut members and the caps. -/
abbrev IsStepGlueReading (r : pullback (pairLabel (k := k) (0 : Fin (m + 2)))
      (pullback.fst (stepBoundary (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes
        (capBoundaryMembers k (m + 1)) (Canon.InjectiveReplacement.obj C))
        (mapSpace.precomp (representableBoundaryι _) (Canon.InjectiveReplacement.obj C)) ≫
          stepLabel (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes
            (capBoundaryMembers k (m + 1)) (Canon.InjectiveReplacement.obj C)) ⟶
    mapSpace (shape pairCorner).toDiagram (plane (k + m) (Canon.InjectiveReplacement.obj C))) :
    Prop :=
  IsGlueReading (j := k + m) (shearedFrames (k := k) (0 : Fin (m + 2)))
    (singOverLabel (prismedOver (N := k + m + 2) (timedBandLabels (k := k) (n := m + 1)
      (smoothFrameSet k (m + 1)).ι capBandPlanes)) (Canon.InjectiveReplacement.obj C))
    (graphValue (N := k + m + 2) (Canon.InjectiveReplacement.obj C)
      (capBoundaryMembers k (m + 1)))
    (Glued.singOverAlong (N := k + m + 2) (shearedFrames (k := k) (0 : Fin (m + 2)))
      (P := prismedOver (N := k + m + 2) (timedBandLabels (k := k) (n := m + 1)
        (smoothFrameSet k (m + 1)).ι capBandPlanes))
      (graphOver (N := k + m + 2) (D := (CategoryOfElements.map
        (shearedFrames (k := k) (0 : Fin (m + 2)))).op ⋙
          timedBandLabels (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes)
            (stepCutMembers k m))
      (Canon.InjectiveReplacement.obj C))
    (Glued.constPathCaps (shearedFrames (k := k) (0 : Fin (m + 2))) _ ≫ r)

/-- **The corners of a step**: readings of the old data, glued from the cut members at constant
paths. -/
theorem exists_reading_pairLabel_capFrames (hC : IsTangleTarget k C) {v : Mark k (m + 1)}
    (hv : ReadsRows (0 : Fin (m + 2)) v) :
    ∃ r : pullback (pairLabel (k := k) (0 : Fin (m + 2)))
        (pullback.fst (stepBoundary (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes
          (capBoundaryMembers k (m + 1)) (Canon.InjectiveReplacement.obj C))
          (mapSpace.precomp (representableBoundaryι _) (Canon.InjectiveReplacement.obj C)) ≫
            stepLabel (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes
              (capBoundaryMembers k (m + 1)) (Canon.InjectiveReplacement.obj C)) ⟶
      mapSpace (shape pairCorner).toDiagram (plane (k + m) (Canon.InjectiveReplacement.obj C)),
      (∀ (s : (pairParameters k (0 : Fin (m + 2))) _⦋0⦌)
        (o : (markedPart k (m + 1) 1).toDiagram ⟶ Canon.InjectiveReplacement.obj C),
        SSet.π₀.mk (r.app (op ⦋0⦌) ((signedFamily (pairLabel 0)
            (pairsSection _ (stepSections_boundary (k := k) (n := m + 1)
              (smoothFrameSet k (m + 1)).ι capBandPlanes (capBoundaryMembers k (m + 1))
              (Canon.InjectiveReplacement.obj C) (zeroMark k (m + 1)) capBandLabel (fun _ ↦ rfl)
              (capBoundaryMembers_receive (zeroMark k (m + 1)))
              (straightBoundary k (m + 1) ≫ regularToBottom (zeroMark k (m + 1))) (fun _ ↦ rfl)
              (ι₁_straightBoundary · (zeroMark k (m + 1)))))
            (toPairs (Canon.InjectiveReplacement.obj C) isAttached_capTop.comm)).app
              (op ⦋0⦌) (s, mapSpace.ofHom o))) =
          SSet.π₀.mk ((Values.toCorner (plane (k + m) _)).app (op ⦋0⦌)
            ((cubeReading (k + m) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
              (mapSpace.ofHom (insertAt _ s ≫ stepOldCells hv ≫ o))))) ∧
      IsStepGlueReading r :=
  exists_reading_pairLabel_of_bandMembers hC hv (stepCutMembers k m)
    (straightB := Slices.straightenEnd (r := 0) (e := k) (n := m + 1) (cutCube (𝟙 _))
      (keepsMiddles_cutCube (𝟙 _)) ≫ regularToBottom (zeroMark k (m + 1)))
    (Wb := cutCube (𝟙 _) ≫ regularToBottom (zeroMark k (m + 1)))
    (fun l s ↦ cutBandMembers_receive (𝟙 _) (zeroMark k (m + 1)) l s)
    (fun L s ↦ cutBandMembers_sides (𝟙 _) L s)
    (stepCutStraightening k m) (fun _ ↦ rfl)
    (ι₁_stepCutStraightening (k := k) (m := m)) stepCutStraightening_sides
    (Wc := stepCutCorner k m) (cutCube_corner (𝟙 _) (zeroMark k (m + 1)))
    (cornerCell_cutCorner (𝟙 _) (zeroMark k (m + 1)))
    fun s ↦ π₀_mk_cutCorner_eq_old v (zeroMark k (m + 1)) (𝟙 _)
      (Generation.cubeOld_le_region (k + m)) hv s

end TangleGeneral.Higher

end
