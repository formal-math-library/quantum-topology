import Canon.TangleGeneral.Assembly.Proofs.InputsCaps
import Canon.TangleGeneral.Assembly.Proofs.StepBandBoundary
import Canon.TangleGeneral.Assembly.Proofs.StepCornerBand
import Canon.TangleGeneral.Assembly.Proofs.StepInstance

/-!
# The corners of pairs at the frames of caps

Over the sheared frames let the cube over the boundary of a corner lie in the band, extending
the boundaries of caps on the sides, and be joined at the bottom, over the straightening of the
caps, to the boundary of cells which are the caps and have, at each vertex, the components of the
corners of the old data.  Then the configurations of a step over the parameters of pairs with
paths read the corners of the old data.

## Main results

* `TangleGeneral.Higher.exists_reading_pairLabel_of_bandMembers`: **the corners of a step.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open SSet.modelCategoryQuillen
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le)
open CobordismGeneral.Generation (cubeOld)
open Canon (mapSpace)
open TangleGeneral.Local (Sub insertAt toPairs prism)
open TangleGeneral.Generation (cubeOld_le_region)
open TangleGeneral.Glued (elementDegree element simplexOfParams singOverValue singOverLabel
  prismedOver graphOver)
open TangleGeneral.DimensionOne (pairsSection signedFamily)
open TangleGeneral.Values (cube shape shapeMap plane cubeReading cubeFaces_pairOld_le cornerInOld
  cornerCell sidesInBoundary squareFace squareFace_mem faceTraceMap)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))}

/-- The configurations with paths and caps of a step form a fibration over the labels. -/
theorem fibration_bandCaps (hC : IsTangleTarget k C) :
    Fibration (pullback.fst (Glued.pathEndValue (graphValue (N := k + m + 2)
        (Canon.InjectiveReplacement.obj C) (capBoundaryMembers k (m + 1))))
        (mapSpace.precomp (representableBoundaryι (cellIndex (k + m + 2) (k + m + 2)))
          (Canon.InjectiveReplacement.obj C)) ≫
      Glued.withPathsFst (graphValue (N := k + m + 2) (Canon.InjectiveReplacement.obj C)
        (capBoundaryMembers k (m + 1))) ≫
        singOverLabel (prismedOver (timedBandLabels (k := k) (n := m + 1)
          (smoothFrameSet k (m + 1)).ι capBandPlanes)) (Canon.InjectiveReplacement.obj C)) := by
  have hT := Local.isTarget_replacement hC.isNFoldSegal.1 fun d ↦ hC.kanComplex d.unop
  have h := fibration_stepLabel (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes
    (capBoundaryMembers k (m + 1)) hT
  have : Fibration (mapSpace.precomp (representableBoundaryι
      (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1))) (Canon.InjectiveReplacement.obj C)) :=
    mapSpace.fibration_precomp _ hT.fibrant
  have := Canon.fibration_pullback_fst (stepBoundary (k := k) (n := m + 1)
    (smoothFrameSet k (m + 1)).ι capBandPlanes (capBoundaryMembers k (m + 1))
    (Canon.InjectiveReplacement.obj C)) (mapSpace.precomp (representableBoundaryι
      (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1))) (Canon.InjectiveReplacement.obj C))
  exact inferInstanceAs (Fibration (pullback.fst (stepBoundary (k := k) (n := m + 1)
    (smoothFrameSet k (m + 1)).ι capBandPlanes (capBoundaryMembers k (m + 1))
    (Canon.InjectiveReplacement.obj C)) (mapSpace.precomp (representableBoundaryι
      (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1))) (Canon.InjectiveReplacement.obj C)) ≫
    stepLabel (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes
      (capBoundaryMembers k (m + 1)) (Canon.InjectiveReplacement.obj C)))

/-- **The corners of a step.**  Members of the cube over the boundary of a corner in the band over
the sheared frames, joined at the bottom to cells which are caps and have the components of the
corners of the old data, give readings of the corners over the parameters of pairs with paths,
which glue corners from the members and caps at constant paths. -/
theorem exists_reading_pairLabel_of_bandMembers
    (hC : IsTangleTarget k C) {v : Mark k (m + 1)} (hv : ReadsRows (0 : Fin (m + 2)) v)
    (b : elementDegree (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0}) ⋙
        prism ((cube (k + m)).obj (shape cornerBoundary).toDiagram) ⟶
      (CategoryOfElements.map (shearedFrames (k := k) (0 : Fin (m + 2)))).op ⋙
        timedBandLabels (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι
          (capBandPlanes (k := k) (n := m + 1)))
    {straightB Wb : (cube (k + m)).obj (shape cornerBoundary).toDiagram ⋙
        tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0}) ⟶
      (markedPart k (m + 1) 0).toDiagram}
    (hb : ∀ (l : SimplexCategory)
        (s : (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0}).obj (op l)),
      b.app (element s) ≫ (timedBandReceive (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι
          capBandPlanes (zeroMark k (m + 1)) capBandLabel fun _ ↦ rfl).app
            ((CategoryOfElements.map (shearedFrames (k := k) (0 : Fin (m + 2)))).op.obj
              (element s)) =
        simplexOfParams _ s ≫ straightB)
    (hba : ∀ (L : SimplexCategoryᵒᵖ)
        (s : (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0}).obj L),
      Functor.whiskerRight ((cube (k + m)).map
          (faceTraceMap cornerBoundary squareFace squareFace_mem))
            (tensorRight (SSet.stdSimplex.obj L.unop)) ≫ b.app (element s) =
        Functor.whiskerRight (sidesInBoundary (k + m))
            (tensorRight (SSet.stdSimplex.obj L.unop)) ≫
          (capBoundaryMembers k (m + 1)).app
            ((CategoryOfElements.map (shearedFrames (k := k) (0 : Fin (m + 2)))).op.obj
              (element s)))
    (HB : ((cube (k + m)).obj (shape cornerBoundary).toDiagram ⋙
        tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ (markedPart k (m + 1) 0).toDiagram)
    (hHB₀ : ∀ i, SSet.ι₀ ≫ HB.app i = straightB.app i)
    (hHB₁ : ∀ i, SSet.ι₁ ≫ HB.app i = Wb.app i)
    (hHB : Functor.whiskerRight (Functor.whiskerRight ((cube (k + m)).map
          (faceTraceMap cornerBoundary squareFace squareFace_mem))
            (tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})))
            (tensorRight (Δ[1] : SSet.{0})) ≫ HB =
        Functor.whiskerRight (Functor.whiskerRight (sidesInBoundary (k + m))
            (tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})) ≫
          Functor.whiskerLeft _
            ((tensoringRight SSet.{0}).map (shearedFrames (k := k) (0 : Fin (m + 2)))))
            (tensorRight (Δ[1] : SSet.{0})) ≫
          (straightBoundary k (m + 1) ≫ regularToBottom (zeroMark k (m + 1))))
    {Wc : (cube (k + m)).obj (shape pairCorner).toDiagram ⋙
        tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0}) ⟶
      (markedPart k (m + 1) 1).toDiagram}
    (hboundary : Functor.whiskerRight ((cube (k + m)).map (shapeMap cornerBoundary_le))
        (tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})) ≫ Wc =
      Wb ≫ Sub.homOfLE (monotone_markedPart (Nat.zero_le 1)))
    (hcell : Functor.whiskerRight (cornerCell (k + m))
        (tensorRight (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})) ≫ Wc =
      Functor.whiskerLeft _
          ((tensoringRight SSet.{0}).map (shearedFrames (k := k) (0 : Fin (m + 2)))) ≫
        capTop k m)
    (hu : ∀ s : (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0}) _⦋0⦌,
      SSet.π₀.mk (mapSpace.ofHom (insertAt _ s ≫ Wc)) =
        SSet.π₀.mk (mapSpace.ofHom (cornerInOld (k + m) ≫ insertAt _ s ≫
          birthOldCells (𝟙 _) (cubeOld_le_region (k + m)) (Nat.zero_le m) hv))) :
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
              timedBandLabels (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes) b)
          (Canon.InjectiveReplacement.obj C))
        (Glued.constPathCaps (shearedFrames (k := k) (0 : Fin (m + 2))) _ ≫ r) := by
  have hT := Local.isTarget_replacement hC.isNFoldSegal.1 fun d ↦ hC.kanComplex d.unop
  have hπ := fibration_bandCaps hC
  have key := exists_reading_pathEnd_of_bandMembers (j := k + m)
    (V := (markedPart k (m + 1) 1).toDiagram) (att := capBottom k m)
    (Canon.InjectiveReplacement.obj C)
    (timedBandReceive (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes
      (zeroMark k (m + 1)) capBandLabel fun _ ↦ rfl)
    (capBoundaryMembers k (m + 1)) (capBoundaryMembers_receive (zeroMark k (m + 1)))
    (straightBoundary k (m + 1) ≫ regularToBottom (zeroMark k (m + 1))) (fun _ ↦ rfl)
    (fun i ↦ ι₁_straightBoundary (k := k) (n := m + 1) i (zeroMark k (m + 1)))
    isAttached_capTop.comm
    (shearedFrames (k := k) (0 : Fin (m + 2))) b hb hba HB hHB₀ hHB₁ hHB hboundary hcell
    hT.fibrant hπ hu
  exact key

end TangleGeneral.Higher

end
