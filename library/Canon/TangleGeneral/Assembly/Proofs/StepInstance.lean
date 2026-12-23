import Canon.TangleGeneral.Assembly.Proofs.StepBandInputs
import Canon.TangleGeneral.Assembly.Proofs.StepCornerClasses
import Canon.TangleGeneral.Assembly.Proofs.StepDiscMaps
import Canon.TangleGeneral.Assembly.Proofs.StepValuesMarked
import Canon.TangleGeneral.Higher.Proofs.Cap.BandLabel
import Canon.TangleGeneral.Higher.Proofs.Cap.Instance
import Canon.TangleGeneral.Higher.Proofs.Pairs.OldCorner
import Canon.TangleGeneral.Higher.Proofs.Pairs.PairBirth
import Canon.TangleGeneral.Higher.Proofs.Pairs.Parameters

/-!
# The exports of a step at the labels of caps

Over the smooth families of frames of caps the configurations of a step are those on the band of
the boundary spheres with paths from their straight values, and its pairs are the configurations
of births over the parameters of pairs with paths of labels, with a constant mark which reads the
rows.  Their old data have degenerate regular boxes, so they have units exactly when the caps read
in their corners are universal.  These give the exports of the step from the cover of the first
step, the births, the later steps and the values over the objects.

## Main definitions

* `TangleGeneral.Higher.capStepConfigurations`, `capStepSections`: configurations and sections.
* `TangleGeneral.Higher.unitCorners`: the configurations with universal caps in the corners.

## Main results

* `TangleGeneral.Higher.classesOver_birthOldCells`: **unit data are universal caps in the
  corners.**
* `TangleGeneral.Higher.nonempty_stepInputs_smoothFrameSet`: **the exports of a step.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open SSet.modelCategoryQuillen
open CobordismLow.Local (pairCorner pairRegion)
open CobordismGeneral.Generation (cubeOld cubeRegion cubeFaces)
open CobordismGeneral.Values (mirrorRegion)
open Canon (mapSpace)
open TangleGeneral.Local (Sub classesOver pointClasses toPairs prism)
open TangleGeneral.Generation (IsAttached cellWith cellBoundaryWith cellBoundaryWithι
  cubeOld_le_region)
open TangleGeneral.Glued (sectionSpace withPathsFst withConstPaths elementDegree element
  simplexOfParams)
open TangleGeneral.DimensionOne (classesBelow pairsSection signedFamily)
open TangleGeneral.Values (shape shapeMap plane cubeReading cubeFaces_pairOld_le capClasses
  IsBirth IsMirroredBirth shiftedCorner regionCorner)
open TangleGeneral.Continuous (MarkCondition markedSub_le_joinMeet)
open TangleGeneral.Labels (baseMap)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ}

/-- The boundary of the cell of caps, as a diagram over the index of the step. -/
abbrev stepCellBoundary (k m : ℕ) : Local.Diagram (k + (m + 1 + 1)) :=
  representableBoundary (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1))

section Configurations

variable {A : Local.Diagram (k + (m + 1 + 1))}
  (a : elementDegree (smoothFrameSet k (m + 1) : SSet.{0}) ⋙ prism A ⟶
    timedBandLabels (smoothFrameSet k (m + 1)).ι capBandPlanes)
  (Z : Local.Diagram (k + (m + 1 + 1)))

/-- **The configurations of the caps of a step**: on the band of their boundary spheres, with
paths from their straight values. -/
abbrev capStepConfigurations : SSet.{0} :=
  stepConfigurations (smoothFrameSet k (m + 1)).ι capBandPlanes a Z

variable (w : Mark k (m + 1))
  {straight : A ⋙ tensorRight (smoothFrameSet k (m + 1) : SSet.{0}) ⟶
    (markedPart k (m + 1) 0).toDiagram}
  (hstraight : ∀ (l : SimplexCategory) (s : (smoothFrameSet k (m + 1) : SSet.{0}).obj (op l)),
    a.app (element s) ≫ (timedBandReceive (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι
        capBandPlanes w
        capBandLabel fun _ ↦ rfl).app (element s) =
      simplexOfParams A s ≫ straight)
  (H : (A ⋙ tensorRight (smoothFrameSet k (m + 1) : SSet.{0})) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (markedPart k (m + 1) 0).toDiagram)
  (h₀ : ∀ j, SSet.ι₀ ≫ H.app j = straight.app j)

/-- **Their sections from maps out of the bottom.** -/
abbrev capStepSections :
    mapSpace (markedPart k (m + 1) 0).toDiagram Z ⟶
      sectionSpace (stepLabel (smoothFrameSet k (m + 1)).ι capBandPlanes a Z) :=
  stepSections (smoothFrameSet k (m + 1)).ι capBandPlanes a Z w capBandLabel (fun _ ↦ rfl)
    hstraight H h₀

end Configurations

section Pairs

/-- The old data of the pairs of the first step, over the parameters with paths of labels. -/
abbrev stepOldCells {v : Mark k (m + 1)} (hv : ReadsRows (0 : Fin (m + 2)) v) :
    (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight (pairParameters k (0 : Fin (m + 2))) ⟶
      (markedPart k (m + 1) 1).toDiagram :=
  birthOldCells (withPathsFst (shearedFrames (0 : Fin (m + 2)))) (cubeOld_le_region (k + m))
    (Nat.zero_le m) hv

/-- Their births. -/
abbrev stepBirthCells {v : Mark k (m + 1)} (hv : ReadsRows (0 : Fin (m + 2)) v) :
    (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight (pairParameters k (0 : Fin (m + 2))) ⟶
      (markedPart k (m + 1) 2).toDiagram :=
  pairBirthCells (withPathsFst (shearedFrames (0 : Fin (m + 2)))) (Nat.zero_le m) hv

/-- The old data of the births are those of the pairs. -/
theorem stepOldCells_birth {v : Mark k (m + 1)} (hv : ReadsRows (0 : Fin (m + 2)) v) :
    Functor.whiskerRight (shapeMap (cubeOld_le_region (k + m)))
        (tensorRight (pairParameters k (0 : Fin (m + 2)))) ≫ stepBirthCells hv =
      stepOldCells hv ≫ Sub.homOfLE (monotone_markedPart (Nat.le_succ 1)) :=
  birthOldCells_homOfLE _ _ _ _ _ _ (pairBirthCells_ι _ _ _)

/-- **Along constant paths they are the old data over the parameters of pairs.** -/
theorem whiskerLeft_stepOldCells {v : Mark k (m + 1)} (hv : ReadsRows (0 : Fin (m + 2)) v)
    {B : SSet.{0}} (ρ : B ⟶ (rowFrameSet k (m + 1) (0 : Fin (m + 2)) : SSet.{0})) :
    Functor.whiskerLeft (shape (cubeOld (k + m))).toDiagram
        ((tensoringRight SSet.{0}).map (ρ ≫ withConstPaths (shearedFrames (0 : Fin (m + 2))))) ≫
        stepOldCells hv =
      birthOldCells ρ (cubeOld_le_region (k + m)) (Nat.zero_le m) hv := by
  refine (whiskerLeft_birthOldCells _ _ _ _ _).trans ?_
  rw [Category.assoc, Glued.withConstPaths_fst, Category.comp_id]

variable {C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))} (hC : IsTangleTarget k C)
  {v : Mark k (m + 1)} (hv : ReadsRows (0 : Fin (m + 2)) v)
  {X Q : SSet.{0}} {π : Q ⟶ (smoothFrameSet k (m + 1) : SSet.{0})}
  (q : X ⟶ sectionSpace π)
  (γ : mapSpace (markedPart k (m + 1) 1).toDiagram (Canon.InjectiveReplacement.obj C) ⟶ X)
  (r : pullback (pairLabel (k := k) (0 : Fin (m + 2))) π ⟶
    mapSpace (shape pairCorner).toDiagram (plane (k + m) (Canon.InjectiveReplacement.obj C)))

/-- The configurations which read universal caps in the corners. -/
abbrev unitCorners :
    Set (SSet.π₀ (pullback (pairLabel (k := k) (0 : Fin (m + 2))) π : SSet.{0})) :=
  SSet.mapπ₀ r ⁻¹' capClasses (Y := plane (k + m) (Canon.InjectiveReplacement.obj C))
    (Values.plane_replacement hC (Nat.le_add_right k (m + 1))).1

/-- **Unit data of the pairs are universal caps in the corners**, when the configurations read
the corners of the old data. -/
theorem classesOver_birthOldCells
    (hr : ∀ (s : (pairParameters k (0 : Fin (m + 2))) _⦋0⦌)
      (o : (markedPart k (m + 1) 1).toDiagram ⟶ Canon.InjectiveReplacement.obj C),
      SSet.π₀.mk (r.app (op ⦋0⦌) ((signedFamily (pairLabel 0) q γ).app (op ⦋0⦌)
          (s, mapSpace.ofHom o))) =
        SSet.π₀.mk ((Values.toCorner (plane (k + m) _)).app (op ⦋0⦌)
          ((cubeReading (k + m) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
            (mapSpace.ofHom (Local.insertAt _ s ≫ stepOldCells hv ≫ o))))) :
    classesOver _ (stepOldCells hv)
        (pointClasses _ (unitClasses hC) (pairParameters k (0 : Fin (m + 2)))) =
      Values.sectionsThrough (signedFamily (pairLabel 0) q γ) (unitCorners hC r) := by
  choose w hw hleft hright using exists_degenerate_birthOldCells
    (withPathsFst (shearedFrames (k := k) (0 : Fin (m + 2)))) (cubeOld_le_region (k + m))
    (Nat.zero_le m) hv
  refine classesOver_unitClasses_of_corner q γ (pairLabel 0) _ w hw hleft hright r fun s o ↦ ?_
  rw [hr s o]
  refine congrArg SSet.π₀.mk ?_
  have hw' : mapSpace.ofHom (w s) = (cubeReading (k + m) (cubeFaces_pairOld_le _)
      (markedPart k (m + 1) 1).toDiagram).app (op ⦋0⦌)
        (mapSpace.ofHom (Local.insertAt _ s ≫ stepOldCells hv)) := hw s
  rw [← Category.assoc, ← Canon.mapSpace.postcomp_ofHom (Local.insertAt _ s ≫ stepOldCells hv) o,
    ← NatTrans.comp_app_apply (mapSpace.postcomp _ o), Values.cubeReading_postcomp,
    NatTrans.comp_app_apply, ← hw']
  exact (congrArg ((Values.toCorner (plane (k + m) _)).app (op ⦋0⦌))
    (Canon.mapSpace.postcomp_ofHom _ _)).trans (Canon.mapSpace.precomp_ofHom _ _)

end Pairs

section Inputs

variable {C : NUpleSimplicialSpace.{0} (k + (m + 1 + 1))}

/-- **The exports of a step at the labels of caps** from the cover of its first step with pairs on
the meets, births with mirrored ones, later steps which change no maps and values over the
objects, when the configurations read the corners of the old data of pairs. -/
theorem nonempty_stepInputs_smoothFrameSet
    {att : cellBoundaryWith (k + (m + 1)) (smoothFrameSet k (m + 1) : SSet.{0}) ⟶
      (markedPart k (m + 1) 0).toDiagram}
    {c : cellWith (k + (m + 1)) (smoothFrameSet k (m + 1) : SSet.{0}) ⟶
      (markedPart k (m + 1) 1).toDiagram}
    (h : IsAttached (cellBoundaryWithι (k + (m + 1)) _) att c
      (Sub.homOfLE (monotone_markedPart (Nat.zero_le 1))))
    (hC : IsTangleTarget k C)
    (a : elementDegree (smoothFrameSet k (m + 1) : SSet.{0}) ⋙
        prism (stepCellBoundary k m) ⟶
      timedBandLabels (smoothFrameSet k (m + 1)).ι capBandPlanes)
    (w : Mark k (m + 1))
    {straight : cellBoundaryWith (k + (m + 1)) (smoothFrameSet k (m + 1) : SSet.{0}) ⟶
      (markedPart k (m + 1) 0).toDiagram}
    (hstraight : ∀ (l : SimplexCategory) (s : (smoothFrameSet k (m + 1) : SSet.{0}).obj (op l)),
      a.app (element s) ≫ (timedBandReceive (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι
        capBandPlanes w
          capBandLabel fun _ ↦ rfl).app (element s) =
        simplexOfParams (stepCellBoundary k m) s ≫ straight)
    (H : cellBoundaryWith (k + (m + 1)) (smoothFrameSet k (m + 1) : SSet.{0}) ⋙
      tensorRight (Δ[1] : SSet.{0}) ⟶ (markedPart k (m + 1) 0).toDiagram)
    (h₀ : ∀ i, SSet.ι₀ ≫ H.app i = straight.app i) (h₁ : ∀ i, SSet.ι₁ ≫ H.app i = att.app i)
    {v : Mark k (m + 1)} (hv : ReadsRows (0 : Fin (m + 2)) v)
    (r : pullback (pairLabel (k := k) (0 : Fin (m + 2)))
        (pullback.fst (stepBoundary (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes
          a
          (Canon.InjectiveReplacement.obj C))
          (mapSpace.precomp (representableBoundaryι _) (Canon.InjectiveReplacement.obj C)) ≫
            stepLabel (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes a
              (Canon.InjectiveReplacement.obj C)) ⟶
      mapSpace (shape pairCorner).toDiagram (plane (k + m) (Canon.InjectiveReplacement.obj C)))
    (hr : ∀ (s : (pairParameters k (0 : Fin (m + 2))) _⦋0⦌)
      (o : (markedPart k (m + 1) 1).toDiagram ⟶ Canon.InjectiveReplacement.obj C),
      SSet.π₀.mk (r.app (op ⦋0⦌) ((signedFamily (pairLabel 0)
          (pairsSection _ (stepSections_boundary (k := k) (n := m + 1)
            (smoothFrameSet k (m + 1)).ι capBandPlanes a (Canon.InjectiveReplacement.obj C) w
            capBandLabel (fun _ ↦ rfl) hstraight H h₀ h₁))
          (toPairs (Canon.InjectiveReplacement.obj C) h.comm)).app (op ⦋0⦌)
            (s, mapSpace.ofHom o))) =
        SSet.π₀.mk ((Values.toCorner (plane (k + m) _)).app (op ⦋0⦌)
          ((cubeReading (k + m) (cubeFaces_pairOld_le _) _).app (op ⦋0⦌)
            (mapSpace.ofHom (Local.insertAt _ s ≫ stepOldCells hv ≫ o)))))
    (classes : ℕ → MarkCondition k (m + 1 + 1) (Mark k (m + 1)))
    (hscale : ∀ l, (classes l).scale = (filtrationCondition k (m + 1) 1).scale)
    (hopen : ∀ l, (classes l).IsOpenCondition)
    (hle : ∀ l U e u, (classes l).Good U e u → (filtrationCondition k (m + 1) 2).Good U e u)
    (hcov : (filtrationCondition k (m + 1) 2).IsCoveredBy classes)
    (hpairs : ∀ t : Finset ℕ, t.Nonempty → HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1))
      (classesOver _ (stepOldCells hv)
        (pointClasses _ (unitClasses hC) (pairParameters k (0 : Fin (m + 2)))))
      (markedSub_le_joinMeet (baseMap 0 k (m + 1 + 1)) hscale {t}))
    (mirror : (shape (cubeFaces (k + m) mirrorRegion)).toDiagram ⋙
      tensorRight (pairParameters k (0 : Fin (m + 2))) ⟶ (markedPart k (m + 1) 2).toDiagram)
    (hbirth : ∀ s : (pairParameters k (0 : Fin (m + 2))) _⦋0⦌,
      ∃ (u : (shape pairRegion).toDiagram ⟶ plane (k + m) (markedPart k (m + 1) 2).toDiagram)
        (u' : (shape mirrorRegion).toDiagram ⟶ plane (k + m) (markedPart k (m + 1) 2).toDiagram),
        mapSpace.ofHom u =
            (cubeReading (k + m) (s := pairRegion) (S := cubeRegion (k + m)) le_rfl _).app _
              ((Local.member _ _ _).app (op ⦋0⦌) (s, mapSpace.ofHom (stepBirthCells hv))) ∧
          mapSpace.ofHom u' =
            (cubeReading (k + m) (S := cubeFaces (k + m) mirrorRegion) le_rfl _).app _
              ((Local.member _ _ _).app (op ⦋0⦌) (s, mapSpace.ofHom mirror)) ∧
          IsBirth u ∧ IsMirroredBirth u' ∧
            SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ u')) =
              SSet.π₀.mk (regionCorner (mapSpace.ofHom u)))
    (hlater : ∀ l, 2 ≤ l → l < m + 1 + 2 → Canon.IsWeakEquivalence
      (mapSpace.precomp (Sub.homOfLE (monotone_markedPart (k := k) (n := m + 1) l.le_succ))
        (Canon.InjectiveReplacement.obj C)))
    (hvalues : ∀ x : C.Obj, Nonempty (RegularValues
      (regularAttachedPoint k (m + 1) (zeroMark k (m + 1)))
      (representableBoundaryι (cellIndex (k + (m + 1) + 1) (k + (m + 1) + 1)))
      (stepBoundary (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes a
          (Canon.InjectiveReplacement.obj C))
      (classesBelow (pullback.snd (pairLabel (k := k) (0 : Fin (m + 2))) _) (unitCorners hC r))
      (capStepSections a (Canon.InjectiveReplacement.obj C) w hstraight H h₀) x)) :
    Nonempty (StepInputs h hC) :=
  have hT := Local.isTarget_replacement hC.isNFoldSegal.1 fun d ↦ hC.kanComplex d.unop
  ⟨{ configurations := capStepConfigurations a (Canon.InjectiveReplacement.obj C)
     kanComplex_configurations := kanComplex_stepConfigurations (k := k) (n := m + 1)
       (smoothFrameSet k (m + 1)).ι capBandPlanes a hT
     label := stepLabel (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes a _
     boundary := stepBoundary (k := k) (n := m + 1) (smoothFrameSet k (m + 1)).ι capBandPlanes a _
     sections := capStepSections a (Canon.InjectiveReplacement.obj C) w hstraight H h₀
     sections_boundary := stepSections_boundary (k := k) (n := m + 1)
       (smoothFrameSet k (m + 1)).ι capBandPlanes a _ w capBandLabel (fun _ ↦ rfl) hstraight H
       h₀ h₁
     index := Unit
     parameters := fun _ ↦ pairParameters k (0 : Fin (m + 2))
     parameterLabel := fun _ ↦ pairLabel 0
     fibration_parameterLabel := fun _ ↦ inferInstance
     old := fun _ ↦ stepOldCells hv
     unitConfigurations := fun _ ↦ unitCorners hC r
     classesOver_old := fun _ ↦ classesOver_birthOldCells hC hv _ _ r hr
     classes := classes
     scale_classes := hscale
     isOpenCondition_classes := hopen
     classes_le := hle
     isCoveredBy_classes := hcov
     hasPairs := fun t ht ↦ by rw [Set.iInter_const]; exact hpairs t ht
     birth := fun _ ↦ stepBirthCells hv
     mirroredBirth := fun _ ↦ mirror
     old_birth := fun _ ↦ stepOldCells_birth hv
     isBirth := fun _ ↦ hbirth
     later := hlater
     regularValues := fun x ↦ by rw [Set.iInter_const]; exact hvalues x }⟩

end Inputs

end TangleGeneral.Higher

end
