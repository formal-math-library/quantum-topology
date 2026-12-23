import Canon.TangleGeneral.DimensionOne.Proofs.BaseAligned
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.CappedConfigurations
import Canon.TangleGeneral.DimensionOne.Proofs.Step
import Canon.TangleGeneral.FramedFunctions.Proofs.MarkedDeformation
import Canon.TangleGeneral.Generation.Proofs.BirthPath.Legs
import Canon.TangleGeneral.Generation.Proofs.Exports.PathParameters
import Canon.TangleGeneral.Generation.Proofs.SignedProjection
import Canon.TangleGeneral.Generation.Proofs.StepLocal.OnePair
import Canon.TangleGeneral.Generation.Proofs.Steps.Cells
import Canon.TangleGeneral.Smoothing.Proofs.Forget

/-!
# Evaluation at the origin from the cells of extrema and births

The minima of smooth families of turns are attached to the curves without horizontal points,
their maxima with signs to the minima, and the paths of births with the same signed turns to the
maxima.  With these attachments, configurations over the turns and the reading of the boundaries
of births, evaluation at the origin is a weak equivalence in dimension one.

## Main definitions

* `TangleGeneral.DimensionOne.minimumAttaching`, `maximumAttaching`, `birthAttaching`: the three
  attaching maps.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_evOrigin_of_cells`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open CartesianMonoidalCategory (toUnit)
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex)
open TangleGeneral.Local (Sub toPairs)
open TangleGeneral.Generation
open TangleGeneral.Glued (sectionSpace sectionSpaceι)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (k : ℕ)

/-- The parameters of the maxima and of the births. -/
abbrev signedTurns : SSet.{0} :=
  (smoothSignedTurnSet 0 k : SSet.{0})

/-- The boundary of the cell. -/
abbrev cellEdge : Local.Diagram (k + 1) :=
  HigherCat.representableBoundary.{0} (HigherCat.cellIndex (k + 1) (k + 1))

/-- Its inclusion in the cell. -/
abbrev cellEdgeι : cellEdge k ⟶ HigherCat.representable.{0} (HigherCat.cellIndex (k + 1) (k + 1)) :=
  HigherCat.representableBoundaryι _

/-- The attaching map of the minima. -/
abbrev minimumAttaching : cellBoundaryWith k (turns k) ⟶ (regularCurves k).toDiagram :=
  attachingMap (minimumFamily k).cellMap
    (IsCentredStep.mem_pointsSub_app_iff (hP₀ := isExactCondition_noPoint)
      (minimumFamily k).cellMap (isCentred_minimumFamily k).not_mem_regularCurves_cellMap)

/-- The minima in the cell. -/
abbrev minimumCell : cellWith k (turns k) ⟶ (minimaCurves k).toDiagram :=
  Sub.lift (minimumFamily k).cellMap (oneMinimum k)
      ((minimumFamily k).mem_cellMap _ mem_oneMinimum_minimumFamily) ≫
    Sub.homOfLE (oneMinimum_le_minimaCurves k)

/-- The attaching map of the maxima. -/
abbrev maximumAttaching : cellBoundaryWith k (signedTurns k) ⟶ (minimaCurves k).toDiagram :=
  attachingMap (maximumFamily k).cellMap
    (IsCentredStep.mem_pointsSub_app_iff (hP₀ := isExactCondition_minimumPoint)
      (maximumFamily k).cellMap not_mem_minimaCurves_maximumFamily)

/-- The marked maxima in the cell. -/
abbrev maximumCell : cellWith k (signedTurns k) ⟶ (maximaCurves k).toDiagram :=
  Sub.lift (maximumFamily k).cellMap (oneMaximum k)
      ((maximumFamily k).mem_cellMap _ mem_oneMaximum_maximumFamily) ≫
    Sub.homOfLE (oneMaximum_le_maximaCurves k)

/-- The boundary of the cell of the paths of births, relative to their ends. -/
abbrev birthBoundary : Sub (HigherCat.representable.{0} (HigherCat.cellIndex (k + 1) (k + 1)) ⋙
    tensorRight (Δ[1] : SSet.{0})) :=
  relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (SSet.boundary 1)

/-- The attaching map of the paths of births. -/
abbrev birthEnds :
    (relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (pathEnds (signedTurns k))).toDiagram ⟶
      (maximaCurves k).toDiagram :=
  Sub.lift ((relBoundary _ (pathEnds (signedTurns k))).ι ≫ BirthPath.signedPaths k)
    (maximaCurves k) fun z ↦
    (mem_maximaCurves_app_iff (BirthPath.signedPaths k) (BirthPath.pathMap_mem_pairPart _ _)
      (BirthPath.pathMap_mem_maximaCurves_iff _ _) z.1).2 z.2

/-- The attaching map of the births with their parameters apart. -/
abbrev birthAttaching :
    (birthBoundary k).toDiagram ⋙ tensorRight (signedTurns k) ⟶ (maximaCurves k).toDiagram :=
  (relBoundaryPathsIso _ _).hom ≫ birthEnds k

/-- The births in the cell. -/
abbrev birthCell :
    cellWith k (signedTurns k ⊗ Δ[1]) ⟶ (framedCurves k).toDiagram :=
  Sub.lift (BirthPath.signedPaths k) (pairCurves k)
      (mem_pairCurves_app (BirthPath.signedPaths k) (BirthPath.pathMap_mem_pairPart _ _)) ≫
    Sub.homOfLE (pairCurves_le_framedCurves k)

variable {k}

/-- **The births are attached to the maxima.** -/
theorem isAttached_birthCell :
    IsAttached (relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (pathEnds (signedTurns k))).ι
      (birthEnds k) (birthCell k) (Sub.homOfLE (maximaCurves_le_framedCurves k)) :=
  BirthPath.isAttached_signedBirths isLocal_pairCurves_le_framedCurves

/-- **Evaluation at the origin in dimension one, from the cells.**  Let `φ` read, over the signed
turns, the boundaries of births from capped configurations with maxima.  Then it suffices
that extensions are unique at aligned points over the universal components and that, at some turn
in each component, the configurations over each object with universal caps are either value. -/
theorem isWeakEquivalence_evOrigin_of_cells {C : NUpleSimplicialSpace.{0} (k + 1)}
    (hC : IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d))
    (he : signedFamily (forgetSign 0 k) (minimaSection (configSection_minimumFamily k _))
        (toPairs (Canon.InjectiveReplacement.obj C) (isAttached_minimumFamily k).comm) ≫
        signedEnds k (Canon.InjectiveReplacement.obj C) =
      mapSpace.tensorEquiv (cellEdge k) (Canon.InjectiveReplacement.obj C) (signedTurns k) _
      (mapSpace.precomp (maximumAttaching k) (Canon.InjectiveReplacement.obj C)))
    (φ : pullback (signedEnds k (Canon.InjectiveReplacement.obj C))
      (mapSpace.precomp (cellEdgeι k) (Canon.InjectiveReplacement.obj C)) ⟶
      mapSpace (birthBoundary k).toDiagram (Canon.InjectiveReplacement.obj C))
    (hφ : Canon.IsHomotopic
      ((mapSpace.tensorEquiv _ (Canon.InjectiveReplacement.obj C) (signedTurns k) _).symm
        (Values.configurationFiller (isAttached_maximumFamily k).comm _ he ≫ φ))
      (mapSpace.precomp (birthAttaching k) (Canon.InjectiveReplacement.obj C)))
    (haligned : ∀ c : (pullback (forgetSign 0 k)
        (cappedTurn k (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌,
      SSet.mapπ₀ (pullback.snd _ _) (SSet.π₀.mk c) ∈
          classesBelow (pullback.snd _ _)
            (Set.range (SSet.mapπ₀ (pairFillers φ (birthBoundary k).ι))) →
      ∃ a : (pullback (forgetSign 0 k)
        (cappedTurn k (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌,
        SSet.π₀.mk c = SSet.π₀.mk a ∧ HigherCat.IsWeakEquivalence
          (toUnit (pullback (pairFillers φ (birthBoundary k).ι) (SSet.const (X := Δ[0]) a))))
    (hcaps :
      let P := classesBelow
        (pullback.snd (forgetSign 0 k) (cappedTurn k (Canon.InjectiveReplacement.obj C)))
        (Set.range (SSet.mapπ₀ (pairFillers φ (birthBoundary k).ι)))
      ∀ (x : C.Obj) (t : (turns k) _⦋0⦌), ∃ a, SSet.π₀.mk t = SSet.π₀.mk a ∧ ∀ b,
        Canon.IsWeakEquivalence ((componentsSubcomplex _
          (SSet.mapπ₀ (atTurn (HigherCat.representableBoundaryι _)
              (extremumEnds k (Canon.InjectiveReplacement.obj C) true) x a) ⁻¹'
            componentsOver (HigherCat.representableBoundaryι _)
              (extremumEnds k (Canon.InjectiveReplacement.obj C) true) x P)).ι ≫
          pullback.fst _ _ ≫ configToColours (timedEmpty (basePlanes k Bool)) x ≫
            colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x b))
    (x : C.Obj) : HigherCat.IsWeakEquivalence (evOrigin k 1 C x) :=
  have := kanComplex_cappedConfigurations (k := k) (Local.isTarget_replacement hC hK)
  have : Mono (cellBoundaryWithι k (turns k)) := Local.mono_whiskerRight _ _
  isWeakEquivalence_evOrigin_of_universal hC hK (isAttached_minimumFamily k).comm
    (isAttached_minimumFamily k).isLocal_desc
    (isLocal_framedCurves_forget (FramedFunctions.isLocal_framedCurves_ι k))
    (forgetSign 0 k) (minimaSection (configSection_minimumFamily k _))
    (isAttached_maximumFamily k).comm
    (isAttached_maximumFamily k).isLocal_desc isAttached_birthCell.pathParameters.comm
    isAttached_birthCell.pathParameters.isLocal_desc he φ hφ haligned
    (isWeakEquivalence_pairs_configurations_of_turns hC hK _ (minimumAttaching k)
      (configSection_minimumFamily k _) _ hcaps) x

end TangleGeneral.DimensionOne
