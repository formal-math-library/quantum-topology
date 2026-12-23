import Canon.TangleGeneral.Assembly.Proofs.StepBandCompareEquivalence
import Canon.TangleGeneral.Assembly.Proofs.StepBandValuesFibration
import Canon.TangleGeneral.Assembly.Proofs.StepDiscsInstance
import Canon.TangleGeneral.Assembly.Proofs.StepRegularInputs

/-!
# The values over an object, on the discs of caps

The configurations of a step lie on the boundary spheres of caps, over the families of cap frames
with smooth starts.  The discs of caps attached to the labels of slices glue this band to the
labels, so the values over every object need only the boundary values of universal caps before
the paths.

## Main results

* `TangleGeneral.nonempty_regularValues_capDiscs`: values over every object.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)
open HigherCat HigherTangle
open TangleGeneral.Glued
open TangleGeneral.DimensionOne (capped)
open TangleGeneral.Local (Diagram prism)

noncomputable section

namespace TangleGeneral

variable {k n : ℕ}

/-- The band of the discs of caps is read as the labels of the boundary spheres. -/
theorem homOfLE_capLabelRead :
    SSet.Subcomplex.homOfLE (Glued.bandPart_le_labPart _ _) ≫ capLabelRead k n =
      (capBandIso k n).inv ≫ bandSimplices (frameSimplices k n) Higher.capBandLabel :=
  (Iso.eq_inv_comp (capBandIso k n)).2 (capBandIso_labelRead k n)

variable {Q L : Diagram (k + (n + 1))} (i : Q ⟶ L) [Mono i]
  (a : elementDegree (Higher.smoothFrameSet k n : SSet.{0}) ⋙ prism Q ⟶
    timedBandLabels (Higher.smoothFrameSet k n).ι (Higher.capBandPlanes (k := k) (n := n)))
  (C : NUpleSimplicialSpace.{0} (k + (n + 1)))
  (P : Set (SSet.π₀ (capped (stepBoundary (Higher.smoothFrameSet k n).ι
    (Higher.capBandPlanes (k := k) (n := n)) a (Canon.InjectiveReplacement.obj C))
    (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)))))

/-- **Values over every object on the discs of caps**, from the boundary values of caps before
the paths. -/
theorem nonempty_regularValues_capDiscs (w : Higher.Mark k n)
    {straight : Q ⋙ tensorRight (Higher.smoothFrameSet k n : SSet.{0}) ⟶
      (Higher.markedPart k n 0).toDiagram}
    (hstraight : ∀ (l : SimplexCategory) (s : (Higher.smoothFrameSet k n : SSet.{0}).obj (op l)),
      a.app (element s) ≫ (timedBandReceive (Higher.smoothFrameSet k n).ι Higher.capBandPlanes w
          Higher.capBandLabel fun _ ↦ rfl).app (element s) =
        simplexOfParams Q s ≫ straight)
    (H : (Q ⋙ tensorRight (Higher.smoothFrameSet k n : SSet.{0})) ⋙
        tensorRight (Δ[1] : SSet.{0}) ⟶ (Higher.markedPart k n 0).toDiagram)
    (h₀ : ∀ j, SSet.ι₀ ≫ H.app j = straight.app j) (hC : IsTangleTarget k C)
    (hevOrigin : EvOriginEquivalence k n)
    (hcaps : ∀ y, (MorphismProperty.monomorphisms SSet.{0}).rlp
      (timedBandCaps (Higher.smoothFrameSet k n).ι Higher.capBandPlanes C y
          (Glued.bandPart_le_discPart _ _) (capDiscsProj k n) i a P ≫
        timedBandValues (Higher.smoothFrameSet k n).ι Higher.capBandPlanes
          Higher.capBandLabel (fun _ ↦ rfl) C y (Glued.bandPart_le_labPart _ _)
          (Glued.bandPart_le_discPart _ _) (capDiscsProj k n) (capLabelRead k n) (capBandIso k n)
          (capBandIso_proj k n) homOfLE_capLabelRead)) :
    ∀ y : C.Obj, Nonempty (RegularValues (Higher.regularAttachedPoint k n w) i
      (stepBoundary (Higher.smoothFrameSet k n).ι Higher.capBandPlanes a
        (Canon.InjectiveReplacement.obj C)) P
      (stepSections (Higher.smoothFrameSet k n).ι Higher.capBandPlanes a
        (Canon.InjectiveReplacement.obj C) w Higher.capBandLabel (fun _ ↦ rfl) hstraight H h₀)
      y) :=
  nonempty_regularValues_stepBoundary (Higher.smoothFrameSet k n).ι Higher.capBandPlanes
    Higher.capBandLabel (fun _ ↦ rfl) C (Glued.bandPart_le_labPart _ _)
    (Glued.bandPart_le_discPart _ _) (capDiscsProj k n) (capLabelRead k n) (capBandIso k n)
    (capBandIso_proj k n) homOfLE_capLabelRead i a P w hstraight H h₀ hC
    (fun d ↦ hC.kanComplex d.unop) hevOrigin
    (Glued.labPart_sup_discPart _ _) (Glued.labPart_inf_discPart _ _)
    (isWeakEquivalence_toUnit_capDiscs k n) (isWeakEquivalence_capDiscsProj k n)
    (isWeakEquivalence_capLabelRead k n) (capOrigin k n) (capLabelRead_origin k n)
    (fun y ↦ isWeakEquivalence_bandCompare _ _ C y hC.isNFoldSegal.1
      fun d ↦ hC.kanComplex d.unop)
    (fun y ↦ fibration_timedBandValues _ _ _ _ C y _ _ _ _ _ _ _ hC.isNFoldSegal.1
      fun d ↦ hC.kanComplex d.unop)
    hcaps

end TangleGeneral
