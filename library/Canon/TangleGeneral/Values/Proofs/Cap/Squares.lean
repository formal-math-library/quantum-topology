import Canon.TangleGeneral.Values.Proofs.Adjoin.Cells
import Canon.TangleGeneral.Values.Proofs.Bridge.Shape
import Canon.TangleGeneral.Values.Proofs.Caps.Adjointable
import Canon.TangleGeneral.Values.Proofs.Caps.SummandVertices
import Canon.TangleGeneral.Values.Proofs.ClassTransfer.Summand

/-!
# Caps of a plane among those of the adjoined target

A complete plane with an object is a summand, with a retraction, of the value at `⟨1⟩` of the model
of its `Γ`-object with unit and sink adjoined.  Maps out of the corner into that value are, up to
homotopy, maps out of the corner with one label into the model.  This file gives the two squares of
restrictions along which universal caps are compared.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_gap_adjoinedModel`: the square of the summand.
* `TangleGeneral.Values.isWeakEquivalence_shapeRestrict_adjoined`: the comparison with one label.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (pairCorner cornerLeft)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ}

/-- The value at `⟨1⟩` of the model is injectively fibrant. -/
theorem isInjectivelyFibrant_adjoinedModel {Y : NUpleSimplicialSpace.{0} N}
    (hY : IsCompleteNFoldSegal Y) (x : Y.Obj) :
    Canon.IsInjectivelyFibrant (adjoinedModel Y) :=
  isInjectivelyFibrant_atLabels (CobordismLow.Local.isInjectivelyFibrant_model
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (isSymmetricMonoidalComplete_adjoined hY x))) 1

/-- Maps out of shapes into the value at `⟨1⟩` are maps out of parts with one label into the
model. -/
theorem isWeakEquivalence_shapeRestrict_adjoined {Y : NUpleSimplicialSpace.{0} N}
    {K : Fin N → SimplexCategory} (hY : IsCompleteNFoldSegal Y) (x : Y.Obj) (s : Faces K) :
    Canon.IsWeakEquivalence (shapeRestrict s (CobordismLow.Local.model (adjoined Y))) :=
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
    (isSymmetricMonoidalComplete_adjoined hY x)
  isWeakEquivalence_shapeRestrict (CobordismLow.Local.isInjectivelyFibrant_model hT)
    (isWeakEquivalence_toUnit_model_zero hT) s

variable {Y : NUpleSimplicialSpace.{0} 2}

/-- **The square of the summand.**  Maps out of the corner into the plane are those into the value
at `⟨1⟩` whose left sides lie in the plane. -/
theorem isWeakEquivalence_gap_adjoinedModel (hY : IsPlane Y) (hc : IsCompleteNFoldSegal Y)
    (x : Y.Obj) :
    Canon.IsWeakEquivalence (pullback.lift
      (mapSpace.postcomp (shape pairCorner).toDiagram (adjoinedModelMap Y))
      (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y)
      (mapSpace_precomp_postcomp (shapeMap cornerLeft_le_pairCorner)
        (adjoinedModelMap Y)).symm) := by
  have hW := isInjectivelyFibrant_adjoinedModel hc x
  refine isWeakEquivalence_gap_summand isStableComponents_ownClasses hW hY.fibrant
    (adjoinedModelMap Y) (fun J => Canon.mapπ₀_mem_range _)
    (fun J => isWeakEquivalence_componentsLift_adjoinedModelMap hc x J)
    (shapeMap cornerLeft_le_pairCorner) fun c => ⟨fun h => ?_, fun h =>
      mem_valuesClasses_pairCorner hW (fun _ _ a c => (mapπ₀_mem_ownClasses_iff a c).1) h⟩
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk, mk_mem_valuesClasses_iff hW]
  intro J z
  exact (mk_mem_valuesClasses_iff hW f).1 h J
    ((((shapeMap cornerLeft_le_pairCorner).app J).app _ z.1), z.2)

end TangleGeneral.Values
