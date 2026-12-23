import Canon.TangleGeneral.Values.Proofs.Bridge.Shape
import Canon.TangleGeneral.Values.Proofs.Caps.Adjointable
import Canon.TangleGeneral.Values.Proofs.Extension.Classes

/-!
# The chosen components across the shape bridge

At one label the model of a symmetric monoidal complete target is a plane, and a map out of a set
of faces has the same values as its restriction to the shape.  So restriction to shapes carries
unit configurations and universal caps to those of the plane, and being bijective on components
it identifies the components of universal caps.

## Main results

* `TangleGeneral.Values.isPlane_atLabels_model`
* `TangleGeneral.Values.isUnitData_shapeRestrict_iff`, `isUniversalCap_shapeRestrict_iff`
* `TangleGeneral.Values.preimage_shapeRestrict_capClasses`, `image_shapeRestrict_capClasses`: the
  universal caps, on components.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- **The model of a complete target at one label is a plane.** -/
theorem isPlane_atLabels_model {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) :
    IsPlane (atLabels 1 2 ⋙ CobordismLow.Local.model C) :=
  have h := (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC).2 (1 : ℕ)
  ⟨isInjectivelyFibrant_atLabels (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)) 1, h.1, h.2.2 1⟩

section Pointwise

variable {Z : CobordismLow.Local.Diagram 2} (hY : IsPlane (atLabels 1 2 ⋙ Z))
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- Restriction to the shape keeps and detects universal caps. -/
theorem isUniversalCap_shapeRestrict_iff
    (y : (mapSpace (CobordismLow.Local.part CobordismLow.Local.pairCorner).toDiagram Z) _⦋0⦌) :
    IsUniversalCap hY ((shapeRestrict CobordismLow.Local.pairCorner Z).app (op ⦋0⦌) y) ↔
      IsUnitCorner y hZ :=
  Iff.rfl

/-- Restriction to the shape keeps and detects unit configurations. -/
theorem isUnitData_shapeRestrict_iff
    (o : (mapSpace (CobordismLow.Local.part CobordismLow.Local.pairOld).toDiagram Z) _⦋0⦌) :
    IsUnitData hY ((shapeRestrict CobordismLow.Local.pairOld Z).app (op ⦋0⦌) o) ↔
      IsUnitConfiguration o hZ :=
  Iff.rfl

end Pointwise

section Classes

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- Restriction to shapes is bijective on components. -/
theorem bijective_mapπ₀_shapeRestrict (s : Faces CobordismLow.Local.pairIndex) :
    Function.Bijective (SSet.mapπ₀ (shapeRestrict s (CobordismLow.Local.model C))) :=
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  (isWeakEquivalence_shapeRestrict (CobordismLow.Local.isInjectivelyFibrant_model hT)
    (isWeakEquivalence_toUnit_model_zero hT) s).bijective_mapπ₀

/-- **Universal caps across the bridge.** -/
theorem preimage_shapeRestrict_capClasses :
    SSet.mapπ₀ (shapeRestrict CobordismLow.Local.pairCorner (CobordismLow.Local.model C)) ⁻¹'
        capClasses (isPlane_atLabels_model hC) = CobordismLow.Local.capClasses hC := by
  refine Set.ext fun c => ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_capClasses_iff,
    isUniversalCap_shapeRestrict_iff _
      (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC)]
  exact ⟨fun h => ⟨y, rfl, h⟩, fun ⟨_, e, h⟩ => h.of_π₀_eq
    (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC)) e⟩

/-- The universal caps of the plane are the images of those of the target. -/
theorem image_shapeRestrict_capClasses :
    SSet.mapπ₀ (shapeRestrict CobordismLow.Local.pairCorner (CobordismLow.Local.model C)) ''
        CobordismLow.Local.capClasses hC = capClasses (isPlane_atLabels_model hC) := by
  rw [← preimage_shapeRestrict_capClasses,
    Set.image_preimage_eq _ (bijective_mapπ₀_shapeRestrict hC _).2]

end Classes

end TangleGeneral.Values

end
