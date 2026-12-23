import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CappedReadings
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OuterCurves

/-!
# The outer part of the shape read from capped configurations

The outer part of the shape of a birth moves in the configurations with two colours, so it is read
from capped configurations over the signed turns; on those of families with minima this is their
value on the outer part as vertical curves.  Such readings commute with shapes moving in shapes:
so the reading of a part which factors through another is that of the latter at this part.

## Main definitions

* `TangleGeneral.DimensionOne.outerReading k Z`: the reading of the outer part.

## Main results

* `TangleGeneral.DimensionOne.signedFamily_outerReading`: its values on families with minima.
* `TangleGeneral.DimensionOne.shapeReading_precomp_eq`: readings through a part agree.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (lift fst)
open Canon (mapSpace)
open TangleGeneral.Glued (sectionSpaceι)
open TangleGeneral.Local (Diagram toPairs)
open TangleGeneral.Generation (regularCurves forgetSign)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {Z : Diagram (k + (0 + 1))}

variable (k Z) in
/-- **The outer part of the shape, read from capped configurations over the signed turns.** -/
abbrev outerReading : pullback (forgetSign 0 k) (cappedTurn k Z) ⟶
    mapSpace (birthShapeOuter k).toDiagram Z :=
  shapeReading (forgetSign 0 k) Z (outerConfigurations k)

/-- **On a family with minima the reading of the outer part is its value on the vertical
curves.** -/
theorem signedFamily_outerReading {V : Diagram (k + (0 + 1))}
    {a : cellBoundary k ⋙ tensorRight (turns k) ⟶ (regularCurves k).toDiagram}
    {j : (regularCurves k).toDiagram ⟶ V}
    {d : HigherCat.representable.{0} (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) ⋙
      tensorRight (turns k) ⟶ V}
    (h : a ≫ j = Functor.whiskerRight (HigherCat.representableBoundaryι _)
      (tensorRight (turns k)) ≫ d)
    (hv : configSection (markedSlices k) Z ≫ sectionSpaceι _ ≫
        (ihom (turns k)).map (extremumEnds k Z true) =
      mapSpace.precomp a Z ≫ (Local.tensorMapIso (cellBoundary k) Z (turns k)).hom) :
    signedFamily (forgetSign 0 k) (minimaSection hv) (toPairs Z h) ≫ outerReading k Z =
      mapSpace.tensorEquiv _ Z (signedTurns k) _ (mapSpace.precomp (outerCurves k ≫ j) Z) := by
  refine (signedFamily_shapeReading (forgetSign 0 k) h hv (outerConfigurations k)).trans ?_
  simp only [valueAt, outerCurves, Category.assoc]

variable {S : SSet.{0}} (f : S ⟶ turns k) {X D : Diagram (k + (0 + 1))}

/-- A reading at a shape moving in a shape is that of the latter, taken at the former. -/
theorem lift_shapeReading_valueAt (F : D ⋙ tensorRight S ⟶ timedLabelled (basePlanes k Bool))
    (y : X ⋙ tensorRight S ⟶ D) :
    lift (pullback.fst f (cappedTurn k Z)) (shapeReading f Z F) ≫ valueAt y =
      shapeReading f Z (overParameter y ≫ F) := by
  rw [shapeReading, shapeReading, show valueAt (Z := Z) (overParameter y ≫ F) =
      lift (fst S _) (valueAt F) ≫ valueAt y from (lift_fst_valueAt y F).symm,
    CartesianMonoidalCategory.comp_lift_assoc, CartesianMonoidalCategory.lift_fst]

/-- **Readings through a part agree.**  If on a part a shape is the shape moving in another shape,
and `γ` reads the latter, then the reading of the shape on the part is that of `γ` at it. -/
theorem shapeReading_precomp_eq {X' G : Diagram (k + (0 + 1))}
    {y : X ⋙ tensorRight S ⟶ timedLabelled (basePlanes k Bool)} {l : X' ⟶ X}
    {F : D ⋙ tensorRight S ⟶ timedLabelled (basePlanes k Bool)} {y' : X' ⋙ tensorRight S ⟶ D}
    (e : Functor.whiskerRight l (tensorRight S) ≫ y = overParameter y' ≫ F) (ι : D ⟶ G)
    {γ : pullback f (cappedTurn k Z) ⟶ mapSpace G Z}
    (hγ : γ ≫ mapSpace.precomp ι Z = shapeReading f Z F) :
    shapeReading f Z y ≫ mapSpace.precomp l Z =
      lift (pullback.fst f (cappedTurn k Z)) γ ≫ valueAt (y' ≫ ι) := by
  rw [valueAt_comp, CartesianMonoidalCategory.lift_whiskerLeft_assoc, hγ,
    lift_shapeReading_valueAt, ← e, shapeReading, shapeReading, Category.assoc, valueAt_precomp]

end TangleGeneral.DimensionOne
