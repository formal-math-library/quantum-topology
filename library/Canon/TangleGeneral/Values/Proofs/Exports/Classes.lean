import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubePair
import Canon.TangleGeneral.Local.Proofs.Families
import Canon.TangleGeneral.Values.Proofs.Bridge.Extension
import Canon.TangleGeneral.Values.Proofs.CubeShape
import Canon.TangleGeneral.Values.Proofs.Extension.Classes
import Canon.TangleGeneral.Values.Proofs.Forced.Units

/-!
# The unit components of cancelling pairs over a cube

In `j + 2` directions the old data of a cancelling pair contain the cube of the first `j` times
the old data of two directions, and maps out of this product are maps into the plane of the
target.  The old data which carry a unit there are the chosen components: two mirrored zigzags
put them there.

## Main definitions

* `TangleGeneral.Values.cubeReading`: a map out of faces containing a cube over a shape, read in
  the plane.
* `TangleGeneral.Values.cubeUnitClasses`: the old data with a unit in the plane.

## Main results

* `TangleGeneral.Values.forced_mem_cubeUnitClasses`: forcing by two mirrored zigzags.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Local (pairOld pairRegion pairOld_le_long pairLong_le pairIndex)
open CobordismGeneral.Generation (cubePairIndex cubeFaces cubeFaces_mono cubeFaces_le_cubeWith
  cubeOld cubeRegion)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (classesOver pointClasses)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {j : ℕ} {Z : Local.Diagram (j + 2)}

/-- A map out of a set of faces which contains the cube over a shape, read in the plane. -/
def cubeReading (j : ℕ) {s : Faces pairIndex} {S : Faces (cubePairIndex j)}
    (h : cubeFaces j s ≤ S) (Z : Local.Diagram (j + 2)) :
    mapSpace (shape S).toDiagram Z ⟶ mapSpace (shape s).toDiagram (plane j Z) :=
  mapSpace.precomp (shapeMap h) Z ≫ (cubeShapeMaps j s Z).hom

/-- Reading commutes with restriction. -/
@[reassoc]
theorem cubeReading_precomp {s t : Faces pairIndex} {S T : Faces (cubePairIndex j)}
    (hst : s ≤ t) (hST : S ≤ T) (h : cubeFaces j s ≤ S) (h' : cubeFaces j t ≤ T) :
    cubeReading j h' Z ≫ mapSpace.precomp (shapeMap hst) (plane j Z) =
      mapSpace.precomp (shapeMap hST) Z ≫ cubeReading j h Z := by
  rw [cubeReading, cubeReading, Category.assoc, cubeShapeMaps_precomp, ← Category.assoc,
    ← Category.assoc, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
  rfl

/-- The cube times the old data lie in the old data over the cube. -/
theorem cubeFaces_pairOld_le (j : ℕ) : cubeFaces j pairOld ≤ cubeOld j :=
  cubeFaces_le_cubeWith j (pairOld_le_long.trans pairLong_le)

/-- **The old data over the cube with a unit in the plane.** -/
def cubeUnitClasses (hY : IsPlane (plane j Z)) :
    Set (SSet.π₀ (mapSpace (shape (cubeOld j)).toDiagram Z)) :=
  SSet.mapπ₀ (cubeReading j (cubeFaces_pairOld_le j) Z) ⁻¹' unitClasses hY

/-- A map is chosen when its reading in the plane is unit data. -/
theorem mk_mem_cubeUnitClasses_iff {hY : IsPlane (plane j Z)}
    {y : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌} :
    SSet.π₀.mk y ∈ cubeUnitClasses hY ↔
      IsUnitData hY ((cubeReading j (cubeFaces_pairOld_le j) Z).app (op ⦋0⦌) y) := by
  rw [cubeUnitClasses, Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_unitClasses_iff]

/-- **Two mirrored zigzags force a unit over the cube.**  A map out of the configuration and one
out of the mirrored configuration, which are zigzags in the plane with one corner up to paths,
put the old data in the chosen components. -/
theorem forced_mem_cubeUnitClasses (hY : IsPlane (plane j Z))
    (hadj : ∀ q : levelPoint (NUpleSimplicialSpace.cells 1 (plane j Z)) 1,
      IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j Z)) q)
    (hle : cubeOld j ≤ cubeRegion j)
    {y : (mapSpace (shape (cubeRegion j)).toDiagram Z) _⦋0⦌}
    (h : IsZigzag ((cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Z).app _ y))
    {y' : (mapSpace (shape (cubeFaces j mirrorRegion)).toDiagram Z) _⦋0⦌}
    (h' : IsMirroredZigzag ((cubeShapeMaps j mirrorRegion Z).hom.app _ y'))
    (e : SSet.π₀.mk ((mapSpace.precomp shiftedCorner (plane j Z)).app (op ⦋0⦌)
          ((cubeShapeMaps j mirrorRegion Z).hom.app _ y')) =
      SSet.π₀.mk (regionCorner
        ((cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Z).app _ y))) :
    SSet.π₀.mk y ∈ classesOver Z (shapeMap hle) (cubeUnitClasses hY) := by
  have hu := (forced hY hadj h h' e).1
  refine Local.mk_mem_classesOver.2 (mk_mem_cubeUnitClasses_iff.2 ?_)
  rw [← NatTrans.comp_app_apply, ← cubeReading_precomp (pairOld_le_long.trans pairLong_le) hle
    (h' := (le_rfl : cubeFaces j pairRegion ≤ cubeRegion j))]
  exact hu

end TangleGeneral.Values
