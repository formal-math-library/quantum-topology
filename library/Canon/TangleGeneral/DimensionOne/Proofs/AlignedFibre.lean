import Canon.TangleGeneral.DimensionOne.Proofs.BirthExtensions
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalExtensions
import Canon.TangleGeneral.Values.Proofs.BirthPath.MirroredUnit

/-!
# The cell of an extremum as a corner of the cube

The cell of the extrema and of the paths of births has one interval in every direction, so its
boundary is a corner of the cube.

## Main definitions

* `TangleGeneral.DimensionOne.cellCorner`, `cellCornerMap`: the cell of an extremum as a corner.

## Main results

* `TangleGeneral.DimensionOne.cellCorner_ι`: the two agree.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open CartesianMonoidalCategory (toUnit)
open SSet.modelCategoryQuillen
open CobordismLow.Local (hullBoundary longVertices)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeOld)
open TangleGeneral.Generation
open TangleGeneral.Values (shape fillersMap fillersAt regionOver regionLong withFarEnd
  faceBoxBoundary boundaryCorner cellCorep boundaryCorner_ι cubeBox_long cubeUnitClasses
  isPlane_plane cubeMirrorOld cubeMirrorClasses cubeBox_mirrorLong mirrorRegionOver
  mirrorRegionLong endPart otherEndBoundary isPushout_otherEnd)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {q : Fin (j + 2) → SimplexCategory}

/-- A cell with one interval in every direction, as the corepresented one. -/
def cellCornerMap (hq : q = cubeIndex (j + 2)) :
    HigherCat.representable.{0} q ⟶ mapSpace.corep (op (cubeIndex (j + 2))) := by
  subst hq
  exact cellCorep _

/-- The boundary of a cell with one interval in every direction, as the faces which miss an
end. -/
def cellCorner (hq : q = cubeIndex (j + 2)) :
    HigherCat.representableBoundary.{0} q ⟶
      (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram := by
  subst hq
  exact boundaryCorner j

/-- The two agree. -/
theorem cellCorner_ι (hq : q = cubeIndex (j + 2)) :
    cellCorner hq ≫ (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι =
      HigherCat.representableBoundaryι q ≫ cellCornerMap hq := by
  subst hq
  exact boundaryCorner_ι j

end TangleGeneral.DimensionOne
