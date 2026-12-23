import Canon.TangleGeneral.DimensionOne.Proofs.AlignedAssembly
import Canon.TangleGeneral.DimensionOne.Proofs.AlignedFibre
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Configurations
import Canon.TangleGeneral.Values.Proofs.BirthPath.UnitIff

/-!
# Aligned configurations with data of both chiralities

Over an aligned turn the sign which follows the direction of the start puts the maximum in the
upper left box, and the other one in the upper right box.  When the fillers over these two lifts of
a configuration are read, through motions, by configurations over regular old data and mirrored old
data of one corner, pairs of fillers below force units, so the fibres over both lifts are
contractible: the hypothesis on aligned configurations.

## Main definitions

* `TangleGeneral.DimensionOne.ForcingData`: the readings of two configurations of one corner.
* `TangleGeneral.DimensionOne.startSign`: the sign along the start of an aligned turn.

## Main results

* `TangleGeneral.DimensionOne.ForcingData.isWeakEquivalence_toUnit_pairFillers`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open HigherCat.Bridge
open CartesianMonoidalCategory (toUnit)
open SSet.modelCategoryQuillen
open CobordismLow.Local (hullBoundary pairRegion pairOld upperLeftVertices longVertices)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeOld cubeRegion cubeFaces cubeWith_le
  cubeFaces_le_cubeWith cubeOld_le cubeCell_le cubeLong_le)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Generation
open TangleGeneral.Values (shape shapeMap faceBox faceBoxBoundary fillersMap fillersAt plane
  regionUpperLeft regionLong mirrorRegionUpperRight mirrorRegionLong withFarEnd cubeBox_upperLeft
  cubeBox_long cubeBox_upperRight cubeBox_mirrorLong upperRightVertices cubeMirrorOld
  reflectFaces reflectFaces_pairOld_le endPart otherEndBoundary isPushout_otherEnd farCell
  cubeReading cubeFaces_pairOld_le toCorner shiftedCornerOld IsZigzag IsMirroredZigzag)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {q : Fin (j + 2) → SimplexCategory} {Z : Local.Diagram (j + 2)}

/-- The value at a cell with one interval in every direction, read as a box of the plane. -/
def cellValue (hq : q = cubeIndex (j + 2)) (Z : Local.Diagram (j + 2)) :
    mapSpace (HigherCat.representable.{0} q) Z ⟶ Z.obj
      ((Values.planeIndex j).op.obj (op (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1))) := by
  subst hq
  exact Values.cubeValue j Z

/-- **The readings of two configurations of one corner.**  The fillers over `v` are the
configurations over regular old data and those over `v'` the mirrored configurations over regular
mirrored old data, the boundaries of paths are read as their long boxes with given far values, and
these values are invertible. -/
structure ForcingData (hq : q = cubeIndex (j + 2)) {Q : SSet.{0}}
    {β : Q ⟶ mapSpace (HigherCat.representableBoundary q) Z}
    (φ : pullback β (mapSpace.precomp (HigherCat.representableBoundaryι q) Z) ⟶
      mapSpace (relBoundary q (SSet.boundary 1)).toDiagram Z) (v v' : Q _⦋0⦌) where
  /-- The old data. -/
  old : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌
  /-- The mirrored old data. -/
  mirrorOld : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌
  /-- The far end. -/
  farEnd : Fin 2
  /-- The far end of the mirrored reading. -/
  mirrorFarEnd : Fin 2
  /-- The values at the far end. -/
  farValue : (mapSpace (relBoundary q (endPart farEnd)).toDiagram Z) _⦋0⦌
  /-- The values at the far end of the mirrored reading. -/
  mirrorFarValue : (mapSpace (relBoundary q (endPart mirrorFarEnd)).toDiagram Z) _⦋0⦌
  /-- The configurations over the old data, as fillers over `v`. -/
  toFillers : Values.regionOver old ⟶ pullback
    (mapSpace.precomp (HigherCat.representableBoundaryι q) Z) (SSet.const (X := Δ[0]) (β.app _ v))
  /-- The mirrored configurations over the old data, as fillers over `v'`. -/
  toMirrorFillers : Values.mirrorRegionOver mirrorOld ⟶ pullback
    (mapSpace.precomp (HigherCat.representableBoundaryι q) Z) (SSet.const (X := Δ[0]) (β.app _ v'))
  isWeakEquivalence_toFillers : Canon.IsWeakEquivalence toFillers
  isWeakEquivalence_toMirrorFillers : Canon.IsWeakEquivalence toMirrorFillers
  far : (mapSpace.precomp (cellCorner hq) Z).app _ ((mapSpace.precomp (faceBoxBoundary
    (cubeBox j longVertices) fun G hG ↦ (cubeBox_long.2.1 G).2 hG) Z).app _ old) =
      (mapSpace.precomp (otherEndBoundary q farEnd) Z).app _ farValue
  mirrorFar : (mapSpace.precomp (cellCorner hq) Z).app _ ((mapSpace.precomp (faceBoxBoundary
    (cubeBox j longVertices) fun G hG ↦ (cubeBox_mirrorLong.2.1 G).2 hG) Z).app _ mirrorOld) =
      (mapSpace.precomp (otherEndBoundary q mirrorFarEnd) Z).app _ mirrorFarValue
  reading : Canon.IsHomotopic
    (toFillers ≫ fillersAt (HigherCat.representableBoundaryι q) β v ≫ φ)
    (regionLong old ≫ fillersMap (cellCorner_ι hq) far ≫
      withFarEnd (isPushout_otherEnd q farEnd) farValue)
  mirrorReading : Canon.IsHomotopic
    (toMirrorFillers ≫ fillersAt (HigherCat.representableBoundaryι q) β v' ≫ φ)
    (mirrorRegionLong mirrorOld ≫ fillersMap (cellCorner_ι hq) mirrorFar ≫
      withFarEnd (isPushout_otherEnd q mirrorFarEnd) mirrorFarValue)
  regular : Values.IsRegularOld
    ((cubeReading j (cubeFaces_pairOld_le j) Z).app (op ⦋0⦌) old)
  mirrorRegular : Values.IsRegularMirroredOld
    ((cubeReading j (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) Z).app (op ⦋0⦌) mirrorOld)
  farInvertible : (HoArrow.ofEdge (X := NUpleSimplicialSpace.cells 1 (plane j Z) _⦋1⦌)
    ((mapSpace.precomp (farCell q farEnd) Z ≫ cellValue hq Z).app (op ⦋0⦌) farValue)).IsIso
  mirrorFarInvertible : (HoArrow.ofEdge (X := NUpleSimplicialSpace.cells 1 (plane j Z) _⦋1⦌)
    ((mapSpace.precomp (farCell q mirrorFarEnd) Z ≫ cellValue hq Z).app (op ⦋0⦌)
      mirrorFarValue)).IsIso
  corner : SSet.π₀.mk ((mapSpace.precomp shiftedCornerOld (plane j Z)).app (op ⦋0⦌)
      ((cubeReading j (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) Z).app _ mirrorOld)) =
    SSet.π₀.mk ((toCorner (plane j Z)).app (op ⦋0⦌)
      ((cubeReading j (cubeFaces_pairOld_le j) Z).app _ old))

/-- **Pairs of fillers over both configurations make both fibres contractible.** -/
theorem ForcingData.isWeakEquivalence_toUnit_pairFillers {hq : q = cubeIndex (j + 2)}
    {Q : SSet.{0}} {β : Q ⟶ mapSpace (HigherCat.representableBoundary q) Z}
    {φ : pullback β (mapSpace.precomp (HigherCat.representableBoundaryι q) Z) ⟶
      mapSpace (relBoundary q (SSet.boundary 1)).toDiagram Z} {v v' : Q _⦋0⦌}
    (D : ForcingData hq φ v v') (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hc : SatisfiesCSS Z (Fin.last (j + 1)))
    (hadj : ∀ p : levelPoint (NUpleSimplicialSpace.cells 1 (plane j Z)) 1,
      IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j Z)) p)
    (hv : ∃ z, (pairFillers φ (relBoundary q (SSet.boundary 1)).ι).app (op ⦋0⦌) z = v)
    (hv' : ∃ z, (pairFillers φ (relBoundary q (SSet.boundary 1)).ι).app (op ⦋0⦌) z = v') :
    HigherCat.IsWeakEquivalence (toUnit (pullback
        (pairFillers φ (relBoundary q (SSet.boundary 1)).ι) (SSet.const (X := Δ[0]) v))) ∧
      HigherCat.IsWeakEquivalence (toUnit (pullback
        (pairFillers φ (relBoundary q (SSet.boundary 1)).ι) (SSet.const (X := Δ[0]) v'))) := by
  subst hq
  exact Values.isWeakEquivalence_toUnit_pairs_fibres_of_pairs hf hS hc v'
    D.isWeakEquivalence_toMirrorFillers D.mirrorFarEnd D.mirrorFar D.mirrorReading hv' v
    D.isWeakEquivalence_toFillers D.farEnd D.far D.reading hv hadj
    (Values.isZigzag_of_isRegularOld hf hS hc D.regular D.farInvertible)
    (Values.isMirroredZigzag_of_isRegularMirroredOld hf hS hc D.mirrorRegular
      D.mirrorFarInvertible)
    D.corner

/-- The sign along the start of a turn. -/
def startSign {m : ℕ} (t : (turns (m + 1)) _⦋0⦌) : Bool :=
  decide (0 < axisStart ((show C(ExtSimplex 0, Turn 0 (m + 1)) from t.1) (ExtSimplex.vertex 0)))

end TangleGeneral.DimensionOne
