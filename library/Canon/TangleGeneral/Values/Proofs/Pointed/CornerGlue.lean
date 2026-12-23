import Canon.TangleGeneral.Values.Proofs.BirthPath.ForcedPairs
import Canon.TangleGeneral.Values.Proofs.Exports.Classes
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeReading
import Canon.TangleGeneral.Values.Proofs.Pointed.SquareCell
import Canon.TangleGeneral.Values.Proofs.Pointed.UniversalDetection

/-!
# The cube over the corner as the cube over its boundary and the cell

The corner is its boundary with the square attached, so maps out of the cube over it are maps out
of the cube over the boundary and out of the cell with the same restriction to the cube over the
sides of the square.  Paths of such pairs join maps out of the cube.  The based plane maps into the
plane as based maps out of cubes are maps out of cubes.

## Main definitions

* `TangleGeneral.Values.cornerInOld j`, `cornerInMirrorOld j`: the cube over the corner in the old
  and mirrored old data over the cube.
* `TangleGeneral.Values.cornerCell j`: the cell in the cube over the corner.

## Main results

* `TangleGeneral.Values.basedEmb_cubeMaps`: the based plane in the plane, on cubes.
* `TangleGeneral.Values.isPullback_cubeCorner`: **maps out of the cube over the corner are glued.**
* `TangleGeneral.Values.mk_eq_of_cornerEdges`: compatible paths join them.
-/

open CategoryTheory Simplicial Opposite HigherCat Limits
open CobordismLow (Local.pairIndex Local.pairCorner Local.cornerBoundary Local.cornerBoundary_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismGeneral.Generation (cubeFaces_mono cubeFaces_le_cubeWith cubeOld)
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Maps into a larger plane, step by step. -/
theorem postcomp_spread_step {j : ℕ} {W : Local.Diagram 2} {X : Local.Diagram (j + 1 + 2)}
    {F : Local.Diagram (j + 2)} {Y : SSet.{0}} (ι : F ⟶ (consIndex ⦋1⦌ (j + 2)).op ⋙ X)
    (f : Y ⟶ mapSpace ((cube j).obj W) F) (g : Y ⟶ mapSpace W (plane j F))
    (h : f ≫ (cubeMaps j W F).hom = g) :
    (f ≫ mapSpace.postcomp _ ι ≫ (spreadMaps ⦋1⦌ ((cube j).obj W) X).inv) ≫
        (spreadMaps ⦋1⦌ ((cube j).obj W) X).hom ≫ (cubeMaps j W _).hom =
      g ≫ mapSpace.postcomp W (Functor.whiskerLeft (planeIndex j).op ι) := by
  rw [← h, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, cubeMaps_postcomp]

/-- **The based plane in the plane is the based maps out of cubes among all.** -/
theorem basedEmb_cubeMaps (j : ℕ) : ∀ (X : Local.Diagram (j + 2))
    (x : NUpleSimplicialSpace.Obj X) (W : Local.Diagram 2),
    basedEmb j X x W ≫ (cubeMaps j W X).hom = mapSpace.postcomp W (basedPlaneIncl j X x) := by
  induction j with
  | zero => exact fun X x W ↦ (Category.comp_id _).trans (Canon.mapSpace.postcomp_id W X).symm
  | succ j ih =>
    intro X x W
    refine Eq.trans ?_ (Canon.mapSpace.postcomp_comp W (basedPlaneIncl j (loopFibre X x)
      (loopPoint X x)) (Functor.whiskerLeft (planeIndex j).op (loopSub X x).ι)).symm
    exact postcomp_spread_step (loopSub X x).ι (basedEmb j (loopFibre X x) (loopPoint X x) W) _
      (ih (loopFibre X x) (loopPoint X x) W)

variable (j : ℕ)

/-- The cube over the corner in the old data over the cube. -/
def cornerInOld :
    (cube j).obj (shape Local.pairCorner).toDiagram ⟶ (shape (cubeOld j)).toDiagram :=
  (cubeShapeIso j Local.pairCorner).hom ≫ shapeMap
    ((cubeFaces_mono j CobordismLow.Local.pairCorner_le_old).trans (cubeFaces_pairOld_le j))

/-- **The corner of old data over the cube, read in the plane.** -/
theorem cubeReading_toCorner (Z : Local.Diagram (j + 2)) :
    cubeReading j (cubeFaces_pairOld_le j) Z ≫ toCorner (plane j Z) =
      mapSpace.precomp (cornerInOld j) Z ≫ (cubeMaps j _ Z).hom := by
  have h := cubeShapeMaps_precomp j CobordismLow.Local.pairCorner_le_old Z
  have e : (cubeShapeMaps j Local.pairCorner Z).hom =
      mapSpace.precomp (cubeShapeIso j Local.pairCorner).hom Z ≫ (cubeMaps j _ Z).hom := by
    rw [cubeShapeMaps]
  rw [cubeReading, toCorner, Category.assoc, h, e, cornerInOld, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (cubeMaps j _ Z).hom) ?_
  rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
  exact congrArg (fun t ↦ mapSpace.precomp ((cubeShapeIso j Local.pairCorner).hom ≫ t) Z)
    (Local.Sub.homOfLE_comp _ _)

/-- The cube over the shifted corner in the mirrored old data over the cube. -/
def cornerInMirrorOld :
    (cube j).obj (shape Local.pairCorner).toDiagram ⟶ (shape (cubeMirrorOld j)).toDiagram :=
  (cube j).map shiftedCornerOld ≫ (cubeShapeIso j _).hom ≫ shapeMap
    (cubeFaces_le_cubeWith j reflectFaces_pairOld_le)

/-- **The shifted corner of mirrored old data over the cube, read in the plane.** -/
theorem cubeReading_shiftedCornerOld (Z : Local.Diagram (j + 2)) :
    cubeReading j (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) Z ≫
        mapSpace.precomp shiftedCornerOld (plane j Z) =
      mapSpace.precomp (cornerInMirrorOld j) Z ≫ (cubeMaps j _ Z).hom := by
  rw [cubeReading, cubeShapeMaps, Category.assoc, Category.assoc, cubeMaps_precomp,
    cornerInMirrorOld, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp, Category.assoc,
    Category.assoc]

/-- The cell in the cube over the corner. -/
abbrev cornerCell :
    HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2)) ⟶
      (cube j).obj (shape Local.pairCorner).toDiagram :=
  (squareCell j).hom ≫ (cube j).map (faceMap squareFace squareFace_mem)

/-- The cube over the sides of the square, in the cell. -/
abbrev sidesInCell :
    (cube j).obj (faceTrace Local.cornerBoundary squareFace squareFace_mem).toDiagram ⟶
      HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2)) :=
  (cube j).map (faceTrace Local.cornerBoundary squareFace squareFace_mem).ι ≫ (squareCell j).inv

variable (Z : Local.Diagram (j + 2))

/-- **Maps out of the cube over the corner are maps out of the cube over its boundary and out of
the cell** with the same restriction to the cube over the sides of the square. -/
theorem isPullback_cubeCorner :
    IsPullback (mapSpace.precomp ((cube j).map (shapeMap Local.cornerBoundary_le)) Z)
      (mapSpace.precomp (cornerCell j) Z)
      (mapSpace.precomp ((cube j).map
        (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z)
      (mapSpace.precomp (sidesInCell j) Z) := by
  have sq := Local.Sub.isPushout_attach
    (faceMap squareFace squareFace_mem ≫ (shape Local.pairCorner).ι)
    (shape_mono Local.cornerBoundary_le)
    (fun z ↦ Local.pairCorner.lower (labelledFace_comp_le squareFace z) squareFace_mem)
    (fun z hz ↦ (mem_cornerBoundary_or_of_corner z hz).imp id fun ⟨a, ha⟩ ↦ ⟨a, ha⟩)
    fun a a' _ _ e ↦ squareFace_comp_injective a a' e
  let e : mapSpace (HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2))) Z ≅
      mapSpace (mapSpace.corep (op (DualPart.cellIndex 1 1))) (plane j Z) :=
    { hom := mapSpace.precomp (squareCell j).inv Z ≫ (cubeMaps j _ Z).hom
      inv := (cubeMaps j _ Z).inv ≫ mapSpace.precomp (squareCell j).hom Z
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← Canon.mapSpace.precomp_comp, Iso.hom_inv_id,
          Canon.mapSpace.precomp_id]
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (mapSpace.precomp _ Z),
          ← Canon.mapSpace.precomp_comp, Iso.inv_hom_id, Canon.mapSpace.precomp_id,
          Category.id_comp, Iso.inv_hom_id] }
  have key : ∀ {W W' : Local.Diagram 2} (α : W ⟶ W'),
      mapSpace.precomp α (plane j Z) ≫ (cubeMaps j W Z).inv =
        (cubeMaps j W' Z).inv ≫ mapSpace.precomp ((cube j).map α) Z := fun α ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, cubeMaps_precomp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  refine (Canon.mapSpace.isPullback_precomp sq (plane j Z)).of_iso (cubeMaps j _ Z).symm
    (cubeMaps j _ Z).symm e.symm (cubeMaps j _ Z).symm (key (shapeMap Local.cornerBoundary_le))
    ?_ (key (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) ?_
  · refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (key (faceMap squareFace squareFace_mem)))).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Canon.mapSpace.precomp_comp _ _ Z).symm)
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (key _).trans (congrArg (_ ≫ ·) ?_)
    rw [← Canon.mapSpace.precomp_comp, sidesInCell, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

variable {j Z}

/-- **Compatible paths of boundaries and cells join maps out of the cube over the corner.** -/
theorem mk_eq_of_cornerEdges
    (u v : (mapSpace ((cube j).obj (shape Local.pairCorner).toDiagram) Z) _⦋0⦌)
    (b : SSet.Edge
      ((mapSpace.precomp ((cube j).map (shapeMap Local.cornerBoundary_le)) Z).app (op ⦋0⦌) u)
      ((mapSpace.precomp ((cube j).map (shapeMap Local.cornerBoundary_le)) Z).app (op ⦋0⦌) v))
    (c : SSet.Edge ((mapSpace.precomp (cornerCell j) Z).app (op ⦋0⦌) u)
      ((mapSpace.precomp (cornerCell j) Z).app (op ⦋0⦌) v))
    (h : (mapSpace.precomp ((cube j).map
        (faceTraceMap Local.cornerBoundary squareFace squareFace_mem)) Z).app (op ⦋1⦌) b.edge =
      (mapSpace.precomp (sidesInCell j) Z).app (op ⦋1⦌) c.edge) :
    SSet.π₀.mk u = SSet.π₀.mk v := by
  have sq := fun l ↦ (isPullback_cubeCorner j Z).map ((evaluation _ _).obj l)
  obtain ⟨e, he, he'⟩ := Types.exists_of_isPullback (sq (op ⦋1⦌)) b.edge c.edge h
  refine SSet.π₀.sound (SSet.Edge.mk e ?_ ?_) <;>
    refine Types.ext_of_isPullback (sq (op ⦋0⦌)) ?_ ?_
  all_goals
    simp only [evaluation_obj_map, evaluation_obj_obj]
    erw [NatTrans.naturality_apply]
    simp only [evaluation_obj_map, evaluation_obj_obj] at he he'
  · exact (congrArg _ he).trans b.src_eq
  · exact (congrArg _ he').trans c.src_eq
  · exact (congrArg _ he).trans b.tgt_eq
  · exact (congrArg _ he').trans c.tgt_eq

end TangleGeneral.Values
