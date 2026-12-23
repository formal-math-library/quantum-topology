import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedPairs
import Canon.TangleGeneral.Values.Proofs.Pointed.CornerGlue

/-!
# The values of a based square at an aligned turn

A configuration with a based square is, in the plane, a map out of the cube over the corner: the
values of the switched row on the cube over the boundary, and its cap on the cell.

## Main results

* `TangleGeneral.DimensionOne.basedCorner_boundary`, `basedCorner_cell`: the two restrictions.
* `TangleGeneral.DimensionOne.alignedBoundary_cube`: the values on the cube over the boundary.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow (Local.pairIndex Local.pairCorner Local.cornerBoundary Local.cornerBoundary_le)
open CobordismGeneral.Generation (cubeOld)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ}

section Based

variable {C : Local.Diagram (j + 2)} (x : NUpleSimplicialSpace.Obj C) {Y : SSet.{0}}
  (e : Y ⟶ boundaryData x)

/-- Configurations with a based square, as maps out of the cube over the corner. -/
abbrev basedCornerMaps :
    pullback (e ≫ basedShapeTrace (targetPlane C x) (targetPoint C x) cornerBase_le_boundary
      squareFace squareFace_mem)
      (basedFaceBoundary (targetPlane C x) (targetPoint C x) cornerBase_le_boundary squareFace
        squareFace_mem) ⟶
      mapSpace ((cube j).obj (shape Local.pairCorner).toDiagram)
        (Canon.InjectiveReplacement.obj C) :=
  toBasedCorner x e ≫ pullback.fst _ _ ≫ basedEmb j _ _ _

/-- On the cube over the boundary of the corner they are the boundary data. -/
theorem basedCorner_boundary :
    basedCornerMaps x e ≫
        mapSpace.precomp ((cube j).map (shapeMap Local.cornerBoundary_le)) _ =
      pullback.fst _ _ ≫ e ≫ pullback.fst _ _ ≫ basedEmb j _ _ _ := by
  have h := congrArg (· ≫ pullback.fst _ _)
    ((isPullback_squareFace (targetPlane C x) (targetPoint C x)).lift_fst (pullback.fst _ _ ≫ e)
      (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition))
  simp only [Category.assoc, pullback.lift_fst] at h
  simp only [basedCornerMaps, toBasedCorner, Category.assoc]
  rw [basedEmb_precomp, reassoc_of% h]

/-- On the cell they are the based square. -/
theorem basedCorner_cell :
    basedCornerMaps x e ≫ mapSpace.precomp (cornerCell j) _ =
      pullback.snd _ _ ≫ squareToCell _ _ := by
  have h := congrArg (· ≫ pullback.fst _ _)
    ((isPullback_squareFace (targetPlane C x) (targetPoint C x)).lift_snd (pullback.fst _ _ ≫ e)
      (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition))
  simp only [Category.assoc, pullback.lift_fst] at h
  simp only [basedCornerMaps, toBasedCorner, cornerCell, squareToCell, Category.assoc,
    Canon.mapSpace.precomp_comp]
  rw [reassoc_of% cubeBasedIso_hom_fst, ← Category.assoc (basedEmb _ _ _ _), basedEmb_precomp,
    Category.assoc, reassoc_of% h]

/-- In the plane they are the corner of the based plane. -/
theorem basedCorner_plane :
    basedCornerMaps x e ≫ (cubeMaps j _ (Canon.InjectiveReplacement.obj C)).hom =
      toBasedCorner x e ≫ pullback.fst _ _ ≫ mapSpace.postcomp _ (basedPlaneIncl j _ _) := by
  simp only [basedCornerMaps, Category.assoc, basedEmb_cubeMaps]

end Based

section Aligned

variable {C : NUpleSimplicialSpace.{0} (j + 1 + (0 + 1))} (x : C.Obj) (s : Bool)

/-- **On the cube over the boundary of the corner the aligned boundary data are the switched
row.** -/
theorem alignedBoundary_cube :
    alignedBoundary x s ≫ pullback.fst _ _ ≫ basedEmb j _ _ _ =
      configToColours (timedEmpty (basePlanes (j + 1) Bool)) x ≫
        constFibreι (timedEmpty (basePlanes (j + 1) Bool)) x ≫
          mapSpace.precomp (cornerToSwitch j ≫ switchMap (pairRow j s)) _ := by
  have h : cornerData x ≫ pullback.fst _ _ = pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  simp only [alignedBoundary, alignedData, Category.assoc]
  rw [reassoc_of% h]
  rw [← cubeBasedIso_hom_fst, Iso.inv_hom_id_assoc]
  refine congrArg (configToColours _ x ≫ ·) ?_
  refine (congrArg (fun t ↦ _ ≫ _ ≫ t) (basedOfConst_fst x _)).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t) (constFibreMap_ι _ _ _ x)).trans ?_
  refine (constFibreMap_ι_assoc _ _ _ x _).trans ?_
  rw [← Canon.mapSpace.precomp_comp]

end Aligned

end TangleGeneral.DimensionOne
