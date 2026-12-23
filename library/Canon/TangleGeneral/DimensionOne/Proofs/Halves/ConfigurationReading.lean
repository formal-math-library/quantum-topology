import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FarGrid
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LongBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MirrorRowOld
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OverlapEnds
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.PinnedMirrorRegion
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.PinnedRegion
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ReadingFromRows
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.UpperRowEnd

/-!
# The reading of the configurations over old data

Over old data which are the grid in two colours away from the box of the minimum and on the lower
row the moving minimum, the maps out of the configuration are all fillers of the maximum, and the
boundary of a birth reads them as the long box with the far value.

## Main results

* `TangleGeneral.DimensionOne.exists_fillers_of_old`: **the fillers and their reading.**
* `TangleGeneral.DimensionOne.exists_mirrorFillers_of_old`: those of a mirrored configuration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
  HigherBord HigherTangle
open CartesianMonoidalCategory (lift)
open CobordismLow.Local (hullBoundary longVertices)
open CobordismGeneral.Generation (cubeIndex cubeBox cubeOld cubeOld_le cubeCell_le cubeRegion
  cubeFaces cubeWith_le prefixVertices)
open TangleGeneral.Local (Sub insertAt)
open TangleGeneral.Generation (IsAligned axisStart signedTurnsVal forgetSign
  cellIndex_eq_cubeIndex)
open TangleGeneral.Values (Faces shape shapeMap faceBox faceBoxBoundary regionOver regionLong
  mirrorRegionOver mirrorRegionLong cubeMirrorOld fillersMap fillersAt withFarEnd
  isPushout_otherEnd otherEndBoundary cubeBox_long cubeBox_mirrorLong)
open CobordismGeneral.Values (mirrorRegion)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {Z : Local.Diagram (j + 1 + 1)} (hZ : Local.IsTarget Z) (hS : IsNFoldSegal Z)
  (hc : SatisfiesCSS Z (Fin.last (j + 1)))
  {γ : pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) ⟶
    mapSpace (lowerFaces (j + 1)).toDiagram Z}
  (hγ : γ ≫ mapSpace.precomp (facesShifted (halfLower (j + 1)).ι) Z =
    shapeReading (forgetSign 0 (j + 1)) Z (faceEnds (j + 1)))
  (hγa : γ ≫ mapSpace.precomp (lowerFacesBoundary (j + 1)) Z = signedEnds (j + 1) Z)
  {φ : pullback (signedEnds (j + 1) Z) (mapSpace.precomp (cellEdgeι (j + 1)) Z) ⟶
    mapSpace (birthBoundary (j + 1)).toDiagram Z}
  (hφ : ∀ {L : SSet.{0}}
    (ψ : L ⟶ pullback (signedEnds (j + 1) Z) (mapSpace.precomp (cellEdgeι (j + 1)) Z))
    (θ : L ⟶ mapSpace (halfSource (j + 1) ⋙ tensorRight (Δ[1] : SSet.{0})) Z)
    (q : L ⟶ mapSpace (birthShape (j + 1)).toDiagram Z),
    θ ≫ mapSpace.precomp (lowerFaces (j + 1)).ι Z = ψ ≫ pullback.fst _ _ ≫ γ →
    θ ≫ mapSpace.precomp (halfCell (j + 1) false ≫ shiftStart _) Z =
      ψ ≫ pullback.snd _ _ →
    q ≫ mapSpace.precomp
        (Sub.homOfLE ((birthShapeOuter_le (j + 1)).trans (birthShapeSplit_le (j + 1)))) Z =
      ψ ≫ pullback.fst _ _ ≫ outerReading (j + 1) Z →
    q ≫ mapSpace.precomp (Sub.lift (halfPiecesMap (j + 1)) (birthShape (j + 1))
        fun w ↦ birthShapeSplit_le (j + 1) _ (mem_birthShapeSplit_halfPieces w)) Z =
      lift (ψ ≫ pullback.fst _ _ ≫
          pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)) θ ≫
        valueAt (halfConfigurations (j + 1)) →
    Canon.IsHomotopic (ψ ≫ φ) (q ≫ mapSpace.precomp (boundaryToShape (j + 1)) Z))
  (v : (pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) : SSet.{0}) _⦋0⦌)
  (ha : IsAligned (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
    (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1)
  {sgn : Bool}
  (hsgn : sgn = (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
    (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).2)

include hγ in
/-- The outer reading agrees on the overlap with the values on the faces. -/
theorem outerReading_overlap :
    outerReading (j + 1) Z ≫
        mapSpace.precomp (Sub.lift ((halfOverlap (j + 1)).ι ≫ halfPiecesMap (j + 1))
          (birthShapeOuter (j + 1)) fun z ↦ z.2) Z =
      turnsWith (j + 1) γ ≫ valueAt (overlapShifted (j + 1) (halfLower (j + 1)).ι) := by
  rw [← overlapFaces_facesShifted]
  exact shapeReading_precomp_eq _ (whiskerRight_outerConfigurations (j + 1)) _ hγ

include hγ in
/-- The values on the faces at a vertex are read from its configurations. -/
theorem facesShifted_app_vertex :
    (mapSpace.precomp (facesShifted (halfLower (j + 1)).ι) Z).app _ (γ.app _ v) =
      (shapeReading (forgetSign 0 (j + 1)) Z (faceEnds (j + 1))).app _ v := by
  rw [← NatTrans.comp_app_apply, hγ]

omit hsgn in
/-- Outside the interiors of the halves the long cell is old. -/
theorem halvesBoundary_longToRegion :
    (halvesBoundary (j + 1)).ι ≫ longToRegion j =
      (halvesToGridOld j ≫ shapeMap (cubeGridOld_le j)) ≫
        shapeMap ((cubeOld_le j).trans
          (cubeCell_le j)) := by
  rw [Category.assoc, Sub.homOfLE_comp, ← halvesToGridOld_ι]

include ha hsgn in
/-- Outside the interiors of the halves the grid is the outer configurations. -/
theorem precomp_halvesToGridOld
    (hr : signOf sgn * axisStart (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1 = signOf true)
    (c : (mapSpace (timedLabelled (basePlanes (j + 1) Bool)) Z) _⦋0⦌) :
    (mapSpace.precomp (halvesToGridOld j) Z).app _
        ((gridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ c) =
      (mapSpace.precomp (halvesToOuter (j + 1)) Z).app _ ((mapSpace.precomp (insertAt _
        ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v) ≫
          outerConfigurations (j + 1)) Z).app _ c) := by
  have e : halvesToGridOld j ≫ oldMember (endColours sgn) (basePlanes (j + 1) Bool) =
      halvesToOuter (j + 1) ≫ insertAt _
        ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v) ≫
          outerConfigurations (j + 1) := by
    rw [← halvesToGrid_gridMember (isGridIndex_cubePairIndex j) _ ha hsgn hr,
      ← halvesToGridOld_oldToGrid, Category.assoc]
    rfl
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
    ← Canon.mapSpace.precomp_comp, e]

include hZ hS hc hγ hγa hφ ha hsgn in
/-- **The fillers and their reading over old data.** -/
theorem exists_fillers_of_old
    (hr : signOf sgn * axisStart (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1 = signOf true)
    (G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌)
    (hG₁ : (mapSpace.precomp (Functor.whiskerRight (shape (lowerRowFaces j)).ι (tensorRight Δ[1]))
        Z).app _ G = (mapSpace.precomp (partMotion (isExtremumBox_rightInRow j) sgn
          lowerRowFaces_le rightInRow_mem_lowerRowFaces_iff true) Z).app _ (γ.app _ v))
    (hG₂ : (mapSpace.precomp (extremumBox (cubeBox j rightInRow) ≫ insertAt _ (edgeVertex 0))
      Z).app _ G = (mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ (γ.app _ v))
    (o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌)
    (ho₁ : (mapSpace.precomp (shapeMap (cubeGridOld_le j)) Z).app _ o =
      (gridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ (twoColouredAt v))
    (ho₂ : (mapSpace.precomp (faceBox (prefixVertices j lowerRowVertices) (cubeLowerRow_mem j))
        Z).app _ o = (mapSpace.precomp (insertAt _ (edgeVertex 1)) Z).app _ G) :
    ∃ T : regionOver o ⟶ pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z)
        (SSet.const (X := Δ[0]) ((signedEnds (j + 1) Z).app _ v)),
      Canon.IsWeakEquivalence T ∧
      ∃ far : (mapSpace.precomp (cellCorner (cellIndex_eq_cubeIndex j)) Z).app _
          ((mapSpace.precomp (faceBoxBoundary (cubeBox j longVertices)
            fun G hG ↦ (cubeBox_long.2.1 G).2 hG) Z).app _ o) =
          (mapSpace.precomp (otherEndBoundary _ 1) Z).app _ (farOuterValue v),
        Canon.IsHomotopic (T ≫ fillersAt (cellEdgeι (j + 1)) (signedEnds (j + 1) Z) v ≫ φ)
          (regionLong o ≫ fillersMap (cellCorner_ι (cellIndex_eq_cubeIndex j)) far ≫
            withFarEnd (isPushout_otherEnd _ 1) (farOuterValue v)) := by
  obtain ⟨ω₀, h₀, h₀', y, box, hb, hy, hW⟩ := exists_upperEnd_of_old v
    (facesShifted_app_vertex hγ v) ha hZ.fibrant hS hc hr o ho₁
  have far := far_of_gridValues v (cubeGridOld_le j) (cubeGridOld_le_gridPart j)
    (isGridIndex_cubePairIndex j) ha hsgn hr (fun G hG ↦ embFace_long_mem_cubeGridOld G hG) o ho₁
  have hlow : halfFace (j + 1) true ≫ longToRegion j = rowLong j ≫
      faceBox (prefixVertices j lowerRowVertices) (cubeLowerRow_mem j) ≫
        shapeMap ((cubeOld_le j).trans
          (cubeCell_le j)) := by
    refine (cancel_mono (shape (cubeRegion j)).ι).1 ?_
    simp only [Category.assoc]
    exact halfFace_longToRegion_lower j
  have key := exists_reading_of_rows (r := true) (sgn := sgn)
    (Reg := (shape (cubeRegion j)).toDiagram)
    (w := fun b ↦ Bool.rec (cubeBox j leftInRow) (cubeBox j rightInRow) b)
    (fun b ↦ Bool.rec (isExtremumBox_leftInRow j) (isExtremumBox_rightInRow j) b)
    (s := fun b ↦ Bool.rec (rowOld j) (lowerRowFaces j) b)
    (fun b ↦ Bool.rec rowOld_le lowerRowFaces_le b)
    (fun b ↦ Bool.rec leftInRow_mem_rowOld_iff rightInRow_mem_lowerRowFaces_iff b)
    hZ hγa hφ (outerReading_overlap hγ) v ha hsgn hr
    (fun b ↦ Bool.rec leftInRow_mem_hullBoundary rightInRow_mem_hullBoundary b)
    (fun b ↦ Bool.rec (fun _ ↦ mem_rowOld_or_le) (fun _ ↦ mem_lowerRowFaces_or_le) b)
    (fun b ↦ Bool.rec (fun _ ↦ longInRow_mem_rowOld j)
      (fun _ ↦ longInRow_mem_lowerRowFaces j) b)
  dsimp only [Bool.rec] at key
  have hm₁ : (pullback.fst _ _ : regionOver o ⟶ _) ≫
      mapSpace.precomp (halfFace (j + 1) true ≫ longToRegion j) Z =
        SSet.const ((mapSpace.precomp (rowLong j ≫ insertAt _ (edgeVertex 1)) Z).app _ G) := by
    rw [hlow, ← Category.assoc (rowLong j), Canon.mapSpace.precomp_comp, pullback.condition_assoc,
      SSet.const_comp, SSet.comp_const]
    congr 1
    rw [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ho₂,
      Canon.mapSpace.precomp_comp (rowLong j), NatTrans.comp_app_apply]
  have hmB : (pullback.fst _ _ : regionOver o ⟶ _) ≫
      mapSpace.precomp ((halvesBoundary (j + 1)).ι ≫ longToRegion j) Z =
        SSet.const ((mapSpace.precomp (halvesToOuter (j + 1)) Z).app _
          ((outerReading (j + 1) Z).app _ v)) := by
    rw [halvesBoundary_longToRegion, Canon.mapSpace.precomp_comp, pullback.condition_assoc,
      SSet.const_comp, SSet.comp_const]
    congr 1
    rw [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ho₁, outerReading_app_vertex]
    exact precomp_halvesToGridOld v ha hsgn hr (twoColouredAt v)
  obtain ⟨T, q, hT, hqc, hqn, hh⟩ := key G hG₁ hG₂ (pullback.fst _ _) ω₀ h₀ h₀' box hb hy hW
    (longToRegion j) ((halfFace_longToRegion j).trans (Category.assoc _ _ _).symm) hm₁ hmB
  refine ⟨T, hT, far, hh.trans ?_⟩
  exact isHomotopic_precomp_regionLong hZ.fibrant (isPushout_otherEnd _ 1)
    (cellCorner_ι (cellIndex_eq_cubeIndex j)) far
    (isLocal_nonSpanning_longCell (j + 1) Z hZ) (nearPiece (j + 1)) (doubleTimeFace (j + 1))
    (otherEndCell_boundaryToShape (j + 1)) (doubleTimeEdge (j + 1))
    (cellEdgeι_doubleTimeFace (j + 1)) (longToRegion j) (doubleTime_longToRegion j) q hqc hqn

omit hsgn in
/-- Outside the interiors of the halves the mirrored long cell is old. -/
theorem halvesBoundary_longToMirrorRegion :
    (halvesBoundary (j + 1)).ι ≫ longToMirrorRegion j =
      (halvesToGridMirrorOld j ≫ shapeMap (cubeGridMirrorOld_le j)) ≫
        shapeMap (cubeWith_le j mirrorRegion _) := by
  rw [Category.assoc, Sub.homOfLE_comp, ← halvesToGridMirrorOld_ι]

include ha hsgn in
/-- Outside the interiors of the halves the mirrored grid is the outer configurations. -/
theorem precomp_halvesToGridMirrorOld
    (hr : signOf sgn * axisStart (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1 = signOf false)
    (c : (mapSpace (timedLabelled (basePlanes (j + 1) Bool)) Z) _⦋0⦌) :
    (mapSpace.precomp (halvesToGridMirrorOld j) Z).app _
        ((mirrorGridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ c) =
      (mapSpace.precomp (halvesToOuter (j + 1)) Z).app _ ((mapSpace.precomp (insertAt _
        ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v) ≫
          outerConfigurations (j + 1)) Z).app _ c) := by
  have e : halvesToGridMirrorOld j ≫
      facesMember (endColours sgn) (basePlanes (j + 1) Bool) (cubeGridMirrorOld_le_gridPart j) =
      halvesToOuter (j + 1) ≫ insertAt _
        ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v) ≫
          outerConfigurations (j + 1) := by
    rw [← halvesToGrid_gridMember (isGridIndex_cubePairIndex j) _ ha hsgn hr,
      ← halvesToGridMirrorOld_mirrorOldToGrid, Category.assoc]
    rfl
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
    ← Canon.mapSpace.precomp_comp, e]

include hZ hS hc hγ hγa hφ ha hsgn in
/-- **The fillers and their reading over mirrored old data.** -/
theorem exists_mirrorFillers_of_old
    (hr : signOf sgn * axisStart (signedTurnsVal ((pullback.fst (forgetSign 0 (j + 1))
      (cappedTurn (j + 1) Z)).app _ v) (ExtSimplex.vertex 0)).1 = signOf false)
    (G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌)
    (hG₁ : (mapSpace.precomp
      (Functor.whiskerRight (shape (mirrorLowerRowFaces j)).ι (tensorRight Δ[1])) Z).app _ G =
        (mapSpace.precomp (partMotion (isExtremumBox_leftInRow j) sgn
          mirrorLowerRowFaces_le leftInRow_mem_mirrorLowerRowFaces_iff true) Z).app _
            (γ.app _ v))
    (hG₂ : (mapSpace.precomp (extremumBox (cubeBox j leftInRow) ≫ insertAt _ (edgeVertex 0))
      Z).app _ G = (mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ (γ.app _ v))
    (o : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌)
    (ho₁ : (mapSpace.precomp (shapeMap (cubeGridMirrorOld_le j)) Z).app _ o =
      (mirrorGridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ (twoColouredAt v))
    (ho₂ : (mapSpace.precomp
      (faceBox (prefixVertices j mirrorLowerRowVertices) (cubeMirrorLowerRow_mem j)) Z).app _ o =
        (mapSpace.precomp (insertAt _ (edgeVertex 1)) Z).app _ G) :
    ∃ T : mirrorRegionOver o ⟶ pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z)
        (SSet.const (X := Δ[0]) ((signedEnds (j + 1) Z).app _ v)),
      Canon.IsWeakEquivalence T ∧
      ∃ far : (mapSpace.precomp (cellCorner (cellIndex_eq_cubeIndex j)) Z).app _
          ((mapSpace.precomp (faceBoxBoundary (cubeBox j longVertices)
            fun G hG ↦ (cubeBox_mirrorLong.2.1 G).2 hG) Z).app _ o) =
          (mapSpace.precomp (otherEndBoundary _ 1) Z).app _ (farOuterValue v),
        Canon.IsHomotopic (T ≫ fillersAt (cellEdgeι (j + 1)) (signedEnds (j + 1) Z) v ≫ φ)
          (mirrorRegionLong o ≫ fillersMap (cellCorner_ι (cellIndex_eq_cubeIndex j)) far ≫
            withFarEnd (isPushout_otherEnd _ 1) (farOuterValue v)) := by
  obtain ⟨ω₀, h₀, h₀', y, box, hb, hy, hW⟩ := exists_mirrorUpperEnd_of_old v
    (facesShifted_app_vertex hγ v) ha hZ.fibrant hS hc hr o ho₁
  have far := far_of_gridValues v (cubeGridMirrorOld_le j) (cubeGridMirrorOld_le_gridPart j)
    (isGridIndex_cubePairIndex j) ha hsgn hr (fun G hG ↦ embFace_long_mem_cubeGridMirrorOld G hG)
    o ho₁
  have hlow : halfFace (j + 1) true ≫ longToMirrorRegion j = rowLong j ≫
      faceBox (prefixVertices j mirrorLowerRowVertices) (cubeMirrorLowerRow_mem j) ≫
        shapeMap (cubeWith_le j mirrorRegion _) := by
    refine (cancel_mono (shape (cubeFaces j mirrorRegion)).ι).1 ?_
    simp only [Category.assoc]
    exact halfFace_longToMirrorRegion_lower j
  have key := exists_reading_of_rows (r := false) (sgn := sgn)
    (Reg := (shape (cubeFaces j mirrorRegion)).toDiagram)
    (w := fun b ↦ Bool.rec (cubeBox j rightInRow) (cubeBox j leftInRow) b)
    (fun b ↦ Bool.rec (isExtremumBox_rightInRow j) (isExtremumBox_leftInRow j) b)
    (s := fun b ↦ Bool.rec (mirrorRowOld j) (mirrorLowerRowFaces j) b)
    (fun b ↦ Bool.rec mirrorRowOld_le mirrorLowerRowFaces_le b)
    (fun b ↦ Bool.rec rightInRow_mem_mirrorRowOld_iff leftInRow_mem_mirrorLowerRowFaces_iff b)
    hZ hγa hφ (outerReading_overlap hγ) v ha hsgn hr
    (fun b ↦ Bool.rec rightInRow_mem_hullBoundary mirrorLowerRow_leftInRow_mem_hullBoundary b)
    (fun b ↦ Bool.rec
      (fun _ hG ↦ mem_pullFaces_or_le (mirrorRow_rightInRow j) Values.cubeBox_upperRight.2.2
        ((mirrorRow_mem_cubeMirrorCell_iff _).2 hG))
      (fun _ hG ↦ mem_pullFaces_or_le (mirrorLowerRow_leftInRow j) cubeBox_mirrorCorner.2.2
        ((mirrorLowerRow_mem_cubeGridMirrorCell_iff _).2 hG)) b)
    (fun b ↦ Bool.rec (fun _ ↦ longInRow_mem_mirrorRowOld j)
      (fun _ ↦ longInRow_mem_mirrorLowerRowFaces j) b)
  dsimp only [Bool.rec] at key
  have hm₁ : (pullback.fst _ _ : mirrorRegionOver o ⟶ _) ≫
      mapSpace.precomp (halfFace (j + 1) true ≫ longToMirrorRegion j) Z =
        SSet.const ((mapSpace.precomp (rowLong j ≫ insertAt _ (edgeVertex 1)) Z).app _ G) := by
    rw [hlow, ← Category.assoc (rowLong j), Canon.mapSpace.precomp_comp, pullback.condition_assoc,
      SSet.const_comp, SSet.comp_const]
    congr 1
    rw [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ho₂,
      Canon.mapSpace.precomp_comp (rowLong j), NatTrans.comp_app_apply]
  have hmB : (pullback.fst _ _ : mirrorRegionOver o ⟶ _) ≫
      mapSpace.precomp ((halvesBoundary (j + 1)).ι ≫ longToMirrorRegion j) Z =
        SSet.const ((mapSpace.precomp (halvesToOuter (j + 1)) Z).app _
          ((outerReading (j + 1) Z).app _ v)) := by
    rw [halvesBoundary_longToMirrorRegion, Canon.mapSpace.precomp_comp, pullback.condition_assoc,
      SSet.const_comp, SSet.comp_const]
    congr 1
    rw [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ho₁, outerReading_app_vertex]
    exact precomp_halvesToGridMirrorOld v ha hsgn hr (twoColouredAt v)
  obtain ⟨T, q, hT, hqc, hqn, hh⟩ := key G hG₁ hG₂ (pullback.fst _ _) ω₀ h₀ h₀' box hb hy hW
    (longToMirrorRegion j) ((halfFace_longToMirrorRegion j).trans (Category.assoc _ _ _).symm)
    hm₁ hmB
  refine ⟨T, hT, far, hh.trans ?_⟩
  exact isHomotopic_precomp_mirrorRegionLong hZ.fibrant (isPushout_otherEnd _ 1)
    (cellCorner_ι (cellIndex_eq_cubeIndex j)) far
    (isLocal_nonSpanning_longCell (j + 1) Z hZ) (nearPiece (j + 1)) (doubleTimeFace (j + 1))
    (otherEndCell_boundaryToShape (j + 1)) (doubleTimeEdge (j + 1))
    (cellEdgeι_doubleTimeFace (j + 1)) (longToMirrorRegion j)
    ((cancel_mono (shape (cubeFaces j mirrorRegion)).ι).1 (doubleTime_longTriangle j)) q hqc hqn

end TangleGeneral.DimensionOne
