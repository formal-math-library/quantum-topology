import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LongRow
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerRowOld
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MirrorBridge
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MirrorRowOld
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.PinnedMirrorRegion
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.PinnedRegion

/-!
# The upper row at the end

Old data which are the grid in two colours away from the box of the minimum are, on the upper row,
the end of the moving part there.  So the maps out of the configuration over them give values on
the end of the upper row with the part along the edge, and are all fillers of the box of the
maximum.

## Main results

* `TangleGeneral.DimensionOne.exists_upperEnd_of_old`: **values on the upper row at the end.**
* `TangleGeneral.DimensionOne.exists_mirrorUpperEnd_of_old`: those of a mirrored configuration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open CobordismLow.Local (Face hullBoundary embFace pairIndex rowVertices upperLeftVertices)
open CobordismGeneral.Generation (cubeIndex cubeBox cubeOld prefixVertices)
open TangleGeneral.Generation (forgetSign IsAligned axisStart signedTurnsVal)
open TangleGeneral.Local (Sub insertAt)
open TangleGeneral.Values (Faces shape shapeMap boxMap faceBoxBoundary regionOver mirrorRegionOver
  cubeMirrorOld upperRightVertices cubeBox_upperLeft cubeBox_upperRight regionUpperLeft
  mirrorRegionUpperRight labelledFace_boxMap)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- A box in a row with its boundary, carried along the row. -/
theorem faceBoxBoundary_comp {N : ℕ} {c q K : Fin N → SimplexCategory}
    {R : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1)}
    {W : ∀ i, Fin ((c i).len + 1) ↪o Fin ((q i).len + 1)}
    {U : ∀ i, Fin ((c i).len + 1) ↪o Fin ((K i).len + 1)} (he : ∀ i x, R i (W i x) = U i x)
    {s : Faces q} {t : Faces K}
    (hs : ∀ G ∈ hullBoundary 1 c, embFace W (Function.Embedding.refl (Fin 1)) G ∈ s)
    (ht : ∀ G ∈ hullBoundary 1 c, embFace U (Function.Embedding.refl (Fin 1)) G ∈ t)
    (a : (shape s).toDiagram ⟶ (shape t).toDiagram)
    (ha : a ≫ (shape t).ι = (shape s).ι ≫ boxMap R) :
    faceBoxBoundary W hs ≫ a = faceBoxBoundary U ht := by
  refine (cancel_mono (shape t).ι).1 ?_
  rw [Category.assoc, ha]
  refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun n ↦ ?_))
  ext g
  refine (Category.assoc _ _ g.1).symm.trans (congrArg (· ≫ g.1) ?_)
  refine Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
  exact funext (he i)

variable {j : ℕ}

variable {Z : Local.Diagram (j + 1 + 1)} {g : (mapSpace (lowerFaces (j + 1)).toDiagram Z) _⦋0⦌}
  (v : (pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) : SSet.{0}) _⦋0⦌)
  (hg : (mapSpace.precomp (facesShifted (halfLower (j + 1)).ι) Z).app _ g =
    (shapeReading (forgetSign 0 (j + 1)) Z (faceEnds (j + 1))).app _ v)
  {sgn : Bool}
  (ha : IsAligned (signedTurnsVal
    ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
    (ExtSimplex.vertex 0)).1)
  (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
  (hc : SatisfiesCSS Z (Fin.last (j + 1)))

include hg ha hf hS hc in
/-- **Values on the upper row at the end.**  Over old data which are the grid in two colours away
from the box of the minimum, the maps out of the configuration are values on the end of the upper
row with the part moving as the faces, and all fillers of its box. -/
theorem exists_upperEnd_of_old
    (hr : signOf sgn * axisStart (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
      (ExtSimplex.vertex 0)).1 = signOf true)
    (o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌)
    (ho : (mapSpace.precomp (shapeMap (cubeGridOld_le j)) Z).app _ o =
      (gridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ (twoColouredAt v)) :
    ∃ ω₀ : regionOver o ⟶ mapSpace (endWithSides (shape (rowOld j)) 1) Z,
      ω₀ ≫ mapSpace.precomp (pushout.inl _ _) Z =
        SSet.const ((mapSpace.precomp (partMotion (isExtremumBox_leftInRow j) sgn rowOld_le
          leftInRow_mem_rowOld_iff false) Z).app _ g) ∧
      ω₀ ≫ mapSpace.precomp (pushout.inr _ _) Z =
        pullback.fst _ _ ≫ mapSpace.precomp (rowToRegion j) Z ∧
      ∃ (y : (mapSpace (cellEdge (j + 1)) Z) _⦋0⦌) (box : regionOver o ⟶
          pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z) (SSet.const (X := Δ[0]) y)),
        box ≫ pullback.fst _ _ = ω₀ ≫ mapSpace.precomp
          (extremumBox (cubeBox j leftInRow) ≫ pushout.inr _ _) Z ∧
        (mapSpace.precomp (extremumBoxBoundary leftInRow_mem_rowOld_iff ≫
          insertAt _ (edgeVertex 1) ≫ partMotion (isExtremumBox_leftInRow j) sgn rowOld_le
            leftInRow_mem_rowOld_iff false) Z).app _ g = y ∧
        Canon.IsWeakEquivalence box := by
  let q : (shape (rowOld j)).toDiagram ⟶ (shape (cubeGridOld j)).toDiagram :=
    Sub.lift ((shape (rowOld j)).ι ≫ boxMap (upperRow j)) _ fun {J _} x ↦
      (congrArg (· ∈ cubeGridOld j) (labelledFace_boxMap (v := upperRow j) (J := J) x.1)).mpr
        ((CobordismLow.Local.mem_pullFaces _ _).1
          ((congrArg (Values.labelledFace x.1 ∈ ·) (rowOld_eq_pullFaces_cubeGridOld j)).mp x.2))
  have he : (mapSpace.precomp (insertAt _ (edgeVertex 1)) Z).app _
      ((mapSpace.precomp (partMotion (isExtremumBox_leftInRow j) sgn rowOld_le
        leftInRow_mem_rowOld_iff false) Z).app _ g) =
      (mapSpace.precomp (rowToOld j) Z).app _ o := by
    rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      precomp_partMotion_end (isExtremumBox_leftInRow j) sgn false rowOld_le
        leftInRow_mem_rowOld_iff (isGridIndex_cubePairIndex j) (r := true) v hg rfl
        (rowSelection_upper j) ha hr (q ≫ oldToGrid j)
        (fun x ↦ gridRow_comp rowVertices x.1.unop),
      show rowToOld j = q ≫ shapeMap (cubeGridOld_le j) from rfl,
      Canon.mapSpace.precomp_comp (f := q) (g := shapeMap (cubeGridOld_le j)),
      NatTrans.comp_app_apply, ho]
    simp only [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]
    rfl
  obtain ⟨ω₀, h₁, h₂⟩ := exists_values_endWithSides o 1 he
  refine ⟨ω₀, h₁, h₂, _, regionUpperLeft o ≫ Values.fillersMap
    (cellCorner_ι (Generation.cellIndex_eq_cubeIndex j)) rfl, ?_, ?_,
    isWeakEquivalence_upperBoxFillers hf hS hc o rfl⟩
  · rw [Category.assoc, pullback.lift_fst, reassoc_of% regionUpperLeft_fst,
      Canon.mapSpace.precomp_comp (f := extremumBox (cubeBox j leftInRow)), reassoc_of% h₂,
      ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Category.assoc,
      rowBox_rowToRegion j]
  · rw [Canon.mapSpace.precomp_comp (f := extremumBoxBoundary leftInRow_mem_rowOld_iff),
      NatTrans.comp_app_apply, Canon.mapSpace.precomp_comp (f := insertAt _ (edgeVertex 1)),
      NatTrans.comp_app_apply, he, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      Category.assoc, faceBoxBoundary_comp (upperRow_leftInRow j) _
        (fun G hG ↦ (cubeBox_upperLeft.2.1 G).2 hG) (rowToOld j) rfl,
      Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]

/-- **The mirrored upper row is the upper row of the grid of the other chirality.** -/
theorem rowSelection_mirrorUpper : RowSelection false false (gridRow j mirrorRowVertices) :=
  rowSelection_gridRow j (fun x ↦ by fin_cases x <;> rfl) fun x ↦ by fin_cases x <;> rfl

include hg ha hf hS hc in
/-- **Values on the mirrored upper row at the end.**  The same over mirrored old data which are the
grid of the other chirality away from the box of the minimum. -/
theorem exists_mirrorUpperEnd_of_old
    (hr : signOf sgn * axisStart (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
      (ExtSimplex.vertex 0)).1 = signOf false)
    (o : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌)
    (ho : (mapSpace.precomp (shapeMap (cubeGridMirrorOld_le j)) Z).app _ o =
      (mirrorGridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ (twoColouredAt v)) :
    ∃ ω₀ : mirrorRegionOver o ⟶ mapSpace (endWithSides (shape (mirrorRowOld j)) 1) Z,
      ω₀ ≫ mapSpace.precomp (pushout.inl _ _) Z =
        SSet.const ((mapSpace.precomp (partMotion (isExtremumBox_rightInRow j) sgn mirrorRowOld_le
          rightInRow_mem_mirrorRowOld_iff false) Z).app _ g) ∧
      ω₀ ≫ mapSpace.precomp (pushout.inr _ _) Z =
        pullback.fst _ _ ≫ mapSpace.precomp (mirrorRowToRegion j) Z ∧
      ∃ (y : (mapSpace (cellEdge (j + 1)) Z) _⦋0⦌) (box : mirrorRegionOver o ⟶
          pullback (mapSpace.precomp (cellEdgeι (j + 1)) Z) (SSet.const (X := Δ[0]) y)),
        box ≫ pullback.fst _ _ = ω₀ ≫ mapSpace.precomp
          (extremumBox (cubeBox j rightInRow) ≫ pushout.inr _ _) Z ∧
        (mapSpace.precomp (extremumBoxBoundary rightInRow_mem_mirrorRowOld_iff ≫
          insertAt _ (edgeVertex 1) ≫ partMotion (isExtremumBox_rightInRow j) sgn mirrorRowOld_le
            rightInRow_mem_mirrorRowOld_iff false) Z).app _ g = y ∧
        Canon.IsWeakEquivalence box := by
  let q : (shape (mirrorRowOld j)).toDiagram ⟶ (shape (cubeGridMirrorOld j)).toDiagram :=
    Sub.lift ((shape (mirrorRowOld j)).ι ≫ boxMap (mirrorRow j)) _ fun {J _} x ↦
      (congrArg (· ∈ cubeGridMirrorOld j) (labelledFace_boxMap (v := mirrorRow j) (J := J) x.1)).mpr
        ((CobordismLow.Local.mem_pullFaces _ _).1
          ((congrArg (Values.labelledFace x.1 ∈ ·)
            (mirrorRowOld_eq_pullFaces_cubeGridMirrorOld j)).mp x.2))
  have he : (mapSpace.precomp (insertAt _ (edgeVertex 1)) Z).app _
      ((mapSpace.precomp (partMotion (isExtremumBox_rightInRow j) sgn mirrorRowOld_le
        rightInRow_mem_mirrorRowOld_iff false) Z).app _ g) =
      (mapSpace.precomp (mirrorRowToOld j) Z).app _ o := by
    rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      precomp_partMotion_end (isExtremumBox_rightInRow j) sgn false mirrorRowOld_le
        rightInRow_mem_mirrorRowOld_iff (isGridIndex_cubePairIndex j) (r := false) v hg rfl
        (rowSelection_mirrorUpper) ha hr (q ≫ mirrorOldToGrid j)
        (fun x ↦ gridRow_comp mirrorRowVertices x.1.unop),
      show mirrorRowToOld j = q ≫ shapeMap (cubeGridMirrorOld_le j) from rfl,
      Canon.mapSpace.precomp_comp (f := q) (g := shapeMap (cubeGridMirrorOld_le j)),
      NatTrans.comp_app_apply, ho]
    simp only [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]
    rfl
  obtain ⟨ω₀, h₁, h₂⟩ := exists_values_endWithSides_mirror o 1 he
  refine ⟨ω₀, h₁, h₂, _, mirrorRegionUpperRight o ≫ Values.fillersMap
    (cellCorner_ι (Generation.cellIndex_eq_cubeIndex j)) rfl, ?_, ?_,
    isWeakEquivalence_mirrorBoxFillers hf hS hc o rfl⟩
  · rw [Category.assoc, pullback.lift_fst, reassoc_of% mirrorRegionUpperRight_fst,
      Canon.mapSpace.precomp_comp (f := extremumBox (cubeBox j rightInRow)), reassoc_of% h₂,
      ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Category.assoc,
      mirrorRowBox_mirrorRowToRegion j]
  · rw [Canon.mapSpace.precomp_comp (f := extremumBoxBoundary rightInRow_mem_mirrorRowOld_iff),
      NatTrans.comp_app_apply, Canon.mapSpace.precomp_comp (f := insertAt _ (edgeVertex 1)),
      NatTrans.comp_app_apply, he, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp,
      Category.assoc, faceBoxBoundary_comp (mirrorRow_rightInRow j) _
        (fun G hG ↦ (cubeBox_upperRight.2.1 G).2 hG) (mirrorRowToOld j) rfl,
      Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]

end TangleGeneral.DimensionOne
