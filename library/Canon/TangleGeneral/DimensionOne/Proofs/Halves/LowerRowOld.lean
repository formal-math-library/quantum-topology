import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOldValues
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FarValue
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.GridOuter
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerRowMotion
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.RowSelections

/-!
# The old data of an aligned turn

At the end of the edge the part of a moving row away from its box is read from the configurations
along the grid, as the faces of the halves are.  So the values in two colours away from the box of
the minimum and the values of the moving lower row at the end are one piece of old data.

## Main results

* `TangleGeneral.DimensionOne.precomp_partMotion_end`: **the part at the end is the grid.**
* `TangleGeneral.DimensionOne.exists_old_of_motion`: **the old data.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open CobordismLow.Local (Face hullBoundary embFace)
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeBox cubeOld prefixVertices)
open TangleGeneral.Generation (forgetSign IsAligned axisStart signedTurnsVal)
open TangleGeneral.Local (Sub insertAt)
open TangleGeneral.Values (Faces shape shapeMap faceBox)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {Z : Local.Diagram (j + 1 + 1)}

variable {d : Bool}
  {w : ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)}
  (hw : IsExtremumBox d w) (sgn b : Bool)
  {s : Faces (rowIndex j)} (hs : s ≤ hullBoundary 1 (rowIndex j))
  (hmeet : ∀ G, embFace (q := cubeIndex (j + 2)) w (Function.Embedding.refl (Fin 1)) G ∈ s ↔
    G ∈ hullBoundary 1 (cubeIndex (j + 2)))

/-- The part at the end of the edge, in the faces times the edge. -/
def partEndFaces :
    (shape s).toDiagram ⟶ (halfFaces (j + 1)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) where
  app K :=
    { app := fun M ↦ ↾fun z ↦
        (⟨((((shape s).ι ≫ rowToCut j ≫ insertAt _ (edgeVertex 1) ≫
            cutMotion j d b sgn).app K).app M z).1,
          mem_halfFaces_cutMotion d b sgn _
            (not_surjective_or_not_meetsExtremum hw hs (fun G ↦ (hmeet G).1) z.1 z.2)⟩,
          ((((shape s).ι ≫ rowToCut j ≫ insertAt _ (edgeVertex 1) ≫
            cutMotion j d b sgn).app K).app M z).2)
      naturality := fun M M' f ↦ by
        ext z : 3
        have h := ConcreteCategory.congr_hom ((((shape s).ι ≫ rowToCut j ≫
          insertAt _ (edgeVertex 1) ≫ cutMotion j d b sgn).app K).naturality f) z
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :) }
  naturality K K' a := by
    ext M z : 4
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (((shape s).ι ≫ rowToCut j ≫
      insertAt _ (edgeVertex 1) ≫ cutMotion j d b sgn).naturality a) M) z
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- It is the part at the end of the edge. -/
theorem partEndFaces_facesShifted :
    partEndFaces hw sgn b hs hmeet ≫ facesShifted (halfLower (j + 1)).ι =
      insertAt _ (edgeVertex 1) ≫ partMotion hw sgn hs hmeet b :=
  rfl

variable {R : Fin (j + 1 + (0 + 1)) → SimplexCategory} (hR : IsGridIndex R) {r : Bool}
  {g : (mapSpace (lowerFaces (j + 1)).toDiagram Z) _⦋0⦌}
  (v : (pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) : SSet.{0}) _⦋0⦌)
  (hg : (mapSpace.precomp (facesShifted (halfLower (j + 1)).ι) Z).app _ g =
    (shapeReading (forgetSign 0 (j + 1)) Z (faceEnds (j + 1))).app _ v)

include hR hg in
/-- **The part at the end is read from the configurations along the grid.** -/
theorem precomp_partMotion_end (hd : d = (r == b)) {sel : cutCell j ⟶ R}
    (hsel : RowSelection r b sel)
    (ha : IsAligned (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
      (ExtSimplex.vertex 0)).1)
    (hr : signOf sgn * axisStart (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
      (ExtSimplex.vertex 0)).1 = signOf r)
    (p : (shape s).toDiagram ⟶ (gridPart (j := j) R r).toDiagram)
    (hp : ∀ {K : (Fin (j + 1 + (0 + 1)) → SimplexCategory)ᵒᵖ} {M : SimplexCategoryᵒᵖ}
      (x : ((shape s).toDiagram.obj K).obj M), ((p.app K).app M x).1.unop =
        ((((shape s).ι ≫ rowToCut j).app K).app M x).down ≫ sel) :
    (mapSpace.precomp (insertAt _ (edgeVertex 1) ≫ partMotion hw sgn hs hmeet b) Z).app _ g =
      (mapSpace.precomp (p ≫ gridMember r hR (endColours sgn) (basePlanes (j + 1) Bool)) Z).app _
        (twoColouredAt v) := by
  subst hd
  rw [← partEndFaces_facesShifted hw sgn b hs hmeet, Canon.mapSpace.precomp_comp,
    NatTrans.comp_app_apply, hg, shapeReading_app_vertex, ← NatTrans.comp_app_apply,
    ← Canon.mapSpace.precomp_comp]
  rw [comp_gridMember_eq_faceEnds hR hsel _ ha hr ((shape s).ι ≫ rowToCut j) p hp
    (partEndFaces hw sgn b hs hmeet) rfl]

/-! ### The lower row -/

include hg in
/-- **The old data of an aligned turn.**  Values on the lower row times the edge with the part and
the box at the start those of the faces, and old data which are the grid in two colours away from
the box of the minimum and these values at the end on the lower row. -/
theorem exists_old_of_motion (hZ : Local.IsTarget Z)
    (ha : IsAligned (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
      (ExtSimplex.vertex 0)).1)
    (hr : signOf sgn * axisStart (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
      (ExtSimplex.vertex 0)).1 = signOf true) :
    ∃ G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌,
      (mapSpace.precomp (Functor.whiskerRight (shape (lowerRowFaces j)).ι (tensorRight Δ[1]))
          Z).app _ G =
        (mapSpace.precomp (partMotion (isExtremumBox_rightInRow j) sgn lowerRowFaces_le
          rightInRow_mem_lowerRowFaces_iff true) Z).app _ g ∧
      (mapSpace.precomp (extremumBox (cubeBox j rightInRow) ≫ insertAt _ (edgeVertex 0)) Z).app _
          G = (mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ g ∧
      ∃ o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌,
        (mapSpace.precomp (shapeMap (cubeGridOld_le j)) Z).app _ o =
          (gridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ (twoColouredAt v) ∧
        (mapSpace.precomp (faceBox (prefixVertices j lowerRowVertices) (cubeLowerRow_mem j))
            Z).app _ o =
          (mapSpace.precomp (insertAt _ (edgeVertex 1)) Z).app _ G := by
  obtain ⟨G, hpart, hbox⟩ := exists_values_lowerRow sgn hZ g
  obtain ⟨o, ho₁, ho₂⟩ := exists_old_of_row
    ((gridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ (twoColouredAt v))
    ((mapSpace.precomp (insertAt _ (edgeVertex 1)) Z).app _ G) (by
      rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, ← Local.whiskerRight_insertAt,
        Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, hpart, ← NatTrans.comp_app_apply,
        ← Canon.mapSpace.precomp_comp, precomp_partMotion_end (isExtremumBox_rightInRow j) sgn true
          lowerRowFaces_le rightInRow_mem_lowerRowFaces_iff (isGridIndex_cubePairIndex j)
          (r := true)
          v hg rfl (rowSelection_lower j) ha hr (lowerRowToGrid j ≫ oldToGrid j)
          (fun x ↦ gridRow_comp lowerRowVertices x.1.unop)]
      simp only [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]
      rfl)
  exact ⟨G, hpart, hbox, o, ho₁, ho₂⟩

end TangleGeneral.DimensionOne
