import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOldRow
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutBridge
import Canon.TangleGeneral.Values.Proofs.AlignedImage

/-!
# The values of the moving row of a minimum

A part of a row which meets the box of the extremum in its boundary and with it covers the faces
which miss an end moves in the faces of the halves, and the box of a minimum at the start is the
centred one.  Both generate the moving row locally, so values on the faces with the minimum extend
to it, and at the end they are values on the whole lower row of old data.

## Main definitions

* `TangleGeneral.DimensionOne.extremumBox`: the box of an extremum in a row, from the cell.
* `TangleGeneral.DimensionOne.partMotion`: the part of a row away from a box, along the edge.

## Main results

* `TangleGeneral.DimensionOne.exists_values_rowMotion`: **values on the moving row.**
* `TangleGeneral.DimensionOne.exists_values_lowerRow`: those of the lower row.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (Face hullBoundary topFace embFace pullFaces cornerVertices)
open CobordismGeneral.Generation (cubeIndex cubeBox cubePairIndex prefixVertices cubeOld)
open TangleGeneral.Local (Sub IsLocal insertAt)
open TangleGeneral.Values (Faces shape shapeMap boxMap labelledFace faceBoxBoundary
  labelledFace_boxMap)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {d : Bool}
  {w : ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)}
  (hw : IsExtremumBox d w)

/-- **The box of an extremum in a row**, from the cell. -/
abbrev extremumBox (w : ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)) :
    topCell (j + 1) ⟶ mapSpace.corep (op (rowIndex j)) :=
  cellCornerMap (Generation.cellIndex_eq_cubeIndex j) ≫ boxMap (q := cubeIndex (j + 2)) w

variable (sgn : Bool)

include hw in
/-- **The box of an extremum at the start is the centred extremum.** -/
theorem extremumBox_rowMotion_eq (b : Bool) :
    extremumBox w ≫ insertAt _ (edgeVertex 0) ≫ rowMotion j d b sgn =
      halfCell (j + 1) b ≫ shiftStart (halfSource (j + 1)) := by
  rw [insertAt_rowMotion, ← Category.assoc (extremumBox w), cellBox_rowToCut j hw]
  exact cutBoxFace_cutMotion d b sgn

include hw in
/-- **The box of a minimum at the start is the centred minimum.** -/
theorem extremumBox_rowMotion :
    extremumBox w ≫ insertAt _ (edgeVertex 0) ≫ rowMotion j d true sgn =
      lowerMinimum (j + 1) ≫ (lowerFaces (j + 1)).ι :=
  (extremumBox_rowMotion_eq hw sgn true).trans rfl

variable {s : Faces (rowIndex j)} (hs : s ≤ hullBoundary 1 (rowIndex j))
  (hmeet : ∀ G, embFace (q := cubeIndex (j + 2)) w (Function.Embedding.refl (Fin 1)) G ∈ s ↔
    G ∈ hullBoundary 1 (cubeIndex (j + 2)))

/-- The boundary of the box in the part. -/
abbrev extremumBoxBoundary : cellEdge (j + 1) ⟶ (shape s).toDiagram :=
  cellCorner (Generation.cellIndex_eq_cubeIndex j) ≫ faceBoxBoundary w fun G hG ↦ (hmeet G).2 hG

/-- The boundary of the box sits in the row. -/
theorem extremumBoxBoundary_ι :
    extremumBoxBoundary hmeet ≫ (shape s).ι = cellEdgeι (j + 1) ≫ extremumBox w :=
  cellCornerBox_ι j (a := faceBoxBoundary w fun G hG ↦ (hmeet G).2 hG) rfl

/-- The part along the edge in the faces of the halves, for a row of the half `b`. -/
def partMotion (b : Bool) : (shape s).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (lowerFaces (j + 1)).toDiagram :=
  Sub.lift (Functor.whiskerRight (shape s).ι (tensorRight Δ[1]) ≫ rowMotion j d b sgn) _
    fun z ↦ mem_lowerFaces_rowMotion (b := b) (sgn := sgn) hw hs (fun G ↦ (hmeet G).1) z

/-- It is the moving row on the part. -/
theorem partMotion_ι (b : Bool) : partMotion hw sgn hs hmeet b ≫ (lowerFaces (j + 1)).ι =
    Functor.whiskerRight (shape s).ι (tensorRight Δ[1]) ≫ rowMotion j d b sgn :=
  rfl

variable (hbox : embFace (q := cubeIndex (j + 2)) w (Function.Embedding.refl (Fin 1))
    (topFace 1 _) ∈ hullBoundary 1 (rowIndex j))
  (hcover : ∀ G ∈ hullBoundary 1 (rowIndex j), G ∈ s ∨
    G ≤ embFace (q := cubeIndex (j + 2)) w (Function.Embedding.refl (Fin 1)) (topFace 1 _))

include hs hbox hcover in
/-- **The part and the box generate the row.** -/
theorem isLocal_part_extremumBox :
    IsLocal (pushout.desc (shape s).ι (extremumBox w) (extremumBoxBoundary_ι hmeet)) := by
  exact isLocal_desc_cellBox j rfl
    (isLocal_desc_rowBox hs hbox hmeet hcover (i := (Fin.last j).castSucc) (two_le_len_rowIndex j)
      rfl) _

omit sgn in
/-- The box is a part of the row. -/
theorem mono_extremumBox
    (w : ∀ i, Fin ((cubeIndex (j + 2) i).len + 1) ↪o Fin ((rowIndex j i).len + 1)) :
    Mono (extremumBox w) :=
  have := (isIso_cellCornerMap j (Generation.cellIndex_eq_cubeIndex j)).1
  inferInstance

include hmeet in
/-- The box meets the part only in its boundary. -/
theorem mem_range_of_extremumBox_mem {K : (Fin (j + 1 + 1) → SimplexCategory)ᵒᵖ}
    {M : SimplexCategoryᵒᵖ} (g : ((topCell (j + 1)).obj K).obj M)
    (h : (shape s).Mem (((extremumBox w).app K).app M g)) :
    g ∈ Set.range (((cellEdgeι (j + 1)).app K).app M) :=
  mem_range_of_cellBox_mem j g
    ⟨⟨((cellCornerMap (Generation.cellIndex_eq_cubeIndex j)).app K).app M g,
      (hmeet _).1 ((congrArg (· ∈ s) (labelledFace_boxMap _)).mp h)⟩, rfl⟩

variable {Z : Local.Diagram (j + 2)}

include hbox hcover in
/-- **Values on the moving row of a minimum.**  Values `g` on the faces with the minimum extend to
values on the row times the edge with the part and the box at the start those of `g`. -/
theorem exists_values_rowMotion (hZ : Local.IsTarget Z)
    (g : (mapSpace (lowerFaces (j + 1)).toDiagram Z) _⦋0⦌) :
    ∃ G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌,
      (mapSpace.precomp (Functor.whiskerRight (shape s).ι (tensorRight Δ[1])) Z).app _ G =
        (mapSpace.precomp (partMotion hw sgn hs hmeet true) Z).app _ g ∧
      (mapSpace.precomp (extremumBox w ≫ insertAt _ (edgeVertex 0)) Z).app _ G =
        (mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ g := by
  have hloc := isLocal_sides_cellAt (extremumBoxBoundary_ι hmeet)
    (isLocal_part_extremumBox hs hmeet hbox hcover) 0
  let Λ := pushout.desc (f := extremumBoxBoundary hmeet ≫ insertAt _ (edgeVertex 0))
    (g := cellEdgeι (j + 1)) (partMotion hw sgn hs hmeet true) (lowerMinimum (j + 1)) (by
      refine (cancel_mono (lowerFaces (j + 1)).ι).1 ?_
      rw [Category.assoc, Category.assoc, Category.assoc (cellEdgeι (j + 1)),
        ← extremumBox_rowMotion hw sgn, partMotion_ι hw sgn hs hmeet true,
        reassoc_of% Local.whiskerRight_insertAt, ← Category.assoc (extremumBoxBoundary hmeet),
        extremumBoxBoundary_ι hmeet, Category.assoc])
  have := mono_extremumBox w
  have := mono_sides_cellAt (extremumBoxBoundary_ι hmeet)
    (fun q hq ↦ mem_range_of_extremumBox_mem hmeet q hq) 0
  obtain ⟨G, hG⟩ := Values.exists_app_eq_of_extendsOver
    (Local.ExtendsOver.of_precomp hZ.fibrant (hloc Z hZ) (T := Set.univ))
    (x := (mapSpace.precomp Λ Z).app _ g) (Set.mem_univ _)
  refine ⟨G, ?_, ?_⟩
  · have h := congrArg ((mapSpace.precomp (pushout.inl _ _) Z).app _) hG
    simpa only [Λ, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, pushout.inl_desc]
      using h
  · have h := congrArg ((mapSpace.precomp (pushout.inr _ _) Z).app _) hG
    simpa only [Λ, ← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, pushout.inr_desc]
      using h

/-! ### The lower row -/

/-- It is the box of the minimum of the old data. -/
theorem lowerRow_rightInRow (j : ℕ) (i : Fin (j + 2)) (x : Fin 2) :
    prefixVertices j lowerRowVertices i (cubeBox j rightInRow i x) =
      cubeBox j cornerVertices i x := by
  induction j with
  | zero => fin_cases i <;> fin_cases x <;> rfl
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

/-- The faces with the box are those of the row which miss an end. -/
theorem lowerRow_mem_cubeGridCell_iff (G : Face 1 (rowIndex j)) :
    embFace (prefixVertices j lowerRowVertices) (Function.Embedding.refl (Fin 1)) G ∈
      cubeGridCell j ↔ G ∈ hullBoundary 1 (rowIndex j) :=
  (CobordismLow.Local.mem_pullFaces _ _).symm.trans (SetLike.ext_iff.1
    (CobordismGeneral.Generation.pullFaces_cubeWith_eq lowerRowVertices _ pairOld_le_region
      lowerRow_mem (CobordismGeneral.Generation.pullFaces_inf_avoiding lowerRow_mem rfl rfl)) G)

/-- The part misses an end. -/
theorem lowerRowFaces_le : lowerRowFaces j ≤ hullBoundary 1 (rowIndex j) := fun G hG ↦
  (lowerRow_mem_cubeGridCell_iff G).1
    (cubeGridOld_le_cell j ((CobordismLow.Local.mem_pullFaces _ _).1 hG))

/-- The box meets the part in its boundary. -/
theorem rightInRow_mem_lowerRowFaces_iff (G : Face 1 (cubeIndex (j + 2))) :
    embFace (q := cubeIndex (j + 2)) (cubeBox j rightInRow) (Function.Embedding.refl (Fin 1)) G ∈
      lowerRowFaces j ↔ G ∈ hullBoundary 1 (cubeIndex (j + 2)) := by
  rw [CobordismLow.Local.mem_pullFaces, embFace_embFace_eq (lowerRow_rightInRow j)]
  exact cubeBox_corner.2.1 G

/-- The box misses an end of the row. -/
theorem lowerRow_rightInRow_mem_hullBoundary :
    embFace (q := cubeIndex (j + 2)) (cubeBox j rightInRow) (Function.Embedding.refl (Fin 1))
      (topFace 1 _) ∈ hullBoundary 1 (rowIndex j) := by
  rw [← lowerRow_mem_cubeGridCell_iff, embFace_embFace_eq (lowerRow_rightInRow j)]
  exact cubeBox_corner.1

/-- The faces which miss an end are in the part or in the box. -/
theorem mem_lowerRowFaces_or_le {G : Face 1 (rowIndex j)} (hG : G ∈ hullBoundary 1 (rowIndex j)) :
    G ∈ lowerRowFaces j ∨ G ≤ embFace (q := cubeIndex (j + 2)) (cubeBox j rightInRow)
      (Function.Embedding.refl (Fin 1)) (topFace 1 _) :=
  mem_pullFaces_or_le (lowerRow_rightInRow j) cubeBox_corner.2.2
    ((lowerRow_mem_cubeGridCell_iff G).2 hG)

/-- **Values on the moving lower row.** -/
theorem exists_values_lowerRow (hZ : Local.IsTarget Z)
    (g : (mapSpace (lowerFaces (j + 1)).toDiagram Z) _⦋0⦌) :
    ∃ G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌,
      (mapSpace.precomp (Functor.whiskerRight (shape (lowerRowFaces j)).ι (tensorRight Δ[1]))
          Z).app _ G =
        (mapSpace.precomp (partMotion (isExtremumBox_rightInRow j) sgn lowerRowFaces_le
          rightInRow_mem_lowerRowFaces_iff true) Z).app _ g ∧
      (mapSpace.precomp (extremumBox (cubeBox j rightInRow) ≫ insertAt _ (edgeVertex 0)) Z).app _
          G = (mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ g :=
  exists_values_rowMotion _ sgn _ _ lowerRow_rightInRow_mem_hullBoundary
    (fun _ ↦ mem_lowerRowFaces_or_le) hZ g

end TangleGeneral.DimensionOne
