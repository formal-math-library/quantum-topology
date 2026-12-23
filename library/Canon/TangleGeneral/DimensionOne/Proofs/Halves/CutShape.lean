import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MotionCover
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.RowShape
import Canon.TangleGeneral.Values.Proofs.BirthPath.Unit
import Canon.TangleGeneral.Values.Proofs.Exports.Boxes
import Canon.TangleGeneral.Values.Proofs.Extension.Boxes

/-!
# The upper row of a configuration

The upper row of the configuration over the cube has two boxes, and the old data are all of it
but the interior of the left one and of the row itself.  So maps out of the configuration give
values on the row with this part along an edge.

## Main definitions

* `TangleGeneral.DimensionOne.rowOld j`: the old data in the upper row.
* `TangleGeneral.DimensionOne.rowBox j`: the left box of the row.
* `TangleGeneral.DimensionOne.rowToRegion j`: the row in the configuration.

## Main results

* `TangleGeneral.DimensionOne.exists_values_endWithSides`: values from the maps out of the
  configuration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairIndex pairRegion pairOld pairCell unitIndex avoiding Face embFace
  topFace hullBoundary pullFaces rowVertices upperLeftVertices)
open CobordismGeneral.Generation (prefixIndex prefixVertices cubeBox cubeIndex cubePairIndex
  cubeWith cubeFaces lastFace cubeRegion cubeOld cubeCell cubeOld_le cubeCell_le cubeRegion)
open TangleGeneral.Local (Sub IsLocal insertAt)
open TangleGeneral.Values (Faces shape shapeMap faceBox faceBoxBoundary boxMap regionOver
  cubeBox_upperLeft pairRows labelledFace_boxMap)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The multi-index of a row. -/
abbrev rowIndex (j : ℕ) : Fin (j + 2) → SimplexCategory :=
  prefixIndex j ![⦋2⦌, ⦋1⦌]

/-- The upper row over the cube. -/
abbrev upperRow (j : ℕ) :
    ∀ i, Fin ((rowIndex j i).len + 1) ↪o Fin ((cubePairIndex j i).len + 1) :=
  prefixVertices j rowVertices

/-- The left box in a row. -/
def leftInRow : ∀ i : Fin 2, Fin 2 ↪o Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) :=
  Fin.cases Fin.castSuccOrderEmb fun i ↦
    Fin.cases (OrderIso.refl (Fin 2)).toOrderEmbedding (fun i ↦ Fin.elim0 i) i

/-- The right box in a row. -/
def rightInRow : ∀ i : Fin 2, Fin 2 ↪o Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) :=
  Fin.cases (Fin.succOrderEmb 2) fun i ↦
    Fin.cases (OrderIso.refl (Fin 2)).toOrderEmbedding (fun i ↦ Fin.elim0 i) i

/-- The left box of the row is the upper left box. -/
theorem upperRow_leftInRow (j : ℕ) (i : Fin (j + 2)) (x : Fin 2) :
    upperRow j i (cubeBox j leftInRow i x) = cubeBox j upperLeftVertices i x := by
  induction j with
  | zero => fin_cases i <;> fin_cases x <;> rfl
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

variable {j : ℕ}

/-- The faces of the left box of the row are those of the upper left box. -/
theorem embFace_upperRow_leftInRow (G : Face 1 (cubeIndex (j + 2))) :
    embFace (upperRow j) (Function.Embedding.refl (Fin 1))
        (embFace (q := cubeIndex (j + 2)) (cubeBox j leftInRow)
          (Function.Embedding.refl (Fin 1)) G) =
      embFace (q := cubeIndex (j + 2)) (cubeBox j upperLeftVertices)
        (Function.Embedding.refl (Fin 1)) G :=
  embFace_embFace_eq (upperRow_leftInRow j) G

/-- The upper row lies in the rows. -/
theorem rowVertices_mem (G : Face 1 ![⦋2⦌, ⦋1⦌]) :
    embFace rowVertices (Function.Embedding.refl (Fin 1)) G ∈ pairRows := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
      fun y ↦ Fin.succ_ne_zero y
  · exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
      fun y ↦ Fin.succ_ne_zero y
  · exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
      fun y ↦ (by decide : ∀ y : Fin 3, (![0, 2, 3] : Fin 3 → Fin 4) y ≠ 1) y
  · exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
      fun y ↦ (by decide : ∀ y : Fin 3, (![0, 2, 3] : Fin 3 → Fin 4) y ≠ 1) y
  · exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
      fun y ↦ Fin.succ_ne_zero y

/-- The faces of the row lie in the configuration. -/
theorem upperRow_mem (G : Face 1 (rowIndex j)) :
    embFace (upperRow j) (Function.Embedding.refl (Fin 1)) G ∈ cubeRegion j := by
  change lastFace j _ ∈ pairRegion
  rw [CobordismGeneral.Generation.lastFace_embFace]
  exact (rowVertices_mem _).1

variable (j) in
/-- **The old data in the upper row.** -/
def rowOld : Faces (rowIndex j) :=
  pullFaces (upperRow j) (Function.Embedding.refl (Fin 1)) (cubeOld j)

/-- Membership in the old data of the row. -/
theorem mem_rowOld {G : Face 1 (rowIndex j)} :
    G ∈ rowOld j ↔ embFace (upperRow j) (Function.Embedding.refl (Fin 1)) G ∈ cubeOld j :=
  CobordismLow.Local.mem_pullFaces _ _

/-- The data with the upper left box are, in the row, the faces which miss an end. -/
theorem upperRow_mem_cubeCell_iff (G : Face 1 (rowIndex j)) :
    embFace (upperRow j) (Function.Embedding.refl (Fin 1)) G ∈ cubeCell j ↔
      G ∈ hullBoundary 1 (rowIndex j) := by
  have hpull : pullFaces rowVertices (Function.Embedding.refl (Fin 1)) pairCell =
      hullBoundary 1 ![⦋2⦌, ⦋1⦌] := by
    rw [CobordismLow.Local.pairCell, inf_right_comm]
    exact CobordismGeneral.Generation.pullFaces_inf_avoiding (rowVertices_mem _) rfl rfl
  rw [← CobordismGeneral.Generation.pullFaces_cubeWith_eq (j := j) rowVertices _
    (le_refl pairRegion) (rowVertices_mem _).1 hpull]
  exact (CobordismLow.Local.mem_pullFaces _ _).symm

/-- The old data of the row miss an end. -/
theorem rowOld_le : rowOld j ≤ hullBoundary 1 (rowIndex j) := fun G hG ↦
  (upperRow_mem_cubeCell_iff G).1 (cubeOld_le j (mem_rowOld.1 hG))

/-- The left box meets the old data of the row in its boundary. -/
theorem leftInRow_mem_rowOld_iff (G : Face 1 (cubeIndex (j + 2))) :
    embFace (q := cubeIndex (j + 2)) (cubeBox j leftInRow) (Function.Embedding.refl (Fin 1)) G ∈
      rowOld j ↔ G ∈ hullBoundary 1 (cubeIndex (j + 2)) := by
  rw [mem_rowOld, embFace_upperRow_leftInRow]
  exact cubeBox_upperLeft.2.1 G

/-- The left box misses an end of the row. -/
theorem leftInRow_mem_hullBoundary :
    embFace (q := cubeIndex (j + 2)) (cubeBox j leftInRow) (Function.Embedding.refl (Fin 1))
      (topFace 1 _) ∈ hullBoundary 1 (rowIndex j) := by
  rw [← upperRow_mem_cubeCell_iff, embFace_upperRow_leftInRow]
  exact cubeBox_upperLeft.1

/-- The faces which miss an end are old or in the left box. -/
theorem mem_rowOld_or_le {G : Face 1 (rowIndex j)} (hG : G ∈ hullBoundary 1 (rowIndex j)) :
    G ∈ rowOld j ∨ G ≤ embFace (q := cubeIndex (j + 2)) (cubeBox j leftInRow)
      (Function.Embedding.refl (Fin 1)) (topFace 1 _) :=
  mem_pullFaces_or_le (upperRow_leftInRow j) cubeBox_upperLeft.2.2
    ((upperRow_mem_cubeCell_iff G).2 hG)

variable (j)

/-- The next to last direction of a row has two intervals. -/
theorem two_le_len_rowIndex : 2 ≤ (rowIndex j (Fin.last j).castSucc).len := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih

/-- **The left box of the row.** -/
abbrev rowBox : mapSpace.corep (op (cubeIndex (j + 2))) ⟶ mapSpace.corep (op (rowIndex j)) :=
  boxMap (q := cubeIndex (j + 2)) (cubeBox j leftInRow)

/-! ### In the configuration -/

/-- **The row in the configuration.** -/
abbrev rowToRegion : mapSpace.corep (op (rowIndex j)) ⟶ (shape (cubeRegion j)).toDiagram :=
  faceBox (upperRow j) (upperRow_mem _)

/-- The old data of the row in those of the configuration. -/
def rowToOld : (shape (rowOld j)).toDiagram ⟶ (shape (cubeOld j)).toDiagram :=
  Sub.lift ((shape (rowOld j)).ι ≫ boxMap (upperRow j)) _ fun {J _} g ↦
    (congrArg (· ∈ cubeOld j) (labelledFace_boxMap (v := upperRow j) (J := J) g.1)).mpr
      (mem_rowOld.1 g.2)

/-- The old data of the row sit in the configuration as those of the configuration. -/
theorem rowToOld_ι : (shape (rowOld j)).ι ≫ rowToRegion j =
    rowToOld j ≫ shapeMap ((cubeOld_le j).trans (cubeCell_le j)) :=
  rfl

/-- The left box is the upper left box of the configuration. -/
theorem rowBox_rowToRegion : rowBox j ≫ rowToRegion j =
    faceBox (q := cubeIndex (j + 2)) (cubeBox j upperLeftVertices) cubeBox_upperLeft.1 ≫
      shapeMap (cubeCell_le j) :=
  boxMap_faceBox (upperRow_leftInRow j) _ (upperRow_mem _) cubeBox_upperLeft.1

variable {j} {Z : Local.Diagram (j + 2)} (o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌)

/-- **Values on the end of the row with constant sides.**  A motion `e` of the old data of the row
which ends at those of `o` and the maps out of the configuration give values on both. -/
theorem exists_values_endWithSides (v : Fin 2)
    {e : (mapSpace ((shape (rowOld j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌}
    (he : (mapSpace.precomp (insertAt _ (edgeVertex v)) Z).app _ e =
      (mapSpace.precomp (rowToOld j) Z).app _ o) :
    ∃ ω₁ : regionOver o ⟶ mapSpace (endWithSides (shape (rowOld j)) v) Z,
      ω₁ ≫ mapSpace.precomp (pushout.inl _ _) Z = SSet.const e ∧
      ω₁ ≫ mapSpace.precomp (pushout.inr _ _) Z =
        pullback.fst _ _ ≫ mapSpace.precomp (rowToRegion j) Z :=
  exists_values_pushout (rowToOld_ι j) o he

end TangleGeneral.DimensionOne
