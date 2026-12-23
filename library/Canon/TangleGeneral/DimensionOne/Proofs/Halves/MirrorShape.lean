import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutShape
import Canon.TangleGeneral.Values.Proofs.BirthPath.MirroredUnit

/-!
# The upper row of a mirrored configuration

The upper row of the mirrored configuration over the cube has two boxes, and the mirrored old
data are all of it but the interior of the right one and of the row itself.  So maps out of the
mirrored configuration give values on the row with this part along an edge.

## Main definitions

* `TangleGeneral.DimensionOne.mirrorRowOld j`: the mirrored old data in the upper row.
* `TangleGeneral.DimensionOne.mirrorRowBox j`: the right box of the row.
* `TangleGeneral.DimensionOne.mirrorRowToRegion j`: the row in the mirrored configuration.

## Main results

* `TangleGeneral.DimensionOne.exists_values_endWithSides_mirror`: values from the maps out of the
  mirrored configuration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairIndex avoiding Face embFace topFace hullBoundary pullFaces)
open CobordismGeneral.Generation (prefixVertices cubeBox cubeIndex cubePairIndex cubeFaces
  cubeWith_le lastFace)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (Sub IsLocal insertAt)
open TangleGeneral.Values (Faces shape shapeMap faceBox faceBoxBoundary boxMap labelledFace_boxMap
  upperRightVertices cubeBox_upperRight cubeMirrorOld cubeMirrorCell cubeMirrorOld_le_cell
  mirrorRegionOver reflectFaces)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The vertices of the upper row of the mirrored configuration: the third cut is left out. -/
def mirrorRowVertices : ∀ i : Fin 2, Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) ↪o Fin ((pairIndex i).len + 1) :=
  Fin.cases (Fin.succAboveOrderEmb (2 : Fin 4)) fun i ↦
    Fin.cases (Fin.succOrderEmb 2) (fun i ↦ Fin.elim0 i) i

/-- The upper row of the mirrored configuration over the cube. -/
abbrev mirrorRow (j : ℕ) :
    ∀ i, Fin ((rowIndex j i).len + 1) ↪o Fin ((cubePairIndex j i).len + 1) :=
  prefixVertices j mirrorRowVertices

/-- The right box of the row is the upper right box. -/
theorem mirrorRow_rightInRow (j : ℕ) (i : Fin (j + 2)) (x : Fin 2) :
    mirrorRow j i (cubeBox j rightInRow i x) = cubeBox j upperRightVertices i x := by
  induction j with
  | zero => fin_cases i <;> fin_cases x <;> rfl
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

variable {j : ℕ}

/-- The mirrored upper row lies in the mirrored rows. -/
theorem mirrorRowVertices_mem (G : Face 1 ![⦋2⦌, ⦋1⦌]) :
    embFace mirrorRowVertices (Function.Embedding.refl (Fin 1)) G ∈ mirrorRegion ⊓
      avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3)) := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
      fun y ↦ Fin.succ_ne_zero y
  · exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
      fun y ↦ Fin.succ_ne_zero y
  · exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
      fun y ↦ Fin.succAbove_ne (2 : Fin 4) y
  · exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
      fun y ↦ Fin.succAbove_ne (2 : Fin 4) y
  · exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
      fun y ↦ Fin.succ_ne_zero y

/-- The faces of the row lie in the mirrored configuration. -/
theorem mirrorRow_mem (G : Face 1 (rowIndex j)) :
    embFace (mirrorRow j) (Function.Embedding.refl (Fin 1)) G ∈ cubeFaces j mirrorRegion := by
  change lastFace j _ ∈ mirrorRegion
  rw [CobordismGeneral.Generation.lastFace_embFace]
  exact (mirrorRowVertices_mem _).1

variable (j) in
/-- **The mirrored old data in the upper row.** -/
def mirrorRowOld : Faces (rowIndex j) :=
  pullFaces (mirrorRow j) (Function.Embedding.refl (Fin 1)) (cubeMirrorOld j)

/-- Membership in the mirrored old data of the row. -/
theorem mem_mirrorRowOld {G : Face 1 (rowIndex j)} :
    G ∈ mirrorRowOld j ↔
      embFace (mirrorRow j) (Function.Embedding.refl (Fin 1)) G ∈ cubeMirrorOld j :=
  CobordismLow.Local.mem_pullFaces _ _

/-- The data with the upper right box are, in the row, the faces which miss an end. -/
theorem mirrorRow_mem_cubeMirrorCell_iff (G : Face 1 (rowIndex j)) :
    embFace (mirrorRow j) (Function.Embedding.refl (Fin 1)) G ∈ cubeMirrorCell j ↔
      G ∈ hullBoundary 1 (rowIndex j) := by
  have hpull : pullFaces mirrorRowVertices (Function.Embedding.refl (Fin 1))
      (reflectFaces 0 CobordismLow.Local.pairCell) = hullBoundary 1 ![⦋2⦌, ⦋1⦌] := by
    rw [Values.reflectFaces_pairCell, inf_right_comm]
    exact CobordismGeneral.Generation.pullFaces_inf_avoiding (mirrorRowVertices_mem _) rfl rfl
  rw [← CobordismGeneral.Generation.pullFaces_cubeWith_eq (j := j) mirrorRowVertices _
    (le_refl mirrorRegion) (mirrorRowVertices_mem _).1 hpull]
  exact (CobordismLow.Local.mem_pullFaces _ _).symm

/-- The mirrored old data of the row miss an end. -/
theorem mirrorRowOld_le : mirrorRowOld j ≤ hullBoundary 1 (rowIndex j) := fun G hG ↦
  (mirrorRow_mem_cubeMirrorCell_iff G).1 (cubeMirrorOld_le_cell j (mem_mirrorRowOld.1 hG))

/-- The right box meets the mirrored old data of the row in its boundary. -/
theorem rightInRow_mem_mirrorRowOld_iff (G : Face 1 (cubeIndex (j + 2))) :
    embFace (q := cubeIndex (j + 2)) (cubeBox j rightInRow) (Function.Embedding.refl (Fin 1)) G ∈
      mirrorRowOld j ↔ G ∈ hullBoundary 1 (cubeIndex (j + 2)) := by
  rw [mem_mirrorRowOld, embFace_embFace_eq (mirrorRow_rightInRow j)]
  exact cubeBox_upperRight.2.1 G

/-- The right box misses an end of the row. -/
theorem rightInRow_mem_hullBoundary :
    embFace (q := cubeIndex (j + 2)) (cubeBox j rightInRow) (Function.Embedding.refl (Fin 1))
      (topFace 1 _) ∈ hullBoundary 1 (rowIndex j) := by
  rw [← mirrorRow_mem_cubeMirrorCell_iff, embFace_embFace_eq (mirrorRow_rightInRow j)]
  exact cubeBox_upperRight.1

variable (j)

/-- **The right box of the row.** -/
abbrev mirrorRowBox :
    mapSpace.corep (op (cubeIndex (j + 2))) ⟶ mapSpace.corep (op (rowIndex j)) :=
  boxMap (q := cubeIndex (j + 2)) (cubeBox j rightInRow)

/-! ### In the mirrored configuration -/

/-- **The row in the mirrored configuration.** -/
abbrev mirrorRowToRegion :
    mapSpace.corep (op (rowIndex j)) ⟶ (shape (cubeFaces j mirrorRegion)).toDiagram :=
  faceBox (mirrorRow j) (mirrorRow_mem _)

/-- The old data of the row in those of the mirrored configuration. -/
def mirrorRowToOld :
    (shape (mirrorRowOld j)).toDiagram ⟶ (shape (cubeMirrorOld j)).toDiagram :=
  Sub.lift ((shape (mirrorRowOld j)).ι ≫ boxMap (mirrorRow j)) _ fun {J _} g ↦
    (congrArg (· ∈ cubeMirrorOld j)
      (labelledFace_boxMap (v := mirrorRow j) (J := J) g.1)).mpr (mem_mirrorRowOld.1 g.2)

/-- The old data of the row sit in the mirrored configuration as those of the configuration. -/
theorem mirrorRowToOld_ι : (shape (mirrorRowOld j)).ι ≫ mirrorRowToRegion j =
    mirrorRowToOld j ≫ shapeMap (cubeWith_le j mirrorRegion _) :=
  rfl

/-- The right box is the upper right box of the mirrored configuration. -/
theorem mirrorRowBox_mirrorRowToRegion : mirrorRowBox j ≫ mirrorRowToRegion j =
    faceBox (q := cubeIndex (j + 2)) (cubeBox j upperRightVertices) cubeBox_upperRight.1 ≫
      shapeMap (cubeWith_le j mirrorRegion _) :=
  boxMap_faceBox (mirrorRow_rightInRow j) _ (mirrorRow_mem _) cubeBox_upperRight.1

variable {j} {Z : Local.Diagram (j + 2)}
  (o : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌)

/-- **Values on the end of the row with constant sides.**  A motion `e` of the mirrored old data of
the row which ends at those of `o` and the maps out of the configuration give values on both. -/
theorem exists_values_endWithSides_mirror (v : Fin 2)
    {e : (mapSpace ((shape (mirrorRowOld j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌}
    (he : (mapSpace.precomp (insertAt _ (edgeVertex v)) Z).app _ e =
      (mapSpace.precomp (mirrorRowToOld j) Z).app _ o) :
    ∃ ω₁ : mirrorRegionOver o ⟶ mapSpace (endWithSides (shape (mirrorRowOld j)) v) Z,
      ω₁ ≫ mapSpace.precomp (pushout.inl _ _) Z = SSet.const e ∧
      ω₁ ≫ mapSpace.precomp (pushout.inr _ _) Z =
        pullback.fst _ _ ≫ mapSpace.precomp (mirrorRowToRegion j) Z :=
  exists_values_pushout (mirrorRowToOld_ι j) o he

end TangleGeneral.DimensionOne
