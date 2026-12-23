import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedMirrorOld
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOldRow

/-!
# The lower row of the mirrored old data

The mirrored old data of a configuration over the cube are the faces away from the box of the
minimum with the lower row attached along its faces there.  So values away from the box and values
of the row which agree on these faces are mirrored old data.

## Main definitions

* `TangleGeneral.DimensionOne.cubeGridMirrorCell j`: the faces away from the long face of the
  lower row.
* `TangleGeneral.DimensionOne.mirrorCornerVertices`, `mirrorLowerRowVertices`: the box of the
  minimum and the lower row.

## Main results

* `TangleGeneral.DimensionOne.isPushout_cubeMirrorOld_row`, `exists_mirrorOld_of_row`: **mirrored
  old data from values away from the box and values of the whole row.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairIndex pairOld unitIndex avoiding Face embFace topFace hullBoundary
  pullFaces)
open CobordismGeneral.Generation (prefixVertices cubeBox cubeIndex cubePairIndex cubeWith
  cubeWith_mono)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Values (Faces shape shapeMap faceBox faceBoxBoundary cubeMirrorOld reflectFaces
  reflectFaces_mono reflectFaces_inf reflectFaces_avoiding reflectFaces_pairOld_le)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (j : ℕ)

/-- The mirrored old faces over the cube without the long face of the lower row. -/
abbrev cubeGridMirrorCell : Faces (cubePairIndex j) :=
  cubeWith j mirrorRegion (reflectFaces 0 gridCellFaces)

/-- They contain those away from the box. -/
theorem cubeGridMirrorOld_le_cell : cubeGridMirrorOld j ≤ cubeGridMirrorCell j :=
  cubeWith_mono j (reflectFaces_mono 0 inf_le_left)

/-- They are mirrored old data. -/
theorem cubeGridMirrorCell_le : cubeGridMirrorCell j ≤ cubeMirrorOld j :=
  cubeWith_mono j (reflectFaces_mono 0 inf_le_left)

/-- Faces avoiding the mirrored box of the minimum. -/
theorem reflectFaces_gridOldFaces :
    reflectFaces 0 gridOldFaces = reflectFaces 0 gridCellFaces ⊓
      avoiding (k := pairIndex) ({0, 2} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) := by
  rw [gridOldFaces, reflectFaces_inf]
  exact congrArg (reflectFaces 0 gridCellFaces ⊓ ·) (reflectFaces_avoiding
    ({1, 3} : Finset (Fin 4)) _ (by decide : ({1, 3} : Finset (Fin 4)).image Fin.rev = {0, 2}))

/-- Faces avoiding the long face of the mirrored lower row. -/
theorem reflectFaces_gridCellFaces :
    reflectFaces 0 gridCellFaces = reflectFaces 0 pairOld ⊓
      avoiding (k := pairIndex) ({0, 3} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) := by
  rw [gridCellFaces, reflectFaces_inf]
  exact congrArg (reflectFaces 0 pairOld ⊓ ·) (reflectFaces_avoiding
    ({0, 3} : Finset (Fin 4)) _ (by decide : ({0, 3} : Finset (Fin 4)).image Fin.rev = {0, 3}))

/-- The vertices of the mirrored box of the minimum. -/
def mirrorCornerVertices :
    ∀ i : Fin 2, Fin ((CobordismLow.Local.unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1) :=
  fun i ↦
  match i with
  | 0 => OrderEmbedding.ofStrictMono ![0, 2] (by decide)
  | 1 => Fin.castSuccOrderEmb

/-- The vertices of the mirrored lower row. -/
def mirrorLowerRowVertices :
    ∀ i : Fin 2, Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) ↪o Fin ((pairIndex i).len + 1) := fun i ↦
  match i with
  | 0 => OrderEmbedding.ofStrictMono ![0, 2, 3] (by decide)
  | 1 => Fin.castSuccOrderEmb

/-- The mirrored box is the box of the minimum reflected, so it avoids the long face. -/
theorem mirrorCorner_mem :
    embFace mirrorCornerVertices (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈
      reflectFaces 0 gridCellFaces := by
  have e : Values.reflectFace 0 (embFace mirrorCornerVertices (Function.Embedding.refl (Fin 1))
      (topFace 1 unitIndex)) = embFace CobordismLow.Local.cornerVertices
        (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    fin_cases i <;> decide
  exact (congrArg (· ∈ gridCellFaces) e).mpr corner_mem_gridCellFaces

/-- The mirrored row is the lower row reflected, so it is old. -/
theorem mirrorLowerRow_mem :
    embFace mirrorLowerRowVertices (Function.Embedding.refl (Fin 1)) (topFace 1 ![⦋2⦌, ⦋1⦌]) ∈
      reflectFaces 0 pairOld := by
  have e : Values.reflectFace 0 (embFace mirrorLowerRowVertices (Function.Embedding.refl (Fin 1))
      (topFace 1 ![⦋2⦌, ⦋1⦌])) = embFace lowerRowVertices
        (Function.Embedding.refl (Fin 1)) (topFace 1 ![⦋2⦌, ⦋1⦌]) := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    fin_cases i <;> decide
  exact (congrArg (· ∈ pairOld) e).mpr lowerRow_mem

/-- The mirrored faces away from the long face of the row are those away from the box, and the
box. -/
theorem mem_gridOld_or_le_mirrorCorner {G : Face 1 pairIndex}
    (hG : G ∈ reflectFaces 0 gridCellFaces) :
    G ∈ reflectFaces 0 gridOldFaces ∨ G ≤ embFace mirrorCornerVertices
      (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) :=
  reflectFaces_gridOldFaces ▸
    CobordismGeneral.Generation.mem_inf_avoiding_or_le (q := unitIndex)
      (v := mirrorCornerVertices) (s' := reflectFaces 0 gridCellFaces) (fun G hG hl ha hb ↦ by
      rw [reflectFaces_gridCellFaces] at hG
      have hm := reflectFaces_pairOld_le hG.1
      exact (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), {0, 2} ⊆ A →
          {0, 1} ⊆ B → ¬({1} ⊆ A ∧ {0, 1} ⊆ B) → ¬({2} ⊆ A ∧ {1, 2} ⊆ B) →
          ¬({0, 3} ⊆ A ∧ {0, 1} ⊆ B) → A ⊆ {0, 2} ∧ B ⊆ {0, 1})
        (G.1 0) (G.1 1) ha hb (fun h ↦ hm.1.1.1 ⟨hl, h⟩) (fun h ↦ hm.1.2 ⟨hl, h⟩)
        fun h ↦ hG.2 ⟨hl, h⟩) hG

/-- The mirrored old faces are those away from the long face of the row, and the row. -/
theorem mem_gridCell_or_le_mirrorLowerRow {G : Face 1 pairIndex}
    (hG : G ∈ reflectFaces 0 pairOld) :
    G ∈ reflectFaces 0 gridCellFaces ∨ G ≤ embFace mirrorLowerRowVertices
      (Function.Embedding.refl (Fin 1)) (topFace 1 ![⦋2⦌, ⦋1⦌]) :=
  reflectFaces_gridCellFaces ▸
    CobordismGeneral.Generation.mem_inf_avoiding_or_le (q := ![⦋2⦌, ⦋1⦌])
      (v := mirrorLowerRowVertices) (s' := reflectFaces 0 pairOld) (fun G hG hl ha hb ↦ by
        have hm := reflectFaces_pairOld_le hG
        exact (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), {0, 3} ⊆ A → {0, 1} ⊆ B →
            ¬({1} ⊆ A ∧ {0, 1} ⊆ B) → ¬({1} ⊆ A ∧ {0, 2} ⊆ B) → ¬({2} ⊆ A ∧ {1, 2} ⊆ B) →
            ¬({0, 3} ⊆ A ∧ {0, 2} ⊆ B) → A ⊆ {0, 2, 3} ∧ B ⊆ {0, 1})
          (G.1 0) (G.1 1) ha hb (fun h ↦ hm.1.1.1 ⟨hl, h⟩) (fun h ↦ hm.1.1.2 ⟨hl, h⟩)
          (fun h ↦ hm.1.2 ⟨hl, h⟩) fun h ↦ (SetLike.ext_iff.1 (reflectFaces_avoiding
            ({0, 3} : Finset (Fin 4)) _
            (by decide : ({0, 3} : Finset (Fin 4)).image Fin.rev = {0, 3})) G).1 hG.1.2 ⟨hl, h⟩) hG

variable {j} in
/-- The mirrored box of the minimum over the cube is attached along its boundary. -/
theorem cubeBox_mirrorCorner :
    embFace (q := cubeIndex (j + 2)) (cubeBox j mirrorCornerVertices)
        (Function.Embedding.refl (Fin 1)) (topFace 1 _) ∈ cubeGridMirrorCell j ∧
      (∀ G, embFace (q := cubeIndex (j + 2)) (cubeBox j mirrorCornerVertices)
        (Function.Embedding.refl (Fin 1)) G ∈ cubeGridMirrorOld j ↔
          G ∈ hullBoundary 1 (cubeIndex (j + 2))) ∧
      ∀ G ∈ cubeGridMirrorCell j, G ∈ cubeGridMirrorOld j ∨ G ≤ embFace (q := cubeIndex (j + 2))
        (cubeBox j mirrorCornerVertices) (Function.Embedding.refl (Fin 1)) (topFace 1 _) :=
  Values.cubeBox_attach ((reflectFaces_mono 0 inf_le_left).trans reflectFaces_pairOld_le)
    mirrorCorner_mem
    (reflectFaces_gridOldFaces ▸
      CobordismGeneral.Generation.pullFaces_inf_avoiding mirrorCorner_mem rfl rfl)
    fun _ ↦ mem_gridOld_or_le_mirrorCorner

/-- The faces of the mirrored row in those away from the box of the minimum. -/
abbrev mirrorLowerRowFaces : Faces (rowIndex j) :=
  pullFaces (prefixVertices j mirrorLowerRowVertices) (Function.Embedding.refl (Fin 1))
    (cubeGridMirrorOld j)

/-- These, away from the box. -/
def mirrorLowerRowToGrid :
    (shape (mirrorLowerRowFaces j)).toDiagram ⟶ (shape (cubeGridMirrorOld j)).toDiagram :=
  Local.Sub.lift
    ((shape (mirrorLowerRowFaces j)).ι ≫ Values.boxMap (prefixVertices j mirrorLowerRowVertices))
    (shape (cubeGridMirrorOld j)) fun {J _} g ↦
      (congrArg (· ∈ cubeGridMirrorOld j)
        (Values.labelledFace_boxMap (v := prefixVertices j mirrorLowerRowVertices) (J := J)
          g.1)).mpr g.2

/-- The mirrored row over the cube is old. -/
theorem cubeMirrorLowerRow_mem :
    embFace (prefixVertices j mirrorLowerRowVertices) (Function.Embedding.refl (Fin 1))
      (topFace 1 (rowIndex j)) ∈ cubeMirrorOld j :=
  CobordismGeneral.Generation.embFace_prefixVertices_mem _ _ reflectFaces_pairOld_le
    mirrorLowerRow_mem _

/-- **The mirrored old data are the faces away from the box of the minimum with the mirrored row
attached.** -/
theorem isPushout_cubeMirrorOld_row :
    IsPushout (mirrorLowerRowToGrid j) (shape (mirrorLowerRowFaces j)).ι
      (shapeMap (cubeGridMirrorOld_le j))
      (faceBox (prefixVertices j mirrorLowerRowVertices) (cubeMirrorLowerRow_mem j)) := by
  refine isPushout_faceBox_pull (cubeGridMirrorOld_le j) _ (cubeMirrorLowerRow_mem j)
    (CobordismGeneral.Generation.cubeWith_cover _ _ fun G hG ↦ ?_)
  rcases mem_gridCell_or_le_mirrorLowerRow hG with h | h
  · refine (mem_gridOld_or_le_mirrorCorner h).imp id fun h ↦ h.trans ⟨fun i ↦ ?_, le_rfl⟩
    fin_cases i <;> decide
  · exact Or.inr h

variable {j} {Z : Local.Diagram (j + 2)}

/-- **Mirrored old data from values away from the box of the minimum and values of the whole
row.** -/
theorem exists_mirrorOld_of_row (w : (mapSpace (shape (cubeGridMirrorOld j)).toDiagram Z) _⦋0⦌)
    (x : (mapSpace (mapSpace.corep (op (rowIndex j))) Z) _⦋0⦌)
    (hx : (mapSpace.precomp (shape (mirrorLowerRowFaces j)).ι Z).app _ x =
      (mapSpace.precomp (mirrorLowerRowToGrid j) Z).app _ w) :
    ∃ o : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌,
      (mapSpace.precomp (shapeMap (cubeGridMirrorOld_le j)) Z).app _ o = w ∧
      (mapSpace.precomp (faceBox (prefixVertices j mirrorLowerRowVertices)
        (cubeMirrorLowerRow_mem j)) Z).app _ o = x := by
  have sq := Canon.mapSpace.isPullback_precomp (isPushout_cubeMirrorOld_row j) Z
  let c : Δ[0] ⟶ mapSpace (shape (cubeMirrorOld j)).toDiagram Z :=
    sq.lift (SSet.const w) (SSet.const x) (by rw [SSet.const_comp, SSet.const_comp, hx])
  refine ⟨SSet.yonedaEquiv c, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, sq.lift_fst, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, sq.lift_snd, SSet.yonedaEquiv_const]

end TangleGeneral.DimensionOne
