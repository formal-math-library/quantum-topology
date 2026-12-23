import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOld
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutShape

/-!
# The lower row of the old data

The old data of a configuration over the cube are the faces away from the box of the minimum with
the lower row attached along its faces there.  So values away from the box and values of the row
which agree on these faces are old data.

## Main definitions

* `TangleGeneral.DimensionOne.cubeGridCell j`: the faces away from the long face of the lower row.
* `TangleGeneral.DimensionOne.lowerRowVertices`: the lower row.

## Main results

* `TangleGeneral.DimensionOne.isPushout_cubeOld_row`, `exists_old_of_row`: **old data from values
  away from the box and values of the whole row.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairIndex pairRegion pairOld pairCell unitIndex avoiding Face embFace
  topFace hullBoundary pullFaces cornerVertices)
open CobordismGeneral.Generation (prefixVertices cubeBox cubeIndex cubePairIndex cubeWith
  cubeWith_mono cubeOld)
open TangleGeneral.Values (Faces shape shapeMap faceBox faceBoxBoundary)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (j : ℕ)

/-- The old faces over the cube without the long face of the lower row. -/
abbrev cubeGridCell : Faces (cubePairIndex j) :=
  cubeWith j pairRegion gridCellFaces

/-- They contain those away from the box. -/
theorem cubeGridOld_le_cell : cubeGridOld j ≤ cubeGridCell j :=
  cubeWith_mono j inf_le_left

/-- They are old data. -/
theorem cubeGridCell_le : cubeGridCell j ≤ cubeOld j :=
  cubeWith_mono j inf_le_left

/-- The old faces are in the configuration. -/
theorem pairOld_le_region : pairOld ≤ pairRegion :=
  CobordismLow.Local.pairOld_le.trans CobordismLow.Local.pairCell_le

/-- The box of the minimum is away from the long face of its row. -/
theorem corner_mem_gridCellFaces :
    embFace cornerVertices (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈
      gridCellFaces := by
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> first
    | exact CobordismLow.Local.embFace_mem_avoiding_one _ _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) fun y ↦
          (by decide : ∀ y : Fin 2, (![0, 1] : Fin 2 → Fin 3) y ≠ 2) y
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _) fun y ↦
          (by decide : ∀ y : Fin 2, (![1, 3] : Fin 2 → Fin 4) y ≠ 2) y
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_insert_self _ _) fun y ↦
          (by decide : ∀ y : Fin 2, (![1, 3] : Fin 2 → Fin 4) y ≠ 0) y

/-- The faces away from the long face of the row are those away from the box, and the box. -/
theorem mem_gridOld_or_le_corner {G : Face 1 pairIndex} (hG : G ∈ gridCellFaces) :
    G ∈ gridOldFaces ∨
      G ≤ embFace cornerVertices (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) :=
  CobordismGeneral.Generation.mem_inf_avoiding_or_le (q := unitIndex)
    (v := cornerVertices) (s' := gridCellFaces) (fun G hG hl ha hb ↦
    (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), {1, 3} ⊆ A → {0, 1} ⊆ B →
        ¬({2} ⊆ A ∧ {0, 1} ⊆ B) → ¬({1} ⊆ A ∧ {1, 2} ⊆ B) →
        ¬({0, 3} ⊆ A ∧ {0, 1} ⊆ B) → A ⊆ {1, 3} ∧ B ⊆ {0, 1})
      (G.1 0) (G.1 1) ha hb (fun h ↦ hG.1.1.1.1.1.1.1 ⟨hl, h⟩)
      (fun h ↦ hG.1.1.1.1.1.2 ⟨hl, h⟩) fun h ↦ hG.2 ⟨hl, h⟩) hG

variable {j} in
/-- The box of the minimum over the cube is attached along its boundary. -/
theorem cubeBox_corner :
    embFace (q := cubeIndex (j + 2)) (cubeBox j cornerVertices)
        (Function.Embedding.refl (Fin 1)) (topFace 1 _) ∈ cubeGridCell j ∧
      (∀ G, embFace (q := cubeIndex (j + 2)) (cubeBox j cornerVertices)
        (Function.Embedding.refl (Fin 1)) G ∈ cubeGridOld j ↔
          G ∈ hullBoundary 1 (cubeIndex (j + 2))) ∧
      ∀ G ∈ cubeGridCell j, G ∈ cubeGridOld j ∨ G ≤ embFace (q := cubeIndex (j + 2))
        (cubeBox j cornerVertices) (Function.Embedding.refl (Fin 1)) (topFace 1 _) :=
  Values.cubeBox_attach (inf_le_left.trans pairOld_le_region) corner_mem_gridCellFaces
    (CobordismGeneral.Generation.pullFaces_inf_avoiding corner_mem_gridCellFaces rfl rfl)
    fun _ ↦ mem_gridOld_or_le_corner

/-- The vertices of the lower row. -/
def lowerRowVertices :
    ∀ i : Fin 2, Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) ↪o Fin ((pairIndex i).len + 1) := fun i ↦
  match i with
  | 0 => OrderEmbedding.ofStrictMono ![0, 1, 3] (by decide)
  | 1 => Fin.castSuccOrderEmb

/-- The lower row is old. -/
theorem lowerRow_mem :
    embFace lowerRowVertices (Function.Embedding.refl (Fin 1)) (topFace 1 ![⦋2⦌, ⦋1⦌]) ∈
      pairOld := by
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> first
    | exact CobordismLow.Local.embFace_mem_avoiding_one _ _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) fun y ↦
          (by decide : ∀ y : Fin 2, (Fin.castSucc y : Fin 3) ≠ 2) y
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _) fun y ↦
          (by decide : ∀ y : Fin 3, (![0, 1, 3] : Fin 3 → Fin 4) y ≠ 2) y

/-- The old faces are those away from the long face of the lower row, and the row. -/
theorem mem_gridCell_or_le_lowerRow {G : Face 1 pairIndex} (hG : G ∈ pairOld) :
    G ∈ gridCellFaces ∨
      G ≤ embFace lowerRowVertices (Function.Embedding.refl (Fin 1)) (topFace 1 ![⦋2⦌, ⦋1⦌]) :=
  CobordismGeneral.Generation.mem_inf_avoiding_or_le (q := ![⦋2⦌, ⦋1⦌])
    (v := lowerRowVertices) (s' := pairOld) (fun G hG hl ha hb ↦
    (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), {0, 3} ⊆ A → {0, 1} ⊆ B →
        ¬({2} ⊆ A ∧ {0, 1} ⊆ B) → ¬({0, 3} ⊆ A ∧ {0, 2} ⊆ B) →
        A ⊆ {0, 1, 3} ∧ B ⊆ {0, 1})
      (G.1 0) (G.1 1) ha hb (fun h ↦ hG.1.1.1.1.1.1 ⟨hl, h⟩) fun h ↦ hG.1.2 ⟨hl, h⟩) hG

/-- A box attached to a set of faces along its faces in the set. -/
theorem isPushout_faceBox_pull {N : ℕ} {K q : Fin N → SimplexCategory} {s t : Faces K}
    (hle : s ≤ t) (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1))
    (h : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 q) ∈ t)
    (hcover : ∀ G ∈ t, G ∈ s ∨ G ≤ embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 q)) :
    IsPushout (Local.Sub.lift ((shape (pullFaces v (Function.Embedding.refl (Fin 1)) s)).ι ≫
        Values.boxMap v) (shape s) fun {J _} g ↦
          (congrArg (· ∈ s) (Values.labelledFace_boxMap (v := v) (J := J) g.1)).mpr g.2)
      (shape (pullFaces v (Function.Embedding.refl (Fin 1)) s)).ι (shapeMap hle) (faceBox v h) := by
  have hpre : Local.Sub.preimage (Values.boxMap v) (shape s) =
      shape (pullFaces v (Function.Embedding.refl (Fin 1)) s) :=
    Local.Sub.ext fun {J _} g ↦
      iff_of_eq (congrArg (· ∈ s) (Values.labelledFace_boxMap (v := v) (J := J) g))
  have sq := Local.Sub.isPushout_attach (Values.boxMap v) (Values.shape_mono hle)
    (fun {J _} g ↦ (congrArg (· ∈ t) (Values.labelledFace_boxMap (v := v) (J := J) g)).mpr
      (t.lower (CobordismLow.Local.embFace_mono _ _ (CobordismLow.Local.le_topFace _)) h))
    (fun {J l} f hf ↦ (hcover _ hf).imp id fun h ↦ Values.exists_boxMap_eq f h)
    (fun _ _ _ _ e ↦ Values.boxMap_injective e)
  have key : ∀ (U : Local.Sub (mapSpace.corep (op q)))
      (_ : U = shape (pullFaces v (Function.Embedding.refl (Fin 1)) s))
      (w : U.toDiagram ⟶ (shape s).toDiagram), w ≫ (shape s).ι = U.ι ≫ Values.boxMap v →
      IsPushout w U.ι (shapeMap hle) (faceBox v h) →
      IsPushout (Local.Sub.lift ((shape (pullFaces v (Function.Embedding.refl (Fin 1)) s)).ι ≫
          Values.boxMap v) (shape s) fun {J _} g ↦
            (congrArg (· ∈ s) (Values.labelledFace_boxMap (v := v) (J := J) g.1)).mpr g.2)
        (shape (pullFaces v (Function.Embedding.refl (Fin 1)) s)).ι (shapeMap hle)
        (faceBox v h) := by
    rintro U rfl w hw hsq
    exact Eq.mp (congrArg (fun w ↦ IsPushout w _ (shapeMap hle) (faceBox v h))
      ((cancel_mono (shape s).ι).1 (hw.trans (Local.Sub.lift_ι _ _ _).symm))) hsq
  exact key _ hpre _ (Local.Sub.lift_ι _ _ _) sq

/-- The faces of the lower row in those away from the box of the minimum. -/
abbrev lowerRowFaces : Faces (rowIndex j) :=
  pullFaces (prefixVertices j lowerRowVertices) (Function.Embedding.refl (Fin 1)) (cubeGridOld j)

/-- These, away from the box. -/
def lowerRowToGrid : (shape (lowerRowFaces j)).toDiagram ⟶ (shape (cubeGridOld j)).toDiagram :=
  Local.Sub.lift ((shape (lowerRowFaces j)).ι ≫ Values.boxMap (prefixVertices j lowerRowVertices))
    (shape (cubeGridOld j)) fun {J _} g ↦
      (congrArg (· ∈ cubeGridOld j)
        (Values.labelledFace_boxMap (v := prefixVertices j lowerRowVertices) (J := J) g.1)).mpr g.2

/-- The lower row over the cube is old. -/
theorem cubeLowerRow_mem :
    embFace (prefixVertices j lowerRowVertices) (Function.Embedding.refl (Fin 1))
      (topFace 1 (rowIndex j)) ∈ cubeOld j :=
  CobordismGeneral.Generation.embFace_prefixVertices_mem _ _ pairOld_le_region lowerRow_mem _

/-- **The old data are the faces away from the box of the minimum with the lower row attached.** -/
theorem isPushout_cubeOld_row :
    IsPushout (lowerRowToGrid j) (shape (lowerRowFaces j)).ι (shapeMap (cubeGridOld_le j))
      (faceBox (prefixVertices j lowerRowVertices) (cubeLowerRow_mem j)) := by
  refine isPushout_faceBox_pull (cubeGridOld_le j) _ (cubeLowerRow_mem j)
    (CobordismGeneral.Generation.cubeWith_cover _ _ fun G hG ↦ ?_)
  rcases mem_gridCell_or_le_lowerRow hG with h | h
  · refine (mem_gridOld_or_le_corner h).imp id fun h ↦ h.trans ⟨fun i ↦ ?_, le_rfl⟩
    fin_cases i <;> decide
  · exact Or.inr h

variable {j} {Z : Local.Diagram (j + 2)}

/-- **Old data from values away from the box of the minimum and values of the whole row.** -/
theorem exists_old_of_row (w : (mapSpace (shape (cubeGridOld j)).toDiagram Z) _⦋0⦌)
    (x : (mapSpace (mapSpace.corep (op (rowIndex j))) Z) _⦋0⦌)
    (hx : (mapSpace.precomp (shape (lowerRowFaces j)).ι Z).app _ x =
      (mapSpace.precomp (lowerRowToGrid j) Z).app _ w) :
    ∃ o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌,
      (mapSpace.precomp (shapeMap (cubeGridOld_le j)) Z).app _ o = w ∧
      (mapSpace.precomp (faceBox (prefixVertices j lowerRowVertices) (cubeLowerRow_mem j))
        Z).app _ o = x := by
  have sq := Canon.mapSpace.isPullback_precomp (isPushout_cubeOld_row j) Z
  let c : Δ[0] ⟶ mapSpace (shape (cubeOld j)).toDiagram Z :=
    sq.lift (SSet.const w) (SSet.const x) (by rw [SSet.const_comp, SSet.const_comp, hx])
  refine ⟨SSet.yonedaEquiv c, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, sq.lift_fst, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, sq.lift_snd, SSet.yonedaEquiv_const]

end TangleGeneral.DimensionOne
