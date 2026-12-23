import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedCornerGrid
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedMirrorOldRow
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutBridge
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MirrorShape
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OverlapEnds
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.RowSelections
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapeBoundary

/-!
# The long faces of the rows of a configuration

The cell with two intervals of the last time is the face of a configuration of either chirality
over the two outer cuts of the axis.  Its halves are the long faces of the two rows, and with
doubled time it is the long box.  The faces of these long faces which miss an end are old and away
from the box of the minimum.

## Main definitions

* `TangleGeneral.DimensionOne.longToRegion j`, `longToMirrorRegion j`: the long cell in the
  configurations.

## Main results

* `TangleGeneral.DimensionOne.halfFace_longToRegion`, `halfFace_longToMirrorRegion`: **its halves
  are the long faces of the rows.**
* `TangleGeneral.DimensionOne.doubleTime_longToRegion`: with doubled time it is the long box.
* `TangleGeneral.DimensionOne.rowOld_eq_pullFaces_cubeGridOld`,
  `mirrorRowOld_eq_pullFaces_cubeGridMirrorOld`: in the upper rows all old data are away from the
  box of the minimum.
* `TangleGeneral.DimensionOne.longInRow_mem_rowOld`, `longInRow_mem_lowerRowFaces` and their
  mirrors: the boundaries of the long faces of the rows.
* `TangleGeneral.DimensionOne.cutLongFace_cutToRow_mem`: **outside the interiors of the halves a
  long face lies in every part with its boundary.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairIndex pairRegion pairOld avoiding unitIndex Face embFace topFace
  hullBoundary pullFaces rowVertices triangleVertices)
open CobordismGeneral.Generation (prefixIndex prefixVertices cubeBox cubeIndex cubePairIndex
  cubeFaces cubeWith lastFace cubeRegion cubeLong_le cubeEnds)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Values (Faces shape shapeMap faceBox boxMap reflectFaces)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The values of an inert map with a cube in front. -/
theorem val_prefixVertices {p q : Fin 2 → SimplexCategory}
    (v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((p i).len + 1)) {f : Fin 2 → ℕ → ℕ}
    (hf : ∀ e x, (v e x : ℕ) = f e x) (j : ℕ) (i : Fin (j + 2))
    (x : Fin ((prefixIndex j q i).len + 1)) :
    (prefixVertices j v i x : ℕ) =
      if (i : ℕ) < j then (x : ℕ) else if (i : ℕ) = j then f 0 x else f 1 x := by
  have hi := i.isLt
  split_ifs with h h'
  · exact val_prefixVertices_of_lt j v i h x
  · obtain ⟨y, hy, e⟩ := val_prefixVertices_last j v i 0 h' x
    rw [e, hf, hy]
  · obtain ⟨y, hy, e⟩ := val_prefixVertices_last j v i 1 (by simp; omega) x
    rw [e, hf, hy]

/-- The values of a cube times a box, in every direction. -/
theorem val_cubeBox_cases {p : Fin 2 → SimplexCategory}
    (v : ∀ i, Fin 2 ↪o Fin ((p i).len + 1)) {f : Fin 2 → ℕ → ℕ}
    (hf : ∀ e x, (v e x : ℕ) = f e x) (j : ℕ) (i : Fin (j + 2)) (x : Fin 2) :
    (cubeBox j v i x : ℕ) =
      if (i : ℕ) < j then (x : ℕ) else if (i : ℕ) = j then f 0 x else f 1 x := by
  have hi := i.isLt
  split_ifs with h h'
  · exact val_cubeBox_far j v i h x
  · rw [val_cubeBox j v i 0 h' x, hf]
  · rw [val_cubeBox j v i 1 (by simp; omega) x, hf]

variable (j : ℕ)

/-- The axis and the last time among the directions. -/
theorem direction_cases (i : Fin (j + 1 + 1)) :
    (i : ℕ) < j ∨ i = (cutAxis j).castSucc ∨ i = Fin.last (j + 1) := by
  have := i.isLt
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext (by change (i : ℕ) = j + 1; omega)))

/-! ### The long cell in the configurations -/

/-- The index of the long cell is that of the triangle over the long box. -/
theorem longCell_eq_prefixIndex : longCell (j + 1) = prefixIndex j ![⦋1⦌, ⦋2⦌] := by
  refine funext fun i ↦ SimplexCategory.ext ?_
  rw [len_prefixIndex]
  rcases direction_cases j i with h | rfl | rfl
  · have hi : i ≠ Fin.last (j + 1) := fun e ↦ by subst e; simp at h
    rw [if_pos h, longCell, Function.update_of_ne hi, cellIndex, if_pos i.isLt,
      SimplexCategory.len_mk]
  · rw [len_longCell_castSucc, if_neg (by simp), if_pos (by simp)]
    rfl
  · rw [len_longCell_last, if_neg (by simp), if_neg (by simp)]
    rfl

/-- The triangle over the long box is in the configuration. -/
theorem triangleVertices_mem (G : Face 1 ![⦋1⦌, ⦋2⦌]) :
    embFace triangleVertices (Function.Embedding.refl (Fin 1)) G ∈ pairRegion := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> first
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
        fun y ↦ (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 1) y
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
        fun y ↦ (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 2) y

/-- The triangle over the long box is in the mirrored configuration. -/
theorem triangleVertices_mem_mirror (G : Face 1 ![⦋1⦌, ⦋2⦌]) :
    embFace triangleVertices (Function.Embedding.refl (Fin 1)) G ∈ mirrorRegion := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> first
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
        fun y ↦ (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 1) y
    | exact CobordismLow.Local.embFace_mem_avoiding_zero _ _ (Finset.mem_singleton_self _)
        fun y ↦ (by decide : ∀ y : Fin 2, (![0, 3] : Fin 2 → Fin 4) y ≠ 2) y

/-- The long cell as the triangle over the cube. -/
def longToTriangle :
    representable.{0} (longCell (j + 1)) ⟶
      mapSpace.corep (op (prefixIndex j ![⦋1⦌, ⦋2⦌])) where
  app _ := { app := fun _ ↦ ↾fun g ↦ (g.down ≫ eqToHom (longCell_eq_prefixIndex j)).op
             naturality := fun _ _ _ ↦ rfl }
  naturality K K' a := by
    ext M g
    exact Quiver.Hom.unop_inj (Category.assoc _ _ _)

/-- **The long cell in the configuration.** -/
def longToRegion : representable.{0} (longCell (j + 1)) ⟶ (shape (cubeRegion j)).toDiagram :=
  longToTriangle j ≫ faceBox (prefixVertices j triangleVertices)
    ((congrArg (· ∈ pairRegion) (CobordismGeneral.Generation.lastFace_embFace _ _ j _)).mpr
      (triangleVertices_mem _))

/-- **The long cell in the mirrored configuration.** -/
def longToMirrorRegion :
    representable.{0} (longCell (j + 1)) ⟶ (shape (cubeFaces j mirrorRegion)).toDiagram :=
  longToTriangle j ≫ faceBox (prefixVertices j triangleVertices)
    ((congrArg (· ∈ mirrorRegion) (CobordismGeneral.Generation.lastFace_embFace _ _ j _)).mpr
      (triangleVertices_mem_mirror _))

/-! ### Its halves -/

/-- **A half of the long cell is the long face of a row** whose outer cuts are those of the axis
and whose times are those of the half. -/
theorem halfFace_longTriangle
    {rv : ∀ i, Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) ↪o Fin ((pairIndex i).len + 1)}
    {f : ℕ → ℕ} {b : Bool} (h₀ : ∀ x, (rv 0 x : ℕ) = f x) (hf₀ : f 0 = 0) (hf₂ : f 2 = 3)
    (h₁ : ∀ x, (rv 1 x : ℕ) = (x : ℕ) + if b then 0 else 1) :
    halfFace (j + 1) b ≫ longToTriangle j ≫ boxMap (prefixVertices j triangleVertices) =
      cutLongFace j ≫ cutToRow j ≫ boxMap (prefixVertices j rv) := by
  refine diagram_hom_ext fun K M g ↦ Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_)))
  refine (val_prefixVertices triangleVertices (f := ![fun x ↦ 3 * x, fun x ↦ x]) (fun e y ↦ by
      fin_cases e <;> fin_cases y <;> rfl) j i _).trans
    (Eq.trans ?_ (val_prefixVertices rv
      (f := ![f, fun x ↦ x + if b then 0 else 1]) (fun e y ↦ by
        fin_cases e
        exacts [h₀ y, h₁ y]) j i _).symm)
  have e₁ := val_eqToHom_rowIndex j (longCell_eq_prefixIndex j) i
    ((g.down ≫ halfSelection (j + 1) b) i |>.toOrderHom x)
  have e₂ := val_eqToHom_rowIndex j (rowIndex_eq_cutCell j).symm i
    ((g.down ≫ cutLong j) i |>.toOrderHom x)
  change (if _ then _ else if _ then _ else _) = if _ then _ else if _ then _ else _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (congrArg (fun n ↦ if (i : ℕ) < j then n else if (i : ℕ) = j then 3 * n else n) e₁).trans
    (Eq.trans ?_ (congrArg (fun n ↦ if (i : ℕ) < j then n else if (i : ℕ) = j then f n else
      n + if b then 0 else 1) e₂).symm)
  change (if _ then ((g.down i).toOrderHom x : ℕ) + halfShift (j + 1) b i else
      if _ then 3 * (((g.down i).toOrderHom x : ℕ) + halfShift (j + 1) b i) else
        ((g.down i).toOrderHom x : ℕ) + halfShift (j + 1) b i) =
    if _ then ((g.down i).toOrderHom x : ℕ) * axisFactor j i else
      if _ then f (((g.down i).toOrderHom x : ℕ) * axisFactor j i) else
        ((g.down i).toOrderHom x : ℕ) * axisFactor j i + if b then 0 else 1
  have hlt := ((g.down i).toOrderHom x).isLt
  have hc : (cellIndex (j + 1 + 1) (j + 1 + 1) i).len = 1 := by simp [cellIndex, i.isLt]
  change ((g.down i).toOrderHom x : ℕ) < (cellIndex (j + 1 + 1) (j + 1 + 1) i).len + 1 at hlt
  generalize ((g.down i).toOrderHom x : ℕ) = n at hlt
  rw [hc] at hlt
  rcases direction_cases j i with h | rfl | rfl
  · have hi : i ≠ (cutAxis j).castSucc := fun e ↦ by subst e; simp at h
    have hl : i ≠ Fin.last (j + 1) := fun e ↦ by subst e; simp at h
    simp [if_pos h, axisFactor, hi, halfShift, hl]
  · have hl : (cutAxis j).castSucc ≠ Fin.last (j + 1) := (Fin.castSucc_lt_last _).ne
    simp [axisFactor, halfShift, hl]
    interval_cases n <;> simp [hf₀, hf₂]
  · have hi : Fin.last (j + 1) ≠ (cutAxis j).castSucc := (Fin.castSucc_lt_last _).ne'
    cases b <;> simp [axisFactor, halfShift, hi]

/-- **The upper half is the long face of the upper row.** -/
theorem halfFace_longToRegion :
    halfFace (j + 1) false ≫ longToRegion j =
      cutLongFace j ≫ cutToRow j ≫ rowToRegion j :=
  (cancel_mono (shape (cubeRegion j)).ι).1 (halfFace_longTriangle j (rv := rowVertices)
    (f := fun x ↦ if x = 0 then 0 else x + 1) (b := false)
    (fun x ↦ by fin_cases x <;> rfl) rfl rfl fun x ↦ by fin_cases x <;> rfl)

/-- **The lower half is the long face of the lower row.** -/
theorem halfFace_longToRegion_lower :
    halfFace (j + 1) true ≫ longToRegion j ≫ (shape (cubeRegion j)).ι =
      cutLongFace j ≫ cutToRow j ≫ boxMap (prefixVertices j lowerRowVertices) :=
  halfFace_longTriangle j (rv := lowerRowVertices)
    (f := fun x ↦ if x = 2 then 3 else x) (b := true)
    (fun x ↦ by fin_cases x <;> rfl) rfl rfl fun x ↦ by fin_cases x <;> rfl

/-- **The upper half is the long face of the mirrored upper row.** -/
theorem halfFace_longToMirrorRegion :
    halfFace (j + 1) false ≫ longToMirrorRegion j =
      cutLongFace j ≫ cutToRow j ≫ mirrorRowToRegion j :=
  (cancel_mono (shape (cubeFaces j mirrorRegion)).ι).1
    (halfFace_longTriangle j (rv := mirrorRowVertices)
      (f := fun x ↦ if x = 2 then 3 else x) (b := false)
      (fun x ↦ by fin_cases x <;> rfl) rfl rfl fun x ↦ by fin_cases x <;> rfl)

/-- **The lower half is the long face of the mirrored lower row.** -/
theorem halfFace_longToMirrorRegion_lower :
    halfFace (j + 1) true ≫ longToMirrorRegion j ≫ (shape (cubeFaces j mirrorRegion)).ι =
      cutLongFace j ≫ cutToRow j ≫ boxMap (prefixVertices j mirrorLowerRowVertices) :=
  halfFace_longTriangle j (rv := mirrorLowerRowVertices)
    (f := fun x ↦ if x = 0 then 0 else x + 1) (b := true)
    (fun x ↦ by fin_cases x <;> rfl) rfl rfl fun x ↦ by fin_cases x <;> rfl

/-- The long cell with doubled time is the long box. -/
theorem doubleTime_longTriangle :
    Functor.whiskerRight (Functor.whiskerRight (yoneda.map (doubleTime (j + 1)))
        uliftFunctor.{0, 0}) (SimplicialObject.const (Type 0)) ≫ longToTriangle j ≫
          boxMap (prefixVertices j triangleVertices) =
      cellCornerMap (Generation.cellIndex_eq_cubeIndex j) ≫
        boxMap (q := cubeIndex (j + 2)) (cubeBox j CobordismLow.Local.longVertices) := by
  refine diagram_hom_ext fun K M g ↦ Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_)))
  have h := congrArg (fun f ↦ ((((boxMap (q := cubeIndex (j + 2))
    (cubeBox j CobordismLow.Local.longVertices)).app K).app M f).unop i).toOrderHom x |>.val)
      (cellCornerMap_app (Generation.cellIndex_eq_cubeIndex j) g)
  refine (val_prefixVertices triangleVertices (f := ![fun x ↦ 3 * x, fun x ↦ x]) (fun e y ↦ by
      fin_cases e <;> fin_cases y <;> rfl) j i _).trans (Eq.trans ?_ h.symm)
  refine Eq.trans ?_ (val_cubeBox_cases CobordismLow.Local.longVertices
    (f := ![fun x ↦ 3 * x, fun x ↦ 2 * x]) (fun e y ↦ by
      fin_cases e <;> fin_cases y <;> rfl) j i _).symm
  have e₁ := val_eqToHom_rowIndex j (longCell_eq_prefixIndex j) i
    ((g.down ≫ doubleTime (j + 1)) i |>.toOrderHom x)
  have e₂ := val_eqToHom_rowIndex j (Generation.cellIndex_eq_cubeIndex j) i
    ((g.down i).toOrderHom x)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (congrArg (fun n ↦ if (i : ℕ) < j then n else if (i : ℕ) = j then 3 * n else n) e₁).trans
    (Eq.trans ?_ (congrArg (fun n ↦ if (i : ℕ) < j then n else if (i : ℕ) = j then 3 * n else
      2 * n) e₂).symm)
  change (if _ then ((g.down i).toOrderHom x : ℕ) * timeFactor (j + 1) i else
      if _ then 3 * (((g.down i).toOrderHom x : ℕ) * timeFactor (j + 1) i) else
        ((g.down i).toOrderHom x : ℕ) * timeFactor (j + 1) i) = _
  rcases direction_cases j i with h | rfl | rfl
  · have hl : i ≠ Fin.last (j + 1) := fun e ↦ by subst e; simp at h
    simp [if_pos h, timeFactor, hl]
  · simp [timeFactor, (Fin.castSucc_lt_last (cutAxis j)).ne]
  · simp [timeFactor, mul_comm]

/-- **With doubled time the long cell is the long box of the configuration.** -/
theorem doubleTime_longToRegion :
    Functor.whiskerRight (Functor.whiskerRight (yoneda.map (doubleTime (j + 1)))
        uliftFunctor.{0, 0}) (SimplicialObject.const (Type 0)) ≫ longToRegion j =
      cellCornerMap (Generation.cellIndex_eq_cubeIndex j) ≫
        faceBox (q := cubeIndex (j + 2)) (cubeBox j CobordismLow.Local.longVertices)
          Values.cubeBox_long.1 ≫ shapeMap (cubeLong_le j) :=
  (cancel_mono (shape (cubeRegion j)).ι).1 (doubleTime_longTriangle j)

/-! ### The faces of the long faces -/

/-- The long face of a row. -/
def longInRow : ∀ i : Fin 2, Fin 2 ↪o Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) :=
  Fin.cases (OrderEmbedding.ofStrictMono ![0, 2] (by decide)) fun i ↦
    Fin.cases (OrderIso.refl (Fin 2)).toOrderEmbedding (fun i ↦ Fin.elim0 i) i

/-- **The long face of a row is the cell as its long edge.** -/
theorem cutLongFace_cutToRow :
    cutLongFace j ≫ cutToRow j = cellCornerMap (Generation.cellIndex_eq_cubeIndex j) ≫
      boxMap (q := cubeIndex (j + 2)) (cubeBox j longInRow) := by
  refine diagram_hom_ext fun K M g ↦ Quiver.Hom.unop_inj (funext fun i ↦
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_)))
  have h := congrArg (fun f ↦ ((((boxMap (q := cubeIndex (j + 2))
    (cubeBox j longInRow)).app K).app M f).unop i).toOrderHom x |>.val)
      (cellCornerMap_app (Generation.cellIndex_eq_cubeIndex j) g)
  refine (val_eqToHom_rowIndex j (rowIndex_eq_cutCell j).symm i
    ((g.down ≫ cutLong j) i |>.toOrderHom x)).trans (Eq.trans ?_ h.symm)
  refine Eq.trans ?_ (val_cubeBox_cases longInRow (f := ![fun x ↦ 2 * x, fun x ↦ x]) (fun e y ↦ by
    fin_cases e <;> fin_cases y <;> rfl) j i _).symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Eq.trans ?_ (congrArg (fun n ↦ if (i : ℕ) < j then n else if (i : ℕ) = j then 2 * n else
    n) (val_eqToHom_rowIndex j (Generation.cellIndex_eq_cubeIndex j) i
      ((g.down i).toOrderHom x))).symm
  change ((g.down i).toOrderHom x : ℕ) * axisFactor j i = _
  rcases direction_cases j i with h | rfl | rfl
  · have hi : i ≠ (cutAxis j).castSucc := fun e ↦ by subst e; simp at h
    simp [if_pos h, axisFactor, hi]
  · simp [axisFactor, mul_comm]
  · simp [axisFactor, (Fin.castSucc_lt_last (cutAxis j)).ne']

/-- The long face of a row in its faces, over the cube. -/
theorem longInRow_mem_cubeWith
    {rv : ∀ i, Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) ↪o Fin ((pairIndex i).len + 1)}
    {t s : Faces pairIndex}
    (ht : ∀ G, embFace rv (Function.Embedding.refl (Fin 1)) G ∈ t)
    (hs : ∀ G ∈ hullBoundary 1 unitIndex, embFace rv (Function.Embedding.refl (Fin 1))
      (embFace longInRow (Function.Embedding.refl (Fin 1)) G) ∈ s)
    {G : Face 1 (cubeIndex (j + 2))} (hG : G ∈ hullBoundary 1 (cubeIndex (j + 2))) :
    embFace (prefixVertices j rv) (Function.Embedding.refl (Fin 1))
      (embFace (q := cubeIndex (j + 2)) (cubeBox j longInRow) (Function.Embedding.refl (Fin 1))
        G) ∈ cubeWith j t s := by
  have key : ∀ (k : Fin (j + 2) → SimplexCategory) (_ : prefixIndex j unitIndex = k)
      (u : ∀ i, Fin ((k i).len + 1) ↪o Fin ((rowIndex j i).len + 1))
      (_ : ∀ i, HEq (u i) (prefixVertices j (q := unitIndex) longInRow i))
      (G : Face 1 k), G ∈ hullBoundary 1 k →
      embFace (prefixVertices j rv) (Function.Embedding.refl (Fin 1))
        (embFace u (Function.Embedding.refl (Fin 1)) G) ∈ cubeWith j t s := by
    rintro k rfl u hu G hG
    obtain rfl : u = prefixVertices j longInRow := funext fun i ↦ eq_of_heq (hu i)
    rw [CobordismGeneral.Generation.mem_cubeWith, CobordismGeneral.Generation.lastFace_embFace,
      CobordismGeneral.Generation.lastFace_embFace,
      CobordismGeneral.Generation.embFace_mem_cubeEnds,
      CobordismGeneral.Generation.embFace_mem_cubeEnds]
    exact ⟨ht _, (CobordismGeneral.Generation.mem_hullBoundary_prefixIndex.1 hG).imp_left (hs _)⟩
  exact key _ (CobordismGeneral.Generation.prefixIndex_const j) (cubeBox j longInRow)
    (CobordismGeneral.Generation.cubeBox_heq j longInRow) G hG

/-- A face over the outer cuts which is not a whole interval of the last time there is away from
the box of the minimum. -/
theorem mem_gridOldFaces {F : Face 1 pairIndex} (ha : F.1 0 ⊆ ({0, 3} : Finset (Fin 4)))
    (h : ¬(0 ∈ F.2 ∧ ({0, 3} : Finset (Fin 4)) ⊆ F.1 0 ∧ 2 ≤ (F.1 1).card)) :
    F ∈ gridOldFaces := by
  have key : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), A ⊆ {0, 3} →
      ¬({0, 3} ⊆ A ∧ 2 ≤ B.card) →
      ∀ s ∈ ([({2}, {0, 1}), ({2}, {0, 2}), ({1}, {1, 2}), ({1}, {0, 2}), ({0, 3}, {1, 2}),
        ({0, 3}, {0, 2}), ({0, 2}, {1, 2}), ({0, 3}, {0, 1}), ({1, 3}, {0, 1})] :
        List (Finset (Fin 4) × Finset (Fin 3))), ¬(s.1 ⊆ A ∧ s.2 ⊆ B) := by
    decide +kernel
  have h' := fun hl ↦ key (F.1 0) (F.1 1) ha fun e ↦ h ⟨hl, e⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro hF <;>
    refine h' hF.1 (_, _) ?_ hF.2 <;> simp

/-- The same in the mirrored configuration. -/
theorem mem_reflectFaces_gridOldFaces {F : Face 1 pairIndex}
    (ha : F.1 0 ⊆ ({0, 3} : Finset (Fin 4)))
    (h : ¬(0 ∈ F.2 ∧ ({0, 3} : Finset (Fin 4)) ⊆ F.1 0 ∧ 2 ≤ (F.1 1).card)) :
    F ∈ reflectFaces 0 gridOldFaces := by
  have key : ∀ A : Finset (Fin 4), A ⊆ {0, 3} →
      A.image Fin.rev ⊆ {0, 3} ∧ ({0, 3} ⊆ A.image Fin.rev → {0, 3} ⊆ A) := by
    decide
  have e₀ : (Values.reflectFace 0 F).1 0 = (F.1 0).image Fin.rev :=
    Function.update_self (0 : Fin 2) _ F.1
  have e₁ : (Values.reflectFace 0 F).1 1 = F.1 1 :=
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) ((F.1 0).image Fin.rev) F.1
  refine (Values.mem_reflectFaces 0).2 (mem_gridOldFaces ?_ ?_)
  · rw [e₀]
    exact (key _ ha).1
  · rw [e₀, e₁]
    exact fun e ↦ h ⟨e.1, (key _ ha).2 e.2.1, e.2.2⟩

/-- The boundary of a box over the outer cuts, in a set of faces which holds such faces. -/
theorem longInRow_mem_outer
    {rv : ∀ i, Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) ↪o Fin ((pairIndex i).len + 1)} {s : Faces pairIndex}
    (hs : ∀ F : Face 1 pairIndex, F.1 0 ⊆ ({0, 3} : Finset (Fin 4)) →
      ¬(0 ∈ F.2 ∧ ({0, 3} : Finset (Fin 4)) ⊆ F.1 0 ∧ 2 ≤ (F.1 1).card) → F ∈ s)
    (h₀ : (Finset.univ.map (longInRow 0).toEmbedding).map (rv 0).toEmbedding =
      ({0, 3} : Finset (Fin 4)))
    {G : Face 1 unitIndex} (hG : G ∈ hullBoundary 1 unitIndex) :
    embFace rv (Function.Embedding.refl (Fin 1))
      (embFace longInRow (Function.Embedding.refl (Fin 1)) G) ∈ s := by
  have hm := fun i : Fin 2 ↦ Finset.map_subset_map (f := (rv i).toEmbedding) |>.2
    (Finset.map_subset_map (f := (longInRow i).toEmbedding) |>.2 (Finset.subset_univ (G.1 i)))
  refine hs _ ((hm 0).trans h₀.subset) fun ⟨hl, ha, hb⟩ ↦ ?_
  rw [CobordismLow.Local.hullBoundary_eq_avoiding] at hG
  refine hG ⟨?_, ?_, ?_⟩
  · simpa [embFace] using hl
  · have h := Finset.map_subset_map.1 (Finset.map_subset_map.1 (h₀.subset.trans ha))
    exact (Finset.subset_univ _).trans h
  · change 2 ≤ (((G.1 1).map _).map _).card at hb
    rw [Finset.card_map, Finset.card_map] at hb
    have e : G.1 1 = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm
      (Finset.card_le_univ _) hb)
    exact e ▸ Finset.subset_univ _

/-- **In the upper row all old data are away from the box of the minimum.** -/
theorem rowOld_eq_pullFaces_cubeGridOld :
    rowOld j = pullFaces (upperRow j) (Function.Embedding.refl (Fin 1)) (cubeGridOld j) := by
  refine SetLike.ext fun G ↦ ⟨fun h ↦ (CobordismLow.Local.mem_pullFaces _ _).2 ?_, fun h ↦
    mem_rowOld.2 (cubeGridOld_le j ((CobordismLow.Local.mem_pullFaces _ _).1 h))⟩
  obtain ⟨ht, ho⟩ := mem_rowOld.1 h
  refine ⟨ht, ho.imp_left fun ho ↦ ?_⟩
  refine CobordismGeneral.Generation.mem_cubeFaces.2 ?_
  replace ho := CobordismGeneral.Generation.mem_cubeFaces.1 ho
  rw [CobordismGeneral.Generation.lastFace_embFace] at ho ⊢
  refine ⟨⟨ho, ?_⟩, ?_⟩ <;>
    exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
      fun y ↦ Fin.succ_ne_zero y

/-- **In the mirrored upper row all old data are away from the box of the minimum.** -/
theorem mirrorRowOld_eq_pullFaces_cubeGridMirrorOld :
    mirrorRowOld j =
      pullFaces (mirrorRow j) (Function.Embedding.refl (Fin 1)) (cubeGridMirrorOld j) := by
  refine SetLike.ext fun G ↦ ⟨fun h ↦ (CobordismLow.Local.mem_pullFaces _ _).2 ?_, fun h ↦
    mem_mirrorRowOld.2 (cubeGridMirrorOld_le j ((CobordismLow.Local.mem_pullFaces _ _).1 h))⟩
  obtain ⟨ht, ho⟩ := mem_mirrorRowOld.1 h
  refine ⟨ht, ho.imp_left fun ho ↦ ?_⟩
  refine CobordismGeneral.Generation.mem_cubeFaces.2 ?_
  replace ho := CobordismGeneral.Generation.mem_cubeFaces.1 ho
  rw [CobordismGeneral.Generation.lastFace_embFace] at ho ⊢
  rw [reflectFaces_gridOldFaces, reflectFaces_gridCellFaces]
  refine ⟨⟨ho, ?_⟩, ?_⟩ <;>
    exact CobordismLow.Local.embFace_mem_avoiding_one _ _ (Finset.mem_insert_self _ _)
      fun y ↦ Fin.succ_ne_zero y

/-- The boundary of the long face of the upper row is old. -/
theorem longInRow_mem_rowOld {G : Face 1 (cubeIndex (j + 2))}
    (hG : G ∈ hullBoundary 1 (cubeIndex (j + 2))) :
    embFace (q := cubeIndex (j + 2)) (cubeBox j longInRow) (Function.Embedding.refl (Fin 1)) G ∈
      rowOld j :=
  rowOld_eq_pullFaces_cubeGridOld j ▸
    (CobordismLow.Local.mem_pullFaces _ _).2 (longInRow_mem_cubeWith j
      (fun G ↦ (rowVertices_mem G).1)
      (fun _ h ↦ longInRow_mem_outer (fun _ ↦ mem_gridOldFaces) rfl h) hG)

/-- The boundary of the long face of the lower row is away from the box of the minimum. -/
theorem longInRow_mem_lowerRowFaces {G : Face 1 (cubeIndex (j + 2))}
    (hG : G ∈ hullBoundary 1 (cubeIndex (j + 2))) :
    embFace (q := cubeIndex (j + 2)) (cubeBox j longInRow) (Function.Embedding.refl (Fin 1)) G ∈
      lowerRowFaces j :=
  (CobordismLow.Local.mem_pullFaces _ _).2 (longInRow_mem_cubeWith j
    (fun _ ↦ pairRegion.lower (CobordismLow.Local.embFace_mono _ _
      (CobordismLow.Local.le_topFace _)) (pairOld_le_region lowerRow_mem))
    (fun _ h ↦ longInRow_mem_outer (fun _ ↦ mem_gridOldFaces) rfl h) hG)

/-- The boundary of the long face of the mirrored upper row is old. -/
theorem longInRow_mem_mirrorRowOld {G : Face 1 (cubeIndex (j + 2))}
    (hG : G ∈ hullBoundary 1 (cubeIndex (j + 2))) :
    embFace (q := cubeIndex (j + 2)) (cubeBox j longInRow) (Function.Embedding.refl (Fin 1)) G ∈
      mirrorRowOld j :=
  mirrorRowOld_eq_pullFaces_cubeGridMirrorOld j ▸
    (CobordismLow.Local.mem_pullFaces _ _).2 (longInRow_mem_cubeWith j
      (fun G ↦ (mirrorRowVertices_mem G).1)
      (fun _ h ↦ longInRow_mem_outer (fun _ ↦ mem_reflectFaces_gridOldFaces) rfl
        h) hG)

/-- The boundary of the long face of the mirrored lower row is away from the box of the minimum. -/
theorem longInRow_mem_mirrorLowerRowFaces {G : Face 1 (cubeIndex (j + 2))}
    (hG : G ∈ hullBoundary 1 (cubeIndex (j + 2))) :
    embFace (q := cubeIndex (j + 2)) (cubeBox j longInRow) (Function.Embedding.refl (Fin 1)) G ∈
      mirrorLowerRowFaces j :=
  (CobordismLow.Local.mem_pullFaces _ _).2 (longInRow_mem_cubeWith j
    (fun _ ↦ mirrorRegion.lower (CobordismLow.Local.embFace_mono _ _
      (CobordismLow.Local.le_topFace _)) (Values.reflectFaces_pairOld_le mirrorLowerRow_mem))
    (fun _ h ↦ longInRow_mem_outer (fun _ ↦ mem_reflectFaces_gridOldFaces) rfl
      h) hG)

/-- Outside the interiors of the halves a cell misses an end. -/
theorem labelledFace_cellCornerMap_mem {K : (Fin (j + 1 + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {b : Bool}
    {g : ((representable.{0} (cellIndex (j + 1 + 1) (j + 1 + 1))).obj K).obj L}
    (hz : (halfOverlap (j + 1)).Mem (K := K) (l := L) ⟨b, g⟩) :
    Values.labelledFace (((cellCornerMap (Generation.cellIndex_eq_cubeIndex j)).app K).app L g) ∈
      hullBoundary 1 (cubeIndex (j + 2)) := by
  rw [cellCornerMap_app]
  intro h
  have hl : ∀ i : Fin (j + 2), (cubeIndex (j + 2) i).len = 1 := fun _ ↦ rfl
  have hv : ∀ i (y : ℕ), y < 2 → ∃ x, ((g.down i).toOrderHom x : ℕ) = y := by
    intro i y hy
    obtain ⟨h₀, h₁⟩ := h.1 i
    obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.1 h₀
    obtain ⟨x₁, -, hx₁⟩ := Finset.mem_image.1 h₁
    interval_cases y
    · exact ⟨x₀, (val_eqToHom_rowIndex j (Generation.cellIndex_eq_cubeIndex j) i _).symm.trans
        (congrArg Fin.val hx₀)⟩
    · exact ⟨x₁, ((val_eqToHom_rowIndex j (Generation.cellIndex_eq_cubeIndex j) i _).symm.trans
        (congrArg Fin.val hx₁)).trans (hl i)⟩
  rcases exists_time_of_mem_halfOverlap (g := g.down) hz with ⟨i, hi⟩ | ht
  · refine hi fun y ↦ ?_
    have hy := y.isLt
    have hc : (cellIndex (j + 1 + 1) (j + 1 + 1) i.castSucc).len = 1 := by simp [cellIndex]
    obtain ⟨x, hx⟩ := hv i.castSucc y (by omega)
    exact ⟨x, Fin.ext hx⟩
  · obtain ⟨x₀, h₀⟩ := hv (Fin.last (j + 1)) 0 (by omega)
    obtain ⟨x₁, h₁⟩ := hv (Fin.last (j + 1)) 1 (by omega)
    have e := congrArg Fin.val ((ht x₀).trans (ht x₁).symm)
    change ((g.down (Fin.last (j + 1))).toOrderHom x₀ : ℕ) =
      (g.down (Fin.last (j + 1))).toOrderHom x₁ at e
    omega

/-- **Outside the interiors of the halves the long face of a row lies in a part with its
boundary.** -/
theorem cutLongFace_cutToRow_mem {s : Faces (rowIndex j)}
    (hs : ∀ G ∈ hullBoundary 1 (cubeIndex (j + 2)), embFace (q := cubeIndex (j + 2))
      (cubeBox j longInRow) (Function.Embedding.refl (Fin 1)) G ∈ s)
    {K : (Fin (j + 1 + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} {b : Bool}
    {g : ((representable.{0} (cellIndex (j + 1 + 1) (j + 1 + 1))).obj K).obj L}
    (hz : (halfOverlap (j + 1)).Mem (K := K) (l := L) ⟨b, g⟩) :
    (shape s).Mem (((cutLongFace j ≫ cutToRow j).app K).app L g) := by
  rw [cutLongFace_cutToRow]
  exact (congrArg (· ∈ s) (Values.labelledFace_boxMap (v := cubeBox j longInRow) (J := K) _)).mpr
    (hs _ (labelledFace_cellCornerMap_mem j hz))

end TangleGeneral.DimensionOne
