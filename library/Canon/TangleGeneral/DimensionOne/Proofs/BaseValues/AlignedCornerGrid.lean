import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedMirrorOldRow
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOldRow
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedBoundary
import Canon.TangleGeneral.Generation.Proofs.Pair.CellCube
import Canon.TangleGeneral.Values.Proofs.Pointed.CornerGlue

/-!
# The corner in the old data of the grid

The cube over the boundary of the corner lies among the old faces away from the box of the minimum,
and the cell over its square is this box.  So restricting old data to the two parts of the cube over
the corner reads its values away from the box and its filler of the box.

## Main definitions

* `TangleGeneral.DimensionOne.cornerBoundaryToGrid j`, `cornerBoundaryToGridMirror j`: the
  boundary among the grid faces and the mirrored ones.
* `TangleGeneral.DimensionOne.cellToCorep j`: the cell, as a corepresented cube.

## Main results

* `TangleGeneral.DimensionOne.cornerBoundary_cornerInOld`, `cornerCell_cornerInOld`
* `TangleGeneral.DimensionOne.cornerBoundary_cornerInMirrorOld`, `cornerCell_cornerInMirrorOld`
-/

open CategoryTheory Simplicial Opposite
open CobordismLow (Local.pairIndex Local.pairCorner Local.pairCorner_le_old Local.cornerBoundary
  Local.cornerBoundary_le)
open CobordismLow.Local (cornerVertices)
open CobordismGeneral.Generation (prefixIndex cubeFaces cubeFaces_mono cubeFaces_le_cubeWith
  cubeBox cubeIndex cubePairIndex cubeOld)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {p : Fin 2 → SimplexCategory}

/-- The cube times a box keeps the vertices of the cube. -/
theorem val_cubeBox_far : ∀ (j : ℕ) (v : ∀ i, Fin 2 ↪o Fin ((p i).len + 1)) (i : Fin (j + 2)),
    (i : ℕ) < j → ∀ y, ((cubeBox j v i y : Fin _) : ℕ) = y := by
  intro j v
  induction j with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro i h y
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h) y

/-- In the last two directions it is the box. -/
theorem val_cubeBox : ∀ (j : ℕ) (v : ∀ i, Fin 2 ↪o Fin ((p i).len + 1)) (i : Fin (j + 2))
    (r : Fin 2), (i : ℕ) = j + r → ∀ y, ((cubeBox j v i y : Fin _) : ℕ) = v r y := by
  intro j v
  induction j with
  | zero =>
    intro i r h y
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    rfl
  | succ j ih =>
    intro i r h y
    induction i using Fin.cases with
    | zero => exact absurd h (by simp only [Fin.val_zero]; omega)
    | succ i => exact ih i r (by simp only [Fin.val_succ] at h; omega) y

/-- **The cube over a shape, as faces of the cube**, has the vertices of its corepresented
form. -/
theorem val_cubeShapeIso (j : ℕ) (s : Faces p) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (z : (((cube j).obj (shape s).toDiagram).obj d).obj l)
    (i : Fin (j + 2)) (q : Fin ((d.unop i).len + 1)) :
    ((((((cubeShapeIso j s).hom.app d).app l z).1 : op (prefixIndex j p) ⟶ d).unop
        i).toOrderHom q : ℕ) =
      (((((cubeCorep j p).hom.app d).app l ((((cube j).map (shape s).ι).app d).app l z) :
        op ((planeIndex j).obj p) ⟶ d).unop i).toOrderHom q : ℕ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (d := (tailPart (j + 2)).obj d) z.2 i q

/-- The boundary of the corner is among the old faces away from the box of the minimum. -/
theorem cornerBoundary_le_gridOldFaces : Local.cornerBoundary ≤ gridOldFaces := by
  intro G hG
  refine ⟨⟨Local.pairCorner_le_old (Local.cornerBoundary_le hG), fun e ↦ ?_⟩, hG.2⟩
  exact absurd (hG.1.1.1 (e.2.1 (Finset.mem_insert_self _ _)))
    (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)))

variable (j : ℕ)

/-- **The cube over the boundary of the corner, among the grid faces.** -/
def cornerBoundaryToGrid :
    (cube j).obj (shape Local.cornerBoundary).toDiagram ⟶
      (shape (cubeGridOld j)).toDiagram :=
  (cubeShapeIso j Local.cornerBoundary).hom ≫ shapeMap
    ((cubeFaces_mono j cornerBoundary_le_gridOldFaces).trans
      (cubeFaces_le_cubeWith j ((inf_le_left.trans inf_le_left).trans pairOld_le_region)))

/-- In the old data it is the boundary of the corner. -/
theorem cornerBoundary_cornerInOld :
    (cube j).map (shapeMap Local.cornerBoundary_le) ≫ cornerInOld j =
      cornerBoundaryToGrid j ≫ shapeMap (cubeGridOld_le j) := by
  rw [cornerInOld, cornerBoundaryToGrid, ← Category.assoc, cubeShapeIso_shapeMap, Category.assoc,
    Category.assoc]
  rfl

/-- The cell, as a corepresented cube. -/
def cellToCorep :
    HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2)) ⟶
      mapSpace.corep (op (cubeIndex (j + 2))) where
  app d :=
    { app := fun _ ↦ ↾fun g ↦ Quiver.Hom.op ((ULift.down (α := d.unop ⟶ _) g) ≫
        eqToHom (Generation.cellIndex_eq_cubeIndex j))
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := by
    ext l g
    exact Quiver.Hom.unop_inj (Category.assoc _ _ _)

/-- The values of the box of the minimum. -/
theorem val_cornerVertices (r : Fin 2) (y : Fin ((CobordismLow.Local.unitIndex r).len + 1)) :
    ((cornerVertices r y : Fin _) : ℕ) = if r = 0 then 2 * (y : ℕ) + 1 else y := by
  fin_cases r <;> fin_cases y <;> rfl

variable {j}

/-- **The cube over a face of the pair index is the box of its vertices over the cube.** -/
theorem cubeFace_eq_boxMap {S : Faces Local.pairIndex}
    (f : op Local.pairIndex ⟶ op (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1))
    (hf : labelledFace f ∈ S)
    (v : ∀ r, Fin ((CobordismLow.Local.unitIndex r).len + 1) ↪o Fin ((Local.pairIndex r).len + 1))
    (hv : ∀ r (y : Fin ((CobordismLow.DimensionTwo.DualPart.cellIndex 1 1 r).len + 1))
      (y' : Fin ((CobordismLow.Local.unitIndex r).len + 1)), (y : ℕ) = y' →
      ((f.unop r).toOrderHom y : ℕ) = v r y') :
    (squareCell j).hom ≫ (cube j).map (faceMap f hf) ≫ (cubeShapeIso j S).hom ≫
        (shape (cubeFaces j S)).ι =
      cellToCorep j ≫ boxMap (cubeBox j v) := by
  refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun l ↦
    ConcreteCategory.hom_ext _ _ fun g ↦ ?_))
  refine Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun q ↦ Fin.ext ?_)))
  refine (val_cubeShapeIso j S
    ((((cube j).map (faceMap f hf)).app d).app l (((squareCell j).hom.app d).app l g)) i q).trans ?_
  have hc : (cube j).map (faceMap f hf) ≫ (cube j).map (shape S).ι ≫
      (cubeCorep j Local.pairIndex).hom =
      (cubeCorep j _).hom ≫ mapSpace.corepMap ((planeIndex j).op.map f) := by
    rw [← Values.cube_map_corepMap, ← Functor.map_comp_assoc]
    rfl
  let g' : d.unop ⟶ (planeIndex j).obj (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1) :=
    ULift.down (α := d.unop ⟶ _) g ≫ eqToHom (planeIndex_square j).symm
  refine (congrArg (fun t : op ((planeIndex j).obj Local.pairIndex) ⟶ d ↦
    ((t.unop i).toOrderHom q : ℕ)) ((congr_hom_app_app hc d l
      (((squareCell j).hom.app d).app l g)).trans
        (congrArg ((planeIndex j).op.map f ≫ ·)
          (congr_hom_app_app (cubeCorep j _).inv_hom_id d l _)))).trans ?_
  change (((planeIndex j).map f.unop i).toOrderHom ((g' i).toOrderHom q) : ℕ) = _
  let y := ((ULift.down (α := d.unop ⟶ _) g ≫
    eqToHom (Generation.cellIndex_eq_cubeIndex j)) i).toOrderHom q
  have e : ((y : Fin _) : ℕ) = (((g' i).toOrderHom q : Fin _) : ℕ) := by
    change (((eqToHom (Generation.cellIndex_eq_cubeIndex j) : _ ⟶ _) i).toOrderHom
        (((ULift.down (α := d.unop ⟶ _) g) i).toOrderHom q) : ℕ) =
      (((eqToHom (planeIndex_square j).symm : _ ⟶ _) i).toOrderHom
        (((ULift.down (α := d.unop ⟶ _) g) i).toOrderHom q) : ℕ)
    rw [Functor.eqToHom_proj, Functor.eqToHom_proj]
    exact (Values.val_eqToHom _ _).trans (Values.val_eqToHom _ _).symm
  refine Eq.trans ?_ (show ((cubeBox j v i y : Fin _) : ℕ) = _ from rfl)
  rcases Nat.lt_or_ge (i : ℕ) j with h | h
  · rw [val_cubeBox_far j v i h y, e, Values.val_planeIndex_map_far j _ i h]
  · obtain ⟨r, hr⟩ : ∃ r : Fin 2, (i : ℕ) = j + r :=
      ⟨⟨(i : ℕ) - j, by omega⟩, by simp; omega⟩
    have hl : ((y : Fin _) : ℕ) < (CobordismLow.DimensionTwo.DualPart.cellIndex 1 1 r).len + 1 :=
      lt_of_lt_of_eq y.isLt ((show (cubeIndex (j + 2) i).len + 1 = 2 from rfl).trans
        (by fin_cases r <;> rfl))
    rw [val_cubeBox j v i r hr y,
      Values.val_planeIndex_map j _ i r hr _ ⟨(y : ℕ), hl⟩ e]
    exact hv r ⟨(y : ℕ), hl⟩ y rfl

variable (j)

/-- **The cell in the old data is the box of the minimum.** -/
theorem cornerCell_cornerInOld :
    cornerCell j ≫ cornerInOld j =
      cellToCorep j ≫ faceBox (cubeBox j cornerVertices) cubeBox_corner.1 ≫
        shapeMap (cubeGridCell_le j) := by
  refine (cancel_mono (shape (cubeOld j)).ι).1 ?_
  simp only [cornerInOld, Category.assoc, cornerCell]
  exact cubeFace_eq_boxMap squareFace squareFace_mem cornerVertices fun r y y' e ↦ by
    rw [val_cornerVertices, ← e]
    fin_cases r <;> fin_cases y <;> rfl

/-- The boundary of the shifted corner avoids the mirrored box of the minimum. -/
theorem shiftedBoundary_mem {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op Local.pairIndex ⟶ J)
    (h : labelledFace f ∈ Local.cornerBoundary) :
    labelledFace (CobordismGeneral.Values.shiftVertices.op ≫ f) ∈ reflectFaces 0 gridOldFaces := by
  rw [reflectFaces_gridOldFaces, reflectFaces_gridCellFaces]
  have hA : ∀ x ∈ (labelledFace (CobordismGeneral.Values.shiftVertices.op ≫ f)).1 0,
      ∃ y ∈ (labelledFace f).1 0, CobordismGeneral.Values.shiftCuts.toOrderHom y = x := fun x hx ↦
    let ⟨q, hq⟩ := (mem_labelledFace_iff _ _ _).1 hx
    ⟨_, (mem_labelledFace_iff f 0 _).2 ⟨q, rfl⟩, hq⟩
  refine ⟨⟨labelledFace_shiftVertices_comp_mem_mirrorOld f (Local.cornerBoundary_le h),
    fun e ↦ ?_⟩, fun e ↦ ?_⟩
  · obtain ⟨y, -, hy⟩ := hA 3 (e.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact (by decide : ∀ y : Fin 4, CobordismGeneral.Values.shiftCuts.toOrderHom y ≠ (3 : Fin 4))
      y hy
  · obtain ⟨y, hy, hy'⟩ := hA 0 (e.2.1 (Finset.mem_insert_self _ _))
    obtain ⟨y₂, hy₂, hy₂'⟩ :=
      hA 2 (e.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    refine h.2 ⟨zero_mem_labelledFace f, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · obtain rfl := (by decide : ∀ y ∈ ({1, 2, 3} : Finset (Fin 4)),
          CobordismGeneral.Values.shiftCuts.toOrderHom y = (0 : Fin 4) → y = 1) y
            (h.1.1.1 hy) hy'
        exact hy
      · obtain rfl := Finset.mem_singleton.1 hx
        obtain rfl := (by decide : ∀ y ∈ ({1, 2, 3} : Finset (Fin 4)),
          CobordismGeneral.Values.shiftCuts.toOrderHom y = (2 : Fin 4) → y = 3) y₂
            (h.1.1.1 hy₂) hy₂'
        exact hy₂
    · exact e.2.2 hx

/-- The boundary of the corner shifted, among the mirrored faces away from the box. -/
def shiftedBoundary :
    (shape Local.cornerBoundary).toDiagram ⟶
      (shape (reflectFaces 0 gridOldFaces)).toDiagram :=
  Local.Sub.lift ((shape Local.cornerBoundary).ι ≫
      mapSpace.corepMap CobordismGeneral.Values.shiftVertices.op) _
    fun z ↦ shiftedBoundary_mem _ z.2

/-- **The cube over the boundary of the shifted corner, among the mirrored grid faces.** -/
def cornerBoundaryToGridMirror :
    (cube j).obj (shape Local.cornerBoundary).toDiagram ⟶
      (shape (cubeGridMirrorOld j)).toDiagram :=
  (cube j).map shiftedBoundary ≫ (cubeShapeIso j _).hom ≫ shapeMap
    (cubeFaces_le_cubeWith j
      ((reflectFaces_mono 0 (inf_le_left.trans inf_le_left)).trans reflectFaces_pairOld_le))

/-- Restrictions through two shapes agree. -/
theorem shapeMap_comp_eq {N : ℕ} {K : Fin N → SimplexCategory} {r s t u : Faces K} (h₁ : r ≤ s)
    (h₂ : s ≤ u) (h₃ : r ≤ t) (h₄ : t ≤ u) :
    shapeMap h₁ ≫ shapeMap h₂ = shapeMap h₃ ≫ shapeMap h₄ :=
  rfl

/-- In the mirrored old data it is the boundary of the corner. -/
theorem cornerBoundary_cornerInMirrorOld :
    (cube j).map (shapeMap Local.cornerBoundary_le) ≫ cornerInMirrorOld j =
      cornerBoundaryToGridMirror j ≫ shapeMap (cubeGridMirrorOld_le j) := by
  have h : shapeMap Local.cornerBoundary_le ≫ shiftedCornerOld = shiftedBoundary ≫
      shapeMap (reflectFaces_mono 0 (inf_le_left.trans inf_le_left)) :=
    NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))
  rw [cornerInMirrorOld, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc,
    reassoc_of% cubeShapeIso_shapeMap j, cornerBoundaryToGridMirror, Category.assoc,
    Category.assoc]
  exact congrArg ((cube j).map shiftedBoundary ≫ ·)
    (congrArg ((cubeShapeIso j _).hom ≫ ·) (shapeMap_comp_eq _ _ _ _))

/-- The values of the mirrored box of the minimum. -/
theorem val_mirrorCornerVertices (r : Fin 2)
    (y : Fin ((CobordismLow.Local.unitIndex r).len + 1)) :
    ((mirrorCornerVertices r y : Fin _) : ℕ) = if r = 0 then 2 * (y : ℕ) else y := by
  fin_cases r <;> fin_cases y <;> rfl

/-- **The cell in the mirrored old data is the mirrored box of the minimum.** -/
theorem cornerCell_cornerInMirrorOld :
    cornerCell j ≫ cornerInMirrorOld j =
      cellToCorep j ≫ faceBox (cubeBox j mirrorCornerVertices) cubeBox_mirrorCorner.1 ≫
        shapeMap (cubeGridMirrorCell_le j) := by
  refine (cancel_mono (shape (cubeMirrorOld j)).ι).1 ?_
  simp only [cornerInMirrorOld, Category.assoc, cornerCell]
  rw [← Functor.map_comp_assoc, show faceMap squareFace squareFace_mem ≫ shiftedCornerOld =
    faceMap (CobordismGeneral.Values.shiftVertices.op ≫ squareFace)
      (labelledFace_shiftVertices_comp_mem_mirrorOld _ squareFace_mem) from
    NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
      ConcreteCategory.hom_ext _ _ fun g ↦ Subtype.ext ((Category.assoc
        CobordismGeneral.Values.shiftVertices.op squareFace (g : op _ ⟶ _)).symm)))]
  exact cubeFace_eq_boxMap _ _ mirrorCornerVertices fun r y y' e ↦ by
    rw [val_mirrorCornerVertices, ← e]
    fin_cases r <;> fin_cases y <;> rfl

end TangleGeneral.DimensionOne
