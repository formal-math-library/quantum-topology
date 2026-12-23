import Canon.TangleGeneral.Values.Proofs.AlignedImage
import Canon.TangleGeneral.Values.Proofs.BirthPath.ForcedPairs

/-!
# Regular old data and zigzags

When the old data over a configuration have invertible regular boxes and idle bottom and top and
the value at the far end of the paths is an invertible long box, every configuration over the old
data with that long box is a zigzag, and so for the mirrored old data.  Regular mirrored old data
over a universal cap have a unit.

## Main definitions

* `TangleGeneral.Values.cubeValue`: the value at the whole cell, read in the plane.
* `TangleGeneral.Values.IsRegularOld`, `IsRegularMirroredOld`: invertible regular boxes and idle
  edges of old data.

## Main results

* `TangleGeneral.Values.isZigzag_of_isRegularOld`: regions over regular old data are zigzags.
* `TangleGeneral.Values.isMirroredZigzag_of_isRegularMirroredOld`: the mirrored regions.
* `TangleGeneral.Values.IsRegularMirroredOld.mem_mirrorUnitClasses`: units of mirrored old data.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open HigherCat hiding cellIndex
open HigherCat.Bridge
open CartesianMonoidalCategory (toUnit)
open SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart (cellIndex IsAdjointable pairFace_mem pairFace_mem_old)
open CobordismLow.Local (hullBoundary pairRegion pairOld pairOld_le_long pairLong_le
  upperLeftVertices longVertices)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeOld cubeRegion cubeFaces cubeWith_le
  cubeFaces_le_cubeWith cubeOld_le cubeCell_le cubeLong_le)
open CobordismGeneral.Values (mirrorRegion shiftCuts pairFace_mem_mirror)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (relBoundary)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

variable {j : ℕ} {Z : Diagram (j + 2)}

/-- **The value at the whole cell**, read as a box of the plane. -/
def cubeValue (j : ℕ) (Z : Diagram (j + 2)) :
    mapSpace (HigherCat.representable.{0} (cubeIndex (j + 2))) Z ⟶
      Z.obj ((planeIndex j).op.obj (op (cellIndex 1 1))) :=
  mapSpace.precomp
      (Canon.mapSpace.corepMap (planeCube j).op ≫ corepToRepresentable (cubeIndex (j + 2))) Z ≫
    (mapSpace.evalCorep ((planeIndex j).op.obj (op (cellIndex 1 1))) Z).hom

/-- A box at a face of its cell, in a larger shape, is the face with the vertices of the box. -/
theorem corepMap_faceBox {N : ℕ} {K q : Fin N → SimplexCategory} {s t : Faces K}
    {v : ∀ i, Fin ((q i).len + 1) ↪o Fin ((K i).len + 1)}
    (hv : CobordismLow.Local.embFace v (Function.Embedding.refl (Fin 1))
      (CobordismLow.Local.topFace 1 q) ∈ s)
    (hst : s ≤ t) {J : (Fin N → SimplexCategory)ᵒᵖ} (g : op q ⟶ J) (f : op K ⟶ J)
    (hf : Quiver.Hom.op (fun i ↦ SimplexCategory.Hom.mk (v i).toOrderHom : q ⟶ K) ≫ g = f)
    (h : labelledFace f ∈ t) :
    Canon.mapSpace.corepMap g ≫ faceBox v hv ≫ shapeMap hst = faceMap f h := by
  subst hf
  refine (cancel_mono (shape t).ι).1 ?_
  ext J' l x
  exact (Category.assoc _ g x).symm

/-- The long box of a configuration over the cube, read in the plane, is its value at the cell. -/
theorem pairValue_long_eq_cubeValue (y : (mapSpace (shape (cubeRegion j)).toDiagram Z) _⦋0⦌) (h) :
    pairValue ((cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Z).app (op ⦋0⦌) y)
        (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (SimplexCategory.δ (1 : Fin 3)) h =
      (mapSpace.precomp (longValue j) Z ≫ cubeValue j Z).app (op ⦋0⦌) y := by
  have hm : labelledFace (prefixFace j (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
      (SimplexCategory.δ (1 : Fin 3)))) ∈ cubeRegion j :=
    prefixFace_mem_cubeFaces j (f := pairMap _ _) h
  have e : mapSpace.precomp (longValue j) Z ≫ cubeValue j Z =
      faceEval (prefixFace j (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3)))) hm := by
    rw [cubeValue, ← Category.assoc, ← Canon.mapSpace.precomp_comp, Category.assoc, longValue,
      cellCorep, IsIso.hom_inv_id_assoc]
    rw [corepMap_faceBox cubeBox_long.1 (cubeLong_le j) (planeCube j).op _
      (congrArg Quiver.Hom.op (prefixFace_long j)).symm hm]
    rfl
  rw [e, faceEval_app_zero]
  exact faceValue_cubeShapeMaps j pairRegion Z _ (pairMap _ _) h

/-- Invertibility of boxes in a plane depends only on the component. -/
theorem isIso_ofEdge_of_π₀_mk_eq {Y : Diagram 2} (hY : IsPlane Y)
    {e e' : ((NUpleSimplicialSpace.cells 1 Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (h : SSet.π₀.mk e = SSet.π₀.mk e') (he' : (HoArrow.ofEdge e').IsIso) :
    (HoArrow.ofEdge e).IsIso :=
  (HoArrow.isIso_ofEdge_iff _).2 ((HigherCat.isInvertible_congr_of_π₀_mk_eq
    (fun k ↦ (hY.isSegalSpace_row (op ⦋1⦌)).kanComplex_obj (op ⦋k⦌)) h).2
      ((HoArrow.isIso_ofEdge_iff _).1 he'))

/-- Old data of a pair with invertible regular boxes and idle bottom and top. -/
structure IsRegularOld {Y : Diagram 2} (o : (mapSpace (shape pairOld).toDiagram Y) _⦋0⦌) :
    Prop where
  /-- The lower left box. -/
  left : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_old (pairFace_mem (by decide) (by decide))
      (by decide) (by decide) (by decide))
  /-- The upper right box. -/
  right : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_old (pairFace_mem (by decide) (by decide))
      (by decide) (by decide) (by decide))
  /-- The bottom of the lower right box. -/
  bottom : IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem_old
      (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))
  /-- The top of the upper left box. -/
  top : IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_old
      (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))

variable (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
  (hc : SatisfiesCSS Z (Fin.last (j + 1))) {e : Fin 2}
  {c : (mapSpace (relBoundary (cubeIndex (j + 2)) (endPart e)).toDiagram Z) _⦋0⦌}
  {o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌}

include hf hS hc in
/-- **The regions over regular old data with an invertible far value are zigzags.** -/
theorem isZigzag_of_isRegularOld
    (hreg : IsRegularOld ((cubeReading j (cubeFaces_pairOld_le j) Z).app (op ⦋0⦌) o))
    (hfar : (HoArrow.ofEdge (X := NUpleSimplicialSpace.cells 1 (plane j Z) _⦋1⦌)
      ((mapSpace.precomp (farCell (cubeIndex (j + 2)) e) Z ≫ cubeValue j Z).app (op ⦋0⦌) c)).IsIso)
    (y : (mapSpace (shape (cubeRegion j)).toDiagram Z) _⦋0⦌)
    (hy : (mapSpace.precomp (shapeMap ((cubeOld_le j).trans (cubeCell_le j))) Z).app _ y = o)
    (hlong : SSet.π₀.mk ((mapSpace.precomp (longValue j) Z).app _ y) =
      SSet.π₀.mk ((mapSpace.precomp (farCell (cubeIndex (j + 2)) e) Z).app _ c)) :
    IsZigzag ((cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Z).app _ y) := by
  have hold : (mapSpace.precomp (shapeMap (pairOld_le_long.trans pairLong_le)) (plane j Z)).app _
      ((cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Z).app _ y) =
        (cubeReading j (cubeFaces_pairOld_le j) Z).app _ o := by
    rw [← hy, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      cubeReading_precomp (Z := Z) (S := cubeOld j) (T := cubeRegion j)
        (pairOld_le_long.trans pairLong_le) ((cubeOld_le j).trans (cubeCell_le j))
        (cubeFaces_pairOld_le j) (le_rfl : cubeFaces j pairRegion ≤ cubeRegion j)]
  rw [← hold] at hreg
  refine ⟨hreg.left, hreg.right, ?_, hreg.bottom, hreg.top⟩
  have e₁ := congrArg (SSet.mapπ₀ (cubeValue j Z)) hlong
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₁
  exact isIso_ofEdge_of_π₀_mk_eq (isPlane_plane hf hS hc)
    ((congrArg SSet.π₀.mk (pairValue_long_eq_cubeValue y _)).trans e₁) hfar

/-! ### The mirrored twin -/

/-- A face of the configuration in the old data, reflected. -/
theorem pairFace_mem_mirrorOld {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : labelledFace (pairMap (SimplexCategory.rev.map α) β) ∈ pairOld) :
    labelledFace (pairMap α β) ∈ reflectFaces 0 pairOld := by
  have e : reflectFace 0 (labelledFace (pairMap α β)) =
      labelledFace (pairMap (SimplexCategory.rev.map α) β) :=
    (labelledFace_revOp_map 0 (pairMap α β)).symm.trans
      (congrArg (fun f ↦ labelledFace f) (revOp_map_pairMap α β))
  exact (congrArg (· ∈ pairOld) e).mpr h

/-- Mirrored old data with invertible regular boxes and idle bottom and top. -/
structure IsRegularMirroredOld {Y : Diagram 2}
    (o : (mapSpace (shape (reflectFaces 0 pairOld)).toDiagram Y) _⦋0⦌) : Prop where
  /-- The lower right box. -/
  right : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_mirrorOld (pairFace_mem_old
      (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))
  /-- The upper left box. -/
  left : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirrorOld (pairFace_mem_old
      (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))
  /-- The bottom of the lower left box. -/
  bottom : IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem_mirrorOld (pairFace_mem_old
      (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))))
  /-- The top of the upper right box. -/
  top : IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_mirrorOld (pairFace_mem_old
      (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide))))

/-- The values on the corner inside the mirrored old data. -/
theorem pairValue_shiftedCornerOld {Y : Diagram 2}
    (o : (mapSpace (shape (reflectFaces 0 pairOld)).toDiagram Y) _⦋0⦌)
    {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) {h} {h'} :
    pairValue ((mapSpace.precomp shiftedCornerOld Y).app (op ⦋0⦌) o) α β h =
      pairValue o (α ≫ shiftCuts) β h' :=
  congrArg (fun t ↦ (o.app _).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌)))
    (Subtype.ext (Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i
      · rfl
      · exact Category.comp_id β)))

/-- Regular mirrored old data over a universal cap, read backwards, have a unit. -/
theorem IsRegularMirroredOld.mem_mirrorUnitClasses {Y : Diagram 2} {hY : IsPlane Y}
    {o : (mapSpace (shape (reflectFaces 0 pairOld)).toDiagram Y) _⦋0⦌} (h : IsRegularMirroredOld o)
    (hc : IsUniversalCap hY ((mapSpace.precomp shiftedCornerOld Y).app (op ⦋0⦌) o)) :
    SSet.π₀.mk o ∈ mirrorUnitClasses hY := by
  rw [mirrorUnitClasses, Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_unitClasses_iff]
  refine .of_corner ?_ ?_ (isUniversalCap_reverse hY ?_ ?_ hc)
  · exact (congrArg (fun e ↦ (HoArrow.ofEdge e).IsIso) (pairValue_reflectReading o _ _
      (α' := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide))).mpr
        (isIso_ofEdge_reverse h.right)
  · exact (congrArg (fun e ↦ (HoArrow.ofEdge e).IsIso) (pairValue_reflectReading o _ _
      (α' := SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) (by decide))).mpr
        (isIso_ofEdge_reverse h.left)
  · exact ((pairValue_precomp _ _ _ _).trans (pairValue_reflectReading o _ _
      (α' := SimplexCategory.mkOfLe (n := 3) 1 3 (by decide) ≫ shiftCuts) (by decide))).trans
        (pairValue_shiftedCornerOld o _ _
          (h' := pairFace_mem_mirrorOld (pairFace_mem_old
            (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))).symm
  · exact ((pairValue_precomp _ _ _ _).trans (pairValue_reflectReading o _ _
      (α' := SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide) ≫ shiftCuts)
      (by decide))).trans
        (pairValue_shiftedCornerOld o _ _
          (h' := pairFace_mem_mirrorOld (pairFace_mem_old
            (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))).symm

/-- The long box of a mirrored configuration over the cube is its value at the cell. -/
theorem pairValue_mirrorLong_eq_cubeValue
    (y : (mapSpace (shape (cubeFaces j mirrorRegion)).toDiagram Z) _⦋0⦌) (h) :
    pairValue ((cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Z).app (op ⦋0⦌) y)
        (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (SimplexCategory.δ (1 : Fin 3)) h =
      (mapSpace.precomp (mirrorLongValue j) Z ≫ cubeValue j Z).app (op ⦋0⦌) y := by
  have hm : labelledFace (prefixFace j (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
      (SimplexCategory.δ (1 : Fin 3)))) ∈ cubeFaces j mirrorRegion :=
    prefixFace_mem_cubeFaces j (f := pairMap _ _) h
  have e : mapSpace.precomp (mirrorLongValue j) Z ≫ cubeValue j Z =
      faceEval (prefixFace j (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3)))) hm := by
    rw [cubeValue, ← Category.assoc, ← Canon.mapSpace.precomp_comp, Category.assoc,
      mirrorLongValue, cellCorep, IsIso.hom_inv_id_assoc]
    rw [corepMap_faceBox cubeBox_mirrorLong.1
      (cubeWith_le j mirrorRegion (reflectFaces 0 CobordismLow.Local.pairLong)) (planeCube j).op _
      (congrArg Quiver.Hom.op (prefixFace_long j)).symm hm]
    rfl
  rw [e, faceEval_app_zero]
  exact faceValue_cubeShapeMaps j mirrorRegion Z _ (pairMap _ _) h

variable {e' : Fin 2}
  {c' : (mapSpace (relBoundary (cubeIndex (j + 2)) (endPart e')).toDiagram Z) _⦋0⦌}
  {o' : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌}

include hf hS hc in
/-- **The mirrored regions over regular mirrored old data with an invertible far value are
mirrored zigzags.** -/
theorem isMirroredZigzag_of_isRegularMirroredOld
    (hreg' : IsRegularMirroredOld
      ((cubeReading j (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) Z).app (op ⦋0⦌) o'))
    (hfar' : (HoArrow.ofEdge (X := NUpleSimplicialSpace.cells 1 (plane j Z) _⦋1⦌)
      ((mapSpace.precomp (farCell (cubeIndex (j + 2)) e') Z ≫ cubeValue j Z).app
        (op ⦋0⦌) c')).IsIso)
    (y : (mapSpace (shape (cubeFaces j mirrorRegion)).toDiagram Z) _⦋0⦌)
    (hy : (mapSpace.precomp (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) Z).app
      _ y = o')
    (hlong : SSet.π₀.mk ((mapSpace.precomp (mirrorLongValue j) Z).app _ y) =
      SSet.π₀.mk ((mapSpace.precomp (farCell (cubeIndex (j + 2)) e') Z).app _ c')) :
    IsMirroredZigzag ((cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Z).app (op ⦋0⦌) y) := by
  have hold : (mapSpace.precomp (shapeMap reflectFaces_pairOld_le) (plane j Z)).app _
      ((cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Z).app _ y) =
        (cubeReading j (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) Z).app _ o' := by
    rw [← hy, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      cubeReading_precomp (Z := Z) (S := cubeMirrorOld j) (T := cubeFaces j mirrorRegion)
        reflectFaces_pairOld_le (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))
        (cubeFaces_le_cubeWith j reflectFaces_pairOld_le)
        (le_rfl : cubeFaces j mirrorRegion ≤ cubeFaces j mirrorRegion)]
  rw [← hold] at hreg'
  refine ⟨hreg'.right, hreg'.left, ?_, hreg'.bottom, hreg'.top⟩
  have e₁ := congrArg (SSet.mapπ₀ (cubeValue j Z)) hlong
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₁
  exact isIso_ofEdge_of_π₀_mk_eq (isPlane_plane hf hS hc)
    ((congrArg SSet.π₀.mk (pairValue_mirrorLong_eq_cubeValue y _)).trans e₁) hfar'

end TangleGeneral.Values

end
