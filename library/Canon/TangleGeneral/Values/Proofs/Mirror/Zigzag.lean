import Canon.TangleGeneral.Values.Proofs.Extension.Classes
import Canon.TangleGeneral.Values.Proofs.Forced.Units
import Canon.TangleGeneral.Values.Proofs.Mirror.Extension
import Canon.TangleGeneral.Values.Proofs.Mirror.Values

/-!
# Mirrored zigzags are unit data read backwards

The old data of the mirrored configuration are the reflected old data of the pair.  Read backwards
they are unit data when their regular boxes are invertible and the corner inside them, shifted, is
a universal cap, as it is for forced mirrored zigzags.

## Main definitions

* `TangleGeneral.Values.mirrorUnitClasses`: the reflected old data with a unit read backwards.

## Main results

* `TangleGeneral.Values.IsMirroredZigzag.mk_mem_mirrorUnitClasses`
* `TangleGeneral.Values.extendsOver_mirror_pair`: extension to the mirrored configuration.
* `TangleGeneral.Values.mapπ₀_mem_mirrorUnitClasses`: maps of planes keep these components.
-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow.Local (pairIndex pairOld pairLong pairCorner pairOld_le_long pairLong_le)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (mirrorRegion revDirections pairFace_mem_mirror)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- A box read backwards lies in a reflected set when the box lies in the set. -/
theorem pairFace_mem_reflectFaces {s : Faces pairIndex} {a b : ℕ} {α α' : ⦋a⦌ ⟶ ⦋3⦌}
    {β : ⦋b⦌ ⟶ ⦋2⦌} (e : SimplexCategory.rev.map α = α')
    (h : labelledFace (pairMap α β) ∈ s) : labelledFace (pairMap α' β) ∈ reflectFaces 0 s := by
  subst e
  refine (congrArg (· ∈ s) ?_).mpr h
  exact (congrArg (fun f ↦ reflectFace 0 (labelledFace f)) (revOp_map_pairMap α β).symm).trans
    ((congrArg (reflectFace 0) (labelledFace_revOp_map 0 (pairMap α β))).trans
      (reflectFace_reflectFace 0 _))

variable {Y : Local.Diagram 2}

/-- The reflected old data lie in the mirrored configuration. -/
theorem reflectFaces_pairOld_le : reflectFaces 0 pairOld ≤ mirrorRegion :=
  (reflectFaces_mono 0 (pairOld_le_long.trans pairLong_le)).trans_eq reflectFaces_pairRegion

/-- The reflected old data with the long box lie in the mirrored configuration. -/
theorem reflectFaces_pairLong_le : reflectFaces 0 pairLong ≤ mirrorRegion :=
  (reflectFaces_mono 0 pairLong_le).trans_eq reflectFaces_pairRegion

/-- **The reflected old data with a unit, read backwards.** -/
def mirrorUnitClasses (hY : IsPlane Y) :
    Set (SSet.π₀ (mapSpace (shape (reflectFaces 0 pairOld)).toDiagram Y)) :=
  SSet.mapπ₀ (reflectReading 0 Y pairOld) ⁻¹' unitClasses hY.reverse

/-- **Mirrored zigzags with a universal shifted corner are mirrored unit data.** -/
theorem IsMirroredZigzag.mk_mem_mirrorUnitClasses
    {y : (mapSpace (shape mirrorRegion).toDiagram Y) _⦋0⦌} (h : IsMirroredZigzag y)
    {hY : IsPlane Y}
    (hcap : IsUniversalCap hY ((mapSpace.precomp shiftedCorner Y).app (op ⦋0⦌) y)) :
    SSet.π₀.mk ((mapSpace.precomp (shapeMap reflectFaces_pairOld_le) Y).app (op ⦋0⦌) y) ∈
      mirrorUnitClasses hY := by
  rw [mirrorUnitClasses, Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_unitClasses_iff]
  let z := (mapSpace.precomp (shapeMap reflectFaces_pairOld_le) Y).app (op ⦋0⦌) y
  refine .of_corner ?_ ?_ (isUniversalCap_reverse hY ?_ ?_ hcap)
  · unfold leftBox
    rw [pairValue_reflectReading z (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (2 : Fin 3))
      (α' := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide)
      (h' := pairFace_mem_reflectFaces (α := SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (by decide) (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide)
          (by decide) (by decide)))]
    exact isIso_ofEdge_reverse h.right
  · unfold rightBox
    rw [pairValue_reflectReading z (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.δ (0 : Fin 3))
      (α' := SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) (by decide)
      (h' := pairFace_mem_reflectFaces (α := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (by decide) (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide)
          (by decide) (by decide)))]
    exact isIso_ofEdge_reverse h.left
  · unfold capBox toCorner
    refine Eq.trans ?_ ((pairValue_shiftedCorner y _ _
      (h' := pairFace_mem_mirror (by decide) (by decide))).trans
        (pairValue_congr y (α' := SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
          (h' := pairFace_mem_mirror (by decide) (by decide)) (by decide) rfl)).symm
    refine Eq.trans ?_ (pairValue_reflectReading z
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3))
      (α' := SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (by decide)
      (h := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide))
      (h' := pairFace_mem_reflectFaces (α := SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (by decide) (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide)
          (by decide) (by decide))))
    exact faceValue_precomp _ _ _ _
  · unfold capTop toCorner
    refine Eq.trans ?_ ((pairValue_shiftedCorner y _ _
      (h' := pairFace_mem_mirror (by decide) (by decide))).trans
        (pairValue_congr y (α' := SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide))
          (h' := pairFace_mem_mirror (by decide) (by decide)) (by decide) rfl)).symm
    refine Eq.trans ?_ (pairValue_reflectReading z
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      (α' := SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide)) (by decide)
      (h := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide))
      (h' := pairFace_mem_reflectFaces
        (α := SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (by decide) (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide)
          (by decide) (by decide))))
    exact faceValue_precomp _ _ _ _

/-- Reading backwards is natural in the diagram. -/
theorem reflectReading_postcomp {Y' : Local.Diagram 2} (s : Faces pairIndex) (φ : Y ⟶ Y') :
    mapSpace.postcomp (shape (reflectFaces 0 s)).toDiagram φ ≫ reflectReading 0 Y' s =
      reflectReading 0 Y s ≫
        mapSpace.postcomp (shape s).toDiagram (Functor.whiskerLeft (revDirections 0).op φ) := by
  simp only [reflectReading, Category.assoc]
  rw [← Category.assoc, ← mapSpace_precomp_postcomp, Category.assoc]
  refine congrArg (mapSpace.precomp (reflectShape 0 s).hom Y ≫ ·) ?_
  have h := mapSpace.postcomp_adjointIso ((revOpAdjunction 0).whiskerLeft SSet.{0})
    (shape s).toDiagram φ
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact h.symm

/-- **Maps of planes keep mirrored unit data.** -/
theorem mapπ₀_mem_mirrorUnitClasses {Y' : Local.Diagram 2} (φ : Y ⟶ Y') (hY : IsPlane Y)
    (hY' : IsPlane Y') {c : SSet.π₀ (mapSpace (shape (reflectFaces 0 pairOld)).toDiagram Y)}
    (hc : c ∈ mirrorUnitClasses hY) :
    SSet.mapπ₀ (mapSpace.postcomp _ φ) c ∈ mirrorUnitClasses hY' := by
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [mirrorUnitClasses, Set.mem_preimage, SSet.mapπ₀_mk, mk_mem_unitClasses_iff] at hc
  rw [mirrorUnitClasses, Set.mem_preimage, SSet.mapπ₀_mk, SSet.mapπ₀_mk, mk_mem_unitClasses_iff,
    ← NatTrans.comp_app_apply, reflectReading_postcomp]
  exact hc.postcomp _ hY'.reverse

/-- **Reflected old data with a unit extend uniquely to the mirrored configuration.** -/
theorem extendsOver_mirror_pair (hY : IsPlane Y) :
    Local.ExtendsOver Y
      (Local.classesOver Y (shapeMap (reflectFaces_mono 0 pairOld_le_long))
        (mirrorUnitClasses hY))
      (shapeMap reflectFaces_pairLong_le) := by
  have key : ∀ (t : Faces pairIndex) (e : reflectFaces 0 CobordismLow.Local.pairRegion = t),
      Local.ExtendsOver Y (Local.classesOver Y (shapeMap (reflectFaces_mono 0 pairOld_le_long))
        (mirrorUnitClasses hY)) (shapeMap ((reflectFaces_mono 0 pairLong_le).trans_eq e)) := by
    rintro t rfl
    exact extendsOver_reflect_pair hY
  exact key _ reflectFaces_pairRegion

end TangleGeneral.Values
