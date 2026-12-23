import Canon.TangleGeneral.Values.Proofs.Exchange.Configurations
import Canon.TangleGeneral.Values.Proofs.Exports.Births

/-!
# The old data of an exchange under all maps

Let old data over the cube have, in the plane of the last two directions, degenerate regular boxes
and a corner joined to one which every map to the target makes a universal cap of the edge plane
of the solid.  Then every map puts them in the chosen components of unit data.

## Main results

* `TangleGeneral.Values.classesOver_cubeUnitClasses_eq_univ_of_solid`: **every map puts the old
  data of an exchange in the chosen components.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismGeneral.Values (consIndex)
open CobordismGeneral.Generation (cubeOld)
open CobordismLow.DimensionTwo.DualPart (pairFace_mem pairFace_mem_old)
open TangleGeneral.Local (classesOver)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Changing the target along an equality of the indices, after a map. -/
theorem comp_whiskerLeft_eqToHom {n m : ℕ} {F G : (Fin n → SimplexCategory) ⥤
      (Fin m → SimplexCategory)} (e : F = G) {W : Local.Diagram n} {Y Z : Local.Diagram m}
    (c : W ⟶ F.op ⋙ Y) (φ : Y ⟶ Z) :
    (c ≫ Functor.whiskerLeft F.op φ) ≫ eqToHom (congrArg (fun F => F.op ⋙ Z) e) =
      (c ≫ eqToHom (congrArg (fun F => F.op ⋙ Y) e)) ≫ Functor.whiskerLeft G.op φ := by
  subst e
  simp

variable {j : ℕ} {Y Z : Local.Diagram (j + 3)}

/-- **Every map puts the old data of an exchange in the chosen components.** Their regular boxes
are degenerate, and their corner is joined to one which every map makes a universal cap of the
edge plane of the solid. -/
theorem classesOver_cubeUnitClasses_eq_univ_of_solid (hY : IsPlane (plane (j + 1) Z))
    (hZ : IsSolid (solid j Z)) {u : (shape (cubeOld (j + 1))).toDiagram ⟶ Y}
    {w : (shape CobordismLow.Local.pairOld).toDiagram ⟶ plane (j + 1) Y}
    (hw : mapSpace.ofHom w = (cubeReading (j + 1) (cubeFaces_pairOld_le _) Y).app (op ⦋0⦌)
      (mapSpace.ofHom u))
    (hleft : IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide)))
    (hright : IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide)))
    {c : (shape CobordismLow.Local.pairCorner).toDiagram ⟶ edgePlane (solid j Y)}
    (hc : SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom (edgePlane_solid j Y))) =
      SSet.π₀.mk (mapSpace.ofHom (shapeMap CobordismLow.Local.pairCorner_le_old ≫ w)))
    (hcap : ∀ φ : Y ⟶ Z, SSet.π₀.mk (mapSpace.ofHom (c ≫
      Functor.whiskerLeft (consIndex (.mk 1) 2 ⋙ solidIndex j).op φ)) ∈
        capClasses hZ.isPlane_edgePlane) :
    classesOver Z u (cubeUnitClasses hY) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  obtain ⟨φ, rfl⟩ := Canon.mapSpace.ofHom_surjective y
  rw [Local.mk_mem_classesOver, mk_mem_cubeUnitClasses_iff, Canon.mapSpace.precomp_ofHom,
    ← Canon.mapSpace.postcomp_ofHom u φ, ← NatTrans.comp_app_apply, cubeReading_postcomp,
    NatTrans.comp_app_apply, ← hw, Canon.mapSpace.postcomp_ofHom]
  refine IsUnitData.of_corner (isInvertibleBox_of_member w _ hY hleft)
    (isInvertibleBox_of_member w _ hY hright) (mk_mem_capClasses_iff.1 ?_)
  rw [Canon.mapSpace.precomp_ofHom, ← Category.assoc]
  have h := mem_capClasses_plane_of_solid hY hZ (hcap φ)
  rw [SSet.mapπ₀_mk, Canon.mapSpace.postcomp_ofHom] at h
  have e := congrArg (SSet.mapπ₀ (mapSpace.postcomp (shape CobordismLow.Local.pairCorner).toDiagram
    (Functor.whiskerLeft (planeIndex (j + 1)).op φ))) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.postcomp_ofHom,
    Canon.mapSpace.postcomp_ofHom] at e
  exact e ▸ (comp_whiskerLeft_eqToHom (planeIndex_succ j).symm c φ ▸ h)

end TangleGeneral.Values
