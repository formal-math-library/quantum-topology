import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedCaps
import Canon.TangleGeneral.DimensionOne.Proofs.UniversalFibre
import Canon.TangleGeneral.Values.Proofs.Pointed.SquareCell

/-!
# Configurations with universal fillers at an aligned label

At an aligned label the boundary of the cell is read from based boundary data through the sides of
the square of the corner.  So configurations with a filler of the cell are configurations with a
based square, and those in the universal components are the endomorphisms by either point.

## Main definitions

* `TangleGeneral.DimensionOne.squareFillers`: configurations with a based square, as configurations
  with a filler of the cell.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_alignedPairs`: **values with universal fillers are
  those with universal based squares.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open TangleGeneral.Values
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {C : Local.Diagram (j + 2)} (hC : IsTangleTarget (j + 1) C)
  (x : NUpleSimplicialSpace.Obj C) {Y : SSet.{0}} (e : Y ⟶ boundaryData x)
  {β : Y ⟶ mapSpace (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)))
    (Canon.InjectiveReplacement.obj C)}
  (hβ : e ≫ basedShapeTrace (targetPlane C x) (targetPoint C x) cornerBase_le_boundary squareFace
      squareFace_mem ≫ traceToBoundary _ _ = β)

/-- Configurations with a based square, as configurations with a filler of the cell. -/
abbrev squareFillers :
    pullback (e ≫ basedShapeTrace (targetPlane C x) (targetPoint C x) cornerBase_le_boundary
      squareFace squareFace_mem)
      (basedFaceBoundary (targetPlane C x) (targetPoint C x) cornerBase_le_boundary squareFace
        squareFace_mem) ⟶
      pullback β (mapSpace.precomp (representableBoundaryι _)
        (Canon.InjectiveReplacement.obj C)) :=
  pullback.map _ _ _ _ (𝟙 Y) (squareToCell _ _) (traceToBoundary _ _)
    (by rw [Category.id_comp, Category.assoc, hβ]) (isPullback_squareToCell _ _).w

/-- Configurations with a based square are the configurations with a filler of the cell. -/
theorem isIso_squareFillers : IsIso (squareFillers x e hβ) := by
  let sq := (IsPullback.of_hasPullback
    (e ≫ basedShapeTrace (targetPlane C x) (targetPoint C x) cornerBase_le_boundary
      squareFace squareFace_mem)
    (basedFaceBoundary (targetPlane C x) (targetPoint C x) cornerBase_le_boundary squareFace
      squareFace_mem)).paste_vert (isPullback_squareToCell _ _)
  have hβ' : (e ≫ basedShapeTrace (targetPlane C x) (targetPoint C x) cornerBase_le_boundary
      squareFace squareFace_mem) ≫ traceToBoundary _ _ = β := (Category.assoc _ _ _).trans hβ
  have sq' : IsPullback _ _ β _ := hβ' ▸ sq
  have : squareFillers x e hβ = sq'.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst]
    · rw [pullback.lift_snd, IsPullback.isoPullback_hom_snd]
  rw [this]
  infer_instance

variable
  (P : Set (SSet.π₀ (pullback β (mapSpace.precomp (representableBoundaryι _)
    (Canon.InjectiveReplacement.obj C)) : SSet.{0})))
  (hP : SSet.mapπ₀ (squareFillers x e hβ) ⁻¹' P =
    SSet.mapπ₀ (toBasedCorner x e) ⁻¹' universalBasedClasses hC x)

include hP in
/-- A value of configurations with universal fillers, from the based square. -/
theorem isWeakEquivalence_alignedPairs (v : boundaryData x ⟶ kEnd (j + 1) C x)
    (h : Canon.IsWeakEquivalence ((componentsSubcomplex _
      (SSet.mapπ₀ (toBasedCorner x e) ⁻¹' universalBasedClasses hC x)).ι ≫
        pullback.fst _ _ ≫ e ≫ v)) :
    Canon.IsWeakEquivalence ((componentsSubcomplex _ P).ι ≫
      pullback.fst β _ ≫ e ≫ v) := by
  have := isIso_squareFillers x e hβ
  have := isIso_componentsLift (squareFillers x e hβ) P
  rw [← hP] at h
  have key : componentsLift P ((componentsSubcomplex _
      (SSet.mapπ₀ (squareFillers x e hβ) ⁻¹' P)).ι ≫ squareFillers x e hβ)
      (fun y ↦ by
        rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
        exact Canon.π₀_mk_mem_of_componentsSubcomplex _ y) ≫
      (componentsSubcomplex _ P).ι ≫ pullback.fst β _ ≫ e ≫ v =
      (componentsSubcomplex _ (SSet.mapπ₀ (squareFillers x e hβ) ⁻¹' P)).ι ≫
        pullback.fst _ _ ≫ e ≫ v := by
    rw [Canon.componentsLift_ι_assoc, Category.assoc, pullback.lift_fst_assoc,
      Category.assoc, Category.id_comp]
  rw [← key] at h
  convert (Canon.IsWeakEquivalence.of_isIso (inv (componentsLift P ((componentsSubcomplex _
      (SSet.mapπ₀ (squareFillers x e hβ) ⁻¹' P)).ι ≫ squareFillers x e hβ)
      (fun y ↦ by
        rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
        exact Canon.π₀_mk_mem_of_componentsSubcomplex _ y)))).comp h using 1
  rw [IsIso.inv_hom_id_assoc]

end TangleGeneral.DimensionOne
