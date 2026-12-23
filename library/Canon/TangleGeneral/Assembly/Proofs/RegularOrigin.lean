import Canon.TangleGeneral.Assembly.Proofs.RegularReading
import Canon.TangleGeneral.Pointed.Proofs.Origin
import Canon.TangleGeneral.Slices.Proofs.RegularTheories

/-!
# The value at the label of the origin

The theories at the label of the framed point are the theories on the tangles labelled by the
paths to the base plane.  They restrict to the point with the constant path, that is, to maps out
of the cell one direction up which are constant on its boundary.  Through them the value of a
theory without critical points is its value at the framed point.

## Main definitions

* `TangleGeneral.originPlanes k n`: the planes of the label of the origin.
* `TangleGeneral.regularToPoint C x`: restriction to the label of the origin.
* `TangleGeneral.regularToCell C x`: the value at the point.

## Main results

* `TangleGeneral.regularLabelled_toCell`: it is restriction to the attached cell.
-/

open CategoryTheory Simplicial Opposite Limits
open HigherCat HigherTangle
open Canon (mapSpace)
open TangleGeneral.Slices (labelPlane pointLabel containsBase_regularSub
  adjointIso_inv_precomp_forget adjointIso_inv_ofHom_constAt constPoint_eq_const)
open TangleGeneral.DimensionOne (constFibre constFibreι constFibreMap constFibreMap_ι)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

/-- The adjunction commutes with restriction. -/
theorem adjointIso_hom_precomp {N : ℕ} {X Y : Local.Diagram N} (α : X ⟶ Y)
    (Z : Local.Diagram (N + 1)) :
    mapSpace.precomp α ((appendZeroFunctor N 1).op ⋙ Z) ≫
        (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) X Z).hom =
      (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) Y Z).hom ≫
        mapSpace.precomp (extendHom α) Z := by
  rw [← cancel_epi (mapSpace.adjointIso ((appendInitAdjunction N).whiskerLeft SSet.{0}) Y Z).inv,
    ← Category.assoc, adjointIso_inv_precomp_forget, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]

variable {k n : ℕ}

variable (k n) in
/-- The planes of the label of the origin. -/
abbrev originPlanes : C(PUnit, Descent.Planes 0 k n) :=
  (labelPlane 0 k n).comp (ContinuousMap.const PUnit (pointLabel 0 k n))

variable (k n) in
/-- The constant path at the label of the origin. -/
def originPath : Labels.PathSpace (originPlanes k n) :=
  ⟨(PUnit.unit, ContinuousMap.const _ (basePoint 0 k n)), rfl⟩

/-- The constant path starts at the base plane. -/
theorem pathStart_originPath : Labels.pathStart _ (originPath k n) = basePoint 0 k n :=
  rfl

variable (C : Local.Diagram (k + n + 1)) (x : NUpleSimplicialSpace.Obj C)

/-- Restriction of theories to the label of the origin. -/
def regularToPoint : Descent.theories (truncatedBase C x) (labelPlane 0 k n) ⟶
    Descent.theories (truncatedBase C x) (originPlanes k n) :=
  Descent.restrictTheories _ (ContinuousMap.const PUnit (pointLabel 0 k n)) fun _ ↦ rfl

/-- **The value at the point**: maps out of the cell constant at the object on its boundary. -/
def regularToCell : Descent.theories (truncatedBase C x) (originPlanes k n) ⟶
    constFibre (C := C) (representableBoundaryι.{0} (cellIndex (k + n + 1) k)) x :=
  pullback.map _ _ _ _
    (mapSpace.precomp (Labels.labelledPointMap _ (originPath k n) pathStart_originPath) _ ≫
      (mapSpace.adjointIso ((appendInitAdjunction (k + n)).whiskerLeft SSet.{0}) _ _).hom ≫
        mapSpace.precomp (cellForget (Nat.le_add_right k n)).inv _)
    (𝟙 Δ[0])
    (mapSpace.precomp (representableBoundaryι (cellIndex (k + n) k) ≫
        representable.desc (Tang.pointIntervals k n)) _ ≫
      (mapSpace.adjointIso ((appendInitAdjunction (k + n)).whiskerLeft SSet.{0}) _ _).hom ≫
        mapSpace.precomp (boundaryForget (Nat.le_add_right k n)).inv _)
    (by
      have h : representableBoundaryι (cellIndex (k + n + 1) k) ≫
          (cellForget (Nat.le_add_right k n)).inv =
            (boundaryForget (Nat.le_add_right k n)).inv ≫
              extendHom (representableBoundaryι (cellIndex (k + n) k)) := by
        rw [Iso.comp_inv_eq, Category.assoc, cellForget_comm, Iso.inv_hom_id_assoc]
      have h₁ : mapSpace.precomp (cellForget (Nat.le_add_right k n)).inv
            (Canon.InjectiveReplacement.obj C) ≫
          mapSpace.precomp (representableBoundaryι (cellIndex (k + n + 1) k)) _ =
            mapSpace.precomp (extendHom (representableBoundaryι (cellIndex (k + n) k))) _ ≫
              mapSpace.precomp (boundaryForget (Nat.le_add_right k n)).inv _ := by
        rw [← mapSpace.precomp_comp, h, mapSpace.precomp_comp]
      have h₂ : mapSpace.precomp (Labels.labelledPointMap _ (originPath k n) pathStart_originPath)
            ((appendZeroFunctor (k + n) 1).op ⋙ Canon.InjectiveReplacement.obj C) ≫
          mapSpace.precomp (representableBoundaryι (cellIndex (k + n) k)) _ =
            mapSpace.precomp (Labels.emptyLabelled (Labels.pathStart (originPlanes k n))) _ ≫
              mapSpace.precomp (representableBoundaryι (cellIndex (k + n) k) ≫
                representable.desc (Tang.pointIntervals k n)) _ := by
        rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp,
          Labels.cellBoundary_labelledPointMap]
      rw [Category.assoc, Category.assoc, h₁,
        ← Category.assoc (mapSpace.adjointIso _ (representable (cellIndex (k + n) k)) _).hom,
        ← adjointIso_hom_precomp, Category.assoc, reassoc_of% h₂])
    (by
      have hf : ∀ {A : Local.Diagram (k + n)} (f : A ⟶ HigherBord.IntN (k + n)),
          f ≫ truncatedBase C x = NUpleSimplicialSpace.constAt A (truncationBase
            (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x)) :=
        fun f ↦ NUpleSimplicialSpace.comp_constAt f _
      rw [Category.id_comp, constPoint_eq_const, ← Category.assoc, SSet.const_comp,
        mapSpace.precomp_ofHom, hf, ← Category.assoc, SSet.const_comp]
      erw [← adjointIso_inv_ofHom_constAt]
      rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, SSet.const_comp]
      exact congrArg SSet.const ((mapSpace.precomp_ofHom _ _).trans
        (congrArg mapSpace.ofHom (NUpleSimplicialSpace.comp_constAt _ _))))

/-- The label with the constant path before it is the label of the origin. -/
theorem absorbPath_originPath :
    Slices.absorbPath _ _ (Labels.pathMap (ContinuousMap.const PUnit (pointLabel 0 k n))
      (fun _ ↦ rfl) (originPath k n)) = pointLabel 0 k n := by
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
  change (if _ then _ else _) = _
  split_ifs
  · exact (pointLabel 0 k n).2.1.symm
  · rfl

/-- The framed point with one label, followed by absorbing its path, is the point with the label
of the origin. -/
theorem labelledPointMap_absorbPath :
    (Labels.labelledPointMap _ (originPath k n) pathStart_originPath ≫
      Labels.Labelled.map (a := Labels.pathStart (originPlanes k n))
        (a' := Labels.pathStart (labelPlane 0 k n))
        (Labels.pathMap (ContinuousMap.const PUnit (pointLabel 0 k n)) fun _ ↦ rfl) fun _ ↦ rfl) ≫
      Labels.Labelled.map (Slices.absorbPath _ _) (Slices.slicedPlane_absorbPath _ _) =
        Labels.labelledPointMap (labelPlane 0 k n) (pointLabel 0 k n) rfl := by
  refine (congrArg (· ≫ _) (Labels.labelledPointMap_map _ _ _ _)).trans
    ((Labels.labelledPointMap_map _ _ _ _).trans ?_)
  congr 1
  exact absorbPath_originPath

/-- Reading at the point with the label of the origin, one direction up, is restriction to the
framed point. -/
theorem toRegular_point (Z : Local.Diagram (k + n + 1)) :
    mapSpace.precomp (Slices.toRegular 0 k n) Z ≫
      (mapSpace.adjointIso ((appendInitAdjunction (k + n)).whiskerLeft SSet.{0}) _ Z).inv ≫
      mapSpace.precomp (Labels.labelledPointMap (labelPlane 0 k n) (pointLabel 0 k n) rfl)
        ((appendZeroFunctor (k + n) 1).op ⋙ Z) ≫
      (mapSpace.adjointIso ((appendInitAdjunction (k + n)).whiskerLeft SSet.{0}) _ Z).hom ≫
      mapSpace.precomp (cellForget (Nat.le_add_right k n)).inv Z =
    mapSpace.precomp
      (Pointed.pointDesc (Slices.isRegular_point (r := 0) (e := k) (n := n))) Z := by
  rw [reassoc_of% adjointIso_hom_precomp, Iso.inv_hom_id_assoc, ← mapSpace.precomp_comp,
    ← mapSpace.precomp_comp]
  refine congrArg (mapSpace.precomp · Z) ?_
  rw [Category.assoc, Iso.inv_comp_eq]
  exact Slices.extendHom_labelledPointMap_toRegular

/-- **The value of a theory at the point is its value at the framed point.** -/
theorem regularLabelled_toCell :
    regularLabelled 0 C x ≫ regularToPoint C x ≫ regularToCell C x =
      constFibreMap (g := (containsBase_regularSub (r := 0) (e := k) (n := n)).lift)
        (g' := representableBoundaryι (cellIndex (k + n + 1) k))
        (representableBoundaryι (cellIndex (k + (n + 1)) k) ≫
          representable.desc (Tang.pointIntervals k (n + 1)))
        (Pointed.pointDesc (Slices.isRegular_point (r := 0) (e := k) (n := n)))
        (Pointed.cellBoundary_pointDesc containsBase_regularSub Slices.isRegular_point) x := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [constFibreMap_ι]
  simp only [regularLabelled, regularToPoint, regularToCell, Slices.regularFibre,
    Slices.regularTheories, absorbTheories, Descent.restrictTheories, pullback.congrHom_hom,
    pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
  refine congrArg (constFibreι _ x ≫ ·)
    (Eq.trans ?_ (toRegular_point (Canon.InjectiveReplacement.obj C)))
  refine congrArg (mapSpace.precomp (Slices.toRegular 0 k n) _ ≫ ·) (congrArg (_ ≫ ·) ?_)
  simp only [← Category.assoc, ← mapSpace.precomp_comp, labelledPointMap_absorbPath]

end TangleGeneral
