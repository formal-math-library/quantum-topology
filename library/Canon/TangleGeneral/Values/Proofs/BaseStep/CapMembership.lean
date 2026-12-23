import Canon.TangleGeneral.Values.Proofs.BaseStep.BoundaryCorner
import Canon.TangleGeneral.Values.Proofs.Forced.Members
import Canon.TangleGeneral.Values.Proofs.Pointed.SolidReverse
import Canon.TangleGeneral.Values.Proofs.Pointed.UniversalDetection

/-!
# Corners over halves are universal caps when births have them

A corner of a based plane with the base at its bottom and outer sides has an idle bottom, so it is
universal as soon as it is universal in the plane.  There it is universal when, up to a path, it is
the image of the corner of a birth and of its mirror under a map into the target.  So a theory on
a half puts the corner of that half in the universal caps as soon as the half is, up to a path,
the corner of a birth in its own tangles.

## Main results

* `TangleGeneral.Values.precomp_outerBase_postcomp`, `mk_mem_capClasses_of_outerBase`,
  `mk_mem_capClasses_iff_of_outerBase`
* `TangleGeneral.Values.mk_mem_capClasses_basedPlane_of_births`
* `TangleGeneral.Values.mk_mem_capClasses_of_iso_of_births`: **the same read in an isomorphic
  plane**, such as the bottom plane of the based solid, forwards or backwards.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open CobordismLow.Local (pairCorner pairRegion)
open CobordismGeneral.Values (mirrorRegion)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- A corner based on its bottom and outer sides stays so along a map of planes. -/
theorem precomp_outerBase_postcomp {P P' : Local.Diagram 2} {p : NUpleSimplicialSpace.Obj P}
    {p' : NUpleSimplicialSpace.Obj P'} (g : P ⟶ P')
    (hp : (g.app (op (zeroIndex 2))).app (op ⦋0⦌) p = p')
    (y : (mapSpace (shape pairCorner).toDiagram P) _⦋0⦌)
    (hy : (mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner)) P).app
      _ y = constVertex (shape outerBase).toDiagram p) :
    (mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner)) P').app _
        ((mapSpace.postcomp _ g).app _ y) = constVertex (shape outerBase).toDiagram p' := by
  rw [← NatTrans.comp_app_apply, ← mapSpace_precomp_postcomp, NatTrans.comp_app_apply, hy,
    constVertex, constVertex, Canon.mapSpace.postcomp_ofHom]
  refine congrArg mapSpace.ofHom (NatTrans.ext (funext fun K ↦ ?_))
  subst hp
  change SSet.const _ ≫ g.app K = SSet.const _
  rw [SSet.const_comp]
  refine congrArg SSet.const ?_
  exact ((NatTrans.comp_app_apply _ _ _ _).symm.trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app (g.naturality (toZero K.unop).op) (op ⦋0⦌)) p)).trans
      (NatTrans.comp_app_apply _ _ _ _)

variable {j : ℕ} {T X : Local.Diagram (j + 2)} {x : NUpleSimplicialSpace.Obj X}
  (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
  (hC : SatisfiesCSS X (Fin.last (j + 1)))
  (hA : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j X)) f)

include hf hS hC hA in
/-- **A corner with the base on the bottom and the outer sides** is universal as soon as it is
universal in the plane. -/
theorem mk_mem_capClasses_of_outerBase
    (y : (mapSpace (shape pairCorner).toDiagram (basedPlane j X x)) _⦋0⦌)
    (hy : (mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner))
      (basedPlane j X x)).app _ y = constVertex (shape outerBase).toDiagram (basedPoint j X x))
    (h : SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl j X x)).app _ y) ∈
      capClasses (isPlane_plane hf hS hC)) :
    SSet.π₀.mk y ∈ capClasses (isPlane_basedPlane j x hf hS hC) := by
  refine mk_mem_capClasses_basedPlane j x hf hS hC hA y ?_ h
  obtain ⟨z, hz⟩ := isIdleEdge_bottom_of_outer (y := basedPoint j X x) (o := (mapSpace.precomp
      (shapeMap cornerLeft_le_pairCorner) (basedPlane j X x)).app _ y) outerBase_le_left (by
    rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp]
    exact hy)
  exact mem_image_capClasses_left _ (isAdjointable_basedPlane j x hf hS hC hA) _ hz

include hf hS hC hA in
/-- **Corners with the base on the bottom and the outer sides are universal exactly when they are
universal in the plane.** -/
theorem mk_mem_capClasses_iff_of_outerBase
    (y : (mapSpace (shape pairCorner).toDiagram (basedPlane j X x)) _⦋0⦌)
    (hy : (mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner))
      (basedPlane j X x)).app _ y = constVertex (shape outerBase).toDiagram (basedPoint j X x)) :
    SSet.π₀.mk y ∈ capClasses (isPlane_basedPlane j x hf hS hC) ↔
      SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl j X x)).app _ y) ∈
        capClasses (isPlane_plane hf hS hC) :=
  ⟨fun h ↦ (SSet.mapπ₀_mk _ y) ▸ π₀_mk_postcomp_mem_capClasses _ _ h,
    mk_mem_capClasses_of_outerBase hf hS hC hA y hy⟩

variable {w : (shape pairRegion).toDiagram ⟶ plane j T}
  {w' : (shape mirrorRegion).toDiagram ⟶ plane j T} (hw : IsBirth w) (hw' : IsMirroredBirth w')
  (e : SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ w')) =
    SSet.π₀.mk (regionCorner (mapSpace.ofHom w)))
  (φ : T ⟶ X)

include hf hS hC hA hw hw' e in
/-- **A based corner which is the image of the corner of a birth is universal**: births and their
mirrors with one corner force it. -/
theorem mk_mem_capClasses_basedPlane_of_births
    (y : (mapSpace (shape pairCorner).toDiagram (basedPlane j X x)) _⦋0⦌)
    (hy : (mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner))
      (basedPlane j X x)).app _ y = constVertex (shape outerBase).toDiagram (basedPoint j X x))
    (hyw : SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl j X x)).app _ y) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (w ≫ Functor.whiskerLeft (planeIndex j).op φ)))) :
    SSet.π₀.mk y ∈ capClasses (isPlane_basedPlane j x hf hS hC) :=
  mk_mem_capClasses_of_outerBase hf hS hC hA y hy
    (hyw ▸ (forced_of_births (Functor.whiskerLeft (planeIndex j).op φ) (isPlane_plane hf hS hC) hA
      hw hw' e).2)

include hf hS hC hA hw hw' e in
/-- **The same in an isomorphic plane.** -/
theorem mk_mem_capClasses_of_iso_of_births {P : Local.Diagram 2} (hP : IsPlane P)
    (i : P ≅ basedPlane j X x) (y : (mapSpace (shape pairCorner).toDiagram P) _⦋0⦌)
    (hy : (mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner))
      (basedPlane j X x)).app _ ((mapSpace.postcomp _ i.hom).app _ y) =
        constVertex (shape outerBase).toDiagram (basedPoint j X x))
    (hyw : SSet.π₀.mk ((mapSpace.postcomp _ (i.hom ≫ basedPlaneIncl j X x)).app _ y) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (w ≫ Functor.whiskerLeft (planeIndex j).op φ)))) :
    SSet.π₀.mk y ∈ capClasses hP := by
  rw [← preimage_postcomp_capClasses (hY := hP) (isPlane_basedPlane j x hf hS hC) i.hom_inv_id]
  refine Set.mem_preimage.2 ((SSet.mapπ₀_mk _ y).symm ▸ ?_)
  refine mk_mem_capClasses_basedPlane_of_births hf hS hC hA hw hw' e φ _ hy ?_
  rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.postcomp_comp]
  exact hyw

end TangleGeneral.Values

end
