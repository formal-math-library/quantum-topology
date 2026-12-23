import Canon.TangleGeneral.Values.Proofs.BaseStep.CapMembership
import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.BandCorner
import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.HalfSquares
import Canon.TangleGeneral.Values.Proofs.BaseStep.Recursion
import Canon.TangleGeneral.Values.Proofs.Model

/-!
# Corners of theories on the lower half

A corner over the triangle of the band with the square of the lower half has, in the target, the
values of the theory at the square and the triangle of the hemisphere's corner.  So it is the image
of the corner of a birth up to a path, and is a universal cap.

## Main results

* `TangleGeneral.Values.southSquare_eq_halfSquare`: the two squares agree.
* `TangleGeneral.Values.mk_mem_capClasses_lowerCorner`: **the membership.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- On maps of diagrams the value at a simplex is the image of the simplex. -/
theorem valueAt_ofHom {N : ℕ} {A Z : Local.Diagram N} {d : (Fin N → SimplexCategory)ᵒᵖ}
    (ζ : (A.obj d) _⦋0⦌) (f : A ⟶ Z) :
    (valueAt ζ Z).app (op ⦋0⦌) (mapSpace.ofHom f) = (f.app d).app (op ⦋0⦌) ζ := by
  refine congrArg ((f.app d).app (op ⦋0⦌)) ?_
  change (A.obj d).map _ ((A.map (𝟙 d)).app (op ⦋0⦌) ζ) = ζ
  rw [A.map_id, SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Maps read as values at a simplex have there the image of the simplex. -/
theorem app_eq_of_valueAt {N : ℕ} {M : SSet.{0}} {A Z : Local.Diagram N}
    {d : (Fin N → SimplexCategory)ᵒᵖ} {ζ : (A.obj d) _⦋0⦌} {f : M ⟶ mapSpace A Z}
    {g : M ⟶ Z.obj d} (h : g = f ≫ valueAt ζ Z) (z : M _⦋0⦌) {φ : A ⟶ Z}
    (hφ : mapSpace.ofHom φ = f.app (op ⦋0⦌) z) :
    g.app (op ⦋0⦌) z = (φ.app d).app (op ⦋0⦌) ζ := by
  rw [h, NatTrans.comp_app_apply, ← hφ, valueAt_ofHom]

section South

variable (c m : ℕ)

/-- **The square of the hemisphere's corner is that of the lower half.** -/
theorem southSquare_eq_halfSquare : southSquare c m = halfSquare c m := by
  let A := (halfSub c (m + 1 + 1) (southPole (m + 1 + 1))).toDiagram
  let u := (appendInitAdjunction (c + 1 + (m + 1 + 1))).unit.app
    (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)))
  let h : (planeIndex (c + 1 + m + 1)).obj (DualPart.cellIndex 1 0) =
      (appendZeroFunctor (c + 1 + m + 2) 1).obj
        ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)) :=
    (Functor.congr_obj (planeIndex_succ (c + 1 + m)) _).trans
      ((congrArg (solidIndex (c + 1 + m)).obj loopSquareIndex).trans (solidIndex_appendZero _ _))
  let a := eqToIso (congrArg op h)
  have e := map_indexIso A ((forgetTime (c + 1) (m + 1 + 1)).map a.hom)
    (eqToHom (forgetTime_planeIndex_edge c m) ≫ u)
  refine ((isIso_iff_bijective ((A.map u).app (op ⦋0⦌))).1 inferInstance).1 (Eq.trans ?_
    (map_lowerElement_halfSquare c m a))
  exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (e.trans (A.map_comp _ _)) (op ⦋0⦌))
    (lowerElement c (m + 1))).trans (NatTrans.comp_app_apply _ _ _ _)).symm

variable {c m} {X : Local.Diagram (c + 1 + (m + 1) + 2)} {x : NUpleSimplicialSpace.Obj X}
  {d : basedHalf c (m + 1) X x _ (bandSub_le_south c (m + 1 + 1)) ⟶
    mapSpace (shape pairCorner).toDiagram (bottomPlane (basedSolid (c + 1 + m) X x))}

/-- Its bottom and outer sides are the base. -/
theorem corner_outerBase (hd : d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
      restrictToBand c (m + 1) X x _ _ ≫
        boundaryReading (bandTriangle c m X x) (bandTriangle_base c m X x)) :
    d ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner)) _ =
      SSet.const (constVertex (shape outerBase).toDiagram
        (bottomPoint _ (basedSolidPoint (c + 1 + m) X x))) := by
  rw [show shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner) =
    shapeMap outerBase_le_boundary ≫ shapeMap cornerBoundary_le from rfl, mapSpace.precomp_comp,
    reassoc_of% hd, show boundaryReading (bandTriangle c m X x) (bandTriangle_base c m X x) ≫
      mapSpace.precomp (shapeMap outerBase_le_boundary) _ = SSet.const (constVertex _ _) from
        faceLift_base _ _ _ _ _, SSet.comp_const]

/-- In the truncation it is, up to a path, the image of the corner of a birth. -/
theorem exists_π₀_mk_lowerCorner (hd : d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
      restrictToBand c (m + 1) X x _ _ ≫
        boundaryReading (bandTriangle c m X x) (bandTriangle_base c m X x))
    (hd' : d ≫ faceEval squareFace squareFace_mem = lowerValue c (m + 1) X x ≫
      (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ (c + 1 + m) X x))).app _ ≫
        lowerSquare _ (basedSolidPoint (c + 1 + m) X x)) (z) :
    ∃ φ : (halfSub c (m + 1 + 1) (southPole (m + 1 + 1))).toDiagram ⟶
        (NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X,
      SSet.π₀.mk ((mapSpace.postcomp _ (bottomRead (c + 1 + m) X x)).app (op ⦋0⦌)
        (d.app (op ⦋0⦌) z)) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom
        (halfBirth c (m + 1) ≫ Functor.whiskerLeft (planeIndex (c + 1 + m)).op φ))) := by
  let R := strictTranspose (emptyBand c (m + 1 + 1) ≫ Local.Sub.homOfLE
    (bandSub_le_south c (m + 1 + 1))) X x ≫ pullback.fst _ _
  obtain ⟨φ, hφ⟩ := mapSpace.ofHom_surjective (R.app (op ⦋0⦌) z)
  refine ⟨φ, π₀_mk_eq_regionCorner_halfBirth φ _ ?_ ?_⟩
  · rw [← southSquare_eq_halfSquare]
    refine (faceEval_app_zero _ squareFace_mem _).symm.trans ?_
    exact app_eq_of_valueAt (f := R)
      ((lowerCorner_read hd hd').1.trans (Category.assoc _ _ _).symm) z hφ
  · rw [halfTriangle_eq]
    refine (faceEval_app_zero _ (cornerBoundary_le topTriangle_mem_cornerBoundary) _).symm.trans ?_
    exact app_eq_of_valueAt (f := R)
      ((lowerCorner_read hd hd').2.trans (Category.assoc _ _ _).symm) z hφ

/-- **Corners of theories on the lower half are universal caps.** -/
theorem mk_mem_capClasses_lowerCorner (hX : IsTangleTarget (c + 1) X)
    (hf : Canon.IsInjectivelyFibrant X)
    (hd : d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ = restrictToBand c (m + 1) X x _ _ ≫
      boundaryReading (bandTriangle c m X x) (bandTriangle_base c m X x))
    (hd' : d ≫ faceEval squareFace squareFace_mem = lowerValue c (m + 1) X x ≫
      (eqToHom (congrArg Sigma.fst (basedPlane_pointed_succ (c + 1 + m) X x))).app _ ≫
        lowerSquare _ (basedSolidPoint (c + 1 + m) X x))
    (hb : IsPlane (bottomPlane (basedSolid (c + 1 + m) X x))) (z) :
    SSet.π₀.mk (d.app (op ⦋0⦌) z) ∈ capClasses hb := by
  let X' := (NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X
  have hf' : Canon.IsInjectivelyFibrant X' :=
    hf.of_adjunction ((appendInitAdjunction (c + 1 + m + 2)).whiskerLeft SSet.{0})
  have hX' : IsTangleTarget (c + 1) X' :=
    IsTangleTarget.truncation (k := c + 1) (m := c + 1 + m + 2) hX
  have hj : c + 1 ≤ c + 1 + m + 1 := by omega
  obtain ⟨φ, e⟩ := exists_π₀_mk_lowerCorner hd hd' z
  refine mk_mem_capClasses_of_iso_of_births (j := c + 1 + m) (x := truncationBase X x) hf'
    hX'.isNFoldSegal (hX'.satisfiesCSS _ hj)
    (isAdjointable_plane_of_isTangleTarget (j := c + 1 + m) hX' hj)
    (isBirth_halfBirth (c := c) (m := m + 1)) isMirroredBirth_halfMirror π₀_mk_corner_halfBirths φ
    hb (bottomPlaneBasedSolidIso (c + 1 + m) X x) _ ?_ e
  refine precomp_outerBase_postcomp _ (bottomPlaneBasedSolidIso_point (c + 1 + m) X x) _ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (corner_outerBase hd) _) z).trans
    (const_app_vertex _ _)

end South

end TangleGeneral.Values

end
