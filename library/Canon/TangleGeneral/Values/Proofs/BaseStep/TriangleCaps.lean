import Canon.TangleGeneral.Values.Proofs.BaseStep.SolidCaps
import Canon.TangleGeneral.Values.Proofs.BaseStep.BoundaryCorner

/-!
# The base of the caps of a solid from triangles

Theories on a boundary sphere give a triangle of the based fibre of a solid, whose short edges are
the two halves, and theories on the band a triangle of its bottom plane, whose long edge is the
value at the band.  The squares of the two halves then fill, over this triangle, a corner of the
bottom plane and one of it read backwards.  When these corners are universal caps, and the second
ones are all of them, a boundary with a universal cap is a lower half.

## Main definitions

* `TangleGeneral.Values.bottomPoint`, `reversePoint`: the base objects of the bottom planes.

## Main results

* `TangleGeneral.Values.comp_boundaryReading`
* `TangleGeneral.Values.IsSolid.isWeakEquivalence_capPairs_of_triangles`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  SSet.modelCategoryQuillen
open CobordismLow.Local (capPairs pairCorner cornerBoundary cornerBoundary_le cornerSides_le
  cornerLeft)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace componentsLift)
open CobordismGeneral.Values (consIndex)
open CartesianMonoidalCategory (lift comp_lift)

noncomputable section

namespace TangleGeneral.Values

section Natural

variable {Y : Local.Diagram 2} {y : NUpleSimplicialSpace.Obj Y} {M M' : SSet.{0}}

/-- A restriction of triangles keeps their outer vertices. -/
theorem comp_outer_vertices (f : M' ⟶ M) {τ : M ⟶ Y.obj (op (DualPart.cellIndex 2 0))}
    (h : ∀ v : Fin 2, τ ≫ Y.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint y _))
    (v : Fin 2) :
    (f ≫ τ) ≫ Y.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint y _) := by
  rw [Category.assoc, h, SSet.comp_const]

/-- **Boundaries from triangles are natural.** -/
theorem comp_boundaryReading (f : M' ⟶ M) (τ : M ⟶ Y.obj (op (DualPart.cellIndex 2 0)))
    (h : ∀ v : Fin 2, τ ≫ Y.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint y _)) :
    f ≫ boundaryReading τ h = boundaryReading (f ≫ τ) (comp_outer_vertices f h) := by
  refine hom_ext_based (y := y) outerBase_le_boundary topTriangle topTriangle_mem_cornerBoundary
    ?_ (boundaryReading_base _ _) ?_
  · rw [Category.assoc, boundaryReading_base, SSet.comp_const]
  · rw [Category.assoc, boundaryReading_faceEval, boundaryReading_faceEval]

/-- Values at a face are natural in the diagram. -/
theorem postcomp_faceEval {Y' : Local.Diagram 2} (φ : Y ⟶ Y')
    {s : Faces CobordismLow.Local.pairIndex}
    {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op CobordismLow.Local.pairIndex ⟶ J)
    (h : labelledFace f ∈ s) :
    (mapSpace.postcomp (shape s).toDiagram φ ≫ faceEval f h : _ ⟶ Y'.obj J) =
      faceEval f h ≫ φ.app J := by
  rw [faceEval, faceEval, ← Category.assoc, ← mapSpace_precomp_postcomp, Category.assoc,
    Category.assoc,
    mapSpace.postcomp_evalCorep]

end Natural

variable (X : Local.Diagram 3) (p : NUpleSimplicialSpace.Obj X)

/-- The base object of the bottom plane. -/
def bottomPoint : NUpleSimplicialSpace.Obj (bottomPlane X) :=
  (X.map (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) p

/-- The base object of the bottom plane read backwards. -/
def reversePoint : NUpleSimplicialSpace.Obj (Values.reverse 1 (bottomPlane X)) :=
  (X.map (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) p

variable {X p}

/-- Restrictions of the degenerate points at an object. -/
theorem map_toZero_app {A : Fin 3 → SimplexCategory} {B : (Fin 3 → SimplexCategory)ᵒᵖ}
    (a : op A ⟶ B) :
    (X.map a).app (op ⦋0⦌) ((X.map (toZero A).op).app (op ⦋0⦌) p) =
      (X.map (toZero B.unop).op).app (op ⦋0⦌) p := by
  rw [← NatTrans.comp_app_apply, ← X.map_comp]
  exact congrArg (fun t ↦ (X.map t).app (op ⦋0⦌) p) (Quiver.Hom.unop_inj
    (funext fun i ↦ SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The degenerate points of the bottom plane. -/
theorem objPoint_bottomPoint (J : (Fin 2 → SimplexCategory)ᵒᵖ) :
    objPoint (bottomPoint X p) J =
      (X.map (toZero ((appendZeroFunctor 2 1).obj J.unop)).op).app (op ⦋0⦌) p :=
  map_toZero_app _

/-- The degenerate points of the bottom plane read backwards. -/
theorem objPoint_reversePoint (J : (Fin 2 → SimplexCategory)ᵒᵖ) :
    objPoint (reversePoint X p) J =
      (X.map (toZero ((appendZeroFunctor 2 1).obj J.unop)).op).app (op ⦋0⦌) p :=
  map_toZero_app _

/-- The base loop is the base object as an edge. -/
theorem const_loopVertex (M : SSet.{0}) :
    (SSet.const (objPoint (loopPoint X p) (op (DualPart.cellIndex 0 0))) : M ⟶ _) ≫
        loopVertex X p =
      SSet.const (objPoint (reversePoint X p) (op (DualPart.cellIndex 1 0))) := by
  rw [SSet.const_comp, objPoint_reversePoint]
  refine congrArg SSet.const ?_
  refine (NatTrans.comp_app_apply _ _ _ _).trans ?_
  exact (congrArg ((planeVertex X).app (op ⦋0⦌)) (map_toZero_app (p := p)
    ((consIndex ⦋1⦌ 2).op.map (toZero (DualPart.cellIndex 0 0)).op))).trans (map_toZero_app _)

/-- The degenerate side. -/
theorem sideBase_eq : sideBase X p = objPoint (reversePoint X p) (op (DualPart.cellIndex 0 1)) :=
  (objPoint_reversePoint _).symm

/-- The sides of squares of loops are the base. -/
theorem planeSide_loop {M : SSet.{0}} (e : M ⟶ (loopFibre X p).obj (op (DualPart.cellIndex 1 0)))
    (v : Fin 2) :
    e ≫ (loopSub X p).ι.app _ ≫ (endMap X v).app _ ≫ planeSide X = SSet.const (sideBase X p) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  simp only [NatTrans.comp_app_apply]
  erw [endMap_loop, map_objValue]
  rfl

variable (X) in
/-- The targets of squares of loops in the bottom plane are their second ends. -/
theorem planeSquare_bottom_target :
    planeSquare X ≫ (bottomPlane X).map squareTarget =
      X.map ((consIndex ⦋1⦌ 2).op.map (edgeEnd 1)) ≫ planeVertex X :=
  map_eqToHom_comp X _ _ _ _ fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
      fin_cases x <;> rfl))

variable (X) in
/-- Their sources are their first ends. -/
theorem planeSquare_bottom_source :
    planeSquare X ≫ (bottomPlane X).map squareSource =
      X.map ((consIndex ⦋1⦌ 2).op.map (edgeEnd 0)) ≫ planeVertex X :=
  map_eqToHom_comp X _ _ _ _ fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
      fin_cases x <;> rfl))

variable (X) in
/-- Their sides in the bottom plane are their ends in the first direction. -/
theorem planeSquare_bottom_side (v : Fin 2) :
    planeSquare X ≫ (bottomPlane X).map (squareSide v) =
      (endMap X v).app (op (DualPart.cellIndex 1 0)) ≫ planeSide X :=
  map_eqToHom_comp X _ _ _ _ fun i ↦ by
    fin_cases i <;> fin_cases v <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun x ↦ by fin_cases x <;> rfl))

variable (X p) in
/-- An edge of the based fibre as a square of the bottom plane. -/
def lowerSquare : (loopFibre X p).obj (op (DualPart.cellIndex 1 0)) ⟶
    (bottomPlane X).obj (op (DualPart.cellIndex 1 1)) :=
  loopSquare X p

variable (X p) in
/-- An object of the based fibre as an edge of the bottom plane. -/
def lowerVertex : (loopFibre X p).obj (op (DualPart.cellIndex 0 0)) ⟶
    (bottomPlane X).obj (op (DualPart.cellIndex 1 0)) :=
  loopVertex X p

/-- An end of a square of loops is an end of the loop. -/
theorem loopSquare_end {g : (Values.reverse 1 (bottomPlane X)).obj (op (DualPart.cellIndex 1 1)) ⟶
      (Values.reverse 1 (bottomPlane X)).obj (op (DualPart.cellIndex 1 0))} {i : Fin 2}
    (e : planeSquare X ≫ g = X.map ((consIndex ⦋1⦌ 2).op.map (edgeEnd i)) ≫ planeVertex X) :
    loopSquare X p ≫ g = (loopFibre X p).map (edgeEnd i) ≫ loopVertex X p :=
  (Category.assoc _ _ _).trans ((congrArg ((loopSub X p).ι.app _ ≫ ·) e).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ planeVertex X)
      ((loopSub X p).ι.naturality (edgeEnd i)).symm).trans (Category.assoc _ _ _))))

/-- The sides of a square of loops are the base. -/
theorem loopSquare_base {M : SSet.{0}}
    {g : (Values.reverse 1 (bottomPlane X)).obj (op (DualPart.cellIndex 1 1)) ⟶
      (Values.reverse 1 (bottomPlane X)).obj (op (DualPart.cellIndex 0 1))} {v : Fin 2}
    (e : planeSquare X ≫ g = (endMap X v).app (op (DualPart.cellIndex 1 0)) ≫ planeSide X)
    (f : M ⟶ (loopFibre X p).obj (op (DualPart.cellIndex 1 0))) :
    f ≫ loopSquare X p ≫ g = SSet.const (sideBase X p) :=
  (congrArg (f ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg ((loopSub X p).ι.app _ ≫ ·) e))).trans (planeSide_loop f v)

/-- The triangle of a band read backwards has the same outer vertices. -/
theorem reverse_outer_vertices {M : SSet.{0}}
    {τ : M ⟶ (bottomPlane X).obj (op (DualPart.cellIndex 2 0))}
    (h : ∀ v : Fin 2, τ ≫ (bottomPlane X).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (bottomPoint X p) _)) (v : Fin 2) :
    τ ≫ (Values.reverse 1 (bottomPlane X)).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (reversePoint X p) _) := by
  refine (congrArg (fun f ↦ τ ≫ (bottomPlane X).map f) (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
      fin_cases x; rfl))))).trans ((h v).trans ?_)
  exact congrArg SSet.const ((objPoint_bottomPoint _).trans (objPoint_reversePoint _).symm)

/-- The long edge read backwards is the long edge. -/
theorem reverse_triangleEdge :
    (Values.reverse 1 (bottomPlane X)).map (triangleEdge 1) =
      (bottomPlane X).map (triangleEdge 1) :=
  congrArg (bottomPlane X).map (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
      fin_cases x <;> rfl))))

variable {N MU MV MW K : SSet.{0}} [SSet.KanComplex N] [SSet.KanComplex MU] [SSet.KanComplex MV]
  [SSet.KanComplex MW]

/-- **The base of the caps of a solid from triangles.**  A boundary with a universal cap of the
based fibre is a lower half when the corners over the triangles of the bands which have the
squares of lower halves are universal caps and the reversed ones of upper halves are exactly the
universal ones. -/
theorem IsSolid.isWeakEquivalence_capPairs_of_triangles (hX : IsSolid X) (hA : AdmitsAdjoints 2 X)
    {τ : N ⟶ (loopFibre X p).obj (op (DualPart.cellIndex 2 0))}
    (hτ : ∀ v : Fin 2, τ ≫ (loopFibre X p).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (loopPoint X p) _))
    {u : MU ⟶ MW} [Fibration u] {s : MV ⟶ MW}
    {eL : MU ⟶ (loopFibre X p).obj (op (DualPart.cellIndex 1 0))}
    {eR : MV ⟶ (loopFibre X p).obj (op (DualPart.cellIndex 1 0))}
    {eW : MW ⟶ (loopFibre X p).obj (op (DualPart.cellIndex 0 0))}
    (hL : eL ≫ (loopFibre X p).map (edgeEnd 0) = SSet.const (objPoint (loopPoint X p) _))
    (hR : eR ≫ (loopFibre X p).map (edgeEnd 1) = SSet.const (objPoint (loopPoint X p) _))
    (hu : eL ≫ (loopFibre X p).map (edgeEnd 1) = u ≫ eW)
    (hs : eR ≫ (loopFibre X p).map (edgeEnd 0) = s ≫ eW)
    {ψ : N ⟶ pullback u s} (hψ : Canon.IsWeakEquivalence ψ)
    (hτl : τ ≫ (loopFibre X p).map (triangleEdge 2) = (ψ ≫ pullback.fst _ _) ≫ eL)
    (hτr : τ ≫ (loopFibre X p).map (triangleEdge 0) = (ψ ≫ pullback.snd _ _) ≫ eR)
    {τW : MW ⟶ (bottomPlane X).obj (op (DualPart.cellIndex 2 0))}
    (hτW : ∀ v : Fin 2, τW ≫ (bottomPlane X).map (triangleVertex (![0, 2] v)) =
      SSet.const (objPoint (bottomPoint X p) _))
    (hlong : τW ≫ (bottomPlane X).map (triangleEdge 1) = eW ≫ lowerVertex X p)
    (hlow : ∀ c : MU ⟶ mapSpace (shape pairCorner).toDiagram (bottomPlane X),
      c ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ = u ≫ boundaryReading τW hτW →
      c ≫ faceEval squareFace squareFace_mem =
        eL ≫ lowerSquare X p →
      ∀ z, SSet.π₀.mk (c.app (op ⦋0⦌) z) ∈ capClasses hX.isPlane_bottomPlane)
    (hupp : ∀ ρ : MV ⟶ pullback (boundaryReading (Y := Values.reverse 1 (bottomPlane X)) τW
        (reverse_outer_vertices hτW)) (reverseBoundaryMap X),
      ρ ≫ pullback.fst _ _ = s →
      ρ ≫ pullback.snd _ _ ≫ faceEval squareFace squareFace_mem = eR ≫ loopSquare X p →
      ∃ h, Canon.IsWeakEquivalence (componentsLift
        (SSet.mapπ₀ (pullback.snd (boundaryReading (Y := Values.reverse 1 (bottomPlane X)) τW
            (reverse_outer_vertices hτW))
          (reverseBoundaryMap X)) ⁻¹' capClasses hX.isPlane_bottomPlane.reverse_snd) ρ h))
    {evL : MU ⟶ K} (hevL : Canon.IsWeakEquivalence evL) :
    Canon.IsWeakEquivalence
      ((capPairs (boundaryReading τ hτ)
          (mapSpace.precomp (shapeMap cornerBoundary_le) (loopFibre X p))
        (capClasses (hX.isPlane_loopFibre p))).ι ≫ pullback.fst _ _ ≫
          ψ ≫ pullback.fst u s ≫ evL) := by
  obtain ⟨cL, hcL₁, hcL₂⟩ := exists_boundaryCorner (y := bottomPoint X p) (u ≫ τW)
    (comp_outer_vertices u hτW) (eL ≫ lowerSquare X p)
    ((Category.assoc _ _ _).trans ((congrArg (eL ≫ ·)
      (loopSquare_end (planeSquare_bottom_target X))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ loopVertex X p) hu).trans
        ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) hlong.symm).trans
          (Category.assoc _ _ _).symm))))))
    ((Category.assoc _ _ _).trans ((congrArg (eL ≫ ·)
      (loopSquare_end (planeSquare_bottom_source X))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ loopVertex X p) hL).trans
        ((const_loopVertex MU).trans (congrArg SSet.const
          ((objPoint_reversePoint _).trans (objPoint_bottomPoint _).symm)))))))
    (fun v ↦ (Category.assoc _ _ _).trans ((loopSquare_base (planeSquare_bottom_side X v) eL).trans
      (congrArg SSet.const ((sideBase_eq (p := p)).trans
        ((objPoint_reversePoint _).trans (objPoint_bottomPoint _).symm)))))
  rw [← comp_boundaryReading u τW hτW] at hcL₁
  have hW := reverse_outer_vertices hτW
  obtain ⟨cU, hcU₁, hcU₂⟩ := exists_boundaryCorner (y := reversePoint X p) (s ≫ τW)
    (comp_outer_vertices (Y := Values.reverse 1 (bottomPlane X)) s hW) (eR ≫ loopSquare X p)
    ((Category.assoc _ _ _).trans ((congrArg (eR ≫ ·)
      (loopSquare_end (planeSquare_target X))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ loopVertex X p) hs).trans
        ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
          ((congrArg (τW ≫ ·) reverse_triangleEdge).trans hlong).symm).trans
          (Category.assoc _ _ _).symm))))))
    ((Category.assoc _ _ _).trans ((congrArg (eR ≫ ·)
      (loopSquare_end (planeSquare_source X))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ loopVertex X p) hR).trans
        (const_loopVertex MV)))))
    (fun v ↦ (Category.assoc _ _ _).trans ((loopSquare_base (planeSquare_side X v) eR).trans
      (congrArg SSet.const sideBase_eq)))
  rw [← comp_boundaryReading (Y := Values.reverse 1 (bottomPlane X)) s τW hW] at hcU₁
  let ρL := pullback.lift u cL hcL₁.symm
  let ρU := pullback.lift (g := reverseBoundaryMap X) s cU hcU₁.symm
  obtain ⟨hmU, hwU⟩ := hupp ρU (pullback.lift_fst _ _ _) (by
    rw [pullback.lift_snd_assoc, hcU₂])
  refine IsSolid.isWeakEquivalence_capPairs hX hA (boundaryReading τ hτ) hL hR hu hs hψ ?_
    (gL := boundaryReading τW hτW) ρL (pullback.lift_fst _ _ _) ?_ ?_
    (gU := boundaryReading (Y := Values.reverse 1 (bottomPlane X)) τW hW) ρU
    (pullback.lift_fst _ _ _) hwU ?_ ?_ ?_ hevL rfl
  · rw [boundaryReading_sides (eT := τ) hτ (a := ψ ≫ pullback.fst _ _) (b := ψ ≫ pullback.snd _ _)
      hL hR hu hs
      (by rw [Category.assoc, Category.assoc, pullback.condition]) hτl hτr]
    refine Eq.subst (motive := fun f ↦ Canon.IsHomotopic _ f) ?_ rfl
    refine (isPullback_cornerSides _).hom_ext ?_ ?_
    · exact ((sidesReading_left _ _ _ _ _).trans (Category.assoc _ _ _)).trans
        (((congrArg (ψ ≫ ·) (sidesReading_left hL hR hu hs pullback.condition)).symm.trans
          (Category.assoc _ _ _).symm))
    · exact ((sidesReading_right _ _ _ _ _).trans (Category.assoc _ _ _)).trans
        (((congrArg (ψ ≫ ·) (sidesReading_right hL hR hu hs pullback.condition)).symm.trans
          (Category.assoc _ _ _).symm))
  · rw [pullback.lift_snd]
    exact hlow cL hcL₁ hcL₂
  · refine (pullback.lift_snd_assoc _ _ _ _).trans (hcL₂.trans ?_)
    refine ((congrArg (· ≫ _) lowerReading_faceEval).symm.trans (Category.assoc _ _ _)).trans
      (congrArg (lowerReading eL hL ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (postcomp_faceEval (loopSub X p).ι (topEdge 1 2 (by decide))
        topEdge_mem_cornerLeft).symm).trans (Category.assoc _ _ _))
  · rw [pullback.lift_snd_assoc, hcU₂]
  · refine (boundaryReading_boundarySides (Y := Values.reverse 1 (bottomPlane X)) τW hW).trans
      (Eq.symm ?_)
    have hmid : bandReading (loopPoint X p) eW ≫ faceEval midVertex midVertex_mem ≫ loopVertex X p =
        τW ≫ (Values.reverse 1 (bottomPlane X)).map (triangleEdge 1) :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) bandReading_faceEval)).trans
        ((congrArg (τW ≫ ·) reverse_triangleEdge).trans hlong).symm
    have houter : bandReading (loopPoint X p) eW ≫ faceEval outerVertex outerVertex_mem =
        SSet.const (objPoint (loopPoint X p) _) := by
      have hm : labelledFace outerVertex ∈ (cornerLeft ⊓ rightEdge) ⊓ outerBase :=
        ⟨outerVertex_mem, mem_outerBase_of_rightEdge outerVertex_mem.2 fun h ↦ by
          obtain ⟨q, hq⟩ := (mem_labelledFace_iff outerVertex 0 2).1 h
          exact absurd hq (by revert q; decide)⟩
      rw [← precomp_shapeMap_faceEval inf_le_left outerVertex hm, ← Category.assoc,
        bandReading_base, faceEval, ← Category.assoc, SSet.const_comp, precomp_constVertex,
        const_constVertex_evalCorep]
    have hout : bandReading (loopPoint X p) eW ≫ faceEval outerVertex outerVertex_mem ≫
        loopVertex X p = SSet.const (objPoint (reversePoint X p) _) :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) houter)).trans (const_loopVertex MW)
    rw [endsToSides, comp_lift]
    congr 1 <;> (erw [comp_lift]; congr 1)
    all_goals exact (SSet.comp_const _ _).trans (congrArg SSet.const sideBase_eq)
  · intro o
    exact (boundaryTop_boundaryReading (Y := Values.reverse 1 (bottomPlane X)) τW hW o).trans
      (boundaryTop_boundaryReading τW hτW o).symm

end TangleGeneral.Values

end
