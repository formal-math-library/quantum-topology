import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTriangleZero
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BottomValues

/-!
# The corner of a lower half, read in the truncation

A theory on a half, constant on empty tangles, is by transposition a map out of the half into the
truncation of the target.  A corner of the bottom plane of the based solid over the triangle of its
band, whose square is the value at the half, has in the plane of the truncation the square and the
triangle which are the values of this map at the half and at the doubly split middle face.

## Main results

* `TangleGeneral.Values.bottomRead_loopSquare`: **squares of loops, read in the truncation.**
* `TangleGeneral.Values.bandTriangle_read`, `bandTriangleZero_read`: **so are the triangles.**
* `TangleGeneral.Values.lowerCorner_read`: **the corner of a lower half, read in the truncation.**
* `TangleGeneral.Values.upperSquare_read`: **the square of an upper half, read in the truncation.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local TangleGeneral.Labels TangleGeneral.Slices
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le)
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The bottom plane of the based solid, read in the plane of the truncation. -/
def bottomRead (j : ℕ) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X) :
    bottomPlane (basedSolid j X x) ⟶ plane j ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) :=
  (bottomPlaneBasedSolidIso j X x).hom ≫
    basedPlaneIncl j ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) (truncationBase X x)

variable {j : ℕ} {A₀ A : Local.Diagram (j + 2)} {i : A₀ ⟶ A}

/-- **A value at an edge, as a square of loops in the bottom plane, is read in the truncation as
the value of the transposed maps at the corresponding square.** -/
theorem bottomRead_loopSquare {S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0)))}
    (z : (((initFunctor (j + 2)).op ⋙ A).obj
      (op ((planeIndex (j + 1)).obj (DualPart.cellIndex 1 0)))) _⦋0⦌)
    (g₀ : (cubeSides (j + 1) S).toDiagram ⟶ (initFunctor (j + 2)).op ⋙ A₀)
    (w : g₀ ≫ extendHom i = (cubeSides (j + 1) S).ι ≫ cubeElement (j + 1) z)
    (y : (A.obj (op ((planeIndex j).obj (DualPart.cellIndex 1 1)))) _⦋0⦌)
    (hy : ∀ a : op ((planeIndex (j + 1)).obj (DualPart.cellIndex 1 0)) ≅
      (appendZeroFunctor (j + 2) 1).op.obj (op ((planeIndex j).obj (DualPart.cellIndex 1 1))),
        (((initFunctor (j + 2)).op ⋙ A).map a.hom).app (op ⦋0⦌) z =
          (A.map ((appendInitAdjunction (j + 2)).unit.app _)).app (op ⦋0⦌) y)
    (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X) :
    (basedValue S (cubeElement (j + 1) z) g₀ w X x ≫ (eqToHom (basedPlane_succ j X x)).app _) ≫
        loopSquare (basedSolid j X x) (basedSolidPoint j X x) ≫
          (bottomRead j X x).app (op (DualPart.cellIndex 1 1)) =
      strictTranspose i X x ≫ pullback.fst _ _ ≫
        valueAt y ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) := by
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op (DualPart.cellIndex 1 1)
  obtain ⟨a, ha⟩ := bottomPlaneBasedSolidIso_incl j X x K
  obtain ⟨b, hb⟩ := basedPlane_succ_incl j X x (op (DualPart.cellIndex 1 0))
  let e : (consIndex ⦋1⦌ 2).op.obj (op (DualPart.cellIndex 1 0)) ≅
      (appendZeroFunctor 2 1).op.obj K := eqToIso (congrArg op loopSquareIndex)
  have hsq : loopSquare (basedSolid j X x) (basedSolidPoint j X x) ≫ (bottomRead j X x).app K =
      ((loopSub (basedSolid j X x) (basedSolidPoint j X x)).ι.app _ ≫
        (basedSolidIncl j X x).app _) ≫ X.map ((solidIndex j).op.map e.hom ≫ a.hom) := by
    refine (congrArg (loopSquare _ _ ≫ ·) ha).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg ((loopSub _ _).ι.app _ ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map a.hom)
      ((basedSolidIncl j X x).naturality e.hom)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (X.map_comp _ _).symm)
  refine (congrArg (_ ≫ ·) hsq).trans ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (basedValue S _ g₀ w X x ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hb))))).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (basedValue_incl S z g₀ w X x)).trans ?_
  unfold strictTranspose pullback.map
  rw [pullback.lift_fst_assoc]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (pullback.fst (mapSpace.precomp (extendHom i) X)
    (SSet.const (constVertex _ x)) ≫ ·) ?_
  refine Eq.trans ?_ (adjointIso_valueAt X y).symm
  rw [← hy (b ≪≫ (solidIndex j).op.mapIso e ≪≫ a), ← valueAt_map]
  exact congrArg (valueAt z X ≫ ·) (X.map_comp _ _).symm

/-- A triangle of the bottom plane read from the truncation has there its value. -/
theorem bottomRead_triangle {S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 2 0)))}
    (y : (A.obj (op ((planeIndex j).obj (DualPart.cellIndex 2 0)))) _⦋0⦌)
    (g₀ : (cubeSides j S).toDiagram ⟶ A₀) (w : g₀ ≫ i = (cubeSides j S).ι ≫ cubeElement j y)
    (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X) :
    ((strictTranspose i X x ≫ basedValue S (cubeElement j y) g₀ w
        ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) (truncationBase X x)) ≫
      (bottomPlaneBasedSolidIso j X x).inv.app _) ≫ (bottomRead j X x).app _ =
      strictTranspose i X x ≫ pullback.fst _ _ ≫
        valueAt y ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans ((Category.assoc _ _ _).trans
    (congrArg (strictTranspose i X x ≫ ·) (basedValue_incl S y g₀ w _ _))))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Iso.inv_hom_id_app (bottomPlaneBasedSolidIso j X x) _)).trans (Category.id_comp _))

/-- Transposed maps restricted are read at the image of a simplex. -/
theorem strictRestrict_transpose_valueAt {A' : Local.Diagram (j + 2)} {i' : A₀ ⟶ A'} (f : A' ⟶ A)
    (hi : i' ≫ f = i) (X : Local.Diagram (j + 3)) (x : NUpleSimplicialSpace.Obj X)
    {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} (y : (A'.obj d) _⦋0⦌) :
    strictRestrict (extendHom f) (i := extendHom i) (i' := extendHom i') (by subst hi; rfl) X x ≫
        strictTranspose i' X x ≫ pullback.fst _ _ ≫
          valueAt y ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) =
      strictTranspose i X x ≫ pullback.fst _ _ ≫
        valueAt ((f.app d).app (op ⦋0⦌) y) ((NUpleSimplicialSpace.truncation (j + 2) 1).obj X) := by
  unfold strictRestrict strictTranspose pullback.map
  refine Eq.trans (congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).trans (Category.assoc _ _ _))) ?_
  refine Eq.trans (Category.assoc _ _ _).symm (Eq.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))
    (Eq.trans (Category.assoc _ _ _) (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))).symm)))
  refine congrArg (pullback.fst (mapSpace.precomp (extendHom i) X)
    (SSet.const (constVertex _ x)) ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ valueAt y _)
    (Slices.adjointIso_inv_precomp_forget f X).symm).trans ((Category.assoc _ _ _).trans ?_))
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  exact (mapSpace.precomp_comp _ _ _).symm.trans
    (congrArg (mapSpace.precomp · _) (elementHom_comp y f))

/-- The unit of forgetting the last entry is invertible. -/
instance isIso_appendInit_unit (N : ℕ) (d : (Fin N → SimplexCategory)ᵒᵖ) :
    IsIso ((appendInitAdjunction N).unit.app d) := by
  change IsIso ((eqToHom (appendZeroFunctor_comp_initFunctor N)).app d.unop).op
  infer_instance

/-- The slices under an edge are those under a square one direction down. -/
theorem forgetTime_planeIndex_edge (c m : ℕ) :
    (forgetTime (c + 1) (m + 1 + 1)).obj
        (op ((planeIndex (c + 1 + m + 1)).obj (DualPart.cellIndex 1 0))) =
      op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)) :=
  Opposite.unop_injective (funext fun i => SimplexCategory.ext (by
    refine (len_planeIndex (c + 1 + m + 1) (DualPart.cellIndex 1 0) i.castSucc).trans
      (Eq.trans ?_ (len_planeIndex (c + 1 + m) (DualPart.cellIndex 1 1) i).symm)
    change (if (i : ℕ) < c + 1 + m + 1 then 1 else if (i : ℕ) = c + 1 + m + 1 then 1 else 0) =
      if (i : ℕ) < c + 1 + m then 1 else if (i : ℕ) = c + 1 + m then 1 else 1
    have := i.is_lt
    split_ifs <;> omega))

variable (c m : ℕ) (X : Local.Diagram (c + 1 + (m + 1) + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **The lower half, as a square of its slices.** -/
def southSquare : ((halfSub c (m + 1 + 1) (southPole (m + 1 + 1))).toDiagram.obj
    (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)))) _⦋0⦌ :=
  ((halfSub c (m + 1 + 1) (southPole (m + 1 + 1))).toDiagram.map
    (eqToHom (forgetTime_planeIndex_edge c m))).app (op ⦋0⦌) (lowerElement c (m + 1))

/-- **The square of a lower half, read in the truncation.** -/
theorem lowerSquare_read :
    (lowerValue c (m + 1) X x ≫ (eqToHom (basedPlane_succ (c + 1 + m) X x)).app _) ≫
        lowerSquare _ (basedSolidPoint (c + 1 + m) X x) ≫ (bottomRead (c + 1 + m) X x).app _ =
      strictTranspose (emptyBand c (m + 1 + 1) ≫
          Sub.homOfLE (bandSub_le_south c (m + 1 + 1))) X x ≫ pullback.fst _ _ ≫
        valueAt (southSquare c m) ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) :=
  bottomRead_loopSquare (j := c + 1 + m) (lowerElement c (m + 1)) _
    (sides_to_base c (m + 1) _ _ rfl _ _ fun {_} f {_} h => lowerElement_sides c (m + 1) f h)
    (southSquare c m) (fun a => by
      let A := (halfSub c (m + 1 + 1) (southPole (m + 1 + 1))).toDiagram
      let g := (appendInitAdjunction (c + 1 + (m + 1 + 1))).unit.app
        (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((map_indexIso A ((forgetTime (c + 1) (m + 1 + 1)).map a.hom)
          (eqToHom (forgetTime_planeIndex_edge c m) ≫ g)).trans (A.map_comp _ _)) (op ⦋0⦌))
            (lowerElement c (m + 1))).trans (NatTrans.comp_app_apply _ _ _ _)) X x

/-- **The triangle of a band, read in the truncation.** -/
theorem bandTriangle_read :
    bandTriangle c m X x ≫ (bottomRead (c + 1 + m) X x).app _ =
      strictTranspose (emptyBand c (m + 1 + 1)) X x ≫ pullback.fst _ _ ≫
        valueAt (triangleElement c m)
          ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) :=
  bottomRead_triangle (triangleElement c m) _ (triangle_sides_to_base c m) X x

/-- **The triangle of the band of a lower half, read in the truncation.** -/
theorem restrictToBand_bandTriangle_read :
    restrictToBand c (m + 1) X x _ (bandSub_le_south c (m + 1 + 1)) ≫ bandTriangle c m X x ≫
        (bottomRead (c + 1 + m) X x).app _ =
      strictTranspose (emptyBand c (m + 1 + 1) ≫
          Sub.homOfLE (bandSub_le_south c (m + 1 + 1))) X x ≫ pullback.fst _ _ ≫
        valueAt (((Sub.homOfLE (bandSub_le_south c (m + 1 + 1))).app _).app (op ⦋0⦌)
            (triangleElement c m))
          ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) :=
  (congrArg (restrictToBand c (m + 1) X x _ (bandSub_le_south c (m + 1 + 1)) ≫ ·)
    (bandTriangle_read c m X x)).trans
      (strictRestrict_transpose_valueAt (j := c + 1 + m) (i' := emptyBand c (m + 1 + 1))
        (Sub.homOfLE (bandSub_le_south c (m + 1 + 1))) rfl X x (triangleElement c m))

variable {c m X x} in
/-- **A corner over the band with the square of a lower half, read in the truncation**, has the
values of the transposed theory at the lower half and at the doubly split middle face. -/
theorem lowerCorner_read
    {d : basedHalf c (m + 1) X x _ (bandSub_le_south c (m + 1 + 1)) ⟶
      mapSpace (shape pairCorner).toDiagram (bottomPlane (basedSolid (c + 1 + m) X x))}
    (h₁ : d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
      restrictToBand c (m + 1) X x _ (bandSub_le_south c (m + 1 + 1)) ≫
        boundaryReading (bandTriangle c m X x) (bandTriangle_base c m X x))
    (h₂ : d ≫ faceEval squareFace squareFace_mem = lowerValue c (m + 1) X x ≫
      (eqToHom (basedPlane_succ (c + 1 + m) X x)).app _ ≫
        lowerSquare _ (basedSolidPoint (c + 1 + m) X x)) :
    d ≫ mapSpace.postcomp _ (bottomRead (c + 1 + m) X x) ≫ faceEval squareFace squareFace_mem =
        strictTranspose (emptyBand c (m + 1 + 1) ≫
            Sub.homOfLE (bandSub_le_south c (m + 1 + 1))) X x ≫ pullback.fst _ _ ≫
          valueAt (southSquare c m) ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) ∧
      d ≫ mapSpace.postcomp _ (bottomRead (c + 1 + m) X x) ≫
          faceEval topTriangle (cornerBoundary_le topTriangle_mem_cornerBoundary) =
        strictTranspose (emptyBand c (m + 1 + 1) ≫
            Sub.homOfLE (bandSub_le_south c (m + 1 + 1))) X x ≫ pullback.fst _ _ ≫
          valueAt (((Sub.homOfLE (bandSub_le_south c (m + 1 + 1))).app _).app (op ⦋0⦌)
              (triangleElement c m))
            ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) := by
  constructor
  · refine Eq.trans ?_ (lowerSquare_read c m X x)
    refine Eq.trans (congrArg (d ≫ ·) (postcomp_faceEval _ _ _)) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (h₂.trans (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _))
  · refine Eq.trans ?_ (restrictToBand_bandTriangle_read c m X x)
    refine Eq.trans (congrArg (d ≫ ·) (postcomp_faceEval _ _ _)) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    rw [← precomp_shapeMap_faceEval cornerBoundary_le topTriangle topTriangle_mem_cornerBoundary]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (boundaryReading_faceEval _))))

/-- **The upper half, as a square of its slices.** -/
def northSquare : ((halfSub c (m + 1 + 1) (northPole (m + 1 + 1))).toDiagram.obj
    (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)))) _⦋0⦌ :=
  ((halfSub c (m + 1 + 1) (northPole (m + 1 + 1))).toDiagram.map
    (eqToHom (forgetTime_planeIndex_edge c m))).app (op ⦋0⦌) (upperElement c (m + 1))

/-- **The square of an upper half, read in the truncation.** -/
theorem upperSquare_read :
    (upperValue c (m + 1) X x ≫ (eqToHom (basedPlane_succ (c + 1 + m) X x)).app _) ≫
        loopSquare _ (basedSolidPoint (c + 1 + m) X x) ≫ (bottomRead (c + 1 + m) X x).app _ =
      strictTranspose (emptyBand c (m + 1 + 1) ≫
          Sub.homOfLE (bandSub_le_north c (m + 1 + 1))) X x ≫ pullback.fst _ _ ≫
        valueAt (northSquare c m) ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) :=
  bottomRead_loopSquare (j := c + 1 + m) (upperElement c (m + 1)) _
    (sides_to_base c (m + 1) _ _ rfl _ _ fun {_} f {_} h => upperElement_sides c (m + 1) f h)
    (northSquare c m) (fun a => by
      let A := (halfSub c (m + 1 + 1) (northPole (m + 1 + 1))).toDiagram
      let g := (appendInitAdjunction (c + 1 + (m + 1 + 1))).unit.app
        (op ((planeIndex (c + 1 + m)).obj (DualPart.cellIndex 1 1)))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((map_indexIso A ((forgetTime (c + 1) (m + 1 + 1)).map a.hom)
          (eqToHom (forgetTime_planeIndex_edge c m) ≫ g)).trans (A.map_comp _ _)) (op ⦋0⦌))
            (upperElement c (m + 1))).trans (NatTrans.comp_app_apply _ _ _ _)) X x

/-- **The triangle of the band of an upper half, read in the truncation.** -/
theorem restrictToBand_north_bandTriangle_read :
    restrictToBand c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ≫ bandTriangle c m X x ≫
        (bottomRead (c + 1 + m) X x).app _ =
      strictTranspose (emptyBand c (m + 1 + 1) ≫
          Sub.homOfLE (bandSub_le_north c (m + 1 + 1))) X x ≫ pullback.fst _ _ ≫
        valueAt (((Sub.homOfLE (bandSub_le_north c (m + 1 + 1))).app _).app (op ⦋0⦌)
            (triangleElement c m))
          ((NUpleSimplicialSpace.truncation (c + 1 + m + 2) 1).obj X) :=
  (congrArg (restrictToBand c (m + 1) X x _ (bandSub_le_north c (m + 1 + 1)) ≫ ·)
    (bandTriangle_read c m X x)).trans
      (strictRestrict_transpose_valueAt (j := c + 1 + m) (i' := emptyBand c (m + 1 + 1))
        (Sub.homOfLE (bandSub_le_north c (m + 1 + 1))) rfl X x (triangleElement c m))

/-- **The triangle of a band in dimension zero, read in the truncation.** -/
theorem bandTriangleZero_read (X : Local.Diagram (c + 1 + 0 + 2))
    (x : NUpleSimplicialSpace.Obj X) :
    bandTriangleZero c X x ≫ (bottomRead c X x).app _ =
      strictTranspose (emptyBand c (0 + 1)) X x ≫ pullback.fst _ _ ≫
        valueAt (triangleElementZero c) ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X) :=
  bottomRead_triangle (triangleElementZero c) _ (triangleZero_sides_to_base c) X x

section Zero

/-- The slices under an edge are those under a square one direction down, in dimension zero. -/
theorem forgetTime_planeIndex_edgeZero (c : ℕ) :
    (forgetTime (c + 1) (0 + 1)).obj
        (op ((planeIndex (c + 1)).obj (DualPart.cellIndex 1 0))) =
      op ((planeIndex c).obj (DualPart.cellIndex 1 1)) :=
  Opposite.unop_injective (funext fun i => SimplexCategory.ext (by
    refine (len_planeIndex (c + 1) (DualPart.cellIndex 1 0) i.castSucc).trans
      (Eq.trans ?_ (len_planeIndex c (DualPart.cellIndex 1 1) i).symm)
    change (if (i : ℕ) < c + 1 then 1 else if (i : ℕ) = c + 1 then 1 else 0) =
      if (i : ℕ) < c then 1 else if (i : ℕ) = c then 1 else 1
    have := i.is_lt
    split_ifs <;> omega))

variable (X : Local.Diagram (c + 1 + 0 + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **The lower half of the circle, as a square of its slices.** -/
def southSquareZero : ((halfSub c (0 + 1) (southPole (0 + 1))).toDiagram.obj
    (op ((planeIndex c).obj (DualPart.cellIndex 1 1)))) _⦋0⦌ :=
  ((halfSub c (0 + 1) (southPole (0 + 1))).toDiagram.map
    (eqToHom (forgetTime_planeIndex_edgeZero c))).app (op ⦋0⦌) (lowerElement c 0)

/-- **The square of a lower half of the circle, read in the truncation.** -/
theorem lowerSquareZero_read :
    (lowerValue c 0 X x ≫ (eqToHom (basedPlane_succ c X x)).app _) ≫
        lowerSquare _ (basedSolidPoint c X x) ≫ (bottomRead c X x).app _ =
      strictTranspose (emptyBand c (0 + 1) ≫
          Sub.homOfLE (bandSub_le_south c (0 + 1))) X x ≫ pullback.fst _ _ ≫
        valueAt (southSquareZero c) ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X) :=
  bottomRead_loopSquare (j := c) (lowerElement c 0) _
    (sides_to_base c 0 _ _ rfl _ _ fun {_} f {_} h => lowerElement_sides c 0 f h)
    (southSquareZero c) (fun a => by
      let A := (halfSub c (0 + 1) (southPole (0 + 1))).toDiagram
      let g := (appendInitAdjunction (c + 1 + (0 + 1))).unit.app
        (op ((planeIndex c).obj (DualPart.cellIndex 1 1)))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((map_indexIso A ((forgetTime (c + 1) (0 + 1)).map a.hom)
          (eqToHom (forgetTime_planeIndex_edgeZero c) ≫ g)).trans (A.map_comp _ _)) (op ⦋0⦌))
            (lowerElement c 0)).trans (NatTrans.comp_app_apply _ _ _ _)) X x

/-- **The triangle of the band of a lower half of the circle, read in the truncation.** -/
theorem restrictToBand_bandTriangleZero_read :
    restrictToBand c 0 X x _ (bandSub_le_south c (0 + 1)) ≫ bandTriangleZero c X x ≫
        (bottomRead c X x).app _ =
      strictTranspose (emptyBand c (0 + 1) ≫
          Sub.homOfLE (bandSub_le_south c (0 + 1))) X x ≫ pullback.fst _ _ ≫
        valueAt (((Sub.homOfLE (bandSub_le_south c (0 + 1))).app _).app (op ⦋0⦌)
            (triangleElementZero c))
          ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X) :=
  (congrArg (restrictToBand c 0 X x _ (bandSub_le_south c (0 + 1)) ≫ ·)
    (bandTriangleZero_read c X x)).trans
      (strictRestrict_transpose_valueAt (j := c) (i' := emptyBand c (0 + 1))
        (Sub.homOfLE (bandSub_le_south c (0 + 1))) rfl X x (triangleElementZero c))

variable {c X x} in
/-- **A corner over the band with the square of a lower half of the circle, read in the
truncation**, has the values of the transposed theory at the lower half and at the doubly
split middle face. -/
theorem lowerCornerZero_read
    {d : basedHalf c 0 X x _ (bandSub_le_south c (0 + 1)) ⟶
      mapSpace (shape pairCorner).toDiagram (bottomPlane (basedSolid c X x))}
    (h₁ : d ≫ mapSpace.precomp (shapeMap cornerBoundary_le) _ =
      restrictToBand c 0 X x _ (bandSub_le_south c (0 + 1)) ≫
        boundaryReading (bandTriangleZero c X x) (bandTriangleZero_base c X x))
    (h₂ : d ≫ faceEval squareFace squareFace_mem = lowerValue c 0 X x ≫
      (eqToHom (basedPlane_succ c X x)).app _ ≫
        lowerSquare _ (basedSolidPoint c X x)) :
    d ≫ mapSpace.postcomp _ (bottomRead c X x) ≫ faceEval squareFace squareFace_mem =
        strictTranspose (emptyBand c (0 + 1) ≫
            Sub.homOfLE (bandSub_le_south c (0 + 1))) X x ≫ pullback.fst _ _ ≫
          valueAt (southSquareZero c) ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X) ∧
      d ≫ mapSpace.postcomp _ (bottomRead c X x) ≫
          faceEval topTriangle (cornerBoundary_le topTriangle_mem_cornerBoundary) =
        strictTranspose (emptyBand c (0 + 1) ≫
            Sub.homOfLE (bandSub_le_south c (0 + 1))) X x ≫ pullback.fst _ _ ≫
          valueAt (((Sub.homOfLE (bandSub_le_south c (0 + 1))).app _).app (op ⦋0⦌)
              (triangleElementZero c))
            ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X) := by
  constructor
  · refine Eq.trans ?_ (lowerSquareZero_read c X x)
    refine Eq.trans (congrArg (d ≫ ·) (postcomp_faceEval _ _ _)) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (h₂.trans (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _))
  · refine Eq.trans ?_ (restrictToBand_bandTriangleZero_read c X x)
    refine Eq.trans (congrArg (d ≫ ·) (postcomp_faceEval _ _ _)) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    rw [← precomp_shapeMap_faceEval cornerBoundary_le topTriangle topTriangle_mem_cornerBoundary]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (boundaryReading_faceEval _))))

/-- **The upper half of the circle, as a square of its slices.** -/
def northSquareZero : ((halfSub c (0 + 1) (northPole (0 + 1))).toDiagram.obj
    (op ((planeIndex c).obj (DualPart.cellIndex 1 1)))) _⦋0⦌ :=
  ((halfSub c (0 + 1) (northPole (0 + 1))).toDiagram.map
    (eqToHom (forgetTime_planeIndex_edgeZero c))).app (op ⦋0⦌) (upperElement c 0)

/-- **The square of an upper half of the circle, read in the truncation.** -/
theorem upperSquareZero_read :
    (upperValue c 0 X x ≫ (eqToHom (basedPlane_succ c X x)).app _) ≫
        loopSquare _ (basedSolidPoint c X x) ≫ (bottomRead c X x).app _ =
      strictTranspose (emptyBand c (0 + 1) ≫
          Sub.homOfLE (bandSub_le_north c (0 + 1))) X x ≫ pullback.fst _ _ ≫
        valueAt (northSquareZero c) ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X) :=
  bottomRead_loopSquare (j := c) (upperElement c 0) _
    (sides_to_base c 0 _ _ rfl _ _ fun {_} f {_} h => upperElement_sides c 0 f h)
    (northSquareZero c) (fun a => by
      let A := (halfSub c (0 + 1) (northPole (0 + 1))).toDiagram
      let g := (appendInitAdjunction (c + 1 + (0 + 1))).unit.app
        (op ((planeIndex c).obj (DualPart.cellIndex 1 1)))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((map_indexIso A ((forgetTime (c + 1) (0 + 1)).map a.hom)
          (eqToHom (forgetTime_planeIndex_edgeZero c) ≫ g)).trans (A.map_comp _ _)) (op ⦋0⦌))
            (upperElement c 0)).trans (NatTrans.comp_app_apply _ _ _ _)) X x

/-- **The triangle of the band of an upper half of the circle, read in the truncation.** -/
theorem restrictToBand_north_bandTriangleZero_read :
    restrictToBand c 0 X x _ (bandSub_le_north c (0 + 1)) ≫ bandTriangleZero c X x ≫
        (bottomRead c X x).app _ =
      strictTranspose (emptyBand c (0 + 1) ≫
          Sub.homOfLE (bandSub_le_north c (0 + 1))) X x ≫ pullback.fst _ _ ≫
        valueAt (((Sub.homOfLE (bandSub_le_north c (0 + 1))).app _).app (op ⦋0⦌)
            (triangleElementZero c))
          ((NUpleSimplicialSpace.truncation (c + 2) 1).obj X) :=
  (congrArg (restrictToBand c 0 X x _ (bandSub_le_north c (0 + 1)) ≫ ·)
    (bandTriangleZero_read c X x)).trans
      (strictRestrict_transpose_valueAt (j := c) (i' := emptyBand c (0 + 1))
        (Sub.homOfLE (bandSub_le_north c (0 + 1))) rfl X x (triangleElementZero c))

end Zero

end TangleGeneral.Values
