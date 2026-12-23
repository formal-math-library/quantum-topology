/-
The points of the objects over a pointed presented space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ObjectPaths
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PartValues
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodFolds

/-!
# The points of objects

An object over the pointed space carries a vertex of the point fibre, whose class, followed by the
path to the object, is a morphism from the image of the unit to the image of the object in the
homotopy categories on points. It commutes with the maps of Segal's category.

* `BraidedDualizability.RigidField.objectPoint`: the point of an object.
* `BraidedDualizability.RigidField.arrow_objectPoint_map`: naturality.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.HoPoint
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open BraidedDualizability.FramedPointing (line lineAct hoPointsMap arrow_comp_congr arrow_inv_congr)
open BraidedDualizability.TensBridge.LabelData (zeroImage zeroImage_map)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

/-- The objects of the first direction form a Kan complex. -/
theorem kanComplex_line (P : BrTensPresentation (⊤ : SubBrTens k) A) (m : ℕ) :
    SSet.KanComplex (((A.obj m).slice 0 (zeroIndex 4)) _⦋0⦌) :=
  (isSegalSpace_firstSlice P.monoidal.1 m).1 0

variable (e) in
/-- The unit at `⟨0⟩` on points. -/
abbrev unitPoint : gammaLevel (hoPointsDiagram P.monoidal.1) 0 :=
  (hoPointsFunctor P.monoidal 0).obj (hoCat.mk e)

/-- The image of the unit is the object of the image of the unit. -/
theorem zeroImage_unitPoint (m : ℕ) :
    zeroImage (unitPoint P e) m = (hoPointsFunctor P.monoidal m).obj (hoCat.mk (gammaBase A e m)) :=
  (Functor.congr_obj (hoPointsFunctor_naturality P.monoidal (SegalGamma.unitHom m))
    (hoCat.mk e)).symm

variable {P} {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hD : IsSymmetricMonoidal D)
  (ι : D ⟶ pointed P hP R) {m : ℕ} (b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌)

/-- The vertex of the point fibre of an object. -/
abbrev objectVertex : ((pointFibre A e).obj m) _⦋0⦌ :=
  ((pointSpaceι P hP R).app m).app (op ⦋0⦌) (objectNew (pointSpaceTarget P hP R) ι b)

/-- The target of the vertex is the image of the new object. -/
theorem markedObj_objectEnd :
    markedObj (P.monoidal.2 m) (objectEnd (pointSpaceTarget P hP R) ι b) =
      (⟨pointEnd (objectVertex ι b)⟩ : levelHomotopyBicat (P.monoidal.2 m).1.1) :=
  congrArg MarkedBicat.mk ((levelObject_markObj _).trans (objectMark_pointSpaceTarget _))

/-- The class of the vertex of an object. -/
def objectPointClass :
    hoCat.mk (gammaBase A e m) ⟶ hoCat.mk (objectEnd (pointSpaceTarget P hP R) ι b) :=
  markedClass (P.monoidal.2 m) rfl (markedObj_objectEnd ι b)
    (pointArr (P.monoidal.2 m).1.1 (objectVertex ι b))

/-- The path from the image of an object to that of its new object. -/
def objectPath :
    (gammaFunctor (hoPointsMap hD P.monoidal.1 (ι ≫
        repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
      m).obj ⟨b⟩ ≅
      (hoPointsFunctor P.monoidal m).obj (hoCat.mk (objectEnd (pointSpaceTarget P hP R) ι b)) :=
  have := kanComplex_line P m
  objectPathIso P.monoidal _ hD ι (fun j => levelObject_markObj j) b

/-- The point of an object: the class of its vertex, back along its path. -/
def objectPoint : zeroImage (unitPoint P e) m ⟶
    (gammaFunctor (hoPointsMap hD P.monoidal.1 (ι ≫
        repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)))
      m).obj ⟨b⟩ :=
  eqToHom (zeroImage_unitPoint P m) ≫ (hoPointsFunctor P.monoidal m).map (objectPointClass ι b) ≫
    (objectPath hD ι b).inv

variable {m' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m')

/-- The vertex of an image is the image of the vertex. -/
theorem objectVertex_map : objectVertex ι (((lineAct D φ).app (op ⦋0⦌)).app (op ⦋0⦌) b) =
    ((pointFibre A e).map φ).app (op ⦋0⦌) (objectVertex ι b) :=
  (congrArg (fun q => ((pointSpaceι P hP R).app m').app (op ⦋0⦌) q)
    (objectNew_map (pointSpaceTarget P hP R) ι φ b)).trans
      (congrArg (fun f => f.app (op ⦋0⦌) (objectNew (pointSpaceTarget P hP R) ι b))
        ((pointSpaceι P hP R).naturality φ))

omit hD in
/-- The arrows of classes with equal ends and edges agree. -/
theorem arrow_markedClass_congr {l : ℕ} {x x' y y' : (A.obj l).Obj}
    {a b a' b' : levelHomotopyBicat (P.monoidal.2 l).1.1}
    {hx : markedObj (P.monoidal.2 l) x = a} {hy : markedObj (P.monoidal.2 l) y = b}
    {hx' : markedObj (P.monoidal.2 l) x' = a'} {hy' : markedObj (P.monoidal.2 l) y' = b'}
    {f : a ⟶ b} {f' : a' ⟶ b'} (ex : x = x') (ey : y = y') (he : f.edge = f'.edge) :
    arrow ((hoPointsFunctor P.monoidal l).map (markedClass (P.monoidal.2 l) hx hy f)) =
      arrow ((hoPointsFunctor P.monoidal l).map (markedClass (P.monoidal.2 l) hx' hy' f')) := by
  subst ex ey hx hy hx' hy'
  obtain rfl := FFT.markedArr_ext he
  rfl

omit hD in
/-- The arrow of the image of a class under a map of Segal's category. -/
theorem arrow_gammaPr_map {x y : (A.obj m).Obj} (ψ : hoCat.mk x ⟶ hoCat.mk y) :
    arrow ((gammaPr (hoPointsDiagram P.monoidal.1) φ).map
        ((hoPointsFunctor P.monoidal m).map ψ)) =
      arrow ((hoPointsFunctor P.monoidal m').map ((hoCat.map (A.map φ)).map ψ)) :=
  ((congrArg arrow (Functor.congr_hom (hoPointsFunctor_naturality P.monoidal φ) ψ)).trans
    (arrow_eqToHom_comp_comp_eqToHom _ _ _)).symm

/-- The image of the class of a vertex is that of the class of the image. -/
theorem arrow_objectPointClass_map :
    arrow ((gammaPr (hoPointsDiagram P.monoidal.1) φ).map
        ((hoPointsFunctor P.monoidal m).map (objectPointClass ι b))) =
      arrow ((hoPointsFunctor P.monoidal m').map
        (objectPointClass ι (((lineAct D φ).app (op ⦋0⦌)).app (op ⦋0⦌) b))) := by
  let z := objectVertex ι b
  let z' := ((pointFibre A e).map φ).app (op ⦋0⦌) z
  have hx : markedObj (P.monoidal.2 m') (objMap (A.map φ) (gammaBase A e m)) =
      (⟨baseVertex A e m'⟩ : levelHomotopyBicat (P.monoidal.2 m').1.1) :=
    congrArg (markedObj (P.monoidal.2 m')) (objMap_map_gammaBase A e φ)
  have hy : markedObj (P.monoidal.2 m')
      (objMap (A.map φ) (objectEnd (pointSpaceTarget P hP R) ι b)) =
      (⟨pointEnd z'⟩ : levelHomotopyBicat (P.monoidal.2 m').1.1) :=
    congrArg MarkedBicat.mk ((mapPoint_levelObject (A.map φ) _).symm.trans
      ((congrArg (mapPoint (cellsMap 1 (A.map φ))) (congrArg MarkedBicat.mark
        (markedObj_objectEnd ι b))).trans (pointEnd_map φ z).symm))
  have he := objectVertex_map ι b φ
  have hend : objMap (A.map φ) (objectEnd (pointSpaceTarget P hP R) ι b) =
      objectEnd (pointSpaceTarget P hP R) ι (((lineAct D φ).app (op ⦋0⦌)).app (op ⦋0⦌) b) := by
    refine (congrArg (fun f => f.app (op ⦋0⦌)
      (objectMark (pointSpaceTarget P hP R) m (objectNew (pointSpaceTarget P hP R) ι b)))
        ((A.map φ).naturality (markIndexHom 2).op)).trans ?_
    refine congrArg (markObj (A.obj m')) ((objectMark_map φ _).symm.trans ?_)
    exact congrArg _ (objectNew_map (pointSpaceTarget P hP R) ι φ b).symm
  refine (arrow_gammaPr_map (P := P) φ _).trans ?_
  rw [objectPointClass, ← markedClass_map (P.monoidal.2 m) (P.monoidal.2 m') (A.map φ) rfl
    (markedObj_objectEnd ι b) hx hy (f' := pointArr (P.monoidal.2 m').1.1 z')
    (mapPoint_pointEdge φ z).symm]
  exact arrow_markedClass_congr (P := P) (objMap_map_gammaBase A e φ) hend
    (congrArg pointEdge he.symm)

/-- **The points commute with the maps of Segal's category.** -/
theorem arrow_objectPoint_map :
    arrow ((gammaPr (hoPointsDiagram P.monoidal.1) φ).map (objectPoint hD ι b)) =
      arrow (objectPoint hD ι (((lineAct D φ).app (op ⦋0⦌)).app (op ⦋0⦌) b)) := by
  have := fun l : ℕ => kanComplex_line P l
  rw [objectPoint, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map]
  refine arrow_comp_congr ?_ (arrow_comp_congr (arrow_objectPointClass_map ι b φ) ?_)
  · exact (arrow_eqToHom _).trans ((congrArg (fun p => HoArrow.id p.point)
      (zeroImage_map (E := unitPoint P e) φ)).trans (arrow_eqToHom _).symm)
  · exact arrow_inv_congr (f := (gammaPr (hoPointsDiagram P.monoidal.1) φ).mapIso
      (objectPath hD ι b)) (arrow_objectPathIso_map _ ι φ b P.monoidal hD
        fun _ j => levelObject_markObj j)

end BraidedDualizability.RigidField

end
