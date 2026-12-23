/-
The reading of the marked part and the classes of pins.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingPins

/-!
# The reading of the marked part and classes of pins

An object of the first direction of the marked part is isomorphic to the fixed object over its
marking, so over a symmetric monoidal complete space to the image of its new object. A morphism
read as a pointed 1-morphism goes, between these isomorphisms, to the class of that 1-morphism.

* `BraidedDualizability.FramedPart.fixedEnd`, `markedPath`: the objects and isomorphisms.
* `BraidedDualizability.FramedPart.map_markedReading_pins`: the classes.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.HoPoint
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open BraidedDualizability.FramedPointing (line lineMap hoPointsMap)

namespace BraidedDualizability.FFT

/-- A square along a functor back, carried along the isomorphisms to the images. -/
theorem map_comp_mapIso_trans {C D E : Type*} [Category C] [Category D] [Category E]
    {M : C ⥤ E} {P : C ⥤ D} {S : D ⥤ C} (η : 𝟭 C ≅ P ⋙ S) {K : D ⥤ E} (e : S ⋙ M = K)
    {b b' : C} (c : b ⟶ b') {X X' : E} (p : K.obj (P.obj b) ≅ X) (q : K.obj (P.obj b') ≅ X')
    {r : X ⟶ X'} (h : K.map (P.map c) ≫ q.hom = p.hom ≫ r) :
    M.map c ≫ (M.mapIso (η.app b') ≪≫ eqToIso (Functor.congr_obj e _) ≪≫ q).hom =
      (M.mapIso (η.app b) ≪≫ eqToIso (Functor.congr_obj e _) ≪≫ p).hom ≫ r := by
  subst e
  have hn : M.map c ≫ M.map (η.hom.app b') = M.map (η.hom.app b) ≫ M.map (S.map (P.map c)) :=
    (M.map_comp _ _).symm.trans ((congrArg M.map (η.hom.naturality c)).trans (M.map_comp _ _))
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, eqToIso_refl, Iso.refl_hom,
    Category.assoc, Category.id_comp]
  exact ((reassoc_of% hn) q.hom).trans (congrArg (M.map (η.hom.app b) ≫ ·) h)

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

open Reading

/-- Marked simplices under their markings, mapped on. -/
theorem markLine_comp_lineMap {n : ℕ} {B T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + 1)}
    {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (j : SegalGamma)
    {Z : SimplicialObject SSet.{u}} (p : M ⟶ rowObjects B) (f : Z ⟶ markRow M j) (φ : B ⟶ T) :
    markLine j B p f ≫ lineMap φ j =
      f ≫ markRowLift B p j ≫ lineMap (markedPartι B p ≫ φ) j :=
  (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (Category.assoc _ _ _))

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))

section Fixed

variable (m : SegalGamma) [SSet.KanComplex (Q.obj m)]
  (hC : IsSegalSpace (markedLine (τ := τ) hA m))

/-- The functor to the fixed row. -/
abbrev fixedPoint : HoPoint hC ⥤
    HoPoint (isSegalSpace_fixedRow (τ := τ) hA m (isSegalSpace_readingRow hA m hC)) :=
  rowFunctor hA m hC ⋙ toFixedRow hA m hC

/-- The functor back from the fixed row. -/
abbrev fixedBack :
    HoPoint (isSegalSpace_fixedRow (τ := τ) hA m (isSegalSpace_readingRow hA m hC)) ⥤ HoPoint hC :=
  fixedFunctor hA m hC ⋙ HoPoint.map (hZ' := hC)
    (markRowLift (repointed A (pointingTarget τ)) (markingsProj (readingMarks hA)) m)

/-- An object is isomorphic to the image of its fixed object, naturally. -/
def fixedBackIso : 𝟭 (HoPoint hC) ≅ fixedPoint hA m hC ⋙ fixedBack hA m hC :=
  have : (rowFunctor (τ := τ) hA m hC).Full :=
    ⟨fun {p q} => (bijective_map_rowFunctor hA m hC p q).2⟩
  have : (rowFunctor (τ := τ) hA m hC).Faithful :=
    ⟨fun {p q} _ _ e => (bijective_map_rowFunctor hA m hC p q).1 e⟩
  Functor.fullyFaithfulCancelRight (rowFunctor hA m hC) (eqToIso (by
    have h₁ : toFixedRow (τ := τ) hA m hC ⋙ fixedFunctor hA m hC = 𝟭 _ :=
      FFT.inverseOfBijective_comp _ _ _
    have h₂ : HoPoint.map (hZ := isSegalSpace_readingRow hA m hC) (hZ' := hC)
        (markRowLift (repointed A (pointingTarget τ)) (markingsProj (readingMarks (τ := τ) hA)) m) ⋙
          rowFunctor hA m hC = 𝟭 _ :=
      (HoPoint.map_comp _ _).symm.trans ((congrArg (fun f => HoPoint.map f)
        (markRowLift_markRowMap _ _ m)).trans HoPoint.map_id)
    exact (congrArg₂ (fun F G => rowFunctor (τ := τ) hA m hC ⋙ F ⋙ G) h₁ h₂).symm))

end Fixed

variable {m : ℕ} [SSet.KanComplex (Q.obj m)] (hT : IsSymmetricMonoidalComplete A)
  (hC : IsSymmetricMonoidal (markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) hA))))

/-- The map of the marked part to the space, in the first direction. -/
abbrev markedToLine : HoPoint (isSegalSpace_firstSlice hC (m : SegalGamma)) ⥤
    HoPoint (isSegalSpace_firstSlice hT.1 (m : SegalGamma)) :=
  HoPoint.map (lineMap (markedPartι (repointed A (pointingTarget τ))
    (markingsProj (readingMarks hA)) ≫ repointedι A (pointingTarget τ)) (m : SegalGamma))

/-- The image of the new object of an object of the marked part. -/
abbrev fixedEnd (b : HoPoint (isSegalSpace_firstSlice hC (m : SegalGamma))) : (A.obj m).Obj :=
  objectEnd (pointingTarget τ) (𝟙 (repointed A (pointingTarget τ)))
    (((fixedToLine hA (m : SegalGamma)).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((fixedPoint hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).obj b).point)

variable (hx : ∀ (j : levelPoint ((A.obj m).cells 1) 0), levelObject (markObj (A.obj m) j) = j)

include hx in
/-- Its mark is the object read. -/
theorem markedObj_fixedEnd (b : HoPoint (isSegalSpace_firstSlice hC (m : SegalGamma))) :
    markedObj (hT.2 m) (fixedEnd hA hC b) =
      ((markedReading hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).obj b).obj :=
  markedObj_objectEnd_fixedToLine hA hT hx
    (isSegalSpace_readingRow hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)) _

variable (hB : IsSymmetricMonoidal (repointed A (pointingTarget τ)))
  [SSet.KanComplex (((A.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)]

omit [SSet.KanComplex (((A.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)] in
include hB in
/-- The map of the marked part through the fixed row. -/
theorem fixedBack_comp_markedToLine :
    fixedBack hA (m : SegalGamma) (isSegalSpace_firstSlice hC m) ⋙ markedToLine hA hT hC =
      HoPoint.map (hZ' := isSegalSpace_firstSlice hB m) (fixedToLine hA (m : SegalGamma)) ⋙
        gammaFunctor (hoPointsMap hB hT.1 (𝟙 _ ≫ repointedι A (pointingTarget τ))) m := by
  refine Eq.trans ?_ (HoPoint.map_comp (fixedToLine hA (m : SegalGamma))
    (lineMap (𝟙 _ ≫ repointedι A (pointingTarget τ)) (m : SegalGamma)))
  refine (Functor.assoc _ _ _).trans ((congrArg (fixedFunctor hA _ _ ⋙ ·)
    (HoPoint.map_comp _ _).symm).trans ((HoPoint.map_comp _ _).symm.trans
      (congrArg (fun f => HoPoint.map f) ?_)))
  rw [Category.id_comp]
  exact (markLine_comp_lineMap (m : SegalGamma) (markingsProj (readingMarks hA))
    (fixedι (rowLabels hA (m : SegalGamma))) (repointedι A (pointingTarget τ))).symm

/-- The isomorphism of an object to the image of its new object. -/
def markedPath (b : HoPoint (isSegalSpace_firstSlice hC (m : SegalGamma))) :
    (markedToLine hA hT hC).obj b ≅
      (hoPointsFunctor hT m).obj (hoCat.mk (fixedEnd hA hC b)) :=
  (markedToLine hA hT hC).mapIso
      ((fixedBackIso hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).app b) ≪≫
    eqToIso (Functor.congr_obj (fixedBack_comp_markedToLine (m := m) hA hT hC hB)
      ((fixedPoint hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).obj b)) ≪≫
    objectPathIso hT (pointingTarget τ) hB (𝟙 _) hx _

/-- **A morphism of the marked part goes to the class of the 1-morphism it is read as.** -/
theorem map_markedReading_pins {b b' : HoPoint (isSegalSpace_firstSlice hC (m : SegalGamma))}
    (c : b ⟶ b')
    {f : MarkedArr (cellsMarked hA (m : SegalGamma))
      ((markedReading hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).obj b).obj
      ((markedReading hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).obj b').obj}
    {π : FFT.Pointing
      ((markedReading hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).obj b).point
      ((markedReading hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).obj b').point f}
    (h : (markedReading hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).map c =
      FFT.PointedObj.homMk f π) :
    (markedToLine hA hT hC).map c ≫ (markedPath hA hT hC hx hB b').hom =
      (markedPath hA hT hC hx hB b).hom ≫ (hoPointsFunctor hT m).map (markedClass (hT.2 m)
        (markedObj_fixedEnd hA hT hC hx b) (markedObj_fixedEnd hA hT hC hx b') f) := by
  exact FFT.map_comp_mapIso_trans
    (fixedBackIso (τ := τ) hA (m : SegalGamma) (isSegalSpace_firstSlice hC m))
    (fixedBack_comp_markedToLine (m := m) hA hT hC hB) c _ _
    (map_pointReading_pins hA hT hx
      (isSegalSpace_readingRow hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)) hB
      ((fixedPoint hA (m : SegalGamma) (isSegalSpace_firstSlice hC m)).map c) (f := f) (π := π) h)

end BraidedDualizability.FramedPart

end
