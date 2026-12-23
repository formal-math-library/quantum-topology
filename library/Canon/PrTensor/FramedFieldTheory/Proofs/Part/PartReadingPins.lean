/-
The readings of parts of the marked part and the classes of pins.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFoldReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedReadingPins

/-!
# Readings of parts and classes of pins

Over a symmetric monoidal complete space the reading of a diagram over the marked part of a
change of objects reads 1-morphisms by their classes, between the paths to the images of the new
objects.

* `BraidedDualizability.FramedPart.partEnd`, `partPath`: the objects and isomorphisms.
* `BraidedDualizability.FramedPart.map_partReadingAt_pins`: the classes.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.HoPoint
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open BraidedDualizability.FramedPointing (line lineMap hoPointsMap)

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {b a : MarkedBicat h}
  (hb : (markMapId h).obj b = a)

/-- The identity keeps the objects of pointed objects. -/
theorem obj_mapPointed_id (X : PointedObj b) :
    ((mapPointed (markMapId h) hb).obj X).obj = X.obj := by
  obtain rfl : b = a := hb
  exact congrArg (fun T : PointedObj b ⥤ PointedObj b => (T.obj X).obj) (mapPointed_id rfl)

/-- The identity keeps the edges of pointed 1-morphisms. -/
theorem exists_homMk_eq_of_mapPointed_id {X Y : PointedObj b} (ψ : X ⟶ Y)
    {m : MarkedArr h ((mapPointed (markMapId h) hb).obj X).obj
      ((mapPointed (markMapId h) hb).obj Y).obj}
    {π : Pointing ((mapPointed (markMapId h) hb).obj X).point
      ((mapPointed (markMapId h) hb).obj Y).point m}
    (hψ : (mapPointed (markMapId h) hb).map ψ = PointedObj.homMk m π) :
    ∃ (m₀ : MarkedArr h X.obj Y.obj) (π₀ : Pointing X.point Y.point m₀),
      ψ = PointedObj.homMk m₀ π₀ ∧ m₀.edge = m.edge := by
  obtain rfl : b = a := hb
  have key : ∀ T : PointedObj b ⥤ PointedObj b, T = 𝟭 _ →
      ∀ {m : MarkedArr h (T.obj X).obj (T.obj Y).obj}
        {π : Pointing (T.obj X).point (T.obj Y).point m}, T.map ψ = PointedObj.homMk m π →
      ∃ (m₀ : MarkedArr h X.obj Y.obj) (π₀ : Pointing X.point Y.point m₀),
        ψ = PointedObj.homMk m₀ π₀ ∧ m₀.edge = m.edge := by
    rintro _ rfl m π hT
    exact ⟨m, π, hT, rfl⟩
  exact key _ (mapPointed_id rfl) hψ

end BraidedDualizability.FFT

namespace BraidedDualizability.FramedPart

open Reading

/-- The class depends only on the objects and the edge. -/
theorem markedClass_eq_of_edge {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {a b a' b' : levelHomotopyBicat hX.1.1}
    {hx : markedObj hX x = a} {hy : markedObj hX y = b} {hx' : markedObj hX x = a'}
    {hy' : markedObj hX y = b'} {f : a ⟶ b} {f' : a' ⟶ b'} (h : f'.edge = f.edge) :
    markedClass hX hx hy f = markedClass hX hx' hy' f' := by
  subst hx hy hx' hy'
  obtain rfl := FFT.markedArr_ext h
  rfl

/-- The value of a functor equal to a composite is a conjugate of a value conjugate to it. -/
theorem map_conj_of_eq {B C D : Type*} [Category B] [Category C] [Category D] {F : B ⥤ D}
    {M : B ⥤ C} {G : C ⥤ D} (e : F = M ⋙ G) {x y : B} (φ : x ⟶ y) {X Y : D}
    (p : G.obj (M.obj x) ≅ X) (q : G.obj (M.obj y) ≅ Y) {c c' : X ⟶ Y} (hc : c' = c)
    (key : G.map (M.map φ) ≫ q.hom = p.hom ≫ c) :
    F.map φ = ((eqToIso e).app x ≪≫ p).hom ≫ c' ≫ ((eqToIso e).app y ≪≫ q).inv := by
  subst e hc
  simp [← reassoc_of% key]

/-- Maps of diagrams compose on points. -/
theorem gammaFunctor_hoPointsMap_comp {n : ℕ}
    {D B T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hD : IsSymmetricMonoidal D)
    (hB : IsSymmetricMonoidal B) (hT : IsSymmetricMonoidal T) (φ : D ⟶ B) (ψ : B ⟶ T) (m : ℕ) :
    gammaFunctor (hoPointsMap hD hT (φ ≫ ψ)) m =
      HoPoint.map (hZ := isSegalSpace_firstSlice hD (m : SegalGamma))
          (hZ' := isSegalSpace_firstSlice hB (m : SegalGamma)) (lineMap φ (m : SegalGamma)) ⋙
        HoPoint.map (lineMap ψ (m : SegalGamma)) :=
  HoPoint.map_comp (lineMap φ (m : SegalGamma)) (lineMap ψ (m : SegalGamma))

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hT : IsSymmetricMonoidalComplete A)
  [∀ m, SSet.KanComplex (Q.obj m)] {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (hD : IsSymmetricMonoidal D)
  (ι : D ⟶ markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) fun m => (hT.1.1 m).1)))
  (hC : IsSymmetricMonoidal (markedPart (repointed A (pointingTarget τ))
    (markingsProj (readingMarks (τ := τ) fun m => (hT.1.1 m).1))))
  {m : ℕ} {a : MarkedBicat (cellsMarked (fun j => (hT.1.1 j).1) (m : SegalGamma))}
  (ha : (FFT.markMapId (cellsMarked (fun j => (hT.1.1 j).1) (m : SegalGamma))).obj
    (cellsBase (e := e) (fun j => (hT.1.1 j).1) (m : SegalGamma)) = a)

/-- The image of the new object of an object. -/
abbrev partEnd (x : gammaLevel (hoPointsDiagram hD) m) : (A.obj m).Obj :=
  fixedEnd (fun j => (hT.1.1 j).1) hC
    ((HoPoint.map (hZ' := isSegalSpace_firstSlice hC (m : SegalGamma))
      (lineMap ι (m : SegalGamma))).obj x)

variable (hx : ∀ (j : levelPoint ((A.obj m).cells 1) 0), levelObject (markObj (A.obj m) j) = j)

include hx in
/-- Its mark is the object read. -/
theorem markedObj_partEnd (x : gammaLevel (hoPointsDiagram hD) m) :
    markedObj (hT.2 m) (partEnd hT hD ι hC x) =
      ((partReadingAt hT.1 hD ι (fun j => isSegalSpace_firstSlice hC j) (m : SegalGamma) ⋙
        FFT.mapPointed (FFT.markMapId (cellsMarked (fun j => (hT.1.1 j).1) (m : SegalGamma)))
          ha).obj x).obj :=
  (markedObj_fixedEnd _ hT hC hx _).trans (FFT.obj_mapPointed_id ha _).symm

variable (hB : IsSymmetricMonoidal (repointed A (pointingTarget τ)))
  [SSet.KanComplex (((A.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)]

omit [∀ m, SSet.KanComplex (Q.obj m)]
  [SSet.KanComplex (((A.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)] in
/-- The map of a diagram through the marked part. -/
theorem map_comp_markedToLine :
    gammaFunctor (hoPointsMap hD hT.1 (ι ≫ markedPartι _ _ ≫ repointedι A (pointingTarget τ))) m =
      HoPoint.map (hZ' := isSegalSpace_firstSlice hC (m : SegalGamma))
          (lineMap ι (m : SegalGamma)) ⋙
        markedToLine (fun j => (hT.1.1 j).1) hT hC :=
  gammaFunctor_hoPointsMap_comp hD hC hT.1 ι _ m

/-- The isomorphism to the image of the new object. -/
def partPath (x : gammaLevel (hoPointsDiagram hD) m) :
    (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ markedPartι _ _ ≫
        repointedι A (pointingTarget τ))) m).obj x ≅
      (hoPointsFunctor hT m).obj (hoCat.mk (partEnd hT hD ι hC x)) :=
  (eqToIso (map_comp_markedToLine hT hD ι hC)).app x ≪≫
    markedPath (fun j => (hT.1.1 j).1) hT hC hx hB
      ((HoPoint.map (hZ := isSegalSpace_firstSlice hD (m : SegalGamma))
        (hZ' := isSegalSpace_firstSlice hC (m : SegalGamma)) (lineMap ι (m : SegalGamma))).obj x)

/-- **A morphism goes to the class of the 1-morphism it is read as.** -/
theorem map_partReadingAt_pins {x y : gammaLevel (hoPointsDiagram hD) m} (φ : x ⟶ y)
    {f : MarkedArr (cellsMarked (fun j => (hT.1.1 j).1) (m : SegalGamma))
      ((partReadingAt hT.1 hD ι (fun j => isSegalSpace_firstSlice hC j) (m : SegalGamma) ⋙
        FFT.mapPointed (FFT.markMapId _) ha).obj x).obj
      ((partReadingAt hT.1 hD ι (fun j => isSegalSpace_firstSlice hC j) (m : SegalGamma) ⋙
        FFT.mapPointed (FFT.markMapId _) ha).obj y).obj}
    {π : FFT.Pointing
      ((partReadingAt hT.1 hD ι (fun j => isSegalSpace_firstSlice hC j) (m : SegalGamma) ⋙
        FFT.mapPointed (FFT.markMapId _) ha).obj x).point
      ((partReadingAt hT.1 hD ι (fun j => isSegalSpace_firstSlice hC j) (m : SegalGamma) ⋙
        FFT.mapPointed (FFT.markMapId _) ha).obj y).point f}
    (h : (partReadingAt hT.1 hD ι (fun j => isSegalSpace_firstSlice hC j) (m : SegalGamma) ⋙
        FFT.mapPointed (FFT.markMapId _) ha).map φ = FFT.PointedObj.homMk f π) :
    (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ markedPartι _ _ ≫
        repointedι A (pointingTarget τ))) m).map φ =
      (partPath hT hD ι hC hx hB x).hom ≫ (hoPointsFunctor hT m).map (markedClass (hT.2 m)
        (markedObj_partEnd hT hD ι hC ha hx x) (markedObj_partEnd hT hD ι hC ha hx y) f) ≫
          (partPath hT hD ι hC hx hB y).inv := by
  obtain ⟨f₀, π₀, h₀, he⟩ := FFT.exists_homMk_eq_of_mapPointed_id ha _ h
  exact map_conj_of_eq (map_comp_markedToLine (m := m) hT hD ι hC) φ _ _
    (congrArg (hoPointsFunctor hT m).map (markedClass_eq_of_edge (hT.2 m) he))
    (map_markedReading_pins (fun j => (hT.1.1 j).1) hT hC hx hB _ h₀)

end BraidedDualizability.FramedPart

end
