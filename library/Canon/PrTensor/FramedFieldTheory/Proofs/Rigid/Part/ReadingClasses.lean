/-
The reading of a part of the marked space and the classes of 1-morphisms.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PartReadingPins
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.DualClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartReading

/-!
# Classes of the readings over the marked space

Over a presented space the reading of a diagram over the marked space of pointed cells sends
every morphism to a pointed 1-morphism whose class, along paths to the images of the new
objects, is the image of the morphism.

* `BraidedDualizability.RigidField.exists_path_partReading`: the paths.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FramedPointing (hoPointsMap)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- A class along isomorphisms moves along an isomorphism of functors. -/
theorem map_eq_of_iso {C : Type*} [Category C] {E : Type*} [Category E] {F F' : C ⥤ E}
    (i : F ≅ F') {x y : C} (f : x ⟶ y) {X Y : E} (p : F'.obj x ≅ X) (q : F'.obj y ≅ Y)
    {r : X ⟶ Y} (h : F'.map f = p.hom ≫ r ≫ q.inv) :
    F.map f = (i.app x ≪≫ p).hom ≫ r ≫ (i.app y ≪≫ q).inv := by
  simp [← reassoc_of% h]

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} (hA : IsSymmetricMonoidal A)
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hD : IsSymmetricMonoidal D)
  (ι : D ⟶ markedSpace P hP R hA)

/-- **Morphisms go to the classes of their readings**, along paths to the images of the new
objects. -/
theorem exists_path_partReading :
    let G := gammaFunctor (hoPointsMap hD P.monoidal.1
      ((ι ≫ markedSpaceι P hP R hA) ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R))) 1
    ∃ (Xv : gammaLevel (hoPointsDiagram hD) 1 → (A.obj (1 : ℕ)).Obj)
      (hXv : ∀ x, markedObj (P.monoidal.2 (1 : ℕ)) (Xv x) = ((partReading hA ι hD).obj x).obj)
      (path : ∀ x, G.obj x ≅ (hoPointsFunctor P.monoidal 1).obj (hoCat.mk (Xv x))),
      ∀ {x y} (f : x ⟶ y) {m : MarkedArr (isMarked_levelCells P.complete.1.1)
          ((partReading hA ι hD).obj x).obj ((partReading hA ι hD).obj y).obj}
        {π : FFT.Pointing ((partReading hA ι hD).obj x).point
          ((partReading hA ι hD).obj y).point m},
        (partReading hA ι hD).map f = FFT.PointedObj.homMk m π →
          G.map f = pointsClass Xv hXv path m := by
  have := kanComplex_pointSpace P hP R hA
  have hM := isSymmetricMonoidal_markedSpace hA (isPointAt_of_segal (R := R) hP)
  have hB := isSymmetricMonoidal_repointed (g := pointingTarget (pointSpaceι P hP R)) hA
    (kanComplex_pointSpace P hP R hA)
    (isWeakEquivalence_pointSpace P hP R hA (isPointAt_of_segal hP))
  have : SSet.KanComplex (((A.obj ((1 : ℕ) : SegalGamma)).slice 0 (zeroIndex 4)) _⦋0⦌) :=
    (isSegalSpace_firstSlice hA ((1 : ℕ) : SegalGamma)).1 0
  have hφ : (ι ≫ markedSpaceι P hP R hA) ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R) =
      ι ≫ markedPartι (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
        (markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1)) ≫
          repointedι (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)) :=
    Category.assoc _ _ _
  rw [hφ]
  -- The general statements are at `2 + 1` directions after the first, the goal at `3`.
  have h₃ : ∀ φ : D ⟶ A, gammaFunctor (hoPointsMap (n := 3) hD P.monoidal.1 φ) 1 =
      gammaFunctor (hoPointsMap (n := 2 + 1) hD P.monoidal.1 φ) 1 := fun _ => rfl
  have ha := partBase_eq (hP := hP) hA
  refine ⟨partEnd P.monoidal hD ι hM,
    markedObj_partEnd P.monoidal hD ι hM ha fun j => levelObject_markObj j,
    fun x => (eqToIso (h₃ _)).app x ≪≫
      partPath (m := 1) P.monoidal hD ι hM (fun j => levelObject_markObj j) hB x,
    fun {x y} f m π h => ?_⟩
  have key := map_partReadingAt_pins (m := 1) P.monoidal hD ι hM ha
    (fun j => levelObject_markObj j) hB f h
  refine map_eq_of_iso (eqToIso (h₃ _)) f _ _ (key.trans ?_)
  refine congrArg₂ (fun a b => a ≫ b) ?_ (congrArg₂ (fun a b => a ≫ b) ?_ ?_) <;> rfl

end BraidedDualizability.RigidField

end
