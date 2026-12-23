/-
Exact pairings of the objects of a diagram read in valid pointed 1-morphisms over `RigidBrTens`.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.GammaFunctor
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.DualClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ObjectDuals
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.FreeAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartObjects

/-!
# Duals over a presented space

Let a map from a symmetric monoidal diagram to a presented space carry each object at `⟨1⟩` to a
point isomorphic to the class of a vertex under the pointed object reading it, and each morphism
to the class of its pointed 1-morphism. When the readings are the valid pointed 1-morphisms over
`RigidBrTens` and reach all its objects, every object of the diagram is in an exact pairing.

* `BraidedDualizability.RigidField.exists_exactPairing_of_reading`: the pairings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
  HigherCat.SegalDiagram PrTensor
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FramedPointing (hoPointsMap)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {R : SubBrTens k}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hD : IsSymmetricMonoidal D) (φ : D ⟶ A)
  {W₂ : SimplicialObject (SimplicialObject SSet.{u + 1})} {S₂ : Type (u + 1)}
  {σ₂ : W₂ _⦋0⦌ ⟶ discreteSpace S₂} {h₂ : IsMarked σ₂} {a₂ : MarkedBicat h₂}
  {Φ : gammaLevel (hoPointsDiagram hD) 1 ⥤ FFT.PointedObj
    (labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)))}
  [Φ.Faithful]

/-- **Duals of a diagram read in valid pointed 1-morphisms.** -/
theorem exists_exactPairing_of_reading (hR : R.IsRigidBrTens) (F : FFT.FoldReading a₂ Φ)
    (hpoint : ∀ x, IsPoint P (markedComparison P.complete) R (Φ.obj x).point)
    (hfull : ∀ {x y}
      {m : MarkedArr (isMarked_levelCells P.complete.1.1) (Φ.obj x).obj (Φ.obj y).obj}
      (π : FFT.Pointing (Φ.obj x).point (Φ.obj y).point m),
      IsValid P (markedComparison P.complete) R (q := (Φ.obj y).point)
          (t := compArr (Φ.obj x).point m) π →
        ∃ f : x ⟶ y, Φ.map f = FFT.PointedObj.homMk m π)
    (hvalid : ∀ {x y} (f : x ⟶ y)
      {m : MarkedArr (isMarked_levelCells P.complete.1.1) (Φ.obj x).obj (Φ.obj y).obj}
      (π : FFT.Pointing (Φ.obj x).point (Φ.obj y).point m), Φ.map f = FFT.PointedObj.homMk m π →
        IsValid P (markedComparison P.complete) R (q := (Φ.obj y).point)
          (t := compArr (Φ.obj x).point m) π)
    (hunit : letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
      IsInvertible (a := labelObj P (markedComparison P.complete)
        (vectObj P (markedComparison P.complete)))
        (Φ.obj (𝟙_ (gammaLevel (hoPointsDiagram hD) 1))).point)
    (hobj : ∀ X : R.Obj, ∃ (x : gammaLevel (hoPointsDiagram hD) 1)
      (b : PointFrame P (markedComparison P.complete) R (Φ.obj x).point),
      b.obj = ⟨⟨X.1, trivial⟩⟩)
    (Xv : gammaLevel (hoPointsDiagram hD) 1 → (A.obj (1 : ℕ)).Obj)
    (hXv : ∀ x, markedObj (P.monoidal.2 (1 : ℕ)) (Xv x) = (Φ.obj x).obj)
    (path : ∀ x, (gammaFunctor (hoPointsMap hD P.monoidal.1 φ) 1).obj x ≅
      (hoPointsFunctor P.monoidal 1).obj (hoCat.mk (Xv x)))
    (hmap : ∀ {x y} (f : x ⟶ y)
      {m : MarkedArr (isMarked_levelCells P.complete.1.1) (Φ.obj x).obj (Φ.obj y).obj}
      {π : FFT.Pointing (Φ.obj x).point (Φ.obj y).point m},
      Φ.map f = FFT.PointedObj.homMk m π →
        (gammaFunctor (hoPointsMap hD P.monoidal.1 φ) 1).map f = pointsClass Xv hXv path m) :
    letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram hD) 1, ∃ y, Nonempty (ExactPairing x y) := by
  let := (segalDiagram_hoPointsDiagram hD).monoidalCategory
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let hG := monoidalGammaFunctor (hoPointsMap hD P.monoidal.1 φ) (segalDiagram_hoPointsDiagram hD)
    (segalDiagram_hoPointsDiagram P.monoidal.1)
  exact exists_exactPairing_of_readings (fun x y => essSurj_markedHom P.complete x y)
    (freeAdjoints P _) hR (segalDiagram_hoPointsDiagram hD) F hpoint hfull hvalid hunit _ hG
    (classReading Xv hXv path hmap) (exists_dual_classes Xv hXv path hR hpoint hobj hunit hG)

end BraidedDualizability.RigidField

end
