/-
The marked space of pointed cells of a presented space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedMonoidal
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PointProducts

/-!
# The marked space of pointed cells

Over the pointed space of a presented space lie the markings of its chains by pointings between
the points of their objects. When products of points are points they form a symmetric monoidal
4-fold Segal space.

* `BraidedDualizability.RigidField.markedSpace`, `isSymmetricMonoidal_markedSpace`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor

namespace BraidedDualizability.RigidField

open Reading FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (R : SubBrTens k) (hA : IsSymmetricMonoidal A)

/-- The pointed space with a marking of every chain by pointings. -/
abbrev markedSpace : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4 :=
  markedPart (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
    (markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1))

/-- The map forgetting the markings. -/
abbrev markedSpaceι : markedSpace P hP R hA ⟶ pointed P hP R :=
  markedPartι (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R)))
    (markingsProj (readingMarks (τ := pointSpaceι P hP R) fun m => (hA.1 m).1))

variable {P hP R}

/-- **The marked space is symmetric monoidal.** -/
theorem isSymmetricMonoidal_markedSpace
    (hprod : ∀ (m : ℕ) z, (∀ β, IsPointAt P hP R
      (((pointFibre A e).map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z)) →
        IsPointAt P hP R z) :
    IsSymmetricMonoidal (markedSpace P hP R hA) :=
  isSymmetricMonoidal_markedPart_readingMarks hA
    (isSymmetricMonoidal_repointed hA (kanComplex_pointSpace P hP R hA)
      (isWeakEquivalence_pointSpace P hP R hA hprod))

end BraidedDualizability.RigidField

end
