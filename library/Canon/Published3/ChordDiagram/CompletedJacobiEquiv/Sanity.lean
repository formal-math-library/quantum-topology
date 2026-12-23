/-
Tests for the isomorphism of series of chord diagrams and of Jacobi diagrams on strands.
-/
import Canon.Published3.ChordDiagram.CompletedJacobiEquiv
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Published3.ChordDiagram.JacobiEquiv.Sanity

/-!
# Tests for series of chord diagrams and of Jacobi diagrams

* The terms of an image are the images of the terms, and the exponentials correspond.
* The isomorphism is the map of the library from series of chord diagrams to series of Jacobi
  diagrams, read downwards.
-/

noncomputable section

namespace Published3.ChordDiagram

open Jacobi StrandChord FiniteTypeFoundations

variable (R : Type*) [CommRing R] (X : Type) [DecidableEq X] [Fintype X]

/-- Value. The term of degree `d` of the image of a formal sum is the image of its term of degree
`d`. -/
theorem component_completedJacobiEquiv (x : CompletedChordAlgebra R X) (d : ℕ) :
    GradedCompletion.component (TangleSpace.degreePart R fun _ : X => SiteKind.interval) d
        (completedJacobiEquiv R X x) =
      jacobiEquiv R X (GradedCompletion.component (ChordAlgebra.degreePart R X) d x) :=
  component_gradedCompletionEquiv _ _ x d

/-- Property. The exponential of a series of chord diagrams goes to the exponential of its image. -/
theorem completedJacobiEquiv_exp [Algebra ℚ R] (x : CompletedChordAlgebra R X) :
    completedJacobiEquiv R X (GradedCompletion.exp x) =
      GradedCompletion.exp (completedJacobiEquiv R X x) :=
  StrandResolution.completedDownEquiv_exp x

/-- Property. The terms of an image are those that the map of the library, which reads every strand
of a chord diagram upwards, takes on the series with all strands reversed. -/
theorem component_completedJacobiEquiv_eq (x y : CompletedChordAlgebra R X)
    (h : ∀ d, GradedCompletion.component (ChordAlgebra.degreePart R X) d y =
      reverseStrands R X (GradedCompletion.component (ChordAlgebra.degreePart R X) d x)) (d : ℕ) :
    GradedCompletion.component (TangleSpace.degreePart R fun _ : X => SiteKind.interval) d
        (completedJacobiEquiv R X x) = (completedChordsToJacobi R (fun _ => false) y).1 d := by
  rw [component_completedJacobiEquiv, completedChordsToJacobi_apply, h,
    ← jacobiEquiv_reverseStrands, (reverseStrands_mul R X _ 1).1]

end Published3.ChordDiagram

end
