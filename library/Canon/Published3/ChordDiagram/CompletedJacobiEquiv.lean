/-
Formal series of chord diagrams and of Jacobi diagrams on strands.
-/
import Canon.Lemmas.Links3.ChordDiagram.GradedCompletionEquiv
import Canon.Published3.ChordDiagram.JacobiEquiv

/-!
# Formal series of chord diagrams and of Jacobi diagrams on strands

The isomorphism of the algebra of chord diagrams on strands with the algebra of Jacobi diagrams on
the same strands keeps the degree, so it acts on formal series of diagrams.

## Main definitions

* `Published3.ChordDiagram.completedJacobiEquiv R X`: the isomorphism of the completed algebras.
-/

noncomputable section

namespace Published3.ChordDiagram

open Jacobi StrandChord

variable (R : Type*) [CommRing R] (X : Type) [Fintype X] [DecidableEq X]

/-- The isomorphism from the completed algebra of chord diagrams on the strands `X` to the completed
algebra of Jacobi diagrams on the strands `X`: on formal sums of diagrams it is the isomorphism
`Published3.ChordDiagram.jacobiEquiv` in every degree.

See more: cdm-vassiliev-book p.154
See more: cdm-vassiliev-book p.155
See more: cdm-vassiliev-book p.478
Convention: the skeleton consists of finitely many strands; the completions are the graded ones for the degree, half the number of vertices, which the isomorphism of chord diagrams and closed diagrams keeps. -/
def completedJacobiEquiv : CompletedChordAlgebra R X ≃ₐ[R]
    GradedCompletion (TangleSpace.degreePart R fun _ : X => SiteKind.interval) :=
  gradedCompletionEquiv (jacobiEquiv R X) fun _ _ => StrandResolution.downEquiv_mem_degreePart

end Published3.ChordDiagram

end
