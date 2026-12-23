/-
Chord diagrams and Jacobi diagrams on strands form the same algebra.
-/
import Canon.Lemmas.Jacobi.StrandResolution.Algebra

/-!
# Chord diagrams and Jacobi diagrams on strands

A chord diagram is a Jacobi diagram without vertices off the skeleton, and by STU relations every
Jacobi diagram is a combination of chord diagrams.  So the chord diagrams on strands modulo the
four-term relations and the Jacobi diagrams on the same strands modulo STU span the same algebra.

## Main definitions

* `Published3.ChordDiagram.reverseStrands R X`: the reversal of the orientation of all strands.
* `Published3.ChordDiagram.jacobiEquiv R X`: the isomorphism of the two algebras.
-/

noncomputable section

namespace Published3.ChordDiagram

open Jacobi StrandChord

/-- The operation that reverses the orientation of all strands, on the algebra of chord diagrams on
the strands `X`: the linear bijection that sends the class of a diagram to the class of the diagram
in which the end points on every strand come in the opposite order.  It is inverse to itself and
reverses the order of products.

See more: cdm-vassiliev-book p.139
See more: cdm-vassiliev-book p.154
Convention: the first source has the reversal `τ` for one Wilson loop, the second replaces the loop by any skeleton, here a family of strands; no sign occurs, as the number of end points is even. -/
def reverseStrands (R : Type*) [CommRing R] (X : Type) [DecidableEq X] :
    ChordAlgebra R X ≃ₗ[R] ChordAlgebra R X :=
  StrandResolution.turnAllEquiv R X

variable (R : Type*) [CommRing R] (X : Type) [Fintype X] [DecidableEq X]

/-- The isomorphism from the algebra of chord diagrams on the strands `X`, modulo the four-term
relations, to the algebra of Jacobi diagrams on the strands `X`, modulo STU, IHX and antisymmetry.
It sends the class of a chord diagram to the class of the same diagram, read as a Jacobi diagram all
of whose vertices lie on the strands.  Its inverse replaces a Jacobi diagram by a combination of
chord diagrams obtained by resolving its vertices off the strands by STU relations.

See more: bar-natan-vassiliev-invariants p.7
See more: cdm-vassiliev-book p.155
See more: cdm-vassiliev-book p.158
Convention: the first source has a circle, the others any skeleton, here finitely many strands; in both algebras the first factor of a product is the upper one, and a strand of a chord diagram is read from its upper end to its lower end. -/
def jacobiEquiv : ChordAlgebra R X ≃ₐ[R] TangleSpace R fun _ : X => SiteKind.interval :=
  StrandResolution.downAlgEquiv R X

end Published3.ChordDiagram

end
