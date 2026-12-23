/-
The isomorphism between the chord diagrams and the Jacobi diagrams on a skeleton.
-/
import Canon.Lemmas.Published5.SkeletonChords

/-!
# Chord diagrams and Jacobi diagrams on a skeleton

A skeleton consists of finitely many oriented intervals and circles. A chord diagram on it is a
Jacobi diagram without trivalent vertices, and the four-term relations follow from the STU
relations. This gives a map from the chord diagrams modulo the four-term relations to the Jacobi
diagrams modulo the relations STU, IHX and AS. It is an isomorphism, as Bar-Natan proves for one
circle.

## Main definitions

* `Published5.chordJacobiEquiv R closed`: the isomorphism, for the skeleton whose component `x` is a
  circle when `closed x` is true and an interval otherwise.
-/

namespace Published5

open StrandChord Jacobi FiniteTypeFoundations

variable (R : Type*) [CommRing R] {X : Type} [DecidableEq X] (closed : X → Bool)

/-- The space of the chord diagrams on a skeleton modulo the four-term relations. The circles of the
skeleton are cut open, so that a chord diagram is drawn on the strands `X`. Two chord diagrams on
the strands are equal in the space when they are the same diagram on the skeleton: on a circle only
the cyclic order of the end points counts. A four-term relation on the skeleton is one on the
strands, if the circles are cut at points where no end point moves. -/
abbrev chordJacobiEquiv.ChordSpace : Type _ :=
  ChordAlgebra R X ⧸ Submodule.span R {y | ∃ D E : StrandChord.Diagram X,
    TangleDiagram.Iso (skeletonKinds closed) (chordTangle D) (chordTangle E) ∧
    y = ChordAlgebra.of R X D - ChordAlgebra.of R X E}

/-- The **isomorphism between the chord diagrams and the Jacobi diagrams** on a skeleton of finitely
many oriented intervals and circles: the linear isomorphism from the chord diagrams modulo the
four-term relations to the Jacobi diagrams modulo the relations STU, IHX and AS that reads a chord
diagram as a Jacobi diagram without trivalent vertices.

See more: cdm-vassiliev-book p.135
See more: cdm-vassiliev-book p.154
Convention: any finite skeleton, where the theorem has one circle; any commutative ring of coefficients; all degrees at once; the relations AS and IHX, which follow from STU, are imposed too. -/
noncomputable def chordJacobiEquiv [Fintype X] :
    chordJacobiEquiv.ChordSpace R closed ≃ₗ[R] TangleSpace R (skeletonKinds closed) :=
  (Submodule.quotEquivOfEq _ _ (SkeletonChords.ker_chordsToJacobi R closed).symm).trans
    ((chordsToJacobi R closed).quotKerEquivOfSurjective
      (SkeletonChords.chordsToJacobi_surjective R closed))

end Published5
