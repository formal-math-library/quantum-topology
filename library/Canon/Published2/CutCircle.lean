/-
Cutting the circle that carries a chord diagram.
-/
import Canon.Lemmas.StrandChord.ClosureBijective

/-!
# Cutting the circle of a chord diagram

Closing a line into a circle turns the chord diagrams on a line into chord diagrams on a circle.
Modulo the four-term relations this is an isomorphism: the class of the diagram on a line that one
gets by cutting the circle does not depend on the place of the cut.

## Main definition

* `Published2.CutCircle.cutChords R`: the isomorphism from the chord diagrams on a circle to the
  chord diagrams on a line that cuts the circle.
-/

namespace Published2.CutCircle

/-- **Cutting the circle** of chord diagrams: the linear isomorphism from the chord diagrams on a
circle to the chord diagrams on a line, modulo the four-term relations on both sides, that cuts the
circle at any point.  It is the inverse of the map that closes the line into a circle.

See more: cdm-vassiliev-book p.116
Convention: the line is the one strand of `StrandChord.ChordAlgebra R (Fin 1)`, directed from the top down, so that the first factor of a product comes first on the circle. -/
noncomputable def cutChords (R : Type*) [CommRing R] :
    ChordDiagram.Space R 1 ≃ₗ[R] StrandChord.ChordAlgebra R (Fin 1) :=
  (LinearEquiv.ofBijective _ (StrandChord.ChordAlgebra.closure_single_bijective R)).symm

end Published2.CutCircle
