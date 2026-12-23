/-
Chord diagrams on strands read as Jacobi diagrams without trivalent vertices.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap

/-!
# Chord diagrams as Jacobi diagrams

A chord diagram on strands is a Jacobi diagram without trivalent vertices. The strands are the
components of its skeleton: intervals, or circles when their two ends are joined. The four-term
relations follow from the relation STU, so this gives a linear map.

## Main definitions

* `Published2.ChordsAsJacobi.diagram D`: the chord diagram `D` as a Jacobi diagram.
* `Published2.ChordsAsJacobi.diagramClass R closed D`: its class.
* `Published2.ChordsAsJacobi.spaceMap R closed`: the linear map on the spaces of diagrams.
-/

noncomputable section

namespace Published2.ChordsAsJacobi

open StrandChord Jacobi FiniteTypeFoundations

variable {X : Type} [DecidableEq X]

/-- A chord diagram on the strands `X` as a Jacobi diagram: its legs are the end points of the
chords, its edges are the chords, it has no trivalent vertices, and its legs on a strand are in the
order of that strand.

See more: cdm-vassiliev-book p.135
See more: cdm-vassiliev-book p.155 -/
def diagram (D : StrandChord.Diagram X) : TangleDiagram X :=
  chordTangle D

variable (R : Type*) [CommRing R] (closed : X → Bool)

/-- The class of a chord diagram on the strands `X` in the space of Jacobi diagrams modulo the
relations AS, IHX and STU, on the skeleton in which the strand `x` is a circle when `closed x` holds
and an interval otherwise.

See more: cdm-vassiliev-book p.155 -/
def diagramClass (D : StrandChord.Diagram X) : TangleSpace R (skeletonKinds closed) :=
  TangleSpace.of R (skeletonKinds closed) (diagram D)

/-- The linear map from the chord diagrams on the strands `X` modulo the four-term relations to the
Jacobi diagrams modulo AS, IHX and STU, on the skeleton in which the strand `x` is a circle when
`closed x` holds and an interval otherwise. It sends a chord diagram to its class.

See more: cdm-vassiliev-book p.135
See more: cdm-vassiliev-book p.155 -/
def spaceMap : ChordAlgebra R X →ₗ[R] TangleSpace R (skeletonKinds closed) :=
  chordsToJacobi R closed

end Published2.ChordsAsJacobi

end
