import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.SmallDiagrams

/-!
# The circle with one chord

## Main definition

* `Published2.JacobiDiagram.circleChord k`: the class of the closed Jacobi diagram that consists of
  the circle and one chord.
-/

namespace Published2.JacobiDiagram

open Jacobi

/-- The **diagram `Θ` with one chord**, in the space of closed Jacobi diagrams: the class of the
circle with a single edge, whose two ends lie on the circle.  There are no trivalent vertices off
the circle.  It arises from the strut by attaching its two legs to the circle.

See more: cdm-vassiliev-book p.152
See more: bar-natan-lawrence-rational-surgery-formula p.43
Convention: over any commutative ring. -/
noncomputable def circleChord (k : Type*) [CommRing k] : ClosedSpace k :=
  TangleSpace.of k _ SmallDiagram.strut

end Published2.JacobiDiagram
