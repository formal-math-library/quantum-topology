/-
Links in Euclidean 3-space that realize a given link diagram.
-/
import Canon.Diagram.Presents

/-!
# Links that realize a diagram

A link in `ℝ³` in general position is drawn by its projection to the plane.  The link realizes a
given diagram when this drawing is the diagram.  Every link has a diagram that some link isotopic to
it realizes; the link itself realizes only the one that shows it from above.

## Main definitions

* `Published3.Realizes L P o`: the link `L` realizes the oriented diagram `(P, o)`.
-/

open scoped Manifold

namespace Published3

/-- The link `L` in `ℝ³` **realizes** the oriented link diagram `(P, o)`: the projection of `L`
itself along the vertical direction is regular, and it gives the diagram `P`.  Its transverse double
points correspond to the crossings of `P`, at each of them the higher branch of `L` is the over
strand, and `L` runs from crossing to crossing along the arcs of `P`, in the direction of `o`.

See more: hass-lagarias-pippenger-complexity p.8
See more: cdm-vassiliev-book p.21
Convention: the link is seen from above, that is, projected to its first two coordinates; a diagram is given by its code, with the direction `o` in which the parametrized link runs through it; that a link isotopic to `L` has the diagram is `Diagram.PD.IsDiagramOf`. -/
def Realizes {k : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (P : Diagram.PD) (o : P.Orientation) : Prop :=
  ∃ D : Diagram.PlaneDiagram k, P.Presents o D ∧ D.IsProjectionOf L

end Published3
