/-
The crossings of the vertical projection of a curve in space, and their signs.
-/
import Canon.Diagram.Projection

/-!
# Crossings of the projection of a space curve

A knot in `ℝ³`, closed or long, is drawn by projecting it along the vertical direction to the plane.
Two parameters `s ≠ t` of the knot over the same point of the plane give a crossing of the diagram,
and the higher of the two branches passes over the other.  The crossing is positive when the
direction of the lower branch points to the left of the direction of the upper one.

* `Published.Diagram.IsCrossing γ s t`: the parameters `s` and `t` of the curve `γ` give a crossing,
  with the branch at `s` above the branch at `t`.
* `Published.Diagram.IsPositiveCrossing γ s t`: this crossing is positive.
-/

namespace Published.Diagram

open _root_.Diagram

/-- The parameters `s` and `t` of the space curve `γ` give a *crossing* of its vertical projection,
the branch through `s` being the overcrossing and the branch through `t` the undercrossing: the two
points of the curve lie over the same point of the plane, and the point at `s` is the higher one.

See more: cdm-vassiliev-book p.21
Convention: the vertical direction is the third coordinate axis, and the diagram is seen from above; `γ` is any map of the line into `ℝ³`, such as a long knot or a periodic parametrisation of a knot; when its projection is no knot diagram, double points that are not transversal count as well. -/
def IsCrossing (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : Prop :=
  vertProj (γ s) = vertProj (γ t) ∧ γ t 2 < γ s 2

/-- The crossing of the projection of the space curve `γ` with the overcrossing at the parameter `s`
and the undercrossing at `t` is *positive*: the projected velocity of the lower branch points to the
left of the projected velocity of the upper branch.

See more: cdm-vassiliev-book p.22
Convention: the turn through less than `π` from the direction of the upper branch to that of the lower branch is counterclockwise at a positive crossing, as for `Diagram.PlaneDiagram.localWrithe`; the curve is smooth in the source, and a velocity that does not exist counts as zero. -/
def IsPositiveCrossing (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : Prop :=
  IsCrossing γ s t ∧
    0 < planeDet (deriv (fun u => vertProj (γ u)) s) (deriv (fun u => vertProj (γ u)) t)

end Published.Diagram
