/-
The Gauss diagram of a plane knot diagram.
-/
import Canon.Virtual.GaussDiagramOf

/-!
# The Gauss diagram of a knot diagram

A plane knot diagram is a closed curve in the plane, the image of a parametrization of the
oriented circle, with finitely many transversal double points, at each of which one branch is
marked as passing over the other.  Its Gauss diagram is drawn on the parameter circle: the two
parameters of each crossing are joined by an arrow that points from the overcrossing branch to the
undercrossing branch and carries the local writhe of the crossing.

`Diagram.PlaneDiagram.HasGaussDiagram` is the relation for diagrams of links with any number of
components, where the Gauss diagram has one circle for each component; for one component the two
relations agree.

## Main definitions

* `Diagram.PlaneDiagram.HasKnotGaussDiagram D G`: `G` is the Gauss diagram of the plane knot
  diagram `D`.
-/

namespace Diagram.PlaneDiagram

/-- `G` is the Gauss diagram of the plane knot diagram `D`.  The circle of `G` is the parameter
circle of `D`, the real line modulo `2π`.  The arrow ends of `G` are placed at parameters `θ e`
in `[0, 2π)`, and the cyclic word of `G` lists them in the order of increasing parameter.  Each
arrow joins the two parameters of one crossing: its tail `(a, false)` is at a parameter on the
overcrossing branch and its head `(a, true)` at the parameter on the undercrossing branch over
the same point of the plane, so that the arrow runs from the overcrossing point to the
undercrossing point; its sign is `1` exactly if the local writhe of the crossing is `1`.  Every
crossing has its arrow, so that the arrow ends are exactly the parameters that `D` maps to a
crossing.  A Gauss diagram `GaussDiagramB 1` keeps the cyclic order of the arrow ends only, so
it does not change under orientation-preserving homeomorphisms of the circle.

See more: cdm-vassiliev-book p.34
See more: cdm-vassiliev-book p.34
Convention: a relation between `D` and `G`: the arrows of `G` are numbered arbitrarily, so `G` is determined by `D` up to renumbering; it is `Diagram.PlaneDiagram.HasGaussDiagram` for one circle. -/
def HasKnotGaussDiagram (D : Diagram.PlaneDiagram 1) (G : GaussDiagramB 1) : Prop :=
  ∃ (ends : List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
    G.circle 0 = (ends : Cycle (Fin G.arrows × Bool)) ∧
      (ends.Pairwise fun e e' => θ e < θ e') ∧
      (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
      (∀ a, D 0 (θ (a, false)) = D 0 (θ (a, true)) ∧
        D.IsOver 0 (θ (a, false)) ∧ ¬ D.IsOver 0 (θ (a, true)) ∧
          (G.sign a = 1 ↔ D.localWrithe (D 0 (θ (a, false))) = 1)) ∧
      ∀ s t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi →
        D 0 s = D 0 t → D.IsOver 0 s → ¬ D.IsOver 0 t →
          ∃ a, θ (a, false) = s ∧ θ (a, true) = t

end Diagram.PlaneDiagram
