/-
Gauss diagrams of plane link diagrams are planar.
-/
import Canon.GaussDiagram.RibbonGraph
import Canon.Virtual.GaussDiagramOf
import Canon.Diagram.Projection

/-!
# Planarity of drawn Gauss diagrams

A Gauss diagram is a combinatorial link diagram: crossings with signs and upper and lower
branches, glued along arcs, and it is a diagram of a virtual link.  When it is drawn in the plane
as a diagram of a link, its ribbon graph has genus zero.
-/

open scoped Manifold

namespace Port

/-- If a combinatorial link diagram `G`, given as a Gauss diagram, is drawn in the plane by the
plane diagram `D`, a diagram of the link `L`, then it is planar as a virtual diagram: the ribbon
graph that it determines has genus zero.

Catalogue: qt-thm-w-alias-linkdiagram-drawing-isplanar-oflinkdiagram -/
theorem genus_ribbonGraph_eq_zero {n : ℕ} (G : GaussDiagramB n) (D : Diagram.PlaneDiagram n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : D.HasGaussDiagram G) (hL : D.IsDiagramOf L) :
    G.ribbonGraph.genus = 0 :=
  sorry

end Port
