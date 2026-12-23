/-
Proof that the Gauss diagrams of plane link diagrams are planar.
-/
import Canon.Port.GaussPlanarity.Statements
import Canon.Lemmas.GaussDiagram.PlanarRibbonGraph

/-!
# Proof: planarity of drawn Gauss diagrams
-/

open scoped Manifold

-- the same instance as in the statement, whatever the imports
attribute [local instance 10000] chartedSpaceSelf

namespace Port

/-- A Gauss diagram drawn in the plane as a diagram of a link has a ribbon graph of genus zero.

Route: the code read off the Gauss diagram is marked on the plane diagram
(`GaussDiagramB.isMarking_rawCode`); a marked code satisfies Euler's formula by winding numbers
(`Diagram.RawPD.IsMarking.isPlanar`); its darts, faces and pieces are the half-edges, boundary
circles and components of the ribbon graph
(`GaussDiagramB.genus_ribbonGraph_of_hasGaussDiagram`).  The link plays no part. -/
theorem genus_ribbonGraph_eq_zero_proved {n : ℕ} (G : GaussDiagramB n)
    (D : Diagram.PlaneDiagram n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hG : D.HasGaussDiagram G) (hL : D.IsDiagramOf L) :
    G.ribbonGraph.genus = 0 :=
  GaussDiagramB.genus_ribbonGraph_of_hasGaussDiagram hG

end Port
