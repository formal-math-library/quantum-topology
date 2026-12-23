/-
The product of the area forms pulled back by the directions of the edges of a diagram.
-/
import Canon.Jacobi.KnotIntegral

/-!
# The integrand of a configuration space integral

Every edge of a uni-trivalent graph whose vertices are distinct points of space has a direction, a
point of the sphere.  The integrand of the configuration space integral of the graph is the product
of the area forms of the sphere pulled back by these directions.

## Main definition

* `Published3.edgeFormProduct D p w`: the value of this form at the positions `p` of the vertices on
  the velocities `w`.
-/

noncomputable section

namespace Published3

variable {t s : ℕ}

/-- The **integrand of the configuration space integral** of a graph `D`, the form `∧_e φ_e^* ω` at
the positions `p` of the vertices: `ω` is the rotation-invariant area form of total mass one on the
sphere and `φ_e` the direction of the edge `e`.  Its degree is twice the number of edges; the
arguments are velocities of the vertices and are named by the half-edges, listed edge by edge, each
tail before its head.

See more: ohtsuki-problems-invariants p.58; poirier-configuration-space-integral p.3; thurston-integral-expressions-vassiliev p.27
Convention: reversing an edge changes two signs, so the choice of the tails, `Jacobi.Diagram.edgeTails`, does not matter; meant for positions at which the two ends of every edge are distinct. -/
def edgeFormProduct (D : Jacobi.Diagram (Fin t) (Fin s))
    (p : Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3))
    (w : Jacobi.HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  D.directionFormValue D.edgeTails p w

end Published3

end
