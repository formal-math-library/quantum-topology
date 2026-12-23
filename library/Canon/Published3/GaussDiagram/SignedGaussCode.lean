import Canon.Diagram.SphereProjection
import Canon.GaussDiagram.BasedRealizable

/-!
# Signed Gauss codes of a knot

Run once through a plane diagram of a knot, from a point that is not a crossing. The crossings met
on the way, each noted as an over- or an under-passage together with the sign of the crossing, form
a signed Gauss code of the knot. A based Gauss diagram is such a word.

## Main definitions

* `Published3.IsSignedGaussCode w K`: the word `w` is a signed Gauss code of the knot `K` in the
  3-sphere.
-/

open scoped Manifold

namespace Published3

/-- The based Gauss diagram `w` is a **signed Gauss code** of the knot `K` in the 3-sphere: some
plane diagram of `K`, run through once from a point that is not a crossing, meets its crossings in
the order of the positions of `w`. It passes over at the tails and under at the heads of the arrows,
and the signs of the arrows are the signs of the crossings.

See more: standard textbooks
Convention: the knot has no direction, and the diagram is run through in either direction; the crossings themselves carry no names. -/
def IsSignedGaussCode (w : BasedGaussDiagram)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (D : Diagram.PlaneDiagram 1) (G : GaussDiagramB 1),
    D.IsDiagramOfSphere K ∧ D.HasGaussDiagram G ∧ w.IsCutOf G

end Published3
