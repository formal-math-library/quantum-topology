/-
Positive tangent vectors of the boundary of an oriented surface.
-/
import Canon.Manifold.PointsInward
import Canon.Manifold.SpinBoundary

/-!
# Positive boundary vectors

The boundary of an oriented surface is oriented by the rule of the outward normal: at a boundary
point a vector tangent to the boundary is positive when an outward vector followed by it is a
positive basis of the tangent plane.  With the surface on the left, one walks along the boundary in
the direction of its positive vectors.

## Main definition

* `Published2.MarkedSurface.IsPositiveBoundaryVector o p v`: the tangent vector `v` at `p` points
  along the oriented boundary.
-/

namespace Published2.MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- The tangent vector `v` at the point `p` of the surface `S` with orientation `o` is a **positive
boundary vector**: `p` is a boundary point, `v` is tangent to the boundary, and `v` is positive for
the orientation that the boundary inherits from `S`.  This means that some tangent vector at `p`
that points out of `S`, followed by `v`, is a basis of the tangent plane with the orientation `o`.

See more: hutchings-lee-circle-valued-morse-sw p.8
See more: standard textbooks
Convention: outward normal first, as on the page, whose rule is used in dimension two; equivalently, `v` followed by an inward vector is a positive basis. -/
def IsPositiveBoundaryVector (o : Manifold.Orientation I S) (p : S) (v : TangentSpace I p) :
    Prop :=
  v ∈ Manifold.boundaryTangentSpace I p ∧
    ∃ (h : 2 = Module.finrank ℝ E)
      (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p)),
      Manifold.IsOutwardPointing I p (b (Fin.cast h 0)) ∧ b (Fin.cast h 1) = v ∧
        b.orientation = o.toFun p

end Published2.MarkedSurface
