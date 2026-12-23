/-
Links whose projection to the plane has no triple points.
-/
import Canon.Diagram.Projection

/-!
# Triple points of the projection of a link

A link of `ℝ³` is projected to the plane along the vertical direction.  A triple point of the
projection is a point of the plane over which lie three different points of the link.  A regular
projection has none.

## Main definition

* `Published3.HasNoTriplePoint L`: the vertical projection of the link `L` has no triple points.
-/

open scoped Manifold

namespace Published3

/-- The vertical projection `(x, y, z) ↦ (x, y)` of the link `L` of `ℝ³` has **no triple points**:
at most two points of the link lie over each point of the plane.

See more: standard textbooks
Convention: the projection is along the third coordinate axis; a point over which more than three points of the link lie counts as a triple point too. -/
def HasNoTriplePoint {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ q : EuclideanSpace ℝ (Fin 2), {p ∈ L.carrier | Diagram.vertProj p = q}.encard ≤ 2

end Published3
