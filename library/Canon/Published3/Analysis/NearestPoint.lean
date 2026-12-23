/-
The nearest-point projection of a neighbourhood of a set onto the set.
-/
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Nearest-point projections

A point near a smooth surface has exactly one nearest point on the surface, the foot of the
perpendicular from the point to the surface.  The sets with this property are the sets of positive
reach of Federer.

## Main definition

* `Published3.IsNearestPointProjection A δ ρ`: the map `ρ` is the nearest-point projection of the
  open `δ`-neighbourhood of the set `A` onto `A`.
-/

namespace Published3

/-- The map `ρ` is the **nearest-point projection** of the open `δ`-neighbourhood of the set `A`
onto `A`: every point `x` at a distance less than `δ` from `A` has exactly one nearest point in
`A`, and this point is `ρ x`.  Such a map exists exactly when the reach of `A` is at least `δ`, so
`A` is a set of positive reach if there is one for some positive `δ`.

See more: standard notion (H. Federer, Curvature measures, Definition 4.1)
Convention: the distance is that of the ambient space; the values of `ρ` at the other points are arbitrary. -/
def IsNearestPointProjection {X : Type*} [MetricSpace X] (A : Set X) (δ : ℝ) (ρ : X → X) : Prop :=
  ∀ x ∈ Metric.thickening δ A, ρ x ∈ A ∧ ∀ a ∈ A, a ≠ ρ x → dist x (ρ x) < dist x a

end Published3
