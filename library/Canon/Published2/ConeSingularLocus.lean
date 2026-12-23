/-
The singular locus of a hyperbolic cone manifold.
-/
import Canon.Hyperbolic.UpperHalfSpace

/-!
# The singular locus of a hyperbolic cone manifold

A point of a hyperbolic cone manifold of dimension three has a neighbourhood that is isometric to a
ball of hyperbolic space or to a hyperbolic cone.  The points that only have neighbourhoods of the
second kind make up the singular locus, a geodesic link.

## Main definitions

* `Published2.ConeManifold.singularLocus Y`: the singular locus of the hyperbolic cone manifold `Y`.
-/

open Hyperbolic Metric

namespace Published2.ConeManifold

/-- The singular locus of a hyperbolic cone manifold `Y` of dimension three: the set of the points
that are not the centre of a ball of `Y` isometric to a ball of hyperbolic space.

See more: purcell-hyperbolic-knot-theory p.120
Convention: a point of cone angle `2π` is not singular; `Y` is given by its distance. -/
def singularLocus (Y : Type*) [MetricSpace Y] : Set Y :=
  {y | ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ f : Y → UpperHalfSpace,
    (∀ a ∈ ball y ε, ∀ b ∈ ball y ε, dist (f a) (f b) = dist a b) ∧
      f '' ball y ε = ball (f y) ε}

end Published2.ConeManifold
