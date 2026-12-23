/-
The axes of an isometry of a metric space.
-/
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.MetricSpace.Isometry

/-!
# The axes of an isometry

An axis of an isometry of a metric space is a geodesic line along which the isometry is a
translation. Translations of Euclidean space and hyperbolic isometries of the hyperbolic plane have
axes.

## Main definitions

* `Published3.IsAxis g c`: the geodesic line `c` is an axis of the isometry `g`.
-/

namespace Published3

/-- The curve `c` is an axis of the isometry `g` of a metric space: it is a geodesic line, with the
distance `|s - t|` between the points `c s` and `c t`, and `g` translates it by some positive length
`ℓ`, so that `g (c t) = c (t + ℓ)` for all `t`.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: standard notion (Bosché, Tits compact CAT(0) spaces, arXiv:1106.0149, Section 1)
Convention: an axis is a parametrised line, whose direction is that of the translation; the definition is made for every map `g` of the space into itself. -/
def IsAxis {X : Type*} [PseudoMetricSpace X] (g : X → X) (c : ℝ → X) : Prop :=
  Isometry c ∧ ∃ ℓ > 0, ∀ t, g (c t) = c (t + ℓ)

end Published3
