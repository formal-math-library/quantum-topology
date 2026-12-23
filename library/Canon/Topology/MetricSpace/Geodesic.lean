import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Interval.Set.Basic

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- `γ` is a geodesic segment from `x` to `y`: a path parametrised by arc length on
`[0, d(x, y)]` that is an isometry onto its image, i.e. a shortest path from `x` to `y`. In a
tree any two points are joined by exactly one, `[y₁, y₂]`. Stated for any metric space.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), §5.5,
unnumbered.
Catalogue: nt-def-geodesic. -/
def IsGeodesicSegment (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|

/-- A subset `C` is (geodesically) convex if every geodesic segment between two of its points
lies in `C`.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), §5.5,
unnumbered.
Catalogue: nt-def-geodesic. -/
def IsGeodesicallyConvex (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ γ : ℝ → X, IsGeodesicSegment γ x y → γ '' Set.Icc 0 (dist x y) ⊆ C

end Metric
