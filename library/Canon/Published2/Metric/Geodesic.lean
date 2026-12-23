/-
Geodesic rays, geodesic paths, local geodesics and Busemann functions of metric spaces.
-/
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Path

/-!
# Geodesics of metric spaces

## Main definitions

* `Published2.Metric.IsGeodesicRay c`: the map `c` is a geodesic ray.
* `Published2.Metric.IsGeodesicPath γ`: the path `γ` is a geodesic of constant speed.
* `Published2.Metric.IsLocalGeodesicWith v c`: the map `c` from an interval is a local geodesic of
  speed `v`.
* `Published2.Metric.localGeodesicsFrom p`: the space of the local geodesics that issue from `p`.
* `Published2.Metric.busemann c`: the Busemann function of the ray `c`.
-/

namespace Published2.Metric

open Filter Topology
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- The map `c` is a geodesic ray: an isometric embedding of the half-line `[0, ∞)`.

See more: clay-rolfsen-ordered-groups p.91
Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Alexander, Kapovitch, Petrunin, Alexandrov geometry, arXiv:1903.08539, Section 5.1; Davies,
Characterising trees and hyperbolic spaces by their boundaries, arXiv:2308.15124 -/
def IsGeodesicRay (c : ℝ≥0 → X) : Prop :=
  Isometry c

/-- The path `γ` from `x` to `y` is a geodesic, run through at constant speed in the time `1`: the
distance of any two of its points `γ s` and `γ t` is `|s - t|` times that of `x` and `y`.

See more: brady-mccammond-braids-posets-orthoschemes p.7
Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Alexander, Kapovitch, Petrunin, Alexandrov geometry, arXiv:1903.08539, Section 5.1; Davies,
Characterising trees and hyperbolic spaces by their boundaries, arXiv:2308.15124
Convention: the parameter runs through `[0, 1]` and is proportional to the arc length, not equal to it; a constant path is a geodesic from its point to itself. -/
def IsGeodesicPath {x y : X} (γ : Path x y) : Prop :=
  ∀ s t, dist (γ s) (γ t) = dist s t * dist x y

/-- The map `c` from the interval `I` of the real line is a local geodesic of constant speed `v`:
every parameter has a neighbourhood in `I` on which `c` multiplies all distances by `v`. For `v = 1`
it is a local isometry, that is, a local geodesic parametrised by arc length.

See more: hks-6-strand-braid p.5
See more: brady-mccammond-braids-posets-orthoschemes p.7
Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Alexander, Kapovitch, Petrunin, Invitation to Alexandrov geometry: CAT[0] spaces,
arXiv:1701.03483; Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Definition
1.2.5; Alexander, Kapovitch, Petrunin, Alexandrov geometry, arXiv:1903.08539, Section 5.1
Convention: any constant speed is allowed, `0` too, where the first and the third source have `1`; the definition does not use that `I` is an interval. -/
def IsLocalGeodesicWith (v : ℝ≥0) {I : Set ℝ} (c : I → X) : Prop :=
  ∀ r, ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ t ∈ U, dist (c s) (c t) = v * dist s t

/-- The space of the local geodesics `[0, 1] → X` of any constant speed that issue from the point
`p`. They may have any length, and the constant map, of speed `0`, is among them. The distance of
two of them is the greatest distance of their points at the same time.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Poulsen, A gentle introduction to CAT(0) spaces, arXiv:2406.09883, Definition 3.5.7
Convention: the parameter is proportional to the arc length, not equal to it. -/
def localGeodesicsFrom (p : X) : Set C(unitInterval, X) :=
  {c | c 0 = p ∧ ∃ v, IsLocalGeodesicWith v c}

/-- The Busemann function of the geodesic ray `c`: its value at `x` is the limit, for `t → ∞`, of
the distance of `x` and `c t`, less `t`.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Alexander, Kapovitch, Petrunin, Alexandrov geometry, arXiv:1903.08539, Proposition 5.1.1;
Kapovich, Benakli, Boundaries of hyperbolic groups, arXiv:math/0202286, Definition 15.2;
Keller-Ressel, A Theory of Hyperbolic Prototype Learning, arXiv:2010.07744
Convention: defined for every map `c`; where the limit does not exist, which does not happen for a geodesic ray, the value has no meaning. -/
noncomputable def busemann (c : ℝ≥0 → X) (x : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => dist x (c t) - t

end Published2.Metric
