import Canon.Surface.TrackDouble
import Canon.AlgebraicTopology.EulerCharacteristic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Ray

/-!
# Train tracks on surfaces

A train track is a graph on a differentiable surface whose branches are tangent to one another
at every switch and none of whose complementary regions is too simple: the double of each region
along its smooth sides has negative Euler characteristic.

## Main definition

* `Surface.TrainTrack S`: the train tracks on the surface `S`.
-/

open Filter Set Topology
open scoped Manifold NNReal

universe u

namespace Surface

/-- A **train track** on a differentiable surface `S` without boundary: a closed set `carrier`
with a set of switches, of the following kind.

* Near each of its points `x` the carrier is, in the chart at `x`, the union of finitely many
  `C¹` arcs with non-zero velocity that leave `x`, do not return to it, and meet only there; no
  switch other than `x` is near.  Off the switches there are two arcs: branches are `C¹` curves.
* All arcs at `x` are tangent to one line, and some leave in each of the two directions of that
  line, so there are no dead ends: a `C¹` arc of the carrier has `x` in its interior.
* An open branch runs out toward a cusp of `S`: a ray in a branch that is closed in `S` ends up
  inside a cusp neighbourhood, a closed copy of `S¹ × [0, ∞)`.
* For every component `R` of the complement, the double of `R` along the smooth edges of its
  boundary (`Surface.TrackDouble.Double`) has negative Euler characteristic.

Convention: `S` has no boundary and a cusp is an annular end of it; the edges doubled along are
the smooth sides of a region, so a switch in the interior of a smooth side is glued and only the
cusps of a region become punctures; a closed branch without a switch is allowed.

See more: thurston-gt3m-notes p.220
See more: thurston-gt3m-notes p.220 -/
structure TrainTrack (S : Type u) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] where
  /-- The points of the track. -/
  carrier : Set S
  /-- The switches. -/
  switches : Set S
  switches_subset : switches ⊆ carrier
  isGraph : IsClosed carrier ∧ (∀ x ∈ carrier, ∃ (U : Set S) (n : ℕ)
      (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
    IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source ∧
    U ∩ switches ⊆ {x} ∧
    chartAt (EuclideanSpace ℝ (Fin 2)) x '' (carrier ∩ U) =
      insert (chartAt (EuclideanSpace ℝ (Fin 2)) x x) (⋃ i, c i '' Ioo 0 1) ∧
    (∀ i, c i 0 = chartAt (EuclideanSpace ℝ (Fin 2)) x x ∧ ContDiff ℝ 1 (c i) ∧
      (∀ t, deriv (c i) t ≠ 0) ∧ InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • v) ∧
    Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
    (∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0)) ∧
    (x ∉ switches → n = 2)) ∧
    ∀ γ : ℝ≥0 → S, IsClosedEmbedding γ → (∀ t, γ t ∈ carrier \ switches) →
      ∃ e : Circle × ℝ≥0 → S, IsClosedEmbedding e ∧ ∀ᶠ t in atTop, γ t ∈ e '' {p | 0 < p.2}
  eulerCharacteristic_double_neg : ∀ x ∉ carrier, AlgebraicTopology.eulerCharacteristic
    (TrackDouble.Double carrier (connectedComponentIn carrierᶜ x)) < 0

end Surface
