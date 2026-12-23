/-
Geodesically convex sets in metric spaces.
-/
import Canon.Published2.Metric.Geodesic

/-!
# Geodesically convex sets

## Main definitions

* `Published3.IsGeodesicallyConvex C`: the set `C` contains every geodesic between points of it.
-/

namespace Published3

open Published2.Metric

/-- The subset `C` of a metric space is **geodesically convex**: every geodesic whose ends are in
`C` lies in `C`.

See more: standard textbooks
Convention: the geodesics are the shortest curves of the whole space, and all those between two points of `C` must lie in `C`; in a space that is not geodesic there may be none. -/
def IsGeodesicallyConvex {X : Type*} [PseudoMetricSpace X] (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ γ : Path x y, IsGeodesicPath γ → ∀ t, γ t ∈ C

end Published3
