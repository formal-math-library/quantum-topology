/-
The double covering of real projective space by the sphere.
-/
import Canon.Topology.Instances.ProjectiveSpace

/-!
# The double covering of real projective space

## Main definitions

* `Published3.projectiveCover n`: the covering map of the sphere `Sⁿ` onto real projective space
  `RPⁿ`, as a continuous map.
-/

namespace Published3

/-- The **double covering** of real projective space `RPⁿ` by the sphere `Sⁿ`: the continuous map
that takes a point of the unit sphere of `ℝⁿ⁺¹` to the line through it and the origin.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.160.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §16.1, Example (d); Cohen, Bundles,
Manifolds, and Homotopy; Miller, Lectures on Algebraic Topology, Example 31.2 -/
noncomputable def projectiveCover (n : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, FinRealProjectiveSpace n) where
  toFun := FinRealProjectiveSpace.proj n
  continuous_toFun := continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)

end Published3
