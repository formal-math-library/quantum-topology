/-
Strainers in metric spaces.
-/
import Canon.Published3.Geometry.ComparisonAngle

/-!
# Strainers

In a space of curvature bounded below the distances from suitable points are coordinates near a
point `p`.  The points come in pairs: from `p` the two points of a pair are seen in nearly opposite
directions, and points of different pairs at nearly right angles, as the points `± eᵢ` are seen from
the origin of `ℝᵏ`.  The directions are compared by their comparison angles alone.

## Main definition

* `Published3.MetricGeometry.IsStrainer δ a b p`: the pairs `(a i, b i)` are a strainer at `p`.
-/

open Real

namespace Published3.MetricGeometry

variable {X : Type*} [MetricSpace X] {k : ℕ}

/-- The `k` pairs `(a i, b i)` of points are a **`(k, δ)`-strainer** (or explosion) at the point
`p`, which is then a `(k, δ)`-strained point: all of them are different from `p`, the comparison
angles satisfy `∠̃ aᵢ p bᵢ > π - δ` for each `i`, and for `i ≠ j` the comparison angles `∠̃ aᵢ p
aⱼ`, `∠̃ aᵢ p bⱼ` and `∠̃ bᵢ p bⱼ` are greater than `π / 2 - δ`.

See more: Fujioka, Regular points of extremal subsets in Alexandrov spaces, arXiv:1905.05480, Definition
2.1 (after Burago, Gromov and Perelman, 1992)
Convention: Euclidean comparison angles, as for spaces of curvature at least `0`, here in any metric space; for another bound `κ` of the curvature one usually takes the angles of triangles in the plane of curvature `κ`. -/
structure IsStrainer (δ : ℝ) (a b : Fin k → X) (p : X) : Prop where
  left_ne : ∀ i, a i ≠ p
  right_ne : ∀ i, b i ≠ p
  opposite : ∀ i, π - δ < comparisonAngle (a i) p (b i)
  left_left : ∀ i j, i ≠ j → π / 2 - δ < comparisonAngle (a i) p (a j)
  left_right : ∀ i j, i ≠ j → π / 2 - δ < comparisonAngle (a i) p (b j)
  right_right : ∀ i j, i ≠ j → π / 2 - δ < comparisonAngle (b i) p (b j)

end Published3.MetricGeometry
