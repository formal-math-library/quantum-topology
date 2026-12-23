import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Real.Basic

/-!
# Cones in a vector space

In piecewise linear topology a cone is a union of segments that start at one point and have nothing
else in common.

## Main definitions

* `Published2.PolyhedralCone.IsCone c B X`: the set `X` is the cone with vertex `c` and base `B`.
-/

namespace Published2.PolyhedralCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The set `X` is the **cone** with vertex `c` and base `B`. The vertex is no point of the base,
the cone is the union of the segments from the vertex to the points of the base, and each point of
it other than the vertex lies on only one of these segments.

See more: standard textbooks
Convention: the cone with empty base is its vertex. -/
structure IsCone (c : E) (B X : Set E) : Prop where
  /-- The vertex is no point of the base. -/
  notMem : c ∉ B
  /-- The cone is the union of the segments. -/
  eq_insert : X = insert c (convexJoin ℝ {c} B)
  /-- Two different segments meet at the vertex only. -/
  eq_of_mem_segment : ∀ x ≠ c, ∀ b ∈ B, ∀ b' ∈ B, x ∈ segment ℝ c b → x ∈ segment ℝ c b' → b = b'

end Published2.PolyhedralCone
