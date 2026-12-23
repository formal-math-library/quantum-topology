/-
The corners of a convex polygon in their cyclic order.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Convex polygons

## Main definition

* `Published3.IsConvexPolygon v`: the points `v 0, …, v (n - 1)` are the corners of a convex polygon
  in their cyclic order.
-/

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The points `v 0, …, v (n - 1)` of a real vector space are the corners of a **convex polygon**,
listed in their cyclic order around it: they span a plane, and any two consecutive points, the last
and the first included, are the ends of a side, that is, all other points lie strictly on one side
of the line through them.

See more: standard textbooks
Convention: the order may be clockwise or counterclockwise and may start at any corner; every point is a corner, so that no three are collinear. -/
structure IsConvexPolygon {n : ℕ} (v : Fin n → E) : Prop where
  finrank_vectorSpan : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) = 2
  exists_side (i : Fin n) : ∃ f : E →ᵃ[ℝ] ℝ, f (v i) = 0 ∧ f (v (finRotate n i)) = 0 ∧
    ∀ j, j ≠ i → j ≠ finRotate n i → 0 < f (v j)

end Published3
