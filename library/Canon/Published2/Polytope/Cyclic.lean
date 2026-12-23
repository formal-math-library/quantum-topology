import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The moment curve and cyclic polytopes

The moment curve of `ℝ^d` consists of the points `(t, t², …, t^d)`.  No hyperplane meets it in more
than `d` points, and for this reason, from dimension two on, finitely many of its points are the
vertices of a polytope, a cyclic polytope.  In the plane the curve is the standard parabola and the
polytopes are convex polygons.
-/

namespace Published2.Polytope

/-- The point with parameter `t` of the **moment curve** of `ℝ^d`: its coordinates are
`t, t², …, t^d`.

See more: standard textbooks -/
def momentCurve (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => t ^ (i.val + 1)

/-- The **cyclic polytope** in `ℝ^d` with the parameters `T`: the convex hull of the points of the
moment curve whose parameters lie in the finite set `T` of real numbers.

Convention: `T` is any finite set.  The polytope has dimension `d` if `T` has more than `d` elements and is a simplex of a smaller dimension, or empty, otherwise.

See more: standard textbooks -/
def cyclicPolytope (d : ℕ) (T : Finset ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (momentCurve d '' T)

end Published2.Polytope
