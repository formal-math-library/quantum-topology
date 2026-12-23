import Canon.LinearAlgebra.BilinearForm.Minkowski
import Canon.Published3.Hyperbolic.FutureCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Convex polygons of the hyperbolic plane

In the hyperboloid model, the points of the hyperbolic plane are the rays of the future cone of the
Minkowski space `ℝ^{1,2}`, and a line is cut out by the plane orthogonal to a vector of square `-1`,
its unit normal, which points to one of the two sides of the line.

## Main definitions

* `Published2.Hyperbolic.IsConvexPolygon e v θ`: the lines with the inner unit normals `e i` and the
  points `v i` are the sides and the vertices of a convex polygon with the interior angles `θ i`.
-/

namespace Published2.Hyperbolic

/-- The vectors `e_i` and `v_i`, `i ∈ ℤ/n`, of the Minkowski space `ℝ^{1,2}` are the inner unit
normals of the sides and the vertices of a **convex polygon** of the hyperbolic plane with `n` sides
and the interior angles `θ_i`.  The sides `i` and `i + 1` meet in the vertex `v_i` at the angle
`θ_i`, and the other vertices lie on the inner side of the line of the side `i`.

See more: standard textbooks
Convention: a vector `v_i` of the future cone stands for the point on its ray; the form has signature `(1, 2)`, so that unit normals have the square `-1`, they point inwards when their products with the other vertices are negative, and the product of two neighbouring ones is the cosine of the interior angle. -/
structure IsConvexPolygon {n : ℕ} (e v : ZMod n → Fin 3 → ℝ) (θ : ZMod n → ℝ) : Prop where
  three_le : 3 ≤ n
  vertex_mem (i : ZMod n) : v i ∈ Published3.Hyperbolic.futureCone 2
  normal_self (i : ZMod n) : MinkowskiSpace.form 3 (e i) (e i) = -1
  normal_vertex (i : ZMod n) :
    MinkowskiSpace.form 3 (e i) (v i) = 0 ∧ MinkowskiSpace.form 3 (e (i + 1)) (v i) = 0
  convex (i j : ZMod n) : j ≠ i → j + 1 ≠ i → MinkowskiSpace.form 3 (e i) (v j) < 0
  angle (i : ZMod n) :
    θ i ∈ Set.Ioo 0 Real.pi ∧ MinkowskiSpace.form 3 (e i) (e (i + 1)) = Real.cos (θ i)

end Published2.Hyperbolic
