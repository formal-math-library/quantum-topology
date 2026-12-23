/-
Orthonormal frames of hyperbolic space in the hyperboloid model.
-/
import Canon.Geometry.Hyperbolic.ThickThin

/-!
# Orthonormal frames of hyperbolic space

* `Published2.HyperbolicFrame.IsFrame x u`: the vectors `u` are an orthonormal frame at the point
  `x` of the hyperboloid model of hyperbolic `n`-space.
-/

namespace Published2.HyperbolicFrame

open Hyperboloid

/-- The vectors `u` are an **orthonormal frame** of hyperbolic `n`-space at the point `x` of the
hyperboloid model: `n` tangent vectors at `x` of length one, each orthogonal to the others. A
tangent vector at `x` is a vector of Minkowski space orthogonal to `x`, and the inner product of the
tangent vectors is the Minkowski form.

See more: standard notion (orthonormal frame at a point of hyperbolic space) -/
structure IsFrame {n : ℕ} (x : Fin (n + 1) → ℝ) (u : Fin n → Fin (n + 1) → ℝ) : Prop where
  /-- The point lies in hyperbolic space. -/
  mem_upperSheet : x ∈ upperSheet n
  /-- The vectors are tangent vectors at the point. -/
  tangent (i : Fin n) : minkowskiForm x (u i) = 0
  /-- They have length one and are orthogonal to each other. -/
  orthonormal (i j : Fin n) : minkowskiForm (u i) (u j) = if i = j then 1 else 0

end Published2.HyperbolicFrame
