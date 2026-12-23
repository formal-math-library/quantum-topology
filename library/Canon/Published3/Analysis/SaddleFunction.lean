/-
Functions that are strictly concave in one variable and strictly convex in another.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic

/-!
# Strict saddle functions

A saddle function is a function of two variables that is concave in the first and convex in the
second.

## Main definitions

* `Published3.IsStrictSaddleOn f U V`: `f` is a strict saddle function on `U × V`.
-/

namespace Published3

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The function `f`, of a variable `x` in the convex set `U` and a variable `y` in the convex set
`V`, is a **strict saddle function**: it is strictly concave in `x` for every fixed `y`, and
strictly convex in `y` for every fixed `x`.

Original citation: Rockafellar, Convex Analysis.
See more: standard notion (Seung, Convergence of gradient descent-ascent analyzed as a Newtonian dynamical
system with dissipation, arXiv:1903.02536, §6, Kose-Uzawa Theorem)
Convention: the function has real values, it is concave in the first variable and convex in the second. -/
structure IsStrictSaddleOn (f : E × F → ℝ) (U : Set E) (V : Set F) : Prop where
  /-- The domain of the first variable is convex. -/
  convex_left : Convex ℝ U
  /-- The domain of the second variable is convex. -/
  convex_right : Convex ℝ V
  /-- The function is strictly concave in the first variable. -/
  strictConcaveOn : ∀ y ∈ V, StrictConcaveOn ℝ U fun x => f (x, y)
  /-- The function is strictly convex in the second variable. -/
  strictConvexOn : ∀ x ∈ U, StrictConvexOn ℝ V fun y => f (x, y)

end Published3
