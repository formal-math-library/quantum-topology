/-
The regularised limit of a function of several complex points when two of them collide.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Regularised limits at a collision of two points

A solution of the Knizhnik–Zamolodchikov equations has no limit when two of its points collide: with
the operator `T` of these two points as exponent it grows like a power `w ^ T` of their distance
`w`. After multiplication by `w ^ (-T)` there is a limit, a function of one point less. Such limits
describe the behaviour of the solutions in the asymptotic zones of the space of configurations.

## Main definitions

* `Published2.KZ.IsCollisionLimit`: a function of `n` points is the regularised limit of a function
  of `n + 1` points.
-/

namespace Published2.KZ

open Filter Topology

/-- The function `G'` of `n` complex points is the **regularised limit** on `U`, with exponent `T`,
of the function `G` of `n + 1` points when the point after the `i`-th one collides with the `i`-th
one: for each `z` in `U`, `w ^ (-T) G(z_1, …, z_i, z_i + w, z_{i+1}, …, z_n) → G'(z)` as the
positive real number `w` tends to `0`. Here `w ^ (-T) = exp (-log w • T)`, for an element `T` of a
complex algebra that acts on the values of `G` and `G'`.

See more: standard textbooks
Convention: the limit is taken separately at each point `z`. The power stands on the left, as a solution of the Knizhnik–Zamolodchikov equations is multiplied by their operators from the left; for a power on the right let the opposite algebra act. -/
def IsCollisionLimit {A M : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
    [IsTopologicalRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M] {n : ℕ} (i : Fin n)
    (T : A) (U : Set (Fin n → ℂ)) (G : (Fin (n + 1) → ℂ) → M) (G' : (Fin n → ℂ) → M) : Prop :=
  ∀ z ∈ U, Tendsto (fun w : ℝ => NormedSpace.exp (-(Real.log w : ℂ) • T) •
    G (i.succ.insertNth (z i + w) z)) (𝓝[>] 0) (𝓝 (G' z))

end Published2.KZ
