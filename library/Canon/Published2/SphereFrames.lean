/-
The frames of the sphere as tuples of vectors.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-!
# The frames of the sphere

## Main definitions

* `Published2.sphereFrames n`: the positively oriented frames of the sphere `Sⁿ`, as tuples of
  vectors of `ℝⁿ⁺¹`.
-/

namespace Published2

/-- The space of the **frames of the sphere** `Sⁿ` as tuples of vectors of `ℝⁿ⁺¹`: the tuples
`(x, u₁, …, uₙ)` of a unit vector `x` and vectors `u₁, …, uₙ` orthogonal to `x` such that
`x, u₁, …, uₙ` is a positively oriented basis of `ℝⁿ⁺¹`.  Then `u₁, …, uₙ` is a basis of the tangent
space of the unit sphere at `x`.

See more: standard textbooks
Convention: frames are positively oriented bases of the tangent spaces, not orthonormal ones. -/
def sphereFrames (n : ℕ) : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  {v | ‖v 0‖ = 1 ∧ (∀ i : Fin n, inner ℝ (v 0) (v i.succ) = 0) ∧
    0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det v}

end Published2
