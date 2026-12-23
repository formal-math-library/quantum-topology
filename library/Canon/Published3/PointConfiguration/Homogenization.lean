/-
Homogenisations of a point configuration.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Homogenisation

## Main definition

* `Published3.PointConfiguration.IsHomogenization p w`: the vectors `w j` are a homogenisation of
  the points `p j`.
-/

namespace Published3.PointConfiguration

variable {J E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

/-- The vectors `w j` of `W` are a **homogenisation** of the points `p j` of `E`: when `W` is
regarded as a subspace of `E × ℝ`, by an injective linear map `L`, each `w j` is a positive multiple
of the vector `(p j, 1)`.  So the vectors lie in an open half-space, and the ray through `w j` meets
the affine hyperplane `E × {1}` in the point `p j`.

See more: standard textbooks
Convention: the positive factors may depend on the point; the usual homogenisation has the factors `1`, that is, the vectors `(p j, 1)` themselves. -/
def IsHomogenization (p : J → E) (w : J → W) : Prop :=
  ∃ L : W →ₗ[ℝ] E × ℝ, Function.Injective L ∧ ∀ j, ∃ c : ℝ, 0 < c ∧ L (w j) = c • (p j, 1)

end Published3.PointConfiguration
