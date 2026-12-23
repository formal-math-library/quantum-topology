import Canon.Published2.BirthDeath.Unfolding
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Birth–death singularities of a function

The simplest degenerate critical points are those at which a function is, in suitable coordinates,
the sum of the cube of one coordinate and of the squares, with signs, of the others.

## Main definitions

* `Published2.BirthDeath.IsSingularity I f p m`: the function `f` has a birth–death singularity of
  the index `m` at the point `p`.
-/

open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The function `f` on the manifold `M` has a **birth–death singularity** of the index `m` at the
point `p`: there are smooth coordinates `x₀, …, xₙ` centred at `p`, with `m ≤ n`, in which `f` is
`f p + x₀³ - x₁² - ⋯ - xₘ² + xₘ₊₁² + ⋯ + xₙ²`.

See more: standard textbooks
Convention: the coordinate that enters by its cube is the first one. -/
def IsSingularity [IsManifold I ∞ M] (f : M → ℝ) (p : M) (m : ℕ) : Prop :=
  ∃ (n : ℕ) (φ : PartialDiffeomorph I (𝓡 (n + 1)) M (EuclideanSpace ℝ (Fin (n + 1))) ∞),
    m ≤ n ∧ p ∈ φ.source ∧ φ p = 0 ∧ ∀ x ∈ φ.source, f x = f p + unfolding n m 0 (φ x)

end Published2.BirthDeath
