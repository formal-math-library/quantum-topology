/-
Morse charts that preserve orientation.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Published2.Morse.GradientLike

/-!
# Oriented Morse charts

Near a non-degenerate critical point of a function on an oriented manifold of positive dimension
the coordinates of the Morse lemma can be taken positive: the change of the sign of one of them
does not change the normal form of the function.

## Main definition

* `Published2.Morse.IsOrientedMorseChart o f p k φ`: the Morse chart `φ` of the function `f` is
  positive for the orientation `o`.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The chart `φ`, centred at the point `p` of the oriented manifold `M`, is an **oriented Morse
chart of index `k`** of the function `f`: `f` has the normal form
`f p - x₁² - ⋯ - xₖ² + xₖ₊₁² + ⋯ + xₙ²` in its coordinates, and `φ` carries the orientation `o` of
`M` to the standard orientation of `ℝⁿ`.

See more: standard textbooks -/
structure IsOrientedMorseChart {n : ℕ} (o : Orientation I M) (f : M → ℝ) (p : M) (k : ℕ)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop extends
    IsMorseChart I f p k φ where
  /-- The chart preserves orientation. -/
  preservesAt : ∀ x ∈ φ.source, o.PreservesAt (Orientation.euclidean n) φ x

end Published2.Morse
