import Canon.Published2.Morse.GradientLike

/-!
# Charts adapted to a critical point

At a non-degenerate critical point of index `k` there are linear changes of coordinates that turn
the second derivative of the function into that of the standard quadratic form of index `k`. In a
chart of this kind the function is its critical value plus the standard form up to terms of third
order; by the Morse lemma one can get rid of these terms too.

## Main definitions

* `Published2.Morse.IsAdaptedChart I f p k φ`: in the chart `φ`, centred at the critical point `p`
  of `f`, the second derivative of `f` at `p` is twice the standard quadratic form of index `k`.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth chart `φ`, centred at the critical point `p` of the function `f`, is **adapted to
`f`** with index `k`: the Hessian of `f` at `p`, the second derivative at the origin of `f` written
in the coordinates `x₁, …, xₙ` of the chart, is twice the standard quadratic form
`-x₁² - ⋯ - xₖ² + xₖ₊₁² + ⋯ + xₙ²`. So `p` is a non-degenerate critical point of index `k`, and in
the chart `f` is `f p` plus this form up to terms of third order.

Original citation: Milnor, Morse Theory.
See more: standard notion (Friedl, Algebraic topology I-VI; Cohen, Bundles, Homotopy, and Manifolds, 12.1;
Cohen, Bundles, Manifolds, and Homotopy)
Convention: terms of higher order are allowed; charts without them are the Morse charts `Published2.Morse.IsMorseChart`. -/
structure IsAdaptedChart [IsManifold I ∞ M] {n : ℕ} (f : M → ℝ) (p : M) (k : ℕ)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop extends
    IsCentredChart I p φ where
  /-- The index is at most the dimension. -/
  index_le : k ≤ n
  /-- The centre is a critical point. -/
  isCriticalPoint : IsCriticalPoint I f p
  /-- The Hessian at the centre is twice the standard form. -/
  hessian_apply : ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) 0 v v =
    2 * ∑ i : Fin n, if (i : ℕ) < k then -v i ^ 2 else v i ^ 2

end Published2.Morse
