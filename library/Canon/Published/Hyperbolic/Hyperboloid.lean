import Canon.Hyperbolic.HalfSpaceModel

/-!
# From the upper half-space to the hyperboloid

Hyperbolic space of dimension `n + 1` has the upper half-space model
`Uⁿ⁺¹ = {x ∈ ℝⁿ⁺¹ | xₙ > 0}` and the hyperboloid model, the upper sheet
`{X ∈ ℝⁿ⁺² | -X₀² + X₁² + ⋯ + Xₙ₊₁² = -1, X₀ > 0}` of a hyperboloid. This file writes down the
standard isometry from the first model to the second.

## Main definitions

* `Published.Hyperbolic.hyperboloidPoint`: the point of the hyperboloid that corresponds to a
  point of the upper half-space.
-/

noncomputable section

namespace Published.Hyperbolic

/-- The standard isometry from the upper half-space model of hyperbolic space of dimension `n + 1`
to its hyperboloid model, the upper sheet of the hyperboloid `-X₀² + X₁² + ⋯ + Xₙ₊₁² = -1` in
Minkowski space `ℝⁿ⁺²`. A point `x` with height `t = xₙ` goes to the point
`((|x|² + 1) / 2t, x₀ / t, …, xₙ₋₁ / t, (|x|² - 1) / 2t)` of the hyperboloid.

Both models are views of a hemisphere, the points of the unit sphere of `ℝⁿ⁺²` with positive last
coordinate. The stereographic projection from the boundary point `(0, …, 0, 1, 0)` maps the
hemisphere to the upper half-space. The vertical projection maps it to the open unit ball, which is
the central projection of the hyperboloid to the hyperplane `X₀ = 1`.

See more: thurston-gt3m-notes p.22 ; thurston-gt3m-notes p.25 ; thurston-gt3m-notes p.26
Convention: the coordinate with the minus sign is the first one, `X₀`; the models are placed so that the point `(0, …, 0, eˢ)` of the upper half-space goes to the point `(cosh s, 0, …, 0, sinh s)` of the hyperboloid. -/
def hyperboloidPoint {n : ℕ} (x : Hyperbolic.HalfSpaceModel n) : Fin (n + 2) → ℝ :=
  Fin.cons ((‖x.1‖ ^ 2 + 1) / (2 * x.height))
    (Fin.snoc (α := fun _ => ℝ) (fun i => x.1 i.castSucc / x.height)
      ((‖x.1‖ ^ 2 - 1) / (2 * x.height)))

end Published.Hyperbolic

end
