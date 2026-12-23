/-
The Euclidean quadrants in which flow categories are embedded.
-/
import Canon.StatementNotions.FlowRealization

/-!
# The quadrants for embeddings of flow categories

The spaces of morphisms of a flow category are manifolds with corners. They are embedded in products
of Euclidean spaces and half-lines, one product for every pair of gradings.

## Main definition

* `Published3.flowQuadrant d a b`: the product `E_d[a : b]` for morphisms from grading `b` to
  grading `a`.
-/

namespace Published3

open StatementNotions

/-- The space `E_d[a : b] = ℝ^{d_a} × ℝ₊ × ℝ^{d_{a+1}} × ℝ₊ × ⋯ × ℝ₊ × ℝ^{d_{b-1}}` for `a < b`,
where `ℝ₊` is the half-line of the numbers `r ≥ 0`: the morphisms from an object of grading `b` to
an object of grading `a` of a flow category are embedded in it.

See more: lipshitz-sarkar-khovanov-homotopy-type p.17
Convention: it is a subset of the space `ℝ × ℝ^{d₀} × ℝ × ℝ^{d₁} × ⋯ × ℝ × ℝ^{d_{N-1}}` for all gradings, which are counted from 0 to `N`, and a grading above `N` counts as `N`; the other coordinates are zero, and for `a ≥ b` only the origin is left. -/
def flowQuadrant {N : ℕ} (d : Fin N → ℕ) (a b : ℕ) : Set (FlowSpace d) :=
  {v | v.IsBetween a b ∧ ∀ i : Fin N, 0 ≤ v (.inl i)}

end Published3
