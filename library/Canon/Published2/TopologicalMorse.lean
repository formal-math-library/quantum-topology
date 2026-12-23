/-
Topologically regular points of functions.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Topologically regular points

A point of a manifold is a regular point of a smooth function when the function can be used as a
coordinate near the point. In this form the notion makes sense for continuous functions on
topological manifolds, where the coordinates are merely continuous.

* `Published2.TopologicalMorse.IsRegularAt N f p`: the function `f` is a coordinate near the point
  `p`.
-/

namespace Published2.TopologicalMorse

/-- The point `p` is a *topologically regular* point of the real function `f`: near `p` the space is
a product of an interval with an open piece of `N`, and `f` is the coordinate of the interval.

See more: Irmer, Existence and deformability of topological Morse functions, arXiv:2508.03260, §2 (after
Morse, 1959)
Convention: Morse calls such a point topologically ordinary, on an `n`-manifold, where `N` is `ℝⁿ⁻¹`; for a manifold with boundary `N` is the half-space of dimension `n - 1`, and then `f` is a coordinate along the boundary too. -/
def IsRegularAt {M : Type*} [TopologicalSpace M] (N : Type*) [TopologicalSpace N] (f : M → ℝ)
    (p : M) : Prop :=
  ∃ φ : OpenPartialHomeomorph M (ℝ × N), p ∈ φ.source ∧ ∀ x ∈ φ.source, (φ x).1 = f x

end Published2.TopologicalMorse
