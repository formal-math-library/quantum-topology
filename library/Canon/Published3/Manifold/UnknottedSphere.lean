/-
Unknotted spheres of codimension one.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Unknotted spheres

An embedded sphere of codimension one in a Euclidean space is unknotted when it lies in the space
like the round sphere.  Alexander's theorem says that every smoothly embedded 2-sphere of `ℝ³` is
unknotted.

## Main definition

* `Published3.IsUnknottedSphere S`: the subset `S` of the Euclidean space `E` is an unknotted
  sphere.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The subset `S` of the Euclidean space `E` is an **unknotted sphere** of codimension one: some
diffeomorphism of `E` onto itself carries the round unit sphere onto `S`. For `E = ℝ³` these are the
standard 2-spheres of Alexander's theorem.

See more: standard textbooks -/
def IsUnknottedSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) : Prop :=
  ∃ φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, φ '' Metric.sphere 0 1 = S

end Published3
