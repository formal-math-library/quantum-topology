/-
Embedded balls of oriented manifolds.
-/
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Embedded balls

Removing a ball from an oriented manifold, or joining two manifolds in a connected sum, starts from
an embedded ball.  It is given by coordinates on a neighbourhood of the closed unit ball: an
orientation-preserving embedding of `ℝⁿ` as an open subset.

## Main definition

* `Published3.IsEmbeddedBall`: a map of `ℝⁿ` into an oriented manifold is an embedded ball.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The map `b` is an **embedded ball** of the manifold `X` with the orientation `o`: a
diffeomorphism of `ℝⁿ` onto an open subset of `X` that preserves the orientation.

See more: reutter-semisimple-4-dimensional p.9
See more: standard textbooks
Convention: the embedded closed disc of the source is the image of the closed unit ball, which comes with coordinates on a neighbourhood; it lies in the interior when `X` has a boundary. -/
def IsEmbeddedBall {n : ℕ} {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] (o : Manifold.Orientation I X) (b : EuclideanSpace ℝ (Fin n) → X) : Prop :=
  Function.Injective b ∧ IsLocalDiffeomorph (𝓡 n) I ∞ b ∧
    (Manifold.Orientation.euclidean n).Preserves o b

end Published3
