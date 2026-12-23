/-
Closeness of Riemannian metrics on a region of `ℝⁿ`.
-/
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.TensorInner
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Closeness of metrics on a region

A piece of a Riemannian manifold is often compared with a model, for instance with a part of a round
cylinder. A parametrisation of the piece turns its metric into a metric on a region of `ℝⁿ`, and this
metric is close to that of the model.

* `Published3.Riemannian.IsWithinOn h g U k ε`: on the region `U` of `ℝⁿ` the metric `g` is within
  `ε` of `h` in the `Cᵏ` topology.
-/

open scoped ContDiff

namespace Published3.Riemannian

variable {n : ℕ}

/-- The components of the difference `g - h` of two metrics on a region of `ℝⁿ`. -/
noncomputable def formDifference
    (h g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : CovariantTensor n 2 :=
  fun I y => (g y - h y) (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)

/-- On the region `U` of `ℝⁿ` the Riemannian metric `g` is **within `ε` of the metric `h` in the
`Cᵏ` topology**: it is smooth, and the supremum over `U` of `|g - h|² + |∇g|² + ⋯ + |∇ᵏg|²` is less
than `ε²`, where `∇` is the Levi-Civita connection of `h` and the norms are those of `h`.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 2)
Convention: the metrics are given in coordinates, as functions from ℝⁿ to bilinear forms, and need only be metrics near the points of U; as ∇h = 0, the derivatives of g are those of g - h. -/
def IsWithinOn
    (h g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (ε : ℝ) : Prop :=
  (∀ y ∈ U, ContDiffAt ℝ ∞ g y) ∧ ∃ δ ∈ Set.Ico 0 ε, ∀ y ∈ U,
    ∑ j ∈ Finset.range (k + 1),
      tensorNormSq h (iteratedCovariantDerivative h (formDifference h g) j) y ≤ δ ^ 2

end Published3.Riemannian
