/-
Regular domains of manifolds with or without boundary.
-/
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Regular domains

A regular domain of a smooth manifold `X`, which may have a boundary itself, is a closed subset that
is a smooth submanifold with boundary of the dimension of `X`, for instance a closed ball of `ℝⁿ`,
or what remains of a compact manifold when an open ball is cut out.

## Main definitions

* `Published3.IsRegularDomain I P`: the subset `P` of a manifold with the model `I` is a regular
  domain.
-/

open scoped Manifold ContDiff

namespace Published3

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]

/-- The subset `P` of the smooth manifold `X` of dimension `n` is a **regular domain**, a properly
embedded submanifold with boundary of codimension zero: it is closed, and with its topology as a
subspace it is a smooth manifold with boundary of dimension `n` whose inclusion in `X` is a smooth
embedding.

See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 3.10
Convention: the dimension is at least one. -/
def IsRegularDomain [NeZero n] (P : Set X) : Prop :=
  IsClosed P ∧ ∃ (_ : ChartedSpace (EuclideanHalfSpace n) P) (_ : IsManifold (𝓡∂ n) ∞ P),
    Manifold.IsEmbeddedSubmanifold (𝓡∂ n) I (Subtype.val : P → X)

end Published3
