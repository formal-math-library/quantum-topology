import Canon.Geometry.SpaceForm.Model
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.Covering.Basic

/-!
# The universal covering of a hyperbolic manifold by hyperbolic space

A complete hyperbolic manifold is covered by hyperbolic space: its universal covering is hyperbolic
`n`-space, and the covering projection preserves the metric near each point.

## Main definitions

* `Published.Hyperbolic.IsUniversalCovering g p`: the map `p` from hyperbolic `n`-space to a
  manifold with the Riemannian metric `g` is a smooth covering and a local isometry.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published.Hyperbolic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The map `p` from hyperbolic `n`-space to the manifold `M` with the Riemannian metric `g` is a
universal covering of `M` as a Riemannian manifold: it is a covering map onto `M` and a local
diffeomorphism, and at each point its derivative preserves the metric. Hyperbolic space is simply
connected, so `p` is the universal covering of `M`, and `M` is a complete hyperbolic manifold.

See more: purcell-hyperbolic-knot-theory p.99 ; thurston-gt3m-notes p.46
Convention: hyperbolic space is the upper sheet of the hyperboloid; the covering is described by the covering projection alone, without its group of covering transformations. -/
def IsUniversalCovering
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (p : (SpaceForm.model .neg n).carrier → M) : Prop :=
  IsCoveringMap p ∧ Function.Surjective p ∧ IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p ∧
    ∀ (x : (SpaceForm.model .neg n).carrier) (v w : TangentSpace (𝓡 n) x),
      g.inner (p x) (mfderiv (𝓡 n) (𝓡 n) p x v) (mfderiv (𝓡 n) (𝓡 n) p x w) =
        (SpaceForm.model .neg n).metric x v w

end Published.Hyperbolic
