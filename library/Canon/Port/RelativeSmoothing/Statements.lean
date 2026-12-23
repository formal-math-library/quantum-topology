import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smoothing a homeomorphism of 3-manifolds in one chart, relative to a closed set
-/

open Metric Set
open scoped Manifold ContDiff

namespace Port

/-- Relative local smoothing.  Let `F` be a homeomorphism of smooth 3-manifolds that is a local
diffeomorphism at each point of a closed set `P`, let `ι` be an open embedding of Euclidean
3-space that is a local diffeomorphism, and let `R < 1`.  Then there are homeomorphisms `T` of
the source and `τ` of 3-space such that `τ` is the identity off the open unit ball, `T` is `τ` in
the chart and the identity off the image of the closed unit ball, `T` fixes `P` pointwise, and
`F ∘ T` is a local diffeomorphism at each point of `P` and of the image of the closed ball of
radius `R`.

Catalogue: qt-thm-w-port-exists-regular-union -/
theorem exists_homeomorph_regular_on_union_ball {M N : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (F : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPF : ∀ p ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F p)
    {ι : EuclideanSpace ℝ (Fin 3) → M} (hι : Topology.IsOpenEmbedding ι)
    (hιd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) {R : ℝ} (hR : R < 1) :
    ∃ (T : M ≃ₜ M) (τ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      (∀ y, y ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → τ y = y) ∧
      (∀ y, T (ι y) = ι (τ y)) ∧
      (∀ p ∉ ι '' closedBall 0 1, T p = p) ∧
      (∀ p ∈ P, T p = p) ∧
      ∀ p ∈ P ∪ ι '' closedBall 0 R, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (F ∘ T) p :=
  sorry

end Port
