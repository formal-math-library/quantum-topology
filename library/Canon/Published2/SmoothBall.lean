/-
Smoothly embedded closed balls.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Smoothly embedded closed balls

## Main definitions

* `Published2.SmoothBall.IsSmoothBall I k B`: the subset `B` of a manifold is a smoothly embedded
  closed ball of dimension `k`.
-/

open Function Manifold Metric Topology
open scoped ContDiff

namespace Published2.SmoothBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `B` of the manifold `M`, which may have a boundary, is a *smoothly embedded closed
ball of dimension* `k`, or a `k`-disc: it is the image of the closed unit ball of `ℝᵏ` under a
smooth embedding of this ball, that is, under a smooth map with injective differentials that is a
homeomorphism onto its image.  The ball may touch the boundary of `M` or run into it.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.4 -/
def IsSmoothBall (k : ℕ) (B : Set M) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin k) → M, ContMDiffOn (𝓡 k) I ∞ f (closedBall 0 1) ∧
    (∀ x ∈ closedBall 0 1, Injective (mfderivWithin (𝓡 k) I f (closedBall 0 1) x)) ∧
    IsEmbedding ((closedBall 0 1).domRestrict f) ∧ f '' closedBall 0 1 = B

end Published2.SmoothBall
