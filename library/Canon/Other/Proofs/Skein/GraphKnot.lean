import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Path

/-!
# The banded knot of a loop in a surface times a circle

A loop in a manifold `F` gives the knot in `F × S¹` that follows the loop while going once round
the circle. Any banding of it is allowed.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- `L` is a banded knot of the loop class `γ` in `F × S¹`: one component, running through
`(g t, exp (2πit))` at time `t` for a loop `g` based at `x₀` in the class `γ`, with any banding.


-/
def IsGraphKnot (x₀ : F) (γ : FundamentalGroup F x₀)
    (L : FramedLink (I.prod (𝓡 1)) (F × Circle)) : Prop :=
  L.numComponents = 1 ∧ ∃ (g : ℝ → F) (p : Path x₀ x₀),
    (∀ i t, L.curve i t = (g t, Circle.exp (2 * Real.pi * t))) ∧
      (∀ t : unitInterval, p t = g t) ∧ FundamentalGroup.fromPath (.mk p) = γ

end Canon

end
