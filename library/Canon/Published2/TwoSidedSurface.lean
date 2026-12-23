/-
Two-sided smooth surfaces in 3-manifolds with boundary.
-/
import Canon.Manifold.PointsInward
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Two-sided smooth surfaces

A surface `S` in a smooth 3-manifold `M` with boundary is properly embedded when it is a closed
subset that meets the boundary of `M` transversely, and exactly in its own boundary.  It is
two-sided when its normal bundle is trivial.  Both together say that `S` is the zero set of a smooth
function on a neighbourhood of `S`, with zero as a regular value on `M` and on the boundary of `M`:
the two sides are where the function is positive and where it is negative.

## Main definitions

* `Published2.TwoSidedSurface.IsTwoSidedSurface`: a subset of a 3-manifold with boundary is a
  properly embedded two-sided smooth surface.
-/

open scoped Manifold ContDiff

namespace Published2.TwoSidedSurface

/-- The subset `S` of the 3-manifold `M` with boundary is a **properly embedded two-sided smooth
surface**: it is closed, and it is the zero set of a smooth function `h` on an open neighbourhood
`U` of `S` whose differential at each point of `S` is not zero, and at a point of `S` on the
boundary of `M` is not zero on the vectors tangent to the boundary.  So `S` is a surface that meets
the boundary of `M` transversely, in the boundary of `S`.

See more: standard textbooks
Convention: the surface is a subset of `M`; it may be empty, and it need not be compact or connected; no separation or countability axiom is asked of `M`; the two sides are given by the sign of a smooth equation of the surface. -/
structure IsTwoSidedSurface {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (S : Set M) : Prop where
  /-- The surface is a closed subset. -/
  isClosed : IsClosed S
  /-- It has a regular equation on a neighbourhood. -/
  exists_equation : ∃ (U : Set M) (h : M → ℝ), IsOpen U ∧ S = {x ∈ U | h x = 0} ∧
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U ∧ (∀ x ∈ S, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x ≠ 0) ∧
      ∀ x ∈ S, (𝓡∂ 3).IsBoundaryPoint x →
        ∃ v ∈ Manifold.boundaryTangentSpace (𝓡∂ 3) x, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v ≠ 0

end Published2.TwoSidedSurface
