/-
Marked 3-manifolds: oriented 3-manifolds with finitely many oriented open intervals marked on
the boundary.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.LinearAlgebra.Ray

/-!
# Marked 3-manifolds

A marked 3-manifold, in the sense of Lê, is a connected oriented smooth 3-manifold `M`, with or
without boundary, together with an oriented one-dimensional submanifold `N` of the boundary of
`M` which is the disjoint union of finitely many open intervals.  Manifolds of dimension three
are Hausdorff, second countable smooth manifolds modelled on the closed half-space, so that they
may have a boundary.

The orientation of `N` is kept as the field of its positive directions: at each point `x` of `N`
the ray, in the tangent space of `M` at `x`, of the tangent vectors of `N` which point the
positive way.

## Main definitions

* `Skein.MarkedThreeManifold M N`: the structure of a marked 3-manifold on the 3-manifold `M`
  with the marking `N`.
-/

open scoped Manifold ContDiff

namespace Skein

/-- A **marked 3-manifold** `(M, N)`: a connected oriented smooth 3-manifold `M`, whose boundary
may be empty, together with an oriented one-dimensional submanifold `N` of the boundary of `M`
which is the disjoint union of finitely many open intervals, each diffeomorphic to `(0, 1)`.
The data are the orientation of `M` and the orientation of `N`; the latter is the ray
`direction x` of positive tangent vectors of `N` at each of its points `x`.  The last field says
that `N` is such a union and that `direction` is an orientation of it: there are finitely many
curves `γ i`, smooth on `(0, 1)` with velocity nowhere zero there, which together embed the
disjoint union of as many copies of `(0, 1)` onto `N`, and whose velocity at each time spans the
positive ray at the point reached.

See more: le-quantum-teichmuller-trace-map p.6
See more: le-quantum-teichmuller-trace-map p.6
Convention: M is a Hausdorff second countable smooth manifold modelled on the closed half-space; the orientation of N is recorded as the field of rays of positive tangent vectors of N, inside the tangent spaces of M. -/
structure MarkedThreeManifold (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (N : Set M) where
  /-- The 3-manifold is connected. -/
  connected : ConnectedSpace M
  /-- The orientation of the 3-manifold. -/
  orientation : Manifold.Orientation (𝓡∂ 3) M
  /-- The marking lies on the boundary of the 3-manifold. -/
  subset_boundary : N ⊆ (𝓡∂ 3).boundary M
  /-- The orientation of the marking: the ray of positive tangent vectors at each of its
  points. -/
  direction : ∀ x : N, Module.Ray ℝ (TangentSpace (𝓡∂ 3) (x : M))
  /-- The marking is the disjoint union of finitely many open intervals, embedded in the
  3-manifold by smooth curves whose velocity spans the positive ray. -/
  exists_param : ∃ (k : ℕ) (γ : Fin k → ℝ → M),
    (∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 3) ∞ (γ i) (Set.Ioo 0 1)) ∧
    Topology.IsEmbedding (fun p : Fin k × Set.Ioo (0 : ℝ) 1 => γ p.1 p.2) ∧
    ⋃ i, γ i '' Set.Ioo 0 1 = N ∧
    ∀ (i : Fin k) (t : ℝ) (h : γ i t ∈ N), t ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ hv : mfderiv 𝓘(ℝ) (𝓡∂ 3) (γ i) t (1 : ℝ) ≠ 0,
        direction ⟨γ i t, h⟩ = rayOfNeZero ℝ _ hv

end Skein
