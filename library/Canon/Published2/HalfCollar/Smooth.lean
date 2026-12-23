/-
Smooth collars of a part of the boundary of a manifold.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth collars

A submanifold `N` of the boundary of a smooth manifold `M`, of codimension one in `M`, has a collar
if it has a neighbourhood in `M` that is diffeomorphic to the half-open cylinder `[0, ∞) × N`, with
`N` at the height zero.

## Main definition

* `Published2.HalfCollar.IsSmoothCollar J I c`: the map `c : [0, ∞) × N → M` is a smooth collar.
-/

open scoped Manifold ContDiff

namespace Published2.HalfCollar

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- Let `M` and `N` be smooth manifolds, possibly with boundary and corners.  The map
`c : [0, ∞) × N → M` is a **smooth collar** of the part `c ({0} × N)` of the boundary of `M`: a
diffeomorphism of the half-open cylinder `[0, ∞) × N` onto an open subset of `M`.

See more: schommer-pries-thesis-2d-extended-tqft p.204
See more: Freed, Bordism: old and new, Definition 1.19; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592, Section 1.1.11; Friedl, Algebraic topology I-VI
Convention: the source has the inverse map, with the half line last; `N` is a manifold of its own, and `c` at height zero is its inclusion in `M`. -/
structure IsSmoothCollar (J : ModelWithCorners ℝ E' H') (I : ModelWithCorners ℝ E H)
    {N M : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : EuclideanHalfSpace 1 × N → M) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c
  injective : Function.Injective c

end Published2.HalfCollar
