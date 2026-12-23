/-
Surfaces in a 3-manifold and non-separating surfaces.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Surfaces in a 3-manifold and non-separating surfaces

A 3-manifold `M`, possibly with boundary, is a Hausdorff, second countable space with a `C¹`
atlas of charts in the closed half-space `EuclideanHalfSpace 3`; its boundary is
`(𝓡∂ 3).boundary M`.  A surface `F` is a space with a `C¹` atlas of charts in the closed
half-plane `EuclideanHalfSpace 2`, and a surface in `M` is given by a continuous map
`f : C(F, M)`.

## Main definitions

* `ContinuousMap.IsSurfaceIn f`: the map `f` is a surface in `M`: a nonempty, compact,
  orientable surface, properly embedded in `M`.
* `ContinuousMap.IsNonSeparatingSurface f`: the surface `f` in `M` does not separate `M`: the
  complement of its image is connected.
-/

open Set Topology
open scoped Manifold

namespace ContinuousMap

/-- The map `f : F → M` is a *surface in the 3-manifold* `M`: a nonempty, compact, orientable
surface, properly embedded in `M`.

Here `M` is a 3-manifold with boundary, that is, a Hausdorff, second countable space with a
`C¹` atlas modelled on the half-space `ℍ³`, and `F` is a space with a `C¹` atlas modelled on the
half-plane `ℍ²`.  The conditions are: `F` is nonempty and compact and has an orientation; `f` is
a topological embedding with closed image; every point of `F` has an open neighbourhood `U` with
a local bicollar, an open embedding `C` of `U × ℝ` into `M` with `C (y, 0) = f y` for `y` in
`U`, whose image meets the surface `f(F)` only in `C (U × {0})`; and the points of `F` that `f`
sends into the boundary of `M` are exactly the boundary points of `F`.  The surface need not be
connected and need not be two-sided.

See more: standard textbooks
Convention: the surface is a map f : F → M from an abstract surface, not a subset of M; F has a C¹ atlas over the half-plane, and orientable means that F has an orientation of its tangent spaces (`Manifold.IsOrientableB`); the surface is nonempty; properly embedded is read as f⁻¹(∂M) = ∂F for a closed embedding f that is locally flat (a local open bicollar at every point). -/
structure IsSurfaceIn {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) 1 F] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 3) 1 M] (f : C(F, M)) : Prop where
  /-- The surface is not empty. -/
  nonempty : Nonempty F
  /-- The surface is compact. -/
  compactSpace : CompactSpace F
  /-- The surface is orientable. -/
  isOrientable : Manifold.IsOrientableB (𝓡∂ 2) F
  /-- The map is a topological embedding with closed image. -/
  isClosedEmbedding : IsClosedEmbedding f
  /-- The surface is locally flat: each point has an open neighbourhood `U` and an open embedding
  of `U × ℝ` into `M` that is `f` on `U × {0}` and meets the surface only there. -/
  locallyBicollared : ∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧
    ∃ C : C(U × ℝ, M), IsOpenEmbedding C ∧ (∀ y : U, C (y, 0) = f y) ∧
      ∀ p : U × ℝ, C p ∈ range f → p.2 = 0
  /-- The surface meets the boundary of `M` exactly in its own boundary. -/
  preimage_boundary : f ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary F

/-- The surface `f : F → M` in the 3-manifold `M` is *non-separating*: the map `f` is a surface
in `M` (`ContinuousMap.IsSurfaceIn f`: nonempty, compact, orientable and properly embedded, not
necessarily connected), and the complement `M \ f(F)` of its image is connected.  A surface in
`M` whose complement is not connected is called separating.

See more: afw-3-manifold-groups p.33
Convention: M is not assumed connected or compact; the complement is connected in the sense of `IsConnected`, which for a surface in M means that it is not the union of two disjoint nonempty open subsets; the surface is taken nonempty and locally flat, as in `ContinuousMap.IsSurfaceIn`. -/
def IsNonSeparatingSurface {F M : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) 1 F] [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] [SecondCountableTopology M]
    [IsManifold (𝓡∂ 3) 1 M] (f : C(F, M)) : Prop :=
  f.IsSurfaceIn ∧ IsConnected (range f)ᶜ

end ContinuousMap
