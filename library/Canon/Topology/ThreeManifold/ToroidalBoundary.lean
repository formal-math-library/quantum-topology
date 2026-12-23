/-
Compact connected oriented 3-manifolds with empty or toroidal boundary.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Oriented 3-manifolds with empty or toroidal boundary

The manifolds of Friedl and Vidussi's work on twisted Alexander polynomials: compact, connected,
oriented 3-manifolds whose boundary components, if there are any, are tori.

* `IsToroidalThreeManifold N o`: the 3-manifold with boundary `N`, with the orientation `o`, is
  compact and connected, and each component of its boundary is a torus.
-/

open scoped Manifold

/-- A compact connected oriented 3-manifold with empty or toroidal boundary: a 3-manifold with
boundary `N`, that is, a Hausdorff, second countable space with a `C¹` atlas modelled on the
half-space `ℍ³`, together with an orientation `o` of it, such that `N` is compact and connected
and the connected component of every boundary point in the boundary `∂N` is homeomorphic to the
torus `S¹ × S¹`.  When `∂N` is empty the last condition holds for want of boundary points.

See more: friedl-vidussi-twisted-alexander-fibered p.1
See more: friedl-vidussi-twisted-alexander-fibered p.6
Convention: the manifold carries a `C¹` atlas over the half-space, and the orientation is the datum `o`, an orientation of the tangent spaces in the sense of `Manifold.Orientation`; the conditions are on `N` alone, so they hold for one orientation exactly when they hold for every other. -/
structure IsToroidalThreeManifold (N : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [T2Space N] [SecondCountableTopology N]
    [IsManifold (𝓡∂ 3) 1 N] (o : Manifold.Orientation (𝓡∂ 3) N) : Prop where
  /-- The manifold is compact. -/
  compactSpace : CompactSpace N
  /-- The manifold is connected, in particular nonempty. -/
  connectedSpace : ConnectedSpace N
  /-- Every connected component of the boundary is homeomorphic to the torus `S¹ × S¹`. -/
  boundary_torus : ∀ y ∈ (𝓡∂ 3).boundary N,
    Nonempty (connectedComponentIn ((𝓡∂ 3).boundary N) y ≃ₜ Circle × Circle)
