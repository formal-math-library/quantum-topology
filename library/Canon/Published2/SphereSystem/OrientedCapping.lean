/-
Capping off the boundary spheres of a piece of an oriented manifold.
-/
import Canon.Manifold.Orientation
import Canon.TopManifold.Closed
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Capping off with orientations

The pieces into which disjoint 2-spheres cut an oriented 3-manifold are oriented, and so are the
closed manifolds that result when their boundary spheres are capped off with balls.  These closed
manifolds are the summands of a connected sum decomposition.

## Main definitions

* `Published2.SphereSystem.IsCapping oM U oN`: the closed oriented manifold `N` is the piece `U` of
  the oriented manifold `M` capped off.
-/

open scoped Manifold ContDiff

namespace Published2.SphereSystem

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

/-- The closed oriented manifold `(N, oN)` is the open piece `U` of the oriented manifold `(M, oM)`
*capped off*: there is a smooth embedding of `U` into `N` that preserves orientation and misses only
finitely many points of `N`.  In the main case `U` is a component of the complement of disjoint
2-spheres in a closed 3-manifold.

Original citation: Milnor, A unique decomposition theorem for 3-manifolds.
See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 9.2.1
(after Milnor, 1962))
Convention: a boundary sphere of the open piece is capped off by one point, the centre of the ball; the dimension is arbitrary. -/
def IsCapping (oM : Manifold.Orientation (𝓡 n) M) (U : Set M) (oN : Manifold.Orientation (𝓡 n) N) :
    Prop :=
  TopManifold.IsClosedManifold n N ∧ IsOpen U ∧ ∃ j : M → N,
    IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ j U ∧ Set.InjOn j U ∧
      (∀ x ∈ U, oM.PreservesAt oN j x) ∧ (j '' U)ᶜ.Finite

end Published2.SphereSystem
