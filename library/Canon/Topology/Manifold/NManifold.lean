import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Topological manifolds of dimension `n`

A Hausdorff space is an `n`-manifold when each of its points has an open neighbourhood
homeomorphic to `ℝⁿ`. Neither second countability nor paracompactness is asked for.

## Main definitions

* `Topology.IsNManifold n M`: the space `M` is an `n`-manifold.

The same condition is `Topology.IsTopologicalManifold` of `Canon.Geometry.Manifold.Topological`;
the tests prove that the two agree.
-/

namespace Topology

/-- The topological space `M` is an `n`-manifold: it is Hausdorff, and every point `x` of `M` lies
in an open subset `U` of `M` that is homeomorphic to the Euclidean space `ℝⁿ`. No countability
condition is imposed. The empty space is an `n`-manifold for every `n`.

See more: standard textbooks -/
structure IsNManifold (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop where
  /-- The space is Hausdorff. -/
  t2Space : T2Space M
  /-- Every point has an open neighbourhood homeomorphic to `ℝⁿ`. -/
  exists_homeomorph : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))

end Topology
