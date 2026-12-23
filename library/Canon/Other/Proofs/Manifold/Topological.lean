import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Topological manifolds with boundary

Being a topological manifold with boundary is a property of a topological space. The interior and
the boundary are defined intrinsically, without a choice of atlas.
-/

namespace Canon

open Set

/-- A topological `n`-manifold with boundary: a Hausdorff, second countable space each point of
which has an open neighbourhood homeomorphic to an open subset of the closed half-space of `ℝⁿ`.
An open subset of `ℝⁿ` is homeomorphic to such a subset, so interior charts are included.


-/
structure IsTopologicalManifoldWithBoundary (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M] :
    Prop where
  t2Space : T2Space M
  secondCountable : SecondCountableTopology M
  exists_chart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ e.source

/-- The interior of a topological manifold: the points that have an open neighbourhood
homeomorphic to an open subset of `ℝⁿ`.


-/
def manifoldInterior (n : ℕ) (M : Type*) [TopologicalSpace M] : Set M :=
  {x | ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source}

/-- The boundary of a topological manifold with boundary: the points with no open neighbourhood
homeomorphic to an open subset of `ℝⁿ`. In a manifold these are the points that some half-space
chart sends to the boundary hyperplane.


-/
def manifoldBoundary (n : ℕ) (M : Type*) [TopologicalSpace M] : Set M :=
  (manifoldInterior n M)ᶜ

/-- A closed topological `n`-manifold: a compact, Hausdorff, second countable space each point of
which has an open neighbourhood homeomorphic to an open subset of `ℝⁿ`.


-/
structure IsClosedTopologicalManifold (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop where
  compactSpace : CompactSpace M
  t2Space : T2Space M
  secondCountable : SecondCountableTopology M
  interior_eq_univ : manifoldInterior n M = univ

end Canon
