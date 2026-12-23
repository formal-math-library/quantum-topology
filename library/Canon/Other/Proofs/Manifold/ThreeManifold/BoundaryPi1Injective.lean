import Canon.Other.Proofs.Manifold.Topological
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Boundary π₁-injective surfaces

The π₁ form of boundary incompressibility, for all paths of a surface between boundary points.
-/

noncomputable section

open Set

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- A surface is boundary π₁-injective when every path in it between boundary points that is
homotopic, relative to its ends, into the boundary of the 3-manifold is homotopic in the surface,
relative to its ends, into the boundary of the surface: the map induced on the homotopy sets of
paths with ends in the boundary kills only what is trivial.


-/
def IsBoundaryPi1Injective (S : Set M) : Prop :=
  ∀ a b : S, a ∈ manifoldBoundary 2 S → b ∈ manifoldBoundary 2 S → ∀ α : Path a b,
    (∃ β : Path (a : M) b, (∀ t, β t ∈ manifoldBoundary 3 M) ∧
      (α.map continuous_subtype_val).Homotopic β) →
    ∃ β : Path a b, (∀ t, β t ∈ manifoldBoundary 2 S) ∧ α.Homotopic β

end Canon
