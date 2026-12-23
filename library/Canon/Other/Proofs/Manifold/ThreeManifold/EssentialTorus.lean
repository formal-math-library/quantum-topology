import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Incompressible and essential tori in three-manifolds

Incompressible tori in the interior, essential tori, and manifolds whose boundary consists of tori.
-/

noncomputable section

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- An incompressible torus in a three-manifold: a torus embedded in the interior which is
two-sided and whose inclusion is injective on fundamental groups.

-/
structure IsIncompressibleTorus (S : Set M) : Prop where
  nonempty_homeomorph : Nonempty (S ≃ₜ Torus)
  subset_interior : S ⊆ manifoldInterior 3 M
  isTwoSided : IsTwoSided S
  isPi1Injective : IsPi1Injective S

/-- A surface is cusp parallel when it bounds a cusp `S × [0, ∞)`: an embedding of that product,
closed in the manifold, which starts at the surface by inclusion. -/
def IsCuspParallel (S : Set M) : Prop :=
  ∃ h : S × Set.Ici (0 : ℝ) → M, Topology.IsClosedEmbedding h ∧
    ∀ x, h (x, ⟨0, Set.self_mem_Ici⟩) = x

/-- An essential torus in a three-manifold: an incompressible torus that is parallel neither to
the boundary nor to a cusp.

-/
def IsEssentialTorus (S : Set M) : Prop :=
  IsIncompressibleTorus S ∧ ¬IsBoundaryParallel S ∧ ¬IsCuspParallel S

variable (M) in
/-- A three-manifold has toroidal boundary when its boundary is empty or a union of tori: the space
is a 3-manifold with boundary, and every component of the boundary is a torus.

-/
structure HasToroidalBoundary : Prop where
  isTopologicalManifoldWithBoundary : IsTopologicalManifoldWithBoundary 3 M
  nonempty_homeomorph_torus : ∀ x ∈ manifoldBoundary 3 M,
    Nonempty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ Torus)

end Canon
