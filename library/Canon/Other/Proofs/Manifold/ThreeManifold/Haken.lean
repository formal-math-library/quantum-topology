import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# Sufficiently large and Haken 3-manifolds

Sufficiently large manifolds and Haken manifolds, both through incompressible surfaces.
-/

noncomputable section

namespace Canon

/-- A 3-manifold is sufficiently large when it contains a non-empty compact two-sided surface that
is incompressible and boundary incompressible.

-/
def IsSufficientlyLarge (M : Type*) [TopologicalSpace M] : Prop :=
  IsTopologicalManifoldWithBoundary 3 M ∧
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTwoSided S ∧ IsIncompressible S ∧
      IsBoundaryIncompressible S

/-- A Haken manifold: a compact, connected, orientable, irreducible, sufficiently large
3-manifold.

-/
structure IsHaken (M : Type*) [TopologicalSpace M] : Prop where
  compactSpace : CompactSpace M
  connectedSpace : ConnectedSpace M
  isOrientable : IsOrientableManifold 3 M
  isIrreducible : IsIrreducible M
  isSufficientlyLarge : IsSufficientlyLarge M

end Canon
