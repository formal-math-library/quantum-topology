import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.UnitInterval

/-!
# Interval bundles over surfaces

Total spaces of locally trivial interval bundles whose base is a surface.
-/

open Bundle
open scoped unitInterval

namespace Canon

universe u

/-- A space is an interval bundle over a surface when it is the total space of a locally trivial
bundle with fibre a closed interval whose base is a surface, that is a 2-manifold with boundary.

-/
def IsIntervalBundleOverSurface (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ (B : Type u) (_ : TopologicalSpace B), IsTopologicalManifoldWithBoundary 2 B ∧
    ∃ p : M → B, ∀ b : B, ∃ e : Trivialization I p, b ∈ e.baseSet

end Canon
