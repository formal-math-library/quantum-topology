import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# Irreducible 3-manifolds

A 3-manifold is irreducible when every embedded 2-sphere in it bounds a ball.
-/

noncomputable section

open Metric

namespace Canon

/-- An irreducible 3-manifold: a 3-manifold with boundary in which every embedded 2-sphere bounds
an embedded 3-ball.

-/
def IsIrreducible (M : Type*) [TopologicalSpace M] : Prop :=
  IsTopologicalManifoldWithBoundary 3 M ∧
    ∀ S : Set M, Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → IsTwoSided S →
      BoundsBall S

end Canon
