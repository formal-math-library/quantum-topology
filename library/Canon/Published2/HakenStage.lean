/-
Irreducible 3-manifolds with incompressible boundary, the stages of a hierarchy.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary

/-!
# Stages of a hierarchy

A Haken manifold is cut along surfaces, one after another.  As long as the boundary of the pieces
is incompressible, each piece is of the kind described here.

## Main definition

* `Published2.HakenStage.IsStage M`: the space `M` is a compact connected irreducible 3-manifold
  with non-empty incompressible boundary.
-/

namespace Published2.HakenStage

open TopManifold in
/-- The space `M` is an **irreducible 3-manifold with incompressible boundary**, as it occurs as a
stage of a hierarchy: a compact connected irreducible 3-manifold with non-empty boundary, such that
no component of the boundary is a 2-sphere and the inclusion of the boundary is injective on
fundamental groups.

See more: standard textbooks
Convention: incompressible is meant in the sense of fundamental groups; by the loop theorem the condition on embedded discs is the same; orientability is a condition of its own. -/
def IsStage (M : Type*) [TopologicalSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ IsTopologicalManifold 3 M ∧ Manifold3.IsIrreducible M ∧
    (boundary 3 M).Nonempty ∧
    (∀ x ∈ boundary 3 M, ¬ Nonempty
      (connectedComponentIn (boundary 3 M) x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    Manifold3.IsPi1Injective (boundary 3 M)

end Published2.HakenStage
