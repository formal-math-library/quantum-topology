/-
Disjoint unions of balls in a manifold.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Basic

/-!
# Disjoint unions of balls

## Main definitions

* `Published3.IsDisjointUnionOfBalls n S`: the subset `S` of a manifold is a union of finitely many
  disjoint `n`-balls.
-/

namespace Published3

open Metric Set Topology

/-- The subset `S` of the space `M`, an `n`-manifold, is a **disjoint union of balls**: it consists
of finitely many `n`-balls, any two of which are disjoint.  A ball is the image of the closed unit
ball of `ℝⁿ` under an embedding that takes the open unit ball to an open subset of `M`.

See more: schleimer-sphere-recognition-lies p.15
See more: morrison-walker-blob-complex p.42
Convention: the balls are closed and there may be none; the interior of a ball is asked to be open as in `Manifold3.BoundsBall`, which is automatic in an `n`-manifold by invariance of domain. -/
def IsDisjointUnionOfBalls {M : Type*} [TopologicalSpace M] (n : ℕ) (S : Set M) : Prop :=
  ∃ (k : ℕ) (f : Fin k → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → M),
    (∀ i, IsEmbedding (f i) ∧ IsOpen (f i '' {x | ‖(x : EuclideanSpace ℝ (Fin n))‖ < 1})) ∧
      Pairwise (fun i j => Disjoint (range (f i)) (range (f j))) ∧ ⋃ i, range (f i) = S

end Published3
