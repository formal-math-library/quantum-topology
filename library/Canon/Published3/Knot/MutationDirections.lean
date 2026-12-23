import Canon.Knot.ConwayMutation
import Mathlib.LinearAlgebra.Ray

/-!
# The orientation of a mutant

A mutation turns the part of a link in a ball by a half turn.  For oriented links the turned part
has to fit the part outside at the four points where the link meets the boundary of the ball.  So
it takes the orientation that the half turn carries along, or the opposite one on all its strands
and circles.

## Main definitions

* `Published3.HasMutationDirections L L' φ a`: the orientations of `L` and `L'` fit a mutation.
-/

open scoped Manifold
open Metric Knot

noncomputable section

namespace Published3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The orientations of the links `L` and `L'` fit a mutation that turns the part of `L` in the ball
`φ '' closedBall 0 1` by the half turn about the `a`-th axis of the coordinates `φ`.  Outside the
open ball the two links run in the same direction wherever they have a point in common.  In the
closed ball `L'` runs at the turned points in the directions of `L` carried over by the half turn,
or everywhere in the opposite directions: one sign `ε` serves for the whole ball.

See more: wehrli-mutation-invariance-khovanov p.3
See more: przytycki-search-different-links p.4
Convention: the direction at a point is the ray of the velocity vector there; the four points on the sphere belong to the outside and to the inside, so at them the sign `ε` is the one that fits. -/
structure HasMutationDirections (L L' : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (a : Fin 3) : Prop where
  /-- Outside the open ball the directions are the same. -/
  outside : ∀ i t j s, L' j s = L i t → L i t ∉ φ '' ball 0 1 →
    SameRay ℝ (L.velocity i t) (L'.velocity j s)
  /-- In the closed ball the directions are the turned ones, up to one sign. -/
  inside : ∃ ε : ℤˣ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ i t j s,
    ∀ w : EuclideanSpace ℝ (Fin 3), L i t = φ x → L' j s = φ (halfTurn a x) →
      mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i t →
        SameRay ℝ (ε • mfderiv (𝓡 3) (𝓡 3) φ (halfTurn a x) (halfTurn a w)) (L'.velocity j s)

end Published3
