/-
Caps in a Riemannian three-manifold.
-/
import Canon.Published5.RicciSurgery.Neck
import Mathlib.Analysis.Normed.Group.BallSphere

/-!
# Caps

* `Published5.RicciSurgery.IsCap ε g x V e`: the set `V` and the neck with the coordinates `e` form
  an `ε`-cap of the metric `g` on a three-manifold, and the point `x` lies in its core `V`.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Published5.RicciSurgery

/-- The subset `V` of a three-manifold is a closed ball, or a real projective three-space without an
open ball. The latter is the quotient of the product of the two-sphere and the interval from `-1` to
`1` by the involution `(x, s) ↦ (-x, -s)`. -/
def IsCore {M : Type*} [TopologicalSpace M] (V : Set M) : Prop :=
  Nonempty (V ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ π : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × closedBall (0 : ℝ) 1 → M,
      Continuous π ∧ range π = V ∧ ∀ p q, π p = π q ↔ q = p ∨ q = -p

/-- The union of the set `V` and the domain of the coordinates `e` is an `ε`-cap of the metric `g`
on a three-manifold: `V`, the core, is a closed ball or a projective three-space without an open
ball, and an `ε`-neck begins at its boundary. The point `x` lies in the interior of the core.

See more: Perelman (2003), Ricci flow with surgery on three-manifolds, notation and terminology
See more: Bessières, Besson, Maillot, Ricci flow on open 3-manifolds and positive scalar curvature,
arXiv:1001.1458, Section 4.2, ε-cap -/
structure IsCap {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (ε : ℝ) (g : RiemannianMetric 3 M) (x : M) (V : Set M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The core is a closed ball or a projective three-space without an open ball. -/
  isCore : IsCore V
  /-- The coordinates are those of a neck. -/
  exists_isNeck : ∃ z, IsNeck ε g z e
  /-- The neck begins at the boundary of the core. -/
  inter_closure : V ∩ closure e.source = frontier V
  /-- The core and the neck are an open set together. -/
  isOpen : IsOpen (V ∪ e.source)
  /-- The point lies in the interior of the core. -/
  mem_interior : x ∈ interior V

end Published5.RicciSurgery
