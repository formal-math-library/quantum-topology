/-
Closed topological manifolds.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Closed manifolds

A manifold with boundary of dimension `n` is a second countable Hausdorff space in which every
point has a chart: a homeomorphism from an open neighbourhood of the point onto an open subset of
the closed upper half-space `Hⁿ` of `ℝⁿ`.  A point is an interior point when a chart sends it
into the open half-space, and the boundary consists of the other points.  A closed manifold is a
compact manifold with boundary whose boundary is empty, that is, all of whose points are
interior points.  No atlas is chosen: being a closed manifold is a property of the topology
alone, and it makes sense in every dimension `n ≥ 0`.

## Main definitions

* `TopManifold.IsClosedManifold n X`: the space `X` is a closed `n`-dimensional manifold.
-/

namespace TopManifold

/-- The topological space `X` is a **closed manifold** of dimension `n`: it is compact, Hausdorff
and second countable, and every point `x` of `X` is an interior point of `X` as a manifold with
boundary, that is, there is a homeomorphism `Φ` from an open neighbourhood of `x` onto an open
subset of the closed upper half-space `Hⁿ = {y ∈ ℝⁿ | 0 ≤ yₙ}` such that `Φ x` lies in the open
half-space `0 < yₙ`.  For `n = 0` the half-space is all of `ℝ⁰`, a point, and the condition on
`Φ x` is empty.

So `X` is a compact manifold with boundary whose boundary is empty.  The open half-space is
homeomorphic to `ℝⁿ`, so that the points of `X` are those with a neighbourhood homeomorphic to an
open subset of `ℝⁿ`.  The space need not be connected, and the empty space is a closed manifold
of every dimension; the closed manifolds of dimension `0` are the finite discrete spaces.

See more: standard textbooks -/
def IsClosedManifold (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
    ∀ x : X, ∃ Φ : OpenPartialHomeomorph X
        {y : EuclideanSpace ℝ (Fin n) // ∀ i : Fin n, (i : ℕ) + 1 = n → 0 ≤ y i},
      x ∈ Φ.source ∧ ∀ i : Fin n, (i : ℕ) + 1 = n → 0 < (Φ x).1 i

end TopManifold
