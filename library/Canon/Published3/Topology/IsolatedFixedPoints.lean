/-
Semifree locally linear group actions with isolated fixed points.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Semifree locally linear actions with isolated fixed points

An action of a group on a topological manifold is semifree when every element other than the unit
fixes only the points that the whole group fixes.  If these points are isolated, the action is
locally linear when near each of them, in a suitable chart, the group acts by orthogonal maps.

## Main definitions

* `Published3.IsLocallyLinearWithFixedPoints G n P`: the group `G` acts on the `n`-manifold in this
  way, and `P` is the set of its fixed points.
-/

namespace Published3

/-- The action of the group `G` on the topological manifold `M` of dimension `n`, for instance on a
4-manifold, is a **semifree locally linear action with the isolated fixed points `P`**.

* Every element of `G` acts by a continuous map, and so by a homeomorphism.
* Every point `x` of `P` has an invariant neighbourhood without another point of `P`, and a chart
  from it to `ℝⁿ` that sends `x` to the origin and in which `G` acts by orthogonal maps.
* Off `P` the action is free: only the unit of `G` fixes a point there.

See more: standard textbooks
Convention: for a group of prime order every action with isolated fixed points is semifree. `P` is part of the data and may be empty, and then the action is free; for the trivial group `P` may be any set of isolated points; the group may be infinite; that `M` is a manifold is only used near `P`. -/
structure IsLocallyLinearWithFixedPoints (G : Type*) [Group G] {M : Type*} [TopologicalSpace M]
    [MulAction G M] (n : ℕ) (P : Set M) : Prop where
  /-- Every element of the group acts continuously. -/
  continuous_smul : ∀ g : G, Continuous fun x : M => g • x
  /-- Near a point of `P` the action is orthogonal in some chart. -/
  linear : ∀ x ∈ P, ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))),
    e.source ∩ P = {x} ∧ e x = 0 ∧
      ∀ g : G, ∀ y ∈ e.source, g • y ∈ e.source ∧ e (g • y) = ρ g (e y)
  /-- Away from `P` the action is free. -/
  free : ∀ x ∉ P, ∀ g : G, g • x = x → g = 1

end Published3
