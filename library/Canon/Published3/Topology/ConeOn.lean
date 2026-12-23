/-
Subsets of a space that are cones.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Cones in a space

## Main definition

* `Published3.IsConeOn A R`: the subset `A` of a space is a cone on its subset `R`.
-/

namespace Published3

/-- The subset `A` of a space is a **cone on its subset** `R`: the cone over `R`, which is the
product `R × [0, 1]` with the end `R × {0}` collapsed to one point, is homeomorphic to `A` by a map
that sends each point `(x, 1)` of the base to `x`.

See more: standard textbooks
Convention: the cone over the empty set is empty. -/
def IsConeOn {M : Type*} [TopologicalSpace M] (A R : Set M) : Prop :=
  ∃ e : ClosedCone R ≃ₜ A, ∀ x : R, (e (Quot.mk _ (x, 1)) : M) = x

end Published3
