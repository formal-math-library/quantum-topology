/-
Deformation retracts.
-/
import Mathlib.Topology.Homotopy.Basic

/-!
# Deformation retracts

A subset `A` of a space `X` is a deformation retract of `X` when the identity of `X` can be
deformed, without moving the points of `A`, to a map that takes all of `X` into `A`.  The
definition is phrased with Mathlib's `ContinuousMap.HomotopicRel`.

## Main definitions

* `Topology.IsDeformationRetract A`: the space deformation retracts onto its subset `A`.
-/

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- A subset `A` of a topological space `X` is a *deformation retract* of `X`, or `X`
*deformation retracts onto* `A`, if there are a continuous map `r : X → X` with values in `A`
and a homotopy from the identity of `X` to `r` during which every point of `A` stays fixed.
In particular `r` restricts to the identity on `A`, so it is a retraction of `X` onto `A`.

See more: standard textbooks
Convention: the strong form, as in Hatcher's textbook: the points of `A` are fixed at every time of the homotopy, not only at its end. -/
def IsDeformationRetract (A : Set X) : Prop :=
  ∃ r : C(X, X), (∀ x, r x ∈ A) ∧ (ContinuousMap.id X).HomotopicRel r A

end Topology
