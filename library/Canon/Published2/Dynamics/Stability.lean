import Mathlib.Dynamics.Flow
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lyapunov stability

A point is stable under a flow if the orbits that start close to it stay close to it for all future
time.
-/

open Topology

namespace Published2.Dynamics

variable {X : Type*} [TopologicalSpace X]

/-- A point `p` is *Lyapunov stable* under a flow if every neighbourhood `U` of `p` contains a
neighbourhood `V` of `p` such that the forward orbits of the points of `V` never leave `U`. In a
space whose points are closed, such a point is a rest point.

See more: standard textbooks -/
def IsLyapunovStable (φ : Flow ℝ X) (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ x ∈ V, ∀ t, 0 ≤ t → φ t x ∈ U

end Published2.Dynamics
