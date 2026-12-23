/-
Infinite cyclic coverings.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Infinite cyclic coverings

An infinite cyclic covering of a space `X` is a connected covering space of `X` whose group of
covering transformations is infinite cyclic and acts transitively on every fibre. It corresponds
to the kernel of a homomorphism of the fundamental group of `X` onto the integers; for the
complement of a knot in the 3-sphere there is one such kernel, the commutator subgroup, and one
speaks of the infinite cyclic covering of the knot complement.

Here a generator `t` of the group of covering transformations is part of the data.

## Main definitions

* `IsInfiniteCyclicCovering p t`: the map `p : E → X` is an infinite cyclic covering of `X` and
  the homeomorphism `t` of `E` generates its group of covering transformations.
-/

/-- The map `p : E → X` is an infinite cyclic covering of `X` with generating covering
transformation `t`: `p` is a covering map onto `X`, its total space `E` is path connected, and
`t` is a homeomorphism of `E` whose powers act freely, no power other than the identity having a
fixed point, such that two points of `E` lie over the same point of `X` exactly when a power of
`t` carries one to the other.

See more: ohtsuki-problems-invariants p.11
Convention: a generator t of the infinite cyclic group of covering transformations is part of the data, its inverse being the other choice; the total space is path connected; p is onto; no base points are chosen. -/
def IsInfiniteCyclicCovering {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) (t : E ≃ₜ E) : Prop :=
  IsCoveringMap p ∧ Function.Surjective p ∧ PathConnectedSpace E ∧
    (∀ e e' : E, p e = p e' ↔ ∃ n : ℤ, (t ^ n) e = e') ∧
    ∀ (n : ℤ) (e : E), (t ^ n) e = e → n = 0
