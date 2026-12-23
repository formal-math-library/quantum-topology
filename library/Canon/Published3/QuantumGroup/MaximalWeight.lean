/-
The maximal weights of a representation of the restricted quantum group at a value of the parameter.
-/
import Canon.QuantumGroup.RestrictedWeight
import Canon.RootSystem.Basic
import Mathlib.Algebra.Group.Submonoid.Basic

/-!
# The maximal weights of a representation

Weights of the restricted quantum group of a Cartan datum are integer vectors in fundamental weight
coordinates.  In the dominance order a weight `y` is at least `x` when `y - x` is a sum of simple
roots.

## Main definition

* `Published3.IsMaximalWeight ρ x`: `x` is a maximal weight of `ρ`.
-/

namespace Published3

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V]

/-- The weight `x` is a **maximal weight** of a representation `ρ` of the restricted quantum group
at `ζ` on a `B`-module `V`: the weight space of weight `x` is not zero, and no other weight with a
nonzero weight space is higher than `x` in the dominance order, in which `y` is at least `x` when
`y - x` is a sum of simple roots.  A representation can have several maximal weights.

See more: standard textbooks
Convention: the dominance order is the one of the root lattice, with sums of simple roots with coefficients in the natural numbers; for a Cartan datum of finite type it is a partial order. -/
def IsMaximalWeight (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)
    (x : I → ℤ) : Prop :=
  RestrictedUq.weightSpace ρ x ≠ ⊥ ∧
    ∀ y : I → ℤ, RestrictedUq.weightSpace ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x

end Published3
