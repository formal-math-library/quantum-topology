/-
The Goussarov groups of knots.
-/
import Canon.Vassiliev.NEquivalence

/-!
# The Goussarov groups

Two knots are `n`-equivalent when no Vassiliev invariant of order at most `n` tells them apart.
The knots modulo `n`-equivalence, with the product that the connected sum of knots induces on the
classes, form a group `G_n`, the `n`-th Goussarov group. It is described here by the property
that characterises it together with the map sending a knot to its class.

## Main definitions

* `Vassiliev.IsGoussarovGroup n c`: the group `G` with the map `c` from the knot types to `G` is
  the `n`-th Goussarov group.
-/

namespace Vassiliev

/-- The group `G`, with the map `c` that sends a knot type to its class, is the `n`-th Goussarov
group `G_n`: the set of `n`-equivalence classes of knots with the product that the connected sum
of knots induces on the classes. That is, every element of `G` is the class `c K` of a knot type
`K`; two knot types have the same class exactly when they are `n`-equivalent, which means that
every Vassiliev invariant of order at most `n` with values in an abelian group takes the same
value on both (`Vassiliev.NEquivalent`); and the class of a connected sum of two knot types is the
product of their classes. The knot types whose class is the unit are the `n`-trivial ones, the
term `Γ_{n+1} 𝒦` of the Goussarov filtration, so that `G_n = 𝒦 / Γ_{n+1} 𝒦`.

See more: cdm-vassiliev-book p.424
See more: cdm-vassiliev-book p.424
Convention: `G_n` is given as a group `G` with its class map `c`, which the three conditions determine up to a unique isomorphism compatible with the class maps; that such a group exists for each `n` (classes of knots have inverses) is a theorem of Goussarov, not part of the definition. -/
structure IsGoussarovGroup (n : ℕ) {G : Type*} [Group G] (c : KnotType → G) : Prop where
  /-- Every element of the group is the class of a knot type. -/
  surjective : Function.Surjective c
  /-- Two knot types have the same class exactly when they are `n`-equivalent. -/
  apply_eq_iff : ∀ K₁ K₂ : KnotType, c K₁ = c K₂ ↔ NEquivalent n K₁ K₂
  /-- The class of a connected sum is the product of the classes of the summands. -/
  map_sum : ∀ K₁ K₂ K : KnotType, KnotType.IsConnectedSum K₁ K₂ K → c K = c K₁ * c K₂

end Vassiliev
