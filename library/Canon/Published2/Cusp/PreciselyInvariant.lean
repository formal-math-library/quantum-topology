import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Precisely invariant sets

Let a group act on a space. A set is precisely invariant under a subgroup if the elements of the
subgroup preserve it and all other elements of the group move it off itself. The quotient of the
set by the subgroup is then embedded in the quotient of the space by the group. The horoballs about
the parabolic fixed points of a discrete group of isometries of hyperbolic space are of this kind
if they are small enough.

## Main definitions

* `Published2.IsPreciselyInvariant J B`: the sets `B i` are precisely invariant under `J i`.
-/

namespace Published2

open scoped Pointwise

/-- The family of sets `B i` is **precisely invariant** under the family of subgroups `J i` of the
group `G`: the elements of `J i` map `B i` onto itself, the other elements of `G` map it to a set
disjoint from it, and every element of `G` maps it to a set disjoint from the other sets of the
family.

See more: standard textbooks
Convention: a single set is a family with one member; a set may be empty, and its subgroup is then any. -/
structure IsPreciselyInvariant {G X ι : Type*} [Group G] [MulAction G X] (J : ι → Subgroup G)
    (B : ι → Set X) : Prop where
  /-- The elements of the subgroup preserve the set. -/
  smul_eq : ∀ i, ∀ g ∈ J i, g • B i = B i
  /-- An element of the group outside the subgroup moves the set off itself. -/
  disjoint_smul : ∀ i, ∀ g ∉ J i, Disjoint (g • B i) (B i)
  /-- No element of the group makes one set meet another. -/
  disjoint_smul_of_ne : ∀ i j, i ≠ j → ∀ g : G, Disjoint (g • B i) (B j)

end Published2
