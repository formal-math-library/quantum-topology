import Canon.GroupTheory.OrderableGroup
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Set.Operations

/-!
# Reordering a convex subgroup of a left-ordered group

When a subgroup `C` is convex in a left-ordered group `G`, any other left ordering of `C` can take
the place of the one that `C` inherits, the left cosets of `C` keeping their order. Orderings are
given here by their positive cones.

## Main definitions

* `Published.OrderedGroup.replaceCone P C Q`: the positive cone of the new ordering.
-/

namespace Published.OrderedGroup

variable {G : Type*} [Group G]

/-- The positive cone of the left ordering of `G` that arises from the one with positive cone `P`
by giving the convex subgroup `C` the left ordering with positive cone `Q`. The elements outside `C`
are positive when they lie in `P`, those of `C` when they lie in `Q`.

See more: clay-rolfsen-ordered-groups p.27
Convention: orderings are given by their positive cones; the set is formed for any `P`, `C` and `Q`, and it is a positive cone when `P` and `Q` are and `C` is convex in the ordering of `P`. -/
def replaceCone (P : Set G) (C : Subgroup G) (Q : Set C) : Set G :=
  {g | g ∈ P ∧ g ∉ C} ∪ Subtype.val '' Q

end Published.OrderedGroup
