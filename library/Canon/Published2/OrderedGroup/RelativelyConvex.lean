import Canon.GroupTheory.OrderableGroup
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Relatively convex subgroups

A subset of a left-ordered group is convex when it contains every element between two of its
elements, and a subset of a group is relatively convex when it is convex for some left ordering.
A subgroup need not be normal for this. What replaces the ordering of the quotient group is an
ordering of the left cosets that is invariant under the action of the group.

## Main definitions

* `Published2.OrderedGroup.IsConvex r C`: the subset `C` is convex for the ordering `r`.
* `Published2.OrderedGroup.IsRelativelyConvex C`: the subset `C` is convex for some left ordering.
* `Published2.OrderedGroup.IsCosetOrdering C r`: the relation `r` is an invariant ordering of the
  left cosets of the subgroup `C`.
-/

namespace Published2.OrderedGroup

variable {G : Type*} [Group G]

/-- A subset `C` of a group is **convex** relative to the ordering `r` when it contains every
element that lies between two elements of `C`.

See more: clay-rolfsen-ordered-groups p.26 -/
def IsConvex (r : G → G → Prop) (C : Set G) : Prop :=
  ∀ g ∈ C, ∀ h ∈ C, ∀ f, r g f → r f h → f ∈ C

/-- A subset of a group is **relatively convex** when it is convex relative to some left ordering of
the group.

See more: clay-rolfsen-ordered-groups p.26 -/
def IsRelativelyConvex (C : Set G) : Prop :=
  ∃ r : G → G → Prop, Group.IsLeftOrdering r ∧ IsConvex r C

/-- An **invariant ordering of the left cosets** of a subgroup `C` is a strict total order on the
set `G ⧸ C` that is preserved by multiplication on the left: `gC < hC` implies `fgC < fhC`.

See more: clay-rolfsen-ordered-groups p.27 -/
def IsCosetOrdering (C : Subgroup G) (r : G ⧸ C → G ⧸ C → Prop) : Prop :=
  IsStrictTotalOrder (G ⧸ C) r ∧ ∀ (f : G) (x y : G ⧸ C), r x y → r (f • x) (f • y)

end Published2.OrderedGroup
