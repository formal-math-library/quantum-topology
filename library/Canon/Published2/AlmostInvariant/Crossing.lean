import Canon.Published2.AlmostInvariant.Nontrivial

/-!
# Crossing almost invariant sets

Two almost invariant subsets of a group are to be thought of as two walls, each of which cuts the
group into two halves. The walls cross if each half of one meets each half of the other in a large
set. If they meet, but one of the four corners is small, then a small change of the sets makes this
corner empty; such an inessential intersection does not count.

## Main definition

* `Published2.AlmostInvariant.Crosses H K A B`: the nontrivial `H`-almost invariant set `A` and the
  nontrivial `K`-almost invariant set `B` cross.
-/

namespace Published2.AlmostInvariant

/-- Let `H` and `K` be subgroups of the group `G`. The nontrivial `H`-almost invariant set `A` and
the nontrivial `K`-almost invariant set `B` **cross** if none of the four corners `A ∩ B`, `A \ B`,
`B \ A` and `(A ∪ B)ᶜ` is small, that is `H`-finite: for every point `x`, the elements `g` of `G`
with `g x` in the corner do not form an `H`-finite set.

See more: P. Scott and G. A. Swarup, Regular neighbourhoods and canonical decompositions for groups (2003), chapter 2
Convention: subsets of any `G`-set, in the source of `G` itself; it is enough to look at one point `x`. -/
def Crosses {G : Type*} [Group G] {X : Type*} [MulAction G X] (H K : Subgroup G) (A B : Set X) :
    Prop :=
  IsNontrivial H A ∧ IsNontrivial K B ∧ ∀ x : X,
    ¬ RelativeEnds.IsHFinite H {g : G | g • x ∈ A ∩ B} ∧
    ¬ RelativeEnds.IsHFinite H {g : G | g • x ∈ A \ B} ∧
    ¬ RelativeEnds.IsHFinite H {g : G | g • x ∈ B \ A} ∧
    ¬ RelativeEnds.IsHFinite H {g : G | g • x ∈ (A ∪ B)ᶜ}

end Published2.AlmostInvariant
