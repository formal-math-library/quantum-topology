import Canon.Published2.RelativeEnds.HFinite
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# Almost invariant sets

Let `H` be a subgroup of a group `G`. The subsets of `G` that are contained in finitely many right
cosets `H g` are small from the point of view of the quotient of `G` by `H`. A subset of `G` that is
invariant under multiplication by `H` on the left and changes only by such a small set under
multiplication by an element of `G` on the right is a cut: it describes how `G` can split over `H`.

## Main definition

* `Published2.AlmostInvariant.IsAlmostInvariant H Z`: the subset `Z` of a `G`-set is `H`-almost
  invariant.
-/

open scoped Pointwise

namespace Published2.AlmostInvariant

/-- A subset `Z` of a set on which the group `G` acts is **almost invariant** over a subgroup `H` of
`G`, or **`H`-almost invariant**, if `h Z = Z` for all `h` in `H` and if for any two points `x` and
`y` the elements `g` of `G` with `g x` in `Z` and `g y` outside `Z` form an `H`-finite set.

See more: P. Scott and G. A. Swarup, Regular neighbourhoods and canonical decompositions for groups (2003), chapter 2
Convention: a subset of any `G`-set; on `G` itself the condition says that `Z` and `Z g` differ by an `H`-finite set for all `g` in `G`. -/
structure IsAlmostInvariant {G : Type*} [Group G] (H : Subgroup G) {X : Type*} [MulAction G X]
    (Z : Set X) : Prop where
  smul_eq : ∀ h ∈ H, h • Z = Z
  isHFinite : ∀ x y : X, RelativeEnds.IsHFinite H {g | g • x ∈ Z ∧ g • y ∉ Z}

end Published2.AlmostInvariant
