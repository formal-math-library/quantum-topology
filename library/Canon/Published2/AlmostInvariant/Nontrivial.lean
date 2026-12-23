import Canon.Published2.AlmostInvariant

/-!
# Nontrivial almost invariant sets

Subsets of a group that lie in finitely many right cosets of `H` are `H`-almost invariant, once they
are `H`-invariant, and so are their complements. They do not cut the group. The other almost
invariant sets are the nontrivial ones; they exist exactly if the pair of the group and `H` has more
than one end.

## Main definition

* `Published2.AlmostInvariant.IsNontrivial H Z`: the `H`-almost invariant set `Z` is nontrivial.
-/

namespace Published2.AlmostInvariant

/-- A subset `Z` of a set on which the group `G` acts is a **nontrivial `H`-almost invariant** set
if it is `H`-almost invariant and neither `Z` nor its complement is `H`-finite: for a point `x`,
neither the elements `g` of `G` with `g x` in `Z` nor those with `g x` outside `Z` form an
`H`-finite set.

See more: standard notion (Scott and Swarup, Regular Neighbourhoods and Canonical Decompositions for Groups,
arXiv:math/0110210, Section 2, Definition 2.3 (after Dunwoody and Swenson, 2000))
Convention: a subset of any `G`-set, where the choice of the point `x` does not matter. -/
structure IsNontrivial {G : Type*} [Group G] (H : Subgroup G) {X : Type*} [MulAction G X]
    (Z : Set X) : Prop extends IsAlmostInvariant H Z where
  exists_not_isHFinite : ∃ x : X, ¬ RelativeEnds.IsHFinite H {g : G | g • x ∈ Z} ∧
    ¬ RelativeEnds.IsHFinite H {g : G | g • x ∉ Z}

end Published2.AlmostInvariant
