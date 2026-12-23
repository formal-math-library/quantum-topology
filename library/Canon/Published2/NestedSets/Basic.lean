/-
Nested sets, and nested families of subsets of a set with a group action.
-/
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Nested sets

Two subsets `A` and `B` of a set have four corners: `A ∩ B`, `A \ B`, `B \ A` and the complement of
`A ∪ B`. The sets are nested when one of the corners is empty: then one of `A`, `Aᶜ` is contained in
one of `B`, `Bᶜ`. Families of pairwise nested sets are the input of Dunwoody's construction of a
tree.

## Main definitions

* `Published2.NestedSets.IsNested A B`: the sets `A` and `B` are nested.
* `Published2.NestedSets.translates G A`: the translates of `A` under the group `G`, and their
  complements.
* `Published2.NestedSets.IsNestedFamily G E`: the family `E` of subsets of a `G`-set is nested.
-/

open scoped Pointwise

namespace Published2.NestedSets

variable {X : Type*}

/-- Two subsets `A` and `B` of a set are **nested** if one of their four corners `A ∩ B`, `A \ B`,
`B \ A` and `(A ∪ B)ᶜ` is empty.

Original citation: Dunwoody, Accessibility and groups of cohomological dimension one.
See more: Lassonde, Splittings of Non-Finitely Generated Groups, arXiv:1105.5478, Definition 3.3 (after
Dunwoody, 1979); Diekert, Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297 -/
def IsNested (A B : Set X) : Prop :=
  A ∩ B = ∅ ∨ A \ B = ∅ ∨ B \ A = ∅ ∨ (A ∪ B)ᶜ = ∅

variable (G : Type*) [Group G] [MulAction G X]

/-- The family of all **translates** `g • A` of a subset `A` of a `G`-set, together with their
complements.

See more: standard textbooks -/
def translates (A : Set X) : Set (Set X) :=
  {B | ∃ g : G, B = g • A ∨ B = (g • A)ᶜ}

/-- A family `E` of subsets of a set `X` with an action of the group `G` is a **nested family** if
its members are not empty, it contains with a set also the complement and all translates, any two
members are nested, and only finitely many members lie between any two of them.

Original citation: Dunwoody, Accessibility and groups of cohomological dimension one.
See more: Lassonde, Splittings of Non-Finitely Generated Groups, arXiv:1105.5478, Theorem 3.5 and
Definition 3.3 (after Dunwoody, 1979)
Convention: the edges, in a standard treatment elements of an ordered set with an involution, are subsets of X, ordered by inclusion, with complements. -/
structure IsNestedFamily (E : Set (Set X)) : Prop where
  nonempty : ∀ A ∈ E, A.Nonempty
  compl_mem : ∀ A ∈ E, Aᶜ ∈ E
  smul_mem : ∀ (g : G), ∀ A ∈ E, g • A ∈ E
  isNested : ∀ A ∈ E, ∀ B ∈ E, IsNested A B
  finite_between : ∀ A ∈ E, ∀ B ∈ E, {C ∈ E | A ⊆ C ∧ C ⊆ B}.Finite

end Published2.NestedSets
