import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Groups whose two-generator subgroups are free abelian or free

## Main definitions

* `Published2.HasFreePairs G`: two elements of the group `G` generate a free abelian group or a free
  group.
-/

namespace Published2

/-- Every subgroup of the group `G` with two generators is a free abelian group or a free group.
This is so for the subgroups of right-angled Artin groups.

See more: afw-3-manifold-groups p.76
Original citation: Jaco, Shalen, Seifert fibered spaces in 3-manifolds.
See more: Aschenbrenner, Friedl, Wilton, 3-manifold groups, arXiv:1205.0202, Section 6, (I.4); Section
7, (L.2). -/
def HasFreePairs (G : Type*) [Group G] : Prop :=
  ∀ a b : G, IsFreeGroup (Subgroup.closure {a, b}) ∨
    ∃ X : Type, Nonempty (Subgroup.closure {a, b} ≃* Multiplicative (FreeAbelianGroup X))

end Published2
