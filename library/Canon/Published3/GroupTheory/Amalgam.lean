/-
Nontrivial amalgamated free products.
-/
import Canon.GroupTheory.Splitting

/-!
# Nontrivial amalgams

A group `G` is an amalgam over its subgroup `C` when it is the free product of two of its
subgroups amalgamated along their intersection `C`, and both subgroups are larger than `C`.  The
description is taken inside `G`: every group with an isomorphism to an amalgamated product
`A *_C B`, with both inclusions of `C` injective and not surjective, is of this form.

## Main definition

* `Published3.IsAmalgamOver C`: the group is a nontrivial amalgam over its subgroup `C`.
-/

namespace Published3

/-- The group `G` is a **nontrivial amalgam over** its subgroup `C`, `G = A *_C B` with
`A ≠ C ≠ B`: there are two subgroups `A = K true` and `B = K false` of `G` with intersection `C`,
both different from `C`, such that `G` is their free product amalgamated along `C`.  That is, the
canonical homomorphism `Group.amalgamHom K` from Mathlib's amalgamated product of the two
subgroups to `G`, which is the inclusion on each of them, is bijective.

Original citation: Serre, Trees.
See more: Bays, Geometrische Gruppentheorie I, Definition 5.16, Definition 8.3; Druţu and Kapovich,
Geometric Group Theory, 7.5.1; Löh, Group Cohomology & Bounded Cohomology, Definition 1.3.15. -/
def IsAmalgamOver {G : Type*} [Group G] (C : Subgroup G) : Prop :=
  ∃ K : Bool → Subgroup G, (∀ i, K i ≠ C) ∧ ⨅ i, K i = C ∧
    Function.Bijective (Group.amalgamHom K)

end Published3
