/-
Weiss covers of open sets, and bases of open sets for the Weiss topology.
-/
import Mathlib.Topology.Bases

/-!
# Weiss covers and Weiss bases

A cover of an open set by smaller open sets is a Weiss cover when not only every point but every
finite set of points lies in one of its members. The factorization algebras on a space are the
prefactorization algebras that are determined by their values on the members of Weiss covers, so
one looks for families of simple open sets that contain a Weiss cover of every open set. The finite
disjoint unions of discs of a manifold are such a family.

## Main definitions

* `Published2.WeissBasis.IsWeissCover 𝒱 U`: the sets of the family `𝒱` form a Weiss cover of `U`.
* `Published2.WeissBasis.IsWeissBasis 𝔅`: every open set of the space has a Weiss cover by sets of
  the family `𝔅`.
-/

open TopologicalSpace

namespace Published2.WeissBasis

variable {X : Type*} [TopologicalSpace X]

/-- The family `𝒱` is a **Weiss cover** of the set `U`: its members are open subsets of `U`, and
every finite set of points of `U` lies in a single member.

See more: costello-gwilliam-factorization-algebra p.8
Convention: the members are subsets of `U`; the finite set may be empty, so a Weiss cover has a member, also for `U = ∅`; the space need not be a manifold. -/
def IsWeissCover (𝒱 : Set (Set X)) (U : Set X) : Prop :=
  (∀ V ∈ 𝒱, IsOpen V ∧ V ⊆ U) ∧ ∀ S : Set X, S.Finite → S ⊆ U → ∃ V ∈ 𝒱, S ⊆ V

/-- The family `𝔅` of subsets of the space is a **basis for the Weiss topology**: the members of `𝔅`
inside any open set `U` form a Weiss cover of `U`.

See more: ayala-francis-primer p.9
See more: ayala-francis-primer p.10
Convention: a basis is a family whose members inside each open set cover it; the basis and the open sets are those of one space, where the source speaks of all smooth manifolds and their open embeddings. -/
def IsWeissBasis (𝔅 : Set (Set X)) : Prop :=
  ∀ U : Set X, IsOpen U → IsWeissCover {V ∈ 𝔅 | V ⊆ U} U

end Published2.WeissBasis
