import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Pseudogroups of homeomorphisms between open subsets

A pseudogroup on a topological space `X` is a collection of homeomorphisms between open subsets
of `X` that is closed under restriction to smaller open sets, under composition and under
inversion, and to which a homeomorphism belongs as soon as it does so locally. Pseudogroups are
the collections of gluing maps that are allowed when a manifold of some kind is assembled from
pieces of a model space: the local diffeomorphisms of a Euclidean space, its local
piecewise-linear homeomorphisms, or the restrictions of the elements of a group that acts on the
model space.

## Main definitions

* `Topology.Pseudogroup X`: a pseudogroup on the topological space `X`.

A homeomorphism `g : U → V` between open subsets of `X` is an `OpenPartialHomeomorph X X` with
source `U` and target `V`; the restriction of `g` to an open set `W` is `g.restr W`, the
composite `g₁ ∘ g₂` is `g₂.trans g₁`, and the inverse of `g` is `g.symm`.
-/

namespace Topology

/-- A pseudogroup on the topological space `X`: a collection `members` of homeomorphisms between
open subsets of `X` such that

* the restriction of a member to an open subset of its domain is a member;
* the composite `g₁ ∘ g₂` of two members, defined at the points of the domain of `g₂` that `g₂`
  sends into the domain of `g₁`, is a member;
* the inverse of a member is a member;
* a homeomorphism `g` between open subsets of `X` is a member as soon as its domain is the union
  of a family of open sets to each of which the restriction of `g` is a member.

See more: thurston-gt3m-notes p.37
See more: thurston-gt3m-notes p.37
Convention: a homeomorphism from an open subset `U` of `X` onto an open subset `V` is recorded as an open partial homeomorphism of `X` with source `U` and target `V`, whose values outside `U` carry no information; accordingly membership depends only on the source and on the values there (field `eqOnSource`). The composite in the second axiom is the partial one, and the family in the fourth is a set of open sets, which may be empty. -/
structure Pseudogroup (X : Type*) [TopologicalSpace X] where
  /-- The homeomorphisms between open subsets of `X` that belong to the pseudogroup. -/
  members : Set (OpenPartialHomeomorph X X)
  /-- The restriction of a member to an open subset of its domain is a member. -/
  restr : ∀ g ∈ members, ∀ W : Set X, IsOpen W → W ⊆ g.source → g.restr W ∈ members
  /-- The composite `g₁ ∘ g₂` of two members is a member. -/
  comp : ∀ g₁ ∈ members, ∀ g₂ ∈ members, g₂.trans g₁ ∈ members
  /-- The inverse of a member is a member. -/
  symm : ∀ g ∈ members, g.symm ∈ members
  /-- A homeomorphism between open subsets whose domain is the union of open sets, to each of
  which its restriction is a member, is a member. -/
  locality : ∀ (g : OpenPartialHomeomorph X X) (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) →
    g.source = ⋃₀ 𝒰 → (∀ U ∈ 𝒰, g.restr U ∈ members) → g ∈ members
  /-- Membership depends only on the domain and on the values there. -/
  eqOnSource : ∀ g ∈ members, ∀ g' : OpenPartialHomeomorph X X, g' ≈ g → g' ∈ members

namespace Pseudogroup

variable {X : Type*} [TopologicalSpace X]

instance : Membership (OpenPartialHomeomorph X X) (Pseudogroup X) :=
  ⟨fun G g => g ∈ G.members⟩

end Pseudogroup

end Topology
