/-
Decorations of a homomorphism between groups.
-/
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Decorations of a representation

Let `M` be a manifold with boundary and `L` the space made from its universal cover by collapsing
every boundary component to a point. A representation of `π₁(M)` in a group `G` is decorated by an
equivariant choice of cosets of a subgroup of `G` at the vertices of a triangulation of `L`.

## Main definition

* `Published3.Decoration ρ H V`: the decorations of `ρ` by cosets of `H` at the elements of `V`.
-/

namespace Published3

/-- A **decoration** of the homomorphism `ρ : π → G` by left cosets of the subgroup `H` of `G`: a
`ρ`-equivariant assignment `d` of a coset to every element of the set `V`, on which `π` acts, so
that `d (α e) = ρ α • d e`.

See more: gtz-complex-volume-sl p.16
Convention: `V` is any set on which `π` acts, on the cited page the vertices of a triangulation; `ρ` is any homomorphism, and that it sends stabilisers into conjugates of `H`, as the representations of that page do, follows from the existence of a decoration. -/
abbrev Decoration {π G : Type*} [Group π] [Group G] (ρ : π →* G) (H : Subgroup G) (V : Type*)
    [MulAction π V] : Type _ :=
  V →ₑ[ρ] G ⧸ H

end Published3
