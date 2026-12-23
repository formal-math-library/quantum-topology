import Canon.Algebra.Group.Subgroup.Elementary
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Maps.Strict.Group

namespace OpenNormalSubgroup

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The *completion* `Ĝ = lim_N G ⧸ N` of a topological group `G`, the inverse limit of the
quotients by the open normal subgroups `N`, ordered by inclusion, with the maps `G ⧸ N → G ⧸ M` for
`N ≤ M`.
It is realised as the subgroup of compatible families of `Π N, G ⧸ N`, with the subspace topology of
the product of the (discrete) quotient topologies. When the open normal subgroups form a basis of
neighbourhoods of `1`, every basis `(G_i)` of normal subgroups is cofinal among them, so this is
Milne's `lim_i G/G_i`; without that hypothesis it is still defined, but is not the completion
(for connected `G` it is trivial).

See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose.
Catalogue: nt-con-completion-of-a-topological-group. -/
@[to_additive /-- The *completion* `Ĝ = lim_N G ⧸ N` of a topological additive group `G`, the
subgroup of compatible families of `Π N, G ⧸ N` over the open (normal) additive subgroups `N`.

See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose.
Catalogue: nt-con-completion-of-a-topological-group. -/]
def completion : Subgroup (Π N : OpenNormalSubgroup G, G ⧸ N.toSubgroup) where
  carrier := {x | ∀ ⦃N M : OpenNormalSubgroup G⦄ (h : N ≤ M),
    QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id G) h (x N) = x M}
  mul_mem' {x y} hx hy N M h := by simp only [Pi.mul_apply, map_mul, hx h, hy h]
  one_mem' N M h := by simp only [Pi.one_apply, map_one]
  inv_mem' {x} hx N M h := by simp only [Pi.inv_apply, map_inv, hx h]

/-- The canonical homomorphism `G → Ĝ`, sending `g` to the family of its classes `g N ∈ G ⧸ N`.

See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose.
Catalogue: nt-con-completion-of-a-topological-group. -/
@[to_additive /-- The canonical homomorphism `G → Ĝ` of a topological additive group, sending `g`
to the family of its classes `g + N ∈ G ⧸ N`.

See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose.
Catalogue: nt-con-completion-of-a-topological-group. -/]
def toCompletion : G →* completion G where
  toFun g := ⟨fun _ => QuotientGroup.mk g, fun _ _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

end OpenNormalSubgroup
