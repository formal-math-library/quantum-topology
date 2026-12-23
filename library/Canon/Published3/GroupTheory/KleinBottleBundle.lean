import Canon.Published3.GroupTheory.NonorientableSurfaceGroup

/-!
# The group of the twisted interval bundle over the Klein bottle

* `Published3.IsKleinBottleBundlePair P`: a group with a subgroup `P` that is isomorphic to the
  fundamental group of the twisted interval bundle over the Klein bottle with that of its boundary.
-/

namespace Published3

/-- The group `G` with the subgroup `P` is isomorphic to the fundamental group of the **twisted
interval bundle over the Klein bottle** with the subgroup of its boundary torus: an isomorphism from
`G` to the group `⟨x, y | x y x⁻¹ = y⁻¹⟩` of the Klein bottle carries `P` to the subgroup generated
by `x²` and `y`.

See more: clay-rolfsen-ordered-groups p.79 -/
def IsKleinBottleBundlePair {G : Type*} [Group G] (P : Subgroup G) : Prop :=
  ∃ e : G ≃* KleinBottleGroup, P.map e.toMonoidHom =
    Subgroup.closure {KleinBottleGroup.generator 0 ^ 2, KleinBottleGroup.generator 1}

end Published3
