import Canon.TensorCat.RibbonStructure

/-!
# Pairings on the other side in a ribbon category

The evaluation `A^* ⊗ A ⟶ 𝟙` of a dual pairs `A^*`, on the left, with `A`. In a ribbon category the
braiding and the twist turn it into a pairing with `A` on the left, and so make the left duality a
two-sided one. The same recipe applies to every pairing of two objects.

## Main definition

* `Published3.pairingOtherSide r ω : A ⊗ B ⟶ 𝟙_ C`, for a pairing `ω : B ⊗ A ⟶ 𝟙_ C` and the ribbon
  structure `r` of the category.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory

/-- The pairing on the other side, `ω' : A ⊗ B ⟶ 𝟙`, of a pairing `ω : B ⊗ A ⟶ 𝟙` of two objects of
a ribbon category with twist `θ` and braiding `c`: the composite `ω' = ω ∘ c_{A,B} ∘ (θ_A ⊗ id_B)`
of the twist of `A`, the braiding `A ⊗ B ⟶ B ⊗ A` and `ω`. For the dual `B = A^*` and its
evaluation `ω = d_A` this is the evaluation `d'_A` of the duality on the other side.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: stated for an arbitrary pairing of two objects, of which the evaluation of a dual in the source is a case. -/
def pairingOtherSide {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (r : TensorCat.RibbonStructure C) {A B : C} (ω : B ⊗ A ⟶ 𝟙_ C) :
    A ⊗ B ⟶ 𝟙_ C :=
  r.twist.hom.app A ▷ B ≫ (β_ A B).hom ≫ ω

end Published3
