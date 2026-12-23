import Canon.TensorCat.RibbonStructure

/-!
# The canonical pivotal structure of a ribbon category

In a braided monoidal category with duals, a Reidemeister-I loop `u_X : X ⟶ X^**` is formed
from the coevaluation of `X^*`, the inverse braiding and the evaluation of `X`. For a ribbon
structure `θ` the morphisms `a_X = u_X ∘ θ_X⁻¹` are the pivotal isomorphisms of a spherical
pivotal structure. The dual of `X` is Mathlib's right dual `Xᘁ`, with coevaluation
`η_ X Xᘁ : 𝟙_ C ⟶ X ⊗ Xᘁ` and evaluation `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C`.

## Main definitions

* `TensorCat.canonicalPivotal r X`: the morphism `a_X : X ⟶ X^**` of the ribbon structure `r`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The canonical pivotal structure `a_X = u_X ∘ θ_X⁻¹ : X ⟶ X^**` of a ribbon category, at
the object `X`: the inverse of the twist `θ_X`, followed by the Reidemeister-I loop `u_X`, the
composite `X ⟶ X ⊗ X^* ⊗ X^** ⟶ X^* ⊗ X ⊗ X^** ⟶ X^**` of the coevaluation of `X^*` on the
right of `X`, the inverse braiding `c_{X^*,X}⁻¹` on the first two factors, and the evaluation
of `X` on the first two factors.

Convention: the dual `X^*` is Mathlib's right dual `Xᘁ`, with its chosen evaluation and coevaluation.

See more: bdsv-modular-categories-bordism p.31 -/
def canonicalPivotal {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (r : RibbonStructure C) (X : C) : X ⟶ ((Xᘁ : C)ᘁ : C) :=
  r.twist.inv.app X ≫ (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
    (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫ (β_ (Xᘁ : C) X).inv ▷ ((Xᘁ : C)ᘁ : C) ≫
    ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom

end TensorCat
