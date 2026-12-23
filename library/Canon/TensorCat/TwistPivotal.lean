import Canon.TensorCat.Ribbon
import Canon.Lemmas.TensorCat.DrinfeldMorphism
import Canon.Lemmas.TensorCat.TwistedPairing

/-!
# The pivotal structure of a twist

In a braided monoidal category with duals, every natural isomorphism `ψ_X : X ≅ X^**` has the
form `ψ_X = u_X ∘ θ_X` for an automorphism `θ` of the identity functor, where `u` is the
Drinfeld morphism, and `ψ` is a pivotal structure exactly when `θ` is a twist.
`TensorCat.twistPivotal θ h` is the pivotal structure of a twist `θ`. It is a definition, not
an instance: a braided category has many twists. For a ribbon structure it is spherical, and
its traces are the traces `TensorCat.ribbonTrace θ`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The Drinfeld morphism `u_X : X ⟶ X^**` as an isomorphism. Its inverse is the composite
`X^** ⟶ X^** ⊗ X^* ⊗ X ⟶ X` of the coevaluation of `X` followed by the inverse braiding
`X ⊗ X^* ⟶ X^* ⊗ X`, on the right of `X^**`, and the evaluation of `X^*` on the first two
factors. -/
def drinfeldIso (X : C) : X ≅ ((Xᘁ : C)ᘁ : C) where
  hom := drinfeldMorphism X
  inv := (ρ_ ((Xᘁ : C)ᘁ : C)).inv ≫ ((Xᘁ : C)ᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫
    (α_ ((Xᘁ : C)ᘁ : C) (Xᘁ : C) X).inv ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ X ≫ (λ_ X).hom
  hom_inv_id := drinfeldMorphism_hom_inv_id X
  inv_hom_id := drinfeldMorphism_inv_hom_id X

/-- The pivotal structure `ψ = u ∘ θ` of a twist `θ` on a braided monoidal category with
duals: the pivotal isomorphism of `X` is `θ_X : X ≅ X` followed by the Drinfeld morphism
`u_X : X ≅ X^**`.

See more: egno-tensor-categories p.234
See more: egno-tensor-categories p.235
Convention: duals are Mathlib's right duals (EGNO's left duals), and the structure is defined for twists only, the balancing axiom being what makes `u ∘ θ` compatible with the tensor product; a ribbon structure `θ` is in particular a twist. -/
@[instance_reducible]
def twistPivotal (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) : PivotalCategoryB C where
  pivotalIso X := θ.app X ≪≫ drinfeldIso X
  pivotalIso_naturality f := by
    simpa [drinfeldIso] using twist_comp_drinfeldMorphism_naturality θ f
  pivotalIso_tensor X Y := by
    simpa [drinfeldIso] using twist_comp_drinfeldMorphism_tensor h X Y

end TensorCat
