/-
The partial traces `id ⊗ Tr₊` and `Tr₋ ⊗ id` of an endomorphism of a tensor product.
-/
import Canon.TensorCat.PivotalStructure

/-!
# Partial traces for an isomorphism from the identity to the double dual

Let `C` be a monoidal category with duals and let `ψ` be a natural isomorphism from the identity
functor to the double dual functor, not required to be monoidal. An endomorphism `f` of a tensor
product `X ⊗ Y` has two partial traces, in which one factor is closed into a loop with the help
of `ψ` and the other factor is kept.

* `TensorCat.partialTracePlus ψ f`: the endomorphism `(id_X ⊗ Tr₊)(f)` of `X`; the factor `Y`
  is closed on the right, through `Y ⊗ Y*`, with the component `ψ_Y`.
* `TensorCat.partialTraceMinus ψ f`: the endomorphism `(Tr₋ ⊗ id_Y)(f)` of `Y`; the factor `X`
  is closed on the left, through `X* ⊗ X`, with the inverse of the component `ψ_X`.

Duals are Mathlib's right duals `Zᘁ`, with evaluation `Zᘁ ⊗ Z ⟶ 𝟙` and coevaluation
`𝟙 ⟶ Z ⊗ Zᘁ`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The partial trace `(id_X ⊗ Tr₊)(f)` of an endomorphism `f` of `X ⊗ Y`, an endomorphism of
`X`: the composite `X ⟶ X ⊗ Y ⊗ Y* ⟶ X ⊗ Y ⊗ Y* ⟶ X ⊗ Y** ⊗ Y* ⟶ X` of the coevaluation of
`Y`, the morphism `f` on the first two factors, the component `ψ_Y` on the middle factor, and
the evaluation of `Y*`.

Convention: the source's chosen left duals are Mathlib's right duals `Zᘁ`; the unit and associativity isomorphisms that the source suppresses are written out, and `ψ` is any natural isomorphism from the identity functor to the double dual functor.

See more: dgno-braided-fusion-i p.9
See more: dgno-braided-fusion-i p.9 -/
def partialTracePlus (ψ : 𝟭 C ≅ doubleDualFunctor C) {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ η_ Y (Yᘁ : C) ≫ (α_ X Y (Yᘁ : C)).inv ≫ f ▷ (Yᘁ : C) ≫
    (α_ X Y (Yᘁ : C)).hom ≫ X ◁ ψ.hom.app Y ▷ (Yᘁ : C) ≫
    X ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (ρ_ X).hom

/-- The partial trace `(Tr₋ ⊗ id_Y)(f)` of an endomorphism `f` of `X ⊗ Y`, an endomorphism of
`Y`: the composite `Y ⟶ X* ⊗ X** ⊗ Y ⟶ X* ⊗ X ⊗ Y ⟶ X* ⊗ X ⊗ Y ⟶ Y` of the coevaluation of
`X*`, the inverse `ψ_X⁻¹` of the component of `ψ` on the middle factor, the morphism `f` on the
last two factors, and the evaluation of `X`.

Convention: the source's chosen left duals are Mathlib's right duals `Zᘁ`; the unit and associativity isomorphisms that the source suppresses are written out, and `ψ` is any natural isomorphism from the identity functor to the double dual functor.

See more: dgno-braided-fusion-i p.9
See more: dgno-braided-fusion-i p.9 -/
def partialTraceMinus (ψ : 𝟭 C ≅ doubleDualFunctor C) {X Y : C} (f : X ⊗ Y ⟶ X ⊗ Y) : Y ⟶ Y :=
  (λ_ Y).inv ≫ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ Y ≫ (α_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) Y).hom ≫
    (Xᘁ : C) ◁ ψ.inv.app X ▷ Y ≫ (Xᘁ : C) ◁ f ≫ (α_ (Xᘁ : C) X Y).inv ≫
    ε_ X (Xᘁ : C) ▷ Y ≫ (λ_ Y).hom

end TensorCat
