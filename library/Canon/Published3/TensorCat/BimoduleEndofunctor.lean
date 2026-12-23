/-
The object of the Drinfeld centre given by a bimodule endofunctor of a monoidal category.
-/
import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Bimodule endofunctors of a monoidal category and its Drinfeld centre

A monoidal category `C` acts on itself from both sides.  A `C`-bimodule endofunctor `F` of `C`
is determined by the object `F 𝟙`, and the two ways in which `F` commutes with the actions make
`F 𝟙` an object of the Drinfeld centre.

* `Published3.DrinfeldCenter.ofBimoduleEndofunctor F h`: the object `F 𝟙` with its half-braiding
  `F 𝟙 ⊗ U ≅ F (𝟙 ⊗ U) ≅ F U ≅ F (U ⊗ 𝟙) ≅ U ⊗ F 𝟙`.
-/

namespace Published3.DrinfeldCenter

open CategoryTheory MonoidalCategory TensorCat
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Lineators

variable (F : C ⥤ C)

/-- The isomorphism `F U ≅ F 𝟙 ⊗ U` by which `F` commutes with the right action at `𝟙`. -/
private def rightIso [F.RightLinear C] (U : C) : F.obj U ≅ F.obj (𝟙_ C) ⊗ U :=
  F.mapIso (λ_ U).symm ≪≫ (Functor.RightLinear.μᵣIso F (𝟙_ C) U).symm

/-- The isomorphism `F U ≅ U ⊗ F 𝟙` by which `F` commutes with the left action at `𝟙`. -/
private def leftIso [F.LeftLinear C] (U : C) : F.obj U ≅ U ⊗ F.obj (𝟙_ C) :=
  F.mapIso (ρ_ U).symm ≪≫ (Functor.LeftLinear.μₗIso F U (𝟙_ C)).symm

private theorem rightIso_naturality [F.RightLinear C] {U V : C} (f : U ⟶ V) :
    F.map f ≫ (rightIso F V).hom = (rightIso F U).hom ≫ F.obj (𝟙_ C) ◁ f := by
  change F.map f ≫ F.map (λ_ V).inv ≫ δᵣ F (𝟙_ C) V =
    (F.map (λ_ U).inv ≫ δᵣ F (𝟙_ C) U) ≫ F.obj (𝟙_ C) ◁ f
  rw [← Functor.map_comp_assoc, leftUnitor_inv_naturality, Functor.map_comp_assoc,
    Category.assoc]
  exact congrArg (F.map (λ_ U).inv ≫ ·) (δᵣ_naturality_right F (𝟙_ C) f)

private theorem leftIso_naturality [F.LeftLinear C] {U V : C} (f : U ⟶ V) :
    F.map f ≫ (leftIso F V).hom = (leftIso F U).hom ≫ f ▷ F.obj (𝟙_ C) := by
  change F.map f ≫ F.map (ρ_ V).inv ≫ δₗ F V (𝟙_ C) =
    (F.map (ρ_ U).inv ≫ δₗ F U (𝟙_ C)) ≫ f ▷ F.obj (𝟙_ C)
  rw [← Functor.map_comp_assoc, rightUnitor_inv_naturality, Functor.map_comp_assoc,
    Category.assoc]
  exact congrArg (F.map (ρ_ U).inv ≫ ·) (δₗ_naturality_left F f (𝟙_ C))

private theorem rightIso_tensor [F.RightLinear C] (U V : C) :
    (rightIso F (U ⊗ V)).hom ≫ (α_ _ _ _).inv = δᵣ F U V ≫ (rightIso F U).hom ▷ V := by
  have h := δᵣ_associativity F (𝟙_ C) U V
  have h' := δᵣ_naturality_left F (λ_ U).inv V
  change δᵣ F (𝟙_ C) (U ⊗ V) ≫ (α_ _ _ _).inv =
    F.map (α_ (𝟙_ C) U V).inv ≫ δᵣ F (𝟙_ C ⊗ U) V ≫ δᵣ F (𝟙_ C) U ▷ V at h
  change F.map ((λ_ U).inv ▷ V) ≫ δᵣ F (𝟙_ C ⊗ U) V = δᵣ F U V ≫ F.map (λ_ U).inv ▷ V at h'
  change (F.map (λ_ (U ⊗ V)).inv ≫ δᵣ F (𝟙_ C) (U ⊗ V)) ≫ (α_ _ _ _).inv =
    δᵣ F U V ≫ (F.map (λ_ U).inv ≫ δᵣ F (𝟙_ C) U) ▷ V
  rw [Category.assoc, h, ← Functor.map_comp_assoc,
    show (λ_ (U ⊗ V)).inv ≫ (α_ (𝟙_ C) U V).inv = (λ_ U).inv ▷ V by monoidal, reassoc_of% h',
    comp_whiskerRight]

private theorem leftIso_tensor [F.LeftLinear C] (U V : C) :
    (leftIso F (U ⊗ V)).hom ≫ (α_ _ _ _).hom = δₗ F U V ≫ U ◁ (leftIso F V).hom := by
  have h := δₗ_associativity F U V (𝟙_ C)
  have h' := δₗ_naturality_right F U (ρ_ V).inv
  change δₗ F (U ⊗ V) (𝟙_ C) ≫ (α_ _ _ _).hom =
    F.map (α_ U V (𝟙_ C)).hom ≫ δₗ F U (V ⊗ 𝟙_ C) ≫ U ◁ δₗ F V (𝟙_ C) at h
  change F.map (U ◁ (ρ_ V).inv) ≫ δₗ F U (V ⊗ 𝟙_ C) = δₗ F U V ≫ U ◁ F.map (ρ_ V).inv at h'
  change (F.map (ρ_ (U ⊗ V)).inv ≫ δₗ F (U ⊗ V) (𝟙_ C)) ≫ (α_ _ _ _).hom =
    δₗ F U V ≫ U ◁ (F.map (ρ_ V).inv ≫ δₗ F V (𝟙_ C))
  rw [Category.assoc, h, ← Functor.map_comp_assoc,
    show (ρ_ (U ⊗ V)).inv ≫ (α_ U V (𝟙_ C)).hom = U ◁ (ρ_ V).inv by monoidal, reassoc_of% h',
    MonoidalCategory.whiskerLeft_comp]

private theorem leftIso_comp_middle [F.LeftLinear C] [F.RightLinear C]
    (middle : ∀ U V W : C, F.map (α_ U V W).hom ≫ δₗ F U (V ⊗ W) ≫ U ◁ δᵣ F V W =
      δᵣ F (U ⊗ V) W ≫ δₗ F U V ▷ W ≫ (α_ U (F.obj V) W).hom) (U V : C) :
    δᵣ F U V ≫ (leftIso F U).hom ▷ V ≫ (α_ _ _ _).hom =
      δₗ F U V ≫ U ◁ (rightIso F V).hom := by
  have h := middle U (𝟙_ C) V
  have h₁ := δᵣ_naturality_left F (ρ_ U).inv V
  have h₂ := δₗ_naturality_right F U (λ_ V).inv
  change F.map ((ρ_ U).inv ▷ V) ≫ δᵣ F (U ⊗ 𝟙_ C) V = δᵣ F U V ≫ F.map (ρ_ U).inv ▷ V at h₁
  change F.map (U ◁ (λ_ V).inv) ≫ δₗ F U (𝟙_ C ⊗ V) = δₗ F U V ≫ U ◁ F.map (λ_ V).inv at h₂
  change δᵣ F U V ≫ (F.map (ρ_ U).inv ≫ δₗ F U (𝟙_ C)) ▷ V ≫ (α_ _ _ _).hom =
    δₗ F U V ≫ U ◁ (F.map (λ_ V).inv ≫ δᵣ F (𝟙_ C) V)
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← reassoc_of% h₁,
    ← h, ← reassoc_of% h₂, ← Functor.map_comp_assoc,
    show (ρ_ U).inv ▷ V ≫ (α_ U (𝟙_ C) V).hom = U ◁ (λ_ V).inv by monoidal]

end Lineators

/-- The object of the Drinfeld centre of a monoidal category `C` given by a `C`-bimodule
endofunctor `F` of `C`, that is, a functor with natural isomorphisms `F (U ⊗ V) ≅ U ⊗ F V` and
`F (V ⊗ W) ≅ F V ⊗ W` that satisfy the laws of a left and of a right module functor
(`F.LeftLinear C` and `F.RightLinear C`) and are compatible with each other (`middle`): the
object `F 𝟙` with the half-braiding
`F 𝟙 ⊗ U ≅ F (𝟙 ⊗ U) ≅ F U ≅ F (U ⊗ 𝟙) ≅ U ⊗ F 𝟙`.

Convention: half-braidings go from F 𝟙 ⊗ U to U ⊗ F 𝟙, as in the library's Drinfeld centre; those of Etingof, Gelaki, Nikshych and Ostrik are the inverses.
See more: egno-tensor-categories p.180 -/
def ofBimoduleEndofunctor (F : C ⥤ C) [F.LeftLinear C] [F.RightLinear C]
    (middle : ∀ U V W : C, F.map (α_ U V W).hom ≫ δₗ F U (V ⊗ W) ≫ U ◁ δᵣ F V W =
      δᵣ F (U ⊗ V) W ≫ δₗ F U V ▷ W ≫ (α_ U (F.obj V) W).hom) :
    DrinfeldCenter C :=
  DrinfeldCenter.mk (F.obj (𝟙_ C))
    { β := fun U => (rightIso F U).symm ≪≫ leftIso F U
      monoidal := fun U V => by
        change (rightIso F (U ⊗ V)).inv ≫ (leftIso F (U ⊗ V)).hom =
          (α_ _ _ _).inv ≫ ((rightIso F U).inv ≫ (leftIso F U).hom) ▷ V ≫ (α_ _ _ _).hom ≫
            U ◁ ((rightIso F V).inv ≫ (leftIso F V).hom) ≫ (α_ _ _ _).inv
        rw [Iso.inv_comp_eq, ← Category.assoc _ (α_ _ _ _).inv, rightIso_tensor,
          comp_whiskerRight, Category.assoc, Category.assoc, hom_inv_whiskerRight_assoc,
          reassoc_of% leftIso_comp_middle F middle, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, whiskerLeft_hom_inv_assoc, ← Category.assoc, ← leftIso_tensor,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      naturality := fun {U V} f => by
        change F.obj (𝟙_ C) ◁ f ≫ (rightIso F V).inv ≫ (leftIso F V).hom =
          ((rightIso F U).inv ≫ (leftIso F U).hom) ≫ f ▷ F.obj (𝟙_ C)
        rw [← cancel_epi (rightIso F U).hom, ← Category.assoc _ (F.obj (𝟙_ C) ◁ f),
          ← rightIso_naturality, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
          Iso.hom_inv_id_assoc, leftIso_naturality] }

end Published3.DrinfeldCenter
