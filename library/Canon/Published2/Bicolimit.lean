/-
Bicolimits of diagrams in a bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Bicolimits

A cocone from a diagram `F : J ⥤ᵖ B` in a bicategory to an object `D` is a pseudonatural
transformation from `F` to the constant diagram at `D`.  It is a bicolimit when every cocone factors
through it up to an isomorphism, and the 2-morphisms between two factorizations are the
modifications between the cocones.

## Main definitions

* `Published2.Bicolimit.constant J D`: the constant diagram at the object `D`.
* `Published2.Bicolimit.constantMap J D E`: the maps between constant diagrams.
* `Published2.Bicolimit.IsBicolimit σ`: the cocone `σ` is a bicolimit.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Published2.Bicolimit

variable (J : Type u₁) [Bicategory.{w₁, v₁} J] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The *constant diagram* of shape `J` at the object `D` of a bicategory: all objects go to `D`,
all 1-morphisms to the identity of `D` and all 2-morphisms to the identity.

See more: cooke-excision-skein-categories p.25 -/
def constant (D : B) : J ⥤ᵖ B where
  obj _ := D
  map _ := 𝟙 D
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm

/-- The functor that sends a 1-morphism from `D` to `E` to the pseudonatural transformation between
the constant diagrams all of whose components are this 1-morphism, and a 2-morphism to the
modification all of whose components are this 2-morphism.

See more: cooke-excision-skein-categories p.25 -/
def constantMap (D E : B) : (D ⟶ E) ⥤ (constant J D ⟶ constant J E) where
  obj f :=
    { app _ := f
      naturality _ := λ_ f ≪≫ (ρ_ f).symm
      naturality_naturality _ := by
        change 𝟙 (𝟙 D) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv = ((λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ 𝟙 (𝟙 E)
        simp
      naturality_id _ := by
        change ((λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ 𝟙 (𝟙 E) = 𝟙 (𝟙 D) ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv
        simp
      naturality_comp _ _ := by
        change ((λ_ f).hom ≫ (ρ_ f).inv) ≫ f ◁ (λ_ (𝟙 E)).inv =
          (λ_ (𝟙 D)).inv ▷ f ≫ (α_ _ _ _).hom ≫ 𝟙 D ◁ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (α_ _ _ _).inv ≫
            ((λ_ f).hom ≫ (ρ_ f).inv) ▷ 𝟙 E ≫ (α_ _ _ _).hom
        bicategory }
  map {f g} η :=
    { as :=
        { app _ := η
          naturality _ := by
            change 𝟙 D ◁ η ≫ (λ_ g).hom ≫ (ρ_ g).inv = ((λ_ f).hom ≫ (ρ_ f).inv) ≫ η ▷ 𝟙 E
            simp } }

variable {J}

/-- The cocone `σ` from the diagram `F` to the object `D` is a **bicolimit** of `F`: for every
object `E` composition with `σ` is an equivalence from the category of 1-morphisms from `D` to `E`
to that of cocones from `F` to `E`.  So each cocone is isomorphic to the composite of `σ` with a
1-morphism, and each modification between two such composites comes from exactly one 2-morphism.

See more: cooke-excision-skein-categories p.25
See more: standard notion (Street, Fibrations in bicategories)
Convention: diagrams are pseudofunctors, cocones pseudonatural transformations. -/
def IsBicolimit {F : J ⥤ᵖ B} {D : B} (σ : F ⟶ constant J D) : Prop :=
  ∀ E, (constantMap J D E ⋙ precomp (constant J E) σ).IsEquivalence

end Published2.Bicolimit
