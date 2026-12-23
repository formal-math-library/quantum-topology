/-
Colimits of diagrams of categories.
-/
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.Localization.Construction

/-!
# Pseudocolimits of categories

The categories of a diagram are put side by side in its total category, in which the object `x` over
`s` has a morphism to its image under the functor of each `f : s ⟶ t`.  These are the cocartesian
morphisms; the colimit of the diagram is the total category with inverses of them added.

## Main definitions

* `Published2.cocartesian p`: the cocartesian morphisms of a category over a base.
* `Published2.PseudoColimit F`: the colimit of a diagram `F` of categories.
-/

universe v₁ v₂ u₁ u₂

namespace Published2

open CategoryTheory Bicategory

/-- The *cocartesian morphisms* of a category `𝒳` over a base `𝒮`: the morphisms `φ : x ⟶ y` over
`f` through which every morphism from `x` over a composite `f ≫ g` factors, by one morphism over
`g`.

See more: standard textbooks -/
def cocartesian {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮) :
    MorphismProperty 𝒳 :=
  fun _ _ φ => p.IsStronglyCocartesian (p.map φ) φ

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮]

/-- The **pseudocolimit** of a diagram `F` of categories: the localization of its total category,
with the pairs of an object `s` of the base and an object of `F s` as its objects, at the
cocartesian morphisms.

See more: lurie-htt p.237
See more: standard textbooks -/
def PseudoColimit (F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{v₂, u₂}) : Type (max u₁ u₂) :=
  (cocartesian (Pseudofunctor.Grothendieck.forget F)).Localization

instance (F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{v₂, u₂}) : Category (PseudoColimit F) :=
  inferInstanceAs (Category (cocartesian (Pseudofunctor.Grothendieck.forget F)).Localization)

end Published2
