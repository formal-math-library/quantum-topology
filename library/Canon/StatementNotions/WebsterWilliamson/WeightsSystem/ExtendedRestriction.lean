import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Restriction of sheaves to an object of a site, extended by zero

The restriction of a sheaf of modules to an object `X` of a site can be extended by zero to a sheaf
on the site. The maps from the extension to a sheaf are the maps between the restrictions to `X`.

## Main definitions

* `WebsterWilliamson.extendedRestriction J R X`: the restriction of sheaves to an object `X`,
  extended by zero.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  (R : Type) [CommRing R]

/-- The restriction of sheaves to an object `X` of a site, extended by zero: the tensor product with
the sheaf of the linear combinations of the maps to `X`. The maps from it to a sheaf are the maps
between the restrictions to `X`. -/
def extendedRestriction : C ⥤ Sheaf J (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R) :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R) ⋙
    curriedTensor (Cᵒᵖ ⥤ ModuleCat.{0} R) ⋙
      (Functor.whiskeringLeft _ _ _).obj (sheafToPresheaf J _) ⋙
        (Functor.whiskeringRight _ _ _).obj (presheafToSheaf J _)

instance (X : C) : ((extendedRestriction J R).obj X).Additive where
  map_add {_ _ f g} := by
    refine (congrArg (presheafToSheaf J _).map (?_ : _ = (yoneda.obj X ⋙ ModuleCat.free R) ◁ f.hom +
      (yoneda.obj X ⋙ ModuleCat.free R) ◁ g.hom)).trans (Functor.map_add _)
    ext Y : 2
    exact MonoidalPreadditive.whiskerLeft_add _ _

end WebsterWilliamson
