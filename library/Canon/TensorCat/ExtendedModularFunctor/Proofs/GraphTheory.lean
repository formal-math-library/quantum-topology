/-
The field theory on decorated cobordisms of a small semisimple ribbon category.
-/
import Canon.DGGPR.UniversalConstruction
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.Universal.Category
import Canon.TensorCat.Modular
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Field theories of decorated cobordisms with a given closed value

The functor of the universal construction, kept as a symmetric monoidal functor on the category
of admissible decorated cobordisms together with its values on closed cobordisms.

## Main definitions

* `BordismPresentation.ModularFunctor.GraphTheory C`: such a functor to finite-dimensional
  complex vector spaces.
-/

open CategoryTheory MonoidalCategory DGGPR
open scoped TensorProduct

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- A symmetric monoidal functor on admissible decorated cobordisms coloured by `C` whose vectors
of fillings span and are separated by the cobordisms to the empty surface, with the number it
gives to each closed one. -/
structure GraphTheory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] where
  /-- The functor. -/
  functor : Cob (cobordismLaws C) ⥤ FGModuleCat.{0} ℂ
  /-- Disjoint union goes to the tensor product. -/
  monoidal : functor.CoreMonoidal
  /-- The symmetry goes to the symmetry. -/
  braided : ∀ X Y : Cob (cobordismLaws C),
    (monoidal.μIso X Y).hom ≫ functor.map (β_ X Y).hom =
      (β_ (functor.obj X) (functor.obj Y)).hom ≫ (monoidal.μIso Y X).hom
  /-- The number of a closed cobordism. -/
  value : (𝟙_ (Cob (cobordismLaws C)) ⟶ 𝟙_ (Cob (cobordismLaws C))) → ℂ
  /-- The functor has these values. -/
  map_closed : ∀ f, monoidal.εIso.hom ≫ functor.map f ≫ monoidal.εIso.inv =
    value f • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ))
  /-- Fillings span the space of a surface. -/
  span : ∀ X, Submodule.span ℂ
    (Set.range fun f : 𝟙_ (Cob (cobordismLaws C)) ⟶ X =>
      (monoidal.εIso.hom ≫ functor.map f) (1 : ℂ)) = ⊤
  /-- Cobordisms to the empty surface separate the space of a surface. -/
  separates : ∀ X (x : functor.obj X),
    (∀ g : X ⟶ 𝟙_ (Cob (cobordismLaws C)), functor.map g x = 0) → x = 0

end BordismPresentation.ModularFunctor

end
