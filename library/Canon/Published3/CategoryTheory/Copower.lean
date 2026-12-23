/-
Copowers of the objects of a linear category by modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Copowers of objects of a linear category

In a linear category an object `X` can be multiplied by a module `V`: the copower `V ⊙ X`, also
called a tensor, is the object with `Hom (V ⊙ X, Y) ≅ Hom (V, Hom (X, Y))`.  A copower by a free
module of rank `n` is a sum of `n` copies of `X`.

## Main definitions

* `Published3.Copower R V X`: a copower of `X` by `V`.
* `Published3.Copower.desc`: the morphism out of a copower given by a linear family of morphisms.
* `Published3.copowerFunctor`: chosen copowers as a functor of two variables.
-/

namespace Published3

open CategoryTheory

universe w

/-- A **copower** `V ⊙ X` of an object `X` of an `R`-linear category by an `R`-module `V`: an object
with a universal linear family `ι` of morphisms from `X`, indexed by `V`.  Composition with `ι`
identifies the morphisms from the copower to `Y` with the linear families of morphisms from `X` to
`Y`, naturally in `Y`.

See more: hrw-kirby-color-khovanov p.11
Original citation: Riehl (2014), Categorical homotopy theory, p.54.
See more: Guillou, May, Enriched model categories and presheaf categories, arXiv:1110.3567, §4.1, (4.5)
Convention: the isomorphism that characterises the copower is given by the family which corresponds to the identity; nothing is graded. -/
structure Copower (R : Type*) [Ring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    (V : Type*) [AddCommGroup V] [Module R V] (X : C) where
  /-- The object `V ⊙ X`. -/
  obj : C
  /-- The universal family of morphisms. -/
  ι : V →ₗ[R] (X ⟶ obj)
  /-- Every linear family of morphisms from `X` to `Y` is the universal family followed by exactly
  one morphism. -/
  bijective_comp (Y : C) :
    Function.Bijective fun f : obj ⟶ Y => (Linear.rightComp R X f).comp ι

namespace Copower

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  {V : Type*} [AddCommGroup V] [Module R V] {X : C} (c : Copower R V X)

/-- The **morphism out of a copower** `V ⊙ X` given by a linear family of morphisms from `X` to
`Y`.

See more: hrw-kirby-color-khovanov p.11 -/
noncomputable def desc {Y : C} (φ : V →ₗ[R] (X ⟶ Y)) : c.obj ⟶ Y :=
  (Equiv.ofBijective _ (c.bijective_comp Y)).symm φ

@[reassoc (attr := simp)]
theorem ι_comp_desc {Y : C} (φ : V →ₗ[R] (X ⟶ Y)) (v : V) : c.ι v ≫ c.desc φ = φ v :=
  LinearMap.congr_fun ((Equiv.ofBijective _ (c.bijective_comp Y)).apply_symm_apply φ) v

@[ext]
theorem hom_ext {Y : C} {f g : c.obj ⟶ Y} (h : ∀ v, c.ι v ≫ f = c.ι v ≫ g) : f = g :=
  (c.bijective_comp Y).1 (LinearMap.ext h)

end Copower

/-- The **copower functor** `(V, X) ↦ V ⊙ X` of two variables, for a chosen copower of every object
of the category by every module of a class `P`, for example the class of the finitely generated
modules.

Original citation: Riehl (2014), Categorical homotopy theory, p.54.
See more: Guillou, May, Enriched model categories and presheaf categories, arXiv:1110.3567, §4.1,
(4.5) -/
@[simps]
noncomputable def copowerFunctor {R : Type*} [Ring R] {P : ObjectProperty (ModuleCat.{w} R)}
    {C : Type*} [Category* C] [Preadditive C] [Linear R C]
    (c : ∀ (V : P.FullSubcategory) (X : C), Copower R V.obj X) : P.FullSubcategory ⥤ C ⥤ C where
  obj V :=
    { obj X := (c V X).obj
      map f := (c V _).desc ((Linear.leftComp R _ f).comp (c V _).ι) }
  map a := { app X := (c _ X).desc ((c _ X).ι.comp a.hom.hom) }

end Published3
