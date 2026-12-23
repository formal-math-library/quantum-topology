/-
Dagger functors, unitary monoidal functors and unitary module categories.
-/
import Canon.TensorCat.CStarPositive
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Unitary functors and unitary module categories

The dagger of a `∗`-category is `TensorCat.DaggerCategory`, and a unitary fusion category is
`TensorCat.IsUnitaryFusion`.  This file adds the notions that relate two dagger categories, or
a unitary fusion category and a dagger category on which it acts.

## Main definitions

* `TensorCat.IsDaggerFunctor F`: the functor `F` commutes with the daggers.
* `TensorCat.IsUnitaryMonoidalFunctor F`: the monoidal functor `F` is a dagger functor whose
  structure isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)` and `𝟙 ≅ F 𝟙` are unitary.
* `TensorCat.IsUnitaryModuleCategory C M`: the action of the unitary fusion category `C` on
  the dagger category `M` (Mathlib's `MonoidalLeftAction C M`) makes `M` a finite semisimple
  module category (`TensorCat.IsModuleCategory`, `TensorCat.IsFiniteAbelian`,
  `TensorCat.IsSemisimple`), and it is unitary: the dagger of `M` is positive, as in a
  C*-category, the module product commutes with the daggers, and the associativity and unit
  constraints of the action are unitary.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

section Functor

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- A functor `F` between dagger categories is a **dagger functor** (a `∗`-functor, also called
a unitary functor) when it commutes with the daggers: `F (f†) = (F f)†` for every morphism `f`.

See more: chen-standard-lambda-lattices p.32
See more: lan-kong-wen-modular-extensions p.13
Convention: only compatibility with the dagger is asked; additivity and ℂ-linearity of the functor are Mathlib's separate classes Functor.Additive and Functor.Linear. -/
def IsDaggerFunctor (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map (dagger f) = dagger (F.map f)

variable [MonoidalCategory C] [MonoidalCategory D]

/-- A monoidal functor `F` between dagger monoidal categories is a **unitary monoidal functor**
when it is a dagger functor and its structure isomorphisms are unitary: the dagger of
`μ : F X ⊗ F Y ⟶ F (X ⊗ Y)` is its inverse `δ`, for all objects `X` and `Y`, and the dagger of
`ε : 𝟙 ⟶ F 𝟙` is its inverse `η`.  The monoidal structure of `F` is the instance argument.

See more: standard textbooks
Convention: ℂ-linearity of the functor is not part of this notion: it is Mathlib's separate class Functor.Linear. -/
def IsUnitaryMonoidalFunctor (F : C ⥤ D) [F.Monoidal] : Prop :=
  IsDaggerFunctor F ∧
    (∀ X Y : C, dagger (Functor.LaxMonoidal.μ F X Y) = Functor.OplaxMonoidal.δ F X Y) ∧
      dagger (Functor.LaxMonoidal.ε F) = Functor.OplaxMonoidal.η F

end Functor

section Module

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- A dagger category `M` on which a unitary fusion category `C` acts is a **unitary module
category** over `C` (a `C`-module `∗`-category) when it is a finite semisimple module category
whose structure is compatible with the daggers.  That is: `M` is a module category over `C`
(`TensorCat.IsModuleCategory`: it is locally finite abelian and the module product is additive
and `ℂ`-linear on morphisms in each of its two variables and exact in the acting variable); `M`
is a finite abelian category (`TensorCat.IsFiniteAbelian`: locally finite, with enough
projective objects and finitely many simple objects up to isomorphism) and is semisimple
(`TensorCat.IsSemisimple`); the dagger of `M` is positive; the module product of morphisms
commutes with the daggers, `(f ⊙ g)† = f† ⊙ g†`; and the associativity constraint
`(c ⊗ c') ⊙ m ≅ c ⊙ c' ⊙ m` and the unit constraint `𝟙 ⊙ m ≅ m` of the action are unitary: their
daggers are their inverses.

Positive means, as for the dagger of `C`, that `f ∘ f† = 0` only for `f = 0` and that `f† ∘ f`, for
every morphism `f : m ⟶ m'`, is also `g† ∘ g` for an endomorphism `g` of `m`
(`TensorCat.IsCStarPositive`). So `M` is a C*-category, as `C` is, and the forms `⟨f, g⟩ 𝟙 = g† ∘ f`
on the morphisms out of a simple object are positive definite.

See more: lan-kong-wen-modular-extensions p.13 ; reutter-uniqueness-unitary-structure p.7
Convention: as on p.7 of Lan, Kong and Wen a module category is finite semisimple, its left action ℂ-bilinear and exact on morphisms; the ∗-laws are those of unitary fusion categories: dagger of products, unitary constraints, positivity as in C*-categories (Reutter p.7); p.13 prints the half f ∘ f† = 0 ⇒ f = 0. -/
class IsUnitaryModuleCategory (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M]
    [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]
    [Preadditive M] [Linear ℂ M] [DaggerCategory M] : Prop
    extends IsModuleCategory ℂ C M where
  finite_semisimple : IsFiniteAbelian ℂ M ∧ IsSemisimple M
  eq_zero_of_dagger_comp_self {m m' : M} (f : m ⟶ m') (h : dagger f ≫ f = 0) : f = 0
  cstarPositive : IsCStarPositive M
  dagger_actionHom {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g
  dagger_actionAssocIso (c c' : C) (m : M) : dagger (αₗ c c' m).hom = (αₗ c c' m).inv
  dagger_actionUnitIso (m : M) : dagger (λₗ[C] m).hom = (λₗ[C] m).inv

end Module

end TensorCat
