import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.Complex.Basic
import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer

/-!
# Unitary structures on complex linear categories

A dagger on a complex linear category sends every morphism `f : X ⟶ Y` to an adjoint
morphism `f† : Y ⟶ X`, conjugate-linearly, reversing composition and squaring to the
identity.  A fusion category over `ℂ` with a dagger is unitary when the dagger is positive
and respects the tensor product and the structural isomorphisms; a braided one is unitary
when, in addition, the braiding is a unitary isomorphism, and unitary modular when moreover
only the multiples of the unit object are transparent.

## Main definitions

* `TensorCat.DaggerCategory C`: a dagger on a `ℂ`-linear category (a `∗`-category).
* `TensorCat.IsUnitaryFusion C`: a unitary fusion category.
* `TensorCat.IsUnitaryBraidedFusion C`: a unitary braided fusion category.
* `TensorCat.IsUnitaryModular C`: a unitary modular category, a unitary braided fusion
  category with trivial Müger centre.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A dagger on a `ℂ`-linear category `C` (making it a `∗`-category): for all objects `X`, `Y`
a conjugate-linear map `f ↦ f†` from morphisms `X ⟶ Y` to morphisms `Y ⟶ X`, the identity on
objects, with `(g ∘ f)† = f† ∘ g†` and `f†† = f`.

See more: lan-kong-wen-modular-extensions p.13 -/
class DaggerCategory (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] where
  /-- The adjoint `f†` of a morphism, as a conjugate-linear map of morphism spaces. -/
  dagger {X Y : C} : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X)
  dagger_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : dagger (f ≫ g) = dagger g ≫ dagger f
  dagger_dagger {X Y : C} (f : X ⟶ Y) : dagger (dagger f) = f

open DaggerCategory

/-- A fusion category over `ℂ` with a dagger is a unitary fusion category when the dagger is
positive, the dagger of a tensor product of morphisms is the tensor product of their daggers,
and the associator and the two unitors are unitary: their daggers are their inverses.

Positive means, as in a C*-category, that `f† ∘ f`, for every morphism `f : X ⟶ Y`, is also
`g† ∘ g` for an endomorphism `g` of `X`, and that `f ∘ f† = 0` only for `f = 0`. The spaces of
morphisms are then finite-dimensional Hilbert spaces.

See more: reutter-uniqueness-unitary-structure p.6 ; lan-kong-wen-modular-extensions p.13
Convention: positivity is that of C*-categories (Reutter p. 6; test `isUnitaryFusion_iff_isCStarTensorCategory`). Lan, Kong and Wen p. 13 print only the half that f ∘ f† = 0 forces f = 0, and say that the spaces of morphisms are Hilbert spaces, which needs the other half too, f† ∘ f = g† ∘ g. -/
class IsUnitaryFusion (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] : Prop where
  eq_zero_of_dagger_comp_self {X Y : C} (f : X ⟶ Y) (h : dagger f ≫ f = 0) : f = 0
  exists_comp_dagger_eq {X Y : C} (f : X ⟶ Y) : ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g
  dagger_tensorHom {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  dagger_associator (X Y Z : C) : dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  dagger_leftUnitor (X : C) : dagger (λ_ X).hom = (λ_ X).inv
  dagger_rightUnitor (X : C) : dagger (ρ_ X).hom = (ρ_ X).inv

/-- A braided fusion category over `ℂ` with a dagger is a unitary braided fusion category
when it is a unitary fusion category, so that its dagger is positive and its spaces of morphisms
are Hilbert spaces, and every braiding isomorphism is unitary: its dagger is its inverse.

See more: lan-kong-wen-modular-extensions p.13 ; reutter-uniqueness-unitary-structure p.6
Convention: the unitary fusion category is that of Reutter p. 6, with the positivity of C*-categories, so that the spaces of morphisms are Hilbert spaces as on p. 13; see `IsUnitaryFusion`. -/
class IsUnitaryBraidedFusion (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] : Prop
    extends IsUnitaryFusion C where
  dagger_braiding (X Y : C) : dagger (β_ X Y).hom = (β_ X Y).inv

/-- A braided fusion category over `ℂ` with a dagger is a unitary modular category when it is
a unitary braided fusion category and is non-degenerate: its Müger centre is trivial, every
transparent object being a direct sum of copies of the unit object.

See more: lan-kong-wen-modular-extensions p.14 ; reutter-uniqueness-unitary-structure p.6
Convention: the unitary fusion category beneath is that of Reutter p. 6, with the positivity of C*-categories; see `IsUnitaryFusion`. -/
class IsUnitaryModular (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] : Prop
    extends IsUnitaryBraidedFusion C where
  hasTrivialMugerCenter : HasTrivialMugerCenter C

end TensorCat
