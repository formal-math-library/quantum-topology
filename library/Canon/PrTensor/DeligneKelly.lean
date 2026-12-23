/-
The Deligne–Kelly tensor product of locally presentable linear categories, as a universal
functor of two variables that is cocontinuous and linear in each of them.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Algebra.Field.Defs

/-!
# The Deligne–Kelly tensor product

Brochier, Jordan and Snyder work in the 2-category `Pr` of locally presentable `k`-linear
categories, cocontinuous linear functors and natural transformations. In this folder such a
category is a type `C : Type (u + 1)` with `Category.{u} C`, `Preadditive C`, `Linear k C`
for `k : Type u`, and Mathlib's `IsLocallyPresentable.{u} C`.

* `PrTensor.IsCocontinuousLinear k F`: the functor `F` is a 1-morphism of `Pr`.
* `PrTensor.IsCocontinuousBilinear k T`: the functor of two variables `T` is cocontinuous
  and linear in each variable.
* `PrTensor.IsDeligneKellyProduct k T`: `T : M × N → P` exhibits `P` as the Deligne–Kelly
  tensor product of `M` and `N`. No construction of the product is chosen.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe u

section

variable (k : Type u) [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- A functor between `k`-linear categories is cocontinuous linear when it is additive and
`k`-linear on morphisms and preserves all small colimits. Between locally presentable
categories these are the 1-morphisms of `Pr`.

See more: brochier-jordan-snyder-dualizability p.21 -/
def IsCocontinuousLinear (F : M ⥤ N) : Prop :=
  F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{u, u} F

/-- A functor of two variables, given in curried form `M ⥤ N ⥤ P`, is cocontinuous
bilinear when it is cocontinuous linear in the second variable for each fixed object of
`M`, and in the first variable for each fixed object of `N`.

See more: brochier-jordan-snyder-dualizability p.22 -/
def IsCocontinuousBilinear (T : M ⥤ N ⥤ P) : Prop :=
  (∀ X : M, IsCocontinuousLinear k (T.obj X)) ∧ ∀ Y : N, IsCocontinuousLinear k (T.flip.obj Y)

end

section

variable (k : Type u) [Field k]
variable (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M]
variable (N : Type (u + 1)) [Category.{u} N] [Preadditive N] [Linear k N]
variable (P : Type (u + 1)) [Category.{u} P] [Preadditive P] [Linear k P]
variable (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]

/-- The property of a functor `P ⥤ L` of being cocontinuous linear. Its full subcategory is
the category of cocontinuous linear functors and all natural transformations. -/
def cocontinuousLinear : ObjectProperty (P ⥤ L) :=
  fun G => IsCocontinuousLinear k G

/-- The property of a functor of two variables `M ⥤ N ⥤ L` of being cocontinuous and
linear in each variable. Its full subcategory is the category of cocontinuous bilinear
functors and all natural transformations. -/
def cocontinuousBilinear : ObjectProperty (M ⥤ N ⥤ L) :=
  fun F => IsCocontinuousBilinear k F

variable {M N P}

/-- Composition with a cocontinuous bilinear functor `T : M × N → P`, as a functor from the
category of cocontinuous linear functors `P ⥤ L` to the category of cocontinuous bilinear
functors `M × N → L`: `G ↦ G ∘ T` on objects, whiskering on morphisms. -/
def postcompBilinear (T : M ⥤ N ⥤ P) (hT : IsCocontinuousBilinear k T) :
    (cocontinuousLinear k P L).FullSubcategory ⥤ (cocontinuousBilinear k M N L).FullSubcategory :=
  (cocontinuousBilinear k M N L).lift
    ((cocontinuousLinear k P L).ι ⋙ Functor.whiskeringRight N P L ⋙
      (Functor.whiskeringLeft M (N ⥤ P) (N ⥤ L)).obj T)
    fun G => by
      obtain ⟨hG₁, hG₂, hG₃⟩ := G.property
      refine ⟨fun m => ?_, fun n => ?_⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hT.1 m
        exact (⟨inferInstance, inferInstance, inferInstance⟩ :
          IsCocontinuousLinear k (T.obj m ⋙ G.obj))
      · obtain ⟨h₁, h₂, h₃⟩ := hT.2 n
        exact (⟨inferInstance, inferInstance, inferInstance⟩ :
          IsCocontinuousLinear k (T.flip.obj n ⋙ G.obj))

/-- A functor of two variables `T : M × N → P` exhibits `P` as a Deligne–Kelly tensor
product of the `k`-linear categories `M` and `N` when `P` is locally presentable, `T` is
cocontinuous and linear in each variable and, for every locally presentable `k`-linear
category `L`, composition with `T` is an equivalence from the category of cocontinuous
linear functors `P ⥤ L` to the category of functors `M × N → L` that are cocontinuous and
linear in each variable.

Convention: the functor of two variables is given in curried form `M ⥤ N ⥤ P`; the equivalence is asked for the categories of functors with all natural transformations, which restricts to the equivalence of groupoids of the cited definition.

See more: brochier-jordan-snyder-dualizability p.22 -/
structure IsDeligneKellyProduct (T : M ⥤ N ⥤ P) : Prop where
  /-- The target is locally presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{u} P
  /-- The functor is cocontinuous and `k`-linear in each variable. -/
  isCocontinuousBilinear : IsCocontinuousBilinear k T
  /-- Composition with `T` is an equivalence onto bilinear functors, for each target. -/
  isEquivalence (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] : (postcompBilinear k L T isCocontinuousBilinear).IsEquivalence

end

end PrTensor
