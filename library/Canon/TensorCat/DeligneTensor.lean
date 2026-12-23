/-
The Deligne tensor product of two linear categories, as a universal functor of two variables
that is right exact and linear in each of them.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Whiskering

/-!
# The Deligne tensor product

The Deligne tensor product of two `k`-linear categories `M` and `N` is a linear category `P`
with a functor of two variables `M × N → P`, right exact and linear in each variable,
through which every such functor out of `M × N` factors, uniquely up to unique isomorphism.
It is determined up to equivalence by this property, which is what
`TensorCat.IsDeligneTensorProduct` states; no construction of `P` is chosen.

* `TensorCat.rightExactLinear k P L`, `TensorCat.rightExactBilinear k M N L`: the right exact
  linear functors `P ⥤ L` and the right exact bilinear functors `M ⥤ N ⥤ L`, as properties
  of functors; their full subcategories are the categories of such functors.
* `TensorCat.postcompBilinear`: composition with a right exact bilinear functor.
* `TensorCat.IsDeligneTensorProduct k T`: the universal property.
-/

namespace TensorCat

open CategoryTheory

universe w v u

variable (k : Type w) [Field k]
variable (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
variable (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N]
variable (P : Type u) [Category.{v} P] [Preadditive P] [Linear k P]
variable (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L]

/-- The property of a functor `P ⥤ L` of being right exact and linear. Its full subcategory
is the category of right exact linear functors and all natural transformations. -/
def rightExactLinear : ObjectProperty (P ⥤ L) :=
  fun G => IsRightExactLinear k G

/-- The property of a functor of two variables `M ⥤ N ⥤ L` of being right exact and linear
in each variable. Its full subcategory is the category of right exact bilinear functors and
all natural transformations. -/
def rightExactBilinear : ObjectProperty (M ⥤ N ⥤ L) :=
  fun F => IsRightExactBilinear k F

variable {M N P}

/-- Composition with a right exact bilinear functor `T : M × N → P`, as a functor from the
category of right exact linear functors `P ⥤ L` to the category of right exact bilinear
functors `M × N → L`: `G ↦ G ∘ T` on objects, whiskering on morphisms. -/
def postcompBilinear (T : M ⥤ N ⥤ P) (hT : IsRightExactBilinear k T) :
    (rightExactLinear k P L).FullSubcategory ⥤ (rightExactBilinear k M N L).FullSubcategory :=
  (rightExactBilinear k M N L).lift
    ((rightExactLinear k P L).ι ⋙ Functor.whiskeringRight N P L ⋙
      (Functor.whiskeringLeft M (N ⥤ P) (N ⥤ L)).obj T)
    fun G => ⟨fun m => (hT.1 m).comp G.property, fun n => (hT.2 n).comp G.property⟩

/-- A functor of two variables `T : M × N → P` exhibits `P` as a Deligne tensor product of
the `k`-linear categories `M` and `N` when `T` is right exact and linear in each variable,
`P` is abelian and, for every `k`-linear abelian category `L`, composition with `T` is an
equivalence from the category of right exact linear functors `P ⥤ L` to the category of
functors `M × N → L` that are right exact and linear in each variable.

Convention: the functor of two variables is given in curried form `M ⥤ N ⥤ P`, and the test categories `L` range over the `k`-linear abelian categories in the universes of `P`.

See more: dsps-dualizable-tensor-categories p.12
See more: dsps-dualizable-tensor-categories p.42 -/
structure IsDeligneTensorProduct (T : M ⥤ N ⥤ P) : Prop where
  /-- The functor is right exact and `k`-linear in each variable. -/
  isRightExactBilinear : IsRightExactBilinear k T
  /-- The given additive structure of `P` is that of an abelian category. -/
  abelian : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›
  /-- Composition with `T` is an equivalence onto bilinear functors, for each target. -/
  isEquivalence (L : Type u) [Category.{v} L] [Abelian L] [Linear k L] :
    (postcompBilinear k L T isRightExactBilinear).IsEquivalence

end TensorCat
