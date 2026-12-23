/-
The Deligne tensor product of a family of linear categories.
-/
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The Deligne tensor product of a family of linear categories

The Deligne tensor product of finitely many linear categories `C i` is an abelian category with a
functor out of the product of the `C i` that is right exact and linear in each variable, and
universal with this property.

## Main definitions

* `Published3.DeligneFamily.IsRightExactMultilinear`: functors of several variables that are right
  exact and linear in each.
* `Published3.DeligneFamily.IsTensorProduct`: the universal property of the tensor product.
-/

universe w v u

open CategoryTheory

namespace Published3.DeligneFamily

variable {ι : Type*} {C : ι → Type u} [∀ i, Category.{v} (C i)]

open Classical in
/-- The functor that puts an object at the place `i` of the family `X` and keeps the others. -/
noncomputable def atPlace (X : ∀ i, C i) (i : ι) : C i ⥤ ∀ j, C j :=
  Functor.pi' fun j =>
    if h : i = j then (Pi.eqToEquivalence C h).functor else (Functor.const _).obj (X j)

variable (k : Type w) [Field k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L]

variable {L} in
/-- A functor of several variables is **right exact multilinear** when it is right exact and linear
in each variable, for all values of the other variables.

See more: standard notion (Deligne, Catégories tannakiennes, 5.1) -/
def IsRightExactMultilinear (F : (∀ i, C i) ⥤ L) : Prop :=
  ∀ (X : ∀ i, C i) (i : ι), TensorCat.IsRightExactLinear k (atPlace X i ⋙ F)

/-- Composition with a right exact multilinear functor `T`, from the right exact linear functors to
the right exact multilinear ones. -/
def compFunctor {T : (∀ i, C i) ⥤ P} (hT : IsRightExactMultilinear k T) :
    ObjectProperty.FullSubcategory (C := P ⥤ L) (TensorCat.IsRightExactLinear k) ⥤
      ObjectProperty.FullSubcategory (C := (∀ i, C i) ⥤ L) (IsRightExactMultilinear k) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ L).obj T)
    fun G X i => (hT X i).comp G.property

/-- A functor `T` of several variables, from the linear categories `C i` to `P`, makes `P` a
**Deligne tensor product** of the `C i` when `T` is right exact and linear in each variable, `P` is
abelian and composition with `T` is an equivalence from the right exact linear functors `P ⥤ L` to
the right exact multilinear functors from the `C i` to `L`, for every linear abelian category `L`.

See more: standard notion (Deligne, Catégories tannakiennes, 5.1)
Convention: the categories `L` are those in the universes of `P`; the `C i` need not be abelian, and finiteness of their number plays no role in the definition. -/
structure IsTensorProduct (T : (∀ i, C i) ⥤ P) : Prop where
  /-- The functor is right exact and linear in each variable. -/
  isRightExactMultilinear : IsRightExactMultilinear k T
  /-- The given addition of the morphisms of `P` is that of an abelian category. -/
  abelian : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›
  /-- Composition with `T` is an equivalence. -/
  isEquivalence (L : Type u) [Category.{v} L] [Abelian L] [Linear k L] :
    (compFunctor k L isRightExactMultilinear).IsEquivalence

end Published3.DeligneFamily
