/-
Tests for the homotopy category of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Quotient
import Canon.CategoryTheory.Bicategory.TwoCategory.Basic
import Canon.StatementNotions.HomotopyOneCategory
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the homotopy category of a bicategory

Among categories, functors give one morphism when they are isomorphic, and categories are isomorphic
when they are equivalent. A category is the homotopy category of its bicategory with identities as
2-morphisms, and a monoidal category gives the isomorphism classes of its objects. Equivalent
objects stay different. Two further forms of the homotopy category in the library agree with this
one.
-/

namespace StatementNotions.HomotopyOneCategorySanity

universe w v u

open CategoryTheory Bicategory HomotopyOneCategory

/-! ### Categories and functors -/

/-- **Functors give one morphism when they are isomorphic.** -/
theorem homMk_toCatHom_eq_iff {C D : Type} [Category.{0} C] [Category.{0} D] (F G : C ⥤ D) :
    homMk F.toCatHom = homMk G.toCatHom ↔ Nonempty (F ≅ G) :=
  homMk_eq_iff.trans ⟨fun ⟨i⟩ => ⟨Cat.Hom.toNatIso i⟩, fun ⟨i⟩ => ⟨Cat.Hom.isoMk i⟩⟩

/-- **Categories are isomorphic when they are equivalent.** -/
theorem nonempty_iso_cat_iff {C D : Type u} [Category.{v} C] [Category.{v} D] :
    Nonempty ((⟨Cat.of C⟩ : HomotopyOneCategory Cat.{v, u}) ≅ ⟨Cat.of D⟩) ↔ Nonempty (C ≌ D) := by
  refine nonempty_iso_iff_equivalent.trans ⟨?_, ?_⟩
  · rintro ⟨F, G, ⟨i⟩, ⟨j⟩⟩
    exact ⟨.mk F.toFunctor G.toFunctor (Cat.Hom.toNatIso i) (Cat.Hom.toNatIso j)⟩
  · rintro ⟨e⟩
    exact ⟨e.functor.toCatHom, e.inverse.toCatHom, ⟨Cat.Hom.isoMk e.unitIso⟩,
      ⟨Cat.Hom.isoMk e.counitIso⟩⟩

/-- Modules over `ℤ` and abelian groups are isomorphic objects. -/
theorem nonempty_iso_moduleCat_int :
    Nonempty ((⟨Cat.of (ModuleCat.{u} ℤ)⟩ : HomotopyOneCategory Cat.{u, u + 1}) ≅
      ⟨Cat.of AddCommGrpCat.{u}⟩) :=
  nonempty_iso_cat_iff.2 ⟨(forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence⟩

/-! ### Categories as bicategories -/

section LocallyDiscrete

variable (C : Type u) [Category.{v} C]

/-- The functor from a category to the homotopy category of its bicategory. -/
def ofLocallyDiscrete : C ⥤ HomotopyOneCategory (LocallyDiscrete C) where
  obj x := ⟨⟨x⟩⟩
  map f := homMk f.toLoc

/-- **A category is the homotopy category of the bicategory with identities as 2-morphisms.** -/
theorem ofLocallyDiscrete_bijective : Function.Bijective (ofLocallyDiscrete C).obj ∧
    ∀ x y : C, Function.Bijective ((ofLocallyDiscrete C).map (X := x) (Y := y)) :=
  ⟨⟨fun _ _ h => congrArg (·.as.as) h, fun X => ⟨X.as.as, rfl⟩⟩, fun _ _ =>
    ⟨fun _ _ h => (homMk_eq_iff.1 h).elim fun i => Discrete.eq_of_hom i.hom,
      Quotient.ind fun f => ⟨f.as, rfl⟩⟩⟩

end LocallyDiscrete

/-- **There is a morphism when there is one in the category.** -/
theorem nonempty_hom_iff (C : Type) [Category.{0} C] (x y : C) :
    Nonempty ((⟨⟨x⟩⟩ : HomotopyOneCategory (LocallyDiscrete C)) ⟶ ⟨⟨y⟩⟩) ↔ Nonempty (x ⟶ y) :=
  (Equiv.ofBijective _ ((ofLocallyDiscrete_bijective C).2 x y)).nonempty_congr.symm

/-- **There are as many objects as in the bicategory**, although equivalent ones are isomorphic. -/
theorem natCard_eq (B : Type) [Bicategory.{0, 0} B] :
    Nat.card (HomotopyOneCategory B) = Nat.card B :=
  Nat.card_congr ⟨as, HomotopyOneCategory.mk, fun _ => rfl, fun _ => rfl⟩

/-! ### Monoidal categories -/

section Monoidal

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- The class of an object of a monoidal category. -/
abbrev cls (x : M) : (⟨MonoidalSingleObj.star M⟩ : HomotopyOneCategory (MonoidalSingleObj M)) ⟶
    ⟨MonoidalSingleObj.star M⟩ :=
  homMk (B := MonoidalSingleObj M) (a := .star M) (b := .star M) x

/-- **Objects of a monoidal category give one morphism when they are isomorphic, and they compose by
the tensor product.** -/
theorem cls_eq_iff (x y : M) : (cls x = cls y ↔ Nonempty (x ≅ y)) ∧
    cls x ≫ cls y = cls (MonoidalCategory.tensorObj x y) :=
  ⟨homMk_eq_iff, rfl⟩

end Monoidal

/-! ### Other forms of the homotopy category -/

section Links

variable (B : Type u) [Bicategory.{w, v} B]

/-- The functor to `CategoryTheory.Bicategory.Ho B`. -/
def toHo : HomotopyOneCategory B ⥤ Ho B where
  obj X := ⟨X.as⟩
  map f := f

/-- The functor to `CategoryTheory.Bicategory.HomotopyCategory B`. -/
def toHomotopyCategory : HomotopyOneCategory B ⥤ HomotopyCategory B where
  obj X := ⟨X.as⟩
  map f := f

/-- **The three forms of the homotopy category agree.** -/
theorem toHo_bijective :
    (Function.Bijective (toHo B).obj ∧ ∀ X Y, Function.Bijective ((toHo B).map (X := X) (Y := Y))) ∧
      Function.Bijective (toHomotopyCategory B).obj ∧
        ∀ X Y, Function.Bijective ((toHomotopyCategory B).map (X := X) (Y := Y)) :=
  ⟨⟨⟨fun ⟨_⟩ ⟨_⟩ h => congrArg HomotopyOneCategory.mk (congrArg Ho.as h), fun X => ⟨⟨X.as⟩, rfl⟩⟩,
    fun _ _ => Function.bijective_id⟩,
    ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg HomotopyOneCategory.mk (congrArg HomotopyCategory.as h),
      fun X => ⟨⟨X.as⟩, rfl⟩⟩, fun _ _ => Function.bijective_id⟩

end Links

end StatementNotions.HomotopyOneCategorySanity
