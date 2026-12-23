/-
Tests for the Picard categorical group of a braided fusion category.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.PlaneLines
import Canon.Lemmas.FurtherTheory.TensorCat.LineUnits
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.BimoduleInverse
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.ClassesComparison
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.FreeModule
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GroupoidComparison
import Canon.Lemmas.FurtherTheory.TensorCat.UnitConstraints
import Canon.Lemmas.TensorCat.Picard.InversionLift
import Canon.TensorCat.Picard.BrauerPicardGroup.Sanity
import Canon.TensorCat.Picard.ClassesGroup
import Canon.TensorCat.Picard.PicardGroupoid
import Canon.TensorCat.Picard.Sanity

/-!
# Tests for the Picard categorical group

* The objects are the module categories with an inverse on both sides, the unit is `C`, the tensor
  product is the product of module categories, and morphisms join equivalent ones; the sum `C ⊕ C`
  is no object.
* Whatever products are chosen, the result is the same up to monoidal equivalence, and the unit
  constraints are the only ones that send `1 ⊠ 1` to `1`.
* In the Picard group the classes of `M` and `N` have the class of `M ⊠_C N` as product; it is the
  group on the classes of invertible module categories and a subgroup of the Brauer–Picard group.
* For non-degenerate `C` the automorphisms of the unit are the invertible objects of `C`.
* For the lines of `ℤ/3` the Picard group has an element of order two and the unit three
  automorphisms; for the lines of `(ℤ/3)²` the Picard group is not commutative.
-/

noncomputable section

namespace FurtherTheory.PicardGroupoidSanity

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory MonoidalCategory ModuleGroupoid

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier]

section General

/-- The objects are the module categories with an inverse on both sides. -/
theorem exists_obj_iff (M : SemisimpleModuleCat k C) :
    (∃ X : PicardGroupoid k C, X.obj = M) ↔ ∃ N : SemisimpleModuleCat k C,
      Nonempty (Product M N (self C)) ∧ Nonempty (Product N M (self C)) := by
  refine ⟨?_, fun ⟨N, h, _⟩ => ⟨⟨M, N, h⟩, rfl⟩⟩
  rintro ⟨⟨M, N, h⟩, rfl⟩
  exact ⟨N, h, PicardClosure.nonempty_product_symm h⟩

/-- The objects are the invertible objects of the monoidal category of all module categories. -/
theorem exists_obj_iff_isUnit (M : ModuleGroupoid k C) :
    (∃ X : PicardGroupoid k C, X.obj = M) ↔ IsUnit (toSkeleton M) :=
  ⟨fun ⟨X, h⟩ => (isUnit_toSkeleton_iff M).2 (invertible_iff.1 (h ▸ X.property)),
    fun h => ⟨⟨M, invertible_iff.2 ((isUnit_toSkeleton_iff M).1 h)⟩, rfl⟩⟩

/-- The unit is `C`. -/
theorem unit_obj : (𝟙_ (PicardGroupoid k C)).obj = self C :=
  rfl

/-- The tensor product is the product of module categories. -/
theorem nonempty_tensor_iso_iff (X Y Z : PicardGroupoid k C) :
    Nonempty (X ⊗ Y ≅ Z) ↔ Nonempty (Product X.obj Y.obj Z.obj) :=
  ⟨fun ⟨e⟩ => nonempty_product_of_iso ((invertible k C).ι.mapIso e),
    fun ⟨c⟩ => (nonempty_iso_of_product c).map (invertible k C).isoMk⟩

/-- A morphism joins two objects exactly when they are equivalent module categories. -/
theorem nonempty_hom_iff (X Y : PicardGroupoid k C) :
    Nonempty (X ⟶ Y) ↔ IsEquivalent X.obj Y.obj :=
  ⟨fun ⟨f⟩ => ModuleGroupoid.nonempty_hom_iff.1 ⟨f.hom⟩,
    fun h => (ModuleGroupoid.nonempty_hom_iff.2 h).map ObjectProperty.homMk⟩

/-- The sum `C ⊕ C` is no object. -/
theorem not_exists_obj_eq_square : ¬ ∃ X : PicardGroupoid k C, X.obj = (self C).square :=
  fun ⟨X, h⟩ => PicardClosure.not_isInvertible_square (self C) (h ▸ X.property)

/-- The class of an object. -/
def cls (X : PicardGroupoid k C) : PicardGroup k C := toSkeleton X

/-- Every element of the Picard group is a class. -/
theorem exists_cls_eq (x : PicardGroup k C) : ∃ X : PicardGroupoid k C, cls X = x :=
  _root_.Quotient.exists_rep x

/-- Classes are equal exactly when the module categories are equivalent. -/
theorem cls_eq_iff (X Y : PicardGroupoid k C) : cls X = cls Y ↔ IsEquivalent X.obj Y.obj :=
  toSkeleton_eq_toSkeleton_iff.trans ⟨fun ⟨e⟩ => (nonempty_hom_iff X Y).1 ⟨e.hom⟩,
    fun h => ((nonempty_hom_iff X Y).2 h).map fun f => asIso f⟩

/-- The product of two classes is the class of each product of module categories. -/
theorem cls_mul_eq_iff (X Y Z : PicardGroupoid k C) :
    cls X * cls Y = cls Z ↔ Nonempty (Product X.obj Y.obj Z.obj) := by
  rw [← nonempty_tensor_iso_iff, ← toSkeleton_eq_toSkeleton_iff, Skeleton.toSkeleton_tensorObj]
  rfl

/-- The bimodule category of an object is invertible. -/
theorem isInvertible_toBimod (X : PicardGroupoid k C) : (toBimod X.obj).IsInvertible :=
  PicardClosure.isInvertible_toBimod_of_fusion X.property

attribute [local instance] BrauerPicardClasses.group in
/-- The Picard group is a subgroup of the Brauer–Picard group. -/
theorem exists_injective_brauerPicard :
    ∃ φ : PicardGroup k C →* BrauerPicardClasses k C, Function.Injective φ ∧
      ∀ X : PicardGroupoid k C,
        φ (cls X) = BrauerPicardClasses.mk ⟨toBimod X.obj, isInvertible_toBimod X⟩ := by
  let ψ (X : PicardGroupoid k C) : BrauerPicardClasses k C :=
    BrauerPicardClasses.mk ⟨toBimod X.obj, isInvertible_toBimod X⟩
  have hψ (X Y : PicardGroupoid k C) : ψ X = ψ Y ↔ cls X = cls Y :=
    (BrauerPicardGroupSanity.mk_eq_mk_iff _ _).trans (Iff.trans
      ⟨isEquivalent_of_toBimod, fun ⟨F, h⟩ => ⟨F, h.2⟩⟩ (cls_eq_iff X Y).symm)
  let φ : PicardGroup k C → BrauerPicardClasses k C := _root_.Quotient.lift ψ fun X Y h =>
    (hψ X Y).2 (toSkeleton_eq_toSkeleton_iff.2 h)
  refine ⟨MonoidHom.mk' φ fun x y => ?_, fun x y h => ?_, fun X => rfl⟩
  · obtain ⟨X, rfl⟩ := exists_cls_eq x
    obtain ⟨Y, rfl⟩ := exists_cls_eq y
    have h : cls X * cls Y = cls (X ⊗ Y) := (Skeleton.toSkeleton_tensorObj X Y).symm
    obtain ⟨c⟩ := (cls_mul_eq_iff X Y (X ⊗ Y)).1 h
    rw [h]
    exact (BrauerPicardGroupSanity.mk_mul_mk c.1).symm
  · obtain ⟨X, rfl⟩ := exists_cls_eq x
    obtain ⟨Y, rfl⟩ := exists_cls_eq y
    exact (hψ X Y).1 h

attribute [local instance] PicardClasses.group in
/-- The Picard group is the group of classes of invertible module categories. -/
theorem exists_mulEquiv_picardClasses :
    ∃ φ : PicardGroup k C ≃* PicardClasses k C, ∀ X : PicardGroupoid k C,
      φ (cls X) = PicardClasses.mk ⟨X.obj, X.property⟩ := by
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_picardGroup (k := k) (C := C)
  exact ⟨φ.symm, fun X => φ.symm_apply_eq.2 (hφ ⟨X.obj, _⟩).symm⟩

end General

section Choices

/-- Whatever products of module categories are chosen, the categorical group is the same up to
monoidal equivalence. -/
theorem nonempty_presentation_iff {P : Type*} [Category P] [MonoidalCategory P] :
    Nonempty ((invertibleModules k C).GroupPresentation P) ↔
      ∃ e : P ≌ PicardGroupoid k C, Nonempty e.functor.Monoidal :=
  FurtherTheory.nonempty_presentation_iff

/-- The equivalence `C ⊠_C C ≃ C` sends `1 ⊠ 1` to `1`. -/
def PreservesOne (e : prod (self C) (self C) ≅ (self C : ModuleGroupoid k C)) : Prop :=
  Nonempty ((rep e.hom).toFunctor.obj
    (((product (self C) (self C)).1.functor.functor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier)) ≅
      𝟙_ C.carrier)

/-- At most one equivalence `C ⊠_C C ≃ C` sends `1 ⊠ 1` to `1`. -/
theorem PreservesOne.eq {e e' : prod (self C) (self C) ≅ (self C : ModuleGroupoid k C)}
    (h : PreservesOne e) (h' : PreservesOne e') : e = e' := by
  obtain ⟨⟨i⟩, ⟨j⟩⟩ := And.intro h h'
  obtain ⟨a⟩ := nonempty_rep_comp e.inv e'.hom
  obtain ⟨b⟩ := nonempty_rep_comp e.hom e.inv
  rw [e.hom_inv_id] at b
  obtain ⟨c⟩ := nonempty_rep_homMk (isModuleEquivalence_id (prod (self C) (self C)))
  obtain ⟨d⟩ := nonempty_rep_homMk (isModuleEquivalence_id (self C))
  refine Iso.ext ((Iso.inv_comp_eq_id e).1 (hom_ext ?_)).symm
  exact FreeModule.nonempty_iso_of_unit (isModuleEquivalence_rep _).1 (isModuleEquivalence_rep _).1
    ((FinBimodCat.toFunctorIso a).app (𝟙_ C.carrier) ≪≫
      (rep e'.hom).toFunctor.mapIso ((rep e.inv).toFunctor.mapIso i.symm ≪≫
        ((FinBimodCat.toFunctorIso (c.symm ≪≫ b)).app _).symm) ≪≫ j ≪≫
      ((FinBimodCat.toFunctorIso d).app (𝟙_ C.carrier)).symm)

/-- The left unit constraint at `C` sends `1 ⊠ 1` to `1`. -/
theorem preservesOne_leftUnitor :
    PreservesOne (k := k) (C := C) (λ_ (𝟙_ (ModuleGroupoid k C))) := by
  obtain ⟨e⟩ := (exists_unitors.choose_spec.choose_spec.2 (𝟙_ (ModuleGroupoid k C))
    (𝟙_ C.carrier) (𝟙_ C.carrier)).1
  have i : 𝟙_ C.carrier ⊗ 𝟙_ C.carrier ≅ 𝟙_ C.carrier := λ_ _
  exact ⟨e ≪≫ i⟩

/-- The unit constraints are unique: two choices with which the products form a monoidal category
are equal if they send `1 ⊠ 1` to `1`. -/
theorem unitors_unique {l l' : ∀ M : ModuleGroupoid k C, prod (self C) M ≅ M}
    {r r' : ∀ M : ModuleGroupoid k C, prod M (self C) ≅ M}
    {m m' : MonoidalCategory (ModuleGroupoid k C)}
    (hm : m.toMonoidalCategoryStruct = monoidalStruct l r)
    (hm' : m'.toMonoidalCategoryStruct = monoidalStruct l' r') (h : PreservesOne (l (self C)))
    (h' : PreservesOne (l' (self C))) : l = l' ∧ r = r' :=
  eq_of_unitor_unit_eq hm hm' (h.eq h')

end Choices

section Nondegenerate

variable (hC : HasTrivialMugerCenter C.carrier)
include hC

/-- For non-degenerate `C` the automorphisms of the unit are the invertible objects of `C`. -/
theorem nonempty_aut_unit_mulEquiv :
    Nonempty (Aut (𝟙_ (PicardGroupoid k C)) ≃* (Skeleton C.carrier)ˣ) := by
  obtain ⟨e, ⟨_⟩⟩ := exists_picardGroupoid_equivalence hC
  obtain ⟨-, -, Φ, -, -⟩ := exists_units_mulEquiv_aut_unit (k := k) hC
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful e.functor).autMulEquivOfFullyFaithful _).trans
    ((Aut.autMulEquivOfIso (Functor.Monoidal.εIso e.functor).symm).trans Φ.symm)⟩

/-- For non-degenerate `C` the Picard group is that of the braided autoequivalences. -/
theorem nonempty_mulEquiv_skeleton :
    Nonempty (PicardGroup k C ≃* Skeleton (BraidedAutGroupoid k C.carrier)) := by
  obtain ⟨e, ⟨_⟩⟩ := exists_picardGroupoid_equivalence hC
  exact ⟨Skeleton.mulEquiv e⟩

end Nondegenerate

section ThreeLines

open InversionExample

attribute [local instance] linesBraided lines_isFusion

/-- **Real example.**  The Picard group of the lines of `ℤ/3` has an element of order two. -/
theorem exists_orderOf_eq_two : ∃ x : PicardGroup ℂ lines, orderOf x = 2 := by
  obtain ⟨φ⟩ := nonempty_mulEquiv_skeleton lines_hasTrivialMugerCenter
  refine ⟨φ.symm (toSkeleton inversionAut), ?_⟩
  rw [MulEquiv.orderOf_eq]
  exact orderOf_eq_prime ((pow_two _).trans inversionAut_mul_self)
    fun h => inversionAut_ne_one (h.trans Skeleton.one_eq)

/-- The unit module category over the lines of `ℤ/3` has three automorphisms. -/
theorem nonempty_aut_unit_lines :
    Nonempty (Aut (𝟙_ (PicardGroupoid ℂ lines)) ≃* Multiplicative (ZMod 3)) := by
  obtain ⟨e⟩ := nonempty_aut_unit_mulEquiv lines_hasTrivialMugerCenter
  obtain ⟨e'⟩ := nonempty_mulEquiv_units_vecG ℂ lineCocycle
  exact ⟨e.trans e'.symm⟩

end ThreeLines

section Plane

open FourthInvariant.PlaneLines

attribute [local instance] linesBraided lines_isFusion

/-- The Picard group of the lines of `(ℤ/3)²` is not commutative. -/
theorem exists_mul_ne_mul : ∃ x y : PicardGroup ℂ lines, x * y ≠ y * x := by
  obtain ⟨φ⟩ := nonempty_mulEquiv_skeleton lines_hasTrivialMugerCenter
  refine ⟨φ.symm (toSkeleton exchange.aut), φ.symm (toSkeleton sign.aut), fun h => ?_⟩
  rw [← map_mul, ← map_mul, ← Skeleton.toSkeleton_tensorObj, ← Skeleton.toSkeleton_tensorObj] at h
  exact isEmpty_exchange_sign_iso.elim (_root_.Quotient.exact (φ.symm.injective h)).some

end Plane

end FurtherTheory.PicardGroupoidSanity

end
