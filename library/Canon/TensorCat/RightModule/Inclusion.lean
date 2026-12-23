import Canon.TensorCat.RightModule.Local
import Canon.TensorCat.RightModule.Monoidal

/-!
# The inclusion of local modules in right modules: fully faithful and monoidal

Let `A` be a commutative algebra in a braided monoidal category with coequalizers preserved by
the tensor product.  The inclusion `TensorCat.LocalMod.toRightMod A` of local modules in the
monoidal category of right modules carries `⊗_A` and the unit to themselves.

## Main definitions

* `TensorCat.LocalMod.toRightModFullyFaithful`: the inclusion is fully faithful.
* `TensorCat.LocalMod.toRightMod_monoidal`: the inclusion of local modules is monoidal.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

namespace LocalMod

section FullyFaithful

/-- The inclusion of local modules in right modules is fully faithful. -/
def toRightModFullyFaithful (A : C) [MonObj A] : (toRightMod A).FullyFaithful where
  preimage f := ⟨f.1, f.2⟩

instance toRightMod_full (A : C) [MonObj A] : (toRightMod A).Full :=
  (toRightModFullyFaithful A).full

instance toRightMod_faithful (A : C) [MonObj A] : (toRightMod A).Faithful :=
  (toRightModFullyFaithful A).faithful

end FullyFaithful

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open RightMod in
/-- The inclusion of local modules in right modules carries the tensor product over `A` and
its unit to those of right modules: the comparison morphisms are identities. -/
noncomputable def toRightModCore : (toRightMod A).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left {M M'} f N := RightMod.hom_ext <|
    (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right M f := RightMod.hom_ext <|
    (Category.comp_id _).trans (Category.id_comp _).symm
  associativity M N K := by
    refine (congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).trans ?_
    refine ((Category.id_comp _).trans ?_).trans
      (congrArg (_ ≫ ·) ((congrArg₂ (· ≫ ·) (MonoidalCategory.whiskerLeft_id _ _) rfl).trans
        (Category.id_comp _))).symm
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact RightMod.hom_ext rfl
  left_unitality M := by
    refine Eq.trans ?_ ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).trans
      (Category.id_comp _)).symm
    exact RightMod.hom_ext rfl
  right_unitality M := by
    refine Eq.trans ?_ ((congrArg₂ (· ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)
      (Category.id_comp _)).trans (Category.id_comp _)).symm
    exact RightMod.hom_ext rfl

/-- The inclusion of local modules in the monoidal category of right modules is monoidal. -/
noncomputable instance toRightMod_monoidal : (toRightMod A).Monoidal :=
  toRightModCore.toMonoidal

end LocalMod

end TensorCat
