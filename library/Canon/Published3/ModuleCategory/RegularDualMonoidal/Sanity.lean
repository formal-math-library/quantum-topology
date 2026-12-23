/-
Values and tests of the monoidal structure of right multiplication.
-/
import Canon.Published3.ModuleCategory.RegularDualMonoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Values and tests of the monoidal structure of right multiplication

Its constraints are the associativity and unit constraints of `C`.  For vector spaces they move the
brackets of `(x ⊗ y) ⊗ z` and insert a factor `1`.
-/

namespace Published3.ModuleCategory.RegularDualMonoidalSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat MonoidalOpposite

universe w v u

section General

variable (k : Type w) [Ring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- The tensor product of `X` and `Y` in the monoidal opposite is multiplication first by `Y` and
then by `X`. -/
theorem comp_obj (X Y m : C) :
    ((regularDual k C).obj (mop X) ⊗ (regularDual k C).obj (mop Y)).toFunctor.obj m =
      (m ⊗ Y) ⊗ X :=
  rfl

/-- The comparison of tensor products is the associativity constraint. -/
theorem μIso_hom_app (X Y m : C) :
    (ModuleEnd.natTrans ((regularDualMonoidal k C).μIso (mop X) (mop Y)).hom).app m =
      (α_ m Y X).hom :=
  rfl

/-- The comparison of unit objects is the unit constraint. -/
theorem εIso_hom_app (m : C) :
    (ModuleEnd.natTrans (regularDualMonoidal k C).εIso.hom).app m = (ρ_ m).inv :=
  rfl

end General

open scoped TensorProduct

/-- Rational vector spaces: the comparison of tensor products moves the brackets. -/
theorem μIso_hom_tmul (x y z : ℚ) :
    ((ModuleEnd.natTrans ((regularDualMonoidal ℚ (ModuleCat.{0} ℚ)).μIso (mop (ModuleCat.of ℚ ℚ))
      (mop (ModuleCat.of ℚ ℚ))).hom).app (ModuleCat.of ℚ ℚ)).hom ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z) =
      x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z) :=
  rfl

/-- Rational vector spaces: the comparison of unit objects inserts a factor `1`. -/
theorem εIso_hom_apply (x : ℚ) :
    ((ModuleEnd.natTrans (regularDualMonoidal ℚ (ModuleCat.{0} ℚ)).εIso.hom).app
      (ModuleCat.of ℚ ℚ)).hom x = x ⊗ₜ[ℚ] (1 : ℚ) :=
  rfl

end Published3.ModuleCategory.RegularDualMonoidalSanity
