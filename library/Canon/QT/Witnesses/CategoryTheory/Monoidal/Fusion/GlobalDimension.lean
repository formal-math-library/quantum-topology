import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension.Sanity
import Mathlib.Algebra.Field.Rat

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.GlobalDimension

open _root_.CategoryTheory

/-- `Vec_ℚ`, the category of finite-dimensional `ℚ`-vector spaces, is a finite semisimple
category. Every object decomposes into finitely many copies of the line `ℚ`, and up to
isomorphism that line is its only simple object. Every parameter is concrete (`K = ℚ`,
universe `0`). This is `FGModuleCat.isFiniteSemisimpleCategory` specialised to `ℚ`. -/
theorem vecRat_isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (FGModuleCat.{0} ℚ) ℚ :=
  FGModuleCat.isFiniteSemisimpleCategory ℚ

/-- `Vec_ℚ` has exactly one isomorphism class of simple objects. -/
theorem vecRat_numSimpleObjects_eq_one :
    @numSimpleObjects (FGModuleCat.{0} ℚ) _ _ ℚ _ _ vecRat_isFiniteSemisimpleCategory = 1 :=
  @FGModuleCat.numSimpleObjects_eq_one ℚ _ vecRat_isFiniteSemisimpleCategory

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.GlobalDimension

